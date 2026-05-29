(function() {
"use strict";

// ============================================
// 🛡️ SECURITY LAYER: Anti-Console & DevTools
// ============================================
(function() {
    var _noop = function() {};
    ['log', 'warn', 'error', 'info', 'debug', 'table', 'dir', 'clear'].forEach(function(m) {
        console[m] = _noop;
    });
})();

// DevTools size-based detection
(function() {
    var _t = 160;
    setInterval(function() {
        if (window.outerWidth - window.innerWidth > _t || window.outerHeight - window.innerHeight > _t) {
            document.title = '\u26A0\uFE0F DevTools Terdeteksi — Game Dilindungi';
        }
    }, 3000);
})();

// Disable right-click context menu
document.addEventListener('contextmenu', function(e) { e.preventDefault(); });

// ============================================
// 🛡️ SECURITY LAYER: Secure Storage (HMAC)
// ============================================
var SecureStorage = (function() {
    var _s = [76,117,77,49,110,52,67,117,66,51,82,117,98,49,107].map(function(c) { return String.fromCharCode(c); }).join('');
    function _h(d) {
        var h = 0, str = _s + d + _s;
        for (var i = 0; i < str.length; i++) {
            h = ((h << 5) - h) + str.charCodeAt(i);
            h = h & h;
        }
        return h.toString(36);
    }
    return {
        setItem: function(key, value) {
            var cs = _h(value);
            localStorage.setItem(key, JSON.stringify({ d: value, c: cs }));
        },
        getItem: function(key) {
            try {
                var raw = localStorage.getItem(key);
                if (!raw) return null;
                var p = JSON.parse(raw);
                if (p && p.d !== undefined && p.c !== undefined) {
                    if (_h(p.d) === p.c) return p.d;
                    localStorage.removeItem(key);
                    return null;
                }
                // Legacy data migration (pre-security)
                return raw;
            } catch(e) { return null; }
        },
        removeItem: function(key) { localStorage.removeItem(key); }
    };
})();

// ============================================
// 🛡️ SECURITY LAYER: API Key Obfuscation
// ============================================
var _xk = [76,117,77,49,110,52,67,117,66,51];
var _ek = [13,60,51,80,29,73,7,48,42,90,31,25,58,94,86,91,15,1,22,93,58,76,43,8,54,82,22,12,55,93,61,60,59,8,52,98,14,39,33];
function _dk() { return _ek.map(function(b, i) { return String.fromCharCode(b ^ _xk[i % _xk.length]); }).join(''); }

/**
 * LuminaCube AI Core Engine
 * Implements 3D Rendering, Drag-to-Turn Logic, Audio Synthesis, 
 * WCA Speedcubing Stats, and a 10-Question AI Trivia puzzle resolver.
 */

// --- Global State & Variables ---
let scene, camera, renderer, controls;
let cubeGroup, pivotGroup;
const cubies = [];

// Animation variables
let isAnimating = false;
let animAxis = '';
let animTargetAngle = 0;
let animCurrentAngle = 0;
const animSpeed = 0.22; // Ease-out speed factor
let animCallback = null;

// Interaction / Drag variables
let dragActive = false;
let dragTriggered = false;
let draggedCubie = null;
let dragNormal = new THREE.Vector3();
let dragStartPoint3D = new THREE.Vector3();
const dragPlane = new THREE.Plane();
const raycaster = new THREE.Raycaster();
const mouseStart = new THREE.Vector2();
const mouseCurrent = new THREE.Vector2();

// Game / Timer state
let timerState = 'IDLE'; // IDLE, READY, RUNNING
let timerStartTime = 0;
let timerAnimationFrameId = null;
let currentScramble = '';
let isScrambling = false;
let soundEnabled = true;
let cameraLocked = false; // Controls whether OrbitControls is disabled for easier slice turning
let spaceHeld = false;
let holdStartTime = 0;
let isSolvedSinceScramble = true; // Tracks if solved since last scrambled to prevent timer exploitation

// Solve History database
let solveHistory = [];

// User Progression state
let userXP = 0;
let userLevel = 1;
let userBadges = [];

// Color Palette for stickers (Luminous Frost Ice theme)
const COLORS = {
    white: 0xffffff,
    yellow: 0xffe600,
    orange: 0xff6200,
    red: 0xe60033,
    green: 0x00cc44,
    blue: 0x0066ff,
    core: 0x0c1622 // Dark frosty core
};
Object.freeze(COLORS);

// Standard Rubik's notation map to rotation parameters
const MOVE_MAP = {
    'U':  { axis: 'y', slice: 1,  angle: -Math.PI / 2 },
    "U'": { axis: 'y', slice: 1,  angle: Math.PI / 2 },
    'U2': { axis: 'y', slice: 1,  angle: Math.PI },
    'D':  { axis: 'y', slice: -1, angle: Math.PI / 2 },
    "D'": { axis: 'y', slice: -1, angle: -Math.PI / 2 },
    'D2': { axis: 'y', slice: -1, angle: Math.PI },
    'R':  { axis: 'x', slice: 1,  angle: -Math.PI / 2 },
    "R'": { axis: 'x', slice: 1,  angle: Math.PI / 2 },
    'R2': { axis: 'x', slice: 1,  angle: Math.PI },
    'L':  { axis: 'x', slice: -1, angle: Math.PI / 2 },
    "L'": { axis: 'x', slice: -1, angle: -Math.PI / 2 },
    'L2': { axis: 'x', slice: -1, angle: Math.PI },
    'F':  { axis: 'z', slice: 1,  angle: -Math.PI / 2 },
    "F'": { axis: 'z', slice: 1,  angle: Math.PI / 2 },
    'F2': { axis: 'z', slice: 1,  angle: Math.PI },
    'B':  { axis: 'z', slice: -1, angle: Math.PI / 2 },
    "B'": { axis: 'z', slice: -1, angle: -Math.PI / 2 },
    'B2': { axis: 'z', slice: -1, angle: Math.PI }
};
Object.freeze(MOVE_MAP);

// Trivia State Variables
let triviaCurrentIndex = 0;
let triviaActiveMoves = [];
let isCheckingAnswer = false;
let correctAnswersCount = 0;
let triviaDifficulty = 'easy'; // easy, medium, hard
let triviaTotalQuestions = 10; // 10, 15, 20

const GEMINI_API_KEY = _dk(); // Obfuscated — decoded at runtime
let triviaQuestions = []; // Akan diisi dari Gemini

async function generateTriviaWithGemini(topic, difficulty, count) {
    let promptText = `Buat ${count} pertanyaan trivia pilihan ganda (dengan 4 opsi) tingkat kesulitan ${difficulty}. `;
    if (topic && topic.trim() !== '') {
        promptText += `Topik: "${topic}". `;
    } else {
        promptText += `Topik: Pengetahuan umum acak (sejarah, sains, budaya, geografi, dll). `;
    }
    promptText += `Hasilkan HANYA format JSON (tanpa markdown blok). Formatnya array objek dengan tepat ${count} elemen: [{"question": "...", "choices": ["Opsi 1", "Opsi 2", "Opsi 3", "Opsi 4"], "correct": "Opsi 1"}]. `;
    promptText += `SANGAT PENTING: Kolom "correct" HARUS berisi teks string yang SAMA PERSIS dengan salah satu pilihan di dalam array "choices" (BUKAN berupa indeks huruf seperti 'A', 'B', 'C', 'D' dan BUKAN berupa indeks angka seperti 0, 1, 2, 3).`;

    try {
        const response = await fetch(`https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key=${GEMINI_API_KEY}`, {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({
                contents: [{ parts: [{ text: promptText }] }],
                generationConfig: { temperature: 0.8 }
            })
        });

        const data = await response.json();
        let textResult = data.candidates[0].content.parts[0].text;
        textResult = textResult.replace(/```json/g, '').replace(/```/g, '').trim();
        return JSON.parse(textResult);
    } catch (e) {
        console.error("Gagal generate trivia:", e);
        // Fallback jika gagal/API error
        return Array(count).fill(null).map((_, i) => ({
            question: `Gagal memuat pertanyaan ${i+1} dari AI. Cek API Key atau koneksi.`,
            choices: ["Opsi 1", "Opsi 2", "Opsi 3", "Opsi 4"],
            correct: "Opsi 1"
        }));
    }
}

// --- Initialization ---
function init() {
    const container = document.getElementById('canvas-container');
    
    // 1. Scene setup
    scene = new THREE.Scene();
    scene.fog = new THREE.FogExp2(0xeaf1ff, 0.015); // Frosted fog

    // 2. Camera setup
    camera = new THREE.PerspectiveCamera(45, container.clientWidth / container.clientHeight, 0.1, 100);
    camera.position.set(5.5, 5.0, 7.5);

    // 3. Renderer setup
    renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true });
    renderer.setSize(container.clientWidth, container.clientHeight);
    renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2));
    renderer.shadowMap.enabled = true;
    renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    container.appendChild(renderer.domElement);

    // 4. Lighting setup (Neutral light theme to prevent color distortion)
    const ambientLight = new THREE.AmbientLight(0xffffff, 0.5);
    scene.add(ambientLight);

    const mainLight = new THREE.DirectionalLight(0xffffff, 0.85);
    mainLight.position.set(6, 10, 6);
    mainLight.castShadow = true;
    mainLight.shadow.mapSize.width = 1024;
    mainLight.shadow.mapSize.height = 1024;
    mainLight.shadow.bias = -0.001;
    scene.add(mainLight);

    // Soft neutral directional fills (replacing colored neon cyan/magenta to show correct colors)
    const cyberCyanFill = new THREE.DirectionalLight(0xffffff, 0.3);
    cyberCyanFill.position.set(-6, -4, -6);
    scene.add(cyberCyanFill);

    const cyberMagentaFill = new THREE.DirectionalLight(0xffffff, 0.35);
    cyberMagentaFill.position.set(-4, 6, 2);
    scene.add(cyberMagentaFill);

    // 5. OrbitControls (Background rotation)
    controls = new THREE.OrbitControls(camera, renderer.domElement);
    controls.enableDamping = true;
    controls.dampingFactor = 0.05;
    controls.minDistance = 4;
    controls.maxDistance = 18;
    controls.enablePan = false;
    
    // 6. Create Rubik's groups
    cubeGroup = new THREE.Group();
    scene.add(cubeGroup);

    pivotGroup = new THREE.Group();
    scene.add(pivotGroup);

    // Build the cube
    createCube();

    // 7. Event bindings
    window.addEventListener('resize', onWindowResize);
    
    // Mouse interaction
    renderer.domElement.addEventListener('mousedown', onMouseDown);
    window.addEventListener('mousemove', onMouseMove);
    window.addEventListener('mouseup', onMouseUp);

    // Touch interaction (Mobile)
    renderer.domElement.addEventListener('touchstart', onTouchStart, { passive: false });
    window.addEventListener('touchmove', onTouchMove, { passive: false });
    window.addEventListener('touchend', onTouchEnd);

    // Keyboard (Timer trigger)
    window.addEventListener('keydown', onKeyDown);
    window.addEventListener('keyup', onKeyUp);

    // UI Buttons
    document.getElementById('scramble-btn').addEventListener('click', scrambleCube);
    document.getElementById('reset-btn').addEventListener('click', resetCube);
    document.getElementById('sound-btn').addEventListener('click', toggleSound);
    document.getElementById('camera-lock-btn').addEventListener('click', toggleCameraLock);
    document.getElementById('clear-history-btn').addEventListener('click', clearHistory);
    document.getElementById('close-modal-btn').addEventListener('click', () => {
        document.getElementById('solve-modal').classList.add('hidden');
    });
    
    // Start game button on landing page transition
    const startBtn = document.getElementById('start-game-btn');
    if (startBtn) {
        startBtn.addEventListener('click', () => {
            if (typeof enterGame === 'function') {
                enterGame();
            }
        });
    }
    
    // Trivia category and custom topic visibility
    const categorySelect = document.getElementById('trivia-category-select');
    const customTopicWrapper = document.getElementById('trivia-custom-topic-wrapper');
    if (categorySelect && customTopicWrapper) {
        categorySelect.addEventListener('change', (e) => {
            if (e.target.value === 'custom') {
                customTopicWrapper.classList.remove('hidden');
            } else {
                customTopicWrapper.classList.add('hidden');
            }
        });
    }

    // Difficulty level button click handlers
    const diffButtons = document.querySelectorAll('.diff-btn');
    diffButtons.forEach(btn => {
        btn.addEventListener('click', (e) => {
            // Reset all buttons style
            diffButtons.forEach(b => {
                b.classList.remove('bg-primary/20', 'border-primary', 'text-primary');
                b.classList.add('bg-white/20', 'border-white/40', 'text-on-surface-variant');
            });
            // Highlight active button
            btn.classList.remove('bg-white/20', 'border-white/40', 'text-on-surface-variant');
            btn.classList.add('bg-primary/20', 'border-primary', 'text-primary');
            
            const level = btn.getAttribute('data-level');
            triviaDifficulty = level;
            if (level === 'easy') triviaTotalQuestions = 10;
            else if (level === 'medium') triviaTotalQuestions = 15;
            else if (level === 'hard') triviaTotalQuestions = 20;
        });
    });

    // Trivia restart binding
    document.getElementById('trivia-restart-btn').addEventListener('click', scrambleCube);

    // Start trivia topic on enter or inline button click
    const topicInput = document.getElementById('trivia-topic-input');
    const startInlineBtn = document.getElementById('trivia-start-btn-inline');
    if (startInlineBtn) {
        startInlineBtn.addEventListener('click', scrambleCube);
    }
    
    const autoPlayBtn = document.getElementById('autoplay-trivia-btn');
    if (autoPlayBtn) {
        autoPlayBtn.addEventListener('click', async () => {
            if(isScrambling || timerState === 'RUNNING') return;
            
            // Pilih Hard difficulty
            const hardBtn = document.getElementById('diff-hard');
            if(hardBtn) hardBtn.click();
            
            // Trigger start
            if (startInlineBtn) startInlineBtn.click();
            
            // Tunggu hingga loading selesai dan scrambling selesai (progress text bukan 'Meminta AI...' dan isScrambling false)
            while(document.getElementById('trivia-progress').innerText.includes('Meminta AI...') || isScrambling) {
                await new Promise(r => setTimeout(r, 500));
            }
            
            // Loop bermain
            while(!document.getElementById('trivia-question-container').classList.contains('hidden')) {
                await new Promise(r => setTimeout(r, 1500)); // Delay agar terbaca
                
                if(typeof triviaQuestions === 'undefined' || !triviaQuestions[triviaCurrentIndex]) break;
                
                const q = triviaQuestions[triviaCurrentIndex];
                const correctIndex = getCorrectIndex(q.correct, q.choices);
                
                const buttons = document.querySelectorAll('.trivia-btn');
                if (buttons[correctIndex]) {
                    buttons[correctIndex].click();
                } else if(buttons.length > 0) {
                    buttons[0].click();
                }
                
                // Tunggu animasi selesai
                while(isCheckingAnswer || isAnimating) {
                    await new Promise(r => setTimeout(r, 200));
                }
            }
        });
    }

    if (topicInput) {
        topicInput.addEventListener('keydown', (e) => {
            if (e.key === 'Enter') {
                scrambleCube();
            }
        });
    }

    // Touch screen timer trigger
    const timerSection = document.getElementById('timer-section');
    timerSection.addEventListener('pointerdown', onTimerPointerDown);
    window.addEventListener('pointerup', onTimerPointerUp);

    // Initial Particle Generator
    initParticles();

    // Mouse tilt parallax setup
    initParallax();

    // Load Profile
    loadProfile();

    // Footer buttons click
    const footerSpace = document.getElementById('footer-space-btn');
    const footerR = document.getElementById('footer-r-btn');
    const footerS = document.getElementById('footer-s-btn');
    
    if (footerSpace) {
        footerSpace.addEventListener('click', () => {
            // Ignore if in active trivia challenge mode
            const setupPanel = document.getElementById('trivia-setup');
            if (setupPanel && setupPanel.classList.contains('hidden')) {
                return;
            }
            if (timerState === 'RUNNING') {
                stopTimer(false);
            } else if (timerState === 'IDLE' && !isScrambling && !isAnimating) {
                startTimer();
            }
        });
    }
    if (footerR) {
        footerR.addEventListener('click', resetCube);
    }
    if (footerS) {
        footerS.addEventListener('click', scrambleCube);
    }

    // Load Solve History
    loadHistory();

    // Start render loop
    animateLoop();

    // Setup Custom Face UI
    setupCustomFaceUI();

    // Setup Notification Dot Dismissal
    setupNotificationDotHandlers();

    // Trigger canvas size adjustment after layout settles
    setTimeout(onWindowResize, 100);
}

// --- Custom Rubik's Cube Sliced Texture Helper ---
const customFaceImages = {
    white: null,
    yellow: null,
    red: null,
    orange: null,
    green: null,
    blue: null
};

const customFaceTextures = {
    white: null,
    yellow: null,
    red: null,
    orange: null,
    green: null,
    blue: null
};

function createStickerMaterial(colorName, x, y, z) {
    if (customFaceTextures[colorName]) {
        let row = 0, col = 0;
        if (colorName === 'white') { // y === 1
            col = x + 1;
            row = z + 1;
        } else if (colorName === 'yellow') { // y === -1
            col = x + 1;
            row = 1 - z;
        } else if (colorName === 'green') { // z === 1
            col = x + 1;
            row = 1 - y;
        } else if (colorName === 'blue') { // z === -1
            col = 1 - x;
            row = 1 - y;
        } else if (colorName === 'orange') { // x === -1
            col = z + 1;
            row = 1 - y;
        } else if (colorName === 'red') { // x === 1
            col = 1 - z;
            row = 1 - y;
        }
        return new THREE.MeshStandardMaterial({
            map: customFaceTextures[colorName][row][col],
            roughness: 0.12,
            metalness: 0.05
        });
    }
    return new THREE.MeshStandardMaterial({ color: COLORS[colorName], roughness: 0.12, metalness: 0.05 });
}

// --- Create Cube Geometry & Stickers ---
function createCube() {
    // Clear existing cubies
    cubies.forEach(c => cubeGroup.remove(c));
    cubies.length = 0;

    // Outer dimensions: -1, 0, 1 for X, Y, Z
    for (let x = -1; x <= 1; x++) {
        for (let y = -1; y <= 1; y++) {
            for (let z = -1; z <= 1; z++) {
                // Skips the absolute center core of the cube
                if (x === 0 && y === 0 && z === 0) continue;

                const cubie = new THREE.Group();
                cubie.position.set(x, y, z);

                // Black inner core structure of the cubie
                const coreGeo = new THREE.BoxGeometry(0.97, 0.97, 0.97);
                const coreMat = new THREE.MeshStandardMaterial({
                    color: COLORS.core,
                    roughness: 0.85,
                    metalness: 0.2
                });
                const coreMesh = new THREE.Mesh(coreGeo, coreMat);
                coreMesh.castShadow = true;
                coreMesh.receiveShadow = true;
                cubie.add(coreMesh);

                // Add stickers with glossy materials on boundary cubie faces
                const stickerSize = 0.84;
                const stickerOffset = 0.49; // Slightly offset from center of cubie to prevent z-fighting

                // Up face (White)
                if (y === 1) {
                    const stickerGeo = new THREE.PlaneGeometry(stickerSize, stickerSize);
                    const stickerMat = createStickerMaterial('white', x, y, z);
                    const sticker = new THREE.Mesh(stickerGeo, stickerMat);
                    sticker.rotation.x = -Math.PI / 2;
                    sticker.position.y = stickerOffset;
                    sticker.userData = { localNormal: new THREE.Vector3(0, 1, 0), color: 'white' };
                    cubie.add(sticker);
                }
                // Down face (Yellow)
                if (y === -1) {
                    const stickerGeo = new THREE.PlaneGeometry(stickerSize, stickerSize);
                    const stickerMat = createStickerMaterial('yellow', x, y, z);
                    const sticker = new THREE.Mesh(stickerGeo, stickerMat);
                    sticker.rotation.x = Math.PI / 2;
                    sticker.position.y = -stickerOffset;
                    sticker.userData = { localNormal: new THREE.Vector3(0, -1, 0), color: 'yellow' };
                    cubie.add(sticker);
                }
                // Right face (Red)
                if (x === 1) {
                    const stickerGeo = new THREE.PlaneGeometry(stickerSize, stickerSize);
                    const stickerMat = createStickerMaterial('red', x, y, z);
                    const sticker = new THREE.Mesh(stickerGeo, stickerMat);
                    sticker.rotation.y = Math.PI / 2;
                    sticker.position.x = stickerOffset;
                    sticker.userData = { localNormal: new THREE.Vector3(1, 0, 0), color: 'red' };
                    cubie.add(sticker);
                }
                // Left face (Orange)
                if (x === -1) {
                    const stickerGeo = new THREE.PlaneGeometry(stickerSize, stickerSize);
                    const stickerMat = createStickerMaterial('orange', x, y, z);
                    const sticker = new THREE.Mesh(stickerGeo, stickerMat);
                    sticker.rotation.y = -Math.PI / 2;
                    sticker.position.x = -stickerOffset;
                    sticker.userData = { localNormal: new THREE.Vector3(-1, 0, 0), color: 'orange' };
                    cubie.add(sticker);
                }
                // Front face (Green)
                if (z === 1) {
                    const stickerGeo = new THREE.PlaneGeometry(stickerSize, stickerSize);
                    const stickerMat = createStickerMaterial('green', x, y, z);
                    const sticker = new THREE.Mesh(stickerGeo, stickerMat);
                    sticker.position.z = stickerOffset;
                    sticker.userData = { localNormal: new THREE.Vector3(0, 0, 1), color: 'green' };
                    cubie.add(sticker);
                }
                // Back face (Blue)
                if (z === -1) {
                    const stickerGeo = new THREE.PlaneGeometry(stickerSize, stickerSize);
                    const stickerMat = createStickerMaterial('blue', x, y, z);
                    const sticker = new THREE.Mesh(stickerGeo, stickerMat);
                    sticker.rotation.y = Math.PI;
                    sticker.position.z = -stickerOffset;
                    sticker.userData = { localNormal: new THREE.Vector3(0, 0, -1), color: 'blue' };
                    cubie.add(sticker);
                }

                cubeGroup.add(cubie);
                cubies.push(cubie);
            }
        }
    }
}

// --- Audio Synthesizer (Realistic Plastic Clack/Squeak) ---
function playTurnSound() {
    if (!soundEnabled) return;
    try {
        const ctx = new (window.AudioContext || window.webkitAudioContext)();
        
        // 1. Friction sound (decaying high pass noise)
        const bufferSize = ctx.sampleRate * 0.08;
        const buffer = ctx.createBuffer(1, bufferSize, ctx.sampleRate);
        const data = buffer.getChannelData(0);
        for (let i = 0; i < bufferSize; i++) {
            data[i] = Math.random() * 2 - 1;
        }

        const noise = ctx.createBufferSource();
        noise.buffer = buffer;

        const noiseFilter = ctx.createBiquadFilter();
        noiseFilter.type = 'bandpass';
        noiseFilter.frequency.value = 1400;
        noiseFilter.Q.value = 1.5;

        const noiseGain = ctx.createGain();
        noiseGain.gain.setValueAtTime(0.02, ctx.currentTime);
        noiseGain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + 0.06);

        // 2. Solid click hum (sine block clunk)
        const osc = ctx.createOscillator();
        osc.type = 'triangle';
        osc.frequency.setValueAtTime(140, ctx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(70, ctx.currentTime + 0.08);

        const oscGain = ctx.createGain();
        oscGain.gain.setValueAtTime(0.25, ctx.currentTime);
        oscGain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + 0.08);

        // Connections
        noise.connect(noiseFilter);
        noiseFilter.connect(noiseGain);
        noiseGain.connect(ctx.destination);

        osc.connect(oscGain);
        oscGain.connect(ctx.destination);

        noise.start();
        osc.start();

        noise.stop(ctx.currentTime + 0.08);
        osc.stop(ctx.currentTime + 0.09);
    } catch (e) {
        console.warn("AudioContext block error:", e);
    }
}

// Chime Success Synthesizer
function playSuccessSound() {
    if (!soundEnabled) return;
    try {
        const ctx = new (window.AudioContext || window.webkitAudioContext)();
        const osc = ctx.createOscillator();
        const gain = ctx.createGain();
        
        osc.type = 'sine';
        osc.frequency.setValueAtTime(523.25, ctx.currentTime); // C5
        osc.frequency.setValueAtTime(659.25, ctx.currentTime + 0.1); // E5
        osc.frequency.setValueAtTime(783.99, ctx.currentTime + 0.2); // G5
        
        gain.gain.setValueAtTime(0.12, ctx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + 0.45);
        
        osc.connect(gain);
        gain.connect(ctx.destination);
        
        osc.start();
        osc.stop(ctx.currentTime + 0.45);
    } catch (e) {
        console.warn(e);
    }
}

// Chime Failure Synthesizer
function playFailureSound() {
    if (!soundEnabled) return;
    try {
        const ctx = new (window.AudioContext || window.webkitAudioContext)();
        const osc = ctx.createOscillator();
        const gain = ctx.createGain();
        
        osc.type = 'sawtooth';
        osc.frequency.setValueAtTime(150, ctx.currentTime);
        osc.frequency.linearRampToValueAtTime(80, ctx.currentTime + 0.25);
        
        gain.gain.setValueAtTime(0.15, ctx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + 0.25);
        
        osc.connect(gain);
        gain.connect(ctx.destination);
        
        osc.start();
        osc.stop(ctx.currentTime + 0.25);
    } catch (e) {
        console.warn(e);
    }
}

// --- Core Turn Execution Logic ---
function executeTurn(axis, sliceVal, angle, callback = null) {
    if (isAnimating) return;
    isAnimating = true;
    animAxis = axis;
    animTargetAngle = angle;
    animCurrentAngle = 0;
    animCallback = callback;

    playTurnSound();

    // 1. Find all cubies in this slice
    const sliceCubies = cubies.filter(cubie => {
        const val = cubie.position[axis];
        return Math.abs(val - sliceVal) < 0.2;
    });

    // 2. Reset and assemble pivot group
    pivotGroup.rotation.set(0, 0, 0);
    pivotGroup.updateMatrixWorld();
    
    sliceCubies.forEach(cubie => {
        pivotGroup.attach(cubie);
    });
}

// --- Smooth Animation Updates ---
function updateAnimations() {
    if (!isAnimating) return;

    const diff = animTargetAngle - animCurrentAngle;
    
    if (Math.abs(diff) < 0.005) {
        animCurrentAngle = animTargetAngle;
        pivotGroup.rotation[animAxis] = animTargetAngle;
        pivotGroup.updateMatrixWorld();

        const movingCubies = [...pivotGroup.children];
        movingCubies.forEach(cubie => {
            cubeGroup.attach(cubie);
            
            cubie.position.x = Math.round(cubie.position.x);
            cubie.position.y = Math.round(cubie.position.y);
            cubie.position.z = Math.round(cubie.position.z);

            const euler = new THREE.Euler().setFromQuaternion(cubie.quaternion, 'XYZ');
            euler.x = Math.round(euler.x / (Math.PI / 2)) * (Math.PI / 2);
            euler.y = Math.round(euler.y / (Math.PI / 2)) * (Math.PI / 2);
            euler.z = Math.round(euler.z / (Math.PI / 2)) * (Math.PI / 2);
            cubie.quaternion.setFromEuler(euler);
        });

        pivotGroup.rotation.set(0, 0, 0);
        isAnimating = false;

        if (animCallback) {
            const cb = animCallback;
            animCallback = null;
            cb();
        } else {
            checkSolveState();
        }
    } else {
        const step = diff * animSpeed;
        animCurrentAngle += step;
        pivotGroup.rotation[animAxis] = animCurrentAngle;
    }
}

// --- Check Solved Condition ---
function checkSolveState() {
    if (isSolvedSinceScramble) return;
    if (isScrambling || isAnimating) return;

    const directions = [
        { dir: new THREE.Vector3(0, 1, 0), name: 'Up' },
        { dir: new THREE.Vector3(0, -1, 0), name: 'Down' },
        { dir: new THREE.Vector3(1, 0, 0), name: 'Right' },
        { dir: new THREE.Vector3(-1, 0, 0), name: 'Left' },
        { dir: new THREE.Vector3(0, 0, 1), name: 'Front' },
        { dir: new THREE.Vector3(0, 0, -1), name: 'Back' }
    ];

    let isSolved = true;

    for (const d of directions) {
        const faceColors = [];

        cubies.forEach(cubie => {
            cubie.children.forEach(child => {
                if (child.userData && child.userData.localNormal) {
                    const worldNormal = child.userData.localNormal.clone()
                        .applyQuaternion(cubie.quaternion);

                    if (worldNormal.dot(d.dir) > 0.85) {
                        faceColors.push(child.userData.color);
                    }
                }
            });
        });

        if (faceColors.length !== 9 || !faceColors.every(c => c === faceColors[0])) {
            isSolved = false;
            break;
        }
    }

    if (isSolved) {
        isSolvedSinceScramble = true;
        if (timerState === 'RUNNING') {
            stopTimer(true);
        }
    }
}

// --- Raycast Pointer Handling (Manual Play) ---
function getIntersectionData(clientX, clientY) {
    const rect = renderer.domElement.getBoundingClientRect();
    const ndcX = ((clientX - rect.left) / rect.width) * 2 - 1;
    const ndcY = -((clientY - rect.top) / rect.height) * 2 + 1;

    raycaster.setFromCamera(new THREE.Vector2(ndcX, ndcY), camera);
    
    const intersects = raycaster.intersectObjects(cubies, true);
    if (intersects.length > 0) {
        let obj = intersects[0].object;
        while (obj.parent && obj.parent !== cubeGroup) {
            obj = obj.parent;
        }
        return {
            cubie: obj,
            point: intersects[0].point,
            faceNormal: intersects[0].face.normal.clone()
        };
    }
    return null;
}

function handleDragStart(clientX, clientY) {
    if (isAnimating || isScrambling || isCheckingAnswer) return;

    const hit = getIntersectionData(clientX, clientY);
    if (hit) {
        controls.enabled = false;
        
        dragActive = true;
        dragTriggered = false;
        draggedCubie = hit.cubie;
        dragStartPoint3D.copy(hit.point);
        dragNormal.copy(hit.faceNormal).applyQuaternion(hit.cubie.quaternion);
        dragPlane.setFromNormalAndCoplanarPoint(dragNormal, dragStartPoint3D);

        const rect = renderer.domElement.getBoundingClientRect();
        mouseStart.set(
            ((clientX - rect.left) / rect.width) * 2 - 1,
            -((clientY - rect.top) / rect.height) * 2 + 1
        );
    }
}

function handleDragMove(clientX, clientY) {
    if (!dragActive || dragTriggered) return;

    const rect = renderer.domElement.getBoundingClientRect();
    mouseCurrent.set(
        ((clientX - rect.left) / rect.width) * 2 - 1,
        -((clientY - rect.top) / rect.height) * 2 + 1
    );

    raycaster.setFromCamera(mouseCurrent, camera);
    const dragCurrentPoint3D = new THREE.Vector3();
    raycaster.ray.intersectPlane(dragPlane, dragCurrentPoint3D);

    if (!dragCurrentPoint3D) return;

    const dragVector3D = new THREE.Vector3().subVectors(dragCurrentPoint3D, dragStartPoint3D);

    if (dragVector3D.length() > 0.32) {
        dragTriggered = true;
        dragActive = false;
        controls.enabled = !cameraLocked;

        const nx = Math.abs(dragNormal.x);
        const ny = Math.abs(dragNormal.y);
        const nz = Math.abs(dragNormal.z);

        let normalAxis = '';
        let normalVal = 0;
        if (nx > 0.8) { normalAxis = 'x'; normalVal = Math.round(dragNormal.x); }
        else if (ny > 0.8) { normalAxis = 'y'; normalVal = Math.round(dragNormal.y); }
        else if (nz > 0.8) { normalAxis = 'z'; normalVal = Math.round(dragNormal.z); }

        if (!normalAxis) return;

        dragVector3D[normalAxis] = 0;

        let dragAxis = '';
        let maxVal = 0;
        ['x', 'y', 'z'].forEach(axis => {
            if (axis !== normalAxis && Math.abs(dragVector3D[axis]) > maxVal) {
                maxVal = Math.abs(dragVector3D[axis]);
                dragAxis = axis;
            }
        });

        if (!dragAxis) return;

        const dragVal = dragVector3D[dragAxis];

        const rotAxes = {
            'x': { 'y': 'z', 'z': 'y' },
            'y': { 'x': 'z', 'z': 'x' },
            'z': { 'x': 'y', 'y': 'x' }
        };
        const rotAxis = rotAxes[normalAxis][dragAxis];
        const sliceVal = Math.round(draggedCubie.position[rotAxis]);

        let sign = Math.sign(dragVal) * Math.sign(normalVal);
        if ((normalAxis === 'z' && dragAxis === 'y') ||
            (normalAxis === 'x' && dragAxis === 'z') ||
            (normalAxis === 'y' && dragAxis === 'x')) {
            sign = -sign;
        }

        const angle = sign * (Math.PI / 2);

        if (!isSolvedSinceScramble && timerState === 'IDLE') {
            startTimer();
        }

        executeTurn(rotAxis, sliceVal, angle);
    }
}

function handleDragEnd() {
    dragActive = false;
    controls.enabled = !cameraLocked;
}

// Interaction wrappers
function onMouseDown(e) { if (e.button === 0) handleDragStart(e.clientX, e.clientY); }
function onMouseMove(e) { handleDragMove(e.clientX, e.clientY); }
function onMouseUp() { handleDragEnd(); }

function onTouchStart(e) {
    if (e.touches.length === 1) {
        e.preventDefault();
        handleDragStart(e.touches[0].clientX, e.touches[0].clientY);
    }
}
function onTouchMove(e) {
    if (e.touches.length === 1) {
        e.preventDefault();
        handleDragMove(e.touches[0].clientX, e.touches[0].clientY);
    }
}
function onTouchEnd() { handleDragEnd(); }

// --- Web Timer Control Logic ---
function formatTime(timeSeconds) {
    const minutes = Math.floor(timeSeconds / 60);
    const seconds = Math.floor(timeSeconds % 60);

    if (minutes > 0) {
        const secondsStr = seconds.toString().padStart(2, '0');
        return `${minutes}:${secondsStr}`;
    } else {
        return `${seconds}`;
    }
}

function updateTimerDisplay() {
    if (timerState !== 'RUNNING') return;
    const elapsed = (performance.now() - timerStartTime) / 1000;
    document.getElementById('timer-display').innerText = formatTime(elapsed);
    timerAnimationFrameId = requestAnimationFrame(updateTimerDisplay);
}

// Dual-clock anti-cheat variables
var _timerStartDate = 0;
var _minSolveTime = 3; // Minimum seconds to accept a solve

function startTimer() {
    if (timerState === 'RUNNING') return;
    timerState = 'RUNNING';
    
    const display = document.getElementById('timer-display');
    display.className = 'font-headline-xl text-5xl font-black tracking-tighter text-primary timer-glow-pulse leading-none';
    document.getElementById('timer-instruction').innerText = 'Press [Space] or Tap to Stop';
    
    timerStartTime = performance.now();
    _timerStartDate = Date.now(); // Dual-clock anchor
    updateTimerDisplay();
}

function stopTimer(solved = false, fromTrivia = false) {
    if (timerState !== 'RUNNING') return;
    timerState = 'IDLE';

    cancelAnimationFrame(timerAnimationFrameId);
    
    const elapsed = (performance.now() - timerStartTime) / 1000;
    
    // 🛡️ Dual-clock anti-cheat: compare performance.now vs Date.now
    const dateElapsed = (Date.now() - _timerStartDate) / 1000;
    const clockDrift = Math.abs(elapsed - dateElapsed);
    const isSuspicious = clockDrift > 2 || elapsed < _minSolveTime;
    
    const formattedTime = formatTime(elapsed);
    
    const display = document.getElementById('timer-display');
    display.innerText = formattedTime;
    display.className = 'font-headline-xl text-5xl font-black tracking-tighter text-primary leading-none';
    document.getElementById('timer-instruction').innerText = 'Press [Space] or Hold Screen to Start';

    if (isSuspicious && (solved || fromTrivia)) {
        // Reject suspicious solve silently
        return;
    }

    if (solved || fromTrivia) {
        saveSolve(elapsed, correctAnswersCount, solved);
        if (solved) {
            showCelebration(formattedTime);
        }
    }
}

// Spacebar and keyboard shortcut controls
function onKeyDown(e) {
    // Prevent keyboard shortcuts when user is typing in input fields
    if (document.activeElement.tagName === 'INPUT' || document.activeElement.tagName === 'TEXTAREA') {
        return;
    }

    if (e.code === 'Space') {
        e.preventDefault();

        // Manual timer start/stop disabled in Trivia mode
        // Timer is controlled entirely by trivia completion
    } else if (e.code === 'KeyR') {
        resetCube();
    } else if (e.code === 'KeyS') {
        scrambleCube();
    } else if (e.code === 'KeyA' || e.code === 'KeyB' || e.code === 'KeyC' || e.code === 'KeyD') {
        const qContainer = document.getElementById('trivia-question-container');
        if (qContainer && !qContainer.classList.contains('hidden') && !isCheckingAnswer && !isAnimating) {
            const letterMap = { 'KeyA': 0, 'KeyB': 1, 'KeyC': 2, 'KeyD': 3 };
            const idx = letterMap[e.code];
            const buttons = document.querySelectorAll('.trivia-btn');
            if (buttons[idx] && buttons[idx].style.pointerEvents !== 'none') {
                e.preventDefault();
                buttons[idx].click();
            }
        }
    }
}

function onKeyUp(e) {
    if (e.code === 'Space') {
        // Manual timer start/stop disabled in Trivia mode
    }
}

// Touch controls for timer
function onTimerPointerDown(e) {
    // Disabled in Trivia mode
}

function onTimerPointerUp() {
    // Disabled in Trivia mode
}

function saveSolve(timeSeconds, score = null, isPerfect = false) {
    const formattedDate = new Date().toLocaleDateString('en-GB', {
        day: '2-digit', month: 'short', year: '2-digit'
    });

    const categorySelect = document.getElementById('trivia-category-select');
    const topicInput = document.getElementById('trivia-topic-input');
    let topic = 'Pengetahuan Umum';
    if (categorySelect) {
        if (categorySelect.value === 'custom') {
            topic = (topicInput && topicInput.value.trim() !== '') ? topicInput.value.trim() : 'Kustom';
        } else {
            topic = categorySelect.value;
        }
    }

    const solve = {
        id: Date.now(),
        time: timeSeconds,
        date: formattedDate,
        scramble: currentScramble || 'Trivia Challenge',
        topic: topic,
        score: score !== null ? score : (isPerfect ? triviaTotalQuestions : 0),
        total: triviaTotalQuestions,
        difficulty: triviaDifficulty,
        isPerfect: isPerfect
    };

    solveHistory.unshift(solve);
    SecureStorage.setItem('rubiks_history_trivia', JSON.stringify(solveHistory));
    
    currentScramble = '';
    document.getElementById('scramble-text').innerText = 'Solved! Click Scramble to play again.';

    renderHistory();
    updateStats();
}

function loadHistory() {
    const stored = SecureStorage.getItem('rubiks_history_trivia');
    if (stored) {
        try {
            solveHistory = JSON.parse(stored);
        } catch(e) {
            solveHistory = [];
        }
    }
    renderHistory();
    updateStats();
}

function clearHistory() {
    if (confirm("Are you sure you want to delete all solve history?")) {
        solveHistory = [];
        SecureStorage.removeItem('rubiks_history_trivia');
        renderHistory();
        updateStats();
    }
}

function renderHistory() {
    const list = document.getElementById('history-list');
    list.innerHTML = '';

    if (solveHistory.length === 0) {
        list.innerHTML = `<li class="history-empty text-center text-xs text-on-surface-variant py-4">Belum ada riwayat bermain</li>`;
        return;
    }

    solveHistory.forEach((solve, index) => {
        const item = document.createElement('li');
        item.className = 'history-item flex flex-col p-3 bg-white/10 border border-white/20 rounded-xl text-xs backdrop-blur-sm shadow-sm gap-1 hover:bg-white/25 transition-all text-on-surface';
        
        const headerDiv = document.createElement('div');
        headerDiv.className = 'flex justify-between items-center';
        
        const indexSpan = document.createElement('span');
        indexSpan.className = 'font-bold text-[10px] text-primary bg-primary/10 px-1.5 py-0.5 rounded';
        indexSpan.innerText = `#${solveHistory.length - index}`;
        
        const timeSpan = document.createElement('span');
        timeSpan.className = 'font-black text-on-surface';
        timeSpan.innerText = formatTime(solve.time);
        
        headerDiv.appendChild(indexSpan);
        headerDiv.appendChild(timeSpan);
        
        const detailsDiv = document.createElement('div');
        detailsDiv.className = 'flex flex-col text-[10px] text-on-surface-variant/80 font-medium';
        
        const topicSpan = document.createElement('span');
        topicSpan.innerHTML = `<strong>Topik:</strong> ${solve.topic || 'Pengetahuan Umum'}`;
        
        const scoreSpan = document.createElement('span');
        const totalVal = solve.total || 10;
        const scoreVal = solve.score !== undefined ? solve.score : (solve.isPerfect ? totalVal : 0);
        const diffLabel = solve.difficulty ? ` [${solve.difficulty.toUpperCase()}]` : '';
        scoreSpan.innerHTML = `<strong>Skor:</strong> ${scoreVal}/${totalVal} ${scoreVal === totalVal ? '⭐' : ''}${diffLabel}`;
        
        detailsDiv.appendChild(topicSpan);
        detailsDiv.appendChild(scoreSpan);
        
        item.appendChild(headerDiv);
        item.appendChild(detailsDiv);
        list.appendChild(item);
    });
}

function updateStats() {
    if (solveHistory.length === 0) {
        document.getElementById('stat-total').innerText = '0';
        document.getElementById('stat-best').innerText = '--:--';
        document.getElementById('stat-ao5').innerText = '--:--';
        document.getElementById('stat-ao12').innerText = '--:--';
        return;
    }

    document.getElementById('stat-total').innerText = solveHistory.length;

    const allTimes = solveHistory.map(s => s.time);
    const perfectSolves = solveHistory.filter(s => s.isPerfect || s.score === 10);
    
    if (perfectSolves.length > 0) {
        const perfectTimes = perfectSolves.map(s => s.time);
        const best = Math.min(...perfectTimes);
        document.getElementById('stat-best').innerText = formatTime(best);
    } else {
        document.getElementById('stat-best').innerText = '--:--';
    }
    
    document.getElementById('stat-ao5').innerText = calculateAverage(allTimes, 5);
    document.getElementById('stat-ao12').innerText = calculateAverage(allTimes, 12);
}

function calculateAverage(times, size) {
    if (times.length < size) return '--:--';
    const set = times.slice(0, size);
    set.sort((a, b) => a - b);
    const middleSet = set.slice(1, -1);
    const sum = middleSet.reduce((acc, t) => acc + t, 0);
    return formatTime(sum / middleSet.length);
}

function fireConfetti() {
    if (typeof confetti === 'function') {
        const duration = 3000;
        const animationEnd = Date.now() + duration;

        (function frame() {
            // Left cannon
            confetti({ particleCount: 8, angle: 60, spread: 65, origin: { x: 0 }, zIndex: 9999 });
            // Right cannon
            confetti({ particleCount: 8, angle: 120, spread: 65, origin: { x: 1 }, zIndex: 9999 });
            // Top rain
            confetti({ particleCount: 6, angle: 270, spread: 100, origin: { y: 0 }, zIndex: 9999 });
            // Center sparkles
            confetti({ particleCount: 3, angle: 90, spread: 360, origin: { x: 0.5, y: 0.5 }, zIndex: 9999 });

            if (Date.now() < animationEnd) {
                // adding a tiny delay to prevent 60fps lag with higher particles
                setTimeout(() => requestAnimationFrame(frame), 30);
            }
        }());
    }
}

function showCelebration(timeText) {
    document.getElementById('modal-time').innerText = timeText + 's';
    
    const t = parseFloat(timeText);
    let msg = "";
    if (t < 15) {
        msg = "Luar biasa cepat! Kamu seperti kilat!";
    } else if (t < 30) {
        msg = "Sangat mengesankan! Refleks yang tajam!";
    } else if (t < 45) {
        msg = "Kerja bagus! Usaha yang sangat solid!";
    } else if (t < 60) {
        msg = "Hebat! Kamu berhasil menyelesaikannya dengan baik!";
    } else {
        msg = "Pantang menyerah! Fokus yang sangat luar biasa!";
    }
    document.getElementById('modal-feedback').innerText = msg;
    
    const modal = document.getElementById('solve-modal');
    modal.classList.remove('hidden');
    
    fireConfetti();
}

// --- Scramble & Reset Actions ---
function generateScrambleNotation(length = 9) {
    const faces = ['U', 'D', 'L', 'R', 'F', 'B'];
    const modifiers = ['', "'", '2'];
    const scramble = [];
    let lastFace = '';

    for (let i = 0; i < length; i++) {
        let face = faces[Math.floor(Math.random() * faces.length)];
        while (face === lastFace) {
            face = faces[Math.floor(Math.random() * faces.length)];
        }
        const mod = modifiers[Math.floor(Math.random() * modifiers.length)];
        scramble.push(face + mod);
        lastFace = face;
    }

    return scramble.join(' ');
}function scrambleCube() {
    if (isAnimating || isScrambling) return;
    
    // Close modal if open
    document.getElementById('solve-modal').classList.add('hidden');
    
    if (timerState === 'RUNNING') {
        stopTimer(false);
    }
    
    isScrambling = true;
    isSolvedSinceScramble = false;
    correctAnswersCount = 0;
    
    const categorySelect = document.getElementById('trivia-category-select');
    const topicInput = document.getElementById('trivia-topic-input');
    let topic = 'Pengetahuan Umum';
    if (categorySelect) {
        if (categorySelect.value === 'custom') {
            topic = (topicInput && topicInput.value.trim() !== '') ? topicInput.value.trim() : 'Kustom';
        } else {
            topic = categorySelect.value;
        }
    }

    // Update UI state to loading
    document.getElementById('trivia-progress').innerText = "Meminta AI...";
    document.getElementById('trivia-question').innerText = `AI sedang menyusun ${triviaTotalQuestions} pertanyaan (${triviaDifficulty.toUpperCase()}) untukmu. Mohon tunggu...`;
    document.getElementById('trivia-options').innerHTML = '';
    
    const setupPanel = document.getElementById('trivia-setup');
    if (setupPanel) setupPanel.classList.add('hidden');
    
    document.getElementById('trivia-question-container').classList.remove('hidden');
    document.getElementById('trivia-completion').classList.add('hidden');

    // Generate questions asynchronously, using an IIFE to not block the function signature
    (async () => {
        triviaQuestions = await generateTriviaWithGemini(topic, triviaDifficulty, triviaTotalQuestions);
        
        // Scramble with exactly triviaTotalQuestions moves for triviaTotalQuestions trivia questions
        const notation = generateScrambleNotation(triviaTotalQuestions);
        currentScramble = notation;
        triviaActiveMoves = notation.split(' ');
        document.getElementById('scramble-text').innerText = notation;

        triviaCurrentIndex = 0;

        const moves = notation.split(' ');
        let moveIndex = 0;

        function applyNextScrambleMove() {
            if (!isScrambling) return; // Interrupted by Reset!
            if (moveIndex >= moves.length) {
                isScrambling = false;
                // Scrambling complete! Start the trivia timer and show the first question.
                startTimer();
                displayTriviaQuestion(0);
                return;
            }

            const moveStr = moves[moveIndex];
            const move = MOVE_MAP[moveStr];
            moveIndex++;

            executeTurn(move.axis, move.slice, move.angle, applyNextScrambleMove);
        }

        applyNextScrambleMove();
    })();
}

function resetCube() {
    // Cancel scrambling or animating state and reset
    isScrambling = false;
    isAnimating = false;
    isCheckingAnswer = false;
    
    if (timerState === 'RUNNING') {
        stopTimer(false);
    }

    isSolvedSinceScramble = true;
    currentScramble = '';
    triviaActiveMoves = [];
    triviaCurrentIndex = 0;
    correctAnswersCount = 0;
    
    document.getElementById('scramble-text').innerText = 'Klik Scramble untuk memulai...';
    document.getElementById('timer-display').innerText = '0';
    
    // Reset trivia panel elements
    document.getElementById('trivia-progress').innerText = "Persiapan";
    
    const setupPanel = document.getElementById('trivia-setup');
    if (setupPanel) setupPanel.classList.remove('hidden');
    
    document.getElementById('trivia-question-container').classList.add('hidden');
    document.getElementById('trivia-completion').classList.add('hidden');
    
    createCube();
}

function toggleSound() {
    soundEnabled = !soundEnabled;
    const btn = document.getElementById('sound-btn');
    const onIcon = btn.querySelector('.sound-on-icon');
    const offIcon = btn.querySelector('.sound-off-icon');

    if (soundEnabled) {
        btn.classList.add('active');
        onIcon.classList.remove('hidden');
        offIcon.classList.add('hidden');
    } else {
        btn.classList.remove('active');
        onIcon.classList.add('hidden');
        offIcon.classList.remove('hidden');
    }
}

function toggleCameraLock() {
    cameraLocked = !cameraLocked;
    const btn = document.getElementById('camera-lock-btn');
    const onIcon = btn.querySelector('.lock-on-icon');
    const offIcon = btn.querySelector('.lock-off-icon');

    if (cameraLocked) {
        btn.classList.add('active');
        if (onIcon) onIcon.classList.remove('hidden');
        if (offIcon) offIcon.classList.add('hidden');
        controls.enabled = false;
    } else {
        btn.classList.remove('active');
        if (onIcon) onIcon.classList.add('hidden');
        if (offIcon) offIcon.classList.remove('hidden');
        controls.enabled = true;
    }
}

// --- Trivia Execution Logic ---

function getInverseMove(moveStr) {
    if (moveStr.endsWith("'")) {
        return moveStr.slice(0, -1);
    } else if (moveStr.endsWith("2")) {
        return moveStr;
    } else {
        return moveStr + "'";
    }
}

function displayTriviaQuestion(index) {
    const qContainer = document.getElementById('trivia-question-container');
    const qCompletion = document.getElementById('trivia-completion');
    const qText = document.getElementById('trivia-question');
    const qOptions = document.getElementById('trivia-options');
    const qProgress = document.getElementById('trivia-progress');
    
    qContainer.classList.remove('hidden');
    qCompletion.classList.add('hidden');
    
    qProgress.innerText = `Pertanyaan ${index + 1}/${triviaTotalQuestions}`;
    
    const q = triviaQuestions[index];
    qText.innerText = q.question;
    qOptions.innerHTML = '';
    
    const letterLabels = ['A', 'B', 'C', 'D'];
    q.choices.forEach((choice, choiceIndex) => {
        const label = letterLabels[choiceIndex] || '';
        const btn = document.createElement('button');
        btn.className = 'trivia-btn w-full text-left px-4 py-2.5 bg-white/20 border border-white/40 rounded-xl text-xs font-semibold hover:bg-white/40 hover:shadow-[0_0_15px_rgba(255,255,255,0.8)] transition-all cursor-pointer text-on-surface';
        btn.innerText = `${label}. ${choice}`;
        btn.addEventListener('click', () => handleAnswerClick(btn, choice, q.correct));
        qOptions.appendChild(btn);
    });
}

function getCorrectIndex(correct, choices) {
    if (!choices || choices.length === 0) return -1;
    const correctStr = String(correct).trim().toLowerCase();
    
    // 1. Check if correct matches any choice text directly (case-insensitive)
    for (let i = 0; i < choices.length; i++) {
        if (choices[i].trim().toLowerCase() === correctStr) {
            return i;
        }
    }
    
    // 2. Letter option check (A, B, C, D)
    if (/^[a-d]$/.test(correctStr)) {
        const letterMap = { 'a': 0, 'b': 1, 'c': 2, 'd': 3 };
        return letterMap[correctStr];
    }
    
    // 3. Numeric/string index check (0, 1, 2, 3)
    const parsedIndex = parseInt(correctStr, 10);
    if (!isNaN(parsedIndex) && parsedIndex >= 0 && parsedIndex < choices.length) {
        return parsedIndex;
    }
    
    return -1;
}

function handleAnswerClick(btn, choice, correct) {
    if (isCheckingAnswer || isAnimating) return;
    
    const buttons = document.querySelectorAll('.trivia-btn');
    buttons.forEach(b => b.style.pointerEvents = 'none');
    
    const choices = triviaQuestions[triviaCurrentIndex] ? triviaQuestions[triviaCurrentIndex].choices : [];
    const correctIndex = getCorrectIndex(correct, choices);
    const clickedIndex = choices.indexOf(choice);
    const isCorrect = (clickedIndex !== -1 && clickedIndex === correctIndex);
    
    if (isCorrect) {
        isCheckingAnswer = true;
        btn.classList.add('correct-flash');
        playSuccessSound();
        correctAnswersCount++;
        
        // Execute inverse move
        const moveIndex = (triviaTotalQuestions - 1) - triviaCurrentIndex;
        if (moveIndex >= 0 && moveIndex < triviaActiveMoves.length) {
            const moveStr = triviaActiveMoves[moveIndex];
            const invMoveStr = getInverseMove(moveStr);
            const move = MOVE_MAP[invMoveStr];
            if (move) {
                executeTurn(move.axis, move.slice, move.angle);
            }
        }
        
        triviaCurrentIndex++;
        
        setTimeout(() => {
            isCheckingAnswer = false;
            if (triviaCurrentIndex < triviaTotalQuestions) {
                displayTriviaQuestion(triviaCurrentIndex);
            } else {
                completeTriviaChallenge();
            }
        }, 800);
    } else {
        isCheckingAnswer = true;
        btn.classList.add('incorrect-flash');
        playFailureSound();
        
        // Highlight correct answer for learning purposes
        buttons.forEach((b, idx) => {
            if (idx === correctIndex) {
                b.classList.add('correct-flash');
            }
        });
        
        triviaCurrentIndex++;
        
        setTimeout(() => {
            btn.classList.remove('incorrect-flash');
            buttons.forEach(b => b.style.pointerEvents = 'auto');
            isCheckingAnswer = false;
            if (triviaCurrentIndex < triviaTotalQuestions) {
                displayTriviaQuestion(triviaCurrentIndex);
            } else {
                completeTriviaChallenge();
            }
        }, 1200); // Wait slightly longer so they can see the correct answer
    }
}

function completeTriviaChallenge() {
    const qContainer = document.getElementById('trivia-question-container');
    const qCompletion = document.getElementById('trivia-completion');
    const qProgress = document.getElementById('trivia-progress');
    const qTitle = document.getElementById('trivia-completion-title');
    const qDesc = document.getElementById('trivia-completion-desc');
    const qIcon = document.getElementById('trivia-completion-icon');
    
    qContainer.classList.add('hidden');
    qCompletion.classList.remove('hidden');
    qProgress.innerText = `Selesai`;
    
    const isPerfect = (correctAnswersCount === triviaTotalQuestions);
    if (timerState === 'RUNNING') {
        stopTimer(isPerfect, true);
    }
    
    // XP Calculation
    let baseXP = 100;
    if (triviaDifficulty === 'medium') baseXP = 200;
    else if (triviaDifficulty === 'hard') baseXP = 300;
    
    let xpEarned = Math.round((correctAnswersCount / triviaTotalQuestions) * baseXP);
    if (isPerfect) {
        xpEarned += 50; // Bonus perfect
    }
    
    if (xpEarned > 0) {
        addXP(xpEarned);
    }
    
    const xpText = xpEarned > 0 ? ` (+${xpEarned} XP)` : '';
    
    if (isPerfect) {
        isSolvedSinceScramble = true;
        if(qIcon) { qIcon.innerText = 'emoji_events'; qIcon.className = 'material-symbols-outlined text-green-500 text-5xl mb-2'; }
        if(qTitle) qTitle.innerText = 'Sempurna!';
        if(qDesc) qDesc.innerText = `Luar biasa! ${correctAnswersCount} jawaban benar dan Rubik tersusun sempurna.${xpText}`;
        fireConfetti();
    } else {
        isSolvedSinceScramble = false;
        if(qIcon) { qIcon.innerText = 'sentiment_dissatisfied'; qIcon.className = 'material-symbols-outlined text-error text-5xl mb-2'; }
        if(qTitle) qTitle.innerText = `Skor: ${correctAnswersCount}/${triviaTotalQuestions}`;
        if(qDesc) qDesc.innerText = `Yah, karena ada jawaban salah, Rubik gagal tersusun sempurna. Coba main lagi!${xpText}`;
    }
    
    // Check achievements
    checkAndUnlockBadges(isPerfect);
}

function calculateLevelStats(totalXP) {
    const thresholds = [0, 300, 800, 1500, 2500, 4000, 6000, 8500, 11500, 15000];
    let level = 1;
    let xpForCurrentLevel = 0;
    let xpForNextLevel = 300;
    
    for (let i = 0; i < thresholds.length; i++) {
        if (totalXP >= thresholds[i]) {
            level = i + 1;
            xpForCurrentLevel = thresholds[i];
            xpForNextLevel = (i + 1 < thresholds.length) ? thresholds[i + 1] : thresholds[i] + (level * 1000);
        } else {
            break;
        }
    }
    
    const xpInCurrentLevel = totalXP - xpForCurrentLevel;
    const levelXPRequirement = xpForNextLevel - xpForCurrentLevel;
    const xpPct = Math.min(100, Math.max(0, (xpInCurrentLevel / levelXPRequirement) * 100));
    
    return { level, xpInCurrentLevel, levelXPRequirement, xpPct };
}

// --- Progression & Achievements System Logic ---
function loadProgression() {
    const storedXP = SecureStorage.getItem('lumina_user_xp');
    if (storedXP) {
        userXP = parseInt(storedXP, 10);
    } else {
        userXP = 0;
    }
    
    const storedBadges = SecureStorage.getItem('lumina_user_badges');
    if (storedBadges) {
        try {
            userBadges = JSON.parse(storedBadges);
        } catch(e) {
            userBadges = [];
        }
    } else {
        userBadges = [];
    }
    
    // Calculate level based on XP
    userLevel = calculateLevelStats(userXP).level;
    
    updateProgressionUI();
}

function saveProgression() {
    SecureStorage.setItem('lumina_user_xp', String(userXP));
    SecureStorage.setItem('lumina_user_badges', JSON.stringify(userBadges));
}

function addXP(amount) {
    userXP += amount;
    const oldLevel = userLevel;
    userLevel = calculateLevelStats(userXP).level;
    
    saveProgression();
    updateProgressionUI();
    
    // Level up visual notification
    if (userLevel > oldLevel) {
        setTimeout(() => {
            alert(`🎉 LEVEL UP! Kamu naik ke Level ${userLevel}!`);
            fireConfetti();
        }, 1000);
    }
}

function checkAndUnlockBadges(isPerfect) {
    let unlockedNew = false;
    const oldRank = getRankName(userBadges.length);
    
    function unlock(badgeId) {
        if (!userBadges.includes(badgeId)) {
            userBadges.push(badgeId);
            unlockedNew = true;
            
            // Highlight specific badge visual in DOM
            setTimeout(() => {
                const badgeEl = document.querySelector(`[data-badge="${badgeId}"]`);
                if (badgeEl) {
                    badgeEl.classList.add('correct-flash');
                    setTimeout(() => badgeEl.classList.remove('correct-flash'), 2000);
                }
            }, 800);
        }
    }
    
    const currentSolve = solveHistory.length > 0 ? solveHistory[0] : null;

    // Rule 1: first_solve
    if (solveHistory.length >= 1) {
        unlock('first_solve');
    }
    
    // Rule 2: perfect_solve (Perfect under 15s)
    if (currentSolve && currentSolve.isPerfect && currentSolve.time < 15) {
        unlock('perfect_solve');
    }
    
    // Rule 3: pakar_teori (Perfect on Hard in 2 different structured topics)
    const structuredTopics = [
        'Web Development (HTML/CSS/JS)',
        'Sains & Teknologi',
        'Matematika',
        'Kosakata Bahasa Inggris'
    ];
    const hardPerfectStructured = solveHistory.filter(s => s.isPerfect && s.difficulty === 'hard' && structuredTopics.includes(s.topic));
    const uniqueTopics = new Set(hardPerfectStructured.map(s => s.topic));
    if (uniqueTopics.size >= 2) {
        unlock('pakar_teori');
    }
    
    // Rule 4: hardcore (Perfect on Hard under 30s)
    if (currentSolve && currentSolve.isPerfect && currentSolve.difficulty === 'hard' && currentSolve.time < 30) {
        unlock('hardcore');
    }
    
    // Rule 5: consistent (3 perfect games in a row)
    if (solveHistory.length >= 3) {
        const last3 = solveHistory.slice(0, 3);
        const allPerfect = last3.every(s => s.isPerfect);
        if (allPerfect) {
            unlock('consistent');
        }
    }
    
    if (unlockedNew) {
        saveProgression();
        updateProgressionUI();
        
        const badgesDot = document.getElementById('badges-dot');
        if (badgesDot) {
            badgesDot.style.display = 'block';
        }
        
        const newRank = getRankName(userBadges.length);
        if (newRank !== oldRank) {
            const modalFeedback = document.getElementById('modal-feedback');
            if (modalFeedback) {
                modalFeedback.innerText += `\n\n🎉 SELAMAT! Level kebangsawanan mu naik menjadi ${newRank.replace('Level: ', '')}! 🎉`;
            }
        }
    }
}

function getRankName(count) {
    if (count >= 5) return "Level: Duke";
    if (count === 4) return "Level: Marquess";
    if (count === 3) return "Level: Earl";
    if (count === 2) return "Level: Viscount";
    if (count === 1) return "Level: Baron";
    return "Level: Figuran";
}

function updateProgressionUI() {
    const levelLabel = document.getElementById('level-label');
    const xpLabel = document.getElementById('xp-label');
    const xpBar = document.getElementById('xp-bar');
    
    const stats = calculateLevelStats(userXP);
    
    if (levelLabel) levelLabel.innerText = `LEVEL ${stats.level}`;
    
    if (xpLabel) xpLabel.innerText = `${stats.xpInCurrentLevel} / ${stats.levelXPRequirement} XP`;
    
    if (xpBar) xpBar.style.width = `${stats.xpPct}%`;
    
    const rankLabel = document.getElementById('player-rank');
    if (rankLabel) {
        rankLabel.innerText = getRankName(userBadges.length).toUpperCase();
    }

    // Update Badges UI
    userBadges.forEach(badgeId => {
        const badgeEl = document.querySelector(`[data-badge="${badgeId}"]`);
        if (badgeEl) {
            badgeEl.classList.remove('locked', 'text-primary');
            badgeEl.classList.add('active-badge', 'text-yellow-400');
            
            // Restore original icon
            const iconSpan = badgeEl.querySelector('.material-symbols-outlined');
            if (iconSpan && badgeEl.dataset.icon) {
                iconSpan.innerText = badgeEl.dataset.icon;
            }
            
            // Give unlocked badge a nice styling
            badgeEl.style.filter = 'none';
            badgeEl.style.opacity = '1';
        }
    });
}

// --- Profile Persistence Logic ---
function loadProfile() {
    const profilePic = document.getElementById('profile-pic');
    const profilePicInput = document.getElementById('profile-pic-input');
    const profileNameInput = document.getElementById('profile-name-input');
    
    if (profilePic && profilePicInput && profileNameInput) {
        // Load name
        const storedName = SecureStorage.getItem('lumina_profile_name');
        if (storedName) {
            profileNameInput.value = storedName;
        } else {
            profileNameInput.value = "Guest Challenger";
        }
        
        // Load image
        const storedPic = SecureStorage.getItem('lumina_profile_pic');
        if (storedPic) {
            profilePic.src = storedPic;
        }
        
        // Bind name change
        profileNameInput.addEventListener('input', () => {
            SecureStorage.setItem('lumina_profile_name', profileNameInput.value);
        });
        
        // Bind image upload
        profilePicInput.addEventListener('change', (e) => {
            const file = e.target.files[0];
            if (file) {
                const reader = new FileReader();
                reader.onload = function(event) {
                    const base64String = event.target.result;
                    profilePic.src = base64String;
                    SecureStorage.setItem('lumina_profile_pic', base64String);
                };
                reader.readAsDataURL(file);
            }
        });
    }
    loadProgression();
}

// --- Particle System Generation ---
function initParticles() {
    const particleContainer = document.getElementById('particle-container');
    if (!particleContainer) return;
    
    function createParticle() {
        const particle = document.createElement('div');
        particle.className = 'particle';
        const size = Math.random() * 5 + 1.5;
        particle.style.width = `${size}px`;
        particle.style.height = `${size}px`;
        particle.style.left = `${Math.random() * 100}vw`;
        particle.style.top = `${window.innerHeight + 10}px`;
        particle.style.animationDuration = `${Math.random() * 8 + 12}s`;
        particle.style.opacity = Math.random() * 0.35 + 0.1;
        
        particleContainer.appendChild(particle);
        setTimeout(() => particle.remove(), 20000);
    }
    
    // Generate initial batch
    for (let i = 0; i < 15; i++) {
        setTimeout(createParticle, Math.random() * 8000);
    }
    
    setInterval(createParticle, 600);
}

// --- Parallax Perspective Tilt ---
function initParallax() {
    document.addEventListener('mousemove', (e) => {
        const panels = document.querySelectorAll('.glass-card');
        const x = (window.innerWidth / 2 - e.clientX) * 0.006;
        const y = (window.innerHeight / 2 - e.clientY) * 0.006;
        
        panels.forEach(panel => {
            panel.style.transform = `perspective(1000px) rotateY(${x}deg) rotateX(${-y}deg)`;
        });
    });
}

// --- Window Resize & Engine Loops ---
function onWindowResize() {
    const container = document.getElementById('canvas-container');
    camera.aspect = container.clientWidth / container.clientHeight;
    camera.updateProjectionMatrix();
    renderer.setSize(container.clientWidth, container.clientHeight);
}

function animateLoop() {
    requestAnimationFrame(animateLoop);
    updateAnimations();
    controls.update();
    renderer.render(scene, camera);
}

// Start everything when scripts load
// --- Custom Rubik's Cube Face Customization UI ---
let activeCustomFace = 'green'; // Default selection

function sliceImageToTextures(img) {
    const textures = [];
    const size = Math.min(img.width, img.height);
    const pieceSize = Math.floor(size / 3);
    
    const startX = Math.floor((img.width - size) / 2);
    const startY = Math.floor((img.height - size) / 2);

    for (let row = 0; row < 3; row++) {
        textures[row] = [];
        for (let col = 0; col < 3; col++) {
            const canvas = document.createElement('canvas');
            canvas.width = 128;
            canvas.height = 128;
            const ctx = canvas.getContext('2d');
            
            ctx.drawImage(
                img,
                startX + col * pieceSize,
                startY + row * pieceSize,
                pieceSize,
                pieceSize,
                0,
                0,
                128,
                128
            );
            
            const texture = new THREE.CanvasTexture(canvas);
            // Improve rendering quality
            texture.minFilter = THREE.LinearMipmapLinearFilter;
            texture.magFilter = THREE.LinearFilter;
            textures[row][col] = texture;
        }
    }
    return textures;
}

function updateCustomFacePreview() {
    const previewImg = document.getElementById('custom-face-preview');
    const defaultIcon = document.getElementById('custom-face-icon');
    const removeBtn = document.getElementById('custom-face-remove-btn');
    
    if (customFaceImages[activeCustomFace]) {
        previewImg.src = customFaceImages[activeCustomFace];
        previewImg.classList.remove('hidden');
        defaultIcon.classList.add('hidden');
        removeBtn.classList.remove('opacity-50', 'pointer-events-none');
        removeBtn.disabled = false;
    } else {
        previewImg.src = '';
        previewImg.classList.add('hidden');
        defaultIcon.classList.remove('hidden');
        removeBtn.classList.add('opacity-50', 'pointer-events-none');
        removeBtn.disabled = true;
    }
}

function compressImageForStorage(img, callback) {
    const canvas = document.createElement('canvas');
    const size = 512;
    canvas.width = size;
    canvas.height = size;
    const ctx = canvas.getContext('2d');
    
    const minDim = Math.min(img.width, img.height);
    const sx = (img.width - minDim) / 2;
    const sy = (img.height - minDim) / 2;
    
    ctx.drawImage(img, sx, sy, minDim, minDim, 0, 0, size, size);
    const compressedData = canvas.toDataURL('image/jpeg', 0.75);
    callback(compressedData);
}

function setupCustomFaceUI() {
    const faceBtns = document.querySelectorAll('.custom-face-btn');
    const fileInput = document.getElementById('custom-face-input');
    const removeBtn = document.getElementById('custom-face-remove-btn');
    
    faceBtns.forEach(btn => {
        btn.addEventListener('click', (e) => {
            // Remove active classes
            faceBtns.forEach(b => {
                b.classList.remove('active', 'bg-primary/20', 'border-primary', 'text-primary');
                b.classList.add('bg-white/30', 'hover:bg-white/50', 'border-white/50', 'text-on-surface-variant');
            });
            
            // Set active state on clicked
            btn.classList.add('active', 'bg-primary/20', 'border-primary', 'text-primary');
            btn.classList.remove('bg-white/30', 'hover:bg-white/50', 'border-white/50', 'text-on-surface-variant');
            
            activeCustomFace = btn.getAttribute('data-face');
            updateCustomFacePreview();
        });
    });
    
    if (fileInput) {
        fileInput.addEventListener('change', (e) => {
            const file = e.target.files[0];
            if (!file) return;
            
            const reader = new FileReader();
            reader.onload = (event) => {
                const img = new Image();
                img.onload = () => {
                    compressImageForStorage(img, (compressedDataUrl) => {
                        // Clean old textures if exist
                        if (customFaceTextures[activeCustomFace]) {
                            for (let r = 0; r < 3; r++) {
                                for (let c = 0; c < 3; c++) {
                                    customFaceTextures[activeCustomFace][r][c].dispose();
                                }
                            }
                        }
                        
                        // Load compressed image to slice it
                        const compImg = new Image();
                        compImg.onload = () => {
                            customFaceTextures[activeCustomFace] = sliceImageToTextures(compImg);
                            customFaceImages[activeCustomFace] = compressedDataUrl;
                            
                            // Save to localStorage
                            try {
                                localStorage.setItem(`lumina_custom_face_${activeCustomFace}`, compressedDataUrl);
                            } catch (err) {
                                console.warn('Failed to save to localStorage (quota exceeded):', err);
                            }
                            
                            // Rebuild the cube
                            createCube();
                            updateCustomFacePreview();
                        };
                        compImg.src = compressedDataUrl;
                    });
                };
                img.src = event.target.result;
            };
            reader.readAsDataURL(file);
            fileInput.value = '';
        });
    }
    
    if (removeBtn) {
        removeBtn.addEventListener('click', () => {
            if (customFaceTextures[activeCustomFace]) {
                for (let r = 0; r < 3; r++) {
                    for (let c = 0; c < 3; c++) {
                        customFaceTextures[activeCustomFace][r][c].dispose();
                    }
                }
            }
            customFaceTextures[activeCustomFace] = null;
            customFaceImages[activeCustomFace] = null;
            
            // Remove from localStorage
            localStorage.removeItem(`lumina_custom_face_${activeCustomFace}`);
            
            createCube();
            updateCustomFacePreview();
        });
    }
    
    // Load saved custom faces from localStorage on init
    const faces = ['white', 'yellow', 'red', 'orange', 'green', 'blue'];
    let loadedCount = 0;
    const targetFaces = faces.filter(f => localStorage.getItem(`lumina_custom_face_${f}`));
    
    if (targetFaces.length > 0) {
        targetFaces.forEach(face => {
            const savedData = localStorage.getItem(`lumina_custom_face_${face}`);
            if (savedData) {
                const img = new Image();
                img.onload = () => {
                    customFaceTextures[face] = sliceImageToTextures(img);
                    customFaceImages[face] = savedData;
                    
                    loadedCount++;
                    if (loadedCount === targetFaces.length) {
                        createCube();
                        updateCustomFacePreview();
                    }
                };
                img.src = savedData;
            }
        });
    } else {
        updateCustomFacePreview();
    }
}

function setupNotificationDotHandlers() {
    // 1. Sound buttons
    const soundBtn = document.getElementById('sound-btn');
    const soundMobileBtn = document.getElementById('sound-btn-mobile');
    const soundDot = document.getElementById('sound-dot');
    const soundMobileDot = document.getElementById('sound-mobile-dot');
    const dismissSoundDots = () => {
        if (soundDot) soundDot.style.display = 'none';
        if (soundMobileDot) soundMobileDot.style.display = 'none';
    };
    if (soundBtn) soundBtn.addEventListener('click', dismissSoundDots);
    if (soundMobileBtn) soundMobileBtn.addEventListener('click', dismissSoundDots);

    // 2. Camera Lock buttons
    const cameraLockBtn = document.getElementById('camera-lock-btn');
    const cameraLockMobileBtn = document.getElementById('camera-lock-btn-mobile');
    const lockDot = document.getElementById('lock-dot');
    const lockMobileDot = document.getElementById('lock-mobile-dot');
    const dismissLockDots = () => {
        if (lockDot) lockDot.style.display = 'none';
        if (lockMobileDot) lockMobileDot.style.display = 'none';
    };
    if (cameraLockBtn) cameraLockBtn.addEventListener('click', dismissLockDots);
    if (cameraLockMobileBtn) cameraLockMobileBtn.addEventListener('click', dismissLockDots);

    // 3. Theme selector
    const prevTheme = document.getElementById('prev-theme');
    const nextTheme = document.getElementById('next-theme');
    const themeDot = document.getElementById('theme-dot');
    const dismissThemeDot = () => {
        if (themeDot) themeDot.style.display = 'none';
    };
    if (prevTheme) prevTheme.addEventListener('click', dismissThemeDot);
    if (nextTheme) nextTheme.addEventListener('click', dismissThemeDot);

    // 4. Badges container (clicking any badge or container hover)
    const badgesContainer = document.getElementById('badges-container');
    const badgesDot = document.getElementById('badges-dot');
    if (badgesContainer && badgesDot) {
        const dismissBadgesDot = () => {
            badgesDot.style.display = 'none';
        };
        badgesContainer.addEventListener('click', dismissBadgesDot);
        badgesContainer.addEventListener('mouseenter', dismissBadgesDot);
    }

    // 5. Custom face customization
    const customFaceBtns = document.querySelectorAll('.custom-face-btn');
    const customFaceDot = document.getElementById('custom-face-dot');
    const customFaceInput = document.getElementById('custom-face-input');
    const customFaceRemoveBtn = document.getElementById('custom-face-remove-btn');
    const dismissCustomFaceDot = () => {
        if (customFaceDot) customFaceDot.style.display = 'none';
    };
    customFaceBtns.forEach(btn => btn.addEventListener('click', dismissCustomFaceDot));
    if (customFaceInput) customFaceInput.addEventListener('click', dismissCustomFaceDot);
    if (customFaceRemoveBtn) customFaceRemoveBtn.addEventListener('click', dismissCustomFaceDot);

    // 6. Autoplay trivia & Start challenge
    const autoplayBtn = document.getElementById('autoplay-trivia-btn');
    const autoplayDot = document.getElementById('autoplay-dot');
    if (autoplayBtn && autoplayDot) {
        autoplayBtn.addEventListener('click', () => {
            autoplayDot.style.display = 'none';
        });
    }
    const startChallengeBtn = document.getElementById('trivia-start-btn-inline');
    const startChallengeDot = document.getElementById('trivia-start-dot');
    if (startChallengeBtn && startChallengeDot) {
        startChallengeBtn.addEventListener('click', () => {
            startChallengeDot.style.display = 'none';
        });
    }

    // 7. Sidebar toggle (mobile menu)
    const sidebarToggleBtn = document.getElementById('sidebar-toggle-btn');
    const sidebarToggleDot = document.getElementById('sidebar-toggle-dot');
    if (sidebarToggleBtn && sidebarToggleDot) {
        sidebarToggleBtn.addEventListener('click', () => {
            sidebarToggleDot.style.display = 'none';
        });
    }

    // 8. Landing Page Start button (Merge Cube)
    const startBtn = document.getElementById('initial-merge-btn');
    const startDot = document.querySelector('.landing-start-dot');
    if (startBtn && startDot) {
        startBtn.addEventListener('click', () => {
            startDot.style.display = 'none';
        });
    }

    // 8a. Category Dropdown Dot
    const dropdownTrigger = document.getElementById('dropdown-trigger');
    const dropdownDot = document.getElementById('dropdown-dot');
    if (dropdownTrigger && dropdownDot) {
        dropdownTrigger.addEventListener('click', () => {
            dropdownDot.style.display = 'none';
        });
    }

    // 8b. Difficulty Dots
    const diffMediumBtn = document.getElementById('diff-medium');
    const diffMediumDot = document.getElementById('diff-medium-dot');
    if (diffMediumBtn && diffMediumDot) {
        diffMediumBtn.addEventListener('click', () => {
            diffMediumDot.style.display = 'none';
        });
    }
    const diffHardBtn = document.getElementById('diff-hard');
    const diffHardDot = document.getElementById('diff-hard-dot');
    if (diffHardBtn && diffHardDot) {
        diffHardBtn.addEventListener('click', () => {
            diffHardDot.style.display = 'none';
        });
    }

    // 8c. Solve Time (Timer) Dot
    const timerSec = document.getElementById('timer-section');
    const solveTimeDot = document.getElementById('solve-time-dot');
    const dismissSolveTimeDot = () => {
        if (solveTimeDot) solveTimeDot.style.display = 'none';
    };
    if (timerSec) {
        timerSec.addEventListener('click', dismissSolveTimeDot);
    }
    window.addEventListener('keydown', (e) => {
        if (e.code === 'Space') {
            dismissSolveTimeDot();
        }
    });

    // 9. Scramble Buttons
    const scrambleBtn = document.getElementById('scramble-btn');
    const scrambleMobileBtn = document.getElementById('scramble-btn-mobile');
    const scrambleDot = document.getElementById('scramble-dot');
    const scrambleMobileDot = document.getElementById('scramble-mobile-dot');
    const dismissScrambleDots = () => {
        if (scrambleDot) scrambleDot.style.display = 'none';
        if (scrambleMobileDot) scrambleMobileDot.style.display = 'none';
    };
    if (scrambleBtn) scrambleBtn.addEventListener('click', dismissScrambleDots);
    if (scrambleMobileBtn) scrambleMobileBtn.addEventListener('click', dismissScrambleDots);

    // 10. Reset Buttons
    const resetBtn = document.getElementById('reset-btn');
    const resetMobileBtn = document.getElementById('reset-btn-mobile');
    const resetDot = document.getElementById('reset-dot');
    const resetMobileDot = document.getElementById('reset-mobile-dot');
    const dismissResetDots = () => {
        if (resetDot) resetDot.style.display = 'none';
        if (resetMobileDot) resetMobileDot.style.display = 'none';
    };
    if (resetBtn) resetBtn.addEventListener('click', dismissResetDots);
    if (resetMobileBtn) resetMobileBtn.addEventListener('click', dismissResetDots);
}

window.onload = init;

})(); // End IIFE Security Wrapper
