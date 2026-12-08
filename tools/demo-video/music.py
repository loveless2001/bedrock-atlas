import numpy as np, wave, sys
SR = 44100
DUR = 31.4
N = int(SR * DUR)
t = np.arange(N) / SR
rng = np.random.default_rng(7)
L = np.zeros(N); R = np.zeros(N)

def hz(n):  # midi -> hz
    return 440 * 2 ** ((n - 69) / 12)

def add(sig, start, pan=0.0, gain=1.0):
    i = int(start * SR)
    if i >= N: return
    sig = sig[: N - i]
    L[i:i + len(sig)] += sig * gain * np.sqrt((1 - pan) / 2)
    R[i:i + len(sig)] += sig * gain * np.sqrt((1 + pan) / 2)

def env(n, a, r):
    e = np.ones(n); na = min(n, int(a * SR)); nr = min(n, int(r * SR))
    e[:na] = np.sin(np.linspace(0, np.pi / 2, na)) ** 2
    e[n - nr:] *= np.cos(np.linspace(0, np.pi / 2, nr)) ** 2
    return e

def pad(notes, start, end, bright=1.0, gain=1.0):
    a, r = 1.6, 2.2
    n = int((end - start + r) * SR); tt = np.arange(n) / SR
    for k, m in enumerate(notes):
        f = hz(m); s = np.zeros(n)
        for det in (-0.35, 0.3):
            ff = f * (1 + det / 100)
            ph = rng.uniform(0, 6.28)
            for h in (1, 2, 3, 4, 5):
                s += np.sin(2 * np.pi * ff * h * tt + ph * h) / h ** (2.4 - 0.9 * bright)
        s *= 1 + 0.18 * np.sin(2 * np.pi * (0.11 + 0.03 * k) * tt + k)
        add(s * env(n, a, r), start, pan=(-0.6 + 1.2 * k / max(1, len(notes) - 1)), gain=gain * 0.05)

def bell(m, start, gain=1.0, dec=1.3, pan=0.0):
    n = int(dec * 4 * SR); tt = np.arange(n) / SR; f = hz(m)
    s = np.sin(2 * np.pi * f * tt) + 0.35 * np.sin(2 * np.pi * f * 2.76 * tt) * np.exp(-tt * 6) + 0.2 * np.sin(2 * np.pi * f * 2 * tt)
    s *= np.exp(-tt / dec * 2.2) * np.minimum(1, tt / 0.004)
    add(s, start, pan, gain * 0.09)

def noise(n, lo, hi):
    x = np.fft.rfft(rng.standard_normal(n)); f = np.fft.rfftfreq(n, 1 / SR)
    x[(f < lo) | (f > hi)] = 0
    y = np.fft.irfft(x, n); return y / np.max(np.abs(y))

# ---- harmony: question (Dm) -> digging (Bb) -> the brick is pulled (Gm, darker) -> held breath (A) -> light (D major)
pad([38, 45, 50, 53, 57], 0.0, 10.2, bright=0.5)
pad([34, 41, 46, 50, 53, 58], 10.2, 17.2, bright=0.6)
pad([31, 38, 43, 46, 50], 17.2, 22.3, bright=0.4, gain=1.1)
pad([33, 40, 45, 49, 52, 57], 22.3, 24.8, bright=0.8, gain=1.1)
pad([26, 38, 45, 50, 54, 57, 62, 66, 69], 24.8, DUR, bright=1.0, gain=1.25)

# ---- every touch on screen rings
bell(74, 4.3, pan=0.3)                       # choose the observer
bell(77, 7.0, 1.2, pan=-0.2); bell(81, 7.15, 0.8, pan=0.3); bell(84, 7.3, 0.6, pan=-0.4)   # the apple: the question opens
bell(70, 10.2, pan=0.2); bell(65, 10.4, 0.7, pan=-0.2)   # dig down
bell(77, 12.7, 0.9, pan=0.4)                 # all five layers
bell(74, 14.5, 0.6, pan=-0.4)
bell(79, 15.6, 0.9, pan=0.1)                 # the first turtle
for i, m in enumerate([82, 79, 75, 74, 70, 67, 63, 62]):        # the brick is pulled: things come loose, falling
    bell(m, 17.2 + i * 0.16, 0.75 - i * 0.05, dec=0.9, pan=(-1) ** i * 0.5)
bell(69, 19.9, 0.5); bell(76, 21.0, 0.6, pan=0.3); bell(69, 22.3, 0.8, pan=-0.3)

# whoosh on the scene change
n = int(1.6 * SR); w = noise(n, 300, 5000) * np.sin(np.linspace(0, np.pi, n)) ** 3
add(w, 10.1, -0.3, 0.05)
# low drop when the brick goes
n = int(2.4 * SR); tt = np.arange(n) / SR
drop = np.sin(2 * np.pi * np.cumsum(38 + 50 * np.exp(-tt * 2.2)) / SR) * np.exp(-tt * 1.5) * np.minimum(1, tt / 0.01)
add(drop, 17.2, 0, 0.5)
# riser into the light
n = int(2.5 * SR); tt = np.arange(n) / SR; up = (tt / 2.5) ** 2.5
add(noise(n, 800, 9000) * up, 22.3, 0.2, 0.11); add(noise(n, 800, 9000) * up, 22.3, -0.2, 0.11)
add(np.sin(2 * np.pi * np.cumsum(110 * 2 ** (tt / 2.5 * 2)) / SR) * up, 22.3, 0, 0.10)
# let there be light
n = int(4 * SR); tt = np.arange(n) / SR
add(np.sin(2 * np.pi * np.cumsum(36.7 + 40 * np.exp(-tt * 9)) / SR) * np.exp(-tt * 1.0) * np.minimum(1, tt / 0.005), 24.8, 0, 0.75)
add(noise(n, 1500, 14000) * np.exp(-tt * 2.2), 24.8, 0.3, 0.16); add(noise(n, 1500, 14000) * np.exp(-tt * 2.2), 24.8, -0.3, 0.16)
for i, m in enumerate([74, 78, 81, 86, 90, 93, 98]):
    bell(m, 24.8 + i * 0.11, 0.95 - i * 0.07, dec=2.4, pan=(-1) ** i * 0.6)
for i, m in enumerate([86, 81, 90, 78, 93, 86]):                # stars settling
    bell(m, 26.5 + i * 0.55, 0.32, dec=1.6, pan=(-1) ** i * 0.7)

# ---- space: a long hall
def reverb(x, seed):
    n = int(3.2 * SR); r2 = np.random.default_rng(seed)
    ir = r2.standard_normal(n) * np.exp(-np.arange(n) / SR * 2.1); ir[: int(0.012 * SR)] = 0
    m = 1 << int(np.ceil(np.log2(len(x) + n)))
    X = np.fft.rfft(x, m) * np.fft.rfft(ir, m); f = np.fft.rfftfreq(m, 1 / SR)
    X *= 1 / (1 + (f / 5200) ** 2)
    return np.fft.irfft(X, m)[: len(x)]
wl, wr = reverb(L, 1), reverb(R, 2)
wl *= 0.32 * np.max(np.abs(L)) / np.max(np.abs(wl)); wr *= 0.32 * np.max(np.abs(R)) / np.max(np.abs(wr))
L = L + wl; R = R + wr
g = np.ones(N); g[: SR] = np.linspace(0, 1, SR) ** 2
nf = int(2.6 * SR); g[-nf:] *= np.cos(np.linspace(0, np.pi / 2, nf)) ** 2
L *= g; R *= g
pk = max(np.max(np.abs(L)), np.max(np.abs(R)))
S = np.tanh(np.stack([L, R], 1) / pk * 1.5) / np.tanh(1.5) * 0.89
with wave.open(sys.argv[1], "wb") as f:
    f.setnchannels(2); f.setsampwidth(2); f.setframerate(SR)
    f.writeframes((S * 32767).astype("<i2").tobytes())
print("peak", pk, "rms", float(np.sqrt(np.mean(S ** 2))))
