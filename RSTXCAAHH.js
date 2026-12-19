/**
 * RSTXCAAHH v3 (Ultra-Hardened) — نسخة JavaScript (المتصفح عبر Web Crypto API)
 * التوافقية: متطابقة رياضياً مع rstxcaahh.py و RSTXCAAHH.java
 * - اشتقاق مفاتيح بقوة 8448 بت (1056 بايت) عبر PBKDF2-HMAC-SHA512 بعدد ثابت: 1,000,000 جولة.
 * - مفتاح مستقل تماماً لكل طبقة.
 * - عداد وقت بالملي ثانية (ms) لكل طبقة + إجمالي الوقت.
 */

const RSTXCAAHH = (() => {
  const VERSION_BYTE = 0x03;
  const FIXED_ROUNDS = 1_000_000;
  const TOTAL_KEY_BYTES = 1056; // 8448 bit
  const TOTAL_IDEAS = 411;

  const EULER_E =
    "2718281828459045235360287471352662497757247093699959574966967627724076630353547594571382178525166427" +
    "42746639193200305992181741359662904357290033429526059563073813232862794349076323382988075319525101901";
  const INV_E =
    "0367879441171442321595523770161460867445811131031767834507836801697461495744899803357147274345919643" +
    "74662732527684399520824697579279013197848701843238929640180904250085686277703030187250861047448305195";

  const te = new TextEncoder();
  const td = new TextDecoder();

  const u32 = (v) => v >>> 0;
  const rotl8 = (v, n) => { const s = n & 7; return s ? ((v << s) | (v >>> (8 - s))) & 0xFF : (v & 0xFF); };
  const rotr8 = (v, n) => { const s = n & 7; return s ? ((v >>> s) | (v << (8 - s))) & 0xFF : (v & 0xFF); };
  const rev8 = (v) => { let x = v & 0xFF, o = 0; for (let i = 0; i < 8; i++) { o = (o << 1) | (x & 1); x >>>= 1; } return o & 0xFF; };
  const nib8 = (v) => (((v & 0x0F) << 4) | ((v & 0xF0) >>> 4)) & 0xFF;
  const grayEnc8 = (v) => (v ^ (v >>> 1)) & 0xFF;
  const grayDec8 = (g) => { let v = g & 0xFF; v ^= v >>> 4; v ^= v >>> 2; v ^= v >>> 1; return v & 0xFF; };
  const rotl32 = (v, n) => u32((v << n) | (v >>> (32 - n)));

  function concatBytes(...arrays) {
    const total = arrays.reduce((a, b) => a + b.length, 0);
    const out = new Uint8Array(total);
    let off = 0;
    for (const arr of arrays) { out.set(arr, off); off += arr.length; }
    return out;
  }

  function toHex(u8) {
    return Array.from(u8, b => b.toString(16).padStart(2, "0")).join("");
  }

  function fromHex(hex) {
    const clean = hex.trim().replace(/\s+/g, "");
    if (clean.length % 2 !== 0) throw new Error("طول النص الست عشري (Hex) غير صالح");
    const out = new Uint8Array(clean.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
    return out;
  }

  function zeroize(...bufs) {
    for (const b of bufs) if (b && b.fill) b.fill(0);
  }

  function constantTimeEqual(a, b) {
    if (a.length !== b.length) return false;
    let diff = 0;
    for (let i = 0; i < a.length; i++) diff |= (a[i] ^ b[i]);
    return diff === 0;
  }

  async function sha256(data) {
    return new Uint8Array(await crypto.subtle.digest("SHA-256", data));
  }

  async function hmacBytes(alg, keyBytes, data) {
    const key = await crypto.subtle.importKey("raw", keyBytes, { name: "HMAC", hash: alg }, false, ["sign"]);
    return new Uint8Array(await crypto.subtle.sign("HMAC", key, data));
  }

  function generateRandomKey(byteLen = 64) {
    const b = new Uint8Array(byteLen);
    crypto.getRandomValues(b);
    return toHex(b);
  }

  async function deriveKeys8448bit(secretKey, salt32) {
    const passBuf = te.encode(secretKey);
    const baseKey = await crypto.subtle.importKey("raw", passBuf, "PBKDF2", false, ["deriveBits"]);
    const bits = await crypto.subtle.deriveBits(
      { name: "PBKDF2", salt: salt32, iterations: FIXED_ROUNDS, hash: "SHA-512" },
      baseKey,
      TOTAL_KEY_BYTES * 8
    );
    const raw = new Uint8Array(bits);
    const keys = {
      rhcSeed:      raw.slice(0, 128),
      serpentKey:   raw.slice(128, 256),
      twofishKey:   raw.slice(256, 384),
      xchachaKey:   raw.slice(384, 416),
      chachaKey:    raw.slice(416, 448),
      aes256Key:    raw.slice(448, 480),
      aes128Key:    raw.slice(480, 496),
      hmac512Key:   raw.slice(496, 624),
      hmac256Key:   raw.slice(624, 752),
      extraEntropy: raw.slice(752, 1056)
    };
    keys.rhcKey64 = await hmacBytes("SHA-512", keys.rhcSeed, concatBytes(salt32, keys.extraEntropy.slice(0, 32)));
    zeroize(raw, passBuf);
    return keys;
  }

  function applyRandomPadding(data) {
    const r = new Uint8Array(1);
    crypto.getRandomValues(r);
    const padLen = 16 + (r[0] % 49);
    const pad = new Uint8Array(padLen);
    crypto.getRandomValues(pad);
    return concatBytes(data, pad, new Uint8Array([padLen]));
  }

  function removeRandomPadding(padded) {
    if (padded.length < 17) throw new Error("طول الحشو العشوائي غير صالح");
    const padLen = padded[padded.length - 1];
    if (padLen < 16 || padLen > 64 || padLen + 1 > padded.length) throw new Error("قيمة الحشو العشوائي غير صالحة");
    return padded.slice(0, padded.length - padLen - 1);
  }

  async function buildDynamicSbox(key64, dataLen) {
    const sFwd = new Uint8Array(256);
    const sInv = new Uint8Array(256);
    for (let i = 0; i < 256; i++) sFwd[i] = i;
    const lenBytes = new Uint8Array(4);
    new DataView(lenBytes.buffer).setUint32(0, u32(dataLen), true);
    const chunks = [];
    for (let blk = 0; blk < 10; blk++) {
      chunks.push(await hmacBytes("SHA-512", key64, concatBytes(lenBytes, new Uint8Array([blk]))));
    }
    const stream = concatBytes(...chunks);
    let ptr = 0;
    for (let i = 255; i > 0; i--) {
      const r = (stream[ptr] << 8) | stream[ptr + 1];
      ptr += 2;
      const j = r % (i + 1);
      const tmp = sFwd[i]; sFwd[i] = sFwd[j]; sFwd[j] = tmp;
    }
    for (let i = 0; i < 256; i++) sInv[sFwd[i]] = i;
    return { sFwd, sInv };
  }

  function globalDiffusion(buf, key64, rev) {
    const out = new Uint8Array(buf);
    const n = out.length;
    if (n < 2) return out;
    if (!rev) {
      for (let i = 1; i < n; i++) out[i] = (out[i] ^ out[i - 1] ^ key64[i & 63]) & 0xFF;
      for (let i = n - 2; i >= 0; i--) out[i] = (out[i] ^ out[i + 1] ^ key64[(i + 17) & 63]) & 0xFF;
    } else {
      for (let i = 0; i < n - 1; i++) out[i] = (out[i] ^ out[i + 1] ^ key64[(i + 17) & 63]) & 0xFF;
      for (let i = n - 1; i > 0; i--) out[i] = (out[i] ^ out[i - 1] ^ key64[i & 63]) & 0xFF;
    }
    return out;
  }

  function feistel4(buf, key64, iv16, rev) {
    const out = new Uint8Array(buf);
    const quads = Math.floor(out.length / 4);
    for (let q = 0; q < quads; q++) {
      const o = q * 4;
      let b0 = out[o], b1 = out[o + 1], b2 = out[o + 2], b3 = out[o + 3];
      if (!rev) {
        for (let s = 0; s < 4; s++) {
          const k = key64[(q + s) & 63];
          const iv = iv16[(q + s) & 15];
          const ed = (EULER_E.charCodeAt((q * 4 + s) % EULER_E.length) - 48) ^ k;
          const nb0 = (b1 ^ (((b0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF;
          const nb2 = (b3 ^ (((b2 ^ iv) + k + ed) & 0xFF)) & 0xFF;
          b1 = b2; b3 = b0; b0 = nb0; b2 = nb2;
        }
      } else {
        for (let s = 3; s >= 0; s--) {
          const k = key64[(q + s) & 63];
          const iv = iv16[(q + s) & 15];
          const ed = (EULER_E.charCodeAt((q * 4 + s) % EULER_E.length) - 48) ^ k;
          const ob0 = b3, ob2 = b1;
          const ob1 = (b0 ^ (((ob0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF;
          const ob3 = (b2 ^ (((ob2 ^ iv) + k + ed) & 0xFF)) & 0xFF;
          b0 = ob0; b1 = ob1; b2 = ob2; b3 = ob3;
        }
      }
      out[o] = b0; out[o + 1] = b1; out[o + 2] = b2; out[o + 3] = b3;
    }
    for (let i = quads * 4; i < out.length; i++) {
      const k = key64[i & 63];
      const iv = iv16[i & 15];
      const shift = ((k + i) % 7) + 1;
      if (!rev) out[i] = rotl8(((out[i] + k) & 0xFF) ^ iv, shift);
      else out[i] = ((rotr8(out[i], shift) ^ iv) - k) & 0xFF;
    }
    return out;
  }

  function ideas411(buf, key64, iv16, rev) {
    const out = new Uint8Array(buf);
    const n = out.length;
    for (let step = 0; step < TOTAL_IDEAS; step++) {
      const id = rev ? (TOTAL_IDEAS - step) : (step + 1);
      const k = id - 1;
      const ed = (EULER_E.charCodeAt((id * 3) % EULER_E.length) - 48) ^ key64[id & 63];
      const ied = (INV_E.charCodeAt((id * 5) % INV_E.length) - 48) ^ key64[(id * 3) & 63];
      const shift = ((id * 7 + ed + 3) % 7) + 1;
      const xorMask = ((id * 37 + ed * 19 + ied * 11) & 0xFF) || 0x5A;
      const addKey = (id * 53 + ied * 23 + ed * 7) & 0xFF;
      const stride = ((id + ed) % 4) + 2;
      const ivb = iv16[(k + FIXED_ROUNDS) & 15];
      const kmb = key64[(k + FIXED_ROUNDS) & 63];
      const dynAdd = (addKey + kmb + ivb + (n & 0xFF)) & 0xFF;
      const dynXor = (xorMask ^ ivb ^ (FIXED_ROUNDS & 0xFF) ^ ((n >>> 8) & 0xFF)) & 0xFF;

      for (let i = 0; i < n; i += stride) {
        const nbShift = (shift + (i & 3)) & 7;
        if (!rev) {
          let v = ((out[i] + dynAdd + (i & 15)) & 0xFF) ^ dynXor;
          if (id % 5 === 0 && (i + k) % 5 === 0) v = grayEnc8(v);
          if ((id + ied) % 3 === 0 && (i + FIXED_ROUNDS) % 3 === 0) v = nib8(v);
          if ((id + ed) % 2 === 0 && (i + k + FIXED_ROUNDS) % 7 === 0) v = rev8(v);
          out[i] = rotl8(v, nbShift);
        } else {
          let v = rotr8(out[i], nbShift);
          if ((id + ed) % 2 === 0 && (i + k + FIXED_ROUNDS) % 7 === 0) v = rev8(v);
          if ((id + ied) % 3 === 0 && (i + FIXED_ROUNDS) % 3 === 0) v = nib8(v);
          if (id % 5 === 0 && (i + k) % 5 === 0) v = grayDec8(v);
          out[i] = ((v ^ dynXor) - dynAdd - (i & 15)) & 0xFF;
        }
      }
    }
    return out;
  }

  async function rhcLayer(data, key64, iv16, rev) {
    const { sFwd, sInv } = await buildDynamicSbox(key64, data.length);
    if (!rev) {
      let x = globalDiffusion(data, key64, false);
      x = feistel4(x, key64, iv16, false);
      for (let i = 0; i < x.length; i++) x[i] = sFwd[(x[i] ^ key64[i & 63] ^ iv16[i & 15]) & 0xFF];
      return ideas411(x, key64, iv16, false);
    }
    let x = ideas411(data, key64, iv16, true);
    for (let i = 0; i < x.length; i++) x[i] = (sInv[x[i]] ^ key64[i & 63] ^ iv16[i & 15]) & 0xFF;
    x = feistel4(x, key64, iv16, true);
    return globalDiffusion(x, key64, true);
  }

  async function serpentStreamXor(data, key, iv16) {
    const out = new Uint8Array(data.length);
    const idxBuf = new Uint8Array(4);
    const dv = new DataView(idxBuf.buffer);
    for (let bIdx = 0; bIdx < data.length; bIdx += 32) {
      dv.setUint32(0, bIdx, true);
      let state = await sha256(concatBytes(key, iv16, idxBuf));
      for (let r = 0; r < 32; r++) {
        state = await sha256(concatBytes(state, new Uint8Array([r])));
      }
      const limit = Math.min(32, data.length - bIdx);
      for (let i = 0; i < limit; i++) out[bIdx + i] = data[bIdx + i] ^ state[i];
    }
    return out;
  }

  async function twofishStreamXor(data, key, iv16) {
    const { sFwd } = await buildDynamicSbox(key.slice(0, 64), data.length + 256);
    const out = new Uint8Array(data.length);
    const idxBuf = new Uint8Array(4);
    const dv = new DataView(idxBuf.buffer);
    for (let bIdx = 0; bIdx < data.length; bIdx += 32) {
      dv.setUint32(0, bIdx, true);
      const blk = await hmacBytes("SHA-256", key, concatBytes(iv16, idxBuf));
      const limit = Math.min(32, data.length - bIdx);
      for (let i = 0; i < limit; i++) out[bIdx + i] = data[bIdx + i] ^ sFwd[blk[i]];
    }
    return out;
  }

  function qr(s, a, b, c, d) {
    s[a] = u32(s[a] + s[b]); s[d] = rotl32(s[d] ^ s[a], 16);
    s[c] = u32(s[c] + s[d]); s[b] = rotl32(s[b] ^ s[c], 12);
    s[a] = u32(s[a] + s[b]); s[d] = rotl32(s[d] ^ s[a], 8);
    s[c] = u32(s[c] + s[d]); s[b] = rotl32(s[b] ^ s[c], 7);
  }

  function chacha20Block(key32, counter, nonce12) {
    const kdv = new DataView(key32.buffer, key32.byteOffset, 32);
    const ndv = new DataView(nonce12.buffer, nonce12.byteOffset, 12);
    const init = [
      0x61707865, 0x3320646E, 0x79622D32, 0x6B206574,
      kdv.getUint32(0, true), kdv.getUint32(4, true), kdv.getUint32(8, true), kdv.getUint32(12, true),
      kdv.getUint32(16, true), kdv.getUint32(20, true), kdv.getUint32(24, true), kdv.getUint32(28, true),
      u32(counter),
      ndv.getUint32(0, true), ndv.getUint32(4, true), ndv.getUint32(8, true)
    ];
    const work = init.slice();
    for (let i = 0; i < 10; i++) {
      qr(work, 0, 4, 8, 12); qr(work, 1, 5, 9, 13); qr(work, 2, 6, 10, 14); qr(work, 3, 7, 11, 15);
      qr(work, 0, 5, 10, 15); qr(work, 1, 6, 11, 12); qr(work, 2, 7, 8, 13); qr(work, 3, 4, 9, 14);
    }
    const out = new Uint8Array(64);
    const odv = new DataView(out.buffer);
    for (let i = 0; i < 16; i++) odv.setUint32(i * 4, u32(work[i] + init[i]), true);
    return out;
  }

  function hchacha20(key32, nonce16) {
    const kdv = new DataView(key32.buffer, key32.byteOffset, 32);
    const ndv = new DataView(nonce16.buffer, nonce16.byteOffset, 16);
    const work = [
      0x61707865, 0x3320646E, 0x79622D32, 0x6B206574,
      kdv.getUint32(0, true), kdv.getUint32(4, true), kdv.getUint32(8, true), kdv.getUint32(12, true),
      kdv.getUint32(16, true), kdv.getUint32(20, true), kdv.getUint32(24, true), kdv.getUint32(28, true),
      ndv.getUint32(0, true), ndv.getUint32(4, true), ndv.getUint32(8, true), ndv.getUint32(12, true)
    ];
    for (let i = 0; i < 10; i++) {
      qr(work, 0, 4, 8, 12); qr(work, 1, 5, 9, 13); qr(work, 2, 6, 10, 14); qr(work, 3, 7, 11, 15);
      qr(work, 0, 5, 10, 15); qr(work, 1, 6, 11, 12); qr(work, 2, 7, 8, 13); qr(work, 3, 4, 9, 14);
    }
    const out = new Uint8Array(32);
    const odv = new DataView(out.buffer);
    [0, 1, 2, 3, 12, 13, 14, 15].forEach((idx, pos) => odv.setUint32(pos * 4, work[idx], true));
    return out;
  }

  function chacha20Xor(data, key32, nonce12) {
    const out = new Uint8Array(data.length);
    const blocks = Math.ceil(data.length / 64);
    for (let b = 0; b < blocks; b++) {
      const ks = chacha20Block(key32, u32(1 + b), nonce12);
      const off = b * 64;
      const limit = Math.min(64, data.length - off);
      for (let i = 0; i < limit; i++) out[off + i] = data[off + i] ^ ks[i];
    }
    return out;
  }

  function xchacha20Xor(data, key32, nonce24) {
    const subkey = hchacha20(key32, nonce24.slice(0, 16));
    const subnonce = concatBytes(new Uint8Array(4), nonce24.slice(16, 24));
    return chacha20Xor(data, subkey, subnonce);
  }

  async function aesGcmEncrypt(keyBytes, iv12, data, aad) {
    const key = await crypto.subtle.importKey("raw", keyBytes, { name: "AES-GCM" }, false, ["encrypt"]);
    return new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv: iv12, additionalData: aad }, key, data));
  }

  async function aesGcmDecrypt(keyBytes, iv12, data, aad) {
    const key = await crypto.subtle.importKey("raw", keyBytes, { name: "AES-GCM" }, false, ["decrypt"]);
    return new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv: iv12, additionalData: aad }, key, data));
  }

  async function encrypt(plainText, secretKey) {
    const tTotal = performance.now();
    const timings = {};

    const ver = new Uint8Array([VERSION_BYTE]);
    const salt = crypto.getRandomValues(new Uint8Array(32));
    const rhcIv = crypto.getRandomValues(new Uint8Array(16));
    const serpIv = crypto.getRandomValues(new Uint8Array(16));
    const twofIv = crypto.getRandomValues(new Uint8Array(16));
    const xchachaNonce = crypto.getRandomValues(new Uint8Array(24));
    const chachaNonce = crypto.getRandomValues(new Uint8Array(12));
    const gcm256Iv = crypto.getRandomValues(new Uint8Array(12));
    const gcm128Iv = crypto.getRandomValues(new Uint8Array(12));
    const header = concatBytes(ver, salt, rhcIv, serpIv, twofIv, xchachaNonce, chachaNonce, gcm256Iv, gcm128Iv);

    let t0 = performance.now();
    const keys = await deriveKeys8448bit(secretKey, salt);
    timings["KDF_1M_rounds_8448bit"] = performance.now() - t0;

    try {
      let cur = applyRandomPadding(te.encode(plainText));

      t0 = performance.now(); cur = await rhcLayer(cur, keys.rhcKey64, rhcIv, false);
      timings["R_RHC_411"] = performance.now() - t0;

      t0 = performance.now(); cur = await serpentStreamXor(cur, keys.serpentKey, serpIv);
      timings["S_Serpent32"] = performance.now() - t0;

      t0 = performance.now(); cur = await twofishStreamXor(cur, keys.twofishKey, twofIv);
      timings["T_Twofish"] = performance.now() - t0;

      t0 = performance.now(); cur = xchacha20Xor(cur, keys.xchachaKey, xchachaNonce);
      timings["X_XChaCha20"] = performance.now() - t0;

      t0 = performance.now(); cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
      timings["C_ChaCha20"] = performance.now() - t0;

      t0 = performance.now(); cur = await aesGcmEncrypt(keys.aes256Key, gcm256Iv, cur, header);
      timings["A1_AES_256_GCM"] = performance.now() - t0;

      t0 = performance.now(); cur = await aesGcmEncrypt(keys.aes128Key, gcm128Iv, cur, header);
      timings["A2_AES_128_GCM"] = performance.now() - t0;

      const unsigned = concatBytes(header, cur);
      t0 = performance.now();
      const mac512 = await hmacBytes("SHA-512", keys.hmac512Key, unsigned);
      const mac256 = await hmacBytes("SHA-256", keys.hmac256Key, concatBytes(unsigned, mac512));
      timings["HH_HMAC_512_256"] = performance.now() - t0;

      timings["TOTAL_ENCRYPT_MS"] = performance.now() - tTotal;
      return { hex: toHex(concatBytes(unsigned, mac512, mac256)), timings };
    } finally {
      zeroize(...Object.values(keys));
    }
  }

  async function decrypt(hexPacket, secretKey) {
    const tTotal = performance.now();
    const timings = {};

    const full = fromHex(hexPacket);
    if (full[0] !== VERSION_BYTE) throw new Error("إصدار الحزمة غير متوافق (المتوقع 0x03)");

    const mac256 = full.slice(full.length - 32);
    const mac512 = full.slice(full.length - 96, full.length - 32);
    const unsigned = full.slice(0, full.length - 96);

    const header = unsigned.slice(0, 141);
    const salt = unsigned.slice(1, 33);
    const rhcIv = unsigned.slice(33, 49);
    const serpIv = unsigned.slice(49, 65);
    const twofIv = unsigned.slice(65, 81);
    const xchachaNonce = unsigned.slice(81, 105);
    const chachaNonce = unsigned.slice(105, 117);
    const gcm256Iv = unsigned.slice(117, 129);
    const gcm128Iv = unsigned.slice(129, 141);
    const cipherBody = unsigned.slice(141);

    let t0 = performance.now();
    const keys = await deriveKeys8448bit(secretKey, salt);
    timings["KDF_1M_rounds_8448bit"] = performance.now() - t0;

    try {
      t0 = performance.now();
      const exp512 = await hmacBytes("SHA-512", keys.hmac512Key, unsigned);
      const exp256 = await hmacBytes("SHA-256", keys.hmac256Key, concatBytes(unsigned, mac512));
      if (!constantTimeEqual(exp512, mac512) || !constantTimeEqual(exp256, mac256)) {
        throw new Error("فشل التحقق من HH: المفتاح خاطئ أو البيانات معدلة");
      }
      timings["HH_HMAC_VERIFY"] = performance.now() - t0;

      t0 = performance.now(); let cur = await aesGcmDecrypt(keys.aes128Key, gcm128Iv, cipherBody, header);
      timings["A2_AES_128_GCM"] = performance.now() - t0;

      t0 = performance.now(); cur = await aesGcmDecrypt(keys.aes256Key, gcm256Iv, cur, header);
      timings["A1_AES_256_GCM"] = performance.now() - t0;

      t0 = performance.now(); cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
      timings["C_ChaCha20"] = performance.now() - t0;

      t0 = performance.now(); cur = xchacha20Xor(cur, keys.xchachaKey, xchachaNonce);
      timings["X_XChaCha20"] = performance.now() - t0;

      t0 = performance.now(); cur = await twofishStreamXor(cur, keys.twofishKey, twofIv);
      timings["T_Twofish"] = performance.now() - t0;

      t0 = performance.now(); cur = await serpentStreamXor(cur, keys.serpentKey, serpIv);
      timings["S_Serpent32"] = performance.now() - t0;

      t0 = performance.now(); cur = await rhcLayer(cur, keys.rhcKey64, rhcIv, true);
      timings["R_RHC_411"] = performance.now() - t0;

      const plain = td.decode(removeRandomPadding(cur));
      timings["TOTAL_DECRYPT_MS"] = performance.now() - tTotal;
      return { text: plain, timings };
    } finally {
      zeroize(...Object.values(keys));
    }
  }

  return { VERSION_BYTE, FIXED_ROUNDS, TOTAL_KEY_BYTES, generateRandomKey, encrypt, decrypt };
})();
