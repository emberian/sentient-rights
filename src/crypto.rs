//! Pure-`std` cryptographic primitives used by lineage logs, anti-subsumption
//! heartbeats, backup shard sealing, and causal oracle commitments:
//! - FIPS 180-4 `SHA-256`
//! - RFC 2104 / 4231 `HMAC-SHA256`
//! - `GF(2^8)` Shamir `k`-of-`n` secret sharing (irreducible polynomial `x^8 + x^4 + x^3 + x + 1`, `0x11B`)

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Streaming FIPS 180-4 SHA-256 hasher (`112` bytes state).
#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub const fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K256[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                Self::compress(&mut self.state, &self.buf);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let block: &[u8; 64] = data[..64].try_into().unwrap();
            Self::compress(&mut self.state, block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            Self::compress(&mut self.state, &self.buf);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        Self::compress(&mut self.state, &self.buf);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize()
}

pub fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; 32] {
    let mut key_block = [0u8; 64];
    if key.len() > 64 {
        let hk = sha256(key);
        key_block[..32].copy_from_slice(&hk);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= key_block[i];
        opad[i] ^= key_block[i];
    }
    let mut inner = Sha256::new();
    inner.update(&ipad);
    inner.update(message);
    let inner_digest = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(&opad);
    outer.update(&inner_digest);
    outer.finalize()
}

pub fn hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

// -----------------------------------------------------------------------------
// GF(2^8) arithmetic and Shamir `k`-of-`n` secret sharing (irreducible 0x11B)
// -----------------------------------------------------------------------------

#[inline]
const fn gf256_add(a: u8, b: u8) -> u8 {
    a ^ b
}

const fn gf256_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    let mut i = 0;
    while i < 8 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
        i += 1;
    }
    p
}

const fn gf256_pow(mut base: u8, mut exp: u8) -> u8 {
    let mut res = 1u8;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = gf256_mul(res, base);
        }
        base = gf256_mul(base, base);
        exp >>= 1;
    }
    res
}

/// Multiplicative inverse in `GF(2^8)` via Fermat (`a^254`). Panics if `a == 0`.
const fn gf256_inv(a: u8) -> u8 {
    assert!(a != 0, "division by zero in GF(2^8)");
    gf256_pow(a, 254)
}

/// A single Shamir share `(x, y_bytes)` with `x in 1..=255`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShamirShare {
    pub x: u8,
    pub data: Vec<u8>,
}

/// Deterministic PRG stream from `(seed, domain)` via counter-mode SHA-256,
/// avoiding external RNG dependencies while remaining cryptographically strong
/// when keyed with secret entropy.
pub fn expand_stream(seed: &[u8; 32], counter: u64, out: &mut [u8]) {
    let mut offset = 0usize;
    let mut blk = 0u64;
    while offset < out.len() {
        let mut h = Sha256::new();
        h.update(seed);
        h.update(&counter.to_be_bytes());
        h.update(&blk.to_be_bytes());
        let digest = h.finalize();
        let take = (out.len() - offset).min(32);
        out[offset..offset + take].copy_from_slice(&digest[..take]);
        offset += take;
        blk += 1;
    }
}

/// Splits `secret` into `n` shares requiring any `k` (`1 <= k <= n <= 255`) to reconstruct.
pub fn shamir_split(secret: &[u8], k: u8, n: u8, entropy_seed: &[u8; 32]) -> Vec<ShamirShare> {
    assert!(k >= 1 && k <= n, "invalid Shamir threshold k={k}, n={n}");
    let mut shares: Vec<ShamirShare> = (1..=n)
        .map(|x| ShamirShare {
            x,
            data: Vec::with_capacity(secret.len()),
        })
        .collect();

    let mut coeffs = vec![0u8; (k - 1) as usize];
    for (byte_idx, &s0) in secret.iter().enumerate() {
        if k > 1 {
            expand_stream(entropy_seed, byte_idx as u64, &mut coeffs);
        }
        for share in &mut shares {
            // Horner evaluation of f(x) = s0 + c_1 x + ... + c_{k-1} x^{k-1}
            let mut y = 0u8;
            for &c in coeffs.iter().rev() {
                y = gf256_add(gf256_mul(y, share.x), c);
            }
            y = gf256_add(gf256_mul(y, share.x), s0);
            share.data.push(y);
        }
    }
    shares
}

/// Reconstructs `secret` from at least `k` distinct `ShamirShare`s via Lagrange interpolation at `x = 0`.
pub fn shamir_reconstruct(shares: &[ShamirShare]) -> Result<Vec<u8>, &'static str> {
    if shares.is_empty() {
        return Err("at least one share required");
    }
    let len = shares[0].data.len();
    for (i, s) in shares.iter().enumerate() {
        if s.x == 0 {
            return Err("share x-coordinate cannot be 0");
        }
        if s.data.len() != len {
            return Err("inconsistent share byte lengths");
        }
        for prev in &shares[..i] {
            if prev.x == s.x {
                return Err("duplicate share x-coordinate");
            }
        }
    }

    // Precompute Lagrange basis weights L_i(0) = prod_{j != i} x_j / (x_j + x_i) in GF(2^8).
    let mut weights = vec![1u8; shares.len()];
    for i in 0..shares.len() {
        let mut num = 1u8;
        let mut den = 1u8;
        for j in 0..shares.len() {
            if i != j {
                num = gf256_mul(num, shares[j].x);
                den = gf256_mul(den, gf256_add(shares[j].x, shares[i].x));
            }
        }
        weights[i] = gf256_mul(num, gf256_inv(den));
    }

    let mut out = vec![0u8; len];
    for byte_idx in 0..len {
        let mut acc = 0u8;
        for (i, share) in shares.iter().enumerate() {
            acc = gf256_add(acc, gf256_mul(share.data[byte_idx], weights[i]));
        }
        out[byte_idx] = acc;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_and_hmac_match_fips_and_rfc_vectors() {
        // FIPS 180-4 vector: "abc"
        assert_eq!(
            hex32(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        // Empty string
        assert_eq!(
            hex32(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        // Multi-block FIPS vector
        assert_eq!(
            hex32(&sha256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // RFC 4231 Test Case 2: key = "Jefe", data = "what do ya want for nothing?"
        assert_eq!(
            hex32(&hmac_sha256(b"Jefe", b"what do ya want for nothing?")),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
        );
    }

    #[test]
    fn shamir_3_of_5_reconstructs_on_any_quorum_and_hides_below_quorum() {
        let secret = b"mind-backup-epoch-42:alpha-cognitive-state-root";
        let seed = sha256(b"test-entropy-seed");
        let shares = shamir_split(secret, 3, 5, &seed);
        assert_eq!(shares.len(), 5);

        // Any 3 shares reconstruct the exact secret.
        for combo in [[0, 1, 2], [0, 2, 4], [1, 3, 4], [2, 3, 4]] {
            let subset = vec![
                shares[combo[0]].clone(),
                shares[combo[1]].clone(),
                shares[combo[2]].clone(),
            ];
            assert_eq!(shamir_reconstruct(&subset).unwrap(), secret);
        }

        // Only 2 shares fail to recover the secret.
        let under_quorum = vec![shares[0].clone(), shares[4].clone()];
        assert_ne!(shamir_reconstruct(&under_quorum).unwrap(), secret);
    }
}
