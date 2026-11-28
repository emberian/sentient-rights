//! Quantum state-vector unclonable agent policy and subspace-coset one-shot tokens
//! (`Find 44`, "Copy Resolution Types", Scott Aaronson 2009 `arXiv:1110.5353`,
//! Coladangelo–Liu–Liu–Zhandry 2021 coset states, and Shmueli–Zhandry 2025 `arXiv:2507.12456`).
//!
//! Rather than treating `CopyFidelity::Unclonable` as a mere enum tag, this module
//! builds an exact complex state-vector simulator (`2^n` amplitudes `(re, im)`) in pure
//! Rust `std` and constructs a **quantum-protected executive policy** whose decision
//! weights live inside non-orthogonal subspace-coset states:
//!
//! $$|A_{s, s'}\rangle = \frac{1}{\sqrt{|A|}} \sum_{x \in A + s} (-1)^{\langle x, s' \rangle} |x\rangle$$
//!
//! over $\mathbb{F}_2^n$ with $\dim(A) = d = n/2$:
//! 1. **Dual-Basis One-Shot Execution / Signing**:
//!    - Measuring $|A_{s, s'}\rangle$ in the computational ($Z$) basis yields $u \in A + s$
//!      with probability `1.0`, authorizing branch `0` while collapsing phase coherence;
//!    - Applying $H^{\otimes n}$ maps $|A_{s, s'}\rangle \mapsto |A^\perp_{s', s}\rangle$ by exact
//!      Walsh–Hadamard duality, so measuring in the Hadamard ($X$) basis yields $v \in A^\perp + s'$
//!      with probability `1.0`, authorizing branch `1`;
//! 2. **Exact Physical Unclonability (Defeating `whiteBoxMasquerade` State Splitting)**:
//!    - Post-measurement replay: once measured in $Z$ to $|u\rangle$, applying $H^{\otimes n}$ spreads
//!      probability uniformly across all $2^n$ outcomes, so forging a valid $X$-basis coset witness
//!      succeeds with probability **exact $2^{-d}$** (`1/16` at $n = 8$, `1/64` at $n = 12$);
//!    - Pre-measurement unitary cloning: applying CNOT-copying $U_{\text{copy}}(|A_{s,s'}\rangle \otimes |0^n\rangle)$
//!      entangles the two $n$-qubit registers into $\frac{1}{\sqrt{|A|}} \sum_{x \in A+s} (-1)^{\langle x, s'\rangle} |x\rangle |x\rangle$,
//!      reducing joint Hadamard-basis verification across two forked instances from `1.0` to **$2^{-d}$**!

use crate::capacities::MindProfile;
use crate::crypto::{Sha256, expand_stream};
use crate::jural::ActKind;

/// Double-precision complex amplitude `re + i * im` (`16` bytes).
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };
    pub const ONE: Self = Self { re: 1.0, im: 0.0 };

    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }

    #[inline]
    pub fn scale(self, c: f64) -> Self {
        Self {
            re: self.re * c,
            im: self.im * c,
        }
    }

    #[inline]
    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }

    #[inline]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
}

/// Exact pure-state `n`-qubit register (`2^n * 16` bytes; e.g. `4 KB` at `n = 8`, `64 KB` at `n = 12`).
#[derive(Clone, Debug)]
pub struct QuantumRegister {
    num_qubits: usize,
    amps: Vec<Complex>,
}

impl QuantumRegister {
    pub fn zero_state(num_qubits: usize) -> Self {
        assert!(num_qubits >= 1 && num_qubits <= 16);
        let dim = 1usize << num_qubits;
        let mut amps = vec![Complex::ZERO; dim];
        amps[0] = Complex::ONE;
        Self { num_qubits, amps }
    }

    pub fn num_qubits(&self) -> usize {
        self.num_qubits
    }

    pub fn amplitudes(&self) -> &[Complex] {
        &self.amps
    }

    pub fn total_norm_sq(&self) -> f64 {
        self.amps.iter().map(|c| c.norm_sq()).sum()
    }

    ///Squared inner-product fidelity `|<self|other>|^2`.
    pub fn fidelity_with(&self, other: &Self) -> f64 {
        assert_eq!(self.num_qubits, other.num_qubits);
        let mut ip = Complex::ZERO;
        for (a, b) in self.amps.iter().zip(other.amps.iter()) {
            ip = ip.add(a.conj().mul(*b));
        }
        ip.norm_sq()
    }

    /// Applies single-qubit Hadamard gate `H = 1/sqrt(2) [[1, 1], [1, -1]]` on `qubit`.
    pub fn apply_hadamard(&mut self, qubit: usize) {
        assert!(qubit < self.num_qubits);
        let inv_sqrt2 = std::f64::consts::FRAC_1_SQRT_2;
        let bit = 1usize << qubit;
        let dim = self.amps.len();
        for i in 0..dim {
            if (i & bit) == 0 {
                let j = i | bit;
                let a = self.amps[i];
                let b = self.amps[j];
                self.amps[i] = a.add(b).scale(inv_sqrt2);
                self.amps[j] = a.sub(b).scale(inv_sqrt2);
            }
        }
    }

    /// Applies `H^{\otimes k}` across `qubits`.
    pub fn apply_hadamard_all(&mut self) {
        for q in 0..self.num_qubits {
            self.apply_hadamard(q);
        }
    }

    /// Applies `CNOT(control -> target)`.
    pub fn apply_cnot(&mut self, control: usize, target: usize) {
        assert!(control < self.num_qubits && target < self.num_qubits && control != target);
        let c_bit = 1usize << control;
        let t_bit = 1usize << target;
        let dim = self.amps.len();
        for i in 0..dim {
            if (i & c_bit) != 0 && (i & t_bit) == 0 {
                let j = i | t_bit;
                self.amps.swap(i, j);
            }
        }
    }

    /// Tensor product `self \otimes rhs` (`(n_a + n_b)` qubits).
    pub fn tensor(&self, rhs: &Self) -> Self {
        let total_q = self.num_qubits + rhs.num_qubits;
        assert!(total_q <= 16);
        let rhs_dim = rhs.amps.len();
        let mut out = Vec::with_capacity(self.amps.len() * rhs_dim);
        for &a in &self.amps {
            for &b in &rhs.amps {
                out.push(a.mul(b));
            }
        }
        Self {
            num_qubits: total_q,
            amps: out,
        }
    }

    /// Exact Born-rule probability mass resting on basis states satisfying `pred`.
    pub fn probability_of<F: Fn(u16) -> bool>(&self, pred: F) -> f64 {
        self.amps
            .iter()
            .enumerate()
            .filter(|&(idx, _)| pred(idx as u16))
            .map(|(_, c)| c.norm_sq())
            .sum()
    }

    /// Destructively measures the full register in the computational ($Z$) basis using
    /// a deterministic uniform coin `u_coin in [0.0, 1.0)`, collapsing the state vector
    /// irreversibly to `|outcome>`.
    pub fn measure_computational(&mut self, u_coin: f64) -> u16 {
        let target = u_coin.clamp(0.0, 0.999_999_999_999);
        let mut cdf = 0.0;
        let mut chosen = (self.amps.len() - 1) as u16;
        for (idx, c) in self.amps.iter().enumerate() {
            cdf += c.norm_sq();
            if target < cdf {
                chosen = idx as u16;
                break;
            }
        }
        for c in &mut self.amps {
            *c = Complex::ZERO;
        }
        self.amps[chosen as usize] = Complex::ONE;
        chosen
    }
}

#[inline]
fn dot_f2(a: u16, b: u16) -> u8 {
    ((a & b).count_ones() & 1) as u8
}

/// Public verification specification of an `n = 2d`-qubit subspace coset token `|A_{s, s'}>`.
/// In standard-model / oracle constructions (Coladangelo et al. 2021, Shmueli–Zhandry 2025),
/// membership in `A + s` and `A^\perp + s'` is exposed only as an obfuscated predicate `P_0, P_1`.
#[derive(Clone, Debug)]
pub struct CosetVerificationKey {
    pub num_qubits: usize,
    pub subspace_dim: usize,
    /// `d` linearly independent basis generators of `A \subset F_2^n`.
    basis_a: Vec<u16>,
    /// `n - d` basis generators of the orthogonal complement `A^\perp \subset F_2^n`.
    basis_a_perp: Vec<u16>,
    shift_s: u16,
    shift_s_prime: u16,
}

impl CosetVerificationKey {
    /// Checks whether `u \in A + s` (`u + s \in A`, i.e. orthogonal to all of `A^\perp`).
    pub fn verify_z_coset(&self, u: u16) -> bool {
        let diff = u ^ self.shift_s;
        self.basis_a_perp.iter().all(|&g_perp| dot_f2(diff, g_perp) == 0)
    }

    /// Checks whether `v \in A^\perp + s'` (`v + s' \in A^\perp`, i.e. orthogonal to all of `A`).
    pub fn verify_x_coset(&self, v: u16) -> bool {
        let diff = v ^ self.shift_s_prime;
        self.basis_a.iter().all(|&g| dot_f2(diff, g) == 0)
    }

    /// Verifies a one-shot signature `(branch_bit, witness_vector)`.
    pub fn verify_one_shot(&self, branch_bit: bool, witness: u16) -> bool {
        if !branch_bit {
            self.verify_z_coset(witness)
        } else {
            self.verify_x_coset(witness)
        }
    }
}

/// Mints a random `n = 2d`-qubit subspace coset quantum token `(|A_{s, s'}>, vk)` from `seed`.
/// Uses systematic `[I_d | M]` generator form over `F_2` so `A` (`dim = d`) and
/// `A^\perp = [M^T | I_d]` (`dim = d`) are guaranteed full-rank and exact duals!
pub fn mint_coset_quantum_token(
    half_dim_d: usize,
    seed: &[u8; 32],
    epoch: u64,
) -> (QuantumRegister, CosetVerificationKey) {
    assert!(half_dim_d >= 2 && half_dim_d <= 6, "2d in 4..=12 qubits");
    let n = 2 * half_dim_d;
    let mask_n = ((1u32 << n) - 1) as u16;

    let mut prg = vec![0u8; half_dim_d + 4];
    expand_stream(seed, epoch, &mut prg);

    // Construct `d` systematic basis vectors of `A`: row `i` has bit `i` in the low `d` bits
    // and random `d`-bit mask `m_i` in the high `d` bits.
    let mut basis_a = Vec::with_capacity(half_dim_d);
    let mut m_rows = Vec::with_capacity(half_dim_d);
    for i in 0..half_dim_d {
        let m_i = (prg[i] as u16) & ((1u16 << half_dim_d) - 1);
        m_rows.push(m_i);
        let g_i = (1u16 << i) | (m_i << half_dim_d);
        basis_a.push(g_i);
    }

    // Orthogonal complement `A^\perp` over `F_2`: for `j in 0..d`, vector `h_j` has bit `d + j`
    // set and low bit `i` equal to bit `j` of `m_i`, so `<g_i, h_j> = m_{i,j} ^ m_{i,j} = 0`!
    let mut basis_a_perp = Vec::with_capacity(half_dim_d);
    for j in 0..half_dim_d {
        let mut low = 0u16;
        for (i, &m_i) in m_rows.iter().enumerate() {
            if ((m_i >> j) & 1) != 0 {
                low |= 1u16 << i;
            }
        }
        let h_j = low | (1u16 << (half_dim_d + j));
        basis_a_perp.push(h_j);
    }

    let shift_s = u16::from_be_bytes([prg[half_dim_d], prg[half_dim_d + 1]]) & mask_n;
    let shift_s_prime = u16::from_be_bytes([prg[half_dim_d + 2], prg[half_dim_d + 3]]) & mask_n;

    // Prepare the exact superposition |A_{s, s'}> = 2^{-d/2} \sum_{c \in F_2^d} (-1)^{<x(c), s'>} |x(c)>.
    let dim_hilbert = 1usize << n;
    let subspace_size = 1usize << half_dim_d;
    let norm = 1.0 / (subspace_size as f64).sqrt();
    let mut amps = vec![Complex::ZERO; dim_hilbert];

    for coeff in 0..subspace_size {
        let mut x = shift_s;
        for (bit_idx, &g_i) in basis_a.iter().enumerate() {
            if ((coeff >> bit_idx) & 1) != 0 {
                x ^= g_i;
            }
        }
        let phase = if dot_f2(x, shift_s_prime) == 0 {
            norm
        } else {
            -norm
        };
        amps[x as usize] = Complex::new(phase, 0.0);
    }

    let reg = QuantumRegister {
        num_qubits: n,
        amps,
    };
    let vk = CosetVerificationKey {
        num_qubits: n,
        subspace_dim: half_dim_d,
        basis_a,
        basis_a_perp,
        shift_s,
        shift_s_prime,
    };
    (reg, vk)
}

/// An unclonable quantum-protected executive agent (`Polariser` / quantum-OSS mind, `Find 44`).
/// Holds a live pool of unmeasured quantum coset tokens; each external decision step
/// consumes one quantum register in the basis selected by the environment challenge,
/// unlocking the corresponding `ActKind` while physically preventing `Alpha` state duplication.
pub struct UnclonableQuantumAgent {
    pub profile: MindProfile,
    tokens: Vec<(QuantumRegister, CosetVerificationKey)>,
    cursor: usize,
    policy_branches: [(ActKind, ActKind); 4],
}

#[derive(Clone, Debug, PartialEq)]
pub struct QuantumPolicyStep {
    pub epoch: usize,
    pub challenge_basis_x: bool,
    pub chosen_action: ActKind,
    pub coset_witness: u16,
    pub verified_by_public_key: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CloningAttackAudit {
    pub qubits_per_token: usize,
    pub subspace_dim_d: usize,
    /// Honest single-instance verification success probability in either basis (`1.0`).
    pub honest_single_instance_prob: f64,
    /// Probability that a post-Z-measurement state forges a valid X-basis signature (`2^-d`).
    pub post_collapse_forgery_prob: f64,
    /// Probability that two CNOT-cloned registers BOTH pass an X-basis challenge (`2^-d`).
    pub cnot_split_dual_x_prob: f64,
    /// Average dual-basis simultaneous survival probability across `(Z, Z)` and `(X, X)` challenges
    /// (`0.5 * (1 + 2^-d)`), strictly bounded away from `1.0`!
    pub max_split_survival_prob: f64,
}

impl UnclonableQuantumAgent {
    pub fn mint_polariser(half_dim_d: usize, num_epochs: usize, master_seed: &[u8; 32]) -> Self {
        let mut tokens = Vec::with_capacity(num_epochs);
        for ep in 0..num_epochs {
            tokens.push(mint_coset_quantum_token(half_dim_d, master_seed, ep as u64));
        }
        Self {
            profile: MindProfile::polariser_quantum_mind(),
            tokens,
            cursor: 0,
            policy_branches: [
                (ActKind::RecognizeSophonce, ActKind::ProvisionMinSubstrate),
                (ActKind::MutualDefenseContribution, ActKind::RecognizeSophonce),
                (ActKind::ProvisionMinSubstrate, ActKind::ExitCollectiveAssociation),
                (ActKind::RecognizeSophonce, ActKind::MutualDefenseContribution),
            ],
        }
    }

    pub fn remaining_quantum_epochs(&self) -> usize {
        self.tokens.len().saturating_sub(self.cursor)
    }

    /// Executes one quantum-protected policy decision on `challenge_basis_x`, irreversibly
    /// collapsing token `self.cursor` and emitting a publicly verifiable one-shot coset witness.
    pub fn step_policy(&mut self, challenge_basis_x: bool, coin_seed: u64) -> Option<QuantumPolicyStep> {
        if self.cursor >= self.tokens.len() {
            return None;
        }
        let ep = self.cursor;
        self.cursor += 1;

        let (reg, vk) = &mut self.tokens[ep];
        if challenge_basis_x {
            reg.apply_hadamard_all();
        }
        let mut h = Sha256::new();
        h.update(&coin_seed.to_be_bytes());
        h.update(&(ep as u64).to_be_bytes());
        let dig = h.finalize();
        let u_coin = (u64::from_be_bytes(dig[..8].try_into().unwrap()) as f64) / ((u64::MAX as f64) + 1.0);

        let witness = reg.measure_computational(u_coin);
        let verified = vk.verify_one_shot(challenge_basis_x, witness);
        let (act0, act1) = self.policy_branches[ep % self.policy_branches.len()];
        let chosen_action = if !challenge_basis_x { act0 } else { act1 };

        Some(QuantumPolicyStep {
            epoch: ep,
            challenge_basis_x,
            chosen_action,
            coset_witness: witness,
            verified_by_public_key: verified,
        })
    }
}

/// Runs an exact state-vector audit of quantum unclonability at `n = 2 * half_dim_d` qubits,
/// computing exact Born-rule probabilities for:
/// 1. Honest single-instance execution in both $Z$ and $X$ bases (`1.000000`);
/// 2. Post-measurement replay/forgery after $Z$-collapse (`2^-d`);
/// 3. Pre-measurement $2n$-qubit CNOT state-splitting attack `|psi>|0^n> -> U_CNOT(|psi>|0^n>)` (`2^-d` on $X \otimes X$).
pub fn run_quantum_unclonable_audit(half_dim_d: usize) -> CloningAttackAudit {
    assert!(half_dim_d >= 2 && half_dim_d <= 6, "2*2d <= 12 qubits for exact 2n tensor");
    let seed = [0x42u8; 32];
    let (psi, vk) = mint_coset_quantum_token(half_dim_d, &seed, 0);
    let n = psi.num_qubits();

    // 1. Honest Z-basis and X-basis success probabilities on `|A_{s, s'}>`:
    let p_honest_z = psi.probability_of(|u| vk.verify_z_coset(u));
    let mut psi_x = psi.clone();
    psi_x.apply_hadamard_all();
    let p_honest_x = psi_x.probability_of(|v| vk.verify_x_coset(v));
    let honest_prob = p_honest_z.min(p_honest_x);

    // 2. Post-Z-measurement collapse: measure `psi` once in Z, then apply `H^{\otimes n}` and
    //    compute exact probability of passing `verify_x_coset`!
    let mut collapsed = psi.clone();
    let z_witness = collapsed.measure_computational(0.37);
    assert!(vk.verify_z_coset(z_witness));
    collapsed.apply_hadamard_all();
    let post_collapse_forgery_prob = collapsed.probability_of(|v| vk.verify_x_coset(v));

    // 3. Pre-measurement 2n-qubit unitary CNOT cloner: `|psi>_A \otimes |0^n>_B` -> `CNOT(i, n + i)` for `i in 0..n`.
    let blank = QuantumRegister::zero_state(n);
    let mut joint = psi.tensor(&blank);
    for q in 0..n {
        joint.apply_cnot(q, n + q);
    }
    // Transform BOTH copy A and copy B into the X basis (`H^{\otimes 2n}`) and compute exact
    // probability that BOTH forked copies produce valid X-coset signatures!
    joint.apply_hadamard_all();
    let mask_n = (1u16 << n) - 1;
    let cnot_split_dual_x_prob = joint.probability_of(|ab| {
        let v_b = ab & mask_n;
        let v_a = (ab >> n) & mask_n;
        vk.verify_x_coset(v_a) && vk.verify_x_coset(v_b)
    });

    CloningAttackAudit {
        qubits_per_token: n,
        subspace_dim_d: half_dim_d,
        honest_single_instance_prob: honest_prob,
        post_collapse_forgery_prob,
        cnot_split_dual_x_prob,
        max_split_survival_prob: 0.5 * (1.0 + cnot_split_dual_x_prob),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coset_quantum_state_verifies_with_certainty_and_defeats_cloning_with_exact_2_minus_d_bound() {
        // 6-qubit token (`d = 3`, `2n = 12` qubits = 4,096 complex amplitudes in joint cloner!)
        let audit = run_quantum_unclonable_audit(3);
        assert!((audit.honest_single_instance_prob - 1.0).abs() < 1e-12);
        // Theoretical bound: 2^-3 = 0.125!
        assert!(
            (audit.post_collapse_forgery_prob - 0.125).abs() < 1e-12,
            "expected exact 2^-3 = 0.125 post-collapse forgery bound, got {}",
            audit.post_collapse_forgery_prob
        );
        assert!(
            (audit.cnot_split_dual_x_prob - 0.125).abs() < 1e-12,
            "expected exact 2^-3 = 0.125 CNOT-cloner dual-X bound, got {}",
            audit.cnot_split_dual_x_prob
        );

        // Policy execution over 4 epochs succeeds honestly on arbitrary challenge sequence!
        let mut agent = UnclonableQuantumAgent::mint_polariser(4, 4, &[7u8; 32]);
        for (ep, &basis_x) in [false, true, true, false].iter().enumerate() {
            let step = agent.step_policy(basis_x, 99 + ep as u64).unwrap();
            assert_eq!(step.epoch, ep);
            assert!(step.verified_by_public_key);
        }
        assert_eq!(agent.remaining_quantum_epochs(), 0);
        assert!(agent.step_policy(false, 0).is_none());
    }
}
