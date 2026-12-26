module

public import AndersonEdge.Cuts.Operator
public import AndersonEdge.Form.Lattice
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The operator on a square in the Fourier basis

The objects of §73.1 and §73.2 [tube:sec]: the operator `K` on a periodic square of side `n`, its
high and low modes, the random variable `B` of Lemma 32 [tube:elim], the matrix of the low modes,
the cutoffs and the bad event. Vectors in the Fourier basis are functions of the frequency.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace AndersonEdge

variable {n : ℕ} [NeZero n]

/-! ### The Fourier basis -/

/-- The unitary Fourier transform of counting vectors, §73.1 [tube:fourier]. -/
def tubeHat (f : Site n → ℂ) (p : Site n) : ℂ := n * gridHat f p

/-- The inverse of the unitary Fourier transform, §73.1 [tube:fourier]. -/
def tubeInv (f : Site n → ℂ) (x : Site n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ p, f p * Anderson2D.Fourier.phase n p x

/-- The coefficients of the multiplier `ξ = -n V`, of variance one, §73.1 [tube:fourier]. -/
def tubeXi (V : Site n → ℝ) (p : Site n) : ℂ := gridHat (fun x => ((-(n * V x) : ℝ) : ℂ)) p

variable (n) in
/-- `c_n = Σ_{p ≠ 0} a(p)⁻¹`, §73.1 [tube:fourier]; the term at zero is the inverse of zero. -/
def tubeConst : ℝ := ∑ p : Site n, (gridSymbol p)⁻¹

/-- The norm `H^t` with the weight `⟨p⟩^t`, §73.1 [tube:fourier]. -/
def tubeSob (t : ℝ) (f : Site n → ℂ) : ℝ := Real.sqrt (∑ p, (1 + freqSq p) ^ t * ‖f p‖ ^ 2)

/-- The index `j` of the band `2^j ≤ max(1, |p|_∞) < 2^{j+1}` of `p`, §73.1 [tube:fourier]. -/
def tubeBand (p : Site n) : ℕ := Nat.log 2 (lattice_shell p)

/-! ### The operator and its factorization -/

/-- `K = A_n + b ξ + b² c_n` in the Fourier basis, §73.1 [tube:fourier]. -/
def tubeOp (b : ℝ) (V : Site n → ℝ) : Matrix (Site n) (Site n) ℂ :=
  Matrix.diagonal (fun p => ((gridSymbol p + b ^ 2 * tubeConst n : ℝ) : ℂ)) +
    Matrix.of fun p q => (b : ℂ) * tubeXi V (p - q)

/-- `C₁ = Σ_j Π_j ξ Π_{≤ j-3}`, §73.1 [tube:fourier]. -/
def tubeRaise (V : Site n → ℝ) : Matrix (Site n) (Site n) ℂ :=
  Matrix.of fun p q => if tubeBand q + 3 ≤ tubeBand p then tubeXi V (p - q) else 0

/-- `J = ξ - C₁ - C₁*`, §73.1 [tube:fourier]. -/
def tubeNear (V : Site n → ℝ) : Matrix (Site n) (Site n) ℂ :=
  Matrix.of (fun p q => tubeXi V (p - q)) - tubeRaise V - (tubeRaise V).conjTranspose

variable (n) in
/-- `D⁻¹ = (1 + A_n)⁻¹`, §73.1 [tube:fourier]. -/
def tubeInvD : Matrix (Site n) (Site n) ℂ :=
  Matrix.diagonal fun p => (((1 + gridSymbol p)⁻¹ : ℝ) : ℂ)

/-- `T = 1 + b D⁻¹ C₁`, §73.1 [tube:fourier]. -/
def tubeTri (b : ℝ) (V : Site n → ℝ) : Matrix (Site n) (Site n) ℂ :=
  1 + (b : ℂ) • (tubeInvD n * tubeRaise V)

/-! ### The low modes -/

/-- The projection `P` to `|p|_∞ < N`, §73.1 [tube:fourier]. -/
def tubeCut (N : ℕ) (f : Site n → ℂ) (p : Site n) : ℂ := if lattice_shell p < N then f p else 0

/-- The mean of `(C₁* P' D⁻¹ C₁)_{pp}`: the sum of `(1 + a(q))⁻¹` over the allowed high bands,
§73.1 [tube:fourier]. -/
def tubeMean (N : ℕ) (p : Site n) : ℝ :=
  ∑ q : Site n, if N ≤ lattice_shell q ∧ tubeBand p + 3 ≤ tubeBand q then (1 + gridSymbol q)⁻¹
    else 0

/-- `d_p = c_n - (E C₁* P' D⁻¹ C₁)_{pp}`, §73.1 [tube:fourier]. -/
def tubeDiag (N : ℕ) (p : Site n) : ℝ := tubeConst n - tubeMean N p

/-- `F = P A_n P + b V_N + b² diag(d_p)` on the low modes, extended by zero, §73.1
[tube:fourier]. -/
def tubeLow (N : ℕ) (b : ℝ) (V : Site n → ℝ) : Matrix (Site n) (Site n) ℂ :=
  Matrix.of fun p q => if lattice_shell p < N ∧ lattice_shell q < N then
    (if p = q then ((gridSymbol p + b ^ 2 * tubeDiag N p : ℝ) : ℂ) else 0) +
      (b : ℂ) * tubeXi V (p - q) else 0

/-- The centred matrix `C₁* P' D⁻¹ C₁ - E C₁* P' D⁻¹ C₁`, proof of Lemma 32 [tube:elim]; with
`N = 0` it is `Z`. -/
def tubeQuad (N : ℕ) (V : Site n → ℝ) : Matrix (Site n) (Site n) ℂ :=
  Matrix.of fun p p' => (∑ q, if N ≤ lattice_shell q then star (tubeRaise V q p) *
      (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * tubeRaise V q p' else 0) -
    if p = p' then (tubeMean N p : ℂ) else 0

/-! ### The random variable of Lemma 32 -/

/-- The modulus at `x` of `ξ` truncated to `|p|_∞ ≤ 8 · 2^j`, proof of Lemma 32 [tube:elim]. -/
def tubeTrunc (j : ℕ) (V : Site n → ℝ) (x : Site n) : ℝ :=
  ‖∑ p, (if lattice_shell p ≤ 8 * 2 ^ j then tubeXi V p else 0) * Anderson2D.Fourier.phase n p x‖

/-- The supremum `B₁` of the truncated multipliers divided by `(1 + j) 2^j`, proof of Lemma 32
[tube:elim]. -/
def tubeSupOne (V : Site n → ℝ) : ℝ :=
  ⨆ i : Fin (Nat.log 2 n + 1) × Site n, tubeTrunc i.1 V i.2 / ((1 + (i.1 : ℝ)) * 2 ^ (i.1 : ℕ))

/-- The entry `(p, p')` of `Z` with the intermediate index in the band `j`, proof of Lemma 32
[tube:elim]. -/
def tubeEntry (j : ℕ) (V : Site n → ℝ) (p p' : Site n) : ℂ :=
  (∑ q, if tubeBand q = j then star (tubeRaise V q p) * (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) *
      tubeRaise V q p' else 0) -
    if p = p' then ((∑ q : Site n, if tubeBand q = j ∧ tubeBand p + 3 ≤ j then
      (1 + gridSymbol q)⁻¹ else 0 : ℝ) : ℂ) else 0

/-- The supremum `B₂` of the entries at band `j` divided by `(1 + j) 2^{-j}`, proof of Lemma 32
[tube:elim]. -/
def tubeSupTwo (V : Site n → ℝ) : ℝ :=
  ⨆ i : Fin (Nat.log 2 n + 1) × Site n × Site n,
    2 ^ (i.1 : ℕ) * ‖tubeEntry i.1 V i.2.1 i.2.2‖ / (1 + (i.1 : ℝ))

/-- The variable `B` of Lemma 32 [tube:elim], one function of the array; its constant factor is
written in the estimates. -/
def tubeB (V : Site n → ℝ) : ℝ := 1 + tubeSupOne V + tubeSupTwo V

/-! ### Scales, the matrix of the low modes, the bad event -/

/-- `k = b √u` with `b = λ n`, §73.1 [tube:fourier]. -/
def tubeFreq (lam : ℝ) (n : ℕ) (u : ℝ) : ℝ := lam * n * Real.sqrt u

variable (n) in
/-- `μ = b² (u + c_n - c_λ)`, §73.1 [tube:fourier]. -/
def tubeMu (lam u : ℝ) : ℝ := (lam * n) ^ 2 * (u + tubeConst n - edgeShift lam)

/-- The dyadic `N` between `k^A` and `2 k^A`, §73.2 [tube:aux]. -/
def tubeSize (A : ℕ) (k : ℝ) : ℕ := 2 ^ ⌈A * Real.logb 2 k⌉₊

/-- `W = k + |A_n - μ|`, §73.2 [tube:aux]. -/
def tubeWt (k μ : ℝ) (p : Site n) : ℝ := k + |gridSymbol p - μ|

/-- `X = W^{-1/2} V_N W^{-1/2}`, §73.4 [tube:annulus]. -/
def tubeX (N : ℕ) (k μ : ℝ) (V : Site n → ℝ) : Matrix (Site n) (Site n) ℂ :=
  Matrix.of fun p q => if lattice_shell p < N ∧ lattice_shell q < N then
    tubeXi V (p - q) * (((Real.sqrt (tubeWt k μ p) * Real.sqrt (tubeWt k μ q))⁻¹ : ℝ) : ℂ) else 0

/-- The operator norm of a matrix, as in (73.9) [tube:matrix]. -/
def tubeNorm (X : Matrix (Site n) (Site n) ℂ) : ℝ := opOn X Finset.univ Finset.univ

variable (n) in
/-- The event `{B > β} ∪ {b ‖X‖ > τ}` at the scaled energy `u`: the bad event of §73.4
[tube:annulus] is the case `β = u`, `τ = 1/8`. -/
def tubeBad (A : ℕ) (lam u β τ : ℝ) : Set (Site n → ℝ) :=
  {V | β < tubeB V ∨ τ < lam * n *
    tubeNorm (tubeX (tubeSize A (tubeFreq lam n u)) (tubeFreq lam n u) (tubeMu n lam u) V)}

/-- The projection `P₀` to the low modes with `|A_n - μ| ≤ C k`, (73.13) [tube:project]. -/
def tubeRing (N : ℕ) (k μ C : ℝ) (f : Site n → ℂ) (p : Site n) : ℂ :=
  if lattice_shell p < N ∧ |gridSymbol p - μ| ≤ C * k then f p else 0

/-- The range of Theorem 31 [tube:thm] at the scaled energy `u` and the side `n`, with the constants
`ds` and `u₀`. -/
structure TubeRange (ds u₀ lam u : ℝ) (n : ℕ) : Prop where
  /-- The disorder is positive. -/
  lam_pos : 0 < lam
  /-- The scaled energy is large. -/
  u_ge : u₀ ≤ u
  /-- The energy has modulus at least four. -/
  u_le : u ≤ edgeShift lam
  /-- `1 ≤ b`. -/
  b_ge : 1 ≤ lam * n
  /-- `b ≤ d_* √u / log² u`. -/
  b_le : lam * n ≤ ds * Real.sqrt u / Real.log u ^ 2

/-! ### Functions on a square of the plane -/

/-- A function on the plane read on the square of side `n` with lower left corner `z`. -/
def tubeRead {E : Type*} (n : ℕ) (z : Plane) (g : Plane → E) (y : Site n) : E :=
  g (z.1 + y.1.val, z.2 + y.2.val)

/-- `(K - t) w = p₀` in the interior of the square of side `n` with corner `z`, for functions on the
plane, §73.2 [tube:aux]. -/
def TubeEq (lam : ℝ) (n : ℕ) [NeZero n] (t : ℝ) (z : Plane) (ω : Plane → ℝ) (w p₀ : Plane → ℂ) :
    Prop :=
  ∀ x ∈ square (z.1 + 1, z.2 + 1) (n - 2),
    (n : ℂ) ^ 2 * (((4 + lam ^ 2 * tubeConst n : ℝ) : ℂ) * w x -
      planeApply (invDisorder lam) ω w x) - t * w x = p₀ x

/-- The mass on the square of side `n` with corner `z`; `M₀` of §73.4 [tube:annulus] is its square
root. -/
def tubeMass (n : ℕ) (z : Plane) (w : Plane → ℂ) : ℝ := ∑ x ∈ square z n, ‖w x‖ ^ 2

/-- A smooth cutoff on `[0, 1]`: zero off `[a, 1 - a]` and one on `[a + 1/16, 15/16 - a]`,
§73.2 [tube:aux]. -/
def tubeBump (a t : ℝ) : ℝ :=
  Real.smoothTransition (16 * (t - a)) * Real.smoothTransition (16 * (1 - a - t))

/-- The samples on the square of the product cutoff, §73.2 [tube:aux]: `χ` is the case `a = 3/16`
and `χ'` is the case `a = 1/16`. -/
def tubeChi (a : ℝ) (y : Site n) : ℝ := tubeBump a (y.1.val / n) * tubeBump a (y.2.val / n)

/-- The function `χ_a w` on the square with corner `z`, in the Fourier basis, §73.2 [tube:aux]. -/
def tubeCutHat (n : ℕ) [NeZero n] (a : ℝ) (z : Plane) (w : Plane → ℂ) : Site n → ℂ :=
  tubeHat fun y => (tubeChi a y : ℂ) * tubeRead n z w y

/-- The commutator `[A_n, χ] g`, §73.2 [tube:aux]. -/
def tubeComm (χ : Site n → ℝ) (g : Site n → ℂ) (y : Site n) : ℂ :=
  gridLap (fun x => (χ x : ℂ) * g x) y - χ y * gridLap g y

/-! ### The characters of the square -/

/-- The character is multiplicative in the site, §73.1 [tube:fourier]. -/
private theorem tubeDefs_phase_add (k x y : Site n) :
    Anderson2D.Fourier.phase n k (x + y) =
      Anderson2D.Fourier.phase n k x * Anderson2D.Fourier.phase n k y := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site, §73.1 [tube:fourier]. -/
private theorem tubeDefs_phase_star (k x : Site n) :
    star (Anderson2D.Fourier.phase n k x) = Anderson2D.Fourier.phase n k (-x) := by
  simp only [← starRingEnd_apply, Anderson2D.Fourier.phase, map_mul, Prod.fst_neg, Prod.snd_neg,
    mul_neg, AddChar.map_neg_eq_conj]

/-- The product of a conjugated character and a character is the character of the difference of the
frequencies, §73.1 [tube:fourier]. -/
private theorem tubeDefs_phase_sub (p q x : Site n) :
    star (Anderson2D.Fourier.phase n q x) * Anderson2D.Fourier.phase n p x =
      Anderson2D.Fourier.phase n (p - q) x := by
  have hc : ∀ k y : Site n, Anderson2D.Fourier.phase n k y = Anderson2D.Fourier.phase n y k := by
    intro k y
    simp only [Anderson2D.Fourier.phase, mul_comm]
  rw [hc (p - q) x, sub_eq_add_neg, tubeDefs_phase_add, ← tubeDefs_phase_star, hc x p, hc x q,
    mul_comm]

/-- The unitary transform as one sum with the factor `n⁻¹`, §73.1 [tube:fourier]. -/
private theorem tubeDefs_hat_eq (f : Site n → ℂ) (p : Site n) :
    tubeHat f p = (n : ℂ)⁻¹ * ∑ x, star (Anderson2D.Fourier.phase n p x) * f x := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [tubeHat, gridHat]
  field_simp

/-- Orthogonality of the characters applied to a trigonometric sum, §73.1 [tube:fourier]. -/
private theorem tubeDefs_orth (c : Site n → ℂ) (q : Site n) :
    ∑ x, star (Anderson2D.Fourier.phase n q x) * ∑ p, c p * Anderson2D.Fourier.phase n p x =
      (n : ℂ) ^ 2 * c q := by
  have h : ∀ p : Site n,
      ∑ x, star (Anderson2D.Fourier.phase n q x) * (c p * Anderson2D.Fourier.phase n p x) =
        if p = q then (n : ℂ) ^ 2 * c p else 0 := by
    intro p
    have hterm : ∀ x : Site n,
        star (Anderson2D.Fourier.phase n q x) * (c p * Anderson2D.Fourier.phase n p x) =
          c p * Anderson2D.Fourier.phase n (p - q) x := by
      intro x
      rw [← tubeDefs_phase_sub]
      ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum,
      Anderson2D.Fourier.phase_sum]
    simp only [sub_eq_zero]
    split_ifs <;> ring
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun p _ => h p]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A shift of the site multiplies the transform sum by a phase, §73.1 [tube:fourier]. -/
private theorem tubeDefs_shift (g : Site n → ℂ) (p s : Site n) :
    ∑ x, star (Anderson2D.Fourier.phase n p x) * g (x + s) =
      Anderson2D.Fourier.phase n p s * ∑ x, star (Anderson2D.Fourier.phase n p x) * g x := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
  have h : s + -(x + s) = -x := by abel
  rw [Equiv.coe_addRight, tubeDefs_phase_star, tubeDefs_phase_star, ← mul_assoc,
    ← tubeDefs_phase_add, h]

/-- The two characters of opposite unit steps in one coordinate, §73.1 [tube:fourier]. -/
private theorem tubeDefs_pair (j : ZMod n) :
    (ZMod.stdAddChar j : ℂ) + ZMod.stdAddChar (-j) =
      ((2 - 4 * Real.sin (Real.pi * j.val / n) ^ 2 : ℝ) : ℂ) := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (((2 * (Real.pi * j.val / n) : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    push_cast
    ring_nf
  have hcos : 2 - 4 * Real.sin (Real.pi * j.val / n) ^ 2 =
      2 * Real.cos (2 * (Real.pi * j.val / n)) := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [AddChar.map_neg_eq_inv, h, ← Complex.exp_neg, hcos,
    Complex.ofReal_mul (2 : ℝ) (Real.cos _), Complex.ofReal_cos, Complex.ofReal_ofNat,
    Complex.two_cos, neg_mul]

/-- The operator `A_n` multiplies the transform by the symbol `a(p)`, §73.1 [tube:fourier]. -/
private theorem tubeDefs_hat_lap (f : Site n → ℂ) (p : Site n) :
    tubeHat (gridLap f) p = (gridSymbol p : ℂ) * tubeHat f p := by
  have h1 : Anderson2D.Fourier.phase n p (1, 0) = ZMod.stdAddChar p.1 := by
    simp [Anderson2D.Fourier.phase]
  have h2 : Anderson2D.Fourier.phase n p (-(1, 0)) = ZMod.stdAddChar (-p.1) := by
    simp [Anderson2D.Fourier.phase]
  have h3 : Anderson2D.Fourier.phase n p (0, 1) = ZMod.stdAddChar p.2 := by
    simp [Anderson2D.Fourier.phase]
  have h4 : Anderson2D.Fourier.phase n p (-(0, 1)) = ZMod.stdAddChar (-p.2) := by
    simp [Anderson2D.Fourier.phase]
  have hsym : (gridSymbol p : ℂ) = (n : ℂ) ^ 2 *
      (4 - (Anderson2D.Fourier.phase n p (1, 0) + Anderson2D.Fourier.phase n p (-(1, 0))) -
        (Anderson2D.Fourier.phase n p (0, 1) + Anderson2D.Fourier.phase n p (-(0, 1)))) := by
    rw [h1, h2, h3, h4, tubeDefs_pair, tubeDefs_pair, gridSymbol]
    push_cast
    ring
  have hlap : ∀ x : Site n, gridLap f x = (n : ℂ) ^ 2 *
      (4 * f x - f (x + (1, 0)) - f (x + -(1, 0)) - f (x + (0, 1)) - f (x + -(0, 1))) := by
    intro x
    simp only [gridLap, nbrSum, Complex.real_smul, ← sub_eq_add_neg]
    push_cast
    ring
  have hsum : ∑ x, star (Anderson2D.Fourier.phase n p x) * gridLap f x =
      (gridSymbol p : ℂ) * ∑ x, star (Anderson2D.Fourier.phase n p x) * f x := by
    have hterm : ∀ x : Site n, star (Anderson2D.Fourier.phase n p x) * gridLap f x =
        (n : ℂ) ^ 2 * (4 * (star (Anderson2D.Fourier.phase n p x) * f x) -
          star (Anderson2D.Fourier.phase n p x) * f (x + (1, 0)) -
          star (Anderson2D.Fourier.phase n p x) * f (x + -(1, 0)) -
          star (Anderson2D.Fourier.phase n p x) * f (x + (0, 1)) -
          star (Anderson2D.Fourier.phase n p x) * f (x + -(0, 1))) := by
      intro x
      rw [hlap]
      ring
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, tubeDefs_shift]
    rw [hsym]
    ring
  rw [tubeDefs_hat_eq, tubeDefs_hat_eq, hsum]
  ring

/-- The private form of the convolution identity, §73.1 [tube:fourier]. -/
private theorem tubeDefs_hat_mul (V : Site n → ℝ) (f : Site n → ℂ) (p : Site n) :
    tubeHat (fun x => ((-(n * V x) : ℝ) : ℂ) * f x) p = ∑ q, tubeXi V (p - q) * tubeHat f q := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hxi : ∀ q : Site n, tubeXi V (p - q) * tubeHat f q =
      ∑ x, (n : ℂ)⁻¹ * (star (Anderson2D.Fourier.phase n p x) * ((-(n * V x) : ℝ) : ℂ) *
        (gridHat f q * Anderson2D.Fourier.phase n q x)) := by
    intro q
    rw [tubeXi, gridHat, tubeHat, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : star (Anderson2D.Fourier.phase n (p - q) x) =
        star (Anderson2D.Fourier.phase n p x) * Anderson2D.Fourier.phase n q x := by
      rw [← tubeDefs_phase_sub, star_mul', star_star, mul_comm]
    rw [h]
    field_simp
  rw [tubeDefs_hat_eq, Finset.sum_congr rfl fun q _ => hxi q, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Finset.mul_sum, gridHat_inversion]
  ring

/-! ### Basic facts -/

/-- Inversion and Parseval for the unitary transform, §73.1 [tube:fourier]. -/
theorem tubeHat_inv (f : Site n → ℂ) : tubeInv (tubeHat f) = f ∧ tubeHat (tubeInv f) = f ∧
    ∑ p, ‖tubeHat f p‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨?_, ?_, ?_⟩
  · funext x
    rw [tubeInv, Finset.mul_sum, ← gridHat_inversion f x]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tubeHat]
    field_simp
  · funext q
    have h : ∑ x, star (Anderson2D.Fourier.phase n q x) * tubeInv f x =
        (n : ℂ)⁻¹ * ((n : ℂ) ^ 2 * f q) := by
      rw [← tubeDefs_orth f q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [tubeInv]
      ring
    rw [tubeDefs_hat_eq, h]
    field_simp
  · simp only [tubeHat, norm_mul, Complex.norm_natCast, mul_pow]
    rw [← Finset.mul_sum, gridHat_parseval, gridMass]
    field_simp

/-- Parseval for the multiplier: an increment of the array of norm `s` has Fourier coefficient norm
`s`, proof of Lemma 32 [tube:elim]. -/
theorem tubeXi_parseval (V : Site n → ℝ) : ∑ p, ‖tubeXi V p‖ ^ 2 = ∑ x, V x ^ 2 := by
  have hn : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have h : ∀ x : Site n, ‖((-(n * V x) : ℝ) : ℂ)‖ ^ 2 = (n : ℝ) ^ 2 * V x ^ 2 := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  unfold tubeXi
  rw [gridHat_parseval, gridMass, Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum,
    inv_mul_cancel_left₀ hn]

/-- `K` in the Fourier basis, §73.1 [tube:fourier]. -/
theorem tubeHat_op (b : ℝ) (V : Site n → ℝ) (f : Site n → ℂ) :
    tubeHat (fun x => gridLap f x + ((b ^ 2 * tubeConst n - b * n * V x : ℝ) : ℂ) * f x) =
      (tubeOp b V).mulVec (tubeHat f) := by
  funext p
  have hsplit : tubeHat (fun x => gridLap f x +
        ((b ^ 2 * tubeConst n - b * n * V x : ℝ) : ℂ) * f x) p =
      tubeHat (gridLap f) p + ((b ^ 2 * tubeConst n : ℝ) : ℂ) * tubeHat f p +
        (b : ℂ) * tubeHat (fun x => ((-(n * V x) : ℝ) : ℂ) * f x) p := by
    simp only [tubeDefs_hat_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  have hmat : (tubeOp b V).mulVec (tubeHat f) p =
      ((gridSymbol p + b ^ 2 * tubeConst n : ℝ) : ℂ) * tubeHat f p +
        (b : ℂ) * ∑ q, tubeXi V (p - q) * tubeHat f q := by
    rw [tubeOp, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  rw [hsplit, hmat, tubeDefs_hat_lap, tubeDefs_hat_mul]
  push_cast
  ring

/-- `Σ_q ξ(p - q) f(q)` is the transform of the product with `ξ`, §73.1 [tube:fourier]. -/
theorem tubeHat_mul (V : Site n → ℝ) (f : Site n → ℂ) (p : Site n) :
    tubeHat (fun x => ((-(n * V x) : ℝ) : ℂ) * f x) p = ∑ q, tubeXi V (p - q) * tubeHat f q := by
  exact tubeDefs_hat_mul V f p

end AndersonEdge
