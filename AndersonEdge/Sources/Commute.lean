module

public import AndersonEdge.Sources.Moments
public import Anderson2D.Flow.SourceGen

/-!
# The noise and the drift of the outputs

(16.2) [eq:F59]: the noise and the drift of `R₀ d(∂^jG Dξ)` with the exterior factor frozen, in both
orientations, and the size `O(√(B/u))` of the drift sum.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The response field `Ξ` in the direction `i`, or its conjugate (`rev = true`), as in
(16.2) [eq:F59]. -/
def srcXi (d : RespData l) (rev : Bool) (i : Site l) : Site l → ℂ :=
  if rev then star (d.ξ i) else d.ξ i

/-- The drift sum `∑_{a+b+c=j} j!/(a!b!c!) C_a(∂^bV₁)Z_c` of (16.2) [eq:F59]. -/
def srcDrift (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    Site l → ℂ :=
  ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
    ((j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℝ) : ℂ) •
      ((cOp d φ a rev * vOp d φ b rev) *ᵥ srcOut d φ (j - a - b) rev ξ)

/-! ### The commutator and the multinomial theorem -/

/-- The two forms of `∂A = [[w], A]`, §16.1 [sub:sources-1], agree. -/
private theorem commute_commW (w : Site l → ℝ) : commW w = der w := by
  funext M
  simp only [commW, der, diagR]

/-- `(∂^jM)_xz = (w_x − w_z)^j M_xz`, §16.1 [sub:sources-1]. -/
private theorem commute_iter_apply (w : Site l → ℝ) (j : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (x z : Site l) : derIter w j M x z = ((w x - w z : ℝ) : ℂ) ^ j * M x z := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    have e : derIter w (j + 1) M = der w (derIter w j M) :=
      Function.iterate_succ_apply' (der w) j M
    rw [e]
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `∂^j` commutes with a constant factor. -/
private theorem commute_iter_smul (w : Site l → ℝ) (j : ℕ) (c : ℂ)
    (M : Matrix (Site l) (Site l) ℂ) : derIter w j (c • M) = c • derIter w j M := by
  ext x z
  simp only [Matrix.smul_apply, smul_eq_mul, commute_iter_apply]
  ring

/-- `∂^j` is odd. -/
private theorem commute_iter_neg (w : Site l → ℝ) (j : ℕ) (M : Matrix (Site l) (Site l) ℂ) :
    derIter w j (-M) = -derIter w j M := by
  ext x z
  simp only [Matrix.neg_apply, commute_iter_apply]
  ring

/-- `∂^j` passes through diagonal factors on both sides. -/
private theorem commute_iter_diag (w : Site l → ℝ) (j : ℕ) (f g : Site l → ℂ)
    (M : Matrix (Site l) (Site l) ℂ) :
    derIter w j (diagonal f * M * diagonal g) = diagonal f * derIter w j M * diagonal g := by
  ext x z
  simp only [commute_iter_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- The multinomial theorem for three terms. -/
private theorem commute_trinomial {R : Type*} [CommSemiring R] (p q r : R) (j : ℕ) :
    (p + q + r) ^ j = ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
      ((j.choose a * (j - a).choose b : ℕ) : R) * (p ^ a * q ^ b * r ^ (j - a - b)) := by
  rw [add_assoc, add_pow]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [add_pow, show j - a + 1 = j + 1 - a by omega, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- The multinomial coefficient of (16.2) [eq:F59] is a product of two binomial coefficients. -/
private theorem commute_coeff {j a b : ℕ} (ha : a ≤ j) (hb : b ≤ j - a) :
    (j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℝ) =
      ((j.choose a * (j - a).choose b : ℕ) : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial ha
  have h2 := Nat.choose_mul_factorial_mul_factorial hb
  rw [div_eq_iff (by positivity), ← h1, ← h2]
  push_cast
  ring

/-- The Leibniz rule with a diagonal middle factor, which has no derivative. -/
private theorem commute_leibniz_diag (w : Site l → ℝ) (j : ℕ)
    (A B : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ) :
    derIter w j (A * diagonal f * B) = ∑ a ∈ Finset.range (j + 1),
      (j.choose a : ℂ) • (derIter w a A * diagonal f * derIter w (j - a) B) := by
  ext x z
  rw [commute_iter_apply, Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (N := derIter w _ B),
    Matrix.mul_diagonal, commute_iter_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show ((w x - w z : ℝ) : ℂ) = ((w x - w y : ℝ) : ℂ) + ((w y - w z : ℝ) : ℂ) by
    push_cast; ring, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The Leibniz rule for three factors. -/
private theorem commute_leibniz (w : Site l → ℝ) (j : ℕ) (A M B : Matrix (Site l) (Site l) ℂ) :
    derIter w j (A * M * B) = ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
      ((j.choose a * (j - a).choose b : ℕ) : ℂ) •
        (derIter w a A * derIter w b M * derIter w (j - a - b) B) := by
  ext x z
  have hR : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
      ((j.choose a * (j - a).choose b : ℕ) : ℂ) •
        (derIter w a A * derIter w b M * derIter w (j - a - b) B)) x z =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a), ∑ u, ∑ y,
        ((j.choose a * (j - a).choose b : ℕ) : ℂ) *
          (derIter w a A x y * derIter w b M y u * derIter w (j - a - b) B u z) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  have hL : derIter w j (A * M * B) x z =
      ∑ u, ∑ y, ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
        ((j.choose a * (j - a).choose b : ℕ) : ℂ) *
          (derIter w a A x y * derIter w b M y u * derIter w (j - a - b) B u z) := by
    rw [commute_iter_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show ((w x - w z : ℝ) : ℂ) =
      ((w x - w y : ℝ) : ℂ) + ((w y - w u : ℝ) : ℂ) + ((w u - w z : ℝ) : ℂ) by push_cast; ring,
      commute_trinomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [commute_iter_apply]
    ring
  rw [hL, hR, Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]

/-! ### The matrices of (16.2) at one state -/

/-- `𝔪 = 1/γ` at every state. -/
private theorem commute_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := by
  simp only [stateData']

/-- `C = β√y G√y`, and the same in the reverse orientation, after the adjoint. -/
private theorem commute_C (d : RespData l) (rev : Bool) :
    (if rev then d.Cᴴ else d.C) = (d.β : ℂ) •
      (diagonal (fun a => (Real.sqrt (d.y a) : ℂ)) * (if rev then d.Gᴴ else d.G) *
        diagonal (fun a => (Real.sqrt (d.y a) : ℂ))) := by
  ext x z
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, RespData.C, of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  · simp only [↓reduceIte, RespData.C, of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    ring

/-- `C_a = β√y (∂^aG)√y`, either orientation. -/
private theorem commute_cOp (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool) :
    cOp d φ a rev = (d.β : ℂ) • (diagonal (fun x => (Real.sqrt (d.y x) : ℂ)) *
      srcDer d φ a rev * diagonal (fun x => (Real.sqrt (d.y x) : ℂ))) := by
  unfold cOp srcDer
  rw [commute_C, commute_commW, ← commute_iter_diag, ← commute_iter_smul]
  rfl

/-- `∂^bV₁` is the iterated commutator of `V₁`, either orientation. -/
private theorem commute_vOp (d : RespData l) (φ : Site l → ℝ) (b : ℕ) (rev : Bool) :
    vOp d φ b rev = derIter (lipW d φ) b (if rev then d.Vcᴴ else d.Vc) := by
  unfold vOp
  rw [commute_commW]
  rfl

/-- `R₀ = √β √y`. -/
private theorem commute_Rmat (d : RespData l) (hβ : 0 ≤ d.β) :
    Rmat d = (Real.sqrt d.β : ℂ) • diagonal (fun x => (Real.sqrt (d.y x) : ℂ)) := by
  unfold Rmat
  rw [← diagonal_smul]
  refine congrArg diagonal (funext fun a => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hβ, Complex.ofReal_mul]

/-- `√y (diag Ξ) √y = diag(yΞ)`. -/
private theorem commute_sqrt_diag {y : Site l → ℝ} (hy : ∀ a, 0 ≤ y a) (f : Site l → ℂ) :
    diagonal (fun x => (Real.sqrt (y x) : ℂ)) * diagonal f *
      diagonal (fun x => (Real.sqrt (y x) : ℂ)) = diagonal (fun x => (y x : ℂ) * f x) := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun a => ?_)
  have h : ((Real.sqrt (y a) : ℝ) : ℂ) * (Real.sqrt (y a) : ℂ) = (y a : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a)]
  rw [← h]
  ring

/-- `C_a[Ξ] Z_c = β^{3/2} √y (∂^aG)[yΞ](∂^cG)`, as matrices, §16.2 [sub:sources-2]. -/
private theorem commute_noise_term (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ a, 0 ≤ d.y a)
    (φ : Site l → ℝ) (a c : ℕ) (rev : Bool) (f : Site l → ℂ) :
    cOp d φ a rev * diagonal f * (Rmat d * srcDer d φ c rev) =
      ((d.β : ℂ) * (Real.sqrt d.β : ℂ)) • (diagonal (fun x => (Real.sqrt (d.y x) : ℂ)) *
        (srcDer d φ a rev * diagonal (fun x => (d.y x : ℂ) * f x) * srcDer d φ c rev)) := by
  rw [commute_cOp, commute_Rmat d hβ, ← commute_sqrt_diag hy f]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [mul_comm (Real.sqrt d.β : ℂ)]

/-- `C_a (∂^bV₁) Z_c = β^{3/2} √y (∂^aG)(√y ∂^bV₁ √y)(∂^cG)`, as matrices,
§16.2 [sub:sources-2]. -/
private theorem commute_drift_term (d : RespData l) (hβ : 0 ≤ d.β) (φ : Site l → ℝ)
    (a b c : ℕ) (rev : Bool) :
    cOp d φ a rev * vOp d φ b rev * (Rmat d * srcDer d φ c rev) =
      ((d.β : ℂ) * (Real.sqrt d.β : ℂ)) • (diagonal (fun x => (Real.sqrt (d.y x) : ℂ)) *
        (srcDer d φ a rev * (diagonal (fun x => (Real.sqrt (d.y x) : ℂ)) * vOp d φ b rev *
          diagonal (fun x => (Real.sqrt (d.y x) : ℂ))) * srcDer d φ c rev)) := by
  rw [commute_cOp, commute_Rmat d hβ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [mul_comm (Real.sqrt d.β : ℂ)]

/-- The noise matrix `−G'[hyΞ_i]G'` of `G' = 𝔪G`, either orientation, in terms of `G`. -/
private theorem commute_noiseG (d : RespData l) (i : Site l) (rev : Bool) :
    (if rev then (noiseG d i)ᴴ else noiseG d i) =
      -(((d.m * d.m * d.h : ℝ) : ℂ) • ((if rev then d.Gᴴ else d.G) *
        diagonal (fun a => (d.y a : ℂ) * srcXi d rev i a) * (if rev then d.Gᴴ else d.G))) := by
  ext x z
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, noiseG, gPr, srcXi, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * diagonal _),
      Matrix.mul_diagonal, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    push_cast
    ring
  · simp only [↓reduceIte, noiseG, gPr, srcXi, conjTranspose_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * diagonal _),
      Matrix.mul_diagonal, Finset.mul_sum, star_neg, star_sum, star_mul', Complex.star_def,
      Complex.conj_ofReal, Pi.star_apply]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    push_cast
    ring

/-- The drift matrix `G'R₀V₁R₀G'` of `G' = 𝔪G` (with `R₀ = √(hy)`), either orientation, in
terms of `G`. -/
private theorem commute_driftG (d : RespData l) (hh : 0 ≤ d.h) (rev : Bool) :
    (if rev then (driftG d)ᴴ else driftG d) = ((d.m * d.m * d.h : ℝ) : ℂ) •
      ((if rev then d.Gᴴ else d.G) * (diagonal (fun a => (Real.sqrt (d.y a) : ℂ)) *
        (if rev then d.Vcᴴ else d.Vc) * diagonal (fun a => (Real.sqrt (d.y a) : ℂ))) *
        (if rev then d.Gᴴ else d.G)) := by
  have hR : rootR d = (Real.sqrt d.h : ℂ) • diagonal (fun a => (Real.sqrt (d.y a) : ℂ)) := by
    unfold rootR
    rw [← diagonal_smul]
    refine congrArg diagonal (funext fun a => ?_)
    rw [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hh, Complex.ofReal_mul]
  have hRh : (rootR d)ᴴ = rootR d := by
    unfold rootR
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun a => Complex.conj_ofReal _)
  have hgPr : (gPr d)ᴴ = (d.m : ℂ) • d.Gᴴ := by
    unfold gPr
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have key : ∀ X V : Matrix (Site l) (Site l) ℂ,
      ((d.m : ℂ) • X) * rootR d * V * rootR d * ((d.m : ℂ) • X) =
        ((d.m * d.m * d.h : ℝ) : ℂ) • (X * (diagonal (fun a => (Real.sqrt (d.y a) : ℂ)) * V *
          diagonal (fun a => (Real.sqrt (d.y a) : ℂ))) * X) := by
    intro X V
    have hs : ((Real.sqrt d.h : ℝ) : ℂ) * (Real.sqrt d.h : ℂ) = (d.h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    have hc : (d.m : ℂ) * (Real.sqrt d.h : ℂ) * (Real.sqrt d.h : ℂ) * (d.m : ℂ) =
        ((d.m * d.m * d.h : ℝ) : ℂ) := by
      rw [mul_assoc (d.m : ℂ), hs]
      push_cast
      ring
    rw [hR, ← hc]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    ring_nf
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, driftG, gPr]
    exact key d.G d.Vc
  · simp only [↓reduceIte, driftG, conjTranspose_mul, hRh, hgPr]
    rw [← key d.Gᴴ d.Vcᴴ]
    simp only [Matrix.mul_assoc]

/-- The output `∂^jG'ξ` of `G' = 𝔪G` is `𝔪∂^jGξ`, either orientation. -/
private theorem commute_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    gj d (lipW d φ) j rev = (d.m : ℂ) • srcDer d φ j rev := by
  have h : (if rev then (gPr d)ᴴ else gPr d) = (d.m : ℂ) • (if rev then d.Gᴴ else d.G) := by
    cases rev
    · simp [gPr]
    · simp [gPr, conjTranspose_smul]
  unfold gj srcDer
  rw [h, commute_commW]
  exact commute_iter_smul (lipW d φ) j _ _

/-- The entry `(∂^jGξ)_x` along the states is `γ` times the library entry of `G' = G/γ`. -/
private theorem commute_gEnt (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (x : Site l) :
    (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) =
      fun p => (γ : ℂ) * gEnt H0 E γ φ j rev ξ x p := by
  funext p
  have h0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  unfold gEnt
  rw [commute_gj, commute_state_m, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The noise coefficients and the generator of a constant multiple. -/
private theorem commute_const_mul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ i, noiseCoef γ (fun p' => c * F p') p i = c * noiseCoef γ F p i) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  have h0 : ∀ i, noiseCoef γ (fun _ : (Site l → ℝ) × ℝ => c) p i = 0 := fun i => by
    simp [noiseCoef]
  have h1 : gen γ (fun _ : (Site l → ℝ) × ℝ => c) p = 0 := by
    simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]
  refine ⟨fun i => by rw [h.1 i, h0 i, zero_mul, zero_add], ?_⟩
  rw [h.2, h1]
  simp [h0]

/-! ### The noise and the drift -/

/-- (16.2) [eq:F59], the noise: `−∑_a C(j,a) C_a[Ξ]Z_{j−a}` in every direction `i`, both
orientations. -/
theorem srcOut_noise {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) (x i : Site l) :
    ((Real.sqrt ((stateData' H0 E γ (Z, s)).β * (stateData' H0 E γ (Z, s)).y x) : ℝ) : ℂ) *
        noiseCoef γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) i =
      -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp (stateData' H0 E γ (Z, s)) φ a rev *
          diagonal (srcXi (stateData' H0 E γ (Z, s)) rev i)) *ᵥ
            srcOut (stateData' H0 E γ (Z, s)) φ (j - a) rev ξ)) x := by
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hH hγ hp
  have hF := sgen_gEnt_smooth hH hγ hp φ j rev ξ x
  rw [commute_gEnt H0 E hγ, (commute_const_mul hγ _ hF).1 i, gEnt_noise H0 E γ Z s hH hγ hp]
  have hdm := commute_state_m H0 E γ (Z, s)
  generalize stateData' H0 E γ (Z, s) = d at hm hβ hν hdm ⊢
  have hy : ∀ a, 0 ≤ d.y a := fun a => (hν.2.2 a).le
  have hc : (γ : ℂ) * ((d.m * d.m * d.h : ℝ) : ℂ) = (d.β : ℂ) := by
    have h : γ * (d.m * d.m * d.h) = d.β := by
      unfold RespData.h
      rw [hdm]
      field_simp
    exact_mod_cast h
  have hterm : ∀ a, ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ) x =
      (d.β : ℂ) * (Real.sqrt d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) *
        ((srcDer d φ a rev * diagonal (fun z => (d.y z : ℂ) * srcXi d rev i z) *
          srcDer d φ (j - a) rev) *ᵥ ξ) x := by
    intro a
    unfold srcOut
    rw [mulVec_mulVec, commute_noise_term d hβ.le hy, smul_mulVec, Pi.smul_apply,
      ← mulVec_mulVec, mulVec_diagonal, smul_eq_mul]
    ring
  rw [commute_commW, commute_noiseG]
  change (Real.sqrt (d.β * d.y x) : ℂ) * ((γ : ℂ) * ((derIter (lipW d φ) j
    (-(((d.m * d.m * d.h : ℝ) : ℂ) • ((if rev then d.Gᴴ else d.G) *
      diagonal (fun a => (d.y a : ℂ) * srcXi d rev i a) *
        (if rev then d.Gᴴ else d.G))))) *ᵥ ξ) x) = _
  have hL := commute_leibniz_diag (lipW d φ) j (if rev then d.Gᴴ else d.G)
    (if rev then d.Gᴴ else d.G) (fun a => (d.y a : ℂ) * srcXi d rev i a)
  rw [commute_iter_neg, commute_iter_smul, hL, neg_mulVec, smul_mulVec, Matrix.sum_mulVec,
    Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul, hterm, smul_mulVec]
  have hsrc : ∀ a, derIter (lipW d φ) a (if rev then d.Gᴴ else d.G) = srcDer d φ a rev :=
    fun _ => rfl
  simp only [hsrc]
  rw [Real.sqrt_mul hβ.le, Complex.ofReal_mul]
  simp only [mul_neg, Finset.mul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [← hc]
  ring

/-- (16.2) [eq:F59], the drift: `−jZ_j/2 + ∑ j!/(a!b!c!) C_a(∂^bV₁)Z_c`, both orientations. -/
theorem srcOut_drift {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) (x : Site l) :
    ((Real.sqrt ((stateData' H0 E γ (Z, s)).β * (stateData' H0 E γ (Z, s)).y x) : ℝ) : ℂ) *
        gen γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) =
      -((j : ℂ) / 2) * srcOut (stateData' H0 E γ (Z, s)) φ j rev ξ x +
        srcDrift (stateData' H0 E γ (Z, s)) φ j rev ξ x := by
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hH hγ hp
  have hF := sgen_gEnt_smooth hH hγ hp φ j rev ξ x
  have hval := congrFun (commute_gEnt H0 E hγ φ j rev ξ x) (Z, s)
  rw [commute_gEnt H0 E hγ, (commute_const_mul hγ _ hF).2, gEnt_gen H0 E γ Z s hH hγ hp]
  have hdm := commute_state_m H0 E γ (Z, s)
  generalize stateData' H0 E γ (Z, s) = d at hm hβ hν hdm hval ⊢
  have hh : 0 ≤ d.h := (div_pos hβ hm).le
  have hc : (γ : ℂ) * ((d.m * d.m * d.h : ℝ) : ℂ) = (d.β : ℂ) := by
    have h : γ * (d.m * d.m * d.h) = d.β := by
      unfold RespData.h
      rw [hdm]
      field_simp
    exact_mod_cast h
  have hout : srcOut d φ j rev ξ x =
      (Real.sqrt (d.β * d.y x) : ℂ) * ((γ : ℂ) * gEnt H0 E γ φ j rev ξ x (Z, s)) := by
    unfold srcOut Rmat
    rw [← mulVec_mulVec, mulVec_diagonal, hval]
  have hsrc : ∀ a, derIter (lipW d φ) a (if rev then d.Gᴴ else d.G) = srcDer d φ a rev :=
    fun _ => rfl
  have hterm : ∀ a b,
      ((cOp d φ a rev * vOp d φ b rev) *ᵥ srcOut d φ (j - a - b) rev ξ) x =
      (d.β : ℂ) * (Real.sqrt d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) *
        ((srcDer d φ a rev * (diagonal (fun z => (Real.sqrt (d.y z) : ℂ)) * vOp d φ b rev *
          diagonal (fun z => (Real.sqrt (d.y z) : ℂ))) * srcDer d φ (j - a - b) rev) *ᵥ ξ) x := by
    intro a b
    unfold srcOut
    rw [mulVec_mulVec, commute_drift_term d hβ.le, smul_mulVec, Pi.smul_apply,
      ← mulVec_mulVec, mulVec_diagonal, smul_eq_mul]
    ring
  have hsum : srcDrift d φ j rev ξ x = ∑ a ∈ Finset.range (j + 1),
      ∑ b ∈ Finset.range (j + 1 - a), ((j.choose a * (j - a).choose b : ℕ) : ℂ) *
        ((d.β : ℂ) * (Real.sqrt d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) *
          ((srcDer d φ a rev * (diagonal (fun z => (Real.sqrt (d.y z) : ℂ)) * vOp d φ b rev *
            diagonal (fun z => (Real.sqrt (d.y z) : ℂ))) *
              srcDer d φ (j - a - b) rev) *ᵥ ξ) x) := by
    unfold srcDrift
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb' : b ≤ j - a := by
      have := Finset.mem_range.1 hb
      omega
    rw [Pi.smul_apply, smul_eq_mul, hterm, commute_coeff ha' hb', Complex.ofReal_natCast]
  have hD : ((derIter (lipW d φ) j (if rev then (driftG d)ᴴ else driftG d)) *ᵥ ξ) x =
      ((d.m * d.m * d.h : ℝ) : ℂ) * ∑ a ∈ Finset.range (j + 1),
        ∑ b ∈ Finset.range (j + 1 - a), ((j.choose a * (j - a).choose b : ℕ) : ℂ) *
          ((srcDer d φ a rev * (diagonal (fun z => (Real.sqrt (d.y z) : ℂ)) * vOp d φ b rev *
            diagonal (fun z => (Real.sqrt (d.y z) : ℂ))) *
              srcDer d φ (j - a - b) rev) *ᵥ ξ) x := by
    rw [commute_driftG d hh, commute_iter_smul, commute_leibniz, smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, commute_iter_diag, hsrc, hsrc, ← commute_vOp]
  rw [commute_commW]
  change (Real.sqrt (d.β * d.y x) : ℂ) * ((γ : ℂ) * (-((j : ℂ) / 2) *
    gEnt H0 E γ φ j rev ξ x (Z, s) +
      ((derIter (lipW d φ) j (if rev then (driftG d)ᴴ else driftG d)) *ᵥ ξ) x)) = _
  rw [hD, hsum, hout, mul_add, mul_add]
  refine congrArg₂ (· + ·) (by ring) ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Real.sqrt_mul hβ.le, Complex.ofReal_mul, ← hc]
  ring

/-! ### The size of the drift sum -/

/-- `(∑|v|²)^{1/2}` is the Euclidean norm. -/
private theorem commute_sqrt_l2sq (v : Site l → ℂ) :
    Real.sqrt (l2sq v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The `4,c` norm is the `ℓ⁴` norm of `c^{-1/4}v`. -/
private theorem commute_wNorm_four {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v = (∑ a, (c a ^ (-1 / 4 : ℝ) * ‖v a‖) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  unfold wNorm
  refine congrArg (· ^ (1 / (4 : ℝ))) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le,
    show (-1 / 4 : ℝ) * 4 = 1 - 4 / 2 by norm_num]

/-- The triangle inequality for the `4,c` norm. -/
private theorem commute_wNorm_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  have h0 : ∀ a, 0 ≤ c a ^ (-1 / 4 : ℝ) := fun a => Real.rpow_nonneg (hc a).le _
  rw [commute_wNorm_four hc, commute_wNorm_four hc, commute_wNorm_four hc]
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg Finset.univ (by norm_num : (1 : ℝ) ≤ 4)
    (fun a _ => mul_nonneg (h0 a) (norm_nonneg (u a)))
    (fun a _ => mul_nonneg (h0 a) (norm_nonneg (v a))))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    Real.rpow_nonneg (mul_nonneg (h0 a) (norm_nonneg _)) _)
    (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  refine Real.rpow_le_rpow (mul_nonneg (h0 a) (norm_nonneg _)) ?_ (by norm_num)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (h0 a)

/-- The `4,c` norm is homogeneous. -/
private theorem commute_wNorm_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : ℂ)
    (v : Site l → ℂ) : wNorm 4 c (z • v) = ‖z‖ * wNorm 4 c v := by
  have h0 : ∀ a, 0 ≤ c a ^ (-1 / 4 : ℝ) * ‖v a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have e : ∑ a, (c a ^ (-1 / 4 : ℝ) * ‖(z • v) a‖) ^ (4 : ℝ) =
      ‖z‖ ^ (4 : ℝ) * ∑ a, (c a ^ (-1 / 4 : ℝ) * ‖v a‖) ^ (4 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Real.mul_rpow (norm_nonneg _) (h0 a), Pi.smul_apply, smul_eq_mul, norm_mul,
      mul_left_comm]
  rw [commute_wNorm_four hc, commute_wNorm_four hc, e,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (h0 a) _),
    ← Real.rpow_mul (norm_nonneg _), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]

/-- The sum of the second and the `4,c` norms of a double sum is at most the sum over its
terms. -/
private theorem commute_norms_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (n : ℕ) (m : ℕ → ℕ)
    (k : ℕ → ℕ → ℂ) (T : ℕ → ℕ → Site l → ℂ) :
    Real.sqrt (l2sq (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (m a), k a b • T a b)) +
        wNorm 4 c (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (m a), k a b • T a b) ≤
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (m a),
        ‖k a b‖ * (Real.sqrt (l2sq (T a b)) + wNorm 4 c (T a b)) := by
  set Φ : (Site l → ℂ) → ℝ := fun v => Real.sqrt (l2sq v) + wNorm 4 c v with hΦ
  have hadd : ∀ u v, Φ (u + v) ≤ Φ u + Φ v := by
    intro u v
    have h1 : Real.sqrt (l2sq (u + v)) ≤ Real.sqrt (l2sq u) + Real.sqrt (l2sq v) := by
      rw [commute_sqrt_l2sq, commute_sqrt_l2sq, commute_sqrt_l2sq, WithLp.toLp_add]
      exact norm_add_le _ _
    have h2 := commute_wNorm_add hc u v
    simp only [hΦ]
    linarith
  have hsmul : ∀ (z : ℂ) v, Φ (z • v) = ‖z‖ * Φ v := by
    intro z v
    simp only [hΦ]
    rw [commute_wNorm_smul hc, commute_sqrt_l2sq, commute_sqrt_l2sq, WithLp.toLp_smul,
      norm_smul, mul_add]
  have h0 : Φ 0 ≤ 0 := by
    have h := hsmul 0 0
    rw [zero_smul, norm_zero, zero_mul] at h
    exact h.le
  change Φ _ ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (m a), ‖k a b‖ * Φ (T a b)
  refine (Finset.le_sum_of_subadditive Φ h0 hadd _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.le_sum_of_subadditive Φ h0 hadd _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact (hsmul _ _).le

/-- An operator bound in terms of the Euclidean norms. -/
private theorem commute_opNorm {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (v : Site l → ℂ) :
    Real.sqrt (l2sq (M *ᵥ v)) ≤ t * Real.sqrt (l2sq v) := by
  have h' : l2sq (M *ᵥ v) ≤ t ^ 2 * l2sq v := h v
  refine (Real.sqrt_le_sqrt h').trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]

/-- The drift sum of (16.2) [eq:F59] has second and `4,c` norms at most `C(N_{≤j}/u)^{1/2}`. -/
theorem srcDrift_le (gp : GuardPar) (sc : Schedule) (δ Amin KV KJ : ℝ) (hsc : sc.Valid δ Amin)
    (hq : 0 ≤ gp.q ∧ gp.q < 1) (j : ℕ) (hj : j + 3 ≤ sc.k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (ν : ℕ)
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev : Bool) (ξ : Site l → ℂ),
      Real.sqrt (l2sq (srcDrift (stateData' H0 E γ (Z, s)) φ j rev ξ)) +
          wNorm 4 (stateData' H0 E γ (Z, s)).mass (srcDrift (stateData' H0 E γ (Z, s)) φ j rev ξ) ≤
        C * Real.sqrt (γ * ∑ a ∈ Finset.range (j + 1),
          outN (stateData' H0 E γ (Z, s)) φ a rev ξ) := by
  obtain ⟨C0, hC0, h⟩ := srcOp_bound gp sc δ Amin KV KJ hsc hq
  refine ⟨2 * C0 ^ 2 * 3 ^ j, by positivity, ?_⟩
  intro l _ ν H0 E γ s Z G hN φ hφ rev ξ
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hN.sym hN.width.1 hN.dom
  have hop := h l ν H0 E γ s Z G hN φ hφ rev
  have hγ := hN.width.1.le
  generalize stateData' H0 E γ (Z, s) = d at hm hβ hν hop ⊢
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hν.2.2 a) 2)
  set S := ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ with hS
  have hterm : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.range (j + 1 - a),
      Real.sqrt (l2sq ((cOp d φ a rev * vOp d φ b rev) *ᵥ srcOut d φ (j - a - b) rev ξ)) +
          wNorm 4 d.mass ((cOp d φ a rev * vOp d φ b rev) *ᵥ srcOut d φ (j - a - b) rev ξ) ≤
        2 * C0 ^ 2 * Real.sqrt (γ * S) := by
    intro a ha b hb
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    obtain ⟨hC, -, hC4⟩ := hop a (by omega)
    obtain ⟨-, hV, -⟩ := hop b (by omega)
    set Zc := srcOut d φ (j - a - b) rev ξ with hZc
    have hZS : Real.sqrt (l2sq Zc) ≤ Real.sqrt S :=
      Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun c => outN d φ c rev ξ)
        (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_range.2 (show j - a - b < j + 1 by omega)))
    have h1 := commute_opNorm (mul_nonneg hC0.le (Real.sqrt_nonneg _)) hV Zc
    have h2 := commute_opNorm hC0.le hC (vOp d φ b rev *ᵥ Zc)
    have h3 := (hC4 (vOp d φ b rev *ᵥ Zc)).2
    rw [← mulVec_mulVec]
    calc _ ≤ 2 * (C0 * Real.sqrt (l2sq (vOp d φ b rev *ᵥ Zc))) := by linarith
      _ ≤ 2 * (C0 * (C0 * Real.sqrt γ * Real.sqrt S)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC0.le) zero_le_two
          exact h1.trans (mul_le_mul_of_nonneg_left hZS
            (mul_nonneg hC0.le (Real.sqrt_nonneg _)))
      _ = 2 * C0 ^ 2 * Real.sqrt (γ * S) := by
          rw [Real.sqrt_mul hγ]
          ring
  have hcoef : ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
      ((j.choose a * (j - a).choose b : ℕ) : ℝ) = 3 ^ j := by
    have h3 := commute_trinomial (1 : ℝ) 1 1 j
    simp only [one_pow, mul_one] at h3
    rw [show (1 : ℝ) + 1 + 1 = 3 by norm_num] at h3
    exact h3.symm
  unfold srcDrift
  refine (commute_norms_sum hmass _ _ _ _).trans ?_
  calc _ ≤ ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
        ((j.choose a * (j - a).choose b : ℕ) : ℝ) * (2 * C0 ^ 2 * Real.sqrt (γ * S)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        have hb' : b ≤ j - a := by
          have := Finset.mem_range.1 hb
          omega
        rw [commute_coeff ha' hb', Complex.ofReal_natCast, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hterm a ha b hb) (Nat.cast_nonneg _)
    _ = 2 * C0 ^ 2 * 3 ^ j * Real.sqrt (γ * S) := by
        simp only [← Finset.sum_mul]
        rw [hcoef]
        ring

end AndersonEdge
