module

public import Anderson2D.Free.RealMap
public import Anderson2D.Free.Block

/-!
# The bounds (12.8) of Lemma 6

The four bounds of (12.8) for the free kernel with a real diagonal displacement, including the
weight `ρ_u^{1/16}`.
-/

@[expose] public section

open scoped Real
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

open Finset

/-! ### Norms in `μ` -/

section Norms

variable {L : ℕ} [NeZero L]

private lemma real_sum_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site L → ℂ) :
    0 ≤ η * ∑ x, ‖f x‖ ^ p :=
  mul_nonneg hη (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- `‖f‖_{p,μ} ≥ 0`. -/
private lemma real_muNorm_nonneg {η p : ℝ} (hη : 0 ≤ η) (f : Site L → ℂ) :
    0 ≤ muNorm L η p f :=
  Real.rpow_nonneg (real_sum_nonneg hη p f) _

/-- `‖f‖_{p,μ}^p = η Σ |f|^p`. -/
private lemma real_muNorm_rpow {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (f : Site L → ℂ) :
    muNorm L η p f ^ p = η * ∑ x, ‖f x‖ ^ p := by
  rw [muNorm, ← Real.rpow_mul (real_sum_nonneg hη p f), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Pointwise domination `|a| ≤ c|b|` gives `‖a‖_{p,μ} ≤ c‖b‖_{p,μ}`. -/
private lemma real_muNorm_le {η p c : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hc : 0 ≤ c)
    {a b : Site L → ℂ} (hab : ∀ x, ‖a x‖ ≤ c * ‖b x‖) :
    muNorm L η p a ≤ c * muNorm L η p b := by
  have h0 : ∑ x, ‖a x‖ ^ p ≤ c ^ p * ∑ x, ‖b x‖ ^ p := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Real.mul_rpow hc (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hab x) hp.le
  have h1 : η * ∑ x, ‖a x‖ ^ p ≤ c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by
    calc η * ∑ x, ‖a x‖ ^ p ≤ η * (c ^ p * ∑ x, ‖b x‖ ^ p) :=
          mul_le_mul_of_nonneg_left h0 hη
      _ = c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by ring
  calc muNorm L η p a ≤ (c ^ p * (η * ∑ x, ‖b x‖ ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (real_sum_nonneg hη p a) h1 (by positivity)
    _ = c * muNorm L η p b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) (real_sum_nonneg hη p b),
          ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one, muNorm]

/-- Minkowski's inequality in `μ`: `|c| ≤ |a| + |b|` gives `‖c‖_{p,μ} ≤ ‖a‖_{p,μ} + ‖b‖_{p,μ}`
for `p ≥ 1`. -/
private lemma real_muNorm_tri {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p) {a b c : Site L → ℂ}
    (habc : ∀ x, ‖c x‖ ≤ ‖a x‖ + ‖b x‖) :
    muNorm L η p c ≤ muNorm L η p a + muNorm L η p b := by
  have hp0 : 0 < p := by linarith
  have hS : ∀ g : Site L → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∑ x, g x ^ p := fun g hg =>
    sum_nonneg fun x _ => Real.rpow_nonneg (hg x) _
  have hmono : muNorm L η p c ≤ (η * ∑ x, (‖a x‖ + ‖b x‖) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (real_sum_nonneg hη p c)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        Real.rpow_le_rpow (norm_nonneg _) (habc x) hp0.le) hη) (by positivity)
  have hmk := Real.Lp_add_le_of_nonneg (s := univ) (f := fun x => ‖a x‖)
    (g := fun x => ‖b x‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  refine hmono.trans ?_
  rw [Real.mul_rpow hη (hS _ fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)), muNorm,
    muNorm, Real.mul_rpow hη (hS _ fun x => norm_nonneg _),
    Real.mul_rpow hη (hS _ fun x => norm_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left hmk (Real.rpow_nonneg hη _)

/-- Minkowski's inequality in `μ` for a finite sum of functions, `p ≥ 1`. -/
private lemma real_muNorm_sum_le {ι : Type*} {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p)
    (s : Finset ι) (V : ι → Site L → ℂ) :
    muNorm L η p (fun y => ∑ m ∈ s, V m y) ≤ ∑ m ∈ s, muNorm L η p (V m) := by
  classical
  have hp0 : 0 < p := by linarith
  refine Finset.induction_on s ?_ ?_
  · simp only [sum_empty, muNorm, norm_zero, Real.zero_rpow hp0.ne', sum_const_zero, mul_zero,
      Real.zero_rpow (one_div_pos.2 hp0).ne', le_refl]
  · intro a s ha ih
    simp only [sum_insert ha]
    exact (real_muNorm_tri hη hp fun y => norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- `‖ |a|^s ‖_{q,μ} = ‖a‖_{p,μ}^s` for `q s = p`. -/
private lemma real_muNorm_pow_norm {η p s q : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hq : 0 < q)
    (hqs : q * s = p) (a : Site L → ℂ) :
    muNorm L η q (fun x => ((‖a x‖ ^ s : ℝ) : ℂ)) = muNorm L η p a ^ s := by
  have hp : 0 < p := hqs ▸ mul_pos hq hs
  have e : ∀ x, ‖(((‖a x‖ ^ s : ℝ)) : ℂ)‖ ^ q = ‖a x‖ ^ p := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_comm, hqs]
  simp only [muNorm, e]
  rw [← Real.rpow_mul (real_sum_nonneg hη p a)]
  congr 1
  rw [← hqs]
  field_simp

/-- Hölder's inequality for products in `μ`: `‖ab‖_{r,μ} ≤ ‖a‖_{p,μ}‖b‖_{q,μ}` for
`1/r = 1/p + 1/q`. -/
private lemma real_holder {η r p q : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hrpq : 1 / r = 1 / p + 1 / q) (a b : Site L → ℂ) :
    muNorm L η r (fun x => a x * b x) ≤ muNorm L η p a * muNorm L η q b := by
  have hc : (p / r).HolderConjugate (q / r) := by
    refine ⟨?_, div_pos hp hr, div_pos hq hr⟩
    rw [inv_div, inv_div, inv_one]
    have : r / p + r / q = r * (1 / p + 1 / q) := by ring
    rw [this, ← hrpq, mul_one_div_cancel hr.ne']
  have h := hls_mu_holder hη hc (fun x => ((‖a x‖ ^ r : ℝ) : ℂ))
    (fun x => ((‖b x‖ ^ r : ℝ) : ℂ))
  rw [real_muNorm_pow_norm hη hr (div_pos hp hr) (div_mul_cancel₀ p hr.ne') a,
    real_muNorm_pow_norm hη hr (div_pos hq hr) (div_mul_cancel₀ q hr.ne') b,
    ← Real.mul_rpow (real_muNorm_nonneg hη a) (real_muNorm_nonneg hη b)] at h
  have hl : η * ∑ x, ‖(((‖a x‖ ^ r : ℝ)) : ℂ)‖ * ‖(((‖b x‖ ^ r : ℝ)) : ℂ)‖ =
      muNorm L η r (fun x => a x * b x) ^ r := by
    rw [real_muNorm_rpow hη hr]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hl] at h
  exact (Real.rpow_le_rpow_iff (real_muNorm_nonneg hη _)
    (mul_nonneg (real_muNorm_nonneg hη a) (real_muNorm_nonneg hη b)) hr).1 h

end Norms

/-! ### Integral operators in `μ` and the two resolvent identities -/

section Operators

variable {L : ℕ} [NeZero L]

/-- The integral operator in `μ` as a matrix-vector product: `K f = η (K *ᵥ f)`. -/
private lemma real_muApply_eq (η : ℝ) (K : Matrix (Site L) (Site L) ℂ) (f : Site L → ℂ) :
    muApply L η K f = (η : ℂ) • (K.mulVec f) := by
  funext x
  simp [muApply, Matrix.mulVec, dotProduct]

/-- The operator of a weighted kernel: `(w K v) f = w · K(v f)`. -/
private lemma real_muApply_weighted (η : ℝ) (w v : Site L → ℝ)
    (K : Matrix (Site L) (Site L) ℂ) (f : Site L → ℂ) :
    muApply L η (weightedKernel L w v K) f =
      fun x => (w x : ℂ) * muApply L η K (fun y => (v y : ℂ) * f y) x := by
  funext x
  simp only [muApply, weightedKernel, Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

/-- The integral operator in `μ` is additive. -/
private lemma real_muApply_add (η : ℝ) (K : Matrix (Site L) (Site L) ℂ) (a b : Site L → ℂ) :
    muApply L η K (fun w => a w + b w) = fun y => muApply L η K a y + muApply L η K b y := by
  funext y
  simp only [muApply, mul_add, sum_add_distrib]

/-- `A_h = A_* − A_*[h]A_h` in `μ`. -/
private lemma real_eq_left (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) (f : Site L → ℂ) :
    muApply L z.im (realKernel L z h) f = muApply L z.im (freeKernel L z) f -
      muApply L z.im (freeKernel L z)
        (fun y => (h y : ℂ) * muApply L z.im (realKernel L z h) f y) := by
  set F := freeKernel L z
  set G := realKernel L z h
  set D : Matrix (Site L) (Site L) ℂ := Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ))
    with hD
  set B : Matrix (Site L) (Site L) ℂ := hopping L - z • 1 with hB
  have hFB : F * B = 1 := mul_eq_one_comm.mp (hopping_sub_smul_mul_freeKernel z hz.ne')
  have hMG : (B + D) * G = 1 := by
    have := realKernel_mul L z hz h
    rwa [show hopping L + D - z • 1 = B + D by rw [hB]; abel] at this
  have key : G = F - F * D * G := by
    have e : F * ((B + D) * G) = F := by rw [hMG, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_add, hFB, Matrix.add_mul, Matrix.one_mul] at e
    calc G = (G + F * D * G) - F * D * G := by abel
      _ = F - F * D * G := by rw [e]
  simp only [real_muApply_eq]
  have hv : (fun y => (h y : ℂ) * ((z.im : ℂ) • (G.mulVec f)) y) = D.mulVec (G.mulVec f) := by
    funext y
    rw [hD, Matrix.mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← smul_sub, ← Matrix.sub_mulVec, ← key]

/-- `A_h = A_* − A_h[h]A_*` in `μ`. -/
private lemma real_eq_right (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) (f : Site L → ℂ) :
    muApply L z.im (realKernel L z h) f = muApply L z.im (freeKernel L z) f -
      muApply L z.im (realKernel L z h)
        (fun y => (h y : ℂ) * muApply L z.im (freeKernel L z) f y) := by
  set F := freeKernel L z
  set G := realKernel L z h
  set D : Matrix (Site L) (Site L) ℂ := Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ))
    with hD
  set B : Matrix (Site L) (Site L) ℂ := hopping L - z • 1 with hB
  have hBF : B * F = 1 := hopping_sub_smul_mul_freeKernel z hz.ne'
  have hGM : G * (B + D) = 1 := by
    have := mul_eq_one_comm.mp (realKernel_mul L z hz h)
    rwa [show hopping L + D - z • 1 = B + D by rw [hB]; abel] at this
  have key : G = F - G * D * F := by
    have e : (G * (B + D)) * F = F := by rw [hGM, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hBF, Matrix.mul_one] at e
    calc G = (G + G * D * F) - G * D * F := by abel
      _ = F - G * D * F := by rw [e]
  simp only [real_muApply_eq]
  have hv : (fun y => (h y : ℂ) * ((z.im : ℂ) • (F.mulVec f)) y) = D.mulVec (F.mulVec f) := by
    funext y
    rw [hD, Matrix.mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← smul_sub, ← Matrix.sub_mulVec, ← key]

end Operators

/-! ### The weighted identity and absorption -/

section Absorb

variable {L : ℕ} [NeZero L]

/-- Absorption for the weight `W`: with `κ(y, w) W(w) = W(y) − W(w)`, the operator
`D = (W A_* W⁻¹ − A_*)[h]` of kernel `κ(y, w) F(y, w) h(w)`, `‖D‖_{4→4} ≤ δ`,
`‖A_h‖_{4/3→4} ≤ C_M`, `‖h‖_{2,μ} ≤ R₀` and `(1 + C_M R₀) δ ≤ 1/2`, one has
`‖W A_h φ‖_{4,μ} ≤ 2(1 + C_M R₀)‖W A_* φ‖_{4,μ}`. -/
private lemma real_absorb (z : ℂ) (hz : 0 < z.im) {CM R₀ δ : ℝ} (hCM : 0 ≤ CM) (hR₀ : 0 ≤ R₀)
    (h : Site L → ℝ) (hh : muNorm L z.im 2 (fun y => (h y : ℂ)) ≤ R₀)
    (c1 : MuBounded L z.im (4 / 3) 4 CM (realKernel L z h))
    (W : Site L → ℝ) (κ : Site L → Site L → ℝ) (hκ : ∀ y w, κ y w * W w = W y - W w)
    (hD : ∀ g : Site L → ℂ, muNorm L z.im 4 (fun y => (z.im : ℂ) *
      ∑ w, (κ y w : ℂ) * freeKernel L z y w * ((h w : ℂ) * g w)) ≤ δ * muNorm L z.im 4 g)
    (hδ : (1 + CM * R₀) * δ ≤ 1 / 2) (φ : Site L → ℂ) :
    muNorm L z.im 4 (fun y => (W y : ℂ) * muApply L z.im (realKernel L z h) φ y) ≤
      2 * (1 + CM * R₀) *
        muNorm L z.im 4 (fun y => (W y : ℂ) * muApply L z.im (freeKernel L z) φ y) := by
  set η := z.im with hηdef
  have hη := hz.le
  set F := freeKernel L z
  set G := realKernel L z h
  set Gφ := muApply L η G φ with hGφ
  set Fφ := muApply L η F φ with hFφ
  set g : Site L → ℂ := fun y => (W y : ℂ) * Gφ y with hg
  set a : Site L → ℂ := fun y => (W y : ℂ) * Fφ y with ha
  set Dg : Site L → ℂ := fun y => (η : ℂ) * ∑ w, (κ y w : ℂ) * F y w * ((h w : ℂ) * g w)
    with hDg
  set v : Site L → ℂ := fun y => a y - Dg y with hv
  -- `g + A_*[h] g = W A_* φ − D g`
  have hv1 : ∀ y, g y + muApply L η F (fun w => (h w : ℂ) * g w) y = v y := by
    intro y
    have hl : Gφ y = Fφ y - muApply L η F (fun w => (h w : ℂ) * Gφ w) y :=
      congrFun (real_eq_left z hz h φ) y
    have key : (W y : ℂ) * muApply L η F (fun w => (h w : ℂ) * Gφ w) y =
        muApply L η F (fun w => (h w : ℂ) * g w) y + Dg y := by
      simp only [muApply, hDg, hg, ← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      have hκc : (κ y w : ℂ) * (W w : ℂ) = (W y : ℂ) - (W w : ℂ) := by exact_mod_cast hκ y w
      linear_combination (-(↑η * F y w * (h w : ℂ) * Gφ w)) * hκc
    change (W y : ℂ) * Gφ y + muApply L η F (fun w => (h w : ℂ) * g w) y =
      (W y : ℂ) * Fφ y - Dg y
    rw [hl]
    linear_combination (-1 : ℂ) * key
  -- `g = v − A_h[h] v`
  have hv2 : ∀ y, g y = v y - muApply L η G (fun w => (h w : ℂ) * v w) y := by
    intro y
    have e1 : (fun w => (h w : ℂ) * v w) = fun w => (h w : ℂ) * g w +
        (h w : ℂ) * muApply L η F (fun w => (h w : ℂ) * g w) w := by
      funext w
      rw [← hv1 w]
      ring
    have hr : muApply L η G (fun w => (h w : ℂ) * g w) y =
        muApply L η F (fun w => (h w : ℂ) * g w) y -
          muApply L η G (fun w => (h w : ℂ) * muApply L η F (fun w => (h w : ℂ) * g w) w) y :=
      congrFun (real_eq_right z hz h (fun w => (h w : ℂ) * g w)) y
    rw [e1, real_muApply_add, ← hv1 y]
    dsimp only
    rw [hr]
    ring
  have hN := fun (f : Site L → ℂ) => real_muNorm_nonneg (p := 4) hη f
  -- `‖g‖₄ ≤ (1 + C_M R₀)‖v‖₄`
  have hgv : muNorm L η 4 g ≤ (1 + CM * R₀) * muNorm L η 4 v := by
    have t1 : muNorm L η 4 g ≤ muNorm L η 4 v +
        muNorm L η 4 (muApply L η G (fun w => (h w : ℂ) * v w)) :=
      real_muNorm_tri hη (by norm_num) fun y => by rw [hv2 y]; exact norm_sub_le _ _
    have t2 : muNorm L η 4 (muApply L η G (fun w => (h w : ℂ) * v w)) ≤
        CM * (R₀ * muNorm L η 4 v) := by
      refine (c1 _).trans (mul_le_mul_of_nonneg_left ?_ hCM)
      refine (real_holder (r := 4 / 3) (p := 2) (q := 4) hη (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun y => (h y : ℂ)) v).trans ?_
      exact mul_le_mul_of_nonneg_right hh (hN v)
    linarith
  -- `‖v‖₄ ≤ ‖a‖₄ + δ‖g‖₄`
  have hva : muNorm L η 4 v ≤ muNorm L η 4 a + δ * muNorm L η 4 g := by
    refine (real_muNorm_tri hη (by norm_num) (a := a) (b := Dg)
      fun y => norm_sub_le _ _).trans ?_
    exact add_le_add le_rfl (hD g)
  have hK0 : 0 ≤ 1 + CM * R₀ := by positivity
  have hg0 := hN g
  have key : muNorm L η 4 g ≤ (1 + CM * R₀) * muNorm L η 4 a + 1 / 2 * muNorm L η 4 g := by
    calc muNorm L η 4 g ≤ (1 + CM * R₀) * (muNorm L η 4 a + δ * muNorm L η 4 g) :=
          hgv.trans (mul_le_mul_of_nonneg_left hva hK0)
      _ = (1 + CM * R₀) * muNorm L η 4 a + ((1 + CM * R₀) * δ) * muNorm L η 4 g := by ring
      _ ≤ (1 + CM * R₀) * muNorm L η 4 a + 1 / 2 * muNorm L η 4 g :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ hg0)
  linarith

end Absorb

/-! ### Blocks -/

section Blocks

variable {L : ℕ} [NeZero L]

/-- `P_k` takes the values `0` and `1`: `‖P_k(y) a‖^p = P_k(y)‖a‖^p`. -/
private lemma real_norm_ind {p : ℝ} (hp : 0 < p) (u : Site L) (k : ℕ) (y : Site L) (a : ℂ) :
    ‖(crossBlockInd L u k y : ℂ) * a‖ ^ p = crossBlockInd L u k y * ‖a‖ ^ p := by
  unfold crossBlockInd
  split_ifs <;> simp [Real.zero_rpow hp.ne']

/-- The blocks `P_{σ(k)}`, `k ∈ s`, with `σ` injective on `s`, overlap nowhere:
`Σ_{k∈s} Σ_y P_{σ(k)}(y) a(y) ≤ Σ_y a(y)` for `a ≥ 0`. -/
private lemma real_part (u : Site L) (s : Finset ℕ) (σ : ℕ → ℕ) (hσ : Set.InjOn σ s)
    (a : Site L → ℝ) (ha : ∀ y, 0 ≤ a y) :
    ∑ k ∈ s, ∑ y, crossBlockInd L u (σ k) y * a y ≤ ∑ y, a y := by
  classical
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  have h1 : ∑ k ∈ s, crossBlockInd L u (σ k) y ≤ 1 := by
    have e : ∑ k ∈ s, crossBlockInd L u (σ k) y =
        ((s.filter fun k => crossBlock L u y = σ k).card : ℝ) := by
      rw [← sum_boole]
      rfl
    rw [e]
    have : (s.filter fun k => crossBlock L u y = σ k).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      simp only [mem_filter] at ha hb
      exact hσ ha.1 hb.1 (ha.2.symm.trans hb.2)
    exact_mod_cast this
  calc (∑ k ∈ s, crossBlockInd L u (σ k) y) * a y ≤ 1 * a y :=
        mul_le_mul_of_nonneg_right h1 (ha y)
    _ = a y := one_mul _

/-- If at most one of the numbers `a_k`, `k ∈ s`, is nonzero, then
`|Σ_k a_k|^p ≤ Σ_k |a_k|^p`. -/
private lemma real_sum_rpow_single {s : Finset ℕ} {p : ℝ} (hp : 0 < p) (a : ℕ → ℂ)
    (ha : ∀ k ∈ s, ∀ k' ∈ s, a k ≠ 0 → a k' ≠ 0 → k = k') :
    ‖∑ k ∈ s, a k‖ ^ p ≤ ∑ k ∈ s, ‖a k‖ ^ p := by
  by_cases hex : ∃ k ∈ s, a k ≠ 0
  · obtain ⟨k, hk, hak⟩ := hex
    rw [sum_eq_single_of_mem k hk fun k' hk' hne => by
      by_contra h'
      exact hne (ha k' hk' k hk h' hak)]
    exact single_le_sum (f := fun k => ‖a k‖ ^ p)
      (fun k _ => Real.rpow_nonneg (norm_nonneg _) _) hk
  · have hz : ∀ k ∈ s, a k = 0 := fun k hk => by
      by_contra hne
      exact hex ⟨k, hk, hne⟩
    rw [sum_eq_zero hz, norm_zero, Real.zero_rpow hp.ne']
    exact sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _

/-- Disjoint outputs: if each `T_k` lives on the block `P_{out(k)}`, `out` and `inn` are injective
on `s`, and `‖T_k‖_{4,μ} ≤ A‖P_{inn(k)} g‖_{4,μ}`, then `‖Σ_k T_k‖_{4,μ} ≤ A‖g‖_{4,μ}`. -/
private lemma real_disjoint {η A : ℝ} (hη : 0 ≤ η) (hA : 0 ≤ A) (u : Site L) (s : Finset ℕ)
    (out inn : ℕ → ℕ) (hout : Set.InjOn out s) (hinn : Set.InjOn inn s)
    (T : ℕ → Site L → ℂ) (hT0 : ∀ k ∈ s, ∀ y, crossBlock L u y ≠ out k → T k y = 0)
    (g : Site L → ℂ)
    (hT : ∀ k ∈ s, muNorm L η 4 (T k) ≤
      A * muNorm L η 4 (fun y => (crossBlockInd L u (inn k) y : ℂ) * g y)) :
    muNorm L η 4 (fun y => ∑ k ∈ s, T k y) ≤ A * muNorm L η 4 g := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hpt : ∀ y, ‖∑ k ∈ s, T k y‖ ^ (4 : ℝ) ≤ ∑ k ∈ s, ‖T k y‖ ^ (4 : ℝ) := fun y =>
    real_sum_rpow_single h4 (fun k => T k y) fun k hk k' hk' h1 h2 => by
      have e1 : crossBlock L u y = out k := by
        by_contra hne
        exact h1 (hT0 k hk y hne)
      have e2 : crossBlock L u y = out k' := by
        by_contra hne
        exact h2 (hT0 k' hk' y hne)
      exact hout hk hk' (e1.symm.trans e2)
  have h1 : muNorm L η 4 (fun y => ∑ k ∈ s, T k y) ^ (4 : ℝ) ≤
      ∑ k ∈ s, muNorm L η 4 (T k) ^ (4 : ℝ) := by
    rw [real_muNorm_rpow hη h4]
    simp only [real_muNorm_rpow hη h4]
    rw [← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hpt y) hη
  have h2 : ∑ k ∈ s, muNorm L η 4 (T k) ^ (4 : ℝ) ≤ (A * muNorm L η 4 g) ^ (4 : ℝ) := by
    calc ∑ k ∈ s, muNorm L η 4 (T k) ^ (4 : ℝ)
        ≤ ∑ k ∈ s, (A * muNorm L η 4
            (fun y => (crossBlockInd L u (inn k) y : ℂ) * g y)) ^ (4 : ℝ) :=
          sum_le_sum fun k hk => Real.rpow_le_rpow (real_muNorm_nonneg hη _) (hT k hk) h4.le
      _ = A ^ (4 : ℝ) * ∑ k ∈ s, η * ∑ y, crossBlockInd L u (inn k) y * ‖g y‖ ^ (4 : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [Real.mul_rpow hA (real_muNorm_nonneg hη _), real_muNorm_rpow hη h4]
          simp only [real_norm_ind h4]
      _ ≤ A ^ (4 : ℝ) * (η * ∑ y, ‖g y‖ ^ (4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA _)
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (real_part u s inn hinn _ fun y => Real.rpow_nonneg (norm_nonneg _) _) hη
      _ = (A * muNorm L η 4 g) ^ (4 : ℝ) := by
          rw [Real.mul_rpow hA (real_muNorm_nonneg hη _), real_muNorm_rpow hη h4]
  exact (Real.rpow_le_rpow_iff (real_muNorm_nonneg hη _)
    (mul_nonneg hA (real_muNorm_nonneg hη _)) h4).1 (h1.trans h2)

/-- The coefficients of the blocks `P_j A_* P_k` in `D`, split by the sign of `j − k`: for
`a, b < K`, the pairs `(k + m, k)` and `(j, j + m + 1)` with `m, k, j < K` meet `(a, b)`
exactly once. -/
private lemma real_split (u y w : Site L) (c : ℕ → ℕ → ℝ) (K : ℕ)
    (ha : crossBlock L u y < K) (hb : crossBlock L u w < K) :
    (∑ m ∈ range K, ∑ k ∈ range K,
        c (k + m) k * (crossBlockInd L u (k + m) y * crossBlockInd L u k w)) +
      ∑ m ∈ range K, ∑ j ∈ range K,
        c j (j + m + 1) * (crossBlockInd L u j y * crossBlockInd L u (j + m + 1) w) =
      c (crossBlock L u y) (crossBlock L u w) := by
  set a := crossBlock L u y with hadef
  set b := crossBlock L u w with hbdef
  have h1 : ∀ m, ∑ k ∈ range K,
      c (k + m) k * (crossBlockInd L u (k + m) y * crossBlockInd L u k w) =
      if a = b + m then c a b else 0 := by
    intro m
    rw [sum_eq_single b]
    · simp only [crossBlockInd, ← hadef, ← hbdef, ite_true, mul_one]
      split_ifs with hab
      · rw [hab, mul_one]
      · rw [mul_zero]
    · intro k _ hk
      simp only [crossBlockInd, ← hbdef, ite_eq_right (Ne.symm hk), mul_zero]
    · intro hb'
      exact absurd (mem_range.2 hb) hb'
  have h2 : ∀ m, ∑ j ∈ range K,
      c j (j + m + 1) * (crossBlockInd L u j y * crossBlockInd L u (j + m + 1) w) =
      if b = a + m + 1 then c a b else 0 := by
    intro m
    rw [sum_eq_single a]
    · simp only [crossBlockInd, ← hadef, ← hbdef, ite_true, one_mul]
      split_ifs with hab
      · rw [hab, mul_one]
      · rw [mul_zero]
    · intro j _ hj
      simp only [crossBlockInd, ← hadef, ite_eq_right (Ne.symm hj), zero_mul, mul_zero]
    · intro ha'
      exact absurd (mem_range.2 ha) ha'
  simp only [h1, h2]
  rcases le_or_gt b a with hab | hab
  · rw [sum_eq_single (a - b), sum_eq_zero]
    · rw [ite_eq_left (by omega), add_zero]
    · intro m _
      rw [ite_eq_right (by omega)]
    · intro m _ hm
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_zero, sum_eq_single (b - a - 1)]
    · rw [ite_eq_left (by omega), zero_add]
    · intro m _ hm
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd (mem_range.2 (by omega)) h
    · intro m _
      rw [ite_eq_right (by omega)]

/-- The operator `D` with coefficients `c(k(y), k(w))` is the sum of its blocks
`c(j, k) P_j A_* P_k` over the pairs `(k + m, k)` and `(j, j + m + 1)`. -/
private lemma real_decomp (η : ℝ) (u : Site L) (F : Matrix (Site L) (Site L) ℂ)
    (c : ℕ → ℕ → ℝ) (K : ℕ) (hK : ∀ y, crossBlock L u y < K) (ψ : Site L → ℂ) (y : Site L) :
    (η : ℂ) * ∑ w, (c (crossBlock L u y) (crossBlock L u w) : ℂ) * F y w * ψ w =
      (∑ m ∈ range K, ∑ k ∈ range K, (c (k + m) k : ℂ) *
        muApply L η (weightedKernel L (crossBlockInd L u (k + m)) (crossBlockInd L u k) F) ψ y) +
      ∑ m ∈ range K, ∑ j ∈ range K, (c j (j + m + 1) : ℂ) *
        muApply L η (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u (j + m + 1)) F)
          ψ y := by
  have eA : ∑ m ∈ range K, ∑ k ∈ range K, (c (k + m) k : ℂ) *
      muApply L η (weightedKernel L (crossBlockInd L u (k + m)) (crossBlockInd L u k) F) ψ y =
      ∑ w, ∑ m ∈ range K, ∑ k ∈ range K, (η : ℂ) * (c (k + m) k : ℂ) *
        ((crossBlockInd L u (k + m) y : ℂ) * (crossBlockInd L u k w : ℂ)) * F y w * ψ w := by
    calc _ = ∑ m ∈ range K, ∑ k ∈ range K, ∑ w, (η : ℂ) * (c (k + m) k : ℂ) *
          ((crossBlockInd L u (k + m) y : ℂ) * (crossBlockInd L u k w : ℂ)) * F y w * ψ w := by
          refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_
          simp only [muApply, weightedKernel, Matrix.of_apply, mul_sum]
          exact sum_congr rfl fun w _ => by ring
      _ = ∑ m ∈ range K, ∑ w, ∑ k ∈ range K, (η : ℂ) * (c (k + m) k : ℂ) *
          ((crossBlockInd L u (k + m) y : ℂ) * (crossBlockInd L u k w : ℂ)) * F y w * ψ w :=
          sum_congr rfl fun m _ => sum_comm
      _ = _ := sum_comm
  have eB : ∑ m ∈ range K, ∑ j ∈ range K, (c j (j + m + 1) : ℂ) *
      muApply L η (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u (j + m + 1)) F)
        ψ y =
      ∑ w, ∑ m ∈ range K, ∑ j ∈ range K, (η : ℂ) * (c j (j + m + 1) : ℂ) *
        ((crossBlockInd L u j y : ℂ) * (crossBlockInd L u (j + m + 1) w : ℂ)) * F y w * ψ w := by
    calc _ = ∑ m ∈ range K, ∑ j ∈ range K, ∑ w, (η : ℂ) * (c j (j + m + 1) : ℂ) *
          ((crossBlockInd L u j y : ℂ) * (crossBlockInd L u (j + m + 1) w : ℂ)) *
            F y w * ψ w := by
          refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
          simp only [muApply, weightedKernel, Matrix.of_apply, mul_sum]
          exact sum_congr rfl fun w _ => by ring
      _ = ∑ m ∈ range K, ∑ w, ∑ j ∈ range K, (η : ℂ) * (c j (j + m + 1) : ℂ) *
          ((crossBlockInd L u j y : ℂ) * (crossBlockInd L u (j + m + 1) w : ℂ)) *
            F y w * ψ w :=
          sum_congr rfl fun m _ => sum_comm
      _ = _ := sum_comm
  rw [eA, eB, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hs := real_split u y w c K (hK y) (hK w)
  have hsC : (c (crossBlock L u y) (crossBlock L u w) : ℂ) =
      (∑ m ∈ range K, ∑ k ∈ range K, (c (k + m) k : ℂ) *
        ((crossBlockInd L u (k + m) y : ℂ) * (crossBlockInd L u k w : ℂ))) +
      ∑ m ∈ range K, ∑ j ∈ range K, (c j (j + m + 1) : ℂ) *
        ((crossBlockInd L u j y : ℂ) * (crossBlockInd L u (j + m + 1) w : ℂ)) := by
    rw [← hs]
    push_cast
    rfl
  rw [hsC]
  simp only [mul_add, add_mul, mul_sum, sum_mul]
  congr 1 <;> exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring

end Blocks

/-! ### The weight `W_*` -/

section Weight

variable {L : ℕ} [NeZero L]

/-- `|2^x − 1| ≤ 2^{|x|}`. -/
private lemma real_two_rpow_sub_one (x : ℝ) : |(2 : ℝ) ^ x - 1| ≤ (2 : ℝ) ^ |x| := by
  have h3 : 1 ≤ (2 : ℝ) ^ |x| := Real.one_le_rpow (by norm_num) (abs_nonneg x)
  rcases le_or_gt 0 x with hx | hx
  · have h1 : 1 ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
    linarith
  · have h1 : (2 : ℝ) ^ x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hx
    have h2 : 0 < (2 : ℝ) ^ x := by positivity
    rw [abs_of_neg (by linarith)]
    linarith

/-- The block index `l(k)` of the proof of Lemma 6 [fr:real]: increments one, except within
distance `m₀` of the exceptional indices `E` (at most `N` of them), where they are zero. Then
`|l(j) − l(k)| ≤ |j − k|`, `l(j) = l(k)` for `k ∈ E` and `|j − k| ≤ m₀`, and
`l(k) ≤ k ≤ l(k) + 2 m₀ N`. -/
private lemma real_lr (Ex : Finset ℕ) (m₀ N : ℕ) (hEx : Ex.card ≤ N) :
    ∃ lr : ℕ → ℝ, (∀ j k : ℕ, |lr j - lr k| ≤ |(j : ℝ) - k|) ∧
      (∀ j k : ℕ, k ∈ Ex → |(j : ℝ) - k| ≤ m₀ → lr j = lr k) ∧
      ∀ k : ℕ, lr k ≤ k ∧ (k : ℝ) ≤ lr k + 2 * m₀ * N := by
  classical
  set Z : ℕ → Prop := fun i => ∃ e ∈ Ex, e ≤ i + m₀ ∧ i < e + m₀ with hZ
  set δ : ℕ → ℝ := fun i => if Z i then 0 else 1 with hδ
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by
    simp only [hδ]
    split_ifs <;> norm_num
  have hδ1 : ∀ i, δ i ≤ 1 := fun i => by
    simp only [hδ]
    split_ifs <;> norm_num
  have hmono : ∀ k j : ℕ, k ≤ j → 0 ≤ (∑ i ∈ range j, δ i) - ∑ i ∈ range k, δ i ∧
      (∑ i ∈ range j, δ i) - ∑ i ∈ range k, δ i ≤ (j : ℝ) - k := by
    intro k j hkj
    rw [← sum_range_add_sum_Ico δ hkj, add_sub_cancel_left]
    refine ⟨sum_nonneg fun i _ => hδ0 i, ?_⟩
    calc ∑ i ∈ Ico k j, δ i ≤ ∑ i ∈ Ico k j, (1 : ℝ) := sum_le_sum fun i _ => hδ1 i
      _ = (j : ℝ) - k := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hkj]
  have hzero : ∀ a b : ℕ, a ≤ b → (∀ i ∈ Ico a b, Z i) →
      (∑ i ∈ range b, δ i) = ∑ i ∈ range a, δ i := by
    intro a b hab hZab
    rw [← sum_range_add_sum_Ico δ hab,
      sum_eq_zero (s := Ico a b) fun i hi => by simp only [hδ, ite_eq_left (hZab i hi)],
      add_zero]
  refine ⟨fun k => ∑ i ∈ range k, δ i, ?_, ?_, ?_⟩
  · intro j k
    dsimp only
    rcases le_total k j with hkj | hjk
    · obtain ⟨h1, h2⟩ := hmono k j hkj
      have : (k : ℝ) ≤ j := by exact_mod_cast hkj
      rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
      exact h2
    · obtain ⟨h1, h2⟩ := hmono j k hjk
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h2
  · intro j k hk hjk
    dsimp only
    rcases le_total k j with hkj | hjk'
    · have hj : (j : ℝ) - k ≤ m₀ := (le_abs_self _).trans hjk
      have hj' : j ≤ k + m₀ := by exact_mod_cast (by linarith : (j : ℝ) ≤ k + m₀)
      exact hzero k j hkj fun i hi => by
        rw [mem_Ico] at hi
        exact ⟨k, hk, by omega, by omega⟩
    · have hj : (k : ℝ) - j ≤ m₀ := by
        rw [abs_sub_comm] at hjk
        exact (le_abs_self _).trans hjk
      have hj' : k ≤ j + m₀ := by exact_mod_cast (by linarith : (k : ℝ) ≤ j + m₀)
      exact (hzero j k hjk' fun i hi => by
        rw [mem_Ico] at hi
        exact ⟨k, hk, by omega, by omega⟩).symm
  · intro k
    dsimp only
    have hsum : ∑ i ∈ range k, δ i = k - ((range k).filter Z).card := by
      have e : ∀ i, δ i = 1 - if Z i then 1 else 0 := fun i => by
        simp only [hδ]
        split_ifs <;> norm_num
      simp only [e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sum_boole]
    have hcard : ((range k).filter Z).card ≤ 2 * m₀ * N := by
      have hsub : (range k).filter Z ⊆ Ex.biUnion fun e => Ico (e - m₀) (e + m₀) := by
        intro i hi
        rw [mem_filter] at hi
        obtain ⟨-, e, he, h1, h2⟩ := hi
        exact mem_biUnion.2 ⟨e, he, mem_Ico.2 ⟨by omega, h2⟩⟩
      calc ((range k).filter Z).card
          ≤ (Ex.biUnion fun e => Ico (e - m₀) (e + m₀)).card := card_le_card hsub
        _ ≤ ∑ e ∈ Ex, (Ico (e - m₀) (e + m₀)).card := card_biUnion_le
        _ ≤ ∑ _e ∈ Ex, 2 * m₀ := sum_le_sum fun e _ => by rw [Nat.card_Ico]; omega
        _ = Ex.card * (2 * m₀) := by rw [sum_const, smul_eq_mul]
        _ ≤ N * (2 * m₀) := Nat.mul_le_mul_right _ hEx
        _ = 2 * m₀ * N := by ring
    have hc : (((range k).filter Z).card : ℝ) ≤ 2 * m₀ * N := by exact_mod_cast hcard
    have hc0 : (0 : ℝ) ≤ ((range k).filter Z).card := Nat.cast_nonneg _
    rw [hsum]
    constructor <;> linarith

/-- The number of exceptional indices `k < K`, those with `‖P_k h‖_{2,μ} > ε`, is at most
`⌈R₀²/ε²⌉` when `‖h‖_{2,μ} ≤ R₀`. -/
private lemma real_count {η ε R₀ : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) (u : Site L) (h : Site L → ℝ)
    (hh : muNorm L η 2 (fun y => (h y : ℂ)) ≤ R₀) (K : ℕ) :
    ((range K).filter fun k =>
      ε < muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y)).card ≤
        ⌈R₀ ^ 2 / ε ^ 2⌉₊ := by
  classical
  set Ex := (range K).filter fun k =>
    ε < muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) with hExdef
  have h2 : (0 : ℝ) < 2 := two_pos
  have hsum : (Ex.card : ℝ) * ε ^ 2 ≤ R₀ ^ 2 := by
    calc (Ex.card : ℝ) * ε ^ 2
        ≤ ∑ k ∈ Ex, muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) ^ (2 : ℝ) := by
          rw [← nsmul_eq_mul]
          refine card_nsmul_le_sum _ _ _ fun k hk => ?_
          have := (mem_filter.1 hk).2
          rw [Real.rpow_two]
          exact pow_le_pow_left₀ hε.le this.le 2
      _ = ∑ k ∈ Ex, η * ∑ y, crossBlockInd L u k y * ‖(h y : ℂ)‖ ^ (2 : ℝ) :=
          sum_congr rfl fun k _ => by
            rw [real_muNorm_rpow hη h2]
            simp only [real_norm_ind h2]
      _ = η * ∑ k ∈ Ex, ∑ y, crossBlockInd L u (id k) y * ‖(h y : ℂ)‖ ^ (2 : ℝ) := by
          rw [mul_sum]
          rfl
      _ ≤ η * ∑ y, ‖(h y : ℂ)‖ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (real_part u Ex id (Set.injOn_id _) _ fun y =>
            Real.rpow_nonneg (norm_nonneg _) _) hη
      _ = muNorm L η 2 (fun y => (h y : ℂ)) ^ (2 : ℝ) := (real_muNorm_rpow hη h2 _).symm
      _ ≤ R₀ ^ (2 : ℝ) := Real.rpow_le_rpow (real_muNorm_nonneg hη _) hh h2.le
      _ = R₀ ^ 2 := Real.rpow_two _
  have : (Ex.card : ℝ) ≤ R₀ ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hsum
  exact_mod_cast this.trans (Nat.le_ceil _)

/-- On the block `P_k` about `u`: `2^k ≤ ⟨j(y−u)⟩⟨n(y−u)⟩ ≤ 2^{k+2}`. -/
private lemma real_cw (u y : Site L) :
    (2 : ℝ) ^ crossBlock L u y ≤ crossWeight L y u ∧
      crossWeight L y u ≤ (2 : ℝ) ^ (crossBlock L u y + 2) := by
  set a := 1 + cyclicDist (y.1 + y.2) (u.1 + u.2) with hadef
  set b := 1 + cyclicDist (y.1 - y.2) (u.1 - u.2) with hbdef
  have hcw : crossWeight L y u = (a : ℝ) * b := by
    simp only [crossWeight, hadef, hbdef]
    push_cast
    ring
  have hblk : crossBlock L u y = Nat.log 2 a + Nat.log 2 b := rfl
  have ha1 := Nat.pow_log_le_self 2 (show a ≠ 0 by omega)
  have hb1 := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
  have ha2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have hb2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
  rw [hcw, hblk]
  constructor
  · rw [pow_add]
    exact_mod_cast Nat.mul_le_mul ha1 hb1
  · have : a * b ≤ 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
      Nat.mul_le_mul ha2.le hb2.le
    rw [show Nat.log 2 a + Nat.log 2 b + 2 = (Nat.log 2 a + 1) + (Nat.log 2 b + 1) by ring,
      pow_add]
    exact_mod_cast this

/-- `(2^n)^{1/16} = 2^{n/16}`. -/
private lemma real_pow_rpow (n : ℕ) : ((2 : ℝ) ^ n) ^ (1 / 16 : ℝ) = (2 : ℝ) ^ ((n : ℝ) / 16) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

end Weight

/-! ### The bound on `D` -/

section Dbound

variable {L : ℕ} [NeZero L]

/-- The coefficient bound: `|2^{(l(j)−l(k))/16} − 1| ‖P_k h‖_{2,μ} ≤ 2^{d/16}(ε + R₀ 1_{d > m₀})`
with `d = |j − k|`. -/
private lemma real_coef {η ε R₀ : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (u : Site L) (h : Site L → ℝ)
    (hh : muNorm L η 2 (fun y => (h y : ℂ)) ≤ R₀) (m₀ : ℕ) (lr : ℕ → ℝ)
    (hlr : ∀ j k : ℕ, |lr j - lr k| ≤ |(j : ℝ) - k|)
    (hexc : ∀ j k : ℕ, ε < muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) →
      |(j : ℝ) - k| ≤ m₀ → lr j = lr k)
    (j k d : ℕ) (hd : |(j : ℝ) - k| = d) :
    |(2 : ℝ) ^ ((lr j - lr k) / 16) - 1| *
        muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) ≤
      (2 : ℝ) ^ ((d : ℝ) / 16) * (ε + R₀ * if m₀ < d then 1 else 0) := by
  set a := muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) with hadef
  have ha : 0 ≤ a := real_muNorm_nonneg hη _
  have hc : |(2 : ℝ) ^ ((lr j - lr k) / 16) - 1| ≤ (2 : ℝ) ^ ((d : ℝ) / 16) := by
    refine (real_two_rpow_sub_one _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), ← hd]
    exact div_le_div_of_nonneg_right (hlr j k) (by norm_num)
  have hR : a ≤ R₀ := by
    refine (real_muNorm_le hη (by norm_num) zero_le_one fun y => ?_).trans
      (by rw [one_mul]; exact hh)
    rw [norm_mul, one_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    unfold crossBlockInd
    split_ifs <;> simp
  have h2 : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 16) := by positivity
  have hR0 : 0 ≤ R₀ := ha.trans hR
  have hI : 0 ≤ R₀ * (if m₀ < d then 1 else 0 : ℝ) := by
    split_ifs <;> simp [hR0]
  rcases le_or_gt a ε with hae | hae
  · calc |(2 : ℝ) ^ ((lr j - lr k) / 16) - 1| * a ≤ (2 : ℝ) ^ ((d : ℝ) / 16) * ε :=
          mul_le_mul hc hae ha h2
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hI) h2
  · by_cases hm : m₀ < d
    · rw [ite_eq_left hm, mul_one]
      calc |(2 : ℝ) ^ ((lr j - lr k) / 16) - 1| * a ≤ (2 : ℝ) ^ ((d : ℝ) / 16) * R₀ :=
            mul_le_mul hc hR ha h2
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε) h2
    · have hdm : (d : ℝ) ≤ m₀ := by exact_mod_cast not_lt.1 hm
      have := hexc j k hae (by rw [hd]; exact hdm)
      rw [this, sub_self, zero_div, Real.rpow_zero, sub_self, abs_zero, zero_mul]
      exact mul_nonneg h2 (add_nonneg hε hI)

/-- `(1 + d) 2^{−d/4} 2^{d/16} (ε + R₀ 1_{d > m₀}) ≤ 24 · 2^{−d/16}(ε + R₀ 2^{−m₀/16})`. -/
private lemma real_num (d : ℕ) {ε R₀ : ℝ} (hε : 0 ≤ ε) (hR₀ : 0 ≤ R₀) (m₀ : ℕ) :
    (1 + (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) / 4)) *
        ((2 : ℝ) ^ ((d : ℝ) / 16) * (ε + R₀ * if m₀ < d then 1 else 0)) ≤
      24 * (2 : ℝ) ^ (-(d : ℝ) / 16) * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) := by
  set t : ℝ := (d : ℝ) with htdef
  have ht : 0 ≤ t := Nat.cast_nonneg d
  have hlin : 1 + t ≤ 24 * (2 : ℝ) ^ (t / 16) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * (t / 16))
    have hl := Real.log_two_gt_d9
    nlinarith
  have e1 : (2 : ℝ) ^ (t / 16) * (2 : ℝ) ^ (-(t / 4)) * (2 : ℝ) ^ (t / 16) =
      (2 : ℝ) ^ (-t / 16) * (2 : ℝ) ^ (-t / 16) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    ring_nf
  have hp1 : 0 < (2 : ℝ) ^ (-t / 16) := by positivity
  have hX : (2 : ℝ) ^ (-t / 16) * (ε + R₀ * if m₀ < d then 1 else 0) ≤
      ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16) := by
    have hs1 : (2 : ℝ) ^ (-t / 16) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hm0 : 0 ≤ (2 : ℝ) ^ (-(m₀ : ℝ) / 16) := by positivity
    split_ifs with hm
    · have hmt : (m₀ : ℝ) < t := by rw [htdef]; exact_mod_cast hm
      have : (2 : ℝ) ^ (-t / 16) ≤ (2 : ℝ) ^ (-(m₀ : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [mul_one, mul_add]
      exact add_le_add (mul_le_of_le_one_left hε hs1)
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left this hR₀)
    · rw [mul_zero, add_zero]
      calc (2 : ℝ) ^ (-t / 16) * ε ≤ ε := mul_le_of_le_one_left hε hs1
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hR₀ hm0)
  have hY : 0 ≤ ε + R₀ * if m₀ < d then 1 else 0 := by
    split_ifs <;> simp [hε, hR₀, add_nonneg]
  calc (1 + t) * (2 : ℝ) ^ (-(t / 4)) * ((2 : ℝ) ^ (t / 16) * (ε + R₀ * if m₀ < d then 1 else 0))
      = ((1 + t) * (2 : ℝ) ^ (-(t / 4)) * (2 : ℝ) ^ (t / 16)) *
          (ε + R₀ * if m₀ < d then 1 else 0) := by ring
    _ ≤ (24 * (2 : ℝ) ^ (t / 16) * (2 : ℝ) ^ (-(t / 4)) * (2 : ℝ) ^ (t / 16)) *
          (ε + R₀ * if m₀ < d then 1 else 0) := by gcongr
    _ = 24 * (2 : ℝ) ^ (-t / 16) *
          ((2 : ℝ) ^ (-t / 16) * (ε + R₀ * if m₀ < d then 1 else 0)) := by
        rw [mul_assoc 24, mul_assoc 24, e1]
        ring
    _ ≤ 24 * (2 : ℝ) ^ (-t / 16) * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) := by gcongr

/-- One block of `D`: `‖c_{jk} P_j A_* P_k(h g)‖_{4,μ} ≤
24 C_B 2^{−d/16}(ε + R₀ 2^{−m₀/16}) ‖P_k g‖_{4,μ}`, `d = |j − k|`, from the block bound and
Hölder's inequality `‖P_k(h g)‖_{4/3,μ} ≤ ‖P_k h‖_{2,μ}‖P_k g‖_{4,μ}`. -/
private lemma real_term (z : ℂ) {CB ε R₀ : ℝ} (hη : 0 ≤ z.im) (hCB : 0 ≤ CB) (hε : 0 ≤ ε)
    (hR₀ : 0 ≤ R₀) (u : Site L) (h : Site L → ℝ)
    (hh : muNorm L z.im 2 (fun y => (h y : ℂ)) ≤ R₀) (m₀ : ℕ) (lr : ℕ → ℝ)
    (hlr : ∀ j k : ℕ, |lr j - lr k| ≤ |(j : ℝ) - k|)
    (hexc : ∀ j k : ℕ, ε < muNorm L z.im 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) →
      |(j : ℝ) - k| ≤ m₀ → lr j = lr k)
    (j k d : ℕ) (hd : |(j : ℝ) - k| = d)
    (hB : MuBounded L z.im (4 / 3) 4 (CB * (1 + |(j : ℝ) - k|) * (2 : ℝ) ^ (-(|(j : ℝ) - k| / 4)))
      (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u k) (freeKernel L z)))
    (g : Site L → ℂ) :
    muNorm L z.im 4 (fun y => (((2 : ℝ) ^ ((lr j - lr k) / 16) - 1 : ℝ) : ℂ) *
        muApply L z.im (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u k)
          (freeKernel L z)) (fun w => (h w : ℂ) * g w) y) ≤
      24 * CB * (2 : ℝ) ^ (-(d : ℝ) / 16) * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) *
        muNorm L z.im 4 (fun y => (crossBlockInd L u k y : ℂ) * g y) := by
  set η := z.im with hηdef
  set Kj := weightedKernel L (crossBlockInd L u j) (crossBlockInd L u k) (freeKernel L z)
    with hKj
  set c : ℝ := (2 : ℝ) ^ ((lr j - lr k) / 16) - 1 with hcdef
  set P := crossBlockInd L u k with hP
  have hidem : muApply L η Kj (fun w => (h w : ℂ) * g w) =
      muApply L η Kj (fun w => ((P w : ℂ) * h w) * ((P w : ℂ) * g w)) := by
    funext y
    simp only [muApply, hKj, weightedKernel, Matrix.of_apply]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    simp only [hP, crossBlockInd]
    split_ifs <;> simp
  have hc := real_coef hη hε u h hh m₀ lr hlr hexc j k d hd
  set a := muNorm L η 2 (fun y => (P y : ℂ) * h y) with hadef
  set b := muNorm L η 4 (fun y => (P y : ℂ) * g y) with hbdef
  have hb0 : 0 ≤ b := real_muNorm_nonneg hη _
  have ha0 : 0 ≤ a := real_muNorm_nonneg hη _
  have hbound : muNorm L η 4 (muApply L η Kj (fun w => (h w : ℂ) * g w)) ≤
      CB * (1 + (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) / 4)) * (a * b) := by
    rw [hidem]
    refine (hB _).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (real_holder (r := 4 / 3) (p := 2) (q := 4) hη
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _) (by positivity)
  have hnum := real_num d hε hR₀ m₀
  calc muNorm L η 4 (fun y => (c : ℂ) * muApply L η Kj (fun w => (h w : ℂ) * g w) y)
      ≤ |c| * muNorm L η 4 (muApply L η Kj (fun w => (h w : ℂ) * g w)) :=
        real_muNorm_le hη (by norm_num) (abs_nonneg c) fun y => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |c| * (CB * (1 + (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) / 4)) * (a * b)) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = CB * ((1 + (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) / 4)) * (|c| * a)) * b := by ring
    _ ≤ CB * ((1 + (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) / 4)) *
          ((2 : ℝ) ^ ((d : ℝ) / 16) * (ε + R₀ * if m₀ < d then 1 else 0))) * b := by
        gcongr
    _ ≤ CB * (24 * (2 : ℝ) ^ (-(d : ℝ) / 16) * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16))) * b := by
        gcongr
    _ = _ := by ring

/-- The bound on `D = (W_* A_* W_*⁻¹ − A_*)[h]` in the proof of Lemma 6 [fr:real]:
`‖D‖_{4→4} ≤ 48 C_B (ε + R₀ 2^{−m₀/16})/(1 − 2^{−1/16})`, from the block bound with disjoint
outputs for each difference `j − k`. -/
private lemma real_D (z : ℂ) (hz : 0 < z.im) {CB R₀ ε : ℝ} (hCB : 0 ≤ CB) (hR₀ : 0 ≤ R₀)
    (hε : 0 ≤ ε) (u : Site L)
    (hB : ∀ j k : ℕ, MuBounded L z.im (4 / 3) 4
      (CB * (1 + |(j : ℝ) - k|) * (2 : ℝ) ^ (-(|(j : ℝ) - k| / 4)))
      (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u k) (freeKernel L z)))
    (h : Site L → ℝ) (hh : muNorm L z.im 2 (fun y => (h y : ℂ)) ≤ R₀) (m₀ : ℕ) (lr : ℕ → ℝ)
    (hlr : ∀ j k : ℕ, |lr j - lr k| ≤ |(j : ℝ) - k|)
    (hexc : ∀ j k : ℕ, ε < muNorm L z.im 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) →
      |(j : ℝ) - k| ≤ m₀ → lr j = lr k)
    (g : Site L → ℂ) :
    muNorm L z.im 4 (fun y => (z.im : ℂ) * ∑ w,
      (((2 : ℝ) ^ ((lr (crossBlock L u y) - lr (crossBlock L u w)) / 16) - 1 : ℝ) : ℂ) *
        freeKernel L z y w * ((h w : ℂ) * g w)) ≤
      48 * CB * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 16)) *
        muNorm L z.im 4 g := by
  classical
  set η := z.im with hηdef
  have hη := hz.le
  set F := freeKernel L z with hF
  set c : ℕ → ℕ → ℝ := fun j k => (2 : ℝ) ^ ((lr j - lr k) / 16) - 1 with hcdef
  set X : ℝ := ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16) with hXdef
  have hX : 0 ≤ X := by positivity
  set s : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 16) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeom : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℝ) / 16) = s ^ m := fun m => by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  set K := univ.sup (crossBlock L u) + 1 with hKdef
  have hK : ∀ y, crossBlock L u y < K := fun y => Nat.lt_succ_of_le (le_sup (mem_univ y))
  set ψ : Site L → ℂ := fun w => (h w : ℂ) * g w with hψ
  set Tp : ℕ → ℕ → Site L → ℂ := fun m k y => (c (k + m) k : ℂ) *
    muApply L η (weightedKernel L (crossBlockInd L u (k + m)) (crossBlockInd L u k) F) ψ y
    with hTp
  set Tm : ℕ → ℕ → Site L → ℂ := fun m j y => (c j (j + m + 1) : ℂ) *
    muApply L η (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u (j + m + 1)) F) ψ y
    with hTm
  have hdec : (fun y => (η : ℂ) * ∑ w,
      (((2 : ℝ) ^ ((lr (crossBlock L u y) - lr (crossBlock L u w)) / 16) - 1 : ℝ) : ℂ) *
        F y w * ((h w : ℂ) * g w)) =
      fun y => (∑ m ∈ range K, ∑ k ∈ range K, Tp m k y) +
        ∑ m ∈ range K, ∑ j ∈ range K, Tm m j y :=
    funext fun y => real_decomp η u F c K hK ψ y
  rw [hdec]
  have hN := fun (f : Site L → ℂ) => real_muNorm_nonneg (p := 4) hη f
  have hTp_bd : ∀ m, muNorm L η 4 (fun y => ∑ k ∈ range K, Tp m k y) ≤
      24 * CB * s ^ m * X * muNorm L η 4 g := by
    intro m
    rw [← hgeom m]
    refine real_disjoint hη (by positivity) u (range K) (fun k => k + m) id
      (fun a _ b _ hab => by simpa using hab) (Set.injOn_id _) (Tp m) ?_ g ?_
    · intro k _ y hne
      simp only [hTp, muApply, weightedKernel, Matrix.of_apply, crossBlockInd, ite_eq_right hne,
        Complex.ofReal_zero, zero_mul, sum_const_zero, mul_zero]
    · intro k _
      exact real_term z hη hCB hε hR₀ u h hh m₀ lr hlr hexc (k + m) k m
        (by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)])
        (hB (k + m) k) g
  have hTm_bd : ∀ m, muNorm L η 4 (fun y => ∑ j ∈ range K, Tm m j y) ≤
      24 * CB * s ^ (m + 1) * X * muNorm L η 4 g := by
    intro m
    rw [← hgeom (m + 1)]
    refine real_disjoint hη (by positivity) u (range K) id (fun j => j + m + 1)
      (Set.injOn_id _) (fun a _ b _ hab => by simpa using hab) (Tm m) ?_ g ?_
    · intro j _ y hne
      have hne' : crossBlock L u y ≠ j := hne
      simp [hTm, muApply, weightedKernel, crossBlockInd, hne']
    · intro j _
      exact real_term z hη hCB hε hR₀ u h hh m₀ lr hlr hexc j (j + m + 1) (m + 1)
        (by
          rw [abs_sub_comm]
          push_cast
          rw [show (j : ℝ) + m + 1 - j = m + 1 by ring, abs_of_nonneg (by positivity)])
        (hB j (j + m + 1)) g
  have hsum : ∑ m ∈ range K, s ^ m ≤ 1 / (1 - s) := by
    rw [geom_sum_eq hs1.ne, show (s ^ K - 1) / (s - 1) = (1 - s ^ K) / (1 - s) by
      rw [← neg_sub, ← neg_sub 1 s, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hs0.le K]) (by linarith)
  have hsum' : ∑ m ∈ range K, s ^ (m + 1) ≤ 1 / (1 - s) :=
    (sum_le_sum fun m _ => pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_succ m)).trans hsum
  set B := 24 * CB * X * muNorm L η 4 g with hBdef
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (hN g)
  calc muNorm L η 4 (fun y => (∑ m ∈ range K, ∑ k ∈ range K, Tp m k y) +
        ∑ m ∈ range K, ∑ j ∈ range K, Tm m j y)
      ≤ muNorm L η 4 (fun y => ∑ m ∈ range K, ∑ k ∈ range K, Tp m k y) +
        muNorm L η 4 (fun y => ∑ m ∈ range K, ∑ j ∈ range K, Tm m j y) :=
        real_muNorm_tri hη (by norm_num) fun y => norm_add_le _ _
    _ ≤ (∑ m ∈ range K, muNorm L η 4 (fun y => ∑ k ∈ range K, Tp m k y)) +
        ∑ m ∈ range K, muNorm L η 4 (fun y => ∑ j ∈ range K, Tm m j y) :=
        add_le_add (real_muNorm_sum_le hη (by norm_num) _ _)
          (real_muNorm_sum_le hη (by norm_num) _ _)
    _ ≤ (∑ m ∈ range K, B * s ^ m) + ∑ m ∈ range K, B * s ^ (m + 1) := by
        refine add_le_add (sum_le_sum fun m _ => ?_) (sum_le_sum fun m _ => ?_)
        · exact (hTp_bd m).trans_eq (by rw [hBdef]; ring)
        · exact (hTm_bd m).trans_eq (by rw [hBdef]; ring)
    _ = B * (∑ m ∈ range K, s ^ m) + B * ∑ m ∈ range K, s ^ (m + 1) := by
        rw [mul_sum, mul_sum]
    _ ≤ B * (1 / (1 - s)) + B * (1 / (1 - s)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum hB0) (mul_le_mul_of_nonneg_left hsum' hB0)
    _ = 48 * CB * X / (1 - s) * muNorm L η 4 g := by
        rw [hBdef]
        field_simp
        ring

end Dbound

/-! ### Lemma 6 [fr:real], (12.8) [fr:pert] -/

section Close

variable {L : ℕ} [NeZero L]

/-- The weighted bound of (12.8) [fr:pert] at one `z`: `‖ρ_u^{1/16} A_h p_u‖_{2→4} ≤
2^{(2m₀N+2)/16} · 2(1 + C_M R₀) C_F`, `N = ⌈R₀²/ε²⌉`, from `‖A_h‖_{4/3→4} ≤ C_M`, the weighted
bound (12.9) [fr:map] at `b = 1/16` with constant `C_F`, the block bound with constant `C_B`, and
`ε`, `m₀` with `(1 + C_M R₀) · 48 C_B (ε + R₀ 2^{−m₀/16})/(1 − 2^{−1/16}) ≤ 1/2`. -/
private lemma real_clause4 (z : ℂ) (hz : 0 < z.im) {CM CF CB R₀ ε : ℝ} (hCM : 0 ≤ CM)
    (hCB : 0 ≤ CB) (hR₀ : 0 < R₀) (hε : 0 < ε) (m₀ : ℕ)
    (hδ : (1 + CM * R₀) * (48 * CB * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) /
      (1 - (2 : ℝ) ^ (-(1 : ℝ) / 16))) ≤ 1 / 2)
    (u : Site L)
    (c6 : MuBounded L z.im 2 4 CF (weightedKernel L
      (fun x => (z.im * crossWeight L x u) ^ (1 / 16 : ℝ)) (colProfile L z u) (freeKernel L z)))
    (hB : ∀ j k : ℕ, MuBounded L z.im (4 / 3) 4
      (CB * (1 + |(j : ℝ) - k|) * (2 : ℝ) ^ (-(|(j : ℝ) - k| / 4)))
      (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u k) (freeKernel L z)))
    (h : Site L → ℝ) (hh : muNorm L z.im 2 (fun y => (h y : ℂ)) ≤ R₀)
    (c1 : MuBounded L z.im (4 / 3) 4 CM (realKernel L z h)) :
    MuBounded L z.im 2 4
      ((2 : ℝ) ^ (((2 * m₀ * ⌈R₀ ^ 2 / ε ^ 2⌉₊ + 2 : ℕ) : ℝ) / 16) * (2 * (1 + CM * R₀)) * CF)
      (weightedKernel L (fun y => (z.im * crossWeight L y u) ^ (1 / 16 : ℝ))
        (colProfile L z u) (realKernel L z h)) := by
  classical
  set η := z.im with hηdef
  have hη := hz.le
  set N : ℕ := ⌈R₀ ^ 2 / ε ^ 2⌉₊ with hNdef
  set K := univ.sup (crossBlock L u) + 1 with hKdef
  have hK : ∀ y, crossBlock L u y < K := fun y => Nat.lt_succ_of_le (le_sup (mem_univ y))
  set Ex := (range K).filter fun k =>
    ε < muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) with hExdef
  have hcard : Ex.card ≤ N := real_count hη hε u h hh K
  obtain ⟨lr, hlr, hexc', hlk⟩ := real_lr Ex m₀ N hcard
  have hexc : ∀ j k : ℕ, ε < muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) →
      |(j : ℝ) - k| ≤ m₀ → lr j = lr k := by
    intro j k hk hjk
    refine hexc' j k (mem_filter.2 ⟨mem_range.2 ?_, hk⟩) hjk
    by_contra hkK
    have h0 : muNorm L η 2 (fun y => (crossBlockInd L u k y : ℂ) * h y) ≤
        0 * muNorm L η 2 (fun y => (h y : ℂ)) := by
      refine real_muNorm_le hη (by norm_num) le_rfl fun y => ?_
      have : crossBlock L u y ≠ k := fun e => hkK (e ▸ hK y)
      simp [crossBlockInd, this]
    rw [zero_mul] at h0
    linarith
  set W : Site L → ℝ := fun y => η ^ (1 / 16 : ℝ) * (2 : ℝ) ^ (lr (crossBlock L u y) / 16)
    with hWdef
  set κ : Site L → Site L → ℝ := fun y w =>
    (2 : ℝ) ^ ((lr (crossBlock L u y) - lr (crossBlock L u w)) / 16) - 1 with hκdef
  have hκ : ∀ y w, κ y w * W w = W y - W w := by
    intro y w
    simp only [hκdef, hWdef]
    have e : (2 : ℝ) ^ ((lr (crossBlock L u y) - lr (crossBlock L u w)) / 16) *
        (2 : ℝ) ^ (lr (crossBlock L u w) / 16) = (2 : ℝ) ^ (lr (crossBlock L u y) / 16) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    linear_combination (η ^ (1 / 16 : ℝ)) * e
  have hD : ∀ g : Site L → ℂ, muNorm L η 4 (fun y => (η : ℂ) *
      ∑ w, (κ y w : ℂ) * freeKernel L z y w * ((h w : ℂ) * g w)) ≤
      48 * CB * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 16)) *
        muNorm L η 4 g :=
    real_D z hz hCB hR₀.le hε.le u hB h hh m₀ lr hlr hexc
  set ρ : Site L → ℝ := fun y => (η * crossWeight L y u) ^ (1 / 16 : ℝ) with hρdef
  set cW : ℝ := (2 : ℝ) ^ (((2 * m₀ * N + 2 : ℕ) : ℝ) / 16) with hcWdef
  have hcW : 0 ≤ cW := by positivity
  have hη16 : 0 ≤ η ^ (1 / 16 : ℝ) := Real.rpow_nonneg hη _
  have hcw0 : ∀ y, 0 ≤ crossWeight L y u := fun y => by unfold crossWeight; positivity
  have hρ : ∀ y, ρ y = η ^ (1 / 16 : ℝ) * crossWeight L y u ^ (1 / 16 : ℝ) := fun y =>
    Real.mul_rpow hη (hcw0 y)
  -- `W_* ≤ ρ_u^{1/16}`
  have hWρ : ∀ y, W y ≤ ρ y := by
    intro y
    rw [hρ y]
    refine mul_le_mul_of_nonneg_left ?_ hη16
    calc (2 : ℝ) ^ (lr (crossBlock L u y) / 16)
        ≤ (2 : ℝ) ^ (((crossBlock L u y : ℕ) : ℝ) / 16) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right (hlk _).1 (by norm_num))
      _ = ((2 : ℝ) ^ crossBlock L u y) ^ (1 / 16 : ℝ) := (real_pow_rpow _).symm
      _ ≤ crossWeight L y u ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (real_cw u y).1 (by norm_num)
  -- `ρ_u^{1/16} ≤ c_W W_*`
  have hρW : ∀ y, ρ y ≤ cW * W y := by
    intro y
    rw [hρ y, hWdef, hcWdef]
    have h1 : crossWeight L y u ^ (1 / 16 : ℝ) ≤
        (2 : ℝ) ^ ((((crossBlock L u y + 2 : ℕ)) : ℝ) / 16) := by
      rw [← real_pow_rpow]
      exact Real.rpow_le_rpow (hcw0 y) (real_cw u y).2 (by norm_num)
    have h2 : (2 : ℝ) ^ ((((crossBlock L u y + 2 : ℕ)) : ℝ) / 16) ≤
        (2 : ℝ) ^ (((2 * m₀ * N + 2 : ℕ) : ℝ) / 16) *
          (2 : ℝ) ^ (lr (crossBlock L u y) / 16) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := (hlk (crossBlock L u y)).2
      push_cast
      linarith
    calc η ^ (1 / 16 : ℝ) * crossWeight L y u ^ (1 / 16 : ℝ)
        ≤ η ^ (1 / 16 : ℝ) * ((2 : ℝ) ^ (((2 * m₀ * N + 2 : ℕ) : ℝ) / 16) *
          (2 : ℝ) ^ (lr (crossBlock L u y) / 16)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hη16
      _ = _ := by ring
  have hW0 : ∀ y, 0 ≤ W y := fun y => by positivity
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => Real.rpow_nonneg (mul_nonneg hη (hcw0 y)) _
  intro f
  set φ : Site L → ℂ := fun y => (colProfile L z u y : ℂ) * f y with hφ
  have habs := real_absorb z hz hCM hR₀.le h hh c1 W κ hκ hD (by
    simpa only [] using hδ) φ
  have eG : muApply L η (weightedKernel L ρ (colProfile L z u) (realKernel L z h)) f =
      fun y => (ρ y : ℂ) * muApply L η (realKernel L z h) φ y := real_muApply_weighted _ _ _ _ _
  have eF : muApply L η (weightedKernel L ρ (colProfile L z u) (freeKernel L z)) f =
      fun y => (ρ y : ℂ) * muApply L η (freeKernel L z) φ y := real_muApply_weighted _ _ _ _ _
  have hF6 := c6 f
  rw [eF] at hF6
  rw [eG]
  have hK0 : 0 ≤ 2 * (1 + CM * R₀) := by positivity
  calc muNorm L η 4 (fun y => (ρ y : ℂ) * muApply L η (realKernel L z h) φ y)
      ≤ cW * muNorm L η 4 (fun y => (W y : ℂ) * muApply L η (realKernel L z h) φ y) :=
        real_muNorm_le hη (by norm_num) hcW fun y => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (hρ0 y), abs_of_nonneg (hW0 y), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hρW y) (norm_nonneg _)
    _ ≤ cW * (2 * (1 + CM * R₀) *
          muNorm L η 4 (fun y => (W y : ℂ) * muApply L η (freeKernel L z) φ y)) :=
        mul_le_mul_of_nonneg_left habs hcW
    _ ≤ cW * (2 * (1 + CM * R₀) *
          muNorm L η 4 (fun y => (ρ y : ℂ) * muApply L η (freeKernel L z) φ y)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) hcW
        refine (real_muNorm_le hη (by norm_num) zero_le_one fun y => ?_).trans_eq (one_mul _)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (hρ0 y), abs_of_nonneg (hW0 y), one_mul]
        exact mul_le_mul_of_nonneg_right (hWρ y) (norm_nonneg _)
    _ ≤ cW * (2 * (1 + CM * R₀) * (CF * muNorm L η 2 f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF6 hK0) hcW
    _ = cW * (2 * (1 + CM * R₀)) * CF * muNorm L η 2 f := by ring

end Close

/-- (12.8) [fr:pert] of Lemma 6 [fr:real] for every `z` with `0 < η`, `|α| + η ≤ r₀` and
`η²L ≥ 1`, every real `h` with `‖h‖_{2,μ} ≤ R₀` and all centres `x, u`. -/
theorem realKernel_bound : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ R₀ : ℝ, 0 < R₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ h : Site L → ℝ, muNorm L z.im 2 (fun y => (h y : ℂ)) ≤ R₀ → ∀ x u : Site L,
      MuBounded L z.im (4 / 3) 4 C (realKernel L z h) ∧
      MuBounded L z.im 2 2 C
        (weightedKernel L (colProfile L z x) (colProfile L z u) (realKernel L z h)) ∧
      MuBounded L z.im 2 4 C (weightedKernel L 1 (colProfile L z u) (realKernel L z h)) ∧
      MuBounded L z.im 2 4 C (weightedKernel L (fun y => (z.im * crossWeight L y u) ^ (1 / 16 : ℝ))
        (colProfile L z u) (realKernel L z h)) := by
  obtain ⟨rM, hrM, hM⟩ := realKernel_map
  obtain ⟨rF, CF, hrF, hCF, hF⟩ := freeKernel_map
  obtain ⟨rB, CB, hrB, hCB, hB⟩ := freeKernel_map_block
  refine ⟨min (min rM rF) rB, lt_min (lt_min hrM hrF) hrB, fun R₀ hR₀ => ?_⟩
  obtain ⟨CM, hCM, hM'⟩ := hM R₀ hR₀
  set K₀ : ℝ := 1 + CM * R₀ with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  set s : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 16) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set ε : ℝ := (1 - s) / (192 * CB * K₀) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos hε hR₀) hs1
  have hgeom : (2 : ℝ) ^ (-(m₀ : ℝ) / 16) = s ^ m₀ := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hRs : R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16) ≤ ε := by
    rw [hgeom]
    have := (lt_div_iff₀ hR₀).1 hm₀
    linarith
  have hδ : K₀ * (48 * CB * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) / (1 - s)) ≤ 1 / 2 := by
    have h1s : 0 < 1 - s := by linarith
    calc K₀ * (48 * CB * (ε + R₀ * (2 : ℝ) ^ (-(m₀ : ℝ) / 16)) / (1 - s))
        ≤ K₀ * (48 * CB * (ε + ε) / (1 - s)) := by gcongr
      _ = 1 / 2 := by
          rw [hεdef]
          field_simp
          ring
  set C₄ : ℝ := (2 : ℝ) ^ (((2 * m₀ * ⌈R₀ ^ 2 / ε ^ 2⌉₊ + 2 : ℕ) : ℝ) / 16) * (2 * K₀) * CF
    with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨CM + C₄, by positivity, fun L _ z hz hr hL h hh x u => ?_⟩
  have hrM' : |z.re| + z.im ≤ rM := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrF' : |z.re| + z.im ≤ rF := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrB' : |z.re| + z.im ≤ rB := hr.trans (min_le_right _ _)
  obtain ⟨b1, b2, b3⟩ := hM' L z hz hrM' hL h hh x u
  have c6 := (hF L z hz hrF' hL).2.2.2.2.2 u (1 / 16) ⟨by norm_num, le_rfl⟩
  have b4 := real_clause4 z hz hCM.le hCB.le hR₀ hε m₀ hδ u c6
    (hB L z hz hrB' hL u) h hh b1
  refine ⟨hls_muBounded_mono hz.le b1 (by linarith), hls_muBounded_mono hz.le b2 (by linarith),
    hls_muBounded_mono hz.le b3 (by linarith), hls_muBounded_mono hz.le b4 (by linarith)⟩

end Anderson2D.Free
