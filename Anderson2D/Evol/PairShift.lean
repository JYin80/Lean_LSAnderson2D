module

public import Anderson2D.Evol.TypicalImprove
public import Anderson2D.Evol.ShiftIdentity
public import Anderson2D.Free.Real

/-!
# Typical pairs and the deterministic estimates of §13.7

The typical-pair predicate (13.29) at one state, the states admissible for the comparison of
§13.7, and the deterministic estimates (13.30) and (13.31) between an actual and a typical state.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The typical pair and the admissible states -/

/-- `F₁φ` at a state with inverse `G̃`, for the operator `F₁` of `μ`-kernel `|(G̃ − F)_ij|²` of
§13.4, `μ = η` times counting measure, `η = Y/𝔪`. -/
def pairF1 (E 𝔪 : ℝ) (m : ℂ) (Gt : Matrix (Site l) (Site l) ℂ) (φ : Site l → ℝ) :
    Site l → ℂ :=
  fun i => (((1 / 𝔪 * m.im) * ∑ j, ‖Gt i j -
    freeKernel l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) i j‖ ^ 2 * φ j : ℝ) : ℂ)

/-- The squared Hilbert–Schmidt norm in `μ` of `p_o(𝖠 − A_*)p_x` at a state with inverse `G̃`,
the operator of `μ`-kernel `p_o(i)(G̃ − F)_ij p_x(j)` (§13.4). -/
def pairHS (E 𝔪 : ℝ) (m : ℂ) (Gt : Matrix (Site l) (Site l) ℂ) (o x : Site l) : ℝ :=
  (1 / 𝔪 * m.im) ^ 2 * ∑ i, ∑ j, ‖weightedKernel l
    (colProfile l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) o) (colProfile l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) x)
    (Gt - freeKernel l (E + ((1 / 𝔪 : ℝ) : ℂ) * m)) i j‖ ^ 2

/-- The typical-pair predicate (13.29) at one state with inverse `G̃`, for the pair
`(o, x)`: `‖w_x‖_{4,μ} + ‖F₁p_o²‖_{2,μ} + ‖F₁p_x²‖_{2,μ} ≤ Y^{−1/10}`, and
`‖p_o w_x‖_{2,μ}` plus the Hilbert–Schmidt norms of `p_o(𝖠 − A_*)p_x` and `p_o(𝖠 − A_*)p_o`
is at most `C₀`. -/
def PairTyp (E 𝔪 : ℝ) (m : ℂ) (Gt : Matrix (Site l) (Site l) ℂ) (o x : Site l) (C₀ : ℝ) :
    Prop :=
  muNorm l (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im 4 (wCol l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) Gt x) +
      muNorm l (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im 2
        (pairF1 E 𝔪 m Gt fun j => colProfile l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) o j ^ 2) +
      muNorm l (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im 2
        (pairF1 E 𝔪 m Gt fun j => colProfile l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) x j ^ 2) ≤
      m.im ^ (-(1 / 10 : ℝ)) ∧
    muNorm l (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im 2 (fun j =>
        (colProfile l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) o j : ℂ) *
          wCol l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) Gt x j) +
      Real.sqrt (pairHS E 𝔪 m Gt o x) + Real.sqrt (pairHS E 𝔪 m Gt o o) ≤ C₀

/-- A state `(Z, s, ν)` admissible for the comparison of §13.7: the node conditions of the
claim after (13.7) hold with margin `1/8` (so `ν` is a positive root of (4.2)),
`‖ν − m‖_∞ ≤ Y^{.7}`, and the three column tests (13.18) hold at level `T₁`. -/
def PairNode (E 𝔪 cg : ℝ) (m : ℂ) (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) (T₁ : ℝ) : Prop :=
  comparisonNode_margin E 𝔪 cg m (Z, s) ν ∧
    supNorm (fun x => ν x - m) ≤ m.im ^ (0.7 : ℝ) ∧
    ColTests l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) (fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹
      T₁ T₁ T₁

/-! ### Norms and integral operators in `μ` -/

/-- `η Σ |f|^p ≥ 0` for `η ≥ 0`. -/
private lemma ps_sum_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site l → ℂ) :
    0 ≤ η * ∑ x, ‖f x‖ ^ p :=
  mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- `‖f‖_{p,μ} ≥ 0`. -/
private lemma ps_nonneg {η p : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) : 0 ≤ muNorm l η p f :=
  Real.rpow_nonneg (ps_sum_nonneg hη p f) _

/-- `‖f‖_{p,μ}^p = η Σ |f|^p`. -/
private lemma ps_rpow {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (f : Site l → ℂ) :
    muNorm l η p f ^ p = η * ∑ x, ‖f x‖ ^ p := by
  rw [muNorm, ← Real.rpow_mul (ps_sum_nonneg hη p f), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- `‖f‖_{2,μ} = (η Σ |f|²)^{1/2}`. -/
private lemma ps_two_eq (η : ℝ) (f : Site l → ℂ) :
    muNorm l η 2 f = Real.sqrt (η * ∑ x, ‖f x‖ ^ 2) := by
  simp only [muNorm, Real.rpow_two, Real.sqrt_eq_rpow]

/-- `‖f‖_{4,μ}⁴ = η Σ |f|⁴`. -/
private lemma ps_four_pow {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 4 f ^ 4 = η * ∑ x, ‖f x‖ ^ 4 := by
  have h := ps_rpow (p := 4) hη (by norm_num) f
  have e : ∀ t : ℝ, t ^ (4 : ℝ) = t ^ 4 := fun t => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [e] using h

/-- `η Σ |f|⁴ ≤ c⁴` with `c ≥ 0` gives `‖f‖_{4,μ} ≤ c`. -/
private lemma ps_four_le {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) {f : Site l → ℂ}
    (h : η * ∑ x, ‖f x‖ ^ 4 ≤ c ^ 4) : muNorm l η 4 f ≤ c := by
  rw [← ps_four_pow hη f] at h
  exact (pow_le_pow_iff_left₀ (ps_nonneg hη f) hc (by norm_num)).1 h

/-- `η Σ |f|² ≤ c²` with `c ≥ 0` gives `‖f‖_{2,μ} ≤ c`. -/
private lemma ps_two_le {η c : ℝ} (hc : 0 ≤ c) {f : Site l → ℂ}
    (h : η * ∑ x, ‖f x‖ ^ 2 ≤ c ^ 2) : muNorm l η 2 f ≤ c := by
  rw [ps_two_eq]
  exact (Real.sqrt_le_left hc).2 h

/-- `‖f‖_{2,μ}² = η Σ |f|²` for `η ≥ 0`. -/
private lemma ps_two_sq {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 2 f ^ 2 = η * ∑ x, ‖f x‖ ^ 2 := by
  rw [ps_two_eq, Real.sq_sqrt (mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity))]

/-- Pointwise domination `|a| ≤ c|b|` gives `‖a‖_{p,μ} ≤ c‖b‖_{p,μ}`. -/
private lemma ps_le {η p c : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hc : 0 ≤ c)
    {a b : Site l → ℂ} (hab : ∀ x, ‖a x‖ ≤ c * ‖b x‖) :
    muNorm l η p a ≤ c * muNorm l η p b := by
  have h0 : ∑ x, ‖a x‖ ^ p ≤ c ^ p * ∑ x, ‖b x‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Real.mul_rpow hc (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hab x) hp.le
  have h1 : η * ∑ x, ‖a x‖ ^ p ≤ c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by
    calc η * ∑ x, ‖a x‖ ^ p ≤ η * (c ^ p * ∑ x, ‖b x‖ ^ p) :=
          mul_le_mul_of_nonneg_left h0 hη
      _ = c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by ring
  calc muNorm l η p a ≤ (c ^ p * (η * ∑ x, ‖b x‖ ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (ps_sum_nonneg hη p a) h1 (by positivity)
    _ = c * muNorm l η p b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) (ps_sum_nonneg hη p b),
          ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one, muNorm]

/-- Minkowski's inequality in `μ`: `|c| ≤ |a| + |b|` gives `‖c‖_{p,μ} ≤ ‖a‖_{p,μ} + ‖b‖_{p,μ}`
for `p ≥ 1`. -/
private lemma ps_tri {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p) {a b c : Site l → ℂ}
    (habc : ∀ x, ‖c x‖ ≤ ‖a x‖ + ‖b x‖) :
    muNorm l η p c ≤ muNorm l η p a + muNorm l η p b := by
  have hp0 : 0 < p := by linarith
  have hS : ∀ g : Site l → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∑ x, g x ^ p := fun g hg =>
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hg x) _
  have hmono : muNorm l η p c ≤ (η * ∑ x, (‖a x‖ + ‖b x‖) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (ps_sum_nonneg hη p c)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
        Real.rpow_le_rpow (norm_nonneg _) (habc x) hp0.le) hη) (by positivity)
  have hmk := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun x => ‖a x‖)
    (g := fun x => ‖b x‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  refine hmono.trans ?_
  rw [Real.mul_rpow hη (hS _ fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)), muNorm,
    muNorm, Real.mul_rpow hη (hS _ fun x => norm_nonneg _),
    Real.mul_rpow hη (hS _ fun x => norm_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left hmk (Real.rpow_nonneg hη _)

/-- Minkowski's inequality in `μ` for a finite sum of functions, `p ≥ 1`. -/
private lemma ps_sum_le {ι : Type*} {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p)
    (s : Finset ι) (V : ι → Site l → ℂ) :
    muNorm l η p (fun y => ∑ m ∈ s, V m y) ≤ ∑ m ∈ s, muNorm l η p (V m) := by
  classical
  have hp0 : 0 < p := by linarith
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, muNorm, norm_zero, Real.zero_rpow hp0.ne',
      Finset.sum_const_zero, mul_zero, Real.zero_rpow (one_div_pos.2 hp0).ne', le_refl]
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    exact (ps_tri hη hp fun y => norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- `‖ |a|^s ‖_{q,μ} = ‖a‖_{p,μ}^s` for `q s = p`. -/
private lemma ps_pow_norm {η p s q : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hq : 0 < q)
    (hqs : q * s = p) (a : Site l → ℂ) :
    muNorm l η q (fun x => ((‖a x‖ ^ s : ℝ) : ℂ)) = muNorm l η p a ^ s := by
  have hp : 0 < p := hqs ▸ mul_pos hq hs
  have e : ∀ x, ‖(((‖a x‖ ^ s : ℝ)) : ℂ)‖ ^ q = ‖a x‖ ^ p := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_comm, hqs]
  simp only [muNorm, e]
  rw [← Real.rpow_mul (ps_sum_nonneg hη p a)]
  congr 1
  rw [← hqs]
  field_simp

/-- Hölder's inequality for products in `μ`: `‖ab‖_{r,μ} ≤ ‖a‖_{p,μ}‖b‖_{q,μ}` for
`1/r = 1/p + 1/q`. -/
private lemma ps_holder {η r p q : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hrpq : 1 / r = 1 / p + 1 / q) (a b : Site l → ℂ) :
    muNorm l η r (fun x => a x * b x) ≤ muNorm l η p a * muNorm l η q b := by
  have hc : (p / r).HolderConjugate (q / r) := by
    refine ⟨?_, div_pos hp hr, div_pos hq hr⟩
    rw [inv_div, inv_div, inv_one]
    have : r / p + r / q = r * (1 / p + 1 / q) := by ring
    rw [this, ← hrpq, mul_one_div_cancel hr.ne']
  have h := hls_mu_holder hη hc (fun x => ((‖a x‖ ^ r : ℝ) : ℂ))
    (fun x => ((‖b x‖ ^ r : ℝ) : ℂ))
  rw [ps_pow_norm hη hr (div_pos hp hr) (div_mul_cancel₀ p hr.ne') a,
    ps_pow_norm hη hr (div_pos hq hr) (div_mul_cancel₀ q hr.ne') b,
    ← Real.mul_rpow (ps_nonneg hη a) (ps_nonneg hη b)] at h
  have hl : η * ∑ x, ‖(((‖a x‖ ^ r : ℝ)) : ℂ)‖ * ‖(((‖b x‖ ^ r : ℝ)) : ℂ)‖ =
      muNorm l η r (fun x => a x * b x) ^ r := by
    rw [ps_rpow hη hr]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hl] at h
  exact (Real.rpow_le_rpow_iff (ps_nonneg hη _)
    (mul_nonneg (ps_nonneg hη a) (ps_nonneg hη b)) hr).1 h

/-- `‖f‖_{4/3,μ}`-Hölder: `‖ab‖_{4/3,μ} ≤ ‖a‖_{2,μ}‖b‖_{4,μ}`. -/
private lemma ps_holder43 {η : ℝ} (hη : 0 ≤ η) (a b : Site l → ℂ) :
    muNorm l η (4 / 3) (fun x => a x * b x) ≤ muNorm l η 2 a * muNorm l η 4 b :=
  ps_holder hη (by norm_num) (by norm_num) (by norm_num) (by norm_num) a b

/-- `‖f̄‖_{p,μ} = ‖f‖_{p,μ}`. -/
private lemma ps_star {η p : ℝ} (g : Site l → ℂ) :
    muNorm l η p (fun x => star (g x)) = muNorm l η p g := by
  unfold muNorm
  simp_rw [norm_star]

/-- The integral operator in `μ` as a matrix-vector product: `K f = η (K *ᵥ f)`. -/
private lemma ps_apply_eq (η : ℝ) (K : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ) (x : Site l) :
    muApply l η K f x = (η : ℂ) * (K *ᵥ f) x := by
  simp [muApply, Matrix.mulVec, dotProduct]

/-- The operator of a weighted kernel: `(w K v) f = w · K(v f)`. -/
private lemma ps_weighted (η : ℝ) (w v : Site l → ℝ) (K : Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℂ) (x : Site l) :
    muApply l η (weightedKernel l w v K) f x =
      (w x : ℂ) * muApply l η K (fun y => (v y : ℂ) * f y) x := by
  simp only [muApply, weightedKernel, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The integral operator in `μ` is additive in the function. -/
private lemma ps_apply_add (η : ℝ) (K : Matrix (Site l) (Site l) ℂ) (a b : Site l → ℂ)
    (x : Site l) :
    muApply l η K (fun w => a w + b w) x = muApply l η K a x + muApply l η K b x := by
  simp only [muApply, mul_add, Finset.sum_add_distrib]

/-- The integral operator in `μ` is additive in the kernel. -/
private lemma ps_apply_sub_ker (η : ℝ) (K K' : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ)
    (x : Site l) : muApply l η (K - K') f x = muApply l η K f x - muApply l η K' f x := by
  simp only [muApply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- A bound for the transpose gives the same bound for the adjoint. -/
private lemma ps_conjTranspose {η p q C : ℝ} {K : Matrix (Site l) (Site l) ℂ}
    (h : MuBounded l η p q C Kᵀ) : MuBounded l η p q C Kᴴ := by
  intro g
  have e : muApply l η Kᴴ g =
      fun x => star (muApply l η Kᵀ (fun y => star (g y)) x) := by
    funext x
    simp only [muApply, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_mul',
      star_sum, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  rw [e, ps_star]
  simpa only [ps_star] using h (fun y => star (g y))

/-- Duality in `μ`: if `Kᵀ` maps `L²(μ) → L⁴(μ)` with constant `C`, then `K` maps
`L^{4/3}(μ) → L²(μ)` with constant `C`. -/
private lemma ps_dual {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) {K : Matrix (Site l) (Site l) ℂ}
    (h : MuBounded l η 2 4 C Kᵀ) : MuBounded l η (4 / 3) 2 C K := by
  intro f
  have hH := ps_conjTranspose h
  set g := muApply l η K f with hg
  have hadj := hls_mu_adjoint η K f g
  rw [← hg] at hadj
  have hsq : muNorm l η 2 g ^ 2 = ‖(η : ℂ) * ∑ x, star (g x) * g x‖ := by
    rw [ps_two_sq hη]
    have e : (η : ℂ) * ∑ x, star (g x) * g x = ((η * ∑ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [e, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity))]
  have hle : ‖(η : ℂ) * ∑ y, star (muApply l η Kᴴ g y) * f y‖ ≤
      η * ∑ y, ‖muApply l η Kᴴ g y‖ * ‖f y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hη
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [norm_mul, norm_star]
  have hc : (4 : ℝ).HolderConjugate (4 / 3) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hhold := hls_mu_holder hη hc (muApply l η Kᴴ g) f
  have hb := hH g
  have hN2 := ps_nonneg (p := 2) hη g
  have hN43 := ps_nonneg (p := 4 / 3) hη f
  have key : muNorm l η 2 g * muNorm l η 2 g ≤ muNorm l η 2 g * (C * muNorm l η (4 / 3) f) := by
    calc muNorm l η 2 g * muNorm l η 2 g = muNorm l η 2 g ^ 2 := by ring
      _ ≤ muNorm l η 4 (muApply l η Kᴴ g) * muNorm l η (4 / 3) f := by
          rw [hsq, hadj]; exact hle.trans hhold
      _ ≤ C * muNorm l η 2 g * muNorm l η (4 / 3) f :=
          mul_le_mul_of_nonneg_right hb hN43
      _ = muNorm l η 2 g * (C * muNorm l η (4 / 3) f) := by ring
  rcases hN2.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hC hN43
  · exact le_of_mul_le_mul_left key hpos

/-- A counting operator bound gives the same bound in `‖·‖_{2,μ}`. -/
private lemma ps_op {η t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) {M : Matrix (Site l) (Site l) ℂ}
    (hM : OpNormLe M t) (x : Site l → ℂ) :
    muNorm l η 2 (M *ᵥ x) ≤ t * muNorm l η 2 x := by
  refine ps_two_le (mul_nonneg ht (ps_nonneg hη x)) ?_
  rw [mul_pow, ps_two_sq hη]
  calc η * ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ η * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hM x) hη
    _ = t ^ 2 * (η * ∑ a, ‖x a‖ ^ 2) := by ring

/-- The Schur test in counting coordinates: row and column sums of `|M|` at most `a` give
`‖M‖_{2→2} ≤ a`. -/
private lemma ps_schur {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ a) (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ a) : OpNormLe M a := by
  intro x
  have h1 : ∀ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ a * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := by
    intro i
    have hn : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j => ‖M i j‖ * ‖x j‖) (f := fun j => ‖M i j‖)
      (g := fun j => ‖M i j‖ * ‖x j‖ ^ 2) (fun _ _ => norm_nonneg _)
      (fun _ _ => by positivity) (fun _ _ => le_of_eq (by ring))
    calc ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ (∑ j, ‖M i j‖) * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := hcs
      _ ≤ a * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ => by positivity)
  calc ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ ∑ i, a * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = a * ∑ j, (∑ i, ‖M i j‖) * ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ a * ∑ j, a * ‖x j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hcol j) (by positivity)) ha
    _ = a ^ 2 * ∑ j, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- `‖v_x‖ ≤ ‖v‖_∞`. -/
private lemma ps_le_sup (v : Site l → ℂ) (x : Site l) : ‖v x‖ ≤ supNorm v :=
  le_ciSup (f := fun y => ‖v y‖) (Finite.bddAbove_range _) x

omit [NeZero l] in
/-- `‖v‖_∞ ≤ c` once every entry is at most `c`. -/
private lemma ps_sup_le [Nonempty (Site l)] {v : Site l → ℂ} {c : ℝ} (h : ∀ x, ‖v x‖ ≤ c) :
    supNorm v ≤ c :=
  ciSup_le h

/-! ### Resolvents at a positive root -/

/-- `A + diag Z` is Hermitian. -/
private lemma ps_resp_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  hopping_isHermitian.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- The hopping matrix has real entries. -/
private lemma ps_hop_real : ∀ x y, (hopping l x y).im = 0 := by
  intro x y
  simp only [hopping, Matrix.of_apply]
  split_ifs <;> simp

/-- `A + diag Z` has real entries. -/
private lemma ps_resp_real (Z : Site l → ℝ) : ∀ x y, (respHam Z x y).im = 0 := by
  intro x y
  rw [respHam, Matrix.add_apply, Complex.add_im, ps_hop_real, zero_add]
  by_cases h : x = y
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- At a positive root the resolvent `G̃` is symmetric. -/
private lemma ps_symm {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ}
    (hdet : IsUnit (fieldPencil (respHam Z) E β ν).det) (x y : Site l) :
    (fieldPencil (respHam Z) E β ν)⁻¹ y x = (fieldPencil (respHam Z) E β ν)⁻¹ x y :=
  root_resolvent_symm (ps_resp_herm Z) (ps_resp_real Z) hdet x y

/-- The free kernel `F = (A − z)⁻¹` is symmetric off the real axis. -/
private lemma ps_free_symm (z : ℂ) (hz : z.im ≠ 0) (x y : Site l) :
    freeKernel l z y x = freeKernel l z x y := by
  have hA := hopping_sub_smul_mul_freeKernel (L := l) z hz
  have hT : (hopping l)ᵀ = hopping l := root_transpose_eq hopping_isHermitian ps_hop_real
  have hAt : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ))ᵀ =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [transpose_sub, transpose_smul, transpose_one, hT]
  have h1 : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ)) * (freeKernel l z)ᵀ = 1 := by
    have h := congrArg transpose (mul_eq_one_comm.mp hA)
    rwa [transpose_mul, transpose_one, hAt] at h
  have h2 : (freeKernel l z)ᵀ = freeKernel l z := by
    rw [← inv_eq_right_inv h1, inv_eq_right_inv hA]
  exact congrFun (congrFun h2 x) y

/-- `F = (A + η·diag 0 − z)⁻¹`, the real-shift kernel at `h = 0`. -/
private lemma ps_free_eq (z : ℂ) (hz : 0 < z.im) : freeKernel l z = realKernel l z 0 := by
  rw [realKernel]
  simp only [Pi.zero_apply, mul_zero, Complex.ofReal_zero, Matrix.diagonal_zero, add_zero]
  exact (Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z hz.ne')).symm

/-- The Ward identity: for `(H − diag c) G = 1` with `H` Hermitian,
`Im ⟨g, G g⟩ = Σ_x Im c_x |(G g)_x|²`. -/
private lemma ps_ward_im {H G : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {c : Site l → ℂ} (hG : (H - diagonal c) * G = 1) (g : Site l → ℂ) :
    (star g ⬝ᵥ (G *ᵥ g)).im = ∑ x, (c x).im * ‖(G *ᵥ g) x‖ ^ 2 := by
  set v : Site l → ℂ := G *ᵥ g with hv
  have hgv : g = (H - diagonal c) *ᵥ v := by
    rw [hv, mulVec_mulVec, hG, one_mulVec]
  have hHv : (star v ⬝ᵥ H *ᵥ v).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH v
  have hdv : (star v ⬝ᵥ (diagonal c *ᵥ v)).im = ∑ x, (c x).im * ‖v x‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_im, Complex.normSq_apply]
    ring
  have hflip : (star g ⬝ᵥ v).im = -(star v ⬝ᵥ g).im := by
    simp only [dotProduct, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_im]
    ring
  rw [hflip, hgv, sub_mulVec, dotProduct_sub, Complex.sub_im, hHv, hdv]
  ring

/-- The pencil `H − E − β[ν]` is `H − diag(E + βν)`, and its inverse is a right inverse. -/
private lemma ps_pencil_mul {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ}
    (hdet : IsUnit (fieldPencil (respHam Z) E β ν).det) :
    (respHam Z - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x)) *
      (fieldPencil (respHam Z) E β ν)⁻¹ = 1 := by
  rw [← root_pencil_eq]
  exact mul_nonsing_inv _ hdet

/-- The column Ward identity at a positive root: `Im ν_i = β Σ_x Im ν_x |G̃_xi|²`. -/
private lemma ps_ward_col {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam Z) E β ν) (i : Site l) :
    (ν i).im = β * ∑ x, (ν x).im * ‖(fieldPencil (respHam Z) E β ν)⁻¹ x i‖ ^ 2 := by
  have h := ps_ward_im (ps_resp_herm Z) (ps_pencil_mul hr.1) (Pi.single i 1)
  have e1 : ((fieldPencil (respHam Z) E β ν)⁻¹ *ᵥ Pi.single i 1) =
      fun x => (fieldPencil (respHam Z) E β ν)⁻¹ x i := by
    funext x
    simp [Matrix.mulVec_single]
  rw [e1] at h
  have e2 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (fun x => (fieldPencil (respHam Z) E β ν)⁻¹ x i) =
      (fieldPencil (respHam Z) E β ν)⁻¹ i i := by
    simp [dotProduct, Pi.single_apply]
  rw [e2, ← hr.2.1 i] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp
  ring

/-- The column bound at a positive root with `Im ν ≥ a > 0`:
`Σ_x |G̃_xi|² ≤ Im ν_i/(βa)`. -/
private lemma ps_col_sq {Z : Site l → ℝ} {E β a : ℝ} {ν : Site l → ℂ} (hβ : 0 < β) (ha : 0 < a)
    (hr : IsPositiveRoot (respHam Z) E β ν) (hν : ∀ x, a ≤ (ν x).im) (i : Site l) :
    ∑ x, ‖(fieldPencil (respHam Z) E β ν)⁻¹ x i‖ ^ 2 ≤ (ν i).im / (β * a) := by
  rw [le_div_iff₀ (mul_pos hβ ha), ps_ward_col hr i, mul_comm _ (β * a), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hν x) (by positivity)

/-- The Ward operator bound at a positive root with `Im ν ≥ a > 0`: the integral operator of
`G̃` in `μ` maps `L²(μ) → L²(μ)` with norm at most `η/(βa)`. -/
private lemma ps_ward_op {Z : Site l → ℝ} {E β a : ℝ} {ν : Site l → ℂ} (hβ : 0 < β) (ha : 0 < a)
    (hr : IsPositiveRoot (respHam Z) E β ν) (hν : ∀ x, a ≤ (ν x).im) {η : ℝ} (hη : 0 ≤ η) :
    MuBounded l η 2 2 (η / (β * a)) (fieldPencil (respHam Z) E β ν)⁻¹ := by
  intro g
  set G := (fieldPencil (respHam Z) E β ν)⁻¹
  set v : Site l → ℂ := G *ᵥ g with hv
  have hδ : 0 < β * a := mul_pos hβ ha
  have h := ps_ward_im (ps_resp_herm Z) (ps_pencil_mul hr.1) g
  have hlow : (β * a) * ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ‖g x‖ * ‖v x‖ := by
    calc (β * a) * ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ((E : ℂ) + (β : ℂ) * ν x).im * ‖v x‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
            Complex.ofReal_re, zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left (hν x) hβ.le
      _ = (star g ⬝ᵥ v).im := h.symm
      _ ≤ ‖star g ⬝ᵥ v‖ := Complex.im_le_norm _
      _ ≤ ∑ x, ‖g x‖ * ‖v x‖ := by
          simp only [dotProduct]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖g x‖) (fun x => ‖v x‖)
  set V := ∑ x, ‖v x‖ ^ 2
  set Gs := ∑ x, ‖g x‖ ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hG0 : 0 ≤ Gs := Finset.sum_nonneg fun _ _ => by positivity
  have hVG : (β * a) ^ 2 * V ≤ Gs := by
    rcases hV0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact hG0
    · have : ((β * a) * V) ^ 2 ≤ Gs * V := by
        calc ((β * a) * V) ^ 2 ≤ (∑ x, ‖g x‖ * ‖v x‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlow 2
          _ ≤ Gs * V := hcs
      nlinarith
  have happ : ∀ x, muApply l η G g x = (η : ℂ) * v x := fun x => ps_apply_eq η G g x
  refine ps_two_le (mul_nonneg (div_nonneg hη hδ.le) (ps_nonneg hη g)) ?_
  rw [mul_pow, ps_two_sq hη]
  have e : η * ∑ x, ‖muApply l η G g x‖ ^ 2 = η ^ 3 * V := by
    simp only [happ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη, mul_pow,
      ← Finset.mul_sum, V]
    ring
  rw [e, div_pow]
  have hδ2 : 0 < (β * a) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ2]
  calc η ^ 3 * V * (β * a) ^ 2 = η ^ 3 * ((β * a) ^ 2 * V) := by ring
    _ ≤ η ^ 3 * Gs := mul_le_mul_of_nonneg_left hVG (by positivity)
    _ = η ^ 2 * (η * Gs) := by ring

/-- The inverse cap of `comparisonNode_branch` in counting coordinates: with
`Q = βG̃∘G̃`, `‖x‖² ≤ C² ‖(I − Q)x‖²`. -/
private lemma ps_invcap {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hν : ∀ x, 0 < (ν x).im) {Ca : ℝ} (h : InvBound (clData E γ Y p ν) Ca)
    (x : Site l → ℂ) :
    ∑ a, ‖x a‖ ^ 2 ≤ Ca ^ 2 * ∑ a, ‖((1 - analyticQ (fieldPencil (respHam p.1) E
      (remVar γ p.2) ν)⁻¹ (remVar γ p.2)) *ᵥ x) a‖ ^ 2 := by
  set d := clData E γ Y p ν with hd
  set β := remVar γ p.2 with hβ
  set G := (fieldPencil (respHam p.1) E β ν)⁻¹ with hG
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ a, d.y a = (ν a).im / Y := fun a => by
    simp [RespData.y, hd, clData, Complex.div_ofReal_im]
  have hy0 : ∀ a, 0 < d.y a := fun a => by rw [hy]; exact div_pos (hν a) hY
  have hdh : 0 < d.h := by
    simp only [RespData.h, hd, clData]
    exact div_pos (mul_pos (pow_pos hY 2) hβ0) (one_div_pos.2 (mul_pos hγ hY))
  have hmass : ∀ a, d.mass a = d.h * d.y a ^ 2 := fun a => rfl
  set u : Site l → ℂ := fun a => x a / (d.y a : ℂ) with hu
  set f : Site l → ℂ := (1 - d.Qd) *ᵥ u with hf
  have hSf : d.S *ᵥ f = u := by
    rw [hf, mulVec_mulVec, RespData.S, nonsing_inv_mul _ h.1, one_mulVec]
  have hL := h.2 f
  rw [hSf] at hL
  have hdG : ∀ a b, d.G a b = ((Y⁻¹ : ℝ) : ℂ) * G a b := fun a b => by
    simp [hd, clData, hG, hβ]
  have hdβ : d.β = Y ^ 2 * β := rfl
  have hQd : ∀ a b, d.Qd a b * u b = (analyticQ G β) a b * x b / (d.y a : ℂ) := by
    intro a b
    have hyb : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy0 b).ne'
    have hya : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy0 a).ne'
    have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    simp only [RespData.Qd, Matrix.of_apply, analyticQ, hu, hdG, hdβ]
    push_cast
    field_simp
  have hQx : ∀ a, (d.Qd *ᵥ u) a = ((analyticQ G β) *ᵥ x) a / (d.y a : ℂ) := by
    intro a
    simp only [Matrix.mulVec, dotProduct, hQd, Finset.sum_div]
  have hfa : ∀ a, f a = ((1 - analyticQ G β) *ᵥ x) a / (d.y a : ℂ) := by
    intro a
    rw [hf, sub_mulVec, one_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.sub_apply, hQx,
      sub_div]
  have hnu : ∀ a, d.mass a * ‖u a‖ ^ 2 = d.h * ‖x a‖ ^ 2 := by
    intro a
    have := (hy0 a).ne'
    rw [hmass, hu]
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy0 a).le]
    field_simp
  have hnf : ∀ a, d.mass a * ‖f a‖ ^ 2 =
      d.h * ‖((1 - analyticQ G β) *ᵥ x) a‖ ^ 2 := by
    intro a
    have := (hy0 a).ne'
    rw [hmass, hfa]
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy0 a).le]
    field_simp
  simp only [hnu, hnf, ← Finset.mul_sum] at hL
  have := hL
  rw [mul_left_comm] at this
  exact le_of_mul_le_mul_left this hdh

/-- The resolvent difference at two states with the same `(E, β)`:
`G̃ − G̃' = G̃ (P' − P) G̃'` entrywise, `P − P' = diag(Z − Z') − β diag(ν − ν')`. -/
private lemma ps_diff {Z Z' : Site l → ℝ} {E β : ℝ} {ν ν' : Site l → ℂ}
    (hd : IsUnit (fieldPencil (respHam Z) E β ν).det)
    (hd' : IsUnit (fieldPencil (respHam Z') E β ν').det) (a b : Site l) :
    (fieldPencil (respHam Z) E β ν)⁻¹ a b - (fieldPencil (respHam Z') E β ν')⁻¹ a b =
      ∑ j, (fieldPencil (respHam Z) E β ν)⁻¹ a j *
        (((Z' j - Z j : ℝ) : ℂ) + (β : ℂ) * (ν j - ν' j)) *
          (fieldPencil (respHam Z') E β ν')⁻¹ j b := by
  set P := fieldPencil (respHam Z) E β ν
  set P' := fieldPencil (respHam Z') E β ν'
  have h1 : P⁻¹ * P = 1 := nonsing_inv_mul _ hd
  have h2 : P' * P'⁻¹ = 1 := mul_nonsing_inv _ hd'
  have hD : P' - P = diagonal (fun j => ((Z' j - Z j : ℝ) : ℂ) + (β : ℂ) * (ν j - ν' j)) := by
    simp only [P, P', fieldPencil, respHam]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
      ring
    · simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hxy]
  have key : P⁻¹ - P'⁻¹ = P⁻¹ * (P' - P) * P'⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one, h1,
      Matrix.one_mul]
  have := congrFun (congrFun key a) b
  rw [Matrix.sub_apply, hD] at this
  rw [this, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]

/-! ### Kernel bounds in `μ` -/

/-- Truncation interpolation: `‖K‖_{1→4} ≤ a` and `‖K‖_{2→4} ≤ b` give
`‖K‖_{4/3→4} ≤ 2(ab)^{1/2}`. -/
private lemma ps_interp {η a b : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hb : 0 < b)
    {K : Matrix (Site l) (Site l) ℂ} (h1 : MuBounded l η 1 4 a K)
    (h2 : MuBounded l η 2 4 b K) :
    MuBounded l η (4 / 3) 4 (2 * Real.sqrt (a * b)) K := by
  intro f
  set S := η * ∑ x, ‖f x‖ ^ (4 / 3 : ℝ) with hS
  have hS0 : 0 ≤ S := ps_sum_nonneg hη _ f
  have hN : muNorm l η (4 / 3) f = S ^ (3 / 4 : ℝ) := by
    simp only [muNorm]; rw [← hS]; norm_num
  have hn1 : ∀ g : Site l → ℂ, muNorm l η 1 g = η * ∑ x, ‖g x‖ := fun g => by
    simp [muNorm]
  rcases hS0.eq_or_lt with h0 | hpos
  · have hsum : ∀ x, η * ‖f x‖ ^ (4 / 3 : ℝ) = 0 := by
      have h00 : ∑ x, η * ‖f x‖ ^ (4 / 3 : ℝ) = 0 := by rw [← Finset.mul_sum]; exact h0.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => mul_nonneg hη (Real.rpow_nonneg (norm_nonneg (f x)) _))).1 h00
      exact fun x => this x (Finset.mem_univ _)
    have hz : η * ∑ x, ‖f x‖ = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases mul_eq_zero.1 (hsum x) with h | h
      · rw [h, zero_mul]
      · rw [(Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).1 h, mul_zero]
    have := h1 f
    rw [hn1, hz, mul_zero] at this
    rw [hN, ← h0, Real.zero_rpow (by norm_num), mul_zero]
    exact this
  · set σ := S ^ (1 / 4 : ℝ) with hσ
    have hσ0 : 0 < σ := Real.rpow_pos_of_pos hpos _
    have hS4 : S = σ ^ 4 := by
      rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
    have hN3 : S ^ (3 / 4 : ℝ) = σ ^ 3 := by
      rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
    set r := Real.sqrt (a / b) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos ha hb)
    set k := Real.sqrt (a * b) with hk
    have hkr : k * r = a := by
      rw [hk, hr, ← Real.sqrt_mul (mul_pos ha hb).le,
        show a * b * (a / b) = a * a by field_simp, Real.sqrt_mul_self ha.le]
    have hkr' : b * r = k := by
      have e : a * b = b ^ 2 * (a / b) := by field_simp
      rw [hk, e, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    set t := r * σ with ht
    have ht0 : 0 < t := mul_pos hr0 hσ0
    set f₁ : Site l → ℂ := fun x => if t ^ 3 < ‖f x‖ then f x else 0 with hf₁
    set f₂ : Site l → ℂ := fun x => if t ^ 3 < ‖f x‖ then 0 else f x with hf₂
    have hsplit : ∀ x, muApply l η K f x = muApply l η K f₁ x + muApply l η K f₂ x := by
      intro x
      rw [← ps_apply_add]
      congr 1
      funext y
      simp only [hf₁, hf₂]
      split_ifs <;> simp
    have hw : ∀ x, ‖f x‖ = (‖f x‖ ^ (1 / 3 : ℝ)) ^ 3 ∧
        ‖f x‖ ^ (4 / 3 : ℝ) = (‖f x‖ ^ (1 / 3 : ℝ)) ^ 4 := fun x => by
      constructor
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hp1 : ∀ x, ‖f₁ x‖ ≤ ‖f x‖ ^ (4 / 3 : ℝ) / t := by
      intro x
      have hw0 : 0 ≤ ‖f x‖ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      simp only [hf₁]
      split_ifs with hx
      · rw [le_div_iff₀ ht0, (hw x).2]
        conv_lhs => rw [(hw x).1]
        rw [(hw x).1] at hx
        have htw : t < ‖f x‖ ^ (1 / 3 : ℝ) := lt_of_pow_lt_pow_left₀ 3 hw0 hx
        nlinarith [pow_nonneg hw0 3]
      · rw [norm_zero]
        exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ht0.le
    have hp2 : ∀ x, ‖f₂ x‖ ^ 2 ≤ t ^ 2 * ‖f x‖ ^ (4 / 3 : ℝ) := by
      intro x
      have hw0 : 0 ≤ ‖f x‖ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      simp only [hf₂]
      split_ifs with hx
      · rw [norm_zero]
        have : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [this]
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      · push Not at hx
        rw [(hw x).2]
        conv_lhs => rw [(hw x).1]
        rw [(hw x).1] at hx
        have htw : ‖f x‖ ^ (1 / 3 : ℝ) ≤ t := le_of_pow_le_pow_left₀ three_ne_zero ht0.le hx
        have h2 : (‖f x‖ ^ (1 / 3 : ℝ)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hw0 htw 2
        calc ((‖f x‖ ^ (1 / 3 : ℝ)) ^ 3) ^ 2 = (‖f x‖ ^ (1 / 3 : ℝ)) ^ 2 *
              (‖f x‖ ^ (1 / 3 : ℝ)) ^ 4 := by ring
          _ ≤ t ^ 2 * (‖f x‖ ^ (1 / 3 : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
    have hf1 : muNorm l η 1 f₁ ≤ S / t := by
      rw [hn1, hS, mul_div_assoc, Finset.sum_div]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hp1 x) hη
    have hf2 : muNorm l η 2 f₂ ≤ t * σ ^ 2 := by
      refine ps_two_le (by positivity) ?_
      calc η * ∑ x, ‖f₂ x‖ ^ 2 ≤ η * ∑ x, t ^ 2 * ‖f x‖ ^ (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hp2 x) hη
        _ = t ^ 2 * S := by rw [hS, ← Finset.mul_sum]; ring
        _ = (t * σ ^ 2) ^ 2 := by rw [hS4]; ring
    have hS1 : 0 ≤ muNorm l η 4 (muApply l η K f₁) := ps_nonneg hη _
    calc muNorm l η 4 (muApply l η K f)
        ≤ muNorm l η 4 (muApply l η K f₁) + muNorm l η 4 (muApply l η K f₂) :=
          ps_tri hη (by norm_num) fun x => by rw [hsplit]; exact norm_add_le _ _
      _ ≤ a * muNorm l η 1 f₁ + b * muNorm l η 2 f₂ := add_le_add (h1 _) (h2 _)
      _ ≤ a * (S / t) + b * (t * σ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hf1 ha.le) (mul_le_mul_of_nonneg_left hf2 hb.le)
      _ = 2 * k * σ ^ 3 := by
          rw [hS4, ht, ← hkr, ← hkr']
          field_simp
          ring
      _ = 2 * Real.sqrt (a * b) * muNorm l η (4 / 3) f := by rw [hN, hN3]

/-- A kernel whose columns have `‖K(·, j)‖_{4,μ} ≤ A` maps `L¹(μ) → L⁴(μ)` with norm at most
`A`. -/
private lemma ps_cols14 {η A : ℝ} (hη : 0 ≤ η) {K : Matrix (Site l) (Site l) ℂ}
    (hK : ∀ j, muNorm l η 4 (fun i => K i j) ≤ A) : MuBounded l η 1 4 A K := by
  intro f
  have e : muApply l η K f = fun i => ∑ j, ((η : ℂ) * f j) * K i j := by
    funext i
    simp only [muApply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (ps_sum_le hη (by norm_num) Finset.univ _).trans ?_
  have hn1 : muNorm l η 1 f = η * ∑ x, ‖f x‖ := by simp [muNorm]
  rw [hn1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc muNorm l η 4 (fun i => ((η : ℂ) * f j) * K i j)
      ≤ ‖(η : ℂ) * f j‖ * muNorm l η 4 (fun i => K i j) :=
        ps_le hη (by norm_num) (norm_nonneg _) fun i => by rw [norm_mul]
    _ ≤ ‖(η : ℂ) * f j‖ * A := mul_le_mul_of_nonneg_left (hK j) (norm_nonneg _)
    _ = A * (η * ‖f j‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]; ring

/-- `(η Σ a b)² ≤ (η Σ a²)(η Σ b²)`. -/
private lemma ps_cs (η : ℝ) (a b : Site l → ℝ) :
    (η * ∑ j, a j * b j) ^ 2 ≤ (η * ∑ j, a j ^ 2) * (η * ∑ j, b j ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  calc (η * ∑ j, a j * b j) ^ 2 = η ^ 2 * (∑ j, a j * b j) ^ 2 := by ring
    _ ≤ η ^ 2 * ((∑ j, a j ^ 2) * ∑ j, b j ^ 2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- The operator `F₁` of `μ`-kernel `|W_ij|²`: with rows in `L⁴(μ)` (`η Σ_j |W_ij|⁴ ≤ A`) and
rows and columns in `L²(μ)` (`≤ B`), it maps `L²(μ) → L⁴(μ)` with norm `c` whenever
`c⁴ ≥ AB²` (output Hölder `‖u‖_4⁴ ≤ ‖u‖_∞²‖u‖_2²` and the Schur test). -/
private lemma ps_F1 {η A B c : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hcAB : A * B ^ 2 ≤ c ^ 4) (W : Matrix (Site l) (Site l) ℂ)
    (h4 : ∀ i, η * ∑ j, ‖W i j‖ ^ 4 ≤ A) (h2r : ∀ i, η * ∑ j, ‖W i j‖ ^ 2 ≤ B)
    (h2c : ∀ j, η * ∑ i, ‖W i j‖ ^ 2 ≤ B) (φ : Site l → ℝ) (hφ : ∀ j, 0 ≤ φ j) :
    muNorm l η 4 (fun i => ((η * ∑ j, ‖W i j‖ ^ 2 * φ j : ℝ) : ℂ)) ≤
      c * muNorm l η 2 (fun j => (φ j : ℂ)) := by
  set u : Site l → ℝ := fun i => η * ∑ j, ‖W i j‖ ^ 2 * φ j with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i =>
    mul_nonneg hη (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hφ j))
  set P := η * ∑ j, φ j ^ 2 with hP
  have hP0 : 0 ≤ P := mul_nonneg hη (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hA : ∀ i, u i ^ 2 ≤ A * P := by
    intro i
    have := ps_cs η (fun j => ‖W i j‖ ^ 2) φ
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hP0)
    calc η * ∑ j, (‖W i j‖ ^ 2) ^ 2 = η * ∑ j, ‖W i j‖ ^ 4 := by
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ A := h4 i
  have hrow : ∀ i, u i ^ 2 ≤ B * (η * ∑ j, ‖W i j‖ ^ 2 * φ j ^ 2) := by
    intro i
    have := ps_cs η (fun j => ‖W i j‖) (fun j => ‖W i j‖ * φ j)
    have e1 : η * ∑ j, ‖W i j‖ * (‖W i j‖ * φ j) = u i := by
      simp only [hu]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : η * ∑ j, (‖W i j‖ * φ j) ^ 2 = η * ∑ j, ‖W i j‖ ^ 2 * φ j ^ 2 := by
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2] at this
    exact this.trans (mul_le_mul_of_nonneg_right (h2r i)
      (mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)))
  have hL2 : η * ∑ i, u i ^ 2 ≤ B ^ 2 * P := by
    calc η * ∑ i, u i ^ 2 ≤ η * ∑ i, B * (η * ∑ j, ‖W i j‖ ^ 2 * φ j ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) hη
      _ = B * (η * ∑ j, φ j ^ 2 * (η * ∑ i, ‖W i j‖ ^ 2)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ B * (η * ∑ j, φ j ^ 2 * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h2c j) (sq_nonneg _)) hη) hB
      _ = B ^ 2 * P := by rw [hP, ← Finset.sum_mul]; ring
  have hN2 : muNorm l η 2 (fun j => (φ j : ℂ)) ^ 2 = P := by
    rw [ps_two_sq hη]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hP]
  refine ps_four_le hη (mul_nonneg hc (ps_nonneg hη _)) ?_
  have e : ∀ i, ‖((u i : ℝ) : ℂ)‖ ^ 4 = u i ^ 2 * u i ^ 2 := fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hu0 i)]; ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  calc η * ∑ i, u i ^ 2 * u i ^ 2 ≤ η * ∑ i, u i ^ 2 * (A * P) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)) hη
    _ = (η * ∑ i, u i ^ 2) * (A * P) := by rw [← Finset.sum_mul]; ring
    _ ≤ (B ^ 2 * P) * (A * P) :=
        mul_le_mul_of_nonneg_right hL2 (by
          have := (sq_nonneg (u (Classical.arbitrary _))).trans (hA (Classical.arbitrary _))
          exact this)
    _ = (A * B ^ 2) * P ^ 2 := by ring
    _ ≤ c ^ 4 * P ^ 2 := mul_le_mul_of_nonneg_right hcAB (sq_nonneg _)
    _ = (c * muNorm l η 2 (fun j => (φ j : ℂ))) ^ 4 := by
        rw [show (c * muNorm l η 2 (fun j => (φ j : ℂ))) ^ 4 =
          c ^ 4 * (muNorm l η 2 (fun j => (φ j : ℂ)) ^ 2) ^ 2 by ring, hN2]

/-- The map `E 1_Ω : L²(μ) → L⁴(μ)` from `F₁ p²`: if `p ≥ 0`, `p ≥ ε > 0` on `Ω` and
`‖F₁p²‖_{2,μ} ≤ κ` for `F₁` of `μ`-kernel `|E_ij|²`, then the norm is at most `c` for every
`c ≥ 0` with `κ ≤ c²ε²`. -/
private lemma ps_omega24 {η ε κ c : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) (hc : 0 ≤ c)
    (hκc : κ ≤ c ^ 2 * ε ^ 2) (E : Matrix (Site l) (Site l) ℂ) (p : Site l → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (Ω : Finset (Site l)) (hpΩ : ∀ j ∈ Ω, ε ≤ p j)
    (hF : muNorm l η 2 (fun i => ((η * ∑ j, ‖E i j‖ ^ 2 * p j ^ 2 : ℝ) : ℂ)) ≤ κ) :
    MuBounded l η 2 4 c (weightedKernel l 1 (fun j => if j ∈ Ω then 1 else 0) E) := by
  intro ψ
  set F : Site l → ℝ := fun i => η * ∑ j, ‖E i j‖ ^ 2 * p j ^ 2 with hFdef
  have hF0 : ∀ i, 0 ≤ F i := fun i =>
    mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)
  set P := η * ∑ j, ‖ψ j‖ ^ 2 with hP
  have hP0 : 0 ≤ P := mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)
  have hκ0 : 0 ≤ κ := (ps_nonneg hη _).trans hF
  have hpt : ∀ i, ‖muApply l η (weightedKernel l 1 (fun j => if j ∈ Ω then 1 else 0) E) ψ i‖ ^ 2
      ≤ F i * (P / ε ^ 2) := by
    intro i
    have h1 : ‖muApply l η (weightedKernel l 1 (fun j => if j ∈ Ω then 1 else 0) E) ψ i‖ ≤
        η * ∑ j, (‖E i j‖ * p j) * (‖ψ j‖ / ε) := by
      simp only [muApply, weightedKernel, Matrix.of_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)) hη
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul, norm_mul]
      split_ifs with hj
      · have hpj := hpΩ j hj
        have key : ‖ψ j‖ ≤ p j * (‖ψ j‖ / ε) := by
          rw [mul_div_assoc', le_div_iff₀ hε]; nlinarith [norm_nonneg (ψ j)]
        simp only [Complex.ofReal_one, norm_one, mul_one]
        nlinarith [norm_nonneg (E i j), mul_le_mul_of_nonneg_left key (norm_nonneg (E i j))]
      · simp only [Complex.ofReal_zero, norm_zero, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (hp0 j))
          (div_nonneg (norm_nonneg _) hε.le)
    have h2 := ps_cs η (fun j => ‖E i j‖ * p j) (fun j => ‖ψ j‖ / ε)
    have e1 : η * ∑ j, (‖E i j‖ * p j) ^ 2 = F i := by
      simp only [hFdef]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : η * ∑ j, (‖ψ j‖ / ε) ^ 2 = P / ε ^ 2 := by
      rw [hP, mul_div_assoc, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hFs : η * ∑ i, F i ^ 2 ≤ κ ^ 2 := by
    have := (pow_le_pow_left₀ (ps_nonneg hη _) hF 2)
    rw [ps_two_sq hη] at this
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using this
  have hN2 : muNorm l η 2 ψ ^ 2 = P := ps_two_sq hη ψ
  refine ps_four_le hη (mul_nonneg hc (ps_nonneg hη _)) ?_
  have hε2 : 0 < ε ^ 2 := by positivity
  calc η * ∑ i, ‖muApply l η (weightedKernel l 1 (fun j => if j ∈ Ω then 1 else 0) E) ψ i‖ ^ 4
      ≤ η * ∑ i, (F i * (P / ε ^ 2)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hη
        have := pow_le_pow_left₀ (by positivity) (hpt i) 2
        calc ‖muApply l η (weightedKernel l 1 (fun j => if j ∈ Ω then 1 else 0) E) ψ i‖ ^ 4
            = (‖muApply l η (weightedKernel l 1 (fun j => if j ∈ Ω then 1 else 0) E) ψ i‖ ^ 2)
              ^ 2 := by ring
          _ ≤ _ := this
    _ = (η * ∑ i, F i ^ 2) * (P / ε ^ 2) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ κ ^ 2 * (P / ε ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hFs (sq_nonneg _)
    _ ≤ (c ^ 2 * ε ^ 2) ^ 2 * (P / ε ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 hκc 2) (sq_nonneg _)
    _ = (c * muNorm l η 2 ψ) ^ 4 := by
        rw [show (c * muNorm l η 2 ψ) ^ 4 = c ^ 4 * (muNorm l η 2 ψ ^ 2) ^ 2 by ring, hN2]
        field_simp

/-! ### The local operator of (13.31) -/

/-- The operator `E diag(h) A p : L²(μ) → L⁴(μ)` for a kernel `E` with columns in `L⁴(μ)` at most
`T₁`, `‖E‖_{4/3→4} ≤ B₄`, `‖F₁p²‖_{2,μ} ≤ κ` and a weight `p ≥ 0` with `p ≥ ε` on `Ω`, given
`‖Ap‖_{2→4}, ‖wAp‖_{2→4} ≤ C_R` with `θw ≥ 1` off `Ω` and `‖h‖_{2,μ} ≤ R₀`: split
`diag(h) A p f` on `Ω` and off `Ω`, interpolate on `Ω` and use Hölder `3/4 = 1/2 + 1/4`. -/
private lemma ps_local_core {η T₁ B4 CR R₀ ε κ c θ : ℝ} (hη : 0 ≤ η) (hT₁ : 0 < T₁)
    (hε : 0 < ε) (hc : 0 < c) (hκc : κ ≤ c ^ 2 * ε ^ 2) (hθ : 0 ≤ θ) (hR₀ : 0 ≤ R₀) (hB4 : 0 ≤ B4)
    (E R : Matrix (Site l) (Site l) ℂ) (h p w : Site l → ℝ) (hp0 : ∀ j, 0 ≤ p j)
    (hw0 : ∀ j, 0 ≤ w j) (Ω : Finset (Site l)) (hpΩ : ∀ j ∈ Ω, ε ≤ p j)
    (hwΩ : ∀ j ∉ Ω, 1 ≤ θ * w j)
    (hcol : ∀ j, muNorm l η 4 (fun i => E i j) ≤ T₁)
    (hF : muNorm l η 2 (fun i => ((η * ∑ j, ‖E i j‖ ^ 2 * p j ^ 2 : ℝ) : ℂ)) ≤ κ)
    (hE : MuBounded l η (4 / 3) 4 B4 E)
    (h3 : MuBounded l η 2 4 CR (weightedKernel l 1 p R))
    (h4 : MuBounded l η 2 4 CR (weightedKernel l w p R))
    (hh : muNorm l η 2 (fun i => (h i : ℂ)) ≤ R₀) :
    MuBounded l η 2 4 ((2 * Real.sqrt (T₁ * c) + B4 * θ) * (R₀ * CR))
      (muComp l η E (weightedKernel l h p R)) := by
  intro f
  set ind : Site l → ℝ := fun j => if j ∈ Ω then 1 else 0 with hind
  set M : Site l → ℂ := muApply l η R (fun y => (p y : ℂ) * f y) with hM
  set g : Site l → ℂ := muApply l η (weightedKernel l h p R) f with hg
  have hgM : ∀ i, g i = (h i : ℂ) * M i := fun i => ps_weighted η h p R f i
  have hu : ∀ i, muApply l η (weightedKernel l 1 p R) f i = M i := fun i => by
    rw [ps_weighted]; simp [hM]
  have hv : ∀ i, muApply l η (weightedKernel l w p R) f i = (w i : ℂ) * M i := fun i =>
    ps_weighted η w p R f i
  have hf0 := ps_nonneg (p := 2) hη f
  have hg43 : muNorm l η (4 / 3) g ≤ R₀ * (CR * muNorm l η 2 f) := by
    calc muNorm l η (4 / 3) g ≤ 1 * muNorm l η (4 / 3)
          (fun i => (h i : ℂ) * muApply l η (weightedKernel l 1 p R) f i) :=
          ps_le hη (by norm_num) zero_le_one fun i => by rw [hgM, hu, one_mul]
      _ ≤ 1 * (muNorm l η 2 (fun i => (h i : ℂ)) *
          muNorm l η 4 (muApply l η (weightedKernel l 1 p R) f)) :=
          mul_le_mul_of_nonneg_left (ps_holder43 hη _ _) zero_le_one
      _ ≤ R₀ * (CR * muNorm l η 2 f) := by
          rw [one_mul]; exact mul_le_mul hh (h3 f) (ps_nonneg hη _) hR₀
  set g₂ : Site l → ℂ := fun i => ((1 - ind i : ℝ) : ℂ) * g i with hg₂
  have hg₂43 : muNorm l η (4 / 3) g₂ ≤ θ * (R₀ * (CR * muNorm l η 2 f)) := by
    calc muNorm l η (4 / 3) g₂ ≤ θ * muNorm l η (4 / 3)
          (fun i => (h i : ℂ) * muApply l η (weightedKernel l w p R) f i) := by
          refine ps_le hη (by norm_num) hθ fun i => ?_
          rw [hv]
          simp only [hg₂, hgM, hind]
          split_ifs with hi
          · simp only [sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
            positivity
          · have hθw := hwΩ i hi
            simp only [sub_zero, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hw0 i)]
            have hA := mul_nonneg (norm_nonneg (h i)) (norm_nonneg (M i))
            nlinarith
      _ ≤ θ * (muNorm l η 2 (fun i => (h i : ℂ)) *
          muNorm l η 4 (muApply l η (weightedKernel l w p R) f)) :=
          mul_le_mul_of_nonneg_left (ps_holder43 hη _ _) hθ
      _ ≤ θ * (R₀ * (CR * muNorm l η 2 f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hh (h4 f) (ps_nonneg hη _) hR₀) hθ
  set K₁ := weightedKernel l 1 ind E with hK₁
  have hK14 : MuBounded l η 1 4 T₁ K₁ := by
    refine ps_cols14 hη fun j => ?_
    calc muNorm l η 4 (fun i => K₁ i j) ≤ 1 * muNorm l η 4 (fun i => E i j) := by
          refine ps_le hη (by norm_num) zero_le_one fun i => ?_
          simp only [hK₁, weightedKernel, Matrix.of_apply, Pi.one_apply, Complex.ofReal_one,
            one_mul, norm_mul, Complex.norm_real, hind]
          split_ifs <;> simp
      _ ≤ T₁ := by rw [one_mul]; exact hcol j
  have hK24 : MuBounded l η 2 4 c K₁ := ps_omega24 hη hε hc.le hκc E p hp0 Ω hpΩ hF
  have hK43 := ps_interp hη hT₁ hc hK14 hK24
  have hsplit : ∀ i, muApply l η E g i = muApply l η K₁ g i + muApply l η E g₂ i := by
    intro i
    have e : g = fun y => (ind y : ℂ) * g y + g₂ y := by
      funext y
      simp only [hg₂]
      push_cast
      ring
    rw [hK₁, ps_weighted, Pi.one_apply, Complex.ofReal_one, one_mul, ← ps_apply_add]
    conv_lhs => rw [e]
  rw [← hls_muApply_comp]
  calc muNorm l η 4 (muApply l η E g)
      ≤ muNorm l η 4 (muApply l η K₁ g) + muNorm l η 4 (muApply l η E g₂) :=
        ps_tri hη (by norm_num) fun i => by rw [hsplit]; exact norm_add_le _ _
    _ ≤ 2 * Real.sqrt (T₁ * c) * muNorm l η (4 / 3) g + B4 * muNorm l η (4 / 3) g₂ :=
        add_le_add (hK43 g) (hE g₂)
    _ ≤ 2 * Real.sqrt (T₁ * c) * (R₀ * (CR * muNorm l η 2 f)) +
        B4 * (θ * (R₀ * (CR * muNorm l η 2 f))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hg43 (by positivity))
          (mul_le_mul_of_nonneg_left hg₂43 hB4)
    _ = (2 * Real.sqrt (T₁ * c) + B4 * θ) * (R₀ * CR) * muNorm l η 2 f := by ring

/-! ### Admissible states and the window -/

/-- At an admissible state `7Y/8 ≤ Im ν ≤ 9Y/8`, from the margin `‖ν/Y − m/Y‖_∞ ≤ 1/8`. -/
private lemma ps_node_im {E 𝔪 cg : ℝ} {m : ℂ} {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hY : 0 < m.im) (h : comparisonNode_margin E 𝔪 cg m p ν) (x : Site l) :
    7 / 8 * m.im ≤ (ν x).im ∧ (ν x).im ≤ 9 / 8 * m.im := by
  obtain ⟨-, hsup, -⟩ := h
  have h1 := (ps_le_sup _ x).trans hsup
  have e : ((clData E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ)).im = (ν x).im / m.im - 1 := by
    simp only [clData, Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
  have h2 := (Complex.abs_im_le_norm _).trans h1
  rw [e, abs_le] at h2
  obtain ⟨h3, h4⟩ := h2
  constructor
  · have : 7 / 8 ≤ (ν x).im / m.im := by linarith
    rwa [le_div_iff₀ hY] at this
  · have : (ν x).im / m.im ≤ 9 / 8 := by linarith
    rwa [div_le_iff₀ hY] at this

/-- `Y ≥ K` in the window once `η ≤ e^{−C_Y K}`, from `1 + |log η| ≤ C_Y Y`. -/
private lemma ps_Y_ge {Y CY K η : ℝ} (hCY : 0 < CY) (hK : 0 ≤ K) (hη : 0 < η)
    (hηr : η ≤ Real.exp (-(CY * K))) (hΛ : 1 + |Real.log η| ≤ CY * Y) : K ≤ Y := by
  have hlog : Real.log η ≤ -(CY * K) := by
    rw [← Real.log_exp (-(CY * K))]
    exact Real.log_le_log hη hηr
  have habs : CY * K ≤ |Real.log η| := by
    rw [abs_of_nonpos (hlog.trans (by nlinarith))]
    linarith
  nlinarith

/-- The column weight is positive and its profile is at least `ε` where `ρ_x ≤ ε⁻¹`
(`min(t^{−1/32}, t⁻¹) ≤ p(t)` with `Y ≥ 1`). -/
private lemma ps_profile_low {z : ℂ} (hz : 0 < z.im) {Y : ℝ} (hY : 1 ≤ Y) (x j : Site l)
    (hj : z.im * crossWeight l j x ≤ Y ^ (1 / 100 : ℝ)) :
    Y ^ (-(1 / 100 : ℝ)) ≤ colProfile l z x j := by
  have hR : 0 < kernelRatio z := div_pos (by positivity) hz
  have hcw : 1 ≤ crossWeight l j x :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ht : 0 < z.im * crossWeight l j x := mul_pos hz (by linarith)
  obtain ⟨hlo, -⟩ := convProfile_bounds (kernelRatio z) hR _ ht (1 / 32) (by norm_num)
  refine le_trans ?_ hlo
  have hY0 : 0 < Y := by linarith
  refine le_min ?_ ?_
  · calc Y ^ (-(1 / 100 : ℝ)) ≤ Y ^ (-(1 / 3200 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = (Y ^ (1 / 100 : ℝ)) ^ (-(1 / 32 : ℝ)) := by
          rw [← Real.rpow_mul hY0.le]; norm_num
      _ ≤ (z.im * crossWeight l j x) ^ (-(1 / 32 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos ht hj (by norm_num)
  · rw [Real.rpow_neg hY0.le]
    exact inv_anti₀ ht hj

/-- The column profile is positive. -/
private lemma ps_profile_pos {z : ℂ} (hz : 0 < z.im) (x j : Site l) :
    0 < colProfile l z x j := by
  have hR : 0 < kernelRatio z := div_pos (by positivity) hz
  have hcw : 1 ≤ crossWeight l j x :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ht : 0 < z.im * crossWeight l j x := mul_pos hz (by linarith)
  obtain ⟨hlo, -⟩ := convProfile_bounds (kernelRatio z) hR _ ht (1 / 32) (by norm_num)
  exact lt_of_lt_of_le (lt_min (Real.rpow_pos_of_pos ht _) (inv_pos.2 ht)) hlo

/-! ### The field difference of (13.30) -/

/-- The Schur test for a matrix with `|M_ij| = |M_ji|`: column sums of `|M|` at most `a` give
`‖M‖_{2→2} ≤ a`. -/
private lemma ps_schur_symm {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hsym : ∀ i j, ‖M i j‖ = ‖M j i‖) (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ a) : OpNormLe M a :=
  ps_schur ha (fun i => by simpa only [hsym i] using hcol i) hcol

/-- The two identities behind (13.30) at two positive roots with the same `(E, β)`, with
`q = β(ν − ν')/η` and `h = (Z − Z')/η`: the column `(G̃ − G̃')e_i = 𝖠[(q − h) G̃'e_i]` and the
diagonal identity `q = Q^×(q − h)`, `Q^×_ij = βG̃_ij G̃'_ij`. -/
private lemma ps_fd_ident {Z Z' : Site l → ℝ} {E β η : ℝ} (hη : η ≠ 0) {ν ν' : Site l → ℂ}
    (hr : IsPositiveRoot (respHam Z) E β ν) (hr' : IsPositiveRoot (respHam Z') E β ν') :
    (∀ a i, (fieldPencil (respHam Z) E β ν)⁻¹ a i - (fieldPencil (respHam Z') E β ν')⁻¹ a i =
      muApply l η (fieldPencil (respHam Z) E β ν)⁻¹ (fun j =>
        ((β : ℂ) * (ν j - ν' j) / (η : ℂ) - (((Z j - Z' j) / η : ℝ) : ℂ)) *
          (fieldPencil (respHam Z') E β ν')⁻¹ j i) a) ∧
    (∀ i, (β : ℂ) * (ν i - ν' i) / (η : ℂ) = ∑ j, (β : ℂ) * (fieldPencil (respHam Z) E β ν)⁻¹ i j *
      (fieldPencil (respHam Z') E β ν')⁻¹ i j *
        ((β : ℂ) * (ν j - ν' j) / (η : ℂ) - (((Z j - Z' j) / η : ℝ) : ℂ))) := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  set G' := (fieldPencil (respHam Z') E β ν')⁻¹ with hG'
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη
  have hd : ∀ j, ((Z' j - Z j : ℝ) : ℂ) + (β : ℂ) * (ν j - ν' j) =
      (η : ℂ) * ((β : ℂ) * (ν j - ν' j) / (η : ℂ) - (((Z j - Z' j) / η : ℝ) : ℂ)) := by
    intro j
    push_cast
    field_simp
    ring
  have hcol : ∀ a i, G a i - G' a i = muApply l η G (fun j =>
      ((β : ℂ) * (ν j - ν' j) / (η : ℂ) - (((Z j - Z' j) / η : ℝ) : ℂ)) * G' j i) a := by
    intro a i
    rw [ps_diff hr.1 hr'.1 a i]
    simp only [muApply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd j]
    ring
  refine ⟨hcol, fun i => ?_⟩
  have hdiag : ν i - ν' i = G i i - G' i i := by rw [hr.2.1 i, hr'.2.1 i]
  rw [hdiag, hcol i i]
  simp only [muApply, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : G' j i = G' i j := ps_symm hr'.1 i j
  rw [hs]
  field_simp

/-- Monotonicity of the counting `2→2` bound. -/
private lemma ps_op_mono {M : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : OpNormLe M a) : OpNormLe M b := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (Finset.sum_nonneg fun _ _ => by positivity))

/-- The column bound behind (13.30): if `(G̃ − G̃')e_j = 𝖠[(q − h)G̃'e_j]`, then
`‖(G̃ − G̃')e_j‖_{2,μ} ≤ ‖𝖠‖_{2→2}‖q‖_∞‖G̃'e_j‖_2 + ‖𝖠‖_{4/3→2}‖h‖_2‖G̃'e_j‖_4`. -/
private lemma ps_fd_col {η A2 B2 Qi N2 R₀ L4 : ℝ} (hη : 0 ≤ η) (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2)
    (hQ : 0 ≤ Qi) {G G' : Matrix (Site l) (Site l) ℂ} {q : Site l → ℂ} {h : Site l → ℝ}
    (hA : MuBounded l η 2 2 A2 G) (hB : MuBounded l η (4 / 3) 2 B2 G)
    (hq : ∀ i, ‖q i‖ ≤ Qi) (hh : muNorm l η 2 (fun i => (h i : ℂ)) ≤ R₀) (j : Site l)
    (hN : muNorm l η 2 (fun i => G' i j) ≤ N2) (hL : muNorm l η 4 (fun i => G' i j) ≤ L4)
    (hid : ∀ a, G a j - G' a j = muApply l η G (fun k => (q k - (h k : ℂ)) * G' k j) a) :
    muNorm l η 2 (fun a => G a j - G' a j) ≤ A2 * (Qi * N2) + B2 * (R₀ * L4) := by
  have hR₀ : 0 ≤ R₀ := (ps_nonneg hη _).trans hh
  have e : (fun a => G a j - G' a j) = fun a => muApply l η G (fun k => q k * G' k j) a +
      muApply l η G (fun k => -(h k : ℂ) * G' k j) a := by
    funext a
    rw [hid a, ← ps_apply_add]
    congr 1
    funext k
    ring
  rw [e]
  refine (ps_tri hη (by norm_num) fun a => norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hA _).trans (mul_le_mul_of_nonneg_left ?_ hA2)
    refine (ps_le hη (by norm_num) hQ fun k => ?_).trans (mul_le_mul_of_nonneg_left hN hQ)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hq k) (norm_nonneg _)
  · refine (hB _).trans (mul_le_mul_of_nonneg_left ?_ hB2)
    have hneg : muNorm l η 2 (fun k => -(h k : ℂ)) ≤ R₀ := by
      refine (ps_le hη (by norm_num) zero_le_one fun k => ?_).trans (by rw [one_mul]; exact hh)
      rw [norm_neg, one_mul]
    exact (ps_holder43 hη _ _).trans (mul_le_mul hneg hL (ps_nonneg hη _) hR₀)

/-- The Schur bound (13.30) for `Q^× − Q`, `(Q^× − Q)_ij = β(G̃ − G̃')_ij G̃'_ij`, with
`β = ρη`: `‖Q^× − Q‖ ≤ ρ max_j ‖(G̃ − G̃')e_j‖_{2,μ}‖G̃'e_j‖_{2,μ}`. -/
private lemma ps_fd_op {η ρ X N2 β : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hX : 0 ≤ X) (hN2 : 0 ≤ N2)
    (hβ : β = ρ * η) {G G' : Matrix (Site l) (Site l) ℂ} (hs : ∀ i j, G j i = G i j)
    (hs' : ∀ i j, G' j i = G' i j)
    (hD : ∀ j, muNorm l η 2 (fun a => G a j - G' a j) ≤ X)
    (hN : ∀ j, muNorm l η 2 (fun i => G' i j) ≤ N2) :
    OpNormLe (Matrix.of (fun i j => (β : ℂ) * G i j * G' i j) - analyticQ G' β)
      (ρ * (X * N2)) := by
  have hβ0 : 0 ≤ β := hβ ▸ mul_nonneg hρ hη
  have hM : ∀ i j, ‖(Matrix.of (fun i j => (β : ℂ) * G i j * G' i j) - analyticQ G' β) i j‖ =
      β * (‖G i j - G' i j‖ * ‖G' i j‖) := by
    intro i j
    rw [Matrix.sub_apply, Matrix.of_apply, analyticQ, Matrix.of_apply,
      show (β : ℂ) * G i j * G' i j - (β : ℂ) * G' i j ^ 2 =
        (β : ℂ) * ((G i j - G' i j) * G' i j) by ring, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hβ0]
  refine ps_schur_symm (by positivity) (fun i j => by rw [hM, hM, hs, hs']) fun j => ?_
  simp_rw [hM]
  rw [← Finset.mul_sum, hβ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have hcs := ps_cs η (fun i => ‖G i j - G' i j‖) (fun i => ‖G' i j‖)
  rw [← ps_two_sq hη, ← ps_two_sq hη] at hcs
  have h0 : 0 ≤ η * ∑ i, ‖G i j - G' i j‖ * ‖G' i j‖ :=
    mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 : η * ∑ i, ‖G i j - G' i j‖ * ‖G' i j‖ ≤
      muNorm l η 2 (fun a => G a j - G' a j) * muNorm l η 2 (fun i => G' i j) := by
    refine (pow_le_pow_iff_left₀ h0 (mul_nonneg (ps_nonneg hη _) (ps_nonneg hη _))
      (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    rw [← mul_pow] at hcs
    exact hcs
  exact h1.trans (mul_le_mul (hD j) (hN j) (ps_nonneg hη _) hX)

/-- The Schur bound for `Q^×`: column sums `∑_i |G̃_ij|², ∑_i |G̃'_ij|² ≤ b` give
`‖Q^×‖ ≤ βb`. -/
private lemma ps_fd_qx {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) {G G' : Matrix (Site l) (Site l) ℂ}
    (hs : ∀ i j, G j i = G i j) (hs' : ∀ i j, G' j i = G' i j)
    (hG : ∀ j, ∑ i, ‖G i j‖ ^ 2 ≤ b) (hG' : ∀ j, ∑ i, ‖G' i j‖ ^ 2 ≤ b) :
    OpNormLe (Matrix.of (fun i j => (β : ℂ) * G i j * G' i j)) (β * b) := by
  have hM : ∀ i j, ‖(Matrix.of (fun i j => (β : ℂ) * G i j * G' i j)) i j‖ =
      β * (‖G i j‖ * ‖G' i j‖) := by
    intro i j
    rw [Matrix.of_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ, mul_assoc]
  refine ps_schur_symm (by positivity) (fun i j => by rw [hM, hM, hs, hs']) fun j => ?_
  simp_rw [hM]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have : ∀ i, ‖G i j‖ * ‖G' i j‖ ≤ (‖G i j‖ ^ 2 + ‖G' i j‖ ^ 2) / 2 := fun i => by
    nlinarith [sq_nonneg (‖G i j‖ - ‖G' i j‖)]
  calc ∑ i, ‖G i j‖ * ‖G' i j‖ ≤ ∑ i, (‖G i j‖ ^ 2 + ‖G' i j‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => this i
    _ = ((∑ i, ‖G i j‖ ^ 2) + ∑ i, ‖G' i j‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ b := by linarith [hG j, hG' j]

/-- (13.30) for `‖q‖_{2,μ}`: from `q = Q^×(q − h)`, the inverse cap
`‖x‖ ≤ C_a‖(1 − Q)x‖` and `C_a‖Q^× − Q‖ ≤ 1/2`, `‖q‖_{2,μ} ≤ 2C_a‖Q^×‖‖h‖_{2,μ}`. -/
private lemma ps_fd_q2 {η D κ Ca : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hCa : 0 ≤ Ca)
    (hCD : Ca * D ≤ 1 / 2) {Qx Q' : Matrix (Site l) (Site l) ℂ} (hQD : OpNormLe (Qx - Q') D)
    (hQx : OpNormLe Qx κ) {q d : Site l → ℂ} (hqd : q = Qx *ᵥ (q - d))
    (hcap : ∀ x : Site l → ℂ, ∑ a, ‖x a‖ ^ 2 ≤ Ca ^ 2 * ∑ a, ‖((1 - Q') *ᵥ x) a‖ ^ 2) :
    muNorm l η 2 q ≤ 2 * Ca * κ * muNorm l η 2 d := by
  have hc : muNorm l η 2 q ≤ Ca * muNorm l η 2 ((1 - Q') *ᵥ q) := by
    refine ps_two_le (mul_nonneg hCa (ps_nonneg hη _)) ?_
    rw [mul_pow, ps_two_sq hη]
    calc η * ∑ x, ‖q x‖ ^ 2 ≤ η * (Ca ^ 2 * ∑ a, ‖((1 - Q') *ᵥ q) a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hcap q) hη
      _ = Ca ^ 2 * (η * ∑ a, ‖((1 - Q') *ᵥ q) a‖ ^ 2) := by ring
  have e : (1 - Q') *ᵥ q = (Qx - Q') *ᵥ q - Qx *ᵥ d := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec]
    nth_rewrite 1 [hqd]
    rw [Matrix.mulVec_sub]
    abel
  have h1 : muNorm l η 2 ((1 - Q') *ᵥ q) ≤ D * muNorm l η 2 q + κ * muNorm l η 2 d := by
    rw [e]
    refine (ps_tri hη (by norm_num) fun a => ?_).trans
      (add_le_add (ps_op hη hD hQD q) (ps_op hη hκ hQx d))
    rw [Pi.sub_apply]
    exact norm_sub_le _ _
  have hN := ps_nonneg (p := 2) hη q
  have h2 := mul_le_mul_of_nonneg_left h1 hCa
  have h3 : Ca * D * muNorm l η 2 q ≤ 1 / 2 * muNorm l η 2 q :=
    mul_le_mul_of_nonneg_right hCD hN
  nlinarith

/-- `‖r‖ = r` for a real `r ≥ 0` viewed in `ℂ`. -/
private lemma ps_nr {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- (13.30) for `‖q‖_{4,μ}`: from `q = Q^×(q − h)` with `β = ρη` and
`|G̃_ij||G̃'_ij| ≤ |w_ij|² + |w'_ij|² + 2|F_ij|²`,
`‖q‖_{4,μ} ≤ ρ(‖F₁‖ + ‖F₁'‖ + 2‖F₀‖)‖q − h‖_{2,μ}` for the operators
`F₁, F₁', F₀` of `μ`-kernels `|w_ij|², |w'_ij|², |F_ij|²`. -/
private lemma ps_fd_q4 {η ρ c C0 β : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hβ : β = ρ * η) {G G' F : Matrix (Site l) (Site l) ℂ} {q d : Site l → ℂ}
    (hqd : ∀ i, q i = ∑ j, (β : ℂ) * G i j * G' i j * d j)
    (h1 : muNorm l η 4 (fun i => ((η * ∑ j, ‖(G - F) i j‖ ^ 2 * ‖d j‖ : ℝ) : ℂ)) ≤
      c * muNorm l η 2 (fun j => ((‖d j‖ : ℝ) : ℂ)))
    (h1' : muNorm l η 4 (fun i => ((η * ∑ j, ‖(G' - F) i j‖ ^ 2 * ‖d j‖ : ℝ) : ℂ)) ≤
      c * muNorm l η 2 (fun j => ((‖d j‖ : ℝ) : ℂ)))
    (h0 : MuBounded l η 2 4 C0 (Matrix.of fun i j => ((‖F i j‖ ^ 2 : ℝ) : ℂ))) :
    muNorm l η 4 q ≤ ρ * (2 * c + 2 * C0) * muNorm l η 2 d := by
  have hφ : muNorm l η 2 (fun j => ((‖d j‖ : ℝ) : ℂ)) = muNorm l η 2 d := by
    simp only [muNorm, Complex.norm_real, norm_norm]
  rw [hφ] at h1 h1'
  set r1 : Site l → ℝ := fun i => η * ∑ j, ‖(G - F) i j‖ ^ 2 * ‖d j‖ with hr1
  set r1' : Site l → ℝ := fun i => η * ∑ j, ‖(G' - F) i j‖ ^ 2 * ‖d j‖ with hr1'
  set r0 : Site l → ℝ := fun i => η * ∑ j, ‖F i j‖ ^ 2 * ‖d j‖ with hr0
  have p1 : ∀ i, 0 ≤ r1 i := fun i => mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)
  have p1' : ∀ i, 0 ≤ r1' i := fun i => mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)
  have p0 : ∀ i, 0 ≤ r0 i := fun i => mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)
  have hS0 : muApply l η (Matrix.of fun i j => ((‖F i j‖ ^ 2 : ℝ) : ℂ))
      (fun j => ((‖d j‖ : ℝ) : ℂ)) = fun i => ((r0 i : ℝ) : ℂ) := by
    funext i
    simp only [muApply, Matrix.of_apply, hr0]
    push_cast
    rfl
  have h0' := h0 (fun j => ((‖d j‖ : ℝ) : ℂ))
  rw [hS0, hφ] at h0'
  have hpt : ∀ i, ‖q i‖ ≤ ρ * ‖(((r1 i + r1' i + 2 * r0 i) : ℝ) : ℂ)‖ := by
    intro i
    rw [ps_nr (by linarith [p1 i, p1' i, p0 i])]
    have hterm : ∀ j, ‖(β : ℂ) * G i j * G' i j * d j‖ ≤ ρ * η * (‖(G - F) i j‖ ^ 2 * ‖d j‖ +
        ‖(G' - F) i j‖ ^ 2 * ‖d j‖ + 2 * (‖F i j‖ ^ 2 * ‖d j‖)) := by
      intro j
      have hβ0 : 0 ≤ β := hβ ▸ mul_nonneg hρ hη
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0, hβ]
      have ha : ‖G i j‖ ≤ ‖(G - F) i j‖ + ‖F i j‖ := by
        rw [Matrix.sub_apply]
        simpa using norm_add_le (G i j - F i j) (F i j)
      have ha' : ‖G' i j‖ ≤ ‖(G' - F) i j‖ + ‖F i j‖ := by
        rw [Matrix.sub_apply]
        simpa using norm_add_le (G' i j - F i j) (F i j)
      have hprod : ‖G i j‖ * ‖G' i j‖ ≤
          ‖(G - F) i j‖ ^ 2 + ‖(G' - F) i j‖ ^ 2 + 2 * ‖F i j‖ ^ 2 := by
        have := mul_le_mul ha ha' (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖(G - F) i j‖ - ‖(G' - F) i j‖),
          sq_nonneg (‖(G - F) i j‖ - ‖F i j‖), sq_nonneg (‖(G' - F) i j‖ - ‖F i j‖)]
      have hρη : 0 ≤ ρ * η := mul_nonneg hρ hη
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hρη) (norm_nonneg (d j))
      calc ρ * η * ‖G i j‖ * ‖G' i j‖ * ‖d j‖ = ρ * η * (‖G i j‖ * ‖G' i j‖) * ‖d j‖ := by ring
        _ ≤ ρ * η * (‖(G - F) i j‖ ^ 2 + ‖(G' - F) i j‖ ^ 2 + 2 * ‖F i j‖ ^ 2) * ‖d j‖ := this
        _ = _ := by ring
    calc ‖q i‖ ≤ ∑ j, ‖(β : ℂ) * G i j * G' i j * d j‖ := by rw [hqd i]; exact norm_sum_le _ _
      _ ≤ ∑ j, ρ * η * (‖(G - F) i j‖ ^ 2 * ‖d j‖ + ‖(G' - F) i j‖ ^ 2 * ‖d j‖ +
          2 * (‖F i j‖ ^ 2 * ‖d j‖)) := Finset.sum_le_sum fun j _ => hterm j
      _ = ρ * η * ((∑ j, ‖(G - F) i j‖ ^ 2 * ‖d j‖) + (∑ j, ‖(G' - F) i j‖ ^ 2 * ‖d j‖) +
          2 * ∑ j, ‖F i j‖ ^ 2 * ‖d j‖) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ρ * (r1 i + r1' i + 2 * r0 i) := by simp only [hr1, hr1', hr0]; ring
  have hb : muNorm l η 4 (fun i => (((r1 i + r1' i + 2 * r0 i) : ℝ) : ℂ)) ≤
      (c + c + 2 * C0) * muNorm l η 2 d := by
    have t1 := ps_tri (p := 4) hη (by norm_num) (a := fun i => ((r1 i : ℝ) : ℂ))
      (b := fun i => (((r1' i + 2 * r0 i) : ℝ) : ℂ))
      (c := fun i => (((r1 i + r1' i + 2 * r0 i) : ℝ) : ℂ)) fun i => by
        rw [ps_nr (by linarith [p1 i, p1' i, p0 i]), ps_nr (p1 i),
          ps_nr (by linarith [p1' i, p0 i])]
        linarith
    have t2 := ps_tri (p := 4) hη (by norm_num) (a := fun i => ((r1' i : ℝ) : ℂ))
      (b := fun i => (((2 * r0 i) : ℝ) : ℂ))
      (c := fun i => (((r1' i + 2 * r0 i) : ℝ) : ℂ)) fun i => by
        rw [ps_nr (by linarith [p1' i, p0 i]), ps_nr (p1' i), ps_nr (by linarith [p0 i])]
    have t3 := ps_le (p := 4) hη (by norm_num) (zero_le_two)
      (a := fun i => (((2 * r0 i) : ℝ) : ℂ)) (b := fun i => ((r0 i : ℝ) : ℂ)) fun i => by
        rw [ps_nr (by linarith [p0 i]), ps_nr (p0 i)]
    have hd := ps_nonneg (p := 2) hη d
    nlinarith
  calc muNorm l η 4 q ≤ ρ * muNorm l η 4 (fun i => (((r1 i + r1' i + 2 * r0 i) : ℝ) : ℂ)) :=
        ps_le hη (by norm_num) hρ hpt
    _ ≤ ρ * ((c + c + 2 * C0) * muNorm l η 2 d) := mul_le_mul_of_nonneg_left hb hρ
    _ = ρ * (2 * c + 2 * C0) * muNorm l η 2 d := by ring

/-- The facts used in (13.30) at one admissible state with inverse `G̃` and `β > 0`:
symmetry, the Ward bound `∑_i |G̃_ij|² ≤ (9/7)/β` from `Im ν ∈ [7Y/8, 9Y/8]`, the column bounds
in `L²(μ)` and `L⁴(μ)`, and the row and column bounds of `w = G̃ − F`. -/
private lemma ps_fd_state {Z : Site l → ℝ} {E β η Y T₁ N2 PF2 PF4 : ℝ} {ν : Site l → ℂ}
    {F : Matrix (Site l) (Site l) ℂ} (hη : 0 ≤ η) (hβ : 0 < β) (hY : 0 < Y)
    (hr : IsPositiveRoot (respHam Z) E β ν)
    (hIm : ∀ x, 7 / 8 * Y ≤ (ν x).im ∧ (ν x).im ≤ 9 / 8 * Y)
    (hN2 : 0 ≤ N2) (hN2' : 9 / 7 * (η / β) ≤ N2 ^ 2)
    (hF2 : ∀ j, muNorm l η 2 (fun i => F i j) ≤ PF2)
    (hF4 : ∀ j, muNorm l η 4 (fun i => F i j) ≤ PF4)
    (hFs : ∀ i j, F j i = F i j)
    (hw : ∀ x, muNorm l η 4 (fun j => (fieldPencil (respHam Z) E β ν)⁻¹ j x - F j x) ≤ T₁) :
    (∀ i j, (fieldPencil (respHam Z) E β ν)⁻¹ j i = (fieldPencil (respHam Z) E β ν)⁻¹ i j) ∧
    (∀ j, ∑ i, ‖(fieldPencil (respHam Z) E β ν)⁻¹ i j‖ ^ 2 ≤ 9 / 7 / β) ∧
    (∀ j, muNorm l η 2 (fun i => (fieldPencil (respHam Z) E β ν)⁻¹ i j) ≤ N2) ∧
    (∀ j, muNorm l η 4 (fun i => (fieldPencil (respHam Z) E β ν)⁻¹ i j) ≤ T₁ + PF4) ∧
    (∀ i, η * ∑ j, ‖((fieldPencil (respHam Z) E β ν)⁻¹ - F) i j‖ ^ 4 ≤ T₁ ^ 4) ∧
    (∀ i, η * ∑ j, ‖((fieldPencil (respHam Z) E β ν)⁻¹ - F) i j‖ ^ 2 ≤ (N2 + PF2) ^ 2) ∧
    (∀ j, η * ∑ i, ‖((fieldPencil (respHam Z) E β ν)⁻¹ - F) i j‖ ^ 2 ≤ (N2 + PF2) ^ 2) := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  have hs : ∀ i j, G j i = G i j := fun i j => ps_symm hr.1 i j
  have hW : ∀ j, ∑ i, ‖G i j‖ ^ 2 ≤ 9 / 7 / β := by
    intro j
    refine (ps_col_sq hβ (by positivity : (0 : ℝ) < 7 / 8 * Y) hr (fun x => (hIm x).1) j).trans ?_
    rw [div_le_div_iff₀ (by positivity) hβ]
    have := (hIm j).2
    nlinarith
  have hN : ∀ j, muNorm l η 2 (fun i => G i j) ≤ N2 := by
    intro j
    refine ps_two_le hN2 ((mul_le_mul_of_nonneg_left (hW j) hη).trans ?_)
    calc η * (9 / 7 / β) = 9 / 7 * (η / β) := by ring
      _ ≤ N2 ^ 2 := hN2'
  have hsplit : ∀ p : ℝ, 1 ≤ p → ∀ j,
      muNorm l η p (fun i => G i j) ≤ muNorm l η p (fun i => G i j - F i j) +
        muNorm l η p (fun i => F i j) := fun p hp j =>
    ps_tri hη hp fun i => by simpa using norm_add_le (G i j - F i j) (F i j)
  have hw2 : ∀ j, η * ∑ i, ‖(G - F) i j‖ ^ 2 ≤ (N2 + PF2) ^ 2 := by
    intro j
    have h1 : muNorm l η 2 (fun i => G i j - F i j) ≤ N2 + PF2 :=
      (ps_tri hη (by norm_num) fun i => norm_sub_le _ _).trans (add_le_add (hN j) (hF2 j))
    have e : η * ∑ i, ‖(G - F) i j‖ ^ 2 = muNorm l η 2 (fun i => G i j - F i j) ^ 2 := by
      rw [ps_two_sq hη]
      simp only [Matrix.sub_apply]
    rw [e]
    exact pow_le_pow_left₀ (ps_nonneg hη _) h1 2
  refine ⟨hs, hW, hN, fun j => (hsplit 4 (by norm_num) j).trans (add_le_add (hw j) (hF4 j)),
    fun i => ?_, fun i => ?_, hw2⟩
  · have e : η * ∑ j, ‖(G - F) i j‖ ^ 4 = muNorm l η 4 (fun j => G j i - F j i) ^ 4 := by
      rw [ps_four_pow hη]
      simp only [Matrix.sub_apply, hs i, hFs i]
    rw [e]
    exact pow_le_pow_left₀ (ps_nonneg hη _) (hw i) 4
  · have e : η * ∑ j, ‖(G - F) i j‖ ^ 2 = η * ∑ j, ‖(G - F) j i‖ ^ 2 := by
      simp only [Matrix.sub_apply, hs i, hFs i]
    rw [e]
    exact hw2 i

/-- From `‖p‖_{2,μ}² + ‖p‖_{4,μ}⁴ ≤ K R⁸` with `K ≥ 1`: `‖p‖_{2,μ} ≤ KR⁴` and `‖p‖_{4,μ} ≤ KR²`. -/
private lemma ps_fd_prof {η Kp R a : ℝ} (hη : 0 ≤ η) (hKp1 : 1 ≤ Kp)
    {p : Site l → ℝ}
    (h : muNorm l η 2 (fun x => (p x : ℂ)) ^ 2 + muNorm l η 4 (fun x => (p x : ℂ)) ^ 4 ≤ a)
    (ha : a ≤ Kp * R ^ 8) :
    muNorm l η 2 (fun x => (p x : ℂ)) ≤ Kp * R ^ 4 ∧
      muNorm l η 4 (fun x => (p x : ℂ)) ≤ Kp * R ^ 2 := by
  have h2 := ps_nonneg (p := 2) hη (fun x => (p x : ℂ))
  have h4 := ps_nonneg (p := 4) hη (fun x => (p x : ℂ))
  have hR8 : 0 ≤ R ^ 8 := by positivity
  have hK0 : 0 ≤ Kp := by linarith
  constructor
  · refine (pow_le_pow_iff_left₀ h2 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    have hK : Kp ≤ Kp ^ 2 := le_self_pow₀ hKp1 (by norm_num)
    have : Kp * R ^ 8 ≤ (Kp * R ^ 4) ^ 2 := by
      calc Kp * R ^ 8 ≤ Kp ^ 2 * R ^ 8 := mul_le_mul_of_nonneg_right hK hR8
        _ = (Kp * R ^ 4) ^ 2 := by ring
    have := pow_nonneg h4 4
    linarith
  · refine (pow_le_pow_iff_left₀ h4 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    have hK : Kp ≤ Kp ^ 4 := le_self_pow₀ hKp1 (by norm_num)
    have : Kp * R ^ 8 ≤ (Kp * R ^ 2) ^ 4 := by
      calc Kp * R ^ 8 ≤ Kp ^ 4 * R ^ 8 := mul_le_mul_of_nonneg_right hK hR8
        _ = (Kp * R ^ 2) ^ 4 := by ring
    have := pow_nonneg h2 2
    linarith

/-- The assembly of (13.30) at two admissible states, with `β = ρη`, `ρ = (TR⁸)⁻¹`
(`R = Y^{1/8}`, `T = e^s ≤ T₀`, `T₀³ ≤ R`): the column bound, the Schur bound for `Q^× − Q`,
the inverse cap and the `L⁴` bound of `q`. -/
private lemma ps_fd_final {η β ρ T T₀ T₁ R R₀ Ca Cℓ PF2 PF4 CP Kp CK : ℝ}
    (hη : 0 < η) (hβρ : β = ρ * η) (hρ : ρ = (T * R ^ 8)⁻¹) (hT1 : 1 ≤ T) (hTT₀ : T ≤ T₀)
    (hT03 : T₀ ^ 3 ≤ R) (hR1 : 1 ≤ R) (hT₁ : 1 ≤ T₁) (hT₁' : T₁ ≤ 2 * T₀)
    (hCa : 0 < Ca) (hCℓ : 0 < Cℓ) (hCP : 0 < CP) (hKp : 1 ≤ Kp) (hCK : 0 < CK) (hR₀ : 0 < R₀)
    (hRb : 4 * Ca * (8 + 2 * Cℓ * R₀ * (2 + CP * Kp)) ≤ R)
    (hPF2 : PF2 = CP * (Kp * R ^ 4)) (hPF4 : PF4 = CP * (Kp * R ^ 2))
    {G G' F : Matrix (Site l) (Site l) ℂ} {q : Site l → ℂ} {h : Site l → ℝ}
    (hs : ∀ i j, G j i = G i j) (hs' : ∀ i j, G' j i = G' i j)
    (hWG : ∀ j, ∑ i, ‖G i j‖ ^ 2 ≤ 9 / 7 / β) (hWG' : ∀ j, ∑ i, ‖G' i j‖ ^ 2 ≤ 9 / 7 / β)
    (hNG' : ∀ j, muNorm l η 2 (fun i => G' i j) ≤ 2 * T * R ^ 4)
    (hLG' : ∀ j, muNorm l η 4 (fun i => G' i j) ≤ T₁ + PF4)
    (hw4 : ∀ i, η * ∑ j, ‖(G - F) i j‖ ^ 4 ≤ T₁ ^ 4)
    (hw2r : ∀ i, η * ∑ j, ‖(G - F) i j‖ ^ 2 ≤ (2 * T * R ^ 4 + PF2) ^ 2)
    (hw2c : ∀ j, η * ∑ i, ‖(G - F) i j‖ ^ 2 ≤ (2 * T * R ^ 4 + PF2) ^ 2)
    (hw4' : ∀ i, η * ∑ j, ‖(G' - F) i j‖ ^ 4 ≤ T₁ ^ 4)
    (hw2r' : ∀ i, η * ∑ j, ‖(G' - F) i j‖ ^ 2 ≤ (2 * T * R ^ 4 + PF2) ^ 2)
    (hw2c' : ∀ j, η * ∑ i, ‖(G' - F) i j‖ ^ 2 ≤ (2 * T * R ^ 4 + PF2) ^ 2)
    (hA : MuBounded l η 2 2 (2 * T) G) (hB : MuBounded l η (4 / 3) 2 (2 * Cℓ * T₀ ^ 2) G)
    (hqi : ∀ i, ‖q i‖ ≤ 2 * T⁻¹ * (R ^ 2)⁻¹)
    (hh : muNorm l η 2 (fun i => (h i : ℂ)) ≤ R₀)
    (hcol : ∀ a i, G a i - G' a i = muApply l η G (fun j => (q j - (h j : ℂ)) * G' j i) a)
    (hdiag : ∀ i, q i = ∑ j, (β : ℂ) * G i j * G' i j * (q j - (h j : ℂ)))
    (hcap : ∀ x : Site l → ℂ,
      ∑ a, ‖x a‖ ^ 2 ≤ Ca ^ 2 * ∑ a, ‖((1 - analyticQ G' β) *ᵥ x) a‖ ^ 2)
    (hK0 : MuBounded l η 2 4 CK (Matrix.of fun i j => ((‖F i j‖ ^ 2 : ℝ) : ℂ))) :
    OpNormLe (Matrix.of (fun i j => (β : ℂ) * G i j * G' i j) - analyticQ G' β)
        (2 * (8 + 2 * Cℓ * R₀ * (2 + CP * Kp)) * T₀ ^ 3 * (R ^ 2)⁻¹) ∧
      muNorm l η 2 q ≤ 2 * Ca * (9 / 7) * R₀ ∧
      muNorm l η 4 q ≤ (4 * (2 + CP * Kp) + 2 * CK) * (2 * Ca * (9 / 7) * R₀ + R₀) * T₀ ^ 3 *
        (R ^ 4)⁻¹ := by
  set LF := 2 + CP * Kp with hLF
  set K₂ := 8 + 2 * Cℓ * R₀ * LF with hK₂
  have hT0 : 0 < T := by linarith
  have hT₀1 : 1 ≤ T₀ := by linarith
  have hR0 : 0 < R := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hβ0 : 0 < β := by rw [hβρ]; positivity
  have hLF0 : 0 < LF := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have hT₀3 : T₀ ≤ T₀ ^ 3 := le_self_pow₀ hT₀1 (by norm_num)
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  -- the column bound
  have hX : ∀ j, muNorm l η 2 (fun a => G a j - G' a j) ≤ K₂ * T₀ ^ 3 * R ^ 2 := by
    intro j
    refine (ps_fd_col hη.le (by positivity) (by positivity) (by positivity) hA hB hqi hh j
      (hNG' j) (hLG' j) (fun a => hcol a j)).trans ?_
    have e1 : 2 * T * (2 * T⁻¹ * (R ^ 2)⁻¹ * (2 * T * R ^ 4)) = 8 * T * R ^ 2 := by
      field_simp
      ring
    have h2 : T₁ + PF4 ≤ LF * T₀ * R ^ 2 := by
      rw [hPF4, hLF]
      have a1 : T₁ ≤ 2 * T₀ * R ^ 2 := hT₁'.trans (le_mul_of_one_le_right (by positivity) hR2)
      have a2 : CP * (Kp * R ^ 2) ≤ CP * Kp * T₀ * R ^ 2 := by
        have : CP * Kp * R ^ 2 ≤ CP * Kp * R ^ 2 * T₀ :=
          le_mul_of_one_le_right (by positivity) hT₀1
        linarith
      linarith
    have h3 : 8 * T * R ^ 2 ≤ 8 * T₀ ^ 3 * R ^ 2 := by
      have : T ≤ T₀ ^ 3 := hTT₀.trans hT₀3
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 8 * R ^ 2)
      linarith
    have h4 : 2 * Cℓ * T₀ ^ 2 * (R₀ * (T₁ + PF4)) ≤ 2 * Cℓ * T₀ ^ 2 * (R₀ * (LF * T₀ * R ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hR₀.le) (by positivity)
    rw [e1]
    calc 8 * T * R ^ 2 + 2 * Cℓ * T₀ ^ 2 * (R₀ * (T₁ + PF4)) ≤
        8 * T₀ ^ 3 * R ^ 2 + 2 * Cℓ * T₀ ^ 2 * (R₀ * (LF * T₀ * R ^ 2)) := add_le_add h3 h4
      _ = K₂ * T₀ ^ 3 * R ^ 2 := by rw [hK₂]; ring
  -- the Schur bound for `Q^× − Q`
  set D := 2 * K₂ * T₀ ^ 3 * (R ^ 2)⁻¹ with hD
  have hD0 : 0 ≤ D := by positivity
  have hOp : OpNormLe (Matrix.of (fun i j => (β : ℂ) * G i j * G' i j) - analyticQ G' β) D := by
    have h := ps_fd_op hη.le hρ0.le (by positivity) (by positivity) hβρ hs hs' hX hNG'
    have e : ρ * (K₂ * T₀ ^ 3 * R ^ 2 * (2 * T * R ^ 4)) = D := by
      rw [hρ, hD]
      field_simp
    rwa [e] at h
  have hCD : Ca * D ≤ 1 / 2 := by
    have e : Ca * D = 2 * Ca * K₂ * T₀ ^ 3 / R ^ 2 := by rw [hD]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : 2 * Ca * K₂ * T₀ ^ 3 ≤ 2 * Ca * K₂ * R :=
      mul_le_mul_of_nonneg_left hT03 (by positivity)
    nlinarith
  -- `‖q‖_{2,μ}`
  have hQx : OpNormLe (Matrix.of (fun i j => (β : ℂ) * G i j * G' i j)) (9 / 7) := by
    have h := ps_fd_qx hβ0.le (by positivity) hs hs' hWG hWG'
    rwa [show β * (9 / 7 / β) = 9 / 7 by field_simp] at h
  have hqd : q = Matrix.of (fun i j => (β : ℂ) * G i j * G' i j) *ᵥ
      (q - fun i => (h i : ℂ)) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply]
    exact hdiag i
  have hq2 : muNorm l η 2 q ≤ 2 * Ca * (9 / 7) * R₀ :=
    (ps_fd_q2 hη.le hD0 (by norm_num) hCa.le hCD hOp hQx hqd hcap).trans
      (mul_le_mul_of_nonneg_left hh (by positivity))
  refine ⟨hOp, hq2, ?_⟩
  -- `‖q‖_{4,μ}`
  set c := 2 * LF * T₀ ^ 2 * R ^ 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have hprod : T₁ * (2 * T * R ^ 4 + PF2) ≤ c := by
    have a1 : 2 * T * R ^ 4 + PF2 ≤ LF * T₀ * R ^ 4 := by
      rw [hPF2, hLF]
      have b1 : 2 * T * R ^ 4 ≤ 2 * T₀ * R ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have b2 : CP * Kp * R ^ 4 ≤ CP * Kp * R ^ 4 * T₀ :=
        le_mul_of_one_le_right (by positivity) hT₀1
      nlinarith
    calc T₁ * (2 * T * R ^ 4 + PF2) ≤ (2 * T₀) * (LF * T₀ * R ^ 4) :=
          mul_le_mul hT₁' a1 (by rw [hPF2]; positivity) (by positivity)
      _ = c := by rw [hc]; ring
  have hcAB : T₁ ^ 4 * ((2 * T * R ^ 4 + PF2) ^ 2) ^ 2 ≤ c ^ 4 := by
    calc T₁ ^ 4 * ((2 * T * R ^ 4 + PF2) ^ 2) ^ 2 = (T₁ * (2 * T * R ^ 4 + PF2)) ^ 4 := by ring
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by rw [hPF2]; positivity) hprod 4
  have h1 := ps_F1 hη.le (sq_nonneg _) hc0 hcAB (G - F) hw4 hw2r hw2c
    (fun j => ‖q j - (h j : ℂ)‖) (fun j => norm_nonneg _)
  have h1' := ps_F1 hη.le (sq_nonneg _) hc0 hcAB (G' - F) hw4' hw2r' hw2c'
    (fun j => ‖q j - (h j : ℂ)‖) (fun j => norm_nonneg _)
  have hq4 := ps_fd_q4 hη.le hρ0.le hβρ (d := fun j => q j - (h j : ℂ)) hdiag h1 h1'
    hK0
  have hd2 : muNorm l η 2 (fun j => q j - (h j : ℂ)) ≤ 2 * Ca * (9 / 7) * R₀ + R₀ :=
    (ps_tri hη.le (by norm_num) fun j => norm_sub_le _ _).trans (add_le_add hq2 hh)
  have hρc : ρ * (2 * c + 2 * CK) ≤ (4 * LF + 2 * CK) * T₀ ^ 3 * (R ^ 4)⁻¹ := by
    rw [hρ, inv_mul_le_iff₀ (by positivity)]
    have e : T * R ^ 8 * ((4 * LF + 2 * CK) * T₀ ^ 3 * (R ^ 4)⁻¹) =
        (4 * LF + 2 * CK) * (T₀ ^ 3 * T * R ^ 4) := by
      field_simp
    rw [e]
    have hu1 : 1 ≤ T₀ ^ 3 * T * R ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT₀1) hT1)
        (one_le_pow₀ hR1)
    have hu2 : T₀ ^ 2 * R ^ 4 ≤ T₀ ^ 3 * T * R ^ 4 := by
      have : T₀ ^ 2 ≤ T₀ ^ 3 * T := by
        calc T₀ ^ 2 ≤ T₀ ^ 3 := pow_le_pow_right₀ hT₀1 (by norm_num)
          _ ≤ T₀ ^ 3 * T := le_mul_of_one_le_right (by positivity) hT1
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ 4 * LF)
    have := mul_le_mul_of_nonneg_left hu1 (by positivity : (0 : ℝ) ≤ 2 * CK)
    rw [hc]
    nlinarith
  calc muNorm l η 4 q ≤ ρ * (2 * c + 2 * CK) * muNorm l η 2 (fun j => q j - (h j : ℂ)) := hq4
    _ ≤ ((4 * LF + 2 * CK) * T₀ ^ 3 * (R ^ 4)⁻¹) * (2 * Ca * (9 / 7) * R₀ + R₀) :=
        mul_le_mul hρc hd2 (ps_nonneg hη.le _) (by positivity)
    _ = _ := by ring

/-- (13.30) at one point of the window: the four bounds for the instantiated inputs (the
column profile of `F`, the `L²→L⁴` bound of `F₀`, the `L²→L⁴` bound of `𝖠` and the inverse cap
at the typical state), with `C' = 3` and the constant `C` fixed before `δ ≤ 1/24`. -/
private lemma ps_fd_point {𝔪 E cg δ R₀ T₁ s Cℓ CP CK CY Ca Kp T₀ β C : ℝ} {m z : ℂ}
    {Z Z' : Site l → ℝ} {ν ν' : Site l → ℂ} {G G' : Matrix (Site l) (Site l) ℂ}
    {q : Site l → ℂ}
    (hz : z = E + ((1 / 𝔪 : ℝ) : ℂ) * m) (hT₀ : T₀ = m.im ^ δ) (hβ : β = remVar (1 / 𝔪) s)
    (hG : G = (fieldPencil (respHam Z) E β ν)⁻¹)
    (hG' : G' = (fieldPencil (respHam Z') E β ν')⁻¹)
    (hq : q = fun i => (β : ℂ) * (ν i - ν' i) / (z.im : ℂ))
    (hC : C = 2 * (8 + 2 * Cℓ * R₀ * (2 + CP * Kp)) + 2 * Ca * (9 / 7) * R₀ +
      (4 * (2 + CP * Kp) + 2 * CK) * (2 * Ca * (9 / 7) * R₀ + R₀))
    (hCℓ : 0 < Cℓ) (hCP : 0 < CP) (hCK : 0 < CK) (hCa0 : 0 < Ca) (hKp1 : 1 ≤ Kp)
    (hKpC : CP * CY ≤ Kp) (hR₀ : 0 < R₀) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 24) (h𝔪0 : 0 < 𝔪)
    (hη : 0 < z.im) (hY1 : 1 ≤ m.im) (hY𝔪 : m.im ≤ 𝔪)
    (hRb8 : (4 * Ca * (8 + 2 * Cℓ * R₀ * (2 + CP * Kp))) ^ 8 ≤ m.im)
    (hΛ : 1 + |Real.log z.im| ≤ CY * m.im)
    (hPz : ∀ u : Site l, (∀ x, ‖freeKernel l z x u‖ ≤ CP * colProfile l z u x) ∧
      muNorm l z.im 2 (fun x => (colProfile l z u x : ℂ)) ^ 2 +
        muNorm l z.im 4 (fun x => (colProfile l z u x : ℂ)) ^ 4 ≤ CP * (1 + |Real.log z.im|) ∧
      (∀ x, ‖muApply l z.im (kernelSq l z) (fun y => ((colProfile l z u y ^ 2 : ℝ) : ℂ)) x‖ ≤
        CP * (1 + colProfile l z u x ^ 2)))
    (hK0 : MuBounded l z.im 2 4 CK (kernelSq l z))
    (hs : 0 ≤ s) (hsT : s ≤ Real.log T₀) (hT₁ : 1 ≤ T₁) (hT₁' : T₁ ≤ 2 * T₀)
    (hN : PairNode E 𝔪 cg m Z s ν T₁) (hN' : PairNode E 𝔪 cg m Z' s ν' T₁)
    (hh : muNorm l z.im 2 (fun i => (((Z i - Z' i) / z.im : ℝ) : ℂ)) ≤ R₀)
    (hleg : (∀ y, m.im / 2 ≤ (ν y).im ∧ (ν y).im ≤ 2 * m.im) →
      MuBounded l z.im 2 4
        (Cℓ * Real.sqrt (Real.exp s * (Real.exp s ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ)))) G)
    (hbr : s ≤ 1 * Real.log 𝔪 → InvBound (clData E (1 / 𝔪) m.im (Z', s) ν') Ca) :
    supNorm q ≤ 2 * Real.exp (-s) * m.im ^ (-(0.3 : ℝ)) ∧
      OpNormLe (Matrix.of (fun i j => (β : ℂ) * G i j * G' i j) - analyticQ G' β)
        (C * T₀ ^ (3 : ℝ) * m.im ^ (-(1 / 4 : ℝ))) ∧
      muNorm l z.im 2 q ≤ C ∧ muNorm l z.im 4 q ≤ C * T₀ ^ (3 : ℝ) * m.im ^ (-(1 / 2 : ℝ)) := by
  subst hz hT₀ hβ hG hG' hq hC
  set z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m with hzdef
  set T₀ := m.im ^ δ with hT₀def
  set β := remVar (1 / 𝔪) s with hβdef0
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hGdef
  set G' := (fieldPencil (respHam Z') E β ν')⁻¹ with hG'def
  set q : Site l → ℂ := fun i => (β : ℂ) * (ν i - ν' i) / (z.im : ℂ) with hqdef
  set LF : ℝ := 2 + CP * Kp with hLF
  set K₂ : ℝ := 8 + 2 * Cℓ * R₀ * LF with hK₂
  set Q2 : ℝ := 2 * Ca * (9 / 7) * R₀ with hQ2
  set C : ℝ := 2 * K₂ + Q2 + (4 * LF + 2 * CK) * (Q2 + R₀) with hC
  have hLF0 : 0 < LF := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have hQ20 : 0 < Q2 := by positivity
  have hY0 : 0 < m.im := by linarith
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  -- powers of `Y`
  set R : ℝ := m.im ^ (1 / 8 : ℝ) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hY1 (by norm_num)
  have hR0 : 0 < R := by linarith
  have hR8 : R ^ 8 = m.im := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  have hY14 : m.im ^ (-(1 / 4 : ℝ)) = (R ^ 2)⁻¹ := by
    rw [Real.rpow_neg hY0.le, hR, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  have hY12 : m.im ^ (-(1 / 2 : ℝ)) = (R ^ 4)⁻¹ := by
    rw [Real.rpow_neg hY0.le, hR, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  have hY03 : m.im ^ (-(0.3 : ℝ)) ≤ (R ^ 2)⁻¹ := by
    rw [← hY14]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hT₀0 : 0 < T₀ := by linarith
  have hT03 : T₀ ^ 3 ≤ R := by
    calc T₀ ^ 3 = m.im ^ (δ * 3) := by
          rw [show δ * 3 = δ * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul hY0.le, Real.rpow_natCast]
      _ ≤ R := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hT₀3 : T₀ ^ (3 : ℝ) = T₀ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hRb : 4 * Ca * K₂ ≤ R := by
    have h8 : (4 * Ca * K₂) ^ 8 ≤ R ^ 8 := hR8 ▸ hRb8
    exact (pow_le_pow_iff_left₀ (by positivity) hR0.le (by norm_num)).1 h8
  -- the time `T = e^s`
  set T : ℝ := Real.exp s with hTdef
  have hT1 : 1 ≤ T := Real.one_le_exp hs
  have hT0 : 0 < T := Real.exp_pos s
  have hTT₀ : T ≤ T₀ := by
    have := Real.exp_le_exp.2 hsT
    rwa [Real.exp_log hT₀0] at this
  have hTe : T * Real.exp (-s) = 1 := by rw [hTdef, ← Real.exp_add]; simp
  have hβdef : β = 1 / 𝔪 * Real.exp (-s) := rfl
  have hβ0 : 0 < β := by rw [hβdef]; positivity
  set ρ : ℝ := (T * R ^ 8)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hβρ : β = ρ * z.im := by
    rw [hβdef, hρ, hzim, ← hR8]
    field_simp
    rw [← hTe]
    ring
  have hηβ : z.im / β = T * R ^ 8 := by
    rw [hβρ, hρ]
    field_simp
  -- the two states
  obtain ⟨hmarg, hsup, hCT⟩ := hN
  obtain ⟨hmarg', hsup', hCT'⟩ := hN'
  have hr : IsPositiveRoot (respHam Z) E β ν := hmarg.1
  have hr' : IsPositiveRoot (respHam Z') E β ν' := hmarg'.1
  have hIm := ps_node_im hY0 hmarg
  have hIm' := ps_node_im hY0 hmarg'
  -- (F1): `‖q‖_∞ ≤ 2a_sY^{−.3}`
  have hqinf : ∀ i, ‖q i‖ ≤ 2 * Real.exp (-s) * m.im ^ (-(0.3 : ℝ)) := by
    intro i
    have hd : ‖ν i - ν' i‖ ≤ 2 * m.im ^ (0.7 : ℝ) := by
      have h1 := (ps_le_sup _ i).trans hsup
      have h2 := (ps_le_sup _ i).trans hsup'
      calc ‖ν i - ν' i‖ = ‖(ν i - m) - (ν' i - m)‖ := by ring_nf
        _ ≤ ‖ν i - m‖ + ‖ν' i - m‖ := norm_sub_le _ _
        _ ≤ 2 * m.im ^ (0.7 : ℝ) := by linarith
    have e : ‖q i‖ = Real.exp (-s) / m.im * ‖ν i - ν' i‖ := by
      simp only [q]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
        Real.norm_of_nonneg hη.le, hβdef, hzim]
      field_simp
    have hY7 : m.im ^ (0.7 : ℝ) = m.im ^ (-(0.3 : ℝ)) * m.im := by
      rw [← Real.rpow_add_one hY0.ne']
      norm_num
    rw [e]
    calc Real.exp (-s) / m.im * ‖ν i - ν' i‖ ≤ Real.exp (-s) / m.im * (2 * m.im ^ (0.7 : ℝ)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2 * Real.exp (-s) * m.im ^ (-(0.3 : ℝ)) := by
          rw [hY7]
          field_simp
  have hqi : ∀ i, ‖q i‖ ≤ 2 * Real.exp (-s) * (R ^ 2)⁻¹ := fun i =>
    (hqinf i).trans (mul_le_mul_of_nonneg_left hY03 (by positivity))
  -- the free kernel
  have hFs : ∀ i j, freeKernel l z j i = freeKernel l z i j := fun i j =>
    ps_free_symm z hη.ne' i j
  have hprof : ∀ j, muNorm l z.im 2 (fun x => ((colProfile l z j x : ℝ) : ℂ)) ≤ Kp * R ^ 4 ∧
      muNorm l z.im 4 (fun x => ((colProfile l z j x : ℝ) : ℂ)) ≤ Kp * R ^ 2 := by
    intro j
    obtain ⟨-, hpn, -⟩ := hPz j
    have hΛ' : CP * (1 + |Real.log z.im|) ≤ Kp * R ^ 8 := by
      rw [hR8]
      calc CP * (1 + |Real.log z.im|) ≤ CP * (CY * m.im) :=
            mul_le_mul_of_nonneg_left hΛ hCP.le
        _ = CP * CY * m.im := by ring
        _ ≤ Kp * m.im := mul_le_mul_of_nonneg_right hKpC hY0.le
    exact ps_fd_prof hη.le hKp1 hpn hΛ'
  have hFcol : ∀ (p : ℝ) (hp : 0 < p) (j : Site l), muNorm l z.im p (fun i => freeKernel l z i j) ≤
      CP * muNorm l z.im p (fun x => ((colProfile l z j x : ℝ) : ℂ)) := by
    intro p hp j
    obtain ⟨hFp, -, -⟩ := hPz j
    exact ps_le hη.le hp hCP.le fun i => by
      rw [ps_nr (ps_profile_pos hη j i).le]
      exact hFp i
  have hF2 : ∀ j, muNorm l z.im 2 (fun i => freeKernel l z i j) ≤ CP * (Kp * R ^ 4) := fun j =>
    (hFcol 2 (by norm_num) j).trans (mul_le_mul_of_nonneg_left (hprof j).1 hCP.le)
  have hF4 : ∀ j, muNorm l z.im 4 (fun i => freeKernel l z i j) ≤ CP * (Kp * R ^ 2) := fun j =>
    (hFcol 4 (by norm_num) j).trans (mul_le_mul_of_nonneg_left (hprof j).2 hCP.le)
  have hN2' : 9 / 7 * (z.im / β) ≤ (2 * T * R ^ 4) ^ 2 := by
    rw [hηβ]
    have h0 : 0 ≤ T * R ^ 8 := by positivity
    calc 9 / 7 * (T * R ^ 8) ≤ (4 * T) * (T * R ^ 8) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ = (2 * T * R ^ 4) ^ 2 := by ring
  obtain ⟨hsG, hWG, hNG, -, hw4, hw2r, hw2c⟩ := ps_fd_state hη.le hβ0 hY0 hr hIm
    (by positivity) hN2' hF2 hF4 hFs hCT.1
  obtain ⟨hsG', hWG', hNG', hLG', hw4', hw2r', hw2c'⟩ := ps_fd_state hη.le hβ0 hY0 hr' hIm'
    (by positivity) hN2' hF2 hF4 hFs hCT'.1
  obtain ⟨hcolid, hdiagid⟩ := ps_fd_ident hη.ne' hr hr'
  -- the operator bounds of `𝖠`
  have hz' : z.im = T * R ^ 8 * β := (div_eq_iff hβ0.ne').1 hηβ
  have hA : MuBounded l z.im 2 2 (2 * T) G := by
    refine hls_muBounded_mono hη.le (ps_ward_op hβ0 (by positivity : (0 : ℝ) < 7 / 8 * m.im) hr
      (fun x => (hIm x).1) hη.le) ?_
    rw [div_le_iff₀ (by positivity), hz', ← hR8]
    have h0 : 0 ≤ T * R ^ 8 * β := by positivity
    have e : 2 * T * (β * (7 / 8 * R ^ 8)) = 7 / 4 * (T * R ^ 8 * β) := by ring
    linarith
  have hG24 := hleg (fun y => ⟨by linarith [(hIm y).1], by linarith [(hIm y).2]⟩)
  have hGT : Gᵀ = G := Matrix.ext fun i j => by rw [Matrix.transpose_apply]; exact hsG i j
  have hB : MuBounded l z.im (4 / 3) 2 (2 * Cℓ * T₀ ^ 2) G := by
    have hG24' : MuBounded l z.im 2 4
        (Cℓ * Real.sqrt (T * (T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ)))) Gᵀ := by
      rw [hGT]
      exact hG24
    refine hls_muBounded_mono hη.le (ps_dual hη.le (by positivity) hG24') ?_
    have i1 : T ^ (1 / 3 : ℝ) ≤ T₀ := (Real.rpow_le_self_of_one_le hT1 (by norm_num)).trans hTT₀
    have i2 : T₁ ^ (2 / 3 : ℝ) ≤ 2 * T₀ :=
      (Real.rpow_le_self_of_one_le hT₁ (by norm_num)).trans hT₁'
    have i3 : T * (T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ)) ≤ (2 * T₀ ^ 2) ^ 2 := by
      have a1 : T * (T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ)) ≤ T₀ * (T₀ * (2 * T₀)) := by
        gcongr
      have a2 : T₀ ^ 3 ≤ T₀ ^ 4 := pow_le_pow_right₀ hT₀1 (by norm_num)
      calc T * (T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ)) ≤ T₀ * (T₀ * (2 * T₀)) := a1
        _ = 2 * T₀ ^ 3 := by ring
        _ ≤ (2 * T₀ ^ 2) ^ 2 := by nlinarith
    calc Cℓ * Real.sqrt (T * (T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ))) ≤
        Cℓ * Real.sqrt ((2 * T₀ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt i3) hCℓ.le
      _ = 2 * Cℓ * T₀ ^ 2 := by rw [Real.sqrt_sq (by positivity)]; ring
  -- the inverse cap at the typical state
  have hsl : s ≤ 1 * Real.log 𝔪 := by
    rw [one_mul]
    calc s ≤ Real.log T₀ := hsT
      _ = δ * Real.log m.im := Real.log_rpow hY0 δ
      _ ≤ 1 * Real.log m.im :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hY1)
      _ ≤ Real.log 𝔪 := by rw [one_mul]; exact Real.log_le_log hY0 hY𝔪
  have hinv := hbr hsl
  have hpos' : ∀ x, 0 < (ν' x).im := fun x => by
    have := (hIm' x).1
    have : 0 < 7 / 8 * m.im := by positivity
    linarith
  have hcap := fun x => ps_invcap (γ := 1 / 𝔪) (by positivity) hY0 hpos' hinv x
  have hqi' : ∀ i, ‖q i‖ ≤ 2 * T⁻¹ * (R ^ 2)⁻¹ := fun i => by
    have := hqi i
    rwa [Real.exp_neg] at this
  obtain ⟨hOp, hq2, hq4⟩ := ps_fd_final (η := z.im) (F := freeKernel l z)
    (h := fun j => (Z j - Z' j) / z.im) hη hβρ hρ hT1 hTT₀ hT03 hR1 hT₁ hT₁' hCa0 hCℓ hCP hKp1
    hCK hR₀ hRb rfl rfl hsG hsG' hWG hWG' hNG' hLG' hw4 hw2r hw2c hw4' hw2r' hw2c' hA hB hqi' hh
    hcolid hdiagid hcap hK0
  rw [hT₀3, hY14, hY12]
  refine ⟨ps_sup_le hqinf, ps_op_mono (by positivity) ?_ hOp, hq2.trans ?_, hq4.trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    rw [hC]
    have : 0 ≤ (4 * LF + 2 * CK) * (Q2 + R₀) := by positivity
    linarith
  · rw [hC]
    have : 0 ≤ (4 * LF + 2 * CK) * (Q2 + R₀) := by positivity
    linarith
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    rw [hC, hK₂, hQ2, hLF]
    have : 0 ≤ 2 * (8 + 2 * Cℓ * R₀ * (2 + CP * Kp)) + 2 * Ca * (9 / 7) * R₀ := by positivity
    linarith

/-! ### (13.30) and (13.31) -/

/-- (13.30): in the window and the low ratio, with `T₀ = Y^δ` for small `δ`,
for an actual state `(Z, s, ν)` and a typical state `(Z', s, ν')`, both admissible at a level
`T₁ ∈ [1, 2T₀]` with `0 ≤ s ≤ log T₀`, and `h = (Z − Z')/η` with `‖h‖_{2,μ} ≤ R₀`, the field
difference `q = β(ν − ν')/η = a_s(ν − ν')/Y` has `‖q‖_∞ ≤ 2a_sY^{−.3}`,
`‖Q^× − Q‖ ≤ C T₀^{C'} Y^{−1/4}` for `Q^×_ij = βG̃_ij G̃'_ij` and `Q = βG̃'∘G̃'`,
`‖q‖_{2,μ} ≤ C` and `‖q‖_{4,μ} ≤ C T₀^{C'} Y^{−1/2}`. -/
theorem cl_fieldDiff (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL : ℝ, 4 ≤ CL → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R₀ : ℝ, 0 < R₀ → ∃ C δ₁ : ℝ, 0 < C ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    let T₀ := m.im ^ δ
    ∀ (Z Z' : Site l → ℝ) (s T₁ : ℝ) (ν ν' : Site l → ℂ),
    0 ≤ s → s ≤ Real.log T₀ → 1 ≤ T₁ → T₁ ≤ 2 * T₀ →
    PairNode E 𝔪 cg m Z s ν T₁ → PairNode E 𝔪 cg m Z' s ν' T₁ →
    muNorm l z.im 2 (fun i => (((Z i - Z' i) / z.im : ℝ) : ℂ)) ≤ R₀ →
    let β := remVar (1 / 𝔪) s
    let G := (fieldPencil (respHam Z) E β ν)⁻¹
    let G' := (fieldPencil (respHam Z') E β ν')⁻¹
    let q : Site l → ℂ := fun i => (β : ℂ) * (ν i - ν' i) / (z.im : ℂ)
    supNorm q ≤ 2 * Real.exp (-s) * m.im ^ (-(0.3 : ℝ)) ∧
      OpNormLe (Matrix.of (fun i j => (β : ℂ) * G i j * G' i j) - analyticQ G' β)
        (C * T₀ ^ C' * m.im ^ (-(1 / 4 : ℝ))) ∧
      muNorm l z.im 2 q ≤ C ∧ muNorm l z.im 4 q ≤ C * T₀ ^ C' * m.im ^ (-(1 / 2 : ℝ)) := by
  intro CL hCL
  refine ⟨3, by norm_num, fun R₀ hR₀ => ?_⟩
  obtain ⟨Cℓ, 𝔪ℓ, hCℓ, hlegs⟩ := cl_legs aE haE
  obtain ⟨rP, CP, hrP, hCP, hP⟩ := colProfile_le
  obtain ⟨rK, CK, hrK, hCK, hK⟩ := freeKernel_map
  obtain ⟨CY, hCY, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪B, -, hB⟩ :=
    comparisonNode_branch aE cg Cg CL 1 19 haE hcg hCL (by norm_num) (by norm_num)
  have hmin : 0 < min 1 cg := lt_min one_pos hcg
  set Ca : ℝ := 4 / min 1 cg with hCa
  have hCa0 : 0 < Ca := div_pos (by norm_num) hmin
  set Kp : ℝ := max 1 (CP * CY) with hKp
  have hKp1 : 1 ≤ Kp := le_max_left _ _
  have hKpC : CP * CY ≤ Kp := le_max_right _ _
  set LF : ℝ := 2 + CP * Kp with hLF
  have hLF0 : 0 < LF := by positivity
  set K₂ : ℝ := 8 + 2 * Cℓ * R₀ * LF with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set Q2 : ℝ := 2 * Ca * (9 / 7) * R₀ with hQ2
  have hQ20 : 0 < Q2 := by positivity
  set C : ℝ := 2 * K₂ + Q2 + (4 * LF + 2 * CK) * (Q2 + R₀) with hC
  refine ⟨C, 1 / 24, by positivity, by norm_num, fun δ hδ hδ₁ => ?_⟩
  set Yb : ℝ := max 1 ((4 * Ca * K₂) ^ 8) with hYb
  obtain ⟨𝔪W, hW'⟩ := hW (min (min rP rK) (Real.exp (-(CY * Yb))))
    (lt_min (lt_min hrP hrK) (Real.exp_pos _))
  refine ⟨max (max (max 𝔪ℓ 𝔪W) 𝔪B) 1, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow T₀ Z Z' s T₁ ν ν' hs hsT hT₁ hT₁' hN hN' hh
    β G G' q
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪3 : max (max 𝔪ℓ 𝔪W) 𝔪B ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪B : 𝔪B ≤ 𝔪 := (le_max_right _ _).trans h𝔪3
  have h𝔪ℓ : 𝔪ℓ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪3)
  have h𝔪W : 𝔪W ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪3)
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hη, hzr, hηL, hΛ⟩ := hW' 𝔪 h𝔪W l hl E hE m hm
  replace hη : 0 < z.im := hη
  have hzrP : |z.re| + z.im ≤ rP := hzr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hzrK : |z.re| + z.im ≤ rK := hzr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηe : z.im ≤ Real.exp (-(CY * Yb)) :=
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hzr.trans (min_le_right _ _))
  have hYb0 : 0 ≤ Yb := le_trans zero_le_one (le_max_left _ _)
  have hYbY : Yb ≤ m.im := ps_Y_ge hCY hYb0 hη hηe hΛ
  have hY1 : 1 ≤ m.im := (le_max_left _ _).trans hYbY
  have hY0 : 0 < m.im := by linarith
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hη1 : z.im ≤ 1 := hηe.trans (Real.exp_le_one_iff.2 (by
    have := mul_nonneg hCY.le hYb0; linarith))
  have hY𝔪 : m.im ≤ 𝔪 := by
    rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0] at hη1
    exact hη1
  have hRb8 : (4 * Ca * K₂) ^ 8 ≤ m.im := (le_max_right _ _).trans hYbY
  exact ps_fd_point rfl rfl rfl rfl rfl rfl rfl hCℓ hCP hCK hCa0 hKp1 hKpC hR₀ hδ hδ₁ h𝔪0 hη
    hY1 hY𝔪 hRb8 hΛ (hP l z hη hzrP hηL) (hK l z hη hzrK hηL).2.2.2.2.1 hs hsT hT₁ hT₁' hN hN'
    hh (fun hIm2 => (hlegs 𝔪 h𝔪ℓ l hl E hE m hm hlow Z s ν T₁ T₁ T₁ hs hN.1.1 hIm2 hT₁ hT₁ hT₁
      hN.2.2).2.1) (fun hsl => by
      obtain ⟨hBS, hνp, -⟩ := hB 𝔪 h𝔪B l hl hlC E hE m hm hgap (Z', s) ν' hs hsl hN'.1
      have h6 := hBS.2.2.2.2.2.1
      unfold branchCl at h6
      rw [hνp] at h6
      exact h6)

/-- (13.31): in the window and the low ratio, with `T₀ = Y^δ`, at a typical state
`(Z', s, ν')` admissible at a level `T₁ ∈ [1, 2T₀]` with `0 ≤ s ≤ log T₀` and
`‖F₁'p_x²‖_{2,μ} ≤ Y^{−1/10}`, for every real `h` with `‖h‖_{2,μ} ≤ R₀` the operator
`E_* diag(h) A_h p_x`, `E_* = 𝖡 − A_*`, `A_h = (A_*⁻¹ + diag(h))⁻¹`, maps `L²(μ)` to
`L⁴(μ)` with norm at most `C T₀^{C'}(Y^{−.02} + Y^{−.01/16})`. -/
theorem cl_local (aE cg : ℝ) (haE : 0 < aE) :
    ∀ CL : ℝ, 4 ≤ CL → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R₀ : ℝ, 0 < R₀ → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    let T₀ := m.im ^ δ
    ∀ (Z' : Site l → ℝ) (s T₁ : ℝ) (ν' : Site l → ℂ) (h : Site l → ℝ) (x : Site l),
    0 ≤ s → s ≤ Real.log T₀ → 1 ≤ T₁ → T₁ ≤ 2 * T₀ → PairNode E 𝔪 cg m Z' s ν' T₁ →
    let G' := (fieldPencil (respHam Z') E (remVar (1 / 𝔪) s) ν')⁻¹
    muNorm l z.im 2 (pairF1 E 𝔪 m G' fun j => colProfile l z x j ^ 2) ≤
      m.im ^ (-(1 / 10 : ℝ)) →
    muNorm l z.im 2 (fun i => (h i : ℂ)) ≤ R₀ →
    MuBounded l z.im 2 4 (C * T₀ ^ C' * (m.im ^ (-(0.02 : ℝ)) + m.im ^ (-(0.01 / 16 : ℝ))))
      (muComp l z.im (G' - freeKernel l z)
        (weightedKernel l h (colProfile l z x) (realKernel l z h))) := by
  intro CL _
  obtain ⟨Cℓ, 𝔪ℓ, hCℓ, hlegs⟩ := cl_legs aE haE
  obtain ⟨rR, hrR, hRb⟩ := realKernel_bound
  obtain ⟨CY, hCY, hW⟩ := freeRoot_window aE haE
  refine ⟨2, by norm_num, fun R₀ hR₀ => ?_⟩
  obtain ⟨CR, hCR, hR⟩ := hRb R₀ hR₀
  refine ⟨R₀ * CR * (4 + 2 * Cℓ + CR), by positivity, fun δ hδ => ?_⟩
  obtain ⟨𝔪W, hW'⟩ := hW (min rR (Real.exp (-(CY * 1)))) (lt_min hrR (Real.exp_pos _))
  refine ⟨max 𝔪ℓ 𝔪W, ?_⟩
  intro 𝔪 h𝔪 l _ hl _ E hE m hm z hlow T₀ Z' s T₁ ν' h x hs hsT hT₁ hT₁' hN G' hF1 hh
  have h𝔪ℓ : 𝔪ℓ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪W : 𝔪W ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  obtain ⟨hη, hzr, hηL, hΛ⟩ := hW' 𝔪 h𝔪W l hl E hE m hm
  have hzr' : |z.re| + z.im ≤ rR := hzr.trans (min_le_left _ _)
  have hY1 : 1 ≤ m.im := by
    have hηe : z.im ≤ Real.exp (-(CY * 1)) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hzr.trans (min_le_right _ _))
    exact ps_Y_ge hCY zero_le_one hη hηe hΛ
  have hY0 : 0 < m.im := by linarith
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hT : Real.exp s ≤ T₀ := by
    have := Real.exp_le_exp.2 hsT
    rwa [Real.exp_log (by linarith)] at this
  have hT1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  obtain ⟨hmarg, -, hCT⟩ := hN
  have hroot := hmarg.1
  have hIm := ps_node_im hY0 hmarg
  obtain ⟨hG43, -⟩ := hlegs 𝔪 h𝔪ℓ l hl E hE m hm hlow Z' s ν' T₁ T₁ T₁ hs hroot
    (fun y => ⟨by linarith [(hIm y).1], by linarith [(hIm y).2]⟩) hT₁ hT₁ hT₁ hCT
  have h0R : muNorm l z.im 2 (fun y => ((0 : Site l → ℝ) y : ℂ)) ≤ R₀ := by
    have e : muNorm l z.im 2 (fun y => ((0 : Site l → ℝ) y : ℂ)) = 0 := by
      simp [muNorm]
    rw [e]; exact hR₀.le
  obtain ⟨hF43, -, -, -⟩ := hR l z hη hzr' hηL 0 h0R x x
  rw [← ps_free_eq z hη] at hF43
  obtain ⟨-, -, h3, h4⟩ := hR l z hη hzr' hηL h hh x x
  set B4 := Cℓ * Real.exp s ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ) + CR with hB4
  have hB40 : 0 ≤ B4 := by positivity
  have hE43 : MuBounded l z.im (4 / 3) 4 B4 (G' - freeKernel l z) := by
    intro f
    calc muNorm l z.im 4 (muApply l z.im (G' - freeKernel l z) f)
        ≤ muNorm l z.im 4 (muApply l z.im G' f) +
          muNorm l z.im 4 (muApply l z.im (freeKernel l z) f) :=
          ps_tri hη.le (by norm_num) fun i => by rw [ps_apply_sub_ker]; exact norm_sub_le _ _
      _ ≤ (Cℓ * Real.exp s ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ)) * muNorm l z.im (4 / 3) f +
          CR * muNorm l z.im (4 / 3) f := add_le_add (hG43 f) (hF43 f)
      _ = B4 * muNorm l z.im (4 / 3) f := by rw [hB4]; ring
  have hcol : ∀ j, muNorm l z.im 4 (fun i => (G' - freeKernel l z) i j) ≤ T₁ := fun j => by
    exact hCT.1 j
  have hF : muNorm l z.im 2 (fun i => ((z.im * ∑ j, ‖(G' - freeKernel l z) i j‖ ^ 2 *
      colProfile l z x j ^ 2 : ℝ) : ℂ)) ≤ m.im ^ (-(1 / 10 : ℝ)) := by
    have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
    convert hF1 using 2
    funext i
    simp only [pairF1, Matrix.sub_apply, hzim]
    rfl
  set Ω := lowSet l z x (m.im ^ (1 / 100 : ℝ)) with hΩ
  set w : Site l → ℝ := fun y => (z.im * crossWeight l y x) ^ (1 / 16 : ℝ) with hw
  have hcw : ∀ y, 0 < z.im * crossWeight l y x := fun y => mul_pos hη (by
    have : 1 ≤ crossWeight l y x :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
    linarith)
  have hpΩ : ∀ j ∈ Ω, m.im ^ (-(1 / 100 : ℝ)) ≤ colProfile l z x j := fun j hj =>
    ps_profile_low hη hY1 x j (Finset.mem_filter.1 hj).2
  have hwΩ : ∀ j ∉ Ω, 1 ≤ m.im ^ (-(0.01 / 16 : ℝ)) * w j := by
    intro j hj
    have hlt : m.im ^ (1 / 100 : ℝ) < z.im * crossWeight l j x := by
      by_contra hc
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hc⟩)
    have h1 : m.im ^ (1 / 1600 : ℝ) ≤ w j := by
      calc m.im ^ (1 / 1600 : ℝ) = (m.im ^ (1 / 100 : ℝ)) ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_mul hY0.le]; norm_num
        _ ≤ w j := Real.rpow_le_rpow (by positivity) hlt.le (by norm_num)
    calc (1 : ℝ) = m.im ^ (-(0.01 / 16 : ℝ)) * m.im ^ (1 / 1600 : ℝ) := by
          rw [← Real.rpow_add hY0]; norm_num
      _ ≤ m.im ^ (-(0.01 / 16 : ℝ)) * w j :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hκc : m.im ^ (-(1 / 10 : ℝ)) ≤
      (m.im ^ (-(1 / 25 : ℝ))) ^ 2 * (m.im ^ (-(1 / 100 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le,
      ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    norm_num
  have hcore := ps_local_core hη.le (by linarith : (0 : ℝ) < T₁)
    (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _) hκc
    (Real.rpow_nonneg hY0.le _) hR₀.le hB40 (G' - freeKernel l z) (realKernel l z h) h
    (colProfile l z x) w (fun j => (ps_profile_pos hη x j).le)
    (fun j => Real.rpow_nonneg (hcw j).le _) Ω hpΩ hwΩ hcol hF hE43 h3 h4 hh
  refine hls_muBounded_mono hη.le hcore ?_
  -- the constant
  have hsq : Real.sqrt (T₁ * m.im ^ (-(1 / 25 : ℝ))) ≤ 2 * T₀ ^ 2 * m.im ^ (-(0.02 : ℝ)) := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_eq_rpow (m.im ^ _), ← Real.rpow_mul hY0.le]
    have h1 : Real.sqrt T₁ ≤ 2 * T₀ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hA : T₁ ≤ 2 * T₀ ^ 2 := by nlinarith
      have hB : 1 ≤ 2 * T₀ ^ 2 := by nlinarith
      nlinarith
    calc Real.sqrt T₁ * m.im ^ (-(1 / 25 : ℝ) * (1 / 2)) ≤
          2 * T₀ ^ 2 * m.im ^ (-(1 / 25 : ℝ) * (1 / 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * T₀ ^ 2 * m.im ^ (-(0.02 : ℝ)) := by norm_num
  have hB4le : B4 ≤ (2 * Cℓ + CR) * T₀ ^ 2 := by
    have h1 : Real.exp s ^ (1 / 3 : ℝ) ≤ T₀ :=
      (Real.rpow_le_self_of_one_le hT1 (by norm_num)).trans hT
    have h2 : T₁ ^ (2 / 3 : ℝ) ≤ 2 * T₀ :=
      (Real.rpow_le_self_of_one_le hT₁ (by norm_num)).trans hT₁'
    have h3 : Cℓ * Real.exp s ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ) ≤ Cℓ * T₀ * (2 * T₀) := by
      gcongr
    have hT02 : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀1
    have := mul_le_mul_of_nonneg_left hT02 hCR.le
    rw [hB4]
    linarith
  have hX := Real.rpow_nonneg hY0.le (-(0.02 : ℝ))
  have hθ := Real.rpow_nonneg hY0.le (-(0.01 / 16 : ℝ))
  have hT2 : T₀ ^ (2 : ℝ) = T₀ ^ 2 := Real.rpow_two T₀
  rw [hT2]
  have hRC : 0 ≤ R₀ * CR := by positivity
  calc (2 * Real.sqrt (T₁ * m.im ^ (-(1 / 25 : ℝ))) + B4 * m.im ^ (-(0.01 / 16 : ℝ))) *
        (R₀ * CR) ≤ (2 * (2 * T₀ ^ 2 * m.im ^ (-(0.02 : ℝ))) +
          (2 * Cℓ + CR) * T₀ ^ 2 * m.im ^ (-(0.01 / 16 : ℝ))) * (R₀ * CR) := by
        gcongr
    _ ≤ R₀ * CR * (4 + 2 * Cℓ + CR) * T₀ ^ 2 *
        (m.im ^ (-(0.02 : ℝ)) + m.im ^ (-(0.01 / 16 : ℝ))) := by
        have hT0 : 0 ≤ T₀ ^ 2 := sq_nonneg _
        have := mul_nonneg (mul_nonneg hRC hT0) hX
        have := mul_nonneg (mul_nonneg hRC hT0) hθ
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hRC hT0) hX) hCℓ.le,
          mul_nonneg (mul_nonneg (mul_nonneg hRC hT0) hX) hCR.le]


end Anderson2D.Evol
