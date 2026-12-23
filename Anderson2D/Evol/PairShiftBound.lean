module

public import Anderson2D.Evol.PairShift

/-!
# Fixed bounds for one pair in §13.7

The column quantities of an actual state bounded through a typical state at bounded potential
displacement, by the deterministic estimates (13.30) and (13.31).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Norms, operators and resolvents in `μ` -/

/-- `η Σ |f|^p ≥ 0` for `η ≥ 0`. -/
private lemma pb_sum_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site l → ℂ) :
    0 ≤ η * ∑ x, ‖f x‖ ^ p :=
  mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- `‖f‖_{p,μ} ≥ 0`. -/
private lemma pb_nonneg {η p : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) : 0 ≤ muNorm l η p f :=
  Real.rpow_nonneg (pb_sum_nonneg hη p f) _

/-- `‖f‖_{p,μ}^p = η Σ |f|^p`. -/
private lemma pb_rpow {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (f : Site l → ℂ) :
    muNorm l η p f ^ p = η * ∑ x, ‖f x‖ ^ p := by
  rw [muNorm, ← Real.rpow_mul (pb_sum_nonneg hη p f), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- `‖f‖_{2,μ} = (η Σ |f|²)^{1/2}`. -/
private lemma pb_two_eq (η : ℝ) (f : Site l → ℂ) :
    muNorm l η 2 f = Real.sqrt (η * ∑ x, ‖f x‖ ^ 2) := by
  simp only [muNorm, Real.rpow_two, Real.sqrt_eq_rpow]

/-- `‖f‖_{4,μ}⁴ = η Σ |f|⁴`. -/
private lemma pb_four_pow {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 4 f ^ 4 = η * ∑ x, ‖f x‖ ^ 4 := by
  have h := pb_rpow (p := 4) hη (by norm_num) f
  have e : ∀ t : ℝ, t ^ (4 : ℝ) = t ^ 4 := fun t => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [e] using h

/-- `η Σ |f|⁴ ≤ c⁴` with `c ≥ 0` gives `‖f‖_{4,μ} ≤ c`. -/
private lemma pb_four_le {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) {f : Site l → ℂ}
    (h : η * ∑ x, ‖f x‖ ^ 4 ≤ c ^ 4) : muNorm l η 4 f ≤ c := by
  rw [← pb_four_pow hη f] at h
  exact (pow_le_pow_iff_left₀ (pb_nonneg hη f) hc (by norm_num)).1 h

/-- `η Σ |f|² ≤ c²` with `c ≥ 0` gives `‖f‖_{2,μ} ≤ c`. -/
private lemma pb_two_le {η c : ℝ} (hc : 0 ≤ c) {f : Site l → ℂ}
    (h : η * ∑ x, ‖f x‖ ^ 2 ≤ c ^ 2) : muNorm l η 2 f ≤ c := by
  rw [pb_two_eq]
  exact (Real.sqrt_le_left hc).2 h

/-- `‖f‖_{2,μ}² = η Σ |f|²` for `η ≥ 0`. -/
private lemma pb_two_sq {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 2 f ^ 2 = η * ∑ x, ‖f x‖ ^ 2 := by
  rw [pb_two_eq, Real.sq_sqrt (mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity))]

/-- Pointwise domination `|a| ≤ c|b|` gives `‖a‖_{p,μ} ≤ c‖b‖_{p,μ}`. -/
private lemma pb_le {η p c : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hc : 0 ≤ c)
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
        Real.rpow_le_rpow (pb_sum_nonneg hη p a) h1 (by positivity)
    _ = c * muNorm l η p b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) (pb_sum_nonneg hη p b),
          ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one, muNorm]

/-- Minkowski's inequality in `μ`: `|c| ≤ |a| + |b|` gives `‖c‖_{p,μ} ≤ ‖a‖_{p,μ} + ‖b‖_{p,μ}`
for `p ≥ 1`. -/
private lemma pb_tri {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p) {a b c : Site l → ℂ}
    (habc : ∀ x, ‖c x‖ ≤ ‖a x‖ + ‖b x‖) :
    muNorm l η p c ≤ muNorm l η p a + muNorm l η p b := by
  have hp0 : 0 < p := by linarith
  have hS : ∀ g : Site l → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∑ x, g x ^ p := fun g hg =>
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hg x) _
  have hmono : muNorm l η p c ≤ (η * ∑ x, (‖a x‖ + ‖b x‖) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (pb_sum_nonneg hη p c)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
        Real.rpow_le_rpow (norm_nonneg _) (habc x) hp0.le) hη) (by positivity)
  have hmk := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun x => ‖a x‖)
    (g := fun x => ‖b x‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  refine hmono.trans ?_
  rw [Real.mul_rpow hη (hS _ fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)), muNorm,
    muNorm, Real.mul_rpow hη (hS _ fun x => norm_nonneg _),
    Real.mul_rpow hη (hS _ fun x => norm_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left hmk (Real.rpow_nonneg hη _)

/-- `‖ |a|^s ‖_{q,μ} = ‖a‖_{p,μ}^s` for `q s = p`. -/
private lemma pb_pow_norm {η p s q : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hq : 0 < q)
    (hqs : q * s = p) (a : Site l → ℂ) :
    muNorm l η q (fun x => ((‖a x‖ ^ s : ℝ) : ℂ)) = muNorm l η p a ^ s := by
  have hp : 0 < p := hqs ▸ mul_pos hq hs
  have e : ∀ x, ‖(((‖a x‖ ^ s : ℝ)) : ℂ)‖ ^ q = ‖a x‖ ^ p := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_comm, hqs]
  simp only [muNorm, e]
  rw [← Real.rpow_mul (pb_sum_nonneg hη p a)]
  congr 1
  rw [← hqs]
  field_simp

/-- Hölder's inequality for products in `μ`: `‖ab‖_{r,μ} ≤ ‖a‖_{p,μ}‖b‖_{q,μ}` for
`1/r = 1/p + 1/q`. -/
private lemma pb_holder {η r p q : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hrpq : 1 / r = 1 / p + 1 / q) (a b : Site l → ℂ) :
    muNorm l η r (fun x => a x * b x) ≤ muNorm l η p a * muNorm l η q b := by
  have hc : (p / r).HolderConjugate (q / r) := by
    refine ⟨?_, div_pos hp hr, div_pos hq hr⟩
    rw [inv_div, inv_div, inv_one]
    have : r / p + r / q = r * (1 / p + 1 / q) := by ring
    rw [this, ← hrpq, mul_one_div_cancel hr.ne']
  have h := hls_mu_holder hη hc (fun x => ((‖a x‖ ^ r : ℝ) : ℂ))
    (fun x => ((‖b x‖ ^ r : ℝ) : ℂ))
  rw [pb_pow_norm hη hr (div_pos hp hr) (div_mul_cancel₀ p hr.ne') a,
    pb_pow_norm hη hr (div_pos hq hr) (div_mul_cancel₀ q hr.ne') b,
    ← Real.mul_rpow (pb_nonneg hη a) (pb_nonneg hη b)] at h
  have hl : η * ∑ x, ‖(((‖a x‖ ^ r : ℝ)) : ℂ)‖ * ‖(((‖b x‖ ^ r : ℝ)) : ℂ)‖ =
      muNorm l η r (fun x => a x * b x) ^ r := by
    rw [pb_rpow hη hr]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hl] at h
  exact (Real.rpow_le_rpow_iff (pb_nonneg hη _)
    (mul_nonneg (pb_nonneg hη a) (pb_nonneg hη b)) hr).1 h

/-- `‖f‖_{4/3,μ}`-Hölder: `‖ab‖_{4/3,μ} ≤ ‖a‖_{2,μ}‖b‖_{4,μ}`. -/
private lemma pb_holder43 {η : ℝ} (hη : 0 ≤ η) (a b : Site l → ℂ) :
    muNorm l η (4 / 3) (fun x => a x * b x) ≤ muNorm l η 2 a * muNorm l η 4 b :=
  pb_holder hη (by norm_num) (by norm_num) (by norm_num) (by norm_num) a b

/-- `‖f̄‖_{p,μ} = ‖f‖_{p,μ}`. -/
private lemma pb_star {η p : ℝ} (g : Site l → ℂ) :
    muNorm l η p (fun x => star (g x)) = muNorm l η p g := by
  unfold muNorm
  simp_rw [norm_star]

/-- The operator of a weighted kernel: `(w K v) f = w · K(v f)`. -/
private lemma pb_weighted (η : ℝ) (w v : Site l → ℝ) (K : Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℂ) (x : Site l) :
    muApply l η (weightedKernel l w v K) f x =
      (w x : ℂ) * muApply l η K (fun y => (v y : ℂ) * f y) x := by
  simp only [muApply, weightedKernel, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The integral operator in `μ` is additive in the function. -/
private lemma pb_apply_add (η : ℝ) (K : Matrix (Site l) (Site l) ℂ) (a b : Site l → ℂ)
    (x : Site l) :
    muApply l η K (fun w => a w + b w) x = muApply l η K a x + muApply l η K b x := by
  simp only [muApply, mul_add, Finset.sum_add_distrib]

/-- The integral operator in `μ` is additive in the kernel. -/
private lemma pb_apply_sub_ker (η : ℝ) (K K' : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ)
    (x : Site l) : muApply l η (K - K') f x = muApply l η K f x - muApply l η K' f x := by
  simp only [muApply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- A bound for the transpose gives the same bound for the adjoint. -/
private lemma pb_conjTranspose {η p q C : ℝ} {K : Matrix (Site l) (Site l) ℂ}
    (h : MuBounded l η p q C Kᵀ) : MuBounded l η p q C Kᴴ := by
  intro g
  have e : muApply l η Kᴴ g =
      fun x => star (muApply l η Kᵀ (fun y => star (g y)) x) := by
    funext x
    simp only [muApply, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_mul',
      star_sum, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  rw [e, pb_star]
  simpa only [pb_star] using h (fun y => star (g y))

/-- Duality in `μ`: if `Kᵀ` maps `L²(μ) → L⁴(μ)` with constant `C`, then `K` maps
`L^{4/3}(μ) → L²(μ)` with constant `C`. -/
private lemma pb_dual {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) {K : Matrix (Site l) (Site l) ℂ}
    (h : MuBounded l η 2 4 C Kᵀ) : MuBounded l η (4 / 3) 2 C K := by
  intro f
  have hH := pb_conjTranspose h
  set g := muApply l η K f with hg
  have hadj := hls_mu_adjoint η K f g
  rw [← hg] at hadj
  have hsq : muNorm l η 2 g ^ 2 = ‖(η : ℂ) * ∑ x, star (g x) * g x‖ := by
    rw [pb_two_sq hη]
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
  have hN2 := pb_nonneg (p := 2) hη g
  have hN43 := pb_nonneg (p := 4 / 3) hη f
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

/-- `‖v_x‖ ≤ ‖v‖_∞`. -/
private lemma pb_le_sup (v : Site l → ℂ) (x : Site l) : ‖v x‖ ≤ supNorm v :=
  le_ciSup (f := fun y => ‖v y‖) (Finite.bddAbove_range _) x

/-- `A + diag Z` is Hermitian. -/
private lemma pb_resp_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  hopping_isHermitian.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- The hopping matrix has real entries. -/
private lemma pb_hop_real : ∀ x y, (hopping l x y).im = 0 := by
  intro x y
  simp only [hopping, Matrix.of_apply]
  split_ifs <;> simp

/-- `A + diag Z` has real entries. -/
private lemma pb_resp_real (Z : Site l → ℝ) : ∀ x y, (respHam Z x y).im = 0 := by
  intro x y
  rw [respHam, Matrix.add_apply, Complex.add_im, pb_hop_real, zero_add]
  by_cases h : x = y
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- At a positive root the resolvent `G̃` is symmetric. -/
private lemma pb_symm {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ}
    (hdet : IsUnit (fieldPencil (respHam Z) E β ν).det) (x y : Site l) :
    (fieldPencil (respHam Z) E β ν)⁻¹ y x = (fieldPencil (respHam Z) E β ν)⁻¹ x y :=
  root_resolvent_symm (pb_resp_herm Z) (pb_resp_real Z) hdet x y

/-- The free kernel `F = (A − z)⁻¹` is symmetric off the real axis. -/
private lemma pb_free_symm (z : ℂ) (hz : z.im ≠ 0) (x y : Site l) :
    freeKernel l z y x = freeKernel l z x y := by
  have hA := hopping_sub_smul_mul_freeKernel (L := l) z hz
  have hT : (hopping l)ᵀ = hopping l := root_transpose_eq hopping_isHermitian pb_hop_real
  have hAt : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ))ᵀ =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [transpose_sub, transpose_smul, transpose_one, hT]
  have h1 : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ)) * (freeKernel l z)ᵀ = 1 := by
    have h := congrArg transpose (mul_eq_one_comm.mp hA)
    rwa [transpose_mul, transpose_one, hAt] at h
  have h2 : (freeKernel l z)ᵀ = freeKernel l z := by
    rw [← inv_eq_right_inv h1, inv_eq_right_inv hA]
  exact congrFun (congrFun h2 x) y

/-- `(η Σ a b)² ≤ (η Σ a²)(η Σ b²)`. -/
private lemma pb_cs (η : ℝ) (a b : Site l → ℝ) :
    (η * ∑ j, a j * b j) ^ 2 ≤ (η * ∑ j, a j ^ 2) * (η * ∑ j, b j ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  calc (η * ∑ j, a j * b j) ^ 2 = η ^ 2 * (∑ j, a j * b j) ^ 2 := by ring
    _ ≤ η ^ 2 * ((∑ j, a j ^ 2) * ∑ j, b j ^ 2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- At an admissible state `7Y/8 ≤ Im ν ≤ 9Y/8`, from the margin `‖ν/Y − m/Y‖_∞ ≤ 1/8`. -/
private lemma pb_node_im {E 𝔪 cg : ℝ} {m : ℂ} {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hY : 0 < m.im) (h : comparisonNode_margin E 𝔪 cg m p ν) (x : Site l) :
    7 / 8 * m.im ≤ (ν x).im ∧ (ν x).im ≤ 9 / 8 * m.im := by
  obtain ⟨-, hsup, -⟩ := h
  have h1 := (pb_le_sup _ x).trans hsup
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
private lemma pb_Y_ge {Y CY K η : ℝ} (hCY : 0 < CY) (hK : 0 ≤ K) (hη : 0 < η)
    (hηr : η ≤ Real.exp (-(CY * K))) (hΛ : 1 + |Real.log η| ≤ CY * Y) : K ≤ Y := by
  have hlog : Real.log η ≤ -(CY * K) := by
    rw [← Real.log_exp (-(CY * K))]
    exact Real.log_le_log hη hηr
  have habs : CY * K ≤ |Real.log η| := by
    rw [abs_of_nonpos (hlog.trans (by nlinarith))]
    linarith
  nlinarith

/-- The column profile is positive. -/
private lemma pb_profile_pos {z : ℂ} (hz : 0 < z.im) (x j : Site l) :
    0 < colProfile l z x j := by
  have hR : 0 < kernelRatio z := div_pos (by positivity) hz
  have hcw : 1 ≤ crossWeight l j x :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ht : 0 < z.im * crossWeight l j x := mul_pos hz (by linarith)
  obtain ⟨hlo, -⟩ := convProfile_bounds (kernelRatio z) hR _ ht (1 / 32) (by norm_num)
  exact lt_of_lt_of_le (lt_min (Real.rpow_pos_of_pos ht _) (inv_pos.2 ht)) hlo

/-- `‖r‖ = r` for a real `r ≥ 0` viewed in `ℂ`. -/
private lemma pb_nr {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-! ### The fixed bounds from the shift identity -/

/-- The integral operator at the `μ`-delta `η⁻¹e_x` is the column `K e_x`. -/
private lemma pb_delta {η : ℝ} (hη : η ≠ 0) (K : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    muApply l η K (fun j => if j = x then ((η⁻¹ : ℝ) : ℂ) else 0) = fun j => K j x := by
  funext j
  have hc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη
  simp only [muApply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  field_simp

/-- The integral operator in `μ` is subtractive in the function. -/
private lemma pb_apply_sub (η : ℝ) (K : Matrix (Site l) (Site l) ℂ) (a b : Site l → ℂ)
    (x : Site l) :
    muApply l η K (fun w => a w - b w) x = muApply l η K a x - muApply l η K b x := by
  simp only [muApply, mul_sub, Finset.sum_sub_distrib]

/-- Minkowski's inequality in `μ` for three functions, `p ≥ 1`. -/
private lemma pb_tri3 {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p) {a b c f : Site l → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ ‖a x‖ + ‖b x‖ + ‖c x‖) :
    muNorm l η p f ≤ muNorm l η p a + muNorm l η p b + muNorm l η p c := by
  have h1 := pb_tri (η := η) (p := p) hη hp (a := a)
    (b := fun x => ((‖b x‖ + ‖c x‖ : ℝ) : ℂ)) (c := f)
    (fun x => by rw [pb_nr (by positivity)]; linarith [hf x])
  have h2 := pb_tri (η := η) (p := p) hη hp (a := b) (b := c)
    (c := fun x => ((‖b x‖ + ‖c x‖ : ℝ) : ℂ)) (fun x => by rw [pb_nr (by positivity)])
  linarith

/-- Minkowski's inequality in `μ` for four functions, `p ≥ 1`. -/
private lemma pb_tri4 {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p) {a b c d f : Site l → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ ‖a x‖ + ‖b x‖ + ‖c x‖ + ‖d x‖) :
    muNorm l η p f ≤ muNorm l η p a + muNorm l η p b + muNorm l η p c + muNorm l η p d := by
  have h1 := pb_tri (η := η) (p := p) hη hp (a := a)
    (b := fun x => ((‖b x‖ + ‖c x‖ + ‖d x‖ : ℝ) : ℂ)) (c := f)
    (fun x => by rw [pb_nr (by positivity)]; linarith [hf x])
  have h2 := pb_tri3 (η := η) (p := p) hη hp (a := b) (b := c) (c := d)
    (f := fun x => ((‖b x‖ + ‖c x‖ + ‖d x‖ : ℝ) : ℂ)) (fun x => by rw [pb_nr (by positivity)])
  linarith

/-- Hölder's inequality `‖ab‖_{2,μ} ≤ ‖a‖_{4,μ}‖b‖_{4,μ}`. -/
private lemma pb_holder44 {η : ℝ} (hη : 0 ≤ η) (a b : Site l → ℂ) :
    muNorm l η 2 (fun x => a x * b x) ≤ muNorm l η 4 a * muNorm l η 4 b :=
  pb_holder hη (by norm_num) (by norm_num) (by norm_num) (by norm_num) a b

/-- The fixed bounds for one pair from the shift identity (13.32), in `μ`-operator form.
`𝖠, 𝖡, A_*, A_h` have kernels `G, G', F, R`, `E_* = 𝖡 − A_*`, and `B(v) = (I − diag(h)A_h)v`.
From the identity `𝖠v = A_hv + (I − 𝖠[h])E_*B(v) + 𝖠[q]𝖡B(v)`, the resolvent identity
`A_h = A_* − A_h[h]A_*`, the leg bounds `Λ`, the bounds `C_R` of `A_h`, the bounds `ε, C₀` of
`E_*` and `L` of `E_*[h]A_hp_x`, `‖q‖_{4,μ} ≤ Q`, `‖h‖_{2,μ} ≤ R₀`, `|F_{·x}| ≤ C_P p_x`,
`‖Fe_x‖_{4,μ} ≤ P₄` and the column bounds of `G' − F` at `x`, the three column quantities of
(13.18) at `G` are at most their main terms plus explicit errors. -/
private lemma pb_core {η Λ CR CP C₀ ε L Q P4 R₀ : ℝ} (hη : 0 < η) (hΛ : 0 ≤ Λ) (hCR : 0 ≤ CR)
    (hCP : 0 ≤ CP) (hC₀ : 0 ≤ C₀) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hR₀ : 0 ≤ R₀)
    {G G' F R : Matrix (Site l) (Site l) ℂ} {po px h : Site l → ℝ} {q : Site l → ℂ}
    (B : (Site l → ℂ) → Site l → ℂ) (x : Site l)
    (hBv : ∀ v k, B v k = v k - (h k : ℂ) * muApply l η R v k)
    (hid : ∀ (v : Site l → ℂ) (j : Site l), muApply l η G v j = muApply l η R v j +
      muApply l η (G' - F) (B v) j -
      muApply l η G (fun k => (h k : ℂ) * muApply l η (G' - F) (B v) k) j +
      muApply l η G (fun k => q k * muApply l η G' (B v) k) j)
    (hres : ∀ (v : Site l → ℂ) (j : Site l), muApply l η R v j =
      muApply l η F v j - muApply l η R (fun k => (h k : ℂ) * muApply l η F v k) j)
    (hG43 : MuBounded l η (4 / 3) 4 Λ G) (hG24 : MuBounded l η 2 4 Λ G)
    (hoG22 : MuBounded l η 2 2 Λ (weightedKernel l po 1 G))
    (hoG43 : MuBounded l η (4 / 3) 2 Λ (weightedKernel l po 1 G))
    (hB43 : MuBounded l η (4 / 3) 4 Λ G') (hBx : MuBounded l η 2 4 Λ (weightedKernel l 1 px G'))
    (hRox : MuBounded l η 2 2 CR (weightedKernel l po px R))
    (hRx : MuBounded l η 2 4 CR (weightedKernel l 1 px R))
    (hEx : MuBounded l η 2 4 ε (weightedKernel l 1 px (G' - F)))
    (hEo : MuBounded l η (4 / 3) 2 ε (weightedKernel l po 1 (G' - F)))
    (hEox : MuBounded l η 2 2 C₀ (weightedKernel l po px (G' - F)))
    (hloc : MuBounded l η 2 4 L (muComp l η (G' - F) (weightedKernel l h px R)))
    (hq : muNorm l η 4 q ≤ Q) (hh : muNorm l η 2 (fun i => (h i : ℂ)) ≤ R₀)
    (hpx : ∀ j, 0 < px j) (hFx : ∀ j, ‖F j x‖ ≤ CP * px j)
    (hF4 : muNorm l η 4 (fun j => F j x) ≤ P4)
    (hw4 : muNorm l η 4 (fun j => G' j x - F j x) ≤ ε ^ 2)
    (hw2 : muNorm l η 2 (fun j => (po j : ℂ) * (G' j x - F j x)) ≤ C₀) :
    muNorm l η 4 (fun j => G j x - F j x) ≤ CR * CP * R₀ +
        ((ε ^ 2 + ε * CP * R₀ + L * CP * R₀) * (1 + Λ * R₀) +
          Λ * Q * (P4 + ε ^ 2 + Λ * CP * R₀ + Λ * R₀ * CR * CP * R₀)) ∧
      muNorm l η 2 (fun j => (po j : ℂ) * (G j x - F j x)) ≤ CR * CP * R₀ + C₀ + C₀ * CP * R₀ +
        (ε * R₀ * CR * CP * R₀ + Λ * R₀ * (ε ^ 2 + ε * CP * R₀ + L * CP * R₀) +
          Λ * Q * (P4 + ε ^ 2 + Λ * CP * R₀ + Λ * R₀ * CR * CP * R₀)) ∧
      MuBounded l η 2 2 (CR + C₀ + (ε * R₀ * CR + Λ * R₀ * (ε + L) + Λ * Q * (Λ + Λ * R₀ * CR)))
        (weightedKernel l po px G) := by
  have hη0 : η ≠ 0 := hη.ne'
  have hηl : 0 ≤ η := hη.le
  have hone : ∀ (K : Matrix (Site l) (Site l) ℂ) (g : Site l → ℂ),
      muApply l η K (fun y => (((1 : Site l → ℝ) y : ℝ) : ℂ) * g y) = muApply l η K g := by
    intro K g
    congr 1
    funext y
    simp
  -- the `L^{4/3}` and `L²` products with `h` and `q`
  have hhg : ∀ g : Site l → ℂ, muNorm l η (4 / 3) (fun k => (h k : ℂ) * g k) ≤
      R₀ * muNorm l η 4 g := fun g =>
    (pb_holder43 hηl _ _).trans (mul_le_mul_of_nonneg_right hh (pb_nonneg hηl _))
  have hqg : ∀ g : Site l → ℂ, muNorm l η 2 (fun k => q k * g k) ≤ Q * muNorm l η 4 g := fun g =>
    (pb_holder44 hηl _ _).trans (mul_le_mul_of_nonneg_right hq (pb_nonneg hηl _))
  -- the column at `x`: `v = δ_x^μ`
  set δx : Site l → ℂ := fun j => if j = x then ((η⁻¹ : ℝ) : ℂ) else 0 with hδx
  have hδ : ∀ K : Matrix (Site l) (Site l) ℂ, muApply l η K δx = fun j => K j x :=
    fun K => pb_delta hη0 K x
  set bx : Site l → ℂ := fun j => (h j : ℂ) * F j x / (px j : ℂ) with hbx
  have hpbx : ∀ j, (px j : ℂ) * bx j = (h j : ℂ) * F j x := fun j => by
    have : (px j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpx j).ne'
    simp only [hbx]
    field_simp
  have hbx2 : muNorm l η 2 bx ≤ CP * R₀ := by
    refine (pb_le hηl (by norm_num) hCP fun j => ?_).trans (mul_le_mul_of_nonneg_left hh hCP)
    simp only [hbx, norm_div, norm_mul, pb_nr (hpx j).le]
    rw [div_le_iff₀ (hpx j)]
    calc ‖(h j : ℂ)‖ * ‖F j x‖ ≤ ‖(h j : ℂ)‖ * (CP * px j) :=
          mul_le_mul_of_nonneg_left (hFx j) (norm_nonneg _)
      _ = CP * ‖(h j : ℂ)‖ * px j := by ring
  set u : Site l → ℂ := muApply l η (weightedKernel l 1 px R) bx with hu
  have hu_eq : ∀ j, u j = muApply l η R (fun k => (h k : ℂ) * F k x) j := fun j => by
    rw [hu, pb_weighted]
    simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
    congr 1
    funext k
    exact hpbx k
  have hu4 : muNorm l η 4 u ≤ CR * (CP * R₀) :=
    (hRx bx).trans (mul_le_mul_of_nonneg_left hbx2 hCR)
  have hhu : ∀ k, (h k : ℂ) * u k = muApply l η (weightedKernel l h px R) bx k := fun k => by
    rw [hu, pb_weighted, pb_weighted]
    simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
  have hRδ : ∀ j, muApply l η R δx j = F j x - u j := fun j => by
    rw [hres δx j, hu_eq j]
    simp only [hδ F]
  have hb : ∀ k, B δx k = δx k - (px k : ℂ) * bx k + (h k : ℂ) * u k := fun k => by
    rw [hBv, hRδ, hpbx]
    ring
  set e : Site l → ℂ := muApply l η (G' - F) (B δx) with he
  have he_eq : ∀ j, e j = (G' j x - F j x) -
      muApply l η (weightedKernel l 1 px (G' - F)) bx j +
      muApply l η (muComp l η (G' - F) (weightedKernel l h px R)) bx j := fun j => by
    have e1 : B δx = fun k => (δx k - (px k : ℂ) * bx k) + (h k : ℂ) * u k := funext hb
    rw [he, e1, pb_apply_add, pb_apply_sub, pb_weighted, ← hls_muApply_comp]
    simp only [hδ, Matrix.sub_apply, Pi.one_apply, Complex.ofReal_one, one_mul]
    congr 2
    funext k
    exact hhu k
  have he4 : muNorm l η 4 e ≤ ε ^ 2 + ε * (CP * R₀) + L * (CP * R₀) := by
    refine (pb_tri3 hηl (by norm_num) (a := fun j => G' j x - F j x)
      (b := muApply l η (weightedKernel l 1 px (G' - F)) bx)
      (c := muApply l η (muComp l η (G' - F) (weightedKernel l h px R)) bx) fun j => ?_).trans ?_
    · rw [he_eq j]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    · exact add_le_add (add_le_add hw4 ((hEx bx).trans (mul_le_mul_of_nonneg_left hbx2 hε)))
        ((hloc bx).trans (mul_le_mul_of_nonneg_left hbx2 hL))
  set Bb : Site l → ℂ := muApply l η G' (B δx) with hBb
  have hBb_eq : ∀ j, Bb j = G' j x - muApply l η (weightedKernel l 1 px G') bx j +
      muApply l η G' (fun k => (h k : ℂ) * u k) j := fun j => by
    have e1 : B δx = fun k => (δx k - (px k : ℂ) * bx k) + (h k : ℂ) * u k := funext hb
    rw [hBb, e1, pb_apply_add, pb_apply_sub, pb_weighted]
    simp only [hδ, Pi.one_apply, Complex.ofReal_one, one_mul]
  have hG'x : muNorm l η 4 (fun j => G' j x) ≤ P4 + ε ^ 2 :=
    (pb_tri hηl (by norm_num) (a := fun j => F j x) (b := fun j => G' j x - F j x)
      fun j => by simpa using norm_add_le (F j x) (G' j x - F j x)).trans (add_le_add hF4 hw4)
  have hhu43 : muNorm l η (4 / 3) (fun k => (h k : ℂ) * u k) ≤ R₀ * (CR * (CP * R₀)) :=
    (hhg u).trans (mul_le_mul_of_nonneg_left hu4 hR₀)
  have hBb4 : muNorm l η 4 Bb ≤ P4 + ε ^ 2 + Λ * (CP * R₀) + Λ * (R₀ * (CR * (CP * R₀))) := by
    refine (pb_tri3 hηl (by norm_num) (a := fun j => G' j x)
      (b := muApply l η (weightedKernel l 1 px G') bx)
      (c := muApply l η G' (fun k => (h k : ℂ) * u k)) fun j => ?_).trans ?_
    · rw [hBb_eq j]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    · exact add_le_add (add_le_add hG'x ((hBx bx).trans (mul_le_mul_of_nonneg_left hbx2 hΛ)))
        ((hB43 _).trans (mul_le_mul_of_nonneg_left hhu43 hΛ))
  have hGhe : muNorm l η 4 (muApply l η G (fun k => (h k : ℂ) * e k)) ≤
      Λ * (R₀ * (ε ^ 2 + ε * (CP * R₀) + L * (CP * R₀))) :=
    (hG43 _).trans (mul_le_mul_of_nonneg_left ((hhg e).trans
      (mul_le_mul_of_nonneg_left he4 hR₀)) hΛ)
  have hqBb : muNorm l η 2 (fun k => q k * Bb k) ≤
      Q * (P4 + ε ^ 2 + Λ * (CP * R₀) + Λ * (R₀ * (CR * (CP * R₀)))) :=
    (hqg Bb).trans (mul_le_mul_of_nonneg_left hBb4 hQ)
  have hGqB : muNorm l η 4 (muApply l η G (fun k => q k * Bb k)) ≤
      Λ * (Q * (P4 + ε ^ 2 + Λ * (CP * R₀) + Λ * (R₀ * (CR * (CP * R₀))))) :=
    (hG24 _).trans (mul_le_mul_of_nonneg_left hqBb hΛ)
  have hw : ∀ j, G j x - F j x = -u j + e j - muApply l η G (fun k => (h k : ℂ) * e k) j +
      muApply l η G (fun k => q k * Bb k) j := fun j => by
    have := hid δx j
    rw [hδ G, hRδ j] at this
    simp only at this
    rw [this]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- `‖w_x‖_{4,μ}`
    refine (pb_tri4 hηl (by norm_num) (a := u) (b := e)
      (c := muApply l η G (fun k => (h k : ℂ) * e k))
      (d := muApply l η G (fun k => q k * Bb k)) fun j => ?_).trans ?_
    · rw [hw j]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) le_rfl)) le_rfl)
    · nlinarith [hu4, he4, hGhe, hGqB]
  · -- `‖p_o w_x‖_{2,μ}`
    have hpu : ∀ j, (po j : ℂ) * u j = muApply l η (weightedKernel l po px R) bx j := fun j => by
      rw [hu, pb_weighted, pb_weighted]
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
    have hpe : ∀ j, (po j : ℂ) * e j = (po j : ℂ) * (G' j x - F j x) -
        muApply l η (weightedKernel l po px (G' - F)) bx j +
        muApply l η (weightedKernel l po 1 (G' - F)) (fun k => (h k : ℂ) * u k) j := fun j => by
      have e1 : B δx = fun k => (δx k - (px k : ℂ) * bx k) + (h k : ℂ) * u k := funext hb
      rw [he, e1, pb_apply_add, pb_apply_sub, pb_weighted, pb_weighted]
      simp only [hδ, Matrix.sub_apply, Pi.one_apply, Complex.ofReal_one, one_mul]
      ring
    have hpG : ∀ (g : Site l → ℂ) (j : Site l),
        (po j : ℂ) * muApply l η G g j = muApply l η (weightedKernel l po 1 G) g j := fun g j => by
      rw [pb_weighted]
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
    have hpe2 : muNorm l η 2 (fun j => (po j : ℂ) * e j) ≤
        C₀ + C₀ * (CP * R₀) + ε * (R₀ * (CR * (CP * R₀))) := by
      refine (pb_tri3 hηl (by norm_num) (a := fun j => (po j : ℂ) * (G' j x - F j x))
        (b := muApply l η (weightedKernel l po px (G' - F)) bx)
        (c := muApply l η (weightedKernel l po 1 (G' - F)) (fun k => (h k : ℂ) * u k))
        fun j => ?_).trans ?_
      · rw [hpe j]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      · exact add_le_add (add_le_add hw2 ((hEox bx).trans (mul_le_mul_of_nonneg_left hbx2 hC₀)))
          ((hEo _).trans (mul_le_mul_of_nonneg_left hhu43 hε))
    refine (pb_tri4 hηl (by norm_num) (a := muApply l η (weightedKernel l po px R) bx)
      (b := fun j => (po j : ℂ) * e j)
      (c := muApply l η (weightedKernel l po 1 G) (fun k => (h k : ℂ) * e k))
      (d := muApply l η (weightedKernel l po 1 G) (fun k => q k * Bb k)) fun j => ?_).trans ?_
    · rw [hw j, ← hpu j, ← hpG, ← hpG]
      have e2 : (po j : ℂ) * (-u j + e j - muApply l η G (fun k => (h k : ℂ) * e k) j +
          muApply l η G (fun k => q k * Bb k) j) = -((po j : ℂ) * u j) + (po j : ℂ) * e j -
          (po j : ℂ) * muApply l η G (fun k => (h k : ℂ) * e k) j +
          (po j : ℂ) * muApply l η G (fun k => q k * Bb k) j := by ring
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) le_rfl)) le_rfl)
    · have h1 := (hRox bx).trans (mul_le_mul_of_nonneg_left hbx2 hCR)
      have h3 := (hoG43 (fun k => (h k : ℂ) * e k)).trans (mul_le_mul_of_nonneg_left
        ((hhg e).trans (mul_le_mul_of_nonneg_left he4 hR₀)) hΛ)
      have h4 := (hoG22 (fun k => q k * Bb k)).trans (mul_le_mul_of_nonneg_left hqBb hΛ)
      nlinarith [h1, hpe2, h3, h4]
  · -- `‖p_o 𝖠 p_x‖_{2→2,μ}`
    intro f
    have hf0 := pb_nonneg (p := 2) hηl f
    set v : Site l → ℂ := fun k => (px k : ℂ) * f k with hv
    set uf : Site l → ℂ := muApply l η (weightedKernel l 1 px R) f with huf
    have hRv : ∀ j, muApply l η R v j = uf j := fun j => by
      rw [huf, pb_weighted]
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul, hv]
    have huf4 : muNorm l η 4 uf ≤ CR * muNorm l η 2 f := hRx f
    have hhuf : ∀ k, (h k : ℂ) * uf k = muApply l η (weightedKernel l h px R) f k := fun k => by
      rw [huf, pb_weighted, pb_weighted]
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
    have hhuf43 : muNorm l η (4 / 3) (fun k => (h k : ℂ) * uf k) ≤
        R₀ * (CR * muNorm l η 2 f) := (hhg uf).trans (mul_le_mul_of_nonneg_left huf4 hR₀)
    have hBv' : B v = fun k => v k - (h k : ℂ) * uf k := funext fun k => by rw [hBv, hRv]
    set e' : Site l → ℂ := muApply l η (G' - F) (B v) with he'
    have he'4 : muNorm l η 4 e' ≤ ε * muNorm l η 2 f + L * muNorm l η 2 f := by
      refine (pb_tri hηl (by norm_num) (a := muApply l η (weightedKernel l 1 px (G' - F)) f)
        (b := muApply l η (muComp l η (G' - F) (weightedKernel l h px R)) f) fun j => ?_).trans
        (add_le_add (hEx f) (hloc f))
      have e1 : e' j = muApply l η (weightedKernel l 1 px (G' - F)) f j -
          muApply l η (muComp l η (G' - F) (weightedKernel l h px R)) f j := by
        rw [he', hBv', pb_apply_sub, pb_weighted, ← hls_muApply_comp]
        simp only [Pi.one_apply, Complex.ofReal_one, one_mul, hv]
        congr 2
        funext k
        exact hhuf k
      rw [e1]
      exact norm_sub_le _ _
    have hpe'2 : muNorm l η 2 (fun j => (po j : ℂ) * e' j) ≤
        C₀ * muNorm l η 2 f + ε * (R₀ * (CR * muNorm l η 2 f)) := by
      refine (pb_tri hηl (by norm_num) (a := muApply l η (weightedKernel l po px (G' - F)) f)
        (b := muApply l η (weightedKernel l po 1 (G' - F)) (fun k => (h k : ℂ) * uf k))
        fun j => ?_).trans (add_le_add (hEox f) ((hEo _).trans
          (mul_le_mul_of_nonneg_left hhuf43 hε)))
      have e1 : (po j : ℂ) * e' j = muApply l η (weightedKernel l po px (G' - F)) f j -
          muApply l η (weightedKernel l po 1 (G' - F)) (fun k => (h k : ℂ) * uf k) j := by
        rw [he', hBv', pb_apply_sub, pb_weighted, pb_weighted]
        simp only [Pi.one_apply, Complex.ofReal_one, one_mul, hv]
        ring
      rw [e1]
      exact norm_sub_le _ _
    set Bv : Site l → ℂ := muApply l η G' (B v) with hBvdef
    have hBv4 : muNorm l η 4 Bv ≤ Λ * muNorm l η 2 f + Λ * (R₀ * (CR * muNorm l η 2 f)) := by
      refine (pb_tri hηl (by norm_num) (a := muApply l η (weightedKernel l 1 px G') f)
        (b := muApply l η G' (fun k => (h k : ℂ) * uf k)) fun j => ?_).trans
        (add_le_add (hBx f) ((hB43 _).trans (mul_le_mul_of_nonneg_left hhuf43 hΛ)))
      have e1 : Bv j = muApply l η (weightedKernel l 1 px G') f j -
          muApply l η G' (fun k => (h k : ℂ) * uf k) j := by
        rw [hBvdef, hBv', pb_apply_sub, pb_weighted]
        simp only [Pi.one_apply, Complex.ofReal_one, one_mul, hv]
      rw [e1]
      exact norm_sub_le _ _
    have hpG : ∀ (g : Site l → ℂ) (j : Site l),
        (po j : ℂ) * muApply l η G g j = muApply l η (weightedKernel l po 1 G) g j := fun g j => by
      rw [pb_weighted]
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
    have hpRv : ∀ j, (po j : ℂ) * muApply l η R v j =
        muApply l η (weightedKernel l po px R) f j := fun j => by
      rw [pb_weighted]
    refine (pb_tri4 hηl (by norm_num) (a := muApply l η (weightedKernel l po px R) f)
      (b := fun j => (po j : ℂ) * e' j)
      (c := muApply l η (weightedKernel l po 1 G) (fun k => (h k : ℂ) * e' k))
      (d := muApply l η (weightedKernel l po 1 G) (fun k => q k * Bv k)) fun j => ?_).trans ?_
    · rw [pb_weighted, hid v j, ← hpRv j, ← hpG, ← hpG]
      have e2 : (po j : ℂ) * (muApply l η R v j + e' j -
          muApply l η G (fun k => (h k : ℂ) * e' k) j +
          muApply l η G (fun k => q k * Bv k) j) = (po j : ℂ) * muApply l η R v j +
          (po j : ℂ) * e' j - (po j : ℂ) * muApply l η G (fun k => (h k : ℂ) * e' k) j +
          (po j : ℂ) * muApply l η G (fun k => q k * Bv k) j := by ring
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    · have h1 := hRox f
      have h3 := (hoG43 (fun k => (h k : ℂ) * e' k)).trans (mul_le_mul_of_nonneg_left
        ((hhg e').trans (mul_le_mul_of_nonneg_left he'4 hR₀)) hΛ)
      have h4 := (hoG22 (fun k => q k * Bv k)).trans (mul_le_mul_of_nonneg_left
        ((hqg Bv).trans (mul_le_mul_of_nonneg_left hBv4 hQ)) hΛ)
      nlinarith [h1, hpe'2, h3, h4]

/-- `(η • K) *ᵥ v` is the integral operator of `K` in `μ`. -/
private lemma pb_smul_mulVec (η : ℝ) (K : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ((η : ℂ) • K) *ᵥ v = muApply l η K v := by
  funext x
  simp [muApply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- `diag(d) w` is the pointwise product. -/
private lemma pb_diag_mulVec (d w : Site l → ℂ) :
    diagonal d *ᵥ w = fun k => d k * w k :=
  funext fun _ => Matrix.mulVec_diagonal _ _ _

/-- The integral operator in `μ` is additive in the kernel, as functions. -/
private lemma pb_apply_sub_ker' (η : ℝ) (K K' : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ) :
    muApply l η (K - K') f = fun x => muApply l η K f x - muApply l η K' f x :=
  funext fun x => pb_apply_sub_ker η K K' f x

/-- The shift identity (13.32) in `μ`-operator form, at two states with pencils `P, P'` and
`P = P' + η diag(h − q)`: with `A_h = (A_*⁻¹ + diag h)⁻¹ = ηR` and `B(v) = v − hA_hv`,
`𝖠v = A_hv + E_*B(v) − 𝖠[h]E_*B(v) + 𝖠[q]𝖡B(v)`, and `A_h = A_* − A_h[h]A_*`. -/
private lemma pb_shift_vec {η : ℝ} (hη : 0 < η) {P P' F R : Matrix (Site l) (Site l) ℂ}
    (hP : IsUnit P.det) (hP' : IsUnit P'.det) (h : Site l → ℝ) (q : Site l → ℂ)
    (hAs : IsUnit ((η : ℂ) • F).det)
    (hAh : IsUnit (((η : ℂ) • F)⁻¹ + diagonal (fun y => (h y : ℂ))).det)
    (hR : (((η : ℂ) • F)⁻¹ + diagonal (fun y => (h y : ℂ)))⁻¹ = (η : ℂ) • R)
    (hPP : P = P' + (η : ℂ) • diagonal (fun y => (h y : ℂ) - q y)) :
    (∀ (v : Site l → ℂ) (j : Site l), muApply l η P⁻¹ v j = muApply l η R v j +
      muApply l η (P'⁻¹ - F) (fun k => v k - (h k : ℂ) * muApply l η R v k) j -
      muApply l η P⁻¹ (fun k => (h k : ℂ) * muApply l η (P'⁻¹ - F)
        (fun k' => v k' - (h k' : ℂ) * muApply l η R v k') k) j +
      muApply l η P⁻¹ (fun k => q k * muApply l η P'⁻¹
        (fun k' => v k' - (h k' : ℂ) * muApply l η R v k') k) j) ∧
    (∀ (v : Site l → ℂ) (j : Site l), muApply l η R v j =
      muApply l η F v j - muApply l η R (fun k => (h k : ℂ) * muApply l η F v k) j) := by
  have hc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have hinvA : ∀ {M : Matrix (Site l) (Site l) ℂ}, IsUnit M.det →
      IsUnit ((η : ℂ) • M⁻¹).det ∧ ((η : ℂ) • M⁻¹)⁻¹ = (η : ℂ)⁻¹ • M := by
    intro M hM
    have h1 : ((η : ℂ) • M⁻¹) * ((η : ℂ)⁻¹ • M) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.nonsing_inv_mul _ hM]
    exact ⟨Matrix.isUnit_det_of_right_inverse h1, Matrix.inv_eq_right_inv h1⟩
  obtain ⟨hA, hAi⟩ := hinvA hP
  obtain ⟨hB, hBi⟩ := hinvA hP'
  set hc' : Site l → ℂ := fun y => (h y : ℂ) with hhc
  have hAB : ((η : ℂ) • P⁻¹)⁻¹ = ((η : ℂ) • P'⁻¹)⁻¹ + diagonal (hc' - q) := by
    rw [hAi, hBi, hPP, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl
  have key := cl_shift ((η : ℂ) • P⁻¹) ((η : ℂ) • P'⁻¹) ((η : ℂ) • F) hc' q hA hB hAs hAB hAh
  rw [hR, ← smul_sub] at key
  have hAhinv : ((η : ℂ) • R) * (((η : ℂ) • F)⁻¹ + diagonal hc') = 1 := by
    rw [← hR]; exact Matrix.nonsing_inv_mul _ hAh
  have hAsinv : ((η : ℂ) • F)⁻¹ * ((η : ℂ) • F) = 1 := Matrix.nonsing_inv_mul _ hAs
  have hres_mat : (η : ℂ) • R = (η : ℂ) • F - ((η : ℂ) • R) * diagonal hc' * ((η : ℂ) • F) := by
    calc (η : ℂ) • R = ((η : ℂ) • R) * (((η : ℂ) • F)⁻¹ * ((η : ℂ) • F)) := by
          rw [hAsinv, Matrix.mul_one]
      _ = ((η : ℂ) • R) * ((((η : ℂ) • F)⁻¹ + diagonal hc') - diagonal hc') *
          ((η : ℂ) • F) := by rw [add_sub_cancel_right, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_sub, hAhinv, Matrix.sub_mul, Matrix.one_mul]
  refine ⟨fun v j => ?_, fun v j => ?_⟩
  · have := congrFun (congrArg (· *ᵥ v) key) j
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
      pb_smul_mulVec, Pi.add_apply, Pi.sub_apply, pb_diag_mulVec, pb_apply_sub_ker'] at this
    simp only [pb_apply_sub_ker'] at this ⊢
    linear_combination this
  · have := congrFun (congrArg (· *ᵥ v) hres_mat) j
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, pb_smul_mulVec, Pi.sub_apply,
      pb_diag_mulVec] at this
    exact this

/-! ### Bounds for the deviation kernel and the legs -/

/-- Pointwise Cauchy–Schwarz: if `F₁p²` of `μ`-kernel `|E_ij|²` has `‖F₁p²‖_{2,μ} ≤ κ`, then
`E p : L²(μ) → L⁴(μ)` has norm at most `κ^{1/2}`. -/
private lemma pb_Ep {η κ : ℝ} (hη : 0 ≤ η) (E : Matrix (Site l) (Site l) ℂ) (p : Site l → ℝ)
    (hF : muNorm l η 2 (fun i => ((η * ∑ j, ‖E i j‖ ^ 2 * p j ^ 2 : ℝ) : ℂ)) ≤ κ) :
    MuBounded l η 2 4 (Real.sqrt κ) (weightedKernel l 1 p E) := by
  intro ψ
  set F : Site l → ℝ := fun i => η * ∑ j, ‖E i j‖ ^ 2 * p j ^ 2 with hFdef
  set P := η * ∑ j, ‖ψ j‖ ^ 2 with hP
  have hP0 : 0 ≤ P := mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)
  have hκ0 : 0 ≤ κ := (pb_nonneg hη _).trans hF
  have hpt : ∀ i, ‖muApply l η (weightedKernel l 1 p E) ψ i‖ ^ 2 ≤ F i * P := by
    intro i
    have h1 : ‖muApply l η (weightedKernel l 1 p E) ψ i‖ ≤
        η * ∑ j, (‖E i j‖ * |p j|) * ‖ψ j‖ := by
      simp only [muApply, weightedKernel, Matrix.of_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hη
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have h2 := pb_cs η (fun j => ‖E i j‖ * |p j|) (fun j => ‖ψ j‖)
    have e1 : η * ∑ j, (‖E i j‖ * |p j|) ^ 2 = F i := by
      simp only [hFdef]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, sq_abs]
    rw [e1] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hFs : η * ∑ i, F i ^ 2 ≤ κ ^ 2 := by
    have := pow_le_pow_left₀ (pb_nonneg hη _) hF 2
    rw [pb_two_sq hη] at this
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using this
  have hN2 : muNorm l η 2 ψ ^ 2 = P := pb_two_sq hη ψ
  refine pb_four_le hη (mul_nonneg (Real.sqrt_nonneg _) (pb_nonneg hη _)) ?_
  calc η * ∑ i, ‖muApply l η (weightedKernel l 1 p E) ψ i‖ ^ 4
      ≤ η * ∑ i, (F i * P) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hη
        have := pow_le_pow_left₀ (by positivity) (hpt i) 2
        calc ‖muApply l η (weightedKernel l 1 p E) ψ i‖ ^ 4 =
            (‖muApply l η (weightedKernel l 1 p E) ψ i‖ ^ 2) ^ 2 := by ring
          _ ≤ _ := this
    _ = (η * ∑ i, F i ^ 2) * P ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ κ ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right hFs (sq_nonneg _)
    _ = (Real.sqrt κ * muNorm l η 2 ψ) ^ 4 := by
        rw [show (Real.sqrt κ * muNorm l η 2 ψ) ^ 4 =
          (Real.sqrt κ ^ 2) ^ 2 * (muNorm l η 2 ψ ^ 2) ^ 2 by ring, hN2, Real.sq_sqrt hκ0]

/-- The Hilbert–Schmidt bound in `μ`: `‖K‖_{2→2,μ} ≤ (η² Σ |K_ij|²)^{1/2}`. -/
private lemma pb_hs {η : ℝ} (hη : 0 ≤ η) (K : Matrix (Site l) (Site l) ℂ) :
    MuBounded l η 2 2 (Real.sqrt (η ^ 2 * ∑ i, ∑ j, ‖K i j‖ ^ 2)) K := by
  intro f
  have hS : 0 ≤ ∑ i, ∑ j, ‖K i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine pb_two_le (mul_nonneg (Real.sqrt_nonneg _) (pb_nonneg hη _)) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), pb_two_sq hη]
  have hpt : ∀ i, ‖muApply l η K f i‖ ^ 2 ≤
      η ^ 2 * ((∑ j, ‖K i j‖ ^ 2) * ∑ j, ‖f j‖ ^ 2) := by
    intro i
    have h1 : ‖muApply l η K f i‖ ≤ η * ∑ j, ‖K i j‖ * ‖f j‖ := by
      simp only [muApply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hη
      exact Finset.sum_congr rfl fun j _ => norm_mul _ _
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖K i j‖) (fun j => ‖f j‖)
    calc ‖muApply l η K f i‖ ^ 2 ≤ (η * ∑ j, ‖K i j‖ * ‖f j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = η ^ 2 * (∑ j, ‖K i j‖ * ‖f j‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  calc η * ∑ i, ‖muApply l η K f i‖ ^ 2 ≤
      η * ∑ i, η ^ 2 * ((∑ j, ‖K i j‖ ^ 2) * ∑ j, ‖f j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) hη
    _ = η ^ 2 * (∑ i, ∑ j, ‖K i j‖ ^ 2) * (η * ∑ j, ‖f j‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- The exponents of (13.19) at `1 ≤ T ≤ T₀`, `1 ≤ T₁ ≤ 2T₀` are at most `4T₀³`. -/
private lemma pb_legs {T T₀ T₁ : ℝ} (hT : 1 ≤ T) (hTT₀ : T ≤ T₀) (hT₁ : 1 ≤ T₁)
    (hT₁' : T₁ ≤ 2 * T₀) :
    T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ) ≤ 4 * T₀ ^ 3 ∧
      Real.sqrt (T * (T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ))) ≤ 4 * T₀ ^ 3 ∧
      Real.sqrt (T * T₁) ≤ 4 * T₀ ^ 3 ∧
      T₁ ^ (1 / 2 : ℝ) * (T * T₁) ^ (1 / 4 : ℝ) ≤ 4 * T₀ ^ 3 := by
  have hT₀ : 1 ≤ T₀ := hT.trans hTT₀
  have h1 : T ^ (1 / 3 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT (by norm_num)
  have h2 : T₁ ^ (2 / 3 : ℝ) ≤ T₁ := Real.rpow_le_self_of_one_le hT₁ (by norm_num)
  have h3 : T₁ ^ (1 / 2 : ℝ) ≤ T₁ := Real.rpow_le_self_of_one_le hT₁ (by norm_num)
  have hTT1 : 1 ≤ T * T₁ := one_le_mul_of_one_le_of_one_le hT hT₁
  have h4 : (T * T₁) ^ (1 / 4 : ℝ) ≤ T * T₁ := Real.rpow_le_self_of_one_le hTT1 (by norm_num)
  have hT03 : T₀ ^ 2 ≤ T₀ ^ 3 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hTT₁ : T * T₁ ≤ 2 * T₀ ^ 2 := by nlinarith
  have hsq : ∀ a : ℝ, 1 ≤ a → Real.sqrt a ≤ a := fun a ha =>
    (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have ha0 : 0 ≤ T ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hb0 : 0 ≤ T₁ ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hab : T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ) ≤ T * T₁ := mul_le_mul h1 h2 hb0 (by linarith)
  have hab1 : 1 ≤ T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT (by norm_num))
      (Real.one_le_rpow hT₁ (by norm_num))
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · refine (hsq _ (one_le_mul_of_one_le_of_one_le hT hab1)).trans ?_
    have : T * (T ^ (1 / 3 : ℝ) * T₁ ^ (2 / 3 : ℝ)) ≤ T₀ * (2 * T₀ ^ 2) :=
      mul_le_mul hTT₀ (hab.trans hTT₁) (by positivity) (by linarith)
    nlinarith
  · exact (hsq _ hTT1).trans (by nlinarith)
  · have := mul_le_mul h3 h4 (Real.rpow_nonneg (by linarith) _) (by linarith)
    have : T₁ * (T * T₁) ≤ 2 * T₀ * (2 * T₀ ^ 2) := mul_le_mul hT₁' hTT₁ (by linarith) (by linarith)
    nlinarith

/-- `n ≥ 0` and `n⁴ ≤ a` give `n ≤ a^{1/4}`. -/
private lemma pb_root4 {n a : ℝ} (hn : 0 ≤ n) (h : n ^ 4 ≤ a) : n ≤ a ^ (1 / 4 : ℝ) := by
  have e : n = (n ^ 4) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  rw [e]
  exact Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- Two pencils at the same `(E, β)`: `P = P' + η diag(h − q)` with `h = (Z − Z')/η` and
`q = β(ν − ν')/η`. -/
private lemma pb_pencil_diff {η : ℝ} (hη : η ≠ 0) (Z Z' : Site l → ℝ) (E β : ℝ)
    (ν ν' : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = fieldPencil (respHam Z') E β ν' +
      (η : ℂ) • diagonal (fun y => (((Z y - Z' y) / η : ℝ) : ℂ) -
        (β : ℂ) * (ν y - ν' y) / (η : ℂ)) := by
  have hc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
    push_cast
    field_simp
    ring
  · simp [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hab]

/-- The normalization of the fixed bounds: with `T₀ = Y^δ`, `δ(6 + C'_f + C'_l) ≤ 1/3200`,
`ε = Y^{−1/20}`, `L ≤ C_l T₀^{C'_l}(Y^{−.02} + Y^{−.01/16})`, `Λ = 4C_ℓT₀³`,
`Q ≤ C_f T₀^{C'_f}Y^{−1/2}`, `P₄ ≤ K_P Y^{1/4}` and `Y^{1/3200} ≥ K + 1` for the constant `K` of
the error terms, each of the three error terms of the fixed bounds is at most `1`. -/
private lemma pb_arith {Y δ Cf Cf' Cl Cl' Cℓ KP CP CR R₀ ε L Λ Q P4 K : ℝ} (hY : 1 ≤ Y)
    (hδ : 0 < δ) (hδA : δ * (6 + Cf' + Cl') ≤ 1 / 3200) (hCf' : 0 ≤ Cf') (hCl' : 0 ≤ Cl')
    (hCf : 0 ≤ Cf) (hCl : 0 ≤ Cl) (hCℓ : 0 ≤ Cℓ) (hKP : 0 ≤ KP) (hCP : 0 ≤ CP) (hCR : 0 ≤ CR)
    (hR₀ : 0 ≤ R₀) (hε : ε = Real.sqrt (Y ^ (-(1 / 10 : ℝ))))
    (hL : L ≤ Cl * (Y ^ δ) ^ Cl' * (Y ^ (-(0.02 : ℝ)) + Y ^ (-(0.01 / 16 : ℝ))))
    (hΛ : Λ = Cℓ * (4 * (Y ^ δ) ^ 3))
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Cf * (Y ^ δ) ^ Cf' * Y ^ (-(1 / 2 : ℝ)))
    (hP40 : 0 ≤ P4) (hP4 : P4 ≤ KP * Y ^ (1 / 4 : ℝ))
    (hK : K = 1 + CP * R₀ + 2 * Cl * CP * R₀ + 4 * Cℓ * R₀ + 4 * Cℓ * CP * R₀ ^ 2 +
      8 * Cℓ * Cl * CP * R₀ ^ 2 + 4 * Cℓ * Cf * KP + 4 * Cℓ * Cf + 16 * Cℓ ^ 2 * Cf * CP * R₀ +
      16 * Cℓ ^ 2 * Cf * R₀ ^ 2 * CR * CP + R₀ ^ 2 * CR * CP + R₀ * CR + 8 * Cℓ * Cl * R₀ +
      16 * Cℓ ^ 2 * Cf + 16 * Cℓ ^ 2 * Cf * R₀ * CR)
    (hYK : K + 1 ≤ Y ^ (1 / 3200 : ℝ)) :
    (ε ^ 2 + ε * CP * R₀ + L * CP * R₀) * (1 + Λ * R₀) +
        Λ * Q * (P4 + ε ^ 2 + Λ * CP * R₀ + Λ * R₀ * CR * CP * R₀) ≤ 1 ∧
      ε * R₀ * CR * CP * R₀ + Λ * R₀ * (ε ^ 2 + ε * CP * R₀ + L * CP * R₀) +
        Λ * Q * (P4 + ε ^ 2 + Λ * CP * R₀ + Λ * R₀ * CR * CP * R₀) ≤ 1 ∧
      ε * R₀ * CR + Λ * R₀ * (ε + L) + Λ * Q * (Λ + Λ * R₀ * CR) ≤ 1 := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY
  set A : ℝ := 6 + Cf' + Cl' with hA
  set τ : ℝ := Y ^ δ with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hY hδ.le
  have hτ0 : 0 < τ := by linarith
  set ω : ℝ := Y ^ (-(1 / 1600 : ℝ)) with hω
  have hω0 : 0 < ω := Real.rpow_pos_of_pos hY0 _
  have hω1 : ω ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have hτadd : ∀ a b : ℝ, τ ^ a * τ ^ b = τ ^ (a + b) := fun a b => (Real.rpow_add hτ0 a b).symm
  have hτnat : ∀ n : ℕ, τ ^ n = τ ^ (n : ℝ) := fun n => (Real.rpow_natCast τ n).symm
  have hτmono : ∀ a : ℝ, a ≤ A → τ ^ a ≤ τ ^ A := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hτ1 ha
  have hτA0 : 0 ≤ τ ^ A := Real.rpow_nonneg hτ0.le _
  have hτA1 : 1 ≤ τ ^ A := Real.one_le_rpow hτ1 (by positivity)
  set X : ℝ := τ ^ A * ω with hX
  have hX0 : 0 ≤ X := by positivity
  have hωX : ω ≤ X := le_mul_of_one_le_left hω0.le hτA1
  have hYle : ∀ a b : ℝ, a ≤ b → Y ^ a ≤ Y ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hY hab
  -- the atoms
  have hε0 : 0 ≤ ε := by rw [hε]; exact Real.sqrt_nonneg _
  have hεω : ε ≤ ω := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]
    exact hYle _ _ (by norm_num)
  have hε1 : ε ≤ 1 := hεω.trans hω1
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hLω : L ≤ 2 * Cl * τ ^ Cl' * ω := by
    refine hL.trans ?_
    have h1 : Y ^ (-(0.02 : ℝ)) ≤ ω := hYle _ _ (by norm_num)
    have h2 : Y ^ (-(0.01 / 16 : ℝ)) = ω := by rw [hω]; norm_num
    have hc : 0 ≤ Cl * τ ^ Cl' := mul_nonneg hCl (Real.rpow_nonneg hτ0.le _)
    nlinarith
  have hQω : Q ≤ Cf * τ ^ Cf' * ω := by
    refine hQ.trans (mul_le_mul_of_nonneg_left (hYle _ _ (by norm_num))
      (mul_nonneg hCf (Real.rpow_nonneg hτ0.le _)))
  have hQP : Q * P4 ≤ Cf * KP * τ ^ Cf' * ω := by
    have h1 : Q * P4 ≤ (Cf * τ ^ Cf' * Y ^ (-(1 / 2 : ℝ))) * (KP * Y ^ (1 / 4 : ℝ)) :=
      mul_le_mul hQ hP4 hP40 (by positivity)
    have h2 : Y ^ (-(1 / 2 : ℝ)) * Y ^ (1 / 4 : ℝ) ≤ ω := by
      rw [← Real.rpow_add hY0]; exact hYle _ _ (by norm_num)
    calc Q * P4 ≤ (Cf * τ ^ Cf' * Y ^ (-(1 / 2 : ℝ))) * (KP * Y ^ (1 / 4 : ℝ)) := h1
      _ = Cf * KP * τ ^ Cf' * (Y ^ (-(1 / 2 : ℝ)) * Y ^ (1 / 4 : ℝ)) := by ring
      _ ≤ Cf * KP * τ ^ Cf' * ω :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hΛe : Λ = 4 * Cℓ * τ ^ (3 : ℝ) := by rw [hΛ, hτnat 3]; push_cast; ring
  -- the monomials
  have m1 : ε ≤ X := hεω.trans hωX
  have m2 : ε ^ 2 ≤ X := hε2.trans m1
  have m3 : L ≤ 2 * Cl * X := by
    refine hLω.trans ?_
    calc 2 * Cl * τ ^ Cl' * ω = 2 * Cl * (τ ^ Cl' * ω) := by ring
      _ ≤ 2 * Cl * (τ ^ A * ω) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hτmono _ (by linarith)) hω0.le) (by positivity)
  have m4 : Λ * ε ≤ 4 * Cℓ * X := by
    rw [hΛe, hX]
    calc 4 * Cℓ * τ ^ (3 : ℝ) * ε ≤ 4 * Cℓ * τ ^ (3 : ℝ) * ω :=
          mul_le_mul_of_nonneg_left hεω (by positivity)
      _ ≤ 4 * Cℓ * τ ^ A * ω := by
          gcongr; linarith
      _ = 4 * Cℓ * (τ ^ A * ω) := by ring
  have m5 : Λ * ε ^ 2 ≤ 4 * Cℓ * X :=
    (mul_le_mul_of_nonneg_left hε2 hΛ0).trans m4
  have m6 : Λ * L ≤ 8 * Cℓ * Cl * X := by
    rw [hΛe, hX]
    calc 4 * Cℓ * τ ^ (3 : ℝ) * L ≤ 4 * Cℓ * τ ^ (3 : ℝ) * (2 * Cl * τ ^ Cl' * ω) :=
          mul_le_mul_of_nonneg_left hLω (by positivity)
      _ = 8 * Cℓ * Cl * (τ ^ (3 : ℝ) * τ ^ Cl') * ω := by ring
      _ ≤ 8 * Cℓ * Cl * τ ^ A * ω := by
          rw [hτadd]
          gcongr; linarith
      _ = 8 * Cℓ * Cl * (τ ^ A * ω) := by ring
  have m7 : Λ * Q * P4 ≤ 4 * Cℓ * Cf * KP * X := by
    rw [hΛe, hX, mul_assoc]
    calc 4 * Cℓ * τ ^ (3 : ℝ) * (Q * P4) ≤ 4 * Cℓ * τ ^ (3 : ℝ) * (Cf * KP * τ ^ Cf' * ω) :=
          mul_le_mul_of_nonneg_left hQP (by positivity)
      _ = 4 * Cℓ * Cf * KP * (τ ^ (3 : ℝ) * τ ^ Cf') * ω := by ring
      _ ≤ 4 * Cℓ * Cf * KP * τ ^ A * ω := by
          rw [hτadd]
          gcongr; linarith
      _ = 4 * Cℓ * Cf * KP * (τ ^ A * ω) := by ring
  have m8 : Λ * Q ≤ 4 * Cℓ * Cf * X := by
    rw [hΛe, hX]
    calc 4 * Cℓ * τ ^ (3 : ℝ) * Q ≤ 4 * Cℓ * τ ^ (3 : ℝ) * (Cf * τ ^ Cf' * ω) :=
          mul_le_mul_of_nonneg_left hQω (by positivity)
      _ = 4 * Cℓ * Cf * (τ ^ (3 : ℝ) * τ ^ Cf') * ω := by ring
      _ ≤ 4 * Cℓ * Cf * τ ^ A * ω := by
          rw [hτadd]
          gcongr; linarith
      _ = 4 * Cℓ * Cf * (τ ^ A * ω) := by ring
  have m9 : Λ * Λ * Q ≤ 16 * Cℓ ^ 2 * Cf * X := by
    rw [hΛe, hX]
    calc 4 * Cℓ * τ ^ (3 : ℝ) * (4 * Cℓ * τ ^ (3 : ℝ)) * Q ≤
          4 * Cℓ * τ ^ (3 : ℝ) * (4 * Cℓ * τ ^ (3 : ℝ)) * (Cf * τ ^ Cf' * ω) :=
          mul_le_mul_of_nonneg_left hQω (by positivity)
      _ = 16 * Cℓ ^ 2 * Cf * (τ ^ (3 : ℝ) * τ ^ (3 : ℝ) * τ ^ Cf') * ω := by ring
      _ ≤ 16 * Cℓ ^ 2 * Cf * τ ^ A * ω := by
          rw [hτadd, hτadd]
          gcongr; linarith
      _ = 16 * Cℓ ^ 2 * Cf * (τ ^ A * ω) := by ring
  have m10 : Λ * Q * ε ^ 2 ≤ 4 * Cℓ * Cf * X := by
    have : Λ * Q * ε ^ 2 ≤ Λ * Q := by
      have := mul_nonneg hΛ0 hQ0
      nlinarith
    exact this.trans m8
  -- `X ≤ Y^{−1/3200} ≤ 1/(K + 1)`
  have hXY : X ≤ Y ^ (-(1 / 3200 : ℝ)) := by
    have h1 : τ ^ A ≤ Y ^ (1 / 3200 : ℝ) := by
      rw [hτ, ← Real.rpow_mul hY0.le]
      exact hYle _ _ (by linarith)
    calc X ≤ Y ^ (1 / 3200 : ℝ) * ω := mul_le_mul_of_nonneg_right h1 hω0.le
      _ = Y ^ (-(1 / 3200 : ℝ)) := by rw [hω, ← Real.rpow_add hY0]; norm_num
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKX : K * X ≤ 1 := by
    have hK1 : 0 < K + 1 := by linarith
    have h1 : K + 1 ≤ Y ^ (1 / 3200 : ℝ) := hYK
    have h2 : Y ^ (-(1 / 3200 : ℝ)) * Y ^ (1 / 3200 : ℝ) = 1 := by
      rw [← Real.rpow_add hY0]; norm_num
    have h3 : (K + 1) * X ≤ 1 := by
      calc (K + 1) * X ≤ Y ^ (1 / 3200 : ℝ) * Y ^ (-(1 / 3200 : ℝ)) :=
            mul_le_mul h1 hXY hX0 (Real.rpow_nonneg hY0.le _)
        _ = 1 := by rw [mul_comm, h2]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hX0).trans h3
  -- the three errors
  have p1 := mul_le_mul_of_nonneg_right m1 (mul_nonneg hCP hR₀)
  have p3 := mul_le_mul_of_nonneg_right m3 (mul_nonneg hCP hR₀)
  have p5 := mul_le_mul_of_nonneg_right m5 hR₀
  have p4 := mul_le_mul_of_nonneg_right m4 (mul_nonneg hCP (mul_nonneg hR₀ hR₀))
  have p6 := mul_le_mul_of_nonneg_right m6 (mul_nonneg hCP (mul_nonneg hR₀ hR₀))
  have p9 := mul_le_mul_of_nonneg_right m9 (mul_nonneg hCP hR₀)
  have p9' := mul_le_mul_of_nonneg_right m9 (mul_nonneg (mul_nonneg hR₀ hR₀) (mul_nonneg hCR hCP))
  have p1' := mul_le_mul_of_nonneg_right m1 (mul_nonneg (mul_nonneg hR₀ hR₀) (mul_nonneg hCR hCP))
  have p1'' := mul_le_mul_of_nonneg_right m1 (mul_nonneg hR₀ hCR)
  have p4' := mul_le_mul_of_nonneg_right m4 hR₀
  have p6' := mul_le_mul_of_nonneg_right m6 hR₀
  have p9'' := mul_le_mul_of_nonneg_right m9 (mul_nonneg hR₀ hCR)
  have q1 : 0 ≤ X * 1 := by positivity
  have q2 : 0 ≤ X * (CP * R₀) := by positivity
  have q3 : 0 ≤ X * (2 * Cl * CP * R₀) := by positivity
  have q4 : 0 ≤ X * (4 * Cℓ * R₀) := by positivity
  have q5 : 0 ≤ X * (4 * Cℓ * CP * R₀ ^ 2) := by positivity
  have q6 : 0 ≤ X * (8 * Cℓ * Cl * CP * R₀ ^ 2) := by positivity
  have q7 : 0 ≤ X * (4 * Cℓ * Cf * KP) := by positivity
  have q8 : 0 ≤ X * (4 * Cℓ * Cf) := by positivity
  have q9 : 0 ≤ X * (16 * Cℓ ^ 2 * Cf * CP * R₀) := by positivity
  have q10 : 0 ≤ X * (16 * Cℓ ^ 2 * Cf * R₀ ^ 2 * CR * CP) := by positivity
  have q11 : 0 ≤ X * (R₀ ^ 2 * CR * CP) := by positivity
  have q12 : 0 ≤ X * (R₀ * CR) := by positivity
  have q13 : 0 ≤ X * (8 * Cℓ * Cl * R₀) := by positivity
  have q14 : 0 ≤ X * (16 * Cℓ ^ 2 * Cf) := by positivity
  have q15 : 0 ≤ X * (16 * Cℓ ^ 2 * Cf * R₀ * CR) := by positivity
  have e1 : (ε ^ 2 + ε * CP * R₀ + L * CP * R₀) * (1 + Λ * R₀) +
      Λ * Q * (P4 + ε ^ 2 + Λ * CP * R₀ + Λ * R₀ * CR * CP * R₀) ≤ K * X := by
    rw [hK]
    linarith only [m2, p1, p3, p5, p4, p6, m7, m10, p9, p9', q1, q2, q3, q4, q5, q6, q7, q8, q9,
      q10, q11, q12, q13, q14, q15]
  have e2 : ε * R₀ * CR * CP * R₀ + Λ * R₀ * (ε ^ 2 + ε * CP * R₀ + L * CP * R₀) +
      Λ * Q * (P4 + ε ^ 2 + Λ * CP * R₀ + Λ * R₀ * CR * CP * R₀) ≤ K * X := by
    rw [hK]
    linarith only [p1', p5, p4, p6, m7, m10, p9, p9', q1, q2, q3, q4, q5, q6, q7, q8, q9,
      q10, q11, q12, q13, q14, q15]
  have e3 : ε * R₀ * CR + Λ * R₀ * (ε + L) + Λ * Q * (Λ + Λ * R₀ * CR) ≤ K * X := by
    rw [hK]
    linarith only [p1'', p4', p6', m9, p9'', q1, q2, q3, q4, q5, q6, q7, q8, q9,
      q10, q11, q12, q13, q14, q15]
  exact ⟨e1.trans hKX, e2.trans hKX, e3.trans hKX⟩

/-! ### The free root under a shift of the energy -/

/-- Fixed bounds for one pair (§13.7, after (13.32)): in the window and the low
ratio, for `R₀, C₀ > 0` there are `C₁` and `δ₁` such that for `T₀ = Y^δ`, `δ ≤ δ₁`, an actual
state and a typical state admissible at a level `T₁ ∈ [1, 2T₀]` with `0 ≤ s ≤ log T₀`,
`‖(Z − Z')/η‖_{2,μ} ≤ R₀` and (13.29) at the typical state for `(o, x)`, the actual
state has `‖w_x‖_{4,μ}`, `‖p_o w_x‖_{2,μ}` and `‖p_o𝖠p_x‖_{2→2,μ}` at most `C₁`. -/
theorem cl_pairShift (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL : ℝ, 4 ≤ CL → ∀ R₀ C₀ : ℝ, 0 < R₀ → 0 < C₀ → ∃ C₁ δ₁ : ℝ, 0 < C₁ ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    let T₀ := m.im ^ δ
    ∀ (Z Z' : Site l → ℝ) (s T₁ : ℝ) (ν ν' : Site l → ℂ) (o x : Site l),
    0 ≤ s → s ≤ Real.log T₀ → 1 ≤ T₁ → T₁ ≤ 2 * T₀ →
    PairNode E 𝔪 cg m Z s ν T₁ → PairNode E 𝔪 cg m Z' s ν' T₁ →
    muNorm l z.im 2 (fun i => (((Z i - Z' i) / z.im : ℝ) : ℂ)) ≤ R₀ →
    PairTyp E 𝔪 m (fieldPencil (respHam Z') E (remVar (1 / 𝔪) s) ν')⁻¹ o x C₀ →
    let G := (fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹
    muNorm l z.im 4 (wCol l z G x) ≤ C₁ ∧
      muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) * wCol l z G x j) ≤ C₁ ∧
      MuBounded l z.im 2 2 C₁ (weightedKernel l (colProfile l z o) (colProfile l z x) G) :=
  by
  intro CL hCL R₀ C₀ hR₀ hC₀
  obtain ⟨Cℓ, 𝔪ℓ, hCℓ, hlegs⟩ := cl_legs aE haE
  obtain ⟨rR, hrR, hRb⟩ := realKernel_bound
  obtain ⟨CR, hCR, hR⟩ := hRb R₀ hR₀
  obtain ⟨rP, CP, hrP, hCP, hP⟩ := colProfile_le
  obtain ⟨CY, hCY, hW⟩ := freeRoot_window aE haE
  obtain ⟨Cf', hCf', hfd⟩ := cl_fieldDiff aE cg Cg haE hcg hCg CL hCL
  obtain ⟨Cf, δf, hCf, hδf, hfd'⟩ := hfd R₀ hR₀
  obtain ⟨Cl', hCl', hlc⟩ := cl_local aE cg haE CL hCL
  obtain ⟨Cl, hCl, hlc'⟩ := hlc R₀ hR₀
  set KP : ℝ := CP * (CP * CY) ^ (1 / 4 : ℝ) with hKP
  have hKP0 : 0 ≤ KP := by positivity
  set K : ℝ := 1 + CP * R₀ + 2 * Cl * CP * R₀ + 4 * Cℓ * R₀ + 4 * Cℓ * CP * R₀ ^ 2 +
      8 * Cℓ * Cl * CP * R₀ ^ 2 + 4 * Cℓ * Cf * KP + 4 * Cℓ * Cf + 16 * Cℓ ^ 2 * Cf * CP * R₀ +
      16 * Cℓ ^ 2 * Cf * R₀ ^ 2 * CR * CP + R₀ ^ 2 * CR * CP + R₀ * CR + 8 * Cℓ * Cl * R₀ +
      16 * Cℓ ^ 2 * Cf + 16 * Cℓ ^ 2 * Cf * R₀ * CR with hK
  have hK0 : 0 ≤ K := by positivity
  set C₁ : ℝ := CR * CP * R₀ + C₀ + C₀ * CP * R₀ + CR + 1 with hC₁
  have hA0 : 0 < 6 + Cf' + Cl' := by positivity
  refine ⟨C₁, min δf (1 / (3200 * (6 + Cf' + Cl'))), by positivity,
    lt_min hδf (by positivity), fun δ hδ hδ₁ => ?_⟩
  have hδA : δ * (6 + Cf' + Cl') ≤ 1 / 3200 := by
    have h1 : δ ≤ 1 / (3200 * (6 + Cf' + Cl')) := hδ₁.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨𝔪f, hfd''⟩ := hfd' δ hδ (hδ₁.trans (min_le_left _ _))
  obtain ⟨𝔪l, hlc''⟩ := hlc' δ hδ
  set Yb : ℝ := max 1 ((K + 1) ^ (3200 : ℕ)) with hYb
  have hYb0 : 0 ≤ Yb := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨𝔪W, hW'⟩ := hW (min (min rR rP) (Real.exp (-(CY * Yb))))
    (lt_min (lt_min hrR hrP) (Real.exp_pos _))
  refine ⟨max (max 𝔪ℓ 𝔪W) (max 𝔪f 𝔪l), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow T₀ Z Z' s T₁ ν ν' o x hs hsT hT₁ hT₁' hN hN' hh
    hPT G
  have h𝔪ℓ : 𝔪ℓ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪W : 𝔪W ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪f : 𝔪f ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪l : 𝔪l ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  -- the window
  obtain ⟨hη, hzr, hηL, hΛY⟩ := hW' 𝔪 h𝔪W l hl E hE m hm
  replace hη : 0 < z.im := hη
  have hzrR : |z.re| + z.im ≤ rR := hzr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hzrP : |z.re| + z.im ≤ rP := hzr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηe : z.im ≤ Real.exp (-(CY * Yb)) :=
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hzr.trans (min_le_right _ _))
  have hYbY : Yb ≤ m.im := pb_Y_ge hCY hYb0 hη hηe hΛY
  have hY1 : 1 ≤ m.im := (le_max_left _ _).trans hYbY
  have hY0 : 0 < m.im := by linarith
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hT : Real.exp s ≤ T₀ := by
    have := Real.exp_le_exp.2 hsT
    rwa [Real.exp_log (by linarith)] at this
  have hT1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hYK : K + 1 ≤ m.im ^ (1 / 3200 : ℝ) := by
    have h1 : (K + 1) ^ (3200 : ℕ) ≤ m.im := (le_max_right _ _).trans hYbY
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3200)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((3200 : ℕ) : ℝ) * (1 / 3200) = 1 by norm_num, Real.rpow_one] at h2
  -- the deterministic inputs (13.30) and (13.31)
  set h : Site l → ℝ := fun i => (Z i - Z' i) / z.im with hhdef
  set β : ℝ := remVar (1 / 𝔪) s with hβ
  set F : Matrix (Site l) (Site l) ℂ := freeKernel l z with hF
  set G' : Matrix (Site l) (Site l) ℂ := (fieldPencil (respHam Z') E β ν')⁻¹ with hG'
  set R : Matrix (Site l) (Site l) ℂ := realKernel l z h with hRdef
  set po : Site l → ℝ := colProfile l z o with hpo
  set px : Site l → ℝ := colProfile l z x with hpx
  obtain ⟨hl1, hl2⟩ := hPT
  have hpF : ∀ (p : Site l → ℝ), pairF1 E 𝔪 m G' (fun j => p j ^ 2) =
      fun i => ((z.im * ∑ j, ‖(G' - F) i j‖ ^ 2 * p j ^ 2 : ℝ) : ℂ) := fun p => by
    funext i
    simp only [pairF1, Matrix.sub_apply, hzim]
    rfl
  have hw40 := pb_nonneg (p := 4) hη.le (wCol l z G' x)
  have hFo0 := pb_nonneg (p := 2) hη.le (pairF1 E 𝔪 m G' fun j => po j ^ 2)
  have hFx0 := pb_nonneg (p := 2) hη.le (pairF1 E 𝔪 m G' fun j => px j ^ 2)
  have hF1x : muNorm l z.im 2 (pairF1 E 𝔪 m G' fun j => px j ^ 2) ≤ m.im ^ (-(1 / 10 : ℝ)) := by
    linarith
  have hF1o : muNorm l z.im 2 (pairF1 E 𝔪 m G' fun j => po j ^ 2) ≤ m.im ^ (-(1 / 10 : ℝ)) := by
    linarith
  have hw4' : muNorm l z.im 4 (wCol l z G' x) ≤ m.im ^ (-(1 / 10 : ℝ)) := by linarith
  obtain ⟨-, -, -, hq4⟩ := hfd'' 𝔪 h𝔪f l hl hlC E hE m hm hgap hlow Z Z' s T₁ ν ν' hs hsT hT₁
    hT₁' hN hN' hh
  have hloc := hlc'' 𝔪 h𝔪l l hl hlC E hE m hm hlow Z' s T₁ ν' h x hs hsT hT₁ hT₁' hN' hF1x hh
  -- the two states
  obtain ⟨hmarg, -, hCT⟩ := hN
  obtain ⟨hmarg', -, hCT'⟩ := hN'
  have hroot := hmarg.1
  have hroot' := hmarg'.1
  have hIm := pb_node_im hY0 hmarg
  have hIm' := pb_node_im hY0 hmarg'
  obtain ⟨hG43, hG24, hGo⟩ := hlegs 𝔪 h𝔪ℓ l hl E hE m hm hlow Z s ν T₁ T₁ T₁ hs hroot
    (fun y => ⟨by linarith [(hIm y).1], by linarith [(hIm y).2]⟩) hT₁ hT₁ hT₁ hCT
  obtain ⟨hB43, -, hBo⟩ := hlegs 𝔪 h𝔪ℓ l hl E hE m hm hlow Z' s ν' T₁ T₁ T₁ hs hroot'
    (fun y => ⟨by linarith [(hIm' y).1], by linarith [(hIm' y).2]⟩) hT₁ hT₁ hT₁ hCT'
  obtain ⟨lg1, lg2, lg3, lg4⟩ := pb_legs hT1 hT hT₁ hT₁'
  set Λ : ℝ := Cℓ * (4 * T₀ ^ 3) with hΛdef
  have hΛ0 : 0 ≤ Λ := by positivity
  have hmono : ∀ {p q a : ℝ} {M : Matrix (Site l) (Site l) ℂ}, a ≤ 4 * T₀ ^ 3 →
      MuBounded l z.im p q (Cℓ * a) M → MuBounded l z.im p q Λ M := fun ha hM =>
    hls_muBounded_mono hη.le hM (mul_le_mul_of_nonneg_left ha hCℓ.le)
  have hG43' : MuBounded l z.im (4 / 3) 4 Λ G := hmono lg1 (by simpa only [mul_assoc] using hG43)
  have hG24' : MuBounded l z.im 2 4 Λ G := hmono lg2 hG24
  obtain ⟨hoG22, hoG43, -⟩ := hGo o
  have hoG22' : MuBounded l z.im 2 2 Λ (weightedKernel l po 1 G) := hmono lg3 hoG22
  have hoG43' : MuBounded l z.im (4 / 3) 2 Λ (weightedKernel l po 1 G) :=
    hmono lg4 (by simpa only [mul_assoc] using hoG43)
  have hB43' : MuBounded l z.im (4 / 3) 4 Λ G' := hmono lg1 (by simpa only [mul_assoc] using hB43)
  obtain ⟨-, -, hBx⟩ := hBo x
  have hBx' : MuBounded l z.im 2 4 Λ (weightedKernel l 1 px G') :=
    hmono lg4 (by simpa only [mul_assoc] using hBx)
  obtain ⟨-, hRox, hRx, -⟩ := hR l z hη hzrR hηL h hh o x
  obtain ⟨hFx, hpp, -⟩ := hP l z hη hzrP hηL x
  -- the deviation `E_* = G' − F` at the typical state
  have hsF : ∀ i j, F j i = F i j := fun i j => pb_free_symm z hη.ne' i j
  have hsG' : ∀ i j, G' j i = G' i j := fun i j => pb_symm hroot'.1 i j
  set ε : ℝ := Real.sqrt (m.im ^ (-(1 / 10 : ℝ))) with hεdef
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε2 : ε ^ 2 = m.im ^ (-(1 / 10 : ℝ)) := Real.sq_sqrt (Real.rpow_nonneg hY0.le _)
  have hEx : MuBounded l z.im 2 4 ε (weightedKernel l 1 px (G' - F)) :=
    pb_Ep hη.le (G' - F) px (by rw [← hpF]; exact hF1x)
  have hEo2 : MuBounded l z.im 2 4 ε (weightedKernel l 1 po (G' - F)) :=
    pb_Ep hη.le (G' - F) po (by rw [← hpF]; exact hF1o)
  have hTr : (weightedKernel l po 1 (G' - F))ᵀ = weightedKernel l 1 po (G' - F) := by
    ext i j
    simp only [Matrix.transpose_apply, weightedKernel, Matrix.of_apply, Matrix.sub_apply,
      Pi.one_apply, Complex.ofReal_one, hsF i j, hsG' i j]
    ring
  have hEo : MuBounded l z.im (4 / 3) 2 ε (weightedKernel l po 1 (G' - F)) :=
    pb_dual hη.le hε0 (by rw [hTr]; exact hEo2)
  have hHS : Real.sqrt (z.im ^ 2 * ∑ i, ∑ j, ‖weightedKernel l po px (G' - F) i j‖ ^ 2) =
      Real.sqrt (pairHS E 𝔪 m G' o x) := by
    simp only [pairHS, hzim]
    rfl
  have hEox : MuBounded l z.im 2 2 C₀ (weightedKernel l po px (G' - F)) := by
    refine hls_muBounded_mono hη.le (pb_hs hη.le _) ?_
    rw [hHS]
    have := Real.sqrt_nonneg (pairHS E 𝔪 m G' o o)
    have := pb_nonneg (p := 2) hη.le (fun j => (po j : ℂ) * wCol l z G' x j)
    linarith
  have hw2 : muNorm l z.im 2 (fun j => (po j : ℂ) * wCol l z G' x j) ≤ C₀ := by
    have := Real.sqrt_nonneg (pairHS E 𝔪 m G' o o)
    have := Real.sqrt_nonneg (pairHS E 𝔪 m G' o x)
    linarith
  -- the free column at `x`
  have hp4 : muNorm l z.im 4 (fun j => (px j : ℂ)) ^ 4 ≤ CP * CY * m.im := by
    have h2 := pow_nonneg (pb_nonneg (p := 2) hη.le (fun j => (px j : ℂ))) 2
    have : CP * (1 + |Real.log z.im|) ≤ CP * (CY * m.im) := mul_le_mul_of_nonneg_left hΛY hCP.le
    linarith
  have hF4 : muNorm l z.im 4 (fun j => F j x) ≤ KP * m.im ^ (1 / 4 : ℝ) := by
    have h1 : muNorm l z.im 4 (fun j => F j x) ≤ CP * muNorm l z.im 4 (fun j => (px j : ℂ)) :=
      pb_le hη.le (by norm_num) hCP.le fun j => by
        rw [pb_nr (pb_profile_pos hη x j).le]; exact hFx j
    have h2 := pb_root4 (pb_nonneg hη.le _) hp4
    rw [Real.mul_rpow (by positivity) hY0.le] at h2
    calc muNorm l z.im 4 (fun j => F j x) ≤ CP * muNorm l z.im 4 (fun j => (px j : ℂ)) := h1
      _ ≤ CP * ((CP * CY) ^ (1 / 4 : ℝ) * m.im ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hCP.le
      _ = KP * m.im ^ (1 / 4 : ℝ) := by rw [hKP]; ring
  -- the shift identity
  set q : Site l → ℂ := fun i => (β : ℂ) * (ν i - ν' i) / (z.im : ℂ) with hqdef
  have hPP := pb_pencil_diff hη.ne' Z Z' E β ν ν'
  obtain ⟨hAs, hAh, hRinv⟩ := realKernel_eq_inv l z hη h
  obtain ⟨hid, hres⟩ := pb_shift_vec hη hroot.1 hroot'.1 h q hAs hAh hRinv hPP
  obtain ⟨c1, c2, c3⟩ := pb_core (η := z.im) (Λ := Λ) (CR := CR) (CP := CP) (C₀ := C₀) (ε := ε)
    (L := Cl * T₀ ^ Cl' * (m.im ^ (-(0.02 : ℝ)) + m.im ^ (-(0.01 / 16 : ℝ))))
    (Q := Cf * T₀ ^ Cf' * m.im ^ (-(1 / 2 : ℝ))) (P4 := KP * m.im ^ (1 / 4 : ℝ)) (R₀ := R₀)
    hη hΛ0 hCR.le hCP.le hC₀.le hε0 (by positivity) (by positivity) hR₀.le
    (G := G) (G' := G') (F := F) (R := R) (po := po) (px := px) (h := h) (q := q)
    (fun v k => v k - (h k : ℂ) * muApply l z.im R v k) x (fun _ _ => rfl) hid hres
    hG43' hG24' hoG22' hoG43' hB43' hBx' hRox hRx hEx hEo hEox hloc hq4 hh
    (fun j => pb_profile_pos hη x j) hFx hF4 (by rw [hε2]; exact hw4') hw2
  obtain ⟨a1, a2, a3⟩ := pb_arith (Y := m.im) (δ := δ) (Cf := Cf) (Cf' := Cf') (Cl := Cl)
    (Cl' := Cl') (Cℓ := Cℓ) (KP := KP) (CP := CP) (CR := CR) (R₀ := R₀) (ε := ε) (Λ := Λ)
    (L := Cl * T₀ ^ Cl' * (m.im ^ (-(0.02 : ℝ)) + m.im ^ (-(0.01 / 16 : ℝ))))
    (Q := Cf * T₀ ^ Cf' * m.im ^ (-(1 / 2 : ℝ))) (P4 := KP * m.im ^ (1 / 4 : ℝ)) (K := K)
    hY1 hδ hδA hCf' hCl' hCf.le hCl.le hCℓ.le hKP0 hCP.le hCR.le hR₀.le hεdef le_rfl rfl
    (by positivity) le_rfl (by positivity) le_rfl hK hYK
  have n1 : 0 ≤ C₀ * CP * R₀ := by positivity
  have n2 : 0 ≤ CR * CP * R₀ := by positivity
  refine ⟨c1.trans (by linarith), c2.trans (by linarith), hls_muBounded_mono hη.le c3 ?_⟩
  linarith


end Anderson2D.Evol
