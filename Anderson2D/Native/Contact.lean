module

public import Anderson2D.Native.EntranceShift
public import Anderson2D.Native.History
public import Anderson2D.Sharp.ReturnTimes
public import Anderson2D.Native.SubMean
public import Anderson2D.Native.FubiniMax
public import Anderson2D.Native.RootAnalytic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Contact bound of the native evolution

The regularized test bundle, the regularized state in scaled units, and the contact bound: the
tests at `z = −i` fail with probability `O(η_f^{20})` once they hold at every real `z` up to
`e^{P/8}` outside an event of relative size `V_*^{−60}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native
open Filter Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

/-- The regularized test bundle: `‖Q‖ ≤ q`, the field envelope, the cell sums of `ν`, the
`J` line and `CellWeighted`. -/
def CtRegTests {l : ℕ} [NeZero l] (d : RespData l) (q env C₀ Cn : ℝ) (n : ℕ)
    (G : CellGrid l) : Prop :=
  OpNormLe (analyticQ d.G d.β) q ∧ (∀ a, 0 < d.y a ∧ ‖d.ν a‖ + 1 / d.y a ≤ env) ∧
    (∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀) ∧
    d.J 0 + d.J (2 * n) ≤ Cn ∧ CellWeighted d n Cn G

/-- The regularized state at time `s` in scaled units. -/
def ctRegState {L : ℕ} [NeZero L] (Y E δ γ s : ℝ) (v a : Site L → ℝ) (z : ℂ) : RespData L :=
  ⟨1 / γ, remVar γ s,
    ((Y⁻¹ : ℝ) : ℂ) • (ctPencil (torusHam L v) a E δ (remVar γ s / Y ^ 2) z
      (ctRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) z))⁻¹,
    fun x => ((Y⁻¹ : ℝ) : ℂ) * ctRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) z x⟩


/-! ### The harmonic measure of the lower half-plane at `−i`

The contact bound (40.7) [ct:prob] transfers the tests from the real line to `z = −i` through the
harmonic measure `dω = dx/(π(1 + x²))` of the lower half-plane at `−i`. -/

/-- The tail `∫_{|x| > R} log(2 + |x|) dω` of the harmonic measure of the lower half-plane. -/
def contact_tail (R : ℝ) : ℝ :=
  ∫ x, Set.indicator {x : ℝ | R < |x|} (fun x => Real.log (2 + |x|)) x ∂harmLow

/-- The Cauchy density is integrable. -/
private lemma contact_dens_int : Integrable (fun x : ℝ => (Real.pi * (1 + x ^ 2))⁻¹) := by
  refine (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_inv]

/-- The harmonic measure of the lower half-plane at `−i` has total mass one. -/
theorem contact_harmLow_univ : harmLow Set.univ = 1 := by
  rw [harmLow, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal contact_dens_int
      (Filter.Eventually.of_forall fun x => by positivity)]
  have : ∫ x : ℝ, (Real.pi * (1 + x ^ 2))⁻¹ = 1 := by
    simp_rw [mul_inv]
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    exact inv_mul_cancel₀ Real.pi_pos.ne'
  rw [this, ENNReal.ofReal_one]

/-- The harmonic measure of the lower half-plane at `−i` is a probability measure. -/
instance contact_harmLow_prob : IsProbabilityMeasure harmLow := ⟨contact_harmLow_univ⟩

/-- `log(2 + t) ≤ 2(1 + t)^{1/2}` for `t ≥ 0`. -/
private lemma contact_log_le (t : ℝ) (ht : 0 ≤ t) :
    Real.log (2 + t) ≤ 2 * (1 + t) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have h1 : Real.log (2 + t) = 2 * Real.log (Real.sqrt (2 + t)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 2 + t))
  have h3 : Real.sqrt (2 + t) ≤ 1 + Real.sqrt (1 + t) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + t), Real.sqrt_nonneg (1 + t)]
  linarith

/-- `log(2 + |x|)` is integrable for the harmonic measure. -/
private lemma contact_harm_log_int :
    Integrable (fun x : ℝ => Real.log (2 + |x|)) harmLow := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) := by
    fun_prop
  rw [harmLow, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hb : Integrable (fun x : ℝ => (4 / Real.pi) * (1 + ‖x‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (by norm_num)).const_mul _
  refine hb.mono' ((hm.ennreal_toReal.smul
    (by fun_prop : Measurable fun x : ℝ => Real.log (2 + |x|))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  set t := |x| with ht
  have ht0 : 0 ≤ t := abs_nonneg x
  have hx2 : x ^ 2 = t ^ 2 := (sq_abs x).symm
  have hρ : 0 ≤ (Real.pi * (1 + x ^ 2))⁻¹ := by positivity
  have hlog : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  rw [ENNReal.toReal_ofReal hρ, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, ← ht, hx2]
  have h1 : (1 + t) ^ (-(3 / 2 : ℝ)) = (1 + t) ^ (1 / 2 : ℝ) / (1 + t) ^ 2 := by
    rw [show (-(3 / 2 : ℝ)) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub (by linarith),
      Real.rpow_natCast]
  rw [h1]
  have hp : 0 < (1 + t) ^ 2 := by positivity
  have hq : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
  have hl := contact_log_le t ht0
  have hs : 0 ≤ (1 + t) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hπ := Real.pi_pos
  have key : Real.log (2 + t) * (1 + t) ^ 2 ≤ 4 * (1 + t) ^ (1 / 2 : ℝ) * (1 + t ^ 2) := by
    calc Real.log (2 + t) * (1 + t) ^ 2 ≤ (2 * (1 + t) ^ (1 / 2 : ℝ)) * (2 * (1 + t ^ 2)) :=
          mul_le_mul hl hq hp.le (by positivity)
      _ = 4 * (1 + t) ^ (1 / 2 : ℝ) * (1 + t ^ 2) := by ring
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  calc Real.log (2 + t) = Real.log (2 + t) * (1 + t) ^ 2 / (1 + t) ^ 2 := by field_simp
    _ ≤ 4 * (1 + t) ^ (1 / 2 : ℝ) * (1 + t ^ 2) / (1 + t) ^ 2 := by gcongr
    _ = 4 / Real.pi * ((1 + t) ^ (1 / 2 : ℝ) / (1 + t) ^ 2) * (Real.pi * (1 + t ^ 2)) := by
        field_simp

/-- The tail of `log(2 + |x|)` tends to `0` as `R → ∞`. -/
private lemma contact_tail_tendsto : Tendsto contact_tail atTop (nhds 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := harmLow) (l := atTop)
    (F := fun R x => Set.indicator {x : ℝ | R < |x|} (fun x => Real.log (2 + |x|)) x)
    (f := fun _ => (0 : ℝ)) (fun x => Real.log (2 + |x|))
    (Filter.Eventually.of_forall fun R => ?_) (Filter.Eventually.of_forall fun R => ?_)
    contact_harm_log_int ?_
  · unfold contact_tail; simpa using h
  · exact (Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const
      (by fun_prop))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have hlog : 0 ≤ Real.log (2 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
    rw [Real.norm_eq_abs]
    by_cases hx : R < |x|
    · rw [Set.indicator_of_mem (by exact hx), abs_of_nonneg hlog]
    · rw [Set.indicator_of_notMem (by exact hx), abs_zero]; exact hlog
  · refine Filter.Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with R hR
    rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_lt]; exact hR)]

/-- The transfer to `z = −i` of a sub-mean-value function `u` bounded below on `Im z ≤ 0`, with
envelope `c + D log(2 + R) + B log(2 + |z|)` and `u ≤ c` on the real points `|x| ≤ R` outside a set
of harmonic measure at most `θ`. -/
private lemma contact_transfer (u : ℂ → ℝ) (c lam D B R θ : ℝ) (Bad : Set ℝ)
    (hBad : MeasurableSet Bad) (hR : 0 ≤ R) (hD : 0 ≤ D) (hB : 0 ≤ B) (hθ0 : 0 ≤ θ)
    (hcont : ContinuousOn u {z | z.im ≤ 0}) (hlow : ∀ z : ℂ, z.im ≤ 0 → lam ≤ u z)
    (hup : ∀ z : ℂ, z.im ≤ 0 → u z ≤ c + D * Real.log (2 + R) + B * Real.log (2 + ‖z‖))
    (hsub : SubMeanAt u) (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad → u x ≤ c)
    (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ) :
    u (-Complex.I) ≤ c + (D + B) * (Real.log (2 + R) * θ + contact_tail R) := by
  set ℓ := Real.log (2 + R) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hJ := halfPlane_jensen u lam (|c| + D * ℓ + B) hcont hlow (fun z hz => by
    have h1 := hup z hz
    have hl : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    nlinarith [le_abs_self c, abs_nonneg c, mul_nonneg hD hℓ0, mul_nonneg hB hl]) hsub
  have hreal : ∀ x : ℝ, ((x : ℂ)).im ≤ 0 := fun x => by simp
  have hnorm : ∀ x : ℝ, ‖(x : ℂ)‖ = |x| := fun x => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hcr : Continuous fun x : ℝ => u x :=
    hcont.comp_continuous Complex.continuous_ofReal hreal
  have hlogint := contact_harm_log_int
  set S : Set ℝ := Bad ∩ {x | |x| ≤ R} with hS
  set T : Set ℝ := {x | R < |x|} with hT
  have hSm : MeasurableSet S := hBad.inter (measurableSet_le (by fun_prop) measurable_const)
  have hTm : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  set g : ℝ → ℝ := fun x => u x - c with hg
  set k : ℝ → ℝ := fun x => S.indicator (fun _ => (D + B) * ℓ) x +
    T.indicator (fun x => (D + B) * Real.log (2 + |x|)) x with hk
  have hgk : ∀ x, g x ≤ k x := by
    intro x
    have hl : ℓ ≤ Real.log (2 + |x|) ∨ |x| ≤ R := by
      rcases le_or_gt |x| R with h | h
      · exact Or.inr h
      · exact Or.inl (Real.log_le_log (by linarith) (by linarith))
    have hux := hup x (hreal x)
    rw [hnorm] at hux
    have hlx : 0 ≤ Real.log (2 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
    simp only [hg, hk]
    by_cases hxT : x ∈ T
    · have hxS : x ∉ S := by
        rintro ⟨-, h⟩
        exact absurd (show |x| ≤ R from h) (not_le.2 hxT)
      rw [Set.indicator_of_notMem hxS, Set.indicator_of_mem hxT, zero_add]
      have : ℓ ≤ Real.log (2 + |x|) := Real.log_le_log (by linarith)
        (by have : R < |x| := hxT; linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hD]
    · have hxR : |x| ≤ R := by simpa [hT] using hxT
      rw [Set.indicator_of_notMem hxT, add_zero]
      by_cases hxB : x ∈ Bad
      · rw [Set.indicator_of_mem (show x ∈ S from ⟨hxB, hxR⟩)]
        have : Real.log (2 + |x|) ≤ ℓ := Real.log_le_log (by linarith [abs_nonneg x])
          (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left this hB]
      · rw [Set.indicator_of_notMem (show x ∉ S by rintro ⟨h, -⟩; exact hxB h)]
        linarith [hgood x hxR hxB]
  have hgint : Integrable g harmLow := by
    refine (((integrable_const (|lam - c| + D * ℓ)).add (hlogint.const_mul B))).mono'
      ((hcr.sub continuous_const).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    have hux := hup x (hreal x)
    rw [hnorm] at hux
    have hlx := hlow x (hreal x)
    have hlg : 0 ≤ Real.log (2 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
    rw [Real.norm_eq_abs, abs_le]
    simp only [hg, Pi.add_apply]
    constructor
    · nlinarith [neg_abs_le (lam - c), mul_nonneg hD hℓ0, mul_nonneg hB hlg]
    · nlinarith [le_abs_self (lam - c), abs_nonneg (lam - c), mul_nonneg hD hℓ0]
  have hkint : Integrable k harmLow := by
    refine ((integrable_const ((D + B) * ℓ)).indicator hSm).add ?_
    exact (hlogint.const_mul (D + B)).indicator hTm
  have hint_k : ∫ x, k x ∂harmLow =
      (D + B) * ℓ * (harmLow S).toReal + (D + B) * contact_tail R := by
    simp only [hk]
    rw [integral_add ((integrable_const _).indicator hSm)
      ((hlogint.const_mul (D + B)).indicator hTm), integral_indicator_const _ hSm,
      integral_indicator hTm, contact_tail, integral_indicator hTm, integral_const_mul]
    simp only [smul_eq_mul, Measure.real]
    ring
  have hSθ : (harmLow S).toReal ≤ θ := ENNReal.toReal_le_of_le_ofReal hθ0 hθ
  have hu_eq : ∫ x : ℝ, u x ∂harmLow = ∫ x, g x ∂harmLow + c := by
    have : (fun x : ℝ => u x) = fun x => g x + c := funext fun x => by simp [hg]
    rw [this, integral_add hgint (integrable_const c), integral_const, probReal_univ,
      one_smul]
  have hgk' : ∫ x, g x ∂harmLow ≤ ∫ x, k x ∂harmLow :=
    integral_mono hgint hkint hgk
  have hDB : 0 ≤ (D + B) * ℓ := mul_nonneg (by linarith) hℓ0
  calc u (-Complex.I) ≤ ∫ x : ℝ, u x ∂harmLow := hJ
    _ ≤ c + (D + B) * (ℓ * θ + contact_tail R) := by
      rw [hu_eq]
      nlinarith [mul_le_mul_of_nonneg_left hSθ hDB]


section RootFacts

variable {L : ℕ} [NeZero L]

/-- The torus Hamiltonian is symmetric. -/
private theorem contact_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
  have hhop : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  unfold Matrix.IsSymm
  simp only [torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

omit [NeZero L] in
/-- The entries of the pencil of (40.6) [ct:ward]. -/
private theorem contact_pencil_apply (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η : ℝ) (z : ℂ) (ν : Site L → ℂ) (i j : Site L) :
    ctPencil H a E δ η z ν i j = (H i j : ℂ) +
      if i = j then -(E : ℂ) + z * (a i : ℂ) - Complex.I * δ - (η : ℂ) * ν i else 0 := by
  by_cases h : i = j
  · subst h
    simp only [ctPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, Matrix.map_apply, smul_eq_mul, ite_true]
    ring
  · simp [ctPencil, h]

/-- The absolute row sums of `Ĥ` are at most `4 + |v_x|`. -/
private theorem contact_ham_row (v : Site L → ℝ) (x : Site L) :
    ∑ i, |torusHam L v x i| ≤ 4 + |v x| := by
  have hle : ∀ i, |torusHam L v x i| ≤ ((hopping L) x i).re + |diagonal v x i| := by
    intro i
    simp only [torusHam, Matrix.add_apply, Matrix.map_apply]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg ?_)) le_rfl)
    simp only [hopping, Matrix.of_apply]
    simp only [Complex.add_re]
    split_ifs <;> norm_num
  have h1 : ∑ i, ((hopping L) x i).re = 4 := by
    simp only [hopping, Matrix.of_apply, Complex.add_re, Finset.sum_add_distrib]
    simp only [apply_ite Complex.re, Complex.one_re, Complex.zero_re]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    norm_num
  have h2 : ∑ i, |diagonal v x i| = |v x| := by
    rw [Finset.sum_eq_single x (fun i _ hi => by simp [diagonal_apply_ne _ (Ne.symm hi)])
      (by simp), diagonal_apply_eq]
  calc ∑ i, |torusHam L v x i| ≤ ∑ i, (((hopping L) x i).re + |diagonal v x i|) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 4 + |v x| := by rw [Finset.sum_add_distrib, h1, h2]

/-- At `Im z ≤ 0` the root of (40.6) [ct:ward] exists, the entries of the inverse pencil are at
most `δ⁻¹`, and `δ ≤ Im G_xx (4 + |v_x| + |E| + |z| a_x + δ + η/δ)²` (physical units). -/
private theorem contact_root_bounds (v a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x)
    (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ) (hz : z.im ≤ 0) :
    IsCtRoot (torusHam L v) a E δ η z (ctRoot (torusHam L v) a E δ η z) ∧
    (∀ i x, ‖(ctPencil (torusHam L v) a E δ η z (ctRoot (torusHam L v) a E δ η z))⁻¹ i x‖ ≤
      1 / δ) ∧
    (∀ x, δ ≤ ((ctPencil (torusHam L v) a E δ η z (ctRoot (torusHam L v) a E δ η z))⁻¹ x x).im *
      (4 + |v x| + |E| + ‖z‖ * |a x| + δ + η / δ) ^ 2) := by
  set H := torusHam L v
  have hH := contact_symm v
  have hr := rootAnalytic_isCtRoot H hH a ha E δ η hδ hη z hz
  set ν := ctRoot H a E δ η z
  set A := ctPencil H a E δ η z ν
  set G := A⁻¹
  have hν := hr.2.1
  have hu := hr.1
  have hward : ∀ x, δ * ∑ i, ‖G i x‖ ^ 2 ≤ (G x x).im := by
    intro x
    rw [root_ward H hH a E δ η z ν hu x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_nonneg hη (hν i), mul_nonpos_of_nonpos_of_nonneg hz (ha i)]
  have hcol : ∀ x, Real.sqrt (∑ i, ‖G i x‖ ^ 2) ≤ 1 / δ := by
    intro x
    set S := ∑ i, ‖G i x‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hN : ‖G x x‖ ^ 2 ≤ S :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖G i x‖) (Finset.mem_univ x)
    have h1 : (G x x).im ≤ Real.sqrt S :=
      (Complex.im_le_norm _).trans (Real.le_sqrt_of_sq_le hN)
    have h2 : δ * (Real.sqrt S) ^ 2 ≤ Real.sqrt S := by
      rw [Real.sq_sqrt hS0]; exact (hward x).trans h1
    rw [le_div_iff₀ hδ]
    rcases (Real.sqrt_nonneg S).eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith
  refine ⟨hr, fun i x => ?_, fun x => ?_⟩
  · calc ‖G i x‖ ≤ Real.sqrt (∑ j, ‖G j x‖ ^ 2) :=
          Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖G j x‖)
            (Finset.mem_univ i))
      _ ≤ 1 / δ := hcol x
  · -- lower bound on `Im G_xx`
    have hAG : (A * G) x x = 1 := by rw [mul_nonsing_inv _ hu, one_apply_eq]
    rw [Matrix.mul_apply] at hAG
    set r := 4 + |v x| + |E| + ‖z‖ * |a x| + δ + η / δ with hr_def
    have hGcol : ∀ j, ‖G j x‖ ≤ Real.sqrt (∑ i, ‖G i x‖ ^ 2) := fun j =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖G i x‖)
        (Finset.mem_univ j))
    have hrow : ∑ j, ‖A x j‖ ≤ r := by
      have hν1 : ‖ν x‖ ≤ 1 / δ := by
        rw [hr.2.2 x]
        calc ‖G x x‖ ≤ Real.sqrt (∑ i, ‖G i x‖ ^ 2) := hGcol x
          _ ≤ 1 / δ := hcol x
      have hd : ∀ j, ‖A x j‖ ≤ |H x j| + if x = j then
          ‖-(E : ℂ) + z * (a x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ else 0 := by
        intro j
        change ‖ctPencil H a E δ η z ν x j‖ ≤ _
        rw [contact_pencil_apply]
        refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
        split_ifs <;> simp
      have hdiag : ‖-(E : ℂ) + z * (a x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ ≤
          |E| + ‖z‖ * |a x| + δ + η / δ := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (by simp) (by simp))) (by simp [abs_of_pos hδ]))) ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
        calc η * ‖ν x‖ ≤ η * (1 / δ) := mul_le_mul_of_nonneg_left hν1 hη
          _ = η / δ := by ring
      calc ∑ j, ‖A x j‖ ≤ ∑ j, (|H x j| + if x = j then
            ‖-(E : ℂ) + z * (a x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ else 0) :=
            Finset.sum_le_sum fun j _ => hd j
        _ = (∑ j, |H x j|) + ‖-(E : ℂ) + z * (a x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
        _ ≤ (4 + |v x|) + (|E| + ‖z‖ * |a x| + δ + η / δ) :=
            add_le_add (contact_ham_row v x) hdiag
        _ = r := by rw [hr_def]; ring
    set s := Real.sqrt (∑ i, ‖G i x‖ ^ 2)
    have h1 : (1 : ℝ) ≤ r * s := by
      calc (1 : ℝ) = ‖∑ j, A x j * G j x‖ := by rw [hAG, norm_one]
        _ ≤ ∑ j, ‖A x j‖ * ‖G j x‖ := (norm_sum_le _ _).trans (by simp only [norm_mul]; rfl)
        _ ≤ ∑ j, ‖A x j‖ * s := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hGcol j) (norm_nonneg _)
        _ = (∑ j, ‖A x j‖) * s := by rw [Finset.sum_mul]
        _ ≤ r * s := mul_le_mul_of_nonneg_right hrow (Real.sqrt_nonneg _)
    have hs2 : s ^ 2 = ∑ i, ‖G i x‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hw := hward x
    rw [← hs2] at hw
    have h2 : 1 ≤ r ^ 2 * s ^ 2 := by nlinarith
    nlinarith [sq_nonneg r]

end RootFacts

/-! ### The transfer of the regularized tests from the real line to `z = −i` in (40.7) [ct:prob] -/

section Det

variable {L : ℕ} [NeZero L]

/-- The number of sites is `L²`. -/
private theorem contact_card : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
  rw [show Fintype.card (Site L) = L * L from by
    simp only [Site, Fintype.card_prod, ZMod.card]]
  push_cast
  ring

/-- `‖Mw‖₂ ≤ N μ ‖w‖₂` when every entry of `M` is at most `μ`, `N` the number of sites. -/
private theorem contact_mulVec_le (M : Matrix (Site L) (Site L) ℂ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hM : ∀ a b, ‖M a b‖ ≤ μ) (w : Site L → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ w) a‖ ^ 2) ≤
      (Fintype.card (Site L) : ℝ) * μ * Real.sqrt (∑ b, ‖w b‖ ^ 2) := by
  set N : ℝ := (Fintype.card (Site L) : ℝ)
  set S₁ := ∑ b, ‖w b‖ with hS₁
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun b _ => norm_nonneg _
  have hCS : S₁ ^ 2 ≤ N * ∑ b, ‖w b‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun b => ‖w b‖)
    simpa [hS₁, N] using this
  have hrow : ∀ a, ‖(M *ᵥ w) a‖ ≤ μ * S₁ := by
    intro a
    calc ‖(M *ᵥ w) a‖ = ‖∑ b, M a b * w b‖ := rfl
      _ ≤ ∑ b, ‖M a b‖ * ‖w b‖ := (norm_sum_le _ _).trans (by simp only [norm_mul]; rfl)
      _ ≤ ∑ b, μ * ‖w b‖ := Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_right (hM a b) (norm_nonneg _)
      _ = μ * S₁ := by rw [← Finset.mul_sum]
  have hsum : ∑ a, ‖(M *ᵥ w) a‖ ^ 2 ≤ (N * μ * Real.sqrt (∑ b, ‖w b‖ ^ 2)) ^ 2 := by
    have h0 : 0 ≤ ∑ b, ‖w b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    calc ∑ a, ‖(M *ᵥ w) a‖ ^ 2 ≤ ∑ _a : Site L, (μ * S₁) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hrow a) 2
      _ = N * (μ ^ 2 * S₁ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ N * (μ ^ 2 * (N * ∑ b, ‖w b‖ ^ 2)) := by gcongr
      _ = (N * μ * Real.sqrt (∑ b, ‖w b‖ ^ 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt h0]; ring
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  rw [Real.sqrt_le_left (by positivity)]
  exact hsum

/-- `z ↦ toLp p (g z)` is holomorphic and continuous when every coordinate of `g` is. -/
private theorem contact_toLp_holo (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : ℂ → Site L → ℂ)
    (hd : ∀ a, DifferentiableOn ℂ (fun z => g z a) {z | z.im < 0})
    (hc : ∀ a, ContinuousOn (fun z => g z a) {z | z.im ≤ 0}) :
    DifferentiableOn ℂ (fun z => (WithLp.toLp p (g z) : PiLp p fun _ : Site L => ℂ))
        {z | z.im < 0} ∧
      ContinuousOn (fun z => (WithLp.toLp p (g z) : PiLp p fun _ : Site L => ℂ))
        {z | z.im ≤ 0} := by
  set e := (PiLp.continuousLinearEquiv p ℂ (fun _ : Site L => ℂ)).symm
  have he : ∀ x, e x = WithLp.toLp p x := fun x => rfl
  refine ⟨?_, ?_⟩
  · have := (e : (Site L → ℂ) →L[ℂ] PiLp p fun _ : Site L => ℂ).comp_differentiableOn
      (differentiableOn_pi.2 hd)
    simpa [Function.comp_def, he] using this
  · have := e.continuous.comp_continuousOn (continuousOn_pi.2 hc)
    simpa [Function.comp_def, he] using this

/-- The transfer for a truncated `log ‖f‖` with threshold `t`: `‖f(−i)‖ ≤ t e^{DΛ}` when
`‖f‖ ≤ t` on the good real set and `‖f‖ ≤ t (2 + R)^D` on `Im z ≤ 0`. -/
private theorem contact_norm_transfer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (f : ℂ → F) (hfd : DifferentiableOn ℂ f {z | z.im < 0})
    (hfc : ContinuousOn f {z | z.im ≤ 0}) (t D R θ : ℝ) (ht : 0 < t) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hθ0 : 0 ≤ θ) (Bad : Set ℝ) (hBad : MeasurableSet Bad)
    (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hup : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ t * Real.exp (D * Real.log (2 + R)))
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad → ‖f x‖ ≤ t) :
    ‖f (-Complex.I)‖ ≤ t * Real.exp (D * (Real.log (2 + R) * θ + contact_tail R)) := by
  set u : ℂ → ℝ := fun z => Real.log (max ‖f z‖ (Real.exp (Real.log t))) with hu
  have hsub := subMeanAt_log_norm f hfd hfc (Real.log t)
  have hexp : Real.exp (Real.log t) = t := Real.exp_log ht
  have hpos : ∀ z, 0 < max ‖f z‖ (Real.exp (Real.log t)) :=
    fun z => lt_max_of_lt_right (Real.exp_pos _)
  have hcont : ContinuousOn u {z | z.im ≤ 0} :=
    ContinuousOn.log (hfc.norm.sup continuousOn_const) fun z _ => (hpos z).ne'
  have hℓ0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hE1 : 1 ≤ Real.exp (D * Real.log (2 + R)) := Real.one_le_exp (mul_nonneg hD hℓ0)
  have hT := contact_transfer u (Real.log t) (Real.log t) D 0 R θ Bad hBad hR hD le_rfl hθ0
    hcont (fun z _ => ?_) (fun z hz => ?_) hsub (fun x hx hxB => ?_) hθ
  · rw [add_zero] at hT
    simp only [hu, hexp] at hT
    have hmax : max ‖f (-Complex.I)‖ t ≤
        t * Real.exp (D * (Real.log (2 + R) * θ + contact_tail R)) := by
      have h := (Real.log_le_iff_le_exp (lt_max_of_lt_right ht)).1 hT
      rwa [Real.exp_add, hexp] at h
    exact (le_max_left _ _).trans hmax
  · rw [hu]
    calc Real.log t = Real.log (Real.exp (Real.log t)) := by rw [Real.log_exp]
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  · rw [hu, zero_mul, add_zero, hexp]
    have h1 : max ‖f z‖ t ≤ t * Real.exp (D * Real.log (2 + R)) :=
      max_le (hup z hz) (le_mul_of_one_le_right ht.le hE1)
    calc Real.log (max ‖f z‖ t) ≤ Real.log (t * Real.exp (D * Real.log (2 + R))) :=
          Real.log_le_log (lt_max_of_lt_right ht) h1
      _ = Real.log t + D * Real.log (2 + R) := by
          rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp]
  · change Real.log (max ‖f x‖ (Real.exp (Real.log t))) ≤ Real.log t
    rw [hexp, max_eq_right (hgood x hx hxB)]

/-- `K^n ≤ e^{n D₀ ℓ}` from `log K ≤ D₀ ℓ`. -/
private theorem contact_pow_le_exp (K D₀ ℓ : ℝ) (hK : 0 < K) (hKℓ : Real.log K ≤ D₀ * ℓ)
    (n : ℕ) : K ^ n ≤ Real.exp (n * D₀ * ℓ) := by
  rw [← Real.exp_log (pow_pos hK n), Real.log_pow]
  exact Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- The tail is nonnegative. -/
private theorem contact_tail_nonneg (R : ℝ) : 0 ≤ contact_tail R :=
  integral_nonneg fun x => Set.indicator_nonneg (fun x _ => Real.log_nonneg
    (by linarith [abs_nonneg x])) x

/-- The gap test `‖Q‖ ≤ q` at `z = −i`. -/
private theorem contact_gap (d : ℂ → RespData L) (β K D₀ R θ q' q τ : ℝ) (Bad : Set ℝ)
    (hβ : ∀ z, (d z).β = β) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hK1 : 1 ≤ K) (hKL : (L : ℝ) ≤ K)
    (hG : ∀ z : ℂ, z.im ≤ 0 → ∀ i j, ‖(d z).G i j‖ ≤ K)
    (hGd : ∀ i j, DifferentiableOn ℂ (fun z => (d z).G i j) {z | z.im < 0})
    (hGc : ∀ i j, ContinuousOn (fun z => (d z).G i j) {z | z.im ≤ 0})
    (hτ : 0 < τ) (hτK : 1 ≤ τ * K) (hq' : 0 ≤ q') (hq'τ : q' ≤ τ) (hD₀ : 0 ≤ D₀)
    (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad → OpNormLe (analyticQ (d x).G (d x).β) q')
    (hloss : τ * Real.exp (5 * D₀ * (Real.log (2 + R) * θ + contact_tail R)) ≤ q) :
    OpNormLe (analyticQ (d (-Complex.I)).G (d (-Complex.I)).β) q := by
  intro w
  set nw := Real.sqrt (∑ b, ‖w b‖ ^ 2) with hnw
  have hS0 : 0 ≤ ∑ b, ‖w b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hq0 : 0 ≤ q := le_trans (mul_nonneg hτ.le (Real.exp_pos _).le) hloss
  rcases (Real.sqrt_nonneg (∑ b, ‖w b‖ ^ 2)).eq_or_lt with hw | hw
  · have hS : ∑ b, ‖w b‖ ^ 2 = 0 := by
      rw [← Real.sqrt_eq_zero hS0]; exact hw.symm
    have hw0 : w = 0 := by
      funext b
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖w b‖).1 hS b
        (Finset.mem_univ b)
      simpa using this
    simp [hw0]
  set f : ℂ → EuclideanSpace ℂ (Site L) :=
    fun z => WithLp.toLp 2 (analyticQ (d z).G β *ᵥ w) with hf
  have hfn : ∀ z, ‖f z‖ = Real.sqrt (∑ a, ‖(analyticQ (d z).G β *ᵥ w) a‖ ^ 2) := by
    intro z; rw [hf, EuclideanSpace.norm_eq]
  have hco : ∀ a, (fun z => (analyticQ (d z).G β *ᵥ w) a) =
      fun z => ∑ b, (β : ℂ) * (d z).G a b ^ 2 * w b := fun a => rfl
  have hholo := contact_toLp_holo 2 (fun z => analyticQ (d z).G β *ᵥ w)
    (fun a => by
      rw [hco a]
      exact DifferentiableOn.fun_sum fun b _ =>
        ((differentiableOn_const _).mul ((hGd a b).pow 2)).mul (differentiableOn_const _))
    (fun a => by
      rw [hco a]
      exact continuousOn_finsetSum _ fun b _ =>
        (continuousOn_const.mul ((hGc a b).pow 2)).mul continuousOn_const)
  have hK0 : 0 < K := by linarith
  have hℓ0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hN : (Fintype.card (Site L) : ℝ) ≤ K ^ 2 := by
    rw [contact_card]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hKL 2
  have h := contact_norm_transfer f hholo.1 hholo.2 (τ * nw) (5 * D₀) R θ (mul_pos hτ hw)
    (by positivity) hR hθ0 Bad hBad hθ (fun z hz => ?_) (fun x hx hxB => ?_)
  · have h2 : ‖f (-Complex.I)‖ ≤ q * nw := by
      calc ‖f (-Complex.I)‖ ≤ τ * nw * Real.exp (5 * D₀ *
            (Real.log (2 + R) * θ + contact_tail R)) := h
        _ = (τ * Real.exp (5 * D₀ * (Real.log (2 + R) * θ + contact_tail R))) * nw := by ring
        _ ≤ q * nw := mul_le_mul_of_nonneg_right hloss hw.le
    rw [hfn, Real.sqrt_le_left (by positivity)] at h2
    rw [hβ]
    calc _ ≤ (q * nw) ^ 2 := h2
      _ = q ^ 2 * ∑ b, ‖w b‖ ^ 2 := by rw [mul_pow, hnw, Real.sq_sqrt hS0]
  · rw [hfn]
    have hQ : ∀ a b, ‖analyticQ (d z).G β a b‖ ≤ K ^ 2 := by
      intro a b
      simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hβ0]
      calc β * ‖(d z).G a b‖ ^ 2 ≤ 1 * K ^ 2 :=
            mul_le_mul hβ1 (pow_le_pow_left₀ (norm_nonneg _) (hG z hz a b) 2) (by positivity)
              zero_le_one
        _ = K ^ 2 := one_mul _
    calc _ ≤ (Fintype.card (Site L) : ℝ) * K ^ 2 * nw :=
          contact_mulVec_le _ _ (by positivity) hQ w
      _ ≤ K ^ 2 * K ^ 2 * nw := by gcongr
      _ ≤ τ * nw * K ^ 5 := by nlinarith [pow_pos hK0 4, mul_nonneg hw.le (pow_pos hK0 4).le]
      _ ≤ τ * nw * Real.exp (5 * D₀ * Real.log (2 + R)) := by
          gcongr
          have := contact_pow_le_exp K D₀ (Real.log (2 + R)) hK0 hKℓ 5
          simpa [mul_assoc] using this
  · rw [hfn]
    have := hgood x hx hxB w
    rw [hβ] at this
    calc _ ≤ Real.sqrt ((q' * nw) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [mul_pow, hnw, Real.sq_sqrt hS0]; exact this
      _ = q' * nw := Real.sqrt_sq (by positivity)
      _ ≤ τ * nw := mul_le_mul_of_nonneg_right hq'τ hw.le

/-- The field test `|ν| + 1/y ≤ 4 env` at `z = −i`. -/
private theorem contact_field (d : ℂ → RespData L) (K D₀ R θ env : ℝ) (Bad : Set ℝ)
    (hK1 : 1 ≤ K) (henv : 1 ≤ env)
    (hy : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 0 < (d z).y x)
    (hν : ∀ z : ℂ, z.im ≤ 0 → ∀ x, ‖(d z).ν x‖ ≤ K)
    (hyl : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 1 / (d z).y x ≤ K * (2 + ‖z‖) ^ 2)
    (hνd : ∀ x, DifferentiableOn ℂ (fun z => (d z).ν x) {z | z.im < 0})
    (hνc : ∀ x, ContinuousOn (fun z => (d z).ν x) {z | z.im ≤ 0})
    (hD₀ : 0 ≤ D₀) (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad →
      ∀ a, 0 < (d x).y a ∧ ‖(d x).ν a‖ + 1 / (d x).y a ≤ env)
    (hloss : Real.exp ((D₀ + 2) * (Real.log (2 + R) * θ + contact_tail R)) ≤ 2) :
    ∀ a, 0 < (d (-Complex.I)).y a ∧
      ‖(d (-Complex.I)).ν a‖ + 1 / (d (-Complex.I)).y a ≤ 4 * env := by
  intro a
  have hI : (-Complex.I).im ≤ 0 := by simp
  have hK0 : 0 < K := by linarith
  have hℓ0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hΛ : 0 ≤ Real.log (2 + R) * θ + contact_tail R :=
    add_nonneg (mul_nonneg hℓ0 hθ0) (contact_tail_nonneg R)
  have hloss1 : Real.exp (D₀ * (Real.log (2 + R) * θ + contact_tail R)) ≤ 2 :=
    le_trans (Real.exp_le_exp.2 (by nlinarith)) hloss
  have henv0 : 0 < env := by linarith
  refine ⟨hy _ hI a, ?_⟩
  -- the entry `|ν|`
  have h1 := contact_norm_transfer (fun z => (d z).ν a) (hνd a) (hνc a) env D₀ R θ henv0 hD₀
    hR hθ0 Bad hBad hθ (fun z hz => ?_) (fun x hx hxB => ?_)
  rotate_left
  · calc ‖(d z).ν a‖ ≤ K := hν z hz a
      _ ≤ Real.exp (D₀ * Real.log (2 + R)) := by
          have := contact_pow_le_exp K D₀ (Real.log (2 + R)) hK0 hKℓ 1
          simpa using this
      _ ≤ env * Real.exp (D₀ * Real.log (2 + R)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le henv
  · have := hgood x hx hxB a
    have hp : 0 ≤ 1 / (d x).y a := (one_div_pos.2 this.1).le
    linarith [this.2]
  -- the reciprocal `1/y`
  set u : ℂ → ℝ := fun z => -Real.log ((d z).ν a).im with hu
  have hsub := subMeanAt_neg_log_im (fun z => (d z).ν a) (hνd a) (hνc a) (fun z hz => hy z hz a)
  have hcont : ContinuousOn u {z | z.im ≤ 0} :=
    ((Complex.continuous_im.comp_continuousOn (hνc a)).log fun z hz => (hy z hz a).ne').neg
  have hlenv : 0 ≤ Real.log env := Real.log_nonneg henv
  have h2 := contact_transfer u (Real.log env) (-Real.log K) D₀ 2 R θ Bad hBad hR hD₀
    zero_le_two hθ0 hcont (fun z hz => ?_) (fun z hz => ?_) hsub (fun x hx hxB => ?_) hθ
  rotate_left
  · have hyz := hy z hz a
    have : ((d z).ν a).im ≤ K := (Complex.im_le_norm _).trans (hν z hz a)
    simp only [hu, neg_le_neg_iff]
    exact Real.log_le_log hyz this
  · have hyz := hy z hz a
    have h3 := hyl z hz a
    have h2z : 0 < 2 + ‖z‖ := by linarith [norm_nonneg z]
    simp only [hu]
    have : -Real.log ((d z).ν a).im = Real.log (1 / (d z).y a) := by
      rw [one_div, Real.log_inv]; rfl
    rw [this]
    calc Real.log (1 / (d z).y a) ≤ Real.log (K * (2 + ‖z‖) ^ 2) :=
          Real.log_le_log (one_div_pos.2 hyz) h3
      _ = Real.log K + 2 * Real.log (2 + ‖z‖) := by
          rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ Real.log env + D₀ * Real.log (2 + R) + 2 * Real.log (2 + ‖z‖) := by linarith
  · obtain ⟨hpos, hle⟩ := hgood x hx hxB a
    have hp : 0 ≤ ‖(d x).ν a‖ := norm_nonneg _
    have h3 : ((d x).ν a).im⁻¹ ≤ env := by
      have : 1 / (d x).y a ≤ env := by linarith
      simpa [RespData.y, one_div] using this
    change -Real.log ((d x).ν a).im ≤ Real.log env
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hpos) h3
  · -- combine
    have hy1 := hy _ hI a
    have hb1 : ‖(d (-Complex.I)).ν a‖ ≤ 2 * env := by
      calc _ ≤ env * Real.exp (D₀ * (Real.log (2 + R) * θ + contact_tail R)) := h1
        _ ≤ env * 2 := mul_le_mul_of_nonneg_left hloss1 henv0.le
        _ = 2 * env := by ring
    have hb2 : 1 / (d (-Complex.I)).y a ≤ 2 * env := by
      have h3 : Real.log (1 / (d (-Complex.I)).y a) ≤
          Real.log env + (D₀ + 2) * (Real.log (2 + R) * θ + contact_tail R) := by
        rw [one_div, Real.log_inv]; exact h2
      rw [Real.log_le_iff_le_exp (one_div_pos.2 hy1), Real.exp_add, Real.exp_log henv0] at h3
      calc _ ≤ _ := h3
        _ ≤ env * 2 := mul_le_mul_of_nonneg_left hloss henv0.le
        _ = 2 * env := by ring
    linarith

/-- The cell test `√h ‖1_U ν‖₂ ≤ 2C₀` at `z = −i`. -/
private theorem contact_cell (d : ℂ → RespData L) (m β K D₀ R θ C₀ : ℝ) (Bad : Set ℝ)
    (Gr : CellGrid L) (hm : ∀ z, (d z).m = m) (hβ : ∀ z, (d z).β = β) (hm0 : 0 < m)
    (hβ0 : 0 ≤ β) (hh1 : β / m ≤ 1) (hK1 : 1 ≤ K) (hKL : (L : ℝ) ≤ K) (hC₀ : 0 < C₀)
    (hC₀K : 1 ≤ C₀ * K)
    (hν : ∀ z : ℂ, z.im ≤ 0 → ∀ x, ‖(d z).ν x‖ ≤ K)
    (hνd : ∀ x, DifferentiableOn ℂ (fun z => (d z).ν x) {z | z.im < 0})
    (hνc : ∀ x, ContinuousOn (fun z => (d z).ν x) {z | z.im ≤ 0})
    (hD₀ : 0 ≤ D₀) (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad →
      ∀ I, Real.sqrt (d x).h * Real.sqrt (∑ a ∈ cellSet Gr I, ‖(d x).ν a‖ ^ 2) ≤ C₀)
    (hloss : Real.exp (3 * D₀ * (Real.log (2 + R) * θ + contact_tail R)) ≤ 2) :
    ∀ I, Real.sqrt (d (-Complex.I)).h *
      Real.sqrt (∑ a ∈ cellSet Gr I, ‖(d (-Complex.I)).ν a‖ ^ 2) ≤ 2 * C₀ := by
  intro I
  set U := cellSet Gr I
  have hh : ∀ z, (d z).h = β / m := fun z => by rw [RespData.h, hm, hβ]
  have hh0 : 0 ≤ β / m := div_nonneg hβ0 hm0.le
  set c : ℂ := ((Real.sqrt (β / m) : ℝ) : ℂ)
  set g : ℂ → Site L → ℂ := fun z a => if a ∈ U then c * (d z).ν a else 0 with hg
  have hgn : ∀ z, Real.sqrt (∑ a, ‖g z a‖ ^ 2) =
      Real.sqrt (d z).h * Real.sqrt (∑ a ∈ U, ‖(d z).ν a‖ ^ 2) := by
    intro z
    have e : ∑ a, ‖g z a‖ ^ 2 = (β / m) * ∑ a ∈ U, ‖(d z).ν a‖ ^ 2 := by
      simp only [hg, apply_ite (fun w : ℂ => ‖w‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hh0]
    rw [e, Real.sqrt_mul hh0, hh]
  have hholo := contact_toLp_holo 2 g
    (fun a => by
      by_cases ha : a ∈ U
      · simp only [hg, ha, ite_true]; exact (differentiableOn_const _).mul (hνd a)
      · simp only [hg, ha, ite_false]; exact differentiableOn_const _)
    (fun a => by
      by_cases ha : a ∈ U
      · simp only [hg, ha, ite_true]; exact continuousOn_const.mul (hνc a)
      · simp only [hg, ha, ite_false]; exact continuousOn_const)
  set f : ℂ → EuclideanSpace ℂ (Site L) := fun z => WithLp.toLp 2 (g z) with hf
  have hfn : ∀ z, ‖f z‖ = Real.sqrt (d z).h * Real.sqrt (∑ a ∈ U, ‖(d z).ν a‖ ^ 2) := by
    intro z; rw [hf, EuclideanSpace.norm_eq, ← hgn z]
  have hK0 : 0 < K := by linarith
  have hN : (Fintype.card (Site L) : ℝ) ≤ K ^ 2 := by
    rw [contact_card]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hKL 2
  have h := contact_norm_transfer f hholo.1 hholo.2 C₀ (3 * D₀) R θ hC₀ (by positivity) hR hθ0
    Bad hBad hθ (fun z hz => ?_) (fun x hx hxB => ?_)
  · rw [hfn] at h
    calc _ ≤ _ := h
      _ ≤ C₀ * 2 := mul_le_mul_of_nonneg_left hloss hC₀.le
      _ = 2 * C₀ := by ring
  · rw [hfn, hh]
    have hs1 : Real.sqrt (β / m) ≤ 1 := Real.sqrt_le_one.2 hh1
    have hs2 : Real.sqrt (∑ a ∈ U, ‖(d z).ν a‖ ^ 2) ≤ K ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc ∑ a ∈ U, ‖(d z).ν a‖ ^ 2 ≤ ∑ _a : Site L, K ^ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
              fun a _ _ => sq_nonneg _).trans
              (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hν z hz a) 2)
        _ = (Fintype.card (Site L) : ℝ) * K ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ K ^ 2 * K ^ 2 := by gcongr
        _ = (K ^ 2) ^ 2 := by ring
    have hE := contact_pow_le_exp K D₀ (Real.log (2 + R)) hK0 hKℓ 3
    calc Real.sqrt (β / m) * Real.sqrt (∑ a ∈ U, ‖(d z).ν a‖ ^ 2) ≤ 1 * K ^ 2 :=
          mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) zero_le_one
      _ ≤ C₀ * K ^ 3 := by nlinarith [pow_pos hK0 2]
      _ ≤ C₀ * Real.exp (3 * D₀ * Real.log (2 + R)) := by
          gcongr; simpa [mul_assoc] using hE
  · rw [hfn]; exact hgood x hx hxB I

end Det

section DetJ

variable {L : ℕ} [NeZero L]

/-- `1 ≤ 4` in `ℝ≥0∞`, for the `ℓ⁴` norm. -/
private theorem contact_fact_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] contact_fact_four

/-- The torus distance is at most the side. -/
private theorem contact_dist_le (a b : Site L) : (torusDist a b : ℝ) ≤ L := by
  have h1 : cyclicDist a.1 b.1 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  have h2 : cyclicDist a.2 b.2 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  exact_mod_cast max_le h1 h2

/-- The `ℓ⁴` norm: `‖toLp 4 v‖⁴ = ∑ |v_a|⁴`. -/
private theorem contact_lp4 (v : Site L → ℂ) :
    ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ ^ 4 = ∑ a, ‖v a‖ ^ 4 := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [h4]
  have hS : 0 ≤ ∑ a, ‖v a‖ ^ (4 : ℝ) := Finset.sum_nonneg fun a _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖toLp 4 v‖ ≤ N μ` when every coordinate is at most `μ`. -/
private theorem contact_lp4_le (v : Site L → ℂ) (μ : ℝ) (hμ : 0 ≤ μ) (hv : ∀ a, ‖v a‖ ≤ μ) :
    ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ ≤ (Fintype.card (Site L) : ℝ) * μ := by
  have hN1 : (1 : ℝ) ≤ Fintype.card (Site L) := by
    exact_mod_cast Fintype.card_pos
  have h := contact_lp4 v
  have h2 : ∑ a, ‖v a‖ ^ 4 ≤ ((Fintype.card (Site L) : ℝ) * μ) ^ 4 := by
    calc ∑ a, ‖v a‖ ^ 4 ≤ ∑ _a : Site L, μ ^ 4 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hv a) 4
      _ = (Fintype.card (Site L) : ℝ) * μ ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card (Site L) : ℝ) ^ 4 * μ ^ 4 := by
          gcongr
          calc (Fintype.card (Site L) : ℝ) = (Fintype.card (Site L) : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ hN1 (by norm_num)
      _ = _ := by ring
  rw [← h] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 h2

/-- The summand of `J_k` in terms of `G`: `c_b ρ^{2k} D_ab² = (βm/y_a²) ρ^{2k} |G_ab|⁴`. -/
private theorem contact_J_term (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (a b : Site L) (k : ℕ) :
    d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 =
      d.β * d.m / d.y a ^ 2 * (d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) := by
  have hya := hy a
  have hyb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le, Real.sq_sqrt hyb.le]
    ring
  simp only [RespData.D, RespData.mass, RespData.h, hC]
  field_simp

/-- `J_k ≥ 0` when `h ≥ 0`. -/
private theorem contact_J_nonneg (d : RespData L) (hh : 0 ≤ d.h) (k : ℕ) : 0 ≤ d.J k := by
  unfold RespData.J
  refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
  refine mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
  · exact mul_nonneg hh (sq_nonneg _)
  · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _

/-- One summand of the supremum is at most `J_k`. -/
private theorem contact_le_J (d : RespData L) (k : ℕ) (a : Site L) :
    ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 ≤ d.J k := by
  unfold RespData.J
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- The moment `J_{2e}` at `z = −i` is at most `2C_n` when it is at most `C_n` on the good real
set. -/
private theorem contact_J_one (d : ℂ → RespData L) (m β K D₀ R θ env Cn : ℝ) (e : ℕ)
    (Bad : Set ℝ) (hm : ∀ z, (d z).m = m) (hβ : ∀ z, (d z).β = β) (hm0 : 0 < m)
    (hβ0 : 0 < β) (hβm : β * m ≤ 1) (hh1 : β / m ≤ 1) (hK1 : 1 ≤ K) (hKL : (L : ℝ) ≤ K)
    (hCn : 0 < Cn) (hCnK : 1 ≤ Cn * K) (henv : 1 ≤ env)
    (hy : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 0 < (d z).y x)
    (hG : ∀ z : ℂ, z.im ≤ 0 → ∀ i j, ‖(d z).G i j‖ ≤ K)
    (hν : ∀ z : ℂ, z.im ≤ 0 → ∀ x, ‖(d z).ν x‖ ≤ K)
    (hyl : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 1 / (d z).y x ≤ K * (2 + ‖z‖) ^ 2)
    (hGd : ∀ i j, DifferentiableOn ℂ (fun z => (d z).G i j) {z | z.im < 0})
    (hGc : ∀ i j, ContinuousOn (fun z => (d z).G i j) {z | z.im ≤ 0})
    (hνd : ∀ x, DifferentiableOn ℂ (fun z => (d z).ν x) {z | z.im < 0})
    (hνc : ∀ x, ContinuousOn (fun z => (d z).ν x) {z | z.im ≤ 0})
    (hD₀ : 0 ≤ D₀) (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad →
      (∀ a, 0 < (d x).y a ∧ ‖(d x).ν a‖ + 1 / (d x).y a ≤ env) ∧ (d x).J (2 * e) ≤ Cn)
    (hloss : Real.exp (((4 * e + 15) * D₀ + 4) * (Real.log (2 + R) * θ + contact_tail R)) ≤ 2) :
    (d (-Complex.I)).J (2 * e) ≤ 2 * Cn := by
  have hI : (-Complex.I).im ≤ 0 := by simp
  have hK0 : 0 < K := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hβm0 : 0 < β * m := mul_pos hβ0 hm0
  have hlβm : Real.log (β * m) ≤ 0 := Real.log_nonpos hβm0.le hβm
  have hlCn : -Real.log Cn ≤ Real.log K := by
    have := Real.log_nonneg hCnK
    rw [Real.log_mul hCn.ne' hK0.ne'] at this; linarith
  have hlenv : 0 ≤ Real.log env := Real.log_nonneg henv
  have hh : ∀ z, (d z).h = β / m := fun z => by rw [RespData.h, hm, hβ]
  have hh0 : 0 ≤ β / m := div_nonneg hβ0.le hm0.le
  have hs1 : Real.sqrt (β / m) ≤ 1 := Real.sqrt_le_one.2 hh1
  unfold RespData.J
  refine ciSup_le fun a => ?_
  set ρ₀ : Site L → ℝ := fun b => (torusDist a b : ℝ) * Real.sqrt (β / m) with hρ₀
  have hρ : ∀ z b, (d z).rho a b = ρ₀ b := fun z b => by rw [RespData.rho, hh]
  have hρ0 : ∀ b, 0 ≤ ρ₀ b := fun b => by positivity
  have hρK : ∀ b, ρ₀ b ≤ K := fun b =>
    calc ρ₀ b ≤ (L : ℝ) * 1 := mul_le_mul (contact_dist_le a b) hs1 (Real.sqrt_nonneg _)
          (Nat.cast_nonneg _)
      _ ≤ K := by rw [mul_one]; exact hKL
  set g : ℂ → Site L → ℂ := fun z b => ((ρ₀ b ^ e : ℝ) : ℂ) * (d z).G a b with hg
  set f : ℂ → PiLp 4 (fun _ : Site L => ℂ) := fun z => WithLp.toLp 4 (g z) with hf
  have hholo := contact_toLp_holo 4 g (fun b => (differentiableOn_const _).mul (hGd a b))
    (fun b => continuousOn_const.mul (hGc a b))
  -- the summand in terms of `‖f‖`
  have hterm : ∀ z : ℂ, z.im ≤ 0 → ∑ b, (d z).mass b * (d z).rho a b ^ (2 * (2 * e)) *
      (d z).D a b ^ 2 = β * m / (d z).y a ^ 2 * ‖f z‖ ^ 4 := by
    intro z hz
    have hdm : 0 < (d z).m := by rw [hm]; exact hm0
    have hdβ : 0 < (d z).β := by rw [hβ]; exact hβ0
    simp only [contact_J_term (d z) hdm hdβ (hy z hz), hf, contact_lp4, ← Finset.mul_sum, hm, hβ]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hρ, hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hρ0 b) e)]
    ring
  have hfK : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ K ^ (e + 3) := by
    intro z hz
    have hN : (Fintype.card (Site L) : ℝ) ≤ K ^ 2 := by
      rw [contact_card]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hKL 2
    calc ‖f z‖ ≤ (Fintype.card (Site L) : ℝ) * K ^ (e + 1) :=
          contact_lp4_le (g z) (K ^ (e + 1)) (by positivity) fun b => by
            rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hρ0 b) e),
              pow_succ]
            exact mul_le_mul (pow_le_pow_left₀ (hρ0 b) (hρK b) e) (hG z hz a b) (norm_nonneg _)
              (by positivity)
      _ ≤ K ^ 2 * K ^ (e + 1) := by gcongr
      _ = K ^ (e + 3) := by ring
  set c : ℝ := Real.log Cn - Real.log (β * m) with hc
  set lam : ℝ := (Real.log Cn - Real.log (β * m) - 2 * Real.log env) / 4 with hlam
  set A : ℂ → ℝ := fun z => Real.log (max ‖f z‖ (Real.exp lam)) with hA
  set Bf : ℂ → ℝ := fun z => -Real.log ((d z).ν a).im with hBf
  set u : ℂ → ℝ := fun z => 4 * A z + 2 * Bf z with hu
  have hAs := subMeanAt_log_norm f hholo.1 hholo.2 lam
  have hBs := subMeanAt_neg_log_im (fun z => (d z).ν a) (hνd a) (hνc a)
    (fun z hz => hy z hz a)
  have husub : SubMeanAt u := by
    have e1 : u = ((A + A) + (A + A)) + (Bf + Bf) := by
      funext z; simp only [hu, Pi.add_apply]; ring
    rw [e1]
    exact subMeanAt_add (subMeanAt_add (subMeanAt_add hAs hAs) (subMeanAt_add hAs hAs))
      (subMeanAt_add hBs hBs)
  have hpos : ∀ z, 0 < max ‖f z‖ (Real.exp lam) := fun z => lt_max_of_lt_right (Real.exp_pos _)
  have hAc : ContinuousOn A {z | z.im ≤ 0} :=
    ContinuousOn.log (hholo.2.norm.sup continuousOn_const) fun z _ => (hpos z).ne'
  have hBc : ContinuousOn Bf {z | z.im ≤ 0} :=
    ((Complex.continuous_im.comp_continuousOn (hνc a)).log fun z hz => (hy z hz a).ne').neg
  have hucont : ContinuousOn u {z | z.im ≤ 0} :=
    (continuousOn_const.mul hAc).add (continuousOn_const.mul hBc)
  have hAlow : ∀ z, lam ≤ A z := fun z => by
    calc lam = Real.log (Real.exp lam) := (Real.log_exp lam).symm
      _ ≤ A z := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hBlow : ∀ z : ℂ, z.im ≤ 0 → -Real.log K ≤ Bf z := fun z hz => by
    have : ((d z).ν a).im ≤ K := (Complex.im_le_norm _).trans (hν z hz a)
    simp only [hBf, neg_le_neg_iff]
    exact Real.log_le_log (hy z hz a) this
  have hBup : ∀ z : ℂ, z.im ≤ 0 → Bf z ≤ Real.log K + 2 * Real.log (2 + ‖z‖) := by
    intro z hz
    have hyz := hy z hz a
    have h2z : 0 < 2 + ‖z‖ := by linarith [norm_nonneg z]
    have e1 : Bf z = Real.log (1 / (d z).y a) := by
      simp only [hBf]; rw [one_div, Real.log_inv]; rfl
    rw [e1]
    calc Real.log (1 / (d z).y a) ≤ Real.log (K * (2 + ‖z‖) ^ 2) :=
          Real.log_le_log (one_div_pos.2 hyz) (hyl z hz a)
      _ = Real.log K + 2 * Real.log (2 + ‖z‖) := by
          rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hAup : ∀ z : ℂ, z.im ≤ 0 → A z ≤ max ((e + 3) * Real.log K) lam := by
    intro z hz
    rcases le_total ‖f z‖ (Real.exp lam) with h | h
    · simp only [hA, max_eq_right h, Real.log_exp]; exact le_max_right _ _
    · have hf0 : 0 < ‖f z‖ := lt_of_lt_of_le (Real.exp_pos _) h
      simp only [hA, max_eq_left h]
      refine le_max_of_le_left ?_
      calc Real.log ‖f z‖ ≤ Real.log (K ^ (e + 3)) := Real.log_le_log hf0 (hfK z hz)
        _ = (e + 3) * Real.log K := by rw [Real.log_pow]; push_cast; ring
  have hT := contact_transfer u c (4 * lam - 2 * Real.log K) ((4 * e + 15) * D₀) 4 R θ Bad hBad
    hR (by positivity) (by norm_num) hθ0 hucont (fun z hz => ?_) (fun z hz => ?_) husub
    (fun x hx hxB => ?_) hθ
  rotate_left
  · simp only [hu]; linarith [hAlow z, hBlow z hz]
  · simp only [hu]
    have h1 := hAup z hz
    have h2 := hBup z hz
    have hlz : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have hk : Real.log K * (4 * e + 15) ≤ D₀ * Real.log (2 + R) * (4 * e + 15) :=
      mul_le_mul_of_nonneg_right hKℓ (by positivity)
    rcases le_total ((e + 3) * Real.log K) lam with h3 | h3
    · rw [max_eq_right h3] at h1
      have : 4 * lam - c = -2 * Real.log env := by rw [hlam, hc]; ring
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e) hlK]
    · rw [max_eq_left h3] at h1
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e) hlK]
  · obtain ⟨hfld, hJx⟩ := hgood x hx hxB
    have hyx := (hfld a).1
    have hxim : ((x : ℂ)).im ≤ 0 := by simp
    have hBx : Bf x ≤ Real.log env := by
      have h3 : ((d x).ν a).im⁻¹ ≤ env := by
        have : 1 / (d x).y a ≤ env := by linarith [(hfld a).2, norm_nonneg ((d x).ν a)]
        simpa [RespData.y, one_div] using this
      change -Real.log ((d x).ν a).im ≤ Real.log env
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.2 hyx) h3
    have htx : β * m / (d x).y a ^ 2 * ‖f x‖ ^ 4 ≤ Cn := by
      rw [← hterm x hxim]
      exact (contact_le_J (d x) (2 * e) a).trans hJx
    rcases le_total ‖f x‖ (Real.exp lam) with h | h
    · simp only [hu, hA, max_eq_right h, Real.log_exp]
      have : 4 * lam + 2 * Real.log env = c := by rw [hlam, hc]; ring
      linarith
    · have hf0 : 0 < ‖f x‖ := lt_of_lt_of_le (Real.exp_pos _) h
      simp only [hu, hA, max_eq_left h]
      have hl := Real.log_le_log (by positivity) htx
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div hβm0.ne' (by positivity),
        Real.log_pow, Real.log_pow] at hl
      simp only [hBf]
      change 4 * Real.log ‖f x‖ + 2 * -Real.log ((d x).y a) ≤ c
      push_cast at hl
      rw [hc]; linarith
  · -- conclusion at `−i`
    have hε : Real.exp (((4 * e + 15) * D₀ + 4) *
        (Real.log (2 + R) * θ + contact_tail R)) ≤ 2 := hloss
    rw [hterm _ hI]
    have hyI := hy _ hI a
    rcases (norm_nonneg (f (-Complex.I))).eq_or_lt with h0 | h0
    · rw [← h0]; simp; linarith
    · have hAf : Real.log ‖f (-Complex.I)‖ ≤ A (-Complex.I) :=
        Real.log_le_log h0 (le_max_left _ _)
      have hlog : Real.log (β * m / (d (-Complex.I)).y a ^ 2 * ‖f (-Complex.I)‖ ^ 4) ≤
          Real.log Cn + ((4 * e + 15) * D₀ + 4) * (Real.log (2 + R) * θ + contact_tail R) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_div hβm0.ne' (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        have : -Real.log ((d (-Complex.I)).y a) = Bf (-Complex.I) := rfl
        simp only [hu] at hT
        rw [hc] at hT
        linarith
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log hCn] at hlog
      calc _ ≤ _ := hlog
        _ ≤ Cn * 2 := mul_le_mul_of_nonneg_left hε hCn.le
        _ = 2 * Cn := by ring

end DetJ

section DetCW

variable {L : ℕ} [NeZero L]

attribute [local instance] contact_fact_four

/-- `wNorm` depends only on the moduli of the coordinates. -/
private theorem contact_wNorm_congr (p : ℝ) (c : Site L → ℝ) (v w : Site L → ℂ)
    (h : ∀ a, ‖v a‖ = ‖w a‖) : wNorm p c v = wNorm p c w := by
  unfold wNorm
  simp only [h]

/-- `‖v‖_{4,h} = h^{−1/4} ‖v‖₄` for a constant weight `h > 0`. -/
private theorem contact_wNorm4 (h : ℝ) (hh : 0 < h) (v : Site L → ℂ) :
    wNorm 4 (fun _ => h) v =
      h ^ (-(1 / 4 : ℝ)) * ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [h4]
  unfold wNorm
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hh.le _)
    (Finset.sum_nonneg fun a _ => by positivity), ← Real.rpow_mul hh.le]
  norm_num

/-- `h^{1/4} |w_b| ≤ ‖w‖_{4/3,h}`. -/
private theorem contact_wNorm43_ge (h : ℝ) (hh : 0 < h) (w : Site L → ℂ) (b : Site L) :
    h ^ (1 / 4 : ℝ) * ‖w b‖ ≤ wNorm (4 / 3) (fun _ => h) w := by
  unfold wNorm
  have e1 : (1 : ℝ) - 4 / 3 / 2 = 1 / 3 := by norm_num
  have e2 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  rw [e1, e2]
  have hsum : h ^ (1 / 3 : ℝ) * ‖w b‖ ^ (4 / 3 : ℝ) ≤
      ∑ a, h ^ (1 / 3 : ℝ) * ‖w a‖ ^ (4 / 3 : ℝ) :=
    Finset.single_le_sum (f := fun a => h ^ (1 / 3 : ℝ) * ‖w a‖ ^ (4 / 3 : ℝ))
      (fun a _ => by positivity) (Finset.mem_univ b)
  calc h ^ (1 / 4 : ℝ) * ‖w b‖ = (h ^ (1 / 3 : ℝ) * ‖w b‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsum (by norm_num)

/-- With `G` symmetric, `|(C^* v)_a| = |(C v̄)_a|`. -/
private theorem contact_CH (d : RespData L) (hsym : ∀ i j, d.G i j = d.G j i)
    (v : Site L → ℂ) (a : Site L) : ‖(d.Cᴴ *ᵥ v) a‖ = ‖(d.C *ᵥ star v) a‖ := by
  have hC : ∀ i j, d.C i j = d.C j i := by
    intro i j; simp only [RespData.C, of_apply, hsym i j]; ring
  have e : (d.Cᴴ *ᵥ v) a = star ((d.C *ᵥ star v) a) := by
    simp only [mulVec, dotProduct, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    exact Finset.sum_congr rfl fun b _ => by rw [hC b a]
  rw [e, norm_star]

omit [NeZero L] in
/-- Restriction commutes with conjugation. -/
private theorem contact_restrict_star (U : Finset (Site L)) (x : Site L → ℂ) :
    restrictTo U (star x) = star (restrictTo U x) := by
  funext a
  simp only [restrictTo, Pi.star_apply]
  split_ifs <;> simp

/-- The fixed-norm form of `CellWeighted` at `z = −i`: for `w` supported on the cell,
`‖[W]βG(−i)w‖_{4,h} ≤ 2C ‖w‖_{4/3,h}` when the cell test holds on the good real set. -/
private theorem contact_cw_fixed (d : ℂ → RespData L) (m β K D₀ R θ Cn : ℝ) (nO : ℕ)
    (Bad : Set ℝ) (Gr : CellGrid L) (I : Fin Gr.k₁ × Fin Gr.k₂)
    (hm : ∀ z, (d z).m = m) (hβ : ∀ z, (d z).β = β) (hm0 : 0 < m) (hβ0 : 0 < β)
    (hβm : β * m ≤ 1) (hh1 : β / m ≤ 1) (hK2 : 2 ≤ K) (hKL : (L : ℝ) ≤ K) (hCn : 0 < Cn)
    (hCnK : 1 ≤ Cn * K)
    (hy : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 0 < (d z).y x)
    (hG : ∀ z : ℂ, z.im ≤ 0 → ∀ i j, ‖(d z).G i j‖ ≤ K)
    (hGd : ∀ i j, DifferentiableOn ℂ (fun z => (d z).G i j) {z | z.im < 0})
    (hGc : ∀ i j, ContinuousOn (fun z => (d z).G i j) {z | z.im ≤ 0})
    (hD₀ : 0 ≤ D₀) (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad → CellWeighted (d x) nO Cn Gr)
    (hloss : Real.exp ((2 * nO + 6) * D₀ * (Real.log (2 + R) * θ + contact_tail R)) ≤ 2)
    (w : Site L → ℂ) (hw : restrictTo (cellSet Gr I) w = w) :
    wNorm 4 (fun _ => β / m) (fun a => (((1 + rhoSet (d (-Complex.I)) (cellSet Gr I) a) ^ nO :
        ℝ) : ℂ) * (((β : ℂ) • (d (-Complex.I)).G) *ᵥ w) a) ≤
      2 * Cn * wNorm (4 / 3) (fun _ => β / m) w := by
  set U := cellSet Gr I with hU
  set h₀ := β / m with hh₀
  have hh0 : 0 < h₀ := div_pos hβ0 hm0
  have hh : ∀ z, (d z).h = h₀ := fun z => by rw [RespData.h, hm, hβ]
  have hrho : ∀ z, (d z).rho = (d (-Complex.I)).rho := fun z => by
    funext a b; simp only [RespData.rho, hh]
  have hrs : ∀ z, rhoSet (d z) U = rhoSet (d (-Complex.I)) U := fun z => by
    funext a; simp only [rhoSet, hrho z]
  set W : Site L → ℝ := fun a => (1 + rhoSet (d (-Complex.I)) U a) ^ nO with hW
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hs1 : Real.sqrt h₀ ≤ 1 := Real.sqrt_le_one.2 hh1
  -- bounds on the weight
  have hrhoK : ∀ a b, (d (-Complex.I)).rho a b ≤ K := fun a b => by
    rw [RespData.rho, hh]
    calc (torusDist a b : ℝ) * Real.sqrt h₀ ≤ (L : ℝ) * 1 :=
          mul_le_mul (contact_dist_le a b) hs1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ K := by rw [mul_one]; exact hKL
  have hrs0 : ∀ a, 0 ≤ rhoSet (d (-Complex.I)) U a := fun a => by
    unfold rhoSet
    split_ifs with hne
    · obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_eq_inf' hne ((d (-Complex.I)).rho a)
      rw [hb', RespData.rho]; positivity
    · exact le_rfl
  have hrsK : ∀ a, rhoSet (d (-Complex.I)) U a ≤ K := fun a => by
    unfold rhoSet
    split_ifs with hne
    · obtain ⟨b, hb⟩ := hne
      exact (Finset.inf'_le _ hb).trans (hrhoK a b)
    · linarith
  have hW0 : ∀ a, 0 ≤ W a := fun a => pow_nonneg (by linarith [hrs0 a]) _
  have hWK : ∀ a, W a ≤ K ^ (2 * nO) := fun a => by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith [hrs0 a]) (by nlinarith [hrsK a]) nO
  -- the case `w = 0`
  by_cases hw0 : w = 0
  · subst hw0
    have : wNorm 4 (fun _ => h₀) (fun a => ((W a : ℝ) : ℂ) *
        (((β : ℂ) • (d (-Complex.I)).G) *ᵥ (0 : Site L → ℂ)) a) = 0 := by
      unfold wNorm
      simp only [mulVec_zero, Pi.zero_apply, mul_zero, norm_zero]
      rw [Real.zero_rpow (by norm_num)]
      simp
    rw [this]
    unfold wNorm
    positivity
  obtain ⟨b₀, hb₀⟩ : ∃ b, w b ≠ 0 := by
    by_contra hc; push Not at hc; exact hw0 (funext hc)
  obtain ⟨bs, hbs⟩ := Finite.exists_max fun b => ‖w b‖
  have hws : 0 < ‖w bs‖ := lt_of_lt_of_le (norm_pos_iff.2 hb₀) (hbs b₀)
  set Ψ := wNorm (4 / 3) (fun _ => h₀) w with hΨ
  have hΨlow := contact_wNorm43_ge h₀ hh0 w bs
  have hΨ0 : 0 < Ψ := lt_of_lt_of_le (by positivity) hΨlow
  set t : ℝ := Cn * h₀ ^ (1 / 4 : ℝ) * Ψ with ht
  have ht0 : 0 < t := by positivity
  set g : ℂ → Site L → ℂ := fun z a => ((W a : ℝ) : ℂ) * (((β : ℂ) • (d z).G) *ᵥ w) a with hg
  have hholo := contact_toLp_holo 4 g
    (fun a => by
      simp only [hg, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      exact (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun b _ =>
        ((differentiableOn_const _).mul (hGd a b)).mul (differentiableOn_const _)))
    (fun a => by
      simp only [hg, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun b _ =>
        (continuousOn_const.mul (hGc a b)).mul continuousOn_const))
  set f : ℂ → PiLp 4 (fun _ : Site L => ℂ) := fun z => WithLp.toLp 4 (g z) with hf
  have hN : (Fintype.card (Site L) : ℝ) ≤ K ^ 2 := by
    rw [contact_card]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hKL 2
  have hβs : β ≤ Real.sqrt h₀ := by
    rw [Real.le_sqrt hβ0.le hh0.le, hh₀, le_div_iff₀ hm0]; nlinarith
  have hsq : Real.sqrt h₀ = h₀ ^ (1 / 4 : ℝ) * h₀ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh0]; norm_num
  have h := contact_norm_transfer f hholo.1 hholo.2 t ((2 * nO + 6) * D₀) R θ ht0
    (by positivity) hR hθ0 Bad hBad hθ (fun z hz => ?_) (fun x hx hxB => ?_)
  · rw [contact_wNorm4 h₀ hh0]
    have h2 : ‖f (-Complex.I)‖ ≤ 2 * t := by
      calc _ ≤ _ := h
        _ ≤ t * 2 := mul_le_mul_of_nonneg_left hloss ht0.le
        _ = 2 * t := by ring
    have hq : h₀ ^ (-(1 / 4 : ℝ)) * h₀ ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hh0]; norm_num
    calc h₀ ^ (-(1 / 4 : ℝ)) * ‖f (-Complex.I)‖ ≤ h₀ ^ (-(1 / 4 : ℝ)) * (2 * t) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Cn * Ψ * (h₀ ^ (-(1 / 4 : ℝ)) * h₀ ^ (1 / 4 : ℝ)) := by rw [ht]; ring
      _ = 2 * Cn * Ψ := by rw [hq, mul_one]
  · -- the envelope
    have hrow : ∀ a, ‖g z a‖ ≤ K ^ (2 * nO) * (β * ((Fintype.card (Site L) : ℝ) * K *
        ‖w bs‖)) := by
      intro a
      rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 a)]
      refine mul_le_mul (hWK a) ?_ (norm_nonneg _) (by positivity)
      calc ‖(((β : ℂ) • (d z).G) *ᵥ w) a‖ = ‖∑ b, (β : ℂ) * (d z).G a b * w b‖ := by
            simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        _ ≤ ∑ b, β * K * ‖w bs‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hG z hz a b) hβ0.le) (hbs b)
              (norm_nonneg _) (by positivity))
        _ = β * ((Fintype.card (Site L) : ℝ) * K * ‖w bs‖) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h1 := contact_lp4_le (g z) _ (by positivity) hrow
    have hE := contact_pow_le_exp K D₀ (Real.log (2 + R)) hK0 hKℓ (2 * nO + 6)
    push_cast at hE
    calc ‖f z‖ ≤ (Fintype.card (Site L) : ℝ) * (K ^ (2 * nO) * (β *
          ((Fintype.card (Site L) : ℝ) * K * ‖w bs‖))) := h1
      _ ≤ K ^ 2 * (K ^ (2 * nO) * (Real.sqrt h₀ * (K ^ 2 * K * ‖w bs‖))) := by gcongr
      _ = Real.sqrt h₀ * ‖w bs‖ * K ^ (2 * nO + 5) := by ring
      _ ≤ Real.sqrt h₀ * ‖w bs‖ * (Cn * K ^ (2 * nO + 6)) := by
          gcongr
          calc K ^ (2 * nO + 5) = 1 * K ^ (2 * nO + 5) := (one_mul _).symm
            _ ≤ (Cn * K) * K ^ (2 * nO + 5) := by gcongr
            _ = Cn * K ^ (2 * nO + 6) := by ring
      _ = Cn * (h₀ ^ (1 / 4 : ℝ) * (h₀ ^ (1 / 4 : ℝ) * ‖w bs‖)) * K ^ (2 * nO + 6) := by
          rw [hsq]; ring
      _ ≤ Cn * (h₀ ^ (1 / 4 : ℝ) * Ψ) * K ^ (2 * nO + 6) := by gcongr
      _ = t * K ^ (2 * nO + 6) := by rw [ht]; ring
      _ ≤ t * Real.exp ((2 * nO + 6) * D₀ * Real.log (2 + R)) :=
          mul_le_mul_of_nonneg_left hE ht0.le
  · -- the good real set
    have hxim : ((x : ℂ)).im ≤ 0 := by simp
    have hyx := hy x hxim
    have hCW := hgood x hx hxB (d x).C (Set.mem_insert _ _) I
      (fun b => w b / ((Real.sqrt ((d x).y b) : ℝ) : ℂ))
    have hsqrt : ∀ b, ((Real.sqrt ((d x).y b) : ℝ) : ℂ) ≠ 0 := fun b => by
      exact_mod_cast (Real.sqrt_pos.2 (hyx b)).ne'
    have hres : restrictTo U (fun b => w b / ((Real.sqrt ((d x).y b) : ℝ) : ℂ)) =
        fun b => w b / ((Real.sqrt ((d x).y b) : ℝ) : ℂ) := by
      funext b
      simp only [restrictTo]
      split_ifs with hb
      · rfl
      · have : w b = 0 := by
          have := congrFun hw b; simp only [restrictTo, hb, ite_false] at this; exact this.symm
        rw [this, zero_div]
    have hmul : (fun b => ((Real.sqrt ((d x).y b) : ℝ) : ℂ) *
        (w b / ((Real.sqrt ((d x).y b) : ℝ) : ℂ))) = w := by
      funext b; field_simp [hsqrt b]
    have hdm : 0 < (d x).m := by rw [hm]; exact hm0
    have hdβ : 0 < (d x).β := by rw [hβ]; exact hβ0
    have hfx := ct_fixednorm_cell (d x) hyx hdβ hdm W
      (fun b => w b / ((Real.sqrt ((d x).y b) : ℝ) : ℂ))
    rw [hres, hrs x] at hCW
    rw [hfx.1, hfx.2, hmul, hh x, hβ x, contact_wNorm4 h₀ hh0] at hCW
    have hq : h₀ ^ (1 / 4 : ℝ) * h₀ ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hh0]; norm_num
    calc ‖f x‖ = h₀ ^ (1 / 4 : ℝ) * (h₀ ^ (-(1 / 4 : ℝ)) * ‖f x‖) := by
          rw [← mul_assoc, hq, one_mul]
      _ ≤ h₀ ^ (1 / 4 : ℝ) * (Cn * Ψ) := mul_le_mul_of_nonneg_left hCW (by positivity)
      _ = t := by rw [ht]; ring

/-- `CellWeighted` with constant `2C` at `z = −i` when it holds with `C` on the good real set. -/
private theorem contact_cw (d : ℂ → RespData L) (m β K D₀ R θ Cn : ℝ) (nO : ℕ)
    (Bad : Set ℝ) (Gr : CellGrid L)
    (hm : ∀ z, (d z).m = m) (hβ : ∀ z, (d z).β = β) (hm0 : 0 < m) (hβ0 : 0 < β)
    (hβm : β * m ≤ 1) (hh1 : β / m ≤ 1) (hK2 : 2 ≤ K) (hKL : (L : ℝ) ≤ K) (hCn : 0 < Cn)
    (hCnK : 1 ≤ Cn * K)
    (hy : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 0 < (d z).y x)
    (hG : ∀ z : ℂ, z.im ≤ 0 → ∀ i j, ‖(d z).G i j‖ ≤ K)
    (hGd : ∀ i j, DifferentiableOn ℂ (fun z => (d z).G i j) {z | z.im < 0})
    (hGc : ∀ i j, ContinuousOn (fun z => (d z).G i j) {z | z.im ≤ 0})
    (hsym : ∀ i j, (d (-Complex.I)).G i j = (d (-Complex.I)).G j i)
    (hD₀ : 0 ≤ D₀) (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad → CellWeighted (d x) nO Cn Gr)
    (hloss : Real.exp ((2 * nO + 6) * D₀ * (Real.log (2 + R) * θ + contact_tail R)) ≤ 2) :
    CellWeighted (d (-Complex.I)) nO (2 * Cn) Gr := by
  have hI : (-Complex.I).im ≤ 0 := by simp
  set d₀ := d (-Complex.I) with hd₀
  have hyI := hy _ hI
  have hdm : 0 < d₀.m := by rw [hd₀, hm]; exact hm0
  have hdβ : 0 < d₀.β := by rw [hd₀, hβ]; exact hβ0
  have hh : d₀.h = β / m := by rw [RespData.h, hd₀, hm, hβ]
  -- the `C` orientation
  have hCcase : ∀ (I : Fin Gr.k₁ × Fin Gr.k₂) (x : Site L → ℂ),
      wNorm 4 d₀.mass (fun y => ((1 + rhoSet d₀ (cellSet Gr I) y) ^ nO : ℝ) *
        (d₀.C *ᵥ restrictTo (cellSet Gr I) x) y) ≤
        2 * Cn * wNorm (4 / 3) d₀.mass (restrictTo (cellSet Gr I) x) := by
    intro I x
    have hfx := ct_fixednorm_cell d₀ hyI hdβ hdm (fun y => (1 + rhoSet d₀ (cellSet Gr I) y) ^ nO)
      (restrictTo (cellSet Gr I) x)
    rw [hfx.1, hfx.2, hh, hd₀, hβ]
    refine contact_cw_fixed d m β K D₀ R θ Cn nO Bad Gr I hm hβ hm0 hβ0 hβm hh1 hK2 hKL hCn hCnK
      hy hG hGd hGc hD₀ hKℓ hR hθ0 hBad hθ hgood hloss _ ?_
    funext b
    simp only [restrictTo]
    split_ifs <;> simp
  intro S hS I x
  rcases hS with rfl | hS
  · exact hCcase I x
  · rw [Set.mem_singleton_iff] at hS
    subst hS
    have e1 : wNorm 4 d₀.mass (fun y => ((1 + rhoSet d₀ (cellSet Gr I) y) ^ nO : ℝ) *
        (d₀.Cᴴ *ᵥ restrictTo (cellSet Gr I) x) y) =
        wNorm 4 d₀.mass (fun y => ((1 + rhoSet d₀ (cellSet Gr I) y) ^ nO : ℝ) *
        (d₀.C *ᵥ restrictTo (cellSet Gr I) (star x)) y) := by
      apply contact_wNorm_congr
      intro a
      rw [norm_mul, norm_mul, contact_CH d₀ hsym, contact_restrict_star]
    have e2 : wNorm (4 / 3) d₀.mass (restrictTo (cellSet Gr I) x) =
        wNorm (4 / 3) d₀.mass (restrictTo (cellSet Gr I) (star x)) := by
      apply contact_wNorm_congr
      intro a
      rw [contact_restrict_star, Pi.star_apply, norm_star]
    rw [e1, e2]
    exact hCcase I (star x)

end DetCW

section DetAll

variable {L : ℕ} [NeZero L]

/-- `exp(aΛ) ≤ exp(bΛ)` for `a ≤ b` and `Λ ≥ 0`. -/
private theorem contact_exp_mono (a b Λ : ℝ) (hab : a ≤ b) (hΛ : 0 ≤ Λ) :
    Real.exp (a * Λ) ≤ Real.exp (b * Λ) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hΛ)

/-- The deterministic transfer of the whole test bundle from the good real set to `z = −i`. -/
private theorem contact_det (d : ℂ → RespData L) (m β K D₀ R θ q' q τ env C₀ Cn : ℝ) (nO : ℕ)
    (Bad : Set ℝ) (Gr : CellGrid L)
    (hm : ∀ z, (d z).m = m) (hβ : ∀ z, (d z).β = β) (hm0 : 0 < m) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hβm : β * m ≤ 1) (hh1 : β / m ≤ 1) (hK2 : 2 ≤ K) (hKL : (L : ℝ) ≤ K)
    (hy : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 0 < (d z).y x)
    (hG : ∀ z : ℂ, z.im ≤ 0 → ∀ i j, ‖(d z).G i j‖ ≤ K)
    (hν : ∀ z : ℂ, z.im ≤ 0 → ∀ x, ‖(d z).ν x‖ ≤ K)
    (hyl : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 1 / (d z).y x ≤ K * (2 + ‖z‖) ^ 2)
    (hGd : ∀ i j, DifferentiableOn ℂ (fun z => (d z).G i j) {z | z.im < 0})
    (hGc : ∀ i j, ContinuousOn (fun z => (d z).G i j) {z | z.im ≤ 0})
    (hνd : ∀ x, DifferentiableOn ℂ (fun z => (d z).ν x) {z | z.im < 0})
    (hνc : ∀ x, ContinuousOn (fun z => (d z).ν x) {z | z.im ≤ 0})
    (hsym : ∀ i j, (d (-Complex.I)).G i j = (d (-Complex.I)).G j i)
    (hτ : 0 < τ) (hτK : 1 ≤ τ * K) (hq' : 0 ≤ q') (hq'τ : q' ≤ τ) (henv : 1 ≤ env)
    (hC₀ : 0 < C₀) (hC₀K : 1 ≤ C₀ * K) (hCn : 0 < Cn) (hCnK : 1 ≤ Cn * K)
    (hD₀ : 0 ≤ D₀) (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad → CtRegTests (d x) q' env C₀ Cn nO Gr)
    (hloss2 : Real.exp (((4 * nO + 20) * D₀ + 4) *
      (Real.log (2 + R) * θ + contact_tail R)) ≤ 2)
    (hlossq : τ * Real.exp (((4 * nO + 20) * D₀ + 4) *
      (Real.log (2 + R) * θ + contact_tail R)) ≤ q) :
    CtRegTests (d (-Complex.I)) q (4 * env) (2 * C₀) (4 * Cn) nO Gr := by
  set Λ := Real.log (2 + R) * θ + contact_tail R with hΛ
  have hΛ0 : 0 ≤ Λ := add_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) hθ0)
    (contact_tail_nonneg R)
  set ε : ℝ := (4 * nO + 20) * D₀ + 4 with hε
  have hn : (0 : ℝ) ≤ nO := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by linarith
  have hle : ∀ a : ℝ, a ≤ ε → Real.exp (a * Λ) ≤ 2 := fun a ha =>
    (contact_exp_mono a ε Λ ha hΛ0).trans hloss2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine contact_gap d β K D₀ R θ q' q τ Bad hβ hβ0.le hβ1 hK1 hKL hG hGd hGc hτ hτK hq' hq'τ
      hD₀ hKℓ hR hθ0 hBad hθ (fun x hx hxB => (hgood x hx hxB).1) ?_
    exact (mul_le_mul_of_nonneg_left (contact_exp_mono _ ε Λ (by nlinarith) hΛ0)
      hτ.le).trans hlossq
  · exact contact_field d K D₀ R θ env Bad hK1 henv hy hν hyl hνd hνc hD₀ hKℓ hR hθ0 hBad hθ
      (fun x hx hxB => (hgood x hx hxB).2.1) (hle (D₀ + 2) (by nlinarith))
  · exact contact_cell d m β K D₀ R θ C₀ Bad Gr hm hβ hm0 hβ0.le hh1 hK1 hKL hC₀ hC₀K hν hνd hνc
      hD₀ hKℓ hR hθ0 hBad hθ (fun x hx hxB => (hgood x hx hxB).2.2.1) (hle (3 * D₀) (by nlinarith))
  · have hJx : ∀ x : ℝ, |x| ≤ R → x ∉ Bad → (d x).J 0 ≤ Cn ∧ (d x).J (2 * nO) ≤ Cn :=
      fun x hx hxB => by
        have h := (hgood x hx hxB).2.2.2.1
        have hhx : 0 ≤ (d x).h := by rw [RespData.h, hm, hβ]; positivity
        have a0 := contact_J_nonneg (d x) hhx 0
        have a1 := contact_J_nonneg (d x) hhx (2 * nO)
        constructor <;> linarith
    have hJ : ∀ e : ℕ, e ≤ nO → (∀ x : ℝ, |x| ≤ R → x ∉ Bad → (d x).J (2 * e) ≤ Cn) →
        (d (-Complex.I)).J (2 * e) ≤ 2 * Cn := fun e he hgx => by
      have he' : (e : ℝ) ≤ nO := by exact_mod_cast he
      exact contact_J_one d m β K D₀ R θ env Cn e Bad hm hβ hm0 hβ0 hβm hh1 hK1 hKL hCn hCnK
        henv hy hG hν hyl hGd hGc hνd hνc hD₀ hKℓ hR hθ0 hBad hθ
        (fun x hx hxB => ⟨(hgood x hx hxB).2.1, hgx x hx hxB⟩)
        (hle ((4 * e + 15) * D₀ + 4) (by nlinarith))
    have h0 := hJ 0 (Nat.zero_le _) (fun x hx hxB => by
      simpa only [mul_zero] using (hJx x hx hxB).1)
    have h1 := hJ nO le_rfl (fun x hx hxB => (hJx x hx hxB).2)
    simp only [mul_zero] at h0
    linarith
  · have := contact_cw d m β K D₀ R θ Cn nO Bad Gr hm hβ hm0 hβ0 hβm hh1 hK2 hKL hCn hCnK hy hG
      hGd hGc hsym hD₀ hKℓ hR hθ0 hBad hθ (fun x hx hxB => (hgood x hx hxB).2.2.2.2)
      (hle ((2 * nO + 6) * D₀) (by nlinarith))
    intro S hS I x
    refine (this S hS I x).trans ?_
    have : 0 ≤ wNorm (4 / 3) (d (-Complex.I)).mass (restrictTo (cellSet Gr I) x) := by
      have hh : 0 ≤ (d (-Complex.I)).h := by rw [RespData.h, hm, hβ]; positivity
      unfold wNorm
      refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
        (Real.rpow_nonneg (by rw [RespData.mass]; positivity) _) (by positivity)) _
    nlinarith

end DetAll

section Inst

variable {L : ℕ} [NeZero L]

/-- The regularized state satisfies the hypotheses of the deterministic transfer: it is
holomorphic in `z`, `‖G‖, ‖ν‖ ≤ (Yδ)⁻¹`, `y⁻¹ ≤ Y K_r²(2 + |z|)²/δ` and `G(−i)` is symmetric. -/
private theorem contact_inst (Y E δ γ s Bv K : ℝ) (v a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (hE : |E| ≤ 4) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hv : ∀ x, |v x| ≤ Bv) (hη : remVar γ s / Y ^ 2 ≤ 1) (hKG : 1 / (Y * δ) ≤ K)
    (hKy : Y * (9 + Bv + δ + 1 / δ) ^ 2 / δ ≤ K) :
    let d := fun z => ctRegState Y E δ γ s v a z
    (∀ z : ℂ, z.im ≤ 0 → ∀ x, 0 < (d z).y x) ∧
    (∀ z : ℂ, z.im ≤ 0 → ∀ i j, ‖(d z).G i j‖ ≤ K) ∧
    (∀ z : ℂ, z.im ≤ 0 → ∀ x, ‖(d z).ν x‖ ≤ K) ∧
    (∀ z : ℂ, z.im ≤ 0 → ∀ x, 1 / (d z).y x ≤ K * (2 + ‖z‖) ^ 2) ∧
    (∀ i j, DifferentiableOn ℂ (fun z => (d z).G i j) {z | z.im < 0}) ∧
    (∀ i j, ContinuousOn (fun z => (d z).G i j) {z | z.im ≤ 0}) ∧
    (∀ x, DifferentiableOn ℂ (fun z => (d z).ν x) {z | z.im < 0}) ∧
    (∀ x, ContinuousOn (fun z => (d z).ν x) {z | z.im ≤ 0}) ∧
    (∀ i j, (d (-Complex.I)).G i j = (d (-Complex.I)).G j i) := by
  intro d
  set η := remVar γ s / Y ^ 2 with hηdef
  have hη0 : 0 ≤ η := by rw [hηdef, remVar]; positivity
  set H := torusHam L v with hH
  have hHs : H.IsSymm := contact_symm v
  set Gp : ℂ → Matrix (Site L) (Site L) ℂ := fun z => (ctPencil H a E δ η z (ctRoot H a E δ η z))⁻¹
    with hGp
  have hG : ∀ z i j, (d z).G i j = ((Y⁻¹ : ℝ) : ℂ) * Gp z i j := fun z i j => by
    simp only [d, ctRegState, Matrix.smul_apply, smul_eq_mul, hGp, hηdef, hH]
  have hν : ∀ z x, (d z).ν x = ((Y⁻¹ : ℝ) : ℂ) * ctRoot H a E δ η z x := fun z x => by
    simp only [d, ctRegState, hηdef, hH]
  have hYi : 0 < Y⁻¹ := inv_pos.2 hY
  have hnorm : ∀ w : ℂ, ‖((Y⁻¹ : ℝ) : ℂ) * w‖ = Y⁻¹ * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hYi.le]
  have hYδ : Y⁻¹ * (1 / δ) = 1 / (Y * δ) := by field_simp
  have hKr1 : 1 ≤ 9 + Bv + δ + 1 / δ := by
    have : 0 ≤ Bv := (abs_nonneg _).trans (hv (Classical.arbitrary _))
    have : 0 < 1 / δ := by positivity
    linarith
  -- pointwise bounds
  have hb := fun z (hz : z.im ≤ 0) => contact_root_bounds v a ha0 E δ η hδ hη0 z hz
  have hdiag : ∀ z : ℂ, z.im ≤ 0 → ∀ x, ctRoot H a E δ η z x = Gp z x x :=
    fun z hz x => (hb z hz).1.2.2 x
  have hyx : ∀ z : ℂ, z.im ≤ 0 → ∀ x, (d z).y x = Y⁻¹ * (Gp z x x).im := fun z hz x => by
    simp only [RespData.y, hν, hdiag z hz x, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  have hS : ∀ z : ℂ, ∀ x, (4 + |v x| + |E| + ‖z‖ * |a x| + δ + η / δ) ^ 2 ≤
      (9 + Bv + δ + 1 / δ) ^ 2 * (2 + ‖z‖) ^ 2 := fun z x => by
    have h1 : |a x| ≤ 1 := by rw [abs_of_nonneg (ha0 x)]; exact ha1 x
    have h2 : ‖z‖ * |a x| ≤ ‖z‖ := by
      calc ‖z‖ * |a x| ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖z‖ := mul_one _
    have h3 : η / δ ≤ 1 / δ := div_le_div_of_nonneg_right hη hδ.le
    have h4 : 0 ≤ 4 + |v x| + |E| + ‖z‖ * |a x| + δ + η / δ := by positivity
    have h5 : 4 + |v x| + |E| + ‖z‖ * |a x| + δ + η / δ ≤
        (9 + Bv + δ + 1 / δ) * (2 + ‖z‖) := by
      nlinarith [hv x, norm_nonneg z]
    rw [← mul_pow]
    exact pow_le_pow_left₀ h4 h5 2
  have hypos : ∀ z : ℂ, z.im ≤ 0 → ∀ x, 0 < (Gp z x x).im := fun z hz x => by
    have h := (hb z hz).2.2 x
    by_contra hc
    push Not at hc
    have : (Gp z x x).im * (4 + |v x| + |E| + ‖z‖ * |a x| + δ + η / δ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
    linarith
  refine ⟨fun z hz x => ?_, fun z hz i j => ?_, fun z hz x => ?_, fun z hz x => ?_,
    fun i j => ?_, fun i j => ?_, fun x => ?_, fun x => ?_, fun i j => ?_⟩
  · rw [hyx z hz x]; exact mul_pos hYi (hypos z hz x)
  · rw [hG, hnorm]
    calc Y⁻¹ * ‖Gp z i j‖ ≤ Y⁻¹ * (1 / δ) := mul_le_mul_of_nonneg_left ((hb z hz).2.1 i j) hYi.le
      _ ≤ K := by rw [hYδ]; exact hKG
  · rw [hν, hnorm, hdiag z hz x]
    calc Y⁻¹ * ‖Gp z x x‖ ≤ Y⁻¹ * (1 / δ) := mul_le_mul_of_nonneg_left ((hb z hz).2.1 x x) hYi.le
      _ ≤ K := by rw [hYδ]; exact hKG
  · rw [hyx z hz x]
    have hp := hypos z hz x
    have h := (hb z hz).2.2 x
    have hSx := hS z x
    set S2 := (4 + |v x| + |E| + ‖z‖ * |a x| + δ + η / δ) ^ 2 with hS2
    calc 1 / (Y⁻¹ * (Gp z x x).im) = Y * (1 / (Gp z x x).im) := by field_simp
      _ ≤ Y * (S2 / δ) :=
          mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ hp hδ]; linarith) hY.le
      _ ≤ Y * ((9 + Bv + δ + 1 / δ) ^ 2 * (2 + ‖z‖) ^ 2 / δ) := by gcongr
      _ = Y * (9 + Bv + δ + 1 / δ) ^ 2 / δ * (2 + ‖z‖) ^ 2 := by ring
      _ ≤ K * (2 + ‖z‖) ^ 2 := by gcongr
  · simp only [hG]
    exact (differentiableOn_const _).mul (ctRoot_holo H hHs a ha0 E δ η hδ hη0 i j).2.2.1
  · simp only [hG]
    exact continuousOn_const.mul (ctRoot_holo H hHs a ha0 E δ η hδ hη0 i j).2.2.2
  · simp only [hν]
    exact (differentiableOn_const _).mul (ctRoot_holo H hHs a ha0 E δ η hδ hη0 x x).1
  · simp only [hν]
    exact continuousOn_const.mul (ctRoot_holo H hHs a ha0 E δ η hδ hη0 x x).2.1
  · rw [hG, hG]
    simp only [hGp]
    rw [root_inv_symm H hHs]

end Inst

section Node

variable {L : ℕ} [NeZero L]

/-- The tests at `z = −i` for one regularized state, from the tests on the good real set. -/
private theorem contact_node (Y E δ γ s Bv K D₀ R θ q' q τ env C₀ Cn : ℝ) (nO : ℕ)
    (Gr : CellGrid L) (Bad : Set ℝ) (v a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (hE : |E| ≤ 4) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (hv : ∀ x, |v x| ≤ Bv)
    (hη : remVar γ s / Y ^ 2 ≤ 1) (hβ1 : remVar γ s ≤ 1) (hβm : remVar γ s * (1 / γ) ≤ 1)
    (hh1 : remVar γ s / (1 / γ) ≤ 1) (hKG : 1 / (Y * δ) ≤ K)
    (hKy : Y * (9 + Bv + δ + 1 / δ) ^ 2 / δ ≤ K) (hK2 : 2 ≤ K) (hKL : (L : ℝ) ≤ K)
    (hτ : 0 < τ) (hτK : 1 ≤ τ * K) (hq' : 0 ≤ q') (hq'τ : q' ≤ τ) (henv : 1 ≤ env)
    (hC₀ : 0 < C₀) (hC₀K : 1 ≤ C₀ * K) (hCn : 0 < Cn) (hCnK : 1 ≤ Cn * K)
    (hD₀ : 0 ≤ D₀) (hKℓ : Real.log K ≤ D₀ * Real.log (2 + R)) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hBad : MeasurableSet Bad) (hθ : harmLow (Bad ∩ {x | |x| ≤ R}) ≤ ENNReal.ofReal θ)
    (hgood : ∀ x : ℝ, |x| ≤ R → x ∉ Bad →
      CtRegTests (ctRegState Y E δ γ s v a x) q' env C₀ Cn nO Gr)
    (hloss2 : Real.exp (((4 * nO + 20) * D₀ + 4) *
      (Real.log (2 + R) * θ + contact_tail R)) ≤ 2)
    (hlossq : τ * Real.exp (((4 * nO + 20) * D₀ + 4) *
      (Real.log (2 + R) * θ + contact_tail R)) ≤ q) :
    CtRegTests (ctRegState Y E δ γ s v a (-Complex.I)) q (4 * env) (2 * C₀) (4 * Cn) nO Gr := by
  obtain ⟨hy, hG, hν, hyl, hGd, hGc, hνd, hνc, hsym⟩ :=
    contact_inst Y E δ γ s Bv K v a hY hδ hγ hE ha0 ha1 hv hη hKG hKy
  have hβ0 : 0 < remVar γ s := by rw [remVar]; positivity
  exact contact_det (fun z => ctRegState Y E δ γ s v a z) (1 / γ) (remVar γ s) K D₀ R θ q' q τ
    env C₀ Cn nO Bad Gr (fun z => rfl) (fun z => rfl) (by positivity) hβ0 hβ1 hβm hh1 hK2 hKL
    hy hG hν hyl hGd hGc hνd hνc hsym hτ hτK hq' hq'τ henv hC₀ hC₀K hCn hCnK hD₀ hKℓ hR hθ0
    hBad hθ hgood hloss2 hlossq

end Node

section Meas

variable {L : ℕ} [NeZero L]

/-- A condition `∀ v, f x v ≤ g x v` with both sides measurable in `x` and continuous in `v`
over a separable space cuts out a measurable set. -/
private theorem contact_meas_forall {X V : Type*} [MeasurableSpace X] [TopologicalSpace V]
    [TopologicalSpace.SeparableSpace V] (f g : X → V → ℝ) (hf : ∀ v, Measurable fun x => f x v)
    (hg : ∀ v, Measurable fun x => g x v) (hcf : ∀ x, Continuous (f x))
    (hcg : ∀ x, Continuous (g x)) : MeasurableSet {x | ∀ v, f x v ≤ g x v} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have e : {x | ∀ v, f x v ≤ g x v} = ⋂ v ∈ D, {x | f x v ≤ g x v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h v _ => h v, fun h v => ?_⟩
    have hcl : IsClosed {v | f x v ≤ g x v} := isClosed_le (hcf x) (hcg x)
    have hsub : D ⊆ {v | f x v ≤ g x v} := fun v hv => h v hv
    exact hcl.closure_subset_iff.2 hsub (hDd.closure_eq ▸ Set.mem_univ v)
  rw [e]
  exact MeasurableSet.biInter hDc fun v _ => measurableSet_le (hf v) (hg v)

/-- The test bundle at fixed `𝔪, β` is a Borel condition on `(G, ν)`. -/
private theorem contact_tests_meas (m β q env C₀ Cn : ℝ) (n : ℕ) (Gr : CellGrid L) :
    MeasurableSet {p : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) |
      CtRegTests (⟨m, β, p.1, p.2⟩ : RespData L) q env C₀ Cn n Gr} := by
  set dd : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) → RespData L := fun p => ⟨m, β, p.1, p.2⟩
    with hdd
  have hgap : MeasurableSet {p | OpNormLe (analyticQ (dd p).G (dd p).β) q} := by
    refine contact_meas_forall (fun p x => ∑ a, ‖((analyticQ (dd p).G (dd p).β) *ᵥ x) a‖ ^ 2)
      (fun p x => q ^ 2 * ∑ a, ‖x a‖ ^ 2) (fun x => ?_) (fun x => ?_) (fun p => ?_) (fun p => ?_)
    · simp only [hdd, analyticQ, mulVec, dotProduct, of_apply]; fun_prop
    · fun_prop
    · simp only [hdd, analyticQ, mulVec, dotProduct, of_apply]; fun_prop
    · fun_prop
  have hfield : MeasurableSet {p | ∀ a, 0 < (dd p).y a ∧ ‖(dd p).ν a‖ + 1 / (dd p).y a ≤ env} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine MeasurableSet.iInter fun a => (measurableSet_lt (by fun_prop) ?_).inter
      (measurableSet_le ?_ (by fun_prop))
    · simp only [hdd, RespData.y]; fun_prop
    · simp only [hdd, RespData.y]; fun_prop
  have hcell : MeasurableSet {p | ∀ I, Real.sqrt (dd p).h *
      Real.sqrt (∑ a ∈ cellSet Gr I, ‖(dd p).ν a‖ ^ 2) ≤ C₀} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun I => measurableSet_le ?_ (by fun_prop)
    simp only [hdd, RespData.h]; fun_prop
  have hJm : ∀ k, Measurable fun p => (dd p).J k := fun k => by
    simp only [RespData.J]
    refine Measurable.iSup fun a => ?_
    simp only [hdd, RespData.mass, RespData.h, RespData.y, RespData.rho, RespData.D, RespData.C,
      of_apply]
    fun_prop
  have hJ : MeasurableSet {p | (dd p).J 0 + (dd p).J (2 * n) ≤ Cn} :=
    measurableSet_le ((hJm 0).add (hJm (2 * n))) measurable_const
  have hrho : ∀ p U, rhoSet (dd p) U = rhoSet (⟨m, β, 0, 0⟩ : RespData L) U := fun p U => rfl
  have hCW : ∀ S : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) → Matrix (Site L) (Site L) ℂ,
      (∀ a b, Measurable fun p => S p a b) →
      MeasurableSet {p | ∀ (I : Fin Gr.k₁ × Fin Gr.k₂) (x : Site L → ℂ),
        wNorm 4 (dd p).mass (fun y => ((1 + rhoSet (dd p) (cellSet Gr I) y) ^ n : ℝ) *
          (S p *ᵥ restrictTo (cellSet Gr I) x) y) ≤
          Cn * wNorm (4 / 3) (dd p).mass (restrictTo (cellSet Gr I) x)} := by
    intro S hS
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun I => ?_
    simp only [hrho]
    refine contact_meas_forall (V := Site L → ℂ)
      (fun p x => wNorm 4 (dd p).mass (fun y => ((1 + rhoSet (⟨m, β, 0, 0⟩ : RespData L)
        (cellSet Gr I) y) ^ n : ℝ) * (S p *ᵥ restrictTo (cellSet Gr I) x) y))
      (fun p x => Cn * wNorm (4 / 3) (dd p).mass (restrictTo (cellSet Gr I) x)) (fun x => ?_)
      (fun x => ?_) (fun p => ?_) (fun p => ?_)
    · simp only [wNorm, mulVec, dotProduct, hdd, RespData.mass, RespData.h, RespData.y]
      fun_prop
    · simp only [wNorm, hdd, RespData.mass, RespData.h, RespData.y]
      fun_prop
    · have hr : ∀ i, Continuous fun x : Site L → ℂ => restrictTo (cellSet Gr I) x i := fun i => by
        by_cases hi : i ∈ cellSet Gr I
        · simp only [restrictTo, hi, ↓reduceIte]; fun_prop
        · simp only [restrictTo, hi, ↓reduceIte]; fun_prop
      simp only [wNorm, mulVec, dotProduct]
      fun_prop (disch := norm_num)
    · have hr : ∀ i, Continuous fun x : Site L → ℂ => restrictTo (cellSet Gr I) x i := fun i => by
        by_cases hi : i ∈ cellSet Gr I
        · simp only [restrictTo, hi, ↓reduceIte]; fun_prop
        · simp only [restrictTo, hi, ↓reduceIte]; fun_prop
      simp only [wNorm]
      fun_prop (disch := norm_num)
  have hCm : ∀ a b, Measurable fun p => (dd p).C a b := fun a b => by
    simp only [hdd, RespData.C, RespData.y, of_apply]; fun_prop
  have hCHm : ∀ a b, Measurable fun p => (dd p).Cᴴ a b := fun a b => by
    simp only [conjTranspose_apply, hdd, RespData.C, RespData.y, of_apply]; fun_prop
  have e : {p : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) |
      CtRegTests (⟨m, β, p.1, p.2⟩ : RespData L) q env C₀ Cn n Gr} =
      {p | OpNormLe (analyticQ (dd p).G (dd p).β) q} ∩
        ({p | ∀ a, 0 < (dd p).y a ∧ ‖(dd p).ν a‖ + 1 / (dd p).y a ≤ env} ∩
        ({p | ∀ I, Real.sqrt (dd p).h *
          Real.sqrt (∑ a ∈ cellSet Gr I, ‖(dd p).ν a‖ ^ 2) ≤ C₀} ∩
        ({p | (dd p).J 0 + (dd p).J (2 * n) ≤ Cn} ∩
        ({p | ∀ (I : Fin Gr.k₁ × Fin Gr.k₂) (x : Site L → ℂ),
          wNorm 4 (dd p).mass (fun y => ((1 + rhoSet (dd p) (cellSet Gr I) y) ^ n : ℝ) *
            ((fun p => (dd p).C) p *ᵥ restrictTo (cellSet Gr I) x) y) ≤
            Cn * wNorm (4 / 3) (dd p).mass (restrictTo (cellSet Gr I) x)} ∩
        {p | ∀ (I : Fin Gr.k₁ × Fin Gr.k₂) (x : Site L → ℂ),
          wNorm 4 (dd p).mass (fun y => ((1 + rhoSet (dd p) (cellSet Gr I) y) ^ n : ℝ) *
            ((fun p => (dd p).Cᴴ) p *ᵥ restrictTo (cellSet Gr I) x) y) ≤
            Cn * wNorm (4 / 3) (dd p).mass (restrictTo (cellSet Gr I) x)})))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, CtRegTests, CellWeighted, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    rfl
  rw [e]
  exact hgap.inter (hfield.inter (hcell.inter (hJ.inter ((hCW _ hCm).inter (hCW _ hCHm)))))

/-- A Borel condition on the regularized state at real `z`, with measurable potential and
nonnegative measurable strengths, is jointly measurable in the sample and `z`. -/
private theorem contact_state_meas {Ω : Type*} [MeasurableSpace Ω] (Y E δ γ s : ℝ) (hδ : 0 < δ)
    (hη : 0 ≤ remVar γ s / Y ^ 2) (v a : Ω → Site L → ℝ) (hv : Measurable v)
    (ha : Measurable a) (ha0 : ∀ ω x, 0 ≤ a ω x) (T : RespData L → Prop)
    (hT : MeasurableSet {p : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) |
      T ⟨1 / γ, remVar γ s, p.1, p.2⟩}) :
    MeasurableSet {p : Ω × ℝ | T (ctRegState Y E δ γ s (v p.1) (a p.1) (p.2 : ℂ))} := by
  classical
  set η := remVar γ s / Y ^ 2 with hηdef
  set S : Set ((Site L → ℝ) × (Site L → ℝ) × ℂ) := {q | (∀ x, 0 ≤ q.2.1 x) ∧ q.2.2.im ≤ 0}
    with hS
  have hSc : IsClosed S := by
    have h1 : IsClosed {q : (Site L → ℝ) × (Site L → ℝ) × ℂ | ∀ x, 0 ≤ q.2.1 x} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const
        (by fun_prop : Continuous fun q : (Site L → ℝ) × (Site L → ℝ) × ℂ => q.2.1 x)
    have h2 : IsClosed {q : (Site L → ℝ) × (Site L → ℝ) × ℂ | q.2.2.im ≤ 0} :=
      isClosed_le (by fun_prop : Continuous fun q : (Site L → ℝ) × (Site L → ℝ) × ℂ => q.2.2.im)
        continuous_const
    exact h1.inter h2
  set ψ : (Site L → ℝ) × (Site L → ℝ) × ℂ → Matrix (Site L) (Site L) ℂ × (Site L → ℂ) :=
    fun q => (((Y⁻¹ : ℝ) : ℂ) • (ctPencil (torusHam L q.1) q.2.1 E δ η q.2.2
      (ctRoot (torusHam L q.1) q.2.1 E δ η q.2.2))⁻¹,
      fun x => ((Y⁻¹ : ℝ) : ℂ) * ctRoot (torusHam L q.1) q.2.1 E δ η q.2.2 x) with hψ
  have hc := ctRoot_continuousOn (L := L) E δ η hδ hη
  have h1 : ContinuousOn (fun q : (Site L → ℝ) × (Site L → ℝ) × ℂ => ((Y⁻¹ : ℝ) : ℂ) •
      (ctPencil (torusHam L q.1) q.2.1 E δ η q.2.2
        (ctRoot (torusHam L q.1) q.2.1 E δ η q.2.2))⁻¹) S :=
    ContinuousOn.smul (f := fun _ => ((Y⁻¹ : ℝ) : ℂ)) continuousOn_const hc.2
  have h2 : ∀ x, ContinuousOn (fun q : (Site L → ℝ) × (Site L → ℝ) × ℂ => ((Y⁻¹ : ℝ) : ℂ) *
      ctRoot (torusHam L q.1) q.2.1 E δ η q.2.2 x) S := fun x =>
    continuousOn_const.mul ((continuous_apply x).comp_continuousOn hc.1)
  have hψc : ContinuousOn ψ S := h1.prodMk (continuousOn_pi.2 h2)
  have hψm : Measurable (S.piecewise ψ fun _ => 0) :=
    ContinuousOn.measurable_piecewise hψc continuousOn_const hSc.measurableSet
  set φ : Ω × ℝ → (Site L → ℝ) × (Site L → ℝ) × ℂ := fun p => (v p.1, a p.1, (p.2 : ℂ)) with hφ
  have hφm : Measurable φ := by
    refine (hv.comp measurable_fst).prodMk ((ha.comp measurable_fst).prodMk ?_)
    exact Complex.measurable_ofReal.comp measurable_snd
  have hφS : ∀ p, φ p ∈ S := fun p => ⟨fun x => ha0 p.1 x, by simp [hφ]⟩
  have e : {p : Ω × ℝ | T (ctRegState Y E δ γ s (v p.1) (a p.1) (p.2 : ℂ))} =
      (S.piecewise ψ fun _ => 0) ∘ φ ⁻¹'
        {p : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) | T ⟨1 / γ, remVar γ s, p.1, p.2⟩} := by
    ext p
    simp only [Set.mem_preimage, Function.comp_apply, Set.piecewise_eq_of_mem _ _ _ (hφS p)]
    rfl
  rw [e]
  exact (hψm.comp hφm) hT

omit [NeZero L] in
/-- The grid process `Z_k` is measurable in the sample. -/
private theorem contact_gridZ_meas {n : ℕ} (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ctGridZ g γ ω k := by
  refine measurable_pi_iff.2 fun x => ?_
  simp only [ctGridZ]
  refine Finset.measurable_sum _ fun m _ => ?_
  refine measurable_const.mul ?_
  unfold drawAt
  split_ifs with hm
  · exact (measurable_pi_apply x).comp ((measurable_pi_apply _).comp
      (measurable_fst.comp measurable_snd))
  · exact measurable_const

end Meas

section Prob

variable {L : ℕ} [NeZero L]

/-- Chebyshev for the seed at `k₀`: `μ(∃x, λ ≤ |seed_x|) ≤ V v₀/λ²`. -/
private theorem contact_seed_tail {n : ℕ} (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (k₀ : Fin (n + 1)) (v₀ : NNReal)
    (hP0 : P k₀ = Measure.pi fun _ : Site L => gaussianReal 0 v₀) (lam : ℝ) (hlam : 0 < lam) :
    gridMeasure P {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) | ∃ x, lam ≤ |ω.1 k₀ x|} ≤
      ENNReal.ofReal ((L : ℝ) ^ 2 * v₀ / lam ^ 2) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hone : ∀ x : Site L, gridMeasure P {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) |
      lam ≤ |ω.1 k₀ x|} ≤ ENNReal.ofReal (v₀ / lam ^ 2) := by
    intro x
    have hB : MeasurableSet {t : ℝ | lam ≤ |t|} :=
      measurableSet_le measurable_const (by fun_prop)
    have e1 : {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) | lam ≤ |ω.1 k₀ x|} =
        ((Function.eval x ∘ Function.eval k₀) ⁻¹' {t : ℝ | lam ≤ |t|}) ×ˢ Set.univ := by
      ext ω; simp
    rw [e1, gridMeasure, Measure.prod_prod, measure_univ, mul_one, Set.preimage_comp,
      ← Measure.map_apply (measurable_pi_apply k₀) ((measurable_pi_apply x) hB),
      Measure.pi_map_eval, hP0]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    rw [← Measure.map_apply (measurable_pi_apply x) hB, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    have hc := meas_ge_le_variance_div_sq (μ := gaussianReal 0 v₀)
      (memLp_id_gaussianReal (μ := 0) (v := v₀) 2) hlam
    simp only [id, integral_id_gaussianReal, sub_zero] at hc
    rw [variance_id_gaussianReal] at hc
    exact hc
  calc gridMeasure P {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) | ∃ x, lam ≤ |ω.1 k₀ x|}
      = gridMeasure P (⋃ x, {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) |
          lam ≤ |ω.1 k₀ x|}) := by congr 1; ext ω; simp
    _ ≤ ∑ x, gridMeasure P {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) |
          lam ≤ |ω.1 k₀ x|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _x : Site L, ENNReal.ofReal (v₀ / lam ^ 2) := Finset.sum_le_sum fun x _ => hone x
    _ = ENNReal.ofReal ((L : ℝ) ^ 2 * v₀ / lam ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), contact_card]
        ring_nf

/-- The step variances between two nodes add up to `β_{s_lo} − β_{s_hi}`. -/
private theorem contact_telescope {n : ℕ} (g : GridNodes n) (γ : ℝ) (lo hi : Fin (n + 1))
    (h : lo ≤ hi) :
    ∑ m ∈ Finset.Ico (lo : ℕ) hi, g.stepVarN γ m = remVar γ (g.time lo) - remVar γ (g.time hi) := by
  have key : ∀ k : ℕ, (lo : ℕ) ≤ k → ∀ hk : k < n + 1,
      ∑ m ∈ Finset.Ico (lo : ℕ) k, g.stepVarN γ m =
        remVar γ (g.time lo) - remVar γ (g.time ⟨k, hk⟩) := by
    intro k hlo
    induction k, hlo using Nat.le_induction with
    | base =>
      intro hk
      simp
    | succ k hlo ih =>
      intro hk
      rw [Finset.sum_Ico_succ_top hlo, ih (by omega)]
      have hkn : k < n := by omega
      simp only [GridNodes.stepVarN, hkn, ↓reduceDIte, GridNodes.stepVar, Fin.castSucc_mk,
        Fin.succ_mk]
      ring
  exact key hi h hi.isLt

end Prob

section Asym

/-- `P = transP M → ∞`. -/
private theorem contact_P_tendsto : Tendsto transP atTop atTop := by
  have hr : (0 : ℝ) < 1 - 5 / 10 ^ 9 := by norm_num
  refine (tendsto_rpow_atTop hr).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact (transP_eq_rpow hM).symm

/-- The large-`M` facts used by the contact bound. -/
private theorem contact_eventually (cκ Cκ c : ℝ) (hcκ : 0 < cκ) (hCκ : 0 < Cκ) (hc : 0 < c) :
    ∀ᶠ M in atTop, 8 ≤ M ∧
      (128 * transP M + 8 * Real.log M + 1 ≤ logVol .transmission M ∧
        logVol .transmission M ≤ 128 * transP M + 8 * Real.log M + 2) ∧
      Real.log M + 1 ≤ transP M ∧ (Cκ * Real.log M) ^ 2 ≤ M / 2 ∧ Cκ * Real.log M ≤ M / 2 ∧
      2 ≤ cκ * M ∧ Real.exp (-transP M) ≤ c ∧ 196 * Cκ + 1 ≤ transP M ∧
      contact_tail (Real.exp (transP M / 8)) ≤ c := by
  have hr : (0 : ℝ) < 1 - 5 / 10 ^ 9 := by norm_num
  have hP := contact_P_tendsto
  have h1 := (isLittleO_log_rpow_atTop hr).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by positivity : (0 : ℝ) < 1 / (2 * Cκ))
  have h3 := (tendsto_rpow_atTop hr).eventually_ge_atTop 2
  have h4 := (tendsto_order.1 (Real.tendsto_exp_neg_atTop_nhds_zero.comp hP)).2 c hc
  have h5 := (tendsto_order.1 (contact_tail_tendsto.comp
    (Real.tendsto_exp_atTop.comp (hP.atTop_div_const (by norm_num : (0 : ℝ) < 8))))).2 c hc
  filter_upwards [eventually_ge_atTop (8 : ℝ), logVol_bounds, h1, h2, h3, h4, h5,
    hP.eventually_ge_atTop (196 * Cκ + 1), eventually_ge_atTop (2 / cκ),
    eventually_gt_atTop (0 : ℝ)] with M hM8 hV hl1 hl2 hl3 hl4 hl5 hP6 hMc hM0
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hPr := transP_eq_rpow hM0
  have hV' := hV .transmission (by rw [volP, hPr]; positivity)
  simp only [volP] at hV'
  refine ⟨hM8, hV', ?_, ?_, ?_, ?_, hl4.le, hP6, hl5.le⟩
  · rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (by positivity)] at hl1
    rw [hPr]; linarith
  · rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (by positivity)] at hl2
    have hs : (M ^ (1 / 2 : ℝ)) ^ 2 = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    have : Cκ * Real.log M ≤ M ^ (1 / 2 : ℝ) / 2 := by
      calc Cκ * Real.log M ≤ Cκ * (1 / (2 * Cκ) * M ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hl2 hCκ.le
        _ = M ^ (1 / 2 : ℝ) / 2 := by field_simp
    calc (Cκ * Real.log M) ^ 2 ≤ (M ^ (1 / 2 : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = M / 4 := by rw [div_pow, hs]; norm_num
      _ ≤ M / 2 := by linarith
  · rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (by positivity)] at hl2
    have hsq : M ^ (1 / 2 : ℝ) ≤ M := by
      calc M ^ (1 / 2 : ℝ) ≤ M ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = M := Real.rpow_one M
    calc Cκ * Real.log M ≤ Cκ * (1 / (2 * Cκ) * M ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2 hCκ.le
      _ = M ^ (1 / 2 : ℝ) / 2 := by field_simp
      _ ≤ M / 2 := by linarith
  · rw [div_le_iff₀ hcκ] at hMc; linarith

end Asym
set_option maxHeartbeats 400000 in
-- the proof elaborates many real-number bounds in one context
/-- The contact bound (40.7) [ct:prob] with `C = 2`. -/
private theorem contact_main (q' q env' C₀' Cn' cκ Cκ : ℝ) (nO nδ : ℕ)
    (hq : 0 ≤ q' ∧ q' < q ∧ q < 1)
    (henv : 0 < env') (hC₀ : 0 < C₀') (hCn : 0 < Cn') (hc : 0 < cκ ∧ cκ ≤ Cκ) :
    ∃ C M₀ : ℝ, 0 < C ∧ ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
    ∀ E : ℝ, |E| ≤ 4 → ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
    ∀ (j : ℝ) (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
      (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (c₀ : Site L), CtShiftProps M L c₀ Φ → Real.exp (-j) < Y → k₀ < k₁ →
      g.time k₀ = j → g.time k₁ = markTime M Y →
      g.time (Fin.last n) = obsTime .transmission M Y →
      P k₀ = Measure.pi (fun _ : Site L =>
        gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M))) →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
    ∀ (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      MeasurableSet[gridPast k₁] A →
      (∀ z : ℝ, |z| ≤ Real.exp (transP M / 8) →
        gridMeasure P (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
          ¬ CtRegTests (ctRegState Y E (etaF M ^ (100 * (nδ + 100))) (Y / trialMass M)
              (gridTime g k) (ctHistPot Y (Y / trialMass M) g k₀ k₁ Φ ω k)
              (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω) (z : ℂ))
            q' (env' * etaF M ^ (-(1 / 100 : ℝ))) C₀' Cn' nO (Gr k)}) ≤
          ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ)) * gridMeasure P A) →
      gridMeasure P (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
          ¬ CtRegTests (ctRegState Y E (etaF M ^ (100 * (nδ + 100))) (Y / trialMass M)
              (gridTime g k) (ctHistPot Y (Y / trialMass M) g k₀ k₁ Φ ω k)
              (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω) (-Complex.I))
            q (4 * (env' * etaF M ^ (-(1 / 100 : ℝ)))) (2 * C₀') (4 * Cn') nO (Gr k)}) ≤
        ENNReal.ofReal (C * etaF M ^ 20) := by
  obtain ⟨hq'0, hq'q, hq1⟩ := hq
  obtain ⟨hcκ, hcC⟩ := hc
  have hCκ : 0 < Cκ := by linarith
  set Nδ : ℕ := 100 * (nδ + 100) with hNδ
  have hNδ25 : 25 ≤ Nδ := by omega
  set D₀ : ℝ := 1024 * (3 * (Nδ : ℝ) + 5) with hD₀
  have hD₀0 : 0 ≤ D₀ := by positivity
  set ε : ℝ := (4 * (nO : ℝ) + 20) * D₀ + 4 with hε
  have hε0 : 0 < ε := by positivity
  set τ : ℝ := (q' + q) / 2 with hτ
  have hq0 : 0 < q := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hτq : τ < q := by rw [hτ]; linarith
  have hq'τ : q' ≤ τ := by rw [hτ]; linarith
  set ε₀ : ℝ := min (Real.log 2) (Real.log (q / τ)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (Real.log_pos one_lt_two) (Real.log_pos ((one_lt_div hτ0).2 hτq))
  set c : ℝ := min (min (min (1 / 2) cκ) (min τ C₀')) (min (min Cn' env') (ε₀ / (4 * ε))) with hc
  have hc0 : 0 < c := by
    simp only [hc, lt_min_iff]; refine ⟨⟨⟨by norm_num, hcκ⟩, hτ0, hC₀⟩, ⟨hCn, henv⟩, by positivity⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 (contact_eventually cκ Cκ c hcκ hCκ hc0)
  refine ⟨2, M₀, two_pos, ?_⟩
  intro M hM Y hY1 hY2 E hE L _ hL j n g k₀ k₁ Φ P _ c₀ hΦ hj hk h0 h1 hn hP0 hP1 Gr A hA hprem
  obtain ⟨hM8, hV, hlogP, hCl2, hCl, hcM, hexpP, hPbig, htail⟩ := hM₀ M hM
  -- the scales
  have hM0 : 0 < M := by linarith
  set Pm := transP M with hPm
  have hPm1 : 1 ≤ Pm := by linarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  set t := Real.exp (-Pm) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hc12 : c ≤ 1 / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcκc : c ≤ cκ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcτ : c ≤ τ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcC₀ : c ≤ C₀' := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcCn : c ≤ Cn' := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcenv : c ≤ env' := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcε : c ≤ ε₀ / (4 * ε) := (min_le_right _ _).trans (min_le_right _ _)
  have ht1 : t ≤ 1 / 2 := hexpP.trans hc12
  set η := etaF M with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hηt : η = t ^ 128 := by
    rw [hη, etaF, ← hPm, ht, ← Real.exp_natCast_mul]; ring_nf
  have hηle : η ≤ t := by
    rw [hηt]; exact pow_le_of_le_one ht0.le (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := hηle.trans ht1
  set u := η⁻¹ with hu
  have hueq : u = Real.exp (128 * Pm) := by
    rw [hu, hη, etaF, ← hPm, ← Real.exp_neg]; ring_nf
  have hu0 : 0 < u := inv_pos.2 hη0
  have hu2 : 2 ≤ u := by
    rw [hu, le_inv_comm₀ (by norm_num) hη0]; linarith
  have hu1 : 1 ≤ u := by linarith
  have hηu : η = u⁻¹ := by rw [hu, inv_inv]
  -- the trial mass and `Y`
  obtain ⟨hm1, hm2⟩ := trialMass_bounds hM0 (by linarith : Real.log M ≤ 128 * Pm)
  set 𝔪 := trialMass M with h𝔪
  have hY0 : 0 < Y := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  set γ := Y / 𝔪 with hγ
  have hγ0 : 0 < γ := div_pos hY0 h𝔪0
  have hY𝔪 : 1 ≤ Y * 𝔪 := by
    have : cκ * (M / 2) ≤ Y * 𝔪 := mul_le_mul hY1 hm1 (by positivity) hY0.le
    linarith
  have hYsq : Y ^ 2 ≤ 𝔪 := by
    have : Y ^ 2 ≤ (Cκ * Real.log M) ^ 2 := pow_le_pow_left₀ hY0.le hY2 2
    linarith
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one h𝔪0]; linarith
  have hYP : Y ≤ Cκ * Pm := hY2.trans (mul_le_mul_of_nonneg_left (by linarith) hCκ.le)
  -- the volume
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hVL : logVol .transmission M = 1 + Real.log ((L : ℝ) ^ 2) := by
    rw [logVol, hostVol, ← hL]; push_cast; rfl
  rw [hVL] at hV
  have hL2u : u ≤ (L : ℝ) ^ 2 := by
    rw [hueq, ← Real.exp_log (by positivity : (0 : ℝ) < (L : ℝ) ^ 2)]
    exact Real.exp_le_exp.2 (by linarith [hV.1])
  have hL2le : (L : ℝ) ^ 2 ≤ u ^ 2 := by
    rw [hueq, ← Real.exp_natCast_mul, ← Real.exp_log (by positivity : (0 : ℝ) < (L : ℝ) ^ 2)]
    exact Real.exp_le_exp.2 (by push_cast; linarith [hV.2])
  have hLu : (L : ℝ) ≤ u ^ 2 := le_trans (le_self_pow₀ hL1 (by norm_num)) hL2le
  -- the envelope constant `K = η_f^{−(3N_δ+5)}`
  set δ := η ^ Nδ with hδ
  have hδ0 : 0 < δ := pow_pos hη0 _
  have hδu : δ = (u ^ Nδ)⁻¹ := by rw [hδ, hηu, inv_pow]
  have hδ1 : δ ≤ 1 := pow_le_one₀ hη0.le (by linarith)
  set K := u ^ (3 * Nδ + 5) with hK
  set Bv := 2 * u ^ 25 + 1 with hBv
  have hupow : ∀ a b : ℕ, a ≤ b → u ^ a ≤ u ^ b := fun a b hab => pow_le_pow_right₀ hu1 hab
  have hK2 : 2 ≤ K := hu2.trans (by simpa using hupow 1 (3 * Nδ + 5) (by omega))
  have hKL : (L : ℝ) ≤ K := hLu.trans (hupow 2 _ (by omega))
  have hKu : u ≤ K := by simpa using hupow 1 (3 * Nδ + 5) (by omega)
  have hYu : 1 / Y ≤ u := by
    rw [div_le_iff₀ hY0, hu, ← div_eq_inv_mul, le_div_iff₀ hη0, one_mul]
    linarith [hηle.trans (hexpP.trans hcκc)]
  have hKG : 1 / (Y * δ) ≤ K := by
    calc 1 / (Y * δ) = 1 / Y * u ^ Nδ := by rw [hδu]; field_simp
      _ ≤ u * u ^ Nδ := mul_le_mul_of_nonneg_right hYu (by positivity)
      _ = u ^ (Nδ + 1) := by ring
      _ ≤ K := hupow _ _ (by omega)
  have hPexp : 196 * Cκ * Pm ≤ u ^ 5 := by
    have e1 : Pm ≤ Real.exp Pm := by linarith [Real.add_one_le_exp Pm]
    have e2 : u ^ 5 = Real.exp Pm * Real.exp Pm * Real.exp (638 * Pm) := by
      rw [hueq, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have e3 : 1 ≤ Real.exp (638 * Pm) := Real.one_le_exp (by linarith)
    rw [e2]
    calc 196 * Cκ * Pm ≤ Pm * Pm := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ Real.exp Pm * Real.exp Pm := mul_le_mul e1 e1 (by linarith) (Real.exp_pos _).le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) e3
  have hKy : Y * (9 + Bv + δ + 1 / δ) ^ 2 / δ ≤ K := by
    have hN : (1 : ℝ) ≤ u ^ Nδ := one_le_pow₀ hu1
    have h25 : u ^ 25 ≤ u ^ Nδ := hupow _ _ hNδ25
    have hs : 9 + Bv + δ + 1 / δ ≤ 14 * u ^ Nδ := by
      rw [hδu, one_div, inv_inv, hBv]
      have : (u ^ Nδ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
      linarith
    have hs0 : 0 ≤ 9 + Bv + δ + 1 / δ := by positivity
    calc Y * (9 + Bv + δ + 1 / δ) ^ 2 / δ = Y * (9 + Bv + δ + 1 / δ) ^ 2 * u ^ Nδ := by
          rw [hδu, div_inv_eq_mul]
      _ ≤ (Cκ * Pm) * (14 * u ^ Nδ) ^ 2 * u ^ Nδ := by gcongr
      _ = 196 * Cκ * Pm * u ^ (3 * Nδ) := by ring
      _ ≤ u ^ 5 * u ^ (3 * Nδ) := mul_le_mul_of_nonneg_right hPexp (by positivity)
      _ = K := by rw [hK]; ring
  have hηK : ∀ x : ℝ, c ≤ x → 1 ≤ x * K := fun x hx => by
    have hx : η ≤ x := hηle.trans (hexpP.trans hx)
    calc (1 : ℝ) = η * u := by rw [hu, mul_inv_cancel₀ hη0.ne']
      _ ≤ x * K := mul_le_mul hx hKu hu0.le (by linarith)
  have henv1 : 1 ≤ env' * etaF M ^ (-(1 / 100 : ℝ)) := by
    have e1 : etaF M ^ (-(1 / 100 : ℝ)) = Real.exp (128 / 100 * Pm) := by
      rw [etaF, ← hPm, ← Real.exp_mul]; ring_nf
    rw [e1]
    have : t ≤ env' := hexpP.trans hcenv
    calc (1 : ℝ) = t * Real.exp Pm := by rw [ht, ← Real.exp_add]; simp
      _ ≤ env' * Real.exp (128 / 100 * Pm) :=
          mul_le_mul this (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le henv.le
  set R := Real.exp (Pm / 8) with hR
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hKℓ : Real.log K ≤ D₀ * Real.log (2 + R) := by
    have e1 : Real.log K = (3 * Nδ + 5 : ℕ) * (128 * Pm) := by
      rw [hK, Real.log_pow, hueq, Real.log_exp]
    have e2 : Pm / 8 ≤ Real.log (2 + R) := by
      rw [← Real.log_exp (Pm / 8)]
      exact Real.log_le_log (Real.exp_pos _) (by rw [← hR]; linarith)
    rw [e1, hD₀]
    push_cast
    have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 1024 * (3 * (Nδ : ℝ) + 5))
    linarith
  set θ := η ^ 20 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hΛ : ε * (Real.log (2 + R) * θ + contact_tail R) ≤ ε₀ := by
    have e1 : Real.log (2 + R) ≤ 1 + R := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + R); linarith
    have e2 : R * t ≤ 1 := by
      rw [hR, ht, ← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    have e3 : θ ≤ t ^ 2 := by
      calc θ = η ^ 20 := rfl
        _ ≤ η ^ 2 := pow_le_pow_of_le_one hη0.le (by linarith) (by norm_num)
        _ ≤ t ^ 2 := pow_le_pow_left₀ hη0.le hηle 2
    have e4 : Real.log (2 + R) * θ ≤ 2 * t := by
      have hl0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
      calc Real.log (2 + R) * θ ≤ (1 + R) * t ^ 2 := mul_le_mul e1 e3 hθ0 (by positivity)
        _ = t ^ 2 + (R * t) * t := by ring
        _ ≤ t + 1 * t := by
            have h1 : t ^ 2 ≤ t := by
              rw [sq]; exact mul_le_of_le_one_left ht0.le (by linarith)
            have h2 : (R * t) * t ≤ 1 * t := mul_le_mul_of_nonneg_right e2 ht0.le
            linarith
        _ = 2 * t := by ring
    have e5 : contact_tail R ≤ c := htail
    have e6 : 2 * t + c ≤ ε₀ / ε := by
      have : t ≤ c := hexpP
      have h4 : c ≤ ε₀ / (4 * ε) := hcε
      have h5 : ε₀ / (4 * ε) = ε₀ / ε / 4 := by field_simp
      have h6 : 0 ≤ ε₀ / ε := by positivity
      linarith
    calc ε * (Real.log (2 + R) * θ + contact_tail R) ≤ ε * (ε₀ / ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ = ε₀ := by field_simp
  have hloss2 : Real.exp (ε * (Real.log (2 + R) * θ + contact_tail R)) ≤ 2 := by
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (hΛ.trans (min_le_left _ _))
      _ = 2 := Real.exp_log two_pos
  have hlossq : τ * Real.exp (ε * (Real.log (2 + R) * θ + contact_tail R)) ≤ q := by
    calc _ ≤ τ * Real.exp (Real.log (q / τ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hΛ.trans (min_le_right _ _))) hτ0.le
      _ = q := by rw [Real.exp_log (div_pos hq0 hτ0)]; field_simp
  -- the history is measurable
  have hgp : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  have hVi : Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ctHistVi Y γ g k₀ k₁ ω := by
    unfold ctHistVi
    have h1 := contact_gridZ_meas (L := L) g γ k₁
    have h2 := contact_gridZ_meas (L := L) g γ k₀
    fun_prop
  have hΦω : Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) :=
    hΦ.1.comp (hVi.prodMk ((measurable_pi_apply k₁).comp measurable_fst))
  have hpot : ∀ k, Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ctHistPot Y γ g k₀ k₁ Φ ω k := fun k => by
    unfold ctHistPot
    have h1 := contact_gridZ_meas (L := L) g γ k
    have h2 := contact_gridZ_meas (L := L) g γ k₁
    have h3 : Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
        (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 := measurable_fst.comp hΦω
    fun_prop
  have hstr : Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ctHistStr Y γ g k₀ k₁ Φ ω := measurable_snd.comp hΦω
  have hσ1 : markProb M ≤ 1 := by
    rw [markProb, ← hPm]; exact Real.exp_le_one_iff.2 (by linarith)
  have hstr01 : ∀ ω x, 0 ≤ ctHistStr Y γ g k₀ k₁ Φ ω x ∧ ctHistStr Y γ g k₀ k₁ Φ ω x ≤ 1 :=
    fun ω x => by
      unfold ctHistStr
      rcases hΦ.2.2.2 (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) x with h | ⟨-, h⟩
      · rw [h]; norm_num
      · rw [h]; exact ⟨(Real.exp_pos _).le, hσ1⟩
  -- the failure set on `Ω × ℝ`
  set env := env' * etaF M ^ (-(1 / 100 : ℝ)) with henvdef
  set F : Set (GridSpace (Site L) n (fun _ => Site L → ℝ) × ℝ) := {p | ∃ k : ℕ,
    (k₁ : ℕ) ≤ k ∧ k ≤ n ∧ ¬ CtRegTests (ctRegState Y E δ γ (gridTime g k)
      (ctHistPot Y γ g k₀ k₁ Φ p.1 k) (ctHistStr Y γ g k₀ k₁ Φ p.1) (p.2 : ℂ))
      q' env C₀' Cn' nO (Gr k)} with hF
  have hFm : MeasurableSet F := by
    have e : F = ⋃ k : ℕ, ({_p | (k₁ : ℕ) ≤ k ∧ k ≤ n} ∩ {p : GridSpace (Site L) n
        (fun _ => Site L → ℝ) × ℝ | CtRegTests (ctRegState Y E δ γ (gridTime g k)
          (ctHistPot Y γ g k₀ k₁ Φ p.1 k) (ctHistStr Y γ g k₀ k₁ Φ p.1) (p.2 : ℂ))
          q' env C₀' Cn' nO (Gr k)}ᶜ) := by
      ext p; simp only [hF, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff, and_assoc]
    rw [e]
    refine MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter (MeasurableSet.compl ?_)
    exact contact_state_meas Y E δ γ (gridTime g k) hδ0 (by rw [remVar]; positivity) _ _
      (hpot k) hstr (fun ω x => (hstr01 ω x).1) (fun d => CtRegTests d q' env C₀' Cn' nO (Gr k))
      (contact_tests_meas _ _ _ _ _ _ _ _)
  -- Fubini–Markov
  set I : Set ℝ := {z | |z| ≤ R} with hI
  have hIm : MeasurableSet I := measurableSet_le (by fun_prop) measurable_const
  have hAm : MeasurableSet A := gridPast_le _ A hA
  have hθpos : (0 : ℝ≥0∞) < ENNReal.ofReal θ := ENNReal.ofReal_pos.2 (by positivity)
  have hFM := fubini_markov (gridMeasure (ι := Site L) P) A hAm F hFm I hIm harmLow prob_le_one
    (ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))) (ENNReal.ofReal θ) hθpos ENNReal.ofReal_ne_top
    (fun z hz => hprem z hz)
  -- the seed event
  set lam := u ^ 25 with hlam
  have hlam0 : 0 < lam := by positivity
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set v₀ : NNReal := Real.toNNReal ((1 - Real.exp (-j) / Y) / 𝔪) with hv₀
  have hv₀1 : (v₀ : ℝ) ≤ 1 := by
    rw [hv₀, Real.coe_toNNReal']
    refine max_le ?_ zero_le_one
    have : 0 < Real.exp (-j) / Y := div_pos (Real.exp_pos _) hY0
    rw [div_le_one h𝔪0]; linarith
  have hseed := contact_seed_tail P k₀ v₀ hP0 lam hlam0
  -- the event of a large increment after `k₀`
  have hk₀n : k₀ < Fin.last n := lt_of_lt_of_le hk (Fin.le_last _)
  have hk₀n' : (k₀ : ℕ) < n := by simpa [Fin.lt_def] using hk₀n
  set Sv := ∑ m ∈ Finset.Ico (k₀ : ℕ) n, g.stepVarN γ m with hSv
  have hSv_eq : Sv = remVar γ (g.time k₀) - remVar γ (g.time (Fin.last n)) := by
    rw [hSv, ← contact_telescope g γ k₀ (Fin.last n) hk₀n.le, Fin.val_last]
  have hSv0 : 0 < Sv := by
    rw [hSv_eq, remVar, remVar, ← mul_sub]
    refine mul_pos hγ0 (sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg (g.strictMono hk₀n))))
  have hSvY : Sv ≤ Y ^ 2 := by
    have e1 : Sv ≤ γ * Real.exp (-j) := by
      rw [hSv_eq, remVar, remVar, h0]
      have := mul_pos hγ0 (Real.exp_pos (-g.time (Fin.last n))); linarith
    have e2 : γ * Real.exp (-j) ≤ γ * Y := mul_le_mul_of_nonneg_left hj.le hγ0.le
    have e3 : γ * Y ≤ Y ^ 2 := by
      rw [hγ, div_mul_eq_mul_div, div_le_iff₀ h𝔪0, ← sq]
      exact le_mul_of_one_le_right (sq_nonneg _) h𝔪1
    linarith
  have hZ := grid_maximal (l := L) P g γ hγ0 (k₀ : ℕ) Set.univ
    (@MeasurableSet.univ _ (gridPast (k₀ : ℕ))) (Y * lam) (by positivity)
  -- outside the three bad events the tests hold at `−i`
  have hincl : A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
      ¬ CtRegTests (ctRegState Y E δ γ (gridTime g k) (ctHistPot Y γ g k₀ k₁ Φ ω k)
        (ctHistStr Y γ g k₀ k₁ Φ ω) (-Complex.I)) q (4 * env) (2 * C₀') (4 * Cn') nO (Gr k)} ⊆
      (A ∩ {ω | ENNReal.ofReal θ < harmLow ({z | (ω, z) ∈ F} ∩ I)}) ∪
        {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) | ∃ x, lam ≤ |ω.1 k₀ x|} ∪
        (Set.univ ∩ {ω | ∃ k, (k₀ : ℕ) ≤ k ∧ k ≤ n ∧ ∃ x, Y * lam ≤
          |∑ m ∈ Finset.Ico (k₀ : ℕ) k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|}) := by
    rintro ω ⟨hωA, k, hk1, hkn, hfail⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      not_or, not_and, not_lt, not_exists, not_le] at hcon
    obtain ⟨⟨hH, hseedω⟩, hZω⟩ := hcon
    have hHω := hH hωA
    apply hfail
    -- the node time
    have hk₀k : (k₀ : ℕ) ≤ k := le_trans (Fin.lt_def.1 hk).le hk1
    have hsk : gridTime g k = g.time ⟨k, Nat.lt_succ_of_le hkn⟩ := by
      simp only [gridTime, min_eq_left hkn]
    have hs0 : 0 ≤ gridTime g k := by
      rw [hsk, ← g.time_zero]; exact g.strictMono.monotone (Fin.zero_le _)
    have hsj : j ≤ gridTime g k := by
      rw [hsk, ← h0]; exact g.strictMono.monotone (Fin.le_def.2 hk₀k)
    have hes1 : Real.exp (-gridTime g k) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hesY : Real.exp (-gridTime g k) ≤ Y :=
      (Real.exp_le_exp.2 (by linarith)).trans hj.le
    -- the potential
    have hpotx : ∀ x, ctHistPot Y γ g k₀ k₁ Φ ω k x = ω.1 k₀ x +
        (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 x +
        Y⁻¹ * ∑ m ∈ Finset.Ico (k₀ : ℕ) k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x := by
      intro x
      have hk₀₁ : (k₀ : ℕ) ≤ k₁ := (Fin.lt_def.1 hk).le
      simp only [ctHistPot, ctHistVi, ctGridZ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      rw [Finset.sum_Ico_eq_sub _ hk₀k]
      ring
    have hv : ∀ x, |ctHistPot Y γ g k₀ k₁ Φ ω k x| ≤ Bv := by
      intro x
      rw [hpotx x]
      have e1 : |ω.1 k₀ x| < lam := hseedω x
      have e2 : |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 x| ≤ 1 := by
        refine (hΦ.2.2.1 _ x).trans ?_
        have : Real.exp (-transP M + transP M / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by rw [← hPm]; linarith)
        calc markProb M * Real.exp (-transP M + transP M / 2) ≤ 1 * 1 :=
              mul_le_mul hσ1 this (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      have e3 := hZω k hk₀k hkn x
      have e4 : |Y⁻¹ * ∑ m ∈ Finset.Ico (k₀ : ℕ) k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|
          ≤ lam := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hY0), inv_mul_le_iff₀ hY0]; exact e3.le
      calc _ ≤ |ω.1 k₀ x + (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 x| + |Y⁻¹ *
            ∑ m ∈ Finset.Ico (k₀ : ℕ) k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x| :=
            abs_add_le _ _
        _ ≤ |ω.1 k₀ x| + |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 x| + |Y⁻¹ *
            ∑ m ∈ Finset.Ico (k₀ : ℕ) k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x| := by
            gcongr; exact abs_add_le _ _
        _ ≤ Bv := by rw [hBv]; linarith
    refine contact_node Y E δ γ (gridTime g k) Bv K D₀ R θ q' q τ env C₀' Cn' nO (Gr k)
      {z | (ω, z) ∈ F} _ _ hY0 hδ0 hγ0 hE (fun x => (hstr01 ω x).1) (fun x => (hstr01 ω x).2) hv
      ?_ ?_ ?_ ?_ hKG hKy hK2 hKL hτ0 (hηK τ hcτ) hq'0 hq'τ henv1 hC₀ (hηK C₀' hcC₀) hCn
      (hηK Cn' hcCn) hD₀0 hKℓ hR0 hθ0 (measurable_prodMk_left hFm) hHω ?_ hloss2 hlossq
    · rw [remVar, div_le_one (by positivity)]
      calc γ * Real.exp (-gridTime g k) ≤ γ * 1 := mul_le_mul_of_nonneg_left hes1 hγ0.le
        _ = Y / 𝔪 := by rw [mul_one]
        _ ≤ Y ^ 2 := by
          rw [div_le_iff₀ h𝔪0]
          calc Y = Y * 1 := (mul_one Y).symm
            _ ≤ Y * (Y * 𝔪) := mul_le_mul_of_nonneg_left hY𝔪 hY0.le
            _ = Y ^ 2 * 𝔪 := by ring
    · rw [remVar]
      calc γ * Real.exp (-gridTime g k) ≤ γ * Y := mul_le_mul_of_nonneg_left hesY hγ0.le
        _ = Y ^ 2 / 𝔪 := by rw [hγ]; ring
        _ ≤ 1 := by rw [div_le_one h𝔪0]; exact hYsq
    · rw [remVar]
      calc γ * Real.exp (-gridTime g k) * (1 / γ) = Real.exp (-gridTime g k) := by
            field_simp
        _ ≤ 1 := hes1
    · rw [remVar]
      calc γ * Real.exp (-gridTime g k) / (1 / γ) = γ ^ 2 * Real.exp (-gridTime g k) := by
            field_simp
        _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hγ0.le hγ1) hes1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    · intro x hx hxB
      by_contra hT
      exact hxB ⟨k, hk1, hkn, hT⟩
  -- the three bounds
  have hη28 : η ^ 28 ≤ 1 / 8 := by
    calc η ^ 28 ≤ η ^ 3 := pow_le_pow_of_le_one hη0.le (by linarith) (by norm_num)
      _ ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hη0.le hη1 3
      _ = 1 / 8 := by norm_num
  have hη48 : η ^ 48 ≤ η ^ 20 / 8 := by
    calc η ^ 48 = η ^ 20 * η ^ 28 := by ring
      _ ≤ η ^ 20 * (1 / 8) := mul_le_mul_of_nonneg_left hη28 (by positivity)
      _ = η ^ 20 / 8 := by ring
  have hupowη : ∀ a : ℕ, u ^ a * η ^ a = 1 := fun a => by
    rw [← mul_pow, hu, inv_mul_cancel₀ hη0.ne', one_pow]
  have hb1 : ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ)) / ENNReal.ofReal θ *
      gridMeasure (ι := Site L) P A ≤ ENNReal.ofReal (η ^ 20) := by
    have hθp : 0 < θ := by positivity
    rw [← ENNReal.ofReal_div_of_pos hθp]
    calc _ ≤ ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ) / θ) * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ) / θ) := mul_one _
      _ ≤ ENNReal.ofReal (η ^ 20) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : ((L : ℝ) ^ 2) ^ (-60 : ℝ) ≤ u ^ (-60 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hu0 hL2u (by norm_num)
        have e2 : u ^ (-60 : ℝ) = η ^ 60 := by
          rw [Real.rpow_neg hu0.le, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, hu, inv_pow, inv_inv]
        rw [div_le_iff₀ hθp, hθ]
        calc ((L : ℝ) ^ 2) ^ (-60 : ℝ) ≤ η ^ 60 := e1.trans e2.le
          _ = η ^ 20 * η ^ 20 * η ^ 20 := by ring
          _ ≤ η ^ 20 * 1 * η ^ 20 := by gcongr; exact pow_le_one₀ hη0.le (by linarith)
          _ = η ^ 20 * η ^ 20 := by ring
  have hb2 : ENNReal.ofReal ((L : ℝ) ^ 2 * v₀ / lam ^ 2) ≤ ENNReal.ofReal (η ^ 20 / 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hl2 : lam ^ 2 = u ^ 50 := by rw [hlam, ← pow_mul]
    rw [hl2, div_le_iff₀ (by positivity)]
    calc (L : ℝ) ^ 2 * v₀ ≤ u ^ 2 * 1 := mul_le_mul hL2le hv₀1 (by positivity) (by positivity)
      _ = u ^ 50 * η ^ 48 := by
          rw [mul_one, show (50 : ℕ) = 2 + 48 by norm_num, pow_add, mul_assoc, hupowη, mul_one]
      _ ≤ u ^ 50 * (η ^ 20 / 2) := by
          gcongr; linarith [hη48, (by positivity : (0 : ℝ) ≤ η ^ 20)]
      _ = η ^ 20 / 2 * u ^ 50 := by ring
  have hb3 : ENNReal.ofReal (2 * (L : ℝ) ^ 2 * Real.exp (-(Y * lam) ^ 2 /
      (2 * ∑ m ∈ Finset.Ico (k₀ : ℕ) n, g.stepVarN γ m))) *
      gridMeasure (ι := Site L) P Set.univ ≤ ENNReal.ofReal (η ^ 20 / 2) := by
    rw [measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hSv]
    have hl2 : lam ^ 2 = u ^ 50 := by rw [hlam, ← pow_mul]
    have e1 : -(Y * lam) ^ 2 / (2 * Sv) ≤ -(lam ^ 2 / 2) := by
      rw [neg_div, neg_le_neg_iff, mul_pow]
      calc lam ^ 2 / 2 = Y ^ 2 * lam ^ 2 / (2 * Y ^ 2) := by field_simp
        _ ≤ Y ^ 2 * lam ^ 2 / (2 * Sv) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have e2 : Real.exp (-(lam ^ 2 / 2)) ≤ 2 * η ^ 50 := by
      have hx : lam ^ 2 / 2 ≤ Real.exp (lam ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (lam ^ 2 / 2)]
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      calc (1 : ℝ) = lam ^ 2 / 2 * (2 * η ^ 50) := by rw [hl2]; linear_combination -(hupowη 50)
        _ ≤ Real.exp (lam ^ 2 / 2) * (2 * η ^ 50) := by gcongr
        _ = 2 * η ^ 50 * Real.exp (lam ^ 2 / 2) := by ring
    calc 2 * (L : ℝ) ^ 2 * Real.exp (-(Y * lam) ^ 2 / (2 * Sv))
        ≤ 2 * u ^ 2 * (2 * η ^ 50) := by
          gcongr
          exact (Real.exp_le_exp.2 e1).trans e2
      _ = 4 * (u ^ 2 * η ^ 2) * η ^ 48 := by ring
      _ = 4 * η ^ 48 := by rw [hupowη, mul_one]
      _ ≤ η ^ 20 / 2 := by linarith
  calc gridMeasure (ι := Site L) P (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
      ¬ CtRegTests (ctRegState Y E δ γ (gridTime g k) (ctHistPot Y γ g k₀ k₁ Φ ω k)
        (ctHistStr Y γ g k₀ k₁ Φ ω) (-Complex.I)) q (4 * env) (2 * C₀') (4 * Cn') nO (Gr k)})
      ≤ gridMeasure (ι := Site L) P ((A ∩ {ω | ENNReal.ofReal θ <
          harmLow ({z | (ω, z) ∈ F} ∩ I)}) ∪
        {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) | ∃ x, lam ≤ |ω.1 k₀ x|} ∪
        (Set.univ ∩ {ω | ∃ k, (k₀ : ℕ) ≤ k ∧ k ≤ n ∧ ∃ x, Y * lam ≤
          |∑ m ∈ Finset.Ico (k₀ : ℕ) k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|})) :=
        measure_mono hincl
    _ ≤ gridMeasure (ι := Site L) P (A ∩ {ω | ENNReal.ofReal θ <
          harmLow ({z | (ω, z) ∈ F} ∩ I)}) +
        gridMeasure (ι := Site L) P
          {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) | ∃ x, lam ≤ |ω.1 k₀ x|} +
        gridMeasure (ι := Site L) P (Set.univ ∩ {ω | ∃ k, (k₀ : ℕ) ≤ k ∧ k ≤ n ∧ ∃ x, Y * lam ≤
          |∑ m ∈ Finset.Ico (k₀ : ℕ) k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|}) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (η ^ 20) + ENNReal.ofReal (η ^ 20 / 2) + ENNReal.ofReal (η ^ 20 / 2) :=
        add_le_add (add_le_add (hFM.trans hb1) (hseed.trans hb2)) (hZ.trans hb3)
    _ = ENNReal.ofReal (2 * η ^ 20) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf


/-- The contact bound: if the regularized tests hold at every real `z` with `|z| ≤ e^{P/8}`
with field threshold `env′η_f^{−1/100}` outside a relative `V_*^{−60}` part of `A`, they hold at
`z = −i` with the doubled and quadrupled thresholds outside probability `O(η_f^{20})`. -/
theorem ct_contact' (q' q env' C₀' Cn' cκ Cκ : ℝ) (nO nδ : ℕ) (hq : 0 ≤ q' ∧ q' < q ∧ q < 1)
    (henv : 0 < env') (hC₀ : 0 < C₀') (hCn : 0 < Cn') (hc : 0 < cκ ∧ cκ ≤ Cκ) :
    ∃ C M₀ : ℝ, 0 < C ∧ ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
    ∀ E : ℝ, |E| ≤ 4 → ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
    ∀ (j : ℝ) (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
      (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (c₀ : Site L), CtShiftProps M L c₀ Φ → Real.exp (-j) < Y → k₀ < k₁ →
      g.time k₀ = j → g.time k₁ = markTime M Y →
      g.time (Fin.last n) = obsTime .transmission M Y →
      P k₀ = Measure.pi (fun _ : Site L =>
        gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M))) →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
    ∀ (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      MeasurableSet[gridPast k₁] A →
      (∀ z : ℝ, |z| ≤ Real.exp (transP M / 8) →
        gridMeasure P (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
          ¬ CtRegTests (ctRegState Y E (etaF M ^ (100 * (nδ + 100))) (Y / trialMass M)
              (gridTime g k) (ctHistPot Y (Y / trialMass M) g k₀ k₁ Φ ω k)
              (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω) (z : ℂ))
            q' (env' * etaF M ^ (-(1 / 100 : ℝ))) C₀' Cn' nO (Gr k)}) ≤
          ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ)) * gridMeasure P A) →
      gridMeasure P (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
          ¬ CtRegTests (ctRegState Y E (etaF M ^ (100 * (nδ + 100))) (Y / trialMass M)
              (gridTime g k) (ctHistPot Y (Y / trialMass M) g k₀ k₁ Φ ω k)
              (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω) (-Complex.I))
            q (4 * (env' * etaF M ^ (-(1 / 100 : ℝ)))) (2 * C₀') (4 * Cn') nO (Gr k)}) ≤
        ENNReal.ofReal (C * etaF M ^ 20) := by
  exact contact_main q' q env' C₀' Cn' cκ Cκ nO nδ hq henv hC₀ hCn hc

end Anderson2D.Native
