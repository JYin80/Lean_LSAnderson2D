module

public import AndersonEdge.Dense.Resolvent
public import AndersonEdge.Dense.Gauss
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Moments of the resolvent at the scattering width

The estimates (75.1) [up:eq1] and (75.2) [up:eq2], and the bound of the centred diagonal
`Z_x = G_xx - E G_xx` that follows from (75.3) [up:eq3]. The heights are `η_j = 4^j η`, the
exponents `p_j = 4^j p₀`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Preliminaries -/

/-- The law of the site variables is a probability measure, §75 [dense]. -/
private theorem denseMom_prob : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw; infer_instance

/-- The entries of `G` are continuous in the sample, §75 [dense]. -/
private theorem denseMom_cont (M E : ℝ) {η : ℝ} (hη : 0 < η) (x y : Site l) :
    Continuous fun ω : Site l → ℝ => denseG M E η ω x y :=
  (denseG_deriv hη x y).1.continuous

/-- The weighted Jensen inequality in the proof of (75.1) [up:eq1], for weights of total mass at
most `W`. -/
private theorem denseMom_jensen {ι : Type*} (s : Finset ι) {q W : ℝ} (hq : 1 ≤ q) (w z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) (hW : ∑ i ∈ s, w i ≤ W) :
    (∑ i ∈ s, w i * z i) ^ q ≤ W ^ (q - 1) * ∑ i ∈ s, w i * z i ^ q := by
  have hq0 : 0 < q := by linarith
  have h0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => hw i
  have h1 : 0 ≤ ∑ i ∈ s, w i * z i ^ q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hz i) _)
  have h2 : 0 ≤ ∑ i ∈ s, w i * z i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)
  calc (∑ i ∈ s, w i * z i) ^ q
      ≤ ((∑ i ∈ s, w i) ^ (1 - q⁻¹) * (∑ i ∈ s, w i * z i ^ q) ^ q⁻¹) ^ q :=
        Real.rpow_le_rpow h2 (Real.inner_le_weight_mul_Lp_of_nonneg s hq w z hw hz) hq0.le
    _ = (∑ i ∈ s, w i) ^ (q - 1) * ∑ i ∈ s, w i * z i ^ q := by
        rw [Real.mul_rpow (Real.rpow_nonneg h0 _) (Real.rpow_nonneg h1 _), ← Real.rpow_mul h0,
          Real.rpow_inv_rpow h1 hq0.ne', sub_mul, one_mul, inv_mul_cancel₀ hq0.ne']
    _ ≤ W ^ (q - 1) * ∑ i ∈ s, w i * z i ^ q :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 hW (by linarith)) h1

/-- The inequality `a^{2q-1} b^q ≤ a^{3q-1} + b^{3q-1}` in the proof of (75.1) [up:eq1]. -/
private theorem denseMom_young {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) :
    a ^ (2 * q - 1) * b ^ q ≤ a ^ (3 * q - 1) + b ^ (3 * q - 1) := by
  have e : 3 * q - 1 = (2 * q - 1) + q := by ring
  rcases le_total a b with h | h
  · refine le_trans ?_ (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _))
    rw [e, Real.rpow_add hb]
    gcongr
    linarith
  · refine le_trans ?_ (le_add_of_nonneg_right (Real.rpow_nonneg hb.le _))
    rw [e, Real.rpow_add ha]
    gcongr

/-- The pointwise form of (75.1) [up:eq1], before the use of stationarity. -/
private theorem denseMom_point (M E : ℝ) {η q : ℝ} (hη : 0 < η) (hq : 1 ≤ q) (ω : Site l → ℝ)
    (x : Site l) :
    (η * ∑ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 4) ^ q ≤
      (9 / 4) ^ (q - 1) * 9 ^ q *
        ((∑ y, η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
            (denseG M E (4 * η) ω x x).im ^ (3 * q - 1)) +
          ∑ y, η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
            (denseG M E (4 * η) ω y y).im ^ (3 * q - 1)) := by
  set D := denseG M E η ω - denseG M E (4 * η) ω with hD
  set Y : Site l → ℝ := fun y => (denseG M E (4 * η) ω y y).im with hY
  have hYp : ∀ y, 0 < Y y := (denseG_row (M := M) (E := E) (by positivity : 0 < 4 * η) ω).2.2.1
  obtain ⟨h1, h2⟩ := denseG_diff (M := M) (E := E) hη ω x
  have hW : ∑ y, η * ‖D x y‖ ^ 2 ≤ 9 / 4 * Y x := by
    rw [← Finset.mul_sum]
    calc η * ∑ y, ‖D x y‖ ^ 2 ≤ η * (9 / 4 * Y x / η) := mul_le_mul_of_nonneg_left h2 hη.le
      _ = 9 / 4 * Y x := by field_simp
  have hJ := denseMom_jensen Finset.univ hq (fun y => η * ‖D x y‖ ^ 2) (fun y => ‖D x y‖ ^ 2)
    (fun y => by positivity) (fun y => by positivity) hW
  have e1 : η * ∑ y, ‖D x y‖ ^ 4 = ∑ y, η * ‖D x y‖ ^ 2 * ‖D x y‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hx := hYp x
  rw [e1]
  refine hJ.trans ?_
  rw [Real.mul_rpow (by norm_num) hx.le, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h3 : (‖D x y‖ ^ 2) ^ q ≤ 9 ^ q * (Y x ^ q * Y y ^ q) := by
    rw [← Real.mul_rpow hx.le (hYp y).le, ← Real.mul_rpow (by norm_num)
      (mul_nonneg hx.le (hYp y).le), ← mul_assoc]
    exact Real.rpow_le_rpow (by positivity) (h1 y) (by linarith)
  have h4 : Y x ^ (q - 1) * Y x ^ q = Y x ^ (2 * q - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have h5 := denseMom_young hx (hYp y) hq
  calc (9 / 4 : ℝ) ^ (q - 1) * Y x ^ (q - 1) * (η * ‖D x y‖ ^ 2 * (‖D x y‖ ^ 2) ^ q)
      ≤ (9 / 4 : ℝ) ^ (q - 1) * Y x ^ (q - 1) *
          (η * ‖D x y‖ ^ 2 * (9 ^ q * (Y x ^ q * Y y ^ q))) := by
        have := Real.rpow_nonneg hx.le (q - 1)
        gcongr
    _ = (9 / 4 : ℝ) ^ (q - 1) * 9 ^ q * (η * ‖D x y‖ ^ 2 *
          ((Y x ^ (q - 1) * Y x ^ q) * Y y ^ q)) := by ring
    _ ≤ (9 / 4 : ℝ) ^ (q - 1) * 9 ^ q * (η * ‖D x y‖ ^ 2 *
          (Y x ^ (3 * q - 1) + Y y ^ (3 * q - 1))) := by
        rw [h4]; gcongr
    _ = _ := by ring

/-- The use of symmetry and stationarity in the proof of (75.1) [up:eq1]: the power of `Y'_y` may
be replaced by that of `Y'_x` under the expectation of the row sum. -/
private theorem denseMom_station (M E s : ℝ) {η : ℝ} (hη : 0 < η) (x : Site l) :
    ∫⁻ ω, ENNReal.ofReal (∑ y, η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
        (denseG M E (4 * η) ω y y).im ^ s) ∂noiseLaw l =
      ∫⁻ ω, ENNReal.ofReal (∑ y, η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
        (denseG M E (4 * η) ω x x).im ^ s) ∂noiseLaw l := by
  have h4 : 0 < 4 * η := by positivity
  have hY : ∀ (ω : Site l → ℝ) y, 0 < (denseG M E (4 * η) ω y y).im := fun ω =>
    (denseG_row h4 ω).2.2.1
  have hm : ∀ y z : Site l, Measurable fun ω : Site l → ℝ =>
      ENNReal.ofReal (η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
        (denseG M E (4 * η) ω z z).im ^ s) := by
    intro y z
    have m1 := (denseMom_cont M E hη x y).measurable
    have m2 := (denseMom_cont M E h4 x y).measurable
    have m3 := Complex.measurable_im.comp (denseMom_cont M E h4 z z).measurable
    exact ((((m1.sub m2).norm.pow_const 2).const_mul η).mul (m3.pow_const s)).ennreal_ofReal
  have hn : ∀ (ω : Site l → ℝ) (y z : Site l),
      0 ≤ η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
        (denseG M E (4 * η) ω z z).im ^ s := fun ω y z =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (hY ω z).le _)
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun y _ => hn _ y _]
  rw [lintegral_finsetSum _ fun y _ => hm y y, lintegral_finsetSum _ fun y _ => hm y x]
  refine Fintype.sum_equiv ((Equiv.subRight x).trans (Equiv.subLeft x)) _ _ fun y => ?_
  rw [← (noiseLaw_shift (l := l) (y - x)).lintegral_comp (hm _ x)]
  refine lintegral_congr fun ω => ?_
  have s1 : (denseG M E η ω).transpose = denseG M E η ω := (denseG_row hη ω).1
  have s2 : (denseG M E (4 * η) ω).transpose = denseG M E (4 * η) ω := (denseG_row h4 ω).1
  have e1 : x + (y - x) = y := by abel
  have e2 : ((Equiv.subRight x).trans (Equiv.subLeft x)) y + (y - x) = x := by
    simp
  simp only [Matrix.sub_apply, denseG_shift, e1, e2]
  rw [← congrFun (congrFun s1 y) x, ← congrFun (congrFun s2 y) x]
  rfl

/-- (75.1) [up:eq1], with `D = G(η) - G(4η)` and `Y' = Y(4η)`. -/
theorem dense_diff_moment : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (M E η p : ℝ), 0 < η → 2 ≤ p →
    ∀ x : Site l,
    eLpNorm (fun ω => η * ∑ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 4)
        (ENNReal.ofReal (p / 2)) (noiseLaw l) ≤
      ENNReal.ofReal C * eLpNorm (fun ω => (denseG M E (4 * η) ω x x).im)
        (ENNReal.ofReal (3 * p / 2)) (noiseLaw l) ^ 3 := by
  refine ⟨81 / 2, by norm_num, fun l _ M E η p hη hp x => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q := ⟨p / 2, by ring⟩
  have hq : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have h4 : 0 < 4 * η := by positivity
  rw [show 2 * q / 2 = q by ring, show 3 * (2 * q) / 2 = 3 * q by ring]
  set a : (Site l → ℝ) → ℝ := fun ω => (denseG M E (4 * η) ω x x).im with ha
  set F : (Site l → ℝ) → ℝ := fun ω =>
    η * ∑ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 4 with hF
  have hap : ∀ ω, 0 < a ω := fun ω => (denseG_row h4 ω).2.2.1 x
  have hFp : ∀ ω, 0 ≤ F ω := fun ω => by positivity
  have ham : Continuous a := Complex.continuous_im.comp (denseMom_cont M E h4 x x)
  have hFm : Continuous F := by
    refine continuous_const.mul (continuous_finsetSum _ fun y _ => ?_)
    exact ((denseMom_cont M E hη x y).sub (denseMom_cont M E h4 x y)).norm.pow 4
  set K : ℝ := (9 / 4) ^ (q - 1) * 9 ^ q with hK
  have hK0 : 0 ≤ K := by positivity
  set S : (Site l → ℝ) → ℝ := fun ω =>
    ∑ y, η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 * a ω ^ (3 * q - 1) with hS
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω =>
    Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hap ω).le _)
  have hSle : ∀ ω, S ω ≤ 9 / 4 * a ω ^ (3 * q) := by
    intro ω
    have h2 := (denseG_diff (M := M) (E := E) hη ω x).2
    have e : a ω ^ (3 * q) = a ω * a ω ^ (3 * q - 1) := by
      rw [← Real.rpow_one_add' (hap ω).le (by linarith)]; congr 1; ring
    simp only [hS]
    rw [← Finset.sum_mul, ← Finset.mul_sum, e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hap ω).le _)
    calc _ ≤ η * (9 / 4 * a ω / η) := mul_le_mul_of_nonneg_left h2 hη.le
      _ = 9 / 4 * a ω := by field_simp
  have hSm : Measurable fun ω => ENNReal.ofReal (S ω) := by
    refine (Finset.measurable_sum _ fun y _ => ?_).ennreal_ofReal
    have m1 := (denseMom_cont M E hη x y).measurable
    have m2 := (denseMom_cont M E h4 x y).measurable
    exact (((m1.sub m2).norm.pow_const 2).const_mul η).mul (ham.measurable.pow_const _)
  have hconst : K * (2 * (9 / 4)) ≤ (81 / 2) ^ q := by
    have e1 : (9 / 4 : ℝ) ^ (q - 1) * (9 / 4) = (9 / 4) ^ q := by
      rw [Real.rpow_sub_one (by norm_num)]; field_simp
    have e2 : (81 / 2 : ℝ) ^ q = 2 ^ q * ((9 / 4) ^ q * 9 ^ q) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have e3 : (2 : ℝ) ≤ 2 ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
    calc K * (2 * (9 / 4)) = 2 * ((9 / 4) ^ (q - 1) * (9 / 4) * 9 ^ q) := by rw [hK]; ring
      _ ≤ 2 ^ q * ((9 / 4) ^ q * 9 ^ q) := by rw [e1]; gcongr
      _ = _ := e2.symm
  have key : ∫⁻ ω, ENNReal.ofReal (F ω ^ q) ∂noiseLaw l ≤
      ENNReal.ofReal ((81 / 2) ^ q) * ∫⁻ ω, ENNReal.ofReal (a ω ^ (3 * q)) ∂noiseLaw l := by
    have hst := denseMom_station M E (3 * q - 1) hη x
    calc ∫⁻ ω, ENNReal.ofReal (F ω ^ q) ∂noiseLaw l
        ≤ ∫⁻ ω, ENNReal.ofReal K * (ENNReal.ofReal (S ω) + ENNReal.ofReal
            (∑ y, η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
              (denseG M E (4 * η) ω y y).im ^ (3 * q - 1))) ∂noiseLaw l := by
          refine lintegral_mono fun ω => ?_
          have h0 : 0 ≤ ∑ y, η * ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 *
              (denseG M E (4 * η) ω y y).im ^ (3 * q - 1) :=
            Finset.sum_nonneg fun y _ => mul_nonneg (by positivity)
              (Real.rpow_nonneg ((denseG_row h4 ω).2.2.1 y).le _)
          rw [← ENNReal.ofReal_add (hS0 ω) h0, ← ENNReal.ofReal_mul hK0]
          exact ENNReal.ofReal_le_ofReal (denseMom_point M E hη hq ω x)
      _ = ENNReal.ofReal K * (2 * ∫⁻ ω, ENNReal.ofReal (S ω) ∂noiseLaw l) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hSm, hst, two_mul]
      _ ≤ ENNReal.ofReal K * (2 * ∫⁻ ω, ENNReal.ofReal (9 / 4) *
            ENNReal.ofReal (a ω ^ (3 * q)) ∂noiseLaw l) := by
          gcongr with ω
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hSle ω)
      _ = ENNReal.ofReal (K * (2 * (9 / 4))) *
            ∫⁻ ω, ENNReal.ofReal (a ω ^ (3 * q)) ∂noiseLaw l := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK0,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat 2]
          ring
      _ ≤ _ := by gcongr
  have hn : ∀ (f : (Site l → ℝ) → ℝ) (r : ℝ), 0 < r → Continuous f → (∀ ω, 0 ≤ f ω) →
      eLpNorm f (ENNReal.ofReal r) (noiseLaw l) =
        (∫⁻ ω, ENNReal.ofReal (f ω ^ r) ∂noiseLaw l) ^ (1 / r) := by
    intro f r hr hf h0
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_of_nonneg (h0 ω), ENNReal.ofReal_rpow_of_nonneg (h0 ω) hr.le]
  rw [hn F q hq0 hFm hFp, hn a (3 * q) (by positivity) ham fun ω => (hap ω).le]
  calc (∫⁻ ω, ENNReal.ofReal (F ω ^ q) ∂noiseLaw l) ^ (1 / q)
      ≤ (ENNReal.ofReal ((81 / 2) ^ q) *
          ∫⁻ ω, ENNReal.ofReal (a ω ^ (3 * q)) ∂noiseLaw l) ^ (1 / q) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
          Real.rpow_rpow_inv (by norm_num) hq0.ne', ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 2
        push_cast
        field_simp

/-! ### The telescoping sum -/

/-- The exponent `4` is at least `1`, so `ℓ⁴` is a normed space, for (75.2) [up:eq2]. -/
private theorem denseMom_four : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

attribute [local instance] denseMom_four

/-- The row `(G_xy)_y` as an element of `ℓ⁴`, for (75.2) [up:eq2]. -/
def moments_row (M E η : ℝ) (x : Site l) (ω : Site l → ℝ) : PiLp 4 fun _ : Site l => ℂ :=
  WithLp.toLp 4 fun y => denseG M E η ω x y

/-- The fourth power of the norm of `ℓ⁴`, for (75.2) [up:eq2]. -/
private theorem denseMom_norm (v : PiLp 4 fun _ : Site l => ℂ) : ‖v‖ ^ 4 = ∑ y, ‖v y‖ ^ 4 := by
  have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have h0 : 0 ≤ ∑ y, ‖v y‖ ^ 4 := Finset.sum_nonneg fun y _ => by positivity
  rw [PiLp.norm_eq_sum (by norm_num), h4]
  simp_rw [Real.rpow_natCast]
  rw [one_div]
  exact Real.rpow_inv_natCast_pow h0 (by norm_num)

/-- The rows are continuous in the sample, for (75.2) [up:eq2]. -/
private theorem denseMom_row_cont (M E : ℝ) {η : ℝ} (hη : 0 < η) (x : Site l) :
    Continuous (moments_row M E η x) :=
  (PiLp.continuous_toLp 4 _).comp (continuous_pi fun y => denseMom_cont M E hη x y)

/-- One term of the telescoping sum for (75.2) [up:eq2], at the height `η`: the norm of the
difference of the rows at `η` and `4η` in `L^{2P}(ℓ⁴)`. -/
private theorem denseMom_term {C M E η P B : ℝ} (hC : 0 < C) (hη : 0 < η) (hP : 4 ≤ P)
    (hB : 1 ≤ B) (x : Site l)
    (h1 : eLpNorm (fun ω => η * ∑ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 4)
        (ENNReal.ofReal (P / 2)) (noiseLaw l) ≤
      ENNReal.ofReal C * eLpNorm (fun ω => (denseG M E (4 * η) ω x x).im)
        (ENNReal.ofReal (3 * P / 2)) (noiseLaw l) ^ 3)
    (h2 : eLpNorm (fun ω => (denseG M E (4 * η) ω x x).im) (ENNReal.ofReal (3 * P / 2))
      (noiseLaw l) ≤ ENNReal.ofReal B) :
    eLpNorm (moments_row M E η x - moments_row M E (4 * η) x) (ENNReal.ofReal (2 * P))
        (noiseLaw l) ≤
      ENNReal.ofReal ((C * B ^ 3 / η) ^ (1 / 4 : ℝ)) := by
  set V := moments_row M E η x - moments_row M E (4 * η) x with hV
  have hVc : Continuous V :=
    (denseMom_row_cont M E hη x).sub (denseMom_row_cont M E (by positivity) x)
  have e1 : (fun ω => η * ∑ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 4) =
      η • fun ω => ‖V ω‖ ^ (4 : ℝ) := by
    funext ω
    have h := denseMom_norm (V ω)
    rw [Pi.smul_apply, smul_eq_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, h]
    rfl
  have e2 : ENNReal.ofReal (P / 2) * ENNReal.ofReal 4 = ENNReal.ofReal (2 * P) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
  rw [e1, eLpNorm_const_smul, eLpNorm_norm_rpow V hVc.aestronglyMeasurable (by norm_num), e2,
    Real.eNorm_of_nonneg hη.le] at h1
  set N := eLpNorm V (ENNReal.ofReal (2 * P)) (noiseLaw l)
  have h3 : ENNReal.ofReal η * N ^ (4 : ℝ) ≤ ENNReal.ofReal (C * B ^ 3) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (by linarith)]
    gcongr
  have h5 : N ^ (4 : ℝ) ≤ ENNReal.ofReal (C * B ^ 3 / η) := by
    rw [ENNReal.ofReal_div_of_pos hη, ENNReal.le_div_iff_mul_le
      (Or.inl (by simpa using hη)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), one_div]
  exact (ENNReal.le_rpow_inv_iff (by norm_num)).2 h5

/-- The row at the top height: `‖(G_xy)_y‖_{ℓ⁴} ≤ 1/η`, for (75.2) [up:eq2]. -/
private theorem denseMom_top (M E : ℝ) {η : ℝ} (hη : 0 < η) (x : Site l) (ω : Site l → ℝ) :
    ‖moments_row M E η x ω‖ ≤ 1 / η := by
  obtain ⟨-, h1, -, h2, -⟩ := denseG_row (M := M) (E := E) hη ω
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [denseMom_norm]
  have h3 : (denseG M E η ω x x).im ≤ 1 / η :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (h2 x x))
  calc ∑ y, ‖denseG M E η ω x y‖ ^ 4
      ≤ ∑ y, (1 / η) ^ 2 * ‖denseG M E η ω x y‖ ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h := pow_le_pow_left₀ (norm_nonneg _) (h2 x y) 2
        calc ‖denseG M E η ω x y‖ ^ 4 = ‖denseG M E η ω x y‖ ^ 2 * ‖denseG M E η ω x y‖ ^ 2 := by
              ring
          _ ≤ _ := by gcongr
    _ = (1 / η) ^ 2 * ((denseG M E η ω x x).im / η) := by rw [← Finset.mul_sum, h1]
    _ ≤ (1 / η) ^ 2 * (1 / η / η) := by gcongr
    _ = (1 / η) ^ 4 := by ring

/-- The geometric sum for (75.2) [up:eq2], with the factors `4^{-(k-j)/4}`. -/
private theorem denseMom_geom {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) {j js : ℕ} (hj : j ≤ js)
    (htop : 1 ≤ 4 ^ js * η) :
    (4 ^ j * η) ^ (1 / 4 : ℝ) * (1 / (4 ^ js * η) +
        ∑ k ∈ Finset.Ico j js, (K / (4 ^ k * η)) ^ (1 / 4 : ℝ)) ≤ 1 + 4 * K ^ (1 / 4 : ℝ) := by
  have hj0 : 0 < 4 ^ j * η := by positivity
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    calc (4 ^ j * η) ^ (1 / 4 : ℝ) ≤ (4 ^ js * η) ^ (1 / 4 : ℝ) := by
          refine Real.rpow_le_rpow hj0.le ?_ (by norm_num)
          gcongr
          norm_num
      _ ≤ (4 ^ js * η) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le htop (by norm_num)
      _ = _ := Real.rpow_one _
  · set r : ℝ := (1 / 4 : ℝ) ^ (1 / 4 : ℝ) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 3 / 4 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have ht : ∀ i, (4 ^ j * η) ^ (1 / 4 : ℝ) * (K / (4 ^ (j + i) * η)) ^ (1 / 4 : ℝ) =
        K ^ (1 / 4 : ℝ) * r ^ i := by
      intro i
      have hi : r ^ i = ((1 / 4 : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [hi, ← Real.mul_rpow hj0.le (by positivity), ← Real.mul_rpow hK (by positivity)]
      congr 1
      rw [pow_add, one_div, inv_pow]
      field_simp
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Finset.sum_congr rfl fun i _ => ht i,
      ← Finset.mul_sum, mul_comm 4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hg := (summable_geometric_of_lt_one hr0 (by linarith)).sum_le_tsum
      (Finset.range (js - j)) fun i _ => pow_nonneg hr0 i
    rw [tsum_geometric_of_lt_one hr0 (by linarith)] at hg
    refine hg.trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith

/-- (75.2) [up:eq2]: the fourth moments of a row at the height `η_j`, from the moments of `Y_k` at
the heights `j < k ≤ j_*`. -/
theorem dense_fourth_moment : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (M E η p₀ B : ℝ) (js : ℕ),
    0 < η → 4 ≤ p₀ → 1 ≤ B → 1 ≤ 4 ^ js * η → ∀ j ≤ js,
    (∀ k, j < k → k ≤ js → ∀ x : Site l, eLpNorm (fun ω => (denseG M E (4 ^ k * η) ω x x).im)
      (ENNReal.ofReal (4 ^ k * p₀)) (noiseLaw l) ≤ ENNReal.ofReal B) → ∀ x : Site l,
    eLpNorm (fun ω => Real.sqrt (4 ^ j * η * ∑ y, ‖denseG M E (4 ^ j * η) ω x y‖ ^ 4))
        (ENNReal.ofReal (4 ^ j * p₀)) (noiseLaw l) ≤
      ENNReal.ofReal (C * B ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := dense_diff_moment
  refine ⟨(1 + 4 * C₁ ^ (1 / 4 : ℝ)) ^ 2, by positivity,
    fun l _ M E η p₀ B js hη hp hB htop j hj hY x => ?_⟩
  have := denseMom_prob (l := l)
  have hB0 : 0 < B := by linarith
  set P : ℝ := 4 ^ j * p₀ with hPdef
  have hP : 4 ≤ P := by
    have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hηk : ∀ k : ℕ, 0 < 4 ^ k * η := fun k => by positivity
  set V : ℕ → (Site l → ℝ) → PiLp 4 fun _ : Site l => ℂ := fun k => moments_row M E (4 ^ k * η) x
    with hV
  have hVc : ∀ k, Continuous (V k) := fun k => denseMom_row_cont M E (hηk k) x
  have hterm : ∀ k ∈ Finset.Ico j js,
      eLpNorm (V k - V (k + 1)) (ENNReal.ofReal (2 * P)) (noiseLaw l) ≤
        ENNReal.ofReal ((C₁ * B ^ 3 / (4 ^ k * η)) ^ (1 / 4 : ℝ)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have e : (4 : ℝ) ^ (k + 1) * η = 4 * (4 ^ k * η) := by ring
    simp only [hV, e]
    refine denseMom_term hC₁ (hηk k) hP hB x (h1 l M E _ P (hηk k) (by linarith) x) ?_
    rw [← e]
    refine le_trans (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal ?_))
      (hY (k + 1) (by omega) (by omega) x)
    have h : (4 : ℝ) ^ j ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have h' : P ≤ 4 ^ k * p₀ := mul_le_mul_of_nonneg_right h (by linarith)
    rw [pow_succ]
    linarith
  have hsum : V j = V js + ∑ k ∈ Finset.Ico j js, (V k - V (k + 1)) := by
    have h := Finset.sum_range_sub' (fun i => V (j + i)) (js - j)
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [← add_assoc] at h
    rw [h, Nat.add_sub_cancel' hj, add_zero]
    abel
  have h2P : (1 : ENNReal) ≤ ENNReal.ofReal (2 * P) := ENNReal.one_le_ofReal.2 (by linarith)
  set T : ℝ := 1 / (4 ^ js * η) +
    ∑ k ∈ Finset.Ico j js, (C₁ * B ^ 3 / (4 ^ k * η)) ^ (1 / 4 : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hVj : eLpNorm (V j) (ENNReal.ofReal (2 * P)) (noiseLaw l) ≤ ENNReal.ofReal T := by
    rw [hsum, hT, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine (eLpNorm_add_le h2P).trans (add_le_add ?_
      ((eLpNorm_sum_le h2P).trans (Finset.sum_le_sum hterm)))
    refine (eLpNorm_le_of_ae_bound (hVc js).aestronglyMeasurable
      (ae_of_all _ fun ω => denseMom_top M E (hηk js) x ω)).trans ?_
    simp
  have e1 : (fun ω => Real.sqrt (4 ^ j * η * ∑ y, ‖denseG M E (4 ^ j * η) ω x y‖ ^ 4)) =
      Real.sqrt (4 ^ j * η) • fun ω => ‖V j ω‖ ^ (2 : ℝ) := by
    funext ω
    have h : ∑ y, ‖denseG M E (4 ^ j * η) ω x y‖ ^ 4 = (‖V j ω‖ ^ 2) ^ 2 := by
      rw [← pow_mul, denseMom_norm]
      rfl
    rw [Pi.smul_apply, smul_eq_mul, Real.rpow_two, h, Real.sqrt_mul (hηk j).le,
      Real.sqrt_sq (by positivity)]
  have e2 : ENNReal.ofReal P * ENNReal.ofReal 2 = ENNReal.ofReal (2 * P) := by
    rw [← ENNReal.ofReal_mul (by linarith), mul_comm]
  rw [e1, eLpNorm_const_smul, eLpNorm_norm_rpow _ (hVc j).aestronglyMeasurable (by norm_num), e2,
    Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
  have hgeom := denseMom_geom (K := C₁ * B ^ 3) (by positivity) hη hj htop
  have hB34 : (C₁ * B ^ 3) ^ (1 / 4 : ℝ) = C₁ ^ (1 / 4 : ℝ) * B ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_natCast B 3, ← Real.rpow_mul hB0.le]
    norm_num
  have hB1 : 1 ≤ B ^ (3 / 4 : ℝ) := Real.one_le_rpow hB (by norm_num)
  have hfin : (4 ^ j * η) ^ (1 / 4 : ℝ) * T ≤ (1 + 4 * C₁ ^ (1 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) := by
    refine hgeom.trans ?_
    rw [hB34]
    linarith
  calc ENNReal.ofReal (Real.sqrt (4 ^ j * η)) *
        eLpNorm (V j) (ENNReal.ofReal (2 * P)) (noiseLaw l) ^ (2 : ℝ)
      ≤ ENNReal.ofReal (Real.sqrt (4 ^ j * η)) * ENNReal.ofReal T ^ (2 : ℝ) := by gcongr
    _ = ENNReal.ofReal (((4 ^ j * η) ^ (1 / 4 : ℝ) * T) ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hT0 (by norm_num),
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, Real.rpow_two, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast ((4 ^ j * η) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (hηk j).le]
        norm_num
    _ ≤ ENNReal.ofReal (((1 + 4 * C₁ ^ (1 / 4 : ℝ)) * B ^ (3 / 4 : ℝ)) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hfin 2)
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (B ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hB0.le]
        norm_num

/-- The bound `‖Z_{j,x}‖_{p_j} ≤ C B^{3/2} (p_j / A_j)^{1/2}`, `A_j = η_j / λ²`, in the proof of
Lemma 36 [up:basic]. -/
theorem dense_centered : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (M E η p₀ B : ℝ) (js : ℕ),
    0 < M → 0 < η → 4 ≤ p₀ → 1 ≤ B → 1 ≤ 4 ^ js * η → ∀ j ≤ js,
    (∀ k, j < k → k ≤ js → ∀ x : Site l, eLpNorm (fun ω => (denseG M E (4 ^ k * η) ω x x).im)
      (ENNReal.ofReal (4 ^ k * p₀)) (noiseLaw l) ≤ ENNReal.ofReal B) → ∀ x : Site l,
    eLpNorm (fun ω => denseG M E (4 ^ j * η) ω x x -
          ∫ ω', denseG M E (4 ^ j * η) ω' x x ∂noiseLaw l)
        (ENNReal.ofReal (4 ^ j * p₀)) (noiseLaw l) ≤
      ENNReal.ofReal (C * B ^ (3 / 2 : ℝ) *
        Real.sqrt (4 ^ j * p₀ / (4 ^ j * η * M))) := by
  obtain ⟨C₂, hC₂, h2⟩ := dense_fourth_moment
  refine ⟨Real.pi / 2 * C₂, by positivity, fun l _ M E η p₀ B js hM hη hp hB htop j hj hY x => ?_⟩
  have h2' := h2 l M E η p₀ B js hη hp hB htop j hj hY x
  have hηj : 0 < 4 ^ j * η := by positivity
  have hP : 2 ≤ 4 ^ j * p₀ := by
    have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨hd1, hd2⟩ := denseG_deriv (M := M) (E := E) hηj x x
  have h3 := gauss_centered_scalar hd1 hP
  have e1 : (fun ω : Site l → ℝ => Real.sqrt (∑ y,
      ‖fderiv ℝ (fun ω : Site l → ℝ => denseG M E (4 ^ j * η) ω x x) ω (Pi.single y 1)‖ ^ 2)) =
      (Real.sqrt (4 ^ j * η * M))⁻¹ •
        fun ω => Real.sqrt (4 ^ j * η * ∑ y, ‖denseG M E (4 ^ j * η) ω x y‖ ^ 4) := by
    funext ω
    have hs : ∀ y, denseG M E (4 ^ j * η) ω y x = denseG M E (4 ^ j * η) ω x y := fun y =>
      congrFun (congrFun (denseG_row hηj ω).1 x) y
    have h : ∑ y, ‖fderiv ℝ (fun ω : Site l → ℝ => denseG M E (4 ^ j * η) ω x x) ω
        (Pi.single y 1)‖ ^ 2 = (4 ^ j * η * M)⁻¹ *
          (4 ^ j * η * ∑ y, ‖denseG M E (4 ^ j * η) ω x y‖ ^ 4) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hd2, hs, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, inv_pow, Real.sq_sqrt hM.le]
      field_simp
    rw [h, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_inv]
  rw [e1, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)] at h3
  refine h3.trans ?_
  calc _ ≤ ENNReal.ofReal (Real.pi / 2 * Real.sqrt (4 ^ j * p₀)) *
        (ENNReal.ofReal (Real.sqrt (4 ^ j * η * M))⁻¹ *
          ENNReal.ofReal (C₂ * B ^ (3 / 2 : ℝ))) := by
        gcongr
        exact h2'
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          Real.sqrt_div (by positivity)]
        congr 1
        ring

end AndersonEdge
