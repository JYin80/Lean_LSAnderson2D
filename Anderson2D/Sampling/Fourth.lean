module

public import Anderson2D.Sampling.Screening
public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Sampling.Exposed

/-!
# The fourth moment of the scattering matrix, (39.15)

The bound (39.15) [eq:SV8], hence (37.10) [ph:fourth]: at time zero, without probes, the mean
fourth chordal moment of the scattering matrix on a torus is at most `e^{8P + εP}`.

The proof is a summation by parts over the screening bound (39.14): the weight
`d⁴` is the sum of `r⁴ - (r - 1)⁴ ≤ 4 r³` over `r ≤ d`, so that the fourth moment is bounded by
`Σ_r 4 r³` times the mean mass of `S` at distance at least `r`, which decays like
`C e^{-r q e^{-εP}} + L^{-80}`. The chordal weight is at most `8 d²` by the comparison of the chord
with the torus distance, and the geometric-type sum `Σ_r 4 r³ e^{-r β}` is at most `384 β^{-4}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-! ### Summation by parts -/

/-- The cyclic distance is at most the side. -/
private theorem fourth_cyclicDist_le {L : ℕ} [NeZero L] (x y : ZMod L) : cyclicDist x y ≤ L :=
  (min_le_left _ _).trans (ZMod.val_lt _).le

/-- The torus distance is at most the side. -/
private theorem fourth_torusDist_le {L : ℕ} [NeZero L] (x y : Site L) : torusDist x y ≤ L :=
  max_le (fourth_cyclicDist_le _ _) (fourth_cyclicDist_le _ _)

/-- `d⁴ ≤ Σ_{r=1}^{d} 4 r³`: the telescoping `r⁴ - (r - 1)⁴ ≤ 4 r³`. -/
private theorem fourth_pow_le_sum (d : ℕ) :
    (d : ℝ) ^ 4 ≤ ∑ r ∈ Finset.Icc 1 d, 4 * (r : ℝ) ^ 3 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn hn]

/-- Summation by parts of the fourth power of the distance against a nonnegative weight:
`Σ_i d(i, j)⁴ s_i ≤ Σ_{r=1}^{L} 4 r³ Σ_{d(i, j) ≥ r} s_i`. -/
private theorem fourth_by_parts {L : ℕ} [NeZero L] (s : Site L → ℝ) (hs : ∀ i, 0 ≤ s i)
    (j : Site L) :
    ∑ i, (torusDist i j : ℝ) ^ 4 * s i ≤ ∑ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 *
      ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j), s i := by
  have hd : ∀ i : Site L, (torusDist i j : ℝ) ^ 4 ≤
      ∑ r ∈ Finset.Icc 1 L, if r ≤ torusDist i j then 4 * (r : ℝ) ^ 3 else 0 := by
    intro i
    refine (fourth_pow_le_sum _).trans (le_of_eq ?_)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r
    have := fourth_torusDist_le i j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  calc ∑ i, (torusDist i j : ℝ) ^ 4 * s i
      ≤ ∑ i, (∑ r ∈ Finset.Icc 1 L, if r ≤ torusDist i j then 4 * (r : ℝ) ^ 3 else 0) * s i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (hs i)
    _ = ∑ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 *
          ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j), s i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp

/-! ### The geometric-type sum -/

/-- `(1 - x) Σ_{r=1}^n x^r + x^{n+1} = x`. -/
private theorem fourth_geom0 (x : ℝ) (n : ℕ) :
    (1 - x) * (∑ r ∈ Finset.Icc 1 n, x ^ r) + x ^ (n + 1) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linear_combination ih

/-- `(1 - x) Σ_{r=1}^n r x^r + n x^{n+1} ≤ Σ_{r=1}^n x^r`. -/
private theorem fourth_geom1 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 - x) * (∑ r ∈ Finset.Icc 1 n, (r : ℝ) * x ^ r) + n * x ^ (n + 1) ≤
      ∑ r ∈ Finset.Icc 1 n, x ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have : 0 ≤ x ^ (n + 1) := pow_nonneg hx _
    have e : x ^ (n + 1 + 1) = x ^ (n + 1) * x := pow_succ _ _
    rw [e]
    nlinarith [ih]

/-- `(1 - x) Σ_{r=1}^n r² x^r + n² x^{n+1} ≤ 2 Σ_{r=1}^n r x^r`. -/
private theorem fourth_geom2 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 - x) * (∑ r ∈ Finset.Icc 1 n, (r : ℝ) ^ 2 * x ^ r) + (n : ℝ) ^ 2 * x ^ (n + 1) ≤
      2 * ∑ r ∈ Finset.Icc 1 n, (r : ℝ) * x ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : 0 ≤ x ^ (n + 1) := pow_nonneg hx _
    have e : x ^ (n + 1 + 1) = x ^ (n + 1) * x := pow_succ _ _
    rw [e]
    nlinarith [ih, mul_nonneg h0 hn]

/-- `(1 - x) Σ_{r=1}^n r³ x^r + n³ x^{n+1} ≤ 3 Σ_{r=1}^n r² x^r`. -/
private theorem fourth_geom3 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 - x) * (∑ r ∈ Finset.Icc 1 n, (r : ℝ) ^ 3 * x ^ r) + (n : ℝ) ^ 3 * x ^ (n + 1) ≤
      3 * ∑ r ∈ Finset.Icc 1 n, (r : ℝ) ^ 2 * x ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : 0 ≤ x ^ (n + 1) := pow_nonneg hx _
    have e : x ^ (n + 1 + 1) = x ^ (n + 1) * x := pow_succ _ _
    rw [e]
    nlinarith [ih, mul_nonneg h0 hn, mul_nonneg h0 (mul_nonneg hn hn)]

/-- `Σ_{r=1}^n r³ x^r ≤ 6 (1 - x)^{-4}` for `0 ≤ x < 1`. -/
private theorem fourth_series {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (r : ℝ) ^ 3 * x ^ r ≤ 6 / (1 - x) ^ 4 := by
  have hy : 0 < 1 - x := by linarith
  set A0 := ∑ r ∈ Finset.Icc 1 n, x ^ r with hA0
  set A1 := ∑ r ∈ Finset.Icc 1 n, (r : ℝ) * x ^ r with hA1
  set A2 := ∑ r ∈ Finset.Icc 1 n, (r : ℝ) ^ 2 * x ^ r with hA2
  set A3 := ∑ r ∈ Finset.Icc 1 n, (r : ℝ) ^ 3 * x ^ r with hA3
  have h0 : (1 - x) * A0 ≤ 1 := by
    have := fourth_geom0 x n
    have h : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 _
    linarith
  have h1 : (1 - x) * A1 ≤ A0 := by
    have := fourth_geom1 hx0 n
    have h : 0 ≤ (n : ℝ) * x ^ (n + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx0 _)
    linarith
  have h2 : (1 - x) * A2 ≤ 2 * A1 := by
    have := fourth_geom2 hx0 n
    have h : 0 ≤ (n : ℝ) ^ 2 * x ^ (n + 1) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 2) (pow_nonneg hx0 _)
    linarith
  have h3 : (1 - x) * A3 ≤ 3 * A2 := by
    have := fourth_geom3 hx0 n
    have h : 0 ≤ (n : ℝ) ^ 3 * x ^ (n + 1) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3) (pow_nonneg hx0 _)
    linarith
  rw [le_div_iff₀ (pow_pos hy 4)]
  have e1 : (1 - x) ^ 2 * A2 ≤ 2 * A0 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hy.le]
  have e2 : (1 - x) ^ 3 * A3 ≤ 6 * A0 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (pow_nonneg hy.le 2)]
  nlinarith [mul_le_mul_of_nonneg_left h0 (pow_nonneg hy.le 3)]

/-- `1 - e^{-β} ≥ β / 2` for `0 < β ≤ 1`. -/
private theorem fourth_one_sub_exp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    β / 2 ≤ 1 - Real.exp (-β) := by
  have h1 : β + 1 ≤ Real.exp β := Real.add_one_le_exp β
  have h2 : Real.exp (-β) * Real.exp β = 1 := by rw [← Real.exp_add]; simp
  have hx0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hx1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hx0, mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hβ1)]

/-- `Σ_{r=1}^{n} 4 r³ e^{-β r} ≤ 384 β^{-4}` for `0 < β ≤ 1`. -/
private theorem fourth_exp_sum {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, 4 * (r : ℝ) ^ 3 * Real.exp (-(r * β)) ≤ 384 / β ^ 4 := by
  set x := Real.exp (-β) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hy := fourth_one_sub_exp hβ0 hβ1
  have hx1 : x < 1 := by linarith
  have hser := fourth_series hx0 hx1 n
  have e : ∀ r : ℕ, 4 * (r : ℝ) ^ 3 * Real.exp (-(r * β)) = 4 * ((r : ℝ) ^ 3 * x ^ r) := by
    intro r
    rw [hx, ← Real.exp_natCast_mul, show -((r : ℝ) * β) = (r : ℝ) * -β by ring]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  have h4 : β ^ 4 / 16 ≤ (1 - x) ^ 4 := by
    have : (β / 2) ^ 4 ≤ (1 - x) ^ 4 := pow_le_pow_left₀ (by positivity) hy 4
    calc β ^ 4 / 16 = (β / 2) ^ 4 := by ring
      _ ≤ _ := this
  have h5 : 6 / (1 - x) ^ 4 ≤ 6 / (β ^ 4 / 16) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
  calc 4 * ∑ r ∈ Finset.Icc 1 n, (r : ℝ) ^ 3 * x ^ r ≤ 4 * (6 / (1 - x) ^ 4) := by gcongr
    _ ≤ 4 * (6 / (β ^ 4 / 16)) := by gcongr
    _ = 384 / β ^ 4 := by field_simp; ring

/-- `Σ_{r=1}^{L} 4 r³ L^{-80} ≤ 4` for `L ≥ 1`. -/
private theorem fourth_poly_sum {L : ℕ} (hL : 1 ≤ L) :
    ∑ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 * (L : ℝ) ^ (-(80 : ℝ)) ≤ 4 := by
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < L := by linarith
  have hneg : (L : ℝ) ^ (-(80 : ℝ)) = ((L : ℝ) ^ 80)⁻¹ := by
    rw [Real.rpow_neg hpos.le]
    norm_cast
  have hterm : ∀ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 * (L : ℝ) ^ (-(80 : ℝ)) ≤
      4 * (L : ℝ) ^ 3 * ((L : ℝ) ^ 80)⁻¹ := by
    intro r hr
    have hr' : (r : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.1 hr).2
    rw [hneg]
    gcongr
  calc ∑ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 * (L : ℝ) ^ (-(80 : ℝ))
      ≤ ∑ r ∈ Finset.Icc 1 L, 4 * (L : ℝ) ^ 3 * ((L : ℝ) ^ 80)⁻¹ := Finset.sum_le_sum hterm
    _ = (L : ℝ) * (4 * (L : ℝ) ^ 3 * ((L : ℝ) ^ 80)⁻¹) := by simp
    _ = 4 * ((L : ℝ) ^ 4 / (L : ℝ) ^ 80) := by ring
    _ ≤ 4 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ hL0 (by norm_num)
    _ = 4 := by ring

/-! ### Measurability and the passage from `∫⁻` to `∫` -/

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem fourth_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem fourth_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (fourth_meas_det hA).inv.mul (fourth_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem fourth_meas_arg {L : ℕ} [NeZero L] (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) w.2 E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> fun_prop

/-- The entries of `S_ξ` are measurable in (potential, strength). -/
private theorem fourth_meas_S {L : ℕ} [NeZero L] (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatMatrix (torusHam L w.1) w.2 E ξ i j := by
  have e : ∀ w : (Site L → ℝ) × (Site L → ℝ), scatMatrix (torusHam L w.1) w.2 E ξ i j =
      (1 : Matrix (Site L) (Site L) ℂ) i j + 2 * Complex.I *
        ((Real.sqrt (w.2 i) : ℂ) * scatResolvent (torusHam L w.1) w.2 E ξ i j *
          (Real.sqrt (w.2 j) : ℂ)) := fun w => by
    simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [e]
  refine measurable_const.add (measurable_const.mul (Measurable.mul (Measurable.mul ?_
    (fourth_meas_inv (fourth_meas_arg E ξ) i j)) ?_)) <;>
  · fun_prop

/-- A nonnegative function dominated by a finite combination of nonnegative measurable
functions has integral at most the combination of their `∫⁻`-bounds. -/
private theorem fourth_integral_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : Ω → ℝ) (g : ι → Ω → ℝ) (c b : ι → ℝ)
    (hc : ∀ k ∈ s, 0 ≤ c k) (hb : ∀ k ∈ s, 0 ≤ b k) (hg : ∀ k ∈ s, Measurable (g k))
    (hg0 : ∀ k ∈ s, ∀ w, 0 ≤ g k w) (hf0 : ∀ w, 0 ≤ f w)
    (hfg : ∀ w, f w ≤ ∑ k ∈ s, c k * g k w)
    (hbd : ∀ k ∈ s, ∫⁻ w, ENNReal.ofReal (g k w) ∂μ ≤ ENNReal.ofReal (b k)) :
    ∫ w, f w ∂μ ≤ ∑ k ∈ s, c k * b k := by
  have hB : 0 ≤ ∑ k ∈ s, c k * b k := Finset.sum_nonneg fun k hk => mul_nonneg (hc k hk) (hb k hk)
  by_cases hm : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hm]
    refine ENNReal.toReal_le_of_le_ofReal hB ?_
    calc ∫⁻ w, ENNReal.ofReal (f w) ∂μ
        ≤ ∫⁻ w, ∑ k ∈ s, ENNReal.ofReal (c k) * ENNReal.ofReal (g k w) ∂μ := by
          refine lintegral_mono fun w => ?_
          calc ENNReal.ofReal (f w) ≤ ENNReal.ofReal (∑ k ∈ s, c k * g k w) :=
                ENNReal.ofReal_le_ofReal (hfg w)
            _ = ∑ k ∈ s, ENNReal.ofReal (c k * g k w) :=
                ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (hc k hk) (hg0 k hk w)
            _ = ∑ k ∈ s, ENNReal.ofReal (c k) * ENNReal.ofReal (g k w) :=
                Finset.sum_congr rfl fun k hk => ENNReal.ofReal_mul (hc k hk)
      _ = ∑ k ∈ s, ENNReal.ofReal (c k) * ∫⁻ w, ENNReal.ofReal (g k w) ∂μ := by
          rw [lintegral_finsetSum s (f := fun k w => ENNReal.ofReal (c k) *
            ENNReal.ofReal (g k w)) fun k hk =>
            measurable_const.mul (ENNReal.measurable_ofReal.comp (hg k hk))]
          exact Finset.sum_congr rfl fun k hk =>
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hg k hk))
      _ ≤ ∑ k ∈ s, ENNReal.ofReal (c k) * ENNReal.ofReal (b k) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hbd k hk) bot_le
      _ = ENNReal.ofReal (∑ k ∈ s, c k * b k) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (hc k hk) (hb k hk)]
          exact Finset.sum_congr rfl fun k hk => (ENNReal.ofReal_mul (hc k hk)).symm
  · rw [integral_non_aestronglyMeasurable hm]
    exact hB

/-- The status law `δ_{(1, 0)}`: unit relative strength and zero used shift. -/
private theorem fourth_status :
    (∀ᵐ p ∂(Measure.dirac ((1 : ℝ), (0 : ℝ))), 0 ≤ p.1 ∧ p.1 ≤ 1) ∧
    ∫ p, p.1 ∂(Measure.dirac ((1 : ℝ), (0 : ℝ))) = 1 ∧
    (∫ p, p.1 ∂(Measure.dirac ((1 : ℝ), (0 : ℝ)))) / 2 ≤
      ∫ p, (if |p.2| ≤ 1 then p.1 else 0) ∂(Measure.dirac ((1 : ℝ), (0 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_dirac_iff (p := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ p.1 ≤ 1)
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))).2 (by norm_num)
  · rw [integral_dirac]
  · rw [integral_dirac, integral_dirac]
    norm_num

/-- The squared doubled chord distance is nonnegative. -/
private theorem fourth_chordSq_nonneg {L : ℕ} [NeZero L] (x y : Site L) : 0 ≤ chordSq L x y := by
  unfold chordSq
  positivity

/-- The fourth chordal weight is at most `64 d⁴`. -/
private theorem fourth_chord_pow {L : ℕ} [NeZero L] (x y : Site L) :
    chordSq L x y ^ 2 ≤ 64 * (torusDist x y : ℝ) ^ 4 := by
  have h := pow_le_pow_left₀ (fourth_chordSq_nonneg x y) (chordSq_le_torusDist x y) 2
  calc chordSq L x y ^ 2 ≤ (8 * (torusDist x y : ℝ) ^ 2) ^ 2 := h
    _ = 64 * (torusDist x y : ℝ) ^ 4 := by ring

/-- (39.15), hence (37.10): at time zero, without probes, on every torus
with `P_* ∣ L`, `L ≥ 1000 L_c`, `log L ≤ M²`, `L^{-2} E Σ r_{ij}⁴ |S_{ij}(0)|² ≤ e^{8P+εP}`. -/
theorem fourth_moment {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → ∀ (L : ℕ) [NeZero L], candPeriod M ∣ L →
      1000 * cellSide M ≤ L → Real.log L ≤ M ^ (2 : ℝ) → ∀ c₀ : Site L,
        ((L : ℝ) ^ 2)⁻¹ * ∫ w, ∑ i, ∑ j, chordSq L i j ^ 2 *
            ‖scatMatrix (torusHam L w.1) w.2 cc.E 0 i j‖ ^ 2
            ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => Measure.dirac (1, 0)) ≤
          Real.exp (8 * transP M + ε * transP M) := by
  obtain ⟨Cs, hCs, hscr⟩ := screening hχ κ C₀ C c D₁ D₂ Db 2 hκ hC₀ hC hc hD₁ hD₂ hDb two_pos
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hscr (ε / 5) (by positivity)
  set K : ℝ := 64 * (384 * Cs + 4) with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hε5 : 0 ≤ 5 * Real.log K / ε := by
    have := Real.log_nonneg hK1
    positivity
  refine ⟨max (max M₁ 1) ((5 * Real.log K / ε) ^ 2), fun M hM cc hadm L _ hPL hLc hlog c₀ => ?_⟩
  have hMa : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMb : 1 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMc : (5 * Real.log K / ε) ^ 2 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  set P := transP M with hPdef
  have hP0 : 0 ≤ P := by rw [hPdef, transP_eq_rpow hM0]; exact Real.rpow_nonneg hM0.le _
  have hsq : Real.sqrt M ≤ P := by
    rw [hPdef, transP_eq_rpow hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hMb (by norm_num)
  have hKexp : K ≤ Real.exp (ε / 5 * P) := by
    refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
    have h1 : 5 * Real.log K / ε ≤ Real.sqrt M := (Real.le_sqrt hε5 hM0.le).2 hMc
    have h2 : 5 * Real.log K / ε ≤ P := h1.trans hsq
    rw [div_le_iff₀ hε] at h2
    linarith
  obtain ⟨hae, hint, hhalf⟩ := fourth_status
  -- the decay rate
  set β : ℝ := Real.exp (-((2 + ε / 5) * P)) with hβ
  have hβ0 : 0 < β := Real.exp_pos _
  have hβ1 : β ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hrate : markProb M * markProb M * 1 * Real.exp (-(ε / 5 * P)) = β := by
    rw [markProb, ← hPdef, mul_one, ← Real.exp_add, ← Real.exp_add, hβ]
    congr 1
    ring
  have hβ4 : (β ^ 4)⁻¹ = Real.exp (8 * P + 4 * (ε / 5) * P) := by
    rw [hβ, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  -- the screening bound for each `(j, r)`
  have hadd : ∀ w : (Site L → ℝ) × (Site L → ℝ), w.2 + (fun _ => (0 : ℝ)) = w.2 := fun w => by
    funext z
    simp
  have hT : ∀ (j : Site L) (r : ℕ), 1 ≤ r →
      ∫⁻ w, ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
          ‖scatMatrix (torusHam L w.1) w.2 cc.E 0 i j‖ ^ 2)
          ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))) ≤
        ENNReal.ofReal (Cs * Real.exp (-(r * β)) + (L : ℝ) ^ (-(80 : ℝ))) := by
    intro j r hr
    have h := hM₁ M hMa cc hadm L hPL hLc hlog c₀ (Measure.dirac ((1 : ℝ), (0 : ℝ)))
      inferInstance hae (by rw [hint]; exact one_pos) hhalf (fun _ => 0)
      (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ _ _ => rfl) j r hr 0 (Or.inl rfl)
    simp only [hadd, hint, ← hPdef] at h
    have e : (r : ℝ) * (markProb M * markProb M * 1) * Real.exp (-(ε / 5 * P)) = r * β := by
      rw [← hrate]; ring
    rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact h
  -- the combination over `(j, r)`
  set S : (Site L → ℝ) × (Site L → ℝ) → Site L → Site L → ℝ :=
    fun w i j => ‖scatMatrix (torusHam L w.1) w.2 cc.E 0 i j‖ ^ 2 with hS
  have hS0 : ∀ w i j, 0 ≤ S w i j := fun w i j => sq_nonneg _
  have hfg : ∀ w : (Site L → ℝ) × (Site L → ℝ), ∑ i, ∑ j, chordSq L i j ^ 2 * S w i j ≤
      ∑ k ∈ (Finset.univ : Finset (Site L)) ×ˢ Finset.Icc 1 L, 64 * (4 * (k.2 : ℝ) ^ 3) *
        ∑ i ∈ Finset.univ.filter (fun i => k.2 ≤ torusDist i k.1), S w i k.1 := by
    intro w
    rw [Finset.sum_product]
    calc ∑ i, ∑ j, chordSq L i j ^ 2 * S w i j
        = ∑ j, ∑ i, chordSq L i j ^ 2 * S w i j := Finset.sum_comm
      _ ≤ ∑ j, 64 * ∑ i, (torusDist i j : ℝ) ^ 4 * S w i j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          calc chordSq L i j ^ 2 * S w i j ≤ (64 * (torusDist i j : ℝ) ^ 4) * S w i j :=
                mul_le_mul_of_nonneg_right (fourth_chord_pow i j) (hS0 w i j)
            _ = 64 * ((torusDist i j : ℝ) ^ 4 * S w i j) := by ring
      _ ≤ ∑ j, 64 * ∑ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 *
            ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j), S w i j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (fourth_by_parts (fun i => S w i j) (fun i => hS0 w i j) j) (by norm_num)
      _ = ∑ j, ∑ r ∈ Finset.Icc 1 L, 64 * (4 * (r : ℝ) ^ 3) *
            ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j), S w i j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
  have hmain := fourth_integral_le
    (μ := stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))))
    ((Finset.univ : Finset (Site L)) ×ˢ Finset.Icc 1 L)
    (fun w => ∑ i, ∑ j, chordSq L i j ^ 2 * S w i j)
    (fun k w => ∑ i ∈ Finset.univ.filter (fun i => k.2 ≤ torusDist i k.1), S w i k.1)
    (fun k => 64 * (4 * (k.2 : ℝ) ^ 3))
    (fun k => Cs * Real.exp (-(k.2 * β)) + (L : ℝ) ^ (-(80 : ℝ)))
    (fun k _ => by positivity) (fun k _ => by positivity)
    (fun k _ => Finset.measurable_sum _ fun i _ =>
      (fourth_meas_S cc.E 0 i k.1).norm.pow_const 2)
    (fun k _ w => Finset.sum_nonneg fun i _ => hS0 w i k.1)
    (fun w => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (hS0 w i j))
    hfg (fun k hk => hT k.1 k.2 (Finset.mem_Icc.1 (Finset.mem_product.1 hk).2).1)
  have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hu : 1 ≤ (β ^ 4)⁻¹ := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hβ0.le hβ1)
  have hsum : ∑ k ∈ (Finset.univ : Finset (Site L)) ×ˢ Finset.Icc 1 L,
      64 * (4 * (k.2 : ℝ) ^ 3) * (Cs * Real.exp (-(k.2 * β)) + (L : ℝ) ^ (-(80 : ℝ))) ≤
      (L : ℝ) ^ 2 * (K * (β ^ 4)⁻¹) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := fourth_exp_sum hβ0 hβ1 L
    have h2 := fourth_poly_sum hL1
    calc ∑ r ∈ Finset.Icc 1 L, 64 * (4 * (r : ℝ) ^ 3) *
          (Cs * Real.exp (-(r * β)) + (L : ℝ) ^ (-(80 : ℝ)))
        = 64 * Cs * (∑ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 * Real.exp (-(r * β))) +
            64 * ∑ r ∈ Finset.Icc 1 L, 4 * (r : ℝ) ^ 3 * (L : ℝ) ^ (-(80 : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 64 * Cs * (384 * (β ^ 4)⁻¹) + 64 * 4 := by
          rw [← div_eq_mul_inv]
          gcongr
      _ ≤ K * (β ^ 4)⁻¹ := by
          rw [hK]
          nlinarith [hu, hCs]
  calc ((L : ℝ) ^ 2)⁻¹ * ∫ w, ∑ i, ∑ j, chordSq L i j ^ 2 *
          ‖scatMatrix (torusHam L w.1) w.2 cc.E 0 i j‖ ^ 2
          ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ)))
      ≤ ((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2 * (K * (β ^ 4)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hmain.trans hsum) (by positivity)
    _ = K * (β ^ 4)⁻¹ := by field_simp
    _ ≤ Real.exp (ε / 5 * P) * Real.exp (8 * P + 4 * (ε / 5) * P) := by
        rw [hβ4]
        exact mul_le_mul_of_nonneg_right hKexp (Real.exp_pos _).le
    _ = Real.exp (8 * P + ε * P) := by
        rw [← Real.exp_add]
        congr 1
        ring

end Anderson2D.Sampling
