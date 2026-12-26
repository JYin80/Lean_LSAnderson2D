module

public import AndersonEdge.Centers.Charts
public import AndersonEdge.Density.Cell
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The square of a chart

§39 [sec:determinant] with Proposition 23 [pr:chart]: the chart of a late time gives the flow, the
bounds and the effective shift of a square, and the boundary matrix of two points of a section is
that of a point change with the size `x`, (39.2) [eq:D9].
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {a₀ C C₁ Cp D U M d : ℝ} {N r : ℕ}

/-- The entry `g = (E − H)⁻¹_oo` of the pencil along the flow from the output `w`. -/
def CenterChart.gap (Q : CenterChart a₀ C C₁ Cp D U M d N r) (w : Sq (32 * N + 1) → ℝ) (t : ℝ) :
    ℝ :=
  (chartPencil M d (32 * N + 1) (Q.Φ t (w, Q.Y)))⁻¹ (sqCtr N) (sqCtr N)

/-- The square of a chart at its fixed sketch: the outputs are the fields in the inner domain that
pass the test (29.3) [eq:P28], and the effective shift is (39.2) [eq:D9]. -/
def CenterChart.cell (Q : CenterChart a₀ C C₁ Cp D U M d N r) : FlowCell where
  side := 32 * N + 1
  rad := 16 * N + 2
  ctr := sqCtr N
  Ret := {X | (X, Q.Y) ∈ Q.Ret}
  Dom := {X | (X, Q.Y) ∈ Q.Dom ∧ (X, Q.Y) ∈ Q.Sk}
  b X := Q.b (X, Q.Y)
  Φ t X := Q.Φ t (X, Q.Y)
  x t w := effShift (Q.gap w 0) (pathC (Q.gap w)) t

/-! ### The real pencil and the complex form bound, §29.1 [sub:map-1] -/

/-- The pencil of a real field in complex coordinates is the entrywise image of the real pencil. -/
private lemma chartCell_map (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    chartPencil M d n (cvec X) = Complex.ofRealHom.mapMatrix (chartPencil M d n X) := by
  ext x z
  simp only [chartPencil, Chart.dirKin, cvec, Matrix.sub_apply, Matrix.of_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The inverse of the entrywise image of a real matrix. -/
private lemma chartCell_inv {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℝ) :
    (Complex.ofRealHom.mapMatrix A)⁻¹ = Complex.ofRealHom.mapMatrix A⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv',
    ← RingHom.map_det, ← RingHom.map_adjugate]
  ext i j
  simp

/-- For `M ≤ 0` the pencil is that of the zero field at the parameter `1`. -/
private lemma chartCell_neg {M : ℝ} (hM : M ≤ 0) (d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    chartPencil M d n X = chartPencil 1 d n (0 : Sq n → ℝ) := by
  have h : ∀ x, (d : ℝ) + X x / √M = d + (0 : Sq n → ℝ) x / √1 := fun x => by
    rw [Real.sqrt_eq_zero_of_nonpos hM, div_zero, Pi.zero_apply, zero_div]
  unfold chartPencil
  simp only [RCLike.ofReal_real_eq_id, id_eq, h]

/-- For `M ≤ 0` the form bound is that of the zero field at the parameter `1`. -/
private lemma chartCell_neg_form {M : ℝ} (hM : M ≤ 0) {d t : ℝ} {n : ℕ} {X : Sq n → ℝ}
    (h : FormLe M d n (cvec X) t) : FormLe 1 d n (cvec (0 : Sq n → ℝ)) t := by
  intro f f'
  have e : ∀ x, (d : ℂ) + cvec X x / (√M : ℂ) = d + cvec (0 : Sq n → ℝ) x / (√1 : ℂ) :=
    fun x => by
      rw [Real.sqrt_eq_zero_of_nonpos hM, Complex.ofReal_zero, div_zero, cvec, Pi.zero_apply,
        Complex.ofReal_zero, zero_div]
  have h1 := h f f'
  simp only [e] at h1
  exact h1

/-- The determinant and the entries of the real pencil under the form bound (29.1) [eq:P26], for
every real parameter. -/
private lemma chartCell_real : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M d : ℝ) (X : Sq n → ℝ), 0 < n →
    FormLe M d n (cvec X) (1 / 2) → IsUnit (chartPencil M d n X).det ∧
      ∀ x z, |(chartPencil M d n X)⁻¹ x z| ≤ C * (1 + Real.log n) := by
  obtain ⟨C, hC, h⟩ := form_inverse
  have key : ∀ (n : ℕ) (M d : ℝ) (X : Sq n → ℝ), 0 < n → 0 < M →
      FormLe M d n (cvec X) (1 / 2) → IsUnit (chartPencil M d n X).det ∧
        ∀ x z, |(chartPencil M d n X)⁻¹ x z| ≤ C * (1 + Real.log n) := by
    intro n M d X hn hM hf
    obtain ⟨h1, -, h2, -⟩ := h n M d (cvec X) hn hM hf
    rw [chartCell_map] at h1
    rw [chartCell_map, chartCell_inv] at h2
    rw [← RingHom.map_det, isUnit_iff_ne_zero, Complex.ofRealHom_eq_coe] at h1
    refine ⟨isUnit_iff_ne_zero.2 fun h0 => h1 (by rw [h0, Complex.ofReal_zero]), fun x z => ?_⟩
    have h3 := h2 x z
    rwa [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
      Real.norm_eq_abs] at h3
  refine ⟨C, hC, fun n M d X hn hf => ?_⟩
  rcases lt_or_ge 0 M with hM | hM
  · exact key n M d X hn hM hf
  · rw [chartCell_neg hM]
    exact key n 1 d 0 hn one_pos (chartCell_neg_form hM hf)

/-- The pencil is symmetric. -/
private lemma chartCell_symm (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    (chartPencil M d n X)ᵀ = chartPencil M d n X := by
  have h : (Chart.dirKin ℝ n)ᵀ = Chart.dirKin ℝ n := by
    ext x z
    simp only [Chart.dirKin, transpose_apply, of_apply]
    rw [abs_sub_comm (z.1.val : ℤ), abs_sub_comm (z.2.val : ℤ)]
    simp only [eq_comm]
  unfold chartPencil
  rw [transpose_sub, diagonal_transpose, h]

/-! ### Gaussian tails along a curve, §39.1 [inw:33.1] -/

section Gauss

variable {κ : Type} [Fintype κ]

/-- The standard Gaussian law is a probability law. -/
private lemma chartCell_prob : IsProbabilityMeasure (stdGauss κ) := by
  unfold stdGauss
  infer_instance

/-- The exponential moment of a linear form of a standard Gaussian vector. -/
private lemma chartCell_exp (v : κ → ℝ) :
    Integrable (fun z => Real.exp (v ⬝ᵥ z)) (stdGauss κ) ∧
      ∫ z, Real.exp (v ⬝ᵥ z) ∂stdGauss κ = Real.exp (vlen v ^ 2 / 2) := by
  have e : (fun z : κ → ℝ => Real.exp (v ⬝ᵥ z)) = fun z => ∏ i, Real.exp (v i * z i) := by
    funext z
    rw [dotProduct, Real.exp_sum]
  have h1 : ∀ a : ℝ, ∫ x, Real.exp (a * x) ∂ProbabilityTheory.gaussianReal 0 1 =
      Real.exp (a ^ 2 / 2) := fun a => by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) a
    simpa [ProbabilityTheory.mgf] using h
  rw [e]
  constructor
  · exact Integrable.fintype_prod fun i => ProbabilityTheory.integrable_exp_mul_gaussianReal (v i)
  · unfold stdGauss
    rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (v i * x))]
    simp only [h1]
    rw [← Real.exp_sum, ← Finset.sum_div]
    unfold vlen
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]

/-- The Cauchy–Schwarz inequality. -/
private lemma chartCell_cs (v w : κ → ℝ) : |v ⬝ᵥ w| ≤ vlen v * vlen w := by
  unfold vlen dotProduct
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The tail of a sum of moduli of linear forms with norms at most `w_jΛ`, `∑_j w_j = m`, at the
level `e√q·mΛ`. -/
private lemma chartCell_sum_tail {J : Type} [Fintype J] (v : J → κ → ℝ) (w : J → ℝ) {m Λ q : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hm : ∑ j, w j = m) (hm0 : 0 < m) (hΛ : 0 < Λ)
    (hv : ∀ j, vlen (v j) ≤ w j * Λ) (hq : 2 ≤ q) :
    stdGauss κ {z | Real.exp 1 * √q * (m * Λ) < ∑ j, |v j ⬝ᵥ z|} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  have hP := chartCell_prob (κ := κ)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.exp 1 * √q := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hL2 : L ^ 2 = Real.exp 1 ^ 2 * q := by
    rw [hL, mul_pow, Real.sq_sqrt (by linarith)]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  obtain ⟨s, hs⟩ : ∃ s : J → κ → ℝ, ∀ j, s j = (L / Λ / w j) • v j := ⟨_, fun _ => rfl⟩
  have hs1 : ∀ j, vlen (s j) ≤ L := by
    intro j
    have h1 : vlen (s j) = L / Λ / w j * vlen (v j) := by
      rw [hs]
      unfold vlen
      have h0 : 0 ≤ L / Λ / w j := div_nonneg (div_nonneg hL0.le hΛ.le) (hw j)
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg h0]
    rw [h1]
    rcases (hw j).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, zero_mul]
      exact hL0.le
    · calc _ ≤ L / Λ / w j * (w j * Λ) :=
            mul_le_mul_of_nonneg_left (hv j) (by positivity)
        _ = L := by field_simp
  have hs2 : ∀ j z, w j * |s j ⬝ᵥ z| = L / Λ * |v j ⬝ᵥ z| := by
    intro j z
    rcases (hw j).eq_or_lt with h0 | h0
    · have h1 : |v j ⬝ᵥ z| ≤ 0 := by
        refine (chartCell_cs _ _).trans ?_
        have h2 := hv j
        rw [← h0, zero_mul] at h2
        exact mul_nonpos_of_nonpos_of_nonneg h2 (Real.sqrt_nonneg _)
      rw [← h0, zero_mul, le_antisymm h1 (abs_nonneg _), mul_zero]
    · rw [hs, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
      field_simp
  obtain ⟨f, hf⟩ : ∃ f : (κ → ℝ) → ℝ, ∀ z, f z =
      ∑ j, w j / m * (Real.exp (s j ⬝ᵥ z) + Real.exp (-s j ⬝ᵥ z)) := ⟨_, fun _ => rfl⟩
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    rw [hf]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (hw j) hm0.le) (by positivity)
  have hw1 : ∑ j, w j / m = 1 := by rw [← Finset.sum_div, hm, div_self hm0.ne']
  have hvneg : ∀ j, vlen (-s j) = vlen (s j) := fun j => by
    unfold vlen
    simp only [Pi.neg_apply, norm_neg]
  have hint : ∀ j, Integrable (fun z => w j / m *
      (Real.exp (s j ⬝ᵥ z) + Real.exp (-s j ⬝ᵥ z))) (stdGauss κ) := fun j =>
    ((chartCell_exp (s j)).1.add (chartCell_exp (-s j)).1).const_mul _
  have hfe : f = fun z => ∑ j, w j / m * (Real.exp (s j ⬝ᵥ z) + Real.exp (-s j ⬝ᵥ z)) :=
    funext hf
  have hfi : Integrable f (stdGauss κ) := by
    rw [hfe]
    exact integrable_finsetSum _ fun j _ => hint j
  have hfb : ∫ z, f z ∂stdGauss κ ≤ 2 * Real.exp (L ^ 2 / 2) := by
    rw [hfe, integral_finsetSum _ fun j _ => hint j]
    calc _ ≤ ∑ j, w j / m * (2 * Real.exp (L ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [integral_const_mul, integral_add (chartCell_exp (s j)).1 (chartCell_exp (-s j)).1,
            (chartCell_exp (s j)).2, (chartCell_exp (-s j)).2, hvneg, ← two_mul]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw j) hm0.le)
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
          have : vlen (s j) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs1 j) 2
          linarith
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hsub : {z | Real.exp 1 * √q * (m * Λ) < ∑ j, |v j ⬝ᵥ z|} ⊆
      {z | Real.exp (L ^ 2) ≤ f z} := by
    intro z hz
    rw [Set.mem_ofPred_eq, ← hL] at hz
    have h1 : L ^ 2 ≤ ∑ j, w j / m * |s j ⬝ᵥ z| := by
      have h2 : ∑ j, w j / m * |s j ⬝ᵥ z| = L / Λ / m * ∑ j, |v j ⬝ᵥ z| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_mul_eq_mul_div, hs2]
        ring
      rw [h2]
      calc L ^ 2 = L / Λ / m * (L * (m * Λ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hz.le (by positivity)
    have h3 : Real.exp (∑ j, w j / m * |s j ⬝ᵥ z|) ≤ ∑ j, w j / m * Real.exp |s j ⬝ᵥ z| :=
      convexOn_exp.map_sum_le (fun j _ => div_nonneg (hw j) hm0.le) hw1 fun j _ => Set.mem_univ _
    refine (Real.exp_le_exp.2 h1).trans (h3.trans ?_)
    rw [hf]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw j) hm0.le)
    rw [neg_dotProduct]
    rcases abs_choice (s j ⬝ᵥ z) with h | h <;> rw [h] <;>
      linarith [Real.exp_pos (s j ⬝ᵥ z), Real.exp_pos (-(s j ⬝ᵥ z))]
  have h1 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hfi
    (Real.exp (L ^ 2))
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := h1.trans hfb
  rw [← le_div_iff₀' (Real.exp_pos _)] at h2
  refine h2.trans ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  calc 2 * Real.exp (L ^ 2 / 2 - L ^ 2) ≤ Real.exp 1 * Real.exp (L ^ 2 / 2 - L ^ 2) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (1 + (L ^ 2 / 2 - L ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [hL2]
        nlinarith [mul_le_mul he he zero_le_two (Real.exp_pos 1).le]

/-- The points of a grid of step `ρ/K` on one side of zero: the value there is at most the value at
zero and the sum of the increments. -/
private lemma chartCell_grid (y : ℝ → ℝ) (c : ℝ) (K : ℕ) : ∀ i ≤ K, |y (c * i)| ≤
    |y 0| + ∑ j : Fin K, |y (c * ((j : ℕ) + 1 : ℕ)) - y (c * (j : ℕ))| := by
  intro i hi
  have h : ∀ i : ℕ, |y (c * i)| ≤
      |y 0| + ∑ j ∈ Finset.range i, |y (c * (j + 1 : ℕ)) - y (c * j)| := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have := abs_add_le (y (c * (i + 1 : ℕ)) - y (c * i)) (y (c * i))
      rw [sub_add_cancel] at this
      linarith
  refine (h i).trans (add_le_add_right ?_ _)
  rw [Fin.sum_univ_eq_sum_range (fun j => |y (c * (j + 1 : ℕ)) - y (c * j)|) K]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j _ _ => abs_nonneg _

/-- The tail on a grid of `K` steps on both sides of zero, for a curve of coefficient vectors with
the bound `Λ` and the Lipschitz constant `Λ` on `|t| ≤ ρ`. -/
private lemma chartCell_grid_tail {β : ℝ → κ → ℝ} {ρ Λ q : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 < Λ)
    (h0 : vlen (β 0) ≤ Λ)
    (hL : ∀ r t : ℝ, |r| ≤ ρ → |t| ≤ ρ → vlen (β t - β r) ≤ Λ * |t - r|) (hq : 2 ≤ q) {K : ℕ}
    (hK : 0 < K) :
    stdGauss κ {z | ∃ e : Bool, ∃ i ≤ K, Real.exp 1 * √q * ((1 + 2 * ρ) * Λ) <
      |β ((if e then ρ / K else -(ρ / K)) * i) ⬝ᵥ z|} ≤ ENNReal.ofReal (Real.exp (-q)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨c, hc⟩ : ∃ c : Bool → ℝ, ∀ e, c e = if e then ρ / K else -(ρ / K) := ⟨_, fun _ => rfl⟩
  have hca : ∀ e, |c e| = ρ / K := fun e => by
    have : 0 ≤ ρ / K := by positivity
    rw [hc]
    cases e <;> simp [abs_of_nonneg this]
  have hcr : ∀ e, ∀ i ≤ K, |c e * i| ≤ ρ := fun e i hi => by
    rw [abs_mul, hca, Nat.abs_cast]
    calc ρ / K * i ≤ ρ / K * K := by gcongr
      _ = ρ := by field_simp
  let v : Option (Bool × Fin K) → κ → ℝ := fun j => match j with
    | none => β 0
    | some p => β (c p.1 * ((p.2 : ℕ) + 1 : ℕ)) - β (c p.1 * (p.2 : ℕ))
  let w : Option (Bool × Fin K) → ℝ := fun j => match j with
    | none => 1
    | some _ => ρ / K
  have hw : ∀ j, 0 ≤ w j := by
    rintro (_ | p)
    · exact zero_le_one
    · exact div_nonneg hρ hK0.le
  have hm : ∑ j, w j = 1 + 2 * ρ := by
    rw [Fintype.sum_option]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hv : ∀ j, vlen (v j) ≤ w j * Λ := by
    rintro (_ | p)
    · simpa only [v, w, one_mul] using h0
    · have h1 := hL _ _ (hcr p.1 (p.2 : ℕ) p.2.isLt.le) (hcr p.1 ((p.2 : ℕ) + 1) p.2.isLt)
      rw [← mul_sub, abs_mul, hca] at h1
      push_cast at h1
      rw [add_sub_cancel_left, abs_one, mul_one] at h1
      simp only [v, w]
      push_cast
      linarith
  refine (measure_mono ?_).trans (chartCell_sum_tail v w hw hm (by positivity) hΛ hv hq)
  rintro z ⟨e, i, hi, h⟩
  rw [← hc] at h
  refine lt_of_lt_of_le h ((chartCell_grid (fun t => β t ⬝ᵥ z) (c e) K i hi).trans ?_)
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h1 : ∀ e, ∑ j : Fin K, |v (some (e, j)) ⬝ᵥ z| = ∑ j : Fin K,
      |β (c e * ((j : ℕ) + 1 : ℕ)) ⬝ᵥ z - β (c e * (j : ℕ)) ⬝ᵥ z| := fun e =>
    Finset.sum_congr rfl fun j _ => by rw [← sub_dotProduct]
  refine add_le_add_right ?_ _
  rw [← h1]
  exact Finset.single_le_sum (f := fun e => ∑ j : Fin K, |v (some (e, j)) ⬝ᵥ z|)
    (fun e _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ e)

/-- The projection of a standard Gaussian vector on a curve of coefficient vectors exceeds
`e√q(1 + 2ρ)Λ` somewhere on `|t| ≤ ρ` with probability at most `e^{−q}`, §39.1 [inw:33.1]. -/
private lemma chartCell_curve_tail {β : ℝ → κ → ℝ} {ρ Λ q : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ)
    (hB : ∀ t : ℝ, |t| ≤ ρ → vlen (β t) ≤ Λ)
    (hL : ∀ r t : ℝ, |r| ≤ ρ → |t| ≤ ρ → vlen (β t - β r) ≤ Λ * |t - r|) (hq : 2 ≤ q) :
    stdGauss κ {z | ∃ t : ℝ, |t| ≤ ρ ∧ Real.exp 1 * √q * ((1 + 2 * ρ) * Λ) < |β t ⬝ᵥ z|} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp 1 * √q * ((1 + 2 * ρ) * Λ) := ⟨_, rfl⟩
  rcases hΛ.eq_or_lt with h0 | h0
  · refine (le_of_eq ?_).trans (zero_le (a := ENNReal.ofReal (Real.exp (-q))))
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro z ⟨t, ht, h⟩
    have h1 := (chartCell_cs (β t) z).trans
      (mul_le_mul_of_nonneg_right (hB t ht) (Real.sqrt_nonneg _))
    rw [← h0, zero_mul] at h1
    rw [← h0, mul_zero, mul_zero] at h
    exact absurd h1 (not_le.2 h)
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set (κ → ℝ), ∀ n, E n = {z | ∃ e : Bool, ∃ i ≤ n + 1,
      W < |β ((if e then ρ / (n + 1 : ℕ) else -(ρ / (n + 1 : ℕ))) * i) ⬝ᵥ z|} :=
    ⟨_, fun _ => rfl⟩
  have hEb : ∀ n, stdGauss κ (E n) ≤ ENNReal.ofReal (Real.exp (-q)) := fun n => by
    rw [hE, hW]
    exact chartCell_grid_tail hρ h0 (hB 0 (by rwa [abs_zero])) hL hq n.succ_pos
  have hmono : Monotone fun k : ℕ => ⋂ n ≥ k, E n := fun k k' hk z hz =>
    Set.mem_iInter₂.2 fun n hn => Set.mem_iInter₂.1 hz n (hk.trans hn)
  have hsub : {z | ∃ t : ℝ, |t| ≤ ρ ∧ Real.exp 1 * √q * ((1 + 2 * ρ) * Λ) < |β t ⬝ᵥ z|} ⊆
      ⋃ k : ℕ, ⋂ n ≥ k, E n := by
    rintro z ⟨t, ht, h⟩
    rw [← hW] at h
    obtain ⟨k, hk⟩ := exists_nat_gt (Λ * ρ * vlen z / (|β t ⬝ᵥ z| - W))
    rw [div_lt_iff₀ (by linarith)] at hk
    refine Set.mem_iUnion.2 ⟨k, Set.mem_iInter₂.2 fun n hn => ?_⟩
    have hK0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n + 1 := ⟨_, rfl⟩
    have hx0 : 0 ≤ |t| / ρ * K := by positivity
    have hx1 : |t| / ρ * K ≤ K := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ ht hρ)
    have hi1 := Nat.floor_le hx0
    have hi2 := (Nat.lt_floor_add_one (|t| / ρ * K)).le
    have hiK : ⌊|t| / ρ * K⌋₊ ≤ K := Nat.floor_le_of_le hx1
    generalize ⌊|t| / ρ * K⌋₊ = i at hi1 hi2 hiK
    rw [← hK] at hK0
    have htx : ρ / K * (|t| / ρ * K) = |t| := by
      rcases hρ.eq_or_lt with h1 | h1
      · rw [← h1] at ht ⊢
        rw [le_antisymm ht (abs_nonneg t)]
        simp
      · field_simp
    have hρK : 0 ≤ ρ / K := by positivity
    have hd : |ρ / K * i - (|t|)| ≤ ρ / K := by
      rw [← htx, ← mul_sub, abs_mul, abs_of_nonneg hρK]
      refine mul_le_of_le_one_right hρK (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨e, he⟩ : ∃ e : Bool, |(if e then ρ / K else -(ρ / K)) * i - t| ≤ ρ / K := by
      rcases le_total 0 t with h1 | h1
      · exact ⟨true, by simpa [abs_of_nonneg h1] using hd⟩
      · refine ⟨false, ?_⟩
        rw [abs_of_nonpos h1] at hd
        rw [abs_sub_comm] at hd
        simpa [sub_eq_add_neg, add_comm] using hd
    rw [hE, ← hK]
    refine ⟨e, i, hiK, ?_⟩
    have hr : |(if e then ρ / K else -(ρ / K)) * (i : ℝ)| ≤ ρ := by
      have h2 : |if e then ρ / K else -(ρ / K)| = ρ / K := by
        cases e <;> simp [abs_of_nonneg hρK]
      rw [abs_mul, h2, Nat.abs_cast]
      calc ρ / K * i ≤ ρ / K * K := by gcongr
        _ = ρ := by field_simp
    generalize (if e then ρ / K else -(ρ / K)) * (i : ℝ) = r at he hr
    have h3 : |β t ⬝ᵥ z - β r ⬝ᵥ z| ≤ Λ * (ρ / K) * vlen z := by
      rw [← sub_dotProduct]
      refine (chartCell_cs _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      refine (hL r t hr ht).trans (mul_le_mul_of_nonneg_left ?_ h0.le)
      rwa [abs_sub_comm]
    have h4 : Λ * (ρ / K) * vlen z < |β t ⬝ᵥ z| - W := by
      have h5 : (k : ℝ) ≤ K := by
        rw [hK]
        exact_mod_cast hn.le.trans n.le_succ
      rw [show Λ * (ρ / K) * vlen z = Λ * ρ * vlen z / K by ring, div_lt_iff₀ hK0]
      refine hk.trans_le ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h5 (by linarith)
    have h6 := abs_sub_abs_le_abs_sub (β t ⬝ᵥ z) (β r ⬝ᵥ z)
    linarith
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun k => (measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.2 le_rfl))).trans
    (hEb k)

/-- The pair `(X', Z')` of §39.1 [inw:33.1] has the law of `(X, Z)`. -/
private lemma chartCell_rotate {α : ℝ} (hs : 0 < Real.sin α) :
    MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) =>
        (Real.cos α • p.1 + Real.sin α • p.2,
          backNoise (Real.cos α) (Real.sin α) p.1 (Real.cos α • p.1 + Real.sin α • p.2)))
      ((stdGauss κ).prod (stdGauss κ)) ((stdGauss κ).prod (stdGauss κ)) := by
  have hG : ProbabilityTheory.IsGaussian (stdGauss κ) := by
    have h : stdGauss κ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)).map
        (EuclideanSpace.equiv κ ℝ) := by
      rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id.symm
    rw [h]
    infer_instance
  have hneg : (stdGauss κ).map (fun x => -x) = stdGauss κ := by
    have h1 : ∀ _ : κ, MeasurePreserving (fun x : ℝ => -x) (ProbabilityTheory.gaussianReal 0 1)
        (ProbabilityTheory.gaussianReal 0 1) := fun _ =>
      ⟨measurable_neg, by rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]⟩
    exact (measurePreserving_pi _ _ h1).map_eq
  have h0 : ∀ L : StrongDual ℝ (κ → ℝ), ∫ x, L x ∂stdGauss κ = 0 := by
    intro L
    have h1 : ∫ x, L x ∂stdGauss κ = -∫ x, L x ∂stdGauss κ := by
      conv_lhs => rw [← hneg]
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [map_neg]
      exact integral_neg _
    linarith
  have hrot := ProbabilityTheory.IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero h0 α
  have e : (fun p : (κ → ℝ) × (κ → ℝ) => (Real.cos α • p.1 + Real.sin α • p.2,
      backNoise (Real.cos α) (Real.sin α) p.1 (Real.cos α • p.1 + Real.sin α • p.2))) =
        ContinuousLinearMap.rotation α := by
    funext p
    rw [ContinuousLinearMap.rotation_apply]
    refine Prod.ext rfl ?_
    funext i
    simp only [backNoise, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    rw [inv_mul_eq_iff_eq_mul₀ hs.ne']
    linear_combination (p.1 i) * Real.sin_sq_add_cos_sq α
  rw [e]
  exact ⟨by fun_prop, hrot⟩

/-- **The test `|Z'·b_z| ≤ W` at the outputs in the domain**, §39.1 [inw:33.1], under the
unrestricted law of `(X, Z)`: with `W ≥ e√q(1 + 2ρ)Λ` it fails with probability at most `e^{−q}`. -/
private lemma chartCell_good_tail [DecidableEq κ] {ρ Λ α q W : ℝ} {Dom : Set (κ → ℝ)}
    {b : (κ → ℝ) → κ → ℝ} {Φ : ℝ → (κ → ℝ) → κ → ℝ} (h : FlowOk ρ Λ Dom b Φ)
    (hs : 0 < Real.sin α) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hq : 2 ≤ q)
    (hW : Real.exp 1 * √q * ((1 + 2 * ρ) * Λ) ≤ W) :
    ((stdGauss κ).prod (stdGauss κ)) {p | Real.cos α • p.1 + Real.sin α • p.2 ∈ Dom ∧
        Real.cos α • p.1 + Real.sin α • p.2 ∉
          goodOut (Real.cos α) (Real.sin α) ρ W Dom b Φ p.1} ≤ ENNReal.ofReal (Real.exp (-q)) := by
  have hP := chartCell_prob (κ := κ)
  obtain ⟨T, hT⟩ : ∃ T : Set ((κ → ℝ) × (κ → ℝ)), T = {p | p.1 ∈ Dom ∧
    ¬ ∀ t : ℝ, |t| ≤ ρ → |p.2 ⬝ᵥ b (Φ t p.1)| ≤ W} := ⟨_, rfl⟩
  have hTm : MeasurableSet T := by
    have h1 : Measurable fun p : (κ → ℝ) × (κ → ℝ) =>
        (Real.cos α • p.1 - Real.sin α • p.2, p.1) := by fun_prop
    have h2 : T = Prod.fst ⁻¹' Dom ∩
        ((fun p : (κ → ℝ) × (κ → ℝ) => (Real.cos α • p.1 - Real.sin α • p.2, p.1)) ⁻¹'
          {p | p.2 ∈ goodOut (Real.cos α) (Real.sin α) ρ W Dom b Φ p.1})ᶜ := by
      ext p
      have h3 : backNoise (Real.cos α) (Real.sin α) (Real.cos α • p.1 - Real.sin α • p.2) p.1 =
          p.2 := by
        unfold backNoise
        rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      simp only [hT, goodOut, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff, h3, not_and]
      tauto
    rw [h2]
    exact (measurable_fst h.meas_dom).inter (h1 (goodOut_meas h _ _ W)).compl
  have h1 := (chartCell_rotate (κ := κ) hs).measure_preimage hTm.nullMeasurableSet
  refine (measure_mono ?_).trans (h1.trans_le ?_)
  · rintro p ⟨h2, h3⟩
    rw [hT]
    exact ⟨h2, fun h4 => h3 ⟨h2, h4⟩⟩
  rw [Measure.prod_apply hTm]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-q))) fun Y => ?_).trans
    (by simp)
  by_cases hY : Y ∈ Dom
  · have h2 := chartCell_curve_tail (β := fun t => b (Φ t Y)) hρ hΛ
      (fun t ht => (h.flow Y hY t ht).2.1) (fun r t hr ht => h.lip Y hY r t hr ht) hq
    refine (measure_mono ?_).trans h2
    intro g hg
    rw [Set.mem_preimage, hT] at hg
    obtain ⟨-, hg⟩ := hg
    push Not at hg
    obtain ⟨t, ht, hg⟩ := hg
    rw [dotProduct_comm] at hg
    exact ⟨t, ht, hW.trans_lt hg⟩
  · have h3 : Prod.mk Y ⁻¹' T = ∅ := by
      ext g
      simp [hT, hY]
    rw [h3, measure_empty]
    exact zero_le

end Gauss

/-! ### The flow of a chart at its fixed sketch, Proposition 23 [pr:chart] -/

/-- The flow of the square of a chart has the bounds of a flow, with `U^C ≤ Λ`. -/
private lemma chartCell_flow {a₀ C C₁ Cp D U M d ρ Λ : ℝ} {N r : ℕ}
    (Q : CenterChart a₀ C C₁ Cp D U M d N r) (h1 : ρ ≤ U ^ (-C)) (h2 : U ^ C ≤ Λ) :
    FlowOk ρ Λ Q.cell.Dom Q.cell.b Q.cell.Φ := by
  have m1 : Measurable fun X : Sq (32 * N + 1) → ℝ => (X, Q.Y) := by fun_prop
  refine ⟨(m1 Q.map.meas_dom).inter (m1 Q.resp.meas_test), Q.map.meas_field.comp m1, ?_,
    fun w hw => Q.map.start _ hw.1, fun w hw t ht => ?_, fun w hw s t hs ht => ?_,
    fun w hw s t hst => Q.map.flow_group _ hw.1 s t (hst.trans h1), fun t ht => ?_⟩
  · have m2 : Measurable fun p : ℝ × (Sq (32 * N + 1) → ℝ) => (p.1, (p.2, Q.Y)) := by fun_prop
    exact Q.map.meas_flow.comp m2
  · obtain ⟨f1, f2, f3, f4⟩ := Q.map.flow _ hw.1 t (ht.trans h1)
    exact ⟨f1, f2.trans h2, f3, f4.trans h2⟩
  · exact (Q.map.flow_lip _ hw.1 s t (hs.trans h1) (ht.trans h1)).trans
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  · obtain ⟨f1, f2⟩ := Q.map.flow_density t (ht.trans h1) Q.Y
    exact ⟨f1.mono fun X hX => hX.1, fun A hA hAm => f2 A (fun X hX => (hA hX).1) hAm⟩

/-! ### The statements on the square of a chart -/

/-- The entry at the center along the flow is at most `C(1 + log n)` for the side `n` of the square,
from the form bound (29.1) [eq:P26], and the pencils are invertible, §39.2 [inw:33.2]. -/
theorem chart_gap : ∃ Cg : ℝ, 0 < Cg ∧ ∀ {a₀ C C₁ Cp D U M d : ℝ} {N r : ℕ}
    (Q : CenterChart a₀ C C₁ Cp D U M d N r), ∀ w, (w, Q.Y) ∈ Q.Dom →
      ContinuousOn (Q.gap w) (Set.Icc (-U ^ (-C)) (U ^ (-C))) ∧ ∀ t : ℝ, |t| ≤ U ^ (-C) →
        IsUnit (chartPencil M d (32 * N + 1) (Q.Φ t (w, Q.Y))).det ∧
          |Q.gap w t| ≤ Cg * (1 + Real.log (32 * N + 1)) := by
  obtain ⟨Cg, hCg, h⟩ := chartCell_real
  refine ⟨Cg, hCg, fun {a₀ C C₁ Cp D U M d N r} Q w hw => ?_⟩
  have key : ∀ t : ℝ, |t| ≤ U ^ (-C) →
      IsUnit (chartPencil M d (32 * N + 1) (Q.Φ t (w, Q.Y))).det ∧
        |Q.gap w t| ≤ Cg * (1 + Real.log (32 * N + 1)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := h (32 * N + 1) M d (Q.Φ t (w, Q.Y)) (Nat.succ_pos _)
      (Q.resp.form _ _ (Q.resp.stay _ hw t ht))
    have h3 := h2 (sqCtr N) (sqCtr N)
    push_cast at h3
    exact ⟨h1, h3⟩
  refine ⟨fun t ht => ContinuousAt.continuousWithinAt ?_, key⟩
  have ht' : |t| ≤ U ^ (-C) := abs_le.2 ht
  have hΦ : ContinuousAt (fun s => Q.Φ s (w, Q.Y)) t := (Q.map.flow _ hw t ht').1.continuousAt
  have hA : ContinuousAt (fun s => chartPencil M d (32 * N + 1) (Q.Φ s (w, Q.Y))) t := by
    have hc : Continuous fun X : Sq (32 * N + 1) → ℝ => chartPencil M d (32 * N + 1) X := by
      unfold chartPencil
      refine continuous_const.sub (Continuous.matrix_diagonal ?_)
      exact continuous_pi fun x => continuous_const.add ((continuous_apply x).div_const _)
    exact hc.continuousAt.comp hΦ
  have hdet := isUnit_iff_ne_zero.1 (key t ht').1
  have hg : Q.gap w = fun s => (chartPencil M d (32 * N + 1) (Q.Φ s (w, Q.Y))).det⁻¹ *
      (chartPencil M d (32 * N + 1) (Q.Φ s (w, Q.Y))).adjugate (sqCtr N) (sqCtr N) := by
    funext s
    unfold CenterChart.gap
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hg]
  have hd1 : ContinuousAt (fun s => (chartPencil M d (32 * N + 1) (Q.Φ s (w, Q.Y))).det) t :=
    (continuous_id.matrix_det).continuousAt.comp hA
  have hd2 : ContinuousAt (fun s =>
      (chartPencil M d (32 * N + 1) (Q.Φ s (w, Q.Y))).adjugate (sqCtr N) (sqCtr N)) t :=
    ((continuous_id.matrix_adjugate).matrix_elem (sqCtr N) (sqCtr N)).continuousAt.comp hA
  exact (hd1.inv₀ hdet).mul hd2

/-- The square of a chart has the bounds that §39 [sec:determinant] reads, with one constant `Λ`
for the
power `U^C` and for the entry at the center. -/
theorem chart_cell_ok : ∃ Cg : ℝ, 0 < Cg ∧ ∀ {a₀ C C₁ Cp D U M d ρ Λ : ℝ} {N r : ℕ}
    (Q : CenterChart a₀ C C₁ Cp D U M d N r), 0 ≤ ρ → ρ ≤ U ^ (-C) → U ^ C ≤ Λ →
      Cg * (1 + Real.log (32 * N + 1)) ≤ Λ → 16 * (ρ * Λ) ≤ 1 → Q.cell.Ok ρ Λ := by
  obtain ⟨Cg, hCg, h⟩ := chart_gap
  refine ⟨16 * Cg, by positivity, fun {a₀ C C₁ Cp D U M d ρ Λ N r} Q hρ h1 h2 h3 h4 => ?_⟩
  have m1 : Measurable fun X : Sq (32 * N + 1) → ℝ => (X, Q.Y) := by fun_prop
  refine ⟨m1 Q.map.meas_ret, chartCell_flow Q h1 h2, fun w hw => ?_⟩
  obtain ⟨g1, g2⟩ := h Q w hw.1
  have hG : ρ * (16 * (Cg * (1 + Real.log (32 * N + 1)))) ≤ ρ * Λ :=
    mul_le_mul_of_nonneg_left (by linarith) hρ
  have h5 := effShift_ok (γ := Q.gap w) (ρ := ρ) (g1.mono (Set.Icc_subset_Icc (by linarith) h1))
    (fun t ht => (g2 t (ht.trans h1)).2) hρ (by linarith)
  exact ⟨h5.zero, fun s t hs ht => (h5.lip s t hs ht).trans
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

/-- The boundary data of the output `Φ_t w` against the output `w` with the point change `x` at the
center, (39.2) [eq:D9]: both pencils are invertible, the boundary matrices agree up to `δ`, and so
do the rows at the center up to a multiplier `1 + O(η)`. -/
structure PairOk (M d δ η : ℝ) (D : FlowCell) (t : ℝ) (w : Sq D.side → ℝ) : Prop where
  /-- The pencil of the output. -/
  unit : IsUnit (chartPencil M d D.side (D.Φ t w)).det
  /-- The pencil of the point change. -/
  unit' : IsUnit (chartPencil M d D.side w - D.x t w • pointProj ℝ D.ctr).det
  /-- The boundary matrix. -/
  bdry : OpLe (schurS (bdry ℝ D.side) (chartPencil M d D.side (D.Φ t w)) -
    schurS (bdry ℝ D.side) (chartPencil M d D.side w - D.x t w • pointProj ℝ D.ctr)) δ
  /-- The row at the center. -/
  row : ∃ m : ℝ, |m - 1| ≤ η ∧
    vlen (schurV (AndersonEdge.Chart.bdry ℝ D.side) (chartPencil M d D.side (D.Φ t w)) D.ctr -
      m • schurV (AndersonEdge.Chart.bdry ℝ D.side)
        (chartPencil M d D.side w - D.x t w • pointProj ℝ D.ctr) D.ctr) ≤ δ

/-- **Two outputs on one flow line**, (39.2) [eq:D9] with the error `e^{−a₀U}` of (29.9)
[eq:P34]. -/
theorem chart_pair : ∃ Cg : ℝ, 0 < Cg ∧ ∀ {a₀ C C₁ Cp D U M d ρ Λ : ℝ} {N r : ℕ}
    (Q : CenterChart a₀ C C₁ Cp D U M d N r), ρ ≤ U ^ (-C) →
      Cg * (1 + Real.log (32 * N + 1)) ≤ Λ → 16 * (ρ * Λ) ≤ 1 → ∀ w ∈ Q.cell.Dom, ∀ t : ℝ,
        |t| ≤ ρ → PairOk M d (Real.exp (-(a₀ * U))) (ρ * Λ) Q.cell t w := by
  obtain ⟨Cg, hCg, h⟩ := chart_gap
  refine ⟨16 * Cg, by positivity, fun {a₀ C C₁ Cp D U M d ρ Λ N r} Q h1 h3 h4 w hw t ht => ?_⟩
  have hρ : 0 ≤ ρ := (abs_nonneg t).trans ht
  obtain ⟨g1, g2⟩ := h Q w hw.1
  have hG : ρ * (16 * (Cg * (1 + Real.log (32 * N + 1)))) ≤ ρ * Λ :=
    mul_le_mul_of_nonneg_left (by linarith) hρ
  obtain ⟨h5, h6⟩ := effShift_row (γ := Q.gap w) (ρ := ρ)
    (g1.mono (Set.Icc_subset_Icc (by linarith) h1)) (fun t ht => (g2 t (ht.trans h1)).2) hρ
    (by linarith) t ht
  have hU : |(0 : ℝ)| ≤ U ^ (-C) := by
    rw [abs_zero]
    exact hρ.trans h1
  have h0 : Q.Φ 0 (w, Q.Y) = w := Q.map.start _ hw.1
  have h7 := Q.resp.response (w, Q.Y) hw 0 t hU (by rw [zero_add]; exact ht.trans h1)
  simp only [zero_add, h0] at h7
  have hu0 := (g2 0 hU).1
  rw [h0] at hu0
  have hgap : (chartPencil M d (32 * N + 1) w)⁻¹ (sqCtr N) (sqCtr N) = Q.gap w 0 := by
    unfold CenterChart.gap
    rw [h0]
  rw [← hgap] at h5 h6
  obtain ⟨k1, k2, k3⟩ := effShift_matrix (chartPencil M d (32 * N + 1) w)
    (bdry ℝ (32 * N + 1)) (sqCtr N) (chartCell_symm M d _ w) hu0 (c := pathC (Q.gap w)) (t := t)
    (δ := Real.exp (-(a₀ * U))) h5 h7.1 h7.2
  rw [hgap] at k1 k2 k3 h6
  exact ⟨(g2 t (ht.trans h1)).1, k1, k2, _, h6.trans (by linarith), k3⟩

/-- The tests at the output fail rarely under the unrestricted law of `(X, Z)`, §39.1 [inw:33.1]:
the first rotation of (29.6) [eq:P31], the test (29.3) [eq:P28] at `X'`, and the bound of `Z'·b_z`
along the curve. -/
theorem chart_exit {a₀ C C₁ Cp D U M d ρ Λ : ℝ} {N r : ℕ} (Q : CenterChart a₀ C C₁ Cp D U M d N r)
    (hc : Q.cell.Ok ρ Λ) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) {α : ℝ} (hα : |α| ≤ (U ^ (-C₁)) ^ 2)
    (hs : 0 < Real.sin α) {q W : ℝ} (hq : 2 ≤ q)
    (hW : Real.exp 1 * √q * ((1 + 2 * ρ) * Λ) ≤ W) :
    ((stdGauss (Sq (32 * N + 1))).prod (stdGauss (Sq (32 * N + 1))))
        {p | p.1 ∈ Q.cell.Ret ∧ Real.cos α • p.1 + Real.sin α • p.2 ∉
          goodOut (Real.cos α) (Real.sin α) ρ W Q.cell.Dom Q.cell.b Q.cell.Φ p.1} ≤
      ENNReal.ofReal (Real.exp (-(3 * U ^ 2))) +
        ENNReal.ofReal (3 * (Cp * Real.exp (-(accA a₀ * U)))) + ENNReal.ofReal (Real.exp (-q)) := by
  have hP := chartCell_prob (κ := Sq (32 * N + 1))
  have m1 : Measurable fun X : Sq (32 * N + 1) → ℝ => (X, Q.Y) := by fun_prop
  have m2 : Measurable fun p : (Sq (32 * N + 1) → ℝ) × (Sq (32 * N + 1) → ℝ) =>
      Real.cos α • p.1 + Real.sin α • p.2 := by fun_prop
  have h3 := chartCell_good_tail (κ := Sq (32 * N + 1)) hc.flow hs hρ hΛ hq hW
  -- the rotation leaves the inner domain
  have h1 : ((stdGauss (Sq (32 * N + 1))).prod (stdGauss (Sq (32 * N + 1))))
      {p | (p.1, Q.Y) ∈ Q.Ret ∧ (Real.cos α • p.1 + Real.sin α • p.2, Q.Y) ∉ Q.Dom} ≤
        ENNReal.ofReal (Real.exp (-(3 * U ^ 2))) := by
    have hm : MeasurableSet {p : (Sq (32 * N + 1) → ℝ) × (Sq (32 * N + 1) → ℝ) |
        (p.1, Q.Y) ∈ Q.Ret ∧ (Real.cos α • p.1 + Real.sin α • p.2, Q.Y) ∉ Q.Dom} :=
      (measurable_fst (m1 Q.map.meas_ret)).inter (m2 (m1 Q.map.meas_dom)).compl
    rw [Measure.prod_apply hm]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-(3 * U ^ 2))))
      fun X => ?_).trans (by simp)
    by_cases hX : (X, Q.Y) ∈ Q.Ret
    · refine (measure_mono ?_).trans (Q.map.rotate _ hX)
      rintro W' ⟨-, hW'⟩
      refine ⟨α, hα, ?_⟩
      have h4 : (fun x => X x * Real.cos α + W' x * Real.sin α) =
          Real.cos α • X + Real.sin α • W' := by
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h4]
      exact hW'
    · refine (le_of_eq ?_).trans (zero_le (a := ENNReal.ofReal (Real.exp (-(3 * U ^ 2)))))
      refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro W' ⟨h4, -⟩
      exact hX h4
  -- the test (29.3) [eq:P28] at the output
  have h2 : ((stdGauss (Sq (32 * N + 1))).prod (stdGauss (Sq (32 * N + 1))))
      {p | (Real.cos α • p.1 + Real.sin α • p.2, Q.Y) ∉ Q.Sk} ≤
        ENNReal.ofReal (3 * (Cp * Real.exp (-(accA a₀ * U)))) := by
    have hm : MeasurableSet {X : Sq (32 * N + 1) → ℝ | (X, Q.Y) ∉ Q.Sk} :=
      (m1 Q.resp.meas_test).compl
    have h4 : (Prod.fst ⁻¹' {X : Sq (32 * N + 1) → ℝ | (X, Q.Y) ∉ Q.Sk} :
        Set ((Sq (32 * N + 1) → ℝ) × (Sq (32 * N + 1) → ℝ))) =
          {X | (X, Q.Y) ∉ Q.Sk} ×ˢ Set.univ := by
      ext
      simp
    have h5 := (chartCell_rotate (κ := Sq (32 * N + 1)) hs).measure_preimage
      (measurable_fst hm).nullMeasurableSet
    rw [h4, Measure.prod_prod, measure_univ, mul_one, ← h4] at h5
    exact h5.trans_le Q.test_fail
  refine (measure_mono (t := (_ ∪ _) ∪ _) ?_).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3))
  rintro p ⟨h4, h5⟩
  by_cases h6 : (Real.cos α • p.1 + Real.sin α • p.2, Q.Y) ∈ Q.Dom
  · by_cases h7 : (Real.cos α • p.1 + Real.sin α • p.2, Q.Y) ∈ Q.Sk
    · exact Or.inr ⟨⟨h6, h7⟩, h5⟩
    · exact Or.inl (Or.inr h7)
  · exact Or.inl (Or.inl ⟨h4, h6⟩)

end AndersonEdge
