module

public import Anderson2D.Return.CommonJumpCut
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real

/-!
# Rank of the common jump on a cell

The cell metric `V_i = ∑_t R_t⁻¹Z_tR_t⁻¹` over the incident copies, the trace bound and the rank
bound (15.2) of the remainder, and the Borel measurability of the cutoff in the displacement.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.CommonJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The continuous functions `t ↦ t max(0, min(1, 1 - n(|t| - δ)))` converge at every point to
the signed cutoff `t 1_{[-δ,δ]}(t)`. -/
private theorem rank_tendsto_ramp (δ t : ℝ) :
    Filter.Tendsto (fun n : ℕ => t * max 0 (min 1 (1 - n * (|t| - δ)))) Filter.atTop
      (nhds (if |t| ≤ δ then t else 0)) := by
  by_cases h : |t| ≤ δ
  · rw [ite_eq_left h]
    refine tendsto_const_nhds.congr fun n => ?_
    have h1 : (1 : ℝ) ≤ 1 - n * (|t| - δ) := by
      have : (n : ℝ) * (|t| - δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 h)
      linarith
    rw [min_eq_left h1, max_eq_right zero_le_one, mul_one]
  · rw [ite_eq_right h]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (|t| - δ))
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hpos : 0 < |t| - δ := sub_pos.2 (not_le.1 h)
    have h1 : 1 ≤ (n : ℝ) * (|t| - δ) := by
      rw [div_le_iff₀ hpos] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hpos.le)
    rw [max_eq_left (min_le_of_right_le (by linarith)), mul_zero]

/-- The signed cutoff is a pointwise limit of polynomials on the whole line. -/
private theorem rank_exists_polynomial (δ : ℝ) :
    ∃ p : ℕ → Polynomial ℝ, ∀ t : ℝ,
      Filter.Tendsto (fun n => (p n).eval t) Filter.atTop
        (nhds (if |t| ≤ δ then t else 0)) := by
  have hf : ∀ n : ℕ, Continuous fun t : ℝ => t * max 0 (min 1 (1 - n * (|t| - δ))) := by
    intro n; fun_prop
  have h : ∀ n : ℕ, ∃ p : Polynomial ℝ, ∀ t ∈ Set.Icc (-(n : ℝ)) n,
      |p.eval t - t * max 0 (min 1 (1 - n * (|t| - δ)))| < 1 / (n + 1) := fun n =>
    exists_polynomial_near_of_continuousOn _ _ _ (hf n).continuousOn _ (by positivity)
  choose p hp using h
  refine ⟨p, fun t => ?_⟩
  have h0 : Filter.Tendsto
      (fun n : ℕ => (p n).eval t - t * max 0 (min 1 (1 - n * (|t| - δ))))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := exists_nat_ge |t|
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have : |t| ≤ n := hN.trans (by exact_mod_cast hn)
    exact (hp n t (abs_le.1 this)).le
  simpa using h0.add (rank_tendsto_ramp δ t)

/-- The entries of a function of a real symmetric matrix in an eigenbasis. -/
private theorem rank_cfc_apply {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (h : ℝ → ℝ) (x z : ι) :
    cfc h S x z = ∑ k, (hS.eigenvectorUnitary : Matrix ι ι ℝ) x k * h (hS.eigenvalues k) *
      (hS.eigenvectorUnitary : Matrix ι ι ℝ) z k := by
  rw [hS.cfc_eq h, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, star_apply, star_trivial]
  rfl

/-- Proposition 9 [co:jump]: the decomposition is a Borel function of the displacement. -/
theorem measurable_phi (V : Matrix ι ι ℝ) (δ : ℝ) :
    Measurable (phi V δ) ∧ Measurable (rest V δ) := by
  have hA : (cfc Real.sqrt V).IsHermitian := cfc_predicate Real.sqrt V
  have hS : ∀ g : ι → ℝ, (scaled V g).IsHermitian := by
    intro g
    have := isHermitian_mul_mul_conjTranspose (cfc Real.sqrt V) (isHermitian_diagonal g)
    rwa [hA.eq] at this
  obtain ⟨p, hp⟩ := rank_exists_polynomial δ
  have hcont : ∀ n, Continuous fun g : ι → ℝ => Polynomial.aeval (scaled V g) (p n) := by
    intro n
    refine (Polynomial.continuous_aeval (p n)).comp ?_
    unfold scaled
    exact (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul
      continuous_const
  have hlim : ∀ (g : ι → ℝ) (x z : ι),
      Filter.Tendsto (fun n => Polynomial.aeval (scaled V g) (p n) x z) Filter.atTop
        (nhds (phi V δ g x z)) := by
    intro g x z
    have he : ∀ n, Polynomial.aeval (scaled V g) (p n) x z =
        ∑ k, ((hS g).eigenvectorUnitary : Matrix ι ι ℝ) x k *
          (p n).eval ((hS g).eigenvalues k) *
          ((hS g).eigenvectorUnitary : Matrix ι ι ℝ) z k := by
      intro n
      rw [← cfc_polynomial (p n) (scaled V g) (hS g).isSelfAdjoint, rank_cfc_apply (hS g)]
    simp only [he]
    rw [phi, cutoff, rank_cfc_apply (hS g)]
    exact tendsto_finsetSum _ fun k _ => ((hp _).const_mul _).mul_const _
  have hphi : ∀ x z, Measurable fun g => phi V δ g x z := fun x z =>
    measurable_of_tendsto_metrizable (fun n => ((hcont n).matrix_elem x z).measurable)
      (tendsto_pi_nhds.2 fun g => hlim g x z)
  refine ⟨Measurable.of_eval_matrix _ hphi, Measurable.of_eval_matrix _ fun x z => ?_⟩
  simp only [rest, install, Matrix.sub_apply, Matrix.mul_apply]
  refine Measurable.sub ?_ (Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun l _ => (hphi l k).const_mul _).mul_const _)
  by_cases h : x = z
  · subst h
    simp only [diagonal_apply_eq]
    exact measurable_pi_apply x
  · simp only [diagonal_apply_ne _ h]
    exact measurable_const

/-- The cell metric `V_i = Σ_t R_{i,t}^{-1} Z_{i,t} R_{i,t}^{-1}` of §15.1 over the incident
copies `t`, with `R_{i,t} = diag(r_t)`. -/
def cellMetric {τ : Type*} [Fintype τ] (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  of fun x z => ∑ t, Z t x z / (r t x * r t z)

omit [DecidableEq ι] in
/-- The trace bound of (15.2) [co:rank] on one copy: the Hilbert–Schmidt norm squared of
`diag(√|g|) diag(r)⁻¹ Z diag(r)⁻¹ diag(√|g|)` is at most `C β⁻¹ Σ_x g_x²`. -/
private theorem rank_copy_le {Z : Matrix ι ι ℝ} {r : ι → ℝ} {β C : ℝ} (hβ : 0 < β)
    (hr : ∀ x, 0 < r x) (hZ : Z.IsSymm) (hZd : ∀ x, (Z * Z) x x ≤ C * r x ^ 4 / β)
    (g : ι → ℝ) :
    ∑ x, ∑ z, (Z x z / (r x * r z)) ^ 2 * |g x| * |g z| ≤ C * (β⁻¹ * ∑ x, g x ^ 2) := by
  set a : ι → ℝ := fun x => |g x| / r x ^ 2 with ha
  have hsymm : ∀ x z, Z z x = Z x z := fun x z => hZ.apply x z
  have h1 : ∑ x, ∑ z, (Z x z / (r x * r z)) ^ 2 * |g x| * |g z| =
      ∑ x, ∑ z, Z x z ^ 2 * (a x * a z) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    have := (hr x).ne'
    have := (hr z).ne'
    simp only [ha]
    field_simp
  have h2 : ∑ x, ∑ z, Z x z ^ 2 * (a x * a z) ≤ ∑ x, a x ^ 2 * (Z * Z) x x := by
    have h3 : ∑ x, ∑ z, Z x z ^ 2 * a z ^ 2 = ∑ x, ∑ z, Z x z ^ 2 * a x ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [hsymm]
    have h4 : ∑ x, a x ^ 2 * (Z * Z) x x = ∑ x, ∑ z, Z x z ^ 2 * a x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [hsymm]; ring
    calc ∑ x, ∑ z, Z x z ^ 2 * (a x * a z)
        ≤ ∑ x, ∑ z, (Z x z ^ 2 * a x ^ 2 + Z x z ^ 2 * a z ^ 2) / 2 := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
          nlinarith [mul_nonneg (sq_nonneg (Z x z)) (sq_nonneg (a x - a z))]
      _ = ∑ x, a x ^ 2 * (Z * Z) x x := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib]
          rw [h3, h4]
          ring
  rw [h1]
  refine h2.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (hZd x) (sq_nonneg _)).trans_eq ?_
  have := (hr x).ne'
  have := hβ.ne'
  simp only [ha]
  rw [div_pow, sq_abs]
  field_simp

/-- Proof of (15.2) [co:rank], the trace bound: if `(Z_t²)_xx ≤ C R_{t,x}⁴/β`
(that is `≲ K c_x` by (15.7) [co:diag]) on each of `m` copies, then
`Σ_{x,z} (V_i)_xz² |g_x| |g_z| ≤ m² C β⁻¹ Σ_x g_x²`. -/
theorem trace_le {τ : Type*} [Fintype τ] (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ) {β C : ℝ}
    (hβ : 0 < β) (hr : ∀ t x, 0 < r t x) (hZ : ∀ t, (Z t).IsSymm)
    (hZd : ∀ t x, (Z t * Z t) x x ≤ C * r t x ^ 4 / β) (g : ι → ℝ) :
    ∑ x, ∑ z, cellMetric r Z x z ^ 2 * |g x| * |g z| ≤
      (Fintype.card τ : ℝ) ^ 2 * C * (β⁻¹ * ∑ x, g x ^ 2) := by
  have hpt : ∀ x z, cellMetric r Z x z ^ 2 * |g x| * |g z| ≤
      (Fintype.card τ : ℝ) * ∑ t, (Z t x z / (r t x * r t z)) ^ 2 * |g x| * |g z| := by
    intro x z
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (abs_nonneg _)
    exact sq_sum_le_card_mul_sum_sq
  calc ∑ x, ∑ z, cellMetric r Z x z ^ 2 * |g x| * |g z|
      ≤ ∑ x, ∑ z, (Fintype.card τ : ℝ) *
          ∑ t, (Z t x z / (r t x * r t z)) ^ 2 * |g x| * |g z| :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hpt x z
    _ = (Fintype.card τ : ℝ) *
          ∑ t, ∑ x, ∑ z, (Z t x z / (r t x * r t z)) ^ 2 * |g x| * |g z| := by
        simp only [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ (Fintype.card τ : ℝ) * ∑ _t : τ, C * (β⁻¹ * ∑ x, g x ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ => rank_copy_le hβ (hr t) (hZ t) (hZd t) g)
          (Nat.cast_nonneg _)
    _ = (Fintype.card τ : ℝ) ^ 2 * C * (β⁻¹ * ∑ x, g x ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- (15.2) [co:rank]: `rank T_i ≤ m² C δ⁻² 𝒜_i` with `𝒜_i = β⁻¹ Σ_x g_x²`, `g = YΔ_i`. -/
theorem rank_le {τ : Type*} [Fintype τ] (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ) {β C δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hr : ∀ t x, 0 < r t x) (hZ : ∀ t, (Z t).IsSymm)
    (hZd : ∀ t x, (Z t * Z t) x x ≤ C * r t x ^ 4 / β) (hV : (cellMetric r Z).PosDef)
    (g : ι → ℝ) :
    δ ^ 2 * ((rest (cellMetric r Z) δ g).rank : ℝ) ≤
      (Fintype.card τ : ℝ) ^ 2 * C * (β⁻¹ * ∑ x, g x ^ 2) :=
  (split hV hδ g).2.2.2.2.trans (trace_le r Z hβ hr hZ hZd g)

end Anderson2D.CommonJump
