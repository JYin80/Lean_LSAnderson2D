module

public import AndersonEdge.Assembly.PathRows

/-!
# Separated sites and the field at one node

Two tools for a point of `AsmPath.Ok`: a maximal separated family of sites on the torus with the
number of its members in a ball, §36.1 [inw:30.1], and the bound `|X_x| ≤ u` at all sites for the
native field at the time `i`, standardized to variance one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge.PathPoint

/-! ### Separated families -/

section Sep

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The torus distance of a site to itself is zero. -/
theorem dist_self (x : Site l) : torusDist x x = 0 := by simp [torusDist, cyclicDist]

omit [NeZero l] in
/-- The torus distance is symmetric. -/
theorem dist_symm (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

end Sep

/-! ### The field at the time `i` -/

/-- Two-sided tail of a standard Gaussian variable. -/
theorem gauss_tail {x : ℝ} (hx : 0 ≤ x) : gaussianReal 0 1 {t : ℝ | x < |t|} ≤
    ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / 2))) := by
  have hm : ∀ t, mgf id (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := fun t => by
    rw [mgf_id_gaussianReal]; simp
  have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) x hx
    (integrable_exp_mul_gaussianReal x)
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (-x) (neg_nonpos.2 hx)
    (integrable_exp_mul_gaussianReal (-x))
  rw [hm, ← Real.exp_add] at h1 h2
  rw [show -x * x + x ^ 2 / 2 = -(x ^ 2 / 2) by ring] at h1
  rw [show - -x * -x + (-x) ^ 2 / 2 = -(x ^ 2 / 2) by ring] at h2
  have hsub : {t : ℝ | x < |t|} ⊆ {t : ℝ | x ≤ id t} ∪ {t : ℝ | id t ≤ -x} := fun t ht => by
    rcases lt_abs.1 (show x < |t| from ht) with h | h
    · exact Or.inl h.le
    · exact Or.inr (by change t ≤ -x; linarith)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (by linarith)))

/-- The bound `|X_x| ≤ x₀` at one site under the standard Gaussian law. -/
theorem std_tail {ι : Type*} [Fintype ι] (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    stdGauss ι {X | x < |X i|} ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / 2))) := by
  have h1 : MeasurePreserving (fun X : ι → ℝ => X i) (stdGauss ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have h2 : MeasurableSet {t : ℝ | x < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have h3 := h1.measure_preimage h2.nullMeasurableSet
  exact h3.le.trans (gauss_tail hx)

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native potential at a node is a function of the past. -/
theorem nativeX_meas (g : GridNodes n) (γ : ℝ) {n₀ k : ℕ} (hk : n₀ ≤ k) (x : Site l) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => nativeX g γ n₀ k ω x := by
  have key : ∀ m ≤ k, Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs =>
      gridX g γ m ω x := by
    intro m hm
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hj : (j : ℕ) < m
    · simp only [hj, ite_true]
      refine Measurable.const_mul ?_ _
      have h1 : Measurable[MeasurableSpace.comap (fun ω : GridSpace (Site l) n Ωs => ω.2.1 j)
          inferInstance] fun ω : GridSpace (Site l) n Ωs => ω.2.1 j x :=
        (measurable_pi_apply x).comp (comap_measurable _)
      refine h1.mono ?_ le_rfl
      unfold gridPast
      exact le_sup_of_le_right (le_iSup₂_of_le j (by omega) le_rfl)
    · simp only [hj, ite_false]; exact measurable_const
  unfold nativeX
  exact (key k le_rfl).sub (key n₀ hk)

end AndersonEdge.PathPoint
