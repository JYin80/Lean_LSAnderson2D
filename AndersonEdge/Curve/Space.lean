module

public import AndersonEdge.MainDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The space of concentration curves

The space `𝒞` of §69.3 [ss:limit:3]: the continuous nondecreasing functions on `[0, ∞]` with end
values `0` and `1`, with the sup metric, and the first level `q(F) = inf {t : F(t) ≥ 1/2}`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The space `𝒞` of §69.3 [ss:limit:3] with the sup metric. -/
abbrev Curve := {F : C(ℝ≥0∞, ℝ) // Monotone F ∧ F 0 = 0 ∧ F ⊤ = 1}

/-- The value of a curve at a finite radius. -/
def Curve.fn (F : Curve) (t : ℝ) : ℝ := F.val (ENNReal.ofReal t)

/-- The first level `q(F) = inf {t : F(t) ≥ 1/2}`, §69.3 [ss:limit:3]. -/
def Curve.hit (F : Curve) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ 1 / 2 ≤ F.fn t}

/-- The curve `t / (1 + t)`; `𝒞` is not empty. -/
instance curve_nonempty : Nonempty Curve := by
  let g : ℝ≥0∞ → ℝ := fun t => 1 - (1 + t)⁻¹.toReal
  have hne : ∀ t : ℝ≥0∞, (1 + t)⁻¹ ≠ ⊤ := fun t => by simp
  have hc : Continuous g := by
    refine continuous_const.sub ?_
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h2 : Continuous fun t : ℝ≥0∞ => (1 + t)⁻¹ :=
      continuous_inv.comp (by fun_prop : Continuous fun t : ℝ≥0∞ => 1 + t)
    exact (ENNReal.tendsto_toReal (hne t)).comp h2.continuousAt
  refine ⟨⟨⟨g, hc⟩, fun a b hab => ?_, by simp [g], by simp [g]⟩⟩
  refine sub_le_sub_left (ENNReal.toReal_mono (hne a) (ENNReal.inv_le_inv.2 ?_)) 1
  gcongr

/-- The defining conditions of `𝒞` are closed in the sup metric, §69.3 [ss:limit:3]. -/
private theorem curve_isClosed :
    IsClosed {F : C(ℝ≥0∞, ℝ) | Monotone F ∧ F 0 = 0 ∧ F ⊤ = 1} := by
  have e : ∀ a : ℝ≥0∞, Continuous fun F : C(ℝ≥0∞, ℝ) => F a := fun a =>
    continuous_eval_const a
  have h1 : IsClosed {F : C(ℝ≥0∞, ℝ) | Monotone F} := by
    have : {F : C(ℝ≥0∞, ℝ) | Monotone F} =
        ⋂ (a : ℝ≥0∞) (b : ℝ≥0∞) (_ : a ≤ b), {F | F a ≤ F b} := by
      ext F; simp [Monotone]
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (e a) (e b)
  exact h1.inter ((isClosed_eq (e 0) continuous_const).inter (isClosed_eq (e ⊤) continuous_const))

/-- `𝒞` is Polish, §69.3 [ss:limit:3]. -/
theorem curve_polish : PolishSpace Curve := by
  exact curve_isClosed.polishSpace

/-- A curve is continuous in the finite radius. -/
private theorem curve_fn_continuous (F : Curve) : Continuous F.fn :=
  F.val.continuous.comp ENNReal.continuous_ofReal

/-- A curve is nondecreasing in the finite radius. -/
private theorem curve_fn_monotone (F : Curve) : Monotone F.fn :=
  fun _ _ h => F.property.1 (ENNReal.ofReal_le_ofReal h)

/-- `F(0) = 0`. -/
private theorem curve_fn_zero (F : Curve) : F.fn 0 = 0 := by
  unfold Curve.fn
  rw [ENNReal.ofReal_zero]
  exact F.property.2.1

/-- The level `1/2` is reached at a finite radius, since `F(t) → 1`. -/
private theorem curve_level_nonempty (F : Curve) :
    {t : ℝ | 0 ≤ t ∧ 1 / 2 ≤ F.fn t}.Nonempty := by
  have h := (F.val.continuous.tendsto ⊤).comp ENNReal.tendsto_ofReal_atTop
  rw [F.property.2.2] at h
  obtain ⟨t, h1, h2⟩ := ((h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (Filter.eventually_ge_atTop 0)).exists
  exact ⟨t, h2, le_of_lt h1⟩

/-- The set of radii at level at least `1/2` is closed. -/
private theorem curve_level_isClosed (F : Curve) :
    IsClosed {t : ℝ | 0 ≤ t ∧ 1 / 2 ≤ F.fn t} :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const (curve_fn_continuous F))

/-- The set of radii at level at least `1/2` is bounded below. -/
private theorem curve_level_bddBelow (F : Curve) :
    BddBelow {t : ℝ | 0 ≤ t ∧ 1 / 2 ≤ F.fn t} :=
  ⟨0, fun _ h => h.1⟩

/-- The infimum `q(F)` is attained. -/
private theorem curve_hit_mem (F : Curve) : 0 ≤ F.hit ∧ 1 / 2 ≤ F.fn F.hit :=
  (curve_level_isClosed F).csInf_mem (curve_level_nonempty F) (curve_level_bddBelow F)

/-- `q(F) ≤ a` exactly when `F(a) ≥ 1/2`, for `a ≥ 0`: the infimum is attained. -/
theorem curve_hit_le_iff (F : Curve) {a : ℝ} (ha : 0 ≤ a) : F.hit ≤ a ↔ 1 / 2 ≤ F.fn a := by
  exact ⟨fun h => (curve_hit_mem F).2.trans (curve_fn_monotone F h),
    fun h => csInf_le (curve_level_bddBelow F) ⟨ha, h⟩⟩

/-- `q` is positive and finite on all of `𝒞`, and `F(q(F)) = 1/2`. -/
theorem curve_hit_spec (F : Curve) : 0 < F.hit ∧ F.fn F.hit = 1 / 2 := by
  obtain ⟨h0, h1⟩ := curve_hit_mem F
  have hpos : 0 < F.hit := h0.lt_of_ne fun h => by
    rw [← h, curve_fn_zero] at h1
    norm_num at h1
  refine ⟨hpos, le_antisymm ?_ h1⟩
  have hlt : ∀ t ∈ Set.Ico 0 F.hit, F.fn t ≤ 1 / 2 := fun t ht => by
    by_contra h
    exact absurd ((curve_hit_le_iff F ht.1).2 (not_le.1 h).le) (not_le.2 ht.2)
  have hcl : F.hit ∈ closure (Set.Ico 0 F.hit) := by
    rw [closure_Ico hpos.ne]
    exact ⟨h0, le_rfl⟩
  exact closure_minimal (s := Set.Ico 0 F.hit) (t := {t | F.fn t ≤ 1 / 2}) hlt
    (isClosed_le (curve_fn_continuous F) continuous_const) hcl

/-- `q` is a Borel function on `𝒞`, although it is not continuous. -/
theorem measurable_curve_hit : Measurable Curve.hit := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : 0 ≤ a
  · have : Curve.hit ⁻¹' Set.Iic a = {F : Curve | 1 / 2 ≤ F.val (ENNReal.ofReal a)} := by
      ext F
      exact curve_hit_le_iff F ha
    rw [this]
    exact (isClosed_le continuous_const
      ((continuous_eval_const (ENNReal.ofReal a)).comp
        continuous_subtypeVal)).measurableSet
  · have : Curve.hit ⁻¹' Set.Iic a = ∅ := by
      ext F
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact (not_le.1 ha).trans_le (curve_hit_mem F).1
    rw [this]
    exact MeasurableSet.empty

/-- The distance of two curves is the supremum over the finite radii. -/
theorem curve_dist_le_iff (F G : Curve) {ε : ℝ} (hε : 0 ≤ ε) :
    dist F G ≤ ε ↔ ∀ t : ℝ, 0 ≤ t → |F.fn t - G.fn t| ≤ ε := by
  rw [Subtype.dist_eq, ContinuousMap.dist_le hε]
  constructor
  · intro h t _
    exact h (ENNReal.ofReal t)
  · intro h x
    by_cases hx : x = ⊤
    · rw [hx, F.property.2.2, G.property.2.2, dist_self]
      exact hε
    · have := h x.toReal ENNReal.toReal_nonneg
      unfold Curve.fn at this
      rwa [ENNReal.ofReal_toReal hx] at this

/-- A map into `𝒞` is Borel when its values at every finite radius are. -/
theorem measurable_toCurve {α : Type*} [MeasurableSpace α] {Φ : α → Curve}
    (h : ∀ t : ℝ, 0 ≤ t → Measurable fun a => (Φ a).fn t) : Measurable Φ := by
  refine Measurable.subtype_mk (f := fun a => (Φ a).val) ?_
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  by_cases hx : x = ⊤
  · have : (fun a => (Φ a).val x) = fun _ => 1 := by
      funext a
      rw [hx]
      exact (Φ a).property.2.2
    rw [this]
    exact measurable_const
  · have := h x.toReal ENNReal.toReal_nonneg
    unfold Curve.fn at this
    simpa only [ENNReal.ofReal_toReal hx] using this

end AndersonEdge
