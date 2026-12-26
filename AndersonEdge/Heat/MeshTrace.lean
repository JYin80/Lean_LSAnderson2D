module

public import AndersonEdge.Heat.MeshLimit
public import AndersonEdge.Heat.Trace

/-!
# The limit of the heat trace at a fixed scaled side

The passage from tests of compact support to the heat trace by the uniformly negligible tails, end
of §9.1 [ss:density:1].
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open MeasureTheory

/-- The heat trace is within `ε` of the mean of the test `e^{-tv} χ_S(v)` of compact support if its
part outside `[-S, S]` is at most `ε`, where `χ_S` is the continuous cutoff equal to one on
`[-S, S]` and to zero outside `[-S - 1, S + 1]`, §9.1 [ss:density:1]. -/
private theorem meshTrace_cut (X : Space) {h t S ε : ℝ} (hh : 0 < h)
    (htail : edgeTotal X 1 h
      ({v | S ≤ |v|}.indicator fun v => ENNReal.ofReal (Real.exp (-(t * v)))) ≤ ENNReal.ofReal ε) :
    (edgeTotal X 1 h fun v =>
        ENNReal.ofReal (Real.exp (-(t * v)) * max 0 (min 1 (S + 1 - |v|)))) ≤
      heatTrace X 1 h t ∧
    heatTrace X 1 h t ≤ (edgeTotal X 1 h fun v =>
        ENNReal.ofReal (Real.exp (-(t * v)) * max 0 (min 1 (S + 1 - |v|)))) + ENNReal.ofReal ε := by
  obtain ⟨μ, h1, -, -⟩ := edgeTotal_measure X (Or.inl rfl) hh
  have hf : Measurable fun v : ℝ =>
      ENNReal.ofReal (Real.exp (-(t * v)) * max 0 (min 1 (S + 1 - |v|))) :=
    (by fun_prop : Continuous fun v : ℝ =>
      Real.exp (-(t * v)) * max 0 (min 1 (S + 1 - |v|))).measurable.ennreal_ofReal
  have hg : Measurable fun v : ℝ => ENNReal.ofReal (Real.exp (-(t * v))) := by fun_prop
  have hm : MeasurableSet {v : ℝ | S ≤ |v|} := measurableSet_le measurable_const (by fun_prop)
  rw [h1 _ (hg.indicator hm)] at htail
  rw [heatTrace, h1 _ hg, h1 _ hf]
  refine ⟨lintegral_mono fun v => ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (Real.exp_pos _).le (max_le zero_le_one (min_le_left _ _))), ?_⟩
  refine le_trans ?_ (add_le_add_right htail _)
  rw [← lintegral_add_left hf]
  refine lintegral_mono fun v => ?_
  by_cases hv : S ≤ |v|
  · rw [Set.indicator_of_mem (show v ∈ {v : ℝ | S ≤ |v|} from hv)]
    exact le_add_self
  · have h2 : max 0 (min 1 (S + 1 - |v|)) = 1 := by
      rw [min_eq_left (by linarith [not_le.1 hv]), max_eq_right zero_le_one]
    simp only [h2, mul_one]
    exact le_self_add

/-- If the means of all tests of compact support converge along a family of spaces and meshes, and
the tails of the heat traces are uniformly negligible, then the heat traces converge,
§9.1 [ss:density:1]. -/
theorem heatTrace_of_tests {ι : Type*} {F : Filter ι} {X : ι → Space} {h : ι → ℝ} {t : ℝ}
    (hh : ∀ᶠ i in F, 0 < h i)
    (hcut : ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, 0 < S ∧ ∀ᶠ i in F, edgeTotal (X i) 1 (h i)
      ({v | S ≤ |v|}.indicator fun v => ENNReal.ofReal (Real.exp (-(t * v)))) ≤ ENNReal.ofReal ε)
    (htest : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → (∀ v, 0 ≤ f v) → ∃ z : ℝ≥0,
      Tendsto (fun i => edgeTotal (X i) 1 (h i) fun v => ENNReal.ofReal (f v)) F
        (𝓝 (z : ℝ≥0∞))) :
    ∃ z : ℝ≥0, Tendsto (fun i => heatTrace (X i) 1 (h i) t) F (𝓝 (z : ℝ≥0∞)) := by
  rcases F.eq_or_neBot with rfl | hF
  · exact ⟨0, tendsto_bot⟩
  set Z := fun i => heatTrace (X i) 1 (h i) t
  have key : ∀ ε : ℝ, 0 < ε → ∃ z : ℝ≥0,
      limsup Z F ≤ z + ENNReal.ofReal ε ∧ (z : ℝ≥0∞) ≤ liminf Z F := fun ε hε => by
    obtain ⟨S, -, htail⟩ := hcut ε hε
    have hsupp : HasCompactSupport fun v : ℝ =>
        Real.exp (-(t * v)) * max 0 (min 1 (S + 1 - |v|)) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -(S + 1)) (b := S + 1)) fun v hv => ?_
      have h1 : S + 1 ≤ |v| := le_of_not_gt fun h1 => hv ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
    obtain ⟨z, hz⟩ := htest (fun v => Real.exp (-(t * v)) * max 0 (min 1 (S + 1 - |v|)))
      (by fun_prop) hsupp fun v => mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
    have hev := (hh.and htail).mono fun i hi => meshTrace_cut (X i) hi.1 hi.2
    refine ⟨z, ?_, ?_⟩
    · rw [← (hz.add_const (ENNReal.ofReal ε)).limsup_eq]
      exact limsup_le_limsup (hev.mono fun _ h => h.2)
    · rw [← hz.liminf_eq]
      exact liminf_le_liminf (hev.mono fun _ h => h.1)
  have hfin : limsup Z F ≠ ∞ := by
    obtain ⟨z, h1, -⟩ := key 1 one_pos
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) h1
  have hle : limsup Z F ≤ liminf Z F := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨z, h1, h2⟩ := key ε (by exact_mod_cast hε)
    rw [ENNReal.ofReal_coe_nnreal] at h1
    exact h1.trans (add_le_add_left h2 _)
  refine ⟨(limsup Z F).toNNReal, ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  exact tendsto_of_le_liminf_of_limsup_le hle le_rfl

/-- On tori whose scaled side tends to a fixed sufficiently large `R` the heat traces have a limit
as `h ↓ 0`, §9.1 [ss:density:1]. -/
theorem heatTrace_limit_side : ∃ t₀ R₀ : ℝ, 0 < t₀ ∧ 2 ≤ R₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
    ∀ R : ℝ, R₀ ≤ R → ∃ z : ℝ≥0,
      Tendsto (fun h : ℝ => heatTrace (edgeTorus R h) 1 h t) (𝓝[>] 0) (𝓝 (z : ℝ≥0∞)) := by
  obtain ⟨t₀, r₀, ht₀, h⟩ := heatTrace_bounds
  refine ⟨t₀, max 2 r₀, ht₀, le_max_left _ _, fun t ht htt R hR => ?_⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  refine heatTrace_of_tests (F := 𝓝[>] (0 : ℝ)) (X := edgeTorus R) (h := fun h => h)
    self_mem_nhdsWithin (fun ε hε => ?_) fun f hf hs h0 => edgeTotal_limit hR2 hf hs h0
  obtain ⟨S, hS, hcut⟩ := (h t ht htt).2 ε hε
  refine ⟨S, hS, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (one_pos (α := ℝ))] with x hx
  refine hcut 1 x _ (Or.inl rfl) hx.1 hx.2 ?_
  have h1 := (edgeTorus_mesh hR2 hx.1 le_rfl hx.2).1.1
  simp only [edgeTorus, Space.SideGE]
  rw [div_le_iff₀ hx.1]
  exact ((le_max_right _ _).trans hR).trans h1.le

end AndersonEdge
