module

public import Anderson2D.Stage.RestartStep

/-!
# The tests of the joins

The two tests of one stage under which the hypotheses of Proposition 9 [co:jump] are read at the
join that ends it (§14.9 of Proposition 8 [wa:prop]): the native diagonal moves over the stage by
at most `𝔪^{−0.4}` at every site, and the draw of the last grid step is at most `v^{−1/12}`.  The
tests read no correction, are measurable for the past at the end of the stage, and fail given the
past at the stage start with probability at most `𝔪^{−D_*}/64`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The tests of stage `j`: the increment of the native diagonal over the stage is at most `a`, and
the draw of its last step `i = k_{j+1} − 1` is at most `v_i^{−1/12}`. -/
def BorelJoinTests_set (g : GridNodes n) (γ a : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | (∀ x, |gridX g γ (k (j + 1)) ω x - gridX g γ (k j) ω x| ≤ a) ∧
    ∀ y, |drawAt ω (k (j + 1) - 1) y| ≤ g.stepVarN γ (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))}

/-! ### Gaussian tails -/

private theorem bjt_tail (v : NNReal) {a V : ℝ} (ha : 0 ≤ a) (hV : 0 < V) (hv : (v : ℝ) ≤ V) :
    gaussianReal 0 v {x | a < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2) / (2 * V))) := by
  set t : ℝ := a / V with ht
  have ht0 : 0 ≤ t := div_nonneg ha hV.le
  have hint : ∀ s : ℝ, Integrable (fun x : ℝ => Real.exp (s * x)) (gaussianReal 0 v) :=
    fun s => integrable_exp_mul_gaussianReal s
  have hexp : Real.exp (-t * a) * Real.exp ((v : ℝ) * t ^ 2 / 2) ≤
      Real.exp (-(a ^ 2) / (2 * V)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : (v : ℝ) * t ^ 2 / 2 ≤ V * t ^ 2 / 2 := by gcongr
    have h2 : -t * a + V * t ^ 2 / 2 = -(a ^ 2) / (2 * V) := by
      rw [ht]
      field_simp
      ring
    linarith
  have h1 : (gaussianReal 0 v).real {x | a ≤ x} ≤ Real.exp (-(a ^ 2) / (2 * V)) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := t) a ht0 (hint t)
    rw [mgf_id_gaussianReal] at h
    simp only [id_eq, zero_mul, zero_add] at h
    exact h.trans hexp
  have h2 : (gaussianReal 0 v).real {x | a ≤ -x} ≤ Real.exp (-(a ^ 2) / (2 * V)) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x => -x) (t := t) a ht0
      (by simpa [mul_neg, ← neg_mul] using hint (-t))
    rw [show (fun x : ℝ => -x) = -id from rfl, mgf_neg, mgf_id_gaussianReal] at h
    simp only [zero_mul, zero_add, neg_sq] at h
    exact h.trans hexp
  have hsub : {x : ℝ | a < |x|} ⊆ {x | a ≤ x} ∪ {x | a ≤ -x} := by
    intro x hx
    rcases lt_abs.1 (show a < |x| from hx) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hreal : (gaussianReal 0 v).real {x | a < |x|} ≤ 2 * Real.exp (-(a ^ 2) / (2 * V)) := by
    calc (gaussianReal 0 v).real {x | a < |x|}
        ≤ (gaussianReal 0 v).real ({x | a ≤ x} ∪ {x | a ≤ -x}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (gaussianReal 0 v).real {x | a ≤ x} + (gaussianReal 0 v).real {x | a ≤ -x} :=
          measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(a ^ 2) / (2 * V)) := by linarith
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem bjt_pi_tail {ι : Type*} [Fintype ι] (v : NNReal) {a V : ℝ} (ha : 0 ≤ a)
    (hV : 0 < V) (hv : (v : ℝ) ≤ V) :
    (Measure.pi fun _ : ι => gaussianReal 0 v) {w | ∃ x, a < |w x|} ≤
      ENNReal.ofReal (2 * Fintype.card ι * Real.exp (-(a ^ 2) / (2 * V))) := by
  have hm : MeasurableSet {y : ℝ | a < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have e : {w : ι → ℝ | ∃ x, a < |w x|} = ⋃ x, (fun w : ι → ℝ => w x) ⁻¹' {y | a < |y|} := by
    ext w
    simp
  rw [e]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have h1 : ∀ x : ι, (Measure.pi fun _ : ι => gaussianReal 0 v)
      ((fun w : ι → ℝ => w x) ⁻¹' {y | a < |y|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2) / (2 * V))) := by
    intro x
    have h := (measurePreserving_eval (fun _ : ι => gaussianReal 0 v) x).measure_preimage
      hm.nullMeasurableSet
    exact h.le.trans (bjt_tail v ha hV hv)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast (Fintype.card ι), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-! ### The increment of the native diagonal -/

omit [NeZero l] in
private theorem bjt_gridX_past (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) (x : Site l) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

private theorem bjt_incr (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ a : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) {ka kb : ℕ} (hab : ka ≤ kb)
    (hbn : kb ≤ n) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast ka)
      {ω | ∃ x, a < |gridX g γ kb ω x - gridX g γ ka ω x|}
      (2 * (l : ℝ) ^ 2 * Real.exp (-(a ^ 2) / (2 * γ))) := by
  intro E hE
  have h := gridX_increment (ι := Site l) P g hγ ⟨ka, by omega⟩ ⟨kb, by omega⟩
    (Fin.mk_le_mk.2 hab)
  set D : GridSpace (Site l) n Ωs → Site l → ℝ :=
    fun ω x => gridX g γ kb ω x - gridX g γ ka ω x with hD
  set S : Set (Site l → ℝ) := {w | ∃ x, a < |w x|} with hSdef
  have hS : MeasurableSet S := by
    rw [hSdef, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_pi_apply x))
  have hDm : Measurable D := by
    refine Measurable.of_eval fun x => ?_
    exact (Measurable.mono (bjt_gridX_past g γ (le_refl kb) x) (gridPast_le _) le_rfl).sub
      (Measurable.mono (bjt_gridX_past g γ (le_refl ka) x) (gridPast_le _) le_rfl)
  have hind : gridMeasure P (E ∩ D ⁻¹' S) = gridMeasure P E * gridMeasure P (D ⁻¹' S) :=
    (Indep_iff _ _ _).1 h.1 E (D ⁻¹' S) hE ⟨S, hS, rfl⟩
  have hlaw : (gridMeasure P).map D = Measure.pi fun _ : Site l => gaussianReal 0
      (remVar γ (g.time ⟨ka, by omega⟩) - remVar γ (g.time ⟨kb, by omega⟩)).toNNReal := h.2
  change gridMeasure P (E ∩ D ⁻¹' S) ≤ _
  rw [hind, ← Measure.map_apply hDm hS, hlaw, mul_comm]
  gcongr
  refine (bjt_pi_tail _ ha hγ ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · have ht : 0 ≤ g.time ⟨ka, by omega⟩ := by
      have h0 := g.strictMono.monotone (Fin.zero_le (⟨ka, by omega⟩ : Fin (n + 1)))
      rwa [g.time_zero] at h0
    have h1 : remVar γ (g.time ⟨ka, by omega⟩) ≤ γ := by
      unfold remVar
      exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))
    have h2 : 0 ≤ remVar γ (g.time ⟨kb, by omega⟩) := mul_nonneg hγ.le (Real.exp_nonneg _)
    rw [Real.coe_toNNReal']
    exact max_le (by linarith) hγ.le
  · rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring

/-! ### The tests -/

private theorem bjt_num (e : ℝ) :
    ∀ᶠ 𝔪 : ℝ in atTop, 256 * (𝔪 ^ e * Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2)) ≤ 1 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 * e) (1 / 2)
    (by norm_num)).comp (tendsto_rpow_atTop (show (0 : ℝ) < 0.2 by norm_num))).const_mul 256
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_le_nhds one_pos),
    eventually_ge_atTop (0 : ℝ)] with 𝔪 h1 h0
  refine le_of_eq_of_le ?_ h1
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul h0, show (0.2 : ℝ) * (5 * e) = e by ring,
    show -(𝔪 ^ (0.2 : ℝ)) / 2 = -(1 / 2) * 𝔪 ^ (0.2 : ℝ) by ring]

/-- The tests of the stages are tests of the step unit: for large `𝔪`, on a torus of side at most
`𝔪^{B₀+1}` and a grid with step variances at most `𝔪^{−1000}`, they read no correction, are
measurable for the past at the end of the stage and fail, given the past at the stage start, with
probability at most `𝔪^{−D_*}/64`. -/
theorem BorelJoinTests_stepTests (B₀ DS : ℝ) :
    ∃ 𝔪₁ : ℝ, 1 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k : ℕ → ℕ), StrictMono k →
      ∀ N : ℕ, k N ≤ n → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
      (∀ i < n, g.stepVarN (1 / 𝔪) i ≤ 𝔪 ^ (-(1000 : ℝ))) →
      ∀ Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop,
      StepTestsE 𝔪 DS P k N Hyp fun _ j =>
        BorelJoinTests_set g (1 / 𝔪) (𝔪 ^ (-(0.4 : ℝ))) k j := by
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (bjt_num (2 * B₀ + 2 + DS))
  refine ⟨max 𝔪₀ 1, le_max_right _ _, ?_⟩
  intro 𝔪 h𝔪 l _ n Ωs _ P _ g k hk N hkN hlB hv Hyp
  have hnum := h𝔪₀ 𝔪 ((le_max_left _ _).trans h𝔪)
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have ha : (0 : ℝ) ≤ 𝔪 ^ (-(0.4 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have hl2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2
    rwa [← Real.rpow_natCast (𝔪 ^ (B₀ + 1)) 2, ← Real.rpow_mul h𝔪0.le,
      show (B₀ + 1) * ((2 : ℕ) : ℝ) = 2 * B₀ + 2 by push_cast; ring] at h
  set q : ℝ := 2 * (l : ℝ) ^ 2 * Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqb : q ≤ 𝔪 ^ (-DS) / 128 := by
    have hDS0 : 0 < 𝔪 ^ DS := Real.rpow_pos_of_pos h𝔪0 _
    have h1 : q ≤ 2 * 𝔪 ^ (2 * B₀ + 2) * Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2) := by
      rw [hq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 zero_le_two)
        (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [Real.rpow_neg h𝔪0.le, le_div_iff₀ (by norm_num : (0 : ℝ) < 128), ← one_div,
      le_div_iff₀ hDS0]
    have e : 2 * 𝔪 ^ (2 * B₀ + 2) * Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2) * 128 * 𝔪 ^ DS =
        256 * (𝔪 ^ (2 * B₀ + 2 + DS) * Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2)) := by
      rw [Real.rpow_add h𝔪0 (2 * B₀ + 2) DS]
      ring
    rw [e]
    exact hnum
  -- the exponent of the increment test
  have hinc : Real.exp (-((𝔪 ^ (-(0.4 : ℝ))) ^ 2) / (2 * (1 / 𝔪))) =
      Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2) := by
    congr 1
    have e : (𝔪 ^ (-(0.4 : ℝ))) ^ 2 * 𝔪 = 𝔪 ^ (0.2 : ℝ) := by
      rw [← Real.rpow_natCast (𝔪 ^ (-(0.4 : ℝ))) 2, ← Real.rpow_mul h𝔪0.le]
      conv_lhs => arg 2; rw [← Real.rpow_one 𝔪]
      rw [← Real.rpow_add h𝔪0]
      norm_num
    rw [← e]
    field_simp
  have hidx : ∀ j < N, k j ≤ k (j + 1) - 1 ∧ k (j + 1) - 1 < k (j + 1) ∧
      k (j + 1) - 1 + 1 = k (j + 1) ∧ k (j + 1) - 1 < n ∧ k j ≤ k (j + 1) ∧ k (j + 1) ≤ n := by
    intro j hj
    have h1 : k j < k (j + 1) := hk (Nat.lt_succ_self j)
    have h2 : k (j + 1) ≤ k N := hk.monotone (Nat.succ_le_of_lt hj)
    omega
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨-, h2, -, h4, h5, -⟩ := hidx j hj
    refine MeasurableSet.inter (s₁ := {ω : GridSpace (Site l) n Ωs | ∀ x,
        |gridX g (1 / 𝔪) (k (j + 1)) ω x - gridX g (1 / 𝔪) (k j) ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))})
      (s₂ := {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (k (j + 1) - 1) y| ≤
        g.stepVarN (1 / 𝔪) (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))}) ?_ ?_
    · rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun x => ?_
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
      exact measurableSet_le (continuous_abs.measurable.comp
        ((bjt_gridX_past g (1 / 𝔪) le_rfl x).sub (bjt_gridX_past g (1 / 𝔪) h5 x)))
        measurable_const
    · have hle : MeasurableSpace.comap
          (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k (j + 1) - 1, h4⟩) inferInstance ≤
          gridPast (k (j + 1)) :=
        le_sup_of_le_right (le_iSup₂_of_le (⟨k (j + 1) - 1, h4⟩ : Fin n) h2 le_rfl)
      refine hle _ ⟨{w : Site l → ℝ | ∀ y, |w y| ≤
        g.stepVarN (1 / 𝔪) (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))}, ?_, ?_⟩
      · rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y => measurableSet_le
          (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
      · ext ω
        simp [drawAt, h4]
  · obtain ⟨h1, -, h3, h4, h5, h6⟩ := hidx j hj
    intro E hE
    set i := k (j + 1) - 1 with hi
    -- the draw of the last step
    have hb := condDraw_test (l := l) P g hγ i (i + 1) E (gridPast_mono h1 _ hE)
    have hsum : ∑ m ∈ Finset.Ico i (min (i + 1) n),
        Real.exp (-(g.stepVarN (1 / 𝔪) m ^ (-(1 / 6 : ℝ))) / 2) =
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) := by
      rw [min_eq_left (Nat.succ_le_of_lt h4), Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [hsum, hcard] at hb
    have hdraw : 2 * (l : ℝ) ^ 2 *
        Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ q := by
      have hv0 : 0 < g.stepVarN (1 / 𝔪) i := stb_stepVar_pos g hγ h4
      have hv6 : 𝔪 ^ (0.2 : ℝ) ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos hv0 (hv i h4)
          (show -(1 / 6 : ℝ) ≤ 0 by norm_num)
        rw [← Real.rpow_mul h𝔪0.le] at h
        refine le_trans ?_ h
        exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      rw [hq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    -- the increment over the stage
    have hc := bjt_incr (l := l) P g hγ ha h5 h6 E hE
    rw [hinc, ← hq] at hc
    have hsub : E ∩ (BorelJoinTests_set g (1 / 𝔪) (𝔪 ^ (-(0.4 : ℝ))) k j :
        Set (GridSpace (Site l) n Ωs))ᶜ ⊆
        (E ∩ {ω | ∃ x, 𝔪 ^ (-(0.4 : ℝ)) <
          |gridX g (1 / 𝔪) (k (j + 1)) ω x - gridX g (1 / 𝔪) (k j) ω x|}) ∪
        (E ∩ {ω | ∃ m, i ≤ m ∧ m < i + 1 ∧ m < n ∧ ∃ y,
          g.stepVarN (1 / 𝔪) m ^ (-(1 / 12 : ℝ)) < |drawAt ω m y|}) := by
      rintro ω ⟨hωE, hω⟩
      by_cases hA : ∀ x, |gridX g (1 / 𝔪) (k (j + 1)) ω x - gridX g (1 / 𝔪) (k j) ω x| ≤
          𝔪 ^ (-(0.4 : ℝ))
      · have hB : ¬ ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
          fun hB => hω ⟨hA, hB⟩
        obtain ⟨y, hy⟩ := not_forall.1 hB
        exact Or.inr ⟨hωE, i, le_rfl, Nat.lt_succ_self i, h4, y, not_le.1 hy⟩
      · obtain ⟨x, hx⟩ := not_forall.1 hA
        exact Or.inl ⟨hωE, x, not_le.1 hx⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hc (hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hdraw) _))).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add hq0 hq0]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Anderson2D.Stage
