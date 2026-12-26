module

public import AndersonEdge.Stage.StageNode
public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Stage.BorelJoinTests
public import Anderson2D.Stage.BorelJoinStep
public import AndersonEdge.Stage.EdgeWarm
public import AndersonEdge.Stage.WarmRun

/-!
# The tests of the joins and the incoming matrices, at the variance `γ` (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

/-! ### Gaussian tails and the increment of the potential -/

/-- The two-sided tail of a centred Gaussian of variance at most `V`. -/
private theorem borelJoinTests_tail (v : NNReal) {a V : ℝ} (ha : 0 ≤ a) (hV : 0 < V)
    (hv : (v : ℝ) ≤ V) :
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

/-- The tail of the maximum of finitely many independent centred Gaussians. -/
private theorem borelJoinTests_piTail {ι : Type*} [Fintype ι] (v : NNReal) {a V : ℝ} (ha : 0 ≤ a)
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
    exact h.le.trans (borelJoinTests_tail v ha hV hv)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast (Fintype.card ι), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- The potential at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem borelJoinTests_pastX {l : ℕ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) (x : Site l) :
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

/-- Given the past at `k_a`, the potential moves by more than `a` somewhere before `k_b` with
probability at most `2l² e^{−a²/(2γ)}`. -/
private theorem borelJoinTests_incr {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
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
    exact (Measurable.mono (borelJoinTests_pastX g γ (le_refl kb) x) (gridPast_le _) le_rfl).sub
      (Measurable.mono (borelJoinTests_pastX g γ (le_refl ka) x) (gridPast_le _) le_rfl)
  have hind : gridMeasure P (E ∩ D ⁻¹' S) = gridMeasure P E * gridMeasure P (D ⁻¹' S) :=
    (Indep_iff _ _ _).1 h.1 E (D ⁻¹' S) hE ⟨S, hS, rfl⟩
  have hlaw : (gridMeasure P).map D = Measure.pi fun _ : Site l => gaussianReal 0
      (remVar γ (g.time ⟨ka, by omega⟩) - remVar γ (g.time ⟨kb, by omega⟩)).toNNReal := h.2
  change gridMeasure P (E ∩ D ⁻¹' S) ≤ _
  rw [hind, ← Measure.map_apply hDm hS, hlaw, mul_comm]
  gcongr
  refine (borelJoinTests_piTail _ ha hγ ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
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

/-- `256 𝔪^e e^{−𝔪^{.2}/2} ≤ 1` for all large `𝔪`. -/
private theorem borelJoinTests_num (e : ℝ) :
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

/-! ### The tests -/

/-- The tests of the joins over the stages, for the variance `γ ≤ 1/𝔪`: for large `𝔪`, on a torus
of side at most `𝔪^{B₀+1}` and a grid with step variances at most `𝔪^{−1000}`, the increment of the
potential over a stage is at most `𝔪^{−.4}` and the last draw is bounded; these tests read no
correction, are measurable for the past at the end of the stage and fail, given the past at the
stage start, with probability at most `𝔪^{−D_*}/64`. -/
theorem borelJoinTests_stepTests (B₀ DS : ℝ) :
    ∃ 𝔪₁ : ℝ, 1 ≤ 𝔪₁ ∧ ∀ 𝔪 γ : ℝ, 𝔪₁ ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 → ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k : ℕ → ℕ), StrictMono k →
      ∀ N : ℕ, k N ≤ n → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
      (∀ i < n, g.stepVarN γ i ≤ 𝔪 ^ (-(1000 : ℝ))) →
      ∀ Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop,
      StepTestsE 𝔪 DS P k N Hyp fun _ j =>
        BorelJoinTests_set g γ (𝔪 ^ (-(0.4 : ℝ))) k j := by
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (borelJoinTests_num (2 * B₀ + 2 + DS))
  refine ⟨max 𝔪₀ 1, le_max_right _ _, ?_⟩
  intro 𝔪 γ h𝔪 hγ hγ𝔪 l _ n Ωs _ P _ g k hk N hkN hlB hv Hyp
  have hnum := h𝔪₀ 𝔪 ((le_max_left _ _).trans h𝔪)
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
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
  have hinc : Real.exp (-((𝔪 ^ (-(0.4 : ℝ))) ^ 2) / (2 * γ)) ≤
      Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2) := by
    rw [Real.exp_le_exp]
    have e : (𝔪 ^ (-(0.4 : ℝ))) ^ 2 * 𝔪 = 𝔪 ^ (0.2 : ℝ) := by
      rw [← Real.rpow_natCast (𝔪 ^ (-(0.4 : ℝ))) 2, ← Real.rpow_mul h𝔪0.le]
      conv_lhs => arg 2; rw [← Real.rpow_one 𝔪]
      rw [← Real.rpow_add h𝔪0]
      norm_num
    have h1 : 𝔪 ^ (0.2 : ℝ) * γ ≤ (𝔪 ^ (-(0.4 : ℝ))) ^ 2 := by
      rw [← e, mul_assoc, mul_comm 𝔪 γ]
      exact mul_le_of_le_one_right (sq_nonneg _) hγ𝔪
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ two_pos (by positivity)]
    linear_combination (2 : ℝ) * h1
  have hidx : ∀ j < N, k j ≤ k (j + 1) - 1 ∧ k (j + 1) - 1 < k (j + 1) ∧
      k (j + 1) - 1 + 1 = k (j + 1) ∧ k (j + 1) - 1 < n ∧ k j ≤ k (j + 1) ∧ k (j + 1) ≤ n := by
    intro j hj
    have h1 : k j < k (j + 1) := hk (Nat.lt_succ_self j)
    have h2 : k (j + 1) ≤ k N := hk.monotone (Nat.succ_le_of_lt hj)
    omega
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨-, h2, -, h4, h5, -⟩ := hidx j hj
    refine MeasurableSet.inter (s₁ := {ω : GridSpace (Site l) n Ωs | ∀ x,
        |gridX g γ (k (j + 1)) ω x - gridX g γ (k j) ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))})
      (s₂ := {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (k (j + 1) - 1) y| ≤
        g.stepVarN γ (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))}) ?_ ?_
    · rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun x => ?_
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
      exact measurableSet_le (continuous_abs.measurable.comp
        ((borelJoinTests_pastX g γ le_rfl x).sub (borelJoinTests_pastX g γ h5 x)))
        measurable_const
    · have hle : MeasurableSpace.comap
          (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k (j + 1) - 1, h4⟩) inferInstance ≤
          gridPast (k (j + 1)) :=
        le_sup_of_le_right (le_iSup₂_of_le (⟨k (j + 1) - 1, h4⟩ : Fin n) h2 le_rfl)
      refine hle _ ⟨{w : Site l → ℝ | ∀ y, |w y| ≤
        g.stepVarN γ (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))}, ?_, ?_⟩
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
        Real.exp (-(g.stepVarN γ m ^ (-(1 / 6 : ℝ))) / 2) =
          Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) := by
      rw [min_eq_left (Nat.succ_le_of_lt h4), Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [hsum, hcard] at hb
    have hdraw : 2 * (l : ℝ) ^ 2 *
        Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤ q := by
      have hv0 : 0 < g.stepVarN γ i := stb_stepVar_pos g hγ h4
      have hv6 : 𝔪 ^ (0.2 : ℝ) ≤ g.stepVarN γ i ^ (-(1 / 6 : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos hv0 (hv i h4)
          (show -(1 / 6 : ℝ) ≤ 0 by norm_num)
        rw [← Real.rpow_mul h𝔪0.le] at h
        refine le_trans ?_ h
        exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      rw [hq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    -- the increment over the stage
    have hc : gridMeasure P
        (E ∩ {ω | ∃ x, 𝔪 ^ (-(0.4 : ℝ)) <
          |gridX g γ (k (j + 1)) ω x - gridX g γ (k j) ω x|}) ≤
        ENNReal.ofReal q * gridMeasure P E :=
      (borelJoinTests_incr (l := l) P g hγ ha h5 h6 E hE).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hinc (by positivity))) _)
    have hsub : E ∩ (BorelJoinTests_set g γ (𝔪 ^ (-(0.4 : ℝ))) k j :
        Set (GridSpace (Site l) n Ωs))ᶜ ⊆
        (E ∩ {ω | ∃ x, 𝔪 ^ (-(0.4 : ℝ)) <
          |gridX g γ (k (j + 1)) ω x - gridX g γ (k j) ω x|}) ∪
        (E ∩ {ω | ∃ m, i ≤ m ∧ m < i + 1 ∧ m < n ∧ ∃ y,
          g.stepVarN γ m ^ (-(1 / 12 : ℝ)) < |drawAt ω m y|}) := by
      rintro ω ⟨hωE, hω⟩
      by_cases hA : ∀ x, |gridX g γ (k (j + 1)) ω x - gridX g γ (k j) ω x| ≤
          𝔪 ^ (-(0.4 : ℝ))
      · have hB : ¬ ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)) :=
          fun hB => hω ⟨hA, hB⟩
        obtain ⟨y, hy⟩ := not_forall.1 hB
        exact Or.inr ⟨hωE, i, le_rfl, Nat.lt_succ_self i, h4, y, not_le.1 hy⟩
      · obtain ⟨x, hx⟩ := not_forall.1 hA
        exact Or.inl ⟨hωE, x, not_le.1 hx⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hc (hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hdraw) _))).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add hq0 hq0]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-! ### The states before the joins -/

/-- The mass scale of the clean data is `𝔪/Y`. -/
private theorem borelJoinTests_clMass {l : ℕ} [NeZero l] (E 𝔪 γ Y : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : (clData E 𝔪 γ Y p ν).m = 𝔪 / Y := by
  simp only [clData]

/-- The mass scale of the state data of a base matrix is `𝔪/Y`. -/
private theorem borelJoinTests_baseMass {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E 𝔪 γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (baseData H0 E 𝔪 γ Y p ν).m = 𝔪 / Y := by
  simp only [baseData]

/-- The mass scale at a node of the process is `𝔪/Y`. -/
private theorem borelJoinTests_mass {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im := by
  unfold stageDataE
  split_ifs
  · exact borelJoinTests_clMass _ _ _ _ _ _
  · exact borelJoinTests_baseMass _ _ _ _ _ _ _

/-- The width, the field and the matrix of the state before a join, from the root `μ`. -/
private theorem borelJoinTests_state {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ∃ μ : Site l → ℂ,
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).β = m.im ^ 2 * remVar γ (gridTime g (k j)) ∧
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).ν = (fun x => μ x / (m.im : ℂ)) ∧
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).G = ((m.im⁻¹ : ℝ) : ℂ) •
        (fieldPencil (respHam' (stageBaseE m.im ℰ ω j) (gridX g γ (k j) ω)) E
          (remVar γ (gridTime g (k j))) μ)⁻¹ := by
  refine ⟨(stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).getD 0, ?_⟩
  unfold stagePreE stagePreOfE baseData
  exact ⟨rfl, rfl, rfl⟩

/-- The mass scale, the width, the field and the matrix of the state data at the mass scale
`1/(γY)`. -/
private theorem borelJoinTests_unit {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (μ : Site l → ℂ) :
    (Anderson2D.Stage.baseData H0 E γ Y p μ).m = 1 / (γ * Y) ∧
      (Anderson2D.Stage.baseData H0 E γ Y p μ).β = Y ^ 2 * remVar γ p.2 ∧
      (Anderson2D.Stage.baseData H0 E γ Y p μ).ν = (fun x => μ x / (Y : ℂ)) ∧
      (Anderson2D.Stage.baseData H0 E γ Y p μ).G =
        ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) μ)⁻¹ := by
  unfold Anderson2D.Stage.baseData
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A stage division of `[s₀, s_w]` has at most `s_w/L₀` stages. -/
private theorem borelJoinTests_count {n : ℕ} {g : GridNodes n} {L₀ s₀ sw : ℝ} {N : ℕ}
    {k : ℕ → ℕ} (hdiv : IsStageDiv g L₀ s₀ sw N k) (hL₀ : 0 < L₀) : (N : ℝ) ≤ sw / L₀ := by
  obtain ⟨-, -, -, hsw, hlen⟩ := hdiv
  have h1 : ∑ i ∈ Finset.range N, L₀ ≤
      ∑ i ∈ Finset.range N, (gridTime g (k (i + 1)) - gridTime g (k i)) :=
    Finset.sum_le_sum fun i hi => (hlen i (Finset.mem_range.1 hi)).1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i => gridTime g (k i))] at h1
  rw [le_div_iff₀ hL₀]
  linarith [stb_time_nonneg g (k 0)]

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The provisional bundle at a node gives the node condition `passDiagTests_stop` of the
one-step expansion of §18.1 [sub:closure-1]. -/
theorem borelJoinTests_stop (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (DS j30 j31 : ℝ) (A B : ℝ → ℝ)
    (Δ Cp : ℝ) (hΔ : Δ ≤ 1 / 4) (hCp : t2.Cpass ≤ Cp) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
    (dF : RespData l) (sF : ℝ)
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
      ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)
      m dF sF (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    passDiagTests_stop E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp m g ℰ k ω i := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  have hm := borelJoinTests_mass E 𝔪 γ 𝔟 ρ m g ℰ k ω i
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => (hP w (by exact_mod_cast hw) x).trans hCp⟩
  cases hr : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i with
  | some ν => rfl
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-- The potential at the joins is at most one: the first clean stage gives `𝔪^{−.4}`, every stage
adds at most `𝔪^{−.4}`, and there are at most `60 log 𝔪/L₀` stages. -/
theorem borelJoinTests_potential {𝔪 γ L₀ s₀ : ℝ} (g : GridNodes n) {k : ℕ → ℕ} {N : ℕ}
    (hdiv : IsStageDiv g L₀ s₀ (60 * Real.log 𝔪) N k) (hL₀ : 0 < L₀) (h𝔪 : 0 < 𝔪)
    (hb : (1 + 60 * Real.log 𝔪 / L₀) * 𝔪 ^ (-(0.4 : ℝ)) ≤ 1) {ω : GridSpace (Site l) n Ωs}
    (h0 : ω ∈ startPot 𝔪 γ g (k 0)) {J : ℕ} (hJ : J < N)
    (hT : ∀ j ≤ J, ω ∈ BorelJoinTests_set g γ (𝔪 ^ (-(0.4 : ℝ))) k j) :
    ∀ i ≤ J + 1, ∀ x, |gridX g γ (k i) ω x| ≤ 1 := by
  intro i hi x
  have ha : 0 ≤ 𝔪 ^ (-(0.4 : ℝ)) := Real.rpow_nonneg h𝔪.le _
  have h1 : ∀ i, i ≤ J + 1 → |gridX g γ (k i) ω x| ≤ (1 + i) * 𝔪 ^ (-(0.4 : ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using h0 x
    | succ i ih =>
      intro hi
      have h2 := (hT i (by omega)).1 x
      have h3 := abs_sub_abs_le_abs_sub (gridX g γ (k (i + 1)) ω x) (gridX g γ (k i) ω x)
      have h4 := ih (by omega)
      push_cast
      linear_combination h2 + h3 + h4
  have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show i ≤ N by omega)
  have hN := borelJoinTests_count hdiv hL₀
  refine (h1 i hi).trans (le_trans (mul_le_mul_of_nonneg_right ?_ ha) hb)
  linarith

/-- The incoming matrices at the joins (§18.2 [inw:12.2]): with positive solutions with
`1/2 ≤ y ≤ 2` and `‖ν‖ ≤ 𝔪/Y` before the joins `0, …, J + 1`, a potential at most one there, and
corrections with the bounds `CorrHyp`, every `G` before these joins is invertible with
`‖G⁻¹‖ ≤ 𝔟^d`; the corrections up to a join have total norm at most one in units of `Y`. -/
theorem borelJoinTests_inverse {E 𝔪 γ 𝔟 ρ Cc L₀ s₀ : ℝ} {m : ℂ} (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
    (hdiv : IsStageDiv g L₀ s₀ (60 * Real.log 𝔪) N k) (hL₀ : 0 < L₀) (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ)
    (hγ𝔪 : γ * 𝔪 ≤ 1) (h𝔟 : 1 ≤ 𝔟) (hY : 0 < m.im) (hY2 : m.im ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ))
    (hE : |E| ≤ 5) (hb : 60 * Real.log 𝔪 / L₀ * (6 * 𝔪 ^ (-(0.13 : ℝ))) ≤ 1)
    (hG : 12 * max 1 m.im ≤ 𝔟 ^ dExp) (hℰ : CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ)
    {ω : GridSpace (Site l) n Ωs} {J : ℕ} (hJ : J < N)
    (hZ : ∀ i ≤ J + 1, ∀ x, |gridX g γ (k i) ω x| ≤ 1)
    (hd : ∀ i ≤ J + 1, RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) ∧
      ∀ x, 1 / 2 ≤ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).y x ∧
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).y x ≤ 2 ∧
        ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).ν x‖ ≤ 𝔪 / m.im) :
    ∀ i ≤ J + 1, IsUnit (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).G.det ∧
      OpNormLe (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).G⁻¹ (𝔟 ^ dExp) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hrem : ∀ s : ℝ, 0 ≤ s → remVar γ s ≤ γ := fun s hs =>
    mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))
  have hrem0 : ∀ s : ℝ, 0 ≤ remVar γ s := fun s => mul_nonneg hγ.le (Real.exp_nonneg _)
  have h13 : 0 ≤ 6 * 𝔪 ^ (-(0.13 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _)
  -- the width before a join
  have hβ : ∀ j, 0 ≤ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).β ∧
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).β ≤ 𝔪 ^ (-(1 / 2) : ℝ) := by
    intro j
    obtain ⟨μ, hβ, -, -⟩ := borelJoinTests_state E 𝔪 γ 𝔟 ρ m g ℰ k ω j
    rw [hβ]
    refine ⟨mul_nonneg (sq_nonneg _) (hrem0 _), ?_⟩
    have h3 : remVar γ (gridTime g (k j)) ≤ 1 / 𝔪 :=
      (hrem _ (stb_time_nonneg g _)).trans (by rwa [le_div_iff₀ h𝔪0])
    refine (mul_le_mul hY2 h3 (hrem0 _) (Real.rpow_nonneg h𝔪0.le _)).trans_eq ?_
    rw [one_div 𝔪, ← Real.rpow_neg_one 𝔪, ← Real.rpow_add h𝔪0]
    norm_num
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    set S : Matrix (Site l) (Site l) ℂ :=
      (∑ i' ∈ Finset.range i, ℰ i' ω).map Complex.ofReal with hSd
    have hbase : stageBaseE m.im ℰ ω i = hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S := by
      unfold stageBaseE
      rfl
    -- each correction before the join is small
    have hℰn : ∀ i' < i, OpNormLe ((ℰ i' ω).map Complex.ofReal) (6 * 𝔪 ^ (-(0.13 : ℝ))) := by
      intro i' hi'
      have hb' := (hd i' (by omega)).2
      have h1 := hℰ.2.1 i' ω (by omega)
        (fun x => ⟨by rw [inv_eq_one_div]; exact (hb' x).1, (hb' x).2.1⟩)
        (ih i' hi' (by omega)).2
      obtain ⟨hβ0, hβle⟩ := hβ i'
      refine lateSteps_opNormLe_mono h1 (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg hβ0 _)) ?_
      have h5 : (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i').β ^ (0.265 : ℝ) ≤ 𝔪 ^ (-(0.13 : ℝ)) := by
        refine (Real.rpow_le_rpow hβ0 hβle (by norm_num)).trans ?_
        rw [← Real.rpow_mul h𝔪0.le]
        exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)
      have h6 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
        rw [← Real.rpow_add h𝔟0]
        exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num [dExp, bcExp])
      have h7 : (2 : ℝ) ^ (1.735 : ℝ) ≤ 4 := by
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two
          (show (1.735 : ℝ) ≤ ((2 : ℕ) : ℝ) by norm_num)).trans_eq ?_
        rw [Real.rpow_natCast]
        norm_num
      have h8 : 1.3 * (2 : ℝ) ^ (1.735 : ℝ) * (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) ≤
          6 * 1 := mul_le_mul (by linarith) h6 (mul_nonneg (Real.rpow_nonneg h𝔟0.le _)
          (Real.rpow_nonneg h𝔟0.le _)) (by norm_num)
      have h9 := mul_le_mul h8 h5 (Real.rpow_nonneg hβ0 _) (by norm_num)
      linear_combination h9
    have hS1 : OpNormLe S 1 := by
      have e : S = ∑ i' ∈ Finset.range i, (ℰ i' ω).map Complex.ofReal := by
        rw [hSd]
        ext a b
        simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
      have hsum : OpNormLe (∑ i' ∈ Finset.range i, (ℰ i' ω).map Complex.ofReal)
          (i * (6 * 𝔪 ^ (-(0.13 : ℝ)))) := by
        open scoped Matrix.Norms.L2Operator in
        have h : ‖∑ i' ∈ Finset.range i, (ℰ i' ω).map Complex.ofReal‖ ≤
            ∑ i' ∈ Finset.range i, 6 * 𝔪 ^ (-(0.13 : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' =>
            lateSmoothSteps_norm_le h13 (hℰn i' (Finset.mem_range.1 hi')))
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
        exact (lateSmoothSteps_opNormLe_iff (mul_nonneg (Nat.cast_nonneg i) h13)).2 h
      have hiN : (i : ℝ) ≤ 60 * Real.log 𝔪 / L₀ :=
        le_trans (by exact_mod_cast (show i ≤ N by omega)) (borelJoinTests_count hdiv hL₀)
      rw [e]
      exact lateSteps_opNormLe_mono hsum (mul_nonneg (Nat.cast_nonneg i) h13)
        ((mul_le_mul_of_nonneg_right hiN h13).trans hb)
    obtain ⟨hroot, hb'⟩ := hd i hi
    obtain ⟨μ, hβe, hνe, hGe⟩ := borelJoinTests_state E 𝔪 γ 𝔟 ρ m g ℰ k ω i
    obtain ⟨um, uβ, uν, uG⟩ := borelJoinTests_unit (hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S) E γ m.im
      (gridX g γ (k i) ω, gridTime g (k i)) μ
    have hG' : (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).G =
        (Anderson2D.Stage.baseData (hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S) E γ m.im
          (gridX g γ (k i) ω, gridTime g (k i)) μ).G := by
      rw [hGe, uG, hbase]
    have hroot' : RootState (Anderson2D.Stage.baseData (hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S) E γ
        m.im (gridX g γ (k i) ω, gridTime g (k i)) μ) := by
      obtain ⟨hpos, -, H, E', hH, hν, hGr⟩ := hroot
      have eβ := uβ.trans hβe.symm
      have eν := uν.trans hνe.symm
      refine ⟨by rw [eβ]; exact hpos, ?_, H, E', hH, by rw [eβ, eν]; exact hν,
        by rw [← hG', eβ, eν]; exact hGr⟩
      rw [um]
      exact one_div_pos.2 (mul_pos hγ hY)
    have hμ : ∀ x, ‖μ x‖ ≤ 𝔪 := fun x => by
      have h := (hb' x).2.2
      rw [hνe] at h
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le] at h
      exact (div_le_div_iff_of_pos_right hY).1 h
    have hβμ : ∀ x, remVar γ (gridTime g (k i)) * ‖μ x‖ ≤ 1 := fun x =>
      (mul_le_mul (hrem _ (stb_time_nonneg g _)) (hμ x) (norm_nonneg _) hγ.le).trans hγ𝔪
    have hinc := BorelJoinStep_incoming S E γ m.im hY (gridX g γ (k i) ω, gridTime g (k i)) μ hγ
      hroot' hS1 (fun x => hZ i hi x) hE hβμ
    rw [← hG'] at hinc
    exact ⟨hinc.1, lateSteps_opNormLe_mono hinc.2 (by positivity) hG⟩

end

end AndersonEdge
