module

public import Anderson2D.SiteTest.Improve

/-!
# The improvement with the stop-node items on a further event

The single test (7.25) and the improvement of §7.2.4 on the node grid over a random real
symmetric base, with the node items at the stop assumed on a further event; the improvement
with all items on the conditioning event is the case where the two events agree.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Probe

section Label

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]





private theorem improveStop_cum_zero (π : Site l → ℝ) : improve_cum π 0 = 0 := by
  simp [improve_cum]

private theorem improveStop_cum_succ (π : Site l → ℝ) {m : ℕ} (hm : m < Fintype.card (Site l)) :
    improve_cum π (m + 1) = improve_cum π m + π ((Fintype.equivFin (Site l)).symm ⟨m, hm⟩) := by
  unfold improve_cum
  have : (Finset.univ.filter fun i : Fin (Fintype.card (Site l)) => (i : ℕ) < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin (Fintype.card (Site l)) => (i : ℕ) < m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · rw [h]; exact Nat.lt_succ_self m
      · exact Nat.lt_succ_of_lt h
  rw [this, Finset.sum_insert (by simp), add_comm]

private theorem improveStop_cum_mono (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) {m m' : ℕ} (h : m ≤ m') :
    improve_cum π m ≤ improve_cum π m' := by
  unfold improve_cum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hπ _
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem improveStop_cum_card (π : Site l → ℝ) :
    improve_cum π (Fintype.card (Site l)) = ∑ j, π j := by
  unfold improve_cum
  rw [Finset.filter_true_of_mem fun i _ => i.2]
  exact Equiv.sum_comp (Fintype.equivFin (Site l)).symm π

/-- The count is `m` on `[S_m, S_{m+1})`. -/
private theorem improveStop_count_eq (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) {m : ℕ}
    (hm : m < Fintype.card (Site l)) {u : ℝ} (h1 : improve_cum π m ≤ u)
    (h2 : u < improve_cum π (m + 1)) : improve_count π u = m := by
  unfold improve_count
  rw [← Finset.card_filter]
  have : (Finset.univ.filter fun i : Fin (Fintype.card (Site l)) => improve_cum π (i + 1) ≤ u) =
      Finset.univ.filter fun i : Fin (Fintype.card (Site l)) => (i : ℕ) < m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hc
      have := improveStop_cum_mono π hπ (show m + 1 ≤ (i : ℕ) + 1 by omega)
      linarith
    · intro h
      exact (improveStop_cum_mono π hπ (show (i : ℕ) + 1 ≤ m by omega)).trans h1
  rw [this, Fin.card_filter_val_lt]
  omega

/-- On `[0, S_M)` the interval `[S_m, S_{m+1})` containing `u` exists. -/
private theorem improveStop_exists_slot (π : Site l → ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < improve_cum π (Fintype.card (Site l))) :
    ∃ m < Fintype.card (Site l), improve_cum π m ≤ u ∧ u < improve_cum π (m + 1) := by
  classical
  set M := Fintype.card (Site l)
  set m := Nat.findGreatest (fun m => improve_cum π m ≤ u) M with hmdef
  have hspec : improve_cum π m ≤ u :=
    Nat.findGreatest_spec (P := fun m => improve_cum π m ≤ u) (Nat.zero_le M)
      (by rw [improveStop_cum_zero]; exact hu0)
  have hle : m ≤ M := Nat.findGreatest_le M
  have hlt : m < M := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · rw [h] at hspec; linarith
  refine ⟨m, hlt, hspec, ?_⟩
  by_contra hc
  exact Nat.findGreatest_is_greatest (P := fun m => improve_cum π m ≤ u) (Nat.lt_succ_self m)
    hlt (not_lt.1 hc)


private theorem improveStop_unif_prob : IsProbabilityMeasure improve_unif :=
  ⟨by simp [improve_unif]⟩

attribute [local instance] improveStop_unif_prob

/-- The label is measurable in the weights and `u`. -/
private theorem improveStop_label_meas (B : Finset (Site l)) (b₀ : Site l) {α : Type*}
    [MeasurableSpace α] (π : α → Site l → ℝ) (hπ : ∀ j, Measurable fun a => π a j)
    (u : α → ℝ) (hu : Measurable u) :
    Measurable fun a => improve_label (π a) B b₀ (u a) := by
  have hc : Measurable fun a => improve_count (π a) (u a) := by
    unfold improve_count
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    refine measurableSet_le ?_ hu
    unfold improve_cum
    exact Finset.measurable_sum _ fun j _ => hπ _
  exact (measurable_from_nat (f := improve_pick B b₀)).comp hc

/-- The image of the uniform law under the label is the label law of `π`, for a probability
vector `π` supported in `B ∋ b₀`. -/
private theorem improveStop_label_map (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (B : Finset (Site l)) (hB : ∀ j ∉ B, π j = 0) (b₀ : Site l) :
    improve_unif.map (improve_label π B b₀) = detect_label π := by
  have hmeas : Measurable (improve_label π B b₀) :=
    improveStop_label_meas B b₀ (fun _ : ℝ => π) (fun _ => measurable_const) id measurable_id
  set e := Fintype.equivFin (Site l)
  -- on `[0, 1)` the label is the site of the slot of `u`
  have hslot : ∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ j, improve_label π B b₀ u = j ↔
      improve_cum π (e j) ≤ u ∧ u < improve_cum π (e j + 1) := by
    intro u hu j
    obtain ⟨m, hm, h1, h2⟩ := improveStop_exists_slot π hu.1
      (by rw [improveStop_cum_card, hs]; exact hu.2)
    have hcnt := improveStop_count_eq π hπ hm h1 h2
    have hpos : 0 < π (e.symm ⟨m, hm⟩) := by
      rw [improveStop_cum_succ π hm] at h2; linarith
    have hmem : e.symm ⟨m, hm⟩ ∈ B := by
      by_contra hc; rw [hB _ hc] at hpos; exact lt_irrefl _ hpos
    have hlab : improve_label π B b₀ u = e.symm ⟨m, hm⟩ := by
      simp only [improve_label, improve_pick, hcnt, hm, reduceDIte]
      exact ite_eq_left_of_eq_true _ _ (eq_true hmem)
    rw [hlab]
    constructor
    · rintro rfl
      simpa using ⟨h1, h2⟩
    · rintro ⟨h3, h4⟩
      have := improveStop_count_eq π hπ (e j).2 h3 h4
      rw [hcnt] at this
      rw [Equiv.symm_apply_eq]
      exact Fin.ext this
  rw [Measure.ext_iff_singleton]
  intro j
  rw [Measure.map_apply hmeas (measurableSet_singleton j)]
  have hR : detect_label π {j} = ENNReal.ofReal (π j) := by
    simp only [detect_label, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [Measure.dirac_apply' _ (measurableSet_singleton j),
        Set.indicator_of_notMem (by simpa using hb)]
      simp
    · simp
  rw [hR, improve_unif, Measure.restrict_apply (hmeas (measurableSet_singleton j))]
  have hset : improve_label π B b₀ ⁻¹' {j} ∩ Set.Ico 0 1 =
      Set.Ico (improve_cum π (e j)) (improve_cum π (e j + 1)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
    constructor
    · rintro ⟨h, hu⟩
      exact (hslot u hu j).1 h
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ u := (by
          rw [← improveStop_cum_zero π]; exact improveStop_cum_mono π hπ (Nat.zero_le _)
        : 0 ≤ improve_cum π (e j)).trans h1
      have hu1 : u < 1 := by
        have := improveStop_cum_mono π hπ (show (e j : ℕ) + 1 ≤ Fintype.card (Site l) from (e j).2)
        rw [improveStop_cum_card, hs] at this
        linarith
      exact ⟨(hslot u ⟨h0, hu1⟩ j).2 ⟨h1, h2⟩, h0, hu1⟩
  rw [hset, Real.volume_Ico, improveStop_cum_succ π (e j).2]
  congr 1
  rw [add_sub_cancel_left]
  exact congrArg π (e.symm_apply_apply j)


private theorem improveStop_nu_prob (N : ℕ) : IsProbabilityMeasure (improve_nu N) := by
  unfold improve_nu; infer_instance


/-- The law `ℙ₀` of `N` draws is the image of the fixed law under the label map. -/
private theorem improveStop_psi_map (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (B : Finset (Site l)) (hB : ∀ j ∉ B, π j = 0) (b₀ : Site l) (N : ℕ) :
    (improve_nu N).map (improve_psi π B b₀) = Measure.pi fun _ : Fin N => drawLaw π 0 := by
  have hL : Measurable (improve_label π B b₀) :=
    improveStop_label_meas B b₀ (fun _ : ℝ => π) (fun _ => measurable_const) id measurable_id
  have hF : Measurable (Prod.map (improve_label π B b₀) (id : ℂ → ℂ)) := hL.prodMap measurable_id
  have h1 : (improve_unif.prod cGauss).map (Prod.map (improve_label π B b₀) (id : ℂ → ℂ)) =
      drawLaw π 0 := by
    rw [← Measure.map_prod_map _ _ hL measurable_id, Measure.map_id,
      improveStop_label_map π hπ hs B hB b₀, detect_drawLaw_split]
    have : (fun p : Site l × ℂ => (p.1, p.2 + (0 : Site l → ℂ) p.1)) = id := by
      funext p; simp
    rw [this, Measure.map_id]
  have hprob : ∀ _ : Fin N, IsProbabilityMeasure
      ((improve_unif.prod cGauss).map (Prod.map (improve_label π B b₀) (id : ℂ → ℂ))) :=
    fun _ => inferInstance
  unfold improve_nu improve_psi
  have := Measure.pi_map_pi (μ := fun _ : Fin N => improve_unif.prod cGauss)
    (f := fun _ => Prod.map (improve_label π B b₀) (id : ℂ → ℂ)) (fun _ => hF.aemeasurable)
  simp only [h1] at this
  exact this

/-- The label map is jointly measurable in the weights and the fixed draws. -/
private theorem improveStop_psi_meas (B : Finset (Site l)) (b₀ : Site l) {N : ℕ} {α : Type*}
    [MeasurableSpace α] (π : α → Site l → ℝ) (hπ : ∀ j, Measurable fun a => π a j) :
    Measurable fun p : α × (Fin N → ℝ × ℂ) => improve_psi (π p.1) B b₀ p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Measurable.prodMk ?_ ?_
  · exact improveStop_label_meas B b₀ (fun p : α × (Fin N → ℝ × ℂ) => π p.1)
      (fun j => (hπ j).comp measurable_fst)
      (fun p => (p.2 i).1) ((measurable_pi_apply i).comp measurable_snd).fst
  · exact ((measurable_pi_apply i).comp measurable_snd).snd


/-- The label map is measurable in the fixed draws. -/
private theorem improveStop_psi_meas' (π : Site l → ℝ) (B : Finset (Site l)) (b₀ : Site l) (N : ℕ) :
    Measurable (improve_psi π B b₀ (N := N)) := by
  refine measurable_pi_iff.2 fun i => Measurable.prodMk ?_ ?_
  · exact improveStop_label_meas B b₀ (fun _ : Fin N → ℝ × ℂ => π) (fun _ => measurable_const)
      (fun w => (w i).1) (measurable_pi_apply i).fst
  · exact (measurable_pi_apply i).snd

end Label

/-- The Fubini step of (7.25): if every point of `V ⊆ ℰ` has conditional probability at least
`p ∈ (0, ∞)` of `ℋ`, and every section `ℰ ∩ ℋ^w` has measure at most `b`, then `μ(V) ≤ b/p`. -/
private theorem improveStop_fubini {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (V ℰ : Set Ω) (hVℰ : V ⊆ ℰ) (ℋ : Set (Ω × W)) (hℋ : MeasurableSet ℋ) (p b : ENNReal)
    (hp : p ≠ 0) (hpt : p ≠ ⊤) (hV : ∀ ω ∈ V, p ≤ ν {w | (ω, w) ∈ ℋ})
    (hb : ∀ w, μ (ℰ ∩ {ω | (ω, w) ∈ ℋ}) ≤ b) :
    μ V ≤ b / p := by
  set E' := toMeasurable μ ℰ
  set ℋ' := ℋ ∩ (E' ×ˢ Set.univ) with hℋ'
  have hm' : MeasurableSet ℋ' := hℋ.inter ((measurableSet_toMeasurable μ ℰ).prod MeasurableSet.univ)
  have h1 : V ⊆ {ω | p ≤ ν (Prod.mk ω ⁻¹' ℋ')} := by
    intro ω hω
    have hE : ω ∈ E' := subset_toMeasurable μ ℰ (hVℰ hω)
    have : Prod.mk ω ⁻¹' ℋ' = {w | (ω, w) ∈ ℋ} := by
      ext w; simp [hℋ', hE]
    simp only [Set.mem_ofPred_eq, this]
    exact hV ω hω
  have h2 : ∀ w, μ ((fun ω => (ω, w)) ⁻¹' ℋ') ≤ b := by
    intro w
    have hs : MeasurableSet {ω | (ω, w) ∈ ℋ} := measurable_prodMk_right hℋ
    have : (fun ω => (ω, w)) ⁻¹' ℋ' = E' ∩ {ω | (ω, w) ∈ ℋ} := by
      ext ω; simp [hℋ', and_comm]
    rw [this, Measure.measure_toMeasurable_inter_of_sfinite hs]
    exact hb w
  calc μ V ≤ μ {ω | p ≤ ν (Prod.mk ω ⁻¹' ℋ')} := measure_mono h1
    _ ≤ (∫⁻ ω, ν (Prod.mk ω ⁻¹' ℋ') ∂μ) / p :=
        meas_ge_le_lintegral_div (measurable_measure_prodMk_left hm').aemeasurable hp hpt
    _ = (μ.prod ν) ℋ' / p := by rw [Measure.prod_apply hm']
    _ = (∫⁻ w, μ ((fun ω => (ω, w)) ⁻¹' ℋ') ∂ν) / p := by rw [Measure.prod_apply_symm hm']
    _ ≤ (∫⁻ _w, b ∂ν) / p := by gcongr with w; exact h2 w
    _ = b / p := by rw [lintegral_const, measure_univ, mul_one]

section Meas

variable {l : ℕ} [NeZero l]

/-- The root field and the resolvent at `(H₀(ω), Z(ω), s)` are measurable. -/
private theorem improveStop_meas_root (E γ s : ℝ) (hγ : 0 < γ) {Ω : Type*} (m : MeasurableSpace Ω)
    (θ : Ω → {M : Matrix (Site l) (Site l) ℂ // RealSym M}) (Z : Ω → Site l → ℝ)
    (hθ : Measurable[m] θ) (hZ : Measurable[m] Z) :
    (∀ x, Measurable[m] fun ω => rootField' (θ ω).1 E γ (Z ω, s) x) ∧
    ∀ x y, Measurable[m] fun ω => stateG' (θ ω).1 E γ (Z ω, s) x y := by
  obtain ⟨-, hr0, hG0⟩ := rootField_smooth' (l := l) E γ hγ
  let _ : MeasurableSpace Ω := m
  have hφ : Measurable fun ω => (θ ω, (Z ω, s)) := hθ.prodMk (hZ.prodMk measurable_const)
  have hr := hr0.comp hφ
  have hG := hG0.comp hφ
  exact ⟨fun x => (measurable_pi_apply x).comp hr,
    fun x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hG)⟩

/-- The masses, the field and the two outputs at `(H₀(ω), Z(ω), s)` with a measurable probe
`ζ(ω)` are measurable. -/
private theorem improveStop_meas_out (E γ s : ℝ) (hγ : 0 < γ) {Ω : Type*} (m : MeasurableSpace Ω)
    (θ : Ω → {M : Matrix (Site l) (Site l) ℂ // RealSym M}) (Z : Ω → Site l → ℝ)
    (ζ : Ω → Site l → ℂ) (hθ : Measurable[m] θ) (hZ : Measurable[m] Z)
    (hζ : ∀ x, Measurable[m] fun ω => ζ ω x) :
    (∀ x, Measurable[m] fun ω => (stateData' (θ ω).1 E γ (Z ω, s)).mass x) ∧
    (∀ x, Measurable[m] fun ω => (stateData' (θ ω).1 E γ (Z ω, s)).y x) ∧
    (∀ x, Measurable[m] fun ω => probeZ (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω) x) ∧
    ∀ x, Measurable[m] fun ω => probeZhat (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω) x := by
  obtain ⟨hr, hG⟩ := improveStop_meas_root E γ s hγ m θ Z hθ hZ
  let _ : MeasurableSpace Ω := m
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [RespData.mass, RespData.h, RespData.y, stateData']
    have := hr x
    fun_prop
  · simp only [RespData.y, stateData']
    have := hr x
    fun_prop
  · simp only [probeZ, Matrix.mulVec, dotProduct, RespData.h, RespData.y, stateData']
    have := hr x
    fun_prop
  · simp only [probeZhat, Matrix.mulVec, dotProduct, conjTranspose_apply, RespData.h,
      RespData.y, stateData']
    have := hr x
    fun_prop

/-- The ratios of (7.3) at `(H₀(ω), Z(ω), s)` along a measurable output are measurable. -/
private theorem improveStop_meas_ratio (E γ H f s : ℝ) (B : Finset (Site l)) {Ω : Type*}
    (m : MeasurableSpace Ω) (d : Ω → RespData l) (z : Ω → Site l → ℂ)
    (hd : ∀ ω, rhoSet (d ω) B = rhoSet (stateData' 0 E γ (0, s)) B)
    (hc : ∀ x, Measurable[m] fun ω => (d ω).mass x) (hz : ∀ x, Measurable[m] fun ω => z ω x) :
    Measurable[m] (fun ω => ratioY0 (d ω) H (Real.exp ((s - f) / 4)) B (z ω)) ∧
      ∀ (c : ℝ) (q : ℕ), Measurable[m]
        (fun ω => ratioYm (d ω) (Real.exp ((s - f) / 4)) c q B (z ω)) := by
  let _ : MeasurableSpace Ω := m
  refine ⟨?_, fun c q => ?_⟩
  · simp only [ratioY0, probeF, sqSum, hd]
    fun_prop
  · simp only [ratioYm, probeF, sqSum, hd]
    fun_prop

/-- The distance `ρ_{xB}` of a state depends on the time only. -/
private theorem improveStop_rhoSet_time (H H' : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
    (Z Z' : Site l → ℝ) (B : Finset (Site l)) :
    rhoSet (stateData' H E γ (Z, s)) B = rhoSet (stateData' H' E γ (Z', s)) B := by
  have h : ∀ (M : Matrix (Site l) (Site l) ℂ) (Y : Site l → ℝ),
      (stateData' M E γ (Y, s)).h = remVar γ s / (1 / γ) := fun _ _ => rfl
  have hr : (stateData' H E γ (Z, s)).rho = (stateData' H' E γ (Z', s)).rho := by
    funext a b
    simp only [RespData.rho, h]
  funext x
  simp only [rhoSet, hr]

/-- A good start and a hit at `(H₀(ω), Z(ω), s)` for a measurable probe are measurable events. -/
private theorem improveStop_meas_event (sc : Schedule) (E γ H f s : ℝ) (hγ : 0 < γ)
    (B : Finset (Site l)) {Ω : Type*} (m : MeasurableSpace Ω)
    (θ : Ω → {M : Matrix (Site l) (Site l) ℂ // RealSym M}) (Z : Ω → Site l → ℝ)
    (ζ : Ω → Site l → ℂ) (hθ : Measurable[m] θ) (hZ : Measurable[m] Z)
    (hζ : ∀ x, Measurable[m] fun ω => ζ ω x) :
    MeasurableSet[m] {ω | GoodStart sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (ζ ω)} ∧
    MeasurableSet[m] {ω | Hit sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (ζ ω)} := by
  obtain ⟨hc, -, hz, hzh⟩ := improveStop_meas_out E γ s hγ m θ Z ζ hθ hZ hζ
  have hd : ∀ ω, rhoSet (stateData' (θ ω).1 E γ (Z ω, s)) B =
      rhoSet (stateData' 0 E γ (0, s)) B := fun _ => improveStop_rhoSet_time _ _ _ _ _ _ _ _
  obtain ⟨a1, a2⟩ := improveStop_meas_ratio E γ H f s B m _ _ hd hc hz
  obtain ⟨b1, b2⟩ := improveStop_meas_ratio E γ H f s B m _ _ hd hc hzh
  let _ : MeasurableSpace Ω := m
  constructor
  · simp only [GoodStart, RatiosLe]
    refine measurableSet_setOfPred.2 (Measurable.and (Measurable.and ?_ ?_)
      (Measurable.and ?_ ?_))
    · exact measurableSet_setOfPred.1 (measurableSet_le a1 measurable_const)
    · exact Measurable.forall fun q => Measurable.forall fun _ =>
        measurableSet_setOfPred.1 (measurableSet_le (a2 _ q) measurable_const)
    · exact measurableSet_setOfPred.1 (measurableSet_le b1 measurable_const)
    · exact Measurable.forall fun q => Measurable.forall fun _ =>
        measurableSet_setOfPred.1 (measurableSet_le (b2 _ q) measurable_const)
  · simp only [Hit, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    refine measurableSet_setOfPred.2 (Measurable.or (Measurable.or ?_ ?_)
      (Measurable.or ?_ ?_))
    · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const a1)
    · exact Measurable.exists fun q => Measurable.and measurable_const
        (measurableSet_setOfPred.1 (measurableSet_le measurable_const (a2 _ q)))
    · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const b1)
    · exact Measurable.exists fun q => Measurable.and measurable_const
        (measurableSet_setOfPred.1 (measurableSet_le measurable_const (b2 _ q)))

end Meas

section Frozen

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem improveStop_meas_drawAt (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen node sequence. -/
private theorem improveStop_frozen_succ (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ))
    (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ guard x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ guard x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ guard x k₀ z₀ ω m).2) := rfl

open scoped Classical in
/-- The frozen process whose guard depends on the history through a parameter `θ` measurable
for the past at the start node is adapted. -/
private theorem improveStop_adapted {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    (x : ℝ) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀) (m : ℕ) :
    Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) ∧
    MeasurableSet[gridPast (k₀ + m)] {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true} := by
  have hmem : ∀ j (Zj : GridSpace ι n Ωs → ι → ℝ), Measurable[gridPast (k₀ + j)] Zj →
      MeasurableSet[gridPast (k₀ + j)] {ω | Zj ω ∈ G (θ ω) (k₀ + j)} := fun j Zj hZj =>
    ((hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl).prodMk hZj) (hG (k₀ + j))
  induction m with
  | zero => exact ⟨hz₀, @MeasurableSet.const _ (gridPast (k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + (m + 1)) :=
      gridPast_mono (Nat.le_succ _)
    have hgm := hmem m _ ih.1
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (m + 1))
    have hZ : Measurable (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) :=
      ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m)) :=
      improveStop_meas_drawAt (k₀ + m)
    have hbox : MeasurableSet
        {ω : GridSpace ι n Ωs | ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hstep : MeasurableSet
        {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x} :=
      (hle _ ih.2).inter ((hle _ hgm).inter hbox)
    have hval : (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2) = fun ω =>
        if (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
          (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 +
            Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)
        else (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := by
      funext ω
      rw [improveStop_frozen_succ]
      split_ifs <;> rfl
    have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
        {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
      ext ω
      change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
      rw [improveStop_frozen_succ]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false id h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Restarting the frozen sequence at the node `k₀ + d` from its value there, while it is alive,
reproduces it. -/
private theorem improveStop_restart (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ)
    (k₀ d : ℕ) (z₀ z₀' : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs)
    (hz : z₀' ω = (frozenSeq g γ G x k₀ z₀ ω d).2)
    (halive : (frozenSeq g γ G x k₀ z₀ ω d).1 = true) (j : ℕ) :
    frozenSeq g γ G x (k₀ + d) z₀' ω j = frozenSeq g γ G x k₀ z₀ ω (d + j) := by
  induction j with
  | zero =>
    change (true, z₀' ω) = _
    rw [hz, Nat.add_zero]
    exact Prod.ext halive.symm rfl
  | succ j ih =>
    rw [improveStop_frozen_succ, show d + (j + 1) = (d + j) + 1 by omega,
      improveStop_frozen_succ, ih, show k₀ + (d + j) = k₀ + d + j by omega]

end Frozen

section Count

variable {l : ℕ} [NeZero l]


/-- Every rectangle is listed. -/
private theorem improveStop_rects_mem {B : Finset (Site l)} (hB : IsRect B) :
    B ∈ improve_rects l := by
  obtain ⟨x₀, y₀, w, h, hw, hh, hx, hy, rfl⟩ := hB
  refine Finset.mem_image.2 ⟨((⟨x₀, by omega⟩, ⟨w - 1, by omega⟩), (⟨y₀, by omega⟩,
    ⟨h - 1, by omega⟩)), Finset.mem_univ _, ?_⟩
  simp only
  rw [Nat.sub_add_cancel hw, Nat.sub_add_cancel hh]

/-- There are at most `V² = l⁴` rectangles. -/
private theorem improveStop_rects_card : ((improve_rects l).card : ℝ) ≤ ((l : ℝ) ^ 2) ^ 2 := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset ((Fin l × Fin l) × (Fin l × Fin l))))
    (f := fun q : (Fin l × Fin l) × (Fin l × Fin l) =>
      rectSet (l := l) q.1.1 q.2.1 ((q.1.2 : ℕ) + 1) ((q.2.2 : ℕ) + 1))
  rw [Finset.card_univ] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  unfold improve_rects
  calc ((Finset.univ.image _).card : ℝ) ≤ ((l * l * (l * l) : ℕ) : ℝ) := by exact_mod_cast h
    _ = ((l : ℝ) ^ 2) ^ 2 := by push_cast; ring


/-- A rectangle is nonempty. -/
private theorem improveStop_rect_nonempty {B : Finset (Site l)} (hB : IsRect B) : B.Nonempty := by
  obtain ⟨x₀, y₀, w, h, hw, hh, hx, hy, rfl⟩ := hB
  refine ⟨((x₀ : ZMod l), (y₀ : ZMod l)), ?_⟩
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
  omega

end Count

section Window

open scoped Classical in
/-- The window ends and the restarts on the node grid: for a step bound `μ ≤ Δ'` and
`Δ' + μ ≤ D₁`, every node `u ∈ [k₀, n]` lies in the window `r = ⌈(T_u − T_{k₀})/Δ'⌉` with end
`kf_r ∈ [u, n]`, `T_{kf_r} − T_u ≤ Δ' + μ`, and restart `a_r ∈ [k₀, u]` with
`T_{kf_r} − T_{a_r} ≤ D₁` and `a_r = k₀` or `T_u − T_{a_r} ≥ D₁ − Δ' − 2μ`. -/
private theorem improveStop_window (T : ℕ → ℝ) (n k₀ : ℕ) (hk₀ : k₀ ≤ n) (hmono : Monotone T)
    (hstrict : ∀ i j, i < j → j ≤ n → T i < T j) (μ Δ' D1 : ℝ)
    (hstep : ∀ u, T (u + 1) - T u ≤ μ) (hΔ : 0 < Δ') (hD : Δ' + μ ≤ D1) :
    ∃ kf a : ℕ → ℕ, (∀ r, k₀ ≤ a r ∧ a r ≤ kf r ∧ kf r ≤ n ∧ T (kf r) - T (a r) ≤ D1) ∧
      ∀ u, k₀ ≤ u → u ≤ n →
        u ≤ kf ⌈(T u - T k₀) / Δ'⌉₊ ∧ T (kf ⌈(T u - T k₀) / Δ'⌉₊) - T u ≤ Δ' + μ ∧
        a ⌈(T u - T k₀) / Δ'⌉₊ ≤ u ∧
        (a ⌈(T u - T k₀) / Δ'⌉₊ = k₀ ∨ D1 - Δ' - 2 * μ ≤ T u - T (a ⌈(T u - T k₀) / Δ'⌉₊)) := by
  have hμ0 : 0 ≤ μ := le_trans (sub_nonneg.2 (hmono (Nat.le_succ 0))) (hstep 0)
  have hex : ∀ r : ℕ, ∃ j, n ≤ k₀ + j ∨ T k₀ + r * Δ' ≤ T (k₀ + j) :=
    fun r => ⟨n, Or.inl (Nat.le_add_left n k₀)⟩
  set kf : ℕ → ℕ := fun r => k₀ + Nat.find (hex r) with hkf
  have hkfn : ∀ r, kf r ≤ n := by
    intro r
    have := Nat.find_min' (hex r) (show n ≤ k₀ + (n - k₀) ∨ _ from Or.inl (by omega))
    simp only [hkf]; omega
  have hexa : ∀ r : ℕ, ∃ j, kf r ≤ k₀ + j ∨ T (kf r) - D1 ≤ T (k₀ + j) :=
    fun r => ⟨kf r - k₀, Or.inl (by simp only [hkf]; omega)⟩
  set a : ℕ → ℕ := fun r => k₀ + Nat.find (hexa r) with ha
  have hakf : ∀ r, a r ≤ kf r := by
    intro r
    have := Nat.find_min' (hexa r) (show kf r ≤ k₀ + (kf r - k₀) ∨ _ from
      Or.inl (by simp only [hkf]; omega))
    simp only [ha, hkf] at this ⊢; omega
  -- one step below a node is at least the node time minus `μ`
  have hprev : ∀ v, 0 < v → T v - μ ≤ T (v - 1) := by
    intro v hv
    have := hstep (v - 1)
    rw [Nat.sub_add_cancel hv] at this
    linarith
  refine ⟨kf, a, fun r => ⟨by simp only [ha]; omega, hakf r, hkfn r, ?_⟩, ?_⟩
  · rcases Nat.find_spec (hexa r) with h | h
    · have : a r = kf r := le_antisymm (hakf r) (by simp only [ha]; exact h)
      rw [this, sub_self]; linarith
    · simp only [ha]; linarith
  intro u hku hun
  set r := ⌈(T u - T k₀) / Δ'⌉₊ with hr
  have hTu : T u - T k₀ ≥ 0 := sub_nonneg.2 (hmono hku)
  have hrΔ : T u ≤ T k₀ + r * Δ' := by
    have := Nat.le_ceil ((T u - T k₀) / Δ')
    rw [div_le_iff₀ hΔ] at this
    rw [← hr] at this; linarith
  have hrΔ' : T k₀ + r * Δ' < T u + Δ' := by
    have := Nat.ceil_lt_add_one (div_nonneg hTu hΔ.le)
    rw [← hr] at this
    have h2 := mul_lt_mul_of_pos_right this hΔ
    rw [add_mul, div_mul_cancel₀ _ hΔ.ne'] at h2
    linarith
  -- the window end
  have hW2 : u ≤ kf r := by
    by_contra hc
    push Not at hc
    rcases Nat.find_spec (hex r) with h | h
    · simp only [hkf] at hc; omega
    · have := hstrict (kf r) u hc hun
      simp only [hkf] at this; linarith
  have hW3 : T (kf r) - T u ≤ Δ' + μ := by
    by_cases h0 : Nat.find (hex r) = 0
    · have : kf r = k₀ := by simp only [hkf, h0, Nat.add_zero]
      have : u = k₀ := by omega
      subst this
      rw [‹kf r = u›, sub_self]; linarith
    · have hnot := Nat.find_min (hex r) (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
      push Not at hnot
      have hp := hprev (kf r) (by simp only [hkf]; omega)
      have : kf r - 1 = k₀ + (Nat.find (hex r) - 1) := by simp only [hkf]; omega
      rw [this] at hp
      linarith [hnot.2]
  -- the restart
  have hR3 : a r ≤ u := by
    have hj : T (kf r) - D1 ≤ T (k₀ + (u - k₀)) := by
      rw [Nat.add_sub_cancel' hku]; linarith
    have := Nat.find_min' (hexa r) (Or.inr hj)
    simp only [ha]; omega
  refine ⟨hW2, hW3, hR3, ?_⟩
  by_cases h0 : Nat.find (hexa r) = 0
  · left; simp only [ha, h0, Nat.add_zero]
  · right
    have hnot := Nat.find_min (hexa r) (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
    push Not at hnot
    have hp := hprev (a r) (by simp only [ha]; omega)
    have : a r - 1 = k₀ + (Nat.find (hexa r) - 1) := by simp only [ha]; omega
    rw [this] at hp
    linarith [hnot.2]

end Window

/-- The grid failure after the Fubini step: `K N³ e^{c√N − N/2} ≤ N^{−D}` for large `N`. -/
private theorem improveStop_grid (c K D : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ Ng : ℝ, N ≤ Ng →
      K * Ng ^ 3 * Real.exp (c * Real.sqrt Ng - Ng / 2) ≤ Ng ^ (-D) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 + D) (1 / 4) (by norm_num)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (K + 1) by positivity)))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max N1 1) (16 * c ^ 2), le_trans (le_max_right _ _) (le_max_left _ _),
    fun Ng hNg => ?_⟩
  have hN1' : N1 ≤ Ng := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNg
  have hNg1 : 1 ≤ Ng := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNg
  have hNgc : 16 * c ^ 2 ≤ Ng := le_trans (le_max_right _ _) hNg
  have hpos : 0 < Ng := by linarith
  have hsq : c * Real.sqrt Ng ≤ Ng / 4 := by
    have h4 : 4 * c ≤ Real.sqrt Ng := by
      rw [show 4 * c = Real.sqrt ((4 * c) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hs := Real.sq_sqrt hpos.le
    nlinarith [Real.sqrt_nonneg Ng]
  have hexp : Real.exp (c * Real.sqrt Ng - Ng / 2) ≤ Real.exp (-(1 / 4) * Ng) :=
    Real.exp_le_exp.2 (by linarith)
  have hb := (hN1 Ng hN1').le
  have hsplit : Ng ^ (3 : ℕ) = Ng ^ (3 + D) * Ng ^ (-D) := by
    rw [← Real.rpow_add hpos, add_neg_cancel_right]; norm_cast
  have hD0 : 0 < Ng ^ (-D) := Real.rpow_pos_of_pos hpos _
  calc K * Ng ^ 3 * Real.exp (c * Real.sqrt Ng - Ng / 2)
      ≤ K * Ng ^ 3 * Real.exp (-(1 / 4) * Ng) := by gcongr
    _ = K * (Ng ^ (3 + D) * Real.exp (-(1 / 4) * Ng)) * Ng ^ (-D) := by rw [hsplit]; ring
    _ ≤ K * (1 / (K + 1)) * Ng ^ (-D) := by gcongr
    _ ≤ 1 * Ng ^ (-D) := by
        gcongr
        rw [mul_one_div, div_le_one (by linarith)]; linarith
    _ = Ng ^ (-D) := one_mul _

section State

variable {l : ℕ} [NeZero l]

/-- The masses are nonnegative at every state. -/
private theorem improveStop_mass_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (b : Site l) : 0 ≤ (stateData' H0 E γ p).mass b := by
  simp only [RespData.mass, RespData.h, stateData', remVar]
  positivity

/-- `J_k ≥ 0` at every state. -/
private theorem improveStop_J_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (k : ℕ) : 0 ≤ (stateData' H0 E γ p).J k := by
  refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
  have hr : 0 ≤ (stateData' H0 E γ p).rho a b := by
    unfold RespData.rho; positivity
  exact mul_nonneg (mul_nonneg (improveStop_mass_nonneg H0 E γ hγ p b) (pow_nonneg hr _))
    (sq_nonneg _)

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem improveStop_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem improveStop_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- On the root domain the state carries a positive root of `H₀ + diag Z` with the resolvent
`G = (H₀ + diag Z − E − β diag ν)⁻¹`, and positive masses. -/
private theorem improveStop_posRoot {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β (stateData' H0 E γ p).ν ∧
    (stateData' H0 E γ p).G =
      (fieldPencil (respHam' H0 p.1) E (stateData' H0 E γ p).β (stateData' H0 E γ p).ν)⁻¹ ∧
    ∀ b, 0 < (stateData' H0 E γ p).mass b := by
  obtain ⟨ν, q, hν⟩ := hp
  have hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) :=
    (rootField_eq' hH hν hγ).2 ▸ hν.1
  refine ⟨hr, rfl, fun b => ?_⟩
  have hy : 0 < (rootField' H0 E γ p b).im := hr.2.2 b
  simp only [RespData.mass, RespData.h, RespData.y, stateData', remVar]
  positivity


/-- A failed local test at half its bound is a normalized violation on some rectangle. -/
private theorem improveStop_viol_of (sc : Schedule) (d : RespData l) (s C₀ : ℝ)
    (hc : ∀ b, 0 < d.mass b) (hA : 0 < sc.A s) (h : ¬ LocalTests sc d s C₀ (1 / 2)) :
    ∃ B, improve_viol sc d s C₀ B := by
  unfold LocalTests at h
  push Not at h
  obtain ⟨B, hR, hadm, x, hx, S, hS, hn⟩ := h
  set Λ := sc.Lam d.mass s x with hΛ
  have hw0 : ∀ v : Site l → ℝ, wNorm 4 d.mass (fun y => (v y : ℂ) * (S *ᵥ (0 : Site l → ℂ)) y)
      = 0 := fun v => detect_wNorm_zero_vec d.mass S v
  have hx0 : x ≠ 0 := by
    rintro rfl
    have e1 : wNorm 4 d.mass (S *ᵥ (0 : Site l → ℂ)) = 0 := by
      rw [mulVec_zero]
      unfold wNorm
      simp only [Pi.zero_apply, norm_zero]
      rw [Real.zero_rpow (by norm_num)]
      simp only [mul_zero, Finset.sum_const_zero]
      rw [Real.zero_rpow (by norm_num)]
    have e2 : sc.Lam d.mass s 0 = 0 := by
      unfold Schedule.Lam wNorm
      simp only [Pi.zero_apply, norm_zero]
      rw [Real.zero_rpow (by unfold bStar dExp; norm_num), Real.zero_rpow (by norm_num)]
      simp only [mul_zero, Finset.sum_const_zero]
      rw [Real.zero_rpow (by unfold bStar dExp; norm_num), Real.zero_rpow (by norm_num)]
      ring
    have hΛ0 : Λ = 0 := hΛ.trans e2
    have := hn (by rw [e1, hΛ0]; simp)
    obtain ⟨m, hm, hlt⟩ := this
    rw [hΛ0, mul_zero] at hlt
    have := hw0 (fun y => (sc.dw m s * rhoSet d B y) ^ m)
    simp only [Complex.ofReal_pow, Complex.ofReal_mul] at this hlt
    linarith
  have hbs : 0 < bStar := by unfold bStar dExp; norm_num
  have hΛpos : 0 < Λ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx0
    have h1 : 0 < wNorm bStar d.mass x := by
      unfold wNorm
      apply Real.rpow_pos_of_pos
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y => d.mass y ^ (1 - bStar / 2) *
        ‖x y‖ ^ bStar) (fun y _ => mul_nonneg (Real.rpow_nonneg (hc y).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_univ a))
      exact mul_pos (Real.rpow_pos_of_pos (hc a) _)
        (Real.rpow_pos_of_pos (norm_pos_iff.2 ha) _)
    have h2 : 0 ≤ sc.A s ^ (-dExp) * wNorm (4 / 3) d.mass x :=
      mul_nonneg (Real.rpow_nonneg hA.le _) (detect_wNorm_nonneg _ _ hc _)
    rw [hΛ]; unfold Schedule.Lam; linarith
  set x' : Site l → ℂ := fun y => ((Λ⁻¹ : ℝ) : ℂ) * x y with hx'
  have hnorm : ‖((Λ⁻¹ : ℝ) : ℂ)‖ = Λ⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hΛpos)]
  have hSx : S *ᵥ x' = fun y => ((Λ⁻¹ : ℝ) : ℂ) * (S *ᵥ x) y := by
    rw [hx', show (fun y => ((Λ⁻¹ : ℝ) : ℂ) * x y) = ((Λ⁻¹ : ℝ) : ℂ) • x from rfl,
      Matrix.mulVec_smul]
    rfl
  have hLam : sc.Lam d.mass s x' = 1 := by
    unfold Schedule.Lam
    rw [hx', detect_wNorm_smul _ hbs _ hc, detect_wNorm_smul _ (by norm_num) _ hc, hnorm,
      mul_left_comm, ← mul_add]
    unfold Schedule.Lam at hΛ
    rw [← hΛ, inv_mul_cancel₀ hΛpos.ne']
  refine ⟨B, hR, hadm, x', fun b hb => by simp [hx', hx b hb], hLam, S, hS, ?_⟩
  by_cases h1 : wNorm 4 d.mass (S *ᵥ x) ≤ 1 / 2 * sc.Lfun s * Λ
  · right
    obtain ⟨m, hm, hlt⟩ := hn h1
    refine ⟨m, hm, ?_⟩
    have e : (fun y => (((sc.dw m s * rhoSet d B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) =
        fun y => ((Λ⁻¹ : ℝ) : ℂ) * ((((sc.dw m s * rhoSet d B y) ^ m : ℝ) : ℂ) * (S *ᵥ x) y) := by
      rw [hSx]; funext y; ring
    rw [e, detect_wNorm_smul _ (by norm_num) _ hc, hnorm, le_inv_mul_iff₀ hΛpos]
    linarith
  · left
    push Not at h1
    rw [hSx, detect_wNorm_smul _ (by norm_num) _ hc, hnorm, le_inv_mul_iff₀ hΛpos]
    linarith

/-- No hit for the zero probe. -/
private theorem improveStop_not_hit_zero (sc : Schedule) (d : RespData l) (H s f : ℝ)
    (B : Finset (Site l)) : ¬ Hit sc d H s f B 0 := by
  simp [Hit, probeZ, probeZhat, ratioY0, ratioYm, probeF, sqSum]


/-- The guard bound `1/h ≤ l²` at a time `s ≥ 0` gives `𝔪 = 1/γ ≤ l`. -/
private theorem improveStop_m_le (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (hγ : 0 < γ)
    (Z : Site l → ℝ) (s : ℝ) (hs : 0 ≤ s) {q J Ac KV KI : ℝ} {k : ℕ}
    (hG : RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV KI k) : 1 / γ ≤ l := by
  have hV : 1 / (stateData' H0 E γ (Z, s)).h ≤ (l : ℝ) ^ 2 := hG.2.2.2.2.2
  have hh : (stateData' H0 E γ (Z, s)).h = γ ^ 2 * Real.exp (-s) := by
    simp only [RespData.h, stateData', remVar]; field_simp
  rw [hh] at hV
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hepos := Real.exp_pos (-s)
  have h1 : (1 / γ) ^ 2 ≤ 1 / (γ ^ 2 * Real.exp (-s)) := by
    rw [div_pow, one_pow, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [sq_nonneg γ]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (h1.trans hV)

end State

/-- The events `{τ ≥ j}` are measurable for the past at `k₀ + j` when `τ` is a stopping time from
`k₀`. -/
private theorem improveStop_tau_ge {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (k₀ : ℕ) (τ : GridSpace ι n Ωs → ℕ)
    (hτ : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) (j : ℕ) :
    MeasurableSet[gridPast (k₀ + j)] {ω | j ≤ τ ω} := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    simp only [Nat.zero_le, Set.ofPred_true]
    exact @MeasurableSet.univ _ (gridPast (k₀ + 0))
  · have e : {ω | j ≤ τ ω} = {ω | τ ω ≤ j - 1}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]; omega
    rw [e]
    exact (gridPast_mono (by omega : k₀ + (j - 1) ≤ k₀ + j) _ (hτ (j - 1))).compl

section GridFacts

variable {n : ℕ}

/-- The node times increase with the index. -/
private theorem improveStop_time_mono (g : GridNodes n) : Monotone (gridTime g) := by
  intro i j hij
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))

/-- Up to the last node the node times increase strictly. -/
private theorem improveStop_time_strict (g : GridNodes n) :
    ∀ i j, i < j → j ≤ n → gridTime g i < gridTime g j := by
  intro i j hij hj
  unfold gridTime
  exact g.strictMono (Fin.mk_lt_mk.2 (by rw [min_eq_left (by omega), min_eq_left hj]; exact hij))

/-- The node times are nonnegative. -/
private theorem improveStop_time_nonneg (g : GridNodes n) (i : ℕ) : 0 ≤ gridTime g i := by
  have h0 : gridTime g 0 = 0 := by
    have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
      Fin.ext (by simp)
    unfold gridTime
    rw [e, g.time_zero]
  rw [← h0]
  exact improveStop_time_mono g (Nat.zero_le i)

/-- A step is at most the mesh. -/
private theorem improveStop_time_step (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ max g.mesh 0 := by
  have hle : ∀ {m : ℕ} (hm : m ≤ n), gridTime g m = g.time ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm
    unfold gridTime
    congr 1
    exact Fin.ext (min_eq_left hm)
  have hge : ∀ {m : ℕ}, n ≤ m → gridTime g m = gridTime g n := by
    intro m hm
    unfold gridTime
    congr 1
    exact Fin.ext (by simp [min_eq_right hm])
  by_cases hk : k < n
  · rw [hle hk, hle hk.le]
    refine le_trans ?_ (le_max_left _ _)
    exact le_ciSup (Finite.bddAbove_range
      (fun i : Fin n => g.time i.succ - g.time i.castSucc)) ⟨k, hk⟩
  · rw [hge (not_lt.1 hk), hge (by omega), sub_self]
    exact le_max_right _ _

end GridFacts

section Probe

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_singleton

variable {l : ℕ} [NeZero l]

/-- The scaled distance at time `s ≤ f` bounds the distance: `ρ_ab ≤ C₀` gives
`dist(a, b) ≤ C₀𝔪e^{f/2}`. -/
private theorem improveStop_dist_le (H0 : Matrix (Site l) (Site l) ℂ) (E γ C₀ s f : ℝ) (hγ : 0 < γ)
    (Z : Site l → ℝ) (a b : Site l) (h : (stateData' H0 E γ (Z, s)).rho a b ≤ C₀)
    (hsf : s ≤ f) : (torusDist a b : ℝ) ≤ C₀ * (1 / γ) * Real.exp (f / 2) := by
  have hs : Real.sqrt (remVar γ s / (1 / γ)) = γ * Real.exp (-(s / 2)) := by
    rw [show remVar γ s / (1 / γ) = (γ * Real.exp (-(s / 2))) ^ 2 by
      unfold remVar
      rw [mul_pow, ← Real.exp_natCast_mul]
      field_simp
      ring_nf]
    exact Real.sqrt_sq (by positivity)
  have hr : (stateData' H0 E γ (Z, s)).rho a b =
      (torusDist a b : ℝ) * (γ * Real.exp (-(s / 2))) := by
    simp only [RespData.rho, RespData.h, stateData', hs]
  rw [hr] at h
  have hpos : 0 < γ * Real.exp (-(s / 2)) := by positivity
  have h1 : (torusDist a b : ℝ) ≤ C₀ / (γ * Real.exp (-(s / 2))) := by
    rw [le_div_iff₀ hpos]; exact h
  have h2 : C₀ / (γ * Real.exp (-(s / 2))) = C₀ * (1 / γ) * Real.exp (s / 2) := by
    rw [Real.exp_neg]; field_simp
  have hC₀ : 0 ≤ C₀ := le_trans (by positivity) h
  rw [h2] at h1
  refine h1.trans ?_
  gcongr

/-- The exponent of (7.25): with `bk/(64B₀²) > C₄σ² + 1` and `L(a)² ≤ 64L(f)²`,
`exp(C₄σ²𝔪/L(f)²)·exp(−bk𝔪/(B₀²L(a)²)) ≤ exp(−𝔪/L(f)²)`. -/
private theorem improveStop_exponent (b k B₀ C σ m La Lf : ℝ) (hB₀ : 0 < B₀) (hm : 0 < m)
    (hLf : 0 < Lf) (hLa : 0 < La) (hLaf : La ^ 2 ≤ 64 * Lf ^ 2)
    (hk : C * σ ^ 2 + 1 < b * k / (64 * B₀ ^ 2)) (hbk : 0 ≤ b * k) :
    Real.exp (C * σ ^ 2 * m / Lf ^ 2) * Real.exp (-(b * k * m) / (B₀ ^ 2 * La ^ 2)) ≤
      Real.exp (-m / Lf ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hLf2 : 0 < Lf ^ 2 := by positivity
  have hLa2 : 0 < La ^ 2 := by positivity
  have h1 : b * k * m / (64 * B₀ ^ 2 * Lf ^ 2) ≤ b * k * m / (B₀ ^ 2 * La ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [sq_nonneg B₀]
  have h2 : (C * σ ^ 2 + 1) * m / Lf ^ 2 ≤ b * k * m / (64 * B₀ ^ 2 * Lf ^ 2) := by
    rw [div_le_div_iff₀ hLf2 (by positivity)]
    have : (C * σ ^ 2 + 1) * (64 * B₀ ^ 2) ≤ b * k := by
      rw [lt_div_iff₀ (by positivity)] at hk; linarith
    nlinarith [mul_le_mul_of_nonneg_right this (le_of_lt (mul_pos hm hLf2))]
  have e2 : -(b * k * m) / (B₀ ^ 2 * La ^ 2) = -(b * k * m / (B₀ ^ 2 * La ^ 2)) := by ring
  rw [e2]
  have : C * σ ^ 2 * m / Lf ^ 2 + m / Lf ^ 2 = (C * σ ^ 2 + 1) * m / Lf ^ 2 := by ring
  have e3 : -m / Lf ^ 2 = -(m / Lf ^ 2) := by ring
  rw [e3]
  linarith

/-- `A(a) ≤ 2A(f)` gives `L(a)² ≤ 64L(f)²` for `L = λ_opA^{2+d}`. -/
private theorem improveStop_L64 (lam Aa Af : ℝ) (hlam : 0 < lam) (hAf : 0 < Af) (hAa : 0 ≤ Aa)
    (h : Aa ≤ 2 * Af) : (lam * Aa ^ (2 + dExp)) ^ 2 ≤ 64 * (lam * Af ^ (2 + dExp)) ^ 2 := by
  have hd : (0 : ℝ) ≤ 2 + dExp := by unfold dExp; norm_num
  have h1 : Aa ^ (2 + dExp) ≤ (2 * Af) ^ (2 + dExp) := Real.rpow_le_rpow hAa h hd
  have h2 : (2 * Af) ^ (2 + dExp) = 2 ^ (2 + dExp) * Af ^ (2 + dExp) :=
    Real.mul_rpow (by norm_num) hAf.le
  have h3 : (2 : ℝ) ^ (2 + dExp) ≤ 2 ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold dExp; norm_num)
  have h4 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  have hA0 : 0 ≤ Aa ^ (2 + dExp) := Real.rpow_nonneg hAa _
  have hF0 : 0 ≤ Af ^ (2 + dExp) := Real.rpow_nonneg hAf.le _
  have h5 : lam * Aa ^ (2 + dExp) ≤ 8 * (lam * Af ^ (2 + dExp)) := by
    have : Aa ^ (2 + dExp) ≤ 8 * Af ^ (2 + dExp) := by
      rw [h2] at h1; nlinarith
    nlinarith
  have h6 : 0 ≤ lam * Aa ^ (2 + dExp) := mul_nonneg hlam.le hA0
  nlinarith


/-- The labels lie in `B ∋ b₀`. -/
private theorem improveStop_label_mem (π : Site l → ℝ) (B : Finset (Site l)) {b₀ : Site l}
    (hb₀ : b₀ ∈ B) (u : ℝ) : improve_label π B b₀ u ∈ B := by
  unfold improve_label improve_pick
  split_ifs with h1 h2
  · exact h2
  · exact hb₀
  · exact hb₀

/-- The modified probe is nonzero. -/
private theorem improveStop_Xi_ne (m : ℝ) (B : Finset (Site l)) (b₀ : Site l) {N : ℕ}
    (c y : Site l → ℝ) (w : Fin N → ℝ × ℂ) : improve_Xi m B b₀ c y w ≠ 0 := by
  unfold improve_Xi
  split_ifs with h
  · intro h0
    have := congrFun h0 b₀
    simp at this
  · exact h

/-- The modified probe is supported in `B`. -/
private theorem improveStop_Xi_supp (m : ℝ) (B : Finset (Site l)) {b₀ : Site l} (hb₀ : b₀ ∈ B)
    {N : ℕ} (c y : Site l → ℝ) (w : Fin N → ℝ × ℂ) (z : Site l) (hz : z ∉ B) :
    improve_Xi m B b₀ c y w z = 0 := by
  have hne : z ≠ b₀ := fun h => hz (h ▸ hb₀)
  unfold improve_Xi
  split_ifs with h
  · simp [hne]
  · unfold probeXi improve_psi
    refine Finset.sum_eq_zero fun i _ => ?_
    have : improve_label (pi0 c B) B b₀ (w i).1 ≠ z := fun h' =>
      hz (h' ▸ improveStop_label_mem _ B hb₀ _)
    simp [this]

/-- The modified probe is measurable in the masses, the field and the fixed draws. -/
private theorem improveStop_Xi_meas (m : ℝ) (B : Finset (Site l)) (b₀ : Site l) (N : ℕ) :
    Measurable fun q : ((Site l → ℝ) × (Site l → ℝ)) × (Fin N → ℝ × ℂ) =>
      improve_Xi m B b₀ q.1.1 q.1.2 q.2 := by
  have hpi : ∀ j, Measurable fun q : ((Site l → ℝ) × (Site l → ℝ)) => pi0 q.1 B j := by
    intro j
    unfold pi0
    split_ifs
    · exact ((measurable_pi_apply j).comp measurable_fst).div
        (Finset.measurable_sum _ fun b _ => (measurable_pi_apply b).comp measurable_fst)
    · exact measurable_const
  have hψ := improveStop_psi_meas B b₀ (N := N) (fun q : ((Site l → ℝ) × (Site l → ℝ)) => pi0 q.1 B)
    hpi
  have hξ : Measurable fun q : ((Site l → ℝ) × (Site l → ℝ)) × (Fin N → ℝ × ℂ) =>
      probeXi m q.1.2 (improve_psi (pi0 q.1.1 B) B b₀ q.2) := by
    refine measurable_pi_iff.2 fun z => ?_
    unfold probeXi
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_fst.comp ((measurable_pi_apply i).comp hψ)) (measurableSet_singleton z)
    · have hy : Measurable fun q : ((Site l → ℝ) × (Site l → ℝ)) × (Fin N → ℝ × ℂ) =>
          q.1.2 z := (measurable_pi_apply z).comp (measurable_snd.comp measurable_fst)
      have hg : Measurable fun q : ((Site l → ℝ) × (Site l → ℝ)) × (Fin N → ℝ × ℂ) =>
          (improve_psi (pi0 q.1.1 B) B b₀ q.2 i).2 :=
        measurable_snd.comp ((measurable_pi_apply i).comp hψ)
      fun_prop
  unfold improve_Xi
  refine Measurable.ite ?_ measurable_const hξ
  exact hξ (measurableSet_singleton 0)

end Probe

section Numerics

/-- The window spacing `Δ' = log 2/(16k)` and the step bound `μ = 1/(100k)`:
`Δ' + μ ≤ log 2/(2M)` for `0 < M ≤ 4k`, `Δ' + 2μ ≤ 1/k`, and `Δ' + μ ≤ 2`. -/
private theorem improveStop_consts (k M : ℝ) (hk : 1 ≤ k) (hM0 : 0 < M) (hM : M ≤ 4 * k) :
    Real.log 2 / (16 * k) + 1 / (100 * k) ≤ Real.log 2 / (2 * M) ∧
    Real.log 2 / (16 * k) + 2 * (1 / (100 * k)) ≤ 1 / k ∧
    Real.log 2 / (16 * k) + 1 / (100 * k) ≤ 2 := by
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hk0 : 0 < k := by linarith
  have e1 : Real.log 2 / (16 * k) + 1 / (100 * k) = (100 * Real.log 2 + 16) / (1600 * k) := by
    field_simp; ring
  have e2 : Real.log 2 / (16 * k) + 2 * (1 / (100 * k)) = (100 * Real.log 2 + 32) / (1600 * k) := by
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [e2, div_le_div_iff₀ (by positivity) hk0]
    nlinarith
  · rw [e1, div_le_iff₀ (by positivity)]
    nlinarith

/-- The largest order is in `[k, 4k]`. -/
private theorem improveStop_sup (sc : Schedule) {k : ℕ} (hk : 1 ≤ k)
    (hord : sc.orders = {sc.k} ∨ sc.orders = {sc.k, 4 * sc.k}) (hsk : sc.k = k) :
    (0 : ℝ) < ((sc.orders.sup id : ℕ) : ℝ) ∧ ((sc.orders.sup id : ℕ) : ℝ) ≤ 4 * k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases hord with h | h <;> rw [h, hsk]
  · simp only [Finset.sup_singleton, id]
    exact ⟨by linarith, by linarith⟩
  · simp only [Finset.sup_insert, Finset.sup_singleton, id]
    have : max k (4 * k) = 4 * k := max_eq_right (by omega)
    rw [this]
    push_cast
    exact ⟨by linarith, le_rfl⟩

/-- Small `𝔪 < L(i)²`: the bound `C V²(1 + k·span)²e^{−𝔪/L(i)²} + V^{−D}` is at least one. -/
private theorem improveStop_small (m Li V k span D : ℝ) (hLi : 0 < Li) (hm : m < Li ^ 2)
    (hV : 1 ≤ V) (hk : 0 ≤ k) (hspan : 0 ≤ span) :
    1 ≤ 1152 * V ^ 2 * (1 + k * span) ^ 2 * Real.exp (-m / Li ^ 2) + V ^ (-D) := by
  have he : Real.exp (-1) ≤ Real.exp (-m / Li ^ 2) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
    exact hm.le
  have he1 := Real.exp_neg_one_gt_d9
  have h1 : 1 ≤ V ^ 2 := one_le_pow₀ hV
  have h2 : 1 ≤ (1 + k * span) ^ 2 := one_le_pow₀ (by nlinarith)
  have h3 : 0 ≤ V ^ (-D) := Real.rpow_nonneg (by linarith) _
  have h4 : 1152 * 1 * 1 * Real.exp (-1) ≤ 1152 * V ^ 2 * (1 + k * span) ^ 2 *
      Real.exp (-m / Li ^ 2) := by gcongr
  linarith

/-- One window and rectangle: `e^{C₄σ²𝔪/L(f)²}` times the crossing bound is at most
`48(1 + k·span)e^{−𝔪/L(i)²} + 24e^{(C₄σ²/λ²)√N_g − N_g/2}`. -/
private theorem improveStop_piece_le (C σ m k B₀ La Lf Li lam Td span Ng : ℝ) (hC : 0 ≤ C)
    (hB₀ : 1 ≤ B₀) (hm : 0 < m) (hlam : 0 < lam) (hlf : lam ≤ Lf) (hfi : Lf ≤ Li)
    (hLa : 0 < La) (h64 : La ^ 2 ≤ 64 * Lf ^ 2) (hk0 : 0 ≤ k)
    (hk : C * σ ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2)) (hTd0 : 0 ≤ Td) (hTd : Td ≤ span)
    (hmN : m ≤ Real.sqrt Ng) :
    Real.exp (C * σ ^ 2 * m / Lf ^ 2) * (48 * (1 + k * Td) *
        Real.exp (-(k * m) / (204800 * B₀ ^ 2 * La ^ 2)) + 12 * (2 * Real.exp (-Ng / 2))) ≤
      48 * (1 + k * span) * Real.exp (-m / Li ^ 2) +
        24 * Real.exp (C * σ ^ 2 / lam ^ 2 * Real.sqrt Ng - Ng / 2) := by
  have hLf : 0 < Lf := lt_of_lt_of_le hlam hlf
  have hex := improveStop_exponent (1 / 204800) k B₀ C σ m La Lf (by linarith) hm hLf hLa h64
    (by rw [show 1 / 204800 * k / (64 * B₀ ^ 2) = k / (204800 * 64 * B₀ ^ 2) by field_simp];
        exact hk) (by positivity)
  have e1 : -(1 / 204800 * k * m) / (B₀ ^ 2 * La ^ 2) =
      -(k * m) / (204800 * B₀ ^ 2 * La ^ 2) := by field_simp
  rw [e1] at hex
  have hexi : Real.exp (-m / Lf ^ 2) ≤ Real.exp (-m / Li ^ 2) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_left₀ hLf.le hfi 2)
  have hgrid : Real.exp (C * σ ^ 2 * m / Lf ^ 2) * Real.exp (-Ng / 2) ≤
      Real.exp (C * σ ^ 2 / lam ^ 2 * Real.sqrt Ng - Ng / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hσ : 0 ≤ C * σ ^ 2 := by positivity
    have hL2 : lam ^ 2 ≤ Lf ^ 2 := pow_le_pow_left₀ hlam.le hlf 2
    have h1 : C * σ ^ 2 * m / Lf ^ 2 ≤ C * σ ^ 2 * m / lam ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL2
    have h2 : C * σ ^ 2 * m / lam ^ 2 ≤ C * σ ^ 2 / lam ^ 2 * Real.sqrt Ng := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmN hσ) (by positivity)
    linarith
  have hT : 0 ≤ 1 + k * Td := by positivity
  calc _ = 48 * (1 + k * Td) * (Real.exp (C * σ ^ 2 * m / Lf ^ 2) *
          Real.exp (-(k * m) / (204800 * B₀ ^ 2 * La ^ 2))) +
        24 * (Real.exp (C * σ ^ 2 * m / Lf ^ 2) * Real.exp (-Ng / 2)) := by ring
    _ ≤ 48 * (1 + k * span) * Real.exp (-m / Li ^ 2) +
        24 * Real.exp (C * σ ^ 2 / lam ^ 2 * Real.sqrt Ng - Ng / 2) := by
      have h1 : 48 * (1 + k * Td) * (Real.exp (C * σ ^ 2 * m / Lf ^ 2) *
          Real.exp (-(k * m) / (204800 * B₀ ^ 2 * La ^ 2))) ≤
          48 * (1 + k * span) * Real.exp (-m / Li ^ 2) := by
        have h2 : 1 + k * Td ≤ 1 + k * span := by nlinarith
        calc 48 * (1 + k * Td) * (Real.exp (C * σ ^ 2 * m / Lf ^ 2) *
            Real.exp (-(k * m) / (204800 * B₀ ^ 2 * La ^ 2)))
            ≤ 48 * (1 + k * Td) * Real.exp (-m / Li ^ 2) := by
              gcongr; exact hex.trans hexi
          _ ≤ 48 * (1 + k * span) * Real.exp (-m / Li ^ 2) := by gcongr
      linarith

/-- The sum over at most `24(1 + k·s')` windows and `V²` rectangles, `s' ≤ span`,
`s' ≤ 1 + log V`, with the grid bound `576(1 + k)N_g³e^{c√N_g − N_g/2} ≤ N_g^{−D}`. -/
private theorem improveStop_total (k V span sp e c Ng D Rr Kc : ℝ) (hk : 0 ≤ k) (hV : 1 ≤ V)
    (hsp0 : 0 ≤ sp) (hsp : sp ≤ span) (hspV : sp ≤ 1 + Real.log V)
    (hRr : Rr ≤ 24 * (1 + k * sp)) (hKc0 : 0 ≤ Kc) (hKc : Kc ≤ V ^ 2) (he : 0 ≤ e)
    (hVN : V ≤ Ng) (hD : 0 < D)
    (hgr : 576 * (1 + k) * Ng ^ 3 * Real.exp (c * Real.sqrt Ng - Ng / 2) ≤ Ng ^ (-D)) :
    Rr * (Kc * (48 * (1 + k * span) * e + 24 * Real.exp (c * Real.sqrt Ng - Ng / 2))) ≤
      1152 * V ^ 2 * (1 + k * span) ^ 2 * e + V ^ (-D) := by
  have hlogV : Real.log V ≤ V - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hE := Real.exp_pos (c * Real.sqrt Ng - Ng / 2)
  have hs1 : 0 ≤ 1 + k * sp := by positivity
  have hspan0 : 0 ≤ span := hsp0.trans hsp
  have hRr1 : Rr ≤ 24 * (1 + k * span) := hRr.trans (by nlinarith)
  have hRr2 : Rr ≤ 24 * ((1 + k) * V) := hRr.trans (by nlinarith)
  have hA : Rr * (Kc * (48 * (1 + k * span) * e)) ≤ 1152 * V ^ 2 * (1 + k * span) ^ 2 * e := by
    have h1 : Kc * (48 * (1 + k * span) * e) ≤ V ^ 2 * (48 * (1 + k * span) * e) :=
      mul_le_mul_of_nonneg_right hKc (by positivity)
    calc Rr * (Kc * (48 * (1 + k * span) * e))
        ≤ 24 * (1 + k * span) * (V ^ 2 * (48 * (1 + k * span) * e)) :=
          mul_le_mul hRr1 h1 (by positivity) (by positivity)
      _ = 1152 * V ^ 2 * (1 + k * span) ^ 2 * e := by ring
  have hB : Rr * (Kc * (24 * Real.exp (c * Real.sqrt Ng - Ng / 2))) ≤ V ^ (-D) := by
    have h1 : Kc * (24 * Real.exp (c * Real.sqrt Ng - Ng / 2)) ≤
        V ^ 2 * (24 * Real.exp (c * Real.sqrt Ng - Ng / 2)) :=
      mul_le_mul_of_nonneg_right hKc (by positivity)
    have hV3 : V ^ 3 ≤ Ng ^ 3 := pow_le_pow_left₀ (by linarith) hVN 3
    have hVD : Ng ^ (-D) ≤ V ^ (-D) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by linarith)
    calc Rr * (Kc * (24 * Real.exp (c * Real.sqrt Ng - Ng / 2)))
        ≤ 24 * ((1 + k) * V) * (V ^ 2 * (24 * Real.exp (c * Real.sqrt Ng - Ng / 2))) :=
          mul_le_mul hRr2 h1 (by positivity) (by positivity)
      _ = 576 * (1 + k) * V ^ 3 * Real.exp (c * Real.sqrt Ng - Ng / 2) := by ring
      _ ≤ 576 * (1 + k) * Ng ^ 3 * Real.exp (c * Real.sqrt Ng - Ng / 2) := by gcongr
      _ ≤ V ^ (-D) := hgr.trans hVD
  have : Rr * (Kc * (48 * (1 + k * span) * e + 24 * Real.exp (c * Real.sqrt Ng - Ng / 2))) =
      Rr * (Kc * (48 * (1 + k * span) * e)) +
        Rr * (Kc * (24 * Real.exp (c * Real.sqrt Ng - Ng / 2))) := by ring
  linarith

/-- The number of windows: `⌈s'/Δ'⌉ + 1 ≤ 24(1 + k s')` for `Δ' = log 2/(16k)`. -/
private theorem improveStop_nwin (k sp : ℝ) (hk : 1 ≤ k) (hsp : 0 ≤ sp) :
    ((⌈sp / (Real.log 2 / (16 * k))⌉₊ + 1 : ℕ) : ℝ) ≤ 24 * (1 + k * sp) := by
  have hlog2 := Real.log_two_gt_d9
  have hΔ : 0 < Real.log 2 / (16 * k) := by positivity
  have h1 := Nat.ceil_lt_add_one (div_nonneg hsp hΔ.le)
  have h2 : sp / (Real.log 2 / (16 * k)) ≤ 24 * k * sp := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 16 * k ≤ 24 * k * Real.log 2 := by nlinarith
    nlinarith
  push_cast
  linarith

end Numerics

section NodeMeas

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_singleton

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The potential, the masses and the field of the frozen state at node `k₀ + j` are measurable
for the past at `k₀ + j`. -/
private theorem improveStop_node_meas (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (hγ : 0 < γ) (g : GridNodes n)
    (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hguardm : ∀ k, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℝ) | p.2 ∈ guard p.1.1 k}) (j : ℕ) :
    Measurable[gridPast (k₀ + j)] (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2) ∧
    Measurable[gridPast (k₀ + j)] (fun ω => (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass) ∧
    Measurable[gridPast (k₀ + j)] (fun ω => (nodeState' H0 E γ g guard x k₀ z₀ ω j).y) := by
  let θ : GridSpace (Site l) n Ωs → {M : Matrix (Site l) (Site l) ℂ // RealSym M} :=
    fun ω => ⟨H0 ω, hsym ω⟩
  have hθm : Measurable[gridPast k₀] θ := hH0.subtype_mk
  have hZ := (improveStop_adapted g γ (fun M k => guard M.1 k) hguardm x k₀ θ hθm z₀ hz₀ j).1
  obtain ⟨hc, hy, -, -⟩ := improveStop_meas_out E γ (gridTime g (k₀ + j)) hγ (gridPast (k₀ + j))
    θ _ (fun _ _ => 0) (hθm.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hZ
    (fun _ => measurable_const)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j)
  exact ⟨hZ, measurable_pi_iff.2 hc, measurable_pi_iff.2 hy⟩

/-- A good start and a hit of the frozen state at node `k₀ + j` along a measurable probe on
`Ω × W` are measurable events. -/
private theorem improveStop_node_event (sc : Schedule) (H f : ℝ) (B : Finset (Site l))
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (hγ : 0 < γ) (g : GridNodes n)
    (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hguardm : ∀ k, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℝ) | p.2 ∈ guard p.1.1 k}) (j : ℕ) {W : Type*} [MeasurableSpace W]
    (ζ : GridSpace (Site l) n Ωs × W → Site l → ℂ) (hζ : ∀ z, Measurable fun q => ζ q z) :
    MeasurableSet {q : GridSpace (Site l) n Ωs × W | GoodStart sc
      (nodeState' H0 E γ g guard x k₀ z₀ q.1 j) H (gridTime g (k₀ + j)) f B (ζ q)} ∧
    MeasurableSet {q : GridSpace (Site l) n Ωs × W | Hit sc
      (nodeState' H0 E γ g guard x k₀ z₀ q.1 j) H (gridTime g (k₀ + j)) f B (ζ q)} := by
  let θ : GridSpace (Site l) n Ωs → {M : Matrix (Site l) (Site l) ℂ // RealSym M} :=
    fun ω => ⟨H0 ω, hsym ω⟩
  have hθm : Measurable[gridPast k₀] θ := hH0.subtype_mk
  have hθf : Measurable θ := hθm.mono (gridPast_le k₀) le_rfl
  have hZf := (improveStop_node_meas H0 E γ hγ g guard x k₀ z₀ hsym hH0 hz₀ hguardm j).1.mono
    (gridPast_le _) le_rfl
  exact improveStop_meas_event sc E γ H f (gridTime g (k₀ + j)) hγ B inferInstance
    (fun q : GridSpace (Site l) n Ωs × W => θ q.1)
    (fun q => (frozenSeq g γ (guard (H0 q.1)) x k₀ z₀ q.1 j).2) ζ
    (hθf.comp measurable_fst) (hZf.comp measurable_fst) hζ

/-- A good start and a hit of a fixed frozen state along a measurable probe are measurable. -/
private theorem improveStop_fixed_event (sc : Schedule) (H f : ℝ) (B : Finset (Site l))
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (hγ : 0 < γ) (g : GridNodes n)
    (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (hsym : ∀ ω, RealSym (H0 ω))
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) {W : Type*} [MeasurableSpace W]
    (ζ : W → Site l → ℂ) (hζ : ∀ z, Measurable fun w => ζ w z) :
    MeasurableSet {w : W | GoodStart sc
      (nodeState' H0 E γ g guard x k₀ z₀ ω j) H (gridTime g (k₀ + j)) f B (ζ w)} ∧
    MeasurableSet {w : W | Hit sc
      (nodeState' H0 E γ g guard x k₀ z₀ ω j) H (gridTime g (k₀ + j)) f B (ζ w)} :=
  improveStop_meas_event sc E γ H f (gridTime g (k₀ + j)) hγ B inferInstance
    (fun _ : W => (⟨H0 ω, hsym ω⟩ : {M : Matrix (Site l) (Site l) ℂ // RealSym M}))
    (fun _ => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2) ζ measurable_const
    measurable_const hζ

omit [NeZero l] in
/-- The probe `ξ` is measurable in the draws. -/
private theorem improveStop_probeXi_meas (m : ℝ) (y : Site l → ℝ) (N : ℕ) (z : Site l) :
    Measurable fun w : Fin N → Site l × ℂ => probeXi m y w z := by
  unfold probeXi
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton z)
  · exact measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))

/-- The modified probe along measurable masses and fields is measurable, jointly with the fixed
draws and for each fixed draw. -/
private theorem improveStop_Xi_meas2 (M : ℝ) (B : Finset (Site l)) (b₀ : Site l) (N : ℕ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (c y : Ω → Site l → ℝ) (hc : Measurable c)
    (hy : Measurable y) (z : Site l) :
    Measurable (fun q : Ω × (Fin N → ℝ × ℂ) => improve_Xi M B b₀ (c q.1) (y q.1) q.2 z) ∧
    ∀ w : Fin N → ℝ × ℂ, Measurable (fun ω => improve_Xi M B b₀ (c ω) (y ω) w z) := by
  have h0 := improveStop_Xi_meas M B b₀ N
  have h1 : Measurable fun q : Ω × (Fin N → ℝ × ℂ) => ((c q.1, y q.1), q.2) :=
    ((hc.comp measurable_fst).prodMk (hy.comp measurable_fst)).prodMk measurable_snd
  refine ⟨?_, fun w => ?_⟩
  · have h3 := measurable_pi_iff.1 (h0.comp h1) z
    simpa only [Function.comp_def] using h3
  · have h4 : Measurable fun ω : Ω => ((c ω, y ω), w) := (hc.prodMk hy).prodMk measurable_const
    have h3 := measurable_pi_iff.1 (h0.comp h4) z
    simpa only [Function.comp_def] using h3

/-- The label probabilities `π⁰ = c/c(B)` of positive masses form a probability vector supported
in `B`. -/
private theorem improveStop_pi0 (c : Site l → ℝ) (hc : ∀ b, 0 < c b) (B : Finset (Site l))
    (hB : B.Nonempty) :
    (∀ j, 0 ≤ pi0 c B j) ∧ ∑ j, pi0 c B j = 1 ∧ ∀ j ∉ B, pi0 c B j = 0 := by
  have hs : 0 < ∑ b ∈ B, c b := Finset.sum_pos (fun b _ => hc b) hB
  refine ⟨fun j => ?_, ?_, fun j hj => by simp [pi0, hj]⟩
  · unfold pi0
    split_ifs
    · exact div_nonneg (hc j).le hs.le
    · exact le_rfl
  · unfold pi0
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hs.ne']

/-- The law `ℙ₀` of a measurable set of draws is the fixed law of its preimage under the label
map. -/
private theorem improveStop_law_eq (c : Site l → ℝ) (hc : ∀ b, 0 < c b) (B : Finset (Site l))
    {b₀ : Site l} (hb₀ : b₀ ∈ B) (N : ℕ) (S : Set (Fin N → Site l × ℂ)) (hS : MeasurableSet S) :
    probeLaw0 c B N S = improve_nu N (improve_psi (pi0 c B) B b₀ ⁻¹' S) := by
  obtain ⟨h1, h2, h3⟩ := improveStop_pi0 c hc B ⟨b₀, hb₀⟩
  unfold probeLaw0
  rw [← improveStop_psi_map (pi0 c B) h1 h2 B h3 b₀ N,
    Measure.map_apply (improveStop_psi_meas' _ B b₀ N) hS]

/-- Where the probe read off the draws is nonzero, the modified probe is that probe. -/
private theorem improveStop_Xi_eq (m : ℝ) (B : Finset (Site l)) (b₀ : Site l) {N : ℕ}
    (c y : Site l → ℝ) (w : Fin N → ℝ × ℂ)
    (h : probeXi m y (improve_psi (pi0 c B) B b₀ w) ≠ 0) :
    improve_Xi m B b₀ c y w = probeXi m y (improve_psi (pi0 c B) B b₀ w) := by
  unfold improve_Xi
  simp only [h, ↓reduceIte]

/-- Restarting the frozen sequence at node `k₀ + d` from its value there, while it is alive,
shifts the frozen values and the frozen states by `d`. -/
private theorem improveStop_node_restart (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (g : GridNodes n) (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ))
    (x : ℝ) (k₀ d : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs)
    (halive : (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true) (j : ℕ) :
    frozenSeq g γ (guard (H0 ω)) x (k₀ + d)
        (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) ω j =
      frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (d + j) ∧
    nodeState' H0 E γ g guard x (k₀ + d)
        (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) ω j =
      nodeState' H0 E γ g guard x k₀ z₀ ω (d + j) := by
  have h := improveStop_restart g γ (guard (H0 ω)) x k₀ d z₀
    (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) ω rfl halive j
  refine ⟨h, ?_⟩
  unfold nodeState'
  rw [h, add_assoc]

end NodeMeas

section Main

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton improveStop_unif_prob
  improveStop_nu_prob

/-! ## The improvement with the stop-node items on a further event -/

/-- (7.25) and the improvement of §7.2.4 on the node grid, conditional on the past at the start
of a leg of length at most `1 + log V`, for a base `H₀(ω)` real symmetric and measurable for the
past at `k₀` and a jointly measurable guard family inside `respGuardSet' H₀ … 8`: the node items
hold on `A` at the nodes before `τ`, and at the stop node on the further event `ℰ`; outside
probability `(C V²(1 + k·span)²e^{−𝔪/L_max²} + V^{−D})P(A)` every local test is at most half its
bound at every node `≤ τ`. -/
theorem probe_improve' (q₀ KJ K60 KV KI CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hCB : 1 ≤ CB) (hC₀ : 5 < C₀) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ k : ℕ, 600 ≤ k →
      C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2) →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ D1 : ℝ, 2 < D1 ∧ ∃ Amin₀ γ₀ Cpoly : ℝ, 0 < γ₀ ∧ 0 < Cpoly ∧ ∀ Cin : ℝ,
    ∃ Ai₀ : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin →
      sc.k = k → sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ, 1 ≤ Ac →
      (∀ t t' : ℝ, t ≤ t' → t' - t ≤ D1 → sc.A t ≤ 2 * sc.A t') →
      ∀ AF D : ℝ, 0 ≤ AF → 0 < D →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ span : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (G : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (ℰ A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x → x ^ 2 ≤ Ng →
      gridTime g n - gridTime g k₀ ≤ span →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      Ai₀ ≤ sc.A (gridTime g k₀) → γ * sc.A (gridTime g k₀) ^ (2 * (2 + dExp)) ≤ γ₀ →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ ω k, guard (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q₀ KJ Ac KV KI ((l : ℝ) ^ 2) 8 g k) →
      (∀ k, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℝ) |
        p.2 ∈ guard p.1.1 k}) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, (∀ m ∈ sc.orders, sc.dw m (gridTime g k₀) ^ (4 * m) *
          (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
        (G 0).Comparable κm κp (1 / Real.sqrt (nodeState' H0 E γ g guard x k₀ z₀ ω 0).h) ∧
        InitCells sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) (gridTime g k₀) (G 0) Cin) →
      (∀ ω ∈ A, ∀ j < τ ω, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).1 = true ∧
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2 ∈ guard (H0 ω) (k₀ + j) ∧
        (nodeState' H0 E γ g guard x k₀ z₀ ω j).J 60 ≤ K60 ∧
        (∀ m ∈ sc.orders, sc.dw m (gridTime g (k₀ + j)) ^ (4 * m) *
          (nodeState' H0 E γ g guard x k₀ z₀ ω j).J (2 * m) ≤ 4) ∧
        (∀ S ∈ ({(nodeState' H0 E γ g guard x k₀ z₀ ω j).C,
            (nodeState' H0 E γ g guard x k₀ z₀ ω j).Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          ∀ y, wNorm 4 (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass (S *ᵥ y) ≤
            sc.A (gridTime g (k₀ + j)) ^ 2 *
              wNorm (4 / 3) (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass y) ∧
        ∀ B' : Finset (Site l), IsRect B' →
          (∀ b ∈ B', ∀ b' ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).rho b b' ≤ C₀) →
          ∑ b ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass b ≤ CB) →
      (∀ ω ∈ ℰ, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (τ ω)).1 = true ∧
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (τ ω)).2 ∈ guard (H0 ω) (k₀ + τ ω) ∧
        (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).J 60 ≤ K60 ∧
        (∀ m ∈ sc.orders, sc.dw m (gridTime g (k₀ + τ ω)) ^ (4 * m) *
          (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).J (2 * m) ≤ 4) ∧
        (∀ S ∈ ({(nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).C,
            (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          ∀ y, wNorm 4 (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).mass (S *ᵥ y) ≤
            sc.A (gridTime g (k₀ + τ ω)) ^ 2 *
              wNorm (4 / 3) (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).mass y) ∧
        ∀ B' : Finset (Site l), IsRect B' →
          (∀ b ∈ B', ∀ b' ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).rho b b' ≤ C₀) →
          ∑ b ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).mass b ≤ CB) →
      (∀ ω ∈ A, ∀ j < τ ω,
        (G j).Comparable κm κp (1 / Real.sqrt (nodeState' H0 E γ g guard x k₀ z₀ ω j).h) ∧
        MatrixBounds sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) (G j) ∧
        LocalTests sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) C₀ 1) →
      (∀ ω ∈ ℰ, (∀ j < τ ω,
          EtaBound sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) η₀) ∧
        ∀ j ≤ τ ω, ∀ j' ≤ j, gridTime g (k₀ + j) - gridTime g (k₀ + j') ≤ D1 → ∀ y,
          1 / 2 ≤ (nodeState' H0 E γ g guard x k₀ z₀ ω j).y y /
              (nodeState' H0 E γ g guard x k₀ z₀ ω j').y y ∧
            (nodeState' H0 E γ g guard x k₀ z₀ ω j).y y /
              (nodeState' H0 E γ g guard x k₀ z₀ ω j').y y ≤ 2) →
      (∀ ω (kf k : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool),
        (IsRect B ∨ ∃ b, B = {b}) → ζ ≠ 0 → ∀ Z ∈ guard (H0 ω) k,
        StepCaps (Y0Fun' (H0 ω) E γ H (gridTime g kf) B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF) ∧
        ∀ m ∈ sc.orders, ∀ c : ℝ, 0 < c → c ≤ max δ 1 →
          StepCaps (YmFun' (H0 ω) E γ (gridTime g kf) c m B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF)) →
      gridMeasure P (A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω,
          ¬ LocalTests sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀
            (1 / 2)}) ≤
        ENNReal.ofReal (Cpoly * ((l : ℝ) ^ 2) ^ 2 * (1 + k * span) ^ 2 *
            Real.exp (-(1 / γ) / (lamOp * sc.A (gridTime g k₀) ^ (2 + dExp)) ^ 2) +
          ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A := by
  classical
  obtain ⟨Dc, hDc, hcr1⟩ := probe_crossing' q₀ KJ K60 KV KI κm κp C₀ hq hKJ hκ
  obtain ⟨Dd, hDd, hdt1⟩ := probe_detect q₀ KJ K60 KV CB C₀ κm κp hq hKJ hCB hC₀ hκ
  refine ⟨max Dc Dd, lt_max_of_lt_left hDc, fun H hH => ?_⟩
  by_cases hK60 : K60 < 0
  · -- `K₆₀ < 0`: the node item `J₆₀ ≤ K₆₀` fails at node `0`, the event is empty
    refine ⟨1, le_rfl, fun k _ _ => ⟨fun _ => 1, fun _ => one_pos, fun δ lamOp _ _ _ =>
      ⟨3, by norm_num, 0, 1, 1, one_pos, one_pos, fun Cin => ⟨0, ?_⟩⟩⟩⟩
    intro sc Amin _ _ _ _ Ac _ _ AF D _ _
    refine ⟨0, ?_⟩
    intro l _ E γ span n Ωs _ P _ g Ng x k₀ z₀ H0 guard G τ ℰ A hγ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ hnode hstop _ _ _
    have hempty : A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω, ¬ LocalTests sc (nodeState' H0 E γ g guard x k₀ z₀ ω t)
        (gridTime g (k₀ + t)) C₀ (1 / 2)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hA, hE⟩, -⟩
      have h1 : (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J 60 ≤ K60 := by
        rcases Nat.eq_zero_or_pos (τ ω) with h | h
        · have h2 := (hstop ω hE).2.2.1
          rw [h] at h2
          exact h2
        · exact (hnode ω hA 0 h).2.2.1
      have h0 : 0 ≤ (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J 60 :=
        improveStop_J_nonneg (H0 ω) E γ hγ _ 60
      linarith
    rw [hempty, measure_empty]
    exact zero_le
  push Not at hK60
  have hHc : 10 ^ 14 * (1 + KJ + (1 + Dc ^ 2) * K60) ≤ H := by
    refine le_trans ?_ hH
    have : Dc ^ 2 ≤ (max Dc Dd) ^ 2 := pow_le_pow_left₀ hDc.le (le_max_left _ _) 2
    nlinarith
  have hHd : 10 ^ 14 * (1 + KJ + (1 + Dd ^ 2) * K60) ≤ H := by
    refine le_trans ?_ hH
    have : Dd ^ 2 ≤ (max Dc Dd) ^ 2 := pow_le_pow_left₀ hDd.le (le_max_right _ _) 2
    nlinarith
  obtain ⟨B₀, hB₀, hcr2⟩ := hcr1 H hHc
  refine ⟨B₀, hB₀, fun k hk hkc => ?_⟩
  obtain ⟨η₀, hη₀, hcr3⟩ := hcr2 k hk
  refine ⟨η₀, hη₀, fun δ lamOp hδ hl0 hl1 => ?_⟩
  obtain ⟨D1, hD1, Amd, hdt2⟩ := hdt1 H hHd k δ lamOp hk hδ hl0 hl1
  obtain ⟨Amc, γ₀, hγ₀, hcr4⟩ := hcr3 δ lamOp hδ hl0 hl1
  refine ⟨D1, hD1, max Amc Amd, γ₀, 1152, hγ₀, by norm_num, fun Cin => ?_⟩
  obtain ⟨Ai₀, hdt3⟩ := hdt2 Cin
  refine ⟨Ai₀, fun sc Amin hsc hsk hsl hAm Ac hAc hcomp AF D hAF hD => ?_⟩
  obtain ⟨N0c, hcr5⟩ := hcr4 sc Amin hsc hsk hsl (le_trans (le_max_left _ _) hAm) Ac hAc AF hAF
  have hdt4 := hdt3 sc Amin hsc hsk hsl (le_trans (le_max_right _ _) hAm)
  have hσ0 : 0 ≤ C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 := by
    have : 0 < C4 CB := by unfold C4; have := detect_C3_pos; positivity
    positivity
  obtain ⟨Ngr, hNgr1, hNgr⟩ := improveStop_grid (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2)
    (576 * (1 + k)) D hσ0 (by positivity)
  refine ⟨max (max N0c Ngr) (100 * k), ?_⟩
  intro l _ E γ span n Ωs _ P _ g Ng x k₀ z₀ H0 guard G τ ℰ A hγ hγ1 hN hlN hmesh hx1 htr hx2
    hspan hlogV hAi hthr hz₀ hH0 hsym hguard hguardm hτ hτn hAm hAit hnode0 hstop hpre hℰ hcaps
  -- the node items at every node `≤ τ` on `A ∩ ℰ`: before `τ` from `A`, at `τ` from `ℰ`
  have hnode : ∀ ω ∈ A, ω ∈ ℰ → ∀ j ≤ τ ω,
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).1 = true ∧
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2 ∈ guard (H0 ω) (k₀ + j) ∧
      (nodeState' H0 E γ g guard x k₀ z₀ ω j).J 60 ≤ K60 ∧
      (∀ m ∈ sc.orders, sc.dw m (gridTime g (k₀ + j)) ^ (4 * m) *
        (nodeState' H0 E γ g guard x k₀ z₀ ω j).J (2 * m) ≤ 4) ∧
      (∀ S ∈ ({(nodeState' H0 E γ g guard x k₀ z₀ ω j).C,
          (nodeState' H0 E γ g guard x k₀ z₀ ω j).Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        ∀ y, wNorm 4 (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass (S *ᵥ y) ≤
          sc.A (gridTime g (k₀ + j)) ^ 2 *
            wNorm (4 / 3) (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass y) ∧
      ∀ B' : Finset (Site l), IsRect B' →
        (∀ b ∈ B', ∀ b' ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).rho b b' ≤ C₀) →
        ∑ b ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass b ≤ CB := by
    intro ω hA hE j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact hnode0 ω hA j h
    · rw [h]
      exact hstop ω hE
  -- alive at a node `d ≤ τ` of a history in `A ∩ ℰ`, or at a node `d < τ` of a history in `A`
  have halive : ∀ ω ∈ A, ∀ d, d < τ ω → (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true :=
    fun ω hA d hd => (hnode0 ω hA d hd).1
  have hsg : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  rcases Set.eq_empty_or_nonempty (A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω, ¬ LocalTests sc
      (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀ (1 / 2)}) with hV0 | hV0
  · rw [hV0, measure_empty]
    exact zero_le
  obtain ⟨ω₀, ⟨hω₀A, hω₀E⟩, -⟩ := hV0
  have hk₀n : k₀ ≤ n := le_trans (Nat.le_add_right _ _) (hτn ω₀)
  -- the schedule
  obtain ⟨-, hord, -, -, -, -, -, hAanti, -, hAmin1, hAge, -, -⟩ := hsc
  have hA1 : ∀ s, 1 ≤ sc.A s := fun s => hAmin1.trans (hAge s)
  have hLdef : ∀ s, sc.Lfun s = lamOp * sc.A s ^ (2 + dExp) := fun s => by
    unfold Schedule.Lfun; rw [hsl]
  have hApow : ∀ s, 1 ≤ sc.A s ^ (2 + dExp) := fun s =>
    Real.one_le_rpow (hA1 s) (by unfold dExp; norm_num)
  have hLge : ∀ s, lamOp ≤ sc.Lfun s := fun s => by
    rw [hLdef]; nlinarith only [hApow s, hl0]
  have hLpos : ∀ s, 0 < sc.Lfun s := fun s => lt_of_lt_of_le hl0 (hLge s)
  have hLanti : ∀ s s', s ≤ s' → sc.Lfun s' ≤ sc.Lfun s := fun s s' h => by
    rw [hLdef, hLdef]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hA1 s'])
      (hAanti h) (by unfold dExp; norm_num)) hl0.le
  -- node times
  have hTm := improveStop_time_mono g
  have hTs := improveStop_time_strict g
  have hsp0 : 0 ≤ gridTime g n - gridTime g k₀ := sub_nonneg.2 (hTm hk₀n)
  have hspan0 : 0 ≤ span := hsp0.trans hspan
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hLiL : lamOp * sc.A (gridTime g k₀) ^ (2 + dExp) = sc.Lfun (gridTime g k₀) :=
    (hLdef _).symm
  rw [hLiL]
  by_cases hsmall : 1 / γ < sc.Lfun (gridTime g k₀) ^ 2
  · -- small `𝔪`: the bound exceeds `P(A)`
    have hge1 := improveStop_small (1 / γ) (sc.Lfun (gridTime g k₀)) ((l : ℝ) ^ 2) k span D
      (hLpos _) hsmall hV1 (by positivity) hspan0
    calc gridMeasure P (A ∩ ℰ ∩ _) ≤ gridMeasure P A := measure_mono fun ω h => h.1.1
      _ = 1 * gridMeasure P A := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (le_of_le_of_eq hge1 ?_)
        rw [neg_div]
  push Not at hsmall
  -- `𝔪 ≤ l` from the guard at node `0`
  have hml : 1 / γ ≤ l :=
    improveStop_m_le (H0 ω₀) E γ hγ _ _ (improveStop_time_nonneg g (k₀ + 0))
      (hguard ω₀ (k₀ + 0) (hnode ω₀ hω₀A hω₀E 0 (Nat.zero_le _)).2.1).2.1
  have hNg1 : 1 ≤ Ng := le_trans hV1 hlN
  have hNgk : 100 * (k : ℝ) ≤ Ng := le_trans (le_max_right _ _) hN
  have hlsq : (l : ℝ) ≤ Real.sqrt Ng := Real.le_sqrt_of_sq_le hlN
  -- the window grid
  obtain ⟨hsup0, hsup⟩ := improveStop_sup sc (show 1 ≤ k by omega) hord hsk
  obtain ⟨hMx, hrest, hΔ2⟩ := improveStop_consts k _ hk1 hsup0 hsup
  set Δ' : ℝ := Real.log 2 / (16 * k) with hΔ'
  set μm : ℝ := 1 / (100 * k) with hμm
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk1
  have hΔpos : 0 < Δ' := by have := Real.log_two_gt_d9; positivity
  have hμpos : 0 < μm := by positivity
  have hstep : ∀ u, gridTime g (u + 1) - gridTime g u ≤ μm := by
    intro u
    refine (improveStop_time_step g u).trans (max_le ?_ hμpos.le)
    have h2 : Ng ^ (-(2 * AF + 10)) ≤ Ng ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith only [hAF])
    have h3 : Ng ^ (-(1 : ℝ)) ≤ μm := by
      rw [Real.rpow_neg_one, hμm, one_div]
      exact inv_anti₀ (by positivity) hNgk
    exact (hmesh.trans h2).trans h3
  obtain ⟨kfW, aW, hWr, hWu⟩ := improveStop_window (gridTime g) n k₀ hk₀n hTm hTs μm Δ' D1 hstep
    hΔpos (by linarith only [hΔ2, hD1])
  -- the cover by windows and rectangles
  set R := ⌈(gridTime g n - gridTime g k₀) / Δ'⌉₊ with hR
  set Vp : ℕ → Finset (Site l) → Set (GridSpace (Site l) n Ωs) := fun r B => A ∩ ℰ ∩
    {ω | ∃ t ≤ τ ω, ⌈(gridTime g (k₀ + t) - gridTime g k₀) / Δ'⌉₊ = r ∧
      improve_viol sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀ B}
    with hVp
  have hcover : A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω, ¬ LocalTests sc
      (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀ (1 / 2)} ⊆
      ⋃ r ∈ Finset.range (R + 1), ⋃ B ∈ improve_rects l, Vp r B := by
    rintro ω ⟨⟨hA, hE⟩, t, ht, hLT⟩
    have hgt := hguard ω (k₀ + t) (hnode ω hA hE t ht).2.1
    obtain ⟨-, -, hcpos⟩ := improveStop_posRoot (hsym ω) hγ hgt.1
    obtain ⟨B, hB⟩ := improveStop_viol_of sc _ _ C₀ hcpos (lt_of_lt_of_le one_pos (hA1 _)) hLT
    simp only [Set.mem_iUnion]
    refine ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), B, improveStop_rects_mem hB.1,
      ⟨hA, hE⟩, t, ht, rfl, hB⟩
    refine Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right (hTm ?_) _) hΔpos.le)
    exact le_trans (Nat.add_le_add_left ht k₀) (hτn ω)
  -- the bound per window and rectangle
  set piece : ℕ → ℝ := fun r => Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * (1 / γ) /
      sc.Lfun (gridTime g (kfW r)) ^ 2) * (48 * (1 + k * (gridTime g (kfW r) -
        gridTime g (aW r))) * Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 *
          sc.Lfun (gridTime g (aW r)) ^ 2)) + 12 * (2 * Real.exp (-Ng / 2))) with hpiece_def
  have hpiece : ∀ r ∈ Finset.range (R + 1), ∀ B ∈ improve_rects l,
      gridMeasure P (Vp r B) ≤ ENNReal.ofReal (piece r) * gridMeasure P A := by
    intro r _ B _
    rcases Set.eq_empty_or_nonempty (Vp r B) with hVe | ⟨ω₁, hω₁⟩
    · rw [hVe, measure_empty]
      exact zero_le
    obtain ⟨⟨hA₁, -⟩, t₁, ht₁, hr₁, hviol₁⟩ := hω₁
    have hBR : IsRect B := hviol₁.1
    obtain ⟨b₀, hb₀⟩ := improveStop_rect_nonempty hBR
    obtain ⟨hka, hakf, hkfn, hfa⟩ := hWr r
    obtain ⟨d, had⟩ : ∃ d, aW r = k₀ + d := ⟨aW r - k₀, by omega⟩
    obtain ⟨kf, hkf⟩ : ∃ kf, kfW r = kf := ⟨_, rfl⟩
    rw [had, hkf] at hakf hfa
    rw [hkf] at hkfn
    -- the window facts at a node of the window
    have hwin : ∀ t, k₀ + t ≤ n → ⌈(gridTime g (k₀ + t) - gridTime g k₀) / Δ'⌉₊ = r →
        k₀ + t ≤ kf ∧ gridTime g kf - gridTime g (k₀ + t) ≤ Δ' + μm ∧ d ≤ t ∧
        (d = 0 ∨ D1 - Δ' - 2 * μm ≤ gridTime g (k₀ + t) - gridTime g (k₀ + d)) := by
      intro t htn ht
      obtain ⟨h1, h2, h3, h4⟩ := hWu (k₀ + t) (Nat.le_add_right _ _) htn
      simp only [ht, hkf, had] at h1 h2 h3 h4
      refine ⟨h1, h2, by omega, ?_⟩
      rcases h4 with h | h
      · left; omega
      · right; exact h
    obtain ⟨hk1t, -, -, -⟩ := hwin t₁ (le_trans (Nat.add_le_add_left ht₁ k₀) (hτn ω₁)) hr₁
    have hLm : sc.Lfun (gridTime g kf) ^ 2 ≤ 1 / γ := by
      have h1 := hLanti _ _ (hTm (show k₀ ≤ kf by omega))
      have h2 := hLpos (gridTime g kf)
      nlinarith
    -- the fixed law and the history-dependent probe
    obtain ⟨Nd, hNd⟩ : ∃ N : ℕ, N = ⌈16 * CB ^ 2 * (1 / γ) *
      (512 * H ^ (1 / 4 : ℝ) / sc.Lfun (gridTime g kf)) ^ 2⌉₊ := ⟨_, rfl⟩
    obtain ⟨-, hcm, hym⟩ := improveStop_node_meas H0 E γ hγ g guard x k₀ z₀ hsym hH0 hz₀ hguardm d
    set ξt : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) → Site l → ℂ := fun q =>
      improve_Xi (1 / γ) B b₀ (nodeState' H0 E γ g guard x k₀ z₀ q.1 d).mass
        (nodeState' H0 E γ g guard x k₀ z₀ q.1 d).y q.2 with hξt
    have hξw : ∀ w : Fin Nd → ℝ × ℂ, ∀ z,
        Measurable[gridPast (k₀ + d)] fun ω => ξt (ω, w) z := fun w z =>
      (improveStop_Xi_meas2 (mΩ := gridPast (k₀ + d)) (1 / γ) B b₀ Nd _ _ hcm hym z).2 w
    have hξf : ∀ z, Measurable fun q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) => ξt q z :=
      fun z => (improveStop_Xi_meas2 (1 / γ) B b₀ Nd _ _ (hcm.mono (gridPast_le _) le_rfl)
        (hym.mono (gridPast_le _) le_rfl) z).1
    -- the event `ℋ` of a good start at the restart and a hit in the window
    set ℋ : Set (GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ)) := {q | d ≤ τ q.1 ∧ q.1 ∈ A ∧
      GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ q.1 d) H (gridTime g (k₀ + d))
        (gridTime g kf) B (ξt q) ∧
      ∃ t', t' ≤ kf - (k₀ + d) ∧ d + t' ≤ τ q.1 ∧
        Hit sc (nodeState' H0 E γ g guard x k₀ z₀ q.1 (d + t')) H (gridTime g (k₀ + (d + t')))
          (gridTime g kf) B (ξt q)} with hℋdef
    have hℋm : MeasurableSet ℋ := by
      have h1 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) | d ≤ τ q.1} :=
        measurable_fst (gridPast_le _ _ (improveStop_tau_ge k₀ τ hτ d))
      have h2 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) | q.1 ∈ A} :=
        measurable_fst (gridPast_le _ _ hAm)
      have h3 := (improveStop_node_event sc H (gridTime g kf) B H0 E γ hγ g guard x k₀ z₀ hsym hH0
        hz₀ hguardm d ξt hξf).1
      refine measurableSet_setOfPred.2 (Measurable.and (measurableSet_setOfPred.1 h1)
        (Measurable.and (measurableSet_setOfPred.1 h2) (Measurable.and
          (measurableSet_setOfPred.1 h3) (Measurable.exists fun t' => ?_))))
      refine Measurable.and measurable_const (Measurable.and ?_ ?_)
      · exact measurableSet_setOfPred.1
          (measurable_fst (gridPast_le _ _ (improveStop_tau_ge k₀ τ hτ (d + t'))))
      · exact measurableSet_setOfPred.1 (improveStop_node_event sc H (gridTime g kf) B H0 E γ hγ g
          guard x k₀ z₀ hsym hH0 hz₀ hguardm (d + t') ξt hξf).2
    -- the lower bound of (7.24) at every violating trajectory
    have hV : ∀ ω ∈ Vp r B, ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 *
        (1 / γ) / sc.Lfun (gridTime g kf) ^ 2))) ≤ improve_nu Nd {w | (ω, w) ∈ ℋ} := by
      rintro ω ⟨⟨hA, hE⟩, t, ht, hrt, hv⟩
      have htn : k₀ + t ≤ n := le_trans (Nat.add_le_add_left ht k₀) (hτn ω)
      obtain ⟨hukf, hu2, hdt, hu4⟩ := hwin t htn hrt
      have hdτ : d ≤ τ ω := hdt.trans ht
      have hna := hnode ω hA hE d hdτ
      have hns := hnode ω hA hE t ht
      have hga := hguard ω (k₀ + d) hna.2.1
      have hgs := hguard ω (k₀ + t) hns.2.1
      obtain ⟨hνa, hGa, hca⟩ := improveStop_posRoot (hsym ω) hγ hga.1
      obtain ⟨hνs, hGs, -⟩ := improveStop_posRoot (hsym ω) hγ hgs.1
      have hTad : gridTime g (k₀ + d) ≤ gridTime g (k₀ + t) := hTm (by omega)
      have hTtf : gridTime g (k₀ + t) ≤ gridTime g kf := hTm hukf
      have hTka : gridTime g k₀ ≤ gridTime g (k₀ + d) := hTm (by omega)
      have hTkf : gridTime g (k₀ + d) ≤ gridTime g kf := hTad.trans hTtf
      have hD1s : gridTime g (k₀ + t) - gridTime g (k₀ + d) ≤ D1 := by linarith
      have hdlt : 0 < d → d < τ ω := by
        intro hd
        rcases hu4 with h | h
        · omega
        · have hk1' : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk1
          have hdt' : d < t := by
            by_contra hc
            push Not at hc
            have := hTm (show k₀ + t ≤ k₀ + d by omega)
            linarith
          omega
      have hdet := hdt4 l (respHam' (H0 ω) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2)
        (respHam' (H0 ω) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2) E (gridTime g k₀)
        (gridTime g (k₀ + d)) (gridTime g (k₀ + t)) (gridTime g kf)
        (nodeState' H0 E γ g guard x k₀ z₀ ω d) (nodeState' H0 E γ g guard x k₀ z₀ ω t) B (G 0)
        hAi (improveStop_herm (hsym ω) _) (improveStop_herm (hsym ω) _)
        (improveStop_real (hsym ω) _)
        (improveStop_real (hsym ω) _)
        (by change 0 < remVar γ (gridTime g (k₀ + d)); unfold remVar; positivity)
        (by
          change remVar γ (gridTime g (k₀ + t)) = remVar γ (gridTime g (k₀ + d)) *
            Real.exp (-(gridTime g (k₀ + t) - gridTime g (k₀ + d)))
          unfold remVar
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring)
        (by change (0 : ℝ) < 1 / γ; positivity) rfl hLm hνa hGa hνs hGs hga.2.1.1 hgs.2.1.1
        hga.2.1.2.1 hgs.2.1.2.1 hna.2.2.1 hns.2.2.1 hna.2.2.2.1 hns.2.2.2.1 hTka hTad hD1s
        (by
          rcases hu4 with h | h
          · left; rw [h, add_zero]
          · right; linarith)
        (by linarith) hTtf (hcomp _ _ hTkf hfa)
        ⟨hcomp _ _ hTad hD1s, fun y => (hℰ ω hE).2 t ht d hdt hD1s y⟩ hv.1 hv.2.1
        hns.2.2.2.2.2
        (fun h => (hpre ω hA d (hdlt (Nat.pos_of_ne_zero fun h0 => by
          rw [h0, add_zero] at h; exact lt_irrefl _ h))).2.2)
        hna.2.2.2.2.1 hns.2.2.2.2.1
        (fun h => by
          have hd0 : d = 0 := by
            by_contra hd
            exact absurd h (ne_of_gt (hTs k₀ (k₀ + d) (by omega) (by omega)))
          rw [hd0]
          exact hAit ω hA)
        hv.2.2
      have hm : (nodeState' H0 E γ g guard x k₀ z₀ ω d).m = 1 / γ := rfl
      rw [hm, ← hNd] at hdet
      have hSm : MeasurableSet {w : Fin Nd → Site l × ℂ | GoodStart sc
          (nodeState' H0 E γ g guard x k₀ z₀ ω d) H (gridTime g (k₀ + d)) (gridTime g kf) B
            (probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y w) ∧
          Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
            (gridTime g kf) B (probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y w)} :=
        (improveStop_fixed_event sc H (gridTime g kf) B H0 E γ hγ g guard x k₀ z₀ hsym ω d _
          (improveStop_probeXi_meas _ _ Nd)).1.inter
        (improveStop_fixed_event sc H (gridTime g kf) B H0 E γ hγ g guard x k₀ z₀ hsym ω t _
          (improveStop_probeXi_meas _ _ Nd)).2
      rw [improveStop_law_eq (nodeState' H0 E γ g guard x k₀ z₀ ω d).mass hca B hb₀ Nd _ hSm]
        at hdet
      refine hdet.trans (measure_mono ?_)
      rintro w ⟨hgs', hhit⟩
      have hne : probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y
          (improve_psi (pi0 (nodeState' H0 E γ g guard x k₀ z₀ ω d).mass B) B b₀ w) ≠ 0 :=
        fun h0 => improveStop_not_hit_zero sc _ H _ _ B (h0 ▸ hhit)
      have hξ : ξt (ω, w) = probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y
          (improve_psi (pi0 (nodeState' H0 E γ g guard x k₀ z₀ ω d).mass B) B b₀ w) :=
        improveStop_Xi_eq _ B b₀ _ _ w hne
      simp only [hℋdef, Set.mem_ofPred_eq]
      rw [hξ]
      refine ⟨hdτ, hA, hgs', t - d, by omega, by omega, ?_⟩
      rw [show d + (t - d) = t by omega]
      exact hhit
    -- the crossing bound (7.4) at every fixed draw, restarted at `k₀ + d`
    have hb : ∀ w : Fin Nd → ℝ × ℂ, gridMeasure P (ℰ ∩ {ω | (ω, w) ∈ ℋ}) ≤
        ENNReal.ofReal (48 * (1 + k * (gridTime g kf - gridTime g (k₀ + d))) *
          Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * sc.Lfun (gridTime g (k₀ + d)) ^ 2)) +
          12 * (2 * Real.exp (-Ng / 2))) * gridMeasure P A := by
      intro w
      set A' : Set (GridSpace (Site l) n Ωs) := A ∩ {ω | d ≤ τ ω} with hA'
      have hrs : ∀ ω, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true → ∀ j, _ :=
        fun ω h j => improveStop_node_restart H0 E γ g guard x k₀ d z₀ ω h j
      have hspan' : gridTime g kf - gridTime g (k₀ + d) ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
        have h1 := hTm hkfn
        have h2 := hTm (show k₀ ≤ k₀ + d by omega)
        linarith
      have hthr' : γ * sc.A (gridTime g (k₀ + d)) ^ (2 * (2 + dExp)) ≤ γ₀ := by
        refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (by linarith only [hA1 (gridTime g (k₀ + d))])
          (hAanti (hTm (show k₀ ≤ k₀ + d by omega))) (by unfold dExp; norm_num)) hγ.le) hthr
      have hdiam : ∀ a ∈ B, ∀ b ∈ B,
          (torusDist a b : ℝ) ≤ C₀ * (1 / γ) * Real.exp (gridTime g kf / 2) :=
        fun a ha b hb => improveStop_dist_le (H0 ω₁) E γ C₀ _ _ hγ _ a b (hviol₁.2.1 a ha b hb)
          (hTm hk1t)
      have hτm : ∀ j, MeasurableSet[gridPast (k₀ + d + j)]
          {ω : GridSpace (Site l) n Ωs | min (τ ω - d) (kf - (k₀ + d)) ≤ j} := by
        intro j
        have e : {ω : GridSpace (Site l) n Ωs | min (τ ω - d) (kf - (k₀ + d)) ≤ j} =
            {ω | τ ω ≤ d + j} ∪ {_ω | kf - (k₀ + d) ≤ j} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_union, min_le_iff]
          constructor <;> intro h <;> omega
        rw [e, add_assoc]
        refine (hτ (d + j)).union ?_
        by_cases hK : kf - (k₀ + d) ≤ j
        · simp only [hK, Set.ofPred_true]
          exact @MeasurableSet.univ _ (gridPast (k₀ + (d + j)))
        · simp only [hK, Set.ofPred_false]
          exact @MeasurableSet.empty _ (gridPast (k₀ + (d + j)))
      have hAm' : MeasurableSet[gridPast (k₀ + d)] A' :=
        (gridPast_mono (Nat.le_add_right _ _) _ hAm).inter (improveStop_tau_ge k₀ τ hτ d)
      have hcr := hcr5 l E γ n Ωs P g Ng x (k₀ + d) kf
        (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) H0 (fun ω => ξt (ω, w)) B guard
        (fun j => G (d + j)) (fun ω => min (τ ω - d) (kf - (k₀ + d))) (ℰ ∩ A') A' hγ hγ1
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) hlN hmesh hx1 htr hx2
        (by omega) hkfn hspan' hthr'
        (improveStop_node_meas H0 E γ hγ g guard x k₀ z₀ hsym hH0 hz₀ hguardm d).1
        (hH0.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hsym (hξw w)
        (fun ω => improveStop_Xi_ne _ _ _ _ _ _)
        (fun ω a ha => improveStop_Xi_supp _ B hb₀ _ _ _ a ha)
        ⟨b₀, hb₀⟩ hdiam hguard hguardm hτm (fun ω => by omega) hAm'
        (fun ω hω j hj => by
          have h2' : d ≤ τ ω := hω.2
          have hjτ : d + j < τ ω := by omega
          obtain ⟨hf, hs⟩ := hrs ω (halive ω hω.1 d (by omega)) j
          have h1 := hnode0 ω hω.1 (d + j) hjτ
          have h2 := hpre ω hω.1 (d + j) hjτ
          rw [hf, hs, add_assoc]
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1⟩)
        (fun ω hω j hj => by
          have h2' : d ≤ τ ω := hω.2.2
          obtain ⟨-, hs⟩ := hrs ω (halive ω hω.2.1 d (by omega)) j
          rw [hs, add_assoc]
          exact (hℰ ω hω.1).1 (d + j) (by omega))
        (fun ω k' ζ o hζ Z hZ => hcaps ω kf k' B ζ o (Or.inl hBR) hζ Z hZ)
      refine le_trans (measure_mono ?_) (hcr.trans (mul_le_mul' le_rfl
        (measure_mono Set.inter_subset_left)))
      rintro ω ⟨hE, hω⟩
      simp only [hℋdef, Set.mem_ofPred_eq] at hω
      obtain ⟨hdτ, hA, hgs, t', ht'1, ht'2, hhit⟩ := hω
      have hA'ω : ω ∈ A' := ⟨hA, hdτ⟩
      have hal : (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true :=
        (hnode ω hA hE d hdτ).1
      obtain ⟨-, h0⟩ := hrs ω hal 0
      obtain ⟨-, ht⟩ := hrs ω hal t'
      refine ⟨⟨hA'ω, hE, hA'ω⟩, ?_, t', le_min (by omega) ht'1, ?_⟩
      · rw [h0, add_zero]
        exact hgs
      · rw [ht, add_assoc]
        exact hhit
    -- the Fubini step
    have hp0 : ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 *
        (1 / γ) / sc.Lfun (gridTime g kf) ^ 2))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hfub := improveStop_fubini (gridMeasure P) (improve_nu Nd) (Vp r B) ℰ (fun ω h => h.1.2) ℋ
      hℋm _ _ hp0 ENNReal.ofReal_ne_top hV hb
    have hpr : piece r = Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * (1 / γ) /
        sc.Lfun (gridTime g kf) ^ 2) * (48 * (1 + k * (gridTime g kf - gridTime g (k₀ + d))) *
          Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * sc.Lfun (gridTime g (k₀ + d)) ^ 2)) +
          12 * (2 * Real.exp (-Ng / 2))) := by
      rw [hpiece_def]
      simp only [had, hkf]
    rw [hpr]
    refine hfub.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  -- the real bound on each piece
  have hC4 : 0 < C4 CB := by unfold C4; have := detect_C3_pos; positivity
  have hpiece_le : ∀ r, piece r ≤ 48 * (1 + k * span) *
      Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) +
      24 * Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 * Real.sqrt Ng - Ng / 2) := by
    intro r
    obtain ⟨hka, hakf, hkfn, hfa⟩ := hWr r
    have hAaf : sc.A (gridTime g (aW r)) ≤ 2 * sc.A (gridTime g (kfW r)) :=
      hcomp _ _ (hTm hakf) hfa
    have h64 : sc.Lfun (gridTime g (aW r)) ^ 2 ≤ 64 * sc.Lfun (gridTime g (kfW r)) ^ 2 := by
      rw [hLdef, hLdef]
      exact improveStop_L64 lamOp _ _ hl0 (lt_of_lt_of_le one_pos (hA1 _))
        (le_trans zero_le_one (hA1 _)) hAaf
    have hTd : gridTime g (kfW r) - gridTime g (aW r) ≤ span := by
      have h1 := hTm hkfn
      have h2 := hTm hka
      linarith only [h1, h2, hspan]
    exact improveStop_piece_le (C4 CB) (512 * H ^ (1 / 4 : ℝ)) (1 / γ) k B₀
      (sc.Lfun (gridTime g (aW r))) (sc.Lfun (gridTime g (kfW r))) (sc.Lfun (gridTime g k₀))
      lamOp _ span Ng hC4.le hB₀ (by positivity) hl0 (hLge _)
      (hLanti _ _ (hTm (le_trans hka hakf))) (hLpos _) h64 hkpos.le hkc
      (sub_nonneg.2 (hTm hakf)) hTd (hml.trans hlsq)
  -- summing over the windows and the rectangles
  have hpiece0 : ∀ r, 0 ≤ piece r := fun r => by
    obtain ⟨hka, hakf, -, -⟩ := hWr r
    have : 0 ≤ gridTime g (kfW r) - gridTime g (aW r) := sub_nonneg.2 (hTm hakf)
    simp only [hpiece_def]; positivity
  have hsum : ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, piece r ≤
      1152 * ((l : ℝ) ^ 2) ^ 2 * (1 + k * span) ^ 2 *
        Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) + ((l : ℝ) ^ 2) ^ (-D) := by
    have h1 : ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, piece r ≤
        ((R + 1 : ℕ) : ℝ) * ((improve_rects l).card * (48 * (1 + k * span) *
          Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) + 24 *
            Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 * Real.sqrt Ng -
              Ng / 2))) := by
      calc _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l,
            (48 * (1 + k * span) * Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) +
              24 * Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 *
                Real.sqrt Ng - Ng / 2)) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun B _ => hpiece_le r
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact h1.trans (improveStop_total k ((l : ℝ) ^ 2) span
      (gridTime g n - gridTime g k₀) _ _ Ng D _ _ hkpos.le hV1 hsp0 hspan hlogV
      (improveStop_nwin k _ hk1 hsp0) (Nat.cast_nonneg _) improveStop_rects_card
      (Real.exp_pos _).le hlN hD
      (hNgr Ng (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)))
  calc gridMeasure P (A ∩ ℰ ∩ _) ≤ gridMeasure P
        (⋃ r ∈ Finset.range (R + 1), ⋃ B ∈ improve_rects l, Vp r B) := measure_mono hcover
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, gridMeasure P (Vp r B) :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun r _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l,
          ENNReal.ofReal (piece r) * gridMeasure P A :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun B hB => hpiece r hr B hB
    _ = ENNReal.ofReal (∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, piece r) *
          gridMeasure P A := by
        rw [ENNReal.ofReal_sum_of_nonneg fun r _ => Finset.sum_nonneg fun B _ => hpiece0 r,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun B _ => hpiece0 r, Finset.sum_mul]
    _ ≤ _ := by
        gcongr

end Main

section Main

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton improveStop_unif_prob
  improveStop_nu_prob

/-- (7.25) and the improvement of §7.2.4 as in `probe_improve'`, with `N₀` chosen after `𝒜`,
`A_F`, `D` and before the schedule, which enters only through `Valid δ A_min`, `k`, `λ_op` and
the `D₁`-doubling of `A`. -/
theorem probe_improve'' (q₀ KJ K60 KV KI CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hCB : 1 ≤ CB) (hC₀ : 5 < C₀) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ k : ℕ, 600 ≤ k →
      C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2) →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ D1 : ℝ, 2 < D1 ∧ ∃ Amin₀ γ₀ Cpoly : ℝ, 0 < γ₀ ∧ 0 < Cpoly ∧ ∀ Cin : ℝ,
    ∃ Ai₀ : ℝ, ∀ Ac : ℝ, 1 ≤ Ac → ∀ AF D : ℝ, 0 ≤ AF → 0 < D →
    ∃ N0 : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin →
      sc.k = k → sc.lamOp = lamOp → Amin₀ ≤ Amin →
      (∀ t t' : ℝ, t ≤ t' → t' - t ≤ D1 → sc.A t ≤ 2 * sc.A t') →
      ∀ (l : ℕ) [NeZero l] (E γ span : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (G : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (ℰ A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x → x ^ 2 ≤ Ng →
      gridTime g n - gridTime g k₀ ≤ span →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      Ai₀ ≤ sc.A (gridTime g k₀) → γ * sc.A (gridTime g k₀) ^ (2 * (2 + dExp)) ≤ γ₀ →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ ω k, guard (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q₀ KJ Ac KV KI ((l : ℝ) ^ 2) 8 g k) →
      (∀ k, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℝ) |
        p.2 ∈ guard p.1.1 k}) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, (∀ m ∈ sc.orders, sc.dw m (gridTime g k₀) ^ (4 * m) *
          (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
        (G 0).Comparable κm κp (1 / Real.sqrt (nodeState' H0 E γ g guard x k₀ z₀ ω 0).h) ∧
        InitCells sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) (gridTime g k₀) (G 0) Cin) →
      (∀ ω ∈ A, ∀ j < τ ω, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).1 = true ∧
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2 ∈ guard (H0 ω) (k₀ + j) ∧
        (nodeState' H0 E γ g guard x k₀ z₀ ω j).J 60 ≤ K60 ∧
        (∀ m ∈ sc.orders, sc.dw m (gridTime g (k₀ + j)) ^ (4 * m) *
          (nodeState' H0 E γ g guard x k₀ z₀ ω j).J (2 * m) ≤ 4) ∧
        (∀ S ∈ ({(nodeState' H0 E γ g guard x k₀ z₀ ω j).C,
            (nodeState' H0 E γ g guard x k₀ z₀ ω j).Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          ∀ y, wNorm 4 (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass (S *ᵥ y) ≤
            sc.A (gridTime g (k₀ + j)) ^ 2 *
              wNorm (4 / 3) (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass y) ∧
        ∀ B' : Finset (Site l), IsRect B' →
          (∀ b ∈ B', ∀ b' ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).rho b b' ≤ C₀) →
          ∑ b ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass b ≤ CB) →
      (∀ ω ∈ ℰ, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (τ ω)).1 = true ∧
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (τ ω)).2 ∈ guard (H0 ω) (k₀ + τ ω) ∧
        (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).J 60 ≤ K60 ∧
        (∀ m ∈ sc.orders, sc.dw m (gridTime g (k₀ + τ ω)) ^ (4 * m) *
          (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).J (2 * m) ≤ 4) ∧
        (∀ S ∈ ({(nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).C,
            (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          ∀ y, wNorm 4 (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).mass (S *ᵥ y) ≤
            sc.A (gridTime g (k₀ + τ ω)) ^ 2 *
              wNorm (4 / 3) (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).mass y) ∧
        ∀ B' : Finset (Site l), IsRect B' →
          (∀ b ∈ B', ∀ b' ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).rho b b' ≤ C₀) →
          ∑ b ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω (τ ω)).mass b ≤ CB) →
      (∀ ω ∈ A, ∀ j < τ ω,
        (G j).Comparable κm κp (1 / Real.sqrt (nodeState' H0 E γ g guard x k₀ z₀ ω j).h) ∧
        MatrixBounds sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) (G j) ∧
        LocalTests sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) C₀ 1) →
      (∀ ω ∈ ℰ, (∀ j < τ ω,
          EtaBound sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) η₀) ∧
        ∀ j ≤ τ ω, ∀ j' ≤ j, gridTime g (k₀ + j) - gridTime g (k₀ + j') ≤ D1 → ∀ y,
          1 / 2 ≤ (nodeState' H0 E γ g guard x k₀ z₀ ω j).y y /
              (nodeState' H0 E γ g guard x k₀ z₀ ω j').y y ∧
            (nodeState' H0 E γ g guard x k₀ z₀ ω j).y y /
              (nodeState' H0 E γ g guard x k₀ z₀ ω j').y y ≤ 2) →
      (∀ ω (kf k : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool),
        (IsRect B ∨ ∃ b, B = {b}) → ζ ≠ 0 → ∀ Z ∈ guard (H0 ω) k,
        StepCaps (Y0Fun' (H0 ω) E γ H (gridTime g kf) B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF) ∧
        ∀ m ∈ sc.orders, ∀ c : ℝ, 0 < c → c ≤ max δ 1 →
          StepCaps (YmFun' (H0 ω) E γ (gridTime g kf) c m B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF)) →
      gridMeasure P (A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω,
          ¬ LocalTests sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀
            (1 / 2)}) ≤
        ENNReal.ofReal (Cpoly * ((l : ℝ) ^ 2) ^ 2 * (1 + k * span) ^ 2 *
            Real.exp (-(1 / γ) / (lamOp * sc.A (gridTime g k₀) ^ (2 + dExp)) ^ 2) +
          ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A := by
  classical
  obtain ⟨Dc, hDc, hcr1⟩ := probe_crossing'' q₀ KJ K60 KV KI κm κp C₀ hq hKJ hκ
  obtain ⟨Dd, hDd, hdt1⟩ := probe_detect q₀ KJ K60 KV CB C₀ κm κp hq hKJ hCB hC₀ hκ
  refine ⟨max Dc Dd, lt_max_of_lt_left hDc, fun H hH => ?_⟩
  by_cases hK60 : K60 < 0
  · -- `K₆₀ < 0`: the node item `J₆₀ ≤ K₆₀` fails at node `0`, the event is empty
    refine ⟨1, le_rfl, fun k _ _ => ⟨fun _ => 1, fun _ => one_pos, fun δ lamOp _ _ _ =>
      ⟨3, by norm_num, 0, 1, 1, one_pos, one_pos, fun Cin => ⟨0, ?_⟩⟩⟩⟩
    intro Ac _ AF D _ _
    refine ⟨0, ?_⟩
    intro sc Amin _ _ _ _ _ l _ E γ span n Ωs _ P _ g Ng x k₀ z₀ H0 guard G τ ℰ A hγ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ hnode hstop _ _ _
    have hempty : A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω, ¬ LocalTests sc (nodeState' H0 E γ g guard x k₀ z₀ ω t)
        (gridTime g (k₀ + t)) C₀ (1 / 2)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hA, hE⟩, -⟩
      have h1 : (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J 60 ≤ K60 := by
        rcases Nat.eq_zero_or_pos (τ ω) with h | h
        · have h2 := (hstop ω hE).2.2.1
          rw [h] at h2
          exact h2
        · exact (hnode ω hA 0 h).2.2.1
      have h0 : 0 ≤ (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J 60 :=
        improveStop_J_nonneg (H0 ω) E γ hγ _ 60
      linarith
    rw [hempty, measure_empty]
    exact zero_le
  push Not at hK60
  have hHc : 10 ^ 14 * (1 + KJ + (1 + Dc ^ 2) * K60) ≤ H := by
    refine le_trans ?_ hH
    have : Dc ^ 2 ≤ (max Dc Dd) ^ 2 := pow_le_pow_left₀ hDc.le (le_max_left _ _) 2
    nlinarith
  have hHd : 10 ^ 14 * (1 + KJ + (1 + Dd ^ 2) * K60) ≤ H := by
    refine le_trans ?_ hH
    have : Dd ^ 2 ≤ (max Dc Dd) ^ 2 := pow_le_pow_left₀ hDd.le (le_max_right _ _) 2
    nlinarith
  obtain ⟨B₀, hB₀, hcr2⟩ := hcr1 H hHc
  refine ⟨B₀, hB₀, fun k hk hkc => ?_⟩
  obtain ⟨η₀, hη₀, hcr3⟩ := hcr2 k hk
  refine ⟨η₀, hη₀, fun δ lamOp hδ hl0 hl1 => ?_⟩
  obtain ⟨D1, hD1, Amd, hdt2⟩ := hdt1 H hHd k δ lamOp hk hδ hl0 hl1
  obtain ⟨Amc, γ₀, hγ₀, hcr4⟩ := hcr3 δ lamOp hδ hl0 hl1
  refine ⟨D1, hD1, max Amc Amd, γ₀, 1152, hγ₀, by norm_num, fun Cin => ?_⟩
  obtain ⟨Ai₀, hdt3⟩ := hdt2 Cin
  refine ⟨Ai₀, fun Ac hAc AF D hAF hD => ?_⟩
  obtain ⟨N0c, hcr5'⟩ := hcr4 Ac hAc AF hAF
  have hσ0 : 0 ≤ C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 := by
    have : 0 < C4 CB := by unfold C4; have := detect_C3_pos; positivity
    positivity
  obtain ⟨Ngr, hNgr1, hNgr⟩ := improveStop_grid (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2)
    (576 * (1 + k)) D hσ0 (by positivity)
  refine ⟨max (max N0c Ngr) (100 * k), ?_⟩
  intro sc Amin hsc hsk hsl hAm hcomp
  have hcr5 := hcr5' sc Amin hsc hsk hsl (le_trans (le_max_left _ _) hAm)
  have hdt4 := hdt3 sc Amin hsc hsk hsl (le_trans (le_max_right _ _) hAm)
  intro l _ E γ span n Ωs _ P _ g Ng x k₀ z₀ H0 guard G τ ℰ A hγ hγ1 hN hlN hmesh hx1 htr hx2
    hspan hlogV hAi hthr hz₀ hH0 hsym hguard hguardm hτ hτn hAm hAit hnode0 hstop hpre hℰ hcaps
  -- the node items at every node `≤ τ` on `A ∩ ℰ`: before `τ` from `A`, at `τ` from `ℰ`
  have hnode : ∀ ω ∈ A, ω ∈ ℰ → ∀ j ≤ τ ω,
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).1 = true ∧
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2 ∈ guard (H0 ω) (k₀ + j) ∧
      (nodeState' H0 E γ g guard x k₀ z₀ ω j).J 60 ≤ K60 ∧
      (∀ m ∈ sc.orders, sc.dw m (gridTime g (k₀ + j)) ^ (4 * m) *
        (nodeState' H0 E γ g guard x k₀ z₀ ω j).J (2 * m) ≤ 4) ∧
      (∀ S ∈ ({(nodeState' H0 E γ g guard x k₀ z₀ ω j).C,
          (nodeState' H0 E γ g guard x k₀ z₀ ω j).Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        ∀ y, wNorm 4 (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass (S *ᵥ y) ≤
          sc.A (gridTime g (k₀ + j)) ^ 2 *
            wNorm (4 / 3) (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass y) ∧
      ∀ B' : Finset (Site l), IsRect B' →
        (∀ b ∈ B', ∀ b' ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).rho b b' ≤ C₀) →
        ∑ b ∈ B', (nodeState' H0 E γ g guard x k₀ z₀ ω j).mass b ≤ CB := by
    intro ω hA hE j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact hnode0 ω hA j h
    · rw [h]
      exact hstop ω hE
  -- alive at a node `d ≤ τ` of a history in `A ∩ ℰ`, or at a node `d < τ` of a history in `A`
  have halive : ∀ ω ∈ A, ∀ d, d < τ ω → (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true :=
    fun ω hA d hd => (hnode0 ω hA d hd).1
  have hsg : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  rcases Set.eq_empty_or_nonempty (A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω, ¬ LocalTests sc
      (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀ (1 / 2)}) with hV0 | hV0
  · rw [hV0, measure_empty]
    exact zero_le
  obtain ⟨ω₀, ⟨hω₀A, hω₀E⟩, -⟩ := hV0
  have hk₀n : k₀ ≤ n := le_trans (Nat.le_add_right _ _) (hτn ω₀)
  -- the schedule
  obtain ⟨-, hord, -, -, -, -, -, hAanti, -, hAmin1, hAge, -, -⟩ := hsc
  have hA1 : ∀ s, 1 ≤ sc.A s := fun s => hAmin1.trans (hAge s)
  have hLdef : ∀ s, sc.Lfun s = lamOp * sc.A s ^ (2 + dExp) := fun s => by
    unfold Schedule.Lfun; rw [hsl]
  have hApow : ∀ s, 1 ≤ sc.A s ^ (2 + dExp) := fun s =>
    Real.one_le_rpow (hA1 s) (by unfold dExp; norm_num)
  have hLge : ∀ s, lamOp ≤ sc.Lfun s := fun s => by
    rw [hLdef]; nlinarith only [hApow s, hl0]
  have hLpos : ∀ s, 0 < sc.Lfun s := fun s => lt_of_lt_of_le hl0 (hLge s)
  have hLanti : ∀ s s', s ≤ s' → sc.Lfun s' ≤ sc.Lfun s := fun s s' h => by
    rw [hLdef, hLdef]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hA1 s'])
      (hAanti h) (by unfold dExp; norm_num)) hl0.le
  -- node times
  have hTm := improveStop_time_mono g
  have hTs := improveStop_time_strict g
  have hsp0 : 0 ≤ gridTime g n - gridTime g k₀ := sub_nonneg.2 (hTm hk₀n)
  have hspan0 : 0 ≤ span := hsp0.trans hspan
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hLiL : lamOp * sc.A (gridTime g k₀) ^ (2 + dExp) = sc.Lfun (gridTime g k₀) :=
    (hLdef _).symm
  rw [hLiL]
  by_cases hsmall : 1 / γ < sc.Lfun (gridTime g k₀) ^ 2
  · -- small `𝔪`: the bound exceeds `P(A)`
    have hge1 := improveStop_small (1 / γ) (sc.Lfun (gridTime g k₀)) ((l : ℝ) ^ 2) k span D
      (hLpos _) hsmall hV1 (by positivity) hspan0
    calc gridMeasure P (A ∩ ℰ ∩ _) ≤ gridMeasure P A := measure_mono fun ω h => h.1.1
      _ = 1 * gridMeasure P A := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (le_of_le_of_eq hge1 ?_)
        rw [neg_div]
  push Not at hsmall
  -- `𝔪 ≤ l` from the guard at node `0`
  have hml : 1 / γ ≤ l :=
    improveStop_m_le (H0 ω₀) E γ hγ _ _ (improveStop_time_nonneg g (k₀ + 0))
      (hguard ω₀ (k₀ + 0) (hnode ω₀ hω₀A hω₀E 0 (Nat.zero_le _)).2.1).2.1
  have hNg1 : 1 ≤ Ng := le_trans hV1 hlN
  have hNgk : 100 * (k : ℝ) ≤ Ng := le_trans (le_max_right _ _) hN
  have hlsq : (l : ℝ) ≤ Real.sqrt Ng := Real.le_sqrt_of_sq_le hlN
  -- the window grid
  obtain ⟨hsup0, hsup⟩ := improveStop_sup sc (show 1 ≤ k by omega) hord hsk
  obtain ⟨hMx, hrest, hΔ2⟩ := improveStop_consts k _ hk1 hsup0 hsup
  set Δ' : ℝ := Real.log 2 / (16 * k) with hΔ'
  set μm : ℝ := 1 / (100 * k) with hμm
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk1
  have hΔpos : 0 < Δ' := by have := Real.log_two_gt_d9; positivity
  have hμpos : 0 < μm := by positivity
  have hstep : ∀ u, gridTime g (u + 1) - gridTime g u ≤ μm := by
    intro u
    refine (improveStop_time_step g u).trans (max_le ?_ hμpos.le)
    have h2 : Ng ^ (-(2 * AF + 10)) ≤ Ng ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith only [hAF])
    have h3 : Ng ^ (-(1 : ℝ)) ≤ μm := by
      rw [Real.rpow_neg_one, hμm, one_div]
      exact inv_anti₀ (by positivity) hNgk
    exact (hmesh.trans h2).trans h3
  obtain ⟨kfW, aW, hWr, hWu⟩ := improveStop_window (gridTime g) n k₀ hk₀n hTm hTs μm Δ' D1 hstep
    hΔpos (by linarith only [hΔ2, hD1])
  -- the cover by windows and rectangles
  set R := ⌈(gridTime g n - gridTime g k₀) / Δ'⌉₊ with hR
  set Vp : ℕ → Finset (Site l) → Set (GridSpace (Site l) n Ωs) := fun r B => A ∩ ℰ ∩
    {ω | ∃ t ≤ τ ω, ⌈(gridTime g (k₀ + t) - gridTime g k₀) / Δ'⌉₊ = r ∧
      improve_viol sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀ B}
    with hVp
  have hcover : A ∩ ℰ ∩ {ω | ∃ t ≤ τ ω, ¬ LocalTests sc
      (nodeState' H0 E γ g guard x k₀ z₀ ω t) (gridTime g (k₀ + t)) C₀ (1 / 2)} ⊆
      ⋃ r ∈ Finset.range (R + 1), ⋃ B ∈ improve_rects l, Vp r B := by
    rintro ω ⟨⟨hA, hE⟩, t, ht, hLT⟩
    have hgt := hguard ω (k₀ + t) (hnode ω hA hE t ht).2.1
    obtain ⟨-, -, hcpos⟩ := improveStop_posRoot (hsym ω) hγ hgt.1
    obtain ⟨B, hB⟩ := improveStop_viol_of sc _ _ C₀ hcpos (lt_of_lt_of_le one_pos (hA1 _)) hLT
    simp only [Set.mem_iUnion]
    refine ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), B, improveStop_rects_mem hB.1,
      ⟨hA, hE⟩, t, ht, rfl, hB⟩
    refine Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right (hTm ?_) _) hΔpos.le)
    exact le_trans (Nat.add_le_add_left ht k₀) (hτn ω)
  -- the bound per window and rectangle
  set piece : ℕ → ℝ := fun r => Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * (1 / γ) /
      sc.Lfun (gridTime g (kfW r)) ^ 2) * (48 * (1 + k * (gridTime g (kfW r) -
        gridTime g (aW r))) * Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 *
          sc.Lfun (gridTime g (aW r)) ^ 2)) + 12 * (2 * Real.exp (-Ng / 2))) with hpiece_def
  have hpiece : ∀ r ∈ Finset.range (R + 1), ∀ B ∈ improve_rects l,
      gridMeasure P (Vp r B) ≤ ENNReal.ofReal (piece r) * gridMeasure P A := by
    intro r _ B _
    rcases Set.eq_empty_or_nonempty (Vp r B) with hVe | ⟨ω₁, hω₁⟩
    · rw [hVe, measure_empty]
      exact zero_le
    obtain ⟨⟨hA₁, -⟩, t₁, ht₁, hr₁, hviol₁⟩ := hω₁
    have hBR : IsRect B := hviol₁.1
    obtain ⟨b₀, hb₀⟩ := improveStop_rect_nonempty hBR
    obtain ⟨hka, hakf, hkfn, hfa⟩ := hWr r
    obtain ⟨d, had⟩ : ∃ d, aW r = k₀ + d := ⟨aW r - k₀, by omega⟩
    obtain ⟨kf, hkf⟩ : ∃ kf, kfW r = kf := ⟨_, rfl⟩
    rw [had, hkf] at hakf hfa
    rw [hkf] at hkfn
    -- the window facts at a node of the window
    have hwin : ∀ t, k₀ + t ≤ n → ⌈(gridTime g (k₀ + t) - gridTime g k₀) / Δ'⌉₊ = r →
        k₀ + t ≤ kf ∧ gridTime g kf - gridTime g (k₀ + t) ≤ Δ' + μm ∧ d ≤ t ∧
        (d = 0 ∨ D1 - Δ' - 2 * μm ≤ gridTime g (k₀ + t) - gridTime g (k₀ + d)) := by
      intro t htn ht
      obtain ⟨h1, h2, h3, h4⟩ := hWu (k₀ + t) (Nat.le_add_right _ _) htn
      simp only [ht, hkf, had] at h1 h2 h3 h4
      refine ⟨h1, h2, by omega, ?_⟩
      rcases h4 with h | h
      · left; omega
      · right; exact h
    obtain ⟨hk1t, -, -, -⟩ := hwin t₁ (le_trans (Nat.add_le_add_left ht₁ k₀) (hτn ω₁)) hr₁
    have hLm : sc.Lfun (gridTime g kf) ^ 2 ≤ 1 / γ := by
      have h1 := hLanti _ _ (hTm (show k₀ ≤ kf by omega))
      have h2 := hLpos (gridTime g kf)
      nlinarith
    -- the fixed law and the history-dependent probe
    obtain ⟨Nd, hNd⟩ : ∃ N : ℕ, N = ⌈16 * CB ^ 2 * (1 / γ) *
      (512 * H ^ (1 / 4 : ℝ) / sc.Lfun (gridTime g kf)) ^ 2⌉₊ := ⟨_, rfl⟩
    obtain ⟨-, hcm, hym⟩ := improveStop_node_meas H0 E γ hγ g guard x k₀ z₀ hsym hH0 hz₀ hguardm d
    set ξt : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) → Site l → ℂ := fun q =>
      improve_Xi (1 / γ) B b₀ (nodeState' H0 E γ g guard x k₀ z₀ q.1 d).mass
        (nodeState' H0 E γ g guard x k₀ z₀ q.1 d).y q.2 with hξt
    have hξw : ∀ w : Fin Nd → ℝ × ℂ, ∀ z,
        Measurable[gridPast (k₀ + d)] fun ω => ξt (ω, w) z := fun w z =>
      (improveStop_Xi_meas2 (mΩ := gridPast (k₀ + d)) (1 / γ) B b₀ Nd _ _ hcm hym z).2 w
    have hξf : ∀ z, Measurable fun q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) => ξt q z :=
      fun z => (improveStop_Xi_meas2 (1 / γ) B b₀ Nd _ _ (hcm.mono (gridPast_le _) le_rfl)
        (hym.mono (gridPast_le _) le_rfl) z).1
    -- the event `ℋ` of a good start at the restart and a hit in the window
    set ℋ : Set (GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ)) := {q | d ≤ τ q.1 ∧ q.1 ∈ A ∧
      GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ q.1 d) H (gridTime g (k₀ + d))
        (gridTime g kf) B (ξt q) ∧
      ∃ t', t' ≤ kf - (k₀ + d) ∧ d + t' ≤ τ q.1 ∧
        Hit sc (nodeState' H0 E γ g guard x k₀ z₀ q.1 (d + t')) H (gridTime g (k₀ + (d + t')))
          (gridTime g kf) B (ξt q)} with hℋdef
    have hℋm : MeasurableSet ℋ := by
      have h1 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) | d ≤ τ q.1} :=
        measurable_fst (gridPast_le _ _ (improveStop_tau_ge k₀ τ hτ d))
      have h2 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) | q.1 ∈ A} :=
        measurable_fst (gridPast_le _ _ hAm)
      have h3 := (improveStop_node_event sc H (gridTime g kf) B H0 E γ hγ g guard x k₀ z₀ hsym hH0
        hz₀ hguardm d ξt hξf).1
      refine measurableSet_setOfPred.2 (Measurable.and (measurableSet_setOfPred.1 h1)
        (Measurable.and (measurableSet_setOfPred.1 h2) (Measurable.and
          (measurableSet_setOfPred.1 h3) (Measurable.exists fun t' => ?_))))
      refine Measurable.and measurable_const (Measurable.and ?_ ?_)
      · exact measurableSet_setOfPred.1
          (measurable_fst (gridPast_le _ _ (improveStop_tau_ge k₀ τ hτ (d + t'))))
      · exact measurableSet_setOfPred.1 (improveStop_node_event sc H (gridTime g kf) B H0 E γ hγ g
          guard x k₀ z₀ hsym hH0 hz₀ hguardm (d + t') ξt hξf).2
    -- the lower bound of (7.24) at every violating trajectory
    have hV : ∀ ω ∈ Vp r B, ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 *
        (1 / γ) / sc.Lfun (gridTime g kf) ^ 2))) ≤ improve_nu Nd {w | (ω, w) ∈ ℋ} := by
      rintro ω ⟨⟨hA, hE⟩, t, ht, hrt, hv⟩
      have htn : k₀ + t ≤ n := le_trans (Nat.add_le_add_left ht k₀) (hτn ω)
      obtain ⟨hukf, hu2, hdt, hu4⟩ := hwin t htn hrt
      have hdτ : d ≤ τ ω := hdt.trans ht
      have hna := hnode ω hA hE d hdτ
      have hns := hnode ω hA hE t ht
      have hga := hguard ω (k₀ + d) hna.2.1
      have hgs := hguard ω (k₀ + t) hns.2.1
      obtain ⟨hνa, hGa, hca⟩ := improveStop_posRoot (hsym ω) hγ hga.1
      obtain ⟨hνs, hGs, -⟩ := improveStop_posRoot (hsym ω) hγ hgs.1
      have hTad : gridTime g (k₀ + d) ≤ gridTime g (k₀ + t) := hTm (by omega)
      have hTtf : gridTime g (k₀ + t) ≤ gridTime g kf := hTm hukf
      have hTka : gridTime g k₀ ≤ gridTime g (k₀ + d) := hTm (by omega)
      have hTkf : gridTime g (k₀ + d) ≤ gridTime g kf := hTad.trans hTtf
      have hD1s : gridTime g (k₀ + t) - gridTime g (k₀ + d) ≤ D1 := by linarith
      have hdlt : 0 < d → d < τ ω := by
        intro hd
        rcases hu4 with h | h
        · omega
        · have hk1' : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk1
          have hdt' : d < t := by
            by_contra hc
            push Not at hc
            have := hTm (show k₀ + t ≤ k₀ + d by omega)
            linarith
          omega
      have hdet := hdt4 l (respHam' (H0 ω) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2)
        (respHam' (H0 ω) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2) E (gridTime g k₀)
        (gridTime g (k₀ + d)) (gridTime g (k₀ + t)) (gridTime g kf)
        (nodeState' H0 E γ g guard x k₀ z₀ ω d) (nodeState' H0 E γ g guard x k₀ z₀ ω t) B (G 0)
        hAi (improveStop_herm (hsym ω) _) (improveStop_herm (hsym ω) _)
        (improveStop_real (hsym ω) _)
        (improveStop_real (hsym ω) _)
        (by change 0 < remVar γ (gridTime g (k₀ + d)); unfold remVar; positivity)
        (by
          change remVar γ (gridTime g (k₀ + t)) = remVar γ (gridTime g (k₀ + d)) *
            Real.exp (-(gridTime g (k₀ + t) - gridTime g (k₀ + d)))
          unfold remVar
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring)
        (by change (0 : ℝ) < 1 / γ; positivity) rfl hLm hνa hGa hνs hGs hga.2.1.1 hgs.2.1.1
        hga.2.1.2.1 hgs.2.1.2.1 hna.2.2.1 hns.2.2.1 hna.2.2.2.1 hns.2.2.2.1 hTka hTad hD1s
        (by
          rcases hu4 with h | h
          · left; rw [h, add_zero]
          · right; linarith)
        (by linarith) hTtf (hcomp _ _ hTkf hfa)
        ⟨hcomp _ _ hTad hD1s, fun y => (hℰ ω hE).2 t ht d hdt hD1s y⟩ hv.1 hv.2.1
        hns.2.2.2.2.2
        (fun h => (hpre ω hA d (hdlt (Nat.pos_of_ne_zero fun h0 => by
          rw [h0, add_zero] at h; exact lt_irrefl _ h))).2.2)
        hna.2.2.2.2.1 hns.2.2.2.2.1
        (fun h => by
          have hd0 : d = 0 := by
            by_contra hd
            exact absurd h (ne_of_gt (hTs k₀ (k₀ + d) (by omega) (by omega)))
          rw [hd0]
          exact hAit ω hA)
        hv.2.2
      have hm : (nodeState' H0 E γ g guard x k₀ z₀ ω d).m = 1 / γ := rfl
      rw [hm, ← hNd] at hdet
      have hSm : MeasurableSet {w : Fin Nd → Site l × ℂ | GoodStart sc
          (nodeState' H0 E γ g guard x k₀ z₀ ω d) H (gridTime g (k₀ + d)) (gridTime g kf) B
            (probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y w) ∧
          Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
            (gridTime g kf) B (probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y w)} :=
        (improveStop_fixed_event sc H (gridTime g kf) B H0 E γ hγ g guard x k₀ z₀ hsym ω d _
          (improveStop_probeXi_meas _ _ Nd)).1.inter
        (improveStop_fixed_event sc H (gridTime g kf) B H0 E γ hγ g guard x k₀ z₀ hsym ω t _
          (improveStop_probeXi_meas _ _ Nd)).2
      rw [improveStop_law_eq (nodeState' H0 E γ g guard x k₀ z₀ ω d).mass hca B hb₀ Nd _ hSm]
        at hdet
      refine hdet.trans (measure_mono ?_)
      rintro w ⟨hgs', hhit⟩
      have hne : probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y
          (improve_psi (pi0 (nodeState' H0 E γ g guard x k₀ z₀ ω d).mass B) B b₀ w) ≠ 0 :=
        fun h0 => improveStop_not_hit_zero sc _ H _ _ B (h0 ▸ hhit)
      have hξ : ξt (ω, w) = probeXi (1 / γ) (nodeState' H0 E γ g guard x k₀ z₀ ω d).y
          (improve_psi (pi0 (nodeState' H0 E γ g guard x k₀ z₀ ω d).mass B) B b₀ w) :=
        improveStop_Xi_eq _ B b₀ _ _ w hne
      simp only [hℋdef, Set.mem_ofPred_eq]
      rw [hξ]
      refine ⟨hdτ, hA, hgs', t - d, by omega, by omega, ?_⟩
      rw [show d + (t - d) = t by omega]
      exact hhit
    -- the crossing bound (7.4) at every fixed draw, restarted at `k₀ + d`
    have hb : ∀ w : Fin Nd → ℝ × ℂ, gridMeasure P (ℰ ∩ {ω | (ω, w) ∈ ℋ}) ≤
        ENNReal.ofReal (48 * (1 + k * (gridTime g kf - gridTime g (k₀ + d))) *
          Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * sc.Lfun (gridTime g (k₀ + d)) ^ 2)) +
          12 * (2 * Real.exp (-Ng / 2))) * gridMeasure P A := by
      intro w
      set A' : Set (GridSpace (Site l) n Ωs) := A ∩ {ω | d ≤ τ ω} with hA'
      have hrs : ∀ ω, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true → ∀ j, _ :=
        fun ω h j => improveStop_node_restart H0 E γ g guard x k₀ d z₀ ω h j
      have hspan' : gridTime g kf - gridTime g (k₀ + d) ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
        have h1 := hTm hkfn
        have h2 := hTm (show k₀ ≤ k₀ + d by omega)
        linarith
      have hthr' : γ * sc.A (gridTime g (k₀ + d)) ^ (2 * (2 + dExp)) ≤ γ₀ := by
        refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (by linarith only [hA1 (gridTime g (k₀ + d))])
          (hAanti (hTm (show k₀ ≤ k₀ + d by omega))) (by unfold dExp; norm_num)) hγ.le) hthr
      have hdiam : ∀ a ∈ B, ∀ b ∈ B,
          (torusDist a b : ℝ) ≤ C₀ * (1 / γ) * Real.exp (gridTime g kf / 2) :=
        fun a ha b hb => improveStop_dist_le (H0 ω₁) E γ C₀ _ _ hγ _ a b (hviol₁.2.1 a ha b hb)
          (hTm hk1t)
      have hτm : ∀ j, MeasurableSet[gridPast (k₀ + d + j)]
          {ω : GridSpace (Site l) n Ωs | min (τ ω - d) (kf - (k₀ + d)) ≤ j} := by
        intro j
        have e : {ω : GridSpace (Site l) n Ωs | min (τ ω - d) (kf - (k₀ + d)) ≤ j} =
            {ω | τ ω ≤ d + j} ∪ {_ω | kf - (k₀ + d) ≤ j} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_union, min_le_iff]
          constructor <;> intro h <;> omega
        rw [e, add_assoc]
        refine (hτ (d + j)).union ?_
        by_cases hK : kf - (k₀ + d) ≤ j
        · simp only [hK, Set.ofPred_true]
          exact @MeasurableSet.univ _ (gridPast (k₀ + (d + j)))
        · simp only [hK, Set.ofPred_false]
          exact @MeasurableSet.empty _ (gridPast (k₀ + (d + j)))
      have hAm' : MeasurableSet[gridPast (k₀ + d)] A' :=
        (gridPast_mono (Nat.le_add_right _ _) _ hAm).inter (improveStop_tau_ge k₀ τ hτ d)
      have hcr := hcr5 l E γ n Ωs P g Ng x (k₀ + d) kf
        (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) H0 (fun ω => ξt (ω, w)) B guard
        (fun j => G (d + j)) (fun ω => min (τ ω - d) (kf - (k₀ + d))) (ℰ ∩ A') A' hγ hγ1
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) hlN hmesh hx1 htr hx2
        (by omega) hkfn hspan' hthr'
        (improveStop_node_meas H0 E γ hγ g guard x k₀ z₀ hsym hH0 hz₀ hguardm d).1
        (hH0.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hsym (hξw w)
        (fun ω => improveStop_Xi_ne _ _ _ _ _ _)
        (fun ω a ha => improveStop_Xi_supp _ B hb₀ _ _ _ a ha)
        ⟨b₀, hb₀⟩ hdiam hguard hguardm hτm (fun ω => by omega) hAm'
        (fun ω hω j hj => by
          have h2' : d ≤ τ ω := hω.2
          have hjτ : d + j < τ ω := by omega
          obtain ⟨hf, hs⟩ := hrs ω (halive ω hω.1 d (by omega)) j
          have h1 := hnode0 ω hω.1 (d + j) hjτ
          have h2 := hpre ω hω.1 (d + j) hjτ
          rw [hf, hs, add_assoc]
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1⟩)
        (fun ω hω j hj => by
          have h2' : d ≤ τ ω := hω.2.2
          obtain ⟨-, hs⟩ := hrs ω (halive ω hω.2.1 d (by omega)) j
          rw [hs, add_assoc]
          exact (hℰ ω hω.1).1 (d + j) (by omega))
        (fun ω k' ζ o hζ Z hZ => hcaps ω kf k' B ζ o (Or.inl hBR) hζ Z hZ)
      refine le_trans (measure_mono ?_) (hcr.trans (mul_le_mul' le_rfl
        (measure_mono Set.inter_subset_left)))
      rintro ω ⟨hE, hω⟩
      simp only [hℋdef, Set.mem_ofPred_eq] at hω
      obtain ⟨hdτ, hA, hgs, t', ht'1, ht'2, hhit⟩ := hω
      have hA'ω : ω ∈ A' := ⟨hA, hdτ⟩
      have hal : (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true :=
        (hnode ω hA hE d hdτ).1
      obtain ⟨-, h0⟩ := hrs ω hal 0
      obtain ⟨-, ht⟩ := hrs ω hal t'
      refine ⟨⟨hA'ω, hE, hA'ω⟩, ?_, t', le_min (by omega) ht'1, ?_⟩
      · rw [h0, add_zero]
        exact hgs
      · rw [ht, add_assoc]
        exact hhit
    -- the Fubini step
    have hp0 : ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 *
        (1 / γ) / sc.Lfun (gridTime g kf) ^ 2))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hfub := improveStop_fubini (gridMeasure P) (improve_nu Nd) (Vp r B) ℰ (fun ω h => h.1.2) ℋ
      hℋm _ _ hp0 ENNReal.ofReal_ne_top hV hb
    have hpr : piece r = Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * (1 / γ) /
        sc.Lfun (gridTime g kf) ^ 2) * (48 * (1 + k * (gridTime g kf - gridTime g (k₀ + d))) *
          Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * sc.Lfun (gridTime g (k₀ + d)) ^ 2)) +
          12 * (2 * Real.exp (-Ng / 2))) := by
      rw [hpiece_def]
      simp only [had, hkf]
    rw [hpr]
    refine hfub.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  -- the real bound on each piece
  have hC4 : 0 < C4 CB := by unfold C4; have := detect_C3_pos; positivity
  have hpiece_le : ∀ r, piece r ≤ 48 * (1 + k * span) *
      Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) +
      24 * Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 * Real.sqrt Ng - Ng / 2) := by
    intro r
    obtain ⟨hka, hakf, hkfn, hfa⟩ := hWr r
    have hAaf : sc.A (gridTime g (aW r)) ≤ 2 * sc.A (gridTime g (kfW r)) :=
      hcomp _ _ (hTm hakf) hfa
    have h64 : sc.Lfun (gridTime g (aW r)) ^ 2 ≤ 64 * sc.Lfun (gridTime g (kfW r)) ^ 2 := by
      rw [hLdef, hLdef]
      exact improveStop_L64 lamOp _ _ hl0 (lt_of_lt_of_le one_pos (hA1 _))
        (le_trans zero_le_one (hA1 _)) hAaf
    have hTd : gridTime g (kfW r) - gridTime g (aW r) ≤ span := by
      have h1 := hTm hkfn
      have h2 := hTm hka
      linarith only [h1, h2, hspan]
    exact improveStop_piece_le (C4 CB) (512 * H ^ (1 / 4 : ℝ)) (1 / γ) k B₀
      (sc.Lfun (gridTime g (aW r))) (sc.Lfun (gridTime g (kfW r))) (sc.Lfun (gridTime g k₀))
      lamOp _ span Ng hC4.le hB₀ (by positivity) hl0 (hLge _)
      (hLanti _ _ (hTm (le_trans hka hakf))) (hLpos _) h64 hkpos.le hkc
      (sub_nonneg.2 (hTm hakf)) hTd (hml.trans hlsq)
  -- summing over the windows and the rectangles
  have hpiece0 : ∀ r, 0 ≤ piece r := fun r => by
    obtain ⟨hka, hakf, -, -⟩ := hWr r
    have : 0 ≤ gridTime g (kfW r) - gridTime g (aW r) := sub_nonneg.2 (hTm hakf)
    simp only [hpiece_def]; positivity
  have hsum : ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, piece r ≤
      1152 * ((l : ℝ) ^ 2) ^ 2 * (1 + k * span) ^ 2 *
        Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) + ((l : ℝ) ^ 2) ^ (-D) := by
    have h1 : ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, piece r ≤
        ((R + 1 : ℕ) : ℝ) * ((improve_rects l).card * (48 * (1 + k * span) *
          Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) + 24 *
            Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 * Real.sqrt Ng -
              Ng / 2))) := by
      calc _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l,
            (48 * (1 + k * span) * Real.exp (-(1 / γ) / sc.Lfun (gridTime g k₀) ^ 2) +
              24 * Real.exp (C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 / lamOp ^ 2 *
                Real.sqrt Ng - Ng / 2)) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun B _ => hpiece_le r
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact h1.trans (improveStop_total k ((l : ℝ) ^ 2) span
      (gridTime g n - gridTime g k₀) _ _ Ng D _ _ hkpos.le hV1 hsp0 hspan hlogV
      (improveStop_nwin k _ hk1 hsp0) (Nat.cast_nonneg _) improveStop_rects_card
      (Real.exp_pos _).le hlN hD
      (hNgr Ng (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)))
  calc gridMeasure P (A ∩ ℰ ∩ _) ≤ gridMeasure P
        (⋃ r ∈ Finset.range (R + 1), ⋃ B ∈ improve_rects l, Vp r B) := measure_mono hcover
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, gridMeasure P (Vp r B) :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun r _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l,
          ENNReal.ofReal (piece r) * gridMeasure P A :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun B hB => hpiece r hr B hB
    _ = ENNReal.ofReal (∑ r ∈ Finset.range (R + 1), ∑ B ∈ improve_rects l, piece r) *
          gridMeasure P A := by
        rw [ENNReal.ofReal_sum_of_nonneg fun r _ => Finset.sum_nonneg fun B _ => hpiece0 r,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun B _ => hpiece0 r, Finset.sum_mul]
    _ ≤ _ := by
        gcongr

end Main

end Anderson2D.Probe
