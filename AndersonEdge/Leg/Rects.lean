module

public import AndersonEdge.Leg.Detect

/-!
# The local tests on the admitted rectangles

§15.5 [sub:continuation-5]: the random test of each admitted rectangle and the improvement of the
local tests of (15.5) [eq:F37] to half of their bounds; the union is over the family of rectangles.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-! ### The fixed law of the labels -/

section Label

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- The partial sum of no weights is zero. -/
private theorem rects_cum_zero (π : Site l → ℝ) : improve_cum π 0 = 0 := by
  simp [improve_cum]

/-- The partial sums add the weights one at a time. -/
private theorem rects_cum_succ (π : Site l → ℝ) {m : ℕ} (hm : m < Fintype.card (Site l)) :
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

/-- The partial sums of nonnegative weights increase. -/
private theorem rects_cum_mono (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) {m m' : ℕ} (h : m ≤ m') :
    improve_cum π m ≤ improve_cum π m' := by
  unfold improve_cum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hπ _
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The partial sum of all weights is the total weight. -/
private theorem rects_cum_card (π : Site l → ℝ) :
    improve_cum π (Fintype.card (Site l)) = ∑ j, π j := by
  unfold improve_cum
  rw [Finset.filter_true_of_mem fun i _ => i.2]
  exact Equiv.sum_comp (Fintype.equivFin (Site l)).symm π

/-- The count is `m` on `[S_m, S_{m+1})`. -/
private theorem rects_count_eq (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) {m : ℕ}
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
      have := rects_cum_mono π hπ (show m + 1 ≤ (i : ℕ) + 1 by omega)
      linarith
    · intro h
      exact (rects_cum_mono π hπ (show (i : ℕ) + 1 ≤ m by omega)).trans h1
  rw [this, Fin.card_filter_val_lt]
  omega

/-- On `[0, S_M)` the interval `[S_m, S_{m+1})` containing `u` exists. -/
private theorem rects_exists_slot (π : Site l → ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < improve_cum π (Fintype.card (Site l))) :
    ∃ m < Fintype.card (Site l), improve_cum π m ≤ u ∧ u < improve_cum π (m + 1) := by
  classical
  set M := Fintype.card (Site l)
  set m := Nat.findGreatest (fun m => improve_cum π m ≤ u) M with hmdef
  have hspec : improve_cum π m ≤ u :=
    Nat.findGreatest_spec (P := fun m => improve_cum π m ≤ u) (Nat.zero_le M)
      (by rw [rects_cum_zero]; exact hu0)
  have hle : m ≤ M := Nat.findGreatest_le M
  have hlt : m < M := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · rw [h] at hspec; linarith
  refine ⟨m, hlt, hspec, ?_⟩
  by_contra hc
  exact Nat.findGreatest_is_greatest (P := fun m => improve_cum π m ≤ u) (Nat.lt_succ_self m)
    hlt (not_lt.1 hc)

/-- The uniform law on `[0, 1)` is a probability measure. -/
private theorem rects_unif_prob : IsProbabilityMeasure improve_unif :=
  ⟨by simp [improve_unif]⟩

attribute [local instance] rects_unif_prob

/-- The label is measurable in the weights and `u`. -/
private theorem rects_label_meas (B : Finset (Site l)) (b₀ : Site l) {α : Type*}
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
private theorem rects_label_map (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (B : Finset (Site l)) (hB : ∀ j ∉ B, π j = 0) (b₀ : Site l) :
    improve_unif.map (improve_label π B b₀) = detect_label π := by
  have hmeas : Measurable (improve_label π B b₀) :=
    rects_label_meas B b₀ (fun _ : ℝ => π) (fun _ => measurable_const) id measurable_id
  set e := Fintype.equivFin (Site l)
  -- on `[0, 1)` the label is the site of the slot of `u`
  have hslot : ∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ j, improve_label π B b₀ u = j ↔
      improve_cum π (e j) ≤ u ∧ u < improve_cum π (e j + 1) := by
    intro u hu j
    obtain ⟨m, hm, h1, h2⟩ := rects_exists_slot π hu.1
      (by rw [rects_cum_card, hs]; exact hu.2)
    have hcnt := rects_count_eq π hπ hm h1 h2
    have hpos : 0 < π (e.symm ⟨m, hm⟩) := by
      rw [rects_cum_succ π hm] at h2; linarith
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
      have := rects_count_eq π hπ (e j).2 h3 h4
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
          rw [← rects_cum_zero π]; exact rects_cum_mono π hπ (Nat.zero_le _)
        : 0 ≤ improve_cum π (e j)).trans h1
      have hu1 : u < 1 := by
        have := rects_cum_mono π hπ (show (e j : ℕ) + 1 ≤ Fintype.card (Site l) from (e j).2)
        rw [rects_cum_card, hs] at this
        linarith
      exact ⟨(hslot u ⟨h0, hu1⟩ j).2 ⟨h1, h2⟩, h0, hu1⟩
  rw [hset, Real.volume_Ico, rects_cum_succ π (e j).2]
  congr 1
  rw [add_sub_cancel_left]
  exact congrArg π (e.symm_apply_apply j)

/-- The fixed law of the draws is a probability measure. -/
private theorem rects_nu_prob (N : ℕ) : IsProbabilityMeasure (improve_nu N) := by
  unfold improve_nu; infer_instance

/-- The law `ℙ₀` of `N` draws is the image of the fixed law under the label map. -/
private theorem rects_psi_map (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (B : Finset (Site l)) (hB : ∀ j ∉ B, π j = 0) (b₀ : Site l) (N : ℕ) :
    (improve_nu N).map (improve_psi π B b₀) = Measure.pi fun _ : Fin N => drawLaw π 0 := by
  have hL : Measurable (improve_label π B b₀) :=
    rects_label_meas B b₀ (fun _ : ℝ => π) (fun _ => measurable_const) id measurable_id
  have hF : Measurable (Prod.map (improve_label π B b₀) (id : ℂ → ℂ)) := hL.prodMap measurable_id
  have h1 : (improve_unif.prod cGauss).map (Prod.map (improve_label π B b₀) (id : ℂ → ℂ)) =
      drawLaw π 0 := by
    rw [← Measure.map_prod_map _ _ hL measurable_id, Measure.map_id,
      rects_label_map π hπ hs B hB b₀, detect_drawLaw_split]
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
private theorem rects_psi_meas (B : Finset (Site l)) (b₀ : Site l) {N : ℕ} {α : Type*}
    [MeasurableSpace α] (π : α → Site l → ℝ) (hπ : ∀ j, Measurable fun a => π a j) :
    Measurable fun p : α × (Fin N → ℝ × ℂ) => improve_psi (π p.1) B b₀ p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Measurable.prodMk ?_ ?_
  · exact rects_label_meas B b₀ (fun p : α × (Fin N → ℝ × ℂ) => π p.1)
      (fun j => (hπ j).comp measurable_fst)
      (fun p => (p.2 i).1) ((measurable_pi_apply i).comp measurable_snd).fst
  · exact ((measurable_pi_apply i).comp measurable_snd).snd

/-- The label map is measurable in the fixed draws. -/
private theorem rects_psi_meas' (π : Site l → ℝ) (B : Finset (Site l)) (b₀ : Site l) (N : ℕ) :
    Measurable (improve_psi π B b₀ (N := N)) := by
  refine measurable_pi_iff.2 fun i => Measurable.prodMk ?_ ?_
  · exact rects_label_meas B b₀ (fun _ : Fin N → ℝ × ℂ => π) (fun _ => measurable_const)
      (fun w => (w i).1) (measurable_pi_apply i).fst
  · exact (measurable_pi_apply i).snd

end Label

/-- The Fubini step: if every point of `V ⊆ ℰ` has conditional probability at least
`p ∈ (0, ∞)` of `ℋ`, and every section `ℰ ∩ ℋ^w` has measure at most `b`, then `μ(V) ≤ b/p`. -/
private theorem rects_fubini {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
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

/-! ### Measurability of the ratios -/

section Meas

variable {l : ℕ} [NeZero l]

/-- The root field and the resolvent at `(H₀(ω), Z(ω), s)` are measurable. -/
private theorem rects_meas_root (E γ s : ℝ) (hγ : 0 < γ) {Ω : Type*} (m : MeasurableSpace Ω)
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
private theorem rects_meas_out (E γ s : ℝ) (hγ : 0 < γ) {Ω : Type*} (m : MeasurableSpace Ω)
    (θ : Ω → {M : Matrix (Site l) (Site l) ℂ // RealSym M}) (Z : Ω → Site l → ℝ)
    (ζ : Ω → Site l → ℂ) (hθ : Measurable[m] θ) (hZ : Measurable[m] Z)
    (hζ : ∀ x, Measurable[m] fun ω => ζ ω x) :
    (∀ x, Measurable[m] fun ω => (stateData' (θ ω).1 E γ (Z ω, s)).mass x) ∧
    (∀ x, Measurable[m] fun ω => (stateData' (θ ω).1 E γ (Z ω, s)).y x) ∧
    (∀ x, Measurable[m] fun ω => probeZ (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω) x) ∧
    ∀ x, Measurable[m] fun ω => probeZhat (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω) x := by
  obtain ⟨hr, hG⟩ := rects_meas_root E γ s hγ m θ Z hθ hZ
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

/-- The scaled distance of a state of `H₀ + diag Z` at time `s` is `dist(a, b)·√h` with
`h = β_s/𝔪`; it does not depend on `H₀` or `Z`. -/
private theorem rects_rho_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ)
    (s : ℝ) (a b : Site l) :
    (stateData' H0 E γ (Z, s)).rho a b =
      (torusDist a b : ℝ) * Real.sqrt (remVar γ s / (1 / γ)) := by
  simp only [RespData.rho, RespData.h, stateData']

/-- The scaled distance to a set at a state of `H₀ + diag Z` at time `s` does not depend on `H₀`
or `Z`. -/
private theorem rects_rhoSet_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ)
    (s : ℝ) (B : Finset (Site l)) :
    rhoSet (stateData' H0 E γ (Z, s)) B = fun x => if h : B.Nonempty then
      B.inf' h (fun b => (torusDist x b : ℝ) * Real.sqrt (remVar γ s / (1 / γ))) else 0 := by
  funext x
  have e : (stateData' H0 E γ (Z, s)).rho x =
      fun b => (torusDist x b : ℝ) * Real.sqrt (remVar γ s / (1 / γ)) :=
    funext fun b => rects_rho_state H0 E γ Z s x b
  unfold rhoSet
  rw [e]

/-- The ratios `Y₀`, `Y_m` along measurable masses and outputs, at a fixed distance to `B`, are
measurable. -/
private theorem rects_meas_ratio (H α : ℝ) (B : Finset (Site l)) {Ω : Type*}
    (m : MeasurableSpace Ω) (d : Ω → RespData l) (z : Ω → Site l → ℂ) (r : Site l → ℝ)
    (hd : ∀ ω, rhoSet (d ω) B = r)
    (hc : ∀ x, Measurable[m] fun ω => (d ω).mass x) (hz : ∀ x, Measurable[m] fun ω => z ω x) :
    Measurable[m] (fun ω => ratioY0 (d ω) H α B (z ω)) ∧
      ∀ (c : ℝ) (q : ℕ), Measurable[m] (fun ω => ratioYm (d ω) α c q B (z ω)) := by
  let _ : MeasurableSpace Ω := m
  constructor
  · simp only [ratioY0, probeF, sqSum, hd]
    fun_prop
  · intro c q
    simp only [ratioYm, probeF, sqSum, hd]
    fun_prop

/-- A good start and a hit at `(H₀(ω), Z(ω), s)` for a measurable probe are measurable events. -/
private theorem rects_meas_event (sc : Schedule) (E γ H f s : ℝ) (hγ : 0 < γ)
    (B : Finset (Site l)) {Ω : Type*} (m : MeasurableSpace Ω)
    (θ : Ω → {M : Matrix (Site l) (Site l) ℂ // RealSym M}) (Z : Ω → Site l → ℝ)
    (ζ : Ω → Site l → ℂ) (hθ : Measurable[m] θ) (hZ : Measurable[m] Z)
    (hζ : ∀ x, Measurable[m] fun ω => ζ ω x) :
    MeasurableSet[m] {ω | GoodStart sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (ζ ω)} ∧
    MeasurableSet[m] {ω | Hit sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (ζ ω)} := by
  obtain ⟨hc, -, hz, hzh⟩ := rects_meas_out E γ s hγ m θ Z ζ hθ hZ hζ
  have hd : ∀ ω, rhoSet (stateData' (θ ω).1 E γ (Z ω, s)) B =
      rhoSet (stateData' 0 E γ (0, s)) B := fun ω => by
    rw [rects_rhoSet_state, rects_rhoSet_state]
  let _ : MeasurableSpace Ω := m
  -- the ratios of both outputs are measurable
  have hR : ∀ z : Ω → Site l → ℂ, (∀ x, Measurable fun ω => z ω x) →
      Measurable (fun ω => ratioY0 (stateData' (θ ω).1 E γ (Z ω, s)) H
        (Real.exp ((s - f) / 4)) B (z ω)) ∧
      ∀ (c : ℝ) (q : ℕ), Measurable (fun ω => ratioYm (stateData' (θ ω).1 E γ (Z ω, s))
        (Real.exp ((s - f) / 4)) c q B (z ω)) := fun z hz' =>
    rects_meas_ratio H _ B m _ z _ hd hc hz'
  have hle : ∀ z : Ω → Site l → ℂ, (∀ x, Measurable fun ω => z ω x) → MeasurableSet
      {ω | RatiosLe sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (z ω) (1 / 8)} := by
    intro z hz'
    obtain ⟨h0, hm⟩ := hR z hz'
    have e : {ω | RatiosLe sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (z ω) (1 / 8)} =
        {ω | ratioY0 (stateData' (θ ω).1 E γ (Z ω, s)) H (Real.exp ((s - f) / 4)) B (z ω) ≤
          1 / 8} ∩ ⋂ q ∈ sc.orders, {ω | ratioYm (stateData' (θ ω).1 E γ (Z ω, s))
            (Real.exp ((s - f) / 4)) (sc.dw q s) q B (z ω) ≤ 1 / 8} := by
      ext ω
      simp only [RatiosLe, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    exact (measurableSet_le h0 measurable_const).inter (MeasurableSet.biInter
      sc.orders.countable_toSet fun q _ => measurableSet_le (hm _ q) measurable_const)
  have hge : ∀ z : Ω → Site l → ℂ, (∀ x, Measurable fun ω => z ω x) → MeasurableSet
      {ω | 1 ≤ ratioY0 (stateData' (θ ω).1 E γ (Z ω, s)) H (Real.exp ((s - f) / 4)) B (z ω) ∨
        ∃ q ∈ sc.orders, 1 ≤ ratioYm (stateData' (θ ω).1 E γ (Z ω, s))
          (Real.exp ((s - f) / 4)) (sc.dw q s) q B (z ω)} := by
    intro z hz'
    obtain ⟨h0, hm⟩ := hR z hz'
    have e : {ω | 1 ≤ ratioY0 (stateData' (θ ω).1 E γ (Z ω, s)) H (Real.exp ((s - f) / 4)) B
        (z ω) ∨ ∃ q ∈ sc.orders, 1 ≤ ratioYm (stateData' (θ ω).1 E γ (Z ω, s))
          (Real.exp ((s - f) / 4)) (sc.dw q s) q B (z ω)} =
        {ω | 1 ≤ ratioY0 (stateData' (θ ω).1 E γ (Z ω, s)) H (Real.exp ((s - f) / 4)) B
          (z ω)} ∪ ⋃ q ∈ sc.orders, {ω | 1 ≤ ratioYm (stateData' (θ ω).1 E γ (Z ω, s))
            (Real.exp ((s - f) / 4)) (sc.dw q s) q B (z ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop]
    rw [e]
    exact (measurableSet_le measurable_const h0).union (MeasurableSet.biUnion
      sc.orders.countable_toSet fun q _ => measurableSet_le measurable_const (hm _ q))
  refine ⟨(hle _ hz).inter (hle _ hzh), ?_⟩
  have e : {ω | Hit sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (ζ ω)} =
      {ω | 1 ≤ ratioY0 (stateData' (θ ω).1 E γ (Z ω, s)) H (Real.exp ((s - f) / 4)) B
          (probeZ (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω)) ∨
        ∃ q ∈ sc.orders, 1 ≤ ratioYm (stateData' (θ ω).1 E γ (Z ω, s))
          (Real.exp ((s - f) / 4)) (sc.dw q s) q B
            (probeZ (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω))} ∪
      {ω | 1 ≤ ratioY0 (stateData' (θ ω).1 E γ (Z ω, s)) H (Real.exp ((s - f) / 4)) B
          (probeZhat (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω)) ∨
        ∃ q ∈ sc.orders, 1 ≤ ratioYm (stateData' (θ ω).1 E γ (Z ω, s))
          (Real.exp ((s - f) / 4)) (sc.dw q s) q B
            (probeZhat (stateData' (θ ω).1 E γ (Z ω, s)) (ζ ω))} := by
    ext ω
    simp only [Hit, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_ofPred_eq, Set.mem_union]
  rw [e]
  exact (hge _ hz).union (hge _ hzh)

end Meas

/-! ### The frozen run -/

section Frozen

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem rects_meas_drawAt (k : ℕ) :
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
private theorem rects_frozen_succ (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ))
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
private theorem rects_adapted {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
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
      rects_meas_drawAt (k₀ + m)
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
      rw [rects_frozen_succ]
      split_ifs <;> rfl
    have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
        {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
      ext ω
      change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
      rw [rects_frozen_succ]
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
private theorem rects_restart (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ)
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
    rw [rects_frozen_succ, show d + (j + 1) = (d + j) + 1 by omega,
      rects_frozen_succ, ih, show k₀ + (d + j) = k₀ + d + j by omega]

end Frozen

/-! ### The rectangles of the fixed cut -/

section Cut

variable {l : ℕ} [NeZero l]

/-- A rectangle is nonempty. -/
private theorem rects_rect_nonempty {B : Finset (Site l)} (hB : IsRect B) : B.Nonempty := by
  obtain ⟨x₀, y₀, w, h, hw, hh, hx, hy, rfl⟩ := hB
  refine ⟨((x₀ : ZMod l), (y₀ : ZMod l)), ?_⟩
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
  omega

/-- §15.2 [sub:continuation-2]: a nonempty rectangle of the fixed cut is a rectangle of the torus,
with its far sides clipped at `l`. -/
private theorem rects_cut_isRect {cut : Finset ℕ} {B : Finset (Site l)} (hB : B ∈ cutRects cut)
    (hne : B.Nonempty) : IsRect B := by
  unfold cutRects at hB
  obtain ⟨⟨⟨a, b⟩, c, d⟩, -, rfl⟩ := Finset.mem_image.1 hB
  obtain ⟨p, hp⟩ := hne
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  refine ⟨a, c, min (a + (b - a)) l - a, min (c + (d - c)) l - c, by omega, by omega, by omega,
    by omega, ?_⟩
  ext x
  have h3 := ZMod.val_lt x.1
  have h4 := ZMod.val_lt x.2
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

end Cut

/-! ### The windows -/

section Window

open scoped Classical in
/-- The window ends and the restarts on the node grid: for a step bound `μ ≤ Δ'` and
`Δ' + μ ≤ D₁`, every node `u ∈ [k₀, n]` lies in the window `r = ⌈(T_u − T_{k₀})/Δ'⌉` with end
`kf_r ∈ [u, n]`, `T_{kf_r} − T_u ≤ Δ' + μ`, and restart `a_r ∈ [k₀, u]` with
`T_{kf_r} − T_{a_r} ≤ D₁` and `a_r = k₀` or `T_u − T_{a_r} ≥ D₁ − Δ' − 2μ`. -/
private theorem rects_window (T : ℕ → ℝ) (n k₀ : ℕ) (hk₀ : k₀ ≤ n) (hmono : Monotone T)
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

/-- The grid failure after the Fubini step: `K N^{n₀} e^{c√N − N/2} ≤ 1` for large `N`. -/
private theorem rects_grid (c K n0 : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ Ng : ℝ, N ≤ Ng →
      K * Ng ^ n0 * Real.exp (c * Real.sqrt Ng - Ng / 2) ≤ 1 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n0 (1 / 4) (by norm_num)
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
  have hP : 0 ≤ Ng ^ n0 := Real.rpow_nonneg hpos.le _
  calc K * Ng ^ n0 * Real.exp (c * Real.sqrt Ng - Ng / 2)
      ≤ K * Ng ^ n0 * Real.exp (-(1 / 4) * Ng) := by gcongr
    _ = K * (Ng ^ n0 * Real.exp (-(1 / 4) * Ng)) := by ring
    _ ≤ K * (1 / (K + 1)) := by gcongr
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]
        linarith

/-! ### One state -/

section State

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem rects_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem rects_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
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
private theorem rects_posRoot {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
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

/-- The size `𝔪` of a state is `1/γ`. -/
private theorem rects_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := rfl

/-- The variance rate of a state at time `s` is `β_s = γe^{−s}`. -/
private theorem rects_state_beta (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).β = remVar γ p.2 := rfl

/-- `‖·‖_{p,c}` depends only on the moduli of the entries. -/
private theorem rects_wNorm_star (p : ℝ) (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm p c (star x) = wNorm p c x := by
  unfold wNorm
  simp only [Pi.star_apply, norm_star]

/-- For a symmetric matrix `C`, `C^*x` is the conjugate of `C x̄`. -/
private theorem rects_conjT_mulVec {C : Matrix (Site l) (Site l) ℂ} (hC : Cᵀ = C)
    (x : Site l → ℂ) : Cᴴ *ᵥ x = star (C *ᵥ star x) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    star_star]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun hC a) b
  rw [transpose_apply] at h
  rw [h]

/-- At a potential in the guard: positive masses, the global bound `A²` for `C` and `C^*`, and the
mass of a set of scaled diameter at most `R ≥ 1`. -/
private theorem rects_guard_facts {n : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ q J Ac KV KI V : ℝ} {kI : ℕ} {g : GridNodes n} {k : ℕ} (hγ : 0 < γ)
    (hq : 0 ≤ q ∧ q < 1) {Z : Site l → ℝ}
    (hZ : Z ∈ respGuardSet' H0 E γ q J Ac KV KI V kI g k) :
    (∀ b, 0 < (stateData' H0 E γ (Z, gridTime g k)).mass b) ∧
    GlobalNorm (stateData' H0 E γ (Z, gridTime g k)) (Ac ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ∀ B' : Finset (Site l),
      (∀ b ∈ B', ∀ b' ∈ B', (stateData' H0 E γ (Z, gridTime g k)).rho b b' ≤ R) →
      ∑ b ∈ B', (stateData' H0 E γ (Z, gridTime g k)).mass b ≤ max (KV * R ^ 2) 0 := by
  obtain ⟨hdom, hRG, -⟩ := hZ
  obtain ⟨hν, hG, hc⟩ := rects_posRoot hH hγ hdom
  have hm : 0 < (stateData' H0 E γ (Z, gridTime g k)).m := by
    rw [rects_state_m]
    positivity
  have hβ : 0 < (stateData' H0 E γ (Z, gridTime g k)).β := by
    rw [rects_state_beta]
    unfold remVar
    positivity
  obtain ⟨hCT, -⟩ := resp_markov (rects_herm hH Z) (rects_real hH Z) _ hm hβ hν hG hq hRG.1
  refine ⟨hc, fun S hS x => ?_, fun R hR B' hB' => ?_⟩
  · rcases hS with rfl | hS
    · exact hRG.2.2.1 x
    · rw [Set.mem_singleton_iff] at hS
      rw [hS, rects_conjT_mulVec hCT, rects_wNorm_star, ← rects_wNorm_star (4 / 3) _ x]
      exact hRG.2.2.1 (star x)
  · rcases B'.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · rw [he, Finset.sum_empty]
      exact le_max_right _ _
    · refine le_trans ?_ ((hRG.2.2.2.2.1 a R hR).trans (le_max_left _ _))
      calc ∑ b ∈ B', (stateData' H0 E γ (Z, gridTime g k)).mass b
          = ∑ b ∈ B', (if (stateData' H0 E γ (Z, gridTime g k)).rho a b ≤ R then
              (stateData' H0 E γ (Z, gridTime g k)).mass b else 0) :=
            Finset.sum_congr rfl fun b hb => by simp only [hB' a ha b hb, ↓reduceIte]
        _ ≤ ∑ b, (if (stateData' H0 E γ (Z, gridTime g k)).rho a b ≤ R then
              (stateData' H0 E γ (Z, gridTime g k)).mass b else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => ?_
            split_ifs
            · exact (hc b).le
            · exact le_rfl

/-- A failed local test on a family at half its bound is a normalized violation on some member of
the family, which is a rectangle if every nonempty member is. -/
private theorem rects_viol_of (fam : Finset (Finset (Site l))) (sc : Schedule) (d : RespData l)
    (s C₀ : ℝ) (hc : ∀ b, 0 < d.mass b) (hA : 0 < sc.A s)
    (hfam : ∀ B ∈ fam, B.Nonempty → IsRect B) (h : ¬ LocalTestsOn fam sc d s C₀ (1 / 2)) :
    ∃ B ∈ fam, improve_viol sc d s C₀ B := by
  unfold LocalTestsOn at h
  push Not at h
  obtain ⟨B, hBf, hadm, x, hx, S, hS, hn⟩ := h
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
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx0
  have haB : a ∈ B := by
    by_contra hc'
    exact ha (hx a hc')
  have hR : IsRect B := hfam B hBf ⟨a, haB⟩
  have hbs : 0 < bStar := by unfold bStar dExp; norm_num
  have hΛpos : 0 < Λ := by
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
    rw [hΛ]
    unfold Schedule.Lam
    linarith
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
  refine ⟨B, hBf, hR, hadm, x', fun b hb => by simp [hx', hx b hb], hLam, S, hS, ?_⟩
  by_cases h1 : wNorm 4 d.mass (S *ᵥ x) ≤ 1 / 2 * sc.Lfun s * Λ
  · right
    obtain ⟨m, hm, hlt⟩ := hn h1
    refine ⟨m, hm, ?_⟩
    have e : (fun y => (((sc.dw m s * rhoSet d B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) =
        fun y => ((Λ⁻¹ : ℝ) : ℂ) * ((((sc.dw m s * rhoSet d B y) ^ m : ℝ) : ℂ) * (S *ᵥ x) y) := by
      rw [hSx]
      funext y
      ring
    rw [e, detect_wNorm_smul _ (by norm_num) _ hc, hnorm, le_inv_mul_iff₀ hΛpos]
    linarith
  · left
    push Not at h1
    rw [hSx, detect_wNorm_smul _ (by norm_num) _ hc, hnorm, le_inv_mul_iff₀ hΛpos]
    linarith

/-- No hit for the zero probe. -/
private theorem rects_not_hit_zero (sc : Schedule) (d : RespData l) (H s f : ℝ)
    (B : Finset (Site l)) : ¬ Hit sc d H s f B 0 := by
  simp [Hit, probeZ, probeZhat, ratioY0, ratioYm, probeF, sqSum]

end State

set_option linter.unusedFintypeInType false in
/-- The events `{τ ≥ j}` are measurable for the past at `k₀ + j` when `τ` is a stopping time from
`k₀`. -/
private theorem rects_tau_ge {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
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
private theorem rects_time_mono (g : GridNodes n) : Monotone (gridTime g) := by
  intro i j hij
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))

/-- Up to the last node the node times increase strictly. -/
private theorem rects_time_strict (g : GridNodes n) :
    ∀ i j, i < j → j ≤ n → gridTime g i < gridTime g j := by
  intro i j hij hj
  unfold gridTime
  exact g.strictMono (Fin.mk_lt_mk.2 (by rw [min_eq_left (by omega), min_eq_left hj]; exact hij))

/-- A step is at most the mesh. -/
private theorem rects_time_step (g : GridNodes n) (k : ℕ) :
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

/-! ### The probe -/

section Probe

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_singleton

variable {l : ℕ} [NeZero l]

/-- The scaled distance at time `s ≤ f` bounds the distance: `ρ_ab ≤ C₀` gives
`dist(a, b) ≤ C₀𝔪e^{f/2}`. -/
private theorem rects_dist_le (H0 : Matrix (Site l) (Site l) ℂ) (E γ C₀ s f : ℝ) (hγ : 0 < γ)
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

/-- The exponent of the single test: with `bk/(64B₀²) > C₄σ² + 1` and `L(a)² ≤ 64L(f)²`,
`exp(C₄σ²𝔪/L(f)²)·exp(−bk𝔪/(B₀²L(a)²)) ≤ exp(−𝔪/L(f)²)`. -/
private theorem rects_exponent (b k B₀ C σ m La Lf : ℝ) (hB₀ : 0 < B₀) (hm : 0 < m)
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

/-- The labels lie in `B ∋ b₀`. -/
private theorem rects_label_mem (π : Site l → ℝ) (B : Finset (Site l)) {b₀ : Site l}
    (hb₀ : b₀ ∈ B) (u : ℝ) : improve_label π B b₀ u ∈ B := by
  unfold improve_label improve_pick
  split_ifs with h1 h2
  · exact h2
  · exact hb₀
  · exact hb₀

/-- The modified probe is nonzero. -/
private theorem rects_Xi_ne (m : ℝ) (B : Finset (Site l)) (b₀ : Site l) {N : ℕ}
    (c y : Site l → ℝ) (w : Fin N → ℝ × ℂ) : improve_Xi m B b₀ c y w ≠ 0 := by
  unfold improve_Xi
  split_ifs with h
  · intro h0
    have := congrFun h0 b₀
    simp at this
  · exact h

/-- The modified probe is supported in `B`. -/
private theorem rects_Xi_supp (m : ℝ) (B : Finset (Site l)) {b₀ : Site l} (hb₀ : b₀ ∈ B)
    {N : ℕ} (c y : Site l → ℝ) (w : Fin N → ℝ × ℂ) (z : Site l) (hz : z ∉ B) :
    improve_Xi m B b₀ c y w z = 0 := by
  have hne : z ≠ b₀ := fun h => hz (h ▸ hb₀)
  unfold improve_Xi
  split_ifs with h
  · simp [hne]
  · unfold probeXi improve_psi
    refine Finset.sum_eq_zero fun i _ => ?_
    have : improve_label (pi0 c B) B b₀ (w i).1 ≠ z := fun h' =>
      hz (h' ▸ rects_label_mem _ B hb₀ _)
    simp [this]

/-- The modified probe is measurable in the masses, the field and the fixed draws. -/
private theorem rects_Xi_meas (m : ℝ) (B : Finset (Site l)) (b₀ : Site l) (N : ℕ) :
    Measurable fun q : ((Site l → ℝ) × (Site l → ℝ)) × (Fin N → ℝ × ℂ) =>
      improve_Xi m B b₀ q.1.1 q.1.2 q.2 := by
  have hpi : ∀ j, Measurable fun q : ((Site l → ℝ) × (Site l → ℝ)) => pi0 q.1 B j := by
    intro j
    unfold pi0
    split_ifs
    · exact ((measurable_pi_apply j).comp measurable_fst).div
        (Finset.measurable_sum _ fun b _ => (measurable_pi_apply b).comp measurable_fst)
    · exact measurable_const
  have hψ := rects_psi_meas B b₀ (N := N) (fun q : ((Site l → ℝ) × (Site l → ℝ)) => pi0 q.1 B)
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

/-! ### The numerics -/

section Numerics

/-- The window spacing `Δ' = log 2/(16k)` and the step bound `μ = 1/(100k)`:
`Δ' + μ ≤ log 2/(2M)` for `0 < M ≤ 4k`, `Δ' + 2μ ≤ 1/k`, and `Δ' + μ ≤ 2`. -/
private theorem rects_consts (k M : ℝ) (hk : 1 ≤ k) (hM0 : 0 < M) (hM : M ≤ 4 * k) :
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

/-- One window and rectangle: `e^{C₄σ²𝔪/L(f)²}` times the crossing bound is at most
`48(1 + k·span)e^{−𝔪/L(i)²} + 24e^{(C₄σ²/λ²)√N_g − N_g/2}`. -/
private theorem rects_piece_le (C σ m k B₀ La Lf Li lam Td span Ng : ℝ) (hC : 0 ≤ C)
    (hB₀ : 1 ≤ B₀) (hm : 0 < m) (hlam : 0 < lam) (hlf : lam ≤ Lf) (hfi : Lf ≤ Li)
    (hLa : 0 < La) (h64 : La ^ 2 ≤ 64 * Lf ^ 2) (hk0 : 0 ≤ k)
    (hk : C * σ ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2)) (hTd0 : 0 ≤ Td) (hTd : Td ≤ span)
    (hmN : m ≤ Real.sqrt Ng) :
    Real.exp (C * σ ^ 2 * m / Lf ^ 2) * (48 * (1 + k * Td) *
        Real.exp (-(k * m) / (204800 * B₀ ^ 2 * La ^ 2)) + 12 * (2 * Real.exp (-Ng / 2))) ≤
      48 * (1 + k * span) * Real.exp (-m / Li ^ 2) +
        24 * Real.exp (C * σ ^ 2 / lam ^ 2 * Real.sqrt Ng - Ng / 2) := by
  have hLf : 0 < Lf := lt_of_lt_of_le hlam hlf
  have hex := rects_exponent (1 / 204800) k B₀ C σ m La Lf (by linarith) hm hLf hLa h64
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

/-- The number of windows: `⌈s'/Δ'⌉ + 1 ≤ 24(1 + k s')` for `Δ' = log 2/(16k)`. -/
private theorem rects_nwin (k sp : ℝ) (hk : 1 ≤ k) (hsp : 0 ≤ sp) :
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

/-- The sum over at most `24(1 + kp)` windows and `M ≤ e^{4C_lab p}` rectangles: with
`M(1 + p)²e ≤ e^{−(D + log(2304k²))p}` for the main term and the grid bound for the truncation
term, the total is at most `e^{−Dp}`. -/
private theorem rects_total (k p e E Ng D Clab n0 Rr M : ℝ) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hNg : 1 ≤ Ng) (hpN : p ≤ 1 + Real.log Ng) (hC : 0 ≤ Clab) (hD : 0 < D)
    (hRr : Rr ≤ 24 * (1 + k * p)) (hM0 : 0 ≤ M) (hM : M ≤ Real.exp (4 * Clab * p)) (he : 0 ≤ e)
    (hU : M * ((1 + p) ^ 2 * e) ≤ Real.exp (-((D + Real.log (2304 * k ^ 2)) * p)))
    (hn0 : 4 * Clab + D + 1 ≤ n0) (hE : 0 ≤ E)
    (hgr : 1152 * (1 + k) * Real.exp n0 * Ng ^ n0 * E ≤ 1) :
    Rr * (M * (48 * (1 + k * p) * e + 24 * E)) ≤ Real.exp (-(D * p)) := by
  have hk0 : 0 < k := by linarith
  have hp0 : 0 < p := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hkp0 : 0 ≤ 1 + k * p := by positivity
  -- the main term
  have h1 : Rr * (M * (48 * (1 + k * p) * e)) ≤ Real.exp (-(D * p)) / 2 := by
    have hc : 0 < 2304 * k ^ 2 := by positivity
    have hl0 : 0 ≤ Real.log (2304 * k ^ 2) := Real.log_nonneg (by nlinarith)
    have hexp : Real.exp (-((D + Real.log (2304 * k ^ 2)) * p)) ≤
        Real.exp (-(D * p)) * (1 / (2304 * k ^ 2)) := by
      have e2 : 1 / (2304 * k ^ 2) = Real.exp (-Real.log (2304 * k ^ 2)) := by
        rw [Real.exp_neg, Real.exp_log hc, one_div]
      rw [e2, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    have hkp : 1 + k * p ≤ k * (1 + p) := by nlinarith
    have hsq : (1 + k * p) ^ 2 ≤ k ^ 2 * (1 + p) ^ 2 := by
      have := pow_le_pow_left₀ hkp0 hkp 2
      nlinarith
    calc Rr * (M * (48 * (1 + k * p) * e))
        ≤ 24 * (1 + k * p) * (M * (48 * (1 + k * p) * e)) :=
          mul_le_mul_of_nonneg_right hRr (by positivity)
      _ = 1152 * (1 + k * p) ^ 2 * (M * e) := by ring
      _ ≤ 1152 * (k ^ 2 * (1 + p) ^ 2) * (M * e) := by gcongr
      _ = 1152 * k ^ 2 * (M * ((1 + p) ^ 2 * e)) := by ring
      _ ≤ 1152 * k ^ 2 * (Real.exp (-(D * p)) * (1 / (2304 * k ^ 2))) :=
          mul_le_mul_of_nonneg_left (hU.trans hexp) (by positivity)
      _ = Real.exp (-(D * p)) / 2 := by
          field_simp
          ring
  -- the truncation term
  have h2 : Rr * (M * (24 * E)) ≤ Real.exp (-(D * p)) / 2 := by
    have hn00 : 0 ≤ n0 := by linarith
    have hkp : 1 + k * p ≤ (1 + k) * Real.exp p := by
      have := Real.add_one_le_exp p
      nlinarith
    have hexp : Real.exp (4 * Clab * p) * Real.exp p ≤
        Real.exp (-(D * p)) * (Real.exp n0 * Ng ^ n0) := by
      have e2 : Ng ^ n0 = Real.exp (n0 * Real.log Ng) := by
        rw [Real.rpow_def_of_pos hNg0, mul_comm]
      rw [e2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h3 : (4 * Clab + D + 1) * p ≤ n0 * p := mul_le_mul_of_nonneg_right hn0 hp0.le
      have h4 : n0 * p ≤ n0 * (1 + Real.log Ng) := mul_le_mul_of_nonneg_left hpN hn00
      nlinarith
    calc Rr * (M * (24 * E))
        ≤ 24 * ((1 + k) * Real.exp p) * (Real.exp (4 * Clab * p) * (24 * E)) :=
          mul_le_mul (hRr.trans (by linarith)) (mul_le_mul_of_nonneg_right hM (by positivity))
            (by positivity) (by positivity)
      _ = 576 * (1 + k) * E * (Real.exp (4 * Clab * p) * Real.exp p) := by ring
      _ ≤ 576 * (1 + k) * E * (Real.exp (-(D * p)) * (Real.exp n0 * Ng ^ n0)) := by gcongr
      _ = Real.exp (-(D * p)) / 2 * (1152 * (1 + k) * Real.exp n0 * Ng ^ n0 * E) := by ring
      _ ≤ Real.exp (-(D * p)) / 2 * 1 := by gcongr
      _ = Real.exp (-(D * p)) / 2 := mul_one _
  have : Rr * (M * (48 * (1 + k * p) * e + 24 * E)) =
      Rr * (M * (48 * (1 + k * p) * e)) + Rr * (M * (24 * E)) := by ring
  linarith

end Numerics

/-! ### Measurability at the nodes -/

section NodeMeas

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_singleton

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The potential, the masses and the field of the frozen state at node `k₀ + j` are measurable
for the past at `k₀ + j`. -/
private theorem rects_node_meas (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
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
  have hZ := (rects_adapted g γ (fun M k => guard M.1 k) hguardm x k₀ θ hθm z₀ hz₀ j).1
  obtain ⟨hc, hy, -, -⟩ := rects_meas_out E γ (gridTime g (k₀ + j)) hγ (gridPast (k₀ + j))
    θ _ (fun _ _ => 0) (hθm.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hZ
    (fun _ => measurable_const)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j)
  exact ⟨hZ, measurable_pi_iff.2 hc, measurable_pi_iff.2 hy⟩

/-- A good start and a hit of the frozen state at node `k₀ + j` along a measurable probe on
`Ω × W` are measurable events. -/
private theorem rects_node_event (sc : Schedule) (H f : ℝ) (B : Finset (Site l))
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
  have hZf := (rects_node_meas H0 E γ hγ g guard x k₀ z₀ hsym hH0 hz₀ hguardm j).1.mono
    (gridPast_le _) le_rfl
  exact rects_meas_event sc E γ H f (gridTime g (k₀ + j)) hγ B inferInstance
    (fun q : GridSpace (Site l) n Ωs × W => θ q.1)
    (fun q => (frozenSeq g γ (guard (H0 q.1)) x k₀ z₀ q.1 j).2) ζ
    (hθf.comp measurable_fst) (hZf.comp measurable_fst) hζ

/-- A good start and a hit of a fixed frozen state along a measurable probe are measurable. -/
private theorem rects_fixed_event (sc : Schedule) (H f : ℝ) (B : Finset (Site l))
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
  rects_meas_event sc E γ H f (gridTime g (k₀ + j)) hγ B inferInstance
    (fun _ : W => (⟨H0 ω, hsym ω⟩ : {M : Matrix (Site l) (Site l) ℂ // RealSym M}))
    (fun _ => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2) ζ measurable_const
    measurable_const hζ

omit [NeZero l] in
/-- The probe `ξ` is measurable in the draws. -/
private theorem rects_probeXi_meas (m : ℝ) (y : Site l → ℝ) (N : ℕ) (z : Site l) :
    Measurable fun w : Fin N → Site l × ℂ => probeXi m y w z := by
  unfold probeXi
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton z)
  · exact measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))

/-- The modified probe along measurable masses and fields is measurable, jointly with the fixed
draws and for each fixed draw. -/
private theorem rects_Xi_meas2 (M : ℝ) (B : Finset (Site l)) (b₀ : Site l) (N : ℕ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (c y : Ω → Site l → ℝ) (hc : Measurable c)
    (hy : Measurable y) (z : Site l) :
    Measurable (fun q : Ω × (Fin N → ℝ × ℂ) => improve_Xi M B b₀ (c q.1) (y q.1) q.2 z) ∧
    ∀ w : Fin N → ℝ × ℂ, Measurable (fun ω => improve_Xi M B b₀ (c ω) (y ω) w z) := by
  have h0 := rects_Xi_meas M B b₀ N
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
private theorem rects_pi0 (c : Site l → ℝ) (hc : ∀ b, 0 < c b) (B : Finset (Site l))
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
private theorem rects_law_eq (c : Site l → ℝ) (hc : ∀ b, 0 < c b) (B : Finset (Site l))
    {b₀ : Site l} (hb₀ : b₀ ∈ B) (N : ℕ) (S : Set (Fin N → Site l × ℂ)) (hS : MeasurableSet S) :
    probeLaw0 c B N S = improve_nu N (improve_psi (pi0 c B) B b₀ ⁻¹' S) := by
  obtain ⟨h1, h2, h3⟩ := rects_pi0 c hc B ⟨b₀, hb₀⟩
  unfold probeLaw0
  rw [← rects_psi_map (pi0 c B) h1 h2 B h3 b₀ N,
    Measure.map_apply (rects_psi_meas' _ B b₀ N) hS]

/-- Where the probe read off the draws is nonzero, the modified probe is that probe. -/
private theorem rects_Xi_eq (m : ℝ) (B : Finset (Site l)) (b₀ : Site l) {N : ℕ}
    (c y : Site l → ℝ) (w : Fin N → ℝ × ℂ)
    (h : probeXi m y (improve_psi (pi0 c B) B b₀ w) ≠ 0) :
    improve_Xi m B b₀ c y w = probeXi m y (improve_psi (pi0 c B) B b₀ w) := by
  unfold improve_Xi
  simp only [h, ↓reduceIte]

/-- Restarting the frozen sequence at node `k₀ + d` from its value there, while it is alive,
shifts the frozen values and the frozen states by `d`. -/
private theorem rects_node_restart (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (g : GridNodes n) (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ))
    (x : ℝ) (k₀ d : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs)
    (halive : (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).1 = true) (j : ℕ) :
    frozenSeq g γ (guard (H0 ω)) x (k₀ + d)
        (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) ω j =
      frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (d + j) ∧
    nodeState' H0 E γ g guard x (k₀ + d)
        (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) ω j =
      nodeState' H0 E γ g guard x k₀ z₀ ω (d + j) := by
  have h := rects_restart g γ (guard (H0 ω)) x k₀ d z₀
    (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω d).2) ω rfl halive j
  refine ⟨h, ?_⟩
  unfold nodeState'
  rw [h, add_assoc]

end NodeMeas

/-! ### Measurability of the weighted Markov bound -/

section Meas

variable {l : ℕ} [NeZero l]

section State

variable {α : Type*} [MeasurableSpace α]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem rects_forall {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, Measurable fun a => P a x) : Measurable fun a => ∀ x, P a x := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [← measurableSet_setOfPred, hset]
  exact MeasurableSet.biInter hs fun x _ => measurableSet_setOfPred.2 (hm x)

/-- `x ↦ Sx` is continuous. -/
private theorem rects_mulVec_cont (S : Matrix (Site l) (Site l) ℂ) {X : Type*} [TopologicalSpace X]
    {f : X → Site l → ℂ} (hf : Continuous f) : Continuous fun x => S *ᵥ f x :=
  continuous_const.matrix_mulVec hf

/-- Each coordinate of `S(a)x` is measurable in `a` for a measurable matrix `S`. -/
private theorem rects_mulVec_meas {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S)
    (v : Site l → ℂ) (y : Site l) : Measurable fun a => (S a *ᵥ v) y := by
  simp only [Matrix.mulVec, dotProduct]
  have := fun z => hS.eval_matrix (i := y) (j := z)
  fun_prop

variable {D : α → RespData l}

/-- The masses `c_x` of a measurable state are measurable. -/
private theorem rects_meas_mass (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x : Site l) :
    Measurable fun a => (D a).mass x := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  simp only [RespData.mass, RespData.h, RespData.y]
  fun_prop

/-- The matrix `C` of a measurable state is measurable. -/
private theorem rects_meas_C (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).C := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [RespData.C, RespData.y, Matrix.of_apply]
  have := hG.eval_matrix (i := x) (j := z)
  fun_prop

/-- The scaled distances `ρ_xz` of a measurable state are measurable. -/
private theorem rects_meas_rho (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).rho x z := by
  obtain ⟨hm, hβ, -, -⟩ := hD
  simp only [RespData.rho, RespData.h]
  fun_prop

/-- The kernel `P` of a measurable state is measurable. -/
private theorem rects_meas_P (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).P x z := by
  have hC := (rects_meas_C hD).eval_matrix (i := x) (j := z)
  have hx := rects_meas_mass hD x
  have hz := rects_meas_mass hD z
  obtain ⟨hm, -, -, -⟩ := hD
  simp only [RespData.P, RespData.D]
  fun_prop

/-- The bound of a measurable matrix in `L²(c)` is measurable. -/
private theorem rects_meas_l2c {c : α → Site l → ℝ} (hc : ∀ y, Measurable fun a => c a y)
    {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    Measurable fun a => L2cLe (c a) (M a) t := by
  unfold L2cLe
  refine rects_forall (fun a => isClosed_le ?_ ?_) fun x => ?_
  · have := rects_mulVec_cont (M a) (continuous_id (X := Site l → ℂ))
    fun_prop
  · fun_prop
  · have := rects_mulVec_meas hM x
    fun_prop

end State

/-- The frozen run is adapted: the state at relative index `m` and its alive event are measurable at
node `k₀ + m`. -/
private theorem rects_st {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      rects_meas_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

/-- The condition `‖((d_mρ)^mP)‖_{L²(c)} ≤ η` at a node of the run is measurable for the past at
that node. -/
private theorem rects_eta_meas {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀)
    (sc : Schedule) (η : ℕ → ℝ) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | ¬ EtaBound sc (r.dat ω j) (r.t j) η} := by
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hguard := stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV
    r.gp.K40 ((l : ℝ) ^ 2) 40 r.g
  have hZ := (rects_st r hguard hbase hz j).1
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hq : Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j).2, r.t j)) :=
    hH.prodMk (hZ.prodMk measurable_const)
  have hD : Measurable (fun ω => (r.dat ω j).m) ∧ Measurable (fun ω => (r.dat ω j).β) ∧
      Measurable (fun ω => (r.dat ω j).G) ∧ Measurable (fun ω => (r.dat ω j).ν) := by
    have h1 := hG.comp hq
    have h2 := hroot.comp hq
    have h3 : Measurable fun _ : GridSpace (Site l) n Ωs => 1 / r.γ := measurable_const
    have h4 : Measurable fun _ : GridSpace (Site l) n Ωs => remVar r.γ (r.t j) :=
      measurable_const
    exact ⟨h3, h4, h1, h2⟩
  have h : Measurable fun ω => EtaBound sc (r.dat ω j) (r.t j) η := by
    unfold EtaBound
    refine Measurable.forall fun m => Measurable.forall fun _ =>
      rects_meas_l2c (rects_meas_mass hD) (Measurable.of_eval_matrix _ fun x z => ?_) _
    have h1 := rects_meas_rho hD x z
    have h2 := rects_meas_P hD x z
    simp only [Matrix.of_apply]
    fun_prop
  exact measurableSet_setOfPred.2 h.not

end Meas

/-! ### The interval -/

/-- At a state of `H₀ + diag Z` with `γ > 0`: `h = (γe^{−s/2})²`. -/
private theorem rects_h_eq {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).h = (γ * Real.exp (-p.2 / 2)) ^ 2 := by
  change remVar γ p.2 / (1 / γ) = _
  unfold remVar
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  field_simp
  ring_nf

/-- The correlation length at a node is `ue^{s/2}`. -/
private theorem rects_ellOf {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} (L : Leg l n Ωs)
    (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
  have hE := Real.exp_pos (-(L.t j) / 2)
  have h : (L.dat ω j).h = (L.γ * Real.exp (-(L.t j) / 2)) ^ 2 :=
    rects_h_eq (L.H0 ω) L.E L.γ hγ ((L.st ω j).2, L.t j)
  unfold ellOf Spatial.ellAt Leg.uSize
  rw [h, Real.sqrt_sq (by positivity), neg_div, Real.exp_neg]
  field_simp

/-- The tests with constant amplitude, constant weight and the single order `k`. -/
private theorem rects_sched {S : LegStop} {low : Finset ℕ} (hS : S.Ok low) {k : ℕ} {δ lam : ℝ}
    (hSk : S.k = k ∧ S.δ = δ ∧ S.lam = lam) :
    (S.sc.k = k ∧ S.sc.orders = {k} ∧ (∀ m s, S.sc.dw m s = δ) ∧ (∀ s, S.sc.A s = S.Amp) ∧
      S.sc.lamOp = lam) ∧ S.sc.Valid δ S.Amp := by
  obtain ⟨h1, h2, h3⟩ := hSk
  have e1 : S.sc.k = k := h1
  have e2 : S.sc.orders = {k} := by rw [← h1]; rfl
  have e3 : ∀ m s, S.sc.dw m s = δ := fun _ _ => h2
  have e4 : ∀ s, S.sc.A s = S.Amp := fun _ => rfl
  have e5 : S.sc.lamOp = lam := h3
  have e6 : S.sc.A = fun _ => S.Amp := funext e4
  refine ⟨⟨e1, e2, e3, e4, e5⟩, ?_⟩
  refine ⟨by rw [e1, ← h1]; exact hS.order.1, Or.inl (by rw [e1, e2]), h2 ▸ hS.weight.1,
    fun s => e3 _ s, fun m hm hne => ?_, fun m hm hne => ?_, ?_, ?_, ?_, hS.amp.1,
    fun s => (e4 s).ge, ?_, ?_⟩
  · rw [e2, Finset.mem_singleton] at hm
    exact absurd (hm.trans e1.symm) hne
  · rw [e2, Finset.mem_singleton] at hm
    exact absurd (hm.trans e1.symm) hne
  · rw [e6]; exact continuous_const
  · rw [e6]; exact antitone_const
  · rw [e6]; exact ⟨S.Amp, by rintro _ ⟨s, rfl⟩; exact le_rfl⟩
  · rw [e5, ← h3]; exact hS.weight.2.1
  · rw [e5, ← h3]; exact hS.weight.2.2

/-- §15.5 [sub:continuation-5], the count: `R + 1 ≤ 24(1 + kp)` windows of length
`log 2/(16k)` and `M ≤ e^{4C_lab p}` rectangles, each of conditional probability at most
`48(1 + kp)e^{−𝔪/L²} + 24e^{c√N_g − N_g/2}`, give at most `e^{−Dp}`. -/
private theorem rects_num (k p Ng D Clab n0 cg m Lf sp M : ℝ) (R : ℕ) (hk : 1 ≤ k)
    (hp : 1 ≤ p) (hNg : 1 ≤ Ng) (hpN : p ≤ 1 + Real.log Ng) (hC : 0 ≤ Clab) (hD : 0 < D)
    (hsp0 : 0 ≤ sp) (hsp : sp ≤ p) (hR : R = ⌈sp / (Real.log 2 / (16 * k))⌉₊) (hM0 : 0 ≤ M)
    (hM : M ≤ Real.exp (4 * Clab * p))
    (hU : M * ((1 + p) ^ 2 * Real.exp (-m / Lf ^ 2)) ≤
      Real.exp (-((D + Real.log (2304 * k ^ 2)) * p)))
    (hn0 : n0 = 4 * Clab + D + 1)
    (hgr : 1152 * (1 + k) * Real.exp n0 * Ng ^ n0 * Real.exp (cg * Real.sqrt Ng - Ng / 2) ≤ 1) :
    ((R + 1 : ℕ) : ℝ) * (M * (48 * (1 + k * p) * Real.exp (-m / Lf ^ 2) +
      24 * Real.exp (cg * Real.sqrt Ng - Ng / 2))) ≤ Real.exp (-(D * p)) := by
  have hk0 : 0 < k := by linarith
  have hRr : ((R + 1 : ℕ) : ℝ) ≤ 24 * (1 + k * p) := by
    rw [hR]
    refine (rects_nwin k _ hk hsp0).trans ?_
    nlinarith only [hsp, hk0]
  exact rects_total k p _ _ Ng D Clab n0 _ M hk hp hNg hpN hC hD hRr hM0 hM (Real.exp_pos _).le
    hU hn0.ge (Real.exp_pos _).le hgr

/-- A union bound over finitely many windows `r ≤ R` and rectangles `B ∈ F`, each piece of
conditional probability at most `Pc`. -/
private theorem rects_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A X : Set Ω)
    (Vp : ℕ → ι → Set Ω) (R : ℕ) (F : Finset ι) (Pc e : ℝ)
    (hcov : A ∩ X ⊆ ⋃ r ∈ Finset.range (R + 1), ⋃ B ∈ F, Vp r B)
    (hpiece : ∀ r ∈ Finset.range (R + 1), ∀ B ∈ F, μ (Vp r B) ≤ ENNReal.ofReal Pc * μ A)
    (he : ((R + 1 : ℕ) : ℝ) * (F.card * Pc) ≤ e) :
    μ (A ∩ X) ≤ ENNReal.ofReal e * μ A := by
  calc μ (A ∩ X) ≤ μ (⋃ r ∈ Finset.range (R + 1), ⋃ B ∈ F, Vp r B) := measure_mono hcov
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ F, μ (Vp r B) :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun r _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ B ∈ F, ENNReal.ofReal Pc * μ A :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun B hB => hpiece r hr B hB
    _ = ENNReal.ofReal (((R + 1 : ℕ) : ℝ) * (F.card * Pc)) * μ A := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        push_cast
        ring
    _ ≤ ENNReal.ofReal e * μ A := by
        gcongr

/-! ### One window and one rectangle -/

section Piece

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton rects_unif_prob rects_nu_prob

/-- The truncation level `√(2(d + D log N_g))` of the grid increases with the power `D`. -/
private theorem rects_truncCap_mono (d n : ℕ) {Ng D D' : ℝ} (hN : 1 ≤ Ng) (h : D ≤ D') :
    truncCap d n Ng D ≤ truncCap d n Ng D' := by
  unfold truncCap
  apply Real.sqrt_le_sqrt
  have := mul_le_mul_of_nonneg_right h (Real.log_nonneg hN)
  linarith

/-- The scale `𝔪 = 1/γ` of the state at a node of an interval. -/
private theorem rects_dat_m {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = 1 / L.γ :=
  rects_state_m _ _ _ _

/-- The variance rate of the state at a node of an interval is `β = γe^{−s}`. -/
private theorem rects_dat_beta {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).β = remVar L.γ (L.t j) :=
  rects_state_beta _ _ _ _

/-- §15.5 [sub:continuation-5], one window `r` and one rectangle `B`: the probability, given the
entrance event, that the test on `B` fails at a node of the window where the node bounds hold is
at most the inverse of the detection probability times the crossing bound restarted at the start
of the window. -/
private theorem rects_piece (c : LegLow) (S : LegStop) (q J K60 KV K40 CB C₀ H σ B₀ γ₀ Lf D1 Ai₀
    Cin N0c AF δ Δ' μm ε N0 Dg : ℝ) (k : ℕ) (η₀ : ℕ → ℝ) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (τ τ' : GridSpace (Site l) n Ωs → ℕ)
    (hσ : σ = 512 * H ^ (1 / 4 : ℝ))
    (hrun : LegRun c S.gp S.η₀ ε N0 AF Dg L τ) (hbef : L.Before c S τ)
    (hstart : ∀ ω ∈ L.A, δ ^ (4 * k) * (L.dat ω 0).J (2 * k) ≤ 10 ^ (-12 : ℤ) ∧
      InitCells S.sc (L.dat ω 0) (L.t 0) (L.Gs 0) Cin)
    (hgq : L.gp.q = q) (hgJ : L.gp.J = J) (hgA : L.gp.Ac = S.Amp) (hgV : L.gp.KV = KV)
    (hg4 : L.gp.K40 = K40) (hq' : 0 ≤ q ∧ q < 1) (hord : S.sc.orders = {k})
    (hdw : ∀ m s, S.sc.dw m s = δ) (hA : ∀ s, S.sc.A s = S.Amp) (hA1 : 1 ≤ S.Amp)
    (hAi : Ai₀ ≤ S.Amp)
    (hLs : ∀ s, S.sc.Lfun s = Lf) (hLu : Lf ^ 2 ≤ 1 / L.γ) (hk1 : (1 : ℝ) ≤ k)
    (hsup : ((S.sc.orders.sup id : ℕ) : ℝ) = k) (hKV : KV * C₀ ^ 2 ≤ CB) (hCB : 1 ≤ CB)
    (hC₀ : 5 < C₀) (hSC : S.C₀ = C₀) (hHc : S.Hc 60 ≤ K60) (h60 : 60 ∈ c.low)
    (hN0c : N0c ≤ L.Ng) (hmesh' : L.g.MeshCond L.Ng (2 * AF + 10))
    (htr' : truncCap (Fintype.card (Site l)) n L.Ng (AF + 4) ≤ L.x)
    (hγ₀' : ∀ s, L.γ * S.sc.A s ^ (2 * (2 + dExp)) ≤ γ₀)
    (hτ'τ : ∀ ω, τ' ω ≤ τ ω) (hτ'm : ∀ j, MeasurableSet[gridPast (L.k₀ + j)] {ω | τ' ω ≤ j})
    (hτ'e : ∀ ω j, j < τ' ω → EtaBound S.sc (L.dat ω j) (L.t j) η₀)
    (hτ'g : ∀ ω t, t ≤ τ ω → L.EtaBefore S (η₀ k) ω t → t ≤ τ' ω)
    (hdet : ∀ (Ha Hs : Matrix (Site l) (Site l) ℂ) (E i a s f : ℝ)
      (da ds : RespData l) (B : Finset (Site l)) (Gi Ga : Spatial.CellGrid l) (cut : Finset ℕ),
      Ai₀ ≤ S.sc.A i →
      Ha.IsHermitian → Hs.IsHermitian → (∀ x z, (Ha x z).im = 0) → (∀ x z, (Hs x z).im = 0) →
      0 < da.β → ds.β = da.β * Real.exp (-(s - a)) → 0 < da.m → ds.m = da.m →
      S.sc.Lfun f ^ 2 ≤ da.m →
      IsPositiveRoot Ha E da.β da.ν → da.G = (fieldPencil Ha E da.β da.ν)⁻¹ →
      IsPositiveRoot Hs E ds.β ds.ν → ds.G = (fieldPencil Hs E ds.β ds.ν)⁻¹ →
      AnalyticGap (analyticQ da.G da.β) q → AnalyticGap (analyticQ ds.G ds.β) q →
      da.J 0 ≤ J → ds.J 0 ≤ J → da.J 60 ≤ K60 → ds.J 60 ≤ K60 →
      (∀ m ∈ S.sc.orders, S.sc.dw m a ^ (4 * m) * da.J (2 * m) ≤ 4) →
      (∀ m ∈ S.sc.orders, S.sc.dw m s ^ (4 * m) * ds.J (2 * m) ≤ 4) →
      i ≤ a → a ≤ s → s - a ≤ D1 → (a = i ∨ D1 - 1 / k ≤ s - a) →
      f - Real.log 2 / (2 * ((S.sc.orders.sup id : ℕ) : ℝ)) ≤ s → s ≤ f →
      S.sc.A a ≤ 2 * S.sc.A f → WindowComp S.sc da ds a s → IsRect B → B ∈ cutRects cut →
      (∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀) →
      (∀ B' : Finset (Site l), IsRect B' → (∀ b ∈ B', ∀ b' ∈ B', ds.rho b b' ≤ C₀) →
        ∑ b ∈ B', ds.mass b ≤ CB) →
      Ga.Comparable (1 / 2) 2 (ellOf da) → (∀ I, cellSet Ga I ∈ cutRects (l := l) cut) →
      (i < a → LocalTestsOn (cutRects cut) S.sc da a C₀ 1) →
      GlobalNorm da (S.sc.A a ^ 2) → GlobalNorm ds (S.sc.A s ^ 2) →
      (a = i → (∀ m ∈ S.sc.orders, S.sc.dw m i ^ (4 * m) * da.J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
        Gi.Comparable (1 / 2) 2 (1 / Real.sqrt da.h) ∧ InitCells S.sc da i Gi Cin) →
      (∃ x : Site l → ℂ, (∀ b ∉ B, x b = 0) ∧ S.sc.Lam ds.mass s x = 1 ∧
        ∃ S' ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          S.sc.Lfun s / 2 ≤ wNorm 4 ds.mass (S' *ᵥ x) ∨
          ∃ m ∈ S.sc.orders, S.sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
            ((S.sc.dw m s * rhoSet ds B y) ^ m : ℝ) * (S' *ᵥ x) y)) →
      ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * da.m /
          S.sc.Lfun f ^ 2))) ≤
        probeLaw0 da.mass B ⌈16 * CB ^ 2 * da.m * (512 * H ^ (1 / 4 : ℝ) / S.sc.Lfun f) ^ 2⌉₊
          {w | GoodStart S.sc da H a f B (probeXi da.m da.y w) ∧
            Hit S.sc ds H s f B (probeXi da.m da.y w)})
    (hcr : ∀ (k₀ kf : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (ξ : GridSpace (Site l) n Ωs → Site l → ℂ) (B : Finset (Site l))
      (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (G : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (ℰ A : Set (GridSpace (Site l) n Ωs)),
      0 < L.γ → L.γ ≤ 1 → N0c ≤ L.Ng → (l : ℝ) ^ 2 ≤ L.Ng → L.g.MeshCond L.Ng (2 * AF + 10) →
      1 ≤ L.x → truncCap (Fintype.card (Site l)) n L.Ng (AF + 4) ≤ L.x → L.x ^ 2 ≤ L.Ng →
      k₀ ≤ kf → kf ≤ n → gridTime L.g kf - gridTime L.g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      L.γ * S.sc.A (gridTime L.g k₀) ^ (2 * (2 + dExp)) ≤ γ₀ →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ a, Measurable[gridPast k₀] fun ω => ξ ω a) →
      (∀ ω, ξ ω ≠ 0) → (∀ ω, ∀ a ∉ B, ξ ω a = 0) → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (torusDist a b : ℝ) ≤ C₀ * (1 / L.γ) * Real.exp (gridTime L.g kf / 2)) →
      (∀ ω k, guard (H0 ω) k ⊆
        respGuardSet' (H0 ω) L.E L.γ q J S.Amp KV K40 ((l : ℝ) ^ 2) 8 L.g k) →
      (∀ k, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℝ) |
        p.2 ∈ guard p.1.1 k}) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ kf) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ j < τ ω, (frozenSeq L.g L.γ (guard (H0 ω)) L.x k₀ z₀ ω j).1 = true ∧
        (frozenSeq L.g L.γ (guard (H0 ω)) L.x k₀ z₀ ω j).2 ∈ guard (H0 ω) (k₀ + j) ∧
        (nodeState' H0 L.E L.γ L.g guard L.x k₀ z₀ ω j).J 60 ≤ K60 ∧
        (G j).Comparable (1 / 2) 2
          (1 / Real.sqrt (nodeState' H0 L.E L.γ L.g guard L.x k₀ z₀ ω j).h) ∧
        MatrixBounds S.sc (nodeState' H0 L.E L.γ L.g guard L.x k₀ z₀ ω j)
          (gridTime L.g (k₀ + j)) (G j)) →
      (∀ ω ∈ ℰ, ∀ j < τ ω,
        EtaBound S.sc (nodeState' H0 L.E L.γ L.g guard L.x k₀ z₀ ω j)
          (gridTime L.g (k₀ + j)) η₀) →
      (∀ ω (k : ℕ) (ζ : Site l → ℂ) (o : Bool), ζ ≠ 0 → ∀ Z ∈ guard (H0 ω) k,
        StepCaps (Y0Fun' (H0 ω) L.E L.γ H (gridTime L.g kf) B ζ o) (gridTime L.g k)
            (gridTime L.g (k + 1)) Z (Real.sqrt (L.g.stepVarN L.γ k) * L.x) (L.Ng ^ AF) ∧
        ∀ m ∈ S.sc.orders, ∀ c : ℝ, 0 < c → c ≤ max δ 1 →
          StepCaps (YmFun' (H0 ω) L.E L.γ (gridTime L.g kf) c m B ζ o) (gridTime L.g k)
            (gridTime L.g (k + 1)) Z (Real.sqrt (L.g.stepVarN L.γ k) * L.x) (L.Ng ^ AF)) →
      gridMeasure P (A ∩ ℰ ∩ {ω | GoodStart S.sc (nodeState' H0 L.E L.γ L.g guard L.x k₀ z₀ ω 0)
          H (gridTime L.g k₀) (gridTime L.g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
            Hit S.sc (nodeState' H0 L.E L.γ L.g guard L.x k₀ z₀ ω t) H (gridTime L.g (k₀ + t))
              (gridTime L.g kf) B (ξ ω)}) ≤
        ENNReal.ofReal (48 * (1 + k * (gridTime L.g kf - gridTime L.g k₀)) *
            Real.exp (-(k * (1 / L.γ)) / (204800 * B₀ ^ 2 * S.sc.Lfun (gridTime L.g k₀) ^ 2)) +
          12 * (2 * Real.exp (-L.Ng / 2))) * gridMeasure P A)
    (hcaps : ∀ ω (kf k' : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool), ζ ≠ 0 →
      ∀ Z ∈ L.guard ω k',
        StepCaps (Y0Fun' (L.H0 ω) L.E L.γ H (gridTime L.g kf) B ζ o) (gridTime L.g k')
            (gridTime L.g (k' + 1)) Z (Real.sqrt (L.g.stepVarN L.γ k') * L.x) (L.Ng ^ AF) ∧
        ∀ m ∈ S.sc.orders, ∀ c : ℝ, 0 < c → c ≤ max δ 1 →
          StepCaps (YmFun' (L.H0 ω) L.E L.γ (gridTime L.g kf) c m B ζ o) (gridTime L.g k')
            (gridTime L.g (k' + 1)) Z (Real.sqrt (L.g.stepVarN L.γ k') * L.x) (L.Ng ^ AF))
    (kfW aW : ℕ → ℕ)
    (hWr : ∀ r, L.k₀ ≤ aW r ∧ aW r ≤ kfW r ∧ kfW r ≤ L.k₀ + L.nT ∧
      gridTime L.g (kfW r) - gridTime L.g (aW r) ≤ D1)
    (hWu : ∀ u, L.k₀ ≤ u → u ≤ L.k₀ + L.nT →
      u ≤ kfW ⌈(gridTime L.g u - gridTime L.g L.k₀) / Δ'⌉₊ ∧
      gridTime L.g (kfW ⌈(gridTime L.g u - gridTime L.g L.k₀) / Δ'⌉₊) - gridTime L.g u ≤
        Δ' + μm ∧
      aW ⌈(gridTime L.g u - gridTime L.g L.k₀) / Δ'⌉₊ ≤ u ∧
      (aW ⌈(gridTime L.g u - gridTime L.g L.k₀) / Δ'⌉₊ = L.k₀ ∨
        D1 - Δ' - 2 * μm ≤
          gridTime L.g u - gridTime L.g (aW ⌈(gridTime L.g u - gridTime L.g L.k₀) / Δ'⌉₊)))
    (hD1 : 2 < D1) (hMx : Δ' + μm ≤ Real.log 2 / (2 * k)) (hrest : Δ' + 2 * μm ≤ 1 / k)
    (r : ℕ) (B : Finset (Site l)) (hB : B ∈ cutRects (l := l) L.cut)
    (V : Set (GridSpace (Site l) n Ωs))
    (hVsub : ∀ ω ∈ V, ω ∈ L.A ∧ ∃ t ≤ τ ω,
        ⌈(gridTime L.g (L.k₀ + t) - gridTime L.g L.k₀) / Δ'⌉₊ = r ∧ (L.st ω t).1 = true ∧
        (L.EtaBefore S (η₀ k) ω t ∧ (L.st ω t).2 ∈ L.guard ω (L.k₀ + t) ∧
          (L.dat ω t).J 60 ≤ K60 ∧ δ ^ (4 * k) * (L.dat ω t).J (2 * k) ≤ 4 ∧
          ∀ i' ≤ t, ∀ i ≤ i', L.t i' - L.t i ≤ D1 →
            WindowComp S.sc (L.dat ω i) (L.dat ω i') (L.t i) (L.t i')) ∧
        improve_viol S.sc (L.dat ω t) (L.t t) C₀ B) :
    gridMeasure P V ≤
      ENNReal.ofReal (Real.exp (C4 CB * σ ^ 2 * (1 / L.γ) / Lf ^ 2) *
        (48 * (1 + k * (gridTime L.g (kfW r) - gridTime L.g (aW r))) *
          Real.exp (-(k * (1 / L.γ)) / (204800 * B₀ ^ 2 * Lf ^ 2)) +
          12 * (2 * Real.exp (-L.Ng / 2)))) * gridMeasure P L.A := by
  classical
  subst hσ
  have hadm := hrun.adm
  obtain ⟨hγ, hγ1, -, -, hlN, -, hx1, -, hx2⟩ := hadm.grid
  have hBOK := hadm.base
  have hsym := hBOK.2
  have hqL : 0 ≤ L.gp.q ∧ L.gp.q < 1 := by rw [hgq]; exact hq'
  have hTm := rects_time_mono L.g
  have hTs := rects_time_strict L.g
  have hkn : L.k₀ + L.nT ≤ n := hadm.nodes
  have hk0 : (0 : ℝ) < k := by linarith
  have hguardm : ∀ kk, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℝ) | p.2 ∈ respGuardSet' p.1.1 L.E L.γ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40
        ((l : ℝ) ^ 2) 40 L.g kk} := fun kk =>
    stopRun_guard_measurable L.E L.γ hγ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40
      ((l : ℝ) ^ 2) 40 L.g kk
  have hsg : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set gd : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ) := fun H' =>
    respGuardSet' H' L.E L.γ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40 ((l : ℝ) ^ 2) 40 L.g
    with hgd
  -- the node items up to a violating node
  have hitems : ∀ ω t, t ≤ τ ω → (L.st ω t).1 = true → (L.st ω t).2 ∈ L.guard ω (L.k₀ + t) →
      (L.dat ω t).J 60 ≤ K60 → δ ^ (4 * k) * (L.dat ω t).J (2 * k) ≤ 4 → ∀ j ≤ t,
      (L.st ω j).1 = true ∧ (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) ∧ (L.dat ω j).J 60 ≤ K60 ∧
      ∀ m ∈ S.sc.orders, S.sc.dw m (L.t j) ^ (4 * m) * (L.dat ω j).J (2 * m) ≤ 4 := by
    intro ω t ht hal hgt hJ hhi j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · have hjτ : j < τ ω := lt_of_lt_of_le hlt ht
      obtain ⟨h1, h2⟩ := hrun.alive ω j hjτ
      exact ⟨h1, h2, ((hbef ω j hjτ).ceil 60 h60).trans hHc, (hbef ω j hjτ).matrix.1⟩
    · subst heq
      refine ⟨hal, hgt, hJ, fun m hm => ?_⟩
      rw [hord, Finset.mem_singleton] at hm
      rw [hm, hdw]
      exact hhi
  rcases V.eq_empty_or_nonempty with hVe | ⟨ω₁, hω₁⟩
  · rw [hVe, measure_empty]
    exact zero_le
  obtain ⟨-, t₁, ht₁, hr₁, -, -, hviol₁⟩ := hVsub ω₁ hω₁
  have hBR : IsRect B := hviol₁.1
  obtain ⟨b₀, hb₀⟩ := rects_rect_nonempty hBR
  obtain ⟨hka, hakf, hkfn, hfa⟩ := hWr r
  obtain ⟨d, had⟩ : ∃ d, aW r = L.k₀ + d := ⟨aW r - L.k₀, by omega⟩
  obtain ⟨kf, hkf⟩ : ∃ kf, kfW r = kf := ⟨_, rfl⟩
  rw [had, hkf] at hakf hfa
  rw [hkf] at hkfn
  rw [had, hkf]
  -- the window facts at a node of the window
  have hwin : ∀ t, t ≤ L.nT → ⌈(gridTime L.g (L.k₀ + t) - gridTime L.g L.k₀) / Δ'⌉₊ = r →
      L.k₀ + t ≤ kf ∧ gridTime L.g kf - L.t t ≤ Δ' + μm ∧ d ≤ t ∧
      (d = 0 ∨ D1 - Δ' - 2 * μm ≤ L.t t - L.t d) := by
    intro t htn ht
    obtain ⟨h1, h2, h3, h4⟩ := hWu (L.k₀ + t) (Nat.le_add_right _ _) (by omega)
    simp only [ht, hkf, had] at h1 h2 h3 h4
    refine ⟨h1, h2, by omega, ?_⟩
    rcases h4 with h | h
    · left; omega
    · right; exact h
  obtain ⟨hk1t, -, -, -⟩ := hwin t₁ (ht₁.trans (hrun.le_nT ω₁)) hr₁
  -- the fixed law and the history-dependent probe
  obtain ⟨Nd, hNd⟩ : ∃ N : ℕ, N = ⌈16 * CB ^ 2 * (1 / L.γ) *
      (512 * H ^ (1 / 4 : ℝ) / Lf) ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hzd, hcm, hym⟩ := rects_node_meas L.H0 L.E L.γ hγ L.g gd L.x L.k₀ L.z₀ hsym hBOK.1
    hadm.meas_z hguardm d
  set ξt : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) → Site l → ℂ := fun q =>
    improve_Xi (1 / L.γ) B b₀ (L.dat q.1 d).mass (L.dat q.1 d).y q.2 with hξt
  have hξw : ∀ w : Fin Nd → ℝ × ℂ, ∀ z,
      Measurable[gridPast (L.k₀ + d)] fun ω => ξt (ω, w) z := fun w z =>
    (rects_Xi_meas2 (mΩ := gridPast (L.k₀ + d)) (1 / L.γ) B b₀ Nd _ _ hcm hym z).2 w
  have hξf : ∀ z, Measurable fun q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) => ξt q z :=
    fun z => (rects_Xi_meas2 (1 / L.γ) B b₀ Nd _ _ (hcm.mono (gridPast_le _) le_rfl)
      (hym.mono (gridPast_le _) le_rfl) z).1
  -- the event `𝓗` of a good start at the restart and a hit in the window
  set ℋ : Set (GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ)) := {q | d ≤ τ' q.1 ∧ q.1 ∈ L.A ∧
    (L.st q.1 d).1 = true ∧ GoodStart S.sc (L.dat q.1 d) H (L.t d) (gridTime L.g kf) B (ξt q) ∧
    ∃ t', t' ≤ kf - (L.k₀ + d) ∧ d + t' ≤ τ' q.1 ∧
      Hit S.sc (L.dat q.1 (d + t')) H (L.t (d + t')) (gridTime L.g kf) B (ξt q)} with hℋdef
  have hℋm : MeasurableSet ℋ := by
    have h1 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) | d ≤ τ' q.1} :=
      measurable_fst (gridPast_le _ _ (rects_tau_ge L.k₀ τ' hτ'm d))
    have h2 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) | q.1 ∈ L.A} :=
      measurable_fst (gridPast_le _ _ hadm.meas_A)
    have h3 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) |
        (L.st q.1 d).1 = true} :=
      measurable_fst (gridPast_le _ _ (rects_st L.toRun hguardm hBOK hadm.meas_z d).2)
    have h4 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) |
        GoodStart S.sc (L.dat q.1 d) H (L.t d) (gridTime L.g kf) B (ξt q)} :=
      (rects_node_event S.sc H (gridTime L.g kf) B L.H0 L.E L.γ hγ L.g gd L.x L.k₀ L.z₀ hsym
        hBOK.1 hadm.meas_z hguardm d ξt hξf).1
    refine measurableSet_setOfPred.2 (Measurable.and (measurableSet_setOfPred.1 h1)
      (Measurable.and (measurableSet_setOfPred.1 h2) (Measurable.and
        (measurableSet_setOfPred.1 h3) (Measurable.and (measurableSet_setOfPred.1 h4)
          (Measurable.exists fun t' => ?_)))))
    refine Measurable.and measurable_const (Measurable.and ?_ ?_)
    · exact measurableSet_setOfPred.1
        (measurable_fst (gridPast_le _ _ (rects_tau_ge L.k₀ τ' hτ'm (d + t'))))
    · have h5 : MeasurableSet {q : GridSpace (Site l) n Ωs × (Fin Nd → ℝ × ℂ) |
          Hit S.sc (L.dat q.1 (d + t')) H (L.t (d + t')) (gridTime L.g kf) B (ξt q)} :=
        (rects_node_event S.sc H (gridTime L.g kf) B L.H0 L.E L.γ hγ L.g gd L.x L.k₀ L.z₀ hsym
          hBOK.1 hadm.meas_z hguardm (d + t') ξt hξf).2
      exact measurableSet_setOfPred.1 h5
  -- the lower bound of the detection at every violating trajectory
  have hV : ∀ ω ∈ V, ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 *
      (1 / L.γ) / Lf ^ 2))) ≤ improve_nu Nd {w | (ω, w) ∈ ℋ} := by
    intro ω hω
    obtain ⟨hωA, t, ht, hrt, hal, ⟨hEta, hgdt, hJt, hhi, hwc⟩, hv⟩ := hVsub ω hω
    have htn : t ≤ L.nT := ht.trans (hrun.le_nT ω)
    obtain ⟨hukf, hu2, hdt, hu4⟩ := hwin t htn hrt
    have htτ' : t ≤ τ' ω := hτ'g ω t ht hEta
    have hdτ' : d ≤ τ' ω := hdt.trans htτ'
    have hit := hitems ω t ht hal hgdt hJt hhi
    obtain ⟨hald, hgdd, hJd, hcd⟩ := hit d hdt
    obtain ⟨-, -, -, hct⟩ := hit t le_rfl
    obtain ⟨hνa, hGa, hca⟩ := rects_posRoot (hsym ω) hγ hgdd.1
    obtain ⟨hνs, hGs, -⟩ := rects_posRoot (hsym ω) hγ hgdt.1
    obtain ⟨-, hgla, -⟩ := rects_guard_facts (hsym ω) hγ hqL hgdd
    obtain ⟨-, hgls, hcapt⟩ := rects_guard_facts (hsym ω) hγ hqL hgdt
    have hTad : L.t d ≤ L.t t := hTm (show L.k₀ + d ≤ L.k₀ + t by omega)
    have hTtf : L.t t ≤ gridTime L.g kf := hTm hukf
    have hTka : L.t 0 ≤ L.t d := hTm (show L.k₀ + 0 ≤ L.k₀ + d by omega)
    have hfa' : gridTime L.g kf - L.t d ≤ D1 := hfa
    have hD1s : L.t t - L.t d ≤ D1 := by linarith
    have hk1' : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hk1
    have hdlt : 0 < d → d < t := by
      intro hd
      rcases hu4 with h | h
      · omega
      · by_contra hc
        have h1 : L.t t ≤ L.t d := hTm (show L.k₀ + t ≤ L.k₀ + d by omega)
        linarith
    have hdet' := hdet (respHam' (L.H0 ω) (L.st ω d).2) (respHam' (L.H0 ω) (L.st ω t).2) L.E
      (L.t 0) (L.t d) (L.t t) (gridTime L.g kf) (L.dat ω d) (L.dat ω t) B (L.Gs 0) (L.Gs d)
      L.cut (by rw [hA]; exact hAi) (rects_herm (hsym ω) _) (rects_herm (hsym ω) _)
      (rects_real (hsym ω) _) (rects_real (hsym ω) _)
      (by rw [rects_dat_beta]; unfold remVar; positivity)
      (by
        rw [rects_dat_beta, rects_dat_beta]
        unfold remVar
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring)
      (by rw [rects_dat_m]; positivity) (by rw [rects_dat_m, rects_dat_m])
      (by rw [hLs, rects_dat_m]; exact hLu) hνa hGa hνs hGs
      (by have h := hgdd.2.1.1; rw [hgq] at h; exact h)
      (by have h := hgdt.2.1.1; rw [hgq] at h; exact h)
      (by have h := hgdd.2.1.2.1; rw [hgJ] at h; exact h)
      (by have h := hgdt.2.1.2.1; rw [hgJ] at h; exact h)
      hJd hJt hcd hct hTka hTad hD1s
      (by
        rcases hu4 with h | h
        · left; rw [h]
        · right; linarith)
      (by rw [hsup]; linarith) hTtf (by rw [hA, hA]; linarith)
      (hwc t le_rfl d hdt hD1s) hBR hB hv.2.1
      (fun B' _ hrho => (hcapt C₀ (by linarith) B' hrho).trans
        (max_le (by rw [hgV]; exact hKV) (by linarith)))
      (by rw [rects_ellOf L hγ ω d]; exact hadm.cells d (by omega))
      (hadm.rects d (by omega))
      (fun hlt => by
        have hd0 : 0 < d := by
          rcases Nat.eq_zero_or_pos d with h0 | h0
          · rw [h0] at hlt
            exact absurd hlt (lt_irrefl _)
          · exact h0
        rw [← hSC]
        exact (hbef ω d (lt_of_lt_of_le (hdlt hd0) ht)).rect)
      (by rw [hA, ← hgA]; exact hgla) (by rw [hA, ← hgA]; exact hgls)
      (fun h => by
        have hd0 : d = 0 := by
          by_contra hd
          exact absurd h (ne_of_gt (hTs L.k₀ (L.k₀ + d) (by omega) (by omega)))
        subst hd0
        obtain ⟨h1, h2⟩ := hstart ω hωA
        refine ⟨fun m hm => ?_, ?_, h2⟩
        · rw [hord, Finset.mem_singleton] at hm
          rw [hm, hdw]
          exact h1
        · have h4 := hadm.cells 0 (Nat.zero_le _)
          rw [← rects_ellOf L hγ ω 0] at h4
          exact h4)
      hv.2.2
    rw [rects_dat_m, hLs, ← hNd] at hdet'
    have hSm : MeasurableSet {w : Fin Nd → Site l × ℂ | GoodStart S.sc (L.dat ω d) H (L.t d)
        (gridTime L.g kf) B (probeXi (1 / L.γ) (L.dat ω d).y w) ∧
        Hit S.sc (L.dat ω t) H (L.t t) (gridTime L.g kf) B
          (probeXi (1 / L.γ) (L.dat ω d).y w)} :=
      (rects_fixed_event S.sc H (gridTime L.g kf) B L.H0 L.E L.γ hγ L.g gd L.x L.k₀ L.z₀ hsym
        ω d _ (rects_probeXi_meas _ _ Nd)).1.inter
      (rects_fixed_event S.sc H (gridTime L.g kf) B L.H0 L.E L.γ hγ L.g gd L.x L.k₀ L.z₀ hsym
        ω t _ (rects_probeXi_meas _ _ Nd)).2
    rw [rects_law_eq (L.dat ω d).mass hca B hb₀ Nd _ hSm] at hdet'
    refine hdet'.trans (measure_mono ?_)
    rintro w ⟨hgs', hhit⟩
    have hne : probeXi (1 / L.γ) (L.dat ω d).y
        (improve_psi (pi0 (L.dat ω d).mass B) B b₀ w) ≠ 0 :=
      fun h0 => rects_not_hit_zero S.sc _ H _ _ B (h0 ▸ hhit)
    have hξ : ξt (ω, w) = probeXi (1 / L.γ) (L.dat ω d).y
        (improve_psi (pi0 (L.dat ω d).mass B) B b₀ w) :=
      rects_Xi_eq _ B b₀ _ _ w hne
    simp only [hℋdef, Set.mem_ofPred_eq]
    rw [hξ]
    refine ⟨hdτ', hωA, hald, hgs', t - d, by omega, by omega, ?_⟩
    rw [show d + (t - d) = t by omega]
    exact hhit
  -- the crossing bound at every fixed draw, restarted at `k₀ + d`
  have hb : ∀ w : Fin Nd → ℝ × ℂ, gridMeasure P (Set.univ ∩ {ω | (ω, w) ∈ ℋ}) ≤
      ENNReal.ofReal (48 * (1 + k * (gridTime L.g kf - gridTime L.g (L.k₀ + d))) *
        Real.exp (-(k * (1 / L.γ)) / (204800 * B₀ ^ 2 * Lf ^ 2)) +
        12 * (2 * Real.exp (-L.Ng / 2))) * gridMeasure P L.A := by
    intro w
    set A' : Set (GridSpace (Site l) n Ωs) :=
      L.A ∩ ({ω | d ≤ τ' ω} ∩ {ω | (L.st ω d).1 = true}) with hA'
    have hspan' : gridTime L.g kf - gridTime L.g (L.k₀ + d) ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
      have h1 := hTm hkfn
      have h2 := hTm (show L.k₀ ≤ L.k₀ + d by omega)
      have h3 : gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀ ≤ L.p := hadm.len
      have h4 : L.p ≤ 1 + Real.log ((l : ℝ) ^ 2) := hadm.p_le
      linarith
    have hdiam : ∀ a ∈ B, ∀ b ∈ B,
        (torusDist a b : ℝ) ≤ C₀ * (1 / L.γ) * Real.exp (gridTime L.g kf / 2) :=
      fun a ha b hb => rects_dist_le (L.H0 ω₁) L.E L.γ C₀ _ _ hγ _ a b (hviol₁.2.1 a ha b hb)
        (hTm hk1t)
    have hτm : ∀ j, MeasurableSet[gridPast (L.k₀ + d + j)]
        {ω : GridSpace (Site l) n Ωs | min (τ' ω - d) (kf - (L.k₀ + d)) ≤ j} := by
      intro j
      have e : {ω : GridSpace (Site l) n Ωs | min (τ' ω - d) (kf - (L.k₀ + d)) ≤ j} =
          {ω | τ' ω ≤ d + j} ∪ {_ω | kf - (L.k₀ + d) ≤ j} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, min_le_iff]
        constructor <;> intro h <;> omega
      rw [e, add_assoc]
      refine (hτ'm (d + j)).union ?_
      by_cases hK : kf - (L.k₀ + d) ≤ j
      · simp only [hK, Set.ofPred_true]
        exact @MeasurableSet.univ _ (gridPast (L.k₀ + (d + j)))
      · simp only [hK, Set.ofPred_false]
        exact @MeasurableSet.empty _ (gridPast (L.k₀ + (d + j)))
    have hAm' : MeasurableSet[gridPast (L.k₀ + d)] A' :=
      (gridPast_mono (Nat.le_add_right _ _) _ hadm.meas_A).inter
        ((rects_tau_ge L.k₀ τ' hτ'm d).inter (rects_st L.toRun hguardm hBOK hadm.meas_z d).2)
    have hcr' := hcr (L.k₀ + d) kf
      (fun ω => (frozenSeq L.g L.γ (gd (L.H0 ω)) L.x L.k₀ L.z₀ ω d).2) L.H0
      (fun ω => ξt (ω, w)) B gd (fun j => L.Gs (d + j))
      (fun ω => min (τ' ω - d) (kf - (L.k₀ + d))) Set.univ A' hγ hγ1 hN0c hlN hmesh' hx1 htr'
      hx2 (by omega) (hkfn.trans hkn) hspan' (hγ₀' _) hzd
      (hBOK.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hsym (hξw w)
      (fun ω => rects_Xi_ne _ _ _ _ _ _) (fun ω a ha => rects_Xi_supp _ B hb₀ _ _ _ a ha)
      ⟨b₀, hb₀⟩ hdiam
      (fun ω kk Z hZ => by
        have h := highClosure_guard_sub (L.H0 ω) L.E L.γ hγ L.gp.q L.gp.J L.gp.Ac L.gp.KV
          L.gp.K40 ((l : ℝ) ^ 2) L.g kk hZ
        rw [hgq, hgJ, hgA, hgV, hg4] at h
        exact h)
      hguardm hτm
      (fun ω => by
        have := min_le_right (τ' ω - d) (kf - (L.k₀ + d))
        omega)
      hAm'
      (fun ω hω j hj => by
        have hj' : j < τ' ω - d := lt_of_lt_of_le hj (min_le_left _ _)
        have hjτ : d + j < τ ω := lt_of_lt_of_le (by omega) (hτ'τ ω)
        obtain ⟨hf, hs⟩ := rects_node_restart L.H0 L.E L.γ L.g gd L.x L.k₀ d L.z₀ ω hω.2.2 j
        have h4 := hadm.cells (d + j) (hjτ.le.trans (hrun.le_nT ω))
        rw [← rects_ellOf L hγ ω (d + j)] at h4
        obtain ⟨h1, h2⟩ := hrun.alive ω (d + j) hjτ
        rw [hf, hs, add_assoc]
        exact ⟨h1, h2, ((hbef ω (d + j) hjτ).ceil 60 h60).trans hHc, h4,
          (hbef ω (d + j) hjτ).matrix⟩)
      (fun ω _ j hj => by
        have hj' : j < τ' ω - d := lt_of_lt_of_le hj (min_le_left _ _)
        have hdj : d + j < τ' ω := by omega
        have hal : (L.st ω d).1 = true :=
          (hrun.alive ω d (lt_of_lt_of_le (by omega) (hτ'τ ω))).1
        obtain ⟨-, hs⟩ := rects_node_restart L.H0 L.E L.γ L.g gd L.x L.k₀ d L.z₀ ω hal j
        rw [hs, add_assoc]
        exact hτ'e ω (d + j) hdj)
      (fun ω kk ζ o hζ Z hZ => hcaps ω kf kk B ζ o hζ Z hZ)
    refine le_trans (measure_mono ?_) (hcr'.trans ?_)
    · rintro ω ⟨-, hω⟩
      simp only [hℋdef, Set.mem_ofPred_eq] at hω
      obtain ⟨hdτ, hAω, hal, hgs, t', ht'1, ht'2, hhit⟩ := hω
      have hA'ω : ω ∈ A' := ⟨hAω, hdτ, hal⟩
      obtain ⟨-, h0⟩ := rects_node_restart L.H0 L.E L.γ L.g gd L.x L.k₀ d L.z₀ ω hal 0
      obtain ⟨-, ht⟩ := rects_node_restart L.H0 L.E L.γ L.g gd L.x L.k₀ d L.z₀ ω hal t'
      refine ⟨⟨hA'ω, Set.mem_univ _⟩, ?_, t', le_min (by omega) ht'1, ?_⟩
      · rw [h0, add_zero]
        exact hgs
      · rw [ht, add_assoc]
        exact hhit
    · rw [hLs]
      exact mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
  -- the Fubini step
  have hp0 : ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 *
      (1 / L.γ) / Lf ^ 2))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hfub := rects_fubini (gridMeasure P) (improve_nu Nd) V Set.univ (Set.subset_univ _) ℋ
    hℋm _ _ hp0 ENNReal.ofReal_ne_top hV hb
  refine hfub.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

end Piece

/-! ### The local tests on the admitted rectangles -/

set_option maxHeartbeats 500000 in
-- The detection, the crossing and the count over windows and rectangles are combined in one
-- argument.
/-- §15.5 [sub:continuation-5]: all local tests on the admitted rectangles improve to half of their
bounds, at a node where the node bounds hold. `k` is large in terms of the low constants; the
window length `D₁` and the amplitude come after `δ` and `λ_op`; the number of rectangles is
`e^{O(p)}`. -/
theorem leg_rects (c : LegLow) (hc : c.Ok) (q J K60 KV K40 CB C₀ : ℝ) (hq : 0 < q ∧ q < 1)
    (hJ : 1 ≤ J) (hCB : 1 ≤ CB) (hKV : KV * C₀ ^ 2 ≤ CB) (hC₀ : 5 < C₀) :
    ∃ k₀ : ℕ, 600 ≤ k₀ ∧ ∀ k ≥ k₀, ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ δ lam : ℝ, 0 < δ → 0 < lam → lam ≤ 1 →
    ∃ D₁ Amin : ℝ, 2 < D₁ ∧ ∀ Cin : ℝ, ∃ Ai : ℝ, ∀ S : LegStop, S.Ok c.low →
      S.gp = ⟨q, J, S.Amp, KV, K40⟩ → (S.k = k ∧ S.δ = δ ∧ S.lam = lam) →
      (S.C₀ = C₀ ∧ S.D₁ = D₁ ∧ S.Hc 60 ≤ K60) → (Amin ≤ S.Amp ∧ Ai ≤ S.Amp) → ∀ D : ℝ, 0 < D →
      LegFails c S.gp S.η₀ D (fun _ _ _ _ _ L τ => L.Before c S τ ∧ ∀ ω ∈ L.A,
          δ ^ (4 * k) * (L.dat ω 0).J (2 * k) ≤ 10 ^ (-12 : ℤ) ∧
            InitCells S.sc (L.dat ω 0) (L.t 0) (L.Gs 0) Cin)
        fun _ _ _ _ _ L ω j => (L.EtaBefore S η₁ ω j ∧ (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) ∧
            (L.dat ω j).J 60 ≤ K60 ∧ δ ^ (4 * k) * (L.dat ω j).J (2 * k) ≤ 4 ∧
            ∀ i' ≤ j, ∀ i ≤ i', L.t i' - L.t i ≤ D₁ →
              WindowComp S.sc (L.dat ω i) (L.dat ω i') (L.t i) (L.t i')) ∧
          ¬ LocalTestsOn (cutRects L.cut) S.sc (L.dat ω j) (L.t j) C₀ (1 / 2) := by
  classical
  have hq' : 0 ≤ q ∧ q < 1 := ⟨hq.1.le, hq.2⟩
  obtain ⟨Dc, hDc, hcr1⟩ := probe_crossing'' q J K60 KV K40 (1 / 2) 2 C₀ hq' hJ
    ⟨by norm_num, by norm_num⟩
  obtain ⟨Dd, hDd, hdt1⟩ := detect_rects q J K60 KV CB C₀ (1 / 2) 2 hq' hJ hCB hC₀
    ⟨by norm_num, by norm_num⟩
  -- the low threshold `H`
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 10 ^ 14 * (1 + J + (1 + max Dc Dd ^ 2) * max K60 0) :=
    ⟨_, rfl⟩
  have hKm0 : 0 ≤ max K60 0 := le_max_right _ _
  have hthr : ∀ D' : ℝ, 0 < D' → D' ≤ max Dc Dd →
      10 ^ 14 * (1 + J + (1 + D' ^ 2) * K60) ≤ H := by
    intro D' hD' hle
    have h1 : D' ^ 2 ≤ max Dc Dd ^ 2 := pow_le_pow_left₀ hD'.le hle 2
    have h2 : (1 + D' ^ 2) * K60 ≤ (1 + D' ^ 2) * max K60 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h3 : (1 + D' ^ 2) * max K60 0 ≤ (1 + max Dc Dd ^ 2) * max K60 0 :=
      mul_le_mul_of_nonneg_right (by linarith) hKm0
    rw [hH]
    linarith
  have hH0 : 0 < H := by
    have : 0 ≤ (1 + max Dc Dd ^ 2) * max K60 0 := by positivity
    rw [hH]
    linarith
  obtain ⟨B₀, hB₀, hcr2⟩ := hcr1 H (hthr Dc hDc (le_max_left _ _))
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 512 * H ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hC4 : 0 < C4 CB := by
    unfold C4
    have := detect_C3_pos
    positivity
  -- the order `k`
  refine ⟨max 600 (⌈(C4 CB * σ ^ 2 + 1) * (204800 * 64 * B₀ ^ 2)⌉₊ + 1), le_max_left _ _,
    fun k hk => ?_⟩
  have hk600 : 600 ≤ k := (le_max_left _ _).trans hk
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hkc : C4 CB * σ ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : ⌈(C4 CB * σ ^ 2 + 1) * (204800 * 64 * B₀ ^ 2)⌉₊ + 1 ≤ k :=
      (le_max_right _ _).trans hk
    have h2 := Nat.le_ceil ((C4 CB * σ ^ 2 + 1) * (204800 * 64 * B₀ ^ 2))
    have h3 : ((⌈(C4 CB * σ ^ 2 + 1) * (204800 * 64 * B₀ ^ 2)⌉₊ + 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast h1
    push_cast at h3
    linarith
  obtain ⟨η₀, hη₀, hcr3⟩ := hcr2 k hk600
  refine ⟨η₀ k, hη₀ k, fun δ lam hδ hlo0 hlo1 => ?_⟩
  obtain ⟨D1, hD1, Amd, hdt2⟩ := hdt1 H (hthr Dd hDd (le_max_right _ _)) k δ lam hk600 hδ hlo0
    hlo1
  obtain ⟨Amc, γ₀, hγ₀, hcr4⟩ := hcr3 δ lam hδ hlo0 hlo1
  refine ⟨D1, max Amc Amd, hD1, fun Cin => ?_⟩
  obtain ⟨Ai₀, hdt3⟩ := hdt2 Cin
  refine ⟨Ai₀, fun S hS hgp hSk ⟨hSC, _, hHc⟩ ⟨hAm, hAi⟩ D hD => ?_⟩
  obtain ⟨⟨hsk, hord, hdw, hA, hsl⟩, hval⟩ := rects_sched hS hSk
  have hA1 : 1 ≤ S.Amp := hS.amp.1
  have hcrA := hcr4 S.Amp hA1
  have hdt4 := hdt3 S.sc S.Amp hval hsk hsl ((le_max_right _ _).trans hAm)
  obtain ⟨AFs, hsc⟩ := highClosure_stepCaps q hq' c.aH H hH0 k (max δ 1)
  -- the constants of the union bound
  have hdE : (0 : ℝ) ≤ 2 + dExp := by unfold dExp; norm_num
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℝ, Lf = lam * S.Amp ^ (2 + dExp) := ⟨_, rfl⟩
  have hApow : 1 ≤ S.Amp ^ (2 + dExp) := Real.one_le_rpow hA1 hdE
  have hlamLf : lam ≤ Lf := by rw [hLf]; nlinarith
  have hLf0 : 0 < Lf := hlo0.trans_le hlamLf
  have hLs : ∀ s, S.sc.Lfun s = Lf := fun s => by
    unfold Schedule.Lfun
    rw [hsl, hA, hLf]
  obtain ⟨Aγ, hAγ⟩ : ∃ Aγ : ℝ, Aγ = S.Amp ^ (2 * (2 + dExp)) := ⟨_, rfl⟩
  have hAγ0 : 0 < Aγ := by rw [hAγ]; exact Real.rpow_pos_of_pos (by linarith) _
  have hClab : 0 ≤ c.Clab := hc.lab
  have hl2304 : 0 ≤ Real.log (2304 * (k : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  obtain ⟨ε₁, hε₁, hun⟩ := rects_union (D := D + Real.log (2304 * (k : ℝ) ^ 2)) hClab
    (by linarith) (pow_pos hLf0 2)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (γ₀ / Aγ) (1 / Lf ^ 2)) ε₁ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min (div_pos hγ₀ hAγ0) (by positivity)) hε₁
  refine ⟨ε, hε0, max AFs 0, fun AF hAF => ?_⟩
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨N0c, hN0c⟩ := hcrA AF hAF0
  have hN0c := hN0c S.sc S.Amp hval hsk hsl ((le_max_left _ _).trans hAm)
  obtain ⟨N0s, hN0s⟩ := hsc AF ((le_max_left _ _).trans hAF)
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℝ, n0 = 4 * c.Clab + D + 1 := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ cg : ℝ, cg = C4 CB * σ ^ 2 / lam ^ 2 := ⟨_, rfl⟩
  have hcg0 : 0 ≤ cg := by rw [hcg]; positivity
  obtain ⟨Ntr, -, hNtr⟩ := rects_grid cg (1152 * (1 + k) * Real.exp n0) n0 hcg0 (by positivity)
  refine ⟨max (max N0c N0s) (max Ntr (100 * k)), ?_⟩
  intro l _ n Ωs _ P _ L τ hrun ⟨hbef, hstart⟩
  have hadm := hrun.adm
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx1, htr, hx2⟩ := hadm.grid
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hNg1 : 1 ≤ L.Ng := hV1.trans hlN
  have hp1 : 1 ≤ L.p := hadm.one_le_p
  have hpV : L.p ≤ 1 + Real.log ((l : ℝ) ^ 2) := hadm.p_le
  have hgp' : L.gp = ⟨q, J, S.Amp, KV, K40⟩ := hrun.gp_eq.trans hgp
  have hgq : L.gp.q = q := by rw [hgp']
  have hgJ : L.gp.J = J := by rw [hgp']
  have hgA : L.gp.Ac = S.Amp := by rw [hgp']
  have hgV : L.gp.KV = KV := by rw [hgp']
  have hg4 : L.gp.K40 = K40 := by rw [hgp']
  have hqL : 0 ≤ L.gp.q ∧ L.gp.q < 1 := by rw [hgq]; exact hq'
  have hBOK := hadm.base
  have hpu : ∀ e : ℝ, ε ≤ e → L.p ≤ e * L.uSize := fun e he =>
    hadm.p_small.trans (mul_le_mul_of_nonneg_right he hu.le)
  have hγ₀' : ∀ s, L.γ * S.sc.A s ^ (2 * (2 + dExp)) ≤ γ₀ := fun s => by
    have h1 : 1 ≤ γ₀ / Aγ * L.uSize :=
      hp1.trans (hpu _ (by rw [hε]; exact (min_le_left _ _).trans (min_le_left _ _)))
    have h2 : L.γ * L.uSize = 1 := by unfold Leg.uSize; field_simp
    have h3 : L.γ ≤ γ₀ / Aγ := by
      calc L.γ = L.γ * 1 := (mul_one _).symm
        _ ≤ L.γ * (γ₀ / Aγ * L.uSize) := mul_le_mul_of_nonneg_left h1 hγ.le
        _ = γ₀ / Aγ * (L.γ * L.uSize) := by ring
        _ = γ₀ / Aγ := by rw [h2, mul_one]
    rw [hA, ← hAγ]
    exact (le_div_iff₀ hAγ0).1 h3
  have hLu : Lf ^ 2 ≤ L.uSize := by
    have h1 : 1 ≤ 1 / Lf ^ 2 * L.uSize :=
      hp1.trans (hpu _ (by rw [hε]; exact (min_le_left _ _).trans (min_le_right _ _)))
    rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos hLf0 2), one_mul] at h1
    exact h1
  obtain ⟨hcard, hU⟩ := hun l L.cut L.p L.uSize hp1
    (hpu _ (by rw [hε]; exact min_le_right _ _)) hadm.cuts
  obtain ⟨-, hu2, -⟩ := Leg.sizes hε0 L hadm
  have hul : L.uSize ≤ l := (pow_le_pow_iff_left₀ hu.le (by positivity) two_ne_zero).1 hu2
  have huN : 1 / L.γ ≤ Real.sqrt L.Ng := hul.trans (Real.le_sqrt_of_sq_le hlN)
  -- the stop at the first violation of the weighted Markov bound
  obtain ⟨σs, hσs⟩ : ∃ σs : GridSpace (Site l) n Ωs → ℕ, σs = firstBad (fun j ω =>
    ¬ EtaBound S.sc (L.dat ω j) (L.t j) fun _ => η₀ k) L.nT := ⟨_, rfl⟩
  have hσm : ∀ j, MeasurableSet[gridPast (L.k₀ + j)] {ω | σs ω ≤ j} := fun j => by
    rw [hσs]
    exact firstBad_measurable gridPast gridPast_mono _ L.nT L.k₀
      (fun i => rects_eta_meas L.toRun hγ hBOK hadm.meas_z S.sc _ i) j
  have hσb : ∀ ω j, j < σs ω → EtaBound S.sc (L.dat ω j) (L.t j) η₀ := fun ω j hj => by
    have h1 : EtaBound S.sc (L.dat ω j) (L.t j) fun _ => η₀ k := by
      by_contra hbad
      have hle : σs ω ≤ L.nT := by rw [hσs]; exact firstBad_le _ _ ω
      have h2 : σs ω ≤ j := by
        rw [hσs]
        exact (firstBad_le_iff _ _ ω j).2 (Or.inr ⟨j, le_rfl, (hj.trans_le hle).le, hbad⟩)
      omega
    intro m hm
    have hmk : m = k := by rwa [hord, Finset.mem_singleton] at hm
    have h2 := h1 m hm
    rw [← hmk] at h2
    exact h2
  have hσg : ∀ ω j, j ≤ L.nT → L.EtaBefore S (η₀ k) ω j → j ≤ σs ω := fun ω j hj hE => by
    by_contra hlt
    have h1 : σs ω ≤ j - 1 := by omega
    rw [hσs] at h1
    rcases (firstBad_le_iff _ _ ω (j - 1)).1 h1 with h2 | ⟨i, h2, -, h3⟩
    · omega
    · exact h3 (hE i (by omega))
  obtain ⟨τ', hτ'⟩ : ∃ τ' : GridSpace (Site l) n Ωs → ℕ, τ' = fun ω => min (τ ω) (σs ω) :=
    ⟨_, rfl⟩
  have hτ'τ : ∀ ω, τ' ω ≤ τ ω := fun ω => by rw [hτ']; exact min_le_left _ _
  have hτ'σ : ∀ ω, τ' ω ≤ σs ω := fun ω => by rw [hτ']; exact min_le_right _ _
  have hτ'm : ∀ j, MeasurableSet[gridPast (L.k₀ + j)] {ω | τ' ω ≤ j} := fun j => by
    have e1 : {ω | τ' ω ≤ j} = {ω | τ ω ≤ j} ∪ {ω | σs ω ≤ j} := by
      ext ω
      simp [hτ', min_le_iff]
    rw [e1]
    exact (hrun.stop.1 j).union (hσm j)
  -- the node times and the windows
  have hTm : Monotone (gridTime L.g) := rects_time_mono L.g
  have hTs := rects_time_strict L.g
  have hkn : L.k₀ + L.nT ≤ n := hadm.nodes
  have hsp0 : 0 ≤ gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀ :=
    sub_nonneg.2 (hTm (Nat.le_add_right _ _))
  have hspp : gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀ ≤ L.p := hadm.len
  obtain ⟨hMx, hrest, hΔ2⟩ := rects_consts k k hk1' hk0 (by linarith)
  have hsup : ((S.sc.orders.sup id : ℕ) : ℝ) = k := by
    simp only [hord, Finset.sup_singleton, id_eq]
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ' : ℝ, Δ' = Real.log 2 / (16 * k) := ⟨_, rfl⟩
  obtain ⟨μm, hμm⟩ : ∃ μm : ℝ, μm = 1 / (100 * k) := ⟨_, rfl⟩
  rw [← hΔ', ← hμm] at hMx hΔ2
  rw [← hΔ', ← hμm] at hrest
  have hΔpos : 0 < Δ' := by have := Real.log_two_gt_d9; rw [hΔ']; positivity
  have hμpos : 0 < μm := by rw [hμm]; positivity
  have hNgk : 100 * (k : ℝ) ≤ L.Ng :=
    ((le_max_right Ntr (100 * (k : ℝ))).trans (le_max_right (max N0c N0s) _)).trans hN0
  have hstep : ∀ u, gridTime L.g (u + 1) - gridTime L.g u ≤ μm := by
    intro u
    refine (rects_time_step L.g u).trans (max_le ?_ hμpos.le)
    have hm0 : L.g.mesh ≤ L.Ng ^ (-(2 * AF + 36)) := hmesh
    have h2 : L.Ng ^ (-(2 * AF + 36)) ≤ L.Ng ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith only [hAF0])
    have h3 : L.Ng ^ (-(1 : ℝ)) ≤ μm := by
      rw [Real.rpow_neg_one, hμm, one_div]
      exact inv_anti₀ (by positivity) hNgk
    exact le_trans (le_trans hm0 h2) h3
  obtain ⟨kfW, aW, hWr, hWu⟩ := rects_window (gridTime L.g) (L.k₀ + L.nT) L.k₀
    (Nat.le_add_right _ _) hTm (fun i j hij hj => hTs i j hij (hj.trans hkn)) μm Δ' D1 hstep
    hΔpos (by linarith only [hΔ2, hD1])
  obtain ⟨R, hR⟩ : ∃ R : ℕ,
      R = ⌈(gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀) / Δ'⌉₊ := ⟨_, rfl⟩
  -- the violations by window and rectangle
  obtain ⟨Vp, hVp⟩ : ∃ Vp : ℕ → Finset (Site l) → Set (GridSpace (Site l) n Ωs),
      Vp = fun r B => L.A ∩ {ω | ∃ t ≤ τ ω,
        ⌈(gridTime L.g (L.k₀ + t) - gridTime L.g L.k₀) / Δ'⌉₊ = r ∧ (L.st ω t).1 = true ∧
        (L.EtaBefore S (η₀ k) ω t ∧ (L.st ω t).2 ∈ L.guard ω (L.k₀ + t) ∧
          (L.dat ω t).J 60 ≤ K60 ∧ δ ^ (4 * k) * (L.dat ω t).J (2 * k) ≤ 4 ∧
          ∀ i' ≤ t, ∀ i ≤ i', L.t i' - L.t i ≤ D1 →
            WindowComp S.sc (L.dat ω i) (L.dat ω i') (L.t i) (L.t i')) ∧
        improve_viol S.sc (L.dat ω t) (L.t t) C₀ B} := ⟨_, rfl⟩
  -- the bound per window and rectangle
  obtain ⟨Pc, hPc⟩ : ∃ Pc : ℝ, Pc = 48 * (1 + k * L.p) * Real.exp (-(1 / L.γ) / Lf ^ 2) +
      24 * Real.exp (cg * Real.sqrt L.Ng - L.Ng / 2) := ⟨_, rfl⟩
  have hpiece : ∀ r ∈ Finset.range (R + 1), ∀ B ∈ cutRects (l := l) L.cut,
      gridMeasure P (Vp r B) ≤ ENNReal.ofReal Pc * gridMeasure P L.A := by
    intro r _ B hB
    have hNg1' : 1 ≤ L.Ng := hNg1
    have hmesh' : L.g.MeshCond L.Ng (2 * AF + 10) :=
      hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1' (by linarith only [hAF0]))
    have htr' : truncCap (Fintype.card (Site l)) n L.Ng (AF + 4) ≤ L.x :=
      (rects_truncCap_mono _ _ hNg1' (le_max_right (D + 2) (AF + 4))).trans htr
    have hN0c' : N0c ≤ L.Ng :=
      ((le_max_left N0c N0s).trans (le_max_left _ (max Ntr (100 * (k : ℝ))))).trans hN0
    have hszs : GridSizes l L.γ L.g L.Ng L.x N0s AF D :=
      ⟨hγ, hγ1, hγl, ((le_max_right N0c N0s).trans
        (le_max_left _ (max Ntr (100 * (k : ℝ))))).trans hN0, hlN, hmesh, hx1, htr, hx2⟩
    have hcaps := fun ω kf kk B ζ o hζ Z hZ =>
      hN0s l n Ωs L.toRun L.Ng D S.sc hszs hadm.energy hgq hadm.norm hadm.time
        (fun m hm => by rw [hord, Finset.mem_singleton] at hm; exact hm.le) ω kf kk B ζ o hζ Z hZ
    have hτ'g : ∀ ω t, t ≤ τ ω → L.EtaBefore S (η₀ k) ω t → t ≤ τ' ω := fun ω t ht hE => by
      rw [hτ']
      exact le_min ht (hσg ω t (ht.trans (hrun.le_nT ω)) hE)
    have hle := rects_piece c S q J K60 KV K40 CB C₀ H σ B₀ γ₀ Lf D1 Ai₀ Cin N0c AF δ Δ' μm ε
      (max (max N0c N0s) (max Ntr (100 * k))) D k η₀ P L τ τ' hσ hrun hbef hstart hgq hgJ hgA
      hgV hg4 hq' hord hdw hA hA1 hAi hLs hLu hk1' hsup hKV hCB hC₀ hSC hHc hc.orders.2.1 hN0c'
      hmesh' htr' hγ₀' hτ'τ hτ'm (fun ω j hj => hσb ω j (lt_of_lt_of_le hj (hτ'σ ω))) hτ'g
      (hdt4 l) (hN0c l L.E L.γ n Ωs P L.g L.Ng L.x) hcaps kfW aW hWr hWu hD1 hMx hrest r B hB
      (Vp r B) (fun ω h => by rw [hVp] at h; exact h)
    refine hle.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    obtain ⟨hka, hakf, hkfn, -⟩ := hWr r
    have hTd0 : 0 ≤ gridTime L.g (kfW r) - gridTime L.g (aW r) := sub_nonneg.2 (hTm hakf)
    have hTd : gridTime L.g (kfW r) - gridTime L.g (aW r) ≤ L.p := by
      have h1 := hTm hkfn
      have h2 := hTm hka
      linarith only [h1, h2, hspp]
    rw [hPc, hcg]
    exact rects_piece_le (C4 CB) σ (1 / L.γ) k B₀ Lf Lf Lf lam _ L.p L.Ng hC4.le hB₀
      (one_div_pos.2 hγ) hlo0 hlamLf le_rfl hLf0 (by nlinarith only [sq_nonneg Lf]) hk0.le hkc
      hTd0 hTd huN
  -- the cover and the sum
  have hU' : ((cutRects (l := l) L.cut).card : ℝ) * ((1 + L.p) ^ 2 *
      Real.exp (-(1 / L.γ) / Lf ^ 2)) ≤
      Real.exp (-((D + Real.log (2304 * (k : ℝ) ^ 2)) * L.p)) := by
    rw [neg_div]
    exact hU
  have hpN : L.p ≤ 1 + Real.log L.Ng := by
    have := Real.log_le_log (lt_of_lt_of_le one_pos hV1) hlN
    linarith only [this, hpV]
  have hgr : 1152 * (1 + k) * Real.exp n0 * L.Ng ^ n0 *
      Real.exp (cg * Real.sqrt L.Ng - L.Ng / 2) ≤ 1 :=
    hNtr L.Ng (((le_max_left Ntr (100 * (k : ℝ))).trans (le_max_right (max N0c N0s) _)).trans hN0)
  have hnum := rects_num k L.p L.Ng D c.Clab n0 cg (1 / L.γ) Lf
    (gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀) ((cutRects (l := l) L.cut).card) R hk1' hp1
    hNg1 hpN hClab hD hsp0 hspp (by rw [hR, hΔ']) (Nat.cast_nonneg _) hcard hU' hn0 hgr
  rw [← hPc] at hnum
  refine rects_sum (gridMeasure P) L.A _ Vp R (cutRects (l := l) L.cut) Pc _ ?_ hpiece hnum
  rintro ω ⟨hωA, -, t, ht, hal, hit, hLT⟩
  have htn : t ≤ L.nT := ht.trans (hrun.le_nT ω)
  obtain ⟨hcpos, -, -⟩ := rects_guard_facts (hBOK.2 ω) hγ hqL hit.2.1
  obtain ⟨B, hBf, hB⟩ := rects_viol_of (cutRects L.cut) S.sc (L.dat ω t) (L.t t) C₀ hcpos
    (by rw [hA]; linarith only [hA1]) (fun B hB hne => rects_cut_isRect hB hne) hLT
  simp only [Set.mem_iUnion]
  refine ⟨⌈(gridTime L.g (L.k₀ + t) - gridTime L.g L.k₀) / Δ'⌉₊,
    Finset.mem_range.2 (Nat.lt_succ_of_le ?_), B, hBf, ?_⟩
  · rw [hR]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (hTm (by omega)) _) hΔpos.le)
  · rw [hVp]
    exact ⟨hωA, t, ht, rfl, hal, hit, hB⟩

end AndersonEdge
