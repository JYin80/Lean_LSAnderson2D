module

public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Stage.ScTestsField
public import Anderson2D.Stage.StepTestsE
public import Anderson2D.Stage.RowTestsE
public import Anderson2D.PathWarm.StartPot
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TwRowNode
public import Anderson2D.Stage.CellsJoin

/-!
# The probabilities of Proposition 8

The start event of Proposition 8 [wa:prop] belongs to the past at the first join and has probability
at least `1 − 2𝔪^{−D_*}`; the tests of a stage, collected from the step units and the scalar,
smoothing and row pieces, fail with conditional probability at most `𝔪^{−D_*}`; the reached
histories and the rejections of the stages are events of the past at the joins.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.PathWarm

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The successful history of §13 is an event of the past -/

section Passive

variable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The passive bound (13.6) [cl:passive] is Borel on a set of positive root data. -/
theorem prop_passive_meas (h : TsEvent_DatOK d m₀ β₀) {U : Set Ω} (hU : MeasurableSet U)
    (hpos : ∀ ω ∈ U, TsEvent_Pos (d ω)) (Ca : ℝ) :
    MeasurableSet (U ∩ {ω | PassiveBound (d ω) Ca}) := by
  have hmass : Measurable fun ω => (d ω).mass := measurable_pi_iff.mpr (tsEvent_mass h)
  have hC : Measurable fun ω => (d ω).C := Measurable.of_eval_matrix _ (tsEvent_C h)
  have h5 := tsEventMeas_width5_meas h Ca
  have h3 : MeasurableSet (U ∩ {ω | ∀ w : ℝ, 1 ≤ w →
      MixLe (d ω).mass (passiveN (d ω).C w) (Ca * Real.sqrt ((d ω).m / w))}) := by
    refine tsEvent_forall_rat hU (fun q _ => ?_) (fun ω hω hq w hw => ?_)
    · have := hU.inter (tsEvent_mixLe_meas hmass (tsEvent_passiveN_meas hC (q : ℝ))
        (Ca * Real.sqrt (m₀ / q)))
      convert this using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h.m]
      exact ⟨fun ⟨a, b⟩ => ⟨a, (hpos ω a).1, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
    · intro x
      have hN := tsEvent_passiveN_cont (hpos ω hω)
      have h1 : ContinuousOn (fun w : ℝ => wNorm 4 (d ω).mass (passiveN (d ω).C w *ᵥ x))
          (Set.Ici 1) := by
        have hW := tsEvent_wNorm_cont 4 (by norm_num) (s := Set.univ)
          (c := fun _ : Matrix (Site l) (Site l) ℂ => (d ω).mass) (x := fun A => A *ᵥ x)
          continuousOn_const (fun _ _ z => (hpos ω hω).1 z)
          (Continuous.continuousOn (Continuous.matrix_mulVec continuous_id continuous_const))
        exact (continuousOn_univ.mp hW).comp_continuousOn hN
      have h2 : ContinuousOn (fun w : ℝ => Ca * Real.sqrt ((d ω).m / w) *
          wNorm (4 / 3) (d ω).mass x) (Set.Ici 1) := by
        refine ContinuousOn.mul (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun w hw => ?_))) continuousOn_const
        have : (1 : ℝ) ≤ w := hw
        exact ne_of_gt (by linarith)
      -- the rational widths are dense in `[1, ∞)`
      have hcl := tsEvent_all_w (l := 1) (Ψ := fun A => 0 ≤ (A 0 0).re)
        (isClosed_le continuous_const (Complex.continuous_re.comp
          ((continuous_apply 0).comp (continuous_apply 0))))
        (M := fun w => of fun _ _ => ((Ca * Real.sqrt ((d ω).m / w) * wNorm (4 / 3) (d ω).mass x -
          wNorm 4 (d ω).mass (passiveN (d ω).C w *ᵥ x) : ℝ) : ℂ))
        (continuousOn_pi.2 fun _ => continuousOn_pi.2 fun _ =>
          Complex.continuous_ofReal.comp_continuousOn (h2.sub h1))
        (fun q hq' => by
          have := hq q hq' x
          simp only [of_apply, Complex.ofReal_re]
          linarith) w hw
      simp only [of_apply, Complex.ofReal_re] at hcl
      linarith
  have h4 : MeasurableSet (U ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ x,
      (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ Ca}) := by
    refine tsEvent_forall_rat hU (fun q _ => ?_) (fun ω hω hq w hw => ?_)
    · refine hU.inter ?_
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
      refine (Complex.measurable_re.comp (tsEvent_passiveN_meas hC (q : ℝ)).eval_matrix).div ?_
      simp only [h.m]
      exact (tsEvent_mass h x).const_mul _
    · refine tsEvent_all_w (Ψ := fun A => ∀ x, (A x x).re / ((d ω).m * (d ω).mass x) ≤ Ca) ?_
        (tsEvent_passiveN_cont (hpos ω hω)) hq w hw
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le
        ((Complex.continuous_re.comp ((continuous_apply x).comp (continuous_apply x))).div_const _)
        continuous_const
  have e : U ∩ {ω | PassiveBound (d ω) Ca} =
      ((U ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ x,
          (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ Ca}) ∩
        (U ∩ {ω | ∀ w : ℝ, 1 ≤ w →
          MixLe (d ω).mass (passiveN (d ω).C w) (Ca * Real.sqrt ((d ω).m / w))})) ∩
        {ω | ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) ((d ω).Cᴴ * (d ω).C) x x).re ≤
          Ca * (d ω).m * (d ω).mass x} := by
    ext ω
    simp only [PassiveBound, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hω, hall⟩
      exact ⟨⟨⟨hω, fun w hw x => (hall w hw x).1⟩, ⟨hω, fun w hw => (hall w hw 0).2.1⟩⟩,
        fun x => (hall 1 le_rfl x).2.2⟩
    · rintro ⟨⟨⟨hω, a⟩, -, b⟩, c⟩
      exact ⟨hω, fun w hw x => ⟨a w hw x, b w hw, c x⟩⟩
  rw [e]
  exact (h4.inter h3).inter h5

end Passive

/-- A conjunction of Borel conditions is Borel. -/
private theorem prop_and {Ω : Type*} [MeasurableSpace Ω] {p q : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ∧ q ω} :=
  hp.inter hq

/-- A Borel condition under a fixed premise is Borel. -/
private theorem prop_imp {Ω : Type*} [MeasurableSpace Ω] {r : Prop} {p : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) : MeasurableSet {ω | r → p ω} := by
  by_cases h : r
  · simpa [h] using hp
  · simp [h]

section Late

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The conditions of the successful history of §13.9 at one node of time `s`, with the reference
state `d0`: (13.3) [cl:comparison] and (13.4) [cl:envelope]. -/
def prop_LateAt (d d0 : RespData l) (m : ℂ) (s Λ Ca Cs Bs : ℝ) : Prop :=
  let Y := m.im
  let s₁ := 3 * Real.log Y
  let c₀ := d0.β / d0.m
  let Δ := Cs * Y ^ (-(0.15 : ℝ))
  let Q := analyticQ d.G d.β
  supNorm (fun x => d.ν x - m / (Y : ℂ)) + opNorm (Q - refQ (analyticQ d0.G d0.β) s) ≤ Δ ∧
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca ∧
    LoewnerLe ((1 - Δ) • refL d0.Lap c₀ s) d.Lap ∧
    LoewnerLe d.Lap ((1 + Δ) • refL d0.Lap c₀ s) ∧
    (s ≤ s₁ → d.J 0 / d.m ≤ Ca * Real.exp (-s) / Y ^ 2 ∧
      bQty d ≤ Cs * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 * s))) ∧
    (s₁ ≤ s → d.J 0 / d.m ≤ envPlus Bs d.m Y s₁ s ∧
      bQty d ≤ Cs * Λ * Real.sqrt (envPlus Bs d.m Y s₁ s))

/-- The conditions at one node are Borel along a measurable family of states. -/
theorem prop_lateAt_meas {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}
    (h : TsEvent_DatOK d m₀ β₀) (d0 : RespData l) (m : ℂ) (s Λ Ca Cs Bs : ℝ) :
    MeasurableSet {ω | prop_LateAt (d ω) d0 m s Λ Ca Cs Bs} := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  have hlw : ∀ (A B : Ω → Matrix (Site l) (Site l) ℝ), Measurable A → Measurable B →
      MeasurableSet {ω | LoewnerLe (A ω) (B ω)} := fun A B hA hB =>
    (hA.prodMk hB) tsEvent_loewner_closed.measurableSet
  have hQ := tsEvent_Q h
  have hQ1 : Measurable fun ω => (1 - analyticQ (d ω).G (d ω).β : Matrix (Site l) (Site l) ℂ) :=
    measurable_const.sub hQ
  have hb := tsEvent_bQty_meas h
  have hJ : Measurable fun ω => (d ω).J 0 / m₀ := (tsEvent_J h 0).div_const _
  simp only [prop_LateAt, h.m]
  refine prop_and ?_ (prop_and ?_ (prop_and ?_ (prop_and ?_ (prop_and ?_ (prop_and ?_ ?_)))))
  · refine measurableSet_le (Measurable.add ?_ (tsEvent_opNorm_meas.comp (hQ.sub_const _)))
      measurable_const
    exact tsEvent_supNorm_meas (v := fun ω => fun x => (d ω).ν x - m / (m.im : ℂ))
      (measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp h.ν).sub_const _)
  · simp only [isUnit_iff_ne_zero]
    exact (measurableSet_singleton (0 : ℂ)).compl.preimage
      (continuous_id.matrix_det.measurable.comp hQ1)
  · exact (tsEvent_opNormLe_closed Ca).measurableSet.preimage (tsEvent_meas_inv hQ1)
  · exact hlw _ _ measurable_const (tsEvent_Lap h)
  · exact hlw _ _ (tsEvent_Lap h) measurable_const
  · exact prop_imp (prop_and (measurableSet_le hJ measurable_const)
      (measurableSet_le hb measurable_const))
  · exact prop_imp (prop_and (measurableSet_le hJ measurable_const)
      (measurableSet_le hb measurable_const))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The successful history of §13.9 node by node. -/
theorem prop_lateGood_iff (E 𝔪 𝔟 ρ Ca Cs Bs : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) :
    ω ∈ LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g ↔
      (∀ k ≤ n, (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true ∧
        prop_LateAt (tsDk E 𝔪 ρ m g ω k) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m
          (gridTime g k) (Real.log 𝔟) Ca Cs Bs) ∧
      (∀ j ∈ ({1, 2} : Finset ℕ), ∑ k ∈ Finset.range n,
        (gridTime g (k + 1) - gridTime g k) * bQty (tsDk E 𝔪 ρ m g ω k) ^ j ≤
          Cs * m.im ^ (-((j : ℝ) / 2)) * (1 + Real.log m.im) ^ (6 * j)) ∧
      ∑ k ∈ Finset.range n, (if 3 * Real.log m.im ≤ gridTime g k then
        (gridTime g (k + 1) - gridTime g k) * bQty (tsDk E 𝔪 ρ m g ω k) else 0) ≤ Cs / m.im :=
  Iff.rfl

/-- The successful history of §13.9, (13.3) [cl:comparison], (13.4) [cl:envelope], is an event of
the past at the last node. -/
theorem prop_lateGood_meas (E 𝔪 𝔟 ρ Ca Cs Bs : ℝ) (m : ℂ) (g : GridNodes n) :
    MeasurableSet[gridPast n] (LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  have hdk : ∀ {k : ℕ}, k ≤ n → TsEvent_DatOK (fun ω : GridSpace (Site l) n Ωs =>
      tsDk E 𝔪 ρ m g ω k) (1 / ((1 / 𝔪) * m.im)) (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g k)) :=
    fun hk => tsEvent_dk_ok E 𝔪 ρ m g hk
  have hb : ∀ {k : ℕ}, k ≤ n → Measurable fun ω : GridSpace (Site l) n Ωs =>
      bQty (tsDk E 𝔪 ρ m g ω k) := fun hk => tsEvent_bQty_meas (hdk hk)
  have e : LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g = {ω | _} :=
    Set.ext fun ω => prop_lateGood_iff E 𝔪 𝔟 ρ Ca Cs Bs m g ω
  rw [e]
  refine prop_and ?_ (prop_and ?_ ?_)
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => ?_
    obtain ⟨-, -, hS⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k
    exact prop_and (gridPast_mono hk _ hS) (prop_lateAt_meas (hdk hk) _ m _ _ Ca Cs Bs)
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    refine measurableSet_le (Finset.measurable_sum _ fun k hk => ?_) measurable_const
    exact ((hb (Finset.mem_range.mp hk).le).pow_const j).const_mul _
  · refine measurableSet_le (Finset.measurable_sum _ fun k hk => ?_) measurable_const
    split_ifs
    · exact (hb (Finset.mem_range.mp hk).le).const_mul _
    · exact measurable_const

/-- At a node of a successful history the node conditions of §13 hold with the constants `7/8`,
`9/8`, once the error `C_*Y^{−.15}` of (13.3) [cl:comparison] is at most `min(1, c_g)/8`. -/
theorem prop_lateAt_margin {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {p : (Site l → ℝ) × ℝ}
    (hp : 0 ≤ p.2) {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν)
    {Λ Ca Cs Bs : ℝ} (hΔ : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8)
    (h : prop_LateAt (clData E (1 / 𝔪) m.im p ν) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m p.2
      Λ Ca Cs Bs) :
    comparisonNode_margin E 𝔪 cg m p ν := by
  obtain ⟨h1, -, -, h2, h3, -⟩ := h
  have href := lateSteps_refL_nonneg h𝔪 hcg hm hgap hp
  have hc1 : min 1 cg ≤ 1 := min_le_left _ _
  have hsup := tsEvent_supNorm_nonneg (fun x => (clData E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ))
  have hop := tsEvent_opNorm_nonneg (analyticQ (clData E (1 / 𝔪) m.im p ν).G
    (clData E (1 / 𝔪) m.im p ν).β - refQ (analyticQ (clData E (1 / 𝔪) m.im
      ((0 : Site l → ℝ), 0) (fun _ => m)).G (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0)
        (fun _ => m)).β) p.2)
  refine ⟨hr, by linarith, ?_, ?_, ?_⟩
  · exact lateSteps_opNormLe_mono (opNormLe_opNorm _) hop (by linarith)
  · exact tsEvent_loewner_lower href (by linarith) h2
  · exact tsEvent_loewner_upper href (by linarith) h3

end Late

/-! ### The clean tests are events of the past -/

section Clean

/-- A Borel function of the state is a Borel function of the state and the previous root along the
continuation step. -/
private theorem prop_fn_meas {E γ Y : ℝ} (ρ : ℝ) {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => X (clData E γ Y q.1 q.2)) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ X q.2 q.1 :=
  hX.comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2)

/-- The clean powers `diag(𝒬^j1)` along the continuation step are Borel functions of the state and
the previous root. -/
private theorem prop_pow_fn_meas (E γ Y ρ : ℝ) (j : ℕ) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ (fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)) q.2 q.1 := by
  obtain ⟨hG, hβ, hν, -⟩ := tsEvent_clData_measurable (l := l) E γ Y
  have hy : ∀ a, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E γ Y q.1 q.2).y a := fun a => by
    simp only [RespData.y]
    exact Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hGe : ∀ a b, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E γ Y q.1 q.2).G a b := fun a b => hG.eval_matrix
  have hQd : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E γ Y q.1 q.2).Qd := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [RespData.Qd, of_apply]
    exact ((Complex.measurable_ofReal.comp hβ).mul ((hGe a b).pow_const 2)).mul
      (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
  have hc : Continuous fun M : Matrix (Site l) (Site l) ℂ =>
      diagonal (M ^ j *ᵥ fun _ => (1 : ℂ)) :=
    ((continuous_pow j).matrix_mulVec continuous_const).matrix_diagonal
  exact prop_fn_meas ρ (hc.measurable.comp hQd)

/-- Where the continuation step succeeds and the entries of the field and of `Q` along it are `C³`,
the entries of the clean powers `diag(𝒬^j1)` are `C³` as well. -/
private theorem prop_pow_contDiff {E γ Y ρ : ℝ} (hY : 0 < Y) {ν₀ : Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hsome : ∀ q ∈ U, (contStep E γ ρ q ν₀).isSome)
    (hcd : ∀ X ∈ comparisonNode_obs (l := l), ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ X ν₀ q a b) U) (j : ℕ) (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ
      (fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)) ν₀ q a b) U := by
  set d : (Site l → ℝ) × ℝ → RespData l := fun q => clData E γ Y q ((contStep E γ ρ q ν₀).getD 0)
    with hd
  have hy : ∀ x, ContDiffOn ℝ 3 (fun q => (d q).y x) U := fun x => by
    have h := hcd (fun d => diagonal d.ν) (by simp [comparisonNode_obs]) x x
    refine (Complex.imCLM.contDiff.comp_contDiffOn h).congr fun q _ => ?_
    simp [comparisonNode_fn, RespData.y, hd]
  have hy0 : ∀ x, ∀ q ∈ U, (d q).y x ≠ 0 := fun x q hq => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome q hq)
    have hroot := (contStep_spec hw).1
    simp only [hd, hw, Option.getD_some, RespData.y, clData, Complex.div_ofReal_im]
    exact (div_pos (hroot.2.2 x) hY).ne'
  have hQ : ∀ x z, ContDiffOn ℝ 3 (fun q => (d q).Qd x z) U := fun x z => by
    have h1 := hcd (fun d => analyticQ d.G d.β) (by simp [comparisonNode_obs]) x z
    have h2 : ContDiffOn ℝ 3 (fun q => (d q).y z / (d q).y x) U := (hy z).div (hy x) (hy0 x)
    exact h1.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h2)
  have hpow : ∀ j : ℕ, ∀ x z, ContDiffOn ℝ 3 (fun q => ((d q).Qd ^ j) x z) U := by
    intro j
    induction j with
    | zero =>
      intro x z
      simp only [pow_zero]
      exact contDiffOn_const
    | succ j ih =>
      intro x z
      simp only [pow_succ, Matrix.mul_apply]
      exact ContDiffOn.sum fun c _ => (ih x c).mul (hQ c z)
  change ContDiffOn ℝ 3 (fun q => diagonal ((d q).Qd ^ j *ᵥ fun _ => (1 : ℂ)) a b) U
  by_cases h : a = b
  · subst h
    simp only [diagonal_apply_eq, Matrix.mulVec, dotProduct, mul_one]
    exact ContDiffOn.sum fun c _ => hpow j a c
  · simp only [diagonal_apply_ne _ h]
    exact contDiffOn_const

/-- The clean tests on a grid of final time at most `log 𝔪` are an event of the past at the last
node, for large `𝔪` in the central window. -/
theorem prop_clean_meas (aE cg Cg CL aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCL : 4 ≤ CL)
    (haρ : 19 ≤ aρ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    0 < m.im →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 → ∀ jmax : ℕ,
    MeasurableSet[gridPast n] (cleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg
      (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g) := by
  obtain ⟨C₁, A₁, 𝔪c, hC₁, -, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪s, hMs⟩ := comparisonStep_measurable aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪p, hMp⟩ := lateSmoothSteps_pNatMeas aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  refine ⟨max 𝔪c (max 𝔪s 𝔪p), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ hl hlC E hE m hm hgap hY n Ωs _ g hT jmax
  classical
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪c, h𝔪s, h𝔪p⟩ := h𝔪
  have hT1 : g.time (Fin.last n) ≤ 1 * Real.log 𝔪 := by rwa [one_mul]
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    have : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos tsEvent_V1
    positivity
  have hpow : ∀ (i : ℕ) (a b : Site l) (j : ℕ), Measurable[gridPast j]
      (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 cg ρ m g
        (fun d => diagonal (d.Qd ^ i *ᵥ fun _ => 1)) j a b) := by
    intro i a b j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
      tsEvent_gridX_measurable g _ le_rfl
    obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
    set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
    have hS : MeasurableSet[gridPast j] S :=
      (hMs 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT1 j).1
    set F : (Site l → ℂ) → (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
      comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => diagonal (d.Qd ^ i *ᵥ fun _ => 1)) with hF
    have hsmooth : ∀ ω ∈ S, ContDiffOn ℝ 3 (fun q => F
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
          |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁)} := by
      intro ω hω
      obtain ⟨hsome, hcd⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap
        (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
        (tsEvent_time_nonneg g j) ((tsEvent_time_le g j).trans hT1) hω.2
      exact prop_pow_contDiff hY hsome (fun X hX a' b' => (hcd X hX a' b').1) i a b
    have hfm : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
        Measurable[gridPast j] (fun ω => F
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
      fun z hz => ((prop_pow_fn_meas E (1 / 𝔪) m.im ρ i).comp
        ((hz.prodMk measurable_const).prodMk hν)).eval_matrix
    refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => comparisonStep_quadProc E 𝔪 cg ρ m g
        (fun d => diagonal (d.Qd ^ i *ᵥ fun _ => 1)) j a b ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => F
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine tsEvent_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (tsEvent_slice (hsmooth ω hω) hz).differentiableAt (by norm_num))
      fun ω hω => ?_
    exact ((tsEvent_slice (hsmooth ω hω) (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hproc : ∀ X ∈ cleanObs (l := l) jmax, ∀ a b : Site l, ∀ j : ℕ,
      Measurable[gridPast j] (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 cg ρ m g X j a b) := by
    intro X hX a b j
    simp only [cleanObs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hX
    rcases hX with (rfl | rfl) | ⟨i, -, rfl⟩
    · exact ((hMs 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT1 j).2 _
        (by simp [comparisonNode_obs])).2 a b
    · exact (hMp 𝔪 h𝔪p l hl hlC E hE m hm hgap n Ωs g hT1 j).2 a b
    · exact hpow (i + 1) a b j
  -- the draw bounds and the chaos sums
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  unfold cleanTests
  refine prop_and ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      MeasurableSet.iInter fun y => ?_
    exact measurableSet_le (continuous_abs.measurable.comp (tsEventMeas_draw (Ωs := Ωs) hi y))
      measurable_const
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.biInter (List.finite_toSet (cleanObs (l := l) jmax)).countable
      fun X hX => ?_
    refine MeasurableSet.iInter fun k₁ => MeasurableSet.iInter fun k₂ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hk₂ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun a =>
      MeasurableSet.iInter fun a' => ?_
    refine measurableSet_le (Measurable.norm (Finset.measurable_sum _ fun i hi => ?_))
      measurable_const
    have hin : i < n := lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hk₂
    have hw : Measurable fun ω : GridSpace (Site l) n Ωs =>
        fun y => ((drawAt ω i y : ℝ) : ℂ) :=
      measurable_pi_iff.2 fun y =>
        Complex.measurable_ofReal.comp (tsEventMeas_draw (Ωs := Ωs) hin y)
    have hK : Measurable fun ω : GridSpace (Site l) n Ωs =>
        comparisonStep_quadProc E 𝔪 cg ρ m g X i a a' ω :=
      (hproc X hX a a' i).mono (gridPast_mono hin.le) le_rfl
    refine measurable_const.mul (Measurable.sub ?_ ?_)
    · have hv := tsEvent_mulVec_meas hK hw
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp hw).mul ((measurable_pi_apply y).comp hv)
    · simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_sum _ fun y _ => hK.eval_matrix

end Clean

/-! ### The projection onto the grid truncated at the first join -/

section Trunc

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- `π_{k₀}` is Borel. -/
theorem prop_trunc_measurable (k₀ : ℕ) :
    Measurable (truncSpace (l := l) (Ωs := Ωs) k₀) := by
  unfold truncSpace
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_fst
  · exact measurable_pi_iff.2 fun i =>
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · by_cases h : min k₀ n < n
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · simp only [dite_eq_right h]
      exact measurable_snd.comp measurable_snd

omit [NeZero l] in
/-- The preimage under `π_{k₀}` of an event of the past at the last node of the truncated grid is an
event of the past at `k₀`. -/
theorem prop_trunc_past (k₀ : ℕ) {S : Set (GridSpace (Site l) (min k₀ n) (truncΩ Ωs k₀))}
    (hS : MeasurableSet[gridPast (min k₀ n)] S) :
    MeasurableSet[gridPast k₀] (truncSpace (l := l) (Ωs := Ωs) k₀ ⁻¹' S) := by
  have h : MeasurableSpace.comap (truncSpace (l := l) (Ωs := Ωs) k₀)
      (gridPast (min k₀ n)) ≤ gridPast k₀ := by
    unfold gridPast
    rw [MeasurableSpace.comap_sup]
    simp only [MeasurableSpace.comap_iSup]
    refine sup_le (iSup₂_le fun j hj => ?_) (iSup₂_le fun j hj => ?_)
    · rw [MeasurableSpace.comap_comp]
      refine le_sup_of_le_left (le_iSup₂_of_le (Fin.castLE (truncLe k₀ n) j) ?_ le_rfl)
      exact le_trans hj (Nat.min_le_left _ _)
    · rw [MeasurableSpace.comap_comp]
      refine le_sup_of_le_right
        (le_iSup₂_of_le (Fin.castLE (Nat.min_le_right k₀ n) j) ?_ le_rfl)
      exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
  exact h _ ⟨S, hS, rfl⟩

/-- The probability of the preimage under `π_{k₀}` of an event of the past is its probability on the
truncated grid. -/
theorem prop_trunc_prob (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k₀ : ℕ)
    {S : Set (GridSpace (Site l) (min k₀ n) (truncΩ Ωs k₀))}
    (hS : MeasurableSet[gridPast (min k₀ n)] S) :
    (gridMeasure P).real (truncSpace (l := l) (Ωs := Ωs) k₀ ⁻¹' S) =
      (gridMeasure (ι := Site l) (fun i => P (Fin.castLE (truncLe k₀ n) i))).real S := by
  rw [← (truncSpace_law (l := l) P k₀).1,
    map_measureReal_apply (prop_trunc_measurable k₀) (gridPast_le _ _ hS)]

omit [NeZero l] in
/-- The mesh of the truncated grid is at most the mesh of the grid. -/
theorem prop_trunc_mesh (g : GridNodes n) (k₀ : ℕ) {V A : ℝ} (h : g.MeshCond V A) :
    (truncNodes g k₀).MeshCond V A := by
  refine le_trans ?_ h
  exact Real.iSup_le (fun i => le_ciSup (f := fun i : Fin n => g.time i.succ - g.time i.castSucc)
    (Set.finite_range _).bddAbove (Fin.castLE (Nat.min_le_right k₀ n) i))
    (Real.iSup_nonneg fun i => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := i))).le)

end Trunc

/-! ### The start event -/

section Start

/-- The history of Proposition 7 [cl:out], the start tests and the clean tests on a grid ending at
or before `d log 𝔟` form an event of the past at the last node, for large `𝔪` in the central
window. -/
theorem prop_start_meas (aE cg Cg CL aρ Ca Cs Bs : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCL : 4 ≤ CL)
    (haρ : 19 ≤ aρ) (hCs : 0 < Cs) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ dExp * Real.log 𝔟 → ∀ jmax : ℕ,
    MeasurableSet[gridPast n] (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs
      m g ∩ startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g ∩
        cleanTests E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g) := by
  obtain ⟨C₁, A₁, 𝔪c, hC₁, -, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪l, hcl⟩ := prop_clean_meas aE cg Cg CL aρ haE hcg hCL haρ
  obtain ⟨𝔪s, hSc⟩ := late_scales aE haE
  -- the size of `Y` that makes the error of (13.3) small
  have hmc : 0 < min 1 cg := lt_min one_pos hcg
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max 1 ((8 * Cs / min 1 cg) ^ (1 / (0.15 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min aE 1 / (4 * Real.pi) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    have : 0 < min aE 1 := lt_min haE one_pos
    rw [hc₀]
    positivity
  refine ⟨max (max 𝔪c 𝔪l) (max 𝔪s (max (Real.exp (L / c₀)) 2)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 l _ hl hlC E hE m hm hgapR n Ωs _ g hT jmax
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h𝔪c, h𝔪l⟩, h𝔪s, h𝔪L, h𝔪2⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := one_div_pos.mpr h𝔪0
  have h𝔪3 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 h𝔪3 le_rfl m hm
  have hYL : L ≤ m.im := by
    refine le_trans ?_ (hSc 𝔪 h𝔪s l hl E hE m hm).1
    have h1 : L / c₀ ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪L
    rw [div_le_iff₀ hc₀0] at h1
    rw [← hc₀]
    linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le one_pos (((le_max_left _ _).trans_eq hL.symm).trans hYL)
  have hΔ : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8 := by
    have hK : (8 * Cs / min 1 cg) ^ (1 / (0.15 : ℝ)) ≤ m.im :=
      ((le_max_right _ _).trans_eq hL.symm).trans hYL
    have h1 : 8 * Cs / min 1 cg ≤ m.im ^ (0.15 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hK (by norm_num : (0 : ℝ) ≤ 0.15)
      rwa [← Real.rpow_mul (by positivity), show (1 / (0.15 : ℝ)) * 0.15 = 1 by norm_num,
        Real.rpow_one] at this
    rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hmc] at h1
    linarith
  -- the time cap `s_n ≤ log 𝔪`
  have hlog : g.time (Fin.last n) ≤ Real.log 𝔪 := by
    refine hT.trans ?_
    have hl2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪2
    have hl𝔟 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
      rw [← Real.log_mul (by norm_num) h𝔪0.ne']
      exact Real.log_le_log h𝔟 h𝔟𝔪
    have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
    have hd : dExp = 1e-10 := rfl
    rw [hd]
    nlinarith
  have hClean := hcl 𝔪 𝔟 h𝔪l l hl hlC E hE m hm hgap hY0 n Ωs g hlog jmax
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    have : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos tsEvent_V1
    positivity
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  set A : Set (GridSpace (Site l) n Ωs) := LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g
    with hAdef
  have hA : MeasurableSet A := prop_lateGood_meas E 𝔪 𝔟 ρ Ca Cs Bs m g
  have hsome : ∀ ω ∈ A, ∀ k ≤ n, (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true := fun ω hω k hk =>
    (((prop_lateGood_iff E 𝔪 𝔟 ρ Ca Cs Bs m g ω).1 hω).1 k hk).1
  have hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A := by
    intro ω hω k hk
    have hroot := tsEventMeas_root E (1 / 𝔪) ρ m g ω k (hsome ω hω k hk)
    have hmarg := prop_lateAt_margin h𝔪0 hcg hm hgap
      (p := (gridX g (1 / 𝔪) k ω, gridTime g k)) (tsEvent_time_nonneg g k) hroot hΔ
      (((prop_lateGood_iff E 𝔪 𝔟 ρ Ca Cs Bs m g ω).1 hω).1 k hk).2
    obtain ⟨hW, hcd⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) (tsEvent_time_nonneg g k)
      (by rw [one_mul]; exact (tsEvent_time_le g k).trans hlog) hmarg
    refine ⟨hsome ω hω k hk, tsEventMeas_node_diff hY0 hr0 (hW _ ?_)
      fun X hX a b => (hcd X hX a b).1⟩
    simpa using hr0
  have hpos : ∀ ω ∈ A, TsEvent_Pos (tsDk E 𝔪 ρ m g ω n) := fun ω hω =>
    tsEvent_pos_of_root hγ hY0 (tsEventMeas_root E (1 / 𝔪) ρ m g ω n (hsome ω hω n le_rfl))
  have hdk : ∀ {k : ℕ}, k ≤ n → TsEvent_DatOK (fun ω : GridSpace (Site l) n Ωs =>
      tsDk E 𝔪 ρ m g ω k) (1 / ((1 / 𝔪) * m.im)) (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g k)) :=
    fun hk => tsEvent_dk_ok E 𝔪 ρ m g hk
  -- the clauses of the event
  have h1 := tsEventMeas_start_meas E 𝔪 𝔟 ρ jmax m hY0 g hA hnode
  have h2 : MeasurableSet {ω : GridSpace (Site l) n Ωs | ∀ k : ℕ, k ≤ n →
      (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g k →
      SmoothSplit (tsDk E 𝔪 ρ m g ω k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => MeasurableSet.iInter fun _ =>
      tsEvent_smooth_meas (hdk hk) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))
  have h3 := tsEventMeas_forall_meas (R := {p : ℕ × ℕ | p.1 ≤ p.2 ∧ p.2 ≤ n ∧
      (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g p.1}) (Set.to_countable _) hA
    (Q := fun p : ℕ × ℕ => {ω : GridSpace (Site l) n Ωs | LatePrimTests E (1 / 𝔪) ρ
      (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω p.1 p.2})
    fun p hp => tsEventMeas_late_meas E 𝔪 ρ _ m g p.1 p.2 hp.2.1 hA hnode
  have h4 := prop_passive_meas (hdk le_rfl) hA hpos Ca
  have h := (((h1.inter h2).inter h3).inter h4).inter hClean
  convert h using 1
  ext ω
  constructor
  · rintro ⟨⟨⟨hω, hs, hp, hb⟩, hst⟩, hc⟩
    exact ⟨⟨⟨⟨⟨hω, hst⟩, hs⟩, hω, fun p hp' => hp p.1 p.2 hp'.1 hp'.2.1 hp'.2.2⟩, hω, hb⟩, hc⟩
  · rintro ⟨⟨⟨⟨⟨hω, hst⟩, hs⟩, -, hp⟩, -, hb⟩, hc⟩
    exact ⟨⟨⟨hω, hs, fun k₁ k₂ a b c => hp (k₁, k₂) ⟨a, b, c⟩, hb⟩, hst⟩, hc⟩

/-- The start event of Proposition 8 [wa:prop], the clean history with the start tests, the clean
tests and the increment test at the first join, has probability at least `1 − 2𝔪^{−D_*}` and is an
event of the past at the first join. The constant `C_s` is chosen after `D_*` and `j_max`. -/
theorem prop_start_prob (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ Ca Bc : ℝ, 0 < Ca ∧ 0 < Bc ∧
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ → ∀ jmax : ℕ,
    ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) (L₀ : ℝ),
    StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    let Start : Set (GridSpace (Site l) n Ωs) :=
      startEvent' E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bc jmax m g (k 0) ∩ startPot 𝔪 g (k 0)
    1 - 2 * 𝔪 ^ (-DS) ≤ (gridMeasure P).real Start ∧ MeasurableSet[gridPast (k 0)] Start := by
  obtain ⟨Ca, Bc, hCa, hBc, hst⟩ := startTests_prob' aE cg Cg haE hcg hCg
  refine ⟨Ca, Bc, hCa, hBc, fun B₀ DS Ab aρ hB₀ hDS hAb haρ jmax => ?_⟩
  obtain ⟨Cs, Ag, 𝔪₁, hCs, h1⟩ :=
    hst (B₀ + 1) (DS + 1) Ab aρ (by linarith) (by linarith) hAb haρ jmax
  obtain ⟨𝔪₂, h2⟩ := prop_start_meas aE cg Cg (B₀ + 1) aρ Ca Cs Bc haE hcg (by linarith) haρ hCs
  obtain ⟨𝔪₃, h3⟩ := startPot_prob B₀ (DS + 1)
  refine ⟨Cs, Ag, max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 2), hCs, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k L₀ hf Start
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h𝔪1, h𝔪2⟩, h𝔪3, h𝔪4⟩ := h𝔪
  obtain ⟨f1, f2, f3, -, f5, f6, f7, f8, f9, f10, f11⟩ := id hf
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans f5
  -- the grid `g|k₀` ends at `d log 𝔟` and keeps the mesh condition
  have hk0n : k 0 ≤ n := (f11.1.monotone (Nat.zero_le N)).trans f11.2.1
  have hlast : (truncNodes g (k 0)).time (Fin.last _) ≤ dExp * Real.log 𝔟 := by
    have e1 : gridTime (truncNodes g (k 0)) (min (k 0) n) =
        (truncNodes g (k 0)).time (Fin.last _) := by
      unfold gridTime
      congr 1
      ext
      simp
    have e2 := f11.2.2.1
    rw [← e1, trunc_time g (k 0) _ le_rfl, min_eq_left hk0n, e2]
  have hG := h2 𝔪 𝔟 h𝔪2 f1 f2 l hl4 f6 E f7 m f8 f9 (min (k 0) n) (truncΩ Ωs (k 0))
    (truncNodes g (k 0)) hlast jmax
  have hp1 := h1 𝔪 𝔟 h𝔪1 f1 f2 f3 l hl4 f6 E f7 m f8 f9 (min (k 0) n) (truncΩ Ωs (k 0))
    (fun i => P (Fin.castLE (truncLe (k 0) n) i)) (truncNodes g (k 0)) hlast
    (prop_trunc_mesh g (k 0) f10)
  rw [← prop_trunc_prob P (k 0) hG] at hp1
  have hp2 := h3 𝔪 h𝔪3 l f6 n Ωs P g (k 0)
  have hm1 := prop_trunc_past (k 0) hG
  have hm2 := startPot_measurable (l := l) (Ωs := Ωs) 𝔪 g (k 0)
  refine ⟨?_, hm1.inter hm2⟩
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  -- the sum of the failures
  have hsum : 4 * 𝔪 ^ (-(DS + 1)) ≤ 2 * 𝔪 ^ (-DS) := by
    have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    have hinv : 2 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h𝔪0]
      exact h𝔪4
    rw [e]
    nlinarith [Real.rpow_nonneg h𝔪0.le (-DS)]
  set S₁ := truncSpace (l := l) (Ωs := Ωs) (k 0) ⁻¹' (ClGood' (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪
    𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bc m (truncNodes g (k 0)) ∩
      startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m (truncNodes g (k 0)) ∩
        cleanTests E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) jmax m (truncNodes g (k 0))) with hS₁
  change 1 - 2 * 𝔪 ^ (-DS) ≤ (gridMeasure P).real (S₁ ∩ startPot 𝔪 g (k 0))
  have hi := measureReal_union_add_inter (μ := gridMeasure P) (s := S₁)
    (gridPast_le (k 0) _ hm2)
  have hu : (gridMeasure P).real (S₁ ∪ startPot 𝔪 g (k 0)) ≤ 1 := measureReal_le_one
  linarith

end Start

/-! ### The tests of one stage -/

section Tests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The test piece `StepTestsE` with a general rate: the tests are causal in the corrections,
measurable for the past at the end of their stage and fail with probability at most `r` given any
past event, for every `ℰ` with `Hyp ℰ`. -/
def prop_Tests (r : ℝ) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : ℕ → ℕ)
    (N : ℕ) (Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop)
    (T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)) : Prop :=
  TestCausalE T ∧ ∀ ℰ, Hyp ℰ →
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T ℰ j)) ∧
    ∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (T ℰ j)ᶜ r

variable {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)] {k : ℕ → ℕ} {N : ℕ}
  {Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop}

/-- The tests of a step unit have the rate `𝔪^{−D_*}/64`. -/
theorem prop_tests_of_step {𝔪 DS : ℝ}
    {T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (h : StepTestsE 𝔪 DS P k N Hyp T) :
    prop_Tests (𝔪 ^ (-DS) / 64) P k N Hyp T := h

/-- The intersection of two test pieces is a test piece with the sum of the rates. -/
theorem prop_Tests.inter {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {T T' : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (h : prop_Tests r P k N Hyp T)
    (h' : prop_Tests r' P k N Hyp T') :
    prop_Tests (r + r') P k N Hyp (fun ℰ j => T ℰ j ∩ T' ℰ j) := by
  refine ⟨fun ℰ ℰ' j ω hj => and_congr (h.1 ℰ ℰ' j ω hj) (h'.1 ℰ ℰ' j ω hj), fun ℰ hℰ =>
    ⟨fun j hj => ((h.2 ℰ hℰ).1 j hj).inter ((h'.2 ℰ hℰ).1 j hj), fun j hj => ?_⟩⟩
  rw [Set.compl_inter]
  exact stb_jfb_union hr hr' ((h.2 ℰ hℰ).2 j hj) ((h'.2 ℰ hℰ).2 j hj)

/-- A test piece passes to larger rates. -/
theorem prop_Tests.mono {r r' : ℝ} (hr : r ≤ r')
    {T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (h : prop_Tests r P k N Hyp T) : prop_Tests r' P k N Hyp T :=
  ⟨h.1, fun ℰ hℰ => ⟨(h.2 ℰ hℰ).1, fun j hj => stb_jfb_le hr ((h.2 ℰ hℰ).2 j hj)⟩⟩

end Tests

/-- The scalar, smoothing and row tests of Proposition 8 [wa:prop] on the frame of a realization:
each fails with probability at most `𝔪^{−D_*}/4` given the past at the start of the stage. -/
theorem prop_line_tests (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) (CP Bs : ℝ)
    (hCP : 0 < CP) (hBs : 0 < Bs) (B₀ DS Ab aρ : ℝ) (hB₀ : 31 ≤ B₀) (hDS : 0 < DS) (hAb : 1 ≤ Ab)
    (haρ : 19 ≤ aρ) (jstar : ℕ) (C ϑ : ℝ) (hC : 0 < C) (hϑ : 0 < ϑ) (L₀ : ℝ) (hL₀ : 1 ≤ L₀) :
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    ∀ Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop,
    (∀ ℰ, Hyp ℰ → CorrAdapted k ℰ) →
    prop_Tests (𝔪 ^ (-DS) / 4) P k N Hyp (scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k) ∧
    prop_Tests (𝔪 ^ (-DS) / 4) P k N Hyp (smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k) ∧
    prop_Tests (𝔪 ^ (-DS) / 4) P k N Hyp (rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k) := by
  obtain ⟨A₁, m₁, h1⟩ := scTests_probE' aE cg Cg haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb
    haρ C ϑ hC hϑ L₀ hL₀
  obtain ⟨A₂, m₂, h2⟩ := smTests_probE aE cg Cg haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb
    haρ C ϑ hC hϑ L₀ hL₀
  obtain ⟨A₃, m₃, h3⟩ := rowTests_probE aE cg Cg haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb
    haρ jstar C ϑ hC hϑ L₀ hL₀
  refine ⟨max A₁ (max A₂ A₃), max m₁ (max m₂ m₃), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Hyp hHyp
  simp only [max_le_iff] at h𝔪
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hf
  have hmesh : ∀ A : ℝ, A ≤ max A₁ (max A₂ A₃) → g.MeshCond ((l : ℝ) ^ 2) A := fun A hA =>
    le_trans f10 (Real.rpow_le_rpow_of_exponent_le tsEvent_V1 (neg_le_neg hA))
  have t1 := h1 𝔪 𝔟 h𝔪.1 f1 f2 f3 l f4 f5 f6 E f7 m f8 f9 n Ωs P g (hmesh _ (le_max_left _ _))
    N k f11
  have t2 := h2 𝔪 𝔟 h𝔪.2.1 f1 f2 f3 l f4 f5 f6 E f7 m f8 f9 n Ωs P g
    (hmesh _ ((le_max_left _ _).trans (le_max_right _ _))) N k f11
  have t3 := h3 𝔪 𝔟 h𝔪.2.2 f1 f2 f3 l f4 f5 f6 E f7 m f8 f9 n Ωs P g
    (hmesh _ ((le_max_right _ _).trans (le_max_right _ _))) N k f11
  exact ⟨⟨t1.1, fun ℰ hℰ => t1.2 ℰ (hHyp ℰ hℰ).1 (hHyp ℰ hℰ).2⟩,
    ⟨t2.1, fun ℰ hℰ => t2.2 ℰ (hHyp ℰ hℰ).1 (hHyp ℰ hℰ).2⟩,
    ⟨t3.1, fun ℰ hℰ => t3.2 ℰ (hHyp ℰ hℰ).1 (hHyp ℰ hℰ).2⟩⟩

/-! ### The reached histories and the rejections -/

/-- When the bounds `G` of a stage hold on every start history that passes the tests so far, the
histories reached at stage `j ≤ N` are the start histories that pass the tests of the earlier
stages. -/
theorem prop_reached_iff {Ω : Type*} {Start : Set Ω} {G T : ℕ → Set Ω} {N : ℕ}
    (hG : ∀ j < N, ∀ ω ∈ Start, (∀ j' ≤ j, ω ∈ T j') → ω ∈ G j) {j : ℕ} (hj : j ≤ N) (ω : Ω) :
    ω ∈ stageReached Start (fun j => G j ∩ T j) j ↔ ω ∈ Start ∧ ∀ j' < j, ω ∈ T j' := by
  induction j with
  | zero => simp [stageReached]
  | succ j ih =>
    have h := ih (Nat.le_of_succ_le hj)
    constructor
    · rintro ⟨h1, -, h2⟩
      obtain ⟨hs, ht⟩ := h.1 h1
      refine ⟨hs, fun j' hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h3 | rfl
      · exact ht j' h3
      · exact h2
    · rintro ⟨hs, ht⟩
      exact ⟨h.2 ⟨hs, fun j' hj' => ht j' (Nat.lt_succ_of_lt hj')⟩,
        hG j hj ω hs fun j' hj' => ht j' (Nat.lt_succ_of_le hj'), ht j (Nat.lt_succ_self j)⟩

/-- When the bounds `G` hold on every start history that passes the tests so far, a rejected
history fails the tests of the stage. -/
theorem prop_rej_eq {Ω : Type*} {Start : Set Ω} {G T : ℕ → Set Ω} {N : ℕ}
    (hG : ∀ j < N, ∀ ω ∈ Start, (∀ j' ≤ j, ω ∈ T j') → ω ∈ G j) {j : ℕ} (hj : j < N) :
    stageRej Start (fun j => G j ∩ T j) j =
      stageReached Start (fun j => G j ∩ T j) j ∩ (T j)ᶜ := by
  ext ω
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 => h2 ⟨?_, h3⟩⟩
    obtain ⟨hs, ht⟩ := (prop_reached_iff hG hj.le ω).1 h1
    refine hG j hj ω hs fun j' hj' => ?_
    rcases Nat.lt_or_eq_of_le hj' with h4 | rfl
    · exact ht j' h4
    · exact h3
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 h3.2⟩

section StageSets

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The rejections of Proposition 8 [wa:prop]: if the start event is an event of the past at the
first join, the tests of each stage are events of the past at its end and fail with conditional
probability at most `r`, and the bounds `G` hold on every start history that passes the tests so
far, then the reached histories and the rejections are events of the past at the joins, the reached
histories shrink by the rejections only, and a stage rejects with conditional probability at most
`r` given any past event. -/
theorem prop_stage_sets {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)] {k : ℕ → ℕ}
    (hk : StrictMono k) {N : ℕ} {r : ℝ} {Start : Set (GridSpace (Site l) n Ωs)}
    {G T : ℕ → Set (GridSpace (Site l) n Ωs)} (hS : MeasurableSet[gridPast (k 0)] Start)
    (hT : ∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T j))
    (hF : ∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (T j)ᶜ r)
    (hG : ∀ j < N, ∀ ω ∈ Start, (∀ j' ≤ j, ω ∈ T j') → ω ∈ G j) :
    let Pass : ℕ → Set (GridSpace (Site l) n Ωs) := fun j => G j ∩ T j
    (∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j)) ∧
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (stageRej Start Pass j)) ∧
    (∀ j < N, stageReached Start Pass (j + 1) =
      stageReached Start Pass j ∩ (stageRej Start Pass j)ᶜ) ∧
    (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (stageRej Start Pass j) r) ∧
    ∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (stageReached Start Pass j ∩ stageRej Start Pass j) r := by
  intro Pass
  have hR : ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j) := by
    intro j hj
    have e : stageReached Start Pass j = Start ∩ ⋂ j' ∈ Finset.range j, T j' := by
      ext ω
      rw [prop_reached_iff hG hj ω]
      simp
    rw [e]
    refine MeasurableSet.inter (gridPast_mono (hk.monotone (Nat.zero_le j)) _ hS)
      (Finset.measurableSet_biInter _ fun j' hj' => ?_)
    have h1 : j' < j := Finset.mem_range.1 hj'
    exact gridPast_mono (hk.monotone h1) _ (hT j' (h1.trans_le hj))
  have hF' : ∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (stageRej Start Pass j) r := fun j hj => by
    refine stb_jfb_mono ?_ (hF j hj)
    rw [prop_rej_eq hG hj]
    exact Set.inter_subset_right
  refine ⟨hR, fun j hj => ?_, fun j _ => ?_, hF', fun j hj => stb_jfb_mono Set.inter_subset_right
    (hF' j hj)⟩
  · rw [prop_rej_eq hG hj]
    exact (gridPast_mono (hk.monotone (Nat.le_succ j)) _ (hR j hj.le)).inter (hT j hj).compl
  · ext ω
    simp only [stageReached, stageRej, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    tauto

end StageSets

end Anderson2D.Stage
