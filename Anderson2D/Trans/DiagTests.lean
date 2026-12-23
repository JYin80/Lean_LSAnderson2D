module

public import Anderson2D.Inner.Section
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.Rows
public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.HostBlock
public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.Loss
public import Anderson2D.Legs.PathEst
public import Anderson2D.Resp.Sources
public import Anderson2D.Resp.TransferUnif
public import Anderson2D.Trans.DiagTools
public import Anderson2D.Trans.Exterior
public import Anderson2D.Trans.FailWitness
public import Anderson2D.Trans.LegEntries
public import Anderson2D.Trans.OrdFail
public import Anderson2D.Trans.OrdFailMeas
public import Anderson2D.Trans.OrdRun
public import Anderson2D.Trans.PathFloor
public import Anderson2D.Trans.Prefix
public import Anderson2D.Trans.Response
public import Anderson2D.Trans.Rounds
public import Anderson2D.Trans.Run
public import Anderson2D.Trans.TwoHistories

/-!
# The tests of a round

All tests of a round pass outside an event of probability at most `V^{−61}`, by the measure
(34.15) [trn:section] of a failure section.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-! ### Measurability of the incoming components and of the state at a return -/

section Meas

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ}

/-- The graphs of the levels depend on the history through the marked set only. -/
private theorem diag_act_eq {ω ω₀ : h.Ω}
    (hm : (h.gdT pr M ω).marked = (h.gdT pr M ω₀).marked) (j : ℕ) :
    (h.gdT pr M ω).act j = (h.gdT pr M ω₀).act j := by
  ext x y
  change (_ ∨ (_ ∧ x ∈ (h.gdT pr M ω).marked ∧ y ∈ (h.gdT pr M ω).marked)) ↔
    (_ ∨ (_ ∧ x ∈ (h.gdT pr M ω₀).marked ∧ y ∈ (h.gdT pr M ω₀).marked))
  rw [hm]
  rfl

/-- The marked set is a function of the history at the start. -/
private theorem diag_marked_meas (hw : WarmData (h.R.ret 0) h.rs) (X) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gdT pr M ω).marked = X} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact staticSel_meas h.Gs (fun j => (Real.log M)⁻¹ ^ 2 * lvU pr M j)
    (fun ω A => (h.rs ω).B A) (fun A => (hw A).1) (lvJ pr M) X

/-- A set of supertiles is an incoming component by a measurable event. -/
private theorem diag_in_meas (ok : h.OK lo pr e M) (i : ℕ) (S : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet {ω | S ∈ h.inAt pr M ω (i + 1)} := by
  have hmk := fun X => gridPast_le _ _ (diag_marked_meas (pr := pr) (M := M) ok.warmData.1 X)
  have hou := fun X => gridPast_le _ _ (ord_out_meas (pr := pr) (M := M) ok i X)
  have hpair : ∀ b, MeasurableSet {ω | ((h.gdT pr M ω).marked, h.outAt pr M ω i) = b} := by
    rintro ⟨X, Y⟩
    have e1 : {ω | ((h.gdT pr M ω).marked, h.outAt pr M ω i) = (X, Y)} =
        {ω | (h.gdT pr M ω).marked = X} ∩ {ω | h.outAt pr M ω i = Y} := by
      ext ω
      simp
    rw [e1]
    exact (hmk X).inter (hou Y)
  refine diag_fin_meas hpair fun ω₀ => ?_
  have key : ∀ ω, ((h.gdT pr M ω).marked, h.outAt pr M ω i) =
      ((h.gdT pr M ω₀).marked, h.outAt pr M ω₀ i) →
      h.inAt pr M ω (i + 1) = h.inAt pr M ω₀ (i + 1) := by
    intro ω hω
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    change comps ((h.gdT pr M ω).act (i + 1)) (h.outAt pr M ω i) =
      comps ((h.gdT pr M ω₀).act (i + 1)) (h.outAt pr M ω₀ i)
    rw [diag_act_eq h1, show h.outAt pr M ω i = h.outAt pr M ω₀ i from h2]
  by_cases hS : S ∈ h.inAt pr M ω₀ (i + 1)
  · exact ⟨Set.univ, MeasurableSet.univ, fun ω hω => ⟨fun _ => Set.mem_univ _, fun _ => by
      rw [key ω hω]; exact hS⟩⟩
  · exact ⟨∅, MeasurableSet.empty, fun ω hω => ⟨fun h3 => absurd (key ω hω ▸ h3) hS,
      fun h3 => absurd h3 (Set.notMem_empty _)⟩⟩

/-- The incoming trace at the return `i + 1` as the state of the leg `i`. -/
private theorem diag_dR (ok : h.OK lo pr e M) (ω : h.Ω) (i : ℕ) :
    h.dR ω (i + 1) = stateData' ((h.R.leg i).H0 ω) 0 (1 / h.K M)
      (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) := by
  have h1 := (uniform_datAt_ret h.R ok.coh i ω).1
  rw [ok.scale.1, ok.scale.2] at h1
  exact h1

/-- The mass and the width of the state at a return. -/
private theorem diag_dR_mass (ok : h.OK lo pr e M) (ω : h.Ω) (i : ℕ) :
    (h.dR ω (i + 1)).m = h.K M ∧
      (h.dR ω (i + 1)).β = Real.exp (-tN h.R (i + 1)) / h.K M := by
  rw [diag_dR ok ω i]
  constructor
  · exact one_div_one_div _
  · change 1 / h.K M * Real.exp (-tN h.R (i + 1)) = _
    ring

/-- The resolvent and the field at a return are measurable, with constant mass and width. -/
private theorem diag_dR_meas (ok : h.OK lo pr e M) (i : ℕ) :
    (Measurable fun ω => (h.dR ω (i + 1)).G) ∧ (Measurable fun ω => (h.dR ω (i + 1)).ν) ∧
      ∀ ω, h.dR ω (i + 1) = ⟨h.K M, Real.exp (-tN h.R (i + 1)) / h.K M, (h.dR ω (i + 1)).G,
        (h.dR ω (i + 1)).ν⟩ := by
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hle : h.R.ret i ≤ h.R.ret (i + 1) := ok.coh.1.monotone (Nat.le_succ i)
  refine ⟨(ord_datG_meas h.R ok.coh _ _ _ _ _ _ hN hle).mono (gridPast_le _) le_rfl,
    (uniform_datAt_meas h.R ok.coh _ _ _ _ _ _ hN hle).mono (gridPast_le _) le_rfl, fun ω => ?_⟩
  obtain ⟨h1, h2⟩ := diag_dR_mass ok ω i
  rw [← h2, ← h1]

/-- The conditions at the return `i + 1` for a set `S` of supertiles, an extra site `x`, the
support `F₀` and an enumerated buffer: the exterior budget on the buffer, frames with a floor on
the family `𝒟`, and a witness (33.13) [low:I:9] above `2e^{−R}` on a member of `𝒟`. -/
def diag_Good (h : TrnHost) (lo : TrnLow) (pr : CenPar) (M : ℝ) (i : ℕ)
    (lZ R τ T HH l : ℝ) (k₀ : ℕ) (S : Finset (TileIndex h.N₁ h.N₂)) (x : Site h.L)
    (F₀ : Finset (Site h.L)) {N : ℕ} (e : Fin N → Site h.L) (𝒟 : Finset (Finset (Fin N)))
    (ω : h.Ω) : Prop :=
  ω ∈ h.warm ∩ h.Untr ∧ h.Reach ω (i + 1) ∧ S ∈ h.inAt pr M ω (i + 1) ∧
    (∀ z, 0 < ((h.dR ω (i + 1)).ν z).im) ∧ LogCapLe (h.dR ω (i + 1)) lZ ∧
    (k₀ ≤ N → ExteriorBudget k₀ (patchC (h.dR ω (i + 1)) e)
      (fun j => h.w0 lo.toLowPar M ω S (e j)) HH) ∧
    (∀ t ∈ 𝒟, ∃ U : Matrix (Fin N) (Fin k₀) ℂ, TwoGauss.IsFrame U t ∧
      Real.exp (-l) ≤ sv (bF (h.dR ω (i + 1)) e * U) (k₀ - 1)) ∧
    ∃ isNorm : Bool, ∃ t ∈ 𝒟, ∃ χ : Site h.L → ℂ,
      JointWitness (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) F₀ (Finset.univ.image e)
        (Real.exp (2 * lZ)) τ T isNorm x χ ∧
      ∀ z ∈ t.image e, 2 * Real.exp (-R) ≤
        ‖jointWitnessVec (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) F₀ χ z‖

/-- The conditions form a measurable event. -/
private theorem diag_good_meas (ok : h.OK lo pr e M) (i : ℕ) (lZ R τ T HH l : ℝ) (k₀ : ℕ)
    (S : Finset (TileIndex h.N₁ h.N₂)) (x : Site h.L) (F₀ : Finset (Site h.L)) {N : ℕ}
    (f : Fin N → Site h.L) (𝒟 : Finset (Finset (Fin N))) :
    MeasurableSet {ω | diag_Good h lo pr M i lZ R τ T HH l k₀ S x F₀ f 𝒟 ω} := by
  obtain ⟨hG, hν, hd⟩ := diag_dR_meas ok i
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hw := ok.warmData.1
  have hΔ : Measurable fun ω => (h.rs ω).Δ S := (ord_Δ_meas ok S).mono (gridPast_le _) le_rfl
  have m0 : MeasurableSet h.warm := gridPast_le _ _ ok.warmData.2.2
  have m1 : MeasurableSet h.Untr := by
    unfold CenHost.Untr
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => MeasurableSet.iInter
      fun x => measurableSet_le ?_ measurable_const
    have e1 : (fun ω : h.Ω => |drawAt ω k x|) = fun ω => |ω.2.1 ⟨k, hk⟩ x| := by
      funext ω
      simp [drawAt, hk]
    rw [e1]
    exact continuous_abs.measurable.comp ((measurable_pi_apply x).comp
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)))
  have m2 : MeasurableSet {ω | h.Reach ω (i + 1)} :=
    gridPast_le _ _ (uniform_reach_meas h.R ok.coh lo.gp lo.aH Ng pr.N0 pr.AF lo.pow hN (i + 1))
  have m3 := diag_in_meas ok i S
  have m4 : MeasurableSet {ω | ∀ z, 0 < ((h.dR ω (i + 1)).ν z).im} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z => measurableSet_lt measurable_const
      (Complex.measurable_im.comp ((measurable_pi_apply z).comp hν))
  have m5 : MeasurableSet {ω | LogCapLe (h.dR ω (i + 1)) lZ} := by
    have h1 := uniform_logCap_meas (h.K M) (Real.exp (-tN h.R (i + 1)) / h.K M) hG hν lZ
    have e1 : {ω | LogCapLe (h.dR ω (i + 1)) lZ} = {ω | LogCapLe
        (uniform_dat (h.K M) (Real.exp (-tN h.R (i + 1)) / h.K M) (fun ω => (h.dR ω (i + 1)).G)
          (fun ω => (h.dR ω (i + 1)).ν) ω) lZ} := by
      ext ω
      change _ ↔ LogCapLe _ _
      rw [show uniform_dat (h.K M) (Real.exp (-tN h.R (i + 1)) / h.K M)
        (fun ω => (h.dR ω (i + 1)).G) (fun ω => (h.dR ω (i + 1)).ν) ω = h.dR ω (i + 1) from
          (hd ω).symm]
      rfl
    rw [e1]
    exact h1
  have hC : Measurable fun ω => patchC (h.dR ω (i + 1)) f :=
    Measurable.of_eval_matrix _ fun i j => hG.eval_matrix
  have hw0 : Measurable fun ω => fun j => h.w0 lo.toLowPar M ω S (f j) := by
    refine Measurable.of_eval fun j => ?_
    unfold CenHost.w0 Resid.d
    refine (Measurable.const_mul ?_ 2).add_const _
    exact continuous_abs.measurable.comp (Finset.measurable_sum _ fun A _ =>
      (measurable_pi_apply (f j)).comp ((hw A).2.2.1.mono (gridPast_le _) le_rfl))
  have m6 : MeasurableSet {ω | k₀ ≤ N → ExteriorBudget k₀ (patchC (h.dR ω (i + 1)) f)
      (fun j => h.w0 lo.toLowPar M ω S (f j)) HH} := by
    by_cases hk : k₀ ≤ N
    · simp only [hk, true_imp_iff]
      exact (hC.prodMk hw0) (last_budget_closed _ _).measurableSet
    · simp [hk]
  have hB : Measurable fun ω => bF (h.dR ω (i + 1)) f :=
    diag_bF_meas (Real.exp (-tN h.R (i + 1)) / h.K M) hG hν (fun ω => by rw [hd ω]) f
  have m7 : MeasurableSet {ω | ∀ t ∈ 𝒟, ∃ U : Matrix (Fin N) (Fin k₀) ℂ,
      TwoGauss.IsFrame U t ∧ Real.exp (-l) ≤ sv (bF (h.dR ω (i + 1)) f * U) (k₀ - 1)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      hB (last_frame_closed t _ _).measurableSet
  have hgB : Measurable fun ω => gB (h.dR ω (i + 1)) ((h.rs ω).Δ S) := by
    unfold gB
    exact last_inv_meas ((last_inv_meas hG).add hΔ)
  have m8 : MeasurableSet {ω | ∃ isNorm : Bool, ∃ t ∈ 𝒟, ∃ χ : Site h.L → ℂ,
      JointWitness (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) F₀ (Finset.univ.image f)
        (Real.exp (2 * lZ)) τ T isNorm x χ ∧
      ∀ z ∈ t.image f, 2 * Real.exp (-R) ≤
        ‖jointWitnessVec (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) F₀ χ z‖} := by
    have e1 : {ω | ∃ isNorm : Bool, ∃ t ∈ 𝒟, ∃ χ : Site h.L → ℂ,
        JointWitness (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) F₀ (Finset.univ.image f)
          (Real.exp (2 * lZ)) τ T isNorm x χ ∧
        ∀ z ∈ t.image f, 2 * Real.exp (-R) ≤
          ‖jointWitnessVec (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) F₀ χ z‖} =
        ⋃ isNorm : Bool, ⋃ t ∈ 𝒟, (fun ω => gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) ⁻¹'
          {Gb | ∃ χ : Site h.L → ℂ, JointWitness Gb F₀ (Finset.univ.image f)
            (Real.exp (2 * lZ)) τ T isNorm x χ ∧
          ∀ z ∈ t.image f, 2 * Real.exp (-R) ≤ ‖jointWitnessVec Gb F₀ χ z‖} := by
      ext ω
      simp
    rw [e1]
    exact MeasurableSet.iUnion fun isNorm => MeasurableSet.biUnion 𝒟.countable_toSet fun t _ =>
      hgB (last_witness_closed F₀ _ _ (Real.exp_pos _) _ _ _ isNorm x).measurableSet
  exact (m0.inter m1).inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter m8))))))

end Meas

/-! ### The state at a return -/

section State

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ}

/-- A field with positive imaginary parts at a return is the positive root of the reference
matrix. -/
private theorem diag_statePt (ok : h.OK lo pr e M) (hK : 0 < h.K M) {ω : h.Ω} {i : ℕ}
    (hν : ∀ z, 0 < ((h.dR ω (i + 1)).ν z).im) :
    StatePt (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)) := by
  have hd := diag_dR ok ω i
  set p : (Site h.L → ℝ) × ℝ :=
    (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) with hp
  set H0 := (h.R.leg i).H0 ω with hH0
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hreal : RealSym (h.Href ω i (h.R.ret (i + 1))) :=
    diag_realSym_add ((hN i).2.2.2.1 ω).1 (diag_realSym_diag _)
  have hdom : p ∈ rootDomain' H0 0 (1 / h.K M) := by
    by_contra hcon
    have h1 : (h.dR ω (i + 1)).ν = 0 := by
      rw [hd]
      change rootField' H0 0 (1 / h.K M) p = 0
      unfold rootField'
      exact dite_eq_right hcon
    have h2 := hν 0
    rw [h1] at h2
    simp at h2
  have hroot : IsPositiveRoot (respHam' H0 p.1) 0 (h.dR ω (i + 1)).β (h.dR ω (i + 1)).ν := by
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
    have hν : (h.dR ω (i + 1)).ν = (show ∃ ν q, _ from hdom).choose := by
      rw [hd]
      change rootField' H0 0 (1 / h.K M) p = _
      unfold rootField'
      exact dite_eq_left hdom
    rw [hν, hd]
    exact hq'.1
  obtain ⟨h1, h2⟩ := diag_dR_mass ok ω i
  refine ⟨hreal, h1 ▸ hK, ?_, hroot, ?_⟩
  · rw [h2]
    positivity
  · rw [hd]
    rfl

/-- With the comparisons at a return the field has positive imaginary parts. -/
private theorem diag_im_pos (ok : h.OK lo pr e M) {ω : h.Ω} {i : ℕ} {θ e' s : ℝ}
    {G : Spatial.CellGrid h.L} (hcmp : h.CmpAt lo.toLowPar θ e' s G (h.dR ω (i + 1))) :
    ∀ z, 0 < ((h.dR ω (i + 1)).ν z).im := by
  have hd := diag_dR ok ω i
  set p : (Site h.L → ℝ) × ℝ :=
    (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) with hp
  set H0 := (h.R.leg i).H0 ω with hH0
  have hdom : p ∈ rootDomain' H0 0 (1 / h.K M) := by
    unfold CenHost.CmpAt at hcmp
    rw [hd] at hcmp
    exact uniform_entranceLow_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcmp
  obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
  have hν : (h.dR ω (i + 1)).ν = (show ∃ ν q, _ from hdom).choose := by
    rw [hd]
    change rootField' H0 0 (1 / h.K M) p = _
    unfold rootField'
    exact dite_eq_left hdom
  rw [hν]
  exact hq'.1.2.2

/-- The range of the reference matrix at a return. -/
private theorem diag_href_range (ok : h.OK lo pr e M) (hK : 0 < h.K M) (ω : h.Ω) (i : ℕ) :
    HopRange (h.Href ω i (h.R.ret (i + 1))) (h.K M ^ (2 * lo.D₂)) := by
  have hhop := ok.hop i ω
  have hK0 : 0 ≤ h.K M ^ (2 * lo.D₂) := Real.rpow_nonneg hK.le _
  have hoff : ∀ x z : Site h.L, x ≠ z → h.Href ω i (h.R.ret (i + 1)) x z =
      (h.R.leg i).H0 ω x z := fun x z hxz => by
    unfold CenHost.Href
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ hxz, add_zero]
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    exact (hoff x z hne).trans (hhop.1 x z hxz)
  · exact (Finset.sum_congr rfl fun z hz => congrArg norm
      (hoff x z (Finset.ne_of_mem_erase hz).symm)).trans_le (hhop.2 x)

/-- The residuals of two histories with the same past at the start agree. -/
private theorem diag_rs_agree (hw : WarmData (h.R.ret 0) h.rs) {ω ω' : h.Ω}
    (h1 : ω.1 = ω'.1) (h2 : ∀ j : Fin h.n, (j : ℕ) < h.R.ret 0 → ω.2.1 j = ω'.2.1 j) :
    h.rs ω = h.rs ω' := by
  have a1 : (h.rs ω).B = (h.rs ω').B := funext fun A => last_agree (hw A).1 h1 h2
  have a2 : (h.rs ω).lr = (h.rs ω').lr := funext fun A => by
    ext x z
    exact last_agree ((measurable_id (α := Matrix (Site h.L) (Site h.L) ℂ)).eval_matrix.comp
      (hw A).2.1) h1 h2
  have a3 : (h.rs ω).dg = (h.rs ω').dg := funext fun A => last_agree (hw A).2.2.1 h1 h2
  have a4 : (h.rs ω).cells = (h.rs ω').cells := funext fun A =>
    ((last_agree_set ((hw A).2.2.2 ((h.rs ω).cells A)) h1 h2).1 rfl).symm
  obtain ⟨b1, b2, b3, b4⟩ : (h.rs ω).B = (h.rs ω').B ∧ (h.rs ω).lr = (h.rs ω').lr ∧
    (h.rs ω).dg = (h.rs ω').dg ∧ (h.rs ω).cells = (h.rs ω').cells := ⟨a1, a2, a3, a4⟩
  generalize h.rs ω = r at *
  generalize h.rs ω' = r' at *
  cases r
  cases r'
  simp only at b1 b2 b3 b4
  rw [b1, b2, b3, b4]

end State

/-! ### The exchange in an evolution -/

section Exch

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e₀ M R T : ℝ} {N i s : ℕ}

/-- The return `i + 1` is the round `s`, `R = R_s` and `T = t_s`. -/
structure diag_Round (h : TrnHost) (pr : CenPar) (M : ℝ) (i s : ℕ) (R T : ℝ) : Prop where
  /-- `1 ≤ s`. -/
  lower : 1 ≤ s
  /-- `s ≤ 500`. -/
  upper : s ≤ 500
  /-- The level of the round. -/
  level : lvJ pr M + s = i + 1
  /-- The scale of the round. -/
  scale : R = roundRtest pr.c₃ pr.C₁ pr.Rs M s
  /-- The time of the round. -/
  time : tN h.R (i + 1) = T

/-- The history in which the increments over the free grid interval of variance `σ²` and the one of
the round `s` at the sites `e j` are replaced by `X` and `Z`. -/
def diag_exch (h : TrnHost) (lo : TrnLow) (M R : ℝ) (s : ℕ) {N : ℕ} (e : Fin N → Site h.L)
    (ω : h.Ω) (p : (Fin N → ℝ) × (Fin N → ℝ)) : h.Ω :=
  last_swap (M ^ (-(2 * lo.D₂ + 130))) (Real.exp (-(20 * R)))
    (last_dir (h.R.leg 0).g (1 / h.K M) (h.kf 0) (h.kf 1) (M ^ (-(2 * lo.D₂ + 130))))
    (last_dir (h.R.leg 0).g (1 / h.K M) (h.kf s) (h.kf (s + 1)) (Real.exp (-(20 * R)))) e ω p

/-- The nodes and the variances of the two free intervals. -/
private theorem diag_free (ok : h.OK lo pr e₀ M) (hr : diag_Round h pr M i s R T) :
    h.R.ret 0 ≤ h.kf 0 ∧ h.kf 0 ≤ h.kf 1 ∧ h.kf 1 ≤ h.kf s ∧ h.kf s ≤ h.kf (s + 1) ∧
    h.kf (s + 1) ≤ h.R.ret (i + 1) ∧ h.R.ret (i + 1) ≤ h.n ∧
    remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf 0)) -
      remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf 1)) = (M ^ (-(2 * lo.D₂ + 130))) ^ 2 ∧
    remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf s)) -
      remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf (s + 1))) = Real.exp (-(20 * R)) ^ 2 := by
  obtain ⟨f0, f1, f2, f3, f4⟩ := ok.free
  obtain ⟨hs1, hs2, hl, hR, -⟩ := hr
  have hmono : ∀ a b, a ≤ b → b ≤ 501 → h.kf a ≤ h.kf b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun hb => (ih (by omega)).trans (f1 b (by omega)).le
  refine ⟨f0, hmono _ _ (by omega) (by omega), hmono _ _ hs1 (by omega),
    hmono _ _ (by omega) (by omega),
    (hmono _ 501 (by omega) le_rfl).trans (f2.trans (ok.coh.1.monotone (by omega))),
    (ok.coh.1.monotone (by omega)).trans ok.nodes.2.le, f3, ?_⟩
  rw [f4 s hs1 hs2, ← Real.exp_natCast_mul, ← hR]
  congr 1
  push_cast
  ring

/-- The exchange keeps the law. -/
private theorem diag_exch_law (ok : h.OK lo pr e₀ M) (hr : diag_Round h pr M i s R T)
    (hM : 0 < M) (hK : 0 < h.K M) {e : Fin N → Site h.L} (he : Function.Injective e) :
    MeasurePreserving (fun q : h.Ω × ((Fin N → ℝ) × (Fin N → ℝ)) =>
      diag_exch h lo M R s e q.1 q.2)
      (h.μ.prod (twoGaussLaw N (M ^ (-(2 * lo.D₂ + 130))) R)) h.μ := by
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7⟩ := diag_free ok hr
  have hσ : 0 < M ^ (-(2 * lo.D₂ + 130)) := Real.rpow_pos_of_pos hM _
  have hγ : 0 < 1 / h.K M := by positivity
  exact last_swap_law h.P hσ
    (last_dir_sq _ hγ hσ f1 (f2.trans (f3.trans (f4.trans f5))) f6)
    (last_dir_sq _ hγ (Real.exp_pos _) f3 (f4.trans f5) f7) (diag_dir_orth _ _ _ _ f2) he

/-- A second exchange forgets the first one. -/
private theorem diag_exch_exch (ok : h.OK lo pr e₀ M) (hr : diag_Round h pr M i s R T)
    (hM : 0 < M) (hK : 0 < h.K M) {e : Fin N → Site h.L} (he : Function.Injective e) (ω : h.Ω)
    (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    diag_exch h lo M R s e (diag_exch h lo M R s e ω p) q = diag_exch h lo M R s e ω q := by
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7⟩ := diag_free ok hr
  exact diag_swap_swap _ (by positivity) (Real.rpow_pos_of_pos hM _) (Real.exp_pos _) f1 f2 f3
    (f4.trans f5) f6 f7 he ω p q

/-- The seeds and the draws before the start do not change. -/
private theorem diag_exch_past (ok : h.OK lo pr e₀ M) (hr : diag_Round h pr M i s R T)
    (e : Fin N → Site h.L) (ω : h.Ω) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    (diag_exch h lo M R s e ω p).1 = ω.1 ∧
      ∀ j : Fin h.n, (j : ℕ) < h.R.ret 0 → (diag_exch h lo M R s e ω p).2.1 j = ω.2.1 j := by
  obtain ⟨f0, f1, f2, -⟩ := diag_free ok hr
  exact ⟨rfl, fun j hj => diag_swap_past _ _ _ _ f1 f2 ω p j (hj.trans_le f0)⟩

/-- The residuals do not change. -/
private theorem diag_exch_rs (ok : h.OK lo pr e₀ M) (hr : diag_Round h pr M i s R T)
    (e : Fin N → Site h.L) (ω : h.Ω) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    h.rs (diag_exch h lo M R s e ω p) = h.rs ω :=
  diag_rs_agree ok.warmData.1 (diag_exch_past ok hr e ω p).1 (diag_exch_past ok hr e ω p).2

/-- The native potential at the start of the evolution, as a function of the past. -/
private theorem diag_exch_start (ok : h.OK lo pr e₀ M) (hr : diag_Round h pr M i s R T)
    (e : Fin N → Site h.L) (ω : h.Ω) (p : (Fin N → ℝ) × (Fin N → ℝ)) (z : Site h.L) :
    h.v₀ (diag_exch h lo M R s e ω p) z = h.v₀ ω z ∧
      gridX (h.R.leg 0).g (h.R.leg 0).γ (h.R.ret 0) (diag_exch h lo M R s e ω p) z =
        gridX (h.R.leg 0).g (h.R.leg 0).γ (h.R.ret 0) ω z := by
  obtain ⟨h1, h2⟩ := diag_exch_past ok hr e ω p
  refine ⟨congrFun (last_agree ok.warmData.2.1 h1 h2) z, ?_⟩
  unfold gridX
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [h2 j hj]
  · rfl

/-- The difference of the native potentials at the return of two exchanges of one history. -/
private theorem diag_exch_v (ok : h.OK lo pr e₀ M) (hr : diag_Round h pr M i s R T)
    (hM : 0 < M) (hK : 0 < h.K M) (hY : h.Y ≠ 0) {e : Fin N → Site h.L}
    (he : Function.Injective e) (ω : h.Ω) (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    (∀ j, h.Y * (h.v (diag_exch h lo M R s e ω p) (h.R.ret (i + 1)) (e j) -
      h.v (diag_exch h lo M R s e ω q) (h.R.ret (i + 1)) (e j)) =
        p.1 j - q.1 j + (p.2 j - q.2 j)) ∧
    ∀ z, (∀ j, e j ≠ z) → h.v (diag_exch h lo M R s e ω p) (h.R.ret (i + 1)) z =
      h.v (diag_exch h lo M R s e ω q) (h.R.ret (i + 1)) z := by
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7⟩ := diag_free ok hr
  constructor
  · intro j
    have h1 := diag_exch_start ok hr e ω p (e j)
    have h2 := diag_exch_start ok hr e ω q (e j)
    have h3 := diag_swap_X (h.R.leg 0).g (γ := 1 / h.K M) (by positivity)
      (Real.rpow_pos_of_pos hM (-(2 * lo.D₂ + 130))) (Real.exp_pos (-(20 * R))) f1 f2 f3
      (f4.trans f5) f4 f6 f7 he ω p q j
    rw [← h3]
    unfold CenHost.v
    rw [h1.1, h1.2, h2.1, h2.2, ok.scale.2]
    change h.Y * (_ + (gridX _ _ _ (diag_exch h lo M R s e ω p) (e j) - _) / h.Y -
      (_ + (gridX _ _ _ (diag_exch h lo M R s e ω q) (e j) - _) / h.Y)) =
      gridX _ _ _ (diag_exch h lo M R s e ω p) (e j) -
        gridX _ _ _ (diag_exch h lo M R s e ω q) (e j)
    field_simp
    ring
  · intro z hz
    have h1 := diag_exch_start ok hr e ω p z
    have h2 := diag_exch_start ok hr e ω q z
    unfold CenHost.v
    rw [h1.1, h1.2, h2.1, h2.2]
    congr 3
    exact (last_swap_X_off _ _ _ _ _ _ ω p hz).trans
      (last_swap_X_off _ _ _ _ _ _ ω q hz).symm

end Exch

/-! ### The failure section of one candidate -/

section Sec

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e₀ M : ℝ}

/-- The sizes of a warm candidate: (34.8)–(34.10) [trn:prefix], [trn:unmarked], with `r` for the
bound of the rank. -/
def diag_Cand (h : TrnHost) (H₃ r : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  ω ∈ h.warm ∧ ∑ A ∈ S, (h.rs ω).B A ≤ H₃ * pVol h.L ∧ (S.card : ℝ) ≤ H₃ * pVol h.L ∧
    (((h.rs ω).D S).rank : ℝ) ≤ r

/-- Two warm histories without truncated draws that reach the return `i + 1` with the same warm
data, and whose native potentials agree off the patch and one site, have reference matrices that
differ by the native diagonal on the patch and a remote change. -/
def diag_Two (h : TrnHost) (lo : TrnLow) (pr : CenPar) (M : ℝ) (i : ℕ) (T : ℝ) : Prop :=
  ∀ ω ∈ h.warm ∩ h.Untr, ∀ ω' ∈ h.warm ∩ h.Untr, h.Reach ω (i + 1) → h.Reach ω' (i + 1) →
    h.rs ω = h.rs ω' → ∀ S ∈ h.inAt pr M ω (i + 1), S ∈ h.inAt pr M ω' (i + 1) →
    ∀ x : Site h.L,
    (∀ z, z ∉ insert x (h.nb M ω S) →
      h.v ω (h.R.ret (i + 1)) z = h.v ω' (h.R.ret (i + 1)) z) →
    ∃ Dfar : Matrix (Site h.L) (Site h.L) ℂ, RealSym Dfar ∧ ‖Dfar‖ ≤ 4 * ((h.L : ℝ) ^ 2) ^ lo.aH ∧
      (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ (h.rs ω).supp S,
        Real.exp (10 * T) < torusDist z y ∧ Real.exp (10 * T) < torusDist z' y) ∧
      h.Href ω i (h.R.ret (i + 1)) - h.Href ω' i (h.R.ret (i + 1)) =
        rdiag (fun z => h.Y * (h.v ω (h.R.ret (i + 1)) z - h.v ω' (h.R.ret (i + 1)) z)) + Dfar

/-- The bound of a failure section at the constants `c₄`, `ε₀` and the thresholds `R₀`, `n₀`. -/
def diag_Sec (c₄ ε₀ R₀ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, n₀ ≤ k → ∀ N : ℕ, k ≤ N →
    ∀ (σ : ℝ) (dS w : Fin N → ℝ) (HH l : ℝ) (𝒟 : Finset (Finset (Fin N)))
      (Sec : Set ((Fin N → ℝ) × (Fin N → ℝ))),
    0 < σ → Real.exp (-(20 * R)) ≤ σ → Real.log N ≤ ε₀ * R → Real.log 𝒟.card ≤ ε₀ * k * R →
    Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε₀ * R → 0 ≤ HH → (HH + 1) * logQ σ w ≤ ε₀ * k * R →
    0 ≤ l →
    (∀ a ∈ Sec ∩ secCut N σ R, ∃ (m : ℕ) (C : Matrix (Fin N) (Fin N) ℂ)
      (B : Matrix (Fin m) (Fin N) ℂ) (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))),
      Frozen ε₀ R k σ dS w HH l 𝒟 C B 𝒰 ∧
      Sec ∩ secCut N σ R ⊆ witnessSet R C B 𝒟 (dS - a.1 - a.2) 𝒰) →
    twoGaussLaw N σ R Sec ≤
      ENNReal.ofReal (Real.exp (-(c₄ * k * R)) + 4 * N * Real.exp (-((R * N) ^ 2 / 2)))

/-- The sizes of a warm candidate: the low rank part, the diagonal, the change, the buffer with an
extra site and the rank. -/
private theorem diag_cand_sizes {Cx ε₀ c₄ R₀ lZ R τ T HH l r : ℝ} {n₀ k₀ m : ℕ}
    (ok : h.OK lo pr e₀ M)
    (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃)
    (num : diag_Num lo.D₂ pr.H₃ Cx ε₀ c₄ lo.CF R₀ n₀ M (h.K M) (pVol h.L) lZ R τ T HH l r k₀ m)
    {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)}
    (hω : diag_Cand h pr.H₃ r ω S) (x : Site h.L) :
    ‖(h.rs ω).D S‖ ≤ M ^ (lo.D₂ + 2) ∧ (∀ z, |(h.rs ω).d S z| ≤ M ^ (lo.D₂ + 2)) ∧
      ‖(h.rs ω).Δ S‖ ≤ M ^ (lo.D₂ + 2) ∧
      ((insert x (diag_buf M ((h.rs ω).supp S))).card : ℝ) ≤ M ^ (lo.D₂ + 6) := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hK : 0 < h.K M := by linarith [num.mass]
  obtain ⟨hwarm, hB, hSc, -⟩ := hω
  have hres := (ok.resid ω hwarm).1
  have hp1 : 1 ≤ pVol h.L := ok.range.1.2.2.2.1
  have hHp : 0 ≤ pr.H₃ * pVol h.L := mul_nonneg (by linarith) (by linarith)
  have hP : 0 < M ^ lo.D₂ := Real.rpow_pos_of_pos hM0 _
  obtain ⟨h1, h2⟩ := diag_resid_sizes hres hM1 hK num.sqK hD S
  have h3 := diag_change_norm hres hM1 hK num.sqK hD S
  have h4 : M ^ lo.D₂ * ∑ A ∈ S, (h.rs ω).B A ≤ M ^ (lo.D₂ + 2) := by
    refine le_trans ?_ num.change
    have h5 := mul_le_mul_of_nonneg_left hB hP.le
    have h6 := mul_nonneg hP.le hHp
    linarith
  have h5 : 2 * M ^ lo.D₂ * ∑ A ∈ S, (h.rs ω).B A ≤ M ^ (lo.D₂ + 2) :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans num.change
  refine ⟨h1.trans h4, fun z => (h2 z).trans h4, h3.trans h5, ?_⟩
  have hFc : (((h.rs ω).supp S).card : ℝ) ≤
      M ^ lo.D₂ * (pr.H₃ * pVol h.L + pr.H₃ * pVol h.L) := by
    refine (diag_resid_card hres S).trans (mul_le_mul_of_nonneg_left ?_ hP.le)
    exact add_le_add hSc hB
  have h6 : ((insert x (diag_buf M ((h.rs ω).supp S))).card : ℝ) ≤
      (diag_buf M ((h.rs ω).supp S)).card + 1 := by
    exact_mod_cast Finset.card_insert_le _ _
  refine h6.trans (le_trans ?_ num.sites)
  have h7 := (diag_buf_card M ((h.rs ω).supp S)).trans
    (mul_le_mul_of_nonneg_right hFc (by positivity))
  linarith

/-- The bounds (33.17) [low:I:13] for two exchanges of one history that satisfy the joint
conditions: the second pair of increments is in the exceptional set of the data at the first. -/
private theorem diag_incl {ε₀ c₄ R₀ lZ R τ T HH l r : ℝ} {n₀ k₀ m i s : ℕ} (ok : h.OK lo pr e₀ M)
    (hD : 10 ≤ lo.D₂) (hY : 0 < h.Y)
    (num : diag_Num lo.D₂ pr.H₃ (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀
      M (h.K M) (pVol h.L) lZ R τ T HH l r k₀ m)
    (hr : diag_Round h pr M i s R T) (htwo : diag_Two h lo pr M i T)
    {ω : h.Ω} (hwarm : ω ∈ h.warm) {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} {N : ℕ}
    {e : Fin N → Site h.L}
    (he : Function.Injective e)
    (himg : Finset.univ.image e = insert x (diag_buf M ((h.rs ω).supp S)))
    (hNM : (N : ℝ) ≤ M ^ (lo.D₂ + 6)) (hDS : ‖(h.rs ω).D S‖ ≤ M ^ (lo.D₂ + 2))
    (hdS : ∀ z, |(h.rs ω).d S z| ≤ M ^ (lo.D₂ + 2)) {𝒟 : Finset (Finset (Fin N))}
    {a y : (Fin N → ℝ) × (Fin N → ℝ)}
    (hac : a ∈ secCut N (M ^ (-(2 * lo.D₂ + 130))) R)
    (hyc : y ∈ secCut N (M ^ (-(2 * lo.D₂ + 130))) R)
    (ha : diag_Good h lo pr M i lZ R τ T HH l k₀ S x ((h.rs ω).supp S) e 𝒟
      (diag_exch h lo M R s e ω a))
    (hy : diag_Good h lo pr M i lZ R τ T HH l k₀ S x ((h.rs ω).supp S) e 𝒟
      (diag_exch h lo M R s e ω y)) :
    y ∈ witnessSet R (patchC (h.dR (diag_exch h lo M R s e ω a) (i + 1)) e)
      (bF (h.dR (diag_exch h lo M R s e ω a) (i + 1)) e) 𝒟
      ((fun i => (h.rs ω).d S (e i)) - a.1 - a.2)
      (LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e)) ⊔
        Submodule.span ℂ {WithLp.toLp 2 ((inc e)ᴴ *ᵥ Pi.single x 1)}) := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hres := (ok.resid ω hwarm).1
  have hK : 0 < h.K M := by linarith [num.mass]
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hDΛ : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
  have hlZ := num.sizes
  have hra := diag_exch_rs ok hr e ω a
  have hry := diag_exch_rs ok hr e ω y
  obtain ⟨hv1, hv2⟩ := diag_exch_v ok hr hM0 hK hY.ne' he ω y a
  set ωa := diag_exch h lo M R s e ω a with hωa
  set ωy := diag_exch h lo M R s e ω y with hωy
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := ha
  obtain ⟨y1, y2, y3, y4, y5, -, -, isNorm, t, ht, χ, hW, hlow⟩ := hy
  have hnb : h.nb M ωy S = diag_buf M ((h.rs ω).supp S) := by
    unfold CenHost.nb diag_buf
    rw [hry]
  obtain ⟨Dfar, d1, d2, d3, d4⟩ := htwo ωy y1 ωa a1 y2 a2 (hry.trans hra.symm) S y3 a3 x
    fun z hz => hv2 z fun i hi => hz (by
      rw [hnb, ← himg]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hsa := diag_statePt ok hK a4
  have hsy := diag_statePt ok hK y4
  obtain ⟨hma, hβa⟩ := diag_dR_mass ok ωa i
  obtain ⟨hmy, hβy⟩ := diag_dR_mass ok ωy i
  rw [hr.time] at hβa hβy
  have hsupp : (h.rs ω).supp S ⊆ Finset.univ.image e := by
    rw [himg]
    exact (diag_buf_sub M _).trans (Finset.subset_insert _ _)
  have hΔ := diag_change_patch hres S he hsupp
  obtain ⟨s1, s2⟩ := diag_parts_supp hres S
  have hlZ0 : 0 ≤ lZ := le_trans (mul_nonneg (by linarith) (by linarith)) hlZ
  have hcap : ∀ {d : RespData h.L}, LogCapLe d lZ → LogCapLe d (2 * lZ) :=
    fun hd u u' z => (hd u u' z).trans (Real.exp_le_exp.2 (by linarith))
  -- the sizes of the increments
  have hσN : M ^ (-(2 * lo.D₂ + 130)) * (R * N) ≤ 1 := by
    have hR := num.largeR
    have h1 : R * N ≤ M * M ^ (lo.D₂ + 6) :=
      mul_le_mul hR.2.2 hNM (Nat.cast_nonneg _) hM0.le
    calc _ ≤ M ^ (-(2 * lo.D₂ + 130)) * (M ^ (1 : ℝ) * M ^ (lo.D₂ + 6)) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM0.le _)
      _ = M ^ (-(2 * lo.D₂ + 130) + (1 + (lo.D₂ + 6))) := by
          rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hsN : Real.exp (-(20 * R)) * (R * N) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith [num.largeR.2.1])
      (Nat.cast_nonneg _))) hσN
    rw [hexp]
    exact Real.exp_le_exp.2 (by linarith [num.dev])
  have hcut : ∀ q ∈ secCut N (M ^ (-(2 * lo.D₂ + 130))) R, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 :=
    fun q hq => ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hq.1 i).trans hσN,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hq.2 i).trans hsN⟩
  have hnorms : ‖((h.rs ω).D S).submatrix e e‖ + ‖fun i => (h.rs ω).d S (e i)‖ + ‖y.1‖ + ‖y.2‖ +
      ‖a.1‖ + ‖a.2‖ + N ≤ Real.exp (2 * lZ) := by
    have h1 : ‖((h.rs ω).D S).submatrix e e‖ ≤ N * M ^ (lo.D₂ + 2) :=
      last_norm_entries (Real.rpow_nonneg hM0.le _) fun i j =>
        (last_entry_le ((h.rs ω).D S) (e i) (e j)).trans hDS
    have h2 : ‖fun i => (h.rs ω).d S (e i)‖ ≤ M ^ (lo.D₂ + 2) :=
      (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hM0.le _)).2 fun i => hdS _
    have h3 : (N : ℝ) * M ^ (lo.D₂ + 2) ≤ M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2) :=
      mul_le_mul_of_nonneg_right hNM (Real.rpow_nonneg hM0.le _)
    have h4 : (1 : ℝ) ≤ M ^ (lo.D₂ + 6) := Real.one_le_rpow hM1 (by linarith)
    have h5 : (1 : ℝ) ≤ M ^ (lo.D₂ + 2) := Real.one_le_rpow hM1 (by linarith)
    have h6 : M ^ (lo.D₂ + 6) ≤ M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2) :=
      le_mul_of_one_le_right (by linarith) h5
    have h7 : M ^ (lo.D₂ + 2) ≤ M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2) :=
      le_mul_of_one_le_left (by linarith) h4
    have h8 : 7 * (M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2)) ≤ Real.exp (2 * lZ) := by
      have h9 : (7 : ℝ) ≤ Real.exp (6 * Real.log M) := by
        linarith [Real.add_one_le_exp (6 * Real.log M)]
      calc 7 * (M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2))
          ≤ Real.exp (6 * Real.log M) * (M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2)) :=
            mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = Real.exp (6 * Real.log M + ((lo.D₂ + 6) * Real.log M + (lo.D₂ + 2) * Real.log M)) := by
            rw [hexp, hexp, ← Real.exp_add, ← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    obtain ⟨c1, c2⟩ := hcut y hyc
    obtain ⟨c3, c4⟩ := hcut a hac
    linarith
  have hp1 : 1 ≤ pVol h.L := ok.range.1.2.2.2.1
  have hfar : ‖Dfar‖ ≤ Real.exp ((|lo.aH| + 2) * pVol h.L) := by
    refine d2.trans ?_
    have hL0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
      have : (0 : ℝ) < h.L := by exact_mod_cast NeZero.pos h.L
      positivity
    have h1 : ((h.L : ℝ) ^ 2) ^ lo.aH ≤ Real.exp (|lo.aH| * pVol h.L) := by
      rw [Real.rpow_def_of_pos hL0]
      refine Real.exp_le_exp.2 ?_
      have h2 : Real.log ((h.L : ℝ) ^ 2) = pVol h.L - 1 := by unfold pVol; ring
      rw [h2, mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have h3 : (4 : ℝ) ≤ Real.exp (2 * pVol h.L) := by
      have h4 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
      rw [← Real.exp_add] at h4
      exact h4.trans (Real.exp_le_exp.2 (by linarith))
    rw [add_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul h3 h1 (by positivity) (Real.exp_pos _).le
  have hrd : (rdiag (fun z => h.Y * (h.v ωy (h.R.ret (i + 1)) z - h.v ωa (h.R.ret (i + 1)) z)) :
      Matrix (Site h.L) (Site h.L) ℂ) = inc e * rdiag (y.1 - a.1 + y.2 - a.2) * (inc e)ᴴ := by
    refine diag_diag_patch he (fun i => ?_) fun z hz => ?_
    · rw [hv1 i]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · rw [hv2 z hz, sub_self, mul_zero]
  rw [hry] at hW hlow d3
  rw [num.scale] at hlow ⊢
  refine (inner_exact (|lo.aH| + 2)).choose_spec.2 h.L N e (h.Href ωy i (h.R.ret (i + 1)))
    (h.Href ωa i (h.R.ret (i + 1))) Dfar (h.dR ωy (i + 1)) (h.dR ωa (i + 1)) ((h.rs ω).supp S)
    (((h.rs ω).D S).submatrix e e) (fun i => (h.rs ω).d S (e i)) y.1 y.2 a.1 a.2
    (2 * lZ) τ T (h.K M ^ (2 * lo.D₂)) isNorm x χ t he ?_
    hsy hsa (hma.trans hmy.symm) (hβa.trans hβy.symm) (by rw [hβy, hmy])
    (by rw [hmy]; exact num.mass)
    (by rw [hmy]; linarith [num.logK]) (hcap y5) (hcap a5) num.tau.1 num.tau.2 (by linarith)
    num.exact num.vol.1 ?_ num.hop ?_ (fun i hi => ⟨fun i' => ⟨s1 _ _ (Or.inl hi),
      s1 _ _ (Or.inr hi)⟩, s2 _ hi⟩) hnorms (by rw [d4, hrd]) d1 hfar d3 ?_ ?_ 𝒟 ht
  · rw [himg]
    exact Finset.insert_subset_insert _ (diag_buf_sub M _)
  · intro M' hM'
    rcases hM' with rfl | hM'
    · exact diag_href_range ok hK _ _
    · rw [Set.mem_singleton_iff.1 hM']
      exact diag_href_range ok hK _ _
  · rw [hΔ]
    exact diag_resid_real hres S
  · rw [hΔ]
    exact hW
  · intro i hi
    rw [hΔ]
    exact hlow (e i) (Finset.mem_image_of_mem e hi)

/-- The probability of the joint conditions in the two free increments, for a warm candidate and
everything else fixed: at most `e^{−c_4k_0R} + e^{−R²/4}`. -/
private theorem diag_section {c₄ ε₀ R₀ lZ R τ T HH l r : ℝ} {n₀ k₀ m i s : ℕ} (hε : 0 < ε₀)
    (hsec : diag_Sec c₄ ε₀ R₀ n₀)
    (ok : h.OK lo pr e₀ M) (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃) (hY : 0 < h.Y)
    (num : diag_Num lo.D₂ pr.H₃ (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀
      M (h.K M) (pVol h.L) lZ R τ T HH l r k₀ m)
    (hr : diag_Round h pr M i s R T) (htwo : diag_Two h lo pr M i T)
    {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} (hω : diag_Cand h pr.H₃ r ω S)
    {x : Site h.L} {N : ℕ} {e : Fin N → Site h.L} (he : Function.Injective e)
    (himg : Finset.univ.image e = insert x (diag_buf M ((h.rs ω).supp S)))
    {𝒟 : Finset (Finset (Fin N))} (h𝒟 : ∀ t ∈ 𝒟, t.card ≤ m) :
    twoGaussLaw N (M ^ (-(2 * lo.D₂ + 130))) R
        {y | diag_Good h lo pr M i lZ R τ T HH l k₀ S x ((h.rs ω).supp S) e 𝒟
          (diag_exch h lo M R s e ω y)} ≤
      ENNReal.ofReal (Real.exp (-(c₄ * k₀ * R)) + Real.exp (-(R ^ 2 / 4))) := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hK : 0 < h.K M := by linarith [num.mass]
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hDΛ : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
  have hR4 := num.largeR.2.1
  obtain ⟨z1, z2, -, z4⟩ := diag_cand_sizes ok hD hH num hω x
  rw [← himg, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin] at z4
  by_cases hkN : k₀ ≤ N
  swap
  · have h0 : {y | diag_Good h lo pr M i lZ R τ T HH l k₀ S x ((h.rs ω).supp S) e 𝒟
        (diag_exch h lo M R s e ω y)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hkN ?_
      obtain ⟨-, -, -, -, -, -, hU, -, t, ht, -⟩ := hy
      obtain ⟨U, hU, -⟩ := hU t ht
      exact last_frame_card hU
    rw [h0, measure_empty]
    exact bot_le
  have hN : 1 ≤ N := num.largek.2.trans hkN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set dS : Fin N → ℝ := fun i => (h.rs ω).d S (e i) with hdS
  obtain ⟨-, -, -, w4, w5, w6⟩ := diag_weights hM1 hΛ hD hN z4 (dS := dS) fun i => z2 _
  have hcap := num.cap
  have hlZ : 0 ≤ lZ := le_trans (mul_nonneg (by linarith) (by linarith)) num.sizes
  have hHH := num.budget.1
  have h1 := hsec R num.largeR.1 k₀ num.largek.1 N hkN
    (M ^ (-(2 * lo.D₂ + 130))) dS (fun i => 2 * |dS i| + M ^ (-(lo.D₂ + 17)))
    HH l 𝒟 {y | diag_Good h lo pr M i lZ R τ T HH l k₀ S x ((h.rs ω).supp S) e 𝒟
      (diag_exch h lo M R s e ω y)}
    (Real.rpow_pos_of_pos hM0 _) (by
      rw [hexp]
      exact Real.exp_le_exp.2 (by linarith [num.dev])) (w6.trans (by linarith)) ?_
    (w4.trans (by linarith)) hHH ((mul_le_mul_of_nonneg_left w5 (by linarith)).trans num.budget.2)
    num.floor.1 ?_
  · refine h1.trans (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _))
    have h2 : 4 * (N : ℝ) ≤ Real.exp ((R * N) ^ 2 / 4) := by
      have h3 : 4 * (N : ℝ) ≤ (R * N) ^ 2 / 4 := by
        have h4 : 4 * (N : ℝ) ≤ R * N := mul_le_mul_of_nonneg_right hR4 (by linarith)
        have h5 : 4 ≤ R * N := by linarith
        nlinarith
      linarith [Real.add_one_le_exp ((R * N) ^ 2 / 4)]
    calc 4 * (N : ℝ) * Real.exp (-((R * N) ^ 2 / 2))
        ≤ Real.exp ((R * N) ^ 2 / 4) * Real.exp (-((R * N) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-((R * N) ^ 2 / 4)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
          exact pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hN') 2
  · have h2 := last_count N m 𝒟 h𝒟
    have hrhs : 0 ≤ ε₀ * k₀ * R :=
      mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) (by linarith)
    rcases Nat.eq_zero_or_pos 𝒟.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact hrhs
    refine le_trans ?_ num.count
    refine (Real.log_le_log (by exact_mod_cast h0) h2).trans ?_
    rw [Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Real.log_le_iff_le_exp (by positivity), ← hexp]
    have h3 : M ^ (lo.D₂ + 7) = M ^ (lo.D₂ + 6) * M := by
      rw [show lo.D₂ + 7 = lo.D₂ + 6 + 1 by ring, Real.rpow_add hM0, Real.rpow_one]
    have h4 : 2 ≤ M := by
      have h5 := Real.add_one_le_exp (Real.log M)
      rw [Real.exp_log hM0] at h5
      linarith
    rw [h3]
    nlinarith
  · intro a ha
    obtain ⟨ha1, ha2⟩ := ha
    have hs := diag_statePt ok hK ha1.2.2.2.1
    have hrs := diag_exch_rs ok hr e ω a
    refine ⟨_, patchC (h.dR (diag_exch h lo M R s e ω a) (i + 1)) e,
      bF (h.dR (diag_exch h lo M R s e ω a) (i + 1)) e,
      LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e)) ⊔
        Submodule.span ℂ {WithLp.toLp 2 ((inc e)ᴴ *ᵥ Pi.single x 1)}, ?_, fun y hy =>
      diag_incl ok hD hY num hr htwo hω.1 he himg z4 z1 z2 ha2 hy.2 ha1 hy.1⟩
    have hE := ha1.2.2.2.2.2.1 hkN
    unfold CenHost.w0 at hE
    rw [hrs] at hE
    refine diag_frozen num hD he hN z4 hs ha1.2.2.2.2.1 (fun i => z2 _)
      ha1.2.2.2.2.2.2.1 hE ?_
    have h2 : Module.finrank ℂ (LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e)) ⊔
        Submodule.span ℂ {WithLp.toLp 2 ((inc e)ᴴ *ᵥ Pi.single x 1)} :
          Submodule ℂ (EuclideanSpace ℂ (Fin N))) ≤ ((h.rs ω).D S).rank + 1 := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
      · have h3 : (((h.rs ω).D S).submatrix e e).rank = Module.finrank ℂ
            (LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e))) := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
          exact Matrix.rank_eq_finrank_range_toLin _ _ _
        rw [← h3]
        exact Matrix.rank_submatrix_le _ _ _
      · exact (finrank_span_le_card _).trans (by simp)
    have h3 : (((h.rs ω).D S).rank : ℝ) ≤ r := hω.2.2.2
    have h4 : ((300 * (((h.rs ω).D S).rank + 1) : ℕ) : ℝ) ≤ k₀ := by
      push_cast
      linarith [num.rank]
    have h5 : 300 * (((h.rs ω).D S).rank + 1) ≤ k₀ := by exact_mod_cast h4
    omega

end Sec

/-! ### The union over candidates, sites and supports -/

section Union

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e₀ M : ℝ}

open Classical in
/-- The sets of indices of the sites of a short path with `kk` sites in a set `F` of sites. -/
def diag_fam (L : ℕ) [NeZero L] (kk : ℕ) (F : Finset (Site L)) {N : ℕ} (e : Fin N → Site L) :
    Finset (Finset (Fin N)) :=
  Finset.univ.filter fun t => ∃ p : Fin kk → Site L, IsShortPath p ∧ (∀ i, p i ∈ F) ∧
    t.image e = Finset.univ.image p

/-- The members of the family have at most `kk` elements. -/
private theorem diag_fam_card {L : ℕ} [NeZero L] {kk : ℕ} {F : Finset (Site L)} {N : ℕ}
    {e : Fin N → Site L} (he : Function.Injective e) : ∀ t ∈ diag_fam L kk F e, t.card ≤ kk := by
  classical
  intro t ht
  obtain ⟨p, -, -, h1⟩ := (Finset.mem_filter.1 ht).2
  rw [← Finset.card_image_of_injective t he, h1]
  exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- A warm history without truncated draws at which a component is incoming, with the comparisons,
the entries, the exterior budget, the spaces of the paths and a witness, satisfies the joint
conditions at some extra site. -/
private theorem diag_cover {Cx ε₀ c₄ R₀ lZ R τ T HH l r : ℝ} {n₀ k₀ m i : ℕ}
    (ok : h.OK lo pr e₀ M) (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃)
    (num : diag_Num lo.D₂ pr.H₃ Cx ε₀ c₄ lo.CF R₀ n₀ M (h.K M) (pVol h.L) lZ R τ T HH l r k₀ m)
    {dm lam : ℝ} (hkm : (k₀ : ℝ) ≤ dm) (hl : l = lam / 2) {ω : h.Ω}
    {S : Finset (TileIndex h.N₁ h.N₂)} (hω : diag_Cand h pr.H₃ r ω S) (hU : ω ∈ h.Untr)
    (hreach : h.Reach ω (i + 1)) (hS : S ∈ h.inAt pr M ω (i + 1))
    (him : ∀ z, 0 < ((h.dR ω (i + 1)).ν z).im) (hcap : LogCapLe (h.dR ω (i + 1)) lZ)
    (hext : ∀ (x₀ : Site h.L) (N : ℕ) (e : Fin N → Site h.L), Function.Injective e →
      (∀ j, e j ∈ h.nb M ω S ∨ e j = x₀) → k₀ ≤ N →
      ExteriorBudget k₀ (patchC (h.dR ω (i + 1)) e) (fun j => h.w0 lo.toLowPar M ω S (e j)) HH)
    (hfl : ∀ p : Fin m → Site h.L, IsShortPath p → (∀ j, p j ∈ h.nb M ω S) →
      PathSpace (h.dR ω (i + 1)) p dm lam)
    (hwit : ∃ (isNorm : Bool) (x : Site h.L) (χ : Site h.L → ℂ),
      JointWitness (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) (h.nb M ω S)
        (Real.exp lZ) τ T isNorm x χ ∧
      ∃ p : Fin m → Site h.L, IsShortPath p ∧ (∀ j, p j ∈ h.nb M ω S) ∧
        ∀ j, 2 * Real.exp (-R) ≤
          ‖jointWitnessVec (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ (p j)‖) :
    ∃ x : Site h.L, diag_Good h lo pr M i lZ R τ T HH l k₀ S x ((h.rs ω).supp S)
      (diag_enum (insert x (diag_buf M ((h.rs ω).supp S))))
      (diag_fam h.L m (diag_buf M ((h.rs ω).supp S))
        (diag_enum (insert x (diag_buf M ((h.rs ω).supp S))))) ω := by
  classical
  obtain ⟨isNorm, x, χ, hW, p, hp, hpF, hlow⟩ := hwit
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hK : 0 < h.K M := by linarith [num.mass]
  have hres := (ok.resid ω hω.1).1
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hnb : h.nb M ω S = diag_buf M ((h.rs ω).supp S) := rfl
  rw [hnb] at hW hpF
  rw [hnb] at hext hfl
  set F := diag_buf M ((h.rs ω).supp S) with hF
  set e := diag_enum (insert x F) with he
  have hei : Function.Injective e := diag_enum_inj _
  have heA : Finset.univ.image e = insert x F := diag_enum_image _
  have hst := diag_statePt ok hK him
  refine ⟨x, ⟨hω.1, hU⟩, hreach, hS, him, hcap, fun hk => ?_, fun t ht => ?_, isNorm, ?_⟩
  · refine hext x _ e hei (fun j => ?_) hk
    have h1 : e j ∈ insert x F := by
      rw [← heA]
      exact Finset.mem_image_of_mem e (Finset.mem_univ j)
    rcases Finset.mem_insert.1 h1 with h2 | h2
    · exact Or.inr h2
    · exact Or.inl h2
  · obtain ⟨p', hp', hpF', ht'⟩ := (Finset.mem_filter.1 ht).2
    rw [hl]
    exact diag_frames hst hei ht' (hfl p' hp' hpF') hkm num.largek.2
  · set t : Finset (Fin (insert x F).card) := Finset.univ.filter fun j =>
      e j ∈ Finset.univ.image p with ht
    have hti : t.image e = Finset.univ.image p := by
      ext z
      constructor
      · intro hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 hj).2
      · intro hz
        have h1 : z ∈ Finset.univ.image e := by
          rw [heA]
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.mem_insert_of_mem (hpF j)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
        exact Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
    refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, hpF, hti⟩, χ, ?_, fun z hz => ?_⟩
    · rw [heA]
      have hZ2 : (2 : ℝ) ≤ Real.exp lZ := (le_max_left _ _).trans (hcap x x x)
      have hDΛ : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
      obtain ⟨-, -, z3, z4⟩ := diag_cand_sizes ok hD hH num hω x
      have hle : ∀ a, a ≤ lo.D₂ + 18 → M ^ a ≤ Real.exp lZ := fun a ha => by
        rw [hexp]
        exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right ha (by linarith)).trans num.sizes)
      have h1 := last_witness_insert hst hZ2 (fun x' z => (le_max_right _ _).trans
        ((le_max_right _ _).trans (hcap x' x' z))) (diag_resid_real hres S)
        (z3.trans (hle _ (by linarith))) (fun z w hzw => diag_resid_supp hres S hzw)
        (x := x) (le_trans ?_ (z4.trans (hle _ (by linarith)))) hW
      · rwa [← Real.exp_natCast_mul] at h1
      · exact_mod_cast Finset.card_le_card (Finset.insert_subset_insert x (diag_buf_sub M _))
    · rw [hti] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact hlow j

/-- The union over the candidates, the sites and the supports at one round of one evolution. -/
private theorem diag_union {c₄ ε₀ R₀ lZ R τ T HH l r : ℝ} {n₀ k₀ m i s : ℕ} (hε : 0 < ε₀)
    (hsec : diag_Sec c₄ ε₀ R₀ n₀) (ok : h.OK lo pr e₀ M) (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃)
    (hY : 0 < h.Y)
    (num : diag_Num lo.D₂ pr.H₃ (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀
      M (h.K M) (pVol h.L) lZ R τ T HH l r k₀ m)
    (hr : diag_Round h pr M i s R T) (htwo : diag_Two h lo pr M i T)
    (hcount : ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ), 1 + Real.log ((m₁ : ℝ) * m₂) ≤ p →
      0 ≤ p → (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
        Real.exp (lo.CF * p))
    {E : Set h.Ω}
    (hcov : ∀ ω ∈ E, ∃ S, (S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L) ∧ diag_Cand h pr.H₃ r ω S ∧
      ∃ x : Site h.L, diag_Good h lo pr M i lZ R τ T HH l k₀ S x ((h.rs ω).supp S)
        (diag_enum (insert x (diag_buf M ((h.rs ω).supp S))))
        (diag_fam h.L m (diag_buf M ((h.rs ω).supp S))
          (diag_enum (insert x (diag_buf M ((h.rs ω).supp S))))) ω) :
    h.μ E ≤ h.small := by
  classical
  have hM0 : 0 < M := by linarith [num.one]
  have hK : 0 < h.K M := by linarith [num.mass]
  have hP : IsProbabilityMeasure h.μ := by
    unfold CenHost.μ gridMeasure
    infer_instance
  have hP' : ∀ (N : ℕ) (σ R : ℝ), IsProbabilityMeasure (twoGaussLaw N σ R) := fun N σ R => by
    unfold twoGaussLaw
    infer_instance
  set ε : ℝ := Real.exp (-(c₄ * k₀ * R)) + Real.exp (-(R ^ 2 / 4)) with hεd
  set 𝒞 : Finset (Finset (TileIndex h.N₁ h.N₂)) :=
    Finset.univ.filter fun S => S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L with h𝒞
  let V : Finset (TileIndex h.N₁ h.N₂) → Finset (Site h.L) → Set h.Ω := fun S F₀ =>
    {ω | (h.rs ω).supp S = F₀}
  let Q : Finset (TileIndex h.N₁ h.N₂) → Finset (Site h.L) → Set h.Ω := fun S F₀ =>
    {ω | diag_Cand h pr.H₃ r ω S ∧ (h.rs ω).supp S = F₀}
  let B : Finset (TileIndex h.N₁ h.N₂) → Site h.L → Finset (Site h.L) → Set h.Ω := fun S x F₀ =>
    {ω | diag_Good h lo pr M i lZ R τ T HH l k₀ S x F₀ (diag_enum (insert x (diag_buf M F₀)))
      (diag_fam h.L m (diag_buf M F₀) (diag_enum (insert x (diag_buf M F₀)))) ω}
  have hVm : ∀ S F₀, MeasurableSet (V S F₀) := fun S F₀ =>
    gridPast_le _ _ (ord_supp_meas ok S F₀)
  have hsub : E ⊆ ⋃ S ∈ 𝒞, ⋃ x ∈ (Finset.univ : Finset (Site h.L)),
        ⋃ F₀ ∈ (Finset.univ : Finset (Finset (Site h.L))), Q S F₀ ∩ (B S x F₀ ∩ V S F₀) := by
    intro ω hω
    obtain ⟨S, hS, hw, x, hx⟩ := hcov ω hω
    simp only [Set.mem_iUnion]
    exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, x, Finset.mem_univ _,
      (h.rs ω).supp S, Finset.mem_univ _, ⟨hw, rfl⟩, hx, rfl⟩
  have hone : ∀ S x F₀, h.μ (Q S F₀ ∩ (B S x F₀ ∩ V S F₀)) ≤ ENNReal.ofReal ε * h.μ (V S F₀) := by
    intro S x F₀
    have hinj := diag_enum_inj (insert x (diag_buf M F₀))
    refine last_core (diag_exch_law ok hr hM0 hK hinj)
      (fun ω y y' => diag_exch_exch ok hr hM0 hK hinj ω y y')
      (diag_good_meas ok i lZ R τ T HH l k₀ _ _ _ _ _) (hVm S F₀) (fun ω y => ?_) _ fun ω hω => ?_
    · change (h.rs _).supp S = F₀ ↔ (h.rs ω).supp S = F₀
      rw [diag_exch_rs ok hr]
    · obtain ⟨hw, rfl⟩ := hω
      exact diag_section hε hsec ok hD hH hY num hr htwo hw hinj (diag_enum_image _)
        (diag_fam_card hinj)
  have hV1 : ∀ S, ∑ F₀ : Finset (Site h.L), h.μ (V S F₀) ≤ 1 := by
    intro S
    rw [← measure_biUnion_finset (fun F₀ _ F₁ _ h01 => Set.disjoint_left.2 fun ω h0 h1 =>
      h01 ((show (h.rs ω).supp S = F₀ from h0).symm.trans h1)) fun F₀ _ => hVm S F₀]
    exact prob_le_one
  have hc : ((𝒞.card : ℕ) : ℝ) ≤ Real.exp (lo.CF * pVol h.L) := by
    have hN₁ : (0 : ℝ) < h.N₁ := by exact_mod_cast NeZero.pos h.N₁
    have hN₂ : (0 : ℝ) < h.N₂ := by exact_mod_cast NeZero.pos h.N₂
    have h1 := hcount h.N₁ h.N₂ (pVol h.L) (by
      unfold pVol
      exact add_le_add_right (Real.log_le_log (by positivity) ok.count) 1)
      (by linarith [ok.range.1.2.2.2.1])
    have h2 : ((𝒞 : Finset (Finset (TileIndex h.N₁ h.N₂))) :
        Set (Finset (TileIndex h.N₁ h.N₂))) = {S | S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L} := by
      rw [h𝒞]
      simp
    rwa [← h2, Set.ncard_coe_finset] at h1
  calc h.μ E ≤ ∑ S ∈ 𝒞, ∑ x : Site h.L, ∑ F₀ : Finset (Site h.L),
          h.μ (Q S F₀ ∩ (B S x F₀ ∩ V S F₀)) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun S _ => (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun x _ => measure_biUnion_finset_le _ _)))
    _ ≤ ∑ S ∈ 𝒞, ∑ x : Site h.L, ENNReal.ofReal ε := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun x _ => ?_
        refine (Finset.sum_le_sum fun F₀ _ => hone S x F₀).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right' (hV1 S)
    _ = ENNReal.ofReal (𝒞.card * (h.L : ℝ) ^ 2 * ε) := by
        have hcard : Fintype.card (Site h.L) = h.L ^ 2 := by
          rw [Fintype.card_prod, ZMod.card, sq]
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard, smul_smul, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ ≤ h.small := ENNReal.ofReal_le_ofReal (diag_total rfl hc num.union.1 num.union.2)

end Union

/-! ### The rows in the order of the constants -/

/-- There are at least two ordinary levels, and the scalar bounds of all rounds hold, at one
choice of the constants and one size `M`. -/
def diag_Rows (lo : TrnLow) (ε₀ c₄ R₀ : ℝ) (n₀ : ℕ) (pr : CenPar) (M : ℝ) : Prop :=
  1 ≤ pr.H₃ ∧ 2 ≤ lvJ pr M ∧ ∀ K p : ℝ, TrnRange (lo.Cq + 1) M K p → ∀ s : ℕ, 1 ≤ s → s ≤ 500 →
    diag_Num lo.D₂ pr.H₃ (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀ M K p
      (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M K s) (roundRtest pr.c₃ pr.C₁ pr.Rs M s)
      (pr.c₃ * roundA M s) (roundTime pr.C₁ pr.Rs M s) (trnH M)
      (roundRtest pr.c₃ pr.C₁ pr.Rs M s / (pr.H₃ * Real.log M) / 2)
      (dPow M (16 / 1000000) * termU M) (trnK0 lo.d₁ M) (termLen M)

/-- The rows hold in the order of the constants; `H₃` is large in terms of `D₂` and `ε₀`. -/
private theorem diag_rows {lo : TrnLow} (hlo : lo.OK) {ε₀ c₄ : ℝ} (R₀ : ℝ) (n₀ : ℕ)
    (hε : 0 < ε₀) (hc₄ : 0 < c₄) : InOrder fun pr _ M => diag_Rows lo ε₀ c₄ R₀ n₀ pr M := by
  have hCq : 1 ≤ lo.Cq := hlo.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD₂ : 10 ≤ lo.D₂ := hlo.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : 0 ≤ lo.CF := hlo.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCx := (inner_exact (|lo.aH| + 2)).choose_spec.1
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => ?_
  filter_upwards [self_mem_nhdsWithin] with c₃ (hc₃ : 0 < c₃)
  filter_upwards [eventually_ge_atTop (lo.D₂ + 18), eventually_ge_atTop ((4 * lo.D₂ + 141) / ε₀)]
    with H₃ hH1 hH2 e _
  refine Eventually.of_forall fun cv => Eventually.of_forall fun AF =>
    Eventually.of_forall fun N0 => ?_
  filter_upwards [diag_num R₀ n₀ hC₁ hRs hc₃ hlo.2.2.2.1 (show 1 ≤ lo.Cq + 1 by linarith) hD₂ hCx
    hε hc₄ hCF hH1 ((div_le_iff₀' hε).1 hH2),
    path_schedule_eventually (cp := 1) (C₁ := C₁) one_pos (by linarith) hRs hc₃] with M hM hsch
  exact ⟨by change 1 ≤ H₃; linarith, hsch.1, hM⟩

/-! ### The tests of one round of one evolution -/

/-- All tests of the round `s` of one evolution pass, up to `V^{−61}`, from the rows, the witness of
a failure, the two histories and the failure section; of the ranges of the low data only those of
`c_q`, `D₂`, `d₁` and the count of the supports are used. -/
private theorem diag_host {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}
    {c₄ ε₀ R₀ : ℝ} {n₀ : ℕ} (ok : h.OK lo pr e M) (hcq : 0 < lo.cq) (hD₂ : 10 ≤ lo.D₂)
    (hd₁ : 0 < lo.d₁)
    (hcount : ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ), 1 + Real.log ((m₁ : ℝ) * m₂) ≤ p →
      0 ≤ p → (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
        Real.exp (lo.CF * p))
    (hε : 0 < ε₀) (hsec : diag_Sec c₄ ε₀ R₀ n₀) (H : diag_Rows lo ε₀ c₄ R₀ n₀ pr M)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 500)
    (hwit : ∀ ω ∈ h.Base lo pr M, h.Prev lo pr e M s ω → h.Arr lo pr e M s ω → h.Pre lo pr M s ω →
      ∀ S, h.Tst pr M ω (lvJ pr M + s) S →
      ¬ Tests h.R h.rs (lvθ pr M (lvJ pr M + s)) ω (lvJ pr M + s) S →
      ∃ (isNorm : Bool) (x : Site h.L) (χ : Site h.L → ℂ),
        JointWitness (gB (h.dR ω (lvJ pr M + s)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) (h.nb M ω S)
          (Real.exp (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s)) (pr.c₃ * roundA M s)
          (roundTime pr.C₁ pr.Rs M s) isNorm x χ ∧
        ∃ p : Fin (termLen M) → Site h.L, IsShortPath p ∧ Function.Injective p ∧
          (∀ i, p i ∈ h.nb M ω S) ∧
          ∀ i, 2 * Real.exp (-roundRtest pr.c₃ pr.C₁ pr.Rs M s) ≤
            ‖jointWitnessVec (gB (h.dR ω (lvJ pr M + s)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ
              (p i)‖)
    (htwo : ∀ i, 2 ≤ i + 1 → i + 1 ≤ lvJ pr M + 500 → diag_Two h lo pr M i (lvT pr M (i + 1))) :
    h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Pre lo pr M s ω ∧
      ¬ h.PassAt pr M (lvJ pr M + s) ω} ≤ h.small := by
  obtain ⟨hH₃, hJ, hnum⟩ := H
  have num := hnum _ _ ok.range.1 s hs1 hs2
  have hY : 0 < h.Y := hcq.trans_le ok.range.2.1
  have hM0 : 0 < M := by linarith [num.one]
  have hp1 : 1 ≤ pVol h.L := ok.range.1.2.2.2.1
  obtain ⟨i, hi⟩ : ∃ i, lvJ pr M + s = i + 1 := ⟨lvJ pr M + s - 1, by omega⟩
  have hT : lvT pr M (i + 1) = roundTime pr.C₁ pr.Rs M s := by
    unfold lvT
    rw [← hi, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hr : diag_Round h pr M i s (roundRtest pr.c₃ pr.C₁ pr.Rs M s)
      (roundTime pr.C₁ pr.Rs M s) :=
    ⟨hs1, hs2, hi, rfl, (ok.nodes.1 _ (by omega) (by omega)).trans hT⟩
  have htwo' := htwo i (by omega) (by omega)
  rw [hT] at htwo'
  refine diag_union (lo := lo) hε hsec ok hD₂ hH₃ hY num hr htwo' hcount fun ω hω => ?_
  obtain ⟨hbase, hprev, harr, hpre, hfail⟩ := hω
  unfold TrnHost.PassAt at hfail
  push Not at hfail
  obtain ⟨S, hS, hT'⟩ := hfail
  have hc : h.TrnCand pr M ω s S := hbase.2.2.2.2 s (Finset.mem_Icc.2 ⟨hs1, hs2⟩)
    (fun s' g1 g2 => (hprev s' g1 g2).2.2) S hS
  have hcand : diag_Cand h pr.H₃ (dPow M (16 / 1000000) * termU M) ω S := by
    refine ⟨hbase.1, hc.2.2.2.1, hc.2.2.2.2.1.trans ?_, hc.2.2.2.2.2.2.1⟩
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) ?_) (by linarith)
    rw [diag_dPow hM0.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos num.one (by norm_num)
  obtain ⟨isNorm, x, χ, hW, p, p1, -, p3, p4⟩ := hwit ω hbase hprev harr hpre S hS hT'
  obtain ⟨hext, -, hfl⟩ := hpre.2 S hS
  have hi0 : lvJ pr M + s - 1 = i := by omega
  have hcap := hpre.1.1 _ le_rfl
  rw [hi0] at hcap
  obtain ⟨hreach, -, hcmp⟩ := harr
  have hS1 := hS.1
  unfold TrnHost.ExtS at hext
  unfold TrnHost.FloorS at hfl
  rw [hi] at hW p4 hext hfl hreach hcmp hS1
  have hkm : (trnK0 lo.d₁ M : ℝ) ≤ 3 / 4 * lo.d₁ * termLen M := by
    have h1 : 0 ≤ lo.d₁ * termLen M := mul_nonneg hd₁.le (Nat.cast_nonneg _)
    refine (Nat.floor_le (by positivity)).trans ?_
    linarith
  exact ⟨S, ⟨hc.1, hc.2.2.1⟩, hcand, diag_cover ok hD₂ hH₃ num hkm rfl hcand hbase.2.1.1 hreach
    hS1 (diag_im_pos ok hcmp) hcap hext hfl ⟨isNorm, x, χ, hW, p, p1, p3, p4⟩⟩

/-- (34.15) [trn:section]. All tests of the round pass on the pre-test event, by the measure of a
failure section with `k = k₀`, `R = R_s`, `ℋ = M²D^{−.3}` and the family of paths, and the union
over candidates, sites and types. -/
theorem trn_tests' (lo : TrnLow) (hlo : lo.OK)
    (hS : FailureSectionStmt) : ForTrn' lo fun lo pr e M h => ∀ s, 1 ≤ s → s ≤ 500 →
    h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Pre lo pr M s ω ∧
      ¬ h.PassAt pr M (lvJ pr M + s) ω} ≤ h.small := by
  have hcq : 0 < lo.cq := hlo.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD₂ : 10 ≤ lo.D₂ := hlo.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcount := hlo.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨c₄, ε₀, R₀, n₀, hc₄, hε, hsec⟩ := hS
  have hok : ForTrn' lo fun lo pr e M h => h.OK lo pr e M :=
    run_of_out hlo ((InLow.of_order (trn_order lo hlo)).mono fun _ _ _ _ _ _ _ _ _ ok => ok)
  exact (InLow.and (InLow.and (InLow.and hok (trn_witness' lo hlo)) (trn_twoHist' lo hlo))
    (InLow.of_order (diag_rows hlo R₀ n₀ hε hc₄))).mono
    fun kt sl c cx pr e M H h ok s hs1 hs2 => diag_host (lo := lo.out kt sl c cx pr.H₂)
      (H.1.1.1 h ok) hcq hD₂ hlo.2.2.2.1 hcount hε hsec H.2 hs1 hs2 (H.1.1.2 h ok s hs1 hs2)
      (fun i h1 h2 => H.1.2 h ok (i + 1) h1 h2)

end Anderson2D.Trans

end

end
