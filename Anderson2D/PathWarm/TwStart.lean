module

public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.TsClean

/-!
# The probability of the transition start event

The start event `twStart'` of Proposition 16 [tw:warm] has probability at least `1 − 𝔪^{−D_*}`, from
Proposition 15 [ts:clean] on the grid truncated at the first join.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The clean observables along the continuation step (§19.3) -/

/-- A clean observable along the continuation step is a Borel function of the state and the
previous root. -/
private theorem twStart_fn_meas (E γ Y ρ : ℝ) (jmax : ℕ) :
    ∀ X ∈ tsCleanObs (l := l) jmax, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ X q.2 q.1 := by
  intro X hX
  obtain ⟨hG, hβ, hν, -⟩ := tsEvent_clData_measurable (l := l) E γ Y
  have hd : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => X (clData E γ Y q.1 q.2) := by
    have hGe : ∀ a b, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (clData E γ Y q.1 q.2).G a b := fun a b => hG.eval_matrix
    simp only [tsCleanObs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hX
    rcases hX with (rfl | rfl) | ⟨i, -, rfl⟩
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [analyticQ, of_apply]
      exact (Complex.measurable_ofReal.comp hβ).mul ((hGe a b).pow_const 2)
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [pNat, of_apply]
      exact Complex.measurable_ofReal.comp (hβ.mul ((hGe a b).norm.pow_const 2))
    · have hy : ∀ a, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
          (clData E γ Y q.1 q.2).y a := fun a => by
        simp only [RespData.y]
        exact Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
      have hQd : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
          (clData E γ Y q.1 q.2).Qd := by
        refine Measurable.of_eval_matrix _ fun a b => ?_
        simp only [RespData.Qd, of_apply]
        exact ((Complex.measurable_ofReal.comp hβ).mul ((hGe a b).pow_const 2)).mul
          (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
      have hc : Continuous fun M : Matrix (Site l) (Site l) ℂ =>
          diagonal (M ^ (i + 1) *ᵥ fun _ => (1 : ℂ)) :=
        ((continuous_pow (i + 1)).matrix_mulVec continuous_const).matrix_diagonal
      exact hc.measurable.comp hQd
  exact hd.comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2)

/-- The determinant of a matrix family with `C³` entries is `C³`. -/
private theorem twStart_det_contDiff {U : Set ((Site l → ℝ) × ℝ)}
    {M : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    (hM : ∀ a b, ContDiffOn ℝ 3 (fun q => M q a b) U) :
    ContDiffOn ℝ 3 (fun q => (M q).det) U := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

/-- Where the continuation step succeeds on a set on which the entries of the tracked quantities
of §13 are `C³`, the clean observables `Q`, `𝒫^♮` and `diag(𝒬^j1)` are `C³` as well. -/
private theorem twStart_obs_contDiff {E γ Y ρ : ℝ} (hY : 0 < Y) {ν₀ : Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hsome : ∀ q ∈ U, (contStep E γ ρ q ν₀).isSome)
    (hcd : ∀ X ∈ comparisonNode_obs (l := l), ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ X ν₀ q a b) U) (jmax : ℕ) :
    ∀ X ∈ tsCleanObs (l := l) jmax, ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ X ν₀ q a b) U := by
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hνdef
  have hroot : ∀ q ∈ U, IsPositiveRoot (respHam q.1) E (remVar γ q.2) (ν q) := by
    intro q hq
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome q hq)
    have e : ν q = w := by simp only [hνdef, hw, Option.getD_some]
    rw [e]
    exact (contStep_spec hw).1
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hν : ∀ x, ContDiffOn ℝ 3 (fun q => ν q x) U := fun x => by
    have h := hcd (fun d => diagonal d.ν) (by simp [comparisonNode_obs]) x x
    refine (h.mul (contDiffOn_const (c := (Y : ℂ)))).congr fun q _ => ?_
    simp only [comparisonNode_fn, clData, diagonal_apply_eq, hνdef]
    rw [div_mul_cancel₀ _ hY']
  have hrem : ContDiffOn ℝ 3 (fun q : (Site l → ℝ) × ℝ => ((remVar γ q.2 : ℝ) : ℂ)) U := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    exact (by fun_prop : ContDiff ℝ 3 fun q : (Site l → ℝ) × ℝ => γ * Real.exp (-q.2)).contDiffOn
  have hpencil : ∀ a b, ContDiffOn ℝ 3
      (fun q => fieldPencil (respHam q.1) E (remVar γ q.2) (ν q) a b) U := fun a b => by
    have hZ : ContDiffOn ℝ 3 (fun q : (Site l → ℝ) × ℝ => respHam q.1 a b) U := by
      simp only [respHam, Matrix.add_apply]
      refine contDiffOn_const.add ?_
      by_cases h : a = b
      · subst h
        simp only [diagonal_apply_eq]
        refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
        exact (by fun_prop : ContDiff ℝ 3 fun q : (Site l → ℝ) × ℝ => q.1 a).contDiffOn
      · simp only [diagonal_apply_ne _ h]
        exact contDiffOn_const
    have hD : ContDiffOn ℝ 3 (fun q => diagonal (ν q) a b) U := by
      by_cases h : a = b
      · subst h
        simp only [diagonal_apply_eq]
        exact hν a
      · simp only [diagonal_apply_ne _ h]
        exact contDiffOn_const
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hZ.sub contDiffOn_const).sub (hrem.mul hD)
  have hG : ∀ a b, ContDiffOn ℝ 3 (fun q => (clData E γ Y q (ν q)).G a b) U := fun a b => by
    have hdet := twStart_det_contDiff (U := U) hpencil
    have hadj : ContDiffOn ℝ 3
        (fun q => (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)).adjugate a b) U := by
      simp_rw [Matrix.adjugate_apply]
      refine twStart_det_contDiff fun i j => ?_
      simp only [Matrix.updateRow_apply]
      by_cases h : i = b
      · simp only [h, ite_true]
        exact contDiffOn_const
      · simp only [h, ite_false]
        exact hpencil i j
    have hinv := (hdet.inv fun q hq => (hroot q hq).1.ne_zero).mul hadj
    refine (contDiffOn_const (c := ((Y⁻¹ : ℝ) : ℂ)) |>.mul hinv).congr fun q _ => ?_
    simp only [clData, Matrix.smul_apply, smul_eq_mul, Matrix.inv_def, Ring.inverse_eq_inv',
      Pi.inv_apply]
  have hβr : ContDiffOn ℝ 3 (fun q => (clData E γ Y q (ν q)).β) U := by
    simp only [clData, remVar]
    exact (by fun_prop : ContDiff ℝ 3
      fun q : (Site l → ℝ) × ℝ => Y ^ 2 * (γ * Real.exp (-q.2))).contDiffOn
  have hβ : ContDiffOn ℝ 3 (fun q => ((clData E γ Y q (ν q)).β : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hβr
  have hy : ∀ a, ContDiffOn ℝ 3 (fun q => (clData E γ Y q (ν q)).y a) U := fun a => by
    refine Complex.imCLM.contDiff.comp_contDiffOn
      (f := fun q => (clData E γ Y q (ν q)).ν a) ?_
    simp only [clData, div_eq_mul_inv]
    exact (hν a).mul contDiffOn_const
  have hy0 : ∀ a, ∀ q ∈ U, (clData E γ Y q (ν q)).y a ≠ 0 := fun a q hq => by
    simp only [RespData.y, clData, Complex.div_ofReal_im]
    exact (div_pos ((hroot q hq).2.2 a) hY).ne'
  intro X hX a b
  simp only [tsCleanObs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hX
  rcases hX with (rfl | rfl) | ⟨i, -, rfl⟩
  · exact hcd _ (by simp [comparisonNode_obs]) a b
  · have h : ContDiffOn ℝ 3
        (fun q => (clData E γ Y q (ν q)).β * ‖(clData E γ Y q (ν q)).G a b‖ ^ 2) U :=
      hβr.mul ((hG a b).norm_sq ℝ)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn h
  · have hQd : ∀ a b, ContDiffOn ℝ 3 (fun q => (clData E γ Y q (ν q)).Qd a b) U := fun a b => by
      simp only [RespData.Qd, of_apply]
      have h : ContDiffOn ℝ 3
          (fun q => (clData E γ Y q (ν q)).y b / (clData E γ Y q (ν q)).y a) U :=
        (hy b).div (hy a) (hy0 a)
      exact (hβ.mul ((hG a b).pow 2)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h)
    have hpow : ∀ j : ℕ, ∀ a b,
        ContDiffOn ℝ 3 (fun q => ((clData E γ Y q (ν q)).Qd ^ j) a b) U := by
      intro j
      induction j with
      | zero =>
        intro a b
        simp only [pow_zero]
        exact contDiffOn_const
      | succ j ih =>
        intro a b
        simp only [pow_succ, Matrix.mul_apply]
        exact ContDiffOn.sum fun c _ => (ih a c).mul (hQd c b)
    change ContDiffOn ℝ 3 (fun q => diagonal
      ((clData E γ Y q (ν q)).Qd ^ (i + 1) *ᵥ fun _ => (1 : ℂ)) a b) U
    by_cases h : a = b
    · subst h
      simp only [diagonal_apply_eq, Matrix.mulVec, dotProduct, mul_one]
      exact ContDiffOn.sum fun c _ => hpow (i + 1) a c
    · simp only [diagonal_apply_ne _ h]
      exact contDiffOn_const

/-- The clean tests of §19.3 are measurable for the past at the last node of a grid ending at
`s₀ = d log 𝔟`, on the window (19.1) [ts:range] with the free estimates. -/
private theorem twStart_clean_meas (κ c C CL Ab aρ : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c)
    (hC : 0 < C) (hCL : 7 ≤ CL) (haρ : 19 ≤ aρ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → ∀ jmax : ℕ,
    MeasurableSet[gridPast n] (tsCleanTests (l := L) (Ωs := Ωs) E 𝔪 𝔟 c
      (((L : ℝ) ^ 2) ^ (-aρ)) jmax m g) := by
  obtain ⟨C₁, A₁, 𝔪c, hC₁, -, hcaps⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪s, hmeas⟩ := tsStep_measurable c C CL aρ hc hC hCL haρ
  refine ⟨max (max 𝔪c 𝔪s) 2, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 _ L _ hev hl hlC E hwin m hFR hFree n Ωs _ g hT jmax
  classical
  have h𝔪c : 𝔪c ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪s : 𝔪s ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪2 : 2 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hE : |E| ≤ 4 := hwin.2.trans (by linarith [hκ.1])
  have hY : 0 < m.im := by
    have h := hFR.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
      zero_mul] at h
    have h' : 0 < (1 / 𝔪) * m.im := by simpa using h
    exact (mul_pos_iff_of_pos_left (one_div_pos.mpr h𝔪0)).mp h'
  -- the time cap `s_n = d log 𝔟 ≤ log 𝔪`
  have hlog : g.time (Fin.last n) ≤ Real.log 𝔪 := by
    rw [hT]
    have hl2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪2
    have hl𝔟 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
      rw [← Real.log_mul (by norm_num) h𝔪0.ne']
      exact Real.log_le_log h𝔟 h𝔟2
    have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
    have hd : dExp = 1e-10 := rfl
    rw [hd]
    nlinarith
  have hcube : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := TwUnitFrame_cube_root_le (by linarith)
  obtain ⟨hR, hA, -⟩ := hFree.2 𝔪 hcube le_rfl m hFR
  have hframe : TsNodeFrame L 𝔪 𝔪 E m c C := ⟨hcube, le_rfl, hE, hFR, hR, hA⟩
  set ρ : ℝ := ((L : ℝ) ^ 2) ^ (-aρ) with hρ
  have hr0 : 0 < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    have : (0 : ℝ) < (L : ℝ) ^ 2 := lt_of_lt_of_le one_pos tsEvent_V1
    positivity
  have hproc : ∀ X ∈ tsCleanObs (l := L) jmax, ∀ a b : Site L, ∀ j : ℕ,
      Measurable[gridPast j] (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 c ρ m g X j a b) := by
    intro X hX a b j
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site L) n Ωs => gridX g (1 / 𝔪) j ω) :=
      tsEvent_gridX_measurable g _ le_rfl
    obtain ⟨-, hν⟩ := rootPath_measurable (l := L) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
    set S := {ω : GridSpace (Site L) n Ωs | comparisonStep_good E 𝔪 c ρ m g ω j} with hSdef
    have hS : MeasurableSet[gridPast j] S :=
      ((hmeas 𝔪 h𝔪s 𝔪 L hev hl hlC E m hframe n Ωs g hlog j).2.2 hFree.1).1
    have hsmooth : ∀ ω ∈ S, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ X
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
          |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁)} := by
      intro ω hω
      obtain ⟨hsome, hcd⟩ := hcaps 𝔪 h𝔪c 𝔪 L hev hl hlC E m hframe
        (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
        (tsEvent_time_nonneg g j) ((tsEvent_time_le g j).trans hlog) (tsEvent_margin_ts hω.2)
      exact twStart_obs_contDiff hY hsome
        (fun X' hX' a' b' => (hcd X' hX' (Or.inr ⟨hFree.1, hω.2⟩) a' b').1) jmax X hX a b
    have hfm : ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable[gridPast j] z →
        Measurable[gridPast j] (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
      fun z hz => ((twStart_fn_meas E (1 / 𝔪) m.im ρ jmax X hX).comp
        ((hz.prodMk measurable_const).prodMk hν)).eval_matrix
    refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => comparisonStep_quadProc E 𝔪 c ρ m g X j a b ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 c ρ m g ω j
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
  -- the draw bounds and the chaos sums
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast n
  have h1 : MeasurableSet {ω : GridSpace (Site L) n Ωs | ∀ i, i < n → ∀ y,
      |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      MeasurableSet.iInter fun y => ?_
    have hw := tsEventMeas_draw (Ωs := Ωs) hi y
    exact measurableSet_le (continuous_abs.measurable.comp hw) measurable_const
  have h2 : MeasurableSet {ω : GridSpace (Site L) n Ωs |
      ∀ X ∈ tsCleanObs (l := L) jmax, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n →
      dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ → ∀ a a' : Site L,
      ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quadProc E 𝔪 c ρ m g X i a a' ω *ᵥ
            fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (comparisonStep_quadProc E 𝔪 c ρ m g X i a a' ω).trace)‖ ≤
        ((L : ℝ) ^ 2) ^ (-(4 : ℝ))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.biInter (List.finite_toSet (tsCleanObs (l := L) jmax)).countable
      fun X hX => ?_
    refine MeasurableSet.iInter fun k₁ => MeasurableSet.iInter fun k₂ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hk₂ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun a =>
      MeasurableSet.iInter fun a' => ?_
    refine measurableSet_le (Measurable.norm (Finset.measurable_sum _ fun i hi => ?_))
      measurable_const
    have hin : i < n := lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hk₂
    have hw : Measurable fun ω : GridSpace (Site L) n Ωs =>
        fun y => ((drawAt ω i y : ℝ) : ℂ) :=
      measurable_pi_iff.2 fun y =>
        Complex.measurable_ofReal.comp (tsEventMeas_draw (Ωs := Ωs) hin y)
    have hK : Measurable fun ω : GridSpace (Site L) n Ωs =>
        comparisonStep_quadProc E 𝔪 c ρ m g X i a a' ω :=
      (hproc X hX a a' i).mono (gridPast_mono hin.le) le_rfl
    have hform : Measurable fun ω : GridSpace (Site L) n Ωs =>
        (fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quadProc E 𝔪 c ρ m g X i a a' ω *ᵥ
            fun y => ((drawAt ω i y : ℝ) : ℂ)) := by
      have hv := tsEvent_mulVec_meas hK hw
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp hw).mul ((measurable_pi_apply y).comp hv)
    have htr : Measurable fun ω : GridSpace (Site L) n Ωs =>
        (comparisonStep_quadProc E 𝔪 c ρ m g X i a a' ω).trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_sum _ fun y _ => hK.eval_matrix
    exact measurable_const.mul (hform.sub htr)
  exact h1.inter h2

/-! ### The projection onto the grid truncated at the first join -/

omit [NeZero l] in
/-- The projection `π_{k₀}` is measurable. -/
private theorem twStart_trunc_measurable {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (k₀ : ℕ) :
    Measurable (truncSpace (l := l) (Ωs := Ωs) k₀) := by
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
/-- `π_{k₀}` is measurable from the past at `k₀` to the past at the last node of the truncated
grid. -/
private theorem twStart_trunc_past {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (k₀ : ℕ)
    {S : Set (GridSpace (Site l) (min k₀ n) (truncΩ Ωs k₀))}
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

/-! ### The probability of the start event -/

/-- The start event of Proposition 16 with the clean tests has probability at least
`1 − 𝔪^{−D_*}` and is measurable at the first join, on the window (19.1) [ts:range], for a long
grid whose node `k₀` is at `s₀ = d log 𝔟`. In particular it is nonempty for large `𝔪`. -/
theorem twStart'_prob (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) :
    ∃ c C Ca ϑ : ℝ, 0 < c ∧ 0 < C ∧ 0 < Ca ∧ 0 < ϑ ∧
    ∀ CL DS Ab aρ aS bS CF : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ → 0 < aS → 0 < bS →
    bS ≤ 1 → 0 < CF → ∀ jmax : ℕ,
    ∃ Csp Ag 𝔪₀ : ℝ, 0 < Csp ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    TsFree l 𝔪 𝔟 E m c C ∧
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ),
    k₀ ≤ n → gridTime g k₀ = dExp * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
    1 - 𝔪 ^ (-DS) ≤ (gridMeasure P).real (twStart' (l := l) (Ωs := Ωs) E 𝔪 𝔟 c
        (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ aS bS Csp jmax m g (Fam : Set (Site l → ℝ)) k₀) ∧
      MeasurableSet[gridPast k₀] (twStart' (l := l) (Ωs := Ωs) E 𝔪 𝔟 c
        (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ aS bS Csp jmax m g (Fam : Set (Site l → ℝ)) k₀) := by
  obtain ⟨c, C, Ca, ϑ, hc, hC, hCa, hϑ, h⟩ := ts_clean κ hκ
  refine ⟨c, C, Ca, ϑ, hc, hC, hCa, hϑ, ?_⟩
  intro CL DS Ab aρ aS bS CF hCL hDS hAb haρ haS hbS hbS1 hCF jmax
  have hDS1 : 0 < DS + 1 := by linarith
  obtain ⟨Csp, Ag₁, 𝔪₁, hCsp, h1⟩ :=
    h CL (DS + 1) Ab aρ aS bS CF hCL hDS1 hAb haρ haS hbS hbS1 hCF jmax
  obtain ⟨Ag₂, 𝔪₂, h2⟩ := tsClean_prob κ c C hκ hc hC CL (DS + 1) Ab aρ hCL hDS1 hAb haρ jmax
  obtain ⟨𝔪₃, h3⟩ := tsGood_measurable κ c C CL Ab aρ hκ hc hC hCL hAb haρ
  obtain ⟨𝔪₄, h4⟩ := twStart_clean_meas κ c C CL Ab aρ hκ hc hC hCL haρ
  obtain ⟨_, _, 𝔪₅, -, -, h𝔪₅, hnode⟩ := tsEvent_node_caps c C CL aρ hc hC hCL haρ
  refine ⟨Csp, max Ag₁ Ag₂, max (max 𝔪₁ 𝔪₂) (max (max 𝔪₃ 𝔪₄) 𝔪₅), hCsp, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L _ hev hL7 hLC E hE m hm
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h1𝔪, h2𝔪⟩, ⟨h3𝔪, h4𝔪⟩, h5𝔪⟩ := h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := h𝔪₅.trans h5𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hTF, hgood⟩ := h1 𝔪 𝔟 h1𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hev hL7 hLC E hE m hm
  refine ⟨hTF, ?_⟩
  intro n Ωs _ P _ g k₀ _ hk₀ hmesh Fam hFam
  -- the grid `g|k₀` ends at `s₀` and keeps the mesh condition
  have hlast : (truncNodes g k₀).time (Fin.last (min k₀ n)) = dExp * Real.log 𝔟 := by
    rw [← hk₀]
    rfl
  have hV : (1 : ℝ) ≤ (L : ℝ) ^ 2 := tsEvent_V1
  have hmo : ∀ A : ℝ, A ≤ max Ag₁ Ag₂ → (truncNodes g k₀).MeshCond ((L : ℝ) ^ 2) A := by
    intro A hA
    have hne : ∀ k, Nonempty (Ωs k) := fun k => nonempty_of_isProbabilityMeasure (P k)
    have ht := (((truncSpace_law (l := L) P k₀).2 E (1 / 𝔪) 0 m g
      (fun k => (hne k).some, 0, 0) 0 (Nat.zero_le _)).2.2.2) g ((L : ℝ) ^ 2) (max Ag₁ Ag₂) hmesh
    exact le_trans ht (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg hA))
  -- the two events on `g|k₀`
  have e1 := hgood (min k₀ n) (truncΩ Ωs k₀) (fun i => P (Fin.castLE (truncLe k₀ n) i))
    (truncNodes g k₀) hlast (hmo _ (le_max_left _ _)) Fam hFam.1 hFam.2.1 hFam.2.2
  have e2 := h2 𝔪 𝔟 h2𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hev hL7 hLC E hE m hm hTF (min k₀ n) (truncΩ Ωs k₀)
    (fun i => P (Fin.castLE (truncLe k₀ n) i)) (truncNodes g k₀) hlast (hmo _ (le_max_right _ _))
  have hmG := h3 𝔪 𝔟 h3𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hev hL7 hLC E hE m hm hTF (min k₀ n) (truncΩ Ωs k₀)
    (truncNodes g k₀) hlast Ca ϑ aS bS Csp jmax (Fam : Set (Site L → ℝ)) Fam.finite_toSet
  have hmC := h4 𝔪 𝔟 h4𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hev hL7 hLC E hE m hm hTF (min k₀ n) (truncΩ Ωs k₀)
    (truncNodes g k₀) hlast jmax
  set ρ : ℝ := ((L : ℝ) ^ 2) ^ (-aρ) with hρ
  set G := TsGood (l := L) (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 ρ Ca ϑ aS bS Csp jmax m
    (truncNodes g k₀) (Fam : Set (Site L → ℝ)) with hGdef
  set Cl := tsCleanTests (l := L) (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 c ρ jmax m (truncNodes g k₀)
    with hCldef
  have hGCl : MeasurableSet[gridPast (min k₀ n)] (G ∩ Cl) := hmG.inter hmC
  refine ⟨?_, twStart_trunc_past k₀ hGCl⟩
  -- the success event lies before the stop of §19.2
  have hstop : ∀ ω ∈ G,
      min k₀ n < tsNodeStop true E 𝔪 𝔟 c ρ m (truncNodes g k₀) ω := by
    intro ω hω
    have hE4 : |E| ≤ 4 := hE.2.trans (by linarith [hκ.1])
    have hY : 0 < m.im := by
      have h := hm.1
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
        zero_mul] at h
      have h' : 0 < (1 / 𝔪) * m.im := by simpa using h
      exact (mul_pos_iff_of_pos_left (one_div_pos.mpr h𝔪0)).mp h'
    have hlog : (truncNodes g k₀).time (Fin.last (min k₀ n)) ≤ Real.log 𝔪 := by
      rw [hlast]
      have hl2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪2
      have hl𝔟 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
        rw [← Real.log_mul (by norm_num) h𝔪0.ne']
        exact Real.log_le_log h𝔟 h𝔟𝔪
      have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
      have hd : dExp = 1e-10 := rfl
      rw [hd]
      nlinarith
    have hall : ∀ k : ℕ, k ≤ min k₀ n →
        TsNode true E 𝔪 𝔟 c ρ m (truncNodes g k₀) ω k := by
      intro k hk
      obtain ⟨hsome, hflow⟩ := hω.2.1 k hk
      have hroot := tsEventMeas_root E (1 / 𝔪) ρ m (truncNodes g k₀) ω k hsome
      have hmarg := (hnode 𝔪 h5𝔪 𝔟 L hev hL7 hLC E m hE4 hm hTF
        (gridX (truncNodes g k₀) (1 / 𝔪) k ω, gridTime (truncNodes g k₀) k)
        ((rootPath E (1 / 𝔪) ρ m (truncNodes g k₀) ω k).getD 0) Ca _
        (tsEvent_time_nonneg (truncNodes g k₀) k) ((tsEvent_time_le (truncNodes g k₀) k).trans hlog)
        (tsEvent_bSum_nonneg (truncNodes g k₀) _ k) hroot hflow).1
      exact ⟨hsome, tsEvent_margin_ts hmarg, hflow.1, fun _ => hmarg⟩
    have h := ((tsNodeStop_isStopIdx true E 𝔪 𝔟 c ρ m (truncNodes g k₀)).2 ω).2 hall
    omega
  -- the union bound on `g|k₀` and the law of `π_{k₀}`
  have hG : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site L)
      (fun i => P (Fin.castLE (truncLe k₀ n) i))) := by
    unfold gridMeasure; infer_instance
  have hsub : G ⊆ (G ∩ Cl) ∪ {ω | min k₀ n < tsNodeStop true E 𝔪 𝔟 c ρ m (truncNodes g k₀) ω ∧
      ω ∉ Cl} := by
    intro ω hω
    by_cases hcl : ω ∈ Cl
    · exact Or.inl ⟨hω, hcl⟩
    · exact Or.inr ⟨hstop ω hω, hcl⟩
  have hunion := (measureReal_mono (μ := gridMeasure (ι := Site L)
    (fun i => P (Fin.castLE (truncLe k₀ n) i))) hsub).trans (measureReal_union_le _ _)
  have hpow : 2 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
    have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    have hinv : 2 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h𝔪0]
      exact h𝔪2
    rw [e]
    nlinarith [Real.rpow_nonneg h𝔪0.le (-DS)]
  have htr : (gridMeasure P).real (truncSpace (l := L) (Ωs := Ωs) k₀ ⁻¹' (G ∩ Cl)) =
      (gridMeasure (ι := Site L) (fun i => P (Fin.castLE (truncLe k₀ n) i))).real (G ∩ Cl) := by
    rw [← (truncSpace_law (l := L) P k₀).1,
      map_measureReal_apply (twStart_trunc_measurable k₀) (gridPast_le _ _ hGCl)]
  change 1 - 𝔪 ^ (-DS) ≤ (gridMeasure P).real (truncSpace (l := L) (Ωs := Ωs) k₀ ⁻¹' (G ∩ Cl))
  rw [htr]
  linarith

end Anderson2D.PathWarm
