module

public import AndersonEdge.Common.ForestRun
public import Anderson2D.Inner.Forest

/-!
# All corrections are removed at the last return

§25.7 [sub:common-path-7]: the conditional exponents of the returns, the moment of the charges and
the tree costs exclude a component of charge above `KT`, `K = 130000`, and at the last return no
tile is left.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Inner
open Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- The premises of §25.7 [sub:common-path-7]: the histories `ℱ m` at the starts of the intervals,
the guards `Good m` up to the start of the interval `m`, the tests `ok m`, and the bound of
(25.5) [eq:G99] on each interval for every set `Q` of prescribed components. -/
structure ForestHyp {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {l k : ℕ} [NeZero l]
    [NeZero k] (ℱ : Filtration ℕ mΩ) (κ Ca c u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ) (A : Set Ω)
    (Fa : TileIndex k k → Finset (Site l)) (R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ)
    (BA : Ω → TileIndex k k → ℝ) (Good : ℕ → Set Ω)
    (ok : Ω → ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop) : Prop where
  /-- The tiles. -/
  tiles : TileSum (ℱ 0) μ κ Ca u h (upT u) A Fa R BA
  /-- The schedule. -/
  sched : IsSched u Nr t
  /-- The guards decrease and are known at the starts. -/
  guards : Good 0 ⊆ A ∧ Antitone Good ∧ ∀ m, MeasurableSet[ℱ m] (Good m)
  /-- The tests are known at the end of the interval, on the guards. -/
  tests : ∀ m X S, MeasurableSet[ℱ (m + 1)] (Good (m + 1) ∩ {ω | ok ω m X S})
  /-- (25.5) [eq:G99]. -/
  joint : ∀ m ≤ Nr, ∀ Q : Finset (Finset (TileIndex k k)), JointFailureBound μ (ℱ m)
    {ω | ω ∈ Good (m + 1) ∧ ∀ S ∈ Q,
      let X := surv u h t Fa (actCh A R BA ω) (ok ω) m
      EligComp u h (t m) Fa (actCh A R BA ω) X S ∧ ¬ ok ω m X S}
    (Real.exp (-(c * Q.card * (t m ^ 2 / Real.log (2 + t m)))))

/-- The key of the tree sum in §25.7 [sub:common-path-7]: the moment (25.2) [eq:G96] with the half
rate and the size `λ = u^{.00018}/32` satisfies the numerical premises of the forest iteration. -/
theorem forest_rate : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    24 * Real.log 6 ≤ u ^ (0.00018 : ℝ) / 32 ∧
      2 * walkConst ^ 2 * Real.exp (-(u ^ (0.00018 : ℝ) / 32 / 4)) ≤ 1 := by
  have h1 : ∀ᶠ u : ℝ in Filter.atTop,
      max (768 * Real.log 6) (128 * Real.log (2 * walkConst ^ 2 + 2)) ≤ u ^ (0.00018 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨u₀, h2⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max u₀ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun u hu => ?_⟩
  have h3 := h2 u ((le_max_left _ _).trans hu)
  have h4 := (le_max_left _ _).trans h3
  have h5 := (le_max_right _ _).trans h3
  refine ⟨by linarith, ?_⟩
  have hpos : 0 < 2 * walkConst ^ 2 + 2 := by positivity
  have h6 : Real.exp (-(u ^ (0.00018 : ℝ) / 32 / 4)) ≤ (2 * walkConst ^ 2 + 2)⁻¹ := by
    rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  calc 2 * walkConst ^ 2 * Real.exp (-(u ^ (0.00018 : ℝ) / 32 / 4))
      ≤ (2 * walkConst ^ 2 + 2) * (2 * walkConst ^ 2 + 2)⁻¹ :=
        mul_le_mul (by linarith) h6 (Real.exp_pos _).le hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- The charge of a tile is a function of the past of `s_w`, §25.7 [sub:common-path-7]. -/
private lemma forestTail_charge_meas {Ω : Type*} {mp : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} {l k : ℕ} [NeZero l] [NeZero k] {κ Ca u h T : ℝ} {A : Set Ω}
    {Fa : TileIndex k k → Finset (Site l)} {R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ}
    {BA : Ω → TileIndex k k → ℝ} (hR : TileSum mp μ κ Ca u h T A Fa R BA) (a : TileIndex k k) :
    Measurable[mp] fun ω => actCh A R BA ω a := by
  classical
  unfold actCh
  have h1 : MeasurableSet[mp] {ω | ω ∈ A ∧ R ω a ≠ 0} :=
    hR.meas.1.inter ((hR.meas.2 a).1 (measurableSet_singleton 0).compl)
  exact Measurable.ite h1 (hR.meas.2 a).2 measurable_const

/-- The surviving tiles before the return at `t m` are known at its start on the guards,
§25.7 [sub:common-path-7]. -/
private lemma forestTail_surv_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} {l k : ℕ} [NeZero l]
    [NeZero k] (ℱ : Filtration ℕ mΩ) (u h : ℝ) (t : ℕ → ℝ) (Fa : TileIndex k k → Finset (Site l))
    (B : Ω → TileIndex k k → ℝ) (Good : ℕ → Set Ω)
    (ok : Ω → ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop)
    (hB : ∀ a, Measurable[ℱ 0] fun ω => B ω a) (hG : Antitone Good)
    (hGm : ∀ m, MeasurableSet[ℱ m] (Good m))
    (hok : ∀ m X S, MeasurableSet[ℱ (m + 1)] (Good (m + 1) ∩ {ω | ok ω m X S}))
    (m : ℕ) (X : Finset (TileIndex k k)) :
    MeasurableSet[ℱ m] (Good m ∩ {ω | surv u h t Fa (B ω) (ok ω) m = X}) := by
  classical
  induction m generalizing X with
  | zero =>
    have e : {ω | surv u h t Fa (B ω) (ok ω) 0 = X} = ⋂ a, {ω | 0 < B ω a ↔ a ∈ X} := by
      ext ω
      simp only [surv, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine (hGm 0).inter (MeasurableSet.iInter fun a => ?_)
    have hm : MeasurableSet[ℱ 0] {ω | 0 < B ω a} := hB a measurableSet_Ioi
    by_cases ha : a ∈ X
    · simpa only [ha, iff_true] using hm
    · simp only [ha, iff_false]
      exact hm.compl
  | succ m ih =>
    have hB' : ∀ a, Measurable[ℱ (m + 1)] fun ω => B ω a :=
      fun a => (hB a).mono (ℱ.mono (Nat.zero_le _)) le_rfl
    have key : ∀ (Y : Finset (TileIndex k k)) (a : TileIndex k k),
        MeasurableSet[ℱ (m + 1)]
          (Good (m + 1) ∩ {ω | a ∈ afterRet u h (t m) Fa (B ω) (ok ω m Y) Y}) := by
      intro Y a
      by_cases ha : a ∈ Y
      · obtain ⟨S, hS⟩ : ∃ S, compOf (joinG h Fa (t m)) Y a = S := ⟨_, rfl⟩
        have hE : MeasurableSet[ℱ (m + 1)] {ω | EligComp u h (t m) Fa (B ω) Y S} := by
          by_cases hc : S ∈ comps (joinG h Fa (t m)) Y
          · have e : {ω | EligComp u h (t m) Fa (B ω) Y S} =
                (fun ω => ∑ b ∈ S, B ω b) ⁻¹' Set.Iic (t m * u ^ (0.00008 : ℝ)) := by
              ext ω
              simp only [EligComp, hc, true_and, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
            rw [e]
            exact (Finset.measurable_sum S fun b _ => hB' b) measurableSet_Iic
          · have e : {ω | EligComp u h (t m) Fa (B ω) Y S} = ∅ :=
              Set.eq_empty_of_forall_notMem fun ω hω => hc hω.1
            rw [e]
            exact @MeasurableSet.empty Ω (ℱ (m + 1))
        have e : Good (m + 1) ∩ {ω | a ∈ afterRet u h (t m) Fa (B ω) (ok ω m Y) Y} =
            Good (m + 1) \ ({ω | EligComp u h (t m) Fa (B ω) Y S} ∩
              (Good (m + 1) ∩ {ω | ok ω m Y S})) := by
          ext ω
          simp only [afterRet, Finset.mem_filter, ha, true_and, hS, Set.mem_inter_iff,
            Set.mem_sdiff, Set.mem_ofPred_eq]
          exact and_congr_right fun hω =>
            not_congr (and_congr_right fun _ => (and_iff_right hω).symm)
        rw [e]
        exact (hGm (m + 1)).diff (hE.inter (hok m Y S))
      · have e : Good (m + 1) ∩ {ω | a ∈ afterRet u h (t m) Fa (B ω) (ok ω m Y) Y} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun ω hω => ha ?_
          exact (Finset.mem_filter.1 hω.2).1
        rw [e]
        exact @MeasurableSet.empty Ω (ℱ (m + 1))
    have e : Good (m + 1) ∩ {ω | surv u h t Fa (B ω) (ok ω) (m + 1) = X} =
        ⋃ Y, (Good m ∩ {ω | surv u h t Fa (B ω) (ok ω) m = Y}) ∩ (Good (m + 1) ∩ ⋂ a,
          (Good (m + 1) ∩ {ω | a ∈ afterRet u h (t m) Fa (B ω) (ok ω m Y) Y ↔ a ∈ X})) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_iInter]
      have hsucc : surv u h t Fa (B ω) (ok ω) (m + 1) = afterRet u h (t m) Fa (B ω)
          (ok ω m (surv u h t Fa (B ω) (ok ω) m)) (surv u h t Fa (B ω) (ok ω) m) := by
        rw [surv]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨_, ⟨hG (Nat.le_succ m) h1, rfl⟩, h1, fun a => ⟨h1, ?_⟩⟩
        rw [← hsucc, h2]
      · rintro ⟨Y, ⟨_, hY⟩, h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hsucc, hY]
        exact Finset.ext fun a => (h2 a).2
    rw [e]
    refine MeasurableSet.iUnion fun Y => (ℱ.mono (Nat.le_succ m) _ (ih Y)).inter
      ((hGm (m + 1)).inter (MeasurableSet.iInter fun a => ?_))
    by_cases ha : a ∈ X
    · simpa only [ha, iff_true] using key Y a
    · have e : Good (m + 1) ∩ {ω | a ∈ afterRet u h (t m) Fa (B ω) (ok ω m Y) Y ↔ a ∈ X} =
          Good (m + 1) \ (Good (m + 1) ∩ {ω | a ∈ afterRet u h (t m) Fa (B ω) (ok ω m Y) Y}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, ha, iff_false]
        exact and_congr_right fun hω => not_congr (and_iff_right hω).symm
      rw [e]
      exact (hGm (m + 1)).diff (key Y a)

/-- A component of the graph without edges is one tile, §25.7 [sub:common-path-7]. -/
private lemma forestTail_compOf_bot {α : Type*} {X : Finset α} {x : α} (hx : x ∈ X) :
    compOf (⊥ : SimpleGraph α) X x = {x} := by
  ext y
  rw [graphs_mem_compOf, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, hr⟩
    have h0 : (⊥ : SimpleGraph α).induce (X : Set α) = ⊥ := by
      ext
      simp
    rw [h0, SimpleGraph.reachable_bot] at hr
    exact (congrArg Subtype.val hr).symm
  · rintro rfl
    exact ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

/-- The levels `j ≥ 2` of the forest iteration read the tests of the return `j − 2`, and they give
the survivors of §25.7 [sub:common-path-7]: no component is light at the first level, so the
value of the failure there is not used. -/
private lemma forestTail_out {l k : ℕ} [NeZero l] [NeZero k] {u h : ℝ} {Nr : ℕ} {t : ℕ → ℝ}
    (ht : ∀ m ≤ Nr, 0 < t m) (hu : 1 ≤ u) (Fa : TileIndex k k → Finset (Site l))
    {B : TileIndex k k → ℝ} (hB : ∀ a, B a = 0 ∨ u ^ (0.00018 : ℝ) ≤ B a)
    (hN : ∀ a, B a ≤ t Nr * u ^ (0.00008 : ℝ) / 2)
    (ok : ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop) :
    (∀ m ≤ Nr + 1, (forestGraph u h Nr t Fa B).out
        (fun j S => 2 ≤ j ∧ ¬ ok (j - 2) (surv u h t Fa B ok (j - 2)) S) (m + 1) =
      surv u h t Fa B ok m) ∧
    ∀ m ≤ Nr, ∀ S, (forestGraph u h Nr t Fa B).Elig
        (fun j S => 2 ≤ j ∧ ¬ ok (j - 2) (surv u h t Fa B ok (j - 2)) S) (m + 2) S ↔
      EligComp u h (t m) Fa B (surv u h t Fa B ok m) S := by
  classical
  obtain ⟨hmk, hstep, helig⟩ := surv_out ht hu Fa hB hN ok
  have hout : ∀ j, (forestGraph u h Nr t Fa B).out
      (fun j S => 2 ≤ j ∧ ¬ ok (j - 2) (surv u h t Fa B ok (j - 2)) S) j =
      (forestGraph u h Nr t Fa B).out
        (fun j S => ¬ ok (j - 2) (surv u h t Fa B ok (j - 2)) S) j := by
    intro j
    induction j with
    | zero =>
      ext x
      rw [GraphData.graphs_mem_out_zero, GraphData.graphs_mem_out_zero]
    | succ j ih =>
      ext x
      rw [GraphData.graphs_mem_out_succ, GraphData.graphs_mem_out_succ, ih]
      refine and_congr_right fun hx => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hx0 : 0 < B x := by
          have := (GraphData.graphs_mem_out_zero _ _).1 hx
          simpa only [forestGraph] using this
        have hact : (forestGraph u h Nr t Fa B).act (0 + 1) = ⊥ := by
          ext a b
          simp [GraphData.act, forestGraph]
        have hnl : ¬ (forestGraph u h Nr t Fa B).Light (0 + 1)
            (compOf ((forestGraph u h Nr t Fa B).act (0 + 1))
              ((forestGraph u h Nr t Fa B).out
                (fun j S => ¬ ok (j - 2) (surv u h t Fa B ok (j - 2)) S) 0) x) := by
          rw [hact, forestTail_compOf_bot hx]
          rintro ⟨-, hw⟩
          have hwt : (forestGraph u h Nr t Fa B).wt {x} = B x := by
            simp only [GraphData.wt, forestGraph, Finset.sum_singleton]
          have hU : (forestGraph u h Nr t Fa B).U (0 + 1) = u ^ (0.00018 : ℝ) / 2 := by
            simp [forestGraph]
          rw [hwt, hU] at hw
          have hpos : 0 < u ^ (0.00018 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          rcases hB x with h0 | h0 <;> linarith
        exact iff_of_true (Or.inl hnl) (Or.inl hnl)
      · simp only [show 2 ≤ j + 1 by omega, true_and]
  refine ⟨fun m hm => (hout _).trans (hstep m hm), fun m hm S => ?_⟩
  rw [← helig m hm S, GraphData.Elig, GraphData.Elig, hout]

/-- §25.7 [sub:common-path-7]: on the guards every component at every return has charge at most
`KT`, `K = 130000`, except for the probability `e^{−72T}`. -/
theorem forest_cutoff (κ Ca c : ℝ) (hκ : 0 ≤ κ) (hCa : 0 ≤ Ca) (hc : 0 < c) :
    ∃ u₀ : ℝ, 1 < u₀ ∧
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (l k : ℕ)
      [NeZero l] [NeZero k] (ℱ : Filtration ℕ mΩ) (u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ) (A : Set Ω)
      (Fa : TileIndex k k → Finset (Site l)) (R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ)
      (BA : Ω → TileIndex k k → ℝ) (Good : ℕ → Set Ω)
      (ok : Ω → ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop), u₀ ≤ u → 0 < h →
      ForestHyp μ ℱ κ Ca c u h Nr t A Fa R BA Good ok →
      μ {ω | ∃ m ≤ Nr, ω ∈ Good (m + 1) ∧
          ∃ S ∈ comps (joinG h Fa (t m)) (surv u h t Fa (actCh A R BA ω) (ok ω) m),
            130000 * upT u < ∑ a ∈ S, actCh A R BA ω a} ≤
        ENNReal.ofReal (Real.exp (-(72 * upT u))) := by
  classical
  obtain ⟨u₁, hu₁, Hrate⟩ := forest_rate
  obtain ⟨u₂, -, Hrow⟩ := forest_sched_rows Ca c hc
  refine ⟨max (max u₁ u₂) 100, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro Ω mΩ μ _ l k _ _ ℱ u h Nr t A Fa R BA Good ok hu _ H
  have hu100 : 100 ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hGA, hGanti, hGm⟩ := H.guards
  obtain ⟨hsum, hrow2, hrowN, hcharge, -, -⟩ :=
    Hrow u Nr t (((le_max_right _ _).trans (le_max_left _ _)).trans hu) H.sched
  have hlam := Hrate u (((le_max_left _ _).trans (le_max_left _ _)).trans hu)
  have hlog : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have htm : ∀ m ≤ Nr, 2 ≤ t m := by
    intro m hm
    obtain ⟨a, ha⟩ := H.sched.unit m hm
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    rw [ha]
    linarith
  have htmono : ∀ a b, a ≤ b → b ≤ Nr → t a ≤ t b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih =>
      intro hb
      have h1 := (H.sched.ratio b (by omega)).1
      have h2 : 1 ≤ u ^ (0.00001 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
      have h3 : t b ≤ u ^ (0.00001 : ℝ) * t b :=
        le_mul_of_one_le_left (by linarith [htm b (by omega)]) h2
      exact (ih (by omega)).trans (h3.trans h1)
  have hNr : Nr ≤ 49999 := by
    have := H.sched.count.2
    omega
  have hT : 32 ≤ upT u := by
    have : 1 ≤ u ^ (0.9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    unfold upT
    linarith
  have hw : 0 < u ^ (0.00008 : ℝ) := Real.rpow_pos_of_pos hu0 _
  -- the charges
  have hB0 : ∀ ω a, 0 ≤ actCh A R BA ω a := fun ω a => by
    unfold actCh
    split_ifs
    exacts [H.tiles.charge.1.1 ω a, le_rfl]
  have hBd : ∀ ω a, actCh A R BA ω a = 0 ∨ u ^ (0.00018 : ℝ) ≤ actCh A R BA ω a := by
    intro ω a
    by_cases hc' : ω ∈ A ∧ R ω a ≠ 0
    · obtain ⟨e, le⟩ := actCh_min H.tiles hu1 hc'.1 hc'.2
      exact Or.inr (le.trans_eq e.symm)
    · exact Or.inl (by rw [actCh, ite_eq_right hc'])
  have hBN : ∀ ω a, actCh A R BA ω a ≤ t Nr * u ^ (0.00008 : ℝ) / 2 := by
    intro ω a
    unfold actCh
    split_ifs with hc'
    · exact (H.tiles.charge.2 ω hc'.1 a).trans hcharge
    · exact div_nonneg (mul_nonneg (by linarith [htm Nr le_rfl]) hw.le) zero_le_two
  -- the shifted filtration, the guards, the failures
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun j => ℱ (j - 1)
      mono' := fun a b hab => ℱ.mono (by omega)
      le' := fun j => ℱ.le _ }
  let T' : ℕ → ℝ := fun j => t (min (j - 2) Nr)
  let Tk : ℕ → ℝ := fun j => if j ≤ 1 then 268 * t 0 / c else
    t (min (j - 2) Nr) ^ 2 / Real.log (2 + t (min (j - 2) Nr))
  let U : ℕ → ℝ := fun j => if j ≤ 1 then u ^ (0.00018 : ℝ) / 2 else
    t (min (j - 2) Nr) * u ^ (0.00008 : ℝ)
  let fail : Ω → ℕ → Finset (TileIndex k k) → Prop := fun ω j S =>
    2 ≤ j ∧ ¬ ok ω (j - 2) (surv u h t Fa (actCh A R BA ω) (ok ω) (j - 2)) S
  have hmin : ∀ j : ℕ, min j Nr ≤ Nr := fun j => min_le_right _ _
  have hout := fun ω => forestTail_out (h := h) (fun m hm => by linarith [htm m hm]) hu1 Fa
    (hBd ω) (hBN ω) (ok ω)
  have hact : ∀ ω j, (forestGraph u h Nr t Fa (actCh A R BA ω)).act j =
      if j ≤ 1 then ⊥ else joinG h Fa (t (min (j - 2) Nr)) := by
    intro ω j
    ext a b
    simp [GraphData.act, forestGraph]
  have hact2 : ∀ ω m, m ≤ Nr →
      (forestGraph u h Nr t Fa (actCh A R BA ω)).act (m + 2) = joinG h Fa (t m) := by
    intro ω m hm
    rw [hact, ite_eq_right (by omega), Nat.add_sub_cancel, min_eq_left hm]
  have hTk : ∀ j, 1 ≤ j → j ≤ Nr + 2 → 0 < Tk j := by
    intro j _ _
    simp only [Tk]
    split_ifs
    · exact div_pos (by linarith [htm 0 (Nat.zero_le _)]) hc
    · have h1 := htm _ (hmin (j - 2))
      exact div_pos (pow_pos (by linarith) 2) (Real.log_pos (by linarith))
  -- the forest iteration
  have key := inner_forest μ ℱ' (fun ω => forestGraph u h Nr t Fa (actCh A R BA ω)) (Nr + 2)
    (Nr + 2) le_rfl T' Tk U (1 / 2) (1 / 32) c (u ^ (0.00018 : ℝ) / 32) (Real.exp (12 * upT u))
    fail (fun j => Good (j - 1))
    (fun ω => by
      refine ⟨⟨by simp only [forestGraph], by simp only [forestGraph]⟩, ?_,
        by simp only [forestGraph], fun a => by simpa only [forestGraph] using hB0 ω a,
        fun j hj => ?_, fun j _ => by simp only [forestGraph, le_refl],
        by simp [forestGraph], fun a b hab => ?_, fun j hj _ a b hab => ?_⟩
      · funext j
        simp only [U, forestGraph]
      · rw [hact, hact]
        split_ifs with h1 h2
        · exact le_rfl
        · exact bot_le
        · omega
        · exact joinG_mono Fa (htmono _ _ (by omega) (hmin _))
      · rw [hact, ite_eq_left le_rfl] at hab
        exact hab.elim
      · rw [hact, ite_eq_right (by omega)] at hab
        have e : j + 1 - 2 = j - 1 := by omega
        rw [e] at hab
        have h67 := (joinG_cost H.tiles (htm _ (hmin (j - 1))) a b).1 hab
        simpa only [T', e] using h67)
    (fun ω ω' => ⟨by simp only [forestGraph], by simp only [forestGraph]⟩)
    (fun a => by
      simpa only [forestGraph, ℱ'] using forestTail_charge_meas H.tiles a)
    (fun a b hab => hGanti (by omega))
    (fun j => hGm _)
    (fun j P => by
      rcases le_or_gt 2 j with hj | hj
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        have e : Good (m + 2 - 1) ∩ {ω | fail ω (m + 2) P} =
            ⋃ X, (Good m ∩ {ω | surv u h t Fa (actCh A R BA ω) (ok ω) m = X}) ∩
              (Good (m + 1) \ (Good (m + 1) ∩ {ω | ok ω m X P})) := by
          ext ω
          simp only [show m + 2 - 1 = m + 1 by omega, fail, Nat.add_sub_cancel,
            Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sdiff]
          constructor
          · rintro ⟨h1, -, h2⟩
            exact ⟨_, ⟨hGanti (Nat.le_succ m) h1, rfl⟩, h1, fun h3 => h2 h3.2⟩
          · rintro ⟨X, ⟨_, h1⟩, h2, h3⟩
            refine ⟨h2, by omega, fun h4 => h3 ⟨h2, ?_⟩⟩
            rwa [h1] at h4
        rw [e]
        change MeasurableSet[ℱ (m + 1)] _
        refine MeasurableSet.iUnion fun X => ?_
        exact (ℱ.mono (Nat.le_succ m) _ (forestTail_surv_meas ℱ u h t Fa (actCh A R BA) Good ok
          (forestTail_charge_meas H.tiles) hGanti hGm H.tests m X)).inter
          ((hGm (m + 1)).diff (H.tests m X P))
      · have e : Good (j - 1) ∩ {ω | fail ω j P} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω hω => absurd hω.2.1 (by omega)
        rw [e]
        exact @MeasurableSet.empty Ω (ℱ' j))
    (fun j h1 h2 => by omega)
    ⟨by norm_num, by norm_num⟩
    (fun j _ _ => by
      have h1 := htm _ (hmin (j - 2))
      have h2 := htm _ (hmin (j + 1 - 2))
      refine ⟨?_, by simp only [T']; linarith⟩
      simp only [U]
      split_ifs
      · exact div_pos (Real.rpow_pos_of_pos hu0 _) two_pos
      · exact mul_pos (by linarith) hw)
    hTk (by norm_num) hc
    (by
      have := H.tiles.count
      rw [sq] at this
      exact this)
    hlam
    (by
      have hmid : ∑ j ∈ Finset.Icc 1 (Nr + 2), T' (j + 1) / (1 / 2 * U j) =
          t 0 / (1 / 2 * (u ^ (0.00018 : ℝ) / 2)) +
          (∑ m ∈ Finset.range Nr, t (m + 1) / (1 / 2 * (t m * u ^ (0.00008 : ℝ)))) +
          t Nr / (1 / 2 * (t Nr * u ^ (0.00008 : ℝ))) := by
        have hrange : Finset.Icc 1 (Nr + 2) = Finset.Ico 1 (Nr + 2 + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        have f1 : T' (0 + 1 + 1) / (1 / 2 * U (0 + 1)) =
            t 0 / (1 / 2 * (u ^ (0.00018 : ℝ) / 2)) := by
          simp [T', U]
        have fm : ∀ m ≤ Nr, T' (m + 1 + 1 + 1) / (1 / 2 * U (m + 1 + 1)) =
            t (min (m + 1) Nr) / (1 / 2 * (t m * u ^ (0.00008 : ℝ))) := by
          intro m hm
          have e1 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
          have e2 : m + 1 + 1 - 2 = m := by omega
          simp only [T', U, e1, e2, show ¬ m + 1 + 1 ≤ 1 by omega, ite_false, min_eq_left hm]
        have e3 : ∀ i : ℕ, 1 + i = i + 1 := fun i => by omega
        rw [hrange, Finset.sum_Ico_eq_sum_range, show Nr + 2 + 1 - 1 = Nr + 1 + 1 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [e3]
        rw [fm Nr le_rfl, f1, min_eq_right (Nat.le_succ Nr)]
        have hs : ∑ x ∈ Finset.range Nr, T' (x + 1 + 1 + 1) / (1 / 2 * U (x + 1 + 1)) =
            ∑ m ∈ Finset.range Nr, t (m + 1) / (1 / 2 * (t m * u ^ (0.00008 : ℝ))) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have := Finset.mem_range.1 hm
          rw [fm m this.le, min_eq_left (by omega)]
        rw [hs]
        ring
      refine ⟨?_, fun j hj1 hj2 => ?_⟩
      · rw [Finset.Ioc_self, Finset.sum_empty, add_zero, hmid]
        exact hsum
      · rcases eq_or_lt_of_le hj1 with rfl | hj
        · have e : c * (268 * t 0 / c) = 268 * t 0 := by field_simp
          simp only [T', Tk, le_refl, ite_true, show 1 + 1 - 2 = 0 by omega, Nat.zero_min, e]
        · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
          have hm : m ≤ Nr := by omega
          have e1 : m + 2 + 1 - 2 = m + 1 := by omega
          simp only [T', Tk, e1, Nat.add_sub_cancel, show ¬ m + 2 ≤ 1 by omega, ite_false,
            min_eq_left hm]
          rcases eq_or_lt_of_le hm with rfl | hlt
          · rw [min_eq_right (Nat.le_succ m)]
            exact hrowN
          · rw [min_eq_left (by omega : m + 1 ≤ Nr)]
            exact hrow2 m hlt)
    (fun S _ => by
      have := actCh_moment (ℱ.le 0) H.tiles hu1 S
      simpa only [forestGraph, GraphData.wt] using this)
    (fun j hj1 hj2 Q => by
      rcases eq_or_lt_of_le hj1 with rfl | hj
      · intro E _
        rcases Q.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
        · simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, neg_zero,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]
          exact measure_mono Set.inter_subset_left
        · have e : E ∩ {ω | ω ∈ Good (1 - 1) ∧ ∀ P ∈ Q,
              (forestGraph u h Nr t Fa (actCh A R BA ω)).Elig (fail ω) 1 P ∧ fail ω 1 P} = ∅ :=
            Set.eq_empty_of_forall_notMem fun ω hω => absurd (hω.2.2 P hP).2.1 (by omega)
          rw [e, measure_empty]
          exact zero_le
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        have hm : m ≤ Nr := by omega
        have e : {ω | ω ∈ Good (m + 2 - 1) ∧ ∀ P ∈ Q,
              (forestGraph u h Nr t Fa (actCh A R BA ω)).Elig (fail ω) (m + 2) P ∧
                fail ω (m + 2) P} =
            {ω | ω ∈ Good (m + 1) ∧ ∀ S ∈ Q,
              let X := surv u h t Fa (actCh A R BA ω) (ok ω) m
              EligComp u h (t m) Fa (actCh A R BA ω) X S ∧ ¬ ok ω m X S} := by
          ext ω
          simp only [Set.mem_ofPred_eq, show m + 2 - 1 = m + 1 by omega]
          refine and_congr_right fun _ => forall₂_congr fun P _ => and_congr ((hout ω).2 m hm P) ?_
          simp only [fail, show 2 ≤ m + 2 by omega, true_and, Nat.add_sub_cancel]
        have hTkm : Tk (m + 2) = t m ^ 2 / Real.log (2 + t m) := by
          simp only [Tk, show ¬ m + 2 ≤ 1 by omega, ite_false, Nat.add_sub_cancel, min_eq_left hm]
        have eF : ℱ' (m + 2 - 1) = ℱ m := by
          simp only [ℱ', show m + 2 - 1 = m + 1 by omega]
          rw [show m + 1 - 1 = m by omega]
        rw [e, hTkm, eF]
        exact H.joint m hm Q)
  -- the conclusion at the level `m + 2`
  refine (measure_mono ?_).trans (key.1.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨m, hm, hω, S, hS, hlt⟩
    have hDS : S ∈ comps ((forestGraph u h Nr t Fa (actCh A R BA ω)).act (m + 2))
        ((forestGraph u h Nr t Fa (actCh A R BA ω)).out (fail ω) (m + 2 - 1)) := by
      rw [hact2 ω m hm, show m + 2 - 1 = m + 1 by omega, (hout ω).1 m (by omega)]
      exact hS
    refine ⟨m + 2, by omega, by omega, ?_, S, hDS, ?_⟩
    · show ω ∈ Good (m + 2 - 1 - 1)
      rw [show m + 2 - 1 - 1 = m by omega]
      exact hGanti (Nat.le_succ m) hω
    · have hcost : 0 ≤ (forestGraph u h Nr t Fa (actCh A R BA ω)).cost Tk (m + 2) S := by
        unfold GraphData.cost
        refine Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hTk j ?_ ?_).le
        · exact (Finset.mem_Ico.1 hj).1
        · have := (Finset.mem_Ico.1 hj).2
          have hJ : (forestGraph u h Nr t Fa (actCh A R BA ω)).J = Nr + 2 := by
            simp only [forestGraph]
          rw [hJ] at this
          omega
      have hwt : (forestGraph u h Nr t Fa (actCh A R BA ω)).wt S =
          ∑ a ∈ S, actCh A R BA ω a := by
        simp only [GraphData.wt, forestGraph]
      have hlam0 : 0 ≤ u ^ (0.00018 : ℝ) / 32 * (S.card : ℝ) := by
        have := Real.rpow_nonneg hu0.le (0.00018 : ℝ)
        positivity
      have := mul_nonneg hc.le hcost
      rw [Real.log_exp, hwt]
      linarith
  · have e : Real.exp (12 * upT u) ^ (-165 : ℝ) = Real.exp (-(1980 * upT u)) := by
      rw [← Real.exp_mul]
      ring_nf
    have hN3 : ((Nr + 2 : ℕ) : ℝ) + 1 ≤ Real.exp (1908 * upT u) := by
      have h1 : (Nr : ℝ) ≤ 49999 := by exact_mod_cast hNr
      have h2 := Real.add_one_le_exp (1908 * upT u)
      push_cast
      linarith
    rw [e]
    refine (mul_le_mul_of_nonneg_right hN3 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf

/-- The end of §25.7 [sub:common-path-7] before the entrance: on the guards no tile is left after
the last return, except for the probability `e^{−71T}`. At `t_N` every component is eligible, and
one failure costs more than the forest cutoff. -/
theorem forest_empty (κ Ca c : ℝ) (hκ : 0 ≤ κ) (hCa : 0 ≤ Ca) (hc : 0 < c) :
    ∃ u₀ : ℝ, 1 < u₀ ∧
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (l k : ℕ)
      [NeZero l] [NeZero k] (ℱ : Filtration ℕ mΩ) (u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ) (A : Set Ω)
      (Fa : TileIndex k k → Finset (Site l)) (R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ)
      (BA : Ω → TileIndex k k → ℝ) (Good : ℕ → Set Ω)
      (ok : Ω → ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop), u₀ ≤ u → 0 < h →
      ForestHyp μ ℱ κ Ca c u h Nr t A Fa R BA Good ok →
      μ {ω | ω ∈ Good (Nr + 1) ∧ surv u h t Fa (actCh A R BA ω) (ok ω) (Nr + 1) ≠ ∅} ≤
        ENNReal.ofReal (Real.exp (-(71 * upT u))) := by
  classical
  obtain ⟨u₁, hu₁, H1⟩ := forest_cutoff κ Ca c hκ hCa hc
  obtain ⟨u₂, -, H2⟩ := forest_sched_rows Ca c hc
  refine ⟨max u₁ u₂, lt_of_lt_of_le hu₁ (le_max_left _ _), ?_⟩
  intro Ω mΩ μ _ l k _ _ ℱ u h Nr t A Fa R BA Good ok hu hh H
  have hcut := H1 Ω μ l k ℱ u h Nr t A Fa R BA Good ok ((le_max_left _ _).trans hu) hh H
  obtain ⟨-, -, -, -, hcount, helig⟩ := H2 u Nr t ((le_max_right _ _).trans hu) H.sched
  obtain ⟨-, hGanti, hGm⟩ := H.guards
  have hu1 : 1 ≤ u := by linarith [(le_max_left u₁ u₂).trans hu]
  have hT : 32 ≤ upT u := by
    have : 1 ≤ u ^ (0.9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    unfold upT
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.exp (-(c * (t Nr ^ 2 / Real.log (2 + t Nr)))) := ⟨_, rfl⟩
  -- the event that the component of the tile `a` in the surviving set at `t_N` is `S`
  obtain ⟨E, hE⟩ : ∃ E : TileIndex k k → Finset (TileIndex k k) → Set Ω, E = fun a S =>
      Good Nr ∩ {ω | a ∈ surv u h t Fa (actCh A R BA ω) (ok ω) Nr ∧
        compOf (joinG h Fa (t Nr)) (surv u h t Fa (actCh A R BA ω) (ok ω) Nr) a = S} := ⟨_, rfl⟩
  have hEm : ∀ a S, MeasurableSet[ℱ Nr] (E a S) := by
    intro a S
    have e : E a S = ⋃ X ∈ (Finset.univ : Finset (Finset (TileIndex k k))).filter
          (fun X => a ∈ X ∧ compOf (joinG h Fa (t Nr)) X a = S),
        Good Nr ∩ {ω | surv u h t Fa (actCh A R BA ω) (ok ω) Nr = X} := by
      ext ω
      simp only [hE, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨_, h2, h1, rfl⟩
      · rintro ⟨X, h2, h1, h3⟩
        rw [h3]
        exact ⟨h1, h2⟩
    rw [e]
    exact Finset.measurableSet_biUnion _ fun X _ => forestTail_surv_meas ℱ u h t Fa
      (actCh A R BA) Good ok (forestTail_charge_meas H.tiles) hGanti hGm H.tests Nr X
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (TileIndex k k) → Set Ω, Bad = fun S =>
      {ω | ω ∈ Good (Nr + 1) ∧ ∀ P ∈ ({S} : Finset (Finset (TileIndex k k))),
        let X := surv u h t Fa (actCh A R BA ω) (ok ω) Nr
        EligComp u h (t Nr) Fa (actCh A R BA ω) X P ∧ ¬ ok ω Nr X P} := ⟨_, rfl⟩
  have hbound : ∀ a S, μ (E a S ∩ Bad S) ≤ ENNReal.ofReal ρ * μ (E a S) := by
    intro a S
    have := H.joint Nr le_rfl {S} (E a S) (hEm a S)
    simpa only [hBad, hρ, Finset.card_singleton, Nat.cast_one, mul_one] using this
  have hdisj : ∀ a, (↑(Finset.univ : Finset (Finset (TileIndex k k))) :
      Set (Finset (TileIndex k k))).PairwiseDisjoint (E a) := by
    intro a S _ S' _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    rw [hE] at h1 h2
    exact h1.2.2.symm.trans h2.2.2
  have hsum : ∀ a, ∑ S, μ (E a S ∩ Bad S) ≤ ENNReal.ofReal ρ := by
    intro a
    have h1 : ∑ S, μ (E a S) ≤ 1 := by
      rw [← measure_biUnion_finset (hdisj a) (fun S _ => ℱ.le Nr _ (hEm a S))]
      exact prob_le_one
    calc ∑ S, μ (E a S ∩ Bad S) ≤ ∑ S, ENNReal.ofReal ρ * μ (E a S) :=
          Finset.sum_le_sum fun S _ => hbound a S
      _ = ENNReal.ofReal ρ * ∑ S, μ (E a S) := (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal ρ := by simpa using mul_le_mul_right h1 (ENNReal.ofReal ρ)
  have hcover : {ω | ω ∈ Good (Nr + 1) ∧ surv u h t Fa (actCh A R BA ω) (ok ω) (Nr + 1) ≠ ∅} ⊆
      {ω | ∃ m ≤ Nr, ω ∈ Good (m + 1) ∧
          ∃ S ∈ comps (joinG h Fa (t m)) (surv u h t Fa (actCh A R BA ω) (ok ω) m),
            130000 * upT u < ∑ a ∈ S, actCh A R BA ω a} ∪
        ⋃ a ∈ (Finset.univ : Finset (TileIndex k k)),
          ⋃ S ∈ (Finset.univ : Finset (Finset (TileIndex k k))), E a S ∩ Bad S := by
    rintro ω ⟨hω, hne⟩
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have hsucc : surv u h t Fa (actCh A R BA ω) (ok ω) (Nr + 1) =
        afterRet u h (t Nr) Fa (actCh A R BA ω)
          (ok ω Nr (surv u h t Fa (actCh A R BA ω) (ok ω) Nr))
          (surv u h t Fa (actCh A R BA ω) (ok ω) Nr) := by
      rw [surv]
    rw [hsucc, afterRet, Finset.mem_filter] at ha
    obtain ⟨haX, hnot⟩ := ha
    obtain ⟨S, hS⟩ : ∃ S, compOf (joinG h Fa (t Nr))
        (surv u h t Fa (actCh A R BA ω) (ok ω) Nr) a = S := ⟨_, rfl⟩
    have hSc : S ∈ comps (joinG h Fa (t Nr)) (surv u h t Fa (actCh A R BA ω) (ok ω) Nr) :=
      graphs_mem_comps.2 ⟨a, haX, hS⟩
    by_cases hbig : 130000 * upT u < ∑ b ∈ S, actCh A R BA ω b
    · exact Or.inl ⟨Nr, le_rfl, hω, S, hSc, hbig⟩
    refine Or.inr (Set.mem_iUnion₂.2 ⟨a, Finset.mem_univ _, Set.mem_iUnion₂.2
      ⟨S, Finset.mem_univ _, ?_, ?_⟩⟩)
    · rw [hE]
      exact ⟨hGanti (Nat.le_succ Nr) hω, haX, hS⟩
    have hel : EligComp u h (t Nr) Fa (actCh A R BA ω)
        (surv u h t Fa (actCh A R BA ω) (ok ω) Nr) S :=
      ⟨hSc, (not_lt.1 hbig).trans helig⟩
    rw [hBad]
    refine ⟨hω, fun P hP => ?_⟩
    rw [Finset.mem_singleton.1 hP]
    refine ⟨hel, fun hok => hnot ?_⟩
    rw [hS]
    exact ⟨hel, hok⟩
  have hcard : ((Finset.univ : Finset (TileIndex k k)).card : ℝ) ≤ Real.exp (12 * upT u) := by
    have h1 := H.tiles.count
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    rwa [← sq]
  have hρ0 : 0 ≤ ρ := hρ ▸ (Real.exp_pos _).le
  have hunion : μ (⋃ a ∈ (Finset.univ : Finset (TileIndex k k)),
      ⋃ S ∈ (Finset.univ : Finset (Finset (TileIndex k k))), E a S ∩ Bad S) ≤
      ENNReal.ofReal (Real.exp (12 * upT u) * ρ) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ =>
      (measure_biUnion_finset_le _ _).trans (hsum a)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hρ0)
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans
    ((add_le_add hcut hunion).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hρ0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (12 * upT u) * ρ ≤ Real.exp (-(72 * upT u)) := by
    rw [hρ, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  have h2 : 2 * Real.exp (-(72 * upT u)) ≤ Real.exp (-(71 * upT u)) := by
    have h3 : (2 : ℝ) ≤ Real.exp (upT u) := by
      have := Real.add_one_le_exp (upT u)
      linarith
    calc 2 * Real.exp (-(72 * upT u)) ≤ Real.exp (upT u) * Real.exp (-(72 * upT u)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-(71 * upT u)) := by
          rw [← Real.exp_add]
          ring_nf
  linarith

end AndersonEdge
