module

public import AndersonEdge.Assembly.Frame

/-!
# The last leg

§43.5 [sub:joint-5]: from `t₅₀₀` to `T` with no outstanding tile.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

open Matrix Filter Topology
open AndersonEdge.Lower

/-! ### The entrance event -/

/-- The cell form of a partition is continuous in the field. -/
private theorem lastLeg_cont_form {l : ℕ} [NeZero l] (G : CellGrid l) (c : Site l → ℝ) :
    Continuous fun f : Site l → ℝ => G.form c f := by
  have h1 : ∀ I, Continuous fun f : Site l → ℝ => G.cellMean c f I := fun I => by
    unfold CellGrid.cellMean
    refine (continuous_finsetSum _ fun x _ => ?_).div_const _
    split_ifs
    exacts [continuous_const.mul (continuous_apply x), continuous_const]
  unfold CellGrid.form
  refine (continuous_finsetSum _ fun x _ => ?_).add
    (continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun J _ => ?_)
  · exact continuous_const.mul (((continuous_apply x).sub (h1 _)).pow 2)
  · split_ifs
    exacts [((h1 I).sub (h1 J)).pow 2, continuous_const]

/-- The cell form of a partition is measurable in measurable masses. -/
private theorem lastLeg_meas_form {l : ℕ} [NeZero l] {α : Type*} [MeasurableSpace α]
    (G : CellGrid l) {c : α → Site l → ℝ} (hc : ∀ x, Measurable fun a => c a x)
    (f : Site l → ℝ) : Measurable fun a => G.form (c a) f := by
  have h0 : ∀ I, Measurable fun a => G.cellMass (c a) I := fun I => by
    unfold CellGrid.cellMass
    refine Finset.measurable_sum _ fun x _ => ?_
    split_ifs
    exacts [hc x, measurable_const]
  have h1 : ∀ I, Measurable fun a => G.cellMean (c a) f I := fun I => by
    unfold CellGrid.cellMean
    refine (Finset.measurable_sum _ fun x _ => ?_).div (h0 I)
    split_ifs
    exacts [(hc x).mul_const _, measurable_const]
  unfold CellGrid.form
  refine (Finset.measurable_sum _ fun x _ => ?_).add
    (Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun J _ => ?_)
  · exact (hc x).mul ((measurable_const.sub (h1 _)).pow_const 2)
  · split_ifs
    exacts [((h1 I).sub (h1 J)).pow_const 2, measurable_const]

/-- The conditions of a start other than the root form an event on the data of a state with fixed
mass scale and width, (A) [eq:gap] and (B) [eq:regular]. -/
private theorem lastLeg_meas_data {l : ℕ} [NeZero l] {α : Type*} [MeasurableSpace α] (m β : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ} (hG : Measurable G)
    (hν : Measurable ν) (c : LegLow) (k : ℕ) (Ck b e : ℝ) (m₀ : ℂ) (Gr : CellGrid l) :
    MeasurableSet {a | OpNormLe (analyticQ (G a) β) c.qin ∧
      (∀ x z, Real.log (2 + (‖G a x z‖ + 1 / (ν a x).im)) ≤ b) ∧
      (c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp) ∧ EmpErr (Unif.uniform_dat m β G ν a) m₀ c.ρ₀ e ∧
      Gr.Comparable c.κm c.κp (ellOf (Unif.uniform_dat m β G ν a)) ∧
      FormBounds (Unif.uniform_dat m β G ν a) Gr c.b c.B ∧
      (∀ j ∈ c.low, (Unif.uniform_dat m β G ν a).J j ≤ c.K j) ∧
      EntranceHigh (Unif.uniform_dat m β G ν a) k Ck Gr} := by
  have h1 : MeasurableSet {a | OpNormLe (analyticQ (G a) β) c.qin} := by
    have hQ : Measurable fun a => analyticQ (G a) β :=
      Measurable.of_eval_matrix _ fun x z => by
        simp only [analyticQ, Matrix.of_apply]
        exact measurable_const.mul (hG.eval_matrix.pow_const 2)
    refine Unif.uniform_meas_forall _ _ (fun v => ?_) (fun _ => measurable_const) (fun a => ?_)
      (fun a => by fun_prop)
    · exact Finset.measurable_sum _ fun i _ =>
        ((Finset.measurable_sum _ fun j _ => hQ.eval_matrix.mul_const _).norm).pow_const 2
    · exact continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm).pow 2
  have h2 : MeasurableSet {a | ∀ x z, Real.log (2 + (‖G a x z‖ + 1 / (ν a x).im)) ≤ b} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun z => measurableSet_le
      (Real.measurable_log.comp (measurable_const.add (hG.eval_matrix.norm.add
        (measurable_const.div (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν))))))
      measurable_const
  have h3 : MeasurableSet {_a : α | c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp} := MeasurableSet.const _
  have h4 := Unif.uniform_empErr_meas (G := G) m β hν m₀ c.ρ₀ e
  have h5 : MeasurableSet {a | Gr.Comparable c.κm c.κp (ellOf (Unif.uniform_dat m β G ν a))} := by
    have e1 : ∀ a, ellOf (Unif.uniform_dat m β G ν a) = 1 / Real.sqrt (β / m) := fun a => by
      simp only [ellOf, RespData.h]
    simp only [e1]
    exact MeasurableSet.const _
  have hmass : ∀ x, Measurable fun a => (Unif.uniform_dat m β G ν a).mass x := fun x =>
    (measurable_pi_apply x).comp (Unif.uniform_mass_meas (G := G) m β hν)
  have hC := Unif.uniform_C_meas m β hG hν
  have h6 : MeasurableSet {a | FormBounds (Unif.uniform_dat m β G ν a) Gr c.b c.B} := by
    have hlm : ∀ f : Site l → ℝ, Measurable fun a => lapForm (Unif.uniform_dat m β G ν a) f := by
      intro f
      unfold lapForm dotProduct mulVec dotProduct RespData.Lap
      refine Finset.measurable_sum _ fun x _ => measurable_const.mul
        (Finset.measurable_sum _ fun z _ => Measurable.mul_const ?_ _)
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, RespData.T0]
      refine Measurable.sub ?_ ((hC.eval_matrix.norm.pow_const 2).div measurable_const)
      split_ifs
      exacts [hmass x, measurable_const]
    have hlc : ∀ a, Continuous fun f : Site l → ℝ => lapForm (Unif.uniform_dat m β G ν a) f :=
      fun a => continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have e1 : {a | FormBounds (Unif.uniform_dat m β G ν a) Gr c.b c.B} =
        {a | ∀ f, c.b * Gr.form (Unif.uniform_dat m β G ν a).mass f ≤
          lapForm (Unif.uniform_dat m β G ν a) f} ∩
        {a | ∀ f, lapForm (Unif.uniform_dat m β G ν a) f ≤
          c.B * Gr.form (Unif.uniform_dat m β G ν a).mass f} := by
      ext a
      exact ⟨fun h => ⟨fun f => (h f).1, fun f => (h f).2⟩, fun h f => ⟨h.1 f, h.2 f⟩⟩
    rw [e1]
    refine (Unif.uniform_meas_forall _ _
      (fun f => measurable_const.mul (lastLeg_meas_form Gr hmass f)) hlm
      (fun a => continuous_const.mul (lastLeg_cont_form Gr _)) hlc).inter
      (Unif.uniform_meas_forall _ _ hlm
        (fun f => measurable_const.mul (lastLeg_meas_form Gr hmass f)) hlc
        (fun a => continuous_const.mul (lastLeg_cont_form Gr _)))
  have h7 : MeasurableSet {a | ∀ j ∈ c.low, (Unif.uniform_dat m β G ν a).J j ≤ c.K j} := by
    simp only [Set.ofPred_forall]
    exact Finset.measurableSet_biInter c.low fun j _ =>
      measurableSet_le (Unif.uniform_J_meas m β hG hν j) measurable_const
  have h9 : MeasurableSet {a | (Unif.uniform_dat m β G ν a).J (2 * k) ≤ Ck} :=
    measurableSet_le (Unif.uniform_J_meas m β hG hν (2 * k)) measurable_const
  have h10 : MeasurableSet {a | CellWeighted (Unif.uniform_dat m β G ν a) k Ck Gr} := by
    unfold CellWeighted
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact (Unif.uniform_cellWeighted_one_meas m β hν hC k Ck Gr).inter
      (Unif.uniform_cellWeighted_one_meas m β hν (Unif.uniform_conjT_meas hC) k Ck Gr)
  have h8 : MeasurableSet {a | EntranceHigh (Unif.uniform_dat m β G ν a) k Ck Gr} := h9.inter h10
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

/-- The record of a start at the node `k`, for an operator that does not depend on the history, is
an event of the past of `k`, §43.5 [sub:joint-5]. -/
private theorem lastLeg_meas_start {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E : ℝ) {n₀ k : ℕ}
    (hn : n₀ ≤ k) {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (c : LegLow) (kk : ℕ)
    (Ck b e : ℝ) (m₀ : ℂ) (G : CellGrid l) :
    MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
      StartState c kk Ck b e m₀ G H0 E (1 / u) (gridTime g k) (nativeX g (1 / u) n₀ k ω)} := by
  obtain ⟨hdom, -, -, hG, hν⟩ := stateDat_node (Ωs := Ωs) g hu E hn (le_refl k)
    (H := fun _ => H0) measurable_const (fun _ => hH)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have h := lastLeg_meas_data (1 / (1 / u)) (remVar (1 / u) (gridTime g k)) hG hν c kk Ck b e m₀ G
  refine (congrArg MeasurableSet ?_).mpr (hdom.inter h)
  ext ω
  exact ⟨fun s => ⟨s.root, s.gap, s.cap, s.center, s.emp, s.part_cmp, s.form, s.moments, s.high⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-! ### The sizes -/

/-- The rule without lists and without tests is admissible. -/
private theorem lastLeg_rule :
    (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok := by
  refine ⟨le_rfl, 0, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty s),
    fun s hs => absurd hs (Set.notMem_empty s), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s : ListIx l | s ∈ (∅ : Set (ListIx l)) ∧ s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.1
    refine ⟨e ▸ Set.finite_empty, ?_⟩
    change ((Set.ncard {s : ListIx l | s ∈ (∅ : Set (ListIx l)) ∧ s.1 = k ∧
      s.Near H.h (H.u ^ ρ) x₀} : ℕ) : ℝ) ≤ _
    rw [e, Set.ncard_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · exact ⟨MeasurableSet.empty, by simp, fun _ _ _ => Iff.rfl⟩

/-- `−log(1 − e^{−T}) ≤ 1/2` for `T ≥ 5`. -/
private theorem lastLeg_log {T : ℝ} (hT : 5 ≤ T) : -Real.log (1 - Real.exp (-T)) ≤ 1 / 2 := by
  have h1 : Real.exp (-T) ≤ 1 / 6 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp T])
  have h2 : 0 < 1 - Real.exp (-T) := by linarith
  have h3 := Real.one_sub_inv_le_log_of_pos h2
  have h4 : (1 - Real.exp (-T))⁻¹ ≤ 6 / 5 := by
    rw [inv_le_comm₀ h2 (by norm_num)]
    linarith
  linarith

/-- At the last level the slope times the time is at most `2u^{1 − 3·10^{−6}}`, (30.3) [eq:D4] and
(31.3) [eq:R3]. -/
private theorem lastLeg_slope {u : ℝ} (hu : 1 ≤ u) {τ : ℕ → ℝ} (hτ : RoundedTimes u τ) :
    0 ≤ levelSlope u lastLevel * τ lastLevel ∧
      levelSlope u lastLevel * τ lastLevel ≤ 2 * u * u ^ (-(3 / 10 ^ 6) : ℝ) := by
  have hu0 : 0 < u := by linarith
  have h1 : ¬ lastLevel ≤ numOrd := by unfold lastLevel numLate; omega
  have h2 : lastLevel - numOrd = numLate := by unfold lastLevel; omega
  have hs : levelSlope u lastLevel = u ^ (-(2 / 10 ^ 6) : ℝ) := by
    rw [levelSlope, ite_eq_right h1, h2, lateSlope, scaleD, ← Real.rpow_mul hu0.le,
      show (1 / 10000 : ℝ) * -(4 / 100000 * (numLate : ℝ)) = -(2 / 10 ^ 6) by
        norm_num [numLate]]
  have hl : levelScale u lastLevel = u * u ^ (-(1 / 10 ^ 6) : ℝ) := by
    rw [levelScale, ite_eq_right h1, h2, (schedule_exponents hu0).2.2.2.2, scaleD,
      ← Real.rpow_mul hu0.le,
      show (1 / 10000 : ℝ) * -(1 / 100) = -(1 / 10 ^ 6) by norm_num]
  have h3 : 1 ≤ u * u ^ (-(1 / 10 ^ 6) : ℝ) := by
    have e : u * u ^ (-(1 / 10 ^ 6) : ℝ) = u ^ (1 + -(1 / 10 ^ 6) : ℝ) := by
      rw [Real.rpow_add hu0, Real.rpow_one]
    rw [e]
    exact Real.one_le_rpow hu (by norm_num)
  obtain ⟨t1, t2⟩ := hτ lastLevel
  rw [hl] at t1 t2
  have ha : 0 ≤ u ^ (-(2 / 10 ^ 6) : ℝ) := (Real.rpow_pos_of_pos hu0 _).le
  rw [hs]
  refine ⟨mul_nonneg ha (le_trans zero_le_one (h3.trans t1)), ?_⟩
  have e : u ^ (-(3 / 10 ^ 6) : ℝ) =
      u ^ (-(2 / 10 ^ 6) : ℝ) * u ^ (-(1 / 10 ^ 6) : ℝ) := by
    rw [← Real.rpow_add hu0]
    norm_num
  calc u ^ (-(2 / 10 ^ 6) : ℝ) * τ lastLevel
      ≤ u ^ (-(2 / 10 ^ 6) : ℝ) * (2 * (u * u ^ (-(1 / 10 ^ 6) : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) ha
    _ = 2 * u * u ^ (-(3 / 10 ^ 6) : ℝ) := by rw [e]; ring

/-- Beyond a threshold in `u`, with `T = c_*u`, the constants of the entry bound (34.1) [eq:L15] and
of the sizes of the leg are absorbed. -/
private theorem lastLeg_large {cs ε C CD Cb θ η : ℝ} (CJ : ℝ) (hcs : 0 < cs) (hε : 0 < ε)
    (hC : 0 < C) (hCb : 0 ≤ Cb) (hθ : 0 < θ) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u, u₀ ≤ u → 1 ≤ u ∧ 5 ≤ cs * u ∧ Real.log u ≤ ε * (cs * u) ∧
      18 * CD ^ 2 * CJ * cs / η ^ 2 ≤ cs * u ∧ 6 * CD / η ≤ √u ∧
      C * (1 + Cb) + C * Cb * θ * (2 * u * u ^ (-(3 / 10 ^ 6) : ℝ)) ≤ η * (cs * u) / 3 ∧
      Cb * (1 + θ * (2 * u * u ^ (-(3 / 10 ^ 6) : ℝ))) ≤ ε * (cs * u) := by
  have htop : ∀ c : ℝ, 0 < c → ∀ a : ℝ, ∀ᶠ u in atTop, a ≤ c * u := fun c hc a =>
    (tendsto_id.const_mul_atTop hc).eventually_ge_atTop a
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ u : ℝ in atTop, u ^ (-(3 / 10 ^ 6) : ℝ) ≤ δ := fun δ hδ =>
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10 ^ 6)).eventually
      (gt_mem_nhds hδ)).mono fun _ h => h.le
  have hlog : ∀ᶠ u in atTop, Real.log u ≤ ε * (cs * u) := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (mul_pos hε hcs),
      eventually_ge_atTop (0 : ℝ)] with u h h0
    rw [id_eq, Real.norm_of_nonneg h0, mul_assoc] at h
    exact (Real.le_norm_self _).trans h
  have hK1 : 0 ≤ C * Cb * θ * 2 := by positivity
  have hK2 : 0 ≤ Cb * θ * 2 := by positivity
  have hηcs : 0 < η * cs / 6 := by positivity
  have hεcs : 0 < ε * cs / 2 := by positivity
  have hsq : ∀ᶠ u : ℝ in atTop, 6 * CD / η ≤ √u :=
    Real.tendsto_sqrt_atTop.eventually_ge_atTop _
  obtain ⟨u₀, h⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and ((htop cs hcs 5).and
    (hlog.and ((htop cs hcs (18 * CD ^ 2 * CJ * cs / η ^ 2)).and (hsq.and
    ((htop _ hηcs (C * (1 + Cb))).and ((htop _ hεcs Cb).and
    ((hsmall _ (div_pos hηcs (by linarith : 0 < C * Cb * θ * 2 + 1))).and
      (hsmall _ (div_pos hεcs (by linarith : 0 < Cb * θ * 2 + 1)))))))))))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h u hu
  have hu0 : 0 ≤ u := by linarith
  have hr : 0 ≤ u ^ (-(3 / 10 ^ 6) : ℝ) := Real.rpow_nonneg hu0 _
  have k1 : C * Cb * θ * 2 * u ^ (-(3 / 10 ^ 6) : ℝ) ≤ η * cs / 6 := by
    rw [le_div_iff₀ (by linarith)] at a8
    nlinarith
  have k2 : Cb * θ * 2 * u ^ (-(3 / 10 ^ 6) : ℝ) ≤ ε * cs / 2 := by
    rw [le_div_iff₀ (by linarith)] at a9
    nlinarith
  refine ⟨a1, a2, a3, a4, a5, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right k1 hu0
    nlinarith
  · have := mul_le_mul_of_nonneg_right k2 hu0
    nlinarith

/-- The bound (34.1) [eq:L15] of the entries at the end of the leg is at most `ηT`. -/
private theorem lastLeg_entry {C CD bi el p u T η cs CJ : ℝ} (hCD : 0 < CD) (hu : 0 < u)
    (hT : T = cs * u) (hT1 : 1 ≤ T) (helT : el ≤ T) (hpT : p ≤ CJ * T)
    (hp : 0 ≤ p) (hη : 0 < η) (hbig : 18 * CD ^ 2 * CJ * cs / η ^ 2 ≤ T)
    (hsq : 6 * CD / η ≤ √u) (hC : C * (1 + bi) ≤ η * T / 3) :
    C * (1 + bi) + CD * (√((1 + el) * p / u) + (1 + el) / √u) ≤ η * T := by
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  have h1 : (1 + el) * p / u ≤ (η * T / (3 * CD)) ^ 2 := by
    have h2 : (1 + el) * p ≤ 2 * T * (CJ * T) :=
      mul_le_mul (by linarith) hpT hp (by linarith)
    have h3 : 2 * T * (CJ * T) / u = 2 * CJ * T * cs := by
      rw [div_eq_iff hu.ne', hT]
      ring
    have h4 : 18 * CD ^ 2 * CJ * cs ≤ η ^ 2 * T := by
      rw [div_le_iff₀ (by positivity)] at hbig
      linarith
    refine (div_le_div_of_nonneg_right h2 hu.le).trans ?_
    rw [h3, div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ T by linarith)]
  have h5 : √((1 + el) * p / u) ≤ η * T / (3 * CD) := by
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq (Real.sqrt_sq ?_))
    have : 0 ≤ T := by linarith
    positivity
  have h6 : (1 + el) / √u ≤ η * T / (3 * CD) := by
    rw [div_le_div_iff₀ hsu (by positivity)]
    rw [div_le_iff₀ hη] at hsq
    have h7 : (1 + el) * (3 * CD) ≤ 6 * CD * T := by nlinarith
    have h8 : 6 * CD * T ≤ √u * η * T :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    nlinarith
  have h9 : CD * (√((1 + el) * p / u) + (1 + el) / √u) ≤ 2 * (η * T) / 3 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add h5 h6) hCD.le).trans (le_of_eq ?_)
    field_simp
    ring
  linarith

/-! ### The end of the leg -/

/-- The width at the last node, `β = γe^{−T}` in the clock (15.4) [eq:dictionary], is the variance
`1/(M(e^T − 1))`. -/
private theorem lastLeg_width (H : HostPar) (hu : 0 < H.u) (hM : 0 < H.M) (hT : 0 < H.T) :
    remVar (1 / H.u) (H.T - 2 * Real.log H.h) = termVar H.M H.T := by
  have h1 : Real.exp (-H.T) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h2 : 0 < 1 - Real.exp (-H.T) := by linarith
  have h3 : 0 < edgeVar H.M H.T := by
    unfold edgeVar
    exact one_div_pos.2 (mul_pos hM h2)
  have h4 : -(H.T - 2 * Real.log H.h) = -H.T + Real.log (H.u * edgeVar H.M H.T) := by
    rw [HostPar.h, Real.log_exp, edgeLog]
    ring
  have h5 : Real.exp H.T - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.2 hT
    linarith
  rw [remVar, h4, Real.exp_add, Real.exp_log (mul_pos hu h3), termVar, edgeVar]
  rw [Real.exp_neg] at h2 ⊢
  field_simp

/-- The operator of the native potential is that of (2.2) [eq:model] with `V = √M Z`. -/
private theorem lastLeg_ham {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) (Z : Site l → ℝ) :
    hamiltonian M (fun x => √M * Z x) = respHam' (Anderson2D.hopping l) Z := by
  have h : (fun x => ((√M * Z x / √M : ℝ) : ℂ)) = fun x => ((Z x : ℝ) : ℂ) := by
    funext x
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hM).ne']
  unfold hamiltonian respHam'
  rw [h]
  have e : hopping l = Anderson2D.hopping l := by
    unfold hopping Anderson2D.hopping
    rfl
  rw [e]

/-- The data at the end of the leg give the four conclusions of (L) [eq:lower]; the moment of order
`120` of the graph distance is at most `2^{120}` times the moment `J_{60}`. -/
private theorem lastLeg_lower {l : ℕ} [NeZero l] {u M E β C60 B T η : ℝ} (hu : 0 < u) (hβ : 0 < β)
    {V : Site l → ℝ} {ν : Site l → ℂ} {G : Matrix (Site l) (Site l) ℂ}
    (hGdef : G = (fieldPencil (hamiltonian M V) E β ν)⁻¹)
    (hroot : IsPositiveRoot (hamiltonian M V) E β ν)
    (hgap : OpNormLe (analyticQ G β) (1 / 8))
    (hcap : ∀ z, Real.log (2 + (‖G z z‖ + 1 / (ν z).im)) ≤ B) (hB : B ≤ η * T)
    (hJ : (⟨u, β, G, ν⟩ : RespData l).J 60 ≤ C60) :
    LowerGood M u E β (2 ^ 120 * max C60 1) (Real.exp (η * T)) V := by
  refine ⟨ν, hroot, fun z => ?_, hGdef ▸ hgap, fun x => ?_⟩
  · have hy : 0 < (ν z).im := hroot.2.2 z
    have hG : G z z = ν z := by rw [hGdef]; exact (hroot.2.1 z).symm
    have h := hcap z
    rw [hG] at h
    have hpos : 0 < 2 + (‖ν z‖ + 1 / (ν z).im) := by positivity
    rw [Real.log_le_iff_le_exp hpos] at h
    have := Real.exp_le_exp.2 hB
    linarith
  · have hy : 0 < (ν x).im := hroot.2.2 x
    rw [← hGdef]
    obtain ⟨d, hd⟩ : ∃ d : RespData l, d = ⟨u, β, G, ν⟩ := ⟨_, rfl⟩
    rw [← hd] at hJ
    have hdh : d.h = β / u := by rw [hd, RespData.h]
    have hsq : √(β / u) = (√(u / β))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    have hterm : ∀ z, β * u / (ν x).im ^ 2 * ((graphDist x z / √(u / β)) ^ 120 *
        ‖G x z‖ ^ 4) ≤ 2 ^ 120 * (d.mass z * d.rho x z ^ (2 * 60) * d.D x z ^ 2) := by
      intro z
      have hz : 0 < (ν z).im := hroot.2.2 z
      have hmass : ∀ a, d.mass a = β / u * (ν a).im ^ 2 := fun a => by
        rw [RespData.mass, hdh, hd, RespData.y]
      have hC : ‖d.C x z‖ ^ 2 = β ^ 2 * (ν x).im * (ν z).im * ‖G x z‖ ^ 2 := by
        have e : d.C x z = (β : ℂ) * (√(ν x).im : ℂ) * G x z * (√(ν z).im : ℂ) := by
          rw [hd, RespData.C, Matrix.of_apply]
          simp only [RespData.y]
        rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hβ.le,
          Complex.norm_of_nonneg (Real.sqrt_nonneg _),
          Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]
        ring
      have hm : d.m = u := by rw [hd]
      have hD : d.mass z * d.D x z ^ 2 = β * u / (ν x).im ^ 2 * ‖G x z‖ ^ 4 := by
        rw [RespData.D, hC, hmass, hmass, hm]
        field_simp
      have hrho : d.rho x z = Anderson2D.torusDist x z * (√(u / β))⁻¹ := by
        rw [RespData.rho, hdh, hsq]
      have hgd : (graphDist x z : ℝ) ≤ 2 * Anderson2D.torusDist x z := by
        have : graphDist x z ≤ 2 * Anderson2D.torusDist x z := by
          unfold graphDist Anderson2D.torusDist Anderson2D.cyclicDist cyclicDist
          omega
        exact_mod_cast this
      have h1 : (graphDist x z / √(u / β)) ^ 120 ≤ 2 ^ 120 * d.rho x z ^ (2 * 60) := by
        rw [hrho, show 2 * 60 = 120 by norm_num, ← mul_pow, ← mul_assoc, div_eq_mul_inv]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact mul_le_mul_of_nonneg_right hgd (inv_nonneg.2 (Real.sqrt_nonneg _))
      have h2 : 0 ≤ β * u / (ν x).im ^ 2 * ‖G x z‖ ^ 4 :=
        mul_nonneg (div_nonneg (mul_nonneg hβ.le hu.le) (sq_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
      calc β * u / (ν x).im ^ 2 * ((graphDist x z / √(u / β)) ^ 120 * ‖G x z‖ ^ 4)
          = (graphDist x z / √(u / β)) ^ 120 * (β * u / (ν x).im ^ 2 * ‖G x z‖ ^ 4) := by ring
        _ ≤ 2 ^ 120 * d.rho x z ^ (2 * 60) * (β * u / (ν x).im ^ 2 * ‖G x z‖ ^ 4) :=
          mul_le_mul_of_nonneg_right h1 h2
        _ = 2 ^ 120 * (d.mass z * d.rho x z ^ (2 * 60) * d.D x z ^ 2) := by
          rw [← hD]
          ring
    have hsum : ∑ z, d.mass z * d.rho x z ^ (2 * 60) * d.D x z ^ 2 ≤ d.J 60 :=
      le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 60) * d.D a b ^ 2)
        (Finite.bddAbove_range _) x
    rw [Finset.mul_sum]
    calc ∑ z, β * u / (ν x).im ^ 2 * ((graphDist x z / √(u / β)) ^ 120 * ‖G x z‖ ^ 4)
        ≤ ∑ z, 2 ^ 120 * (d.mass z * d.rho x z ^ (2 * 60) * d.D x z ^ 2) :=
          Finset.sum_le_sum fun z _ => hterm z
      _ = 2 ^ 120 * ∑ z, d.mass z * d.rho x z ^ (2 * 60) * d.D x z ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 2 ^ 120 * max C60 1 :=
          mul_le_mul_of_nonneg_left ((hsum.trans hJ).trans (le_max_left _ _)) (by positivity)

/-- The leg from `t₅₀₀` to `T` gives the four conclusions of (L) [eq:lower]. -/
theorem last_leg : LastStmt := by
  intro A₀ J _ hJ
  refine ⟨A₀ + 5, fun _ => 0, fun D up hD _ a κ 𝒞 w _ _ _ _ c₀ O₀ _ _ => ?_⟩
  refine ⟨0, fun CG _ => ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y _ _ _ => ?_⟩⟩
  refine ⟨2 ^ 120 * max ((y (lastLevel + 1)).O.K 60) 1, by positivity, 1, one_pos,
    fun θ hθ _ => ⟨0, fun Cb hCb => ⟨1, one_pos, fun x hfit => ?_⟩⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, p = x (lastLevel + 1) := ⟨_, rfl⟩
  have hok : p.Ok (11 + 2 * J) D := hp ▸ hfit.1.2.1 _ le_rfl
  have hroom : 1 ≤ p.c.Clab ∧ 1 ≤ p.c.aH := hp ▸ hfit.1.room _ le_rfl
  have hO : p.O = (y (lastLevel + 1)).O := by
    rw [hp]
    exact congrArg LegCore.O (hfit.2.1 _)
  refine ⟨⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩, lastLeg_rule, fun 𝒲 _ _ cV _ =>
    ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos, fun b _ _ => ?_⟩⟩⟩
  obtain ⟨εs, hεs, Hs⟩ := natScale_sizes
  obtain ⟨εc, hεc, Hc⟩ := natCuts_exist
  refine ⟨min εs εc, lt_min hεs hεc, fun ε hε hε0 => ?_⟩
  obtain ⟨hpCD, hpε, hpc₁, -⟩ := hok.pos
  have hJ0 : 0 < J := by linarith
  have hCJ : 0 < 11 + 2 * J := by linarith
  refine ⟨min p.c₁ (min (p.ε / (11 + 2 * J)) (Real.pi / J)),
    lt_min hpc₁ (lt_min (div_pos hpε hCJ) (div_pos Real.pi_pos hJ0)),
    fun cs hcs hcs0 => ⟨p.AF0, fun AF hAF => ⟨p.N0 AF, fun N0 hN0 η hη => ?_⟩⟩⟩
  have hcs1 : cs ≤ p.c₁ := hcs0.trans (min_le_left _ _)
  have hcs2 : cs * (11 + 2 * J) ≤ p.ε :=
    (le_div_iff₀ hCJ).1 (hcs0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcs3 : J * cs ≤ Real.pi := by
    have := (le_div_iff₀ hJ0).1 (hcs0.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hOC : 0 < p.O.C := hok.out.entry
  obtain ⟨u₀, hu₀⟩ := lastLeg_large (CD := p.CD) (11 + 2 * J) hcs hpε hOC hCb hθ hη
  refine ⟨1 / 2, u₀, by norm_num, fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  obtain ⟨hu1, hT5, hlogu, hbig, hsqrt, hent, hbiT⟩ := hu₀ H.u hu
  have hT : H.T = cs * H.u := hH.time
  rw [← hT] at hT5 hlogu hbig hent hbiT
  have hT0 : 0 < H.T := by linarith
  have hu0 : 0 < H.u := by linarith
  have hM : 0 < H.M := by linarith [hH.mass_gt]
  have hvr := volume_rows_of_host hcs3 le_rfl hu1 hT5 (lastLeg_log hT5) hH
  -- the grid and the node of the start
  obtain ⟨Ng, xg, hg⟩ := hQ.grid
  have hnd : ∀ k ≤ lastLevel + 1, Q.nd 0 ≤ Q.nd k := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hk => (ih (by omega)).trans (hQ.nodes.2.1 k (by omega)).le
  obtain ⟨k₀, hk₀⟩ : ∃ k, k = Q.nd (lastLevel + 1) := ⟨_, rfl⟩
  have hn₀ : Q.n₀ ≤ k₀ := hk₀ ▸ hQ.nodes.1.le.trans (hnd _ le_rfl)
  have hk₀n : k₀ ≤ n := hk₀ ▸ hQ.nodes.2.2.1.le
  have hmono : ∀ {i j : ℕ}, i ≤ j → physTime Q.g H.h i ≤ physTime Q.g H.h j := by
    intro i j hij
    have h1 : gridTime Q.g i ≤ gridTime Q.g j :=
      Q.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
    unfold physTime
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = physTime Q.g H.h k₀ := ⟨_, rfl⟩
  have hrτ : r = Q.τ lastLevel := by
    rw [hr, hk₀]
    exact hQ.times.2.2.2 lastLevel (by unfold lastLevel numLate; omega) le_rfl
  have hr60 : 60 * Real.log H.u ≤ r := by
    rw [← hQ.times.1, hr, hk₀]
    exact hmono (hnd _ le_rfl)
  have hr0 : 0 ≤ r := le_trans (mul_nonneg (by norm_num) (Real.log_nonneg hu1)) hr60
  have hrT : r ≤ H.T := by
    rw [hr, ← hg.last]
    exact hmono hk₀n
  have htk : gridTime Q.g k₀ = r - 2 * Real.log H.h := by
    rw [hr]
    unfold physTime
    ring
  have htn : gridTime Q.g n = H.T - 2 * Real.log H.h := by
    rw [← hg.last]
    unfold physTime
    ring
  have hss := hg.scale.mono hε (hε0.trans (min_le_left _ _)) hT0.le
  have hsc := hg.scale.mono hε (hε0.trans (min_le_right _ _)) hT0.le
  obtain ⟨-, hTp, htime, hrange, -, hside, -⟩ := Hs l H.u H.h (4 - H.d) H.T r hss hr0 hrT
  obtain ⟨cut, hcut, hgrid⟩ := Hc l H.u H.h (4 - H.d) H.T r hsc hr0 hrT
  have hGs : ∀ j, ∃ G : CellGrid l, j ≤ n - k₀ →
      G.Comparable (1 / 2) 2 (ellAt H.u (gridTime Q.g (k₀ + j))) ∧
        ∀ I, Probe.cellSet G I ∈ cutRects (l := l) cut := by
    intro j
    by_cases hj : j ≤ n - k₀
    · have h1 : r ≤ physTime Q.g H.h (k₀ + j) := hr ▸ hmono (Nat.le_add_right _ _)
      have h2 : physTime Q.g H.h (k₀ + j) ≤ H.T := hg.last ▸ hmono (by omega)
      obtain ⟨G, g1, g2⟩ := hgrid _ h1 h2
      have e : physTime Q.g H.h (k₀ + j) - 2 * Real.log H.h = gridTime Q.g (k₀ + j) := by
        unfold physTime
        ring
      rw [e] at g1
      exact ⟨G, fun _ => ⟨g1, g2⟩⟩
    · exact ⟨Q.G (lastLevel + 1), fun h => absurd h hj⟩
  choose Gs hGs using hGs
  -- the entry scale of the start
  obtain ⟨bi, hbi⟩ : ∃ bi, bi = (stageOf w x CG θ Cb 𝒲 cV CL C4).b H.u Q.τ (lastLevel + 1) :=
    ⟨_, rfl⟩
  have hbiv : bi = Cb * (1 + θ * (levelSlope H.u lastLevel * Q.τ lastLevel)) := by
    obtain ⟨q, hq⟩ : ∃ q, lastLevel + 1 = q + 2 :=
      ⟨lastLevel - 1, by unfold lastLevel numLate; omega⟩
    have hq' : q + 1 = lastLevel := by omega
    rw [hbi, hq]
    simp only [StageConst.b, stageOf, hq']
    ring
  obtain ⟨hs0, hs1⟩ := lastLeg_slope hu1 hQ.times.2.2.1
  have hbi0 : 0 ≤ bi := by
    rw [hbiv]
    exact mul_nonneg hCb (add_nonneg zero_le_one (mul_nonneg hθ.le hs0))
  have hbiu : bi ≤ p.ε * H.T := by
    rw [hbiv]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hCb) hbiT
    exact (add_le_add_iff_left 1).2 (mul_le_mul_of_nonneg_left hs1 hθ.le)
  have hbiC : p.O.C * (1 + bi) ≤ η * H.T / 3 := by
    have h1 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg (mul_nonneg hOC.le hCb) hθ.le)
    have e : p.O.C * (1 + bi) = p.O.C * (1 + Cb) +
        p.O.C * Cb * θ * (levelSlope H.u lastLevel * Q.τ lastLevel) := by
      rw [hbiv]
      ring
    rw [e]
    linarith
  -- the leg
  have hreal : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
  obtain ⟨A, hAdef⟩ : ∃ A : Set (GridSpace (Site l) n Ωs), A = {ω |
      StartState p.c p.k p.Ck bi p.e Q.m₀ (Q.G (lastLevel + 1)) (Anderson2D.hopping l) (4 - H.d)
        (1 / H.u) (gridTime Q.g k₀) (nativeX Q.g (1 / H.u) Q.n₀ k₀ ω)} := ⟨_, rfl⟩
  let L : Leg l n Ωs :=
    { E := 4 - H.d, γ := 1 / H.u, gp := p.S.gp, g := Q.g, x := xg, k₀ := k₀,
      z₀ := nativeX Q.g (1 / H.u) Q.n₀ k₀, H0 := fun _ => Anderson2D.hopping l,
      nT := n - k₀, Ng := Ng, p := pVol l, bi := bi, bs := 0, ei := p.e, m₀ := Q.m₀,
      part := Q.G (lastLevel + 1), Gs := Gs, cut := cut, lab := id, Hev := Set.univ, A := A }
  have huS : L.uSize = H.u := one_div_one_div H.u
  have ht : ∀ j, L.t j = gridTime Q.g (k₀ + j) := fun j => rfl
  have hnT : k₀ + (n - k₀) = n := by omega
  have ht0 : L.t 0 = r - 2 * Real.log H.h := htk
  have htT : L.t (n - k₀) = H.T - 2 * Real.log H.h := by rw [ht, hnT, htn]
  have hel : L.el (n - k₀) = H.T - r := by
    rw [Leg.el, ht0, htT]
    ring
  have hp1 : 5 ≤ pVol l := hT5.trans hTp
  have hp0 : 0 ≤ pVol l := by linarith
  have hClab : pVol l ≤ p.c.Clab * pVol l := le_mul_of_one_le_left hp0 hroom.1
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have h8T : 8 * H.T ≤ pVol l := by
    have h1 : Real.exp (4 * H.T) ≤ l :=
      hg.scale.side.1.trans (mul_le_of_le_one_left hlpos.le hg.scale.base.mesh.2)
    have h2 := (Real.le_log_iff_exp_le hlpos).2 h1
    have e : pVol l = 1 + 2 * Real.log l := by
      rw [pVol, Real.log_pow]
      norm_num
    linarith
  have hεp : p.ε * H.T ≤ p.ε * pVol l := mul_le_mul_of_nonneg_left hTp hpε.le
  have hadm : L.Adm p.c p.ε (p.N0 AF) AF D := by
    refine
      { grid := ?_, energy := ?_, base := ⟨measurable_const, fun _ => hreal⟩, norm := ?_,
        one_le_p := ?_, p_le := le_rfl, p_small := ?_, log_small := ?_, nodes := ?_, len := ?_,
        range := ?_, time := ?_, side := ?_, labels := ?_, cuts := ?_, bi_small := ?_,
        bs_small := ?_, ei_small := ?_, cells := ?_, rects := ?_, meas_z := ?_, meas_A := ?_,
        meas_H := MeasurableSet.univ }
    · obtain ⟨s1, s2, s3, s4, s5⟩ := hg.sizes
      exact ⟨s1, s2, s3, hN0.trans s4, s5⟩
    · exact abs_le.2 ⟨by change -4 ≤ 4 - H.d; linarith [hH.gap_le],
        by change 4 - H.d ≤ 4; linarith [hH.gap_nonneg]⟩
    · intro _
      refine ⟨hreal, fun v => (Stage.BorelJoinStep_hopping (l := l) v).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ?_ 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
      have h2 : (2 : ℝ) ≤ l := by
        obtain ⟨k, hk⟩ := hH.even
        have : l ≠ 0 := NeZero.ne l
        exact_mod_cast (by omega : 2 ≤ l)
      have h4 : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      refine h4.trans ?_
      have := Real.rpow_le_rpow_of_exponent_le (x := (l : ℝ) ^ 2) (by linarith) hroom.2
      rwa [Real.rpow_one] at this
    · change 1 ≤ pVol l
      linarith
    · change pVol l ≤ p.ε * L.uSize
      rw [huS]
      refine hvr.volume_le.trans ?_
      have := mul_le_mul_of_nonneg_right hcs2 hu0.le
      rw [hT]
      calc (11 + 2 * J) * (cs * H.u) = cs * (11 + 2 * J) * H.u := by ring
        _ ≤ p.ε * H.u := this
    · change Real.log L.uSize ≤ p.ε * pVol l
      rw [huS]
      exact hlogu.trans hεp
    · change k₀ + (n - k₀) ≤ n
      omega
    · change L.el (n - k₀) ≤ pVol l
      rw [hel]
      linarith
    · change ellAt L.uSize (L.t (n - k₀)) ≤ l
      rw [huS, htT]
      exact hrange
    · change gridTime Q.g n ≤ pVol l
      rw [htn]
      exact htime
    · change Real.log (2 + l / ellAt L.uSize (L.t 0)) ≤ p.c.Clab * pVol l
      rw [huS, ht0]
      exact hside.trans (h8T.trans hClab)
    · change ((Finset.univ.image (id : Site l → Site l)).card : ℝ) ≤
        Real.exp (p.c.Clab * pVol l)
      rw [Finset.image_id, Finset.card_univ, Fintype.card_prod, ZMod.card]
      have h1 : ((l * l : ℕ) : ℝ) = Real.exp (Real.log ((l : ℝ) ^ 2)) := by
        rw [Real.exp_log (pow_pos hlpos 2), Nat.cast_mul, sq]
      rw [h1]
      refine Real.exp_le_exp.2 (le_trans ?_ hClab)
      rw [pVol]
      linarith
    · change (cut.card : ℝ) ≤ Real.exp (p.c.Clab * pVol l)
      exact hcut.trans (Real.exp_le_exp.2 (h8T.trans hClab))
    · exact ⟨hbi0, hbiu.trans hεp⟩
    · exact ⟨le_rfl, mul_nonneg hpε.le hp0⟩
    · exact ⟨hok.emp.1.le, hok.emp.2.trans (by linarith)⟩
    · intro j hj
      change (Gs j).Comparable (1 / 2) 2 (ellAt L.uSize (L.t j))
      rw [huS, ht]
      exact (hGs j hj).1
    · intro j hj
      exact (hGs j hj).2
    · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
      change Measurable (nativeX Q.g (1 / H.u) Q.n₀ k₀ :
        GridSpace (Site l) n Ωs → Site l → ℝ)
      exact Measurable.of_eval fun z =>
        ((measurable_pi_apply z).comp
          (Stage.stp_gridX_measurable Q.g (1 / H.u) (le_refl k₀))).sub
          ((measurable_pi_apply z).comp (Stage.stp_gridX_measurable Q.g (1 / H.u) hn₀))
    · change MeasurableSet[gridPast k₀] A
      rw [hAdef]
      exact lastLeg_meas_start Q.g hu0 _ hn₀ hreal _ _ _ _ _ _ _
  have hrest : L.FromRest r (-(2 * Real.log H.h)) := by
    refine
      { volume := rfl, lab := rfl, bs := rfl, sure := rfl, clock := ⟨?_, ?_⟩, late := ?_ }
    · have := Real.log_nonpos hg.scale.base.mesh.1.le hg.scale.base.mesh.2
      linarith
    · rw [ht0]
      ring
    · rw [huS]
      exact hr60
  -- the failure of the conclusions at `T` is a failure of the leg
  have hsub : Q.Reach (stageOf w x CG θ Cb 𝒲 cV CL C4) H (lastLevel + 1) ∩
      {ω | ¬ LowerGood H.M H.u (4 - H.d) (termVar H.M H.T)
        (2 ^ 120 * max ((y (lastLevel + 1)).O.K 60) 1) (Real.exp (η * H.T))
        fun z => √H.M * (nodePt Q.g H.u Q.n₀ n ω).1 z} ⊆
      L.A ∩ {ω | ∃ j ≤ L.nT, ¬ RespGood p.c p.O p.S (1 / 8) p.Ch p.CD p.eM L ω j} := by
    rintro ω ⟨hreach, hbad⟩
    have hst := (hreach (lastLevel + 1) le_rfl).start.state
    have hop : Q.op (stageOf w x CG θ Cb 𝒲 cV CL C4) H (lastLevel + 1) ω =
        Anderson2D.hopping l := by
      unfold AsmPath.op AsmPath.left
      rw [ite_eq_right (Nat.not_succ_le_self lastLevel)]
      simp only [tileOp, Finset.sum_empty, sub_zero]
    have hωA : ω ∈ A := by
      rw [hop, ← hbi, ← hk₀] at hst
      simp only [stageOf, ← hp, nodePt] at hst
      rw [hAdef]
      exact hst
    refine ⟨hωA, n - k₀, le_rfl, fun hgood => hbad ?_⟩
    have hal := hgood.good.alive
    have hXn : (L.st ω (n - k₀)).2 = nativeX Q.g (1 / H.u) Q.n₀ n ω := by
      have h := nativeX_state L (n₀ := Q.n₀) (j := n - k₀) hnT.le rfl hal
      rwa [show L.k₀ + (n - k₀) = n from hnT] at h
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = nativeX Q.g (1 / H.u) Q.n₀ n ω := ⟨_, rfl⟩
    have hpt : ((L.st ω (n - k₀)).2, L.t (n - k₀)) = (Z, H.T - 2 * Real.log H.h) := by
      rw [hXn, htT, hZ]
    have hroot : (Z, H.T - 2 * Real.log H.h) ∈
        rootDomain' (Anderson2D.hopping l) (4 - H.d) (1 / H.u) := hpt ▸ hgood.good.root
    obtain ⟨ν, q, hν⟩ := hroot
    have hrf := (rootField_eq' hreal hν (one_div_pos.2 hu0)).2
    have hβ := lastLeg_width H hu0 hM hT0
    have hham := lastLeg_ham hM Z
    have hpos : IsPositiveRoot (hamiltonian H.M fun z => √H.M * Z z) (4 - H.d)
        (termVar H.M H.T) ν := by
      rw [hham, ← hβ]
      exact hν.1
    obtain ⟨Gm, hGm⟩ : ∃ Gm, Gm = (fieldPencil (hamiltonian H.M fun z => √H.M * Z z) (4 - H.d)
        (termVar H.M H.T) ν)⁻¹ := ⟨_, rfl⟩
    have hdat : L.dat ω (n - k₀) = ⟨H.u, termVar H.M H.T, Gm, ν⟩ := by
      have e : L.dat ω (n - k₀) = stateData' (Anderson2D.hopping l) (4 - H.d) (1 / H.u)
          (Z, H.T - 2 * Real.log H.h) := by
        rw [Run.dat, hpt]
      rw [e]
      simp only [stateData', stateG', hrf, hβ, one_div_one_div]
      rw [hGm, hham]
    have hgap := (hgood.gap hok.gap rfl).1
    rw [hdat] at hgap
    have hJm := hgood.good.moments 60 hok.low.orders.2.1
    rw [hdat] at hJm
    have hβ0 : 0 < termVar H.M H.T := by
      unfold termVar
      have := Real.one_lt_exp_iff.2 hT0
      exact one_div_pos.2 (mul_pos hM (by linarith))
    have hV : (fun z => √H.M * (nodePt Q.g H.u Q.n₀ n ω).1 z) = fun z => √H.M * Z z := by
      rw [hZ, nodePt]
    rw [hV, ← hO]
    refine lastLeg_lower hu0 hβ0 hGm hpos hgap
      (B := p.O.C * (1 + bi) + p.CD * (√((1 + L.el (n - k₀)) * pVol l / H.u) +
        (1 + L.el (n - k₀)) / √H.u)) (fun z => ?_) ?_ hJm
    · have h := hgood.entry z z
      rw [hdat, huS] at h
      exact h
    · rw [hel]
      exact lastLeg_entry hpCD hu0 hT (by linarith) (by linarith) hvr.volume_le
        hp0 hη hbig hsqrt hbiC
  refine (measure_mono hsub).trans ?_
  have := Q.prob
  have : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) Q.P) := by
    unfold gridMeasure
    infer_instance
  rcases Set.eq_empty_or_nonempty L.A with hA0 | hne
  · rw [hA0, Set.empty_inter, measure_empty]
    exact zero_le
  have hstarts : L.Starts p.c p.k p.Ck := by
    refine ⟨hne, fun ω hω => ?_⟩
    have h : ω ∈ A := hω
    rw [hAdef] at h
    exact h
  have h1 : cs * L.uSize ≤ pVol l := by
    rw [huS, ← hT]
    exact hTp
  have h2 : pVol l ≤ (11 + 2 * J) * (cs * L.uSize) := by
    rw [huS, ← hT]
    exact hvr.volume_le
  have hlaw := hok.law AF hAF cs hcs hcs1 l n Ωs Q.P L r (-(2 * Real.log H.h)) rfl hadm hrest
    hstarts h1 h2
  refine hlaw.trans ((mul_le_of_le_one_right' prob_le_one).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))))
  rw [huS, ← hT]
  exact mul_le_mul_of_nonneg_right hD hT0.le

end AndersonEdge
