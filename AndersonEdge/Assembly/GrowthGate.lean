module

public import AndersonEdge.Assembly.GrowthPath
public import AndersonEdge.Assembly.Change
public import AndersonEdge.Assembly.Legs
public import AndersonEdge.Growth.Volume

/-!
# The bound with one power on the path

§38 [sec:growth] at the selected sites, for every late leg: Lemma 26 [lem:volume] applied to the
evolution of the path and to the candidates of the tested components.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.TwoGauss AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- Finitely many constants have a common bound. -/
theorem common_bound (f : ℕ → ℝ) (N : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ m ≤ N, f m ≤ B := by
  induction N with
  | zero => exact ⟨max 1 (f 0), le_max_left _ _, fun m hm => by
      rw [Nat.le_zero.1 hm]; exact le_max_right _ _⟩
  | succ N ih =>
    obtain ⟨B, h1, h2⟩ := ih
    refine ⟨max B (f (N + 1)), h1.trans (le_max_left _ _), fun m hm => ?_⟩
    rcases Nat.le_succ_iff.1 hm with h | h
    · exact (h2 m h).trans (le_max_left _ _)
    · rw [h]; exact le_max_right _ _

/-- The low orders `0` and `60` belong to every leg. -/
theorem legs_low {up : ℕ → ℕ} {R : LegRule} {J D : ℝ} {x : ℕ → LegPar} (hx : LegsOk up R J D x) :
    ∀ m ≤ lastLevel + 1, 0 ∈ (x m).c.low ∧ 60 ∈ (x m).c.low := by
  intro m hm
  rw [hx.lists m hm]
  exact ⟨(lowOrders_ok _).1, (lowOrders_ok _).2.1⟩

/-- The tested parts are good for a given event of the selected sites, §36 [sec:centers] and §43.4
[sub:joint-4]: the growth gate uses one event for the sites and for the returns. -/
theorem good_of_centers {a b κ : ℝ} {𝒞 : SiteFam} (A₀ : ℝ) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt]
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (ε N0 AF D : ℝ), u₀ ≤ H.u → 1 ≤ H.T → H.T ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      ∀ St : Set (GridSpace (Site l) n Ωs), Q.Centers K H A₀ κ 𝒞 St →
      ∀ (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (r : ℕ), numOrd < r → r ≤ lastLevel →
      ∀ (S : Finset (TileIndex kt kt)), ∀ ω ∈ St ∩ Q.Reach K H r ∩ (⋂ r, 𝒩 r) ∩
        Q.Forest K H 𝒩 a b (forestRate A₀), Q.Tested K H r S ω → Q.Good H κ 𝒞 S ω := by
  obtain ⟨u₀, hu₀, h₀⟩ := AsmPath.component_size (forestRate A₀ / min a b)
  refine ⟨u₀, hu₀, fun H K l kt n _ _ Ωs _ Q ε N0 AF D hu hT hTu hQ => ?_⟩
  intro St hSt 𝒩 r hr hr' S ω hω hS
  have hL := AsmPath.lateComponent hQ hT hTu hr hr' hω.1.1.2 hω.1.2 hω.2 hS
  obtain ⟨h1, h2⟩ := h₀ H.u H.T hu (by linarith) hTu
  have hu0 : 0 < H.u := one_pos.trans_le (hu₀.trans hu)
  have h3 : 0 ≤ failSum (schedLevels H.u Q.τ) Q.ds (Q.B ω) r S := by
    unfold failSum
    refine Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) ?_
    have h4 : 0 ≤ levelScale H.u m := by
      have h7 : 0 < scaleD H.u := by unfold scaleD; exact Real.rpow_pos_of_pos hu0 _
      unfold levelScale lateScale ordScale
      split_ifs
      · exact (Real.rpow_pos_of_pos h7 _).le
      · exact (mul_pos (Real.rpow_pos_of_pos h7 _) (Real.rpow_pos_of_pos h7 _)).le
    have h5 : 0 ≤ Q.τ m := h4.trans (hL.times m).1
    exact div_nonneg (sq_nonneg _) (Real.log_nonneg (by
      change (1 : ℝ) ≤ 2 + Q.τ m; linarith))
  have h6 := hL.bounds.total
  exact hSt.good ω hω.1.1.1 S (hL.bounds.size.trans h1) (by linarith)
    (AsmPath.charge_pos_of_tested hS)

section Path

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}

/-- A leg of the path with its conclusions at all nodes is a leg with the guards of Lemma 26
[lem:volume]. The constant `C_V` is that of `guard_of_good`. -/
theorem legRun_of_good : ∃ CV : ℝ, 0 < CV ∧ ∀ (l kt n : ℕ) [NeZero l] [NeZero kt]
    (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst)
    (H : HostPar) (y : ℕ → LegCore) (x : LegPar) (m : ℕ) (CJ D KV KJ Ce CG Cb ε' N' AF : ℝ)
    (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs), x.toLegCore = y m → x.Ok CJ D →
    0 ∈ x.c.low ∧ 60 ∈ x.c.low → Q.LegIn K H x ε' N' AF D m L → CV * x.O.mhi ≤ KV → x.O.K 0 ≤ KJ →
    x.O.K 60 ≤ KJ → x.O.C + 1 ≤ Ce →
    (∀ j ≤ L.nT, RespGood x.c x.O x.S (1 / 8) x.Ch x.CD x.eM L ω j) →
      Q.LegRun K H (growthPar y KV KJ Ce CG Cb CJ) m L ω := by
  obtain ⟨CV, hCV, h⟩ := guard_of_good
  refine ⟨CV, hCV, fun l kt n _ _ Ωs _ Q K H y x m CJ D KV KJ Ce CG Cb ε' N' AF L ω hxy hx hlow hL
    h1
    h2 h3 h4 hG => ⟨hL.leg, hL.adm.nodes, fun j hj => (hG j hj).good.alive,
      fun j hj => (hG j hj).good.root, fun j hj => ?_⟩⟩
  have h5 := h l n Ωs x.c x.O x.S x.Ch x.CD x.eM ε' N' AF D KV KJ Ce L ω j 60 hL.adm hj hx.out
    hx.gap
    hlow.1 hlow.2 hx.pos.1.le hL.dev hL.small h1 h2 h3 h4 (hG j hj)
  have e1 : (growthPar y KV KJ Ce CG Cb CJ).c m = x.c := by rw [hxy]; rfl
  have e2 : (growthPar y KV KJ Ce CG Cb CJ).S m = x.S := by rw [hxy]; rfl
  rw [e1, e2]
  exact h5

/-- The entries at an observation: the guard of the leg and the entry scale at its start give
`‖ν‖ + 1/y ≤ e^{C_e(3 + C_b)(1 + r)}` at the elapsed time `r`. -/
theorem obs_entry {E : EvoPar} {m : ℕ} {L : Leg l n Ωs} {ω : GridSpace (Site l) n Ωs}
    (hL : Q.LegRun K H E m L ω) (hCe : 0 ≤ E.Ce) (hCb : 0 ≤ E.Cb) (hu : 1 ≤ H.u)
    (h0 : 0 ≤ Q.t H m) (hb : K.b H.u Q.τ m ≤ E.Cb * (1 + Q.t H m)) {j : ℕ} (hj : j ≤ L.nT) (x :
      Site l) :
    ‖(L.dat ω j).ν x‖ + 1 / (L.dat ω j).y x ≤
      Real.exp (E.Ce * (3 + E.Cb) * (1 + physTime Q.g H.h (Q.nd m + j))) := by
  obtain ⟨h1, h2⟩ := state_root (hL.root j hj)
  have h3 : (L.dat ω j).ν x = (L.dat ω j).G x x := h1 x
  have h4 : 0 < (L.dat ω j).y x := h2 x
  have h5 := (hL.guard j hj).entry x x
  have hmono : ∀ i j, i ≤ j → L.t i ≤ L.t j := fun i j hij => by
    unfold Run.t gridTime
    exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (by omega))
  have ht : L.t j = gridTime Q.g (Q.nd m + j) := by rw [Run.t, hL.leg.nodes.1, hL.leg.nodes.2.1]
  have ht0 : L.t 0 = gridTime Q.g (Q.nd m) := by
    rw [Run.t, hL.leg.nodes.1, hL.leg.nodes.2.1, Nat.add_zero]
  have hel : L.el j = physTime Q.g H.h (Q.nd m + j) - Q.t H m := by
    rw [Leg.el, ht, ht0]; unfold AsmPath.t physTime; ring
  have hel0 : 0 ≤ L.el j := sub_nonneg.2 (hmono 0 j (Nat.zero_le _))
  obtain ⟨r, hr⟩ : ∃ r, r = physTime Q.g H.h (Q.nd m + j) := ⟨_, rfl⟩
  rw [← hr] at hel ⊢
  have h6 : L.bi ≤ E.Cb * (1 + r) := by
    rw [hL.leg.scales.1]
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hCb)
  have h7 : √(1 + L.el j) ≤ 1 + r :=
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩ : √(1 + L.el j) ≤ 1 + L.el j).trans (by
      linarith)
  have h8 : (1 + L.el j) / √L.uSize ≤ 1 + r := by
    rw [leg_size hL.leg]
    exact (div_le_self (by linarith) (Real.one_le_sqrt.2 hu)).trans (by linarith)
  have h9 : Real.log (2 + (‖(L.dat ω j).G x x‖ + 1 / (L.dat ω j).y x)) ≤
      E.Ce * (3 + E.Cb) * (1 + r) := by
    refine h5.trans ?_
    calc _ ≤ E.Ce * ((3 + E.Cb) * (1 + r)) := mul_le_mul_of_nonneg_left (by linarith) hCe
      _ = _ := by ring
  have h10 : 0 ≤ ‖(L.dat ω j).G x x‖ + 1 / (L.dat ω j).y x := by positivity
  rw [h3]
  calc _ ≤ 2 + (‖(L.dat ω j).G x x‖ + 1 / (L.dat ω j).y x) := by linarith
    _ = Real.exp (Real.log (2 + (‖(L.dat ω j).G x x‖ + 1 / (L.dat ω j).y x))) :=
        (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.2 h9

/-- **(38.2) [eq:D11] at the end of the leg before the round `r`** is the conclusion of Lemma 26
[lem:volume] at the last interval, for every set of labels of a component. -/
theorem budget_of_volume {C₀ R : ℝ} {jI jT : ℕ} {ob : ℕ → ℕ} (hob : Q.ObsGrid H C₀ R jI jT ob) {r :
  ℕ}
    (hr : 2 ≤ r) (hr' : r ≤ lastLevel) {E : EvoPar} {L : ℕ → Leg l n Ωs}
    {ω : GridSpace (Site l) n Ωs} (hL : ∀ m ≤ r, Q.LegRun K H E m (L m) ω) {κ C₁ Cs : ℝ}
    {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) {S : Finset (TileIndex kt kt)} (hu : (listCut H.u : ℝ) ≤ H.u)
    (hV : VolumeGood Cs H.u (Q.evo H jI jT (jT + r - 1) ob L)
      (Q.cand H κ C₁ jI jT (jT + r - 1) m hm S) (jT + r - 1) ω) {n' : ℕ}
    (f : Fin n' ↪ Fin (Q.Y.num S)) :
    CenteredBudget (listCut H.u) (Matrix.of fun i j =>
        (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G (Q.Y.site S ω (f i))
          (Q.Y.site S ω (f j))) (fun i => Q.Y.wt S ω (f i)) (Q.gRe H) (volCost H.u) := by
  obtain ⟨h1, h2, -⟩ := hob.times.insert
  have h3 := hV.budget n' f (min (listCut H.u) n') (min_le_right _ _)
    ((Nat.cast_le.2 (min_le_left _ _)).trans hu)
  have hk : jT + r - 1 - 1 < jT + r - 1 := by omega
  have hx : (Q.cand H κ C₁ jI jT (jT + r - 1) m hm S).x (jT + r - 1 - 1) ω = Q.Y.site S ω := by
    change (if jT + r - 1 - 1 < jI then Q.Y.nom S else Q.Y.site S ω) = _
    rw [ite_eq_right (by omega)]
  have hst : obsStage jI jT (jT + r - 1 - 1) = r := by unfold obsStage; split_ifs <;> omega
  have hend : ob (jT + r - 1 - 1 + 1) = Q.nd (r + 1) := by
    have h4 := hob.sched (r - 1) (by omega)
    rw [show jT + r - 1 - 1 + 1 = jT + (r - 1) by omega, h4, show r - 1 + 2 = r + 1 by omega]
  have hop : Q.op K H r ω = tileOp (Q.R 1 ω) (Q.out K H ω (r - 1)) := by
    unfold AsmPath.op AsmPath.left
    rw [ite_eq_left hr', min_eq_right (by omega)]
  rw [hx, (evo_states hob (by omega) hr' hL hk).2, hst, hend, hop] at h3
  exact budget_all h3

end Path

set_option maxHeartbeats 1000000 in
/-- **(38.2) [eq:D11] at the end of every late leg**, with one scalar for each path of size `u²`:
Lemma 26 [lem:volume] for the evolution of the path through the round, with the candidates indexed
by the family of (31.10) [eq:R10]. The guards are the conclusions of the legs, the kernels at the
observations come from the native event, and the changes at `i` and at the levels from
`pair_on_path` and the returns on the path (§42). -/
theorem growth_gate : ∃ C : ℝ → ℝ, GateStmt (GrowthClaim C) := by
  classical
  refine ⟨fun _ => 2, fun A₀ J => ((pair_on_path A₀ J).and (returns_on_path A₀ J)).use (A₀ + 9) ?_⟩
  rintro hA hJ a κ 𝒞 w D up R₀ CG₀ y ha hκ h𝒞 hw hD0 - - hy ⟨⟨C, hC, hpair⟩, hret⟩
  -- the constants of the legs before the errors
  obtain ⟨x₁, hx₁⟩ := hy 1 one_pos
  obtain ⟨CV, hCV, hrun⟩ := legRun_of_good
  obtain ⟨KV, hKV1, hKV⟩ := common_bound (fun m => CV * (y m).O.mhi) (lastLevel + 1)
  obtain ⟨KJ, hKJ1, hKJ⟩ := common_bound (fun m => max ((y m).O.K 0) ((y m).O.K 60)) (lastLevel + 1)
  obtain ⟨Ce, hCe1, hCe⟩ := common_bound (fun m => (y m).O.C + 1) (lastLevel + 1)
  obtain ⟨CF, hCF, hfam⟩ := family_card (forestRate A₀) (by unfold forestRate; linarith)
  have hΓ : 0 < forestRate A₀ := by unfold forestRate; linarith
  have hB₀ := hw.1
  -- the kernels, for every constant of the entries
  choose κ' CG u₁ hκ' hCG hker using fun Cb : ℝ => path_kernel κ (Ce * (3 + 2 * max Cb 0)) hκ.le
    (mul_nonneg (by linarith) (by linarith [le_max_right Cb 0]))
  let E : ℝ → EvoPar := fun Cb => growthPar y KV KJ Ce (CG Cb) (2 * max Cb 0) (11 + 2 * J)
  have hE : ∀ Cb, (E Cb).Ok := by
    intro Cb
    have h0 : 0 ≤ 2 * max Cb 0 := by linarith [le_max_right Cb 0]
    refine ⟨fun m hm => ?_, ⟨hKV1, hKJ1, by change 4 ≤ 60; norm_num⟩,
      ⟨by change 0 ≤ Ce; linarith, by change 0 ≤ CG Cb; linarith [hCG Cb], h0⟩,
      by change 1 ≤ 11 + 2 * J; linarith⟩
    have h1 := hx₁.1.2.1 m hm
    have h2 := h1.low
    have h3 := h1.stop.2.2.1
    rw [hx₁.2.1 m] at h2 h3
    exact ⟨h2, h3⟩
  -- Lemma 26
  choose R C₀ Cs ε cmax hR hC₀ hCs hε hcmax hvol using fun Cb : ℝ =>
    volume_growth (E Cb) (hE Cb) (A₀ + 4) CF (κ + 8) (max w.B₀ (2 * max Cb 0)) (by linarith) hCF
      (by linarith) (le_max_of_le_left hB₀)
  choose u₂ hu₂ hvol using hvol
  choose AF0 hvol using fun Cb cst CA h1 h2 h3 => hvol Cb cst CA h1 h2 h3 D (by linarith)
  choose N0 hvol using hvol
  let CA : ℝ → ℝ := fun b => max (forestRate A₀ / min a b) 1
  have hCA : ∀ b, 0 ≤ CA b := fun b => zero_le_one.trans (le_max_right _ _)
  have hlegs := legs_on_path A₀ J κ 𝒞 w a D up R₀ CG₀ hJ (by linarith) ha hκ hw y hy
    (fun K => ε K.Cb) (fun K => hε K.Cb)
    (fun K b c => if h : 0 < c ∧ c ≤ cmax K.Cb then AF0 K.Cb c (CA b) h.1 h.2 (hCA b) else 0)
    (fun K b c AF => if h : ∃ h : 0 < c ∧ c ≤ cmax K.Cb, AF0 K.Cb c (CA b) h.1 h.2 (hCA b) ≤ AF then
      N0 K.Cb c (CA b) h.1.1 h.1.2 (hCA b) AF h.2 else 0)
  refine (hlegs.and (hpair.and hret)).imp_late 0 fun Cb hCb => ⟨ε Cb, hε Cb, fun x hx b hb =>
    ⟨min (cmax Cb) (1 / (11 + 2 * J)), lt_min (hcmax Cb) (by positivity), fun cs hcs hcs' => ?_⟩⟩
  have hcm : cs ≤ cmax Cb := hcs'.trans (min_le_left _ _)
  have hcJ : (11 + 2 * J) * cs ≤ 1 := by
    have := hcs'.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at this
  have hCb' : max Cb 0 = Cb := max_eq_left hCb
  -- the thresholds
  obtain ⟨v₁, -, hgood⟩ := good_of_centers (a := a) (b := b) (κ := κ) (𝒞 := 𝒞) A₀
  obtain ⟨v₂, -, hins⟩ := insStep_of_jump (C Cb) (κ + 8) (by linarith [hC Cb])
  obtain ⟨v₃, -, hsite⟩ := pair_sites (C Cb) (by linarith [hC Cb])
  obtain ⟨v₄, hv₄, hsz⟩ := growth_sizes w.Ct (CA b) cs hcs
  obtain ⟨v₅, hnat⟩ := natEvent_prob (κ' Cb) (A₀ + 6) (hκ' Cb) (by linarith)
  obtain ⟨v₆, -, hobs⟩ := obs_on_grid (C₀ Cb) (R Cb) (hR Cb) (hC₀ Cb)
  obtain ⟨v₇, -, hsteps⟩ := obsTimes_steps (C₀ Cb) (R Cb) (hR Cb) (hC₀ Cb)
  obtain ⟨v₈, -, hent⟩ := stage_entry
  obtain ⟨v₉, -, hcov⟩ := coverCounts_of_late (Cw := κ) (C₀ := C₀ Cb) (R := R Cb) ha hb hΓ
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop v₁).and
    ((Filter.eventually_ge_atTop v₂).and ((Filter.eventually_ge_atTop v₃).and
    ((Filter.eventually_ge_atTop v₄).and ((Filter.eventually_ge_atTop v₅).and
    ((Filter.eventually_ge_atTop v₆).and ((Filter.eventually_ge_atTop v₇).and
    ((Filter.eventually_ge_atTop v₈).and ((Filter.eventually_ge_atTop v₉).and
    ((Filter.eventually_ge_atTop (u₁ Cb)).and
    ((Filter.eventually_ge_atTop (u₂ Cb cs (CA b) hcs hcm (hCA b))).and
    ((Filter.eventually_ge_atTop (Real.exp 1)).and
      (Filter.eventually_ge_atTop (((lastLevel : ℝ) + 10) / cs))))))))))))))
  refine ⟨u₀, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε' N0' AF hθ hθ1 hAF hu hT hTu hH hQ hall
    =>
    ?_⟩
  have hTc := hH.time
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀, g₁₁, g₁₂, g₁₃⟩ := hu₀ H.u hu
  obtain ⟨⟨hp, AF', hAF', hleg⟩, hpairE, hretE⟩ := hall
  set K := stageOf w x CG₀ θ Cb 𝒲 cV CL C4 with hK
  have hKCb : K.Cb = Cb := rfl
  have hKw : K.w = w := rfl
  have hu6 : 6 ≤ H.u := hv₄.trans g₄
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hTu0 : H.T / H.u = cs := by rw [hTc]; field_simp
  have hTbig : (lastLevel : ℝ) + 10 ≤ H.T := by
    rw [hTc]; rwa [div_le_iff₀ hcs, mul_comm] at g₁₃
  have hlogu : 1 ≤ Real.log H.u := (Real.le_log_iff_exp_le hu0).2 g₁₂
  -- the static event and the scalar
  obtain ⟨St, hStC⟩ := hQ.centers
  have hSt : gridMeasure Q.P Stᶜ ≤ failUnit A₀ H := hStC.fail.trans (by
    unfold failUnit
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
  have hgood := hgood H K l kt n Ωs Q ε' N0' AF D g₁ hT hTu hQ St hStC
  rcases (Q.Reach K H 0).eq_empty_or_nonempty with h0 | ⟨ω₀, h0⟩
  · refine ⟨St, 0, hSt, by rw [abs_zero]; exact Real.rpow_nonneg hu0.le _, fun 𝒩 _ r _ _ => ?_⟩
    have e : Q.Reach K H r = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
      Set.eq_empty_iff_forall_notMem.1 h0 ω fun j hj => hω j (hj.trans (Nat.zero_le r))
    rw [e]; simp
  have hm₀ : |Q.m₀.re| ≤ 2 * H.u := ((h0 0 le_rfl).warm rfl).scalar
  refine ⟨St, Q.gRe H, hSt, ?_, fun 𝒩 h𝒩 r hr hr' => ?_⟩
  · change _ ≤ H.u ^ (2 : ℝ)
    rw [Real.rpow_two]
    unfold AsmPath.gRe
    split_ifs
    · nlinarith
    · rw [abs_zero]; positivity
  rcases (Q.Reach K H r).eq_empty_or_nonempty with hne | hne
  · rw [hne]; simp
  have hreach : ∀ m ≤ r, Q.Reach K H r ⊆ Q.Reach K H m := fun m hm ω hω j hj => hω j (hj.trans hm)
  have hr2 : 2 ≤ r := by unfold numOrd at hr; omega
  -- the observations
  obtain ⟨jI, jT, ob, hob⟩ := hobs H K l kt n Ωs Q A₀ κ 𝒞 a ε' N0' AF D g₆ hAF hQ
  obtain ⟨-, hrange, hstep, -⟩ := hsteps H.u g₇ Q.τ jI jT _ hQ.times.2.2.1 hob.times
  have hlast : jT + r - 1 ≤ obsLast jT := by unfold obsLast; omega
  have hins0 := hob.times.insert
  have ho0 : ∀ k ≤ obsLast jT, 60 ≤ physTime Q.g H.h (ob k) := fun k hk => by
    have h1 := (hrange k hk).1
    unfold warmEnd at h1
    linarith
  -- the legs
  have hN0 : AF0 Cb cs (CA b) hcs hcm (hCA b) ≤ AF' := by
    have h1 := hAF'
    simp only [hTu0, hKCb] at h1
    rwa [dite_eq_left ⟨hcs, hcm⟩] at h1
  have hlegL : ∀ m ≤ r, ∃ L : Leg l n Ωs, Q.LegIn K H (x m) (ε Cb)
      (N0 Cb cs (CA b) hcs hcm (hCA b) AF' hN0) AF' D m L ∧
      gridMeasure Q.P (Q.Reach K H m ∩ {ω | ∃ j ≤ L.nT, ¬ RespGood (x m).c (x m).O (x m).S (1 / 8)
        (x m).Ch (x m).CD (x m).eM L ω j}) ≤ ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) := by
    intro m hm
    have hxm := hx.1.2.1 m (by omega)
    obtain ⟨h1, h2⟩ := hleg m (by omega)
    obtain ⟨L, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h2 (hne.mono (hreach m hm))
    have h12 := h7 (by
      have := hx.2.2 m (by omega)
      have := hxm.pos.2.2.2
      change _ ≤ ε Cb
      linarith)
    simp only [hTu0, hKCb] at h12
    rw [dite_eq_left ⟨⟨hcs, hcm⟩, hN0⟩] at h12
    refine ⟨L, ⟨h3, h5, h12, h8, h9, h10, h11⟩, ?_⟩
    have h13 := leg_bound_on_path Q hxm hu0 (by linarith) hp h1 h3 h4 h5 h6 h8 h9
    have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
      Anderson2D.Assign.run_grid_prob Q.P
    calc _ ≤ ENNReal.ofReal (Real.exp (-(D * H.T))) * 1 := h13.trans (mul_le_mul' le_rfl
      prob_le_one)
      _ ≤ _ := by
          rw [mul_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  choose L₀ hL₀ using hlegL
  let L : ℕ → Leg l n Ωs := fun m => if h : m ≤ r then L₀ m h else L₀ 0 (Nat.zero_le r)
  have hL : ∀ m ≤ r, Q.LegIn K H (x m) (ε Cb) (N0 Cb cs (CA b) hcs hcm (hCA b) AF' hN0) AF' D m
      (L m) ∧ gridMeasure Q.P (Q.Reach K H m ∩ {ω | ∃ j ≤ (L m).nT, ¬ RespGood (x m).c (x m).O
        (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM (L m) ω j}) ≤
          ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) := by
    intro m hm
    have e : L m = L₀ m hm := dite_eq_left hm
    rw [e]; exact hL₀ m hm
  -- the entry scales
  have hbK : ∀ m ≤ r, 0 ≤ Q.t H m ∧ K.b H.u Q.τ m ≤ 2 * max Cb 0 * (1 + Q.t H m) := by
    intro m hm
    rw [hCb']
    exact hent H K l kt n Ωs Q A₀ κ 𝒞 a ε' N0' AF D g₈ hCb hθ hθ1 hQ m (by omega)
  -- the evolution
  set V := Q.evo H jI jT (jT + r - 1) ob L with hVd
  have hVok : V.Ok (E Cb) (ε Cb) (N0 Cb cs (CA b) hcs hcm (hCA b) AF' hN0) AF' D cs H.u := by
    have h1 := evo_ok hob (by omega) hr' hx.2.1 (KV := KV) (KJ := KJ) (Ce := Ce) (CG := CG Cb)
      (Cb := 2 * max Cb 0) (CJ := 11 + 2 * J) (fun m hm => (hL m hm).1) (fun m hm => (hbK m hm).2)
      hu0 (by linarith) hp (fun k hk => ?_) fun k hk => (hrange k hk).2
    · rw [hTu0] at h1; exact h1
    · have h2 := hstep k hk
      have h3 := ho0 k hk.le
      nlinarith [hR Cb]
  -- the numbers of parts
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hsz H.u g₄
  have hlate : ∀ k, jT < k → k < jT + r - 1 → 1 ≤ cs * H.u * Real.log H.u ^ 2 /
      physTime Q.g H.h (ob (k - 1)) := by
    intro k _ hk
    have h1 := ho0 (k - 1) (by omega)
    have h2 := (hrange (k - 1) (by omega)).2
    rw [le_div_iff₀ (by linarith), one_mul]
    calc _ ≤ H.u * 1 := by linarith
      _ ≤ H.u * (cs * Real.log H.u ^ 2) := mul_le_mul_of_nonneg_left hs3 hu0.le
      _ = _ := by ring
  let mm : ℕ → ℕ := partCap (CA b) (cs * H.u) H.u jT fun k => physTime Q.g H.h (ob k)
  have hmm : ∀ k, 1 ≤ mm k := fun k => le_max_left _ _
  obtain ⟨hcount, hmu⟩ := partCap_counts (CA := CA b) (T := cs * H.u) (u := H.u) (jT := jT)
    (o := fun k => physTime Q.g H.h (ob k)) (K := jT + r - 1) (le_max_right _ _) hs2 hlate
    (hs5 _ (by rw [← hTc]; linarith) (by rw [← hTc]; exact hTu))
  -- the family of components
  let 𝒮 : Set (Finset (TileIndex kt kt)) := {S | S.Nonempty ∧ treeCost S ≤ forestRate A₀ * H.T / 4}
  have hcard : (Fintype.card 𝒮 : ℝ) ≤ Real.exp (CF * (cs * H.u)) := by
    rw [← hTc, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hfam kt kt H.T hT hQ.tiles.2.2.2.1
  have hV := hvol Cb cs (CA b) hcs hcm (hCA b) AF' hN0 l n Ωs Q.P V H.u Q.τ jI jT 𝒮
    (fun S => Q.cand H κ (κ + 8) jI jT (jT + r - 1) mm hmm S.1) g₁₁ hVok hQ.times.2.2.1 hob.times
    hlast hcard fun S => ⟨cand_ok hQ hκ.le (by linarith) hu6 hob hlast L (fun k hk =>
      (hL _ (obsStage_le (by omega) hk)).1.leg.nodes.2.1) (by omega)
      (fun k hk => by linarith [ho0 k hk]) hmm (fun k _ hk => hmu k hk) S.1, hcount⟩
  -- the native event
  obtain ⟨Ng, X, hgrid⟩ := hQ.grid
  have hlogl : Real.log l ≤ 14 * H.u := by
    have h1 : pVol l = 1 + 2 * Real.log l := by
      unfold pVol; rw [Real.log_pow]; norm_num
    have h2 : (11 + 2 * J) * H.T ≤ H.u := by
      rw [hTc, ← mul_assoc]; exact mul_le_of_le_one_left hu0.le hcJ
    have h3 := hp.2
    rw [h1] at h3
    linarith
  have hn0 : gridTime Q.g Q.n₀ = -(2 * Real.log H.h) := by
    have := hgrid.start.2
    unfold physTime at this; linarith
  have hnatE := hnat l H.u H.h (4 - H.d) g₅ hgrid.scale.base hlogl n Q.g Q.n₀ Ωs Q.P hgrid.start.1
    hn0
  -- the inclusion
  let Bl : ℕ → Set (GridSpace (Site l) n Ωs) := fun m => Q.Reach K H m ∩ {ω | ∃ j ≤ (L m).nT,
    ¬ RespGood (x m).c (x m).O (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM (L m) ω j}
  let Bn : Set (GridSpace (Site l) n Ωs) := (natEvent Q.g (1 / H.u) H.h (κ' Cb) H.u Q.n₀)ᶜ
  let Bp : Set (GridSpace (Site l) n Ωs) := Q.Reach K H 1 ∩ {ω | ¬ Q.PairAt K H (C K.Cb) ω}
  let Br : Set (GridSpace (Site l) n Ωs) := Q.Reach K H r ∩ St ∩ (⋂ r, 𝒩 r) ∩
    Q.Forest K H 𝒩 a b (forestRate A₀) ∩ {ω | ∃ S, Q.Tested K H r S ω ∧ Q.Good H κ 𝒞 S ω ∧
      ∃ m, 1 ≤ m ∧ m < r ∧ ¬ Q.ReturnAt K H m S ω}
  let Bv : Set (GridSpace (Site l) n Ωs) := (V.L 0).A ∩ {ω | ∃ (S : 𝒮) (K' : ℕ), 1 ≤ K' ∧ K' ≤ V.K ∧
    (Q.cand H κ (κ + 8) jI jT (jT + r - 1) mm hmm S.1).Path V (E Cb) (max w.B₀ (2 * max Cb 0)) H.u
      jI
      K' ω ∧ ¬ VolumeGood (Cs Cb) H.u V (Q.cand H κ (κ + 8) jI jT (jT + r - 1) mm hmm S.1) K' ω}
  have hsub : Q.Reach K H r ∩ {ω | Q.LeftRec K H r ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩
      Q.Forest K H 𝒩 a b (forestRate A₀) ∩ growthFail Q K H (Q.gRe H) r ⊆
        (⋃ m ∈ Finset.range (r + 1), Bl m) ∪ Bn ∪ Bp ∪ Br ∪ Bv := by
    rintro ω ⟨⟨⟨⟨⟨h1, -⟩, h2⟩, h3⟩, h4⟩, S, n', f, h5, h6⟩
    by_contra hω
    simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨⟨⟨hω1, hω2⟩, hω3⟩, hω4⟩, hω5⟩ := hω
    have hG := hgood 𝒩 r hr hr' S ω ⟨⟨⟨h2, h1⟩, h3⟩, h4⟩ h5
    have hLC := AsmPath.lateComponent hQ hT hTu hr hr' h1 h3 h4 h5
    -- the guards
    have hR : ∀ m ≤ r, Q.LegRun K H (E Cb) m (L m) ω := by
      intro m hm
      have hxm := hx.1.2.1 m (by omega)
      have e : (x m).toLegCore = y m := hx.2.1 m
      refine hrun l kt n Ωs Q K H y (x m) m (11 + 2 * J) D KV KJ Ce (CG Cb) (2 * max Cb 0) _ _ _ (L
        m)
        ω e hxm (legs_low hx.1 m (by omega)) (hL m hm).1 (by rw [e]; exact hKV m (by omega))
        (by rw [e]; exact (le_max_left _ _).trans (hKJ m (by omega)))
        (by rw [e]; exact (le_max_right _ _).trans (hKJ m (by omega)))
        (by rw [e]; exact hCe m (by omega)) fun j hj => ?_
      by_contra h7
      exact hω1 (Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (by omega), hreach m hm h1, j, hj, h7⟩)
    -- the kernels
    have hkern : ∀ k < jT + r - 1, KernelStart (nodeSt Q.g H.u (4 - H.d) Q.n₀
        (Q.op K H (obsStage jI jT k) ω) (ob k) ω) (E Cb).CG (physTime Q.g H.h (ob k))
          (-(2 * Real.log H.h)) := by
      intro k hk
      have hm := obsStage_le (jI := jI) (by omega : 1 ≤ r) hk
      obtain ⟨h7, h8, -⟩ := obs_nodes hob (lt_of_lt_of_le hk hlast)
      have h9 := hob.mono k (lt_of_lt_of_le hk hlast)
      have hLm := hR _ hm
      have h10 := hLm.leg.nodes.2.2
      rw [hLm.leg.nodes.2.1, AsmPath.stop, ite_eq_left (hm.trans hr')] at h10
      have h11 : ob k - Q.nd (obsStage jI jT k) ≤ (L (obsStage jI jT k)).nT := by omega
      have h12 := hLm.last
      rw [hLm.leg.nodes.2.1] at h12
      have h13 : Q.n₀ ≤ ob k := by
        have h14 : Q.nd 0 ≤ ob k := by
          rw [← hob.warm]; exact hob.le (Nat.zero_le _) (hk.le.trans hlast)
        exact hQ.nodes.1.le.trans h14
      have hst := leg_state hLm.leg hLm.last h11 (hLm.alive _ h11)
      have hrt := hLm.root _ h11
      have hptz : (L (obsStage jI jT k)).pt ω (ob k - Q.nd (obsStage jI jT k)) =
          nodePt Q.g H.u Q.n₀ (ob k) ω := by
        have hz : ((L (obsStage jI jT k)).st ω (ob k - Q.nd (obsStage jI jT k))).2 =
            (nodePt Q.g H.u Q.n₀ (ob k) ω).1 := by
          rw [nativeX_state (L (obsStage jI jT k)) (n₀ := Q.n₀)
            (by rw [hLm.leg.nodes.2.1]; omega) ?_ (hLm.alive _ h11),
            hLm.leg.nodes.2.1, hLm.leg.nodes.1, hLm.leg.data.1, Nat.add_sub_cancel' h7]
          · rfl
          · rw [hLm.leg.state, hLm.leg.nodes.1, hLm.leg.nodes.2.1, hLm.leg.data.1]; rfl
        have ht : (L (obsStage jI jT k)).t (ob k - Q.nd (obsStage jI jT k)) =
            (nodePt Q.g H.u Q.n₀ (ob k) ω).2 := by
          rw [Run.t, hLm.leg.nodes.1, hLm.leg.nodes.2.1, Nat.add_sub_cancel' h7]; rfl
        exact Prod.ext hz ht
      rw [hptz, hLm.leg.data.2.2, hLm.leg.data.2.1, hLm.leg.data.1] at hrt
      have hen := obs_entry hLm (by change 0 ≤ Ce; linarith) (hE Cb).entry.2.2 hu1 (hbK _ hm).1
        (hbK _ hm).2 h11
      rw [Nat.add_sub_cancel' h7] at hst hen
      rw [hst] at hen
      have hnt : ω ∈ (natEvent Q.g (1 / H.u) H.h (κ' Cb) H.u Q.n₀ :
          Set (GridSpace (Site l) n Ωs)) := by
        by_contra h; exact hω2 h
      exact hker Cb H K l kt n Ωs Q g₁₀ hQ.resid hgrid.scale.base ω hnt _ _ h13 (by omega)
        (hrange k (hk.le.trans hlast)).1 hrt hen
    -- the candidate
    have h1' := hreach 1 (by omega) h1
    have h10 := h1 0 (Nat.zero_le _)
    have hwarm := h10.warm rfl
    have hsizeS : (S.card : ℝ) ≤ H.u := by
      refine hLC.bounds.size.trans (le_trans ?_ (hs5 H.T (by linarith) hTu))
      have h7 : 0 < actFloor H.u := by
        unfold actFloor scaleD
        exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hu0 _) _
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) h7.le
      linarith [le_max_left (forestRate A₀ / min a b) 1, hCA b]
    have hparts := parts_le (K := jT + r - 1) (le_max_left (forestRate A₀ / min a b) 1)
      (hcov H.u g₉ kt kt H.T Q.τ Q.ds (H.u ^ κ) (Q.B ω) _ r S jI jT _ hLC hob.times)
      (by rw [hTc]; linarith) (fun k h7 h8 => by
        have := hlate k h7 h8
        rw [hTc]; linarith)
    obtain ⟨hcs1, hcs2⟩ := cand_of_good (jT := jT) (C₁ := κ + 8) (N := jT + r - 1) (m := mm) hG
      (by linarith) (by linarith) (by linarith) hm₀ hsizeS fun i hi hi' => by
        rw [tileCover_card]
        have := hparts i hi hi'
        rw [hTc] at this
        exact this
    -- the start
    have hstart : ∀ x' z', |Real.log ((nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω).y
      x')| ≤
        max w.B₀ (2 * max Cb 0) ∧ ‖(nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω).G x'
          z'‖ ≤
          H.u ^ max w.B₀ (2 * max Cb 0) := by
      intro x' z'
      refine ⟨(hwarm.logy x').trans (le_max_left _ _), ?_⟩
      have h7 : Real.log (2 + (‖(nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω).G x' z'‖ +
          1 / (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω).y x')) ≤
            Cb * (1 + Real.log H.u) := h10.start.state.cap x' z'
      have h8 : 0 < (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω).y x' :=
        (state_root h10.start.state.root).2 x'
      have h9 : 0 ≤ 1 / (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω).y x' := by
        positivity
      have h11 := norm_nonneg ((nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω).G x' z')
      have h12 := (Real.log_le_iff_le_exp (by linarith)).1 h7
      calc _ ≤ Real.exp (Cb * (1 + Real.log H.u)) := by linarith
        _ ≤ Real.exp (Real.log H.u * (2 * max Cb 0)) := Real.exp_le_exp.2 (by
            rw [hCb']; nlinarith [mul_nonneg hCb (sub_nonneg.2 hlogu)])
        _ = H.u ^ (2 * max Cb 0) := (Real.rpow_def_of_pos hu0 _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)
    -- the change at `i`
    have hPA : Q.PairAt K H (C Cb) ω := by
      by_contra h; exact hω3 ⟨h1', h⟩
    have hy1 : ∀ a, 0 < (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 1 ω) (Q.nd 1) ω).y a :=
      (state_root (h1' 1 le_rfl).start.state.root).2
    have hpow8 : H.u ^ (8 : ℕ) ≤ H.u ^ (κ + 8) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have hIS := hins l (Q.Y.num S) _ H.u _ _ (Q.Y.wt S ω) (Q.gRe H) (Q.Y.nom S) (Q.Y.site S ω)
      (Finset.univ.filter fun j => Q.Y.site S ω j ≠ Q.Y.nom S j) g₂ hPA hcs1.fam (fun j hj => by
        by_contra h; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      (hG.moved.trans (le_trans (by
        calc (S.card : ℝ) * H.u ^ 7 ≤ H.u * H.u ^ 7 := by gcongr
          _ = H.u ^ (8 : ℕ) := by ring) hpow8)) fun j hj => by
        have hfine : H.h < Real.exp (-sizeCut H.u) := by
          by_contra h
          exact (Finset.mem_filter.1 hj).2 (congrFun (hG.literal (not_lt.1 h)) j)
        exact (hG.top hfine j).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)) (Real.exp_pos _).le)
    have hSI := hsite l _ H.u _ _ g₃ hPA hy1
    -- the returns
    have hRet : ∀ m, 1 ≤ m → m < r → Q.ReturnAt K H m S ω := by
      intro m hm hm'
      by_contra h
      exact hω4 ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, S, h5, hG, m, hm, hm', h⟩
    have hPath := cand_path hob (by omega) hr' hR h1 hkern (κ := κ) (C₁ := κ + 8) hmm ⟨hcs1, hcs2⟩
      (init_of_warm hG hw hu1 hcs1.inj hwarm hs1) hstart ⟨hIS, hSI⟩ hRet
    have hS𝒮 : S ∈ 𝒮 := ⟨partsIn_nonempty h5.1, hLC.bounds.tree⟩
    have hgoodV : VolumeGood (Cs Cb) H.u V (Q.cand H κ (κ + 8) jI jT (jT + r - 1) mm hmm S)
        (jT + r - 1) ω := by
      by_contra h
      refine hω5 ⟨?_, ⟨S, hS𝒮⟩, jT + r - 1, by omega, le_rfl, hPath, h⟩
      change ω ∈ (L 0).A
      rw [(hR 0 (Nat.zero_le _)).leg.event]
      exact hreach 0 (Nat.zero_le _) h1
    exact h6 (budget_of_volume hob hr2 hr' hR hmm hs4 hgoodV f)
  -- the sum of the failures
  obtain ⟨p, hpd⟩ : ∃ p, p = Real.exp (-((A₀ + 6) * H.T)) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hpd]; exact (Real.exp_pos _).le
  have m1 : gridMeasure Q.P (⋃ m ∈ Finset.range (r + 1), Bl m) ≤ ENNReal.ofReal ((r + 1) * p) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun m hm =>
      (hL m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).2).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hpd, ENNReal.ofReal_mul (by
      positivity)]
    congr 1
    rw [← Nat.cast_one, ← Nat.cast_add, ENNReal.ofReal_natCast]
  have m2 : gridMeasure Q.P Bn ≤ ENNReal.ofReal p := hnatE.trans (ENNReal.ofReal_le_ofReal (by
    rw [hpd]; exact Real.exp_le_exp.2 (by nlinarith)))
  have m3 : gridMeasure Q.P Bp ≤ ENNReal.ofReal p := by rw [hpd]; exact hpairE
  have m4 : gridMeasure Q.P Br ≤ ENNReal.ofReal p := by rw [hpd]; exact hretE St hStC 𝒩 h𝒩 r hr hr'
  have m5 : gridMeasure Q.P Bv ≤ ENNReal.ofReal p := by
    refine hV.trans (le_of_eq ?_)
    rw [hpd, ← hTc]; ring_nf
  calc _ ≤ gridMeasure Q.P ((⋃ m ∈ Finset.range (r + 1), Bl m) ∪ Bn ∪ Bp ∪ Br ∪ Bv) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal ((r + 1) * p) + ENNReal.ofReal p + ENNReal.ofReal p + ENNReal.ofReal p +
        ENNReal.ofReal p := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add m1 m2)) m3)) m4)) m5)
    _ = ENNReal.ofReal ((r + 5) * p) := by
        rw [← ENNReal.ofReal_add (by positivity) hp0, ← ENNReal.ofReal_add (by positivity) hp0,
          ← ENNReal.ofReal_add (by positivity) hp0, ← ENNReal.ofReal_add (by positivity) hp0]
        congr 1; ring
    _ ≤ failUnit A₀ H := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (r : ℝ) + 5 ≤ Real.exp H.T := by
          have h2 : (r : ℝ) ≤ lastLevel := by exact_mod_cast hr'
          linarith [Real.add_one_le_exp H.T]
        calc ((r : ℝ) + 5) * p ≤ Real.exp H.T * p := mul_le_mul_of_nonneg_right h1 hp0
          _ = _ := by rw [hpd, ← Real.exp_add]; ring_nf

end AndersonEdge
