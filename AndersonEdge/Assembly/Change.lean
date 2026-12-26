module

public import AndersonEdge.Assembly.ChangeIn
public import AndersonEdge.Assembly.Joins
public import AndersonEdge.Jump.Incoming
public import AndersonEdge.Restoration.Guard

/-!
# The change at `i` on the path

§35 [sec:compress] with the constants of the schedule: the gate of the change and the comparison of
the two states that §38 [sec:growth] and §43.2 [sub:joint-2] read.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- (35.7) [eq:I8] at the left limit of `i`, at the order `2(2k₁ + 20)` for the high order `k₁` of
the leg from `i`, with the logarithm `C(1 + √i + log u)`. -/
def AsmPath.WeightAt (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (C : ℝ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω
  WBound (ellOf d) (2 * (2 * K.k 1 + 20)) d.G (Real.exp (jumpLog C H.u)) ∧
    ∀ z, Real.exp (-jumpLog C H.u) ≤ d.y z

/-- At a state in the domain of the roots the field is the diagonal of the kernel, and its
imaginary part is positive. -/
private theorem change_root {H₀ : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (h : p ∈ rootDomain' H₀ E γ) :
    (∀ x, (stateData' H₀ E γ p).ν x = (stateData' H₀ E γ p).G x x) ∧
      ∀ x, 0 < (stateData' H₀ E γ p).y x := by
  have hr : IsPositiveRoot (respHam' H₀ p.1) E (remVar γ p.2) (rootField' H₀ E γ p) := by
    have hc : ∃ ν q, IsGappedRoot (respHam' H₀ p.1) E (remVar γ p.2) q ν := h
    unfold rootField'
    rw [dite_eq_left h]
    exact hc.choose_spec.choose_spec.1
  exact ⟨hr.2.1, hr.2.2⟩

/-- For large `u` the regularizer of (34.2) [eq:restr] at the time `i` is at most one, for a leg
that starts at `60 log u`, and `log u` is above a given number. -/
private theorem change_regular {Cκ : ℝ} (hC : 0 < Cκ) (B : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → B ≤ Real.log u ∧ ∀ t : ℝ, insertTime u ≤ t →
      respKap Cκ (1 / 100) (60 * Real.log u) (t - 60 * Real.log u) ≤ 1 := by
  have he : (0 : ℝ) < 3 * fineExp := by unfold fineExp; norm_num
  have h1 := (isLittleO_log_rpow_atTop he).def
    (show 0 < 1 / (2 * (6000 * Cκ + 60)) by positivity)
  have h2 := (tendsto_rpow_atTop he).eventually_ge_atTop (200 * Cκ)
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1 ((h1.and h2).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop B).and (Filter.eventually_ge_atTop 1)))
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h u ((le_max_left _ _).trans hu)
  refine ⟨h3, fun t ht => ?_⟩
  have hi : 0 ≤ u ^ (3 * fineExp) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (Real.log_nonneg h4), Real.norm_of_nonneg hi, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h1
  unfold insertTime at ht
  unfold respKap
  refine Real.exp_le_one_iff.2 ?_
  linarith

/-- Two parts of the size `e^{−(A+1)T}`, `T ≥ 1`, are one part of the size `e^{−AT}`. -/
private theorem change_two_parts {A T v v' : ℝ} (hT : 1 ≤ T) (hv : (A + 1) * T ≤ v)
    (hv' : (A + 1) * T ≤ v') : ENNReal.ofReal (Real.exp (-v)) + ENNReal.ofReal (Real.exp (-v')) ≤
      ENNReal.ofReal (Real.exp (-(A * T))) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-v) ≤ Real.exp (-((A + 1) * T)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-v') ≤ Real.exp (-((A + 1) * T)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(A * T)) = Real.exp T * Real.exp (-((A + 1) * T)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  nlinarith [Real.add_one_le_exp T, Real.exp_pos (-((A + 1) * T))]

/-- (35.7) [eq:I8] at the left limit of `i` from the sources of all pairs of sites with a
regularizer at most one and the record of the left limit. -/
private theorem change_weight {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {C₁ κ C : ℝ}
    {S : ℕ → ℝ} {ω : GridSpace (Site l) n Ωs} (hu : 0 < H.u) (hC : 1 ≤ C₁)
    (hinc : ∀ (d : RespData l) (κ b : ℝ), 0 < d.β → 0 < d.m → (∀ x, d.ν x = d.G x x) →
      (∀ x, 0 < d.y x) → 0 ≤ κ → κ ≤ 1 →
      (∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b) →
      (∀ x x' : Site l, x ≠ x' → RestrAt d κ (2 * (2 * K.k 1 + 20)) S
        (Matrix.of fun y (i : Fin 2) => if y = ![x, x'] i then (1 : ℝ) else 0)) →
      WBound (ellOf d) (2 * (2 * K.k 1 + 20)) d.G (C₁ * Real.exp b) ∧
        ∀ x, Real.exp (-b) ≤ d.y x)
    (hL : Q.LeftState K H 0 ω) (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    (hb : K.bl H.u Q.τ 0 (Q.t H 1) + Real.log C₁ ≤ jumpLog C H.u)
    (hR : ∀ x x' : Site l, x ≠ x' →
      RestrAt (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω) κ (2 * (2 * K.k 1 + 20)) S
        (Matrix.of fun y (i : Fin 2) => if y = ![x, x'] i then (1 : ℝ) else 0)) :
    Q.WeightAt K H C ω := by
  obtain ⟨d, hd⟩ : ∃ d, d = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω := ⟨_, rfl⟩
  obtain ⟨r1, r2⟩ := change_root hL.root
  have hcap := hL.cap
  have hγ : 0 < 1 / H.u := one_div_pos.2 hu
  have hm : 0 < d.m := by rw [hd, nodeSt, stateData']; exact one_div_pos.2 hγ
  have hβ : 0 < d.β := by
    rw [hd, nodeSt, stateData', remVar]; exact mul_pos hγ (Real.exp_pos _)
  have hdd : d = stateData' (Q.op K H 0 ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd (0 + 1)) ω).1, gridTime Q.g (Q.nd (0 + 1))) := by
    rw [hd, nodeSt, nodePt]
  rw [← hdd] at r1 r2 hcap
  rw [← hd] at hR
  obtain ⟨h2, h3⟩ := hinc d κ _ hβ hm r1 r2 h0 h1 hcap hR
  have hl : 0 ≤ Real.log C₁ := Real.log_nonneg hC
  have h4 : C₁ * Real.exp (K.bl H.u Q.τ 0 (Q.t H 1)) ≤ Real.exp (jumpLog C H.u) := by
    calc C₁ * Real.exp (K.bl H.u Q.τ 0 (Q.t H 1))
        = Real.exp (K.bl H.u Q.τ 0 (Q.t H 1) + Real.log C₁) := by
          rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]
      _ ≤ _ := Real.exp_le_exp.2 hb
  unfold AsmPath.WeightAt
  rw [← hd]
  have hw : ∀ x z, 0 ≤ jumpW (ellOf d) (2 * (2 * K.k 1 + 20)) x z := fun x z => by
    have := (norm_nonneg _).trans (h2 x z)
    exact nonneg_of_mul_nonneg_right this (by positivity)
  exact ⟨fun x z => (h2 x z).trans (mul_le_mul_of_nonneg_right h4 (hw x z)),
    fun z => (Real.exp_le_exp.2 (by linarith)).trans (h3 z)⟩

/-- **(35.7) [eq:I8] at the end of the leg from `s_w`**: (34.2) [eq:restr] at the order
`2(2k₁ + 20)` for all pairs of sites on the first leg, whose high order is above `8k₁ + 280`, and
the logarithm of the entries (34.1) [eq:L15]. The constant of the logarithm is a function of the one
of the entries. The failure is `e^{−(A₀+7)T}`. -/
theorem weight_on_path (A₀ J : ℝ) : LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    ∃ C : ℝ → ℝ, (∀ Cb, 3 ≤ C Cb) ∧ AfterLegs A₀ J κ 𝒞 w a D up R CG y
      fun _ K H _ _ _ _ _ _ _ _ _ Q =>
        gridMeasure Q.P (Q.Reach K H 0 ∩ {ω | Q.LeftState K H 0 ω ∧ ¬ Q.WeightAt K H (C K.Cb) ω}) ≤
          ENNReal.ofReal (Real.exp (-((A₀ + 7) * H.T))) := by
  intro hA hJ
  obtain ⟨CV, hCV⟩ := guard_const
  refine ⟨A₀ + 8, fun k => 8 * k + 281, fun D up hD hup a κ 𝒞 w ha hκ _ hw c₀ O₀ _ _ =>
    ⟨0, fun CG hCG => ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y _ _ hy => ?_⟩⟩⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨x₀, hx₀⟩ := hy 1 one_pos
  -- the orders and the stop of the first leg
  have hord : 2 * (2 * (2 * (y 1).k + 20)) + 200 < (y 0).k := by
    have h1 := (hx₀.1.2.2 0 (Nat.succ_pos _)).order
    rw [← hx₀.2.1 1, ← hx₀.2.1 0]
    have h2 := hup (x₀ (0 + 1)).k
    simp only [zero_add] at h1 h2
    omega
  obtain ⟨-, hSk, hS, -⟩ := (hx₀.1.2.1 0 (Nat.zero_le _)).stop
  rw [hx₀.2.1 0] at hSk hS
  -- the sources of all pairs of sites
  obtain ⟨Clow, -, h⟩ := resp_pairs (guardV CV (y 0).O) (guardJ 0 (y 0).O) CG hCG 0
    (60 + 2 * returnsLeft 0) (by omega)
  obtain ⟨Cκ, hCκ, h⟩ := h (2 * (2 * (y 1).k + 20)) (y 0).k (Nat.zero_le _) hord
  obtain ⟨S, -, -, h⟩ := h (y 0).S.δ hS.weight.1
  obtain ⟨c₁, ε₁, hc₁, hε₁, h⟩ := h (y 0).S _ hS hSk rfl
  obtain ⟨AF0, h⟩ := h (y 0).c D hD0
  choose! N hN using h
  obtain ⟨C₁, hC₁, hinc⟩ := incoming_weight (2 * (2 * (y 1).k + 20)) S
  refine ⟨fun Cb => max 3 (Cb + 1), fun _ => le_max_left _ _, (legs_on_path A₀ J κ 𝒞 w a D up R CG
    hJ hD0 ha hκ hw y hy (fun _ => ε₁) (fun _ => hε₁) (fun _ _ _ => AF0)
      fun _ _ _ AF => N AF).imp_late 10 fun Cb hCb => ⟨ε₁, hε₁, fun x hx b _ =>
    ⟨c₁ / (A₀ + 8), by positivity, fun cs hcs hcs' => ?_⟩⟩⟩
  have hx0 := hx.1.2.1 0 (Nat.zero_le _)
  have hxy := hx.2.1 0
  obtain ⟨u₁, -, hent⟩ := entry_at_insert (x 0).O.C (x 0).CD Cb hx0.pos.1.le hCb
  obtain ⟨u₂, h₂, hreg⟩ := change_regular hCκ (Real.log C₁)
  refine ⟨max u₁ u₂, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF _ _ _ hu hT hTu hH hQ h => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₁, g₂⟩ := hu
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  have hKG : K.CG = CG := by rw [hK]; rfl
  have hKb : K.Cb = Cb := by rw [hK]; rfl
  have hKk : K.k 1 = (y 1).k := by rw [hK, ← hx.2.1 1]; rfl
  have hbl : ∀ t, K.bl H.u Q.τ 0 t = (x 0).O.C * (1 + Cb * (1 + Real.log H.u)) + √(1 + t) +
      (x 0).CD * ((1 + t) / √H.u) := fun t => by rw [hK]; rfl
  rw [← hK] at hQ h ⊢
  rcases (Q.Reach K H 0).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Set.empty_inter, measure_empty]; exact zero_le
  have hu1 : 1 ≤ H.u := h₂.trans g₂
  have hu0 : 0 < H.u := by linarith
  have hlog : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  obtain ⟨hlogC, hreg⟩ := hreg H.u g₂
  -- the first leg
  obtain ⟨hp, AF', hAF', hleg⟩ := h
  obtain ⟨hc, hleg⟩ := hleg 0 (Nat.zero_le _)
  obtain ⟨L, hL, k1, k2, k3, k4, k5, k6, k7, -, -⟩ := hleg h0
  have hsize : L.uSize = H.u := by rw [Leg.uSize, hL.data.1, one_div_one_div]
  have hend : L.k₀ + L.nT = Q.nd 1 := by
    rw [hL.nodes.2.2, AsmPath.stop, ite_eq_left (Nat.zero_le _)]
  have hclock : physTime Q.g H.h (Q.nd 0) = 60 * Real.log H.u := hQ.times.1
  have hel : L.el L.nT = Q.t H 1 - 60 * Real.log H.u := by
    rw [Leg.el, Run.t, Run.t, hend, hL.nodes.1, hL.nodes.2.1, Nat.add_zero, ← hclock]
    unfold AsmPath.t physTime; ring
  have hz : ∀ ω, L.z₀ ω = nativeX L.g L.γ Q.n₀ L.k₀ ω := fun ω => by
    rw [hL.state, hL.nodes.1, hL.nodes.2.1, hL.data.1, nodePt]
  have hfirst : ∀ ω, L.dat ω 0 = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω := by
    intro ω
    have h1 : (L.st ω 0).2 = L.z₀ ω := by rw [Run.st, frozenSeq]
    rw [Run.dat, h1, hz, hL.data.2.1, hL.data.2.2, hL.data.1, Run.t, hL.nodes.1, hL.nodes.2.1,
      Nat.add_zero, nodeSt, nodePt]
  have hlast : ∀ ω, (L.st ω L.nT).1 = true →
      L.dat ω L.nT = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω := fun ω h1 => by
    rw [Run.dat, nativeX_state L (n₀ := Q.n₀) k3.nodes (hz ω) h1, hL.data.2.1, hL.data.2.2,
      hL.data.1, Run.t, hend, hL.nodes.1, nodeSt, nodePt]
  -- the stop of the sources and the two failures
  have hε : (x 0).e ≤ ε₁ := by
    have h1 := hx.2.2 0 (Nat.zero_le _)
    linarith [hx0.pos.2.2.2]
  have hadm := k4 hε
  have hS' : (x 0).S.Ok (x 0).c.low := hx0.stop.2.2.1
  obtain ⟨τ, hτ, hτ'⟩ := good_stop (KV := guardV CV (x 0).O) (KJ := guardJ 0 (x 0).O)
    (Ce := (x 0).O.C + 1) (ν := 60 + 2 * returnsLeft 0) L k3 hS' k2
  have hfail := leg_bound_on_path Q hx0 hu0 (one_pos.trans_le hT) hp hc hL k1 k2 k3 k5 k6
  have hsrc := hN AF' hAF' l n Ωs Q.P L τ (physTime Q.g H.h (Q.nd 0)) (-(2 * Real.log H.h)) Cκ
    (1 / 100) (by rw [← hxy]; exact hadm) k5.volume (by rw [← hxy]; exact hτ) k5.clock.1
    k5.clock.2 k5.late le_rfl (by norm_num) le_rfl
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  refine (measure_mono (t := _ ∪ _) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hfail hsrc).trans ((add_le_add (mul_le_mul' le_rfl prob_le_one)
      (mul_le_mul' le_rfl prob_le_one)).trans ?_)))
  · rintro ω ⟨hω, hleft, hbad⟩
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨n1, n2⟩ := hno
    have hg : ∀ j ≤ L.nT, RespGood (x 0).c (x 0).O (x 0).S (1 / 8) (x 0).Ch (x 0).CD (x 0).eM L
        ω j := fun j hj => not_not.1 fun hc => n1 ⟨hω, j, hj, hc⟩
    obtain ⟨q1, q2⟩ := hτ' ω fun j hj => hCV.2 l n Ωs (x 0).c (x 0).O (x 0).S (x 0).Ch (x 0).CD
      (x 0).eM _ _ _ _ L ω j 0 k3 hj hx0.out hx0.gap (hx.1.lists 0 (Nat.zero_le _)) hx0.pos.1.le
      k7 (hg j hj)
    have hk := (hω 0 le_rfl).start.kernel
    rw [← hfirst ω, hKG] at hk
    refine hbad (change_weight (C₁ := C₁) (S := S)
      (κ := respKap Cκ (1 / 100) (60 * Real.log H.u) (L.el L.nT)) hu0 hC₁
      (by rw [hKk]; exact hinc l) hleft (Real.exp_pos _).le
      (by rw [hel]; exact hreg _ hQ.times.2.1.1) ?_ fun z z' hzz => ?_)
    · have h1 := hent H.u (Q.t H 1) g₁ (by
        have := hQ.times.2.1.1
        unfold insertTime at this
        exact (Real.rpow_nonneg hu0.le _).trans this) hQ.times.2.1.2
      have h2 : (Cb + 1) * (1 + √(insertTime H.u) + Real.log H.u) ≤
          max 3 (Cb + 1) * (1 + √(insertTime H.u) + Real.log H.u) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by linarith [Real.sqrt_nonneg (insertTime H.u)])
      rw [hbl, hKb]
      unfold jumpLog
      linarith [Real.sqrt_nonneg (insertTime H.u)]
    · by_contra h1
      refine n2 ⟨by rw [hL.event]; exact hω, hk, z, z', hzz, L.nT, q1.ge, q2 _ le_rfl, ?_⟩
      rw [hlast ω (q2 _ le_rfl), hclock, ← hKk]
      exact h1
  · rw [mul_one, mul_one, hsize]
    refine change_two_parts hT ?_ ?_
    · nlinarith
    · rw [le_div_iff₀ (by linarith)] at hcs'
      rw [hH.time]
      nlinarith

/-- The change at `i` in the prefix of the gates, at the power `max κ 3` of the native event: its
`C_G` is at the place of the frame of the legs. -/
theorem change_prefix_three (A₀ J : ℝ) : LegsFrame A₀ J fun _ κ 𝒞 w D up R CG y =>
    ChangeStep up R J D (max κ 3) 𝒞 w CG y := by
  intro _ _
  refine ⟨0, id, fun D up _ hup a κ 𝒞 w _ hκ _ _ c₀ O₀ hc hO => ?_⟩
  obtain ⟨CG₀, h⟩ := change_on_path (J := J) (D := D) (κ := max κ 3) (𝒞 := 𝒞) (w := w)
    (hκ.le.trans (le_max_left _ _)) hup hc hO
  exact ⟨CG₀, fun CG hCG => ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y h1 h2 _ =>
    h CG hCG R y h1 h2⟩⟩

/-- The change at `i` and the comparison (35.5) [eq:I5] of the two states, except with probability
`2e^{−(A₀+7)T}`: one part for the native potential and one for (35.7) [eq:I8]. -/
theorem change_pair (A₀ J : ℝ) : LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    ∃ C : ℝ → ℝ, (∀ Cb, 3 ≤ C Cb) ∧ AfterLegs A₀ J κ 𝒞 w a D up R CG y
      fun _ K H _ _ _ _ _ _ _ _ _ Q =>
        gridMeasure Q.P (Q.Reach K H 0 ∩ {ω | Q.LeftState K H 0 ω ∧
          ¬ (Q.StartRec K H 1 ω ∧ Q.PairAt K H (C K.Cb) ω)}) ≤
            2 * ENNReal.ofReal (Real.exp (-((A₀ + 7) * H.T))) := by
  refine ((weight_on_path A₀ J).and (change_prefix_three A₀ J)).use 0 ?_
  rintro hA hJ a κ 𝒞 w D up R CG y ha hκ - - hD hCG - hy ⟨⟨C, hC, hW⟩, hstep⟩
  refine ⟨C, hC, hW.imp_late 10 fun Cb hCb => ⟨1, one_pos, fun x hx b _ =>
    ⟨1 / (2 * (11 + 2 * J)), by positivity, fun cs hcs hcs' => ?_⟩⟩⟩
  have hJc : (11 + 2 * J) * cs ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hcs'
    linarith
  obtain ⟨u₁, hS⟩ := hstep Cb hCb 1 x hx (C Cb) (hC Cb)
  obtain ⟨u₂, h₂, hR⟩ := insert_ranges A₀ (by linarith) (κ := max κ 3) (le_max_right _ _) hJ hcs hJc
  refine ⟨max u₁ u₂, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF _ _ _ hu hT hTu hH hQ hw => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₁, g₂⟩ := hu
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hR _ H l kt n Ωs Q κ a ε N0 AF D 𝒞 g₂ hH hQ
  have hQ' := hQ.mono_pow (le_max_left κ 3) (by linarith)
  refine (measure_mono (t := (Q.Reach (stageOf w x CG θ Cb 𝒲 cV CL C4) H 0 ∩
    {ω | Q.LeftState (stageOf w x CG θ Cb 𝒲 cV CL C4) H 0 ω ∧
      ¬ Q.WeightAt (stageOf w x CG θ Cb 𝒲 cV CL C4) H (C Cb) ω}) ∪
    {ω : GridSpace (Site l) n Ωs | LocalGood H.h (H.u ^ (max κ 3)) 0 (H.u ^ (max κ 3))
        (nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1}ᶜ) ?_).trans ((measure_union_le _ _).trans ?_)
  · rintro ω ⟨h1, h2, h3⟩
    by_contra h4
    simp only [Set.mem_union, not_or, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_not, not_and] at h4
    obtain ⟨h5, h6⟩ := h4
    obtain ⟨h7, h8⟩ := h5 h1 h2
    exact h3 (hS θ cV CL 𝒲 C4 H l kt n Ωs Q A₀ a ε N0 AF g₁ hQ' r₁ r₂ ω h2 (r₃ ω) h6 h7 h8)
  · rw [two_mul]
    exact add_le_add hw r₄

/-- Two parts of size `e^{−(A₀+7)T}` are one unit at the exponent `A₀ + 6`. -/
theorem two_parts (A₀ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    2 * ENNReal.ofReal (Real.exp (-((A₀ + 7) * T))) ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 6) * T))) := by
  have h : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [h, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-((A₀ + 6) * T)) = Real.exp T * Real.exp (-((A₀ + 7) * T)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp T]) (Real.exp_pos _).le

/-- **(35.5) [eq:I5] at `i` on the path**, §35 [sec:compress]: the change at `i` keeps the kernel
and the field up to `e^{−L/32}` in the norm of the order `2k + 20`, except with probability
`e^{−(A₀+6)T}`. The constant of the logarithm is a function of the constant of the entries. -/
theorem pair_on_path (A₀ J : ℝ) : LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    ∃ C : ℝ → ℝ, (∀ Cb, 3 ≤ C Cb) ∧ AfterLegs A₀ J κ 𝒞 w a D up R CG y
      fun _ K H _ _ _ _ _ _ _ _ _ Q =>
        gridMeasure Q.P (Q.Reach K H 1 ∩ {ω | ¬ Q.PairAt K H (C K.Cb) ω}) ≤
          ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) := by
  refine (change_pair A₀ J).use 0 ?_
  rintro - - a κ 𝒞 w D up R CG y - - - - - - - - ⟨C, hC, h⟩
  refine ⟨C, hC, h.imp_late 0 fun Cb _ => ⟨1, one_pos, fun x _ b _ => ⟨1, one_pos, fun cs _ _ =>
    ⟨0, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF _ _ _ _ hT _ _ _ hw =>
      (measure_mono ?_).trans (hw.trans (two_parts A₀ hT))⟩⟩⟩⟩
  rintro ω ⟨h1, h2⟩
  exact ⟨fun j hj => h1 j (by omega), ((h1 1 le_rfl).left 0 rfl).state, fun h3 => h2 h3.2⟩

/-- **The gate of the change at `i`**, §35 [sec:compress]. -/
theorem change_gate : GateStmt ChangeClaim := by
  intro A₀ J
  refine (change_pair A₀ J).use 0 ?_
  rintro - - a κ 𝒞 w D up R CG y - - - - - - - - ⟨C, hC, h⟩
  refine h.imp_late 0 fun Cb _ => ⟨1, one_pos, fun x _ b _ => ⟨1, one_pos, fun cs _ _ =>
    ⟨0, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF _ _ _ _ hT _ _ _ hw =>
      (measure_mono ?_).trans (hw.trans ((two_parts A₀ hT).trans ?_))⟩⟩⟩
  · rintro ω ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun h4 => h3 h4.1⟩
  · refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
      (le_mul_of_one_le_left zero_le (by norm_num : (1 : ENNReal) ≤ 3))
    nlinarith

end AndersonEdge
