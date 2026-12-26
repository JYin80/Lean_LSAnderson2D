module

public import AndersonEdge.Discard.Caps
public import AndersonEdge.Discard.OneSided
public import AndersonEdge.Discard.Ratio
public import AndersonEdge.Discard.Numbers

/-!
# The first line of the trace estimate

The first line of (37.4) [eq:L25] on a leg, from a start node `js` at which the map is known, for
any number of columns.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The hypotheses of §37 [sec:discard] on a leg, a stopping index `τ`, a start node `js`, an event
`A` and a map `X` known at `js`. The columns are numbered by an arbitrary finite type. -/
structure DiscRun (c : LegLow) (S : LegStop) (KV KJ : ℝ) (ν : ℕ) (ε N0 AF Dt : ℝ) {l : ℕ}
    [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (τ : GridSpace (Site l) n Ωs → ℕ) (js : ℕ) (A : Set (GridSpace (Site l) n Ωs)) {ι : Type}
    [Fintype ι] (X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ) : Prop where
  /-- The sizes of the leg. -/
  adm : L.Adm c ε N0 AF Dt
  /-- `p = 1 + log L²`. -/
  volume : L.p = pVol l
  /-- The ordinary stops. -/
  stop : SrcStop S KV KJ ν L τ
  /-- The start is a node of the leg. -/
  start : js ≤ L.nT
  /-- The event is known at the start. -/
  event : MeasurableSet[gridPast (L.k₀ + js)] A
  /-- The map is known at the start. -/
  map : Measurable[gridPast (L.k₀ + js)] X

/-! ### Exits along a leg -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The first exit from a test, together with a given stop. -/
private theorem first_exit (L : Leg l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : L.IsStop τ)
    (hle : ∀ ω, τ ω ≤ L.nT) (js : ℕ) (bad : ℕ → GridSpace (Site l) n Ωs → Prop)
    (hb : ∀ j, js ≤ j → MeasurableSet[gridPast (L.k₀ + j)] {ω | bad j ω}) :
    ∃ σ : GridSpace (Site l) n Ωs → ℕ, L.IsStop σ ∧ (∀ ω, σ ω ≤ τ ω) ∧
      (∀ ω j, js ≤ j → j < σ ω → ¬ bad j ω) ∧
      ∀ ω j, j ≤ τ ω → (∀ i, js ≤ i → i < j → ¬ bad i ω) → j ≤ σ ω := by
  have hm := firstBad_measurable (gridPast (ι := Site l) (Ωs := Ωs)) gridPast_mono
    (fun j ω => js ≤ j ∧ bad j ω) L.nT L.k₀ (fun j => by
      by_cases h : js ≤ j
      · simpa [h] using hb j h
      · simp [h])
  refine ⟨fun ω => min (τ ω) (firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω),
    ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (min_le_left _ _) _).trans (hτ.2 ω)⟩,
    fun ω => min_le_left _ _, fun ω j h1 h2 h3 => ?_, fun ω j h1 h2 => ?_⟩
  · have h : {ω | min (τ ω) (firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω) ≤ j} =
        {ω | τ ω ≤ j} ∪ {ω | firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω ≤ j} := by
      ext ω; simp [min_le_iff]
    rw [h]
    exact MeasurableSet.union (hτ.1 j) (hm j)
  · have h4 := (firstBad_le_iff (fun j ω => js ≤ j ∧ bad j ω) L.nT ω j).2
      (Or.inr ⟨j, le_rfl, (h2.le.trans (min_le_left _ _)).trans (hle ω), h1, h3⟩)
    have h5 := lt_of_lt_of_le h2 (min_le_right _ _)
    omega
  · refine le_min h1 ?_
    by_contra h3
    rcases (firstBad_le_iff (fun j ω => js ≤ j ∧ bad j ω) L.nT ω _).1 le_rfl with
      h4 | ⟨i, h4, -, h5⟩
    · have := hle ω
      omega
    · exact h2 i h5.1 (by omega) h5.2

/-- The first node of a test. -/
private theorem first_first {p : ℕ → Prop} {js j : ℕ} (h1 : js ≤ j) (h2 : p j) :
    ∃ i, js ≤ i ∧ i ≤ j ∧ p i ∧ ∀ i', js ≤ i' → i' < i → ¬ p i' := by
  classical
  have h : ∃ i, js ≤ i ∧ p i := ⟨j, h1, h2⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, Nat.find_min' h ⟨h1, h2⟩, (Nat.find_spec h).2,
    fun i' h3 h4 h5 => Nat.find_min h h4 ⟨h3, h5⟩⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The alive flag at an earlier node, from the stop. -/
private theorem first_alive_le {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ}
    (h : L.AliveBefore τ) {ω : GridSpace (Site l) n Ωs} {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ τ ω)
    (h3 : (L.st ω j).1 = true) : (L.st ω i).1 = true := by
  rcases h1.lt_or_eq with h4 | h4
  · exact (h ω i (h4.trans_le h2)).1
  · rw [h4]; exact h3

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem first_time_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-! ### The facts at a node before the stop -/

/-- The facts at a node of the leg before the stop. -/
structure First_Node (S : LegStop) (KV KJ : ℝ) (ν : ℕ) (L : Leg l n Ωs)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop where
  /-- The hypotheses of the rates at the node. -/
  node : SrcNode S.gp S.sc KV KJ ν (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j)
  /-- The state is capped. -/
  capped : CappedPt (L.H0 ω) L.E L.γ S.gp.q ((l : ℝ) ^ 2) (L.st ω j).2 (L.t j)
  /-- The time of the node. -/
  time : 0 ≤ L.t j ∧ L.t j ≤ 1 + Real.log ((l : ℝ) ^ 2)

private theorem first_node_facts {c : LegLow} {S : LegStop} {low : Finset ℕ} (hS : S.Ok low)
    {KV KJ ε N0 AF Dt : ℝ} {ν : ℕ} {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt)
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : SrcStop S KV KJ ν L τ) {ω : GridSpace (Site l) n Ωs}
    {j : ℕ} (hj : j < τ ω) : First_Node S KV KJ ν L ω j := by
  have h1 := hτ.node hL hj
  have h2 := (leg_capped hS).2 l n Ωs L ω j (hτ.alive ω j hj).2
  rw [hτ.gp_eq] at h2
  refine ⟨h1, h2, h1.time, le_trans ?_ hL.time⟩
  exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data at a node are the data of the matrix, the potential and the time there. -/
private theorem first_dat (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    L.dat ω j = stateData' (L.H0 ω) L.E L.γ ((L.st ω j).2, L.t j) := by
  rw [Run.dat]

/-- The sizes of the leg in the form of the caps. -/
private theorem first_sizes {c : LegLow} {ε N0 AF Dt : ℝ} (hε : 0 < ε) {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (hp : L.p = pVol l) : 0 < L.γ ∧ L.γ ≤ 1 ∧ L.γ * L.uSize = 1 ∧
      1 ≤ L.uSize ∧ 1 / L.γ ≤ (l : ℝ) ^ 2 ∧ 1 ≤ (l : ℝ) ^ 2 ∧ L.uSize ≤ (l : ℝ) ^ 2 ∧
      Real.exp (L.p - 1) = (l : ℝ) ^ 2 ∧ L.uSize ≤ Real.exp L.p ∧ N0 ≤ L.Ng ∧
      (l : ℝ) ^ 2 ≤ L.Ng := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hL.grid
  have hu : 1 ≤ L.uSize := by
    unfold Leg.uSize
    rw [le_div_iff₀ g1]
    linarith
  obtain ⟨-, h2, -⟩ := Leg.sizes hε L hL
  have h3 : L.uSize ≤ (l : ℝ) ^ 2 := le_trans (by nlinarith) h2
  have h4 : 1 ≤ (l : ℝ) ^ 2 := hu.trans h3
  have h5 : Real.exp (L.p - 1) = (l : ℝ) ^ 2 := by
    rw [hp]
    unfold pVol
    rw [add_sub_cancel_left, Real.exp_log (by linarith)]
  refine ⟨g1, g2, mul_one_div_cancel g1.ne', hu, h3, h4, h3, h5, ?_, g4, ?_⟩
  · refine h3.trans (h5 ▸ Real.exp_le_exp.2 (by linarith))
  · exact g5.1

private theorem first_floorE_le_one (e : ℕ) {p : ℝ} (hp : 0 ≤ p) : floorE e p ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- `e^{−x} ≥ 1/(3V)` for `x ≤ p` and `e^{p−1} = V`. -/
private theorem first_floor_ge {p V x : ℝ} (hV : 0 < V) (hp : Real.exp (p - 1) = V) (hx : x ≤ p) :
    1 / (3 * V) ≤ Real.exp (-x) := by
  have h1 : Real.exp (-p) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  refine le_trans ?_ h1
  have h2 : Real.exp p = Real.exp 1 * V := by
    rw [← hp, ← Real.exp_add, add_sub_cancel]
  rw [Real.exp_neg, h2, ← one_div]
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp 1 ≤ 3 := by linarith
  gcongr

/-! ### Measurability -/

/-- The points of the measurability conditions: the map, the matrix at the start and the state. -/
abbrev First_Pts (l : ℕ) (ι : Type) : Type :=
  (Matrix (Site l) ι ℝ × {H : Matrix (Site l) (Site l) ℂ // RealSym H}) × ((Site l → ℝ) × ℝ)

/-- The sums in the map, the matrix at the start and the state are measurable. -/
private theorem first_meas_aux (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) {ι : Type} [Fintype ι] (fl : ℝ) :
    (Measurable fun q : First_Pts l ι =>
        sumN (stateData' q.1.2.val L.E L.γ q.2) (fun _ => 0) 0 q.1.1) ∧
      Measurable fun q : First_Pts l ι =>
        sumSe fl (stateData' q.1.2.val L.E L.γ q.2) (fun _ => 0) 0 q.1.1 := by
  obtain ⟨m1, m2, m3⟩ := (leg_measurable L hγ hB hz).1
  have hq : Measurable fun q : First_Pts l ι => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 := m1.comp hq
  have h2 := m2.comp hq
  have h3 := m3.comp hq
  have h4 : Measurable fun q : First_Pts l ι => (stateData' q.1.2.val L.E L.γ q.2).m :=
    measurable_const (a := 1 / L.γ)
  have hX : Measurable fun q : First_Pts l ι => q.1.1 := measurable_fst.comp measurable_fst
  have hA : Measurable fun _ : First_Pts l ι => (0 : Matrix ι ι ℂ) := measurable_const
  obtain ⟨-, k1, -, k2, -⟩ := disc_measurable h4 h1 h2 h3 (fun _ => 0) 0 hX hX hA fl 1 1 1 1
  exact ⟨k1, k2⟩

private theorem first_meas_ratio (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) {ι : Type} [Fintype ι] (fl h : ℝ) :
    Measurable fun q : First_Pts l ι => ratioS fl h q.1.1 (stateData' q.1.2.val L.E L.γ q.2) := by
  obtain ⟨k1, k2⟩ := first_meas_aux (ι := ι) L hγ hB hz fl
  exact k2.div (k1.add_const h)

private theorem first_meas_log (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) {ι : Type} [Fintype ι] (h : ℝ) :
    Measurable fun q : First_Pts l ι => logN h q.1.1 (stateData' q.1.2.val L.E L.γ q.2) := by
  obtain ⟨k1, -⟩ := first_meas_aux (ι := ι) L hγ hB hz 1
  exact Real.measurable_log.comp (k1.add_const h)

/-- Along the leg the ratio, `N₀ + S₀` and the first norms at a node are known there. -/
private theorem first_meas_node (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) {js j : ℕ} (hj : js ≤ j) {ι : Type} [Fintype ι]
    {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ} (hX : Measurable[gridPast (L.k₀ + js)] X)
    (fl h : ℝ) : Measurable[gridPast (L.k₀ + j)] (fun ω => ratioS fl h (X ω) (L.dat ω j)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => zeroOut (L.dat ω j) (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => firstSq (X ω)) := by
  obtain ⟨m1, m2, -⟩ := (leg_measurable L hγ hB hz).2 j
  have hX' : Measurable[gridPast (L.k₀ + j)] X := hX.mono (gridPast_mono (by omega)) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
  have hβ : Measurable fun ω => (L.dat ω j).β :=
    measurable_const (a := remVar L.γ (L.t j))
  have hu : Measurable fun ω => (L.dat ω j).m := measurable_const (a := 1 / L.γ)
  obtain ⟨k0, k1, k2, k3, -⟩ := disc_measurable (d := fun ω => L.dat ω j)
    hu hβ m1 m2 (fun _ => 0) 0 hX' hX' (A := fun _ => (0 : Matrix ι ι ℂ))
    measurable_const fl 1 1 1 1
  exact ⟨k3.div (k1.add_const h), k1.add k2, k0⟩

private theorem first_ms_le {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ} (hf : Measurable[m] f)
    (c : ℝ) : MeasurableSet[m] {ω | f ω ≤ c} := measurableSet_le hf measurable_const

private theorem first_ms_ge {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ} (hf : Measurable[m] f)
    (c : ℝ) : MeasurableSet[m] {ω | c ≤ f ω} := measurableSet_le measurable_const hf

/-! ### The variables at one state -/

/-- `B`, the ratio and the outputs at one state. -/
private theorem first_ratio_facts (d : RespData l) {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ)
    {fl h : ℝ} (hf : 0 ≤ fl) (hh : 0 < h) : 0 ≤ ratioS fl h X d ∧
      zeroOut d X ≤ (1 + ratioS fl h X d) * (sumN d (fun _ => 0) 0 X + h) ∧
      sumSe fl d (fun _ => 0) 0 X = ratioS fl h X d * (sumN d (fun _ => 0) 0 X + h) := by
  obtain ⟨h1, h2, h3, h4⟩ := sumSe_bounds d (fun _ => 0) 0 hf X
  have hB : 0 < sumN d (fun _ => 0) 0 X + h := by linarith
  have h5 : sumSe fl d (fun _ => 0) 0 X =
      ratioS fl h X d * (sumN d (fun _ => 0) 0 X + h) := by
    unfold ratioS
    rw [div_mul_cancel₀ _ hB.ne']
  refine ⟨div_nonneg (h2.trans h3) hB.le, ?_, h5⟩
  unfold zeroOut
  rw [one_add_mul, ← h5]
  linarith

/-- The total floor is at most `h = e^{−γB_*}`, and half of it over `h` is at most `1/2`. -/
private theorem first_scale_facts {γ B p u : ℝ} {e : ℕ} (hu : 0 < u) (hp : u ≤ Real.exp p)
    (hB : γ * B ≤ p) (h0 : 0 ≤ p) {f : ℝ} (hf : f ≤ u ^ e) :
    floorE e p * f ≤ Real.exp (-(γ * B)) ∧
      floorE e p * f / (2 * Real.exp (-(γ * B))) ≤ 1 / 2 := by
  have h1 := (floor_numeric e u p f hu hp hf).2.1
  have h2 : floorE e p * f ≤ Real.exp (-(γ * B)) :=
    h1.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨h2, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The ratio is at most `2` at the start. -/
private theorem first_start_ratio (d : RespData l) {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ)
    {fl h : ℝ} (hf : 0 ≤ fl) (hh : 0 < h) (h1 : zeroOut d X ≤ h) (h2 : fl * firstSq X ≤ h) :
    ratioS fl h X d ≤ 2 := by
  obtain ⟨g1, g2, g3, g4⟩ := sumSe_bounds d (fun _ => 0) 0 hf X
  unfold ratioS
  unfold zeroOut at h1
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem first_mono_fail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A A' S S' : Set Ω} {f g : ℝ} (h : μ (A' ∩ S') ≤ ENNReal.ofReal f * μ A')
    (hS : A ∩ S ⊆ A' ∩ S') (hA : A' ⊆ A) (hf : f ≤ g) : μ (A ∩ S) ≤ ENNReal.ofReal g * μ A :=
  (measure_mono hS).trans (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hf) (measure_mono hA)))

/-! ### Monotonicity in the constants, and the setting of §37.2 -/

private theorem first_adm_mono {c : LegLow} {ε ε' N0 N0' AF Dt : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF Dt) (hε : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF Dt := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.grid
  exact { h with
    grid := ⟨g1, g2, g3, hN.trans g4, g5⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.log_small.trans h1
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans h1⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans h1⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

private theorem first_start_mono {ε₂ ε₂' γ B v p u : ℝ} (h : StartRatios ε₂ γ B v p u) (hγ : 0 < γ)
    (h0 : 0 < ε₂) (h1 : ε₂ ≤ ε₂') : StartRatios ε₂' γ B v p u := by
  have hB : 0 < γ * B := (one_div_pos.2 h0).trans_le h.large
  have hB' : 0 < B := pos_of_mul_pos_right hB hγ.le
  exact ⟨(one_div_le_one_div_of_le h0 h1).trans h.large,
    h.length.trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg hB'.le (Real.sqrt_nonneg _))),
    h.square.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)), h.poly, h.size⟩

private theorem first_run_mono {c : LegLow} {S : LegStop} {KV KJ ε ε' N0 N0' AF Dt : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} {js : ℕ}
    {A : Set (GridSpace (Site l) n Ωs)} {ι : Type} [Fintype ι]
    {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ}
    (h : DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X) (hε : ε ≤ ε') (hN : N0' ≤ N0) :
    DiscRun c S KV KJ ν ε' N0' AF Dt L τ js A X :=
  ⟨first_adm_mono h.adm hε hN, h.volume, h.stop, h.start, h.event, h.map⟩

/-- The preliminary facts for the tests of §37.2 [sub:discard-2] along a leg. -/
structure First_Setup (L : Leg l n Ωs) (e : ℕ) (γ B v : ℝ) : Prop where
  /-- The width and the volume. -/
  width : 0 < L.γ ∧ L.γ ≤ 1 ∧ L.γ * L.uSize = 1 ∧ 1 ≤ L.uSize ∧ 1 / L.γ ≤ (l : ℝ) ^ 2 ∧
    1 ≤ (l : ℝ) ^ 2
  /-- The size `u`, the power `p` and the number of nodes. -/
  size : L.uSize ≤ (l : ℝ) ^ 2 ∧ Real.exp (L.p - 1) = (l : ℝ) ^ 2 ∧ L.uSize ≤ Real.exp L.p ∧
    (l : ℝ) ^ 2 ≤ L.Ng ∧ 1 ≤ L.p
  /-- The length is nonnegative. -/
  v_nonneg : 0 ≤ v
  /-- The floor. -/
  floor : 0 < floorE e L.p ∧ (1 / (3 * (l : ℝ) ^ 2)) ^ (e + 2) ≤ floorE e L.p ∧
    floorE e L.p ≤ 1
  /-- `h = e^{−γB_*}` is at least a power of the volume. -/
  h_ge : 1 / (3 * (l : ℝ) ^ 2) ≤ Real.exp (-(γ * B))

private theorem first_setup {c : LegLow} {S : LegStop} {KV KJ ε N0 AF Dt ε₂ γ B v : ℝ} {ν e : ℕ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} {js : ℕ}
    {A : Set (GridSpace (Site l) n Ωs)} {ι : Type}
    [Fintype ι] {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ} (hε : 0 < ε)
    (hR : DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X) (hv : L.t L.nT - L.t js ≤ v)
    (hs : StartRatios ε₂ γ B v L.p L.uSize) : First_Setup L e γ B v := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := first_sizes hε hR.adm hR.volume
  have hu0 : 0 < L.uSize := by linarith
  obtain ⟨f1, -, f2⟩ := floor_numeric e L.uSize L.p 0 hu0 s9 (by positivity)
  rw [s8] at f2
  exact ⟨⟨s1, s2, s3, s4, s5, s6⟩, ⟨s7, s8, s9, s11, hR.adm.one_le_p⟩,
    le_trans (sub_nonneg.2 (first_time_mono L hR.start)) hv,
    ⟨f1, f2, first_floorE_le_one e (zero_le_one.trans hR.adm.one_le_p)⟩,
    first_floor_ge (by linarith) s8 hs.size⟩

end Tools

/-! ### The three statements -/

set_option maxHeartbeats 1000000 in
-- the exit, the capped run and the damped inequality are one argument
/-- The variable `S₀/B` of §37.2 [sub:discard-2] stays below the ceiling `H = 100(1 + C₀)`: for
`N₀ + S₀ ≤ h`, `h = e^{−γB_*}`, at the start, contact has probability at most `C(1 + v)e^{−cu}`
relative to `A`. `C₀` depends on `K_V`, `K_J` only; the number of columns comes last. -/
theorem ratio_contact (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) : ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∃ C cs ε₂ ε : ℝ, 0 < C ∧ 0 < cs ∧ 0 < ε₂ ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ) (e : ℕ),
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (js : ℕ) (A : Set (GridSpace (Site l) n Ωs))
        (B v : ℝ) (ι : Type) [Fintype ι] (X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ),
        DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X → L.t L.nT - L.t js ≤ v →
        StartRatios ε₂ γ B v L.p L.uSize →
      gridMeasure P (A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e ∧
          zeroOut (L.dat ω js) (X ω) ≤ Real.exp (-(γ * B)) ∧
          ∃ j, js ≤ j ∧ j ≤ τ ω ∧ (L.st ω j).1 = true ∧
            exitH C0 ≤ ratioS (floorE e L.p) (Real.exp (-(γ * B))) (X ω) (L.dat ω j)}) ≤
        ENNReal.ofReal (C * (1 + v) * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨C0, hC0, HR⟩ := ratioS_rate KV KJ ν hν
  refine ⟨C0, hC0, fun S low hS γ hγ0 hγ1 => ?_⟩
  obtain ⟨⟨hV, -⟩, -⟩ := leg_capped hS
  have hq := hS.guard
  obtain ⟨C1, hC1, HR⟩ := HR S.gp S.sc S.δ S.Amp hV hq.1.le hq.2.1
  obtain ⟨ε₂, ε, cs, hε₂, hε, hcs, HN⟩ := first_numeric γ C0 C1 ⟨hγ0, hγ1⟩ hC0.le hC1
  refine ⟨8, cs, ε₂, ε, by norm_num, hcs, hε₂, hε, fun c Dt e => ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr, HC⟩ := first_caps S.gp.q ⟨hq.1.le, hq.2.1⟩ c.aH e
  obtain ⟨AF0, HM⟩ := damped_max cr a₀ a₂ Cr hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N1, HM⟩ := HM AF hAF
  refine ⟨max N1 2, ?_⟩
  intro l _ n Ωs _ P _ L τ js A B v ι _ X hR hv hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := first_sizes hε hR.adm hR.volume
  have hNg2 : 2 ≤ L.Ng := (le_max_right _ _).trans s10
  have hu0 : 0 < L.uSize := by linarith
  have hB' := hR.adm.base
  have hz := hR.adm.meas_z
  have hv0 : 0 ≤ v := le_trans (sub_nonneg.2 (first_time_mono L hR.start)) hv
  obtain ⟨n1, n2, n3, -⟩ := HN L.γ L.uSize v B L.p L.Ng s1 s3 (Leg.sizes hε L hR.adm).1 hv0
    (s7.trans s11) hs
  obtain ⟨h, hh⟩ : ∃ h, h = Real.exp (-(γ * B)) := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ Real.exp_pos _
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = floorE e L.p := ⟨_, rfl⟩
  have hfl0 : 0 < fl := hfl ▸ (floor_numeric e L.uSize L.p 0 hu0 s9 (by positivity)).1
  have hfl1 := (floor_numeric e L.uSize L.p 0 hu0 s9 (by positivity)).2.2
  rw [← hfl, s8] at hfl1
  have hfl2 : fl ≤ 1 := hfl ▸ first_floorE_le_one e (zero_le_one.trans hR.adm.one_le_p)
  have hh1 : 1 / (3 * (l : ℝ) ^ 2) ≤ h := hh ▸ first_floor_ge (by linarith) s8 hs.size
  rw [← hh, ← hfl]
  have hexH : 1 ≤ exitH C0 := by unfold exitH; linarith
  have hexH' : 100 ≤ exitH C0 := by unfold exitH; linarith
  -- the exit
  obtain ⟨σ, hσ, hστ, hσ1, hσ2⟩ := first_exit L hR.stop.stop hR.stop.le_nT js
    (fun j ω => exitH C0 ≤ ratioS fl h (X ω) (L.dat ω j)) (fun j hj => by
      exact first_ms_ge _ (first_meas_node L s1 hB' hz hj hR.map fl h).1 _)
  obtain ⟨A', hA'⟩ : ∃ A', A' = A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e ∧
    zeroOut (L.dat ω js) (X ω) ≤ h} := ⟨_, rfl⟩
  have hAm : MeasurableSet[gridPast (L.k₀ + js)] A' := by
    rw [hA']
    obtain ⟨-, k1, k0⟩ := first_meas_node L s1 hB' hz le_rfl hR.map fl h
    exact MeasurableSet.inter hR.event (MeasurableSet.inter (first_ms_le _ k0 _)
      (first_ms_le _ k1 _))
  have hRn : ∀ ω j, 0 ≤ ratioS fl h (X ω) (L.dat ω j) := fun ω j =>
    (first_ratio_facts _ _ hfl0.le hh0).1
  -- the capped run
  have hrun : CapRun cr a₀ a₂ Cr (C1 * L.γ * (exitH C0 ^ 2 + exitH C0 ^ 4)) L js σ A'
      X (fun θ d => ratioS fl h θ d) := by
    refine ⟨hσ, fun ω => (hστ ω).trans (hR.stop.le_nT ω), hAm, hR.map,
      first_meas_ratio L s1 hB' hz fl h,
      fun ω hω j h1 h2 => ?_, fun ω hω j h1 h2 => ?_⟩
    · have hf := first_node_facts hS hR.adm hR.stop (h2.trans_le (hστ ω))
      rw [hA'] at hω
      exact (HC l (L.H0 ω) L.E L.γ _ (L.t j) (L.st ω j).2 (hR.adm.norm ω) hR.adm.energy s1 s2 s6 s5
        le_rfl hf.time.1 hf.time.2 hf.capped ι (X ω) 0 fl h h
        (hω.2.1.trans (pow_le_pow_left₀ hu0.le s7 e)) hfl1 hfl2 hh1 hh1).1
    · have hf := first_node_facts hS hR.adm hR.stop (h2.trans_le (hστ ω))
      refine ((HR l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) hf.node _ rfl ι (X ω) fl h hfl0
        hh0).2).trans ?_
      have h3 := not_le.1 (hσ1 ω j h1 h2)
      have h4 := hRn ω j
      have h5 : ratioS fl h (X ω) (L.dat ω j) ^ 2 ≤ exitH C0 ^ 2 := by gcongr
      have h6 : ratioS fl h (X ω) (L.dat ω j) ^ 4 ≤ exitH C0 ^ 4 := by gcongr
      exact mul_le_mul_of_nonneg_left (add_le_add h5 h6) (mul_nonneg hC1.le s1.le)
  have key := HM c ε Dt l n Ωs P L js σ A' (Matrix (Site l) ι ℝ) X
    (fun θ d => ratioS fl h θ d) (C1 * L.γ * (exitH C0 ^ 2 + exitH C0 ^ 4)) v (exitH C0 / 200)
    (1 / 2) (C0 + 2) (first_adm_mono hR.adm le_rfl (le_max_left _ _)) hrun hR.start
    (by positivity) hv (by
      have : L.Ng⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hNg2
      linarith) (by norm_num) (by linarith) (by linarith) (fun ω _ => hRn ω js)
    (fun ω hω j h1 h2 => by
      have hf := first_node_facts hS hR.adm hR.stop (h2.trans_le (hστ ω))
      have h3 := (HR l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) hf.node _ rfl ι (X ω) fl h
        hfl0 hh0).1
      have h4 := not_le.1 (hσ1 ω j h1 h2)
      have h5 := hRn ω j
      rw [hA'] at hω
      have h6 := (first_scale_facts (e := e) hu0 s9 hs.size
        (by linarith [hR.adm.one_le_p]) hω.2.1).2
      rw [← hh, ← hfl] at h6
      have h7 : C1 * √L.γ * (1 + ratioS fl h (X ω) (L.dat ω j)) ^ 3 ≤ 1 :=
        le_trans (by gcongr) n1
      rw [← first_dat] at h3
      linarith)
  refine first_mono_fail key ?_ (by rw [hA']; exact Set.inter_subset_left) (le_trans ?_ n3)
  · rintro ω ⟨hA, h1, h2, j, h3, h4, h5, h6⟩
    have hω : ω ∈ A' := hA' ▸ ⟨hA, h1, h2⟩
    obtain ⟨i, i1, i2, i3, i4⟩ := first_first (p := fun j => exitH C0 ≤ ratioS fl h (X ω)
      (L.dat ω j)) h3 h6
    have i5 := hσ2 ω i (i2.trans h4) i4
    refine ⟨hω, i, i1, i5, ?_, ?_⟩
    · exact first_alive_le hR.stop.alive i2 h4 h5
    · have h7 := first_start_ratio (L.dat ω js) (X ω) hfl0.le hh0 h2 (by
        rw [hh, hfl]
        exact (first_scale_facts (e := e) hu0 s9 hs.size (by linarith [hR.adm.one_le_p]) h1).1)
      have h8 : Real.exp (-(1 / 2 * (L.t i - L.t js))) ≤ 1 := by
        refine Real.exp_le_one_iff.2 ?_
        linarith [first_time_mono L i1]
      have h9 := mul_le_mul_of_nonneg_right h8 (hRn ω js)
      have h10 : exitH C0 ≤ ratioS fl h (X ω) (L.dat ω i) := i3
      have h11 : Real.exp (-(1 / 2 * (L.t i - L.t js))) * ratioS fl h (X ω)
        (L.dat ω js) ≤ 1 * ratioS fl h (X ω) (L.dat ω js) := h9
      have h12 : (C0 + 2) / (1 / 2) = 2 * (C0 + 2) := by ring
      rw [h12]
      linarith
  · exact le_rfl

set_option maxHeartbeats 1000000 in
-- the exit, the capped run and the drift inequality are one argument
/-- `log B` rises by at most `γB_*/8` before the exit of `S₀/B`, §37.2 [sub:discard-2]; the failure
is `e^{−cu}` by `v/B_*² = o(1)`. -/
theorem log_rise (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (C0 : ℝ) (hC0 : 0 < C0) (S : LegStop)
    (low : Finset ℕ) (hS : S.Ok low) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1) :
    ∃ C cs ε₂ ε : ℝ, 0 < C ∧ 0 < cs ∧ 0 < ε₂ ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ) (e : ℕ),
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (js : ℕ) (A : Set (GridSpace (Site l) n Ωs))
        (B v : ℝ) (ι : Type) [Fintype ι] (X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ),
        DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X → L.t L.nT - L.t js ≤ v →
        StartRatios ε₂ γ B v L.p L.uSize →
      gridMeasure P (A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e ∧
          ∃ j, js ≤ j ∧ j ≤ τ ω ∧ (L.st ω j).1 = true ∧
            (∀ i, js ≤ i → i < j → ratioS (floorE e L.p) (Real.exp (-(γ * B))) (X ω)
              (L.dat ω i) < exitH C0) ∧
            logN (Real.exp (-(γ * B))) (X ω) (L.dat ω js) + γ * B / 8 <
              logN (Real.exp (-(γ * B))) (X ω) (L.dat ω j)}) ≤
        ENNReal.ofReal (C * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨⟨hV, -⟩, -⟩ := leg_capped hS
  have hq := hS.guard
  obtain ⟨C1, hC1, HR⟩ := logN_rate KV KJ ν hν S.gp S.sc S.δ S.Amp hV ⟨hq.1.le, hq.2.1⟩
  obtain ⟨ε₂, ε, cs, hε₂, hε, hcs, HN⟩ := first_numeric γ C0 C1 hγ hC0.le hC1
  refine ⟨4, cs, min ε₂ (1 / 16), ε, by norm_num, hcs, lt_min hε₂ (by norm_num), hε,
    fun c Dt e => ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr, HC⟩ := first_caps S.gp.q ⟨hq.1.le, hq.2.1⟩ c.aH e
  obtain ⟨AF0, HM⟩ := drift_max cr a₀ a₂ Cr hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N1, HM⟩ := HM AF hAF
  refine ⟨N1, ?_⟩
  intro l _ n Ωs _ P _ L τ js A B v ι _ X hR hv hs
  have hset := first_setup (e := e) hε hR hv hs
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, ⟨s7, s8, s9, s10, s11⟩, hv0, ⟨f1, f2, f3⟩, h1⟩ := hset
  have hB' := hR.adm.base
  have hz := hR.adm.meas_z
  have hlarge : 16 ≤ γ * B := le_trans (by
    rw [le_div_iff₀ (lt_min hε₂ (by norm_num))]
    linarith [min_le_right ε₂ (1 / 16 : ℝ)]) hs.large
  obtain ⟨-, -, -, n4, n5, -⟩ := HN L.γ L.uSize v B L.p L.Ng s1 s3 (Leg.sizes hε L hR.adm).1 hv0
    (s7.trans s10) (first_start_mono hs hγ.1 (lt_min hε₂ (by norm_num)) (min_le_left _ _))
  obtain ⟨h, hh⟩ : ∃ h, h = Real.exp (-(γ * B)) := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ Real.exp_pos _
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = floorE e L.p := ⟨_, rfl⟩
  rw [← hfl] at f1 f2 f3
  rw [← hh] at h1
  rw [← hh, ← hfl]
  obtain ⟨σ, hσ, hστ, hσ1, hσ2⟩ := first_exit L hR.stop.stop hR.stop.le_nT js
    (fun j ω => exitH C0 ≤ ratioS fl h (X ω) (L.dat ω j)) (fun j hj =>
      first_ms_ge _ (first_meas_node L s1 hB' hz hj hR.map fl h).1 _)
  obtain ⟨A', hA'⟩ : ∃ A', A' = A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e} := ⟨_, rfl⟩
  have hAm : MeasurableSet[gridPast (L.k₀ + js)] A' := by
    rw [hA']
    exact MeasurableSet.inter hR.event
      (first_ms_le _ (first_meas_node L s1 hB' hz le_rfl hR.map fl h).2.2 _)
  have hRn : ∀ ω j, 0 ≤ ratioS fl h (X ω) (L.dat ω j) := fun ω j =>
    (first_ratio_facts _ _ f1.le hh0).1
  have hexH : 1 ≤ exitH C0 := by unfold exitH; linarith
  have hrun : CapRun cr a₀ a₂ Cr (C1 * L.γ * exitH C0 ^ 2) L js σ A' X
      (fun θ d => logN h θ d) := by
    refine ⟨hσ, fun ω => (hστ ω).trans (hR.stop.le_nT ω), hAm, hR.map, first_meas_log L s1 hB' hz h,
      fun ω hω j h3 h4 => ?_, fun ω hω j h3 h4 => ?_⟩
    · have hf := first_node_facts hS hR.adm hR.stop (h4.trans_le (hστ ω))
      rw [hA'] at hω
      exact (HC l (L.H0 ω) L.E L.γ _ (L.t j) (L.st ω j).2 (hR.adm.norm ω) hR.adm.energy s1 s2 s6 s5
        le_rfl hf.time.1 hf.time.2 hf.capped ι (X ω) 0 fl h h
        (hω.2.trans (pow_le_pow_left₀ (by linarith) s7 e)) f2 f3 h1 h1).2.1
    · have hf := first_node_facts hS hR.adm hR.stop (h4.trans_le (hστ ω))
      refine ((HR l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) hf.node _ rfl ι (X ω) fl h f1
        hh0).2).trans ?_
      have h5 := not_le.1 (hσ1 ω j h3 h4)
      have h6 := hRn ω j
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h6 h5.le 2) (mul_nonneg hC1.le s1.le)
  have key := HM c ε Dt l n Ωs P L js σ A' (Matrix (Site l) ι ℝ) X
    (fun θ d => logN h θ d) (C1 * L.γ * exitH C0 ^ 2) (1 + v) (γ * B / 16)
    (C1 * √L.γ) hR.adm hrun hR.start (by positivity) (by linarith) (by linarith) (by
      have : L.Ng⁻¹ ≤ 1⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      rw [inv_one] at this
      linarith) (by positivity) (fun ω hω j h3 h4 => by
      have hf := first_node_facts hS hR.adm hR.stop (h4.trans_le (hστ ω))
      exact (HR l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) hf.node _ rfl ι (X ω) fl h f1
        hh0).1)
  refine first_mono_fail key ?_ (by rw [hA']; exact Set.inter_subset_left) n5
  rintro ω ⟨hA, h2, j, h3, h4, h5, h6, h7⟩
  have hω : ω ∈ A' := hA' ▸ ⟨hA, h2⟩
  refine ⟨hω, j, h3, hσ2 ω j h4 fun i i1 i2 => not_le.2 (h6 i i1 i2), h5, lt_of_le_of_lt ?_ h7⟩
  linarith

set_option maxHeartbeats 1000000 in
-- the two failures and the return to `N₀ + S₀` are one argument
/-- The first line of (37.4) [eq:L25]: from (37.3) [eq:L24] at the start node,
`N₀ + S₀ ≤ e^{−3γB_*/4}` at every node up to the stop, except with probability `C(1 + v)e^{−cu}`
relative to the event `A` of the past. The constants come before the scale `B_*`, the length and
the number of columns; the power `e` of `∑_i‖x_i‖₁² ≤ u^e` enters the parameters of the grid
only. -/
theorem first_line (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (S : LegStop) (low : Finset ℕ)
    (hS : S.Ok low) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1) :
    ∃ C cs ε₂ ε : ℝ, 0 < C ∧ 0 < cs ∧ 0 < ε₂ ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ) (e : ℕ),
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (js : ℕ) (A : Set (GridSpace (Site l) n Ωs))
        (B v : ℝ) (ι : Type) [Fintype ι] (X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ),
        DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X → L.t L.nT - L.t js ≤ v →
        StartRatios ε₂ γ B v L.p L.uSize →
      gridMeasure P (A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e ∧
          zeroOut (L.dat ω js) (X ω) ≤ Real.exp (-(γ * B)) ∧
          ∃ j, js ≤ j ∧ j ≤ τ ω ∧ (L.st ω j).1 = true ∧
            Real.exp (-(3 / 4 * (γ * B))) < zeroOut (L.dat ω j) (X ω)}) ≤
        ENNReal.ofReal (C * (1 + v) * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨C0, hC0, H1⟩ := ratio_contact KV KJ ν hν
  obtain ⟨C1, cs1, ε21, ε1, hC1, hcs1, hε21, hε1, H1⟩ := H1 S low hS γ hγ.1 hγ.2
  obtain ⟨C2, cs2, ε22, ε2, hC2, hcs2, hε22, hε2, H2⟩ := log_rise KV KJ ν hν C0 hC0 S low hS γ hγ
  obtain ⟨ε23, ε3, _, hε23, hε3, _, HN⟩ := first_numeric γ C0 1 hγ hC0.le one_pos
  have hm : 0 < min (min ε21 ε22) ε23 := lt_min (lt_min hε21 hε22) hε23
  have hm' : 0 < min (min ε1 ε2) ε3 := lt_min (lt_min hε1 hε2) hε3
  refine ⟨C1 + C2, min cs1 cs2, _, _, by positivity, lt_min hcs1 hcs2, hm, hm', fun c Dt e => ?_⟩
  obtain ⟨AF1, H1⟩ := H1 c Dt e
  obtain ⟨AF2, H2⟩ := H2 c Dt e
  refine ⟨max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ L τ js A B v ι _ X hR hv hs
  have hset := first_setup (e := e) hm' hR hv hs
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, ⟨s7, s8, s9, s10, s11⟩, hv0, ⟨f1, f2, f3⟩, h1⟩ := hset
  have a1 : min (min ε1 ε2) ε3 ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : min (min ε1 ε2) ε3 ≤ ε2 := (min_le_left _ _).trans (min_le_right _ _)
  have F1 := H1 l n Ωs P L τ js A B v ι X (first_run_mono hR a1 (le_max_left _ _)) hv
    (first_start_mono hs hγ.1 hm ((min_le_left _ _).trans (min_le_left _ _)))
  have F2 := H2 l n Ωs P L τ js A B v ι X (first_run_mono hR a2 (le_max_right _ _)) hv
    (first_start_mono hs hγ.1 hm ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨-, -, -, -, -, n6⟩ := HN L.γ L.uSize v B L.p L.Ng s1 s3
    ((one_div_le_one_div_of_le hm' (min_le_right _ _)).trans (Leg.sizes hm' L hR.adm).1) hv0
    (s7.trans s10) (first_start_mono hs hγ.1 hm (min_le_right _ _))
  obtain ⟨h, hh⟩ : ∃ h, h = Real.exp (-(γ * B)) := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ Real.exp_pos _
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = floorE e L.p := ⟨_, rfl⟩
  rw [← hfl] at f1
  rw [← hh, ← hfl] at F1 F2
  rw [← hh] at n6
  have hB3 := (measure_union_le _ _).trans (add_le_add F1 F2)
  rw [← hh]
  refine ((measure_mono ?_).trans hB3).trans ?_
  · rintro ω ⟨hA, h2, h3, j, h4, h5, h6, h7⟩
    by_cases hc : ∃ i, js ≤ i ∧ i ≤ j ∧ exitH C0 ≤ ratioS fl h (X ω) (L.dat ω i)
    · obtain ⟨i, i1, i2, i3⟩ := hc
      exact Or.inl ⟨hA, h2, h3, i, i1, i2.trans h5, first_alive_le hR.stop.alive i2 h5 h6, i3⟩
    · simp only [not_exists, not_and, not_le] at hc
      refine Or.inr ⟨hA, h2, j, h4, h5, h6, fun i i1 i2 => hc i i1 i2.le, ?_⟩
      by_contra h8
      rw [not_lt] at h8
      obtain ⟨r1, r2, -⟩ := first_ratio_facts (L.dat ω j) (X ω) f1.le hh0
      have r3 := hc j h4 le_rfl
      have p1 : 0 < sumN (L.dat ω j) (fun _ => 0) 0 (X ω) + h := by
        linarith [(sumSe_bounds (L.dat ω j) (fun _ => 0) 0 f1.le (X ω)).1]
      obtain ⟨q1, q2, -⟩ := sumSe_bounds (L.dat ω js) (fun _ => 0) 0 f1.le (X ω)
      have p2 : 0 < sumN (L.dat ω js) (fun _ => 0) 0 (X ω) + h := by linarith
      have p3 : sumN (L.dat ω js) (fun _ => 0) 0 (X ω) + h ≤ 2 * h := by
        unfold zeroOut at h3; linarith
      have p4 : sumN (L.dat ω j) (fun _ => 0) 0 (X ω) + h ≤ 2 * h * Real.exp (γ * B / 8) := by
        unfold logN at h8
        have p5 := Real.exp_le_exp.2 h8
        rw [Real.exp_add, Real.exp_log p1, Real.exp_log p2] at p5
        exact p5.trans (mul_le_mul_of_nonneg_right p3 (Real.exp_pos _).le)
      have p6 : zeroOut (L.dat ω j) (X ω) ≤ (1 + exitH C0) * (2 * h * Real.exp (γ * B / 8)) :=
        r2.trans (mul_le_mul (by linarith) p4 p1.le (by linarith))
      linarith
  · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have e1 : ∀ x, min cs1 cs2 ≤ x → Real.exp (-(x * L.uSize)) ≤
        Real.exp (-(min cs1 cs2 * L.uSize)) := fun x hx =>
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx (by linarith)))
    have e2 := e1 _ (min_le_left _ _)
    have e3 := e1 _ (min_le_right _ _)
    calc _ ≤ C1 * (1 + v) * Real.exp (-(min cs1 cs2 * L.uSize)) +
          C2 * (1 + v) * Real.exp (-(min cs1 cs2 * L.uSize)) := by
          gcongr
          exact le_mul_of_one_le_right hC2.le (by linarith)
      _ = _ := by ring

end AndersonEdge
