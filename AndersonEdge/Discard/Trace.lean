module

public import AndersonEdge.Discard.First

/-!
# The trace estimate for a discarded map

(37.4) [eq:L25] on a leg from a start node: the absolute diagonal, the Hilbert–Schmidt norm, and the
three lines together. The number of columns comes after all constants.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The conclusion (37.4) [eq:L25] at the node `j` for a map `X` known at the node `js`:
`N₀ + S₀ ≤ e^{−3γB_*/4}` and `‖Z‖_HS + ∑_i|Z_ii| ≤ e^{−γB_*/2}` for `Z = Xᵗ(G_j − G_{js})X`. -/
structure DiscGood {l : ℕ} [NeZero l] {ι : Type} [Fintype ι] (ds d : RespData l) (γ B : ℝ)
    (X : Matrix (Site l) ι ℝ) : Prop where
  /-- The first line. -/
  first : zeroOut d X ≤ Real.exp (-(3 / 4 * (γ * B)))
  /-- The second and third lines. -/
  pair : √(hsSq (gramMat d X - gramMat ds X)) + ∑ i, ‖(gramMat d X - gramMat ds X) i i‖ ≤
    Real.exp (-(γ * B / 2))

/-! ### Tools along a leg -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The first exit from a test, together with a given stop. -/
private theorem discTrace_exit (L : Leg l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ}
    (hτ : L.IsStop τ) (hle : ∀ ω, τ ω ≤ L.nT) (js : ℕ) (bad : ℕ → GridSpace (Site l) n Ωs → Prop)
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

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The alive flag at an earlier node, from the stop. -/
private theorem discTrace_alive_le {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ}
    (h : L.AliveBefore τ) {ω : GridSpace (Site l) n Ωs} {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ τ ω)
    (h3 : (L.st ω j).1 = true) : (L.st ω i).1 = true := by
  rcases h1.lt_or_eq with h4 | h4
  · exact (h ω i (h4.trans_le h2)).1
  · rw [h4]; exact h3

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data at a node are the data of the matrix, the potential and the time there. -/
private theorem discTrace_dat (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    L.dat ω j = stateData' (L.H0 ω) L.E L.γ ((L.st ω j).2, L.t j) := by
  rw [Run.dat]

/-- The facts at a node before the stop. -/
private theorem discTrace_node {c : LegLow} {S : LegStop} {low : Finset ℕ} (hS : S.Ok low)
    {KV KJ ε N0 AF Dt : ℝ} {ν : ℕ} {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt)
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : SrcStop S KV KJ ν L τ) {ω : GridSpace (Site l) n Ωs}
    {j : ℕ} (hj : j < τ ω) : First_Node S KV KJ ν L ω j := by
  have h1 := hτ.node hL hj
  have h2 := (leg_capped hS).2 l n Ωs L ω j (hτ.alive ω j hj).2
  rw [hτ.gp_eq] at h2
  refine ⟨h1, h2, h1.time, le_trans ?_ hL.time⟩
  exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))

/-- `e^{−x} ≥ 1/(3V)` for `x ≤ p` and `e^{p−1} = V`. -/
private theorem discTrace_floor_ge {p V x : ℝ} (hV : 0 < V) (hp : Real.exp (p - 1) = V)
    (hx : x ≤ p) : 1 / (3 * V) ≤ Real.exp (-x) := by
  refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg hx))
  have h2 : Real.exp p = Real.exp 1 * V := by
    rw [← hp, ← Real.exp_add, add_sub_cancel]
  rw [Real.exp_neg, h2, ← one_div]
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp 1 ≤ 3 := by linarith
  gcongr

/-- The sizes, the length and the floor for the tests of §37.2 [sub:discard-2] along a leg. -/
private theorem discTrace_setup {c : LegLow} {S : LegStop} {KV KJ ε N0 AF Dt ε₂ γ B v : ℝ}
    {ν e : ℕ} {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} {js : ℕ}
    {A : Set (GridSpace (Site l) n Ωs)} {ι : Type}
    [Fintype ι] {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ} (hε : 0 < ε)
    (hR : DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X) (hv : L.t L.nT - L.t js ≤ v)
    (hs : StartRatios ε₂ γ B v L.p L.uSize) : First_Setup L e γ B v := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hR.adm.grid
  have hu : 1 ≤ L.uSize := by
    unfold Leg.uSize
    rw [le_div_iff₀ g1]
    linarith
  obtain ⟨-, h2, -⟩ := Leg.sizes hε L hR.adm
  have h3 : L.uSize ≤ (l : ℝ) ^ 2 := le_trans (by nlinarith) h2
  have h4 : 1 ≤ (l : ℝ) ^ 2 := hu.trans h3
  have h5 : Real.exp (L.p - 1) = (l : ℝ) ^ 2 := by
    rw [hR.volume]
    unfold pVol
    rw [add_sub_cancel_left, Real.exp_log (by linarith)]
  have h6 : L.uSize ≤ Real.exp L.p := h3.trans (h5 ▸ Real.exp_le_exp.2 (by linarith))
  have h7 : 1 ≤ L.p := hR.adm.one_le_p
  obtain ⟨f1, -, f2⟩ := floor_numeric e L.uSize L.p 0 (by linarith) h6 (by positivity)
  rw [h5] at f2
  have h8 : L.t js ≤ L.t L.nT :=
    L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left hR.start _)))
  exact ⟨⟨g1, g2, mul_one_div_cancel g1.ne', hu, h3, h4⟩, ⟨h3, h5, h6, g5.1, h7⟩, by linarith,
    ⟨f1, f2, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩,
    discTrace_floor_ge (by linarith) h5 hs.size⟩

/-! ### Measurability -/

/-- The points of the measurability conditions: the map, the subtracted matrix, the matrix at the
start of the leg and the state. -/
abbrev Trace_Pts (l : ℕ) (ι : Type) : Type :=
  ((Matrix (Site l) ι ℝ × Matrix ι ι ℂ) × {H : Matrix (Site l) (Site l) ℂ // RealSym H}) ×
    ((Site l → ℝ) × ℝ)

/-- The roots of §37.2 [sub:discard-2] are measurable in the map, the subtracted matrix, the matrix
at the start of the leg and the state. -/
private theorem discTrace_meas_roots (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) {ι : Type} [Fintype ι] (fl th : ℝ) :
    (Measurable fun q : Trace_Pts l ι =>
        diagRoot fl q.1.1.1 q.1.1.2 (stateData' q.1.2.val L.E L.γ q.2)) ∧
      Measurable fun q : Trace_Pts l ι =>
        hsRoot th q.1.1.1 q.1.1.2 (stateData' q.1.2.val L.E L.γ q.2) := by
  obtain ⟨m1, m2, m3⟩ := (leg_measurable L hγ hB hz).1
  have hq : Measurable fun q : Trace_Pts l ι => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hp : Measurable fun q : Trace_Pts l ι => q.1.1 := measurable_fst.comp measurable_fst
  have h1 := m1.comp hq
  have h2 := m2.comp hq
  have h3 := m3.comp hq
  have h4 : Measurable fun q : Trace_Pts l ι => (stateData' q.1.2.val L.E L.γ q.2).m :=
    measurable_const (a := 1 / L.γ)
  have hX : Measurable fun q : Trace_Pts l ι => q.1.1.1 := measurable_fst.comp hp
  have hA : Measurable fun q : Trace_Pts l ι => q.1.1.2 := measurable_snd.comp hp
  obtain ⟨-, -, -, -, -, -, k1, k2, -⟩ := disc_measurable h4 h1 h2 h3 (fun _ => 0) 0 hX hX hA
    fl th 1 1 1
  exact ⟨k1, k2⟩

/-- Along the leg `N₀ + S₀`, the first norms and `XᵗGX` at a node are known there. -/
private theorem discTrace_meas_node (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) {js j : ℕ} (hj : js ≤ j) {ι : Type} [Fintype ι]
    {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ}
    (hX : Measurable[gridPast (L.k₀ + js)] X) :
    Measurable[gridPast (L.k₀ + j)] (fun ω => zeroOut (L.dat ω j) (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => firstSq (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] fun ω => (X ω, gramMat (L.dat ω j) (X ω)) := by
  obtain ⟨m1, m2, -⟩ := (leg_measurable L hγ hB hz).2 j
  have hX' : Measurable[gridPast (L.k₀ + j)] X := hX.mono (gridPast_mono (by omega)) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
  have hβ : Measurable fun ω => (L.dat ω j).β :=
    measurable_const (a := remVar L.γ (L.t j))
  have hu : Measurable fun ω => (L.dat ω j).m := measurable_const (a := 1 / L.γ)
  obtain ⟨k0, k1, k2, -, k3, -⟩ := disc_measurable (d := fun ω => L.dat ω j)
    hu hβ m1 m2 (fun _ => 0) 0 hX' hX' (A := fun _ => (0 : Matrix ι ι ℂ))
    measurable_const 1 1 1 1 1
  exact ⟨k1.add k2, k0, hX'.prodMk k3⟩

private theorem discTrace_ms_le {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : Measurable[m] f) (c : ℝ) : MeasurableSet[m] {ω | f ω ≤ c} :=
  measurableSet_le hf measurable_const

private theorem discTrace_ms_gt {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : Measurable[m] f) (c : ℝ) : MeasurableSet[m] {ω | c < f ω} :=
  measurableSet_lt measurable_const hf

/-! ### The two roots at one state -/

/-- At the subtracted matrix `A = XᵗGX` the roots are `S₀` with floors and `τ`. -/
private theorem discTrace_gram_self {ι : Type} [Fintype ι] (d : RespData l)
    (X : Matrix (Site l) ι ℝ) (fl : ℝ) {th : ℝ} (hth : 0 ≤ th) :
    diagRoot fl X (gramMat d X) d = sumSe fl d (fun _ => 0) 0 X ∧
      hsRoot th X (gramMat d X) d = th := by
  constructor
  · unfold diagRoot sumSe
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  · unfold hsRoot hsSq
    simp [Real.sqrt_sq hth]

/-- The absolute diagonal and the Hilbert–Schmidt norm of `XᵗGX − A` are at most the roots. -/
private theorem discTrace_le_roots {ι : Type} [Fintype ι] (d : RespData l)
    (X : Matrix (Site l) ι ℝ) (A : Matrix ι ι ℂ) (fl th : ℝ) :
    ∑ i, ‖(gramMat d X - A) i i‖ ≤ diagRoot fl X A d ∧
      √(hsSq (gramMat d X - A)) ≤ hsRoot th X A d := by
  constructor
  · refine Finset.sum_le_sum fun i _ => Real.le_sqrt_of_sq_le ?_
    have h1 : 0 ≤ outF d (fun _ => 0) 0 false (colC X i) := by
      unfold outF
      exact Even.pow_nonneg (by decide) _
    rw [Matrix.sub_apply]
    linarith [sq_nonneg (fl * (∑ y, |X y i|) ^ 2)]
  · exact Real.sqrt_le_sqrt (by linarith [sq_nonneg th])

/-! ### Monotonicity -/

private theorem discTrace_mono_fail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A A' S S' : Set Ω} {f g : ℝ} (h : μ (A' ∩ S') ≤ ENNReal.ofReal f * μ A')
    (hS : A ∩ S ⊆ A' ∩ S') (hA : A' ⊆ A) (hf : f ≤ g) : μ (A ∩ S) ≤ ENNReal.ofReal g * μ A :=
  (measure_mono hS).trans (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hf) (measure_mono hA)))

private theorem discTrace_start_mono {ε₂ ε₂' γ B v p u : ℝ} (h : StartRatios ε₂ γ B v p u)
    (hγ : 0 < γ) (h0 : 0 < ε₂) (h1 : ε₂ ≤ ε₂') : StartRatios ε₂' γ B v p u := by
  have hB : 0 < γ * B := (one_div_pos.2 h0).trans_le h.large
  have hB' : 0 < B := pos_of_mul_pos_right hB hγ.le
  exact ⟨(one_div_le_one_div_of_le h0 h1).trans h.large,
    h.length.trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg hB'.le (Real.sqrt_nonneg _))),
    h.square.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)), h.poly, h.size⟩

private theorem discTrace_run_mono {c : LegLow} {S : LegStop} {KV KJ ε ε' N0 N0' AF Dt : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} {js : ℕ}
    {A : Set (GridSpace (Site l) n Ωs)} {ι : Type} [Fintype ι]
    {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ}
    (h : DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X) (hε : ε ≤ ε') (hN : N0' ≤ N0) :
    DiscRun c S KV KJ ν ε' N0' AF Dt L τ js A X := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.adm.grid.1).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.adm.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.adm.grid
  exact ⟨{ h.adm with
    grid := ⟨g1, g2, g3, hN.trans g4, g5⟩
    p_small := h.adm.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.adm.log_small.trans h1
    bi_small := ⟨h.adm.bi_small.1, h.adm.bi_small.2.trans h1⟩
    bs_small := ⟨h.adm.bs_small.1, h.adm.bs_small.2.trans h1⟩
    ei_small := ⟨h.adm.ei_small.1, h.adm.ei_small.2.trans hε⟩ },
    h.volume, h.stop, h.start, h.event, h.map⟩

end Tools

/-! ### The three statements -/

set_option maxHeartbeats 1000000 in
-- the exit, the capped run and the drift inequality are one argument
/-- The absolute diagonal of (37.4) [eq:L25]: while the first line holds,
`∑_i|Z_ii| ≤ e^{−γB_*/2}/2`, except with probability `Ce^{−cu}` relative to `A`. -/
theorem diag_line (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (S : LegStop) (low : Finset ℕ)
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
            (∀ i, js ≤ i → i < j →
              zeroOut (L.dat ω i) (X ω) ≤ Real.exp (-(3 / 4 * (γ * B)))) ∧
            Real.exp (-(γ * B / 2)) / 2 <
              ∑ i, ‖(gramMat (L.dat ω j) (X ω) - gramMat (L.dat ω js) (X ω)) i i‖}) ≤
        ENNReal.ofReal (C * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨⟨hV, -⟩, -⟩ := leg_capped hS
  have hq := hS.guard
  obtain ⟨C1, hC1, HR⟩ := diagRoot_rate KV KJ ν hν S.gp S.sc S.δ S.Amp hV ⟨hq.1.le, hq.2.1⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (C1 + 1) ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hCa : C1 ≤ C := by rw [hC]; nlinarith
  have hCb : C1 ^ 2 ≤ C := by rw [hC]; nlinarith
  obtain ⟨ε₂, hε₂, HN⟩ := diag_numeric γ C hγ hC0
  refine ⟨4, 1, ε₂, 1, by norm_num, one_pos, hε₂, one_pos, fun c Dt e => ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr, HC⟩ := first_caps S.gp.q ⟨hq.1.le, hq.2.1⟩ c.aH e
  obtain ⟨AF0, HM⟩ := drift_max cr a₀ a₂ Cr hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N1, HM⟩ := HM AF hAF
  refine ⟨N1, ?_⟩
  intro l _ n Ωs _ P _ L τ js A B v ι _ X hR hv hs
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, ⟨s7, s8, s9, s10, s11⟩, hv0, ⟨f1, f2, f3⟩, h1⟩ :=
    discTrace_setup (e := e) one_pos hR hv hs
  have hsc : 0 < γ * B := (one_div_pos.2 hε₂).trans_le hs.large
  have hB' := hR.adm.base
  have hz := hR.adm.meas_z
  obtain ⟨n1, n2, n3⟩ := HN L.γ L.uSize v B L.p L.Ng s1 s3 s4 hv0 (s7.trans s10)
    (s8.trans_le s10) hs
  obtain ⟨q, hq'⟩ : ∃ q, q = Real.exp (-(3 / 4 * (γ * B))) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq' ▸ Real.exp_pos _
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = floorE e L.p := ⟨_, rfl⟩
  have hff : ∀ ω, firstSq (X ω) ≤ L.uSize ^ e → fl * firstSq (X ω) ≤ Real.exp (-(γ * B)) :=
    fun ω h => hfl ▸ (floor_numeric e L.uSize L.p _ (by linarith) s9 h).2.1.trans
      (Real.exp_le_exp.2 (by linarith [hs.size]))
  have hhq : Real.exp (-(γ * B)) ≤ q := by
    rw [hq']; exact Real.exp_le_exp.2 (by linarith)
  rw [← hfl] at f1 f2 f3
  rw [← hq'] at n1 n2
  rw [← hq']
  -- the exit from the first line
  obtain ⟨σ, hσ, hστ, hσ1, hσ2⟩ := discTrace_exit L hR.stop.stop hR.stop.le_nT js
    (fun j ω => q < zeroOut (L.dat ω j) (X ω)) (fun j hj =>
      discTrace_ms_gt _ (discTrace_meas_node L s1 hB' hz hj hR.map).1 _)
  obtain ⟨-, k0, kp⟩ := discTrace_meas_node L s1 hB' hz le_rfl hR.map
  obtain ⟨A', hA'⟩ : ∃ A', A' = A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e} := ⟨_, rfl⟩
  have hAm : MeasurableSet[gridPast (L.k₀ + js)] A' := by
    rw [hA']
    exact MeasurableSet.inter hR.event (discTrace_ms_le _ k0 _)
  have hSe : ∀ ω ∈ A', ∀ j, js ≤ j → j < σ ω →
      0 ≤ sumSe fl (L.dat ω j) (fun _ => 0) 0 (X ω) ∧
      sumN (L.dat ω j) (fun _ => 0) 0 (X ω) + sumSe fl (L.dat ω j) (fun _ => 0) 0 (X ω) ≤ 2 * q ∧
      0 ≤ sumN (L.dat ω j) (fun _ => 0) 0 (X ω) := by
    intro ω hω j h3 h4
    rw [hA'] at hω
    obtain ⟨g1, g2, g3, g4⟩ := sumSe_bounds (L.dat ω j) (fun _ => 0) 0 f1.le (X ω)
    have g5 := not_lt.1 (hσ1 ω j h3 h4)
    have g6 := hff ω hω.2
    unfold zeroOut at g5
    exact ⟨g2.trans g3, by linarith, g1⟩
  have hrate : ∀ ω j, j < σ ω → _ := fun ω j h4 =>
    HR l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j)
      (discTrace_node hS hR.adm hR.stop (h4.trans_le (hστ ω))).node (L.dat ω j)
      (discTrace_dat L ω j) ι (X ω) (gramMat (L.dat ω js) (X ω)) fl f1
  -- the capped run
  have hrun : CapRun cr a₀ a₂ Cr (C * L.γ * (2 * q) ^ 2) L js σ A'
      (fun ω => (X ω, gramMat (L.dat ω js) (X ω))) (fun θ d => diagRoot fl θ.1 θ.2 d) := by
    refine ⟨hσ, fun ω => (hστ ω).trans (hR.stop.le_nT ω), hAm, kp,
      (discTrace_meas_roots L s1 hB' hz fl 1).1, fun ω hω j h3 h4 => ?_, fun ω hω j h3 h4 => ?_⟩
    · have hf := discTrace_node hS hR.adm hR.stop (h4.trans_le (hστ ω))
      rw [hA'] at hω
      exact (HC l (L.H0 ω) L.E L.γ _ (L.t j) (L.st ω j).2 (hR.adm.norm ω) hR.adm.energy s1 s2 s6 s5
        le_rfl hf.time.1 hf.time.2 hf.capped ι (X ω) (gramMat (L.dat ω js) (X ω)) fl _ _
        (hω.2.trans (pow_le_pow_left₀ (by linarith) s7 e)) f2 f3 h1 h1).2.2.1
    · obtain ⟨g1, g2, g3⟩ := hSe ω hω j h3 h4
      have h6 := (hrate ω j h4).2.trans (mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_left g3) g2) (by positivity : 0 ≤ C1 * √L.γ))
      refine ((Real.sqrt_le_left (by positivity)).1 h6).trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt s1.le]
      gcongr
  have key := HM c 1 Dt l n Ωs P L js σ A' (Matrix (Site l) ι ℝ × Matrix ι ι ℂ)
    (fun ω => (X ω, gramMat (L.dat ω js) (X ω))) (fun θ d => diagRoot fl θ.1 θ.2 d)
    (C * L.γ * (2 * q) ^ 2) (1 + v) (Real.exp (-(γ * B / 2)) / 8)
    (C * (2 * q)) hR.adm hrun hR.start (by positivity) (by linarith) (by linarith) n3
    (by positivity) (fun ω hω j h3 h4 => by
      obtain ⟨g1, g2, g3⟩ := hSe ω hω j h3 h4
      exact (hrate ω j h4).1.trans (mul_le_mul hCa g2 (add_nonneg g3 g1) hC0.le))
  refine discTrace_mono_fail key ?_ (by rw [hA']; exact Set.inter_subset_left)
    (by rw [one_mul]; exact n2)
  rintro ω ⟨hA, h2, h2', j, h3, h4, h5, h6, h7⟩
  have hω : ω ∈ A' := hA' ▸ ⟨hA, h2⟩
  refine ⟨hω, j, h3, hσ2 ω j h4 fun i i1 i2 => not_lt.2 (h6 i i1 i2), h5, ?_⟩
  have h8 := (discTrace_gram_self (L.dat ω js) (X ω) fl zero_le_one).1
  have h9 := (discTrace_le_roots (L.dat ω j) (X ω) (gramMat (L.dat ω js) (X ω)) fl 1).1
  obtain ⟨g1, g2, g3, g4⟩ := sumSe_bounds (L.dat ω js) (fun _ => 0) 0 f1.le (X ω)
  have g5 := hff ω h2
  unfold zeroOut at h2'
  dsimp only
  rw [h8]
  linarith

set_option maxHeartbeats 1000000 in
-- the exit, the capped run and the drift inequality are one argument
/-- The Hilbert–Schmidt norm of (37.4) [eq:L25], with `τ = e^{−2γB_*/3}`: while the first line
holds, `‖Z‖_HS ≤ e^{−γB_*/2}/2`, except with probability `Ce^{−cu}` relative to `A`. -/
theorem hs_line (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (S : LegStop) (low : Finset ℕ)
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
          ∃ j, js ≤ j ∧ j ≤ τ ω ∧ (L.st ω j).1 = true ∧
            (∀ i, js ≤ i → i < j →
              zeroOut (L.dat ω i) (X ω) ≤ Real.exp (-(3 / 4 * (γ * B)))) ∧
            Real.exp (-(γ * B / 2)) / 2 <
              √(hsSq (gramMat (L.dat ω j) (X ω) - gramMat (L.dat ω js) (X ω)))}) ≤
        ENNReal.ofReal (C * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨⟨hV, -⟩, -⟩ := leg_capped hS
  have hq := hS.guard
  obtain ⟨C1, hC1, HR⟩ := hsRoot_rate KV KJ ν S.gp S.sc S.δ S.Amp hV ⟨hq.1.le, hq.2.1⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (C1 + 1) ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hCb : C1 ^ 2 ≤ C := by rw [hC]; nlinarith
  obtain ⟨ε21, hε21, HN⟩ := diag_numeric γ C hγ hC0
  obtain ⟨ε22, hε22, HN'⟩ := hs_numeric γ C1 hγ hC1
  have hm : 0 < min ε21 ε22 := lt_min hε21 hε22
  refine ⟨4, 1, _, 1, by norm_num, one_pos, hm, one_pos, fun c Dt e => ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr, HC⟩ := first_caps S.gp.q ⟨hq.1.le, hq.2.1⟩ c.aH e
  obtain ⟨AF0, HM⟩ := drift_max cr a₀ a₂ Cr hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N1, HM⟩ := HM AF hAF
  refine ⟨N1, ?_⟩
  intro l _ n Ωs _ P _ L τ js A B v ι _ X hR hv hs
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, ⟨s7, s8, s9, s10, s11⟩, hv0, ⟨f1, f2, f3⟩, h1⟩ :=
    discTrace_setup (e := e) one_pos hR hv hs
  have hsc : 0 < γ * B := (one_div_pos.2 hm).trans_le hs.large
  have h1' : 1 / (3 * (l : ℝ) ^ 2) ≤ Real.exp (-(2 / 3 * (γ * B))) :=
    discTrace_floor_ge (by linarith) s8 (by linarith [hs.size])
  have hB' := hR.adm.base
  have hz := hR.adm.meas_z
  obtain ⟨-, n2, n3⟩ := HN L.γ L.uSize v B L.p L.Ng s1 s3 s4 hv0 (s7.trans s10) (s8.trans_le s10)
    (discTrace_start_mono hs hγ.1 hm (min_le_left _ _))
  obtain ⟨n1, -, -⟩ := HN' L.γ L.uSize v B L.p s1 s3 s4 hv0
    (discTrace_start_mono hs hγ.1 hm (min_le_right _ _))
  obtain ⟨q, hq'⟩ : ∃ q, q = Real.exp (-(3 / 4 * (γ * B))) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq' ▸ Real.exp_pos _
  obtain ⟨th, hth⟩ : ∃ th, th = Real.exp (-(2 / 3 * (γ * B))) := ⟨_, rfl⟩
  have hth0 : 0 < th := hth ▸ Real.exp_pos _
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = floorE e L.p := ⟨_, rfl⟩
  rw [← hfl] at f1 f2 f3
  rw [← hq'] at n1 n2
  rw [← hth] at n1 h1'
  rw [← hq']
  -- the exit from the first line
  obtain ⟨σ, hσ, hστ, hσ1, hσ2⟩ := discTrace_exit L hR.stop.stop hR.stop.le_nT js
    (fun j ω => q < zeroOut (L.dat ω j) (X ω)) (fun j hj =>
      discTrace_ms_gt _ (discTrace_meas_node L s1 hB' hz hj hR.map).1 _)
  obtain ⟨-, k0, kp⟩ := discTrace_meas_node L s1 hB' hz le_rfl hR.map
  obtain ⟨A', hA'⟩ : ∃ A', A' = A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e} := ⟨_, rfl⟩
  have hAm : MeasurableSet[gridPast (L.k₀ + js)] A' := by
    rw [hA']
    exact MeasurableSet.inter hR.event (discTrace_ms_le _ k0 _)
  have hSe : ∀ ω j, js ≤ j → j < σ ω → 0 ≤ sumS (L.dat ω j) (fun _ => 0) 0 (X ω) ∧
      sumS (L.dat ω j) (fun _ => 0) 0 (X ω) ≤ q ∧ sumN (L.dat ω j) (fun _ => 0) 0 (X ω) ≤ q := by
    intro ω j h3 h4
    obtain ⟨g1, g2, g3, g4⟩ := sumSe_bounds (L.dat ω j) (fun _ => 0) 0 f1.le (X ω)
    have g5 := not_lt.1 (hσ1 ω j h3 h4)
    unfold zeroOut at g5
    exact ⟨g2, by linarith, by linarith⟩
  have hrate : ∀ ω j, j < σ ω → _ := fun ω j h4 =>
    HR l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j)
      (discTrace_node hS hR.adm hR.stop (h4.trans_le (hστ ω))).node (L.dat ω j)
      (discTrace_dat L ω j) ι (X ω) (gramMat (L.dat ω js) (X ω)) th hth0
  -- the capped run
  have hrun : CapRun cr a₀ a₂ Cr (C * L.γ * (2 * q) ^ 2) L js σ A'
      (fun ω => (X ω, gramMat (L.dat ω js) (X ω))) (fun θ d => hsRoot th θ.1 θ.2 d) := by
    refine ⟨hσ, fun ω => (hστ ω).trans (hR.stop.le_nT ω), hAm, kp,
      (discTrace_meas_roots L s1 hB' hz fl th).2, fun ω hω j h3 h4 => ?_, fun ω hω j h3 h4 => ?_⟩
    · have hf := discTrace_node hS hR.adm hR.stop (h4.trans_le (hστ ω))
      rw [hA'] at hω
      exact (HC l (L.H0 ω) L.E L.γ _ (L.t j) (L.st ω j).2 (hR.adm.norm ω) hR.adm.energy s1 s2 s6 s5
        le_rfl hf.time.1 hf.time.2 hf.capped ι (X ω) (gramMat (L.dat ω js) (X ω)) fl _ th
        (hω.2.trans (pow_le_pow_left₀ (by linarith) s7 e)) f2 f3 h1 h1').2.2.2
    · obtain ⟨g1, g2, g3⟩ := hSe ω j h3 h4
      have h6 := (hrate ω j h4).2.trans (mul_le_mul_of_nonneg_left
        (g2.trans (by linarith : q ≤ 2 * q)) (by positivity : 0 ≤ C1 * √L.γ))
      refine ((Real.sqrt_le_left (by positivity)).1 h6).trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt s1.le]
      gcongr
  have key := HM c 1 Dt l n Ωs P L js σ A' (Matrix (Site l) ι ℝ × Matrix ι ι ℂ)
    (fun ω => (X ω, gramMat (L.dat ω js) (X ω))) (fun θ d => hsRoot th θ.1 θ.2 d)
    (C * L.γ * (2 * q) ^ 2) (1 + v) (Real.exp (-(γ * B / 2)) / 8)
    (C1 * √L.γ * q + C1 * L.γ * q ^ 2 / th) hR.adm hrun hR.start (by positivity) (by linarith)
    (by linarith) n3 (by positivity) (fun ω hω j h3 h4 => by
      obtain ⟨g1, g2, g3⟩ := hSe ω j h3 h4
      refine (hrate ω j h4).1.trans ?_
      gcongr)
  refine discTrace_mono_fail key ?_ (by rw [hA']; exact Set.inter_subset_left)
    (by rw [one_mul]; exact n2)
  rintro ω ⟨hA, h2, j, h3, h4, h5, h6, h7⟩
  have hω : ω ∈ A' := hA' ▸ ⟨hA, h2⟩
  refine ⟨hω, j, h3, hσ2 ω j h4 fun i i1 i2 => not_lt.2 (h6 i i1 i2), h5, ?_⟩
  have h8 := (discTrace_gram_self (L.dat ω js) (X ω) fl hth0.le).2
  have h9 := (discTrace_le_roots (L.dat ω j) (X ω) (gramMat (L.dat ω js) (X ω)) fl th).2
  dsimp only
  rw [h8]
  exact lt_of_le_of_lt n1 (h7.trans_le h9)

set_option maxHeartbeats 1000000 in
-- the three failures and their union are one argument
/-- (37.4) [eq:L25]: from (37.3) [eq:L24] at the start node `js`, for a map known there with
`∑_i‖x_i‖₁² ≤ u^e`, all three lines hold at every node up to the ordinary stop, except with
probability `C(1 + v)e^{−cu}` relative to the event `A` of the past, which contains the guards. The
fixed `γ`, then `C, c, ε₂, ε`, then the parameters of the grid come before the leg, the start node,
the scale `B_*`, the length `v` and the number of columns. -/
theorem disc_trace (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (S : LegStop) (low : Finset ℕ)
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
            ¬ DiscGood (L.dat ω js) (L.dat ω j) γ B (X ω)}) ≤
        ENNReal.ofReal (C * (1 + v) * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨C1, cs1, ε21, ε1, hC1, hcs1, hε21, hε1, H1⟩ := first_line KV KJ ν hν S low hS γ hγ
  obtain ⟨C2, cs2, ε22, ε2, hC2, hcs2, hε22, hε2, H2⟩ := diag_line KV KJ ν hν S low hS γ hγ
  obtain ⟨C3, cs3, ε23, ε3, hC3, hcs3, hε23, hε3, H3⟩ := hs_line KV KJ ν hν S low hS γ hγ
  have hm : 0 < min (min ε21 ε22) ε23 := lt_min (lt_min hε21 hε22) hε23
  have hm' : 0 < min (min ε1 ε2) ε3 := lt_min (lt_min hε1 hε2) hε3
  refine ⟨C1 + C2 + C3, min (min cs1 cs2) cs3, _, _, by positivity,
    lt_min (lt_min hcs1 hcs2) hcs3, hm, hm', fun c Dt e => ?_⟩
  obtain ⟨AF1, H1⟩ := H1 c Dt e
  obtain ⟨AF2, H2⟩ := H2 c Dt e
  obtain ⟨AF3, H3⟩ := H3 c Dt e
  refine ⟨max (max AF1 AF2) AF3, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N3, H3⟩ := H3 AF ((le_max_right _ _).trans hAF)
  refine ⟨max (max N1 N2) N3, ?_⟩
  intro l _ n Ωs _ P _ L τ js A B v ι _ X hR hv hs
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, -, hv0, -, -⟩ := discTrace_setup (e := e) hm' hR hv hs
  have F1 := H1 l n Ωs P L τ js A B v ι X
    (discTrace_run_mono hR ((min_le_left _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_left _ _))) hv
    (discTrace_start_mono hs hγ.1 hm ((min_le_left _ _).trans (min_le_left _ _)))
  have F2 := H2 l n Ωs P L τ js A B v ι X
    (discTrace_run_mono hR ((min_le_left _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _))) hv
    (discTrace_start_mono hs hγ.1 hm ((min_le_left _ _).trans (min_le_right _ _)))
  have F3 := H3 l n Ωs P L τ js A B v ι X
    (discTrace_run_mono hR (min_le_right _ _) (le_max_right _ _)) hv
    (discTrace_start_mono hs hγ.1 hm (min_le_right _ _))
  have hB3 := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add F1 F2)) F3)
  refine ((measure_mono ?_).trans hB3).trans ?_
  · rintro ω ⟨hA, h2, h3, j, h4, h5, h6, h7⟩
    by_cases hc : ∃ i, js ≤ i ∧ i ≤ j ∧
        Real.exp (-(3 / 4 * (γ * B))) < zeroOut (L.dat ω i) (X ω)
    · obtain ⟨i, i1, i2, i3⟩ := hc
      exact Or.inl (Or.inl ⟨hA, h2, h3, i, i1, i2.trans h5,
        discTrace_alive_le hR.stop.alive i2 h5 h6, i3⟩)
    · simp only [not_exists, not_and, not_lt] at hc
      by_cases hd : Real.exp (-(γ * B / 2)) / 2 <
          ∑ i, ‖(gramMat (L.dat ω j) (X ω) - gramMat (L.dat ω js) (X ω)) i i‖
      · exact Or.inl (Or.inr ⟨hA, h2, h3, j, h4, h5, h6, fun i i1 i2 => hc i i1 i2.le, hd⟩)
      · refine Or.inr ⟨hA, h2, j, h4, h5, h6, fun i i1 i2 => hc i i1 i2.le, ?_⟩
        by_contra hd'
        exact h7 ⟨hc j h4 le_rfl, by linarith⟩
  · rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have e1 : ∀ x, min (min cs1 cs2) cs3 ≤ x → Real.exp (-(x * L.uSize)) ≤
        Real.exp (-(min (min cs1 cs2) cs3 * L.uSize)) := fun x hx =>
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx (by linarith)))
    have e2 := e1 _ ((min_le_left _ _).trans (min_le_left _ _))
    have e3 := e1 _ ((min_le_left _ _).trans (min_le_right _ _))
    have e4 := e1 _ (min_le_right _ _)
    calc _ ≤ C1 * (1 + v) * Real.exp (-(min (min cs1 cs2) cs3 * L.uSize)) +
          C2 * (1 + v) * Real.exp (-(min (min cs1 cs2) cs3 * L.uSize)) +
          C3 * (1 + v) * Real.exp (-(min (min cs1 cs2) cs3 * L.uSize)) := by
          gcongr
          · exact le_mul_of_one_le_right hC2.le (by linarith)
          · exact le_mul_of_one_le_right hC3.le (by linarith)
      _ = _ := by ring

end AndersonEdge
