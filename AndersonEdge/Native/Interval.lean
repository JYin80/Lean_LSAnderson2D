module

public import AndersonEdge.Native.Contact
public import AndersonEdge.Native.Convolve
public import AndersonEdge.Native.Event
public import AndersonEdge.Native.Labels
public import AndersonEdge.Restart.Record

/-!
# One interval on the physical lattice

§24.1 [sub:native-legs-1]: the data of an interval from the physical time `r` in the clock
(15.4) [eq:dictionary], the sizes of Proposition 17 [pr:continuation] with `p = T`, and the
comparison (15.2) [eq:labels] at every node up to the first contact.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- An interval of §24.1 [sub:native-legs-1] from the physical time `r`: scale `p = T`, the native
potential from the node `n₀` at the time `X = −2 log h`, the operator `A + U + diag D` with a
perturbation fixed at `r`, the event `𝓗` of the native potential, and labels of spacing `e^{−BT}`.
The residual blocks have `D = 0`, `σ = 0`; the marks have points of size `σ`. -/
structure Leg.OnNative {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} (L : Leg l n Ωs)
    (κ B ε h T r σ : ℝ) (n₀ : ℕ) (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (D : GridSpace (Site l) n Ωs → Site l → ℝ) : Prop where
  /-- The variance `γ = 1/u` is positive. -/
  size : 0 < L.γ
  /-- The ranges of the parameters. -/
  scale : NatScale ε l L.uSize h L.E T
  /-- `p = T`. -/
  clock : L.p = T
  /-- The physical time starts at the node `n₀`, before the interval. -/
  prefix_time : n₀ ≤ L.k₀ ∧ gridTime L.g n₀ = -(2 * Real.log h)
  /-- The interval starts at the physical time `r`, `60 log u ≤ r ≤ εT`. -/
  start_time : L.t 0 = r - 2 * Real.log h ∧ 60 * Real.log L.uSize ≤ r ∧ r ≤ ε * T
  /-- The nodes of the interval, up to the physical time `T`. -/
  last : L.k₀ + L.nT ≤ n ∧ gridTime L.g n ≤ T - 2 * Real.log h
  /-- The start potential is the native potential. -/
  native : ∀ ω ∈ L.A, L.z₀ ω = nativeX L.g L.γ n₀ L.k₀ ω
  /-- The operator at the start. -/
  base : ∀ ω ∈ L.A, L.H0 ω = Anderson2D.hopping l + U ω + diagonal fun x => ((D ω x : ℝ) : ℂ)
  /-- The perturbation. -/
  pert : ∀ ω ∈ L.A, RowPert κ L.uSize h T σ (U ω) (D ω)
  /-- The size of the points. -/
  small : 0 ≤ σ ∧ σ ≤ L.uSize ^ (-(1 / ε))
  /-- The event `𝓗`. -/
  event : L.Hev = natEvent L.g L.γ h κ L.uSize n₀
  /-- The labels. -/
  labels : LabelMap h (labSpace B T) L.lab

section Lemmas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

omit [NeZero l] in
/-- The scale `T` is nonnegative. -/
private lemma interval_T_nonneg {ε u h E T : ℝ} (hε : 0 < ε) (hs : NatScale ε l u h E T) :
    0 ≤ T :=
  (mul_nonneg_iff_of_pos_left hε).1 ((Real.log_nonneg hs.base.size).trans hs.log_small)

/-- The data of an interval of §24.1 [sub:native-legs-1] at the smallness `ε` are data at every
larger one. -/
theorem interval_onNative_mono {κ B ε ε' h T r σ : ℝ} {L : Leg l n Ωs} {n₀ : ℕ}
    {U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    {D : GridSpace (Site l) n Ωs → Site l → ℝ} (hε : 0 < ε) (he : ε ≤ ε')
    (hL : L.OnNative κ B ε h T r σ n₀ U D) : L.OnNative κ B ε' h T r σ n₀ U D := by
  have hT := interval_T_nonneg hε hL.scale
  exact { hL with
    scale := hL.scale.mono hε he hT
    start_time := ⟨hL.start_time.1, hL.start_time.2.1,
      hL.start_time.2.2.trans (mul_le_mul_of_nonneg_right he hT)⟩
    small := ⟨hL.small.1, hL.small.2.trans (Real.rpow_le_rpow_of_exponent_le hL.scale.base.size
      (neg_le_neg (one_div_le_one_div_of_le hε he)))⟩ }

/-- The node times of an interval increase. -/
private lemma interval_time_mono (L : Leg l n Ωs) {i j : ℕ} (hij : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left hij _)))

/-- The node times of an interval are at most the last time of the grid. -/
private lemma interval_time_last (L : Leg l n Ωs) (j : ℕ) : L.t j ≤ gridTime L.g n :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (by simp))

/-- `β_s ≤ h²/u` from the physical time zero on. -/
private lemma interval_width {γ h s : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hs : -(2 * Real.log h) ≤ s) :
    remVar γ s ≤ h ^ 2 / (1 / γ) := by
  have e : h ^ 2 = Real.exp (2 * Real.log h) := by
    rw [two_mul, Real.exp_add, Real.exp_log hh, sq]
  rw [div_div_eq_mul_div, div_one, mul_comm, e]
  unfold remVar
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hγ.le

/-- The root field is a positive root on its domain. -/
private lemma interval_root {H : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootDomain' H E γ) :
    IsPositiveRoot (respHam' H q.1) E (remVar γ q.2) (rootField' H E γ q) := by
  unfold rootField'
  rw [dite_eq_left hq]
  exact hq.choose_spec.choose_spec.1

/-- The sizes of an interval at the smallness `ε` give the sizes at a larger one. -/
private lemma interval_adm_mono [∀ k, MeasurableSpace (Ωs k)] {c : LegLow} {ε ε' N0 AF Dt : ℝ}
    {L : Leg l n Ωs} (he : ε ≤ ε') (h : L.Adm c ε N0 AF Dt) : L.Adm c ε' N0 AF Dt := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  have hp := mul_le_mul_of_nonneg_right he (zero_le_one.trans h.one_le_p)
  exact { h with
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right he hu)
    log_small := h.log_small.trans hp
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans hp⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans hp⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans he⟩ }

end Lemmas

/-- At an alive node on `𝓗` with a root and the caps `2e^T` the state of the interval is a state of
§24.1 [sub:native-legs-1] at the native potential of the node. -/
theorem onNative_state {κ B ε h T r σ : ℝ} {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs} {n₀ : ℕ}
    {U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    {D : GridSpace (Site l) n Ωs → Site l → ℝ} (hL : L.OnNative κ B ε h T r σ n₀ U D)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ L.A ∩ L.Hev) {j : ℕ} (hj : j ≤ L.nT)
    (h1 : (L.st ω j).1 = true) (h2 : L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ)
    (h3 : ∀ x z, ‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x ≤ 2 * Real.exp T) :
    NatState κ ε L.uSize h L.E T σ (nativeX L.g L.γ n₀ (L.k₀ + j) ω) (U ω) (D ω) (L.dat ω j) := by
  obtain ⟨hA, hH⟩ := hω
  have hn : L.k₀ + j ≤ n := (Nat.add_le_add_left hj _).trans hL.last.1
  have hH' := hH
  rw [hL.event] at hH'
  have hdat : L.dat ω j = stateData' (L.H0 ω) L.E L.γ (L.pt ω j) := by
    simp only [Run.dat, Leg.pt]
  have hop : respHam' (L.H0 ω) (L.pt ω j).1 = respHam (nativeX L.g L.γ n₀ (L.k₀ + j) ω) + U ω +
      diagonal fun x => ((D ω x : ℝ) : ℂ) := by
    have e : (L.pt ω j).1 = nativeX L.g L.γ n₀ (L.k₀ + j) ω := by
      unfold Leg.pt; exact nativeX_state L hn (hL.native ω hA) h1
    rw [e, hL.base ω hA]
    unfold respHam' respHam
    abel
  have ht : -(2 * Real.log h) ≤ (L.pt ω j).2 := by
    have h4 := interval_time_mono L (Nat.zero_le j)
    have h5 := Real.log_nonneg hL.scale.base.size
    have h6 := hL.start_time
    unfold Leg.pt
    dsimp only
    linarith
  have hroot := interval_root h2
  rw [hop] at hroot
  refine
    { scale := hL.scale
      native := hH' _ (hL.prefix_time.1.trans (Nat.le_add_right _ _)) hn
      pert := hL.pert ω hA
      small := hL.small
      mass := ?_
      width := ?_
      root := ?_
      res := ?_
      cap := h3 }
  · rw [hdat]; unfold stateData' Leg.uSize; dsimp only
  · rw [hdat]
    unfold stateData' Leg.uSize
    dsimp only
    exact ⟨mul_pos hL.size (Real.exp_pos _), interval_width hL.size hL.scale.base.mesh.1 ht⟩
  · rw [hdat]; unfold stateData'; exact hroot
  · rw [hdat]
    unfold stateData' stateG'
    dsimp only
    rw [hop]

/-- The sizes `Leg.Adm` of Proposition 17 [pr:continuation] on the physical lattice with `p = T`,
`b_r = C_G(1 + r)`, `b_* = C_b log u` and `C_lab ≥ 4B + 12`: the labels and the cut points are those
of `natLabels_exist` and `natCuts_exist`. -/
theorem onNative_adm (κ B CG Cb ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) (c : LegLow)
    (hlab : 4 * B + 12 ≤ c.Clab) : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (L : Leg l n Ωs) (h T r σ N0 AF Dt : ℝ) (n₀ : ℕ)
      (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (D : GridSpace (Site l) n Ωs → Site l → ℝ), L.OnNative κ B ε₁ h T r σ n₀ U D →
      GridSizes l L.γ L.g L.Ng L.x N0 AF Dt → L.BaseOK →
      (∀ ω, BaseMat (L.H0 ω) c.aH ((l : ℝ) ^ 2)) → 0 ≤ L.bi → L.bi ≤ CG * (1 + r) →
      0 ≤ L.bs → L.bs ≤ Cb * Real.log L.uSize → 0 ≤ L.ei → L.ei ≤ ε →
      ((Finset.univ.image L.lab).card : ℝ) ≤ Real.exp ((4 * B + 12) * T) →
      (L.cut.card : ℝ) ≤ Real.exp (8 * T) →
      (∀ j ≤ L.nT, (L.Gs j).Comparable (1 / 2) 2 (ellAt L.uSize (L.t j)) ∧
        ∀ I, cellSet (L.Gs j) I ∈ cutRects (l := l) L.cut) →
      Measurable[gridPast L.k₀] L.z₀ → MeasurableSet[gridPast L.k₀] L.A →
        L.Adm c ε N0 AF Dt := by
  obtain ⟨ε₀, hε₀, HS⟩ := natScale_sizes
  obtain ⟨M, hM⟩ : ∃ M, M = max CG 0 := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = max Cb 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ le_max_right _ _
  have hM0' : 0 ≤ M' := hM' ▸ le_max_right _ _
  have hCG : CG ≤ M := hM ▸ le_max_left _ _
  have hCb : Cb ≤ M' := hM' ▸ le_max_left _ _
  obtain ⟨ε₁, h0, e1, e2, e3, e4, e5⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 3 ∧ ε₁ ≤ ε₀ ∧ ε₁ ≤ ε ∧
      ε₁ ≤ ε / (2 * M + 1) ∧ ε₁ ≤ ε / (M' + 1) := by
    refine ⟨min (min (1 / 3) ε₀) (min ε (min (ε / (2 * M + 1)) (ε / (M' + 1)))),
      by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  rw [le_div_iff₀ (by positivity)] at e4 e5
  refine ⟨ε₁, h0, ?_⟩
  intro l _ n Ωs _ L h T r σ N0 AF Dt n₀ U D hL hgrid hbase hnorm hbi hbi' hbs hbs' hei hei'
    hlabels hcuts hcells hz hA
  have hT := interval_T_nonneg h0 hL.scale
  obtain ⟨hu, ⟨hh0, hh1⟩, -, -, hE1, hE2⟩ := hL.scale.base
  have hu0 : 0 ≤ L.uSize := by linarith
  obtain ⟨hr1, hr2, hr3⟩ := hL.start_time
  have hΛ : 1 ≤ Real.log L.uSize := by
    have h3 : 3 ≤ L.uSize := by
      have h4 := (one_div_le_one_div_of_le h0 e1).trans hL.scale.large
      norm_num at h4
      exact h4
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hr0 : 0 ≤ r := by linarith
  have hrT : r ≤ T := hr3.trans (mul_le_of_le_one_left hT (by linarith))
  obtain ⟨s1, s2, s3, s4, -, s6, -⟩ := HS l L.uSize h L.E T r (hL.scale.mono h0 e2 hT) hr0 hrT
  have hεT := mul_le_mul_of_nonneg_right e3 hT
  have hCT : 16 * T ≤ c.Clab * T := mul_le_mul_of_nonneg_right (by linarith) hT
  have htn : L.t L.nT ≤ T - 2 * Real.log h := (interval_time_last L _).trans hL.last.2
  have hlogs := hL.scale.log_small
  exact
    { grid := hgrid
      energy := abs_le.2 ⟨by nlinarith, hE2⟩
      base := hbase
      norm := hnorm
      one_le_p := by rw [hL.clock]; exact s1
      p_le := by rw [hL.clock]; exact s2
      p_small := by
        rw [hL.clock]; exact hL.scale.clock.trans (mul_le_mul_of_nonneg_right e3 hu0)
      log_small := by rw [hL.clock]; exact hlogs.trans hεT
      nodes := hL.last.1
      len := by rw [hL.clock]; unfold Leg.el; rw [hr1]; linarith
      range := by
        refine le_trans ?_ s4
        unfold ellAt
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hu0
      time := hL.last.2.trans s3
      side := by rw [hL.clock, hr1]; linarith
      labels := by
        rw [hL.clock]
        exact hlabels.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlab hT))
      cuts := by rw [hL.clock]; exact hcuts.trans (Real.exp_le_exp.2 (by linarith))
      bi_small := ⟨hbi, by
        rw [hL.clock]
        calc L.bi ≤ CG * (1 + r) := hbi'
          _ ≤ M * (2 * (ε₁ * T)) :=
            mul_le_mul hCG (by linarith) (by linarith) hM0
          _ = ε₁ * (2 * M) * T := by ring
          _ ≤ ε * T := mul_le_mul_of_nonneg_right (by linarith) hT⟩
      bs_small := ⟨hbs, by
        rw [hL.clock]
        calc L.bs ≤ Cb * Real.log L.uSize := hbs'
          _ ≤ M' * (ε₁ * T) := mul_le_mul hCb hlogs (by linarith) hM0'
          _ = ε₁ * M' * T := by ring
          _ ≤ ε * T := mul_le_mul_of_nonneg_right (by linarith) hT⟩
      ei_small := ⟨hei, hei'⟩
      cells := fun j hj => (hcells j hj).1
      rects := fun j hj => (hcells j hj).2
      meas_z := hz
      meas_A := hA
      meas_H := by rw [hL.event]; exact natEvent_measurable _ _ _ _ _ _ }

/-- (15.2) [eq:labels] on the physical lattice, §24.1 [sub:native-legs-1]: on `𝓗` the comparison
holds at every node up to and including the first contact, for the listed orders and the order `2k`,
with `b_* = C_b log u`. One statement for the signed blocks and for the marks with a fixed `z`; `B`
is fixed before the low data and the order `k`. -/
theorem onNative_cmp (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 160 ≤ B) (c : LegLow) (hc : c.Ok) (S : LegStop)
    (hS : S.Ok c.low) (Ck : ℝ) : ∃ Cb ε : ℝ, 0 < Cb ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (h T r σ Dt : ℝ) (n₀ : ℕ)
      (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (D : GridSpace (Site l) n Ωs → Site l → ℝ), L.OnNative κ B ε h T r σ n₀ U D →
      L.gp = S.gp → L.Adm c ε N0 AF Dt → L.Low c → L.High S.k Ck →
      Cb * Real.log L.uSize ≤ L.bs → L.Cmp (insert (2 * S.k) c.low) (L.tau c S) := by
  classical
  obtain ⟨KJ, εc, -, hεc, AF0, HC⟩ := natContact_caps c hc S hS Ck
  obtain ⟨Cb, εe, hCb, hεe, HE⟩ := natRow_entry κ B hκ (by linarith)
  obtain ⟨εy, hεy, HY⟩ := natField_logy κ B hκ hB
  choose εj hεj HJ using fun j => natMoment_labels κ B KJ hκ hB j
  obtain ⟨O, hO⟩ : ∃ O, O = insert (2 * S.k) c.low := ⟨_, rfl⟩
  have hO0 : 0 ∈ O := by rw [hO]; exact Finset.mem_insert_of_mem hc.orders.1
  obtain ⟨ε₂, hε₂, hε₂j⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ j ∈ O, ε₂ ≤ εj j :=
    ⟨O.inf' ⟨0, hO0⟩ εj, (Finset.lt_inf'_iff _).2 fun j _ => hεj j,
      fun j hj => Finset.inf'_le _ hj⟩
  obtain ⟨ε, h0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ εc ∧ ε ≤ εe ∧ ε ≤ εy ∧ ε ≤ ε₂ := by
    refine ⟨min (min εc εe) (min εy ε₂), by positivity, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨Cb, ε, hCb, h0, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, HC⟩ := HC AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ L h T r σ Dt n₀ U D hL hgp hadm hlow hhigh hbs ω hω j hj h1 h2
  obtain ⟨-, hcap, hJ⟩ := HC l n Ωs L Dt hgp (interval_adm_mono e1 hadm) hlow hhigh ω hω.1 j hj h1
  rw [← hO] at hJ ⊢
  rw [hL.clock] at hcap
  have hjn : j ≤ L.nT := hj.trans (firstBad_le _ _ _)
  have hst : ∀ ε', ε ≤ ε' → NatState κ ε' L.uSize h L.E T σ (nativeX L.g L.γ n₀ (L.k₀ + j) ω)
      (U ω) (D ω) (L.dat ω j) := fun ε' he =>
    onNative_state (interval_onNative_mono h0 he hL) hω hjn h1 h2 hcap
  have hm : (L.dat ω j).m = L.uSize := (hst ε le_rfl).mass
  have hu0 : 0 < L.uSize := by linarith [hL.scale.base.size]
  refine ⟨fun x => ?_, fun i hi x => ?_, fun x z => ⟨x, z, ?_⟩⟩
  · rw [hm, hL.clock]
    exact HY l _ h L.E T σ _ _ _ _ _ _ (hst εy e3) rfl hL.labels x
  · rw [hL.clock]
    exact HJ i l _ h L.E T σ _ _ _ _ _ _ (hst _ (e4.trans (hε₂j i hi))) rfl hL.labels
      (hJ 0 hO0) (hJ i hi) x
  · refine (HE l _ h L.E T σ _ _ _ _ _ _ (hst εe e2) rfl hL.labels x z).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_def_of_pos hu0, mul_comm]
    exact Real.exp_le_exp.2 hbs

end AndersonEdge
