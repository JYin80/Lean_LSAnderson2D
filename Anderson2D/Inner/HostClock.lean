module

public import Anderson2D.Inner.Order
public import Anderson2D.Sharp.Schedule
public import Anderson2D.Stage.Process

/-!
# The two clocks of a warm evolution

One set of nodes for the native clock of the warm stage and the clock of the run, with prescribed
returns and free increments, §33.3 and §34.1.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return
open Anderson2D.Sharp Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Free
open Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-- The node times on `ℕ` increase weakly. -/
private theorem hostClock_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) := fun _ _ h =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The order of two node times gives the order of the indices. -/
private theorem hostClock_lt {n : ℕ} (g : GridNodes n) {a b : ℕ}
    (h : gridTime g a < gridTime g b) : a < b := by
  by_contra hc
  exact absurd (hostClock_mono g (not_lt.1 hc)) (not_le.2 h)

/-- A grid through a finite set of times of `[0, E]`, with steps at most `δ`, ending at `E`, and
a bound on the number of its steps. -/
private theorem hostClock_grid (F : Finset ℝ) (E δ : ℝ) (hE : 0 < E) (hδ : 0 < δ)
    (h0 : (0 : ℝ) ∈ F) (hEF : E ∈ F) (hF : ∀ t ∈ F, 0 ≤ t ∧ t ≤ E) :
    ∃ (n : ℕ) (g : GridNodes n), (∀ k : Fin n, g.time k.succ - g.time k.castSucc ≤ δ) ∧
      1 ≤ n ∧ (n : ℝ) ≤ F.card + E / δ + 2 ∧ gridTime g n = E ∧
      ∀ t ∈ F, ∃ i, i ≤ n ∧ gridTime g i = t := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈E / δ⌉₊ := ⟨_, rfl⟩
  have hq1 : 0 < q := by rw [hq]; exact Nat.ceil_pos.2 (div_pos hE hδ)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqlt : (q : ℝ) < E / δ + 1 := by
    rw [hq]; exact Nat.ceil_lt_add_one (div_pos hE hδ).le
  have hTq : E / q ≤ δ := by
    have := Nat.le_ceil (E / δ)
    rw [← hq, div_le_iff₀ hδ] at this
    rw [div_le_iff₀ hqR]
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ,
      S = F ∪ (Finset.range (q + 1)).image (fun k : ℕ => (k : ℝ) * E / q) := ⟨_, rfl⟩
  have hFS : F ⊆ S := hS ▸ Finset.subset_union_left
  have hgrid : ∀ k ≤ q, (k : ℝ) * E / q ∈ S := fun k hk =>
    hS ▸ Finset.mem_union_right _
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have hSsub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ E := by
    intro x hx
    rw [hS] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hF x hx
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      have hk' : (k : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hqR]
      nlinarith
  have h0S : (0 : ℝ) ∈ S := hFS h0
  have hES : E ∈ S := hFS hEF
  have hcard : S.card ≤ F.card + (q + 1) := by
    rw [hS]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)
  have h2 : 1 < S.card := Finset.one_lt_card.2 ⟨0, h0S, E, hES, hE.ne⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  obtain ⟨emb, hemb⟩ : ∃ emb : Fin (n + 1) ↪o ℝ, emb = S.orderEmbOfFin hn := ⟨_, rfl⟩
  have hmem : ∀ i, emb i ∈ S := fun i => by rw [hemb]; exact Finset.orderEmbOfFin_mem S hn i
  have hrange : ∀ x ∈ S, ∃ i, emb i = x := fun x hx => by
    have : x ∈ Set.range (S.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rw [hemb]; exact this
  have he0 : emb 0 = 0 := by
    obtain ⟨i, hi⟩ := hrange 0 h0S
    refine le_antisymm ?_ (hSsub _ (hmem 0)).1
    rw [← hi]
    exact emb.monotone (Fin.zero_le _)
  have hel : emb (Fin.last n) = E := by
    obtain ⟨i, hi⟩ := hrange E hES
    refine le_antisymm (hSsub _ (hmem _)).2 ?_
    rw [← hi]
    exact emb.monotone (Fin.le_last _)
  obtain ⟨g, hg⟩ : ∃ g : GridNodes n, ∀ i, g.time i = emb i :=
    ⟨⟨fun i => emb i, he0, emb.strictMono⟩, fun _ => rfl⟩
  have htime : ∀ i (hi : i ≤ n), gridTime g i = emb ⟨i, Nat.lt_succ_of_le hi⟩ := fun i hi => by
    simp only [gridTime, hg, min_eq_left hi]
  refine ⟨n, g, fun k => ?_, by omega, ?_, ?_, fun t ht => ?_⟩
  · rw [hg, hg]
    have hab : emb k.castSucc < emb k.succ := emb.strictMono Fin.castSucc_lt_succ
    have ha0 : 0 ≤ emb k.castSucc := (hSsub _ (hmem _)).1
    have hbE : emb k.succ ≤ E := (hSsub _ (hmem _)).2
    obtain ⟨a, ha⟩ : ∃ a, a = emb k.castSucc := ⟨_, rfl⟩
    have haE : a < E := by rw [ha]; exact hab.trans_le hbE
    have ha0' : 0 ≤ a := by rw [ha]; exact ha0
    have hk₀ : ⌊a * q / E⌋₊ < q := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hE]
      nlinarith
    obtain ⟨i, hi⟩ := hrange _ (hgrid (⌊a * q / E⌋₊ + 1) hk₀)
    have hau : a < ((⌊a * q / E⌋₊ + 1 : ℕ) : ℝ) * E / q := by
      have := Nat.lt_floor_add_one (a * q / E)
      rw [div_lt_iff₀ hE] at this
      rw [lt_div_iff₀ hqR]
      push_cast
      linarith
    have hule : ((⌊a * q / E⌋₊ + 1 : ℕ) : ℝ) * E / q ≤ a + E / q := by
      have h1 := Nat.floor_le (show 0 ≤ a * q / E by positivity)
      rw [le_div_iff₀ hE] at h1
      push_cast
      rw [show ((⌊a * q / E⌋₊ : ℝ) + 1) * E / q = (⌊a * q / E⌋₊ : ℝ) * E / q + E / q by ring]
      have : (⌊a * q / E⌋₊ : ℝ) * E / q ≤ a := by
        rw [div_le_iff₀ hqR]; linarith
      linarith
    have hki : k.castSucc < i := by
      rw [← emb.lt_iff_lt, hi, ← ha]
      exact hau
    have hbu : emb k.succ ≤ emb i := emb.monotone (Fin.castSucc_lt_iff_succ_le.1 hki)
    rw [hi] at hbu
    rw [← ha]
    linarith
  · have h3 : (n : ℝ) + 1 ≤ F.card + (q + 1) := by exact_mod_cast hn ▸ hcard
    linarith
  · rw [htime n le_rfl]
    exact hel
  · obtain ⟨i, hi⟩ := hrange t (hFS ht)
    refine ⟨i, Nat.lt_succ_iff.1 i.isLt, ?_⟩
    rw [htime i (Nat.lt_succ_iff.1 i.isLt)]
    exact hi

/-- The change of clock: proportional up to `sw`, the shift by `lY` after it. -/
private theorem hostClock_warp {sw iw lY : ℝ} (hsw : 0 < sw) (hiw : 0 < iw) (h2 : iw ≤ 2 * sw)
    (h : sw - lY = iw) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMono φ ∧ (∀ a b, a ≤ b → φ b - φ a ≤ 2 * (b - a)) ∧
      ∀ s, sw ≤ s → φ s = s - lY := by
  have hr0 : 0 < iw / sw := div_pos hiw hsw
  have hr2 : iw / sw ≤ 2 := (div_le_iff₀ hsw).2 h2
  have hr : iw / sw * sw = iw := div_mul_cancel₀ _ hsw.ne'
  refine ⟨fun s => if s ≤ sw then iw / sw * s else s - lY, ?_, fun a b hab => ?_,
    fun a b hab => ?_, fun s hs => ?_⟩
  · simp [hsw.le]
  · dsimp only
    split_ifs with ha hb hb
    · exact mul_lt_mul_of_pos_left hab hr0
    · have : iw / sw * a ≤ iw / sw * sw := mul_le_mul_of_nonneg_left ha hr0.le
      linarith
    · linarith
    · linarith
  · dsimp only
    split_ifs with hb ha ha
    · rw [← mul_sub]
      exact mul_le_mul_of_nonneg_right hr2 (sub_nonneg.2 hab)
    · linarith
    · have h1 : iw / sw * (sw - a) ≤ 2 * (sw - a) := mul_le_mul_of_nonneg_right hr2 (by linarith)
      rw [mul_sub, hr] at h1
      linarith
    · linarith
  · dsimp only
    split_ifs with h'
    · rw [le_antisymm h' hs, hr]
      linarith
    · rfl

/-- A grid size above `N₁` at which the truncation level of every grid with at most `A N_g^κ`
steps is at most `√N_g`. -/
private theorem hostClock_size (d : ℕ) (hd : 0 < d) (A κ D N₁ : ℝ) (hA : 1 ≤ A) :
    ∃ Ng : ℝ, N₁ ≤ Ng ∧ 1 ≤ Ng ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * Ng ^ κ →
      max 1 (truncCap d n Ng D) ≤ Real.sqrt Ng := by
  have hev : ∀ᶠ N : ℝ in atTop,
      2 * Real.log (2 * A * d) + (2 * κ + 2 * max (D + 2) 0) * Real.log N ≤ N := by
    filter_upwards [(Real.isLittleO_log_id_atTop.const_mul_left (2 * κ + 2 * max (D + 2) 0)).def
        (c := 1 / 2) (by norm_num),
      eventually_ge_atTop (4 * Real.log (2 * A * d)), eventually_ge_atTop (0 : ℝ)] with N h1 h2 h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg h3] at h1
    have h4 := (le_abs_self _).trans h1
    linarith
  obtain ⟨Ng, hNg, hNge⟩ := (hev.and (eventually_ge_atTop (max N₁ 1))).exists
  have hN1 : 1 ≤ Ng := (le_max_right _ _).trans hNge
  have hN0 : 0 < Ng := by linarith
  refine ⟨Ng, (le_max_left _ _).trans hNge, hN1, fun n hn1 hn => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hN1
  have hlog : Real.log (2 * n * d) ≤ Real.log (2 * A * d) + κ * Real.log Ng := by
    have h1 : 2 * (n : ℝ) * d ≤ 2 * A * d * Ng ^ κ := by
      have := mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ 2 * d by positivity)
      linarith
    have hA0 : 0 < A := by linarith
    calc Real.log (2 * n * d) ≤ Real.log (2 * A * d * Ng ^ κ) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (2 * A * d) + κ * Real.log Ng := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hN0 _).ne', Real.log_rpow hN0]
  refine max_le (by rwa [Real.one_le_sqrt]) ?_
  unfold truncCap
  refine Real.sqrt_le_sqrt ?_
  have h5 : (D + 2) * Real.log Ng ≤ max (D + 2) 0 * Real.log Ng :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlN
  linarith

/-- The thresholds in `M` for the two clocks. -/
private theorem hostClock_large (c Cq L₀ : ℝ) (hc : 0 < c) :
    ∀ᶠ M : ℝ in atTop, 10 ≤ Real.log M ∧ 1 ≤ c * M ∧ 2 ≤ c ^ 2 * M ∧
      2 * Cq * Real.log M ≤ M ∧ 2 ≤ M ∧ -Real.log c ≤ Real.log M ∧
      L₀ ≤ 59 * Real.log M - 60 ∧ 60 + Real.log Cq ≤ 58 * Real.log M := by
  have h2 : ∀ᶠ M : ℝ in atTop, 2 * Cq * Real.log M ≤ M := by
    filter_upwards [(Real.isLittleO_log_id_atTop.const_mul_left (2 * Cq)).def one_pos,
      eventually_ge_atTop (0 : ℝ)] with M h hM
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg hM] at h
    exact (le_abs_self _).trans h
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
      (max 10 (max (-Real.log c) (max (L₀ + 60) (60 + Real.log Cq)))),
    eventually_ge_atTop (max (1 / c) (max (2 / c ^ 2) 2)), h2] with M hΛ h1 h2
  simp only [max_le_iff] at hΛ h1
  obtain ⟨a1, a2, a3, a4⟩ := hΛ
  obtain ⟨b1, b2, b3⟩ := h1
  refine ⟨a1, ?_, ?_, h2, b3, a2, by linarith, by linarith⟩
  · rw [div_le_iff₀ hc] at b1
    linarith
  · rw [div_le_iff₀ (by positivity)] at b2
    linarith

/-- The two clocks on one set of nodes: the native clock `s` with the joins of a stage division up
to `s_w = 60 log 𝔪`, and the run clock `t = s − log Y` after it, with prescribed return times
`T_1 < ⋯ < T_m`, and `q` consecutive free increments of prescribed scaled variances `w_i` between
the start of the run and the first return. The mesh and the truncation level serve both clocks. -/
theorem clock_nodes (c Cq L₀ Ag N0 AF pw : ℝ) (hc : 0 < c) (hCq : c ≤ Cq) (hL₀ : 0 < L₀) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (𝔪 Y : ℝ) (L np : ℕ) [NeZero L] [NeZero np], M / 2 ≤ 𝔪 → 𝔪 ≤ M →
    c ≤ Y → Y ≤ Cq * Real.log M → M ≤ L →
    ∀ (m : ℕ) (T : ℕ → ℝ), 1 ≤ m → 62 * Real.log M ≤ T 1 → (∀ j, 1 ≤ j → j < m → T j < T (j + 1)) →
      T m < pVol L →
    ∀ (q : ℕ) (w : ℕ → ℝ), (∀ i < q, 0 < w i) → ∑ i ∈ Finset.range q, w i ≤ M ^ (-(63 : ℝ)) →
    ∃ (n : ℕ) (gF g : GridNodes n) (N : ℕ) (kj ret kf : ℕ → ℕ) (x Ng : ℝ),
      gF.MeshCond ((np : ℝ) ^ 2) Ag ∧
      IsStageDiv gF L₀ (Stage.dExp * Real.log (dPow M 1)) (60 * Real.log 𝔪) N kj ∧
      StrictMono ret ∧ ret 0 = kj N ∧
      (∀ i, ret 0 ≤ i → gridTime gF i = gridTime g i + Real.log Y) ∧
      Real.log M ≤ gridTime g (ret 0) ∧ gridTime g (ret 0) ≤ 61 * Real.log M ∧
      (∀ j, 1 ≤ j → j ≤ m → gridTime g (ret j) = T j) ∧ ret m < n ∧
      GridSizes L (Y / 𝔪) g Ng x N0 AF pw ∧ gridTime g n ≤ pVol L ∧
      ret 0 ≤ kf 0 ∧ (∀ i < q, kf i < kf (i + 1)) ∧ kf q ≤ ret 1 ∧
      ∀ i < q, remVar (Y / 𝔪) (gridTime g (kf i)) -
        remVar (Y / 𝔪) (gridTime g (kf (i + 1))) = w i := by
  have hCq0 : 0 < Cq := hc.trans_le hCq
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hostClock_large c Cq L₀ hc)
  refine ⟨M₀, fun M hM 𝔪 Y L np _ _ h𝔪 h𝔪M hcY hY hML m T hm hT1 hTinc hTm q w hw hsum => ?_⟩
  obtain ⟨hΛ, hcM, hc2M, h2Cq, hM2, hlc, hL₀Λ, hlCq⟩ := hM₀ M hM
  have hM0 : 0 < M := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := hc.trans_le hcY
  -- the scales of the two clocks
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hlm : Real.log M - Real.log 2 ≤ Real.log 𝔪 := by
    rw [← Real.log_div hM0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) h𝔪
  have hlmM : Real.log 𝔪 ≤ Real.log M := Real.log_le_log h𝔪0 h𝔪M
  have hlYc : Real.log c ≤ Real.log Y := Real.log_le_log hc hcY
  have hlYC : Real.log Y ≤ Real.log Cq + Real.log M := by
    have h1 := Real.log_le_log hY0 hY
    rw [Real.log_mul hCq0.ne' (by linarith : Real.log M ≠ 0)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log M)
    linarith
  obtain ⟨sw, hswd⟩ : ∃ sw, sw = 60 * Real.log 𝔪 := ⟨_, rfl⟩
  obtain ⟨lY, hlYd⟩ : ∃ lY, lY = Real.log Y := ⟨_, rfl⟩
  obtain ⟨iw, hiwd⟩ : ∃ iw, iw = sw - lY := ⟨_, rfl⟩
  have hiw1 : Real.log M ≤ iw := by rw [hiwd, hswd, hlYd]; linarith
  have hiw2 : iw ≤ 61 * Real.log M := by rw [hiwd, hswd, hlYd]; linarith
  have hsw1 : 60 * Real.log M - 60 ≤ sw := by rw [hswd]; linarith
  have hsw0 : 0 < sw := by linarith
  have hiw0 : 0 < iw := by linarith
  -- the stage division
  obtain ⟨s0, hs0d⟩ : ∃ s0, s0 = Stage.dExp * Real.log (dPow M 1) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s0 ∧ s0 ≤ Real.log M := by
    rw [hs0d, dPow, Real.rpow_one, Transmission.transD, Real.log_rpow hM0, Stage.dExp]
    constructor
    · have : 0 ≤ Real.log M := by linarith
      positivity
    · linarith
  have hℓ : L₀ ≤ sw - s0 := by linarith [hs0.2]
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = ⌊(sw - s0) / L₀⌋₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hNd]
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ hL₀]
    linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨h, hhd⟩ : ∃ h : ℝ, h = (sw - s0) / N := ⟨_, rfl⟩
  have hNh : (N : ℝ) * h = sw - s0 := by rw [hhd]; field_simp
  have hh1 : L₀ ≤ h := by
    have h1 : (N : ℝ) ≤ (sw - s0) / L₀ := by
      rw [hNd]; exact Nat.floor_le (div_nonneg (by linarith) hL₀.le)
    rw [le_div_iff₀ hL₀, ← hNh] at h1
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hh2 : h ≤ 2 * L₀ := by
    have h1 : (sw - s0) / L₀ < (N : ℝ) + 1 := by rw [hNd]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hL₀, ← hNh] at h1
    have h2 : (N : ℝ) * h ≤ N * (2 * L₀) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j : ℕ, a j = s0 + j * h := ⟨_, fun _ => rfl⟩
  have haN : a N = sw := by rw [ha, hNh]; ring
  have halt : ∀ j, a j < a (j + 1) := fun j => by
    rw [ha, ha]
    push_cast
    linarith
  -- the free nodes
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = Y / 𝔪 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγd]; exact div_pos hY0 h𝔪0
  have hγM : γ ≤ 2 * Cq * Real.log M / M := by
    rw [hγd, div_le_div_iff₀ h𝔪0 hM0]
    have h1 := mul_le_mul_of_nonneg_right hY hM0.le
    have h2 := mul_le_mul_of_nonneg_left (show M ≤ 2 * 𝔪 by linarith)
      (show 0 ≤ Cq * Real.log M from hY0.le.trans hY)
    linarith
  have hγ1 : γ ≤ 1 := hγM.trans ((div_le_one hM0).2 h2Cq)
  have hγinv : 1 / γ ≤ (L : ℝ) ^ 2 := by
    have h1 : 1 / γ ≤ M ^ 2 := by
      rw [hγd, one_div_div, div_le_iff₀ hY0]
      have h2 := mul_le_mul_of_nonneg_left hcY (sq_nonneg M)
      have h3 := mul_le_mul_of_nonneg_left hcM hM0.le
      nlinarith
    exact h1.trans (pow_le_pow_left₀ hM0.le hML 2)
  have hiwexp : Real.exp (-iw) = Y / 𝔪 ^ 60 := by
    rw [hiwd, hswd, hlYd, neg_sub, Real.exp_sub, Real.exp_log hY0,
      show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hfree : M ^ (-(63 : ℝ)) + γ * Real.exp (-T 1) < γ * Real.exp (-iw) := by
    obtain ⟨P, hP, hP0⟩ : ∃ P : ℝ, M ^ 61 = P ∧ 0 < P := ⟨_, rfl, pow_pos hM0 _⟩
    have hM62 : M ^ 62 = P * M := by rw [pow_succ, hP]
    have hM63 : M ^ (-(63 : ℝ)) = (P * M ^ 2)⁻¹ := by
      rw [Real.rpow_neg hM0.le, show (63 : ℝ) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (63 : ℕ) = 61 + 2 by norm_num, pow_add, hP]
    have h62 : Real.exp (-T 1) ≤ (P * M)⁻¹ := by
      have h1 : Real.exp (-T 1) ≤ Real.exp (-(((62 : ℕ) : ℝ) * Real.log M)) :=
        Real.exp_le_exp.2 (by push_cast; linarith)
      rwa [Real.exp_neg (_ * _), Real.exp_natCast_mul, Real.exp_log hM0, hM62] at h1
    have h1 : γ * Real.exp (-T 1) ≤ 2 * Cq * Real.log M / M * (P * M)⁻¹ :=
      mul_le_mul hγM h62 (Real.exp_pos _).le
        (div_nonneg (mul_nonneg (by linarith only [hCq0]) (by linarith only [hΛ])) hM0.le)
    have h2 : 2 * Cq * Real.log M / M * (P * M)⁻¹ = 2 * Cq * Real.log M / (P * M ^ 2) := by
      field_simp
    have h3 : c ^ 2 / P ≤ γ * Real.exp (-iw) := by
      have e : γ * Real.exp (-iw) = Y ^ 2 / 𝔪 ^ 61 := by
        rw [hiwexp, hγd, show (61 : ℕ) = 60 + 1 by norm_num, pow_succ 𝔪 60]
        field_simp
      rw [e, ← hP]
      exact div_le_div₀ (sq_nonneg Y) (pow_le_pow_left₀ hc.le hcY 2) (pow_pos h𝔪0 _)
        (pow_le_pow_left₀ h𝔪0.le h𝔪M _)
    have h4 : (1 + 2 * Cq * Real.log M) / (P * M ^ 2) < c ^ 2 / P := by
      rw [div_lt_div_iff₀ (mul_pos hP0 (pow_pos hM0 _)) hP0]
      have h5 : 1 + 2 * Cq * Real.log M < c ^ 2 * M ^ 2 := by
        have h6 := mul_le_mul_of_nonneg_right hc2M hM0.le
        have e : c ^ 2 * M * M = c ^ 2 * M ^ 2 := by ring
        linarith only [h6, e, h2Cq, hM2]
      have h6 := mul_lt_mul_of_pos_right h5 hP0
      have e : c ^ 2 * M ^ 2 * P = c ^ 2 * (P * M ^ 2) := by ring
      linarith only [h6, e]
    rw [add_div, one_div] at h4
    rw [hM63]
    linarith only [h1, h2, h3, h4]
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ,
      ∀ i, V i = γ * Real.exp (-iw) - ∑ l ∈ Finset.range i, w l := ⟨_, fun _ => rfl⟩
  have hVsucc : ∀ i, V (i + 1) = V i - w i := fun i => by
    rw [hV, hV, Finset.sum_range_succ]; ring
  have hVlo : ∀ i ≤ q, γ * Real.exp (-T 1) < V i := by
    intro i hi
    have h1 : ∑ l ∈ Finset.range i, w l ≤ ∑ l ∈ Finset.range q, w l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        fun l hl _ => (hw l (Finset.mem_range.1 hl)).le
    rw [hV]
    linarith
  have hVhi : ∀ i ≤ q, V i ≤ γ * Real.exp (-iw) := by
    intro i hi
    have h1 : 0 ≤ ∑ l ∈ Finset.range i, w l :=
      Finset.sum_nonneg fun l hl => (hw l ((Finset.mem_range.1 hl).trans_le hi)).le
    rw [hV]
    linarith
  have hVpos : ∀ i ≤ q, 0 < V i := fun i hi =>
    (mul_pos hγ0 (Real.exp_pos _)).trans (hVlo i hi)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ i, t i = -Real.log (V i / γ) := ⟨_, fun _ => rfl⟩
  have htV : ∀ i ≤ q, γ * Real.exp (-t i) = V i := fun i hi => by
    rw [ht, neg_neg, Real.exp_log (div_pos (hVpos i hi) hγ0), mul_div_cancel₀ _ hγ0.ne']
  have htlo : ∀ i ≤ q, iw ≤ t i := fun i hi => by
    have h1 : V i / γ ≤ Real.exp (-iw) := by
      rw [div_le_iff₀ hγ0, mul_comm]; exact hVhi i hi
    have h2 := Real.log_le_log (div_pos (hVpos i hi) hγ0) h1
    rw [Real.log_exp] at h2
    rw [ht]
    linarith
  have hthi : ∀ i ≤ q, t i < T 1 := fun i hi => by
    have h1 : Real.exp (-T 1) < V i / γ := by
      rw [lt_div_iff₀ hγ0, mul_comm]; exact hVlo i hi
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    rw [ht]
    linarith
  have ht0 : t 0 = iw := by
    rw [ht, hV, Finset.sum_range_zero, sub_zero, mul_div_cancel_left₀ _ hγ0.ne', Real.log_exp,
      neg_neg]
  have htinc : ∀ i < q, t i < t (i + 1) := fun i hi => by
    have h1 : V (i + 1) / γ < V i / γ := by
      refine div_lt_div_of_pos_right ?_ hγ0
      rw [hVsucc]
      linarith [hw i hi]
    have h2 := Real.log_lt_log (div_pos (hVpos (i + 1) hi) hγ0) h1
    rw [ht, ht]
    linarith
  -- the prescribed times
  have hTmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → T i ≤ T j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hik ih =>
      intro hk
      exact (ih (by omega)).trans (hTinc k (hi.trans hik) (by omega)).le
  obtain ⟨E, hEd⟩ : ∃ E, E = pVol L + lY := ⟨_, rfl⟩
  have hTlo : ∀ j, 1 ≤ j → j ≤ m → iw < T j := fun j hj hjm => by
    linarith [hTmono 1 j le_rfl hj hjm]
  have hThi : ∀ j, 1 ≤ j → j ≤ m → T j < pVol L := fun j hj hjm =>
    (hTmono j m hj hjm le_rfl).trans_lt hTm
  have hswE : sw < E := by linarith [hTlo m hm le_rfl]
  obtain ⟨F, hFd⟩ : ∃ F : Finset ℝ, F = insert 0 (insert E
      ((Finset.range (N + 1)).image a ∪ (Finset.range (q + 1)).image (fun i => t i + lY) ∪
        (Finset.Icc 1 m).image (fun j => T j + lY))) := ⟨_, rfl⟩
  have h0F : (0 : ℝ) ∈ F := by rw [hFd]; exact Finset.mem_insert_self _ _
  have hEF : E ∈ F := by rw [hFd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have haF : ∀ j ≤ N, a j ∈ F := fun j hj => by
    rw [hFd]
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_))))
    exact Finset.mem_range.2 (by omega)
  have htF : ∀ i ≤ q, t i + lY ∈ F := fun i hi => by
    rw [hFd]
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩))))
  have hTF : ∀ j, 1 ≤ j → j ≤ m → T j + lY ∈ F := fun j hj hjm => by
    rw [hFd]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj, hjm⟩, rfl⟩)))
  have hFsub : ∀ u ∈ F, 0 ≤ u ∧ u ≤ E := by
    intro u hu
    rw [hFd] at hu
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc] at hu
    rcases hu with rfl | rfl | ((⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · have hjN : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hj
      have h1 : (j : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hjN (by linarith)
      have h2 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      rw [ha]
      exact ⟨by linarith [hs0.1], by linarith⟩
    · have hiq : i ≤ q := Nat.lt_succ_iff.1 hi
      have h1 := htlo i hiq
      have h2 := hthi i hiq
      have h3 := hThi 1 le_rfl hm
      exact ⟨by linarith, by linarith⟩
    · have h1 := hTlo j hj.1 hj.2
      have h2 := hThi j hj.1 hj.2
      exact ⟨by linarith, by linarith⟩
  -- the grid size, then the mesh
  have hE0 : 0 < E := hsw0.trans hswE
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = max 1 (((np : ℝ) ^ 2) ^ Ag) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBd]; exact le_max_left _ _
  have hB0 : 0 < B := by linarith
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = max (2 * AF + 36) 0 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκd]; exact le_max_right _ _
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = F.card + 2 * E * B + 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 2 * E * B := by positivity
    have : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    linarith
  obtain ⟨Ng, hN₁, hNg1, hsize⟩ := hostClock_size (Fintype.card (Site L)) Fintype.card_pos A κ
    (max (pw + 2) (AF + 4)) (max N0 ((L : ℝ) ^ 2)) hA1
  have hNg0 : 0 < Ng := by linarith
  have hNκ : 1 ≤ Ng ^ κ := Real.one_le_rpow hNg1 hκ0
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = (B * Ng ^ κ)⁻¹ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδd]; exact inv_pos.2 (mul_pos hB0 (by linarith))
  have hnp : (0 : ℝ) < (np : ℝ) ^ 2 := by
    have : (0 : ℝ) < np := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne np)
    positivity
  have hδnp : δ ≤ ((np : ℝ) ^ 2) ^ (-Ag) := by
    rw [hδd, Real.rpow_neg hnp.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hnp _) ?_
    exact (hBd ▸ le_max_right _ _ : ((np : ℝ) ^ 2) ^ Ag ≤ B).trans
      (le_mul_of_one_le_right hB0.le hNκ)
  have hδNg : δ ≤ Ng ^ (-(2 * AF + 36)) := by
    rw [hδd, Real.rpow_neg hNg0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hNg0 _) ?_
    refine (Real.rpow_le_rpow_of_exponent_le hNg1 (hκd ▸ le_max_left _ _)).trans ?_
    exact le_mul_of_one_le_left (by linarith) hB1
  obtain ⟨n, gF, hstep, hn1, hncard, hlast, hnode⟩ :=
    hostClock_grid F E (δ / 2) hE0 (by positivity) h0F hEF hFsub
  have hnA : (n : ℝ) ≤ A * Ng ^ κ := by
    have e : E / (δ / 2) = 2 * E * B * Ng ^ κ := by
      rw [hδd]; field_simp
    have h1 : (F.card : ℝ) + 2 ≤ (F.card + 2) * Ng ^ κ :=
      le_mul_of_one_le_right (by positivity) hNκ
    rw [e] at hncard
    rw [hAd]
    linarith
  choose! idx hidx using hnode
  have hlt : ∀ u ∈ F, ∀ v ∈ F, u < v → idx u < idx v := fun u hu v hv huv =>
    hostClock_lt gF (by rw [(hidx u hu).2, (hidx v hv).2]; exact huv)
  -- the run clock
  obtain ⟨φ, hφ0, hφm, hφlip, hφsh⟩ := hostClock_warp (sw := sw) (iw := iw) (lY := lY) hsw0 hiw0
    (by linarith) hiwd.symm
  obtain ⟨g, hg⟩ : ∃ g : GridNodes n, ∀ i, g.time i = φ (gF.time i) :=
    ⟨⟨fun i => φ (gF.time i), by rw [gF.time_zero, hφ0], hφm.comp gF.strictMono⟩, fun _ => rfl⟩
  have hgt : ∀ k, gridTime g k = φ (gridTime gF k) := fun k => hg _
  have hgsh : ∀ k u, gridTime gF k = u + lY → iw ≤ u → gridTime g k = u := fun k u hk hu => by
    rw [hgt, hk, hφsh _ (by linarith)]
    ring
  have hmeshF : gF.MeshCond ((np : ℝ) ^ 2) Ag :=
    Real.iSup_le (fun k => (hstep k).trans (by linarith)) (Real.rpow_pos_of_pos hnp _).le
  have hmeshg : g.MeshCond Ng (2 * AF + 36) := by
    refine Real.iSup_le (fun k => ?_) (Real.rpow_pos_of_pos hNg0 _).le
    rw [hg, hg]
    refine (hφlip _ _ (gF.strictMono.monotone Fin.castSucc_lt_succ.le)).trans ?_
    linarith [hstep k]
  -- the indices
  obtain ⟨kj, hkj⟩ : ∃ kj : ℕ → ℕ,
      ∀ j, kj j = if j ≤ N then idx (a j) else idx (a N) + (j - N) := ⟨_, fun _ => rfl⟩
  obtain ⟨ret, hret⟩ : ∃ ret : ℕ → ℕ, ∀ j, ret j = if j = 0 then idx (a N) else
      if j ≤ m then idx (T j + lY) else idx (T m + lY) + (j - m) := ⟨_, fun _ => rfl⟩
  have hkjN : ∀ j ≤ N, kj j = idx (a j) := fun j hj => by rw [hkj, ite_eq_left hj]
  have hret0 : ret 0 = idx (a N) := by rw [hret, ite_eq_left rfl]
  have hretj : ∀ j, 1 ≤ j → j ≤ m → ret j = idx (T j + lY) := fun j hj hjm => by
    rw [hret, ite_eq_right (by omega), ite_eq_left hjm]
  have hretbig : ∀ j, m ≤ j → ret j = idx (T m + lY) + (j - m) := fun j hj => by
    rcases hj.eq_or_lt with h1 | h1
    · rw [← h1, hretj m hm le_rfl, Nat.sub_self, Nat.add_zero]
    · rw [hret, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsw1' : sw < T 1 + lY := by linarith [hTlo 1 le_rfl hm]
  have hkjmono : StrictMono kj := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    by_cases h1 : j + 1 ≤ N
    · rw [hkjN j (by omega), hkjN (j + 1) h1]
      exact hlt _ (haF j (by omega)) _ (haF (j + 1) h1) (halt j)
    · have h2 : kj (j + 1) = idx (a N) + (j + 1 - N) := by rw [hkj, ite_eq_right h1]
      by_cases h3 : j ≤ N
      · have h4 : j = N := by omega
        rw [h2, hkjN j h3, h4]
        omega
      · rw [h2, hkj, ite_eq_right h3]
        omega
  have hretmono : StrictMono ret := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    rcases Nat.eq_zero_or_pos j with h1 | h1
    · subst h1
      rw [hret0, hretj 1 le_rfl hm]
      exact hlt _ (haF N le_rfl) _ (hTF 1 le_rfl hm) (by rw [haN]; exact hsw1')
    · by_cases h2 : j < m
      · rw [hretj j h1 h2.le, hretj (j + 1) (by omega) h2]
        exact hlt _ (hTF j h1 h2.le) _ (hTF (j + 1) (by omega) h2)
          (by linarith [hTinc j h1 h2])
      · rw [hretbig j (by omega), hretbig (j + 1) (by omega)]
        omega
  have haidx : ∀ j ≤ N, gridTime gF (idx (a j)) = a j := fun j hj => (hidx _ (haF j hj)).2
  have hnret0 : gridTime gF (ret 0) = sw := by rw [hret0, haidx N le_rfl, haN]
  have hgret0 : gridTime g (ret 0) = iw :=
    hgsh _ _ (by rw [hnret0]; linarith) le_rfl
  have hfreenode : ∀ i ≤ q, gridTime g (idx (t i + lY)) = t i := fun i hi =>
    hgsh _ _ (hidx _ (htF i hi)).2 (htlo i hi)
  have hgn : gridTime g n = pVol L :=
    hgsh _ _ (by rw [hlast, hEd]) (by linarith [hTlo m hm le_rfl])
  obtain ⟨x, hxd⟩ : ∃ x : ℝ,
      x = max 1 (truncCap (Fintype.card (Site L)) n Ng (max (pw + 2) (AF + 4))) := ⟨_, rfl⟩
  have hx : x ≤ Real.sqrt Ng := hxd ▸ hsize n hn1 hnA
  have hx1 : 1 ≤ x := hxd ▸ le_max_left _ _
  refine ⟨n, gF, g, N, kj, ret, fun i => idx (t i + lY), x, Ng, hmeshF, ?_, hretmono,
    by rw [hret0, hkjN N le_rfl], fun i hi => ?_, by rw [hgret0]; exact hiw1,
    by rw [hgret0]; exact hiw2, fun j hj hjm => ?_, ?_, ?_, hgn.le, ?_, fun i hi => ?_, ?_,
    fun i hi => ?_⟩
  · rw [← hs0d, ← hswd]
    refine ⟨hkjmono, ?_, ?_, ?_, fun j hj => ?_⟩
    · rw [hkjN N le_rfl]
      exact (hidx _ (haF N le_rfl)).1
    · rw [hkjN 0 (Nat.zero_le _), haidx 0 (Nat.zero_le _), ha]
      simp
    · rw [hkjN N le_rfl, haidx N le_rfl, haN]
    · have e : a (j + 1) - a j = h := by
        rw [ha, ha]
        push_cast
        ring
      rw [hkjN j hj.le, hkjN (j + 1) hj, haidx j hj.le, haidx (j + 1) hj, e]
      exact ⟨hh1, hh2⟩
  · have h1 : sw ≤ gridTime gF i := hnret0 ▸ hostClock_mono gF hi
    rw [hgt, hφsh _ h1, ← hlYd]
    ring
  · rw [hretj j hj hjm]
    exact hgsh _ _ (hidx _ (hTF j hj hjm)).2 (hTlo j hj hjm).le
  · rw [hretj m hm le_rfl]
    refine hostClock_lt gF ?_
    rw [(hidx _ (hTF m hm le_rfl)).2, hlast, hEd]
    linarith [hThi m hm le_rfl]
  · rw [← hγd]
    refine ⟨hγ0, hγ1, hγinv, (le_max_left _ _).trans hN₁, (le_max_right _ _).trans hN₁, hmeshg,
      hx1, hxd ▸ le_max_right _ _, ?_⟩
    calc x ^ 2 ≤ Real.sqrt Ng ^ 2 := pow_le_pow_left₀ (by linarith) hx 2
      _ = Ng := Real.sq_sqrt hNg0.le
  · change ret 0 ≤ idx (t 0 + lY)
    rw [hret0, ht0, show iw + lY = a N by rw [haN]; linarith]
  · exact hlt _ (htF i hi.le) _ (htF (i + 1) hi) (by linarith [htinc i hi])
  · rw [hretj 1 le_rfl hm]
    exact (hlt _ (htF q le_rfl) _ (hTF 1 le_rfl hm) (by linarith [hthi q le_rfl])).le
  · rw [← hγd, hfreenode i hi.le, hfreenode (i + 1) hi, remVar, remVar, htV i hi.le,
      htV (i + 1) hi, hVsucc]
    ring

/-- The first level: it is at least `1`, and it is `1` or its time is below `R θ`. -/
private theorem hostClock_level {C₁ R M θ : ℝ} (hC : 0 < C₁ * Real.log M) (hR : 1 < R) :
    1 ≤ firstLevel C₁ R M θ ∧
      (firstLevel C₁ R M θ = 1 ∨ levelTime C₁ R M (firstLevel C₁ R M θ) < R * θ) := by
  have hne : {l : ℕ | 1 ≤ l ∧ θ ≤ levelTime C₁ R M l}.Nonempty := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (θ / (C₁ * Real.log M)) hR
    refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
    rw [div_lt_iff₀ hC] at hk
    rw [levelTime, Nat.add_sub_cancel]
    linarith
  have hmem : 1 ≤ firstLevel C₁ R M θ ∧ θ ≤ levelTime C₁ R M (firstLevel C₁ R M θ) :=
    Nat.sInf_mem hne
  refine ⟨hmem.1, ?_⟩
  rcases hmem.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  · right
    obtain ⟨k, hk⟩ : ∃ k, firstLevel C₁ R M θ = k + 2 :=
      ⟨firstLevel C₁ R M θ - 2, by omega⟩
    have hnot : k + 1 ∉ {l : ℕ | 1 ≤ l ∧ θ ≤ levelTime C₁ R M l} :=
      Nat.notMem_of_lt_sInf (show k + 1 < firstLevel C₁ R M θ by omega)
    have h1 : levelTime C₁ R M (k + 1) < θ :=
      not_le.1 fun h' => hnot ⟨Nat.le_add_left 1 k, h'⟩
    have e : levelTime C₁ R M (k + 2) = R * levelTime C₁ R M (k + 1) := by
      simp only [levelTime, show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, pow_succ]
      ring
    rw [hk, e]
    exact mul_lt_mul_of_pos_left h1 (by linarith)

/-- `M D^x` as a power of `M`. -/
private theorem hostClock_scale {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M * dPow M x = M ^ (1 + x / 10000) := by
  rw [dPow, Transmission.transD, ← Real.rpow_mul hM.le, Real.rpow_add hM, Real.rpow_one]
  ring_nf

/-- The thresholds in `M` for the level times and the two free increments of §33. -/
private theorem hostClock_late (C₁ R c₃ D : ℝ) (hc₃ : 0 < c₃) (hD : 10 ≤ D) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ 1 ≤ Real.log M ∧ C₁ * Real.log M < lastTime M ∧
      R * (M * dPow M (-(136 / 100000))) < lastTime M ∧
      (M ^ (-(2 * D + 130))) ^ 2 + Real.exp (-(40 * cenR c₃ M)) ≤ M ^ (-(63 : ℝ)) := by
  have hr1 : (0 : ℝ) < 1 + -(1 / 10000) / 10000 := by norm_num
  have hr2 : (0 : ℝ) < 1 + -(1 / 10000) / 10000 + -(8 / 100000) / 10000 := by norm_num
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℝ),
    ((isLittleO_log_rpow_atTop hr1).const_mul_left C₁).def (c := 1 / 2) (by norm_num),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 126 / 1000000000)).eventually_gt_atTop R,
    ((isLittleO_log_rpow_atTop hr2).const_mul_left 1600).def hc₃] with M hΛ hM2 h1 h2 h3
  have hM0 : 0 < M := by linarith
  have hlast : lastTime M = M ^ (1 + -(1 / 10000) / 10000 : ℝ) := by
    rw [lastTime, hostClock_scale hM0]
  refine ⟨hM0, hΛ, ?_, ?_, ?_⟩
  · have hp := Real.rpow_pos_of_pos hM0 (1 + -(1 / 10000) / 10000)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at h1
    have h4 := (le_abs_self _).trans h1
    rw [hlast]
    linarith
  · have e : M ^ (1 + -(1 / 10000) / 10000 : ℝ) =
        M ^ (126 / 1000000000 : ℝ) * M ^ (1 + -(136 / 100000) / 10000 : ℝ) := by
      rw [← Real.rpow_add hM0]
      congr 1
      norm_num
    rw [hostClock_scale hM0, hlast, e]
    exact mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hM0 _)
  · have hR : cenR c₃ M =
        c₃ * M ^ (1 + -(1 / 10000) / 10000 + -(8 / 100000) / 10000 : ℝ) / 1000 := by
      have hd : dPow M (-(8 / 100000)) = M ^ (-(8 / 100000) / 10000 : ℝ) := by
        rw [dPow, Transmission.transD, ← Real.rpow_mul hM0.le]
        ring_nf
      rw [cenR, cenTau, hlast, hd, Real.rpow_add hM0 (1 + -(1 / 10000) / 10000)]
      ring
    have hp := Real.rpow_pos_of_pos hM0
      (1 + -(1 / 10000) / 10000 + -(8 / 100000) / 10000 : ℝ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at h3
    have h4 := (le_abs_self _).trans h3
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    have hexp : Real.exp (-(40 * cenR c₃ M)) ≤ M ^ (-(63 : ℝ)) / 2 := by
      have h5 : -(40 * cenR c₃ M) ≤ Real.log M * -(63 : ℝ) - Real.log 2 := by
        rw [hR]
        linarith
      have h6 := Real.exp_le_exp.2 h5
      rwa [Real.exp_sub, Real.exp_log two_pos, ← Real.rpow_def_of_pos hM0] at h6
    have hsq : (M ^ (-(2 * D + 130))) ^ 2 ≤ M ^ (-(63 : ℝ)) / 2 := by
      have h5 : (M ^ (-(2 * D + 130))) ^ 2 ≤ M ^ (-(63 : ℝ) + -1) := by
        rw [← Real.rpow_mul_natCast hM0.le]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        push_cast
        linarith
      rw [Real.rpow_add hM0, Real.rpow_neg_one] at h5
      refine h5.trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos hM2) (Real.rpow_pos_of_pos hM0 _).le
    linarith

/-- The clocks of §33: returns at the ordinary times `T_j`, `j ≤ J`, and at the last time `T`, and
two free increments. -/
theorem clock_exist (lo : LowPar) (hlo : 0 < lo.cq ∧ lo.cq ≤ lo.Cq ∧ 10 ≤ lo.D₂) (pr : CenPar)
    (hpr : 62 ≤ pr.C₁ ∧ 2 ≤ pr.Rs ∧ 0 < pr.c₃) (L₀ Ag : ℝ) (hL₀ : 0 < L₀) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (𝔪 Y : ℝ) (L np : ℕ) [NeZero L] [NeZero np], M / 2 ≤ 𝔪 → 𝔪 ≤ M →
    lo.cq * Real.log M ≤ Y → Y ≤ lo.Cq * Real.log M → M ≤ L → 100 * lastTime M ≤ pVol L →
    ∃ (n : ℕ) (gF g : GridNodes n) (N : ℕ) (kj ret : ℕ → ℕ) (k₁ k₂ k₃ : ℕ) (x Ng : ℝ),
      gF.MeshCond ((np : ℝ) ^ 2) Ag ∧
      IsStageDiv gF L₀ (Stage.dExp * Real.log (dPow M 1)) (60 * Real.log 𝔪) N kj ∧
      StrictMono ret ∧ ret 0 = kj N ∧
      (∀ i, ret 0 ≤ i → gridTime gF i = gridTime g i + Real.log Y) ∧
      Real.log M ≤ gridTime g (ret 0) ∧ gridTime g (ret 0) ≤ 61 * Real.log M ∧
      (∀ j, 1 ≤ j → j ≤ cenJ pr.C₁ pr.Rs M →
        gridTime g (ret j) = levelTime pr.C₁ pr.Rs M j) ∧
      gridTime g (ret (cenJ pr.C₁ pr.Rs M + 1)) = lastTime M ∧
      ret (cenJ pr.C₁ pr.Rs M + 1) < n ∧
      GridSizes L (Y / 𝔪) g Ng x pr.N0 pr.AF lo.pow ∧ gridTime g n ≤ pVol L ∧
      ret 0 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ k₃ ≤ ret 1 ∧
      remVar (Y / 𝔪) (gridTime g k₁) - remVar (Y / 𝔪) (gridTime g k₂) =
        (M ^ (-(2 * lo.D₂ + 130))) ^ 2 ∧
      remVar (Y / 𝔪) (gridTime g k₂) - remVar (Y / 𝔪) (gridTime g k₃) =
        Real.exp (-(40 * cenR pr.c₃ M)) := by
  obtain ⟨M₁, h⟩ := clock_nodes lo.cq lo.Cq L₀ Ag pr.N0 pr.AF lo.pow hlo.1 hlo.2.1 hL₀
  obtain ⟨M₂, h₂⟩ := eventually_atTop.1
    (hostClock_late pr.C₁ pr.Rs pr.c₃ lo.D₂ hpr.2.2 hlo.2.2)
  refine ⟨max M₁ M₂, fun M hM 𝔪 Y L np _ _ h𝔪 h𝔪M hY1 hY2 hML hp => ?_⟩
  obtain ⟨hM0, hΛ, hfirst, hgrow, hfree⟩ := h₂ M ((le_max_right _ _).trans hM)
  have hC₁ : 0 < pr.C₁ * Real.log M := mul_pos (by linarith [hpr.1]) (by linarith)
  have hR : 1 < pr.Rs := by linarith [hpr.2.1]
  have hlev := hostClock_level (θ := M * dPow M (-(136 / 100000))) hC₁ hR
  obtain ⟨J, hJd⟩ : ∃ J, cenJ pr.C₁ pr.Rs M = J := ⟨_, rfl⟩
  rw [show firstLevel pr.C₁ pr.Rs M (M * dPow M (-(136 / 100000))) = J from hJd] at hlev
  obtain ⟨hJ1, hJ⟩ := hlev
  rw [hJd]
  have hlevel1 : levelTime pr.C₁ pr.Rs M 1 = pr.C₁ * Real.log M := by simp [levelTime]
  have hJlast : levelTime pr.C₁ pr.Rs M J < lastTime M := by
    rcases hJ with h1 | h1
    · rw [h1, hlevel1]; exact hfirst
    · exact h1.trans hgrow
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ,
      ∀ j, T j = if j ≤ J then levelTime pr.C₁ pr.Rs M j else lastTime M := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ i, w i = if i = 0 then (M ^ (-(2 * lo.D₂ + 130))) ^ 2
      else Real.exp (-(40 * cenR pr.c₃ M)) := ⟨_, fun _ => rfl⟩
  have hTlevel : ∀ j ≤ J, T j = levelTime pr.C₁ pr.Rs M j := fun j hj => by rw [hT, ite_eq_left hj]
  have hTlast : T (J + 1) = lastTime M := by rw [hT, ite_eq_right (by omega)]
  have hlast0 : 0 < lastTime M := hC₁.trans hfirst
  have hT1 : 62 * Real.log M ≤ T 1 := by
    rw [hTlevel 1 hJ1, hlevel1]
    exact mul_le_mul_of_nonneg_right hpr.1 (by linarith)
  have hTinc : ∀ j, 1 ≤ j → j < J + 1 → T j < T (j + 1) := by
    intro j hj hjJ
    rcases (Nat.lt_succ_iff.1 hjJ).eq_or_lt with h1 | h1
    · rw [h1, hTlast, hTlevel J le_rfl]
      exact hJlast
    · rw [hTlevel j h1.le, hTlevel (j + 1) h1, levelTime, levelTime]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hR (by omega)) hC₁
  have hwpos : ∀ i : ℕ, i < 2 → 0 < w i := fun i _ => by
    rw [hw]
    split_ifs
    · exact pow_pos (Real.rpow_pos_of_pos hM0 _) 2
    · exact Real.exp_pos _
  have hwsum : ∑ i ∈ Finset.range 2, w i ≤ M ^ (-(63 : ℝ)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hw, hw, ite_eq_left rfl,
      ite_eq_right one_ne_zero]
    exact hfree
  obtain ⟨n, gF, g, N, kj, ret, kf, x, Ng, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    c13, c14, c15⟩ := h M ((le_max_left _ _).trans hM) 𝔪 Y L np h𝔪 h𝔪M
      ((le_mul_of_one_le_right hlo.1.le hΛ).trans hY1) hY2 hML (J + 1) T (Nat.le_add_left 1 J)
      hT1 hTinc (by rw [hTlast]; linarith) 2 w hwpos hwsum
  refine ⟨n, gF, g, N, kj, ret, kf 0, kf 1, kf 2, x, Ng, c1, c2, c3, c4, c5, c6, c7,
    fun j hj hjJ => ?_, ?_, c9, c10, c11, c12, c13 0 two_pos, c13 1 one_lt_two, c14, ?_, ?_⟩
  · rw [c8 j hj (by omega), hTlevel j hjJ]
  · rw [c8 (J + 1) (by omega) le_rfl, hTlast]
  · rw [c15 0 two_pos, hw, ite_eq_left rfl]
  · rw [c15 1 one_lt_two, hw, ite_eq_right one_ne_zero]

end Anderson2D.Inner
