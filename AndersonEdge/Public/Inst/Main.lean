module

public import AndersonEdge.Public.Main

/-!
# Nondegenerate instances of the main theorems

One point for the first bound of (68.8) [disp:lower:7], for each clause of Theorem 1 [th:scales],
for Theorem 3 [th:density], Corollaries 4 [th:edge], 5 [cor:band] and 9 [cor:global], and for
Theorems 33 [pow:main] and 34 [up:thm]. Each point is chosen after the constants of the theorem.
The windows have positive length, and the windows at the edge contain an energy `E` with `|E| = 4`.
-/

@[expose] public section

-- the file has examples and their private helpers only
set_option linter.privateModule false

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Inst

/-- A disorder `λ ≤ h₀` with `c_λ` above `u₀`. -/
private theorem main_lam (h₀ u₀ : ℝ) (hh : 0 < h₀) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ h₀ ∧ u₀ ≤ edgeShift lam := by
  obtain ⟨lam, ⟨h1, h2⟩, h3⟩ := ((edgeShift_tendsto.eventually_ge_atTop u₀).and
    (Ioo_mem_nhdsGT hh)).exists.imp fun lam h => (⟨h.2, h.1⟩ : lam ∈ Set.Ioo 0 h₀ ∧ _)
  exact ⟨lam, h1, h2.le, h3⟩

/-- The window of a set of scaled energies of positive length that is an interval. -/
private theorem main_window {sg lam : ℝ} (hsg : IsEdgeSign sg) (hl : 0 < lam) {I : Set ℝ}
    (hI : I.OrdConnected) (hv : 0 < volume I) : (branchSet sg lam I).OrdConnected ∧
      MeasurableSet (branchSet sg lam I) ∧ 0 < volume (branchSet sg lam I) := by
  have h := (ordConnected_branchSet_iff hsg hl I).2 hI
  refine ⟨h, h.measurableSet, ?_⟩
  rw [volume_branchSet hsg hl]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hv.ne'

/-- Both ratios of (2.5) [eq:counts] on an interval of positive length. -/
private theorem main_both {X : Space} {M q : ℝ} {J : Set ℝ} {F : ℝ → ℕ → Prop}
    (h : X.BothTail M J F q) (hJ : J.OrdConnected) (hv : 0 < volume J) :
    X.IntensityTail M J F q ∧ X.CondTail M J F q :=
  ⟨h.1 hJ.measurableSet hv, h.2 hJ hv⟩

/-- `C γ^{1/4}` of Theorem 33 [pow:main] is at most `2` for all large `s`. -/
private theorem main_gamma (C : ℝ) :
    ∃ s₁ : ℝ, ∀ s, s₁ ≤ s → C * widthGamma s ^ (1 / 4 : ℝ) ≤ 2 := by
  have h1 : Tendsto widthGamma atTop (nhds 0) := by
    have h3 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    rw [add_zero] at h3
    refine h3.congr fun s => ?_
    rw [widthGamma, add_div, one_div, id]
  have h2 := (h1.rpow_const (Or.inr (show (0 : ℝ) ≤ 1 / 4 by norm_num))).const_mul C
  rw [Real.zero_rpow (by norm_num), mul_zero] at h2
  exact eventually_atTop.1 (h2.eventually (ge_mem_nhds two_pos))

/-- The first bound of (68.8) [disp:lower:7] at `u = c_λ ≥ 1`, on `[u - 1, u + 1]`, at the upper
edge, on the torus of side `⌈3 e^{6c(u+1)} / λ⌉`. -/
example : ∃ (c lam u : ℝ) (l : ℕ) (hl : 0 < l), 0 < c ∧ 0 < lam ∧ u = edgeShift lam ∧ 1 ≤ u ∧
    0 < volume (Set.Icc (u - 1) (u + 1)) ∧
    (Space.torus l hl).intensity (invDisorder lam) (branchSet 1 lam (Set.Icc (u - 1) (u + 1)))
        (Space.ind fun _ r => lam * r ≤ Real.exp (0.29 * (c * u))) ≤
      ENNReal.ofReal (lam ^ 2 * Real.exp (-39 * (c * u))) * volume (Set.Icc (u - 1) (u + 1)) := by
  obtain ⟨c, lam₀, u₀, d₀, hc, -, hl₀, hd, H⟩ := smallRadiusBound
  obtain ⟨lam, h1, h2, h3⟩ := main_lam lam₀ (max u₀ 1) hl₀
  have hl : 0 < ⌈3 * Real.exp (6 * (c * (edgeShift lam + 1))) / lam⌉₊ :=
    Nat.ceil_pos.2 (by positivity)
  refine ⟨c, lam, edgeShift lam, _, hl, hc, h1, rfl, (le_max_right _ _).trans h3, ?_,
    H lam h1 h2 1 (.inl rfl) _ ((le_max_left _ _).trans h3)
      (by rw [sub_self, mul_zero]; exact hd.le) _ subset_rfl measurableSet_Icc (.torus _ hl)
      (Nat.le_ceil _)⟩
  rw [Real.volume_Icc, ENNReal.ofReal_pos]
  linarith

/-- Theorem 1 [th:scales] (i) at `u = c_λ` on `I = [u - 1/2, u + 1/2]`, lower edge: the window
contains `-4`, and both ratios of both tails hold on the torus of side `⌈e^{B(1+u)} / λ⌉`. -/
example : ∃ (lam u c C : ℝ) (l : ℕ) (hl : 0 < l), 0 < lam ∧ u = edgeShift lam ∧ 1 < u ∧
    0 < c ∧ c < C ∧
    let J := branchSet (-1) lam (Set.Icc (u - 1 / 2) (u + 1 / 2))
    let X := Space.torus l hl
    let low : ℝ → ℕ → Prop := fun _ r => lam * r < Real.exp (c * u)
    let upp : ℝ → ℕ → Prop := fun _ r => Real.exp (C * u) < lam * r
    (-4 : ℝ) ∈ J ∧ 0 < volume J ∧
    (X.IntensityTail (invDisorder lam) J low (Real.exp (-c * u)) ∧
      X.CondTail (invDisorder lam) J low (Real.exp (-c * u))) ∧
    (X.IntensityTail (invDisorder lam) J upp (Real.exp (-Real.exp (c * u))) ∧
      X.CondTail (invDisorder lam) J upp (Real.exp (-Real.exp (c * u)))) := by
  obtain ⟨d₀, u₀, c, C, B, hd, -, hu₀, hc, hC, -, ⟨lam₀, hl₀, H⟩, -⟩ := scales_holds
  obtain ⟨lam, h1, h2, h3⟩ := main_lam (min lam₀ (min d₀ 1)) u₀ (lt_min hl₀ (lt_min hd one_pos))
  have hd' : lam ≤ d₀ := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1' : lam ≤ 1 := h2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM : 1 ≤ invDisorder lam * d₀ := by
    rw [invDisorder, inv_mul_eq_div, one_le_div (by positivity)]
    nlinarith
  have hv : 0 < volume (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + 1 / 2)) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  obtain ⟨w1, -, w3⟩ := main_window (.inr rfl) h1 Set.ordConnected_Icc hv
  have hl : 0 < ⌈Real.exp (B * (1 + edgeShift lam)) / lam⌉₊ := Nat.ceil_pos.2 (by positivity)
  have K := H lam h1 (h2.trans (min_le_left _ _)) (-1) (.inr rfl) _ h3 (by linarith)
    (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + 1 / 2))
    (fun v hv => ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩,
      Set.mem_Iic.2 (by linarith [hv.2])⟩) (.torus _ hl)
  exact ⟨lam, edgeShift lam, c, C, _, hl, h1, rfl, hu₀.trans_le h3, hc, hC,
    ⟨edgeShift lam, ⟨by linarith, by linarith⟩, by rw [branchEnergy, shiftedEdge]; ring⟩, w3,
    main_both (K.1 (Nat.le_ceil _)) w1 w3, main_both K.2 w1 w3⟩

/-- Theorem 1 [th:scales] (ii) at `U = 1`, `ε = 1/2`, `I = [-1/2, 1/2]`, lower edge, on the torus
of side `⌈S / λ⌉ + 1`. -/
example : ∃ (b b' lam : ℝ) (l : ℕ) (hl : 0 < l), 0 < b ∧ b < b' ∧ 0 < lam ∧
    let J := branchSet (-1) lam (Set.Icc (-(1 / 2)) (1 / 2))
    let F : ℝ → ℕ → Prop := fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b')
    0 < volume J ∧ (Space.torus l hl).IntensityTail (invDisorder lam) J F (1 / 2) ∧
      (Space.torus l hl).CondTail (invDisorder lam) J F (1 / 2) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, H, -⟩ := scales_holds
  obtain ⟨b, b', hb, hb', lam, hl, S, H⟩ := H 1 (1 / 2) one_pos (by norm_num)
  obtain ⟨w1, -, w3⟩ := main_window (.inr rfl) hl
    (Set.ordConnected_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2)) (by rw [Real.volume_Icc]; norm_num)
  have K := H lam hl le_rfl (-1) (.inr rfl) (Set.Icc (-(1 / 2)) (1 / 2))
    (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (.torus (⌈S / lam⌉₊ + 1) (by omega))
    (show S / lam ≤ ((⌈S / lam⌉₊ + 1 : ℕ) : ℝ) by
      push_cast; linarith [Nat.le_ceil (S / lam)])
  exact ⟨b, b', lam, _, _, hb, hb', hl, w3, main_both K w1 w3⟩

/-- Theorem 1 [th:scales] (iii) at `ε = 1/2`, `s ≥ 1` with `λ √s ≤ h₀`,
`I = [-s - δs/2, -s + δs/2]`, lower edge, on the torus of side `⌈S / (λ √s)⌉ + 1`. -/
example : ∃ (Q : ℝ × ℝ → ℝ) (cε δ lam s : ℝ) (l : ℕ) (hl : 0 < l), IsGroundState Q ∧ 0 < cε ∧
    0 < δ ∧ 0 < lam ∧ 1 ≤ s ∧
    let J := branchSet (-1) lam (Set.Icc (-s - δ * s / 2) (-s + δ * s / 2))
    0 < volume J ∧ (Space.torus l hl).IntensityTail (invDisorder lam) J
      (fun _ r => 1 / 2 < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
      (Real.exp (-cε * s)) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, ⟨⟨Q, hQ⟩, H⟩, -⟩ := scales_holds
  obtain ⟨cε, hc, h₀, hh, δ, hδ, s₀, S, -, H⟩ := H Q hQ (1 / 2) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s, s = max s₀ 1 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := hs ▸ le_max_right _ _
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 (by linarith)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = h₀ / Real.sqrt s := ⟨_, rfl⟩
  have hl0 : 0 < lam := hlam ▸ div_pos hh hq
  have hle : lam * Real.sqrt s ≤ h₀ := by rw [hlam, div_mul_cancel₀ _ hq.ne']
  have hp : 0 < δ * s := mul_pos hδ (by linarith)
  have hv : 0 < volume (Set.Icc (-s - δ * s / 2) (-s + δ * s / 2)) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  have w3 := (main_window (.inr rfl) hl0 Set.ordConnected_Icc hv).2.2
  have K := H lam s hl0 (hs ▸ le_max_left _ _) hle (-1) (.inr rfl)
    (Set.Icc (-s - δ * s / 2) (-s + δ * s / 2)) measurableSet_Icc hv
    (fun v hv => abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    (.torus (⌈S / (lam * Real.sqrt s)⌉₊ + 1) (by omega))
    (show S / (lam * Real.sqrt s) ≤ ((⌈S / (lam * Real.sqrt s)⌉₊ + 1 : ℕ) : ℝ) by
      push_cast; linarith [Nat.le_ceil (S / (lam * Real.sqrt s))])
  exact ⟨Q, cε, δ, lam, s, _, _, hQ, hc, hδ, hl0, hs1, w3, K⟩

/-- Theorem 1 [th:scales], the spectral statement, on a set of energies that contains `4` and
`-4`. -/
example : ∃ d lam : ℝ, 0 < d ∧ 0 < lam ∧ (4 : ℝ) ∈ {E : ℝ | 4 - d ≤ |E|} ∧
    (-4 : ℝ) ∈ {E : ℝ | 4 - d ≤ |E|} ∧
    PlaneLocalized (invDisorder lam) {E | 4 - d ≤ |E|} := by
  obtain ⟨d, _, _, _, _, hd, -, -, -, -, -, -, -, -, lam, hl, H⟩ := scales_holds
  refine ⟨d, lam, hd, hl, ?_, ?_, H lam hl le_rfl⟩ <;>
    simp only [Set.mem_ofPred_eq, abs_neg, Nat.abs_ofNat] <;> linarith

/-- Theorem 3 [th:density] at the upper edge with `f(x) = max(0, 1 - |x|)`: the weak limit, and
(2.11) [eq:E] on the plane on the window `[0, 1]`. -/
example : ∃ (ρ ρlam : ℝ → ℝ) (lam η C : ℝ), IsEdgeDensity ρ ∧ 0 < lam ∧ 0 < η ∧ 0 < C ∧
    Tendsto (fun lam : ℝ => ENNReal.ofReal (invDisorder lam) *
        Space.plane.total (invDisorder lam) Set.univ
          fun E => ENNReal.ofReal (max 0 (1 - |invDisorder lam * (shiftedEdge lam - 1 * E)|)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫⁻ v, ENNReal.ofReal (max 0 (1 - |v|) * ρ v))) ∧
    Space.plane.total (invDisorder lam) (branchSet 1 lam (Set.Icc 0 1)) (fun _ => 1) =
      ENNReal.ofReal (lam ^ 2) * ∫⁻ v in Set.Icc 0 1, ENNReal.ofReal (ρlam v) ∧
    ∀ v ∈ Set.Icc (0 : ℝ) 1, |ρlam v - ρ v| ≤ C * Space.plane.sizeL lam ^ (-η) * ρ v := by
  obtain ⟨ρ, hρ, -, -, hw, -, ⟨b₀, η, C, L₀, hb, hη, hC, hL₀, H⟩, -⟩ := density_unconditional
  have hf : Continuous fun x : ℝ => max 0 (1 - |x|) := by fun_prop
  have hs : HasCompactSupport fun x : ℝ => max 0 (1 - |x|) :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => by
      refine max_eq_left (sub_nonpos.2 (le_of_not_gt fun h => hx ?_))
      exact ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  have T := hw 1 (.inl rfl) _ hf hs fun x => le_max_left _ _
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = min L₀⁻¹ (Real.exp (-(1 / b₀))) := ⟨_, rfl⟩
  have h0 : 0 < L₀ := by linarith
  have hl : 0 < lam := hlam ▸ lt_min (inv_pos.2 h0) (Real.exp_pos _)
  have hL : L₀ ≤ Space.plane.sizeL lam := by
    rw [Space.sizeL, le_inv_comm₀ h0 hl, hlam]
    exact min_le_left _ _
  have hb1 : 1 ≤ b₀ * Real.log (Space.plane.sizeL lam) := by
    have h1 : 1 / b₀ ≤ Real.log lam⁻¹ := by
      rw [Real.log_inv, le_neg, ← Real.log_exp (-(1 / b₀))]
      exact Real.log_le_log hl (hlam ▸ min_le_right _ _)
    rw [Space.sizeL, mul_comm]
    exact (div_le_iff₀ hb).1 h1
  obtain ⟨ρlam, -, h2, h3⟩ := H lam hl 1 (.inl rfl) .plane hL
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-(b₀ * Real.log (Space.plane.sizeL lam)))
      (b₀ * Real.log (Space.plane.sizeL lam)) := Set.Icc_subset_Icc (by linarith) hb1
  exact ⟨ρ, ρlam, lam, η, C, hρ, hl, hη, hC, T, h2 _ hsub measurableSet_Icc,
    fun v hv => h3 v (hsub hv)⟩

/-- Corollary 4 [th:edge] at `E = 4` on the one-sided window `[4 - 1/M, 4]`, on the torus of side
`⌈e^{B K_E}⌉`: both ratios of both tails. -/
example : ∃ (M B cm Cp c₁ : ℝ) (l : ℕ) (hl : 0 < l), 1 < M ∧ 0 < c₁ ∧
    let J := Set.Icc (4 - 1 / M) 4
    let X := Space.torus l hl
    let low : ℝ → ℕ → Prop := fun _ r => (r : ℝ) < Real.exp (cm * edgeScale M 4)
    let upp : ℝ → ℕ → Prop := fun _ r => Real.exp (Cp * edgeScale M 4) < r
    0 < volume J ∧ Real.exp (B * edgeScale M 4) ≤ l ∧
    (X.IntensityTail M J low (Real.exp (-c₁ * edgeScale M 4)) ∧
      X.CondTail M J low (Real.exp (-c₁ * edgeScale M 4))) ∧
    (X.IntensityTail M J upp (Real.exp (-Real.exp (c₁ * edgeScale M 4))) ∧
      X.CondTail M J upp (Real.exp (-Real.exp (c₁ * edgeScale M 4)))) := by
  obtain ⟨d₀, B, cm, Cp, c₁, M₀, hd, -, -, -, -, hc, hM₀, H⟩ := edge_holds
  obtain ⟨M, hM⟩ : ∃ M, M = max M₀ d₀⁻¹ := ⟨_, rfl⟩
  have hM0 : M₀ ≤ M := hM ▸ le_max_left _ _
  have hM1 : 1 < M := hM₀.trans_le hM0
  have hMp : 0 < M := by linarith
  have h1 : 1 / M ≤ d₀ := by
    rw [one_div, inv_le_comm₀ hMp hd, hM]
    exact le_max_right _ _
  have h2 : 0 < 1 / M := by positivity
  have h3 : 1 / M < 1 := (div_lt_one hMp).2 hM1
  have hv : 0 < volume (Set.Icc (4 - 1 / M) 4) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  have h4 : |(4 : ℝ)| = 4 := Nat.abs_ofNat 4
  have hl : 0 < ⌈Real.exp (B * edgeScale M 4)⌉₊ := Nat.ceil_pos.2 (Real.exp_pos _)
  have K := (H M hM0).1 4 (by rw [h4, sub_self]) (by rw [h4, sub_self]; exact hd.le)
    (Set.Icc (4 - 1 / M) 4) Set.ordConnected_Icc hv (fun v hv => by
      have h5 : |v| = v := abs_of_nonneg (by linarith [hv.1])
      refine ⟨⟨hv.1, by linarith [hv.2]⟩, ?_, ?_⟩
      · rw [h5]; linarith [hv.2]
      · rw [h5]; linarith [hv.1]) (.torus _ hl)
  exact ⟨M, B, cm, Cp, c₁, _, hl, hM1, hc, hv, Nat.le_ceil _,
    main_both (K.1 (Nat.le_ceil _)) Set.ordConnected_Icc hv,
    main_both (K.2 ((min_le_left _ _).trans (Nat.le_ceil _))) Set.ordConnected_Icc hv⟩

/-- Corollary 5 [cor:band] at the energy `E = 0`, on the torus of side `⌈e^{B 𝓛(0)}⌉`: both ratios
of both tails. -/
example : ∃ (M B c C b : ℝ) (l : ℕ) (hl : 0 < l), 1 < M ∧ 0 < b ∧
    let J := bandWindow M 0
    let X := Space.torus l hl
    let low : ℝ → ℕ → Prop := fun _ r => (r : ℝ) < Real.exp (c * bandScale M 0)
    let upp : ℝ → ℕ → Prop := fun _ r => Real.exp (C * bandScale M 0) < r
    0 < volume J ∧ Real.exp (B * bandScale M 0) ≤ l ∧
    (X.IntensityTail M J low (C * Real.exp (-b * bandScale M 0)) ∧
      X.CondTail M J low (C * Real.exp (-b * bandScale M 0))) ∧
    (X.IntensityTail M J upp (C * Real.exp (-Real.exp (b * bandScale M 0))) ∧
      X.CondTail M J upp (C * Real.exp (-Real.exp (b * bandScale M 0)))) := by
  obtain ⟨b, B, c, C, M, hb, -, -, -, hM, H⟩ := band_holds
  have hh : 0 < height M 0 := by
    unfold height
    exact lt_of_lt_of_le one_pos (le_add_of_nonneg_right (le_max_right _ _))
  have hp : 0 < height M 0 / M := div_pos hh (by linarith)
  have ho : (bandWindow M 0).OrdConnected := Set.ordConnected_Icc.inter Set.ordConnected_Icc
  have hv : 0 < volume (bandWindow M 0) := by
    refine lt_of_lt_of_le ?_ (measure_mono (show Set.Icc 0 (min (height M 0 / M) 4) ⊆
      bandWindow M 0 from fun v hv => ?_))
    · rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
      exact lt_min hp (by norm_num)
    · have h1 := hv.2.trans (min_le_left _ _)
      have h2 := hv.2.trans (min_le_right _ _)
      exact ⟨⟨by linarith [hv.1], by linarith⟩, by linarith [hv.1], h2⟩
  have hl : 0 < ⌈Real.exp (B * bandScale M 0)⌉₊ := Nat.ceil_pos.2 (Real.exp_pos _)
  have K := (H M le_rfl).1 0 ⟨by norm_num, by norm_num⟩ (.torus _ hl) (Nat.le_ceil _)
  exact ⟨M, B, c, C, b, _, hl, hM, hb, hv, Nat.le_ceil _, main_both K.1 ho hv,
    main_both K.2 ho hv⟩

/-- Corollary 9 [cor:global] at `λ = λ₀`, for two different sites of the torus of side `5` and of
the plane. -/
example : ∃ c C lam : ℝ, 0 < c ∧ 0 < C ∧ 0 < lam ∧ (0 : Site 5) ≠ (2, 1) ∧
    (0 : Plane) ≠ (3, 4) ∧
    ∫⁻ ω, torusVar (invDisorder lam) Set.univ (0 : Site 5) (2, 1) ω ∂noiseLaw 5 ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.exp (-C * invDisorder lam) *
        torusDist (0 : Site 5) (2, 1))) ∧
    ∫⁻ ω, (planeKernel (invDisorder lam) ω (3, 4) 0).variation Set.univ ∂planeLaw ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.exp (-C * invDisorder lam) *
        planeDist 0 (3, 4))) := by
  obtain ⟨c, C, lam, hc, hC, hl, H⟩ := global_holds
  obtain ⟨H1, H2, -⟩ := H lam hl le_rfl
  exact ⟨c, C, lam, hc, hC, hl, by decide, by decide, H1 5 0 (2, 1), H2 0 (3, 4)⟩

/-- Theorem 33 [pow:main] with Corollary 35 [flow:main] at `B = 1`, `ε = 1/1000`, `J = [-1, 1]`,
upper edge, `δ = 0`, on the torus of side `⌈λ⁻³⌉`: the two-sided count, the limit of the count, the
bound at the largest radius and the deviation of the count. -/
example : ∃ (CB a₁ a₂ κ lam s : ℝ) (l : ℕ) (hl : 0 < l) (_ : NeZero l), 0 < CB ∧ 0 < a₁ ∧ 0 < κ ∧
    0 < lam ∧ lam < 1 ∧ 1 < s ∧ s = edgeShift lam - 0 / lam ^ 2 ∧
    CB * widthGamma s ^ (1 / 4 : ℝ) ≤ 2 ∧ lam ^ (-3 : ℤ) ≤ (l : ℝ) ∧
    let J := freeWindow 1 lam 0 (Set.Icc (-1) 1)
    let X := Space.torus l hl
    (ENNReal.ofReal (a₁ * lam ^ 2) * volume (Set.Icc (-1 : ℝ) 1) ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ENNReal.ofReal (a₂ * lam ^ 2) * volume (Set.Icc (-1 : ℝ) 1)) ∧
    |(X.total (invDisorder lam) J fun _ => 1).toReal / (lam ^ 2 * 2) - 1 / (4 * Real.pi)| ≤
      1 / 1000 ∧
    X.intensity (invDisorder lam) J
        (Space.ind fun _ r => r ≤ κ * (Real.sqrt s / lam) * (2 / widthGamma s) ^ (1 / 6 : ℝ)) ≤
      ENNReal.ofReal (1 / 1000 * lam ^ 2) * volume (Set.Icc (-1 : ℝ) 1) ∧
    ∫⁻ ω, ENNReal.ofReal ((normCount l lam 2 J ω -
      ∫ ω', normCount l lam 2 J ω' ∂noiseLaw l) ^ 2) ∂noiseLaw l ≤ ENNReal.ofReal (1 / 1000) := by
  obtain ⟨CB, hCB, ⟨a₁, a₂, s₀, ha, hs₀, H1⟩, H2⟩ := width_unconditional 1 one_pos
  obtain ⟨K, κ, s₀', hκ, -, H2⟩ := H2 (1 / 1000) (by norm_num)
  obtain ⟨s₁, g1⟩ := main_gamma CB
  obtain ⟨s₂, g2⟩ := main_gamma K
  obtain ⟨lam, h1, h2, h3⟩ := main_lam (1 / 2) (max (max s₀ s₀') (max s₁ s₂)) (by norm_num)
  have e : edgeShift lam - 0 / lam ^ 2 = edgeShift lam := by rw [zero_div, sub_zero]
  have t0 : s₀ ≤ edgeShift lam := ((le_max_left _ _).trans (le_max_left _ _)).trans h3
  have t0' : s₀' ≤ edgeShift lam := ((le_max_right _ _).trans (le_max_left _ _)).trans h3
  have w1 := g1 _ (((le_max_left _ _).trans (le_max_right _ _)).trans h3)
  have w2 := g2 _ (((le_max_right _ _).trans (le_max_right _ _)).trans h3)
  have hv : 0 < volume (Set.Icc (-1 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
  have hr : (volume (Set.Icc (-1 : ℝ) 1)).toReal = 2 := by rw [Real.volume_Icc]; norm_num
  have hl : 0 < ⌈lam ^ (-3 : ℤ)⌉₊ := Nat.ceil_pos.2 (zpow_pos h1 _)
  have i : NeZero ⌈lam ^ (-3 : ℤ)⌉₊ := ⟨hl.ne'⟩
  have hw : CB * widthGamma (edgeShift lam - 0 / lam ^ 2) ^ (1 / 4 : ℝ) ≤
      (volume (Set.Icc (-1 : ℝ) 1)).toReal := by rw [e, hr]; exact w1
  have T1 := H1 lam 0 h1 (by linarith) le_rfl (by rwa [e]) 1 (.inl rfl) _ subset_rfl
    Set.ordConnected_Icc hv hw (.torus _ hl) (Nat.le_ceil _)
  have T2 := H2 lam 0 h1 (by linarith) le_rfl (by rwa [e]) 1 (.inl rfl) _ subset_rfl
    Set.ordConnected_Icc hv hw
  have T3 := T2.1 (.torus _ hl) (Nat.le_ceil _)
  have T4 := T2.2 _ (Nat.le_ceil _)
  rw [e, hr] at T3
  rw [hr] at T4
  have hg : 0 < widthGamma (edgeShift lam) := by
    have := Real.log_pos (hs₀.trans_le t0)
    have : 0 < edgeShift lam := by linarith
    unfold widthGamma
    positivity
  exact ⟨CB, a₁, a₂, κ, lam, edgeShift lam, _, hl, i, hCB, ha, hκ, h1, by linarith,
    hs₀.trans_le t0, e.symm, w1, Nat.le_ceil _, T1, T3.1 w2, T3.2 _ (by positivity) le_rfl, T4⟩

/-- Theorem 34 [up:thm] at `J = [-1, 1]`, `ε = 1/1000`, `R = 1`, upper edge, `δ = 0`, on the torus
of side `⌈λ⁻³⌉`: the deviation of the count and the bound on small radii. -/
example : ∃ (CJ lam s : ℝ) (l : ℕ) (hl : 0 < l) (_ : NeZero l), 0 < CJ ∧ 0 < lam ∧ lam < 1 ∧
    1 < s ∧ s = edgeShift lam - 0 / lam ^ 2 ∧ lam ^ (-3 : ℤ) ≤ (l : ℝ) ∧
    let J := freeWindow 1 lam 0 (Set.Icc (-1) 1)
    ∫⁻ ω, ENNReal.ofReal ((normCount l lam 1 J ω - 2 / (4 * Real.pi)) ^ 2) ∂noiseLaw l ≤
      ENNReal.ofReal (1 / 1000) ∧
    (Space.torus l hl).intensity (invDisorder lam) J (Space.ind fun _ r => r ≤ (1 : ℝ)) ≤
      ENNReal.ofReal (CJ * lam ^ 2 * (lam * 1 / Real.sqrt s) ^ (2 / 3 : ℝ)) := by
  have hv : 0 < volume (Set.Icc (-1 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
  have hr : (volume (Set.Icc (-1 : ℝ) 1)).toReal = 2 := by rw [Real.volume_Icc]; norm_num
  obtain ⟨H1, CJ, s₁, hC, h1s, H2⟩ :=
    core_unconditional _ Set.ordConnected_Icc (Metric.isBounded_Icc (-1 : ℝ) 1) hv
  obtain ⟨s₀, H1⟩ := H1 (1 / 1000) (by norm_num)
  obtain ⟨lam, h1, h2, h3⟩ := main_lam (1 / 2) (max s₀ s₁) (by norm_num)
  have e : edgeShift lam - 0 / lam ^ 2 = edgeShift lam := by rw [zero_div, sub_zero]
  have t0 : s₀ ≤ edgeShift lam := (le_max_left _ _).trans h3
  have t1 : s₁ ≤ edgeShift lam := (le_max_right _ _).trans h3
  have hl : 0 < ⌈lam ^ (-3 : ℤ)⌉₊ := Nat.ceil_pos.2 (zpow_pos h1 _)
  have i : NeZero ⌈lam ^ (-3 : ℤ)⌉₊ := ⟨hl.ne'⟩
  have T1 := (H1 lam 0 h1 (by linarith) le_rfl (by rwa [e]) 1 (.inl rfl)).1 _ (Nat.le_ceil _)
  rw [hr] at T1
  have T2 := H2 lam 0 h1 (by linarith) le_rfl (by rwa [e]) 1 (.inl rfl) 1 le_rfl (.torus _ hl)
    (Nat.le_ceil _)
  rw [e] at T2
  exact ⟨CJ, lam, edgeShift lam, _, hl, i, hC, h1, by linarith, h1s.trans_le t1, e.symm,
    Nat.le_ceil _, T1, T2⟩

end AndersonEdge.Inst
