module

public import AndersonEdge.Global.Outer
public import AndersonEdge.Join.Bounded
public import AndersonEdge.Join.Strip

/-!
# Corollary 9 near the shifted edge

The two regions of the proof of Corollary 9 [cor:global] that use the periodic tests: the strip
`4 - d₀ ≤ |E| ≤ B_λ - λ² u₀`, covered by `O(M)` strips of width two with (67.1) [eq:commonblock],
and the bounded strip about `B_λ`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The exponent of (67.1) [eq:commonblock] as a rate in the distance `d`. -/
private theorem strip_rate_eq (c lam N d : ℝ) : c * (lam * d / N) = c * lam / N * d := by ring

/-- From the pairs of patches on all large tori to the total variation on every space, in the proof
of Corollary 9 [cor:global]: a short torus has the trivial bound one. -/
theorem varLe_of_tori {sg lam T A a N K : ℝ} (hsg : IsEdgeSign sg) (h0 : 0 < lam)
    (h1 : lam ≤ 1 / 4) {J : Set ℝ} (hJ : MeasurableSet J) (hT : ∀ u ∈ J, 1 + |u| ≤ T)
    (hA : 0 ≤ A)
    (h : ∀ X : Space, X.SideGE (10 * N / lam) → ∀ J' ⊆ J, MeasurableSet J' →
      X.PairLe sg lam J' fun d => ENNReal.ofReal (A * Real.exp (-(a * d))))
    (hK : 1 ≤ K) (hv : volume J ≤ ENNReal.ofReal (2 * T))
    (k1 : A * (2 * T) ≤ Real.exp (K * invDisorder lam))
    (k2 : Real.exp (-(K * invDisorder lam)) ≤ a)
    (k3 : 10 * N / lam ≤ Real.exp (K * invDisorder lam)) (X : Space) :
    X.VarLe (invDisorder lam) (branchSet sg lam J) fun d =>
      ENNReal.ofReal (wideRate K (invDisorder lam) d) := by
  have hM1 : 1 ≤ invDisorder lam := (invDisorder_facts h0 (h1.trans (by norm_num))).1
  have hf : ∀ d : ℕ, ENNReal.ofReal (A * Real.exp (-(a * d))) * volume J ≤
      ENNReal.ofReal (wideRate K (invDisorder lam) d) := fun d => by
    refine (mul_le_mul_right hv _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_wideRate k1 k2 d))
    ring
  cases X with
  | plane =>
    have h2 : ToriPairLe sg lam J (fun d => ENNReal.ofReal (A * Real.exp (-(a * d))))
        ⌈10 * N / lam⌉₊ := fun l hl hl' J' hJ' hm =>
      h (.torus l hl) ((Nat.le_ceil _).trans (by exact_mod_cast hl')) J' hJ' hm
    exact (varLe_plane_of_pairs hsg h0 h1 hJ hT (fun _ => ENNReal.ofReal_ne_top) h2).mono
      subset_rfl hf
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    by_cases hs : 10 * N / lam ≤ l
    · exact (varLe_of_pairs hl (h (.torus l hl) hs J subset_rfl hJ)).mono subset_rfl hf
    · intro x y
      refine ((Space.torus l hl).varLe_one _ (by linarith) _ x y).trans ?_
      refine ENNReal.one_le_ofReal.2 (one_le_wideRate hK hM1 ?_)
      have h3 : torusDist x y ≤ l := by
        have h4 : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
          (min_le_left _ _).trans (ZMod.val_lt _).le
        exact max_le (h4 _ _) (h4 _ _)
      calc ((torusDist x y : ℕ) : ℝ) ≤ l := by exact_mod_cast h3
        _ ≤ _ := (not_le.1 hs).le.trans k3

/-- **The bounded strip** `|v| ≤ U`, `|E| = B_λ - λ² v`: "its compact version", in the proof of
Corollary 9 [cor:global]. -/
theorem var_bounded (h : BoundedUpperStmt) (U : ℝ) (hU : 0 ≤ U) : ∃ K lam₀ : ℝ, 1 ≤ K ∧
    0 < lam₀ ∧ lam₀ ≤ 1 / 4 ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg →
    ∀ X : Space, X.VarLe (invDisorder lam) (branchSet sg lam (Set.Icc (-U) U)) fun d =>
      ENNReal.ofReal (wideRate K (invDisorder lam) d) := by
  obtain ⟨C, c, hC, hc, H⟩ := h
  obtain ⟨N, lam₀, hN, hl, hl', H, -⟩ := H U hU
  have hcN : 0 < c / N := by positivity
  have hi := inv_pos.2 hcN
  have hC0 : 0 < C := by linarith
  set K := 1 + C * (2 + U) ^ 2 * (2 * (2 + U)) + (c / N)⁻¹ + 10 * N with hK
  refine ⟨K, lam₀, by rw [hK]; have : 0 ≤ C * (2 + U) ^ 2 * (2 * (2 + U)) := by positivity
                      linarith, hl, hl', fun lam h0 h1 sg hsg X => ?_⟩
  obtain ⟨hM1, hM2⟩ := invDisorder_facts h0 (h1.trans (hl'.trans (by norm_num)))
  have p1 : 0 ≤ C * (2 + U) ^ 2 * (2 * (2 + U)) := by positivity
  have hM0 : 0 < invDisorder lam := by linarith
  refine varLe_of_tori (T := 2 + U) (A := C * (2 + U) ^ 2) (a := c * lam / N) (N := N) hsg h0
    (h1.trans hl') measurableSet_Icc (fun u hu => ?_) (by positivity)
    (fun X hX J' hJ' hm => ?_) (by rw [hK]; linarith) ?_ ?_ ?_ ?_ X
  · have := abs_le.2 hu
    linarith
  · have h2 := (((H lam sg h0 h1 hsg J' hm hJ').2 X hX).pairs)
    simp only [strip_rate_eq] at h2
    exact h2
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (le_exp_const p1 hM1).trans (Real.exp_le_exp.2 ?_)
    rw [hK]
    have : 0 ≤ (1 + (c / N)⁻¹ + 10 * N) * invDisorder lam := by positivity
    linarith
  · have h4 := exp_const_le hcN hM1
    have h5 : Real.exp (-invDisorder lam) ≤ lam := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h0]; exact hM2
    calc _ ≤ Real.exp (-((c / N)⁻¹ * invDisorder lam)) * Real.exp (-invDisorder lam) := by
          rw [← Real.exp_add]
          gcongr
          rw [hK]
          have : 0 ≤ (C * (2 + U) ^ 2 * (2 * (2 + U)) + 10 * N) * invDisorder lam := by positivity
          linarith
      _ ≤ c / N * lam := by gcongr
      _ = _ := by ring
  · have h6 := le_exp_const (a := 10 * N) (by positivity) hM1
    calc 10 * N / lam = 10 * N * lam⁻¹ := by ring
      _ ≤ Real.exp (10 * N * invDisorder lam) * Real.exp (invDisorder lam) := by gcongr
      _ ≤ _ := by
        rw [← Real.exp_add]
        gcongr
        rw [hK]
        have : 0 ≤ (C * (2 + U) ^ 2 * (2 * (2 + U)) + (c / N)⁻¹) * invDisorder lam := by positivity
        linarith

/-- **The inward strip** `4 - d₀ ≤ |E| ≤ B_λ - λ² u₀` through the free edge, in the proof of
Corollary 9 [cor:global]: (67.1) [eq:commonblock] on at most `2M + 1` strips of width two, whose
prefactors and decay lengths are at most exponential in `M`. -/
theorem var_strip (h : CommonUpperStmt) : ∃ d₀ u₀ K : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 1 < u₀ ∧ 1 ≤ K ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 → ∀ sg, IsEdgeSign sg → ∀ X : Space,
      X.VarLe (invDisorder lam)
        {E | 4 - d₀ ≤ sg * E ∧ sg * E ≤ shiftedEdge lam - lam ^ 2 * u₀} fun d =>
          ENNReal.ofReal (wideRate K (invDisorder lam) d) := by
  obtain ⟨C, c, C₃, d₀, hC, hc, hC₃, hd, hd', H⟩ := h
  obtain ⟨u₀, hu₀, H⟩ := H (C₃ + 2) (by linarith)
  have hC0 : 0 < C := by linarith
  have hci := inv_pos.2 hc
  set K := 16 * C + 4 + c⁻¹ + 2 * C₃ + 10 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  refine ⟨d₀, u₀, K + 2, hd, hd', hu₀, by linarith, fun lam h0 h1 sg hsg X => ?_⟩
  obtain ⟨hM1, hM2⟩ := invDisorder_facts h0 (h1.trans (by norm_num))
  obtain ⟨M, hMd⟩ : ∃ M, M = invDisorder lam := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMd]; linarith
  have hMl : M * lam ^ 2 = 1 := by rw [hMd, invDisorder]; field_simp
  have h2 : edgeShift lam ≤ M := by rw [hMd]; exact edgeShift_le h0 (h1.trans (by norm_num))
  -- one strip of width two
  have one : ∀ i : ℕ, X.VarLe (invDisorder lam) (branchSet sg lam
      {v | v ∈ Set.Icc (u₀ + i - 1) (u₀ + i + 1) ∧ lam ^ 2 * (u₀ + i - edgeShift lam) ≤ d₀})
        fun d => ENNReal.ofReal (wideRate K (invDisorder lam) d) := fun i => by
    obtain ⟨u, hu⟩ : ∃ u, u = u₀ + i := ⟨_, rfl⟩
    rw [← hu]
    by_cases hr : lam ^ 2 * (u - edgeShift lam) ≤ d₀
    swap
    · have e : {v | v ∈ Set.Icc (u - 1) (u + 1) ∧ lam ^ 2 * (u - edgeShift lam) ≤ d₀} = ∅ := by
        ext v; simp [hr]
      rw [e]
      exact (Space.VarLe.biUnion (X := X) (n := 0) (M := invDisorder lam) (J := fun _ => ∅)
        (f := fun _ => 0) (by linarith) (fun _ => .empty) fun i hi => absurd hi i.not_lt_zero).mono
        (by simp [branchSet]) (by simp)
    have e : {v | v ∈ Set.Icc (u - 1) (u + 1) ∧ lam ^ 2 * (u - edgeShift lam) ≤ d₀} =
        Set.Icc (u - 1) (u + 1) := by ext v; simp [hr]
    rw [e]
    have hu1 : u₀ ≤ u := by rw [hu]; have := Nat.cast_nonneg (α := ℝ) i; linarith
    have hu2 : u ≤ 2 * M := by
      have h6 : u - edgeShift lam ≤ M * d₀ := by
        calc u - edgeShift lam = M * (lam ^ 2 * (u - edgeShift lam)) := by
              rw [← mul_assoc, hMl, one_mul]
          _ ≤ _ := by gcongr
      nlinarith
    have hN : Real.exp (C₃ * u) ≤ Real.exp (2 * C₃ * M) := by
      have h7 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ C₃ by linarith)
      exact Real.exp_le_exp.2 (by linarith)
    have hA : C * (2 + u) ^ 2 * (2 * (2 + u)) ≤ Real.exp ((16 * C + 4) * M) := by
      have h7 := Real.add_one_le_exp M
      have h8 : 2 + u ≤ 2 * Real.exp M := by linarith
      have h9 := le_exp_const (a := 16 * C) (by positivity) (hMd ▸ hM1)
      have h10 : 0 ≤ 2 + u := by linarith
      calc C * (2 + u) ^ 2 * (2 * (2 + u)) = 2 * C * (2 + u) ^ 3 := by ring
        _ ≤ 2 * C * (2 * Real.exp M) ^ 3 := by gcongr
        _ = 16 * C * Real.exp (3 * M) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring
        _ ≤ Real.exp (16 * C * M) * Real.exp (3 * M) := by gcongr
        _ ≤ _ := by rw [← Real.exp_add]; gcongr; nlinarith
    refine varLe_of_tori (T := 2 + u) (A := C * (2 + u) ^ 2) (a := c * lam / Real.exp (C₃ * u))
      (N := Real.exp (C₃ * u)) hsg h0 h1 measurableSet_Icc (fun v hv => ?_) (by positivity)
      (fun X hX J' hJ' hm => ?_) hK1 ?_ ?_ ?_ ?_ X
    · have : 0 ≤ v := by linarith [hv.1]
      rw [abs_of_nonneg this]
      linarith [hv.2]
    · have h2 := (((H u lam sg hu1 h0 hr hsg J' hm hJ').2.1 X hX).pairs)
      simp only [strip_rate_eq] at h2
      exact h2
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [← hMd]
      refine hA.trans (Real.exp_le_exp.2 ?_)
      rw [hK]
      have : 0 ≤ (c⁻¹ + 2 * C₃ + 10) * M := by positivity
      linarith
    · rw [← hMd] at hM1 hM2 ⊢
      have h4 := exp_const_le hc hM1
      have h5 : Real.exp (-M) ≤ lam := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h0]; exact hM2
      calc _ ≤ Real.exp (-(c⁻¹ * M)) * Real.exp (-M) * Real.exp (-(2 * C₃ * M)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            gcongr
            rw [hK]
            have : 0 ≤ (16 * C + 13) * M := by positivity
            linarith
        _ ≤ c * lam * (Real.exp (C₃ * u))⁻¹ := by
            rw [Real.exp_neg (2 * C₃ * M)]
            gcongr
        _ = _ := by ring
    · rw [← hMd] at hM1 hM2 ⊢
      have h6 := le_exp_const (a := 10) (by norm_num) hM1
      calc 10 * Real.exp (C₃ * u) / lam = 10 * Real.exp (C₃ * u) * lam⁻¹ := by ring
        _ ≤ Real.exp (10 * M) * Real.exp (2 * C₃ * M) * Real.exp M := by gcongr
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          gcongr
          rw [hK]
          have : 0 ≤ (16 * C + 3 + c⁻¹) * M := by positivity
          linarith
  -- the cover
  have hmeas : ∀ i : ℕ, MeasurableSet (branchSet sg lam
      {v | v ∈ Set.Icc (u₀ + i - 1) (u₀ + i + 1) ∧ lam ^ 2 * (u₀ + i - edgeShift lam) ≤ d₀}) :=
    fun i => (measurableSet_branchSet_iff hsg h0 _).2 (measurableSet_Icc.inter (.const _))
  refine (Space.VarLe.biUnion (n := ⌊2 * M⌋₊ + 1) (by linarith) hmeas fun i _ => one i).mono
    (fun E hE => ?_) fun d => ?_
  · obtain ⟨g1, g2⟩ := hE
    obtain ⟨v, hv⟩ : ∃ v, v = invDisorder lam * (shiftedEdge lam - sg * E) := ⟨_, rfl⟩
    rw [← hMd] at hv
    have hv1 : u₀ ≤ v := by
      calc u₀ = M * (lam ^ 2 * u₀) := by rw [← mul_assoc, hMl, one_mul]
        _ ≤ _ := by rw [hv]; gcongr; linarith
    have hv2 : lam ^ 2 * (v - edgeShift lam) ≤ d₀ := by
      have : lam ^ 2 * v = shiftedEdge lam - sg * E := by
        rw [hv, ← mul_assoc, mul_comm (lam ^ 2), hMl, one_mul]
      rw [mul_sub, this, shiftedEdge]
      linarith
    have hfl := Nat.floor_le (sub_nonneg.2 hv1)
    have hfl' := Nat.lt_floor_add_one (v - u₀)
    have hlast : lam ^ 2 * (u₀ + ⌊v - u₀⌋₊ - edgeShift lam) ≤ d₀ := by
      refine le_trans ?_ hv2
      gcongr
      linarith
    have hsize : v - u₀ ≤ 2 * M := by
      have h6 : v - edgeShift lam ≤ M * d₀ := by
        calc v - edgeShift lam = M * (lam ^ 2 * (v - edgeShift lam)) := by
              rw [← mul_assoc, hMl, one_mul]
          _ ≤ _ := by gcongr
      nlinarith
    refine Set.mem_iUnion₂.2 ⟨⌊v - u₀⌋₊, ?_, ?_⟩
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor hsize))
    · rw [mem_branchSet_iff hsg h0, ← hMd, ← hv]
      exact ⟨⟨by linarith, by linarith⟩, hlast⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_wideRate_le le_rfl hM1 ?_ d)
    push_cast
    have := Nat.floor_le (show 0 ≤ 2 * M by linarith)
    rw [← hMd]
    nlinarith

end AndersonEdge
