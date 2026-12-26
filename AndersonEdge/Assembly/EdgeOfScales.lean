module

public import AndersonEdge.Count.Branch
public import AndersonEdge.Count.Tail
public import AndersonEdge.Scale
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Corollary 4 from Theorem 1

The change from the scaled energy `u_E` to the scale `K_E` in the proof of
Corollary 4 [th:edge].
-/

@[expose] public section

namespace AndersonEdge

/-- A set in the window (2.12) [eq:inward] is `J_±(I)` for the sign of `E`, with `I` in the window
of Theorem 1(i) [th:scales] at `u = u_E`. -/
theorem exists_branch_of_edge {lam d₀ E : ℝ} (h : 0 < lam) (h1 : lam < 1) (hd : d₀ < 1)
    (hE0 : 0 ≤ 4 - |E|) (hE : 4 - |E| ≤ d₀) {J : Set ℝ}
    (hJ : J ⊆ Set.Icc (E - 1 / invDisorder lam) (E + 1 / invDisorder lam) ∩
      {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀}) :
    ∃ sg I, IsEdgeSign sg ∧ branchSet sg lam I = J ∧
      I ⊆ Set.Icc (edgeU (invDisorder lam) E - 1) (edgeU (invDisorder lam) E + 1) ∩
        Set.Iic (edgeShift lam + invDisorder lam * d₀) := by
  have hl2 : 0 < lam ^ 2 := pow_pos h 2
  have hM0 : 0 < invDisorder lam := inv_pos.2 hl2
  have hM1 : 1 < invDisorder lam := (one_lt_inv₀ hl2).2 (pow_lt_one₀ h.le h1 two_ne_zero)
  have hiM : 1 / invDisorder lam < 1 := by rw [div_lt_one hM0]; exact hM1
  have hMl : invDisorder lam * lam ^ 2 = 1 := inv_mul_cancel₀ hl2.ne'
  -- the sign of `E`
  obtain ⟨sg, hs, hsE⟩ : ∃ sg : ℝ, IsEdgeSign sg ∧ sg * E = |E| := by
    rcases le_total 0 E with h0 | h0
    · exact ⟨1, .inl rfl, by rw [one_mul, abs_of_nonneg h0]⟩
    · exact ⟨-1, .inr rfl, by rw [neg_one_mul, abs_of_nonpos h0]⟩
  refine ⟨sg, branchEnergy sg lam ⁻¹' J, hs, branchSet_preimage hs h J, fun v hv => ?_⟩
  obtain ⟨⟨ha, hb⟩, -, hv2⟩ := hJ hv
  set M := invDisorder lam
  have hsg : |sg| = 1 := by rcases hs with rfl | rfl <;> simp
  have hw : sg * branchEnergy sg lam v = shiftedEdge lam - lam ^ 2 * v := by
    rcases hs with rfl | rfl <;> simp [branchEnergy]
  have habs : |sg * branchEnergy sg lam v - (|E|)| ≤ 1 / M := by
    rw [← hsE, ← mul_sub, abs_mul, hsg, one_mul, abs_le]
    constructor <;> linarith
  have hpos : 0 < sg * branchEnergy sg lam v := by
    have := (abs_le.1 habs).1; linarith
  have habsv : |branchEnergy sg lam v| = shiftedEdge lam - lam ^ 2 * v := by
    rw [← hw]
    have : |sg * branchEnergy sg lam v| = |branchEnergy sg lam v| := by
      rw [abs_mul, hsg, one_mul]
    rw [← this, abs_of_pos hpos]
  rw [hw] at habs
  have hv' : v = M * (shiftedEdge lam - (shiftedEdge lam - lam ^ 2 * v)) := by
    linear_combination (-v) * hMl
  have hu : edgeU M E = M * (shiftedEdge lam - |E|) := (scaledEnergy_eq_edgeU h E).symm
  have hMM : M * (1 / M) = 1 := by field_simp
  obtain ⟨h3, h4⟩ := abs_le.1 habs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hu, hv']; nlinarith
  · rw [hu, hv']; nlinarith
  · rw [habsv] at hv2
    have : M * (lam ^ 2 * v - lam ^ 2 * edgeShift lam) ≤ M * d₀ :=
      mul_le_mul_of_nonneg_left (by rw [shiftedEdge] at hv2; linarith) hM0.le
    have h5 : M * (lam ^ 2 * v - lam ^ 2 * edgeShift lam) = v - edgeShift lam := by
      linear_combination (v - edgeShift lam) * hMl
    rw [Set.mem_Iic]; linarith

/-- The thresholds of (2.6) [eq:B] in the scale `K_E`, with the constants `c/(4π)`, `C + 1/2` and
`2B + 1`, in the proof of Corollary 4 [th:edge]. -/
theorem edge_exponents {lam E c C B : ℝ} (h : 0 < lam) (hK : 1 ≤ Real.log (invDisorder lam))
    (hE : |E| ≤ 4) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) :
    c / (4 * Real.pi) * edgeScale (invDisorder lam) E ≤ c * edgeU (invDisorder lam) E ∧
      Real.exp (C * edgeU (invDisorder lam) E) ≤
        lam * Real.exp ((C + 1 / 2) * edgeScale (invDisorder lam) E) ∧
      Real.exp (B * (1 + edgeU (invDisorder lam) E)) / lam ≤
        Real.exp ((2 * B + 1) * edgeScale (invDisorder lam) E) := by
  have hM0 : 0 < invDisorder lam := inv_pos.2 (pow_pos h 2)
  have hM : 1 ≤ invDisorder lam := by
    by_contra hc
    have := Real.log_nonpos hM0.le (not_le.1 hc).le
    linarith
  have h1 := edgeU_le_edgeScale hM E
  have h2 := edgeScale_le_edgeU hM hE
  have hl : Real.log (invDisorder lam) = -2 * Real.log lam := by
    rw [invDisorder, Real.log_inv, Real.log_pow]; push_cast; ring
  have hKl : Real.log (invDisorder lam) ≤ edgeScale (invDisorder lam) E := by
    rw [edgeScale]; nlinarith [mul_nonneg hM0.le (sub_nonneg.2 hE)]
  set K := edgeScale (invDisorder lam) E
  set u := edgeU (invDisorder lam) E
  have hlam : lam = Real.exp (Real.log lam) := (Real.exp_log h).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [hlam, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  · rw [hlam, ← Real.exp_sub, Real.exp_le_exp]
    nlinarith

/-- Corollary 4 [th:edge] follows from Theorem 1 [th:scales]. -/
theorem edgeTarget_of_scalesTarget (h : ScalesTarget) : EdgeTarget := by
  obtain ⟨d₀, u₀, c, C, B, hd, hd1, hu₀, hc, hcC, hB, ⟨l₀, hl₀, H1⟩, -, -, l₁, hl₁, H2⟩ := h
  have hC : 0 < C := hc.trans hcC
  have hpi : 1 < 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hcp : 0 < c / (4 * Real.pi) := by positivity
  have hcp' : c / (4 * Real.pi) ≤ c := div_le_self hc.le hpi.le
  set M₀ := max (Real.exp (4 * Real.pi * u₀)) (max (l₀ ^ 2)⁻¹ (max (l₁ ^ 2)⁻¹ 1))
  have hM₀ : 1 < M₀ := (Real.one_lt_exp_iff.2 (by positivity)).trans_le (le_max_left _ _)
  refine ⟨d₀, 2 * B + 1, c / (4 * Real.pi), C + 1 / 2, c / (4 * Real.pi), M₀, hd, hd1,
    by positivity, hcp, by linarith, hcp, hM₀, fun M hM => ?_⟩
  have hM1 : 1 < M := hM₀.trans_le hM
  have hMp : 0 < M := by linarith
  have hMu : Real.exp (4 * Real.pi * u₀) ≤ M := (le_max_left _ _).trans hM
  have hMl0 : (l₀ ^ 2)⁻¹ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMl1 : (l₁ ^ 2)⁻¹ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨lam, hlam, rfl⟩ : ∃ lam : ℝ, 0 < lam ∧ invDisorder lam = M :=
    ⟨(Real.sqrt M)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hMp), by
      rw [invDisorder, inv_pow, Real.sq_sqrt hMp.le, inv_inv]⟩
  have hle : ∀ {t : ℝ}, 0 < t → (t ^ 2)⁻¹ ≤ invDisorder lam → lam ≤ t := fun ht h => by
    rw [invDisorder, inv_le_inv₀ (by positivity) (by positivity)] at h
    exact (pow_le_pow_iff_left₀ hlam.le ht.le two_ne_zero).1 h
  have hlam1 : lam < 1 := by
    rw [invDisorder, one_lt_inv₀ (by positivity)] at hM1
    exact (pow_lt_one_iff_of_nonneg hlam.le two_ne_zero).1 hM1
  have hlog : 4 * Real.pi * u₀ ≤ Real.log (invDisorder lam) :=
    (Real.le_log_iff_exp_le hMp).2 hMu
  have hlog1 : 1 ≤ Real.log (invDisorder lam) := by nlinarith
  refine ⟨fun E hE0 hE J _ _ hJ X => ?_, ?_⟩
  · obtain ⟨sg, I, hs, rfl, hI⟩ := exists_branch_of_edge hlam hlam1 hd1 hE0 hE hJ
    have hE4 : |E| ≤ 4 := by linarith
    obtain ⟨e1, e2, e3⟩ := edge_exponents (E := E) hlam hlog1 hE4 hc hC hB
    have hu1 : u₀ ≤ edgeU (invDisorder lam) E := by
      rw [edgeU]
      have : u₀ ≤ Real.log (invDisorder lam) / (4 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith [mul_nonneg hMp.le hE0]
    have hu2 : edgeU (invDisorder lam) E ≤ edgeShift lam + invDisorder lam * d₀ := by
      rw [edgeU, edgeShift]
      have := mul_le_mul_of_nonneg_left hE hMp.le
      rw [div_mul_eq_mul_div, one_mul]; linarith
    obtain ⟨T1, T2⟩ := H1 lam hlam (hle hl₀ hMl0) sg hs _ hu1 hu2 I hI X
    refine ⟨fun hX => ?_, fun _ => ?_⟩
    · have hX' : X.SideGE (Real.exp (B * (1 + edgeU (invDisorder lam) E)) / lam) := by
        cases X with
        | plane => trivial
        | torus l hl => exact e3.trans hX
      refine (T1 hX').mono hMp (fun r => .const _) (fun e _ r hr => ?_) ?_
      · calc lam * (r : ℝ) ≤ r := mul_le_of_le_one_left (Nat.cast_nonneg _) hlam1.le
          _ < _ := hr
          _ ≤ _ := Real.exp_le_exp.2 e1
      · rw [Real.exp_le_exp]; linarith
    · refine T2.mono hMp (fun r => .const _) (fun e _ r hr => ?_) ?_
      · exact e2.trans_lt (mul_lt_mul_of_pos_left hr hlam)
      · rw [Real.exp_le_exp, neg_le_neg_iff, Real.exp_le_exp]; exact e1
  · filter_upwards [H2 lam hlam (hle hl₁ hMl1)] with ω hω
    exact ⟨hω.1.mono fun v hv => by have := hv.2; simp only [Set.mem_ofPred_eq]; linarith,
      fun e he => hω.2.1 e (by have := he.2; simp only [Set.mem_ofPred_eq]; linarith)⟩

end AndersonEdge
