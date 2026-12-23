module

public import Anderson2D.Growth.Noise
public import Anderson2D.Growth.IncrementFourth
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# The change of a bilinear entry between two discarded vectors

The retained projection of an increment, the martingale bound of a bilinear entry along a leg, and
the propagation (32.8) [growth:discard] of the discarded vectors, for (32.10) [growth:increments].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace Anderson2D.Growth

/-! ### A bounded conditionally centred variable -/

/-- The conditional exponential moment of a bounded conditionally centred variable, in the form
the maximal Freedman inequality uses. -/
private theorem increment_condExp {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {X : Ω → ℝ} {b c : ℝ} (hX : Integrable X μ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b) (h0 : μ[X | m] =ᵐ[μ] 0)
    (h2 : ∀ᵐ ω ∂μ, μ[fun ω => X ω ^ 2 | m] ω ≤ c) (hc : 0 ≤ c) (hb0 : 0 ≤ b) (t : ℝ)
    (ht : |t| * (2 * b) < 1) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      μ[fun ω => Real.exp (t * X ω) | m] ≤ᵐ[μ]
        fun _ => Real.exp (t ^ 2 * (2 * c) / (2 * (1 - 2 * |t| * b))) := by
  have hy : ∀ᵐ ω ∂μ, |t * X ω| ≤ 1 := hb.mono fun ω hω => by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    nlinarith [mul_nonneg (abs_nonneg t) hb0]
  have hE : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hX.1.const_mul t))
      (Real.exp 1) (hy.mono fun ω hω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans hω))
  have hX2 : Integrable (fun ω => X ω ^ 2) μ :=
    Integrable.of_bound (hX.1.pow 2) (b ^ 2) (hb.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  refine ⟨hE, ?_⟩
  have hdom : (fun ω => Real.exp (t * X ω)) ≤ᵐ[μ]
      ((fun _ => (1 : ℝ)) + t • X) + (t ^ 2) • fun ω => X ω ^ 2 := hy.mono fun ω hω => by
    have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hω)).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hi1 : Integrable ((fun _ => (1 : ℝ)) + t • X) μ :=
    (integrable_const _).add (hX.smul t)
  have h3 := condExp_mono (m := m) hE (hi1.add (hX2.smul (t ^ 2))) hdom
  have h4 := condExp_add hi1 (hX2.smul (t ^ 2)) m
  have h5 := condExp_add (integrable_const (1 : ℝ)) (hX.smul t) m
  have h6 := condExp_smul (μ := μ) t X m
  have h7 := condExp_smul (μ := μ) (t ^ 2) (fun ω => X ω ^ 2) m
  have h8 : μ[fun _ : Ω => (1 : ℝ) | m] = fun _ => 1 := condExp_const hm 1
  filter_upwards [h3, h4, h5, h6, h7, h0, h2] with ω h3 h4 h5 h6 h7 h0 h2
  rw [h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, h8, Pi.smul_apply, Pi.smul_apply, h0] at h3
  simp only [Pi.zero_apply, smul_eq_mul, mul_zero, add_zero] at h3
  have hd : 0 < 1 - 2 * |t| * b := by nlinarith
  have hd1 : 1 - 2 * |t| * b ≤ 1 := by nlinarith [mul_nonneg (abs_nonneg t) hb0]
  have h9 : t ^ 2 * c ≤ t ^ 2 * (2 * c) / (2 * (1 - 2 * |t| * b)) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ t ^ 2 * c := by positivity
    nlinarith
  have h10 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  linarith [Real.add_one_le_exp (t ^ 2 * c), Real.exp_le_exp.2 h9]

/-! ### One step of a bilinear entry -/

/-- A capped gapped point carries a gapped root with the field cap. -/
private theorem increment_capped_root {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ q V : ℝ} (hγ : 0 < γ) (hq0 : 0 ≤ q) (hq : q < 1) {Z : Site l → ℝ}
    {s : ℝ} (h : CappedPt H0 E γ q V Z s) :
    IsGappedRoot (respHam' H0 Z) E (remVar γ s) q (rootField' H0 E γ (Z, s)) ∧
      ∀ a, ‖rootField' H0 E γ (Z, s) a‖ + 1 / (rootField' H0 E γ (Z, s) a).im ≤ V := by
  obtain ⟨hmem, hgap, hcap⟩ := h
  obtain ⟨ν', q', hroot⟩ := hmem
  have hfe := (rootField_eq' (p := (Z, s)) hH hroot hγ).2
  refine ⟨⟨?_, hq0, hq, hgap⟩, hcap⟩
  rw [hfe]
  exact hroot.1

/-- One grid step from an alive node inside the guard changes a bilinear entry of the resolvent,
with inputs of norm at most one, by at most `N_g^{-4}`. -/
private theorem increment_gstep (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH : ℝ) : ∃ AF0 : ℝ, 0 ≤ AF0 ∧ ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (r : Run l n Ωs) (Ng D : ℝ) (v v' : Site l → ℂ) (j : ℕ) (ω : GridSpace (Site l) n Ωs),
      RunHyps r gp aH Ng N0 AF D → ∑ x, ‖v x‖ ^ 2 ≤ 1 → ∑ x, ‖v' x‖ ^ 2 ≤ 1 →
      (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      ‖v ⬝ᵥ ((r.dat ω (j + 1)).G *ᵥ v') - v ⬝ᵥ ((r.dat ω j).G *ᵥ v')‖ ≤ Ng ^ (-4 : ℝ) := by
  classical
  obtain ⟨c, hc, a₀, a, C, hder⟩ := stateG_jointDeriv_le' gp.q hgp.2.1 aH
  refine ⟨max a₀ 0 + max a 0 + 2, by positivity, fun AF hAF => ⟨max (1 / c) (max C 1), ?_⟩⟩
  intro l _ n Ωs _ r Ng D v v' j ω hRH hv hv' hAG
  have hA0 := le_max_right a₀ 0
  have hA1 := le_max_right a 0
  have hAF0 : 0 ≤ AF := by linarith
  obtain ⟨hb1, hb2⟩ := increment_ball hRH hAF0 j
  obtain ⟨hΔ0, -, -⟩ := increment_node hRH hAF0 j
  obtain ⟨hgpr, hB, hz, hBase, ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩, hE, hgn⟩ := hRH
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := by rw [hVdef]; exact one_le_pow₀ hl1
  have hV0 : 0 < V := by linarith
  have hBase' := hBase ω
  rw [← hVdef] at hγV hVNg hBase'
  have hNg1 : 1 ≤ Ng := hV1.trans hVNg
  have hNg0 : 0 < Ng := by linarith
  have hNc : 1 / c ≤ Ng := (le_max_left _ _).trans hN0
  have hNC : max C 1 ≤ Ng := (le_max_right _ _).trans hN0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = c * V ^ (-a₀) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact mul_pos hc (Real.rpow_pos_of_pos hV0 _)
  have hρN : Ng ^ (-(AF + 17)) ≤ ρ := by
    have hcN : Ng⁻¹ ≤ c := by
      rw [inv_eq_one_div, div_le_iff₀ hNg0]
      rw [div_le_iff₀ hc] at hNc
      linarith
    have h2 : (Ng ^ max a₀ 0)⁻¹ ≤ V ^ (-a₀) := by
      rw [Real.rpow_neg hV0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hV0 _)
        ((Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow hV0.le hVNg (le_max_right _ _)))
    have h1 : Ng ^ (-(1 + max a₀ 0)) ≤ ρ := by
      rw [Real.rpow_neg hNg0.le, Real.rpow_add hNg0, Real.rpow_one, mul_inv, hρdef]
      exact mul_le_mul hcN h2 (inv_nonneg.2 (Real.rpow_nonneg hNg0.le _)) hc.le
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)) h1
  have hg : (r.st ω j).2 ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40
      ((l : ℝ) ^ 2) 40 r.g (r.k₀ + j) := by
    rw [← hgpr]
    exact hAG.2
  have hcp : CappedPt (r.H0 ω) r.E r.γ gp.q V ((r.st ω j).2) (r.t j) := by
    rw [hVdef]
    exact ⟨hg.1, hg.2.1.1, hg.2.2⟩
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log V := by
    rw [hVdef]
    exact (i9_time_le_end r.g _).trans hgn
  obtain ⟨hgr, hfc⟩ := increment_capped_root (hB.2 ω) hγ0 hgp.1.le hgp.2.1 hcp
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Ng ^ (-(AF + 17)) := ⟨_, rfl⟩
  rw [← hδ] at hb1 hb2 hρN
  have hZ : ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ δ := by
    have e : (r.st ω (j + 1)).2 - (r.st ω j).2 =
        if drawAt ω (r.k₀ + j) ∈ gaussFreezeSet r.x then
          Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • drawAt ω (r.k₀ + j) else 0 := by
      rw [increment_st_succ r ω j hAG.1 hAG.2]
      convert add_sub_cancel_left _ _
    have hδ0 : 0 ≤ δ := by rw [hδ]; exact Real.rpow_nonneg hNg0.le _
    rw [e]
    split_ifs with h
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hb2
      exact (pi_norm_le_iff_of_nonneg (by linarith)).2 fun y => h y
    · rw [norm_zero]
      exact hδ0
  have ht : |r.t (j + 1) - r.t j| ≤ δ := by rw [abs_of_nonneg hΔ0]; exact hb1
  obtain ⟨K, hK⟩ : ∃ K, K = Ng ^ (1 + max a 0) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact Real.rpow_nonneg hNg0.le _
  have hCK : C * V ^ a ≤ K := by
    rw [hK, Real.rpow_add hNg0, Real.rpow_one]
    exact mul_le_mul ((le_max_left _ _).trans hNC)
      ((Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow hV0.le hVNg hA1)) (Real.rpow_nonneg hV0.le _) hNg0.le
  have hent : ∀ a b : Site l, ‖(r.dat ω (j + 1)).G a b - (r.dat ω j).G a b‖ ≤ K * δ := by
    intro a' b'
    have hd := fun Z' s' h1 h2 => hder l (r.H0 ω) r.E r.γ V (r.t j) ((r.st ω j).2) _ hBase' hE hγ0
      hγ1 hV1 hγV hVdef.symm.le hs0 hsV hgr hfc Z' s' h1 h2 a' b'
    rw [← hρdef] at hd
    have hmem : ∀ p ∈ Metric.closedBall ((r.st ω j).2, r.t j) ρ,
        ‖p.1 - (r.st ω j).2‖ ≤ ρ ∧ |p.2 - r.t j| ≤ ρ := fun p hp => by
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
      exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun p => stateG' (r.H0 ω) r.E r.γ p a' b')
      (s := Metric.closedBall ((r.st ω j).2, r.t j) ρ) (C := K)
      (x := ((r.st ω j).2, r.t j)) (y := ((r.st ω (j + 1)).2, r.t (j + 1)))
      (fun p hp => ((hd p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
      (fun p hp => by
        rw [← norm_iteratedFDeriv_one]
        exact ((hd p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp)).trans hCK)
      (convex_closedBall _ _) (Metric.mem_closedBall_self hρ0.le)
      (by
        rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
        exact max_le (hZ.trans hρN) (ht.trans hρN))
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le hZ ht
  have hone : ∀ (u : Site l → ℂ), ∑ x, ‖u x‖ ^ 2 ≤ 1 → ∀ x, ‖u x‖ ≤ 1 := fun u hu x => by
    have h1 : ‖u x‖ ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun x => ‖u x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans hu
    nlinarith [norm_nonneg (u x)]
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    rw [hVdef]
    simp [Site, ZMod.card, sq]
  rw [← dotProduct_sub, ← sub_mulVec]
  have hδ0 : 0 ≤ K * δ := (norm_nonneg _).trans (hent 0 0)
  have h1 : ‖v ⬝ᵥ (((r.dat ω (j + 1)).G - (r.dat ω j).G) *ᵥ v')‖ ≤ V * (V * (K * δ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x, ‖v x * (((r.dat ω (j + 1)).G - (r.dat ω j).G) *ᵥ v') x‖
        ≤ ∑ _x : Site l, V * (K * δ) := Finset.sum_le_sum fun x _ => by
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hone v hv x)).trans ?_
          refine (norm_sum_le _ _).trans ?_
          calc ∑ y, ‖((r.dat ω (j + 1)).G - (r.dat ω j).G) x y * v' y‖
              ≤ ∑ _y : Site l, K * δ := Finset.sum_le_sum fun y _ => by
                rw [norm_mul]
                exact (mul_le_of_le_one_right (norm_nonneg _) (hone v' hv' y)).trans (hent x y)
            _ = V * (K * δ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = V * (V * (K * δ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  refine h1.trans ?_
  have h2 : V * (V * (K * δ)) ≤ Ng * (Ng * (K * δ)) := by gcongr
  refine h2.trans ?_
  rw [hK, hδ, ← Real.rpow_add hNg0, ← Real.rpow_one_add' hNg0.le (by linarith),
    ← Real.rpow_one_add' hNg0.le (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)

/-! ### The martingale of a bilinear entry -/

/-- The deviation of a real component of a bilinear entry from its conditional drift: off
`2 exp(-x²/(2(∑ 2c_i + 4δx)))`, the stopped martingale built from the increments stays below `x`.
Abstract form: `f_i` are the complex increments on the events `E_i ⊆ A_i` of the past. -/
private theorem increment_martingale {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ m0) (f : ℕ → Ω → ℂ) (A E : ℕ → Set Ω)
    (c : ℕ → ℝ) (δ : ℝ) (N : ℕ) (hEA : ∀ i, E i ⊆ A i) (hAm : ∀ i, MeasurableSet[𝓕 i] (A i))
    (hEm : ∀ i, MeasurableSet[𝓕 i] (E i)) (hf : ∀ i, Measurable[𝓕 (i + 1)] (f i)) (hδ : 0 ≤ δ)
    (hc : ∀ i, 0 ≤ c i) (hfb : ∀ i, ∀ ω ∈ A i, ‖f i ω‖ ≤ δ)
    (h2 : ∀ i, ∀ᵐ ω ∂μ, ω ∈ E i → μ[(A i).indicator (fun ω =>
      ‖f i ω - μ[(A i).indicator (f i) | 𝓕 i] ω‖ ^ 2) | 𝓕 i] ω ≤ c i)
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    μ.real {ω | ∃ j ≤ N, x ≤ |∑ i ∈ Finset.range j,
        (E i).indicator (fun ω => L (f i ω - μ[(A i).indicator (f i) | 𝓕 i] ω)) ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * ((∑ i ∈ Finset.range N, 2 * c i) + 2 * (2 * δ) * x))) := by
  have hle : ∀ i, 𝓕 i ≤ m0 := 𝓕.le
  set mg : ℕ → Ω → ℂ := fun i => μ[(A i).indicator (f i) | 𝓕 i] with hmg
  have hL1 : ∀ z, |L z| ≤ ‖z‖ := fun z => by
    have := L.le_opNorm z
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hfm : ∀ i, Measurable (f i) := fun i => (hf i).mono (hle _) le_rfl
  have hAfm : ∀ i, Measurable ((A i).indicator (f i)) := fun i =>
    (hfm i).indicator (hle i _ (hAm i))
  have hAfb : ∀ i ω, ‖(A i).indicator (f i) ω‖ ≤ δ := fun i ω => by
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h]; exact hfb i ω h
    · rw [Set.indicator_of_notMem h, norm_zero]; exact hδ
  have hAfi : ∀ i, Integrable ((A i).indicator (f i)) μ := fun i =>
    Integrable.of_bound (hAfm i).aestronglyMeasurable δ (ae_of_all _ (hAfb i))
  have hmgm : ∀ i, StronglyMeasurable[𝓕 i] (mg i) := fun i => stronglyMeasurable_condExp
  have hmgi : ∀ i, Integrable (mg i) μ := fun i => integrable_condExp
  have hmgb : ∀ i, ∀ᵐ ω ∂μ, ‖mg i ω‖ ≤ δ := fun i => by
    have h1 := norm_condExp_le (μ := μ) (m := 𝓕 i) ((A i).indicator (f i))
    have hn : Integrable (fun ω => ‖(A i).indicator (f i) ω‖) μ := (hAfi i).norm
    have h3 := condExp_mono (m := 𝓕 i) hn (integrable_const δ) (ae_of_all _ (hAfb i))
    rw [condExp_const (hle i) δ] at h3
    filter_upwards [h1, h3] with ω h1 h3
    exact h1.trans h3
  set X : ℕ → Ω → ℝ := fun i => (E i).indicator (fun ω => L (f i ω - mg i ω)) with hX
  have hXm : ∀ i, Measurable[𝓕 (i + 1)] (X i) := fun i => by
    have h1 : Measurable[𝓕 (i + 1)] (mg i) :=
      (hmgm i).measurable.mono (𝓕.mono (Nat.le_succ i)) le_rfl
    let _ : MeasurableSpace Ω := 𝓕 (i + 1)
    exact (L.continuous.measurable.comp ((hf i).sub h1)).indicator
      (𝓕.mono (Nat.le_succ i) _ (hEm i))
  have hXm0 : ∀ i, Measurable (X i) := fun i => (hXm i).mono (hle _) le_rfl
  have hXE : ∀ i, X i = (E i).indicator (fun ω => L ((A i).indicator (f i) ω - mg i ω)) := by
    intro i
    funext ω
    by_cases h : ω ∈ E i
    · rw [hX]
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hEA i h)]
    · rw [hX]
      simp only [Set.indicator_of_notMem h]
  have hXb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 2 * δ := fun i => (hmgb i).mono fun ω hω => by
    rw [hXE]
    by_cases h : ω ∈ E i
    · rw [Set.indicator_of_mem h]
      refine (hL1 _).trans ((norm_sub_le _ _).trans ?_)
      linarith [hAfb i ω]
    · rw [Set.indicator_of_notMem h, abs_zero]
      linarith
  have hXi : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (hXm0 i).aestronglyMeasurable (2 * δ) (hXb i)
  have hX0 : ∀ i, μ[X i | 𝓕 i] =ᵐ[μ] 0 := fun i => by
    have hd : Integrable ((A i).indicator (f i) - mg i) μ := (hAfi i).sub (hmgi i)
    have h1 := condExp_indicator (μ := μ) (m := 𝓕 i) (L.integrable_comp hd) (hEm i)
    have h3 := L.comp_condExp_comm (m := 𝓕 i) hd
    have h4 := condExp_sub (hAfi i) (hmgi i) (𝓕 i)
    have h5 : μ[mg i | 𝓕 i] = mg i :=
      condExp_of_stronglyMeasurable (hle i) (hmgm i) (hmgi i)
    have e : X i = (E i).indicator (fun ω => L (((A i).indicator (f i) - mg i) ω)) := hXE i
    rw [e]
    refine h1.trans ?_
    filter_upwards [h3, h4] with ω h3 h4
    by_cases h : ω ∈ E i
    · rw [Set.indicator_of_mem h]
      refine h3.symm.trans ?_
      rw [Function.comp_apply, h4, Pi.sub_apply, h5]
      simp [hmg]
    · rw [Set.indicator_of_notMem h]
      rfl
  have hX2 : ∀ i, ∀ᵐ ω ∂μ, μ[fun ω => X i ω ^ 2 | 𝓕 i] ω ≤ c i := fun i => by
    set W : Ω → ℝ := (A i).indicator (fun ω => ‖f i ω - mg i ω‖ ^ 2) with hW
    have hWm : AEStronglyMeasurable W μ :=
      ((((hfm i).sub ((hmgm i).measurable.mono (hle i) le_rfl)).norm.pow_const 2).indicator
        (hle i _ (hAm i))).aestronglyMeasurable
    have hWi : Integrable W μ := Integrable.of_bound hWm ((2 * δ) ^ 2) ((hmgb i).mono fun ω hω => by
      by_cases h : ω ∈ A i
      · rw [hW, Set.indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        linarith [hfb i ω h]
      · rw [hW, Set.indicator_of_notMem h, norm_zero]
        positivity)
    have h1 := condExp_indicator (μ := μ) (m := 𝓕 i) hWi (hEm i)
    have hXi2 : Integrable (fun ω => X i ω ^ 2) μ :=
      Integrable.of_bound ((hXm0 i).pow_const 2).aestronglyMeasurable ((2 * δ) ^ 2)
        ((hXb i).mono fun ω hω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    have hdom : (fun ω => X i ω ^ 2) ≤ᵐ[μ] (E i).indicator W := ae_of_all _ fun ω => by
      by_cases h : ω ∈ E i
      · simp only [hX, hW, Set.indicator_of_mem h, Set.indicator_of_mem (hEA i h)]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hL1 _) 2
      · simp [hX, Set.indicator_of_notMem h]
    have h3 := condExp_mono (m := 𝓕 i) hXi2 (hWi.indicator (hle i _ (hEm i))) hdom
    filter_upwards [h1, h3, h2 i] with ω h1 h3 h2
    refine h3.trans (h1.le.trans ?_)
    by_cases h : ω ∈ E i
    · rw [Set.indicator_of_mem h]
      exact h2 h
    · rw [Set.indicator_of_notMem h]
      exact hc i
  have hb2 : 0 ≤ 2 * δ := by linarith
  have hB := fun i t ht => increment_condExp (μ := μ) (hle i) (hXi i) (hXb i) (hX0 i) (hX2 i)
    (hc i) hb2 t ht
  refine freedman_maximal 𝓕 (fun j ω => ∑ i ∈ Finset.range j, X i ω) (fun i => 2 * c i) (2 * δ) N
    (fun j => ?_) (fun ω => by simp) hb2 (fun i => by linarith [hc i]) (fun j _ t ht => ?_)
    (fun j _ t ht => ?_) x hx
  · refine Finset.measurable_sum _ fun i hi => ?_
    exact (hXm i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl
  · simp only [Finset.sum_range_succ, add_sub_cancel_left]
    exact (hB j t ht).1
  · simp only [Finset.sum_range_succ, add_sub_cancel_left]
    exact (hB j t ht).2

/-- A bilinear form of measurable inputs and a measurable matrix is measurable. -/
private theorem increment_bil_meas {l : ℕ} [NeZero l] {Ω : Type*} {m : MeasurableSpace Ω}
    {u u' : Ω → Site l → ℂ} {G : Ω → Matrix (Site l) (Site l) ℂ} (hu : Measurable u)
    (hu' : Measurable u') (hG : Measurable G) :
    Measurable fun ω => u ω ⬝ᵥ (G ω *ᵥ u' ω) := by
  simp only [dotProduct, mulVec]
  refine Finset.measurable_sum _ fun a _ => ?_
  refine Measurable.mul ((measurable_pi_apply a).comp hu) (Finset.measurable_sum _ fun b _ => ?_)
  exact (hG.eval_matrix).mul ((measurable_pi_apply b).comp hu')

/-- A bilinear entry of the resolvent of a run at node `i`, with inputs known at the start, is
measurable for the past at `k₀ + i`. -/
theorem increment_entry_meas {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hRH : RunHyps r gp aH Ng N0 AF D) (u u' : GridSpace (Site l) n Ωs → Site l → ℂ)
    (hu : Measurable[gridPast r.k₀] u) (hu' : Measurable[gridPast r.k₀] u') (i : ℕ) :
    Measurable[gridPast (r.k₀ + i)] fun ω => u ω ⬝ᵥ ((r.dat ω i).G *ᵥ u' ω) := by
  obtain ⟨hZm, -, -, -⟩ := run_adapted gp aH D l n Ωs r Ng N0 AF u i hRH hu
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hB : r.BaseOK := hRH.2.1
  have hmono : (gridPast r.k₀ : MeasurableSpace (GridSpace (Site l) n Ωs)) ≤
      gridPast (r.k₀ + i) := gridPast_mono (Nat.le_add_right _ _)
  have hu1 : Measurable[gridPast (r.k₀ + i)] u := hu.mono hmono le_rfl
  have hu1' : Measurable[gridPast (r.k₀ + i)] u' := hu'.mono hmono le_rfl
  have hH : Measurable[gridPast (r.k₀ + i)] r.H0 := hB.1.mono hmono le_rfl
  have hGm := (rootField_smooth' (l := l) r.E r.γ hγ0).2.2
  have hpr : Measurable[gridPast (r.k₀ + i)] fun ω => ((⟨r.H0 ω, hB.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω i).2, r.t i)) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
    exact hH.subtype_mk.prodMk (hZm.prodMk measurable_const)
  have h1 := hGm.comp hpr
  have e : ∀ ω, (r.dat ω i).G = stateG' (r.H0 ω) r.E r.γ ((r.st ω i).2, r.t i) := fun ω => rfl
  simp only [e]
  exact increment_bil_meas hu1 hu1' h1

/-- The remainder of (32.5) [growth:noise] at one step: `v^{3/2}V^{C'} ≤ γΔ`. -/
private theorem increment_rem {v Δ Ng AF V C' γ : ℝ} (hNg : 1 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (hγ : 0 < γ) (hγV : 1 / γ ≤ V) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ) (hΔ : Δ ≤ Ng ^ (-(2 * AF + 36)))
    (hAF : max C' 0 ≤ AF) : v ^ (3 / 2 : ℝ) * V ^ C' ≤ γ * Δ := by
  have hNg0 : 0 < Ng := by linarith
  have hΔ0 : 0 ≤ Δ := hv0.trans hvΔ
  have h1 : v ^ (3 / 2 : ℝ) ≤ Δ * Ng ^ (-(AF + 18)) := by
    refine (Real.rpow_le_rpow hv0 hvΔ (by norm_num)).trans ?_
    rcases hΔ0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by norm_num), zero_mul]
    · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ hΔ0
      refine (Real.rpow_le_rpow hΔ0 hΔ (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hNg0.le]
      congr 1
      ring
  have h2 : V ^ C' ≤ Ng ^ AF :=
    (Real.rpow_le_rpow_of_exponent_le hV (le_max_left C' 0)).trans
      ((Real.rpow_le_rpow (by linarith) hVN (le_max_right _ _)).trans
        (Real.rpow_le_rpow_of_exponent_le hNg hAF))
  have h3 : Ng ^ (-(AF + 18)) * Ng ^ AF ≤ γ := by
    rw [← Real.rpow_add hNg0]
    refine (Real.rpow_le_rpow_of_exponent_le hNg (show -(AF + 18) + AF ≤ -1 by linarith)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hNg0 hγ, ← one_div]
    exact hγV.trans hVN
  calc v ^ (3 / 2 : ℝ) * V ^ C' ≤ Δ * Ng ^ (-(AF + 18)) * Ng ^ AF :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
          (mul_nonneg hΔ0 (Real.rpow_nonneg hNg0.le _))
    _ = Δ * (Ng ^ (-(AF + 18)) * Ng ^ AF) := by ring
    _ ≤ Δ * γ := mul_le_mul_of_nonneg_left h3 hΔ0
    _ = γ * Δ := mul_comm _ _

set_option maxHeartbeats 1000000 in
-- one stopped martingale, its drift and its bracket in one proof
/-- The change of a bilinear entry along a leg, before a stop `τ ≤ N`: while both second moments
are at most `B` and both fourth norms at most `B₂ ≥ B²`, the change of `vᵀGv'` up to the stop is at
most `2x + C√γ B s_N`, off an event of probability `4 exp(-x²/(CγB₂s_N + 8N_g^{-4}x))`. -/
theorem increment_bilinear (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) : ∃ Cb : ℝ, 1 ≤ Cb ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (N : ℕ) (v v' : GridSpace (Site l) n Ωs → Site l → ℝ)
      (B B₂ x : ℝ),
      RunHyps r gp aH Ng N0 AF D → r.IsStop τ → r.AliveBefore τ → (∀ ω, τ ω ≤ N) →
      Measurable[gridPast r.k₀] v → Measurable[gridPast r.k₀] v' →
      (∀ ω, l2sq (realVec (v ω)) ≤ 1 ∧ l2sq (realVec (v' ω)) ≤ 1) →
      0 ≤ B → B ^ 2 ≤ B₂ → 0 ≤ x →
      gridMeasure P {ω | (∀ j < τ ω, (Rq (r.dat ω j) (realVec (v ω)) ≤ B ∧
          Fq (r.dat ω j) (realVec (v ω)) ≤ B₂) ∧ Rq (r.dat ω j) (realVec (v' ω)) ≤ B ∧
          Fq (r.dat ω j) (realVec (v' ω)) ≤ B₂) ∧
        ∃ j ≤ τ ω, 2 * x + Cb * Real.sqrt r.γ * B * r.t N <
          ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
            realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖} ≤
        ENNReal.ofReal (4 * Real.exp (-x ^ 2 /
          (Cb * r.γ * B₂ * r.t N + 8 * Ng ^ (-4 : ℝ) * x))) := by
  classical
  obtain ⟨Cs, C', hCs, AF1, hno⟩ := growth_noise gp hgp aH D
  obtain ⟨AF2, hAF20, hst⟩ := increment_gstep gp hgp aH
  refine ⟨4 * (Cs + 1), by linarith, max AF1 (max AF2 (max C' 0)), fun AF hAF => ?_⟩
  obtain ⟨N1, hno⟩ := hno AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, hst⟩ := hst AF (((le_max_left _ _).trans (le_max_right _ _)).trans hAF)
  have hAFC : max C' 0 ≤ AF := ((le_max_right _ _).trans (le_max_right _ _)).trans hAF
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAFC
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ N v v' B B₂ x hRH hτ hAl hτN hv hv' hn hB0 hBB hx
  have hRH1 : RunHyps r gp aH Ng N1 AF D := by
    obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, h6, h7⟩ := hRH
    exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, (le_max_left _ _).trans s4, s5, s6, s7, s8, s9⟩, h6, h7⟩
  have hRH2 : RunHyps r gp aH Ng N2 AF D := by
    obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, h6, h7⟩ := hRH
    exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, (le_max_right _ _).trans s4, s5, s6, s7, s8, s9⟩, h6, h7⟩
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hnode := increment_node hRH hAF0
  obtain ⟨hgpr, hB, hz, hBase, ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩, hE, hgn⟩ :=
    hRH
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    exact one_le_pow₀ this
  have hNg1 : 1 ≤ Ng := hl1.trans hVNg
  have hNg0 : 0 < Ng := by linarith
  have hB20 : 0 ≤ B₂ := (sq_nonneg B).trans hBB
  set μ := gridMeasure (ι := Site l) P with hμ
  -- complex inputs
  have hcm : ∀ u : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast r.k₀] u →
      Measurable[gridPast r.k₀] fun ω => realVec (u ω) := fun u hu => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast r.k₀
    exact Measurable.of_eval fun a =>
      Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp hu)
  have hw := hcm v hv
  have hw' := hcm v' hv'
  set g : ℕ → GridSpace (Site l) n Ωs → ℂ := fun i ω =>
    realVec (v ω) ⬝ᵥ ((r.dat ω i).G *ᵥ realVec (v' ω)) with hg
  -- the filtration of the leg
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) :=
    { seq := fun i => gridPast (r.k₀ + i)
      mono' := fun i j hij => gridPast_mono (Nat.add_le_add_left hij _)
      le' := fun i => gridPast_le _ }
  have hgm : ∀ i, Measurable[𝓕 i] (g i) := fun i =>
    increment_entry_meas r gp aH Ng N1 AF D hRH1 _ _ hw hw' i
  set A : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | (r.st ω i).1 = true ∧ (r.st ω i).2 ∈ r.guard ω (r.k₀ + i)} with hA
  set E : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | i < τ ω ∧ (Rq (r.dat ω i) (realVec (v ω)) ≤ B ∧ Fq (r.dat ω i) (realVec (v ω)) ≤ B₂) ∧
      Rq (r.dat ω i) (realVec (v' ω)) ≤ B ∧ Fq (r.dat ω i) (realVec (v' ω)) ≤ B₂} with hEd
  have hEA : ∀ i, E i ⊆ A i := fun i ω hω => hAl ω i hω.1
  have hAm : ∀ i, MeasurableSet[𝓕 i] (A i) := fun i =>
    (run_adapted gp aH D l n Ωs r Ng _ AF _ i hRH1 hw).2.1
  have hEm : ∀ i, MeasurableSet[𝓕 i] (E i) := fun i => by
    obtain ⟨-, -, h1, h2⟩ := run_adapted gp aH D l n Ωs r Ng _ AF _ i hRH1 hw
    obtain ⟨-, -, h3, h4⟩ := run_adapted gp aH D l n Ωs r Ng _ AF _ i hRH1 hw'
    exact (unifLegGood_lt_meas r hτ i).inter
      (((measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)).inter
        ((measurableSet_le h3 measurable_const).inter (measurableSet_le h4 measurable_const)))
  set f : ℕ → GridSpace (Site l) n Ωs → ℂ := fun i ω => g (i + 1) ω - g i ω with hf
  have hfm : ∀ i, Measurable[𝓕 (i + 1)] (f i) := fun i => by
    have h1 := hgm (i + 1)
    have h2 := (hgm i).mono (𝓕.mono (Nat.le_succ i)) le_rfl
    exact h1.sub h2
  set δ : ℝ := Ng ^ (-4 : ℝ) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hNg0.le _
  have hfb : ∀ i, ∀ ω ∈ A i, ‖f i ω‖ ≤ δ := fun i ω hω =>
    hst l n Ωs r Ng D (realVec (v ω)) (realVec (v' ω)) i ω hRH2 (hn ω).1 (hn ω).2 hω
  set c : ℕ → ℝ := fun i => (Cs + 1) * r.γ * B₂ * (r.t (i + 1) - r.t i) with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => mul_nonneg (by positivity) (hnode i).1
  -- the drift and the bracket on `E i`
  have hdb : ∀ i, ∀ᵐ ω ∂μ, ω ∈ E i →
      ‖μ[(A i).indicator (f i) | 𝓕 i] ω‖ ≤
        (Cs + 1) * Real.sqrt r.γ * B * (r.t (i + 1) - r.t i) ∧
      μ[(A i).indicator (fun ω => ‖f i ω - μ[(A i).indicator (f i) | 𝓕 i] ω‖ ^ 2) | 𝓕 i] ω ≤
        c i := fun i => by
    have h := hno l n Ωs P r Ng (fun ω => realVec (v ω)) (fun ω => realVec (v' ω)) i hRH1 hw hw'
      (fun ω y => ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩) hn
    simp only at h
    filter_upwards [h] with ω h hω
    obtain ⟨h1, h2⟩ := h (hEA i hω)
    obtain ⟨-, ⟨hR, hF⟩, hR', hF'⟩ := hω
    obtain ⟨hΔ0, hΔM, hv0, hvΔ, -, -⟩ := hnode i
    have hrem := increment_rem (C' := C') hNg1 hl1 hVNg hγ0 hγV hv0 hvΔ hΔM hAFC
    have hR0 : 0 ≤ Rq (r.dat ω i) (realVec (v ω)) := dynGenR_Rq_nonneg _ _
    have hR0' : 0 ≤ Rq (r.dat ω i) (realVec (v' ω)) := dynGenR_Rq_nonneg _ _
    have hRR : Rq (r.dat ω i) (realVec (v ω)) * Rq (r.dat ω i) (realVec (v' ω)) ≤ B ^ 2 := by
      rw [sq]
      exact mul_le_mul hR hR' hR0' hB0
    have hsRR := Real.sqrt_le_sqrt hRR
    rw [Real.sqrt_sq hB0] at hsRR
    have hF0 : ∀ u : Site l → ℂ, 0 ≤ Fq (r.dat ω i) u := fun u =>
      Finset.sum_nonneg fun a _ => div_nonneg (by positivity)
        (mul_nonneg (div_nonneg (mul_pos hγ0 (Real.exp_pos _)).le (one_div_pos.2 hγ0).le)
          (sq_nonneg _))
    have hFF : Fq (r.dat ω i) (realVec (v ω)) * Fq (r.dat ω i) (realVec (v' ω)) ≤ B₂ ^ 2 := by
      rw [sq]
      exact mul_le_mul hF hF' (hF0 _) hB20
    have hsFF := Real.sqrt_le_sqrt hFF
    rw [Real.sqrt_sq hB20] at hsFF
    have hsγ : r.γ ≤ Real.sqrt r.γ := by
      rw [Real.le_sqrt hγ0.le hγ0.le, sq]
      exact mul_le_of_le_one_right hγ0.le hγ1
    have hRR0 := Real.sqrt_nonneg
      (Rq (r.dat ω i) (realVec (v ω)) * Rq (r.dat ω i) (realVec (v' ω)))
    constructor
    · refine h1.trans ?_
      have e1 : Cs * Real.sqrt r.γ * Real.sqrt (Rq (r.dat ω i) (realVec (v ω)) *
          Rq (r.dat ω i) (realVec (v' ω))) * (r.t (i + 1) - r.t i) ≤
          Cs * Real.sqrt r.γ * B * (r.t (i + 1) - r.t i) := by gcongr
      have e2 : r.g.stepVarN r.γ (r.k₀ + i) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ C' *
          Real.sqrt (Rq (r.dat ω i) (realVec (v ω)) * Rq (r.dat ω i) (realVec (v' ω))) ≤
          Real.sqrt r.γ * (r.t (i + 1) - r.t i) * B :=
        mul_le_mul (hrem.trans (mul_le_mul_of_nonneg_right hsγ hΔ0)) hsRR hRR0 (by positivity)
      linarith
    · refine h2.trans ?_
      have e1 : Cs * r.γ * Real.sqrt (Fq (r.dat ω i) (realVec (v ω)) *
          Fq (r.dat ω i) (realVec (v' ω))) * (r.t (i + 1) - r.t i) ≤
          Cs * r.γ * B₂ * (r.t (i + 1) - r.t i) := by gcongr
      have e2 : r.g.stepVarN r.γ (r.k₀ + i) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ C' *
          (Rq (r.dat ω i) (realVec (v ω)) * Rq (r.dat ω i) (realVec (v' ω))) ≤
          r.γ * (r.t (i + 1) - r.t i) * B₂ :=
        mul_le_mul hrem (hRR.trans hBB) (mul_nonneg hR0 hR0') (by positivity)
      simp only [hc]
      linarith
  have hmart := fun (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) => increment_martingale (μ := μ) 𝓕 f A E c δ N
    hEA hAm hEm hfm hδ0 hc0 hfb (fun i => (hdb i).mono fun ω h hω => (h hω).2) L hL x hx
  -- the clock
  have hsum : ∀ m, ∑ i ∈ Finset.range m, (r.t (i + 1) - r.t i) = r.t m - r.t 0 := fun m =>
    Finset.sum_range_sub r.t m
  have ht0 : 0 ≤ r.t 0 := chain_time_nonneg _ _
  have htN : ∀ j ≤ N, r.t j ≤ r.t N := fun j hj => chain_time_mono _ (Nat.add_le_add_left hj _)
  have hexp : Real.exp (-x ^ 2 / (2 * ((∑ i ∈ Finset.range N, 2 * c i) + 2 * (2 * δ) * x))) ≤
      Real.exp (-x ^ 2 / (4 * (Cs + 1) * r.γ * B₂ * r.t N + 8 * δ * x)) := by
    have e : ∑ i ∈ Finset.range N, 2 * c i = 2 * ((Cs + 1) * r.γ * B₂ * (r.t N - r.t 0)) := by
      rw [← hsum, Finset.mul_sum, Finset.mul_sum]
    have hs0 : 0 ≤ ∑ i ∈ Finset.range N, 2 * c i :=
      Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two (hc0 i)
    have hle : 2 * ((∑ i ∈ Finset.range N, 2 * c i) + 2 * (2 * δ) * x) ≤
        4 * (Cs + 1) * r.γ * B₂ * r.t N + 8 * δ * x := by
      rw [e]
      have : 0 ≤ (Cs + 1) * r.γ * B₂ * r.t 0 := by positivity
      linarith
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div]
    have h1 : 0 ≤ 2 * ((∑ i ∈ Finset.range N, 2 * c i) + 2 * (2 * δ) * x) := by positivity
    rcases h1.eq_or_lt with h | h
    · have hδp : 0 < δ := Real.rpow_pos_of_pos hNg0 _
      have hx0 : x = 0 := by
        have : 0 ≤ 2 * (2 * δ) * x := by positivity
        have : 2 * (2 * δ) * x = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact h'
      simp [hx0]
    · exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) h hle)
  have hreN : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  have himN : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_im_le_norm z
  have hnull : ∀ᵐ ω ∂μ, ∀ i, ω ∈ E i → ‖μ[(A i).indicator (f i) | 𝓕 i] ω‖ ≤
      (Cs + 1) * Real.sqrt r.γ * B * (r.t (i + 1) - r.t i) :=
    ae_all_iff.2 fun i => (hdb i).mono fun ω h hω => (h hω).1
  obtain ⟨Nn, hNn0, hNn⟩ : ∃ Nn : Set (GridSpace (Site l) n Ωs), μ Nn = 0 ∧ ∀ ω ∉ Nn, ∀ i,
      ω ∈ E i → ‖μ[(A i).indicator (f i) | 𝓕 i] ω‖ ≤
        (Cs + 1) * Real.sqrt r.γ * B * (r.t (i + 1) - r.t i) :=
    ⟨_, ae_iff.1 hnull, fun ω hω => by simpa using hω⟩
  set M : (ℂ →L[ℝ] ℝ) → Set (GridSpace (Site l) n Ωs) := fun L => {ω | ∃ j ≤ N,
    x ≤ |∑ i ∈ Finset.range j, (E i).indicator (fun ω =>
      L (f i ω - μ[(A i).indicator (f i) | 𝓕 i] ω)) ω|} with hM
  have hsub : {ω | (∀ j < τ ω, (Rq (r.dat ω j) (realVec (v ω)) ≤ B ∧
          Fq (r.dat ω j) (realVec (v ω)) ≤ B₂) ∧ Rq (r.dat ω j) (realVec (v' ω)) ≤ B ∧
          Fq (r.dat ω j) (realVec (v' ω)) ≤ B₂) ∧
        ∃ j ≤ τ ω, 2 * x + 4 * (Cs + 1) * Real.sqrt r.γ * B * r.t N <
          ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
            realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖} ⊆
      Nn ∪ (M Complex.reCLM ∪ M Complex.imCLM) := by
    rintro ω ⟨hS, j, hj, hlt⟩
    by_cases hω : ω ∈ Nn
    · exact Or.inl hω
    right
    by_contra hc
    simp only [hM, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hc
    obtain ⟨hre, him⟩ := hc
    have hjN : j ≤ N := hj.trans (hτN ω)
    have hEi : ∀ i < j, ω ∈ E i := fun i hi =>
      ⟨lt_of_lt_of_le hi hj, hS i (lt_of_lt_of_le hi hj)⟩
    set mg : ℕ → ℂ := fun i => μ[(A i).indicator (f i) | 𝓕 i] ω with hmg
    have hdec : g j ω - g 0 ω = (∑ i ∈ Finset.range j, (f i ω - mg i)) +
        ∑ i ∈ Finset.range j, mg i := by
      rw [← Finset.sum_add_distrib]
      simp only [sub_add_cancel]
      exact (Finset.sum_range_sub (fun i => g i ω) j).symm
    have hL : ∀ L : ℂ →L[ℝ] ℝ, L (∑ i ∈ Finset.range j, (f i ω - mg i)) =
        ∑ i ∈ Finset.range j, (E i).indicator (fun ω =>
          L (f i ω - μ[(A i).indicator (f i) | 𝓕 i] ω)) ω := fun L => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Set.indicator_of_mem (hEi i (Finset.mem_range.1 hi))]
    have h1 : ‖∑ i ∈ Finset.range j, (f i ω - mg i)‖ < 2 * x := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 := hL Complex.reCLM
      have e2 := hL Complex.imCLM
      rw [Complex.reCLM_apply] at e1
      rw [Complex.imCLM_apply] at e2
      rw [e1, e2]
      linarith [hre j hjN, him j hjN]
    have h2 : ‖∑ i ∈ Finset.range j, mg i‖ ≤ (Cs + 1) * Real.sqrt r.γ * B * r.t N := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi =>
        hNn ω hω i (hEi i (Finset.mem_range.1 hi))).trans (le_of_eq_of_le
          (b := ((Cs + 1) * Real.sqrt r.γ * B) * (r.t j - r.t 0)) ?_ ?_)
      · rw [← hsum, Finset.mul_sum]
      · have : 0 ≤ (Cs + 1) * Real.sqrt r.γ * B := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith [htN j hjN]) this
    have h3 : ‖g j ω - g 0 ω‖ < 2 * x + 4 * (Cs + 1) * Real.sqrt r.γ * B * r.t N := by
      rw [hdec]
      have : 0 ≤ (Cs + 1) * Real.sqrt r.γ * B * r.t N :=
        mul_nonneg (by positivity) (ht0.trans (htN 0 (Nat.zero_le _)))
      linarith [norm_add_le (∑ i ∈ Finset.range j, (f i ω - mg i)) (∑ i ∈ Finset.range j, mg i)]
    exact absurd hlt (not_lt.2 h3.le)
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [hNn0, zero_add]
  refine (measure_union_le _ _).trans ?_
  have h1 := hmart Complex.reCLM hreN
  have h2 := hmart Complex.imCLM himN
  rw [← ofReal_measureReal (μ := μ) (s := M Complex.reCLM),
    ← ofReal_measureReal (μ := μ) (s := M Complex.imCLM),
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : 4 * (Cs + 1) * r.γ * B₂ * r.t N = 4 * (Cs + 1) * r.γ * B₂ * r.t N := rfl
  have h3 := h1.trans (mul_le_mul_of_nonneg_left hexp zero_le_two)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left hexp zero_le_two)
  have e5 : 4 * (Cs + 1) * r.γ * B₂ * r.t N + 8 * δ * x =
      4 * (Cs + 1) * r.γ * B₂ * r.t N + 8 * Ng ^ (-4 : ℝ) * x := rfl
  rw [e5] at h3 h4
  linarith

/-! ### The propagation of a discarded vector -/

/-- `z e^{-z} ≤ 1/2` and `z² e^{-z} ≤ 2` for `z ≥ 0`. -/
private theorem increment_zexp {z : ℝ} (hz : 0 ≤ z) :
    z * Real.exp (-z) ≤ 1 / 2 ∧ z ^ 2 * Real.exp (-z) ≤ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hz
  have he : 0 < Real.exp z := Real.exp_pos z
  rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ he, div_le_iff₀ he]
  constructor <;> nlinarith [sq_nonneg (z - 1)]

/-- The tail of the bilinear martingale against `V^{-(D+1)}`, when both parts of the denominator
are at most `x²/(2(D+2)p)`, `p = 1 + log V`. -/
private theorem increment_bil_tail {a x Ng V D p : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hNg : 0 < Ng)
    (hV : 1 ≤ V) (hD : 0 < D) (hp : p = 1 + Real.log V)
    (h1 : (D + 2) * p * a ≤ x ^ 2 / 2) (h2 : (D + 2) * p * (8 * Ng ^ (-4 : ℝ) * x) ≤ x ^ 2 / 2) :
    4 * Real.exp (-x ^ 2 / (a + 8 * Ng ^ (-4 : ℝ) * x)) ≤ V ^ (-(D + 1)) := by
  have hV0 : 0 < V := by linarith
  have hQ : 0 < a + 8 * Ng ^ (-4 : ℝ) * x := by
    have := Real.rpow_pos_of_pos hNg (-4 : ℝ)
    positivity
  have h3 : (D + 2) * p ≤ x ^ 2 / (a + 8 * Ng ^ (-4 : ℝ) * x) := by
    rw [le_div_iff₀ hQ]
    linarith
  have h4 : Real.exp (-x ^ 2 / (a + 8 * Ng ^ (-4 : ℝ) * x)) ≤ Real.exp (-((D + 2) * p)) := by
    rw [neg_div]
    exact Real.exp_le_exp.2 (neg_le_neg h3)
  have e : Real.exp (-((D + 2) * p)) = Real.exp (-(D + 2)) * V ^ (-(D + 2)) := by
    rw [Real.rpow_def_of_pos hV0, ← Real.exp_add, hp]
    ring_nf
  have h5 : 4 * Real.exp (-(D + 2)) ≤ 1 := by
    have h6 : Real.exp (-(D + 2)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h7 : 5 ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    have h8 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-2)]
  have h6 : V ^ (-(D + 2)) ≤ V ^ (-(D + 1)) := Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have h7 : 0 ≤ V ^ (-(D + 2)) := Real.rpow_nonneg hV0.le _
  calc 4 * Real.exp (-x ^ 2 / (a + 8 * Ng ^ (-4 : ℝ) * x))
      ≤ 4 * (Real.exp (-(D + 2)) * V ^ (-(D + 2))) := by rw [← e]; linarith
    _ = (4 * Real.exp (-(D + 2))) * V ^ (-(D + 2)) := by ring
    _ ≤ 1 * V ^ (-(D + 1)) := mul_le_mul h5 h6 h7 zero_le_one
    _ = V ^ (-(D + 1)) := one_mul _

/-- A stopping index capped at `N`. -/
private theorem increment_stop_min {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ}
    (hτ : r.IsStop τ) (hAl : r.AliveBefore τ) (N : ℕ) :
    r.IsStop (fun ω => min (τ ω) N) ∧ r.AliveBefore (fun ω => min (τ ω) N) := by
  refine ⟨⟨fun j => ?_, fun ω => (Nat.add_le_add_left (min_le_left _ _) _).trans (hτ.2 ω)⟩,
    fun ω j hj => hAl ω j (lt_of_lt_of_le hj (min_le_left _ _))⟩
  have e : {ω | min (τ ω) N ≤ j} = {ω | τ ω ≤ j} ∪ {_ω | N ≤ j} := by
    ext ω
    simp [min_le_iff]
  rw [e]
  exact (hτ.1 j).union (MeasurableSet.const _)

/-- The levels of the propagation at `z = b₀s`: `B₀ = e^{-0.8z}`, `B̄ = e^{-0.7z}`,
`θ = b₀s/(10u)`, and the scalar premises of the three stopped processes. -/
private theorem increment_prop_levels {b0 s u γ Ca Cb ε h₀ H p V : ℝ} (hb0 : 0 < b0)
    (hb1 : b0 ≤ 1) (hCa : 1 ≤ Ca) (hCb : 1 ≤ Cb) (hh₀ : 0 < h₀) (hH : 1 ≤ H) (hγ : 0 < γ)
    (hε : ε = b0 ^ 2 / (100 * Ca * Cb))
    (hz : 13 + 5 * |Real.log (16 / h₀)| + 3 * Real.log 128 ≤ b0 * s) (hsu : s ≤ u)
    (hu1 : u ≤ ε * (s * √(1 / γ))) (hu2 : u ≤ ε * s ^ 2) (hup : s ≤ p)
    (hpV : p = 1 + Real.log V) (hV0 : 0 < V) :
    Real.exp (-(4 / 5 * (b0 * s))) * Real.exp (b0 * s / (10 * u) * u) =
        Real.exp (-(7 / 10 * (b0 * s))) ∧
      2 * Real.exp (-(2 * b0 * s)) ≤ Real.exp (-(4 / 5 * (b0 * s))) ∧
      16 * Real.exp (-(1.8 * b0 * s)) ≤ h₀ * Real.exp (-(4 / 5 * (b0 * s))) ^ 2 ∧
      16 * Real.exp (-(1.8 * b0 * s)) ≤ H * Real.exp (-(7 / 10 * (b0 * s))) ^ 2 / 8 ∧
      V ^ (-(2 : ℝ)) ≤ Real.exp (-(4 / 5 * (b0 * s))) ∧
      Ca * Real.sqrt γ ≤ b0 * s / (10 * u) ∧ b0 * s / (10 * u) ≤ 1 ∧
      Ca ≤ (b0 * s / (10 * u)) ^ 2 * u ∧
      2 * (Real.exp (-(b0 * s / 5)) / 8) +
          Cb * Real.sqrt γ * Real.exp (-(7 / 10 * (b0 * s))) * u ≤ Real.exp (-(b0 * s / 5)) := by
  set z := b0 * s with hzdef
  have hl128 : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  have habs := abs_nonneg (Real.log (16 / h₀))
  have hz13 : 13 ≤ z := by linarith
  have hs0 : 0 < s := by
    by_contra h
    have : b0 * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le (not_lt.1 h)
    linarith
  have hu0 : 0 < u := lt_of_lt_of_le hs0 hsu
  have hzs : z ≤ s := mul_le_of_le_one_left hs0.le hb1
  have hCa0 : 0 < Ca := by linarith
  have hCb0 : 0 < Cb := by linarith
  have hsq : Real.sqrt γ * Real.sqrt (1 / γ) = 1 := by
    rw [← Real.sqrt_mul hγ.le, mul_one_div_cancel hγ.ne', Real.sqrt_one]
  have hexp : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) := fun a b =>
    (Real.exp_add a b).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp]
    congr 1
    field_simp
    ring
  · have e : Real.exp (-(2 * b0 * s)) = Real.exp (-(4 / 5 * z)) * Real.exp (-(6 / 5 * z)) := by
      rw [hexp, hzdef]; ring_nf
    have h2 : 2 ≤ Real.exp (6 / 5 * z) := by linarith [Real.add_one_le_exp (6 / 5 * z)]
    have h3 : Real.exp (-(6 / 5 * z)) * Real.exp (6 / 5 * z) = 1 := by rw [hexp]; simp
    have h1 : 2 * Real.exp (-(6 / 5 * z)) ≤ 1 := by nlinarith [Real.exp_pos (-(6 / 5 * z))]
    rw [e]
    have := Real.exp_pos (-(4 / 5 * z))
    nlinarith
  · have e1 : Real.exp (-(4 / 5 * z)) ^ 2 = Real.exp (-(8 / 5 * z)) := by
      rw [sq, hexp]; ring_nf
    have e2 : Real.exp (-(1.8 * b0 * s)) = Real.exp (-(8 / 5 * z)) * Real.exp (-(z / 5)) := by
      rw [hexp, hzdef]; norm_num; ring_nf
    have hz5 : Real.log (16 / h₀) ≤ z / 5 := by
      have := le_abs_self (Real.log (16 / h₀))
      linarith
    have h1 : 16 / h₀ ≤ Real.exp (z / 5) := by
      rw [← Real.exp_log (show 0 < 16 / h₀ by positivity)]
      exact Real.exp_le_exp.2 hz5
    have h3 : Real.exp (-(z / 5)) * Real.exp (z / 5) = 1 := by rw [hexp]; simp
    have h2 : 16 * Real.exp (-(z / 5)) ≤ h₀ := by
      rw [div_le_iff₀ hh₀] at h1
      nlinarith [Real.exp_pos (-(z / 5))]
    rw [e1, e2]
    have := Real.exp_pos (-(8 / 5 * z))
    nlinarith
  · have e1 : Real.exp (-(7 / 10 * z)) ^ 2 = Real.exp (-(7 / 5 * z)) := by
      rw [sq, hexp]; ring_nf
    have e2 : Real.exp (-(1.8 * b0 * s)) = Real.exp (-(7 / 5 * z)) * Real.exp (-(2 / 5 * z)) := by
      rw [hexp, hzdef]; norm_num; ring_nf
    have h1 : 128 ≤ Real.exp (2 / 5 * z) := by
      rw [← Real.exp_log (show (0 : ℝ) < 128 by norm_num)]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(2 / 5 * z)) * Real.exp (2 / 5 * z) = 1 := by rw [hexp]; simp
    have h2 : 128 * Real.exp (-(2 / 5 * z)) ≤ 1 := by
      nlinarith [Real.exp_pos (-(2 / 5 * z))]
    rw [e1, e2]
    have := Real.exp_pos (-(7 / 5 * z))
    nlinarith
  · rw [Real.rpow_def_of_pos hV0]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have h1 : 10 * u ≤ 10 * (ε * (s * Real.sqrt (1 / γ))) := by linarith
    have h2 : Ca * Real.sqrt γ * (10 * u) ≤
        Ca * Real.sqrt γ * (10 * (ε * (s * Real.sqrt (1 / γ)))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : Ca * Real.sqrt γ * (10 * (ε * (s * Real.sqrt (1 / γ)))) =
        10 * Ca * ε * s * (Real.sqrt γ * Real.sqrt (1 / γ)) := by ring
    rw [e, hsq, mul_one] at h2
    have h3 : 10 * Ca * ε ≤ b0 := by
      rw [hε, show 10 * Ca * (b0 ^ 2 / (100 * Ca * Cb)) = b0 * (b0 / (10 * Cb)) by
        field_simp; ring]
      refine mul_le_of_le_one_right hb0.le ?_
      rw [div_le_one (by positivity)]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hs0.le
    linarith
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : 100 * Ca * ε ≤ b0 ^ 2 := by
      rw [hε, show 100 * Ca * (b0 ^ 2 / (100 * Ca * Cb)) = b0 ^ 2 / Cb by field_simp]
      exact div_le_self (sq_nonneg _) hCb
    have h2 : 100 * Ca * u ≤ 100 * Ca * (ε * s ^ 2) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h3 : 100 * Ca * (ε * s ^ 2) ≤ b0 ^ 2 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
      linarith
    calc Ca * (10 * u) ^ 2 = (100 * Ca * u) * u := by ring
      _ ≤ (b0 ^ 2 * s ^ 2) * u := mul_le_mul_of_nonneg_right (h2.trans h3) hu0.le
      _ = (b0 * s) ^ 2 * u := by ring
  · have hγs := Real.sqrt_nonneg γ
    have h1 : Cb * Real.sqrt γ * Real.exp (-(7 / 10 * z)) * u ≤
        Cb * Real.sqrt γ * Real.exp (-(7 / 10 * z)) * (ε * (s * Real.sqrt (1 / γ))) :=
      mul_le_mul_of_nonneg_left hu1 (by positivity)
    have e : Cb * Real.sqrt γ * Real.exp (-(7 / 10 * z)) * (ε * (s * Real.sqrt (1 / γ))) =
        Cb * ε * s * Real.exp (-(7 / 10 * z)) * (Real.sqrt γ * Real.sqrt (1 / γ)) := by ring
    rw [e, hsq, mul_one] at h1
    have h2 : Cb * ε * s = b0 / (100 * Ca) * z := by
      rw [hε, hzdef]; field_simp
    have h3 : z * Real.exp (-(z / 2)) ≤ 1 := by
      have := (increment_zexp (show 0 ≤ z / 2 by linarith)).1
      have e3 : z * Real.exp (-(z / 2)) = 2 * (z / 2 * Real.exp (-(z / 2))) := by ring
      linarith
    have e4 : Real.exp (-(7 / 10 * z)) = Real.exp (-(z / 2)) * Real.exp (-(z / 5)) := by
      rw [hexp]; ring_nf
    have h4 : b0 / (100 * Ca) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h5 : Cb * ε * s * Real.exp (-(7 / 10 * z)) ≤ 1 / 100 * Real.exp (-(z / 5)) := by
      rw [h2, e4]
      have h6 : b0 / (100 * Ca) * z * (Real.exp (-(z / 2)) * Real.exp (-(z / 5))) =
          b0 / (100 * Ca) * (z * Real.exp (-(z / 2))) * Real.exp (-(z / 5)) := by ring
      rw [h6]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc b0 / (100 * Ca) * (z * Real.exp (-(z / 2))) ≤ 1 / 100 * 1 :=
            mul_le_mul h4 h3 (by positivity) (by norm_num)
        _ = 1 / 100 := mul_one _
    have := Real.exp_pos (-(z / 5))
    linarith

/-- The two parts of the denominator of the bilinear tail at `x = e^{-z/5}/8`. -/
private theorem increment_prop_tail {b0 s u γ ε H Cb p V Ng D cvol : ℝ} (hb0 : 0 < b0)
    (hb1 : b0 ≤ 1) (hs : 0 ≤ s) (hγ : 0 < γ) (hε : 0 < ε) (hH : 1 ≤ H) (hCb : 1 ≤ Cb)
    (hD : 0 < D) (hγp : γ * p ≤ cvol) (hcv : cvol ≤ b0 ^ 2 / (256 * (D + 2) * Cb * H * ε))
    (hu2 : u ≤ ε * s ^ 2) (hsp : s ≤ p) (hp1 : 1 ≤ p) (hpV : p = 1 + Real.log V)
    (hV : 1 ≤ V) (hVN : V ≤ Ng) (hND : 384 * (D + 2) ≤ Ng) :
    (D + 2) * p * (Cb * γ * (H * Real.exp (-(7 / 10 * (b0 * s))) ^ 2) * u) ≤
        (Real.exp (-(b0 * s / 5)) / 8) ^ 2 / 2 ∧
      (D + 2) * p * (8 * Ng ^ (-4 : ℝ) * (Real.exp (-(b0 * s / 5)) / 8)) ≤
        (Real.exp (-(b0 * s / 5)) / 8) ^ 2 / 2 := by
  set z := b0 * s with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hexp : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) := fun a b =>
    (Real.exp_add a b).symm
  have hx2 : (Real.exp (-(z / 5)) / 8) ^ 2 / 2 = Real.exp (-(2 / 5 * z)) / 128 := by
    rw [div_pow, sq (Real.exp _), hexp]
    ring_nf
  have hCb0 : 0 < Cb := by linarith
  have hH0 : 0 < H := by linarith
  have hV0 : 0 < V := by linarith
  have hNg0 : 0 < Ng := by linarith
  rw [hx2]
  constructor
  · have e1 : (H * Real.exp (-(7 / 10 * z)) ^ 2) = H * Real.exp (-(7 / 5 * z)) := by
      rw [sq, hexp]; ring_nf
    rw [e1]
    have h1 : s ^ 2 * Real.exp (-(7 / 5 * z)) ≤ 2 / b0 ^ 2 * Real.exp (-(2 / 5 * z)) := by
      have h2 := (increment_zexp hz0).2
      have e2 : Real.exp (-(7 / 5 * z)) = Real.exp (-z) * Real.exp (-(2 / 5 * z)) := by
        rw [hexp]; ring_nf
      have e3 : s ^ 2 = z ^ 2 / b0 ^ 2 := by rw [hzdef]; field_simp
      rw [e2, e3]
      have h4 : z ^ 2 / b0 ^ 2 * (Real.exp (-z) * Real.exp (-(2 / 5 * z))) =
          (z ^ 2 * Real.exp (-z)) / b0 ^ 2 * Real.exp (-(2 / 5 * z)) := by ring
      rw [h4]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (sq_nonneg _))
        (Real.exp_pos _).le
    have h5 : (D + 2) * p * (Cb * γ * (H * Real.exp (-(7 / 5 * z))) * u) ≤
        (D + 2) * Cb * H * ε * (γ * p) * (s ^ 2 * Real.exp (-(7 / 5 * z))) := by
      have h6 : 0 ≤ (D + 2) * p * (Cb * γ * (H * Real.exp (-(7 / 5 * z)))) := by positivity
      calc (D + 2) * p * (Cb * γ * (H * Real.exp (-(7 / 5 * z))) * u)
          = (D + 2) * p * (Cb * γ * (H * Real.exp (-(7 / 5 * z)))) * u := by ring
        _ ≤ (D + 2) * p * (Cb * γ * (H * Real.exp (-(7 / 5 * z)))) * (ε * s ^ 2) :=
          mul_le_mul_of_nonneg_left hu2 h6
        _ = _ := by ring
    have h7 : (D + 2) * Cb * H * ε * (γ * p) ≤ b0 ^ 2 / 256 := by
      have h8 := mul_le_mul_of_nonneg_left (hγp.trans hcv)
        (show 0 ≤ (D + 2) * Cb * H * ε by positivity)
      refine h8.trans (le_of_eq ?_)
      field_simp
    refine h5.trans ?_
    calc (D + 2) * Cb * H * ε * (γ * p) * (s ^ 2 * Real.exp (-(7 / 5 * z)))
        ≤ b0 ^ 2 / 256 * (2 / b0 ^ 2 * Real.exp (-(2 / 5 * z))) :=
          mul_le_mul h7 h1 (by positivity) (by positivity)
      _ = Real.exp (-(2 / 5 * z)) / 128 := by field_simp; ring
  · have hx1 : Real.exp (-(z / 5)) / 8 ≤ 1 / 8 := by
      have : Real.exp (-(z / 5)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hN4 : Ng ^ (-4 : ℝ) = 1 / Ng ^ 4 := by
      rw [Real.rpow_neg hNg0.le, one_div]
      norm_cast
    have h1 : (D + 2) * p * (8 * Ng ^ (-4 : ℝ) * (Real.exp (-(z / 5)) / 8)) ≤
        (D + 2) * p / Ng ^ 4 := by
      rw [hN4]
      have h2 : 8 * (1 / Ng ^ 4) * (Real.exp (-(z / 5)) / 8) ≤ 1 / Ng ^ 4 := by
        have : 0 ≤ 1 / Ng ^ 4 := by positivity
        nlinarith
      calc (D + 2) * p * (8 * (1 / Ng ^ 4) * (Real.exp (-(z / 5)) / 8))
          ≤ (D + 2) * p * (1 / Ng ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (D + 2) * p / Ng ^ 4 := by ring
    refine h1.trans ?_
    have hpN : p ≤ Ng := by
      have := Real.log_le_sub_one_of_pos hV0
      linarith
    have h3 : Real.exp (-1) / Ng ≤ Real.exp (-(2 / 5 * z)) := by
      have h4 : -p ≤ -(2 / 5 * z) := by
        have : z ≤ s := mul_le_of_le_one_left hs hb1
        linarith
      have h5 : Real.exp (-p) = Real.exp (-1) / V := by
        rw [hpV, neg_add, ← hexp, Real.exp_neg (Real.log V), Real.exp_log hV0, div_eq_mul_inv]
      have h6 : Real.exp (-1) / Ng ≤ Real.exp (-1) / V :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hV0 hVN
      rw [← h5] at h6
      exact h6.trans (Real.exp_le_exp.2 h4)
    have h7 : 1 / 3 ≤ Real.exp (-1) := by
      have h8 := Real.exp_one_lt_d9
      have h9 : Real.exp (-1) * Real.exp 1 = 1 := by rw [hexp]; simp
      nlinarith [Real.exp_pos (-1)]
    have h10 : (D + 2) * p / Ng ^ 4 ≤ 1 / 384 * (1 / 3 / Ng) := by
      rw [div_le_iff₀ (by positivity)]
      have e : 1 / 384 * (1 / 3 / Ng) * Ng ^ 4 = Ng ^ 3 / 1152 := by field_simp; ring
      rw [e]
      have h11 : (D + 2) * p ≤ (D + 2) * Ng := mul_le_mul_of_nonneg_left hpN (by linarith)
      have h12 : 384 * (D + 2) * Ng ≤ Ng * Ng := mul_le_mul_of_nonneg_right hND hNg0.le
      have h13 : Ng * Ng * 3 ≤ Ng * Ng * Ng := by
        have : (3 : ℝ) ≤ Ng := by nlinarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    refine h10.trans ?_
    have h14 : 1 / 3 / Ng ≤ Real.exp (-1) / Ng := div_le_div_of_nonneg_right h7 hNg0.le
    have h15 := h14.trans h3
    have h16 : 0 ≤ 1 / 3 / Ng := by positivity
    linarith

set_option maxHeartbeats 1000000 in
-- three stopped processes and one union in one proof
/-- (32.8) [growth:discard], the propagation of discarded vectors along one leg from
`s = r.t 0` to `u = r.t je` (§32): for real `v, v'` of norm at most one known at the start, with
`‖RGξ‖² ≤ 2e^{-2b₀s}` and `‖RGξ‖⁴_{4,c} ≤ 16e^{-1.8b₀s}` at the start for both, the change of
`vᵀGv'` stays below `e^{-b₀s/5}` at every node of the leg, except with probability `V^{-D}`.
The constants: `s₀`, `ε` and `c_vol` after `b₀` and `D`, then `A_F⁰`, then `N₀`. -/
theorem increment_discard_propagate (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH b0 D : ℝ) (hb0 : 0 < b0)
    (hb1 : b0 ≤ 1) (hD : 0 < D) :
    ∃ s0 ε cvol : ℝ, 0 < s0 ∧ 0 < ε ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (v v' : GridSpace (Site l) n Ωs → Site l → ℝ) (je : ℕ),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol * (1 / r.γ) → r.k₀ + je ≤ n →
      s0 ≤ r.t 0 → r.t je ≤ ε * (r.t 0 * √(1 / r.γ)) → r.t je ≤ ε * r.t 0 ^ 2 →
      Measurable[gridPast r.k₀] v → Measurable[gridPast r.k₀] v' →
      (∀ ω, l2sq (realVec (v ω)) ≤ 1 ∧ l2sq (realVec (v' ω)) ≤ 1) →
      gridMeasure P {ω | (∀ j ≤ je, (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        (∀ ξ ∈ ({v ω, v' ω} : Set (Site l → ℝ)),
          Rq (r.dat ω 0) (realVec ξ) ≤ 2 * Real.exp (-(2 * b0 * r.t 0)) ∧
          Fq (r.dat ω 0) (realVec ξ) ≤ 16 * Real.exp (-(1.8 * b0 * r.t 0))) ∧
        ∃ j ≤ je, Real.exp (-(b0 * r.t 0 / 5)) <
          ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
            realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  classical
  obtain ⟨h₀, Ca, cvol1, hh₀, hCa, hcv1, AF01, hdp⟩ := discard_prop gp aH (D + 1) hgp (by linarith)
  obtain ⟨H, hH1, hfo⟩ := increment_fourth gp hgp
  obtain ⟨cvol2, hcv2, AF02, hfo⟩ := hfo aH (D + 1) (by linarith)
  obtain ⟨Cb, hCb, AF03, hbil⟩ := increment_bilinear gp hgp aH D
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = 13 + 5 * |Real.log (16 / h₀)| + 3 * Real.log 128 := ⟨_, rfl⟩
  have hl128 : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  have hL013 : 13 ≤ L0 := by rw [hL0]; linarith [abs_nonneg (Real.log (16 / h₀))]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = b0 ^ 2 / (100 * Ca * Cb) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; have : 0 < Ca := by linarith
                         have : 0 < Cb := by linarith
                         positivity
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = b0 ^ 2 / (256 * (D + 2) * Cb * H * ε) := ⟨_, rfl⟩
  have hc40 : 0 < c4 := by
    rw [hc4]
    have : 0 < Cb := by linarith
    have : 0 < H := by linarith
    positivity
  obtain ⟨cvol, hcv⟩ : ∃ cvol, cvol = min cvol1 (min cvol2 (min (1 / 5) c4)) := ⟨_, rfl⟩
  have hcv0 : 0 < cvol := by
    rw [hcv]
    exact lt_min hcv1 (lt_min hcv2 (lt_min (by norm_num) hc40))
  have hcvc1 : cvol ≤ cvol1 := by rw [hcv]; exact min_le_left _ _
  have hcvc2 : cvol ≤ cvol2 := by rw [hcv]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcv5 : cvol ≤ 1 / 5 := by
    rw [hcv]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcvc4 : cvol ≤ c4 := by
    rw [hcv]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨L0 / b0, ε, cvol, by positivity, hε0, hcv0, max (max AF01 AF02) (max AF03 D),
    fun AF hAF => ?_⟩
  obtain ⟨N01, hdp⟩ := hdp AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N02, hfo⟩ := hfo AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N03, hbil⟩ := hbil AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF))
  have hAFD : D ≤ AF := (le_max_right _ _).trans ((le_max_right _ _).trans hAF)
  refine ⟨max (max N01 N02) (max N03 (384 * (D + 2))), ?_⟩
  intro l _ n Ωs _ P _ r Ng v v' je hRH hvol hje hs hu1 hu2 hv hv' hn
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  have hRH1 : RunHyps r gp aH Ng N01 AF (D + 1) :=
    increment_runHyps_mono hRH ((le_max_left _ _).trans (le_max_left _ _)) (by linarith)
  have hRH2 : RunHyps r gp aH Ng N02 AF (D + 1) :=
    increment_runHyps_mono hRH ((le_max_right _ _).trans (le_max_left _ _)) (by linarith)
  have hRH3 : RunHyps r gp aH Ng N03 AF D :=
    increment_runHyps_mono hRH ((le_max_left _ _).trans (le_max_right _ _)) (by linarith)
  have hRH' := hRH
  obtain ⟨-, -, -, -, ⟨hγ0, hγ1, hγV, hN0, hVNg, -, -, -, -⟩, -, hgn⟩ := hRH'
  have hNgD : 384 * (D + 2) ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN0
  -- sizes
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hVdef] at hγV hVNg ⊢
  obtain ⟨p, hpdef⟩ : ∃ p, p = pVol l := ⟨_, rfl⟩
  have hpV' : p = 1 + Real.log V := by rw [hpdef, hVdef]; rfl
  rw [← hpdef] at hvol hgn
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := by rw [hVdef]; exact one_le_pow₀ hl1
  have hV0 : 0 < V := by linarith
  have hlogV0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hp1 : 1 ≤ p := by linarith
  have hγp : r.γ * p ≤ cvol := by
    rw [mul_one_div, le_div_iff₀ hγ0] at hvol
    linarith
  have hV5 : 5 ≤ V := by
    have h1 : 1 / r.γ ≤ V := hγV
    have h2 : 1 ≤ cvol * (1 / r.γ) := hp1.trans hvol
    have h3 : 5 * cvol ≤ 1 := by linarith
    nlinarith [one_div_pos.2 hγ0]
  have hlogV1 : 1 ≤ Real.log V := by
    rw [Real.le_log_iff_exp_le hV0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hV5
  have hNg0 : 0 < Ng := by linarith
  -- the times
  obtain ⟨s, hsdef⟩ : ∃ s, s = r.t 0 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u, u = r.t je := ⟨_, rfl⟩
  rw [← hsdef, ← hudef] at hu1 hu2
  rw [← hsdef] at hs ⊢
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hsu : s ≤ u := by
    rw [hsdef, hudef]
    exact chain_time_mono _ (Nat.add_le_add_left (Nat.zero_le _) _)
  have hu0 : 0 < u := lt_of_lt_of_le hs0 hsu
  have hup : u ≤ p := by
    rw [hudef]
    exact (i9_time_le_end r.g _).trans hgn
  have hzL : L0 ≤ b0 * s := by
    rw [div_le_iff₀ hb0] at hs
    linarith
  obtain ⟨hBθ, hstR, hstF, hstH, hB0V, hθCa, hθ1, hθT, hthr⟩ :=
    increment_prop_levels (γ := r.γ) (Ca := Ca) (Cb := Cb) (ε := ε) (h₀ := h₀) (H := H)
      hb0 hb1 hCa hCb hh₀ hH1 hγ0 hε (hL0 ▸ hzL) hsu hu1 hu2 (hsu.trans hup) hpV' hV0
  obtain ⟨ht1, ht2⟩ := increment_prop_tail hb0 hb1 hs0.le hγ0 hε0 hH1 hCb hD hγp
    (hcvc4.trans hc4.le) hu2 (hsu.trans hup) hp1 hpV' hV1 hVNg hNgD
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = Real.exp (-(4 / 5 * (b0 * s))) := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = Real.exp (-(7 / 10 * (b0 * s))) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = b0 * s / (10 * u) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-(b0 * s / 5)) / 8 := ⟨_, rfl⟩
  rw [← hB₀, ← hBb, ← hθ] at hBθ
  rw [← hB₀] at hstR hstF hB0V
  rw [← hBb] at hstH ht1
  rw [← hθ] at hθCa hθ1 hθT
  rw [← hBb, ← hx] at hthr
  rw [← hx] at ht1 ht2
  have hBb0 : 0 < Bb := by rw [hBb]; exact Real.exp_pos _
  have hx0 : 0 < x := by rw [hx]; exact div_pos (Real.exp_pos _) (by norm_num)
  -- the stop
  obtain ⟨τ0, hτ0, hAl0, -, hτN0⟩ := unifLegGood_stop r
    (fun j ω => (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) je
    (fun j => unifLegGood_aliveGuard_meas r gp aH Ng _ AF D hRH j) hje (fun j ω h => h)
  obtain ⟨hτ, hAl⟩ := increment_stop_min r hτ0 hAl0 je
  set τ : GridSpace (Site l) n Ωs → ℕ := fun ω => min (τ0 ω) je with hτdef
  have hτle : ∀ ω, τ ω ≤ je := fun ω => min_le_right _ _
  -- the inputs
  have hcm : ∀ w : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast r.k₀] w →
      Measurable[gridPast r.k₀] fun ω => realVec (w ω) := fun w hw => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast r.k₀
    exact Measurable.of_eval fun a =>
      Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp hw)
  set Ast : (GridSpace (Site l) n Ωs → Site l → ℝ) → Set (GridSpace (Site l) n Ωs) := fun w =>
    {ω | 0 < τ ω ∧ Rq (r.dat ω 0) (realVec (w ω)) ≤ 2 * Real.exp (-(2 * b0 * s)) ∧
      Fq (r.dat ω 0) (realVec (w ω)) ≤ 16 * Real.exp (-(1.8 * b0 * s))} with hAst
  have hAm : ∀ w : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast r.k₀] w →
      MeasurableSet[gridPast (r.k₀ + 0)] (Ast w) := fun w hw0 => by
    obtain ⟨-, -, h1, h2⟩ := run_adapted gp aH D l n Ωs r Ng _ AF (fun ω => realVec (w ω)) 0
      hRH (hcm w hw0)
    have h0 : MeasurableSet[gridPast (r.k₀ + 0)] {ω | 0 < τ ω} := by
      have := (hτ.1 0).compl
      convert this using 1
      ext ω
      simp [Nat.pos_iff_ne_zero]
    exact h0.inter ((measurableSet_le h1 measurable_const).inter
      (measurableSet_le h2 measurable_const))
  have hvolc : ∀ c, cvol ≤ c → pVol l ≤ c / r.γ := fun c hc => by
    rw [← hpdef]
    calc p ≤ cvol * (1 / r.γ) := hvol
      _ ≤ c * (1 / r.γ) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = c / r.γ := mul_one_div _ _
  have hB0V' : ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ B₀ := by rw [← hVdef]; exact hB0V
  have hθT' : Ca ≤ θ ^ 2 * r.t je := by rw [← hudef]; exact hθT
  have hBθ' : B₀ * Real.exp (θ * r.t je) = Bb := by rw [← hudef]; exact hBθ
  -- the four bounds of the second moments and of the fourth norms
  have hdv := fun (w : GridSpace (Site l) n Ωs → Site l → ℝ) (hw0 : Measurable[gridPast r.k₀] w)
      (hnw : ∀ ω, l2sq (realVec (w ω)) ≤ 1) =>
    hdp l n Ωs P r Ng τ 0 je (Ast w) w B₀ θ hRH1 (hvolc cvol1 hcvc1) hτ hAl (hAm w hw0) hw0
      (Nat.zero_le _) hB0V' hθCa hθ1 hθT'
      (fun ω hω => ⟨hω.1, hnw ω, hω.2.1.trans hstR, hω.2.2.trans hstF⟩)
  have hfw := fun (w : GridSpace (Site l) n Ωs → Site l → ℝ)
      (hw0 : Measurable[gridPast r.k₀] w) =>
    hfo l n Ωs P r Ng τ w Bb hRH2 (hvolc cvol2 hcvc2) hτ hAl hw0 hBb0
  have hbw := hbil l n Ωs P r Ng τ je v v' Bb (H * Bb ^ 2) x hRH3 hτ hAl hτle hv hv' hn hBb0.le
    (le_mul_of_one_le_left (sq_nonneg _) hH1) hx0.le
  have htail := increment_bil_tail (a := Cb * r.γ * (H * Bb ^ 2) * r.t je) (by
      have : 0 < Cb := by linarith
      have : 0 < H := by linarith
      exact mul_nonneg (by positivity) (hudef ▸ hu0.le)) hx0 hNg0 hV1 hD hpV'
    (by rw [← hudef]; exact ht1) ht2
  set W : ℝ := V ^ (-(D + 1)) with hWdef
  have hW0 : 0 ≤ W := Real.rpow_nonneg hV0.le _
  have hX : ∀ (w : GridSpace (Site l) n Ωs → Site l → ℝ) (hw0 : Measurable[gridPast r.k₀] w)
      (hnw : ∀ ω, l2sq (realVec (w ω)) ≤ 1),
      μ (Ast w ∩ {ω | ∃ j, 0 ≤ j ∧ j ≤ je ∧ j < τ ω ∧
        B₀ * Real.exp (θ * r.t je) < Rq (r.dat ω j) (realVec (w ω))}) ≤ ENNReal.ofReal W :=
    fun w hw0 hnw => by
      have h := hdv w hw0 hnw
      unfold CondFail at h
      rw [← hVdef] at h
      refine h.trans ?_
      calc ENNReal.ofReal W * μ (Ast w) ≤ ENNReal.ofReal W * 1 := by
            gcongr
            exact prob_le_one
        _ = ENNReal.ofReal W := mul_one _
  -- the union
  have hsub : {ω | (∀ j ≤ je, (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        (∀ ξ ∈ ({v ω, v' ω} : Set (Site l → ℝ)),
          Rq (r.dat ω 0) (realVec ξ) ≤ 2 * Real.exp (-(2 * b0 * s)) ∧
          Fq (r.dat ω 0) (realVec ξ) ≤ 16 * Real.exp (-(1.8 * b0 * s))) ∧
        ∃ j ≤ je, Real.exp (-(b0 * s / 5)) <
          ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
            realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖} ⊆
      ((Ast v ∩ {ω | ∃ j, 0 ≤ j ∧ j ≤ je ∧ j < τ ω ∧
          B₀ * Real.exp (θ * r.t je) < Rq (r.dat ω j) (realVec (v ω))}) ∪
        (Ast v' ∩ {ω | ∃ j, 0 ≤ j ∧ j ≤ je ∧ j < τ ω ∧
          B₀ * Real.exp (θ * r.t je) < Rq (r.dat ω j) (realVec (v' ω))})) ∪
      (({ω | Fq (r.dat ω 0) (realVec (v ω)) ≤ H * Bb ^ 2 / 8 ∧
          (∀ j < τ ω, Rq (r.dat ω j) (realVec (v ω)) ≤ Bb) ∧
          ∃ j ≤ τ ω, H * Bb ^ 2 ≤ Fq (r.dat ω j) (realVec (v ω))} ∪
        {ω | Fq (r.dat ω 0) (realVec (v' ω)) ≤ H * Bb ^ 2 / 8 ∧
          (∀ j < τ ω, Rq (r.dat ω j) (realVec (v' ω)) ≤ Bb) ∧
          ∃ j ≤ τ ω, H * Bb ^ 2 ≤ Fq (r.dat ω j) (realVec (v' ω))}) ∪
        {ω | (∀ j < τ ω, (Rq (r.dat ω j) (realVec (v ω)) ≤ Bb ∧
            Fq (r.dat ω j) (realVec (v ω)) ≤ H * Bb ^ 2) ∧
            Rq (r.dat ω j) (realVec (v' ω)) ≤ Bb ∧ Fq (r.dat ω j) (realVec (v' ω)) ≤ H * Bb ^ 2) ∧
          ∃ j ≤ τ ω, 2 * x + Cb * Real.sqrt r.γ * Bb * r.t je <
            ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
              realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖}) := by
    rintro ω ⟨hgood, hst, j, hj, hbig⟩
    have hje1 : 1 ≤ je := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, sub_self, norm_zero] at hbig
      exact absurd hbig (not_lt.2 (Real.exp_pos _).le)
    have hτj : τ ω = je := by
      simp only [hτdef]
      rw [hτN0 ω (fun j hj => hgood j hj.le)]
      exact min_self _
    have hvst := hst (v ω) (Set.mem_insert _ _)
    have hv'st := hst (v' ω) (Set.mem_insert_of_mem _ rfl)
    by_contra hc
    simp only [Set.mem_union, Set.mem_inter_iff, not_or, not_and] at hc
    obtain ⟨⟨hc1, hc2⟩, ⟨hc3, hc4⟩, hc5⟩ := hc
    have hτ0 : 0 < τ ω := by omega
    have hRv : ∀ j < τ ω, Rq (r.dat ω j) (realVec (v ω)) ≤ Bb := fun i hi =>
      not_lt.1 fun h => hc1 ⟨hτ0, hvst⟩
        ⟨i, Nat.zero_le _, hi.le.trans (hτle ω), hi, by rwa [hBθ']⟩
    have hRv' : ∀ j < τ ω, Rq (r.dat ω j) (realVec (v' ω)) ≤ Bb := fun i hi =>
      not_lt.1 fun h => hc2 ⟨hτ0, hv'st⟩
        ⟨i, Nat.zero_le _, hi.le.trans (hτle ω), hi, by rwa [hBθ']⟩
    have hFv : ∀ j ≤ τ ω, Fq (r.dat ω j) (realVec (v ω)) < H * Bb ^ 2 := fun i hi =>
      not_le.1 fun h => hc3 ⟨hvst.2.trans hstH, hRv, i, hi, h⟩
    have hFv' : ∀ j ≤ τ ω, Fq (r.dat ω j) (realVec (v' ω)) < H * Bb ^ 2 := fun i hi =>
      not_le.1 fun h => hc4 ⟨hv'st.2.trans hstH, hRv', i, hi, h⟩
    refine hc5 ⟨fun i hi => ⟨⟨hRv i hi, (hFv i hi.le).le⟩, hRv' i hi, (hFv' i hi.le).le⟩,
      j, hτj ▸ hj, lt_of_le_of_lt ?_ hbig⟩
    rw [← hudef]
    exact hthr
  refine (measure_mono hsub).trans ?_
  have hY := hbw.trans (ENNReal.ofReal_le_ofReal htail)
  have hF1 := hfw v hv
  have hF2 := hfw v' hv'
  rw [← hVdef, ← hWdef] at hF1 hF2
  have hsum : μ (((Ast v ∩ {ω | ∃ j, 0 ≤ j ∧ j ≤ je ∧ j < τ ω ∧
          B₀ * Real.exp (θ * r.t je) < Rq (r.dat ω j) (realVec (v ω))}) ∪
        (Ast v' ∩ {ω | ∃ j, 0 ≤ j ∧ j ≤ je ∧ j < τ ω ∧
          B₀ * Real.exp (θ * r.t je) < Rq (r.dat ω j) (realVec (v' ω))})) ∪
      (({ω | Fq (r.dat ω 0) (realVec (v ω)) ≤ H * Bb ^ 2 / 8 ∧
          (∀ j < τ ω, Rq (r.dat ω j) (realVec (v ω)) ≤ Bb) ∧
          ∃ j ≤ τ ω, H * Bb ^ 2 ≤ Fq (r.dat ω j) (realVec (v ω))} ∪
        {ω | Fq (r.dat ω 0) (realVec (v' ω)) ≤ H * Bb ^ 2 / 8 ∧
          (∀ j < τ ω, Rq (r.dat ω j) (realVec (v' ω)) ≤ Bb) ∧
          ∃ j ≤ τ ω, H * Bb ^ 2 ≤ Fq (r.dat ω j) (realVec (v' ω))}) ∪
        {ω | (∀ j < τ ω, (Rq (r.dat ω j) (realVec (v ω)) ≤ Bb ∧
            Fq (r.dat ω j) (realVec (v ω)) ≤ H * Bb ^ 2) ∧
            Rq (r.dat ω j) (realVec (v' ω)) ≤ Bb ∧ Fq (r.dat ω j) (realVec (v' ω)) ≤ H * Bb ^ 2) ∧
          ∃ j ≤ τ ω, 2 * x + Cb * Real.sqrt r.γ * Bb * r.t je <
            ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
              realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖})) ≤
      (ENNReal.ofReal W + ENNReal.ofReal W) +
        ((ENNReal.ofReal W + ENNReal.ofReal W) + ENNReal.ofReal W) := by
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (measure_union_le _ _).trans (add_le_add (hX v hv fun ω => (hn ω).1)
        (hX v' hv' fun ω => (hn ω).2))
    · exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hF1 hF2)) hY)
  have e5 : (ENNReal.ofReal W + ENNReal.ofReal W) +
      ((ENNReal.ofReal W + ENNReal.ofReal W) + ENNReal.ofReal W) = ENNReal.ofReal (5 * W) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    ring
  have h5 : 5 * W ≤ V ^ (-D) := by
    have e : V ^ (-(D + 1)) = V ^ (-D) * V ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hV0]
      ring_nf
    have h1 : 5 * V ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hV0]
      exact hV5
    have h2 : 0 ≤ V ^ (-D) := Real.rpow_nonneg hV0.le _
    rw [hWdef, e]
    nlinarith
  rw [e5] at hsum
  exact hsum.trans (ENNReal.ofReal_le_ofReal h5)

end Anderson2D.Growth
