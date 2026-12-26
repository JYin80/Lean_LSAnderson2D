module

public import AndersonEdge.Count.TorusTally
public import AndersonEdge.Heat.Count
public import AndersonEdge.Remesh.Pair
public import AndersonEdge.Volume.Test

/-!
# The integrated comparison at two meshes

The mean of the sums over the states and the integrals of the two intensity kernels against a test
of the energy, §69.5 [ss:limit:5].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The number of states in the window -/

/-- The number `e³` is at least `20`. -/
private theorem mean_exp : (20 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [e]
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ _ := by gcongr

/-- The numbers of the comparison size: `w = 1 + |v|`. -/
private theorem mean_numbers {R v : ℝ} (h : Real.exp (3 * (1 + |v|)) ≤ R) :
    20 ≤ R ∧ 2 * (1 + |v|) ≤ R ∧ 2 * (1 + |v|) ^ 2 ≤ R := by
  have h0 := abs_nonneg v
  have h1 : Real.exp 3 ≤ Real.exp (3 * (1 + |v|)) := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 3 * (1 + |v|)) (by positivity)
  refine ⟨mean_exp.trans (h1.trans h), ?_, ?_⟩ <;> nlinarith

/-- The parameters are unchanged when the two meshes are exchanged. -/
private theorem mean_symm {R v h h' : ℝ} {n n' : ℕ} (H : MeshRange R v h h' n n') :
    MeshRange R v h' h n' n :=
  ⟨H.R_ge, H.h_pos', H.h_le', H.h_pos, H.h_le, H.side', H.side⟩

/-- The scaled side is comparable to `R`. -/
private theorem mean_side {R v h h' : ℝ} {n n' : ℕ} (H : MeshRange R v h h' n n') :
    1 ≤ R ∧ R / 2 ≤ n * h ∧ n * h ≤ 2 * R := by
  have h1 := (mean_numbers H.R_ge).1
  have h2 := abs_le.1 H.side
  have h3 := H.h_le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The disorder of the operator is positive. -/
private theorem mean_disorder_pos {h : ℝ} (hh : 0 < h) : 0 < invDisorder h := by
  unfold invDisorder; positivity

/-- The energy with the coordinate of `e` is `e`. -/
private theorem mean_energy_coord {h : ℝ} (hh : 0 < h) (e : ℝ) :
    branchEnergy 1 h (branchCoord 1 h e) = e := by
  unfold branchCoord branchEnergy invDisorder
  field_simp
  ring

/-- The number of states in the window `[v - 1, v + 1]` is a random variable. -/
private theorem mean_count_meas {n : ℕ} [NeZero n] {h : ℝ} (hh : 0 < h) (v : ℝ) :
    AEMeasurable (torusSum (invDisorder h) (branchSet 1 h (Set.Icc (v - 1) (v + 1)))
      (fun _ _ => 1)) (noiseLaw n) :=
  aemeasurable_torusSum (mean_disorder_pos hh)
    ((measurableSet_branchSet_iff (Or.inl rfl) hh _).2 measurableSet_Icc) measurable_const
    fun _ _ _ _ => rfl

/-- The first two moments of the number of states in the window are at most `C R^3`, `C R^6`. -/
private theorem mean_count_moment : ∃ C : ℝ, 0 < C ∧ ∀ (R v h h' : ℝ) (n n' : ℕ) [NeZero n]
    [NeZero n'], MeshRange R v h h' n n' →
      ∫⁻ ω, torusSum (invDisorder h) (branchSet 1 h (Set.Icc (v - 1) (v + 1)))
        (fun _ _ => 1) ω ∂noiseLaw n ≤ ENNReal.ofReal (C * R ^ 3) ∧
      ∫⁻ ω, torusSum (invDisorder h) (branchSet 1 h (Set.Icc (v - 1) (v + 1)))
        (fun _ _ => 1) ω ^ 2 ∂noiseLaw n ≤ ENNReal.ofReal (C * R ^ 6) := by
  obtain ⟨C, hC⟩ := torusSum_moment
  refine ⟨16 * (|C 1| + |C 2| + 1), by positivity, ?_⟩
  intro R v h h' n n' _ _ hR
  obtain ⟨r1, r2, r3⟩ := mean_side hR
  have hh := hR.h_pos
  have hn : 2 * formLen h ≤ n := by
    have h1 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (2 * formLen h : ℝ) * h ≤ n * h := by
      have h3 := (mean_numbers hR.R_ge).1
      have h4 := hR.h_le
      have : (formLen h : ℝ) * h ≤ (1 / h + 1) * h := by gcongr
      have e : (1 / h + 1) * h = 1 + h := by field_simp
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h2 hh
  have hw : 1 + (|v| + 1) ≤ R := by
    have h2 := (mean_numbers hR.R_ge).2.1; linarith [abs_nonneg v]
  have hle : ∀ ω : Site n → ℝ, torusSum (invDisorder h)
      (branchSet 1 h (Set.Icc (v - 1) (v + 1))) (fun _ _ => 1) ω ≤ torusSum (invDisorder h)
      {E | edgeCoord 1 h E ≤ |v| + 1} (fun _ _ => 1) ω := fun ω => by
    refine tsum_le_tsum fun e => iSup_le fun ψ => iSup_le fun he => ?_
    refine le_iSup₂_of_le ψ ⟨?_, he.2⟩ le_rfl
    have h1 := (mem_branchSet_iff (Or.inl rfl) hh _ _).1 he.1
    exact h1.2.trans (by linarith [le_abs_self v])
  have hs : (1 + (|v| + 1)) * (n * h) ^ 2 ≤ 4 * R ^ 3 := by
    calc (1 + (|v| + 1)) * (n * h) ^ 2 ≤ R * (2 * R) ^ 2 := by gcongr
      _ = _ := by ring
  have hs0 : 0 ≤ (1 + (|v| + 1)) * (n * h) ^ 2 := by positivity
  have hmom := fun k => hC 1 h (Or.inl rfl) hh hR.h_le n hn (|v| + 1) (by positivity) k
  constructor
  · have h1 := hmom 1
    simp only [pow_one] at h1
    refine (lintegral_mono hle).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    calc C 1 * ((1 + (|v| + 1)) * (n * h) ^ 2) ≤ |C 1| * (4 * R ^ 3) := by
          refine mul_le_mul (le_abs_self _) hs hs0 (abs_nonneg _)
      _ ≤ _ := by
          have : 0 ≤ R ^ 3 := by positivity
          nlinarith [abs_nonneg (C 1), abs_nonneg (C 2), mul_nonneg (abs_nonneg (C 1)) this,
            mul_nonneg (abs_nonneg (C 2)) this]
  · have h1 := hmom 2
    refine (lintegral_mono fun ω => by gcongr; exact hle ω).trans
      (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    calc C 2 * ((1 + (|v| + 1)) * (n * h) ^ 2) ^ 2 ≤ |C 2| * (4 * R ^ 3) ^ 2 := by
          refine mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)
      _ ≤ _ := by
          have : 0 ≤ R ^ 6 := by positivity
          have e : (4 * R ^ 3) ^ 2 = 16 * R ^ 6 := by ring
          rw [e]
          nlinarith [abs_nonneg (C 1), abs_nonneg (C 2), mul_nonneg (abs_nonneg (C 1)) this,
            mul_nonneg (abs_nonneg (C 2)) this]

/-- The sum of the tests is at most `Λ` times the number of states in the window. -/
private theorem mean_sum_le {n : ℕ} [NeZero n] {h v Λ : ℝ} (hh : 0 < h) {z : ℝ → ℝ}
    (hz : IsScaledTest v Λ z) {G : Curve → ℝ} (hG : IsBLTest G) (ω : Site n → ℝ) :
    torusSum (invDisorder h) Set.univ (testWeight h z G) ω ≤
      ENNReal.ofReal Λ * torusSum (invDisorder h) (branchSet 1 h (Set.Icc (v - 1) (v + 1)))
        (fun _ _ => 1) ω := by
  rw [torusSum, torusSum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => iSup_le fun ψ => iSup_le fun he => ?_
  by_cases hv : 1 < |branchCoord 1 h e - v|
  · rw [testWeight, hz.supp _ hv, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  have hv' := abs_le.1 (not_lt.1 hv)
  have hmem : e ∈ branchSet 1 h (Set.Icc (v - 1) (v + 1)) :=
    ⟨branchCoord 1 h e, ⟨by linarith, by linarith⟩, mean_energy_coord hh e⟩
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le ψ ⟨hmem, he.2⟩ le_rfl) _)
  rw [testWeight]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hz.bound _))) ?_
  exact ENNReal.ofReal_le_one.2 ((le_abs_self _).trans (hG.bound _))

/-! ### The tests -/

/-- An energy test is continuous. -/
private theorem mean_energy_cont {v Λ : ℝ} {z : ℝ → ℝ} (hz : IsScaledTest v Λ z) :
    Continuous z := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hz.bound 0)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun u w => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]; exact hz.lip u w

/-- The sum of the tests over the states is a random variable. -/
private theorem mean_sum_meas {n : ℕ} [NeZero n] {h v Λ : ℝ} (hh : 0 < h) {z : ℝ → ℝ}
    (hz : IsScaledTest v Λ z) {G : Curve → ℝ} (hG : IsBLTest G) :
    AEMeasurable (torusSum (invDisorder h) Set.univ (testWeight (l := n) h z G)) (noiseLaw n) := by
  refine aemeasurable_torusSum (mean_disorder_pos hh) MeasurableSet.univ ?_ fun e ψ c hc => ?_
  · have h1 : Measurable fun p : ℝ × (Site n → ℂ) => G (torusCurve h p.2) :=
      hG.lip.continuous.measurable.comp ((measurable_torusCurve hh).comp measurable_snd)
    have h2 : Measurable fun p : ℝ × (Site n → ℂ) => z (branchCoord 1 h p.1) := by
      refine (mean_energy_cont hz).measurable.comp ?_
      unfold branchCoord; fun_prop
    exact h2.ennreal_ofReal.mul h1.ennreal_ofReal
  · rw [testWeight, testWeight]
    rw [torusCurve_congr h (φ := ψ) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]]

/-- The elementary inequality in place of the Cauchy-Schwarz inequality. -/
private theorem mean_amgm (t : ℝ≥0∞) {x : ℝ} (hx : 0 < x) : t ≤ ENNReal.ofReal x * t ^ 2 +
    ENNReal.ofReal x⁻¹ := by
  induction t using ENNReal.recTopCoe with
  | top => rw [ENNReal.top_pow (by norm_num), ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne',
      top_add]
  | coe t =>
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow t.coe_nonneg, ← ENNReal.ofReal_mul hx.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (x * t - 1) ^ 2 / x := by positivity
    have e : (x * (t : ℝ) - 1) ^ 2 / x = x * t ^ 2 - 2 * t + x⁻¹ := by field_simp; ring
    rw [e] at h1
    have h0 : (0 : ℝ) ≤ t := t.coe_nonneg
    linarith

/-- The integral of a function of the image under a map that preserves the measures. -/
private theorem mean_pull {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν) {f : β → ℝ≥0∞}
    (hf : AEMeasurable f ν) : ∫⁻ x, f (φ x) ∂μ = ∫⁻ y, f y ∂ν := by
  conv_rhs => rw [← h.map_eq]
  rw [lintegral_map' (h.map_eq.symm ▸ hf) h.measurable.aemeasurable]

/-- The mean of the sum over the states at the first mesh, per unit scaled area, is at most the one
at the second mesh plus `C R^{-B}`, for nonnegative tests. The failures of the good event cost the
second moment of the count, §69.5 [ss:limit:5]. -/
theorem remesh_mean (B : ℝ) : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (R v h h' : ℝ) (n n' : ℕ) [NeZero n]
    [NeZero n'], MeshRange R v h h' n n' → h ≤ R ^ (-A) → h' ≤ R ^ (-A) → ∀ (Λ : ℝ) (z : ℝ → ℝ),
      IsScaledTest v Λ z → (∀ u, 0 ≤ z u) → ∀ G : Curve → ℝ, IsBLTest G → (∀ F, 0 ≤ G F) →
        ENNReal.ofReal ((n * h) ^ 2)⁻¹ * ∫⁻ ω, torusSum (invDisorder h) Set.univ
            (testWeight h z G) ω ∂noiseLaw n ≤
          ENNReal.ofReal ((n' * h') ^ 2)⁻¹ * ∫⁻ ω, torusSum (invDisorder h') Set.univ
            (testWeight h' z G) ω ∂noiseLaw n' + ENNReal.ofReal (C * Λ * R ^ (-B)) := by
  set D := max B 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  obtain ⟨Cw, hCw, hcount⟩ := mean_count_moment
  obtain ⟨a, K, ha, hK, hgood⟩ := meshGood_prob (2 * D + 6)
  set H := max (a + 2) (D + 3) with hH
  have hHa : a + 2 ≤ H := le_max_left _ _
  have hHD : D + 3 ≤ H := le_max_right _ _
  obtain ⟨A₁, Cg, hA₁, hCg, hgood⟩ := hgood H (by linarith)
  set A := max A₁ (2 * (D + 3) + K) with hA
  have hAp : 0 < A := lt_max_of_lt_left hA₁
  refine ⟨A, 75 * Cw + Cg, hAp, by positivity, ?_⟩
  intro R v h h' n n' _ _ hR hhA hhA' Λ z hz hz0 G hG hG0
  obtain ⟨r20, -, -⟩ := mean_numbers hR.R_ge
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hh := hR.h_pos
  have hh' := hR.h_pos'
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hz.bound 0)
  have hAA : R ^ (-A) ≤ R ^ (-A₁) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [le_max_left A₁ (2 * (D + 3) + K)])
  obtain ⟨k, S, c, c', hS, hc, hc', hP⟩ := hgood R v h h' n n' hR (hhA.trans hAA) (hhA'.trans hAA)
  set P := stdGauss (Fin k) with hPd
  have hp := meshField_measurePreserving hS hc
  have hp' := meshField_measurePreserving hS hc'
  set T := torusSum (invDisorder h) Set.univ (testWeight (l := n) h z G) with hT
  set T' := torusSum (invDisorder h') Set.univ (testWeight (l := n') h' z G) with hT'
  have hTm : AEMeasurable T (noiseLaw n) := mean_sum_meas hh hz hG
  have hTm' : AEMeasurable T' (noiseLaw n') := mean_sum_meas hh' hz hG
  set N := torusSum (l := n) (invDisorder h) (branchSet 1 h (Set.Icc (v - 1) (v + 1)))
    (fun _ _ => 1) with hN
  have hNm : AEMeasurable N (noiseLaw n) := mean_count_meas hh v
  obtain ⟨n1, n2⟩ := hcount R v h h' n n' hR
  obtain ⟨n1', -⟩ := hcount R v h' h n' n (mean_symm hR)
  set bad := {g | ¬(MeshGood S c c' h h' R H a K g ∧ MeshGood S c' c h' h R H a K g)} with hbad
  set bad' := toMeasurable P bad with hbad'
  have hbm : MeasurableSet bad' := measurableSet_toMeasurable _ _
  set δ := 2 * R ^ (-H) + 4 * R ^ (K / 2) * Real.sqrt ((h + h') / R) with hδ
  set x := R ^ (-(D + 6)) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hR0 _
  have hδ0 : 0 ≤ δ := by
    have := Real.rpow_pos_of_pos hR0 (K / 2)
    have := Real.rpow_pos_of_pos hR0 (-H)
    positivity
  -- the pointwise inequality
  have hpt : ∀ g, T (meshField S c g) ≤ T' (meshField S c' g) +
      (ENNReal.ofReal (Λ * δ) * N (meshField S c g) + ENNReal.ofReal Λ *
        (ENNReal.ofReal x * N (meshField S c g) ^ 2 +
          bad'.indicator (fun _ => ENNReal.ofReal x⁻¹) g)) := by
    intro g
    by_cases hg : g ∈ bad
    · refine (mean_sum_le hh hz hG _).trans (le_trans ?_ le_add_self)
      refine le_trans (mul_le_mul_right ?_ _) le_add_self
      rw [Set.indicator_of_mem (subset_toMeasurable _ _ hg)]
      exact mean_amgm _ hx0
    · have hg' := not_not.1 hg
      refine (meshGood_sum hR ha hHa hS hc hc' hg'.1 hz hz0 hG hG0).trans ?_
      exact add_le_add le_rfl le_self_add
  -- the integral on the common space
  have hN' : AEMeasurable (fun g => N (meshField S c g)) P :=
    hNm.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  have hT'c : AEMeasurable (fun g => T' (meshField S c' g)) P :=
    hTm'.comp_quasiMeasurePreserving hp'.quasiMeasurePreserving
  have hmain : ∫⁻ ω, T ω ∂noiseLaw n ≤ ∫⁻ ω, T' ω ∂noiseLaw n' +
      ENNReal.ofReal (Λ * ((δ * (Cw * R ^ 3) + x * (Cw * R ^ 6)) +
        x⁻¹ * (Cg * R ^ (-(2 * D + 6))))) := by
    rw [← mean_pull hp hTm, ← mean_pull hp' hTm']
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left' hT'c]
    refine add_le_add le_rfl ?_
    rw [lintegral_add_left' (hN'.const_mul _), lintegral_const_mul'' _ hN',
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' ((hN'.pow_const _).const_mul _),
      lintegral_const_mul'' _ (hN'.pow_const _), lintegral_indicator_const hbm,
      mean_pull hp hNm, mean_pull (f := fun y => N y ^ 2) hp
        (hNm.pow_const _), hbad', measure_toMeasurable]
    have e0 : 0 ≤ R ^ (-(2 * D + 6)) := (Real.rpow_pos_of_pos hR0 _).le
    calc _ ≤ ENNReal.ofReal (Λ * δ) * ENNReal.ofReal (Cw * R ^ 3) + ENNReal.ofReal Λ *
          (ENNReal.ofReal x * ENNReal.ofReal (Cw * R ^ 6) + ENNReal.ofReal x⁻¹ *
            ENNReal.ofReal (Cg * R ^ (-(2 * D + 6)))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul hΛ, ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; ring
  -- the exponents
  set β := R ^ (-D) with hβ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hR0 _
  have p3 : R ^ (-(D + 3)) * R ^ 3 = β := by
    rw [hβ, ← Real.rpow_natCast, ← Real.rpow_add hR0]; congr 1; push_cast; ring
  have p6 : x * R ^ 6 = β := by
    rw [hβ, hx, ← Real.rpow_natCast, ← Real.rpow_add hR0]; congr 1; push_cast; ring
  have p7 : x⁻¹ * R ^ (-(2 * D + 6)) = β := by
    rw [hβ, hx, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0]; congr 1; ring
  have hhh : h + h' ≤ 2 * R ^ (-A) := by linarith
  have q1 : R ^ (-H) ≤ R ^ (-(D + 3)) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have q2 : R ^ (K / 2) * Real.sqrt ((h + h') / R) ≤ 2 * R ^ (-(D + 3)) := by
    have e1 : (h + h') / R ≤ 2 ^ 2 * R ^ (-(2 * (D + 3) + K)) := by
      rw [div_le_iff₀ hR0]
      have : R ^ (-A) ≤ R ^ (-(2 * (D + 3) + K)) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [le_max_right A₁ (2 * (D + 3) + K)])
      have h0 := Real.rpow_pos_of_pos hR0 (-(2 * (D + 3) + K))
      nlinarith
    have e2 : Real.sqrt (R ^ (-(2 * (D + 3) + K))) = R ^ (-(D + 3) - K / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR0.le]; congr 1; ring
    calc R ^ (K / 2) * Real.sqrt ((h + h') / R)
        ≤ R ^ (K / 2) * (2 * R ^ (-(D + 3) - K / 2)) := by
          gcongr
          refine (Real.sqrt_le_sqrt e1).trans (le_of_eq ?_)
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), e2]
      _ = _ := by
          rw [mul_left_comm, ← Real.rpow_add hR0]; congr 2; ring
  have q3 : δ * R ^ 3 ≤ 10 * β := by
    have h3 : 0 < R ^ 3 := by positivity
    calc δ * R ^ 3 ≤ (2 * R ^ (-(D + 3)) + 4 * (2 * R ^ (-(D + 3)))) * R ^ 3 := by
          gcongr
          rw [hδ, mul_assoc 4]; gcongr
      _ = _ := by rw [← p3]; ring
  have q4 : h + h' ≤ 2 * β := by
    refine hhh.trans ?_
    have : R ^ (-A) ≤ β :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [le_max_right A₁ (2 * (D + 3) + K)])
    linarith
  have q5 : R ^ (-D) ≤ R ^ (-B) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [le_max_left B 0])
  -- the factor of the area
  have s1 := (mean_side hR).2.1
  have hr2 : ((n * h) ^ 2)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ n * h := by linarith
    nlinarith
  have hr2' : 0 ≤ ((n * h) ^ 2)⁻¹ := by positivity
  have hT'I : ∫⁻ ω, T' ω ∂noiseLaw n' ≤ ENNReal.ofReal (Λ * (Cw * R ^ 3)) := by
    refine (lintegral_mono fun ω => mean_sum_le hh' hz hG ω).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hΛ]
    gcongr
  have harea : ENNReal.ofReal ((n * h) ^ 2)⁻¹ ≤ ENNReal.ofReal ((n' * h') ^ 2)⁻¹ +
      ENNReal.ofReal (32 * (h + h') / R ^ 3) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (le_abs_self _).trans (remesh_area hh hh' (by linarith [hR.h_le])
      (by linarith [hR.h_le']) hR.side hR.side')
    linarith
  calc ENNReal.ofReal ((n * h) ^ 2)⁻¹ * ∫⁻ ω, T ω ∂noiseLaw n
      ≤ ENNReal.ofReal ((n * h) ^ 2)⁻¹ * ∫⁻ ω, T' ω ∂noiseLaw n' + 1 *
        ENNReal.ofReal (Λ * ((δ * (Cw * R ^ 3) + x * (Cw * R ^ 6)) +
          x⁻¹ * (Cg * R ^ (-(2 * D + 6))))) := by
        refine (mul_le_mul_right hmain _).trans ?_
        rw [mul_add]
        gcongr
        exact ENNReal.ofReal_le_one.2 hr2
    _ ≤ (ENNReal.ofReal ((n' * h') ^ 2)⁻¹ * ∫⁻ ω, T' ω ∂noiseLaw n' +
        ENNReal.ofReal (32 * (h + h') / R ^ 3) * ENNReal.ofReal (Λ * (Cw * R ^ 3))) + 1 *
        ENNReal.ofReal (Λ * ((δ * (Cw * R ^ 3) + x * (Cw * R ^ 6)) +
          x⁻¹ * (Cg * R ^ (-(2 * D + 6))))) := by
        gcongr
        refine (mul_le_mul_left harea _).trans ?_
        rw [add_mul]
        gcongr
    _ ≤ _ := by
        rw [add_assoc, one_mul]
        refine add_le_add le_rfl ?_
        have e0 : 0 ≤ R ^ (-(2 * D + 6)) := (Real.rpow_pos_of_pos hR0 _).le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have u1 : 32 * (h + h') / R ^ 3 * (Λ * (Cw * R ^ 3)) = 32 * (h + h') * (Λ * Cw) := by
          field_simp
        have u2 : Λ * ((δ * (Cw * R ^ 3) + x * (Cw * R ^ 6)) +
            x⁻¹ * (Cg * R ^ (-(2 * D + 6)))) = Λ * (Cw * (δ * R ^ 3) + Cw * (x * R ^ 6) +
              Cg * (x⁻¹ * R ^ (-(2 * D + 6)))) := by ring
        rw [u1, u2, p6, p7]
        calc 32 * (h + h') * (Λ * Cw) + Λ * (Cw * (δ * R ^ 3) + Cw * β + Cg * β)
            ≤ 32 * (2 * β) * (Λ * Cw) + Λ * (Cw * (10 * β) + Cw * β + Cg * β) := by gcongr
          _ = (75 * Cw + Cg) * Λ * β := by ring
          _ ≤ _ := by
            gcongr

/-! ### Tests with signs -/

/-- A test of the curve is integrable for a finite measure. -/
private theorem mean_test_integrable {G : Curve → ℝ} (hG : IsBLTest G) (μ : Measure Curve)
    [IsFiniteMeasure μ] : Integrable G μ :=
  Integrable.of_bound hG.lip.continuous.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun F => hG.bound F)

/-- An energy test times a continuous function is integrable. -/
private theorem mean_energy_integrable {v Λ : ℝ} {z : ℝ → ℝ} (hz : IsScaledTest v Λ z) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable fun u => z u * f u := by
  refine ((mean_energy_cont hz).mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := v - 1) (b := v + 1)) fun u hu => ?_)
  have : 1 < |u - v| := by
    by_contra h
    have := abs_le.1 (not_lt.1 h)
    exact hu ⟨by linarith, by linarith⟩
  rw [Pi.mul_apply, hz.supp u this, zero_mul]

/-- The integral of the kernel (69.4) [disp:limit:4] against nonnegative tests is the mean of the
sum of the tests over the states, per unit scaled area. -/
private theorem mean_value {n : ℕ} [NeZero n]
    {h v Λ : ℝ} (hh : 0 < h) {z : ℝ → ℝ} (hz : IsScaledTest v Λ z) (hz0 : ∀ u, 0 ≤ z u)
    {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) :
    ENNReal.ofReal (∫ u, z u * curveMean 1 h n G u) = ENNReal.ofReal ((n * h) ^ 2)⁻¹ *
      ∫⁻ ω, torusSum (invDisorder h) Set.univ (testWeight h z G) ω ∂noiseLaw n := by
  have hc : Continuous (curveMean 1 h n G) := (curveMean_smooth (Or.inl rfl) hh hG).continuous
  have hc0 : ∀ u, 0 ≤ curveMean 1 h n G u := fun u => integral_nonneg hG0
  rw [ofReal_integral_eq_lintegral_ofReal (mean_energy_integrable hz hc)
    (ae_of_all _ fun u => mul_nonneg (hz0 u) (hc0 u))]
  have h1 := lintegral_kernelNu_test (l := n) (sg := 1) (Or.inl rfl) hh
    (z := fun u => ENNReal.ofReal (z u)) (mean_energy_cont hz).measurable.ennreal_ofReal
    (g := fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ)))
    (isMark_curve hh hG.lip.continuous.measurable.ennreal_ofReal)
  refine Eq.trans (lintegral_congr fun u => ?_) h1
  obtain ⟨hf, hv⟩ := curveKernel_spec (l := n) 1 hh u
  rw [ENNReal.ofReal_mul (hz0 u), curveMean,
    ofReal_integral_eq_lintegral_ofReal (mean_test_integrable hG _) (ae_of_all _ hG0),
    hv _ hG.lip.continuous.measurable.ennreal_ofReal]

/-- The positive part of a test of the curve is a test. -/
private theorem mean_test_pos {G : Curve → ℝ} (hG : IsBLTest G) :
    IsBLTest fun F => max (G F) 0 :=
  ⟨fun F => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hG.bound F)) zero_le_one, hG.lip.max_const 0⟩

/-- The negative of a test of the curve is a test. -/
private theorem mean_test_neg {G : Curve → ℝ} (hG : IsBLTest G) :
    IsBLTest fun F => - G F :=
  ⟨fun F => by rw [abs_neg]; exact hG.bound F, hG.lip.neg⟩

/-- The positive part of an energy test is an energy test with the same bound. -/
private theorem mean_energy_pos {v Λ : ℝ} {z : ℝ → ℝ} (hz : IsScaledTest v Λ z) :
    IsScaledTest v Λ fun u => max (z u) 0 := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hz.bound 0)
  refine ⟨fun u => ?_, fun u w => (abs_max_sub_max_le_abs _ _ _).trans (hz.lip u w), fun u hu => ?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hz.bound u)) hΛ
  · rw [hz.supp u hu, max_self]

/-- The negative of an energy test is an energy test with the same bound. -/
private theorem mean_energy_neg {v Λ : ℝ} {z : ℝ → ℝ} (hz : IsScaledTest v Λ z) :
    IsScaledTest v Λ fun u => - z u := by
  refine ⟨fun u => by rw [abs_neg]; exact hz.bound u, fun u w => ?_, fun u hu => ?_⟩
  · rw [← abs_neg]; convert hz.lip u w using 2; ring
  · rw [hz.supp u hu, neg_zero]

/-- The integral of a test of the curve is the difference of those of its two parts. -/
private theorem mean_split {n : ℕ} [NeZero n] {h : ℝ} (hh : 0 < h)
    {G : Curve → ℝ} (hG : IsBLTest G) (u : ℝ) : curveMean 1 h n G u =
      curveMean 1 h n (fun F => max (G F) 0) u - curveMean 1 h n (fun F => max (- G F) 0) u := by
  obtain ⟨hf, -⟩ := curveKernel_spec (l := n) 1 hh u
  rw [curveMean, curveMean, curveMean, ← integral_sub (mean_test_integrable (mean_test_pos hG) _)
    (mean_test_integrable (mean_test_pos (mean_test_neg hG)) _)]
  exact integral_congr_ae (ae_of_all _ fun F => (max_zero_sub_eq_self (G F)).symm)

/-- **The integrated estimate of §69.5 [ss:limit:5]**: against an energy test in `[v - 1, v + 1]`
the kernels of the two periods at the meshes `h`, `h'` differ by any fixed power of `R⁻¹`, uniformly
in the test of the curve. -/
theorem remesh_integrated (B : ℝ) : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (R v h h' : ℝ) (n n' : ℕ)
    [NeZero n] [NeZero n'], MeshRange R v h h' n n' → h ≤ R ^ (-A) → h' ≤ R ^ (-A) →
      ∀ (Λ : ℝ) (z : ℝ → ℝ), IsScaledTest v Λ z → ∀ G : Curve → ℝ, IsBLTest G →
        |(∫ u, z u * curveMean 1 h n G u) - ∫ u, z u * curveMean 1 h' n' G u| ≤
          C * Λ * R ^ (-B) := by
  obtain ⟨A, C, hA, hC, H⟩ := remesh_mean B
  refine ⟨A, 4 * C, hA, by positivity, ?_⟩
  intro R v h h' n n' _ _ hR hhA hhA' Λ z hz G hG
  have hh := hR.h_pos
  have hh' := hR.h_pos'
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hz.bound 0)
  have hR0 : 0 < R := by linarith [(mean_numbers hR.R_ge).1]
  have hε : 0 ≤ C * Λ * R ^ (-B) := by
    have := Real.rpow_pos_of_pos hR0 (-B); positivity
  -- nonnegative tests
  have base : ∀ {z : ℝ → ℝ} {G : Curve → ℝ}, IsScaledTest v Λ z → (∀ u, 0 ≤ z u) → IsBLTest G →
      (∀ F, 0 ≤ G F) → |(∫ u, z u * curveMean 1 h n G u) - ∫ u, z u * curveMean 1 h' n' G u| ≤
        C * Λ * R ^ (-B) := by
    intro z G hz hz0 hG hG0
    have e1 := mean_value (n := n) hh hz hz0 hG hG0
    have e2 := mean_value (n := n') hh' hz hz0 hG hG0
    have p1 : 0 ≤ ∫ u, z u * curveMean 1 h n G u :=
      integral_nonneg fun u => mul_nonneg (hz0 u) (integral_nonneg hG0)
    have p2 : 0 ≤ ∫ u, z u * curveMean 1 h' n' G u :=
      integral_nonneg fun u => mul_nonneg (hz0 u) (integral_nonneg hG0)
    have k1 := H R v h h' n n' hR hhA hhA' Λ z hz hz0 G hG hG0
    have k2 := H R v h' h n' n (mean_symm hR) hhA' hhA Λ z hz hz0 G hG hG0
    rw [← e1, ← e2, ← ENNReal.ofReal_add p2 hε, ENNReal.ofReal_le_ofReal_iff (by linarith)] at k1
    rw [← e1, ← e2, ← ENNReal.ofReal_add p1 hε, ENNReal.ofReal_le_ofReal_iff (by linarith)] at k2
    rw [abs_le]; constructor <;> linarith
  have hc : ∀ {G : Curve → ℝ}, IsBLTest G → Continuous (curveMean 1 h n G) :=
    fun hG => (curveMean_smooth (Or.inl rfl) hh hG).continuous
  have hc' : ∀ {G : Curve → ℝ}, IsBLTest G → Continuous (curveMean 1 h' n' G) :=
    fun hG => (curveMean_smooth (Or.inl rfl) hh' hG).continuous
  -- nonnegative energy test
  have step : ∀ {z : ℝ → ℝ}, IsScaledTest v Λ z → (∀ u, 0 ≤ z u) →
      |(∫ u, z u * curveMean 1 h n G u) - ∫ u, z u * curveMean 1 h' n' G u| ≤
        2 * (C * Λ * R ^ (-B)) := by
    intro z hz hz0
    have gp := mean_test_pos hG
    have gn := mean_test_pos (mean_test_neg hG)
    have k1 := abs_le.1 (base hz hz0 gp fun F => le_max_right _ _)
    have k2 := abs_le.1 (base hz hz0 gn fun F => le_max_right _ _)
    simp only [mean_split hh hG, mean_split hh' hG, mul_sub]
    rw [integral_sub (mean_energy_integrable hz (hc gp)) (mean_energy_integrable hz (hc gn)),
      integral_sub (mean_energy_integrable hz (hc' gp)) (mean_energy_integrable hz (hc' gn)),
      abs_le]
    constructor <;> linarith
  have zp := mean_energy_pos hz
  have zn := mean_energy_pos (mean_energy_neg hz)
  have k1 := abs_le.1 (step zp fun u => le_max_right _ _)
  have k2 := abs_le.1 (step zn fun u => le_max_right _ _)
  have hs : ∀ f : ℝ → ℝ, Continuous f → ∫ u, z u * f u =
      (∫ u, max (z u) 0 * f u) - ∫ u, max (- z u) 0 * f u := fun f hf => by
    rw [← integral_sub (mean_energy_integrable zp hf) (mean_energy_integrable zn hf)]
    exact integral_congr_ae (ae_of_all _ fun u => by
      simp only [← sub_mul, max_zero_sub_eq_self])
  rw [hs _ (hc hG), hs _ (hc' hG), abs_le]
  constructor <;> linarith

end AndersonEdge
