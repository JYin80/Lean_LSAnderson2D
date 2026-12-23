module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.PathWarm.ZeroRoot
public import Anderson2D.Free.Kernel
public import Anderson2D.Free.Central

/-!
# The shells of the free multipliers near zero energy

On `𝔪^{−.003}/4 ≤ |E| ≤ e₀` the first two bounds of (19.3) [ts:freq] hold at every trial size
`𝔪^{1/3} ≤ 𝔪′ ≤ 𝔪`, and the rest of (19.3) at `𝔪`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol

noncomputable section

namespace Anderson2D.PathWarm

open scoped Real
open Filter Topology

/-! ### The resolvent symbol and the three Parseval forms -/

/-- The symbol `e` is `4`-Lipschitz for the sup metric. -/
private lemma zg_symbol_lipschitz (p q : ℝ × ℝ) : |symbol p - symbol q| ≤ 4 * dist p q := by
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have c1 := abs_le.mp ((Real.abs_cos_sub_cos_le p.1 q.1).trans h1)
  have c2 := abs_le.mp ((Real.abs_cos_sub_cos_le p.2 q.2).trans h2)
  rw [abs_le]
  unfold symbol
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

/-- `d − z ≠ 0` for real `d` and `Im z > 0`. -/
private lemma zg_sub_ne (z : ℂ) (hz : 0 < z.im) (d : ℝ) : (d : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  exact hz.ne' this

/-- `Im (d − z)⁻¹ = Im z · |(d − z)⁻¹|²` for real `d`. -/
private lemma zg_inv_im (d : ℝ) (z : ℂ) :
    (((d : ℂ) - z)⁻¹).im = z.im * Complex.normSq (((d : ℂ) - z)⁻¹) := by
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
    div_eq_mul_inv]

/-- `|(d − z)⁻¹|² = ((d − α)² + η²)⁻¹` for `z = α + iη` and real `d`. -/
private lemma zg_normSq_inv (d : ℝ) (z : ℂ) :
    Complex.normSq (((d : ℂ) - z)⁻¹) = ((d - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_apply]
  simp [sq]

/-- At a root of the free equation `γ⟨|(e − z)⁻¹|²⟩_L = 1`, `z = E + γm`. -/
private lemma zg_normalization {L : ℕ} [NeZero L] {E γ : ℝ} (hγ : 0 < γ) {m : ℂ}
    (h : FreeRoot L E γ m) :
    γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - ((E : ℂ) + γ * m))⁻¹)) = 1 := by
  obtain ⟨hη, hm⟩ := h
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hmpos : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hsum : freeGreenAvg L ((E : ℂ) + γ * m) = ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∑ k : Site L, ((dispersion L k : ℂ) - ((E : ℂ) + γ * m))⁻¹ := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc]; rfl
  have h2 := congrArg Complex.im (hm.trans hsum)
  rw [Complex.im_ofReal_mul, Complex.im_sum,
    Finset.sum_congr rfl fun k _ => zg_inv_im (dispersion L k) ((E : ℂ) + γ * m),
    ← Finset.mul_sum, mul_left_comm, hzim] at h2
  refine mul_left_cancel₀ hmpos.ne' ?_
  linear_combination (-1 : ℝ) * h2

/-- `Re P̂₀(ξ) = γ⟨Re (r \bar{r(· + ξ)})⟩_L` with `r = (e − z)⁻¹`. -/
private lemma zg_freePhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
    (freePhat L γ z ξ).re = γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + ξ) : ℂ) - z)⁻¹)).re) := by
  have h : freePhat L γ z ξ = (γ : ℂ) * ((((((L : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) * ∑ k : Site L,
      ((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + ξ) : ℂ) - z)⁻¹)) := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc]
    simp only [starRingEnd_apply]
    rw [← sum_freeKernel_normSq_phase, freePhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
  rw [h, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- `Re Q̂₀(ξ) = γ⟨Re (r r(· + ξ))⟩_L` with `r = (e − z)⁻¹`. -/
private lemma zg_freeQhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
    (freeQhat L γ z ξ).re = γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹).re) := by
  have h : freeQhat L γ z ξ = (γ : ℂ) * ((((((L : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) * ∑ k : Site L,
      ((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹) := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc, ← sum_freeKernel_sq_phase, freeQhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc]
  rw [h, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- The three Parseval forms of the proof of Lemma 3 [fr:gap], for a function `r` on the grid with
`γ⟨|r|²⟩_L = 1`. -/
private lemma zg_parseval {L : ℕ} [NeZero L] (r : Site L → ℂ) {γ : ℝ}
    (hr : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k)) = 1) (ξ : Site L) :
    1 - γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) =
        γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r (k + ξ) - r k)) ∧
    1 + γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) =
        γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k + r (k + ξ))) ∧
    1 - γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * r (k + ξ)).re) =
        γ / 2 *
          (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k - (starRingEnd ℂ) (r (k + ξ)))) := by
  have hshift : ∑ k, Complex.normSq (r (k + ξ)) = ∑ k, Complex.normSq (r k) :=
    Fintype.sum_equiv (Equiv.addRight ξ) _ _ fun k => by rw [Equiv.coe_addRight]
  have h1 : ∑ k, Complex.normSq (r (k + ξ) - r k) = 2 * (∑ k, Complex.normSq (r k)) -
      2 * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
    have hk : ∀ k, Complex.normSq (r (k + ξ) - r k) = Complex.normSq (r (k + ξ)) +
        Complex.normSq (r k) - 2 * (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
      intro k
      have h : (r (k + ξ) * (starRingEnd ℂ) (r k)).re =
          (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [Complex.normSq_sub, h]
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  have h2 : ∑ k, Complex.normSq (r k + r (k + ξ)) = 2 * (∑ k, Complex.normSq (r k)) +
      2 * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
    simp only [Complex.normSq_add, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  have h3 : ∑ k, Complex.normSq (r k - (starRingEnd ℂ) (r (k + ξ))) =
      2 * (∑ k, Complex.normSq (r k)) - 2 * ∑ k, (r k * r (k + ξ)).re := by
    simp only [Complex.normSq_sub, Complex.normSq_conj, Complex.conj_conj,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; linear_combination (-1 : ℝ) * hr
  · rw [h2]; linear_combination (-1 : ℝ) * hr
  · rw [h3]; linear_combination (-1 : ℝ) * hr

/-! ### The density and the grid error -/

/-- The density of the symbol is nonnegative. -/
private lemma zg_dos_nonneg (s : ℝ) : 0 ≤ dos s := by
  unfold dos
  split_ifs with h
  · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith [h.2]) ?_)
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith [h.1]) ht.1
    positivity
  · exact le_rfl

/-- The density of the symbol is integrable on `[−4, 4]`. -/
private lemma zg_dos_integrable : IntervalIntegrable dos MeasureTheory.volume (-4) 4 := by
  have h := torusAvg_comp_symbol (fun _ => 1) continuous_const
  have h1 : torusAvg (fun _ : ℝ × ℝ => (1 : ℂ)) = 1 := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [torusAvg, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  simp only [mul_one] at h
  rw [h1] at h
  have hc : IntervalIntegrable (fun s => (dos s : ℂ)) MeasureTheory.volume (-4) 4 := by
    by_contra hc
    rw [intervalIntegral.integral_undef hc] at h
    exact one_ne_zero h
  rw [intervalIntegrable_iff] at hc ⊢
  exact MeasureTheory.Integrable.re hc

/-- The grid average of a real function, as a complex number. -/
private lemma zg_gridAvg_ofReal (L : ℕ) [NeZero L] (G : ℝ × ℝ → ℝ) :
    gridAvg L (fun p => (G p : ℂ)) =
      ((((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, G (freq L k.1, freq L k.2) : ℝ) : ℂ) := by
  unfold gridAvg; push_cast; ring

/-- The torus integral of a real function, as a complex number. -/
private lemma zg_torusAvg_ofReal (G : ℝ × ℝ → ℝ) :
    torusAvg (fun p => (G p : ℂ)) =
      ((((2 * π) ^ 2)⁻¹ * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, G (p₁, p₂) :
        ℝ) : ℂ) := by
  unfold torusAvg
  simp only [intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- Grid error of a real Lipschitz function with torus integral `A`. -/
private lemma zg_grid_error (L : ℕ) [NeZero L] (G : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hG : ∀ p q, |G p - G q| ≤ K * dist p q) (A : ℝ)
    (hA : torusAvg (fun p => (G p : ℂ)) = (A : ℂ)) :
    |((L : ℝ) ^ 2)⁻¹ * (∑ k : Site L, G (freq L k.1, freq L k.2)) - A| ≤ 2 * π / L * K := by
  have hlip : LipschitzWith K.toNNReal (fun p => (G p : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ hK, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hG p q
  have h := gridAvg_sub_torusAvg_le (L := L) _ _ hlip
  rwa [zg_gridAvg_ofReal, hA, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.coe_toNNReal _ hK] at h

/-- The grid mean of `(Im r)²`: if `ρ ≥ h/(4π²)` on `0 < |s| ≤ |α| + η`, then
`⟨(Im r)²⟩_L ≥ (ηh/(8π²) − 8π/(Lη))/(4η²)`. -/
private lemma zg_imSq_avg (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (h : ℝ)
    (hα : |z.re| + z.im ≤ 2)
    (hdos : ∀ s : ℝ, s ≠ 0 → |s| ≤ |z.re| + z.im → h / (4 * π ^ 2) ≤ dos s) :
    (z.im * h / (8 * π ^ 2) - 8 * π / (L * z.im)) / (4 * z.im ^ 2) ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im ^ 2 := by
  set η := z.im with hη
  set α := z.re with hαdef
  set ψ : ℝ → ℝ := fun s => max 0 (1 - |s - α| / η) with hψ
  have hψc : Continuous ψ := by rw [hψ]; fun_prop
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => le_max_left _ _
  have hψ1 : ∀ s, ψ s ≤ 1 := fun s =>
    max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (s - α)) hz.le])
  have hpt : ∀ d : ℝ, ψ d / (4 * η ^ 2) ≤ ((((d : ℂ) - z)⁻¹).im) ^ 2 := by
    intro d
    rw [zg_inv_im, zg_normSq_inv, ← hη, ← hαdef]
    by_cases hd : |d - α| ≤ η
    · have hsq : (d - α) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      have hpos : 0 < (d - α) ^ 2 + η ^ 2 := by positivity
      have h1 : 1 / (2 * η) ≤ η * ((d - α) ^ 2 + η ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hpos]
        nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      refine le_trans ?_ h2
      have e : (1 / (2 * η)) ^ 2 = 1 / (4 * η ^ 2) := by ring
      rw [e]
      gcongr
      exact hψ1 d
    · have : ψ d = 0 := by
        refine max_eq_left ?_
        have : 1 ≤ |d - α| / η := by
          rw [le_div_iff₀ hz, one_mul]; exact (not_le.mp hd).le
        linarith
      rw [this, zero_div]
      positivity
  have hlip : ∀ p q : ℝ × ℝ, |ψ (symbol p) - ψ (symbol q)| ≤ 4 / η * dist p q := by
    intro p q
    have h1 : |ψ (symbol p) - ψ (symbol q)| ≤
        |(1 - |symbol p - α| / η) - (1 - |symbol q - α| / η)| := by
      simp only [hψ, max_comm (0 : ℝ)]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(1 - |symbol p - α| / η) - (1 - |symbol q - α| / η)| ≤
        |symbol p - symbol q| / η := by
      have e : (1 - |symbol p - α| / η) - (1 - |symbol q - α| / η) =
          (|symbol q - α| - |symbol p - α|) / η := by ring
      rw [e, abs_div, abs_of_pos hz]
      refine div_le_div_of_nonneg_right ?_ hz.le
      exact (abs_abs_sub_abs_le_abs_sub (symbol q - α) (symbol p - α)).trans_eq
        (by rw [sub_sub_sub_cancel_right, abs_sub_comm])
    calc |ψ (symbol p) - ψ (symbol q)| ≤ |symbol p - symbol q| / η := h1.trans h2
      _ ≤ 4 * dist p q / η := by gcongr; exact zg_symbol_lipschitz p q
      _ = 4 / η * dist p q := by ring
  set A : ℝ := ∫ s in (-4 : ℝ)..4, dos s * ψ s with hAdef
  have hA : torusAvg (fun p => ((ψ (symbol p) : ℝ) : ℂ)) = (A : ℂ) := by
    rw [torusAvg_comp_symbol (fun s => (ψ s : ℂ)) (Complex.continuous_ofReal.comp hψc), hAdef,
      ← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul]
  have hgrid := zg_grid_error L (fun p => ψ (symbol p)) (4 / η) (by positivity) hlip A hA
  have hA' : η * h / (8 * π ^ 2) ≤ A := by
    have hint : IntervalIntegrable (fun s => dos s * ψ s) MeasureTheory.volume (-4) 4 :=
      zg_dos_integrable.mul_continuousOn hψc.continuousOn
    have hα2 : |α| ≤ 2 - η := by linarith
    have hα3 := abs_le.mp hα2
    have hab : α - η / 2 ≤ α + η / 2 := by linarith
    have hsub : IntervalIntegrable (fun s => dos s * ψ s) MeasureTheory.volume (α - η / 2)
        (α + η / 2) := by
      refine hint.mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      exact Set.Icc_subset_Icc (by linarith [hα3.1]) (by linarith [hα3.2])
    have hmono : ∫ s in (α - η / 2)..(α + η / 2), dos s * ψ s ≤ A :=
      intervalIntegral.integral_mono_interval (by linarith [hα3.1]) hab (by linarith [hα3.2])
        (Filter.Eventually.of_forall fun s => mul_nonneg (zg_dos_nonneg s) (hψ0 s)) hint
    have hlow : ∫ _ in (α - η / 2)..(α + η / 2), h / (4 * π ^ 2) * (1 / 2) ≤
        ∫ s in (α - η / 2)..(α + η / 2), dos s * ψ s := by
      refine intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const hsub ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.volume.ae_ne (0 : ℝ))] with s hs hs0
      have hsα : |s - α| ≤ η / 2 := by
        rw [abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hψs : 1 / 2 ≤ ψ s := by
        refine le_max_of_le_right ?_
        have : |s - α| / η ≤ 1 / 2 := by
          rw [div_le_iff₀ hz]; linarith
        linarith
      have hs1 : |s| ≤ |α| + η := by
        have := abs_sub_abs_le_abs_sub s α
        linarith
      exact mul_le_mul (hdos s hs0 hs1) hψs (by norm_num) (zg_dos_nonneg s)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    have e : (α + η / 2 - (α - η / 2)) * (h / (4 * π ^ 2) * (1 / 2)) = η * h / (8 * π ^ 2) := by
      ring
    linarith
  set B : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, ψ (symbol (freq L k.1, freq L k.2)) with hBdef
  have hB : η * h / (8 * π ^ 2) - 8 * π / (L * η) ≤ B := by
    have e : 2 * π / L * (4 / η) = 8 * π / (L * η) := by
      rw [div_mul_div_comm]; ring
    rw [e] at hgrid
    linarith [(abs_le.mp hgrid).1]
  have hsum : B / (4 * η ^ 2) ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im ^ 2 := by
    rw [hBdef, mul_div_assoc, Finset.sum_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    exact hpt (dispersion L k)
  exact le_trans (by gcongr) hsum

/-! ### The increment of the resolvent symbol -/

/-- Cauchy–Schwarz along the segment: `|r(p + τ) − r(p)|² ≤ |τ|² ∫₀¹ g(p + tτ) dt`, where
`r = (e − z)⁻¹`, `z = α + iη` and `g = 4(sin² p₁ + sin² p₂)|e − z|⁻⁴` bounds `|∇r|²`. -/
private lemma zg_increment (z : ℂ) (hz : 0 < z.im) (hz0 : ∀ d : ℝ, (d : ℂ) - z ≠ 0)
    (p τ : ℝ × ℝ) :
    Complex.normSq (((symbol (p.1 + τ.1, p.2 + τ.2) : ℂ) - z)⁻¹ - ((symbol p : ℂ) - z)⁻¹) ≤
      (τ.1 ^ 2 + τ.2 ^ 2) * ∫ t in (0 : ℝ)..1,
        4 * (Real.sin (p.1 + t * τ.1) ^ 2 + Real.sin (p.2 + t * τ.2) ^ 2) *
          (((symbol (p.1 + t * τ.1, p.2 + t * τ.2) - z.re) ^ 2 + z.im ^ 2)⁻¹) ^ 2 := by
  set T : ℝ := τ.1 ^ 2 + τ.2 ^ 2 with hT
  set g : ℝ → ℝ := fun t => 4 * (Real.sin (p.1 + t * τ.1) ^ 2 + Real.sin (p.2 + t * τ.2) ^ 2) *
    (((symbol (p.1 + t * τ.1, p.2 + t * τ.2) - z.re) ^ 2 + z.im ^ 2)⁻¹) ^ 2 with hg
  set e : ℝ → ℝ := fun t => 2 * Real.cos (p.1 + t * τ.1) + 2 * Real.cos (p.2 + t * τ.2) with he
  set e' : ℝ → ℝ := fun t =>
    2 * (-Real.sin (p.1 + t * τ.1) * τ.1) + 2 * (-Real.sin (p.2 + t * τ.2) * τ.2) with he'
  set F : ℝ → ℂ := fun t => ((e t : ℂ) - z)⁻¹ with hF
  set F' : ℝ → ℂ := fun t => -(e' t : ℂ) / ((e t : ℂ) - z) ^ 2 with hF'
  have hne : ∀ t, (e t : ℂ) - z ≠ 0 := fun t => hz0 (e t)
  have hder : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    have hlin : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b t := fun a b => by
      simpa using ((hasDerivAt_id t).mul_const b).const_add a
    have h1 : HasDerivAt e (e' t) t :=
      (((hlin p.1 τ.1).cos).const_mul 2).add (((hlin p.2 τ.2).cos).const_mul 2)
    exact (h1.ofReal_comp.sub_const z).fun_inv (hne t)
  have hec : Continuous e := by rw [he]; fun_prop
  have he'c : Continuous e' := by rw [he']; fun_prop
  have hF'c : Continuous F' := by
    rw [hF']
    exact ((Complex.continuous_ofReal.comp he'c).neg).div
      (((Complex.continuous_ofReal.comp hec).sub continuous_const).pow 2)
      (fun t => pow_ne_zero 2 (hne t))
  have hgc : Continuous g := by
    have hpos : ∀ t, (symbol (p.1 + t * τ.1, p.2 + t * τ.2) - z.re) ^ 2 + z.im ^ 2 ≠ 0 :=
      fun t => by positivity
    have hs : Continuous fun t => symbol (p.1 + t * τ.1, p.2 + t * τ.2) := by
      unfold symbol; fun_prop
    rw [hg]
    exact (by fun_prop : Continuous fun t =>
      4 * (Real.sin (p.1 + t * τ.1) ^ 2 + Real.sin (p.2 + t * τ.2) ^ 2)).mul
      ((((hs.sub continuous_const).pow 2).add continuous_const).inv₀ hpos |>.pow 2)
  have hg0 : ∀ t, 0 ≤ g t := fun t => by rw [hg]; positivity
  have hbound : ∀ t, ‖F' t‖ ≤ Real.sqrt T * Real.sqrt (g t) := by
    intro t
    have h1 : ‖F' t‖ ^ 2 = e' t ^ 2 *
        (((e t - z.re) ^ 2 + z.im ^ 2)⁻¹) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hF']
      simp only [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal, map_pow]
      have h2 := zg_normSq_inv (e t) z
      rw [Complex.normSq_inv] at h2
      rw [← h2, inv_pow, div_eq_mul_inv, sq (e' t)]
    have h2 : e' t ^ 2 ≤ T *
        (4 * (Real.sin (p.1 + t * τ.1) ^ 2 + Real.sin (p.2 + t * τ.2) ^ 2)) := by
      rw [he', hT]
      nlinarith [sq_nonneg (Real.sin (p.1 + t * τ.1) * τ.2 - Real.sin (p.2 + t * τ.2) * τ.1)]
    have h3 : ‖F' t‖ ^ 2 ≤ T * g t := by
      rw [h1, hg]
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
      simp only [he, symbol]
      ring
    have h4 := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at h4
  have hsc : Continuous fun t => Real.sqrt (g t) := hgc.sqrt
  have hFTC : ∫ t in (0 : ℝ)..1, F' t = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hF'c.intervalIntegrable _ _)
  set c : ℝ := ∫ t in (0 : ℝ)..1, Real.sqrt (g t) with hc
  have hc0 : 0 ≤ c :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.sqrt_nonneg _
  have hnorm : ‖F 1 - F 0‖ ≤ Real.sqrt T * c := by
    rw [← hFTC, hc, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    exact intervalIntegral.integral_mono_on zero_le_one (hF'c.norm.intervalIntegrable _ _)
      ((continuous_const.mul hsc).intervalIntegrable _ _) fun t _ => hbound t
  have hcs : c ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t := by
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (Real.sqrt (g t) - c) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have h1 : ∀ t, (Real.sqrt (g t) - c) ^ 2 = g t - 2 * c * Real.sqrt (g t) + c ^ 2 := by
      intro t
      rw [sub_sq, Real.sq_sqrt (hg0 t)]; ring
    have i1 : IntervalIntegrable g MeasureTheory.volume 0 1 := hgc.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => 2 * c * Real.sqrt (g t)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul hsc).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun t _ => h1 t,
      intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, ← hc,
      intervalIntegral.integral_const, sub_zero, one_smul] at h0
    nlinarith
  have hF1 : F 1 = ((symbol (p.1 + τ.1, p.2 + τ.2) : ℂ) - z)⁻¹ := by
    simp only [hF, he, symbol, one_mul]
  have hF0 : F 0 = ((symbol p : ℂ) - z)⁻¹ := by
    simp only [hF, he, symbol, zero_mul, add_zero]
  rw [← hF1, ← hF0, Complex.normSq_eq_norm_sq]
  calc ‖F 1 - F 0‖ ^ 2 ≤ (Real.sqrt T * c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = T * c ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ T * ∫ t in (0 : ℝ)..1, g t := by gcongr

/-- `∫_0^{2π} 4 sin² p ((a + 2cos p − α)² + η²)⁻² dp ≤ 4π/η³`. -/
private lemma zg_integral_sin_sq (a α η : ℝ) (hη : 0 < η) :
    ∫ p in (0 : ℝ)..2 * π,
      4 * Real.sin p ^ 2 * (((a + 2 * Real.cos p - α) ^ 2 + η ^ 2)⁻¹) ^ 2 ≤ 4 * π / η ^ 3 := by
  set q : ℝ → ℝ := fun p => ((a + 2 * Real.cos p - α) ^ 2 + η ^ 2)⁻¹ with hq
  set F : ℝ → ℝ := fun p => 4 * Real.sin p ^ 2 * q p ^ 2 with hF
  change ∫ p in (0 : ℝ)..2 * π, F p ≤ 4 * π / η ^ 3
  have hpos : ∀ p, 0 < (a + 2 * Real.cos p - α) ^ 2 + η ^ 2 := fun p => by positivity
  have hqc : Continuous q := by
    rw [hq]
    exact (by fun_prop : Continuous fun p => (a + 2 * Real.cos p - α) ^ 2 + η ^ 2).inv₀
      fun p => (hpos p).ne'
  have hFc : Continuous F := by
    rw [hF]
    exact (by fun_prop : Continuous fun p => 4 * Real.sin p ^ 2).mul (hqc.pow 2)
  have hsym : ∫ p in π..2 * π, F p = ∫ p in (0 : ℝ)..π, F p := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) F (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun p _ => ?_
    simp only [hF, hq, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_sq]
  set G : ℝ → ℝ := fun p => -(2 / η) * Real.arctan ((a + 2 * Real.cos p - α) / η) with hG
  have hGder : ∀ p, HasDerivAt G (4 * Real.sin p * q p) p := by
    intro p
    have h1 : HasDerivAt (fun p => (a + 2 * Real.cos p - α) / η) (2 * -Real.sin p / η) p :=
      ((((Real.hasDerivAt_cos p).const_mul 2).const_add a).sub_const α).div_const η
    have h2 := (h1.arctan).const_mul (-(2 / η))
    refine h2.congr_deriv ?_
    have h3 := (hpos p).ne'
    have h4 : 1 + ((a + 2 * Real.cos p - α) / η) ^ 2 ≠ 0 := by positivity
    have h5 : η ≠ 0 := hη.ne'
    simp only [hq]
    field_simp
    ring
  have hG'c : Continuous fun p => 4 * Real.sin p * q p :=
    (by fun_prop : Continuous fun p => 4 * Real.sin p).mul hqc
  have hFTC : ∫ p in (0 : ℝ)..π, 4 * Real.sin p * q p = G π - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hGder p)
      (hG'c.intervalIntegrable _ _)
  have hGdiff : G π - G 0 ≤ 2 * π / η := by
    have h1 := Real.arctan_lt_pi_div_two ((a + 2 * Real.cos 0 - α) / η)
    have h2 := Real.neg_pi_div_two_lt_arctan ((a + 2 * Real.cos π - α) / η)
    have e : G π - G 0 = 2 / η * (Real.arctan ((a + 2 * Real.cos 0 - α) / η) -
        Real.arctan ((a + 2 * Real.cos π - α) / η)) := by
      simp only [hG]; ring
    rw [e]
    calc _ ≤ 2 / η * π := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * π / η := by ring
  have hhalf : ∫ p in (0 : ℝ)..π, F p ≤ 2 * π / η ^ 3 := by
    have hmono : ∫ p in (0 : ℝ)..π, F p ≤
        ∫ p in (0 : ℝ)..π, (η ^ 2)⁻¹ * (4 * Real.sin p * q p) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le (hFc.intervalIntegrable _ _)
        ((continuous_const.mul hG'c).intervalIntegrable _ _) fun p hp => ?_
      have hs0 : 0 ≤ Real.sin p := Real.sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2
      have hs1 : Real.sin p ≤ 1 := Real.sin_le_one p
      have hq0 : 0 ≤ q p := inv_nonneg.mpr (hpos p).le
      have hq1 : q p ≤ (η ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
      have hs2 : Real.sin p ^ 2 ≤ Real.sin p := by nlinarith
      have h1 : q p ^ 2 ≤ (η ^ 2)⁻¹ * q p := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hq1 hq0
      calc F p = 4 * Real.sin p ^ 2 * q p ^ 2 := rfl
        _ ≤ 4 * Real.sin p * ((η ^ 2)⁻¹ * q p) := by gcongr
        _ = (η ^ 2)⁻¹ * (4 * Real.sin p * q p) := by ring
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, hFTC]
    calc (η ^ 2)⁻¹ * (G π - G 0) ≤ (η ^ 2)⁻¹ * (2 * π / η) :=
          mul_le_mul_of_nonneg_left hGdiff (by positivity)
      _ = 2 * π / η ^ 3 := by field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable 0 π)
    (hFc.intervalIntegrable π (2 * π)), hsym]
  have e : 4 * π / η ^ 3 = 2 * π / η ^ 3 + 2 * π / η ^ 3 := by ring
  linarith

/-- The torus integral of `4(sin² p₁ + sin² p₂)|e(p) − z|⁻⁴` is at most `4/η³`. -/
private lemma zg_torus_grad (α η : ℝ) (hη : 0 < η) :
    ((2 * π) ^ 2)⁻¹ * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
      4 * (Real.sin p₁ ^ 2 + Real.sin p₂ ^ 2) *
        (((symbol (p₁, p₂) - α) ^ 2 + η ^ 2)⁻¹) ^ 2 ≤ 4 / η ^ 3 := by
  set w : ℝ → ℝ → ℝ := fun x y => (((symbol (x, y) - α) ^ 2 + η ^ 2)⁻¹) ^ 2 with hw
  have hwc : Continuous fun p : ℝ × ℝ => w p.1 p.2 := by
    have hs : Continuous fun p : ℝ × ℝ => symbol (p.1, p.2) := by
      unfold symbol; fun_prop
    rw [hw]
    exact ((((hs.sub continuous_const).pow 2).add continuous_const).inv₀
      fun p => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne').pow 2
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ → ℝ, A = fun x y => 4 * Real.sin x ^ 2 * w x y := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ → ℝ, B = fun x y => 4 * Real.sin y ^ 2 * w x y := ⟨_, rfl⟩
  have hAc : Continuous (Function.uncurry A) := by
    rw [hA]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * Real.sin p.1 ^ 2).mul hwc
  have hBc : Continuous (Function.uncurry B) := by
    rw [hB]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * Real.sin p.2 ^ 2).mul hwc
  have hAx : ∀ x, Continuous (A x) := fun x => hAc.comp (Continuous.prodMk_right x)
  have hBx : ∀ x, Continuous (B x) := fun x => hBc.comp (Continuous.prodMk_right x)
  have hIA : Continuous fun x => ∫ y in (0 : ℝ)..2 * π, A x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := A) hAc _ _
  have hIB : Continuous fun x => ∫ y in (0 : ℝ)..2 * π, B x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := B) hBc _ _
  have hsplit : ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
      4 * (Real.sin p₁ ^ 2 + Real.sin p₂ ^ 2) * w p₁ p₂ =
      (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, A x y) +
        ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, B x y := by
    rw [← intervalIntegral.integral_add (hIA.intervalIntegrable _ _)
      (hIB.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_add ((hAx x).intervalIntegrable _ _)
      ((hBx x).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hA, hB]; ring
  have hswap : ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, A x y =
      ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, A x y := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hK : IsCompact (Set.uIcc (0 : ℝ) (2 * π) ×ˢ Set.uIcc (0 : ℝ) (2 * π)) :=
      isCompact_uIcc.prod isCompact_uIcc
    refine (hAc.continuousOn.integrableOn_compact hK).mono_set ?_
    exact Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc
  have hbound : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ≤ 4 * π / η ^ 3) →
      ∫ x in (0 : ℝ)..2 * π, f x ≤ 8 * π ^ 2 / η ^ 3 := by
    intro f hf hle
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
      (hf.intervalIntegrable _ _) intervalIntegrable_const fun x _ => hle x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h.trans_eq (by ring)
  have h1 : ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, B x y ≤ 8 * π ^ 2 / η ^ 3 := by
    refine hbound _ hIB fun x => ?_
    simp only [hB, hw, symbol]
    exact zg_integral_sin_sq (2 * Real.cos x) α η hη
  have h2 : ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, A x y ≤ 8 * π ^ 2 / η ^ 3 := by
    refine hbound _ ?_ fun y => ?_
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => A x y) (hAc.comp continuous_swap) _ _
    · have h := zg_integral_sin_sq (2 * Real.cos y) α η hη
      refine le_of_eq_of_le (intervalIntegral.integral_congr fun x _ => ?_) h
      simp only [hA, hw, symbol, add_comm (2 * Real.cos x)]
  change ((2 * π) ^ 2)⁻¹ * (∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
    4 * (Real.sin p₁ ^ 2 + Real.sin p₂ ^ 2) * w p₁ p₂) ≤ 4 / η ^ 3
  rw [hsplit, hswap]
  calc ((2 * π) ^ 2)⁻¹ * _ ≤ ((2 * π) ^ 2)⁻¹ * (8 * π ^ 2 / η ^ 3 + 8 * π ^ 2 / η ^ 3) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by positivity)
    _ = 4 / η ^ 3 := by
        have hπ : π ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

/-- A shift does not change the integral of a `2π`-periodic function over the period square. -/
private lemma zg_integral_shift (G : ℝ → ℝ → ℝ)
    (h1 : ∀ x y, G (x + 2 * π) y = G x y) (h2 : ∀ x y, G x (y + 2 * π) = G x y) (a b : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, G (x + a) (y + b) =
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, G x y := by
  have hinner : ∀ x, ∫ y in (0 : ℝ)..2 * π, G x (y + b) = ∫ y in (0 : ℝ)..2 * π, G x y := by
    intro x
    have hper : Function.Periodic (G x) (2 * π) := h2 x
    have h := hper.intervalIntegral_add_eq b 0
    rw [zero_add] at h
    rw [intervalIntegral.integral_comp_add_right (G x), zero_add, add_comm (2 * π) b]
    exact h
  set H : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..2 * π, G x y with hH
  have hper : Function.Periodic H (2 * π) := fun x => by
    simp only [hH, h1]
  calc ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, G (x + a) (y + b)
      = ∫ x in (0 : ℝ)..2 * π, H (x + a) :=
        intervalIntegral.integral_congr fun x _ => hinner (x + a)
    _ = ∫ x in (0 : ℝ)..2 * π, H x := by
        have h := hper.intervalIntegral_add_eq a 0
        rw [zero_add] at h
        rw [intervalIntegral.integral_comp_add_right H, zero_add, add_comm (2 * π) a]
        exact h

/-- Lipschitz bound of `4(sin² p₁ + sin² p₂)|e(p) − z|⁻⁴` for `0 < η ≤ 1`. -/
private lemma zg_lipschitz_grad (α η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (p q : ℝ × ℝ) :
    |4 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2) * (((symbol p - α) ^ 2 + η ^ 2)⁻¹) ^ 2 -
      4 * (Real.sin q.1 ^ 2 + Real.sin q.2 ^ 2) * (((symbol q - α) ^ 2 + η ^ 2)⁻¹) ^ 2| ≤
      80 / η ^ 5 * dist p q := by
  set d := dist p q with hd
  have hd0 : 0 ≤ d := dist_nonneg
  set w : ℝ → ℝ := fun s => ((s - α) ^ 2 + η ^ 2)⁻¹ with hw
  have hpos : ∀ s, 0 < (s - α) ^ 2 + η ^ 2 := fun s => by positivity
  have hw0 : ∀ s, 0 ≤ w s := fun s => inv_nonneg.mpr (hpos s).le
  have hw1 : ∀ s, w s ≤ (η ^ 2)⁻¹ := fun s =>
    inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  have hwx : ∀ s, |s - α| * w s ≤ 1 / (2 * η) := by
    intro s
    simp only [hw]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (hpos s) (by positivity)]
    nlinarith [sq_nonneg (|s - α| - η), sq_abs (s - α)]
  have hwd : ∀ s t, |w s - w t| ≤ (η ^ 3)⁻¹ * |s - t| := by
    intro s t
    have e : w s - w t = (t - s) * ((t - α) + (s - α)) * (w s * w t) := by
      simp only [hw]
      rw [inv_sub_inv (hpos s).ne' (hpos t).ne', div_eq_mul_inv, mul_inv]
      ring
    have h1 : |(t - α) + (s - α)| * (w s * w t) ≤ (η ^ 3)⁻¹ := by
      calc |(t - α) + (s - α)| * (w s * w t)
          ≤ (|t - α| + |s - α|) * (w s * w t) :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) (mul_nonneg (hw0 s) (hw0 t))
        _ = (|t - α| * w t) * w s + (|s - α| * w s) * w t := by ring
        _ ≤ 1 / (2 * η) * (η ^ 2)⁻¹ + 1 / (2 * η) * (η ^ 2)⁻¹ :=
            add_le_add (mul_le_mul (hwx t) (hw1 s) (hw0 s) (by positivity))
              (mul_le_mul (hwx s) (hw1 t) (hw0 t) (by positivity))
        _ = (η ^ 3)⁻¹ := by field_simp; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hw0 s) (hw0 t)), mul_assoc,
      abs_sub_comm t s, mul_comm (η ^ 3)⁻¹]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hsin : ∀ x y : ℝ, |x - y| ≤ d → |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ 2 * d := by
    intro x y hxy
    rw [sq_sub_sq, abs_mul]
    have h1 : |Real.sin x + Real.sin y| ≤ 2 := by
      have h := abs_add_le (Real.sin x) (Real.sin y)
      linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y]
    exact mul_le_mul h1 ((Real.abs_sin_sub_sin_le x y).trans hxy) (abs_nonneg _) (by norm_num)
  have hp1 : |p.1 - q.1| ≤ d := by
    rw [hd, ← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hp2 : |p.2 - q.2| ≤ d := by
    rw [hd, ← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  set Ap := 4 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2) with hAp
  set Aq := 4 * (Real.sin q.1 ^ 2 + Real.sin q.2 ^ 2) with hAq
  have hA : |Ap - Aq| ≤ 16 * d := by
    have h1 := abs_le.mp (hsin _ _ hp1)
    have h2 := abs_le.mp (hsin _ _ hp2)
    rw [abs_le, hAp, hAq]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hAq0 : 0 ≤ Aq := by positivity
  have hAq8 : Aq ≤ 8 := by
    rw [hAq]; linarith [Real.sin_sq_le_one q.1, Real.sin_sq_le_one q.2]
  have hW1 : w (symbol p) ^ 2 ≤ (η ^ 4)⁻¹ := by
    have h := pow_le_pow_left₀ (hw0 (symbol p)) (hw1 (symbol p)) 2
    have e : ((η ^ 2)⁻¹) ^ 2 = (η ^ 4)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    rwa [e] at h
  have hW : |w (symbol p) ^ 2 - w (symbol q) ^ 2| ≤ 8 / η ^ 5 * d := by
    have h1 := hwd (symbol p) (symbol q)
    have h2 : |w (symbol p) + w (symbol q)| ≤ 2 * (η ^ 2)⁻¹ := by
      rw [abs_of_nonneg (add_nonneg (hw0 _) (hw0 _))]
      linarith [hw1 (symbol p), hw1 (symbol q)]
    have h3 := zg_symbol_lipschitz p q
    rw [sq_sub_sq, abs_mul]
    calc |w (symbol p) + w (symbol q)| * |w (symbol p) - w (symbol q)|
        ≤ (2 * (η ^ 2)⁻¹) * ((η ^ 3)⁻¹ * (4 * d)) :=
          mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = 8 / η ^ 5 * d := by field_simp; ring
  change |Ap * w (symbol p) ^ 2 - Aq * w (symbol q) ^ 2| ≤ 80 / η ^ 5 * d
  have e : Ap * w (symbol p) ^ 2 - Aq * w (symbol q) ^ 2 =
      (Ap - Aq) * w (symbol p) ^ 2 + Aq * (w (symbol p) ^ 2 - w (symbol q) ^ 2) := by ring
  have h45 : (η ^ 4)⁻¹ ≤ (η ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hη.le hη1 (by norm_num))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w (symbol p))), abs_of_nonneg hAq0]
  have h1 : |Ap - Aq| * w (symbol p) ^ 2 ≤ 16 * d * (η ^ 5)⁻¹ :=
    mul_le_mul hA (hW1.trans h45) (sq_nonneg _) (by positivity)
  have h2 : Aq * |w (symbol p) ^ 2 - w (symbol q) ^ 2| ≤ 8 * (8 / η ^ 5 * d) :=
    mul_le_mul hAq8 hW (abs_nonneg _) (by norm_num)
  have e2 : 16 * d * (η ^ 5)⁻¹ + 8 * (8 / η ^ 5 * d) = 80 / η ^ 5 * d := by ring
  linarith

/-! ### The shift of a grid frequency -/

/-- The periodic distance to `0` is the absolute value of the representative closest to zero. -/
private lemma zg_cyclicDist_zero {L : ℕ} [NeZero L] (j : ZMod L) :
    cyclicDist j 0 = j.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The square of the periodic distance to `0`. -/
private lemma zg_cyclicDist_sq {L : ℕ} [NeZero L] (j : ZMod L) :
    (cyclicDist j 0 : ℝ) ^ 2 = (j.valMinAbs : ℝ) ^ 2 := by
  rw [zg_cyclicDist_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- A shift of the frequency index by `ξ` moves the grid point by the principal representative
of `ξ`, up to periods. -/
private lemma zg_dispersion_add (L : ℕ) [NeZero L] (k ξ : Site L) :
    dispersion L (k + ξ) = symbol (freq L k.1 + 2 * π * (ξ.1.valMinAbs : ℝ) / L,
      freq L k.2 + 2 * π * (ξ.2.valMinAbs : ℝ) / L) := by
  have h : ∀ j s : ZMod L, Real.cos (freq L (j + s)) =
      Real.cos (freq L j + 2 * π * (s.valMinAbs : ℝ) / L) := by
    intro j s
    have hdvd : (L : ℤ) ∣ ((j + s).val : ℤ) - ((j.val : ℤ) + s.valMinAbs) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨n, hn⟩ := hdvd
    have hn' : ((j + s).val : ℝ) = (j.val : ℝ) + (s.valMinAbs : ℝ) + (L : ℝ) * (n : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      linarith
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hf : freq L (j + s) =
        (freq L j + 2 * π * (s.valMinAbs : ℝ) / L) + (n : ℝ) * (2 * π) := by
      unfold freq
      rw [hn']
      field_simp
    rw [hf, Real.cos_add_int_mul_two_pi]
  simp only [dispersion, symbol, Prod.fst_add, Prod.snd_add, h]

/-- `|ξ|²` is the squared length of the principal representative of `ξ`. -/
private lemma zg_freqNorm_sq (L : ℕ) [NeZero L] (ξ : Site L) :
    freqNorm L ξ ^ 2 = (2 * π * (ξ.1.valMinAbs : ℝ) / L) ^ 2 +
      (2 * π * (ξ.2.valMinAbs : ℝ) / L) ^ 2 := by
  rw [freqNorm, mul_pow, Real.sq_sqrt (by positivity), zg_cyclicDist_sq, zg_cyclicDist_sq]
  ring

/-- The grid mean of `|r(p + ξ) − r(p)|²`, `r = (e − z)⁻¹`, for `0 < η ≤ 1`. -/
private lemma zg_increment_avg (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (hz0 : ∀ d : ℝ, (d : ℂ) - z ≠ 0) (ξ : Site L) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, Complex.normSq
        (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) ≤
      freqNorm L ξ ^ 2 * (4 / z.im ^ 3 + 2 * π / L * (80 / z.im ^ 5)) := by
  set τ₁ : ℝ := 2 * π * (ξ.1.valMinAbs : ℝ) / L with hτ₁
  set τ₂ : ℝ := 2 * π * (ξ.2.valMinAbs : ℝ) / L with hτ₂
  set g : ℝ × ℝ → ℝ := fun p => 4 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2) *
    (((symbol p - z.re) ^ 2 + z.im ^ 2)⁻¹) ^ 2 with hg
  have hgc : Continuous g := by
    have hs : Continuous symbol := by
      change Continuous fun p : ℝ × ℝ => 2 * Real.cos p.1 + 2 * Real.cos p.2
      fun_prop
    rw [hg]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      4 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2)).mul
      ((((hs.sub continuous_const).pow 2).add continuous_const).inv₀
        (fun p => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hz 2)).ne') |>.pow 2)
  have hshift : ∀ t : ℝ, ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      g (freq L k.1 + t * τ₁, freq L k.2 + t * τ₂) ≤
      4 / z.im ^ 3 + 2 * π / L * (80 / z.im ^ 5) := by
    intro t
    set G : ℝ × ℝ → ℝ := fun p => g (p.1 + t * τ₁, p.2 + t * τ₂) with hG
    have hlip : ∀ p q : ℝ × ℝ, |G p - G q| ≤ 80 / z.im ^ 5 * dist p q := by
      intro p q
      have h := zg_lipschitz_grad z.re z.im hz hz1 (p.1 + t * τ₁, p.2 + t * τ₂)
        (q.1 + t * τ₁, q.2 + t * τ₂)
      have e : dist (p.1 + t * τ₁, p.2 + t * τ₂) (q.1 + t * τ₁, q.2 + t * τ₂) = dist p q := by
        simp only [Prod.dist_eq, dist_add_right]
      rw [e] at h
      exact h
    set A : ℝ := ((2 * π) ^ 2)⁻¹ *
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, G (x, y) with hAdef
    have hA : torusAvg (fun p => (G p : ℂ)) = (A : ℂ) := zg_torusAvg_ofReal G
    have hA4 : A ≤ 4 / z.im ^ 3 := by
      have h := zg_integral_shift (fun x y => g (x, y))
        (fun x y => by simp only [hg, symbol, Real.sin_add_two_pi, Real.cos_add_two_pi])
        (fun x y => by simp only [hg, symbol, Real.sin_add_two_pi, Real.cos_add_two_pi])
        (t * τ₁) (t * τ₂)
      rw [hAdef]
      simp only [hG]
      rw [h]
      exact zg_torus_grad z.re z.im hz
    have herr := zg_grid_error L G (80 / z.im ^ 5) (by positivity) hlip A hA
    have := (abs_le.mp herr).2
    simp only [hG] at this
    linarith
  have hk : ∀ k : Site L, Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) ≤
      freqNorm L ξ ^ 2 * ∫ t in (0 : ℝ)..1, g (freq L k.1 + t * τ₁, freq L k.2 + t * τ₂) := by
    intro k
    have h := zg_increment z hz hz0 (freq L k.1, freq L k.2) (τ₁, τ₂)
    rw [zg_dispersion_add, zg_freqNorm_sq]
    exact h
  have hint : ∀ k : Site L, IntervalIntegrable
      (fun t => g (freq L k.1 + t * τ₁, freq L k.2 + t * τ₂)) MeasureTheory.volume 0 1 :=
    fun k => (hgc.comp (by fun_prop : Continuous fun t : ℝ =>
      (freq L k.1 + t * τ₁, freq L k.2 + t * τ₂))).intervalIntegrable _ _
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, Complex.normSq
          (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹)
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, freqNorm L ξ ^ 2 *
          ∫ t in (0 : ℝ)..1, g (freq L k.1 + t * τ₁, freq L k.2 + t * τ₂) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by positivity)
    _ = freqNorm L ξ ^ 2 * ∫ t in (0 : ℝ)..1, ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
          g (freq L k.1 + t * τ₁, freq L k.2 + t * τ₂) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun k _ => hint k, ← Finset.mul_sum]
        ring
    _ ≤ freqNorm L ξ ^ 2 * (4 / z.im ^ 3 + 2 * π / L * (80 / z.im ^ 5)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
          (((IntervalIntegrable.sum Finset.univ fun k _ => hint k).const_mul
            (((L : ℝ) ^ 2)⁻¹)).congr fun t _ => by simp only [Finset.sum_apply])
          intervalIntegrable_const fun t _ => hshift t
        rwa [intervalIntegral.integral_const, sub_zero, one_smul] at h

/-! ### The second moment -/

/-- `1 − cos t ≥ 2t²/π²` at the grid point of `j`, in the periodic distance. -/
private lemma zg_one_sub_re_char {L : ℕ} [NeZero L] (j : ZMod L) :
    8 * (cyclicDist j 0 : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (ZMod.stdAddChar j : ℂ).re := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set v : ℤ := j.valMinAbs with hv
  have hj : ((v : ℤ) : ZMod L) = j := ZMod.coe_valMinAbs j
  set t : ℝ := 2 * π * (v : ℝ) / L with ht
  have hre : (ZMod.stdAddChar j : ℂ).re = Real.cos t := by
    have h : (ZMod.stdAddChar j : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
      conv_lhs => rw [← hj]
      rw [ZMod.stdAddChar_coe, ht]
      congr 1
      push_cast
      ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  have hvL : |(v : ℝ)| ≤ (L : ℝ) / 2 := by
    have h1 : v.natAbs ≤ L / 2 := ZMod.natAbs_valMinAbs_le j
    have h2 : ((v.natAbs : ℕ) : ℝ) ≤ (L : ℝ) / 2 :=
      (Nat.cast_le.mpr h1).trans Nat.cast_div_le
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  have htπ : |t| ≤ π := by
    rw [ht, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos hL, div_le_iff₀ hL]
    have := mul_le_mul_of_nonneg_left hvL (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have hcos := Real.cos_le_one_sub_mul_cos_sq htπ
  have e : 2 / π ^ 2 * t ^ 2 = 8 * (cyclicDist j 0 : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
    rw [zg_cyclicDist_sq, ← hv, ht]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hre]
  linarith

/-- The two unit frequencies `(1, 0)` and `(0, 1)` have `|ξ| ≤ 2π/L`. -/
private lemma zg_freqNorm_unit (L : ℕ) [NeZero L] :
    freqNorm L ((1, 0) : Site L) ≤ 2 * π / L ∧ freqNorm L ((0, 1) : Site L) ≤ 2 * π / L := by
  have h1 : (cyclicDist (1 : ZMod L) 0 : ℝ) ≤ 1 := by
    have : cyclicDist (1 : ZMod L) 0 ≤ 1 := by
      rw [zg_cyclicDist_zero, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    exact_mod_cast this
  have h0 : (cyclicDist (0 : ZMod L) 0 : ℝ) = 0 := by
    rw [zg_cyclicDist_zero, ZMod.valMinAbs_zero]; simp
  have h : Real.sqrt ((cyclicDist (1 : ZMod L) 0 : ℝ) ^ 2) ≤ 1 := by
    rw [Real.sqrt_sq (Nat.cast_nonneg _)]; exact h1
  have hpos : 0 ≤ 2 * π / (L : ℝ) := by positivity
  constructor
  · have e : freqNorm L ((1, 0) : Site L) =
        2 * π / L * Real.sqrt ((cyclicDist (1 : ZMod L) 0 : ℝ) ^ 2) := by
      simp only [freqNorm, h0]
      norm_num
    rw [e]
    exact mul_le_of_le_one_right hpos h
  · have e : freqNorm L ((0, 1) : Site L) =
        2 * π / L * Real.sqrt ((cyclicDist (1 : ZMod L) 0 : ℝ) ^ 2) := by
      simp only [freqNorm, h0]
      norm_num
    rw [e]
    exact mul_le_of_le_one_right hpos h

/-- The angle `2π v/L` of the principal representative `v` lies in `[−π, π]`. -/
private lemma zg_tau_abs {L : ℕ} [NeZero L] (j : ZMod L) :
    |2 * π * (j.valMinAbs : ℝ) / L| ≤ π := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hvL : |(j.valMinAbs : ℝ)| ≤ (L : ℝ) / 2 := by
    have h1 : j.valMinAbs.natAbs ≤ L / 2 := ZMod.natAbs_valMinAbs_le j
    have h2 : ((j.valMinAbs.natAbs : ℕ) : ℝ) ≤ (L : ℝ) / 2 :=
      (Nat.cast_le.mpr h1).trans Nat.cast_div_le
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hL,
    div_le_iff₀ hL]
  have := mul_le_mul_of_nonneg_left hvL (by positivity : (0 : ℝ) ≤ 2 * π)
  linarith

/-- The grid angle of `−j` is minus that of `j`, up to periods. -/
private lemma zg_cos_freq_neg (L : ℕ) [NeZero L] (j : ZMod L) (t : ℝ) :
    Real.cos (freq L (-j) + t) = Real.cos (-freq L j + t) := by
  have hdvd : (L : ℤ) ∣ ((-j).val : ℤ) + (j.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val, neg_add_cancel]
  obtain ⟨n, hn⟩ := hdvd
  have hn' : ((-j).val : ℝ) = -(j.val : ℝ) + (L : ℝ) * (n : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hn
    push_cast at this
    linarith
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hf : freq L (-j) + t = (-freq L j + t) + (n : ℝ) * (2 * π) := by
    unfold freq
    rw [hn']
    field_simp
    ring
  rw [hf, Real.cos_add_int_mul_two_pi]

/-- The symbol is even in each grid angle. -/
private lemma zg_cos_freq_neg0 (L : ℕ) [NeZero L] (j : ZMod L) :
    Real.cos (freq L (-j)) = Real.cos (freq L j) := by
  have h := zg_cos_freq_neg L j 0
  rwa [add_zero, add_zero, Real.cos_neg] at h

/-! ### The pointwise bound and the four sign choices -/

/-- `|(d' − z)⁻¹ − (d − z)⁻¹|² ≥ min(1, (d' − d)²/η²)/(60η²)` when `|d − α| ≤ 2η`. -/
private lemma zg_pair (z : ℂ) (hη : 0 < z.im) (d d' : ℝ) (hd : |d - z.re| ≤ 2 * z.im) :
    min 1 ((d' - d) ^ 2 / z.im ^ 2) / (60 * z.im ^ 2) ≤
      Complex.normSq (((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹) := by
  have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    exact hη.ne' this
  have hn : ∀ x : ℝ, Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
    intro x
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have e : ((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹ =
      ((d - d' : ℝ) : ℂ) / (((d' : ℂ) - z) * ((d : ℂ) - z)) := by
    rw [inv_sub_inv (hne d') (hne d)]; push_cast; ring
  rw [e, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, hn, hn]
  set η := z.im with hηdef
  set α := z.re with hαdef
  have hdα : (d - α) ^ 2 ≤ 4 * η ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at this; nlinarith
  have hd'α : (d' - α) ^ 2 ≤ 2 * (d' - d) ^ 2 + 8 * η ^ 2 := by
    nlinarith [sq_nonneg (d' - d - (d - α))]
  have hη2 : 0 < η ^ 2 := by positivity
  have hP1 : 0 < (d' - α) ^ 2 + η ^ 2 := by positivity
  have hP2 : 0 < (d - α) ^ 2 + η ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdd : (d - d') * (d - d') = (d' - d) ^ 2 := by ring
  rw [hdd]
  have hP2' : (d - α) ^ 2 + η ^ 2 ≤ 5 * η ^ 2 := by linarith
  rcases le_total ((d' - d) ^ 2) (η ^ 2) with h | h
  · have hm : min 1 ((d' - d) ^ 2 / η ^ 2) = (d' - d) ^ 2 / η ^ 2 :=
      min_eq_right (by rw [div_le_one hη2]; exact h)
    rw [hm]
    have hP1' : (d' - α) ^ 2 + η ^ 2 ≤ 11 * η ^ 2 := by linarith
    have h1 : ((d' - α) ^ 2 + η ^ 2) * ((d - α) ^ 2 + η ^ 2) ≤ 11 * η ^ 2 * (5 * η ^ 2) :=
      mul_le_mul hP1' hP2' hP2.le (by positivity)
    calc (d' - d) ^ 2 / η ^ 2 * (((d' - α) ^ 2 + η ^ 2) * ((d - α) ^ 2 + η ^ 2))
        ≤ (d' - d) ^ 2 / η ^ 2 * (11 * η ^ 2 * (5 * η ^ 2)) := by gcongr
      _ = (d' - d) ^ 2 * (55 * η ^ 2) := by field_simp; ring
      _ ≤ (d' - d) ^ 2 * (60 * η ^ 2) := by gcongr; norm_num
  · have hm : min 1 ((d' - d) ^ 2 / η ^ 2) = 1 :=
      min_eq_left (by rw [le_div_iff₀ hη2]; linarith)
    rw [hm, one_mul]
    have hP1' : (d' - α) ^ 2 + η ^ 2 ≤ 11 * (d' - d) ^ 2 := by linarith
    calc ((d' - α) ^ 2 + η ^ 2) * ((d - α) ^ 2 + η ^ 2)
        ≤ 11 * (d' - d) ^ 2 * (5 * η ^ 2) := mul_le_mul hP1' hP2' hP2.le (by positivity)
      _ ≤ (d' - d) ^ 2 * (60 * η ^ 2) := by nlinarith [sq_nonneg (d' - d)]

/-- `Σᵢ min(1, xᵢ) ≥ min(1, (x₁ + x₂ + x₃ + x₄)/4)` for nonnegative `xᵢ`. -/
private lemma zg_min_four (x₁ x₂ x₃ x₄ : ℝ) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (h₄ : 0 ≤ x₄) :
    min 1 ((x₁ + x₂ + x₃ + x₄) / 4) ≤ min 1 x₁ + min 1 x₂ + min 1 x₃ + min 1 x₄ := by
  have m : ∀ x : ℝ, 0 ≤ x → 0 ≤ min 1 x := fun x hx => le_min zero_le_one hx
  have m₁ := m x₁ h₁
  have m₂ := m x₂ h₂
  have m₃ := m x₃ h₃
  have m₄ := m x₄ h₄
  have hle : min 1 ((x₁ + x₂ + x₃ + x₄) / 4) ≤ 1 := min_le_left _ _
  by_cases h : x₁ < 1 ∧ x₂ < 1 ∧ x₃ < 1 ∧ x₄ < 1
  · obtain ⟨a, b, c, d⟩ := h
    rw [min_eq_right a.le, min_eq_right b.le, min_eq_right c.le, min_eq_right d.le]
    exact (min_le_right _ _).trans (by linarith)
  · simp only [not_and_or, not_lt] at h
    rcases h with h | h | h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_left h]; linarith
    · rw [min_eq_left h]; linarith
    · rw [min_eq_left h]; linarith

/-- The four sign choices `(±p₁, ±p₂)`: the squared differences `h(p + ξ) − h(p)` sum to
`16(a² + b₁² + b₂²)`, with the constant coefficient `a` and the two sine coefficients. -/
private lemma zg_four_signs (p₁ p₂ τ₁ τ₂ : ℝ) :
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) -
      (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 =
    16 * ((Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  simp only [Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-- The four images `(±a, ±b)` of a grid point in the shell `|e − α| ≤ 2η` give
`Σ |r(k + ξ) − r(k)|² ≥ min(1, 4(a² + b₁² + b₂²)/η²)/(60η²)`. -/
private lemma zg_F_point {L : ℕ} [NeZero L] (z : ℂ) (hη : 0 < z.im) (ξ : Site L) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L) (hτ₂ : τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L)
    (f : Site L → ℝ) (hf : ∀ k, f k = Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹))
    (a b : ZMod L)
    (hab : |2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) - z.re| ≤ 2 * z.im) :
    min 1 (4 * ((Real.cos (freq L a) * (Real.cos τ₁ - 1) +
        Real.cos (freq L b) * (Real.cos τ₂ - 1)) ^ 2 +
        (Real.sin (freq L a) * Real.sin τ₁) ^ 2 + (Real.sin (freq L b) * Real.sin τ₂) ^ 2) /
        z.im ^ 2) / (60 * z.im ^ 2) ≤
      f (a, b) + f (-a, b) + f (a, -b) + f (-a, -b) := by
  have hd : ∀ k : Site L, dispersion L (k + ξ) =
      2 * Real.cos (freq L k.1 + τ₁) + 2 * Real.cos (freq L k.2 + τ₂) := by
    intro k; rw [zg_dispersion_add, hτ₁, hτ₂]; rfl
  have h0 : ∀ k : Site L, dispersion L k =
      2 * Real.cos (freq L k.1) + 2 * Real.cos (freq L k.2) := fun k => rfl
  have e1 : f (a, b) = Complex.normSq
      (((((2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]
  have e2 : f (-a, b) = Complex.normSq
      (((((2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only; rw [zg_cos_freq_neg, zg_cos_freq_neg0]
  have e3 : f (a, -b) = Complex.normSq
      (((((2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only; rw [zg_cos_freq_neg, zg_cos_freq_neg0]
  have e4 : f (-a, -b) = Complex.normSq
      (((((2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only
    rw [zg_cos_freq_neg, zg_cos_freq_neg, zg_cos_freq_neg0, zg_cos_freq_neg0]
  rw [e1, e2, e3, e4]
  have i1 := zg_pair z hη _ (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂)) hab
  have i2 := zg_pair z hη _ (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂)) hab
  have i3 := zg_pair z hη _ (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂)) hab
  have i4 := zg_pair z hη _
    (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂)) hab
  have hid := zg_four_signs (freq L a) (freq L b) τ₁ τ₂
  have hη2 : 0 < z.im ^ 2 := by positivity
  have hm := zg_min_four _ _ _ _
    (div_nonneg (sq_nonneg (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
    (div_nonneg (sq_nonneg (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
    (div_nonneg (sq_nonneg (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
    (div_nonneg (sq_nonneg (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
  rw [← add_div, ← add_div, ← add_div, hid] at hm
  have hx : 16 * ((Real.cos (freq L a) * (Real.cos τ₁ - 1) +
      Real.cos (freq L b) * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin (freq L a) * Real.sin τ₁) ^ 2 + (Real.sin (freq L b) * Real.sin τ₂) ^ 2) /
      z.im ^ 2 / 4 = 4 * ((Real.cos (freq L a) * (Real.cos τ₁ - 1) +
      Real.cos (freq L b) * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin (freq L a) * Real.sin τ₁) ^ 2 + (Real.sin (freq L b) * Real.sin τ₂) ^ 2) /
      z.im ^ 2 := by ring
  rw [hx] at hm
  have h60 : 0 < 60 * z.im ^ 2 := by positivity
  have := div_le_div_of_nonneg_right hm h60.le
  rw [add_div, add_div, add_div] at this
  linarith

/-! ### Counting grid points in a column of the shell -/

/-- `#([⌈a⌉, ⌊b⌋] ∩ ℕ) ≥ b − a − 1` for `a ≥ 0`. -/
private lemma zg_card_Icc (a b : ℝ) (ha : 0 ≤ a) :
    b - a - 1 ≤ ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by
  rw [Nat.card_Icc]
  have h1 := Nat.ceil_lt_add_one ha
  have h2 := Nat.lt_floor_add_one b
  rcases le_total ⌈a⌉₊ (⌊b⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h]
    have : ((⌊b⌋₊ + 1 : ℕ) : ℝ) ≤ ⌈a⌉₊ := by exact_mod_cast h
    push_cast at this
    simp only [Nat.cast_zero]
    linarith

set_option maxHeartbeats 1000000 in
-- the arccos interval of one column is closed by many `nlinarith` steps
/-- One column of the shell: for a grid angle `p₁ ∈ (0, 1/2]`, at least `ηL/(40 sin p₁)` grid
angles `p₂` give `A ≤ 2cos p₁ + 2cos p₂ ≤ A + η` and `sin² p₂ ≥ sin² p₁/2`. -/
private lemma zg_column (L : ℕ) (hL0 : 0 < L) (A η ε p₁ : ℝ) (hη : 0 < η) (hp₀ : 0 < p₁)
    (hp₁ : p₁ ≤ 1 / 2) (hA : |A| + η ≤ ε) (hε : 8 * ε ≤ Real.sin p₁ ^ 2)
    (hηL : 30 ≤ η * L) :
    ∃ T : Finset ℕ, η * L / (40 * Real.sin p₁) ≤ T.card ∧ ∀ k ∈ T, k < L ∧
      A ≤ 2 * Real.cos p₁ + 2 * Real.cos (2 * π * k / L) ∧
      2 * Real.cos p₁ + 2 * Real.cos (2 * π * k / L) ≤ A + η ∧
      Real.sin p₁ ^ 2 ≤ 2 * Real.sin (2 * π * k / L) ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
  have hSpos : 0 < Real.sin p₁ := Real.sin_pos_of_pos_of_lt_pi hp₀ (by linarith)
  have hS1 : Real.sin p₁ ≤ 1 / 2 := (Real.sin_le hp₀.le).trans hp₁
  have hC78 : 7 / 8 ≤ Real.cos p₁ := by
    have := Real.one_sub_sq_div_two_le_cos (x := p₁)
    nlinarith
  have hC1 : Real.cos p₁ ≤ 1 := Real.cos_le_one p₁
  have hSC : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos p₁ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin p₁ := ⟨_, rfl⟩
  rw [← hC] at hC78 hC1 hSC ⊢
  rw [← hS] at hSpos hS1 hSC hε ⊢
  have hε0 : 0 ≤ ε := le_trans (by positivity) hA
  have hε1 : ε ≤ 1 / 32 := by nlinarith
  have hAabs := abs_le.mp (show |A| ≤ ε - η by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = A / 2 - C := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = y + η / 2 := ⟨_, rfl⟩
  have h1C : S ^ 2 / 2 ≤ 1 - C := by nlinarith
  have hy1 : -1 ≤ y := by rw [hy]; linarith [hAabs.1]
  have hy'1 : y' ≤ ε / 2 - C := by rw [hy', hy]; linarith [hAabs.2]
  have hy'0 : y' ≤ 1 := by linarith
  have hyy' : y ≤ y' := by rw [hy']; linarith
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = Real.arccos y' := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = Real.arccos y := ⟨_, rfl⟩
  have hlohi : lo ≤ hi := by rw [hlo, hhi]; exact Real.arccos_le_arccos hyy'
  have hlo0 : 0 ≤ lo := by rw [hlo]; exact Real.arccos_nonneg _
  have hhiπ : hi ≤ π := by rw [hhi]; exact Real.arccos_le_pi _
  have hcoslo : Real.cos lo = y' := by rw [hlo]; exact Real.cos_arccos (by linarith) hy'0
  have hcoshi : Real.cos hi = y := by rw [hhi]; exact Real.cos_arccos hy1 (by linarith)
  have hmem : ∀ x, lo ≤ x → x ≤ hi → y ≤ Real.cos x ∧ Real.cos x ≤ y' := by
    intro x h1 h2
    exact ⟨hcoshi ▸ Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hhiπ h2,
      hcoslo ▸ Real.cos_le_cos_of_nonneg_of_le_pi hlo0 (by linarith) h1⟩
  have hlen : η ≤ 3 * S * (hi - lo) := by
    obtain ⟨mid, hmid⟩ : ∃ mid, mid = (lo + hi) / 2 := ⟨_, rfl⟩
    have hdiff : η / 2 = 2 * Real.sin mid * Real.sin ((hi - lo) / 2) := by
      have h := Real.cos_sub_cos lo hi
      rw [hcoslo, hcoshi, ← hmid] at h
      have e : (lo - hi) / 2 = -((hi - lo) / 2) := by ring
      rw [e, Real.sin_neg] at h
      have e2 : y' - y = η / 2 := by rw [hy']; ring
      linarith
    have hsm0 : 0 ≤ Real.sin mid :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hmid]; linarith) (by rw [hmid]; linarith)
    have hsl : Real.sin ((hi - lo) / 2) ≤ (hi - lo) / 2 := Real.sin_le (by linarith)
    have h1 : η / 2 ≤ Real.sin mid * (hi - lo) := by
      have := mul_le_mul_of_nonneg_left hsl (by linarith : (0 : ℝ) ≤ 2 * Real.sin mid)
      linarith
    have hcm := hmem mid (by rw [hmid]; linarith) (by rw [hmid]; linarith)
    have hsm2 : Real.sin mid ^ 2 ≤ 2 * S ^ 2 := by
      have h2 := Real.sin_sq_add_cos_sq mid
      have h3 : C - ε / 2 ≤ -Real.cos mid := by linarith [hcm.2]
      have h4 : (C - ε / 2) ^ 2 ≤ Real.cos mid ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) h3 2
        rwa [neg_sq] at this
      nlinarith [mul_le_mul_of_nonneg_right hC1 hε0]
    have h3 : (η / 2) ^ 2 ≤ (Real.sin mid * (hi - lo)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h4 : η ^ 2 ≤ (3 * S * (hi - lo)) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsm2 (sq_nonneg (hi - lo)), sq_nonneg (hi - lo),
        sq_nonneg S]
    by_contra hcon
    push Not at hcon
    have h5 : 0 ≤ 3 * S * (hi - lo) := by
      have : 0 ≤ hi - lo := by linarith
      positivity
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = lo * L / (2 * π) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = hi * L / (2 * π) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; have : 0 ≤ hi := by linarith
                         positivity
  refine ⟨Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ?_, ?_⟩
  · have hc := zg_card_Icc a b ha0
    have h1 : η * L / (6 * π * S) ≤ b - a := by
      rw [div_le_iff₀ (by positivity)]
      have e : (b - a) * (6 * π * S) = 3 * S * (hi - lo) * L := by
        rw [ha, hb]; field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hlen hLpos.le
    have h2 : η * L / (40 * S) + 1 ≤ η * L / (6 * π * S) := by
      have hX : 60 ≤ η * L / S := by
        rw [le_div_iff₀ hSpos]; nlinarith
      have e1 : η * L / (40 * S) = (η * L / S) / 40 := by ring
      have e2 : η * L / (6 * π * S) = (η * L / S) / (6 * π) := by ring
      rw [e1, e2]
      have : (η * L / S) / 24 ≤ (η * L / S) / (6 * π) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    linarith
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : a ≤ k := Nat.ceil_le.mp hk.1
    have hk2 : (k : ℝ) ≤ b := (Nat.le_floor_iff hb0).mp hk.2
    have hx1 : lo ≤ 2 * π * k / L := by
      rw [le_div_iff₀ hLpos]
      rw [ha, div_le_iff₀ (by positivity)] at hk1
      linarith
    have hx2 : 2 * π * k / L ≤ hi := by
      rw [div_le_iff₀ hLpos]
      rw [hb, le_div_iff₀ (by positivity)] at hk2
      linarith
    have hkL : k < L := by
      have h1 : π * (2 * k) ≤ π * L := by
        rw [div_le_iff₀ hLpos] at hx2
        have := mul_le_mul_of_nonneg_right hhiπ hLpos.le
        linarith
      have h2 : 2 * (k : ℝ) ≤ L := le_of_mul_le_mul_left h1 hpi
      have h3 : (k : ℝ) < L := by linarith
      exact_mod_cast h3
    obtain ⟨hc1, hc2⟩ := hmem _ hx1 hx2
    have hc1' : A / 2 - C ≤ Real.cos (2 * π * k / L) := hy ▸ hc1
    have hc2' : Real.cos (2 * π * k / L) ≤ A / 2 - C + η / 2 := by
      rw [hy', hy] at hc2; exact hc2
    have g1 : A ≤ 2 * C + 2 * Real.cos (2 * π * k / L) := by
      have := mul_le_mul_of_nonneg_left hc1' (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this]
    have g2 : 2 * C + 2 * Real.cos (2 * π * k / L) ≤ A + η := by
      have := mul_le_mul_of_nonneg_left hc2' (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this]
    refine ⟨hkL, g1, g2, ?_⟩
    have h1 := Real.sin_sq_add_cos_sq (2 * π * k / L)
    have hcabs : Real.cos (2 * π * k / L) ^ 2 ≤ (C + ε / 2) ^ 2 :=
      sq_le_sq' (by linarith only [hc1', hAabs.1, hη])
        (by linarith only [hc2, hy'1, hC78])
    have e : (C + ε / 2) ^ 2 = C ^ 2 + C * ε + ε * ε / 4 := by ring
    have h2 := mul_le_mul_of_nonneg_right hC1 hε0
    have h3 := mul_le_mul_of_nonneg_left hε1 hε0
    linarith only [h1, hcabs, e, h2, h3, hSC, hε, hε0]

/-! ### Sums over the grid -/

/-- `Σ_{j₀ ≤ k < j₁} 1/k ≥ log j₁ − log j₀`. -/
private lemma zg_harmonic (j₀ j₁ : ℕ) (h₀ : 1 ≤ j₀) (h : j₀ ≤ j₁) :
    Real.log j₁ - Real.log j₀ ≤ ∑ k ∈ Finset.Ico j₀ j₁, (1 / (k : ℝ)) := by
  induction j₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have hn0 : (0 : ℝ) < n := by
      have : 1 ≤ n := h₀.trans hn
      exact_mod_cast this
    have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
      push_cast
      rw [← Real.log_div (by positivity) hn0.ne']
      have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
      have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      linarith
    linarith

/-- A sum over natural representatives `< L` is at most the sum over `ZMod L`. -/
private lemma zg_sum_nat {L : ℕ} [NeZero L] (G : ZMod L → ℝ) (hG : ∀ a, 0 ≤ G a)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k < L) : ∑ k ∈ s, G (k : ZMod L) ≤ ∑ a, G a := by
  rw [← Finset.sum_image (f := G) (g := fun k : ℕ => (k : ZMod L))]
  · exact Finset.sum_le_univ_sum_of_nonneg hG
  · intro x hx y hy hxy
    have := congrArg ZMod.val hxy
    simp only at this
    rwa [ZMod.val_natCast_of_lt (hs x hx), ZMod.val_natCast_of_lt (hs y hy)] at this

/-! ### The shell estimate -/

/-- The shell argument of the proof of Lemma 3 [fr:gap] on the grid. Fix the shell
`A ≤ e(p) ≤ A + η` on the side of `α`, so that `|e − α| ≤ 2η` and `|e| ≥ η`. Sum over the
columns `j₀ ≤ k₁ < j₁` with `p₁ = 2πk₁/L ∈ [2πj₀/L, 1/2]`; each column holds `≳ ηL/sin p₁`
grid points, and at each point one of the four sign choices gives the weight `w₀` (hypothesis
`hQ`). Then `γ w₀ (log j₁ − log j₀) ≤ 153600 η a₀`. -/
private lemma zg_core {L : ℕ} [NeZero L] (z : ℂ) (γ : ℝ) (hγ : 0 < γ) (hη : 0 < z.im)
    (hnorm : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1)
    (ξ : Site L) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L) (hτ₂ : τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L)
    (ε : ℝ) (hε : |z.re| + 3 * z.im ≤ ε) (hηL : 30 ≤ z.im * L)
    (j₀ j₁ : ℕ) (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁) (hP : 32 * ε ≤ (2 * π * j₀ / L) ^ 2)
    (hj₁ : 2 * π * j₁ / L ≤ 1 / 2) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : w₀ ≤ 1)
    (hQ : ∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
      Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
      z.im ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| → |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
      w₀ * z.im ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
        Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
        (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) :
    γ * w₀ * (Real.log j₁ - Real.log j₀) ≤
      153600 * z.im * (1 - (freePhat L γ z ξ).re) := by
  have hpi : 0 < π := Real.pi_pos
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨f, hf⟩ : ∃ f : Site L → ℝ, ∀ k, f k = Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) := ⟨_, fun k => rfl⟩
  have hf0 : ∀ k, 0 ≤ f k := fun k => by rw [hf]; exact Complex.normSq_nonneg _
  have ha₀ : 1 - (freePhat L γ z ξ).re = γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, f k) := by
    have hid := (zg_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hnorm ξ).1
    rw [zg_freePhat_re, hid]
    simp only [hf]
  obtain ⟨F, hF⟩ : ∃ F : Site L → ℝ, ∀ k : Site L,
      F k = f (k.1, k.2) + f (-k.1, k.2) + f (k.1, -k.2) + f (-k.1, -k.2) := ⟨_, fun k => rfl⟩
  have hF0 : ∀ k, 0 ≤ F k := fun k => by
    rw [hF]
    exact add_nonneg (add_nonneg (add_nonneg (hf0 _) (hf0 _)) (hf0 _)) (hf0 _)
  have hsym : ∑ k, F k = 4 * ∑ k, f k := by
    have e0 : ∑ k : Site L, f (k.1, k.2) = ∑ k, f k := rfl
    have e1 : ∑ k : Site L, f (-k.1, k.2) = ∑ k, f k :=
      Fintype.sum_equiv ((Equiv.neg (ZMod L)).prodCongr (Equiv.refl _)) _ _ fun k => rfl
    have e2 : ∑ k : Site L, f (k.1, -k.2) = ∑ k, f k :=
      Fintype.sum_equiv ((Equiv.refl (ZMod L)).prodCongr (Equiv.neg _)) _ _ fun k => rfl
    have e3 : ∑ k : Site L, f (-k.1, -k.2) = ∑ k, f k :=
      Fintype.sum_equiv ((Equiv.neg (ZMod L)).prodCongr (Equiv.neg _)) _ _ fun k => rfl
    simp only [hF, Finset.sum_add_distrib, e0, e1, e2, e3]
    ring
  set η := z.im with hηdef
  set α := z.re with hαdef
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = if 0 ≤ α then α + η else α - 2 * η := ⟨_, rfl⟩
  have hAε : |A| + η ≤ ε := by
    rw [hA]
    split_ifs with hα
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ α + η)]
      rw [abs_of_nonneg hα] at hε; linarith
    · push Not at hα
      rw [abs_of_neg (by linarith : α - 2 * η < 0)]
      rw [abs_of_neg hα] at hε; linarith
  have hshell : ∀ e : ℝ, A ≤ e → e ≤ A + η → |e - α| ≤ 2 * η ∧ η ≤ |e| ∧ |e| ≤ ε := by
    intro e h1 h2
    rw [hA] at h1 h2
    split_ifs at h1 h2 with hα
    · have he : 0 ≤ e := by linarith
      rw [abs_of_nonneg hα] at hε
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_of_nonneg he]; linarith
      · rw [abs_of_nonneg he]; linarith
    · push Not at hα
      have he : e < 0 := by linarith
      rw [abs_of_neg hα] at hε
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_of_neg he]; linarith
      · rw [abs_of_neg he]; linarith
  have hPpos : 0 < 2 * π * j₀ / L := by
    have : (1 : ℝ) ≤ j₀ := by exact_mod_cast hj₀
    positivity
  have hcol : ∀ k₁ ∈ Finset.Ico j₀ j₁,
      η * L / (40 * Real.sin (2 * π * k₁ / L)) * (w₀ / (60 * η ^ 2)) ≤
        ∑ b : ZMod L, F ((k₁ : ZMod L), b) := by
    intro k₁ hk₁
    obtain ⟨hk₁a, hk₁b⟩ := Finset.mem_Ico.mp hk₁
    have hp₀ : 2 * π * j₀ / L ≤ 2 * π * k₁ / L := by
      have : (j₀ : ℝ) ≤ k₁ := by exact_mod_cast hk₁a
      gcongr
    have hp₁ : 2 * π * k₁ / L ≤ 1 / 2 := by
      refine le_trans ?_ hj₁
      have : (k₁ : ℝ) ≤ j₁ := by exact_mod_cast hk₁b.le
      gcongr
    have hk₁L : k₁ < L := by
      by_contra hc
      push Not at hc
      have : (L : ℝ) ≤ k₁ := by exact_mod_cast hc
      have h2 : 2 * π * k₁ / L ≥ 2 * π := by
        rw [ge_iff_le, le_div_iff₀ hLpos]; nlinarith
      linarith [Real.two_le_pi]
    have hfreq₁ : freq L (k₁ : ZMod L) = 2 * π * k₁ / L := by
      unfold freq; rw [ZMod.val_natCast_of_lt hk₁L]
    have hp0 : 0 < 2 * π * (k₁ : ℝ) / L := lt_of_lt_of_le hPpos hp₀
    have hsin : 8 * ε ≤ Real.sin (2 * π * k₁ / L) ^ 2 := by
      have h1 := Real.mul_le_sin hp0.le (by linarith [Real.two_le_pi])
      have h2 : (2 * π * k₁ / L) / 2 ≤ 2 / π * (2 * π * k₁ / L) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpi]; nlinarith
      have h3 := pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
      have h4 := pow_le_pow_left₀ hPpos.le hp₀ 2
      nlinarith
    obtain ⟨T, hTcard, hT⟩ := zg_column L (NeZero.pos L) A η ε _ hη hp0 hp₁ hAε hsin hηL
    have hpt : ∀ k₂ ∈ T, w₀ / (60 * η ^ 2) ≤ F ((k₁ : ZMod L), (k₂ : ZMod L)) := by
      intro k₂ hk₂
      obtain ⟨hk₂L, he₁, he₂, hs⟩ := hT k₂ hk₂
      have hfreq₂ : freq L (k₂ : ZMod L) = 2 * π * k₂ / L := by
        unfold freq; rw [ZMod.val_natCast_of_lt hk₂L]
      obtain ⟨hd, he, heε⟩ := hshell _ he₁ he₂
      have h1 := zg_F_point z hη ξ τ₁ τ₂ hτ₁ hτ₂ f hf (k₁ : ZMod L) (k₂ : ZMod L)
        (by rw [hfreq₁, hfreq₂]; exact hd)
      rw [hfreq₁, hfreq₂] at h1
      have h2 := hQ _ _ hp₀ hp₁ hs he heε
      have hη2 : 0 < η ^ 2 := by positivity
      have h3 : w₀ ≤ min 1 (4 * ((Real.cos (2 * π * k₁ / L) * (Real.cos τ₁ - 1) +
          Real.cos (2 * π * k₂ / L) * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin (2 * π * k₁ / L) * Real.sin τ₁) ^ 2 +
          (Real.sin (2 * π * k₂ / L) * Real.sin τ₂) ^ 2) / η ^ 2) :=
        le_min hw₁ (by rw [le_div_iff₀ hη2]; exact h2)
      have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 60 * η ^ 2)
      rw [hF]
      exact h4.trans h1
    have hw60 : 0 ≤ w₀ / (60 * η ^ 2) := by positivity
    calc η * L / (40 * Real.sin (2 * π * k₁ / L)) * (w₀ / (60 * η ^ 2))
        ≤ (T.card : ℝ) * (w₀ / (60 * η ^ 2)) := mul_le_mul_of_nonneg_right hTcard hw60
      _ = ∑ _k₂ ∈ T, w₀ / (60 * η ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k₂ ∈ T, F ((k₁ : ZMod L), (k₂ : ZMod L)) := Finset.sum_le_sum hpt
      _ ≤ ∑ b : ZMod L, F ((k₁ : ZMod L), b) :=
          zg_sum_nat (fun b => F ((k₁ : ZMod L), b)) (fun b => hF0 _) T
            (fun k hk => (hT k hk).1)
  have hrow : ∀ k₁ ∈ Finset.Ico j₀ j₁, (L : ℝ) ^ 2 * w₀ / (19200 * η) * (1 / (k₁ : ℝ)) ≤
      η * L / (40 * Real.sin (2 * π * k₁ / L)) * (w₀ / (60 * η ^ 2)) := by
    intro k₁ hk₁
    obtain ⟨hk₁a, -⟩ := Finset.mem_Ico.mp hk₁
    have hk0 : (0 : ℝ) < k₁ := by
      have : 1 ≤ k₁ := hj₀.trans hk₁a
      exact_mod_cast this
    have hp0 : 0 < 2 * π * (k₁ : ℝ) / L := by positivity
    have hs0 : 0 < Real.sin (2 * π * k₁ / L) := by
      refine Real.sin_pos_of_pos_of_lt_pi hp0 ?_
      have : 2 * π * (k₁ : ℝ) / L ≤ 2 * π * j₁ / L := by
        have : (k₁ : ℝ) ≤ j₁ := by exact_mod_cast (Finset.mem_Ico.mp hk₁).2.le
        gcongr
      linarith [Real.two_le_pi]
    have hs1 : Real.sin (2 * π * k₁ / L) ≤ 8 * k₁ / L := by
      refine (Real.sin_le hp0.le).trans ?_
      rw [div_le_div_iff_of_pos_right hLpos]; nlinarith
    have e : (L : ℝ) ^ 2 * w₀ / (19200 * η) * (1 / (k₁ : ℝ)) =
        η * L / (40 * (8 * k₁ / L)) * (w₀ / (60 * η ^ 2)) := by
      field_simp; ring
    rw [e]
    have hw : 0 ≤ w₀ / (60 * η ^ 2) := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hw
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hH := zg_harmonic j₀ j₁ hj₀ hj
  have hK : 0 ≤ (L : ℝ) ^ 2 * w₀ / (19200 * η) := by positivity
  have htot : (L : ℝ) ^ 2 * w₀ / (19200 * η) * (Real.log j₁ - Real.log j₀) ≤ ∑ k, F k := by
    calc (L : ℝ) ^ 2 * w₀ / (19200 * η) * (Real.log j₁ - Real.log j₀)
        ≤ (L : ℝ) ^ 2 * w₀ / (19200 * η) * ∑ k₁ ∈ Finset.Ico j₀ j₁, (1 / (k₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hH hK
      _ = ∑ k₁ ∈ Finset.Ico j₀ j₁, (L : ℝ) ^ 2 * w₀ / (19200 * η) * (1 / (k₁ : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k₁ ∈ Finset.Ico j₀ j₁, ∑ b : ZMod L, F ((k₁ : ZMod L), b) :=
          Finset.sum_le_sum fun k₁ hk₁ => (hrow k₁ hk₁).trans (hcol k₁ hk₁)
      _ ≤ ∑ a : ZMod L, ∑ b : ZMod L, F (a, b) := by
          refine zg_sum_nat (fun a => ∑ b, F (a, b))
            (fun a => Finset.sum_nonneg fun b _ => hF0 _) _ fun k hk => ?_
          obtain ⟨-, hk2⟩ := Finset.mem_Ico.mp hk
          by_contra hc
          push Not at hc
          have h1 : (L : ℝ) ≤ j₁ := by exact_mod_cast (hc.trans hk2.le)
          have h2 : 2 * π ≤ 2 * π * j₁ / L := by
            rw [le_div_iff₀ hLpos]; nlinarith
          linarith [Real.two_le_pi]
      _ = ∑ k, F k := (Fintype.sum_prod_type _).symm
  rw [ha₀]
  have hsumf : ∑ k, f k = (∑ k, F k) / 4 := by linarith
  rw [hsumf]
  have e : γ * w₀ * (Real.log j₁ - Real.log j₀) = 153600 * η * (γ / 2 * (((L : ℝ) ^ 2)⁻¹ *
      ((L : ℝ) ^ 2 * w₀ / (19200 * η) * (Real.log j₁ - Real.log j₀) / 4))) := by
    field_simp; ring
  rw [e]
  gcongr

/-! ### The weight of the best sign choice -/

/-- `sin² x ≥ x²/4` for `|x| ≤ π/2`. -/
private lemma zg_sin_sq_ge (x : ℝ) (hx : |x| ≤ π / 2) : x ^ 2 / 4 ≤ Real.sin x ^ 2 := by
  have h1 := Real.mul_le_sin (abs_nonneg x) hx
  have h2 : |x| / 2 ≤ 2 / π * |x| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_le_four, abs_nonneg x]
  have h3 : Real.sin |x| ^ 2 = Real.sin x ^ 2 := by
    rcases abs_choice x with h | h <;> rw [h]
    rw [Real.sin_neg, neg_sq]
  have h4 := pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
  rw [h3, div_pow, sq_abs] at h4
  linarith

/-- The sine coefficients: if `|τ₁|, |τ₂| ≤ π/2`, `0 ≤ p₁ ≤ π/2` and `sin² p₁ ≤ 2 sin² p₂`, then
`4(a² + b₁² + b₂²) ≥ p₁²|τ|²/8`. -/
private lemma zg_caseA (p₁ p₂ τ₁ τ₂ : ℝ) (h0 : 0 ≤ p₁) (hp : p₁ ≤ π / 2)
    (hs : Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2) (hτ₁ : |τ₁| ≤ π / 2) (hτ₂ : |τ₂| ≤ π / 2) :
    p₁ ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) / 8 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
      Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  have hp1 : p₁ ^ 2 / 4 ≤ Real.sin p₁ ^ 2 := zg_sin_sq_ge p₁ (by rwa [abs_of_nonneg h0])
  have ht1 := zg_sin_sq_ge τ₁ hτ₁
  have ht2 := zg_sin_sq_ge τ₂ hτ₂
  have hb : Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) ≤
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg (Real.sin τ₁), sq_nonneg (Real.sin τ₂), sq_nonneg (Real.sin p₁),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.sin τ₂))]
  have h2 : p₁ ^ 2 / 4 / 2 * (τ₁ ^ 2 / 4 + τ₂ ^ 2 / 4) ≤
      Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) := by
    gcongr
  have h3 := sq_nonneg (Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1))
  have e : p₁ ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) / 8 = 4 * (p₁ ^ 2 / 4 / 2 * (τ₁ ^ 2 / 4 + τ₂ ^ 2 / 4)) := by
    ring
  rw [e]
  linarith

/-- The constant coefficient `a = C(c₁ − 1) + (e/2 − C)(c₂ − 1)` when `c₁ = cos τ₁`,
`c₂ = cos τ₂` are within `δ` of `±1`, not both near `1`: `η² ≤ 4a²`. -/
private lemma zg_caseB_real (C e c₁ c₂ η δ : ℝ) (hC : 7 / 8 ≤ C) (hC1 : C ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (he₁ : η ≤ |e|) (he₂ : |e| ≤ 1 / 100) (hδ : 0 ≤ δ) (hδη : δ ≤ η / 4)
    (hc₁' : -1 ≤ c₁) (hc₂ : c₂ ≤ 1) (hc₂' : -1 ≤ c₂)
    (h₁ : c₁ ≤ -(1 - δ) ∨ 1 - δ ≤ c₁) (h₂ : c₂ ≤ -(1 - δ) ∨ 1 - δ ≤ c₂)
    (h : c₁ ≤ -(1 - δ) ∨ c₂ ≤ -(1 - δ)) :
    η ^ 2 ≤ 4 * (C * (c₁ - 1) + (e / 2 - C) * (c₂ - 1)) ^ 2 := by
  have heb := abs_le.mp he₂
  have e0 : C * (c₁ - 1) + (e / 2 - C) * (c₂ - 1) = C * (c₁ - c₂) + e / 2 * (c₂ - 1) := by ring
  suffices hs : η / 2 ≤ |C * (c₁ - c₂) + e / 2 * (c₂ - 1)| by
    rw [e0]
    have := pow_le_pow_left₀ (by positivity) hs 2
    rw [sq_abs] at this
    nlinarith
  have hb1 : e * (1 - c₂) ≤ 1 / 100 * 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 100 - e) (by linarith : (0 : ℝ) ≤ 1 - c₂)]
  have hb2 : -(1 / 100 * 2) ≤ e * (1 - c₂) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e + 1 / 100) (by linarith : (0 : ℝ) ≤ 1 - c₂)]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · -- both cosines near `−1`
    have hd1 : C * (c₁ - c₂) ≤ δ := by
      have := mul_le_mul_of_nonneg_left (show c₁ - c₂ ≤ δ by linarith) (by linarith : 0 ≤ C)
      nlinarith
    have hd2 : -δ ≤ C * (c₁ - c₂) := by
      have := mul_le_mul_of_nonneg_left (show -δ ≤ c₁ - c₂ by linarith) (by linarith : 0 ≤ C)
      nlinarith
    rcases le_or_gt 0 e with he | he
    · rw [abs_of_nonneg he] at he₁
      have h3 : e / 2 * (c₂ - 1) ≤ e / 2 * (δ - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : e / 2 * (δ - 2) ≤ η / 2 * (δ - 2) :=
        mul_le_mul_of_nonpos_right (by linarith) (by linarith)
      have h5 : η * δ ≤ δ := by nlinarith
      have hneg : C * (c₁ - c₂) + e / 2 * (c₂ - 1) ≤ -(η / 2) := by nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_neg he] at he₁
      have h3 : e / 2 * (δ - 2) ≤ e / 2 * (c₂ - 1) :=
        mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      have h4 : -η / 2 * (δ - 2) ≤ e / 2 * (δ - 2) :=
        mul_le_mul_of_nonpos_right (by linarith) (by linarith)
      have h5 : η * δ ≤ δ := by nlinarith
      have hpos : η / 2 ≤ C * (c₁ - c₂) + e / 2 * (c₂ - 1) := by nlinarith
      rw [abs_of_pos (by linarith)]
      exact hpos
  · -- `c₁` near `−1`, `c₂` near `1`
    have h3 : C * (c₁ - c₂) ≤ 7 / 8 * (c₁ - c₂) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C - 7 / 8) (by linarith : (0 : ℝ) ≤ c₂ - c₁)]
    have hneg : C * (c₁ - c₂) + e / 2 * (c₂ - 1) ≤ -1 := by nlinarith
    rw [abs_of_neg (by linarith)]
    linarith
  · -- `c₁` near `1`, `c₂` near `−1`
    have h3 : 7 / 8 * (c₁ - c₂) ≤ C * (c₁ - c₂) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C - 7 / 8) (by linarith : (0 : ℝ) ≤ c₁ - c₂)]
    have hpos : 1 ≤ C * (c₁ - c₂) + e / 2 * (c₂ - 1) := by nlinarith
    rw [abs_of_pos (by linarith)]
    linarith
  · exfalso
    rcases h with h | h <;> linarith

set_option maxHeartbeats 1000000 in
-- the two sign regimes are closed by many `nlinarith` steps
/-- The weight `1` of the best sign choice, uniformly in the shift: if `P ≤ p₁ ≤ 1/2`,
`32ε ≤ P²` and `8η² ≤ P²|τ|²`, then `η² ≤ 4(a² + b₁² + b₂²)` on the shell. -/
private lemma zg_hQ_unif (p₁ p₂ τ₁ τ₂ η ε P : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hP : 0 < P)
    (hPp : P ≤ p₁) (hp : p₁ ≤ 1 / 2) (hs : Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2)
    (he₁ : η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂|)
    (he₂ : |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε) (hεP : 32 * ε ≤ P ^ 2) (hηε : 3 * η ≤ ε)
    (hτ₁ : |τ₁| ≤ π) (hτ₂ : |τ₂| ≤ π) (hv : 8 * η ^ 2 ≤ P ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2)) :
    1 * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  rw [one_mul]
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hp0 : 0 ≤ p₁ := hP.le.trans hPp
  have hpπ : p₁ ≤ π / 2 := by linarith
  have hsp : p₁ ^ 2 / 4 ≤ Real.sin p₁ ^ 2 := zg_sin_sq_ge p₁ (by rwa [abs_of_nonneg hp0])
  have hPp2 : P ^ 2 ≤ p₁ ^ 2 := pow_le_pow_left₀ hP.le hPp 2
  have hQa := sq_nonneg (Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1))
  have hQb : Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) ≤
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg (Real.sin τ₁), sq_nonneg (Real.sin τ₂), sq_nonneg (Real.sin p₁),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.sin τ₂))]
  have hQb0 : 0 ≤ (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    positivity
  by_cases hA : |τ₁| ≤ π / 2 ∧ |τ₂| ≤ π / 2
  · have h1 := zg_caseA p₁ p₂ τ₁ τ₂ hp0 hpπ hs hA.1 hA.2
    have h2 : P ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) ≤ p₁ ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) :=
      mul_le_mul_of_nonneg_right hPp2 (by positivity)
    linarith
  · by_cases hB : 2 * η ^ 2 / P ^ 2 ≤ Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2
    · have h1 : p₁ ^ 2 / 8 * (2 * η ^ 2 / P ^ 2) ≤
          Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) :=
        mul_le_mul (by linarith) hB (by positivity) (by positivity)
      have h2 : η ^ 2 / 4 ≤ p₁ ^ 2 / 8 * (2 * η ^ 2 / P ^ 2) := by
        have e : p₁ ^ 2 / 8 * (2 * η ^ 2 / P ^ 2) = (p₁ ^ 2 / P ^ 2) * (η ^ 2 / 4) := by
          field_simp; ring
        rw [e]
        have : 1 ≤ p₁ ^ 2 / P ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith [sq_nonneg η]
      linarith
    · push Not at hB
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * η ^ 2 / P ^ 2 := ⟨_, rfl⟩
      rw [← hδ] at hB
      have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
      have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) he₂
      have hδη : δ ≤ η / 4 := by
        rw [hδ, div_le_iff₀ (by positivity)]
        nlinarith
      have hp2 : p₁ ^ 2 ≤ 1 / 4 := by nlinarith
      have hδ1 : δ ≤ 1 / 10 := by linarith
      have hs₁ : Real.sin τ₁ ^ 2 < δ := by linarith [sq_nonneg (Real.sin τ₂)]
      have hs₂ : Real.sin τ₂ ^ 2 < δ := by linarith [sq_nonneg (Real.sin τ₁)]
      have hcos : ∀ τ : ℝ, |τ| ≤ π → Real.sin τ ^ 2 < δ →
          (|τ| ≤ π / 2 → 1 - δ ≤ Real.cos τ) ∧ (π / 2 < |τ| → Real.cos τ ≤ -(1 - δ)) := by
        intro τ hτ hsτ
        have hc2 : 1 - δ ≤ Real.cos τ ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ]
        have hcabs : Real.cos |τ| = Real.cos τ := Real.cos_abs τ
        have hc1 := Real.cos_le_one τ
        have hc1' := Real.neg_one_le_cos τ
        constructor
        · intro h
          have h0 : 0 ≤ Real.cos τ :=
            hcabs ▸ Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg τ]) h
          nlinarith
        · intro h
          have h0 : Real.cos τ ≤ 0 :=
            hcabs ▸ Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith)
          nlinarith
      have hc₁ := hcos τ₁ hτ₁ hs₁
      have hc₂ := hcos τ₂ hτ₂ hs₂
      have hC : 7 / 8 ≤ Real.cos p₁ := by
        have := Real.one_sub_sq_div_two_le_cos (x := p₁)
        nlinarith
      have he₂' : |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ 1 / 100 := by nlinarith
      have key := zg_caseB_real (Real.cos p₁) (2 * Real.cos p₁ + 2 * Real.cos p₂)
        (Real.cos τ₁) (Real.cos τ₂) η δ hC (Real.cos_le_one _) hη hη1 he₁ he₂' hδ0 hδη
        (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _)
        (by
          rcases le_or_gt |τ₁| (π / 2) with h | h
          · exact Or.inr (hc₁.1 h)
          · exact Or.inl (hc₁.2 h))
        (by
          rcases le_or_gt |τ₂| (π / 2) with h | h
          · exact Or.inr (hc₂.1 h)
          · exact Or.inl (hc₂.2 h))
        (by
          rcases not_and_or.mp hA with h | h
          · exact Or.inl (hc₁.2 (not_le.mp h))
          · exact Or.inr (hc₂.2 (not_le.mp h)))
      have e : (2 * Real.cos p₁ + 2 * Real.cos p₂) / 2 - Real.cos p₁ = Real.cos p₂ := by ring
      rw [e] at key
      linarith

/-! ### The column ranges -/

/-- The columns `p₁ ∈ [1/4, 1/2]`: with `j₀ = ⌈L/(8π)⌉`, `j₁ = ⌊L/(4π)⌋` and `L ≥ 80π`,
`log j₁ − log j₀ ≥ 1/3`. -/
private lemma zg_index_small (L : ℕ) (hL : 80 * π ≤ L) :
    1 ≤ ⌈(L : ℝ) / (8 * π)⌉₊ ∧ ⌈(L : ℝ) / (8 * π)⌉₊ ≤ ⌊(L : ℝ) / (4 * π)⌋₊ ∧
      1 / 4 ≤ 2 * π * (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ) / L ∧
      2 * π * (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) / L ≤ 1 / 2 ∧
      1 / 3 ≤ Real.log (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) - Real.log (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ) := by
  have hpi : 0 < π := Real.pi_pos
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (L : ℝ) / (8 * π) := ⟨_, rfl⟩
  have hX10 : 10 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have e2 : (L : ℝ) / (4 * π) = 2 * X := by rw [hX]; field_simp; ring
  rw [← hX, e2]
  have h0 := Nat.le_ceil X
  have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
  have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X)
  have h3 := Nat.lt_floor_add_one (2 * X)
  have hj0 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hc0 : (0 : ℝ) < (⌈X⌉₊ : ℕ) := by positivity
  have hlt : ((⌈X⌉₊ : ℕ) : ℝ) < (⌊2 * X⌋₊ : ℕ) := by linarith
  have hL8 : (L : ℝ) = 8 * π * X := by rw [hX]; field_simp
  refine ⟨hj0, by exact_mod_cast hlt.le, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hLpos, hL8]; nlinarith
  · rw [div_le_iff₀ hLpos, hL8]; nlinarith
  · have hf0 : (0 : ℝ) < (⌊2 * X⌋₊ : ℕ) := by linarith
    rw [← Real.log_div hf0.ne' hc0.ne']
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hf0 hc0)
    have h5 : ((⌈X⌉₊ : ℕ) : ℝ) / (⌊2 * X⌋₊ : ℕ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hf0]; linarith
    rw [inv_div] at h4
    linarith

/-- The columns `p₁ ∈ [3/u, 1/2]`: with `j₀ = ⌈3L/(2πu)⌉`, `j₁ = ⌊L/(4π)⌋`, `u ≥ 49` and
`L ≥ 4π(7 + u)`, `log j₁ − log j₀ ≥ (log u)/2`. -/
private lemma zg_index (L : ℕ) (u : ℝ) (hu : 49 ≤ u) (hL : 4 * π * (7 + u) ≤ L) :
    1 ≤ ⌈3 * (L : ℝ) / (2 * π * u)⌉₊ ∧ ⌈3 * (L : ℝ) / (2 * π * u)⌉₊ ≤ ⌊(L : ℝ) / (4 * π)⌋₊ ∧
      3 / u ≤ 2 * π * (⌈3 * (L : ℝ) / (2 * π * u)⌉₊ : ℕ) / L ∧
      2 * π * (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) / L ≤ 1 / 2 ∧
      Real.log u / 2 ≤
        Real.log (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) - Real.log (⌈3 * (L : ℝ) / (2 * π * u)⌉₊ : ℕ) := by
  have hpi : 0 < π := Real.pi_pos
  have hu0 : 0 < u := by linarith
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (L : ℝ) / (4 * π) := ⟨_, rfl⟩
  have hZ7 : 7 + u ≤ Z := by rw [hZ, le_div_iff₀ (by positivity)]; linarith
  have eX : 3 * (L : ℝ) / (2 * π * u) = 6 * Z / u := by rw [hZ]; field_simp; ring
  have hLZ : (L : ℝ) = 4 * π * Z := by rw [hZ]; field_simp
  rw [← hZ, eX]
  have hX0 : 0 < 6 * Z / u := by
    have : 0 < Z := by linarith
    positivity
  have h0 := Nat.le_ceil (6 * Z / u)
  have h1 := Nat.ceil_lt_add_one hX0.le
  have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ Z)
  have h3 := Nat.lt_floor_add_one Z
  have hj0 : 1 ≤ ⌈6 * Z / u⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hX0).ne'
  have hc0 : (0 : ℝ) < (⌈6 * Z / u⌉₊ : ℕ) := by positivity
  have huX : u * (6 * Z / u) = 6 * Z := by field_simp
  have hkey : u * (⌈6 * Z / u⌉₊ : ℕ) < 7 * (⌊Z⌋₊ : ℕ) := by
    have := mul_lt_mul_of_pos_left h1 hu0
    nlinarith
  have hlt : ((⌈6 * Z / u⌉₊ : ℕ) : ℝ) < (⌊Z⌋₊ : ℕ) := by nlinarith
  refine ⟨hj0, by exact_mod_cast hlt.le, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hu0 hLpos, hLZ]
    have := mul_le_mul_of_nonneg_left h0 hu0.le
    nlinarith
  · rw [div_le_iff₀ hLpos, hLZ]; nlinarith
  · have hf0 : (0 : ℝ) < (⌊Z⌋₊ : ℕ) := by linarith
    rw [← Real.log_div hf0.ne' hc0.ne']
    have h4 : u / 7 ≤ ((⌊Z⌋₊ : ℕ) : ℝ) / (⌈6 * Z / u⌉₊ : ℕ) := by
      rw [div_le_div_iff₀ (by norm_num) hc0]; linarith
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_div hu0.ne' (by norm_num)] at h5
    have h6 : Real.log 49 = 2 * Real.log 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h7 := Real.log_le_log (by norm_num) hu
    linarith

/-! ### The three ranges of `v` -/

/-- The range `v ≤ 49` (inside `v ≤ t`): the columns `p₁ ∈ [1/4, 1/2]` with weight
`v²/2401` give `c log(1 + v²) ≤ Y a₀`. -/
private lemma zg_range_small (L : ℕ) (t v Y a₀ η ε τ₁ τ₂ : ℝ) (ht49 : 49 ≤ t)
    (hη : 0 < η) (hε32 : 32 * ε * t ^ 2 ≤ 9)
    (htη : t * η ≤ 1) (hLt : 4 * π * (7 + t) ≤ L) (hv0 : 0 ≤ v)
    (hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * η ^ 2)
    (hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * Y * a₀)
    (hvt : v ≤ t) (hv49 : v ≤ 49) :
    1 / 6144000000 * Real.log (1 + v ^ 2) ≤ a₀ * Y := by
  have hpi : 0 < π := Real.pi_pos
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hvη : v * η ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hvt hη.le) htη
  have hvη2 : v ^ 2 * η ^ 2 ≤ 1 := by
    have := pow_le_one₀ (by positivity) hvη (n := 2)
    rwa [mul_pow] at this
  have hτs : |τ₁| ≤ π / 2 ∧ |τ₂| ≤ π / 2 := by
    have h1 : |τ₁| ≤ 1 := (sq_le_one_iff_abs_le_one τ₁).mp (by nlinarith [sq_nonneg τ₂])
    have h2 : |τ₂| ≤ 1 := (sq_le_one_iff_abs_le_one τ₂).mp (by nlinarith [sq_nonneg τ₁])
    constructor <;> linarith
  have hlog1 : Real.log (1 + v ^ 2) ≤ v ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + v ^ 2)
    linarith
  have ht2 : 2401 ≤ t ^ 2 := by nlinarith
  obtain ⟨hj₀, hj, hP4, hj₁, hH⟩ := zg_index_small L (by nlinarith)
  have hP : 32 * ε ≤ (2 * π * (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ) / L) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hP4 2
    nlinarith
  have h := hred _ _ (v ^ 2 / 2401) hj₀ hj hP hj₁ (by positivity) (by nlinarith)
    (fun p₁ p₂ hp₀ hp₁ hs _ _ => by
      have hp14 : 1 / 4 ≤ p₁ := hP4.trans hp₀
      have h1 := zg_caseA p₁ p₂ τ₁ τ₂ (by linarith) (by linarith) hs hτs.1 hτs.2
      rw [hττ] at h1
      have hp16 : 1 / 16 ≤ p₁ ^ 2 := by nlinarith
      have h2 : 1 / 16 * (v ^ 2 * η ^ 2) ≤ p₁ ^ 2 * (v ^ 2 * η ^ 2) :=
        mul_le_mul_of_nonneg_right hp16 (by positivity)
      have h3 : 0 ≤ v ^ 2 * η ^ 2 := by positivity
      linarith)
  have h1 : v ^ 2 / 2401 * (1 / 3) ≤ v ^ 2 / 2401 *
      (Real.log (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) - Real.log (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ)) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hv2 := sq_nonneg v
  linarith

/-- The range `49 < v ≤ t`: the columns `p₁ ∈ [3/v, 1/2]` with weight `1` give
`c log(1 + v²) ≤ Y a₀`. -/
private lemma zg_range_log (L : ℕ) (t v Y a₀ η ε τ₁ τ₂ : ℝ)
    (hη : 0 < η) (hε0 : 0 ≤ ε) (hε32 : 32 * ε * t ^ 2 ≤ 9)
    (htη : t * η ≤ 1) (hLt : 4 * π * (7 + t) ≤ L) (hv0 : 0 ≤ v)
    (hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * η ^ 2)
    (hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * Y * a₀)
    (hvt : v ≤ t) (hv49 : 49 < v) :
    1 / 6144000000 * Real.log (1 + v ^ 2) ≤ a₀ * Y := by
  have hpi : 0 < π := Real.pi_pos
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hvη : v * η ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hvt hη.le) htη
  have hvη2 : v ^ 2 * η ^ 2 ≤ 1 := by
    have := pow_le_one₀ (by positivity) hvη (n := 2)
    rwa [mul_pow] at this
  have hτs : |τ₁| ≤ π / 2 ∧ |τ₂| ≤ π / 2 := by
    have h1 : |τ₁| ≤ 1 := (sq_le_one_iff_abs_le_one τ₁).mp (by nlinarith [sq_nonneg τ₂])
    have h2 : |τ₂| ≤ 1 := (sq_le_one_iff_abs_le_one τ₂).mp (by nlinarith [sq_nonneg τ₁])
    constructor <;> linarith
  have hLv : 4 * π * (7 + v) ≤ L := le_trans (by nlinarith) hLt
  obtain ⟨hj₀, hj, hP3, hj₁, hH⟩ := zg_index L v hv49.le hLv
  have hv0' : 0 < v := by linarith
  have hP : 32 * ε ≤ (2 * π * (⌈3 * (L : ℝ) / (2 * π * v)⌉₊ : ℕ) / L) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hP3 2
    have h2 : 32 * ε ≤ (3 / v) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : v ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hv0 hvt 2
      nlinarith
    linarith
  have h := hred _ _ 1 hj₀ hj hP hj₁ zero_le_one le_rfl
    (fun p₁ p₂ hp₀ hp₁ hs _ _ => by
      have h0 : 3 / v ≤ p₁ := hP3.trans hp₀
      have hp0 : 0 ≤ p₁ := le_trans (by positivity) h0
      have h1 := zg_caseA p₁ p₂ τ₁ τ₂ hp0 (by linarith) hs hτs.1 hτs.2
      rw [hττ] at h1
      have h3 : 3 ≤ p₁ * v := by rwa [div_le_iff₀ hv0'] at h0
      have h4 : 9 ≤ (p₁ * v) ^ 2 := by nlinarith
      have h5 : 9 * η ^ 2 ≤ (p₁ * v) ^ 2 * η ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have e : p₁ ^ 2 * (v ^ 2 * η ^ 2) / 8 = (p₁ * v) ^ 2 * η ^ 2 / 8 := by ring
      rw [e] at h1
      nlinarith)
  have hlogv : Real.log (1 + v ^ 2) ≤ 3 * Real.log v := by
    have h1 : 1 + v ^ 2 ≤ v ^ 3 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  linarith

/-- The range `v > t`: the columns `p₁ ∈ [3/t, 1/2]` with weight `1` give `c ≤ a₀`. -/
private lemma zg_range_unif (L : ℕ) (t v Y a₀ η ε τ₁ τ₂ : ℝ) (ht49 : 49 ≤ t) (hY0 : 0 < Y)
    (hη : 0 < η) (hη1 : η ≤ 1) (hηε : 3 * η ≤ ε) (hε32 : 32 * ε * t ^ 2 ≤ 9)
    (hLt : 4 * π * (7 + t) ≤ L)
    (hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * η ^ 2) (hτ₁π : |τ₁| ≤ π) (hτ₂π : |τ₂| ≤ π)
    (hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * Y * a₀)
    (hYlog : Y ≤ 20000 * Real.log t) (hvt : t < v) :
    1 / 6144000000 ≤ a₀ := by
  have hpi : 0 < π := Real.pi_pos
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  obtain ⟨hj₀, hj, hP3, hj₁, hH⟩ := zg_index L t ht49 hLt
  have ht0 : 0 < t := by linarith
  have hPpos : 0 < 2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L := by
    have : (1 : ℝ) ≤ (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) := by exact_mod_cast hj₀
    have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLt
    positivity
  have hP : 32 * ε ≤ (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hP3 2
    have h2 : 32 * ε ≤ (3 / t) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]; linarith
    linarith
  have h := hred _ _ 1 hj₀ hj hP hj₁ zero_le_one le_rfl
    (fun p₁ p₂ hp₀ hp₁ hs he₁ he₂ => by
      refine zg_hQ_unif p₁ p₂ τ₁ τ₂ η ε _ hη hη1 hPpos hp₀ hp₁ hs he₁ he₂ hP hηε
        hτ₁π hτ₂π ?_
      rw [hττ]
      have h3 : 3 ≤ 2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v := by
        have h4 : 3 / t * t ≤ 2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v :=
          mul_le_mul hP3 hvt.le ht0.le hPpos.le
        rwa [div_mul_cancel₀ _ ht0.ne'] at h4
      have h4 : 9 ≤ (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v) ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ η ^ 2)
      have e : (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L) ^ 2 * (v ^ 2 * η ^ 2) =
          (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v) ^ 2 * η ^ 2 := by ring
      rw [e]
      have hη2 := sq_nonneg η
      linarith)
  have h1 : Real.log t / 2 ≤ 153600 * Y * a₀ := by linarith
  have h2 : 1 / 6144000000 * Y ≤ a₀ * Y := by nlinarith
  exact le_of_mul_le_mul_right h2 hY0


/-! ### The four estimates at a root of the free equation -/

/-- The two uniform gaps of (19.3) [ts:freq] at a root `m` of the free equation, `z = E + γm`:
if the density of the symbol is at least `h/(4π²)` on `0 < |s| ≤ |α| + η` and
`c ≤ h/(64π²Y) − π/(Lγ²Y³)`, then `1 − Re Q̂₀(ξ) ≥ c` and `1 + P̂₀(ξ) ≥ c`. -/
private lemma zg_uniform {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) (h c : ℝ)
    (hα : |((E : ℂ) + γ * m).re| + ((E : ℂ) + γ * m).im ≤ 2)
    (hdos : ∀ s : ℝ, s ≠ 0 → |s| ≤ |((E : ℂ) + γ * m).re| + ((E : ℂ) + γ * m).im →
      h / (4 * π ^ 2) ≤ dos s)
    (hc : c ≤ h / (64 * π ^ 2 * m.im) - π / (L * γ ^ 2 * m.im ^ 3)) (ξ : Site L) :
    c ≤ 1 - (freeQhat L γ ((E : ℂ) + γ * m) ξ).re ∧
      c ≤ 1 + (freePhat L γ ((E : ℂ) + γ * m) ξ).re := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hY : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hpi : 0 < π := Real.pi_pos
  have havg := zg_imSq_avg L ((E : ℂ) + γ * m) hη h hα hdos
  have hnorm := zg_normalization hγ hm
  set z : ℂ := (E : ℂ) + γ * m with hz
  set V : ℝ := ((L : ℝ) ^ 2)⁻¹ with hV
  set r : Site L → ℂ := fun k => ((dispersion L k : ℂ) - z)⁻¹ with hr
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hnorm' : γ * (V * ∑ k, Complex.normSq (r k)) = 1 := hnorm
  have hmain : c ≤ γ / 2 * (V * ∑ k, (r k).im ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left havg (by positivity))
    have e : γ / 2 * ((z.im * h / (8 * π ^ 2) - 8 * π / (L * z.im)) / (4 * z.im ^ 2)) =
        h / (64 * π ^ 2 * m.im) - π / (L * γ ^ 2 * m.im ^ 3) := by
      rw [hzim]
      have hY0 : m.im ≠ 0 := hY.ne'
      have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
      have hγ0 : γ ≠ 0 := hγ.ne'
      field_simp
      ring
    rw [e]
    exact hc
  have himnn : ∀ k, 0 ≤ (r k).im := by
    intro k
    simp only [hr, zg_inv_im]
    exact mul_nonneg hη.le (Complex.normSq_nonneg _)
  have hsq : ∀ (w : ℂ) (t : ℝ), 0 ≤ t → t ≤ |w.im| → t ^ 2 ≤ Complex.normSq w := by
    intro w t ht htw
    have h1 := pow_le_pow_left₀ ht htw 2
    rw [sq_abs] at h1
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg w.re]
  have hlow : ∀ f : Site L → ℂ, (∀ k, (r k).im ≤ |(f k).im|) →
      c ≤ γ / 2 * (V * ∑ k, Complex.normSq (f k)) := by
    intro f hf
    refine hmain.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    exact hsq _ _ (himnn k) (hf k)
  obtain ⟨-, hP, hQ⟩ := zg_parseval r hnorm' ξ
  constructor
  · rw [zg_freeQhat_re]
    change c ≤ 1 - γ * (V * ∑ k, (r k * r (k + ξ)).re)
    rw [hQ]
    refine hlow _ fun k => ?_
    refine le_trans ?_ (le_abs_self _)
    rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    linarith [himnn (k + ξ)]
  · rw [zg_freePhat_re]
    change c ≤ 1 + γ * (V * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re)
    rw [hP]
    refine hlow _ fun k => ?_
    refine le_trans ?_ (le_abs_self _)
    rw [Complex.add_im]
    linarith [himnn (k + ξ)]

/-- The upper bound `a₀(ξ) ≤ 4v²/Y` of (19.3) [ts:freq], `v = |ξ|/η`, at a root `m` of the free
equation, `z = E + γm`, with `η ≤ 1` and `Lη² ≥ 40π`. -/
private lemma zg_upper {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) (hη1 : ((E : ℂ) + γ * m).im ≤ 1)
    (h40 : 40 * π ≤ L * ((E : ℂ) + γ * m).im ^ 2) (ξ : Site L) :
    1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re ≤
      4 * (freqNorm L ξ / ((E : ℂ) + γ * m).im) ^ 2 / m.im := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hY0 : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hnorm := zg_normalization hγ hm
  set z : ℂ := (E : ℂ) + γ * m with hz
  have hid := (zg_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hnorm ξ).1
  rw [zg_freePhat_re, hid]
  refine (mul_le_mul_of_nonneg_left (zg_increment_avg L z hη hη1 (zg_sub_ne z hη) ξ)
    (by positivity)).trans ?_
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have herr : 2 * π / L * (80 / z.im ^ 5) ≤ 4 / z.im ^ 3 := by
    have e : 2 * π / L * (80 / z.im ^ 5) =
        4 / z.im ^ 3 * (40 * π / (L * z.im ^ 2)) := by
      have h1 := hη.ne'
      have h2 := hLpos.ne'
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact h40
  have h1 : γ / 2 * (freqNorm L ξ ^ 2 * (4 / z.im ^ 3 + 2 * π / L * (80 / z.im ^ 5))) ≤
      γ / 2 * (freqNorm L ξ ^ 2 * (4 / z.im ^ 3 + 4 / z.im ^ 3)) := by gcongr
  refine h1.trans_eq ?_
  rw [hzim]
  have hγ0 := hγ.ne'
  have hY0' := hY0.ne'
  field_simp
  ring

/-- The second moment of (19.3) [ts:freq]: at a root `m` of the free equation, `z = E + γm`,
with `η ≤ 1` and `Lη² ≥ 40π`, the shortest lift has `Σ_x γ|F_{0x}|²|x|² ≤ 4π²/(Yη²)`. -/
private lemma zg_moment {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) (hη1 : ((E : ℂ) + γ * m).im ≤ 1)
    (h40 : 40 * π ≤ L * ((E : ℂ) + γ * m).im ^ 2) :
    ∑ x : Site L, γ * ‖freeKernel L ((E : ℂ) + γ * m) 0 x‖ ^ 2 *
        ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2) ≤
      4 * π ^ 2 / (m.im * ((E : ℂ) + γ * m).im ^ 2) := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hY0 : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hup := zg_upper hγ hm hη1 h40
  have hnorm := zg_normalization hγ hm
  set z : ℂ := (E : ℂ) + γ * m with hz
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set P : Site L → ℝ := fun x => γ * ‖freeKernel L z 0 x‖ ^ 2 with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
  have hre : ∀ ξ : Site L, (freePhat L γ z ξ).re = ∑ x, P x * (phase L ξ x).re := by
    intro ξ
    rw [freePhat, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => Complex.re_ofReal_mul _ _
  have hmass : ∑ x, P x = 1 := by
    have h0 : ∀ x : Site L, (phase L 0 x).re = 1 := fun x => by simp [phase]
    have h1 := hre 0
    simp only [h0, mul_one] at h1
    rw [← h1, zg_freePhat_re]
    have h2 : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + 0) : ℂ) - z)⁻¹)).re =
        Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := by
      intro k
      rw [add_zero, Complex.mul_conj, Complex.ofReal_re]
    simp only [h2]
    exact hnorm
  have hcoord : ∀ (ξ : Site L) (d : Site L → ℕ),
      (∀ x, 8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (phase L ξ x).re) →
      freqNorm L ξ ≤ 2 * π / L →
      ∑ x, P x * (d x : ℝ) ^ 2 ≤ 4 * π ^ 2 / (2 * (m.im * z.im ^ 2)) := by
    intro ξ d hd hξ
    have h1 : 1 - (freePhat L γ z ξ).re ≤ 4 * (freqNorm L ξ / z.im) ^ 2 / m.im := hup ξ
    have h2 : 8 / (L : ℝ) ^ 2 * ∑ x, P x * (d x : ℝ) ^ 2 ≤
        1 - (freePhat L γ z ξ).re := by
      rw [hre, ← hmass, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 := mul_le_mul_of_nonneg_left (hd x) (hP0 x)
      calc 8 / (L : ℝ) ^ 2 * (P x * (d x : ℝ) ^ 2)
          = P x * (8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
        _ ≤ P x * (1 - (phase L ξ x).re) := h3
        _ = P x - P x * (phase L ξ x).re := by ring
    have h4 : 4 * (freqNorm L ξ / z.im) ^ 2 / m.im ≤ 4 * (2 * π / L / z.im) ^ 2 / m.im := by
      have h5 : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
      gcongr
    have h6 := h2.trans (h1.trans h4)
    have e : 4 * (2 * π / L / z.im) ^ 2 / m.im =
        8 / (L : ℝ) ^ 2 * (4 * π ^ 2 / (2 * (m.im * z.im ^ 2))) := by
      have h7 := hη.ne'
      have h8 := hY0.ne'
      have h9 := hLpos.ne'
      field_simp
      ring
    rw [e] at h6
    exact le_of_mul_le_mul_left h6 (by positivity)
  have h1 := hcoord (1, 0) (fun x => cyclicDist x.1 0) (fun x => by
    have e : phase L (1, 0) x = ZMod.stdAddChar x.1 := by
      simp only [phase, one_mul, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [e]; exact zg_one_sub_re_char x.1) (zg_freqNorm_unit L).1
  have h2 := hcoord (0, 1) (fun x => cyclicDist x.2 0) (fun x => by
    have e : phase L (0, 1) x = ZMod.stdAddChar x.2 := by
      simp only [phase, one_mul, zero_mul, AddChar.map_zero_eq_one]
    rw [e]; exact zg_one_sub_re_char x.2) (zg_freqNorm_unit L).2
  have e : 4 * π ^ 2 / (m.im * z.im ^ 2) =
      4 * π ^ 2 / (2 * (m.im * z.im ^ 2)) + 4 * π ^ 2 / (2 * (m.im * z.im ^ 2)) := by ring
  have e2 : ∑ x : Site L, γ * ‖freeKernel L z 0 x‖ ^ 2 *
      ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2) =
      (∑ x, P x * (cyclicDist x.1 0 : ℝ) ^ 2) + ∑ x, P x * (cyclicDist x.2 0 : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
  rw [e, e2]
  exact add_le_add h1 h2

/-- The lower bounds of (19.3) [ts:freq] from the shell of Lemma 3 [fr:gap], at a root `m` of the
free equation, `z = E + γm`, in a variable `t ≥ 49` with `Y ≤ 20000 log t`,
`32(|α| + 3η)t² ≤ 9`, `tη ≤ 1`, `ηL ≥ 30` and `L ≥ 4π(7 + t)`: with `v = |ξ|/η`,
`a₀ ≥ c log(1 + v²)/Y` for `v ≤ t` and `a₀ ≥ c` for `v > t`, where `c = 1/6144000000`. -/
private lemma zg_lower {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) (t : ℝ) (ht49 : 49 ≤ t) (hYlog : m.im ≤ 20000 * Real.log t)
    (hε32 : 32 * (|((E : ℂ) + γ * m).re| + 3 * ((E : ℂ) + γ * m).im) * t ^ 2 ≤ 9)
    (htη : t * ((E : ℂ) + γ * m).im ≤ 1) (hηL : 30 ≤ ((E : ℂ) + γ * m).im * L)
    (hLt : 4 * π * (7 + t) ≤ L) (ξ : Site L) :
    (freqNorm L ξ / ((E : ℂ) + γ * m).im ≤ t →
      1 / 6144000000 * Real.log (1 + (freqNorm L ξ / ((E : ℂ) + γ * m).im) ^ 2) / m.im ≤
        1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re) ∧
    (t < freqNorm L ξ / ((E : ℂ) + γ * m).im →
      1 / 6144000000 ≤ 1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re) := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hY0 : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hnorm := zg_normalization hγ hm
  obtain ⟨z, hz⟩ : ∃ z, z = (E : ℂ) + γ * m := ⟨_, rfl⟩
  rw [← hz] at hη hzim hnorm hε32 htη hηL ⊢
  obtain ⟨v, hv⟩ : ∃ v, v = freqNorm L ξ / z.im := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = 1 - (freePhat L γ z ξ).re := ⟨_, rfl⟩
  rw [← hv, ← ha₀]
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : ℝ, τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  have hfn : freqNorm L ξ ^ 2 = τ₁ ^ 2 + τ₂ ^ 2 := by rw [hτ₁, hτ₂]; exact zg_freqNorm_sq L ξ
  have hτ₁π : |τ₁| ≤ π := by rw [hτ₁]; exact zg_tau_abs ξ.1
  have hτ₂π : |τ₂| ≤ π := by rw [hτ₂]; exact zg_tau_abs ξ.2
  have hfn0 : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * z.im ^ 2 := by
    rw [← hfn, hv, div_pow]; field_simp
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |z.re| + 3 * z.im := ⟨_, rfl⟩
  rw [← hε] at hε32
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hηε : 3 * z.im ≤ ε := by rw [hε]; linarith [abs_nonneg z.re]
  have hη1 : z.im ≤ 1 := by nlinarith
  have hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        z.im ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * z.im ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * m.im * a₀ := by
    intro j₀ j₁ w₀ hj₀ hj hP hj₁ hw₀ hw₁ hQ
    have h := zg_core z γ hγ hη hnorm ξ τ₁ τ₂ hτ₁ hτ₂ ε (by rw [hε]) hηL j₀ j₁ hj₀ hj
      hP hj₁ w₀ hw₀ hw₁ hQ
    rw [← ha₀, hzim] at h
    have h2 : γ * (w₀ * (Real.log j₁ - Real.log j₀)) ≤ γ * (153600 * m.im * a₀) := by
      linarith
    exact le_of_mul_le_mul_left h2 hγ
  constructor
  · intro hvt
    rw [div_le_iff₀ hY0]
    rcases le_or_gt v 49 with hv49 | hv49
    · exact zg_range_small L t v m.im a₀ z.im ε τ₁ τ₂ ht49 hη hε32 htη hLt hv0 hττ hred hvt
        hv49
    · exact zg_range_log L t v m.im a₀ z.im ε τ₁ τ₂ hη hε0 hε32 htη hLt hv0 hττ hred hvt
        hv49
  · intro hvt
    exact zg_range_unif L t v m.im a₀ z.im ε τ₁ τ₂ ht49 hY0 hη hη1 hηε hε32 hLt hττ hτ₁π hτ₂π
      hred hYlog hvt

/-- `min(1, x)/2 ≤ log(1 + x)` for `x ≥ 0`. -/
private lemma zg_min_le_log (x : ℝ) (hx : 0 ≤ x) : min 1 x / 2 ≤ Real.log (1 + x) := by
  have hx1 : (0 : ℝ) < 1 + x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hx1
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [e] at h1
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    have : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx hx1 (by linarith)
    linarith
  · rw [min_eq_left h]
    have : 1 / 2 ≤ x / (1 + x) := by
      rw [div_le_div_iff₀ (by norm_num) hx1]; linarith
    linarith

/-! ### The estimates at one size -/

/-- The estimates of (19.3) [ts:freq] at one size, for a root `m` of the free equation at `γ` in
the rectangle of §19.1, `z = E + γm`: if `0 < |E| ≤ 1/50000`, `12C_ρ|E| ≤ 1` (`C_ρ` a constant of
the remainder of the density), `h_* = log(16/|E|) ≥ 40`, `γ ≤ |E|²/16`, `|α − E| ≤ γ`,
`h_*/(4π) ≤ Y ≤ h_*/π`, `Lγ² ≥ 1280` and `L ≥ 4π(7 + t)` with `t = (20|E|)^{−1/2}`, then
`Y ≥ 1`, the two uniform gaps hold with `c = 1/(128π)`, `a₀` has the shell lower bounds with
threshold `t` and `a₀ ≤ 4v²/Y`, and `E|X|² ≤ 4π²/(Yη²)`. -/
private lemma zg_point (Cρ : ℝ) (hCρ : 0 < Cρ)
    (hR : ∀ s : ℝ, 0 < |s| → |s| ≤ 2 →
      |dosRemainder s| ≤ Cρ * s ^ 2 * (1 + Real.log (4 / |s|)))
    {γ : ℝ} (hγ : 0 < γ) (L : ℕ) [NeZero L] {E : ℝ} {m : ℂ} (hm : FreeRoot L E γ m)
    (hE0 : 0 < |E|) (hE1 : |E| ≤ 1 / 50000) (hEC : 12 * Cρ * |E| ≤ 1)
    (hh : 40 ≤ Real.log (16 / |E|)) (hγE : γ ≤ |E| ^ 2 / 16)
    (hα : |((E : ℂ) + γ * m).re - E| ≤ γ)
    (hlo : Real.log (16 / |E|) / (4 * π) ≤ m.im) (hup : m.im ≤ Real.log (16 / |E|) / π)
    (hLq : 1280 ≤ L * γ ^ 2) (hLt : 4 * π * (7 + Real.sqrt (1 / (20 * |E|))) ≤ L) :
    1 ≤ m.im ∧
    (∀ ξ : Site L, 1 / (128 * π) ≤ 1 - (freeQhat L γ ((E : ℂ) + γ * m) ξ).re ∧
      1 / (128 * π) ≤ 1 + (freePhat L γ ((E : ℂ) + γ * m) ξ).re) ∧
    (∀ ξ : Site L,
      (freqNorm L ξ / ((E : ℂ) + γ * m).im ≤ Real.sqrt (1 / (20 * |E|)) →
        1 / 6144000000 * Real.log (1 + (freqNorm L ξ / ((E : ℂ) + γ * m).im) ^ 2) / m.im ≤
          1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re) ∧
      (Real.sqrt (1 / (20 * |E|)) < freqNorm L ξ / ((E : ℂ) + γ * m).im →
        1 / 6144000000 ≤ 1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re) ∧
      1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re ≤
        4 * (freqNorm L ξ / ((E : ℂ) + γ * m).im) ^ 2 / m.im) ∧
    ∑ x : Site L, γ * ‖freeKernel L ((E : ℂ) + γ * m) 0 x‖ ^ 2 *
        ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2) ≤
      4 * π ^ 2 / (m.im * ((E : ℂ) + γ * m).im ^ 2) := by
  have hpi : 0 < π := Real.pi_pos
  have hpi3 : 3 < π := Real.pi_gt_three
  have hpi' : π < 3.15 := Real.pi_lt_d2
  have hl2' := Real.log_two_lt_d9
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hη0 : 0 < ((E : ℂ) + γ * m).im := hm.1
  obtain ⟨h, hhdef⟩ : ∃ h, h = Real.log (16 / |E|) := ⟨_, rfl⟩
  rw [← hhdef] at hh hlo hup
  have hY1 : 1 ≤ m.im := by
    refine le_trans ?_ hlo
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hY0 : 0 ≤ m.im := by linarith
  have hYπ : m.im * π ≤ h := (le_div_iff₀ hpi).mp hup
  have hY3 : m.im * 3 ≤ m.im * π := mul_le_mul_of_nonneg_left hpi3.le hY0
  have hh16 : h ≤ 16 / |E| := by
    have := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 16) hE0)
    rw [hhdef]
    linarith
  have hγE' : γ ≤ |E| := by
    calc γ ≤ |E| ^ 2 / 16 := hγE
      _ = |E| * (|E| / 16) := by ring
      _ ≤ |E| * 1 := by gcongr; linarith
      _ = |E| := mul_one _
  have hη : ((E : ℂ) + γ * m).im ≤ |E| / π := by
    rw [hzim]
    calc γ * m.im ≤ |E| ^ 2 / 16 * (h / π) :=
          mul_le_mul hγE hup hY0 (by positivity)
      _ ≤ |E| ^ 2 / 16 * (16 / |E| / π) := by gcongr
      _ = |E| / π := by field_simp
  have hηE : ((E : ℂ) + γ * m).im ≤ |E| / 3 :=
    hη.trans (div_le_div_of_nonneg_left hE0.le (by norm_num) hpi3.le)
  have hαE : |((E : ℂ) + γ * m).re| ≤ |E| + γ := by
    have := abs_sub_abs_le_abs_sub ((E : ℂ) + γ * m).re E
    linarith
  have h3E : |((E : ℂ) + γ * m).re| + 3 * ((E : ℂ) + γ * m).im ≤ 3 * |E| := by linarith
  have hγη : γ ≤ ((E : ℂ) + γ * m).im := by
    rw [hzim]; exact le_mul_of_one_le_right hγ.le hY1
  have hLη : 1280 ≤ L * ((E : ℂ) + γ * m).im ^ 2 := by
    have hsq : γ ^ 2 ≤ ((E : ℂ) + γ * m).im ^ 2 := pow_le_pow_left₀ hγ.le hγη 2
    have := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) L)
    linarith
  have hη1 : ((E : ℂ) + γ * m).im ≤ 1 := by linarith
  have h40 : 40 * π ≤ L * ((E : ℂ) + γ * m).im ^ 2 := by linarith
  refine ⟨hY1, fun ξ => ?_, fun ξ => ?_, zg_moment hγ hm hη1 h40⟩
  · refine zg_uniform hγ hm h _ (by linarith) ?_ ?_ ξ
    · intro s hs0 hs
      have hs3 : |s| ≤ 3 * |E| := by linarith
      have hs0' : 0 < |s| := abs_pos.mpr hs0
      have hRs := hR s hs0' (by linarith)
      have h4 : s ^ 2 * (1 + Real.log (4 / |s|)) ≤ 4 * |s| := by
        have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / |s| by positivity)
        have h6 : s ^ 2 * (1 + Real.log (4 / |s|)) ≤ s ^ 2 * (4 / |s|) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
        have h7 : s ^ 2 * (4 / |s|) = 4 * |s| := by
          rw [← sq_abs]; field_simp
        linarith
      have hR1 : |dosRemainder s| ≤ 1 := by
        have h8 := mul_le_mul_of_nonneg_left h4 hCρ.le
        have h9 := mul_le_mul_of_nonneg_left hs3 hCρ.le
        calc |dosRemainder s| ≤ Cρ * s ^ 2 * (1 + Real.log (4 / |s|)) := hRs
          _ = Cρ * (s ^ 2 * (1 + Real.log (4 / |s|))) := by ring
          _ ≤ 1 := by linarith
      have hlog : h - Real.log 3 ≤ Real.log (16 / |s|) := by
        have h1 : Real.log (16 / (3 * |E|)) ≤ Real.log (16 / |s|) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hs0' hs3)
        have e : 16 / (3 * |E|) = (16 / |E|) / 3 := by field_simp
        rw [e, Real.log_div (by positivity) (by norm_num), ← hhdef] at h1
        exact h1
      have hl3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      have hdef : 2 * π ^ 2 * dos s = Real.log (16 / |s|) + dosRemainder s := by
        unfold dosRemainder; ring
      have hlow : h / 2 ≤ 2 * π ^ 2 * dos s := by
        rw [hdef]; linarith [(abs_le.mp hR1).1]
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have h1 : 1 / (64 * π) ≤ h / (64 * π ^ 2 * m.im) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hYπ (by positivity : (0 : ℝ) ≤ 64 * π)
        linarith
      have h2 : π / (L * γ ^ 2 * m.im ^ 3) ≤ 1 / (128 * π) := by
        have hY3' : 1 ≤ m.im ^ 3 := one_le_pow₀ hY1
        have hLγ0 : 0 ≤ (L : ℝ) * γ ^ 2 := by positivity
        have h3 : 1280 ≤ L * γ ^ 2 * m.im ^ 3 := by
          have := mul_le_mul_of_nonneg_left hY3' hLγ0
          linarith
        have hππ : π * π ≤ 3.15 * 3.15 := mul_le_mul hpi'.le hpi'.le hpi.le (by norm_num)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have e : 1 / (64 * π) - 1 / (128 * π) = 1 / (128 * π) := by field_simp; ring
      linarith
  · obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (1 / (20 * |E|)) := ⟨_, rfl⟩
    rw [← ht] at hLt ⊢
    have ht2 : t ^ 2 = 1 / (20 * |E|) := by rw [ht]; exact Real.sq_sqrt (by positivity)
    have ht49 : 49 ≤ t := by
      rw [ht]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hYlog : m.im ≤ 20000 * Real.log t := by
      have e1 : Real.log t = Real.log (1 / (20 * |E|)) / 2 := by
        rw [ht]; exact Real.log_sqrt (by positivity)
      have e2 : 1 / (20 * |E|) = (16 / |E|) / 320 := by field_simp; ring
      have h320 : Real.log 320 ≤ 9 * Real.log 2 := by
        have := Real.log_le_log (by norm_num) (show (320 : ℝ) ≤ 2 ^ 9 by norm_num)
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      rw [e1, e2, Real.log_div (by positivity) (by norm_num), ← hhdef]
      linarith
    have hε32 : 32 * (|((E : ℂ) + γ * m).re| + 3 * ((E : ℂ) + γ * m).im) * t ^ 2 ≤ 9 := by
      rw [ht2]
      calc 32 * (|((E : ℂ) + γ * m).re| + 3 * ((E : ℂ) + γ * m).im) * (1 / (20 * |E|))
          ≤ 32 * (3 * |E|) * (1 / (20 * |E|)) := by gcongr
        _ = 24 / 5 := by field_simp; ring
        _ ≤ 9 := by norm_num
    have htη : t * ((E : ℂ) + γ * m).im ≤ 1 := by
      have h1 : (t * ((E : ℂ) + γ * m).im) ^ 2 ≤ 1 := by
        rw [mul_pow, ht2]
        have h2 : ((E : ℂ) + γ * m).im ^ 2 ≤ (|E| / 3) ^ 2 := pow_le_pow_left₀ hη0.le hηE 2
        have h3 : (|E| / 3) ^ 2 ≤ 20 * |E| := by
          calc (|E| / 3) ^ 2 = |E| * (|E| / 9) := by ring
            _ ≤ |E| * 20 := by gcongr; linarith
            _ = 20 * |E| := by ring
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
      exact (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h1)).2
    have hηL : 30 ≤ ((E : ℂ) + γ * m).im * L := by
      have hγ1 : γ ≤ 1 := by linarith
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have h1 : γ ^ 2 * L ≤ γ * L :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hγ.le hγ1 two_ne_zero) hL0
      have h2 : γ * L ≤ ((E : ℂ) + γ * m).im * L := mul_le_mul_of_nonneg_right hγη hL0
      have h3 : 1280 ≤ γ ^ 2 * L := by linarith
      linarith
    obtain ⟨hl1, hl2⟩ := zg_lower hγ hm t ht49 hYlog hε32 htη hηL hLt ξ
    exact ⟨hl1, hl2, zg_upper hγ hm hη1 h40 ξ⟩

/-! ### The theorem -/

/-- §19.1, the shells near zero: the first two bounds of (19.3) [ts:freq] at every size
`𝔪^{1/3} ≤ 𝔪' ≤ 𝔪`, and the rest of (19.3) at `𝔪`. -/
theorem zero_gap : ∃ e₀ c C 𝔪₀ : ℝ, 0 < e₀ ∧ 0 < c ∧ 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) →
    ∀ E : ℝ, 𝔪 ^ (-(0.003 : ℝ)) / 4 ≤ |E| → |E| ≤ e₀ →
      (∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → ∀ m' : ℂ, FreeRoot L E (1 / 𝔪') m' →
        TsGapAux L 𝔪' E m' c) ∧
      ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsGapOrig L 𝔪 E m c C := by
  obtain ⟨e₁, c₁, C₁, 𝔪₁, he₁, -, -, hroot⟩ := zero_root
  obtain ⟨Cρ, hCρ, hRall⟩ := dosRemainder_le
  have hR : ∀ s : ℝ, 0 < |s| → |s| ≤ 2 →
      |dosRemainder s| ≤ Cρ * s ^ 2 * (1 + Real.log (4 / |s|)) :=
    fun s h0 h2 => (hRall s h0 h2).2.1
  have hpi : 0 < π := Real.pi_pos
  have hpi3 : 3 < π := Real.pi_gt_three
  have hpi' : π < 3.15 := Real.pi_lt_d2
  -- the energy bound
  set e₀ : ℝ := min (min e₁ (1 / 50000)) (min (1 / (12 * Cρ)) (16 * Real.exp (-40)))
    with he₀_def
  have he₀0 : 0 < e₀ := by positivity
  -- the size bound
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 5 ≤ 𝔪 ∧ 𝔪 ^ (-(1 / 3 - 0.006 : ℝ)) ≤ 1 / 256 ∧
      𝔪 ^ (-(0.491 : ℝ)) ≤ 1 / 1000 :=
    (eventually_ge_atTop 5).and
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3 - 0.006)).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))).and
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.491)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))))
  obtain ⟨𝔪₂, h𝔪₂⟩ := eventually_atTop.mp hev
  have hc : (1 / 12288000000 : ℝ) ≤ 1 / (128 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  refine ⟨e₀, 1 / 12288000000, 4 * π ^ 2, max 𝔪₁ 𝔪₂, he₀0, by norm_num, by positivity, ?_⟩
  intro 𝔪 h𝔪 L _ hLe hL E hE1 hE2
  obtain ⟨h5, hq, hq2⟩ := h𝔪₂ 𝔪 ((le_max_right _ _).trans h𝔪)
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  -- `a = 𝔪^{.003}`
  set a : ℝ := 𝔪 ^ (0.003 : ℝ) with ha_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos h𝔪0 _
  have ha𝔪 : a ≤ 𝔪 := by
    calc a = 𝔪 ^ (0.003 : ℝ) := rfl
      _ ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hneg : 𝔪 ^ (-(0.003 : ℝ)) = a⁻¹ := Real.rpow_neg h𝔪0.le _
  have hE0 : 0 < |E| := lt_of_lt_of_le (by rw [hneg]; positivity) hE1
  have hEa : 1 / |E| ≤ 4 * a := by
    have h1 : a⁻¹ / 4 ≤ |E| := hneg ▸ hE1
    rw [div_le_iff₀ hE0]
    have h2 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
    calc 1 = a * a⁻¹ := h2.symm
      _ ≤ a * (4 * |E|) := by gcongr; linarith
      _ = 4 * a * |E| := by ring
  -- the energy conditions
  have hEe₁ : |E| ≤ e₁ := hE2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hE5 : |E| ≤ 1 / 50000 := hE2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hEC : 12 * Cρ * |E| ≤ 1 := by
    have h := hE2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hh40 : 40 ≤ Real.log (16 / |E|) := by
    have h := hE2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hE0]
    calc Real.exp 40 * |E| ≤ Real.exp 40 * (16 * Real.exp (-40)) := by gcongr
      _ = 16 := by rw [Real.exp_neg]; field_simp
  -- the sizes `𝔪^{1/3} ≤ q ≤ 𝔪`
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hsize : ∀ q : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ q → q ≤ 𝔪 → 0 < q ∧ 1 / q ≤ |E| ^ 2 / 16 ∧
      1280 ≤ L * (1 / q) ^ 2 ∧ 4 * π * (7 + Real.sqrt (1 / (20 * |E|))) ≤ L := by
    intro q hq1 hq2
    have h13p : 0 < 𝔪 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
    have hq0 : 0 < q := lt_of_lt_of_le h13p hq1
    refine ⟨hq0, ?_, ?_, ?_⟩
    · have hp : (𝔪 ^ (-(0.003 : ℝ))) ^ 2 = 𝔪 ^ (-(0.006 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
      have hγ13 : 1 / q ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg h𝔪0.le, one_div]
        exact inv_anti₀ h13p hq1
      have hsplit : 𝔪 ^ (-(1 / 3 : ℝ)) =
          𝔪 ^ (-(1 / 3 - 0.006 : ℝ)) * 𝔪 ^ (-(0.006 : ℝ)) := by
        rw [← Real.rpow_add h𝔪0]; norm_num
      have hp0 : 0 ≤ 𝔪 ^ (-(0.006 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
      have hE2sq : (𝔪 ^ (-(0.003 : ℝ))) ^ 2 / 16 ≤ |E| ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hE1 2
        linarith
      calc 1 / q ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := hγ13
        _ = 𝔪 ^ (-(1 / 3 - 0.006 : ℝ)) * 𝔪 ^ (-(0.006 : ℝ)) := hsplit
        _ ≤ 1 / 256 * 𝔪 ^ (-(0.006 : ℝ)) := by gcongr
        _ ≤ |E| ^ 2 / 16 := by rw [← hp]; linarith
    · have hq1' : 1 / 𝔪 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
      have hsq : (1 / 𝔪) ^ 2 ≤ (1 / q) ^ 2 := pow_le_pow_left₀ (by positivity) hq1' 2
      have h55 : (5 : ℝ) ^ 5 ≤ 𝔪 ^ 5 := pow_le_pow_left₀ (by norm_num) h5 5
      calc (1280 : ℝ) ≤ 𝔪 ^ 5 := by linarith
        _ = 𝔪 ^ 7 * (1 / 𝔪) ^ 2 := by field_simp
        _ ≤ L * (1 / 𝔪) ^ 2 := by gcongr
        _ ≤ L * (1 / q) ^ 2 := by gcongr
    · have ht : Real.sqrt (1 / (20 * |E|)) ≤ 𝔪 := by
        have h1 : 1 / (20 * |E|) ≤ 𝔪 ^ 2 := by
          have e : 1 / (20 * |E|) = (1 / |E|) / 20 := by field_simp
          rw [e]
          have h𝔪sq : 𝔪 ≤ 𝔪 ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
          linarith
        calc Real.sqrt (1 / (20 * |E|)) ≤ Real.sqrt (𝔪 ^ 2) := Real.sqrt_le_sqrt h1
          _ = 𝔪 := Real.sqrt_sq h𝔪0.le
      have h6 : (5 : ℝ) ^ 6 ≤ 𝔪 ^ 6 := pow_le_pow_left₀ (by norm_num) h5 6
      have e7 : 𝔪 ^ 7 = 𝔪 * 𝔪 ^ 6 := by ring
      have h7 : 15625 * 𝔪 ≤ 𝔪 ^ 7 := by
        rw [e7]
        have := mul_le_mul_of_nonneg_left h6 h𝔪0.le
        linarith
      have hπt := mul_le_mul hpi'.le ht (Real.sqrt_nonneg _) (by norm_num)
      linarith
  have hpt := fun (q : ℝ) (hq1 : 𝔪 ^ (1 / 3 : ℝ) ≤ q) (hq2 : q ≤ 𝔪) (m : ℂ)
      (hm : FreeRoot L E (1 / q) m) =>
    zg_point Cρ hCρ hR (one_div_pos.mpr (hsize q hq1 hq2).1) L hm hE0 hE5 hEC hh40
      (hsize q hq1 hq2).2.1
      ((hroot 𝔪 h𝔪₁ q hq1 hq2 L hLe hL E hE1 hEe₁).2 m hm).2.1
      ((hroot 𝔪 h𝔪₁ q hq1 hq2 L hLe hL E hE1 hEe₁).2 m hm).2.2.1
      ((hroot 𝔪 h𝔪₁ q hq1 hq2 L hLe hL E hE1 hEe₁).2 m hm).2.2.2
      (hsize q hq1 hq2).2.2.1 (hsize q hq1 hq2).2.2.2
  refine ⟨fun 𝔪' h1 h2 m' hm' => ?_, fun m hm => ?_⟩
  · obtain ⟨-, hgap, -, -⟩ := hpt 𝔪' h1 h2 m' hm'
    unfold TsGapAux
    intro ξ
    exact ⟨hc.trans (hgap ξ).1, hc.trans (hgap ξ).2⟩
  · obtain ⟨hY1, -, hlow, hmom⟩ := hpt 𝔪 h13 le_rfl m hm
    have hup := ((hroot 𝔪 h𝔪₁ 𝔪 h13 le_rfl L hLe hL E hE1 hEe₁).2 m hm).2.2.2
    have hη0 : 0 < ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im := hm.1
    have hηim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪 := Defs_freeZ_im 𝔪 E m
    unfold TsGapOrig
    refine ⟨fun ξ => ?_, hmom⟩
    dsimp only
    rw [show freeZ 𝔪 E m = (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m from rfl]
    obtain ⟨hl1, hl2, hu⟩ := hlow ξ
    obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (1 / (20 * |E|)) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = freqNorm L ξ / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im := ⟨_, rfl⟩
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = 1 - (freePhat L (1 / 𝔪) ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) ξ).re :=
      ⟨_, rfl⟩
    rw [← ht, ← hv, ← ha₀] at hl1 hl2
    rw [← hv, ← ha₀] at hu
    rw [← hv, ← ha₀]
    have hv0 : 0 ≤ v := by
      rw [hv]
      have : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
      positivity
    refine ⟨fun h34 => ?_, ?_, ?_⟩
    · -- the threshold `𝔪^{−3/4}` lies above `t` in the variable `v`
      have hb : 𝔪 ^ (1 / 4 : ℝ) = 𝔪 ^ (-(3 / 4) : ℝ) * 𝔪 := by
        rw [← Real.rpow_add_one h𝔪0.ne']; norm_num
      set b : ℝ := 𝔪 ^ (1 / 4 : ℝ) with hb_def
      have hb0 : 0 < b := Real.rpow_pos_of_pos h𝔪0 _
      have hab : 1000 * a ^ 3 ≤ b ^ 2 := by
        have e3 : a ^ 3 = 𝔪 ^ (0.009 : ℝ) := by
          rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
        have e2 : b ^ 2 = 𝔪 ^ (1 / 2 : ℝ) := by
          rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
        have e4 : 𝔪 ^ (0.009 : ℝ) = 𝔪 ^ (-(0.491 : ℝ)) * 𝔪 ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add h𝔪0]; norm_num
        have hm2 : 0 ≤ 𝔪 ^ (1 / 2 : ℝ) := Real.rpow_nonneg h𝔪0.le _
        rw [e3, e2, e4]
        have := mul_le_mul_of_nonneg_right hq2 hm2
        linarith
      have hηa : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im * 𝔪 ≤ 64 * a / 3 := by
        rw [hηim, div_mul_cancel₀ _ h𝔪0.ne']
        have hh16 : Real.log (16 / |E|) ≤ 16 / |E| := by
          have := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 16) hE0)
          linarith
        have h16a : 16 / |E| ≤ 64 * a := by
          have e : 16 / |E| = 16 * (1 / |E|) := by ring
          rw [e]; linarith
        have hYπ : m.im * π ≤ Real.log (16 / |E|) := (le_div_iff₀ hpi).mp hup
        have hY3 : m.im * 3 ≤ m.im * π := mul_le_mul_of_nonneg_left hpi3.le (by linarith)
        linarith
      have hξb : b ≤ freqNorm L ξ * 𝔪 := by
        rw [hb]
        exact mul_le_mul_of_nonneg_right h34 h𝔪0.le
      have hw : 3 * b ≤ 64 * a * v := by
        have e : v * ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = freqNorm L ξ := by
          rw [hv]; exact div_mul_cancel₀ _ hη0.ne'
        have e2 : freqNorm L ξ * 𝔪 = v * (((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im * 𝔪) := by
          rw [← e]; ring
        have h1 : v * (((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im * 𝔪) ≤ v * (64 * a / 3) :=
          mul_le_mul_of_nonneg_left hηa hv0
        linarith
      have hvpos : 0 < v := by
        have : 0 < 64 * a * v := by linarith
        exact pos_of_mul_pos_right this (by positivity)
      have htv : t < v := by
        rw [ht, Real.sqrt_lt' hvpos]
        have h1 : (3 * b) ^ 2 ≤ (64 * a * v) ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
        have h2 : 1 / (20 * |E|) ≤ a / 5 := by
          have e : 1 / (20 * |E|) = (1 / |E|) / 20 := by field_simp
          rw [e]; linarith
        have h3 : 4096 * a ^ 2 * (a / 5) < 4096 * a ^ 2 * v ^ 2 := by
          nlinarith [mul_pos hb0 hb0, hab, h1]
        have h4 : a / 5 < v ^ 2 := lt_of_mul_lt_mul_left h3 (by positivity)
        linarith
      exact le_trans (by norm_num) (hl2 htv)
    · rcases le_or_gt v t with hvt | hvt
      · have h1 := hl1 hvt
        have h2 := zg_min_le_log (v ^ 2) (sq_nonneg v)
        have h3 : 1 / 12288000000 * min 1 (v ^ 2) ≤ 1 / 6144000000 * Real.log (1 + v ^ 2) := by
          linarith
        exact (div_le_div_of_nonneg_right h3 (by linarith)).trans h1
      · have h1 := hl2 hvt
        have hmin : min 1 (v ^ 2) ≤ 1 := min_le_left _ _
        have hmin0 : 0 ≤ min 1 (v ^ 2) := le_min zero_le_one (sq_nonneg v)
        have h2 : 1 / 12288000000 * min 1 (v ^ 2) / m.im ≤ 1 / 12288000000 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
    · have hππ : 3 * 3 ≤ π * π := mul_le_mul hpi3.le hpi3.le (by norm_num) hpi.le
      have hπ : (4 : ℝ) ≤ 4 * π ^ 2 := by linarith
      refine hu.trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
        (by linarith)

end Anderson2D.PathWarm
