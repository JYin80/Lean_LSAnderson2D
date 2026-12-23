module

public import Anderson2D.Free.Central
public import Anderson2D.Fourier.Multiplier
public import Anderson2D.Fourier.Density

/-!
# Lemma 3: the uniform gaps, the upper bound and the moment

The frequency norm and the multipliers `P̂₀`, `Q̂₀` of the free kernel at a free root; the two
uniform gaps `1 − Re Q̂₀ ≳ 1`, `1 + Re P̂₀ ≳ 1`, the upper bound `1 − Re P̂₀ ≲ v²/Y`, and the
second moment of `γ|F₀ₓ|²` on the shortest lift. These are parts of Lemma 3 [fr:gap] of §12.1,
with (12.2) [fr:freq].
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Free

open Anderson2D.Fourier

/-- The Euclidean distance `|ξ|` of a grid frequency to zero on the frequency torus. -/
def freqNorm (L : ℕ) [NeZero L] (ξ : Site L) : ℝ :=
  2 * π / L * Real.sqrt ((cyclicDist ξ.1 0 : ℝ) ^ 2 + (cyclicDist ξ.2 0 : ℝ) ^ 2)

/-- The multiplier `P̂₀(ξ) = Σ_x γ|F_{0x}|² e^{iξ·x}` of §12.1. -/
def freePhat (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) : ℂ :=
  ∑ x : Site L, ((γ * ‖freeKernel L z 0 x‖ ^ 2 : ℝ) : ℂ) * phase L ξ x

/-- The multiplier `Q̂₀(ξ) = Σ_x γ F_{0x}² e^{iξ·x}` of §12.1. -/
def freeQhat (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) : ℂ :=
  ∑ x : Site L, (γ : ℂ) * freeKernel L z 0 x ^ 2 * phase L ξ x

/-! ### The resolvent symbol and the three Parseval forms -/

/-- The symbol `e` is `4`-Lipschitz for the sup metric. -/
private lemma gap_symbol_lipschitz (p q : ℝ × ℝ) : |symbol p - symbol q| ≤ 4 * dist p q := by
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
private lemma gap_sub_ne (z : ℂ) (hz : 0 < z.im) (d : ℝ) : (d : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  exact hz.ne' this

/-- `Im (d − z)⁻¹ = Im z · |(d − z)⁻¹|²` for real `d`. -/
private lemma gap_inv_im (d : ℝ) (z : ℂ) :
    (((d : ℂ) - z)⁻¹).im = z.im * Complex.normSq (((d : ℂ) - z)⁻¹) := by
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
    div_eq_mul_inv]

/-- `|(d − z)⁻¹|² = ((d − α)² + η²)⁻¹` for `z = α + iη` and real `d`. -/
private lemma gap_normSq_inv (d : ℝ) (z : ℂ) :
    Complex.normSq (((d : ℂ) - z)⁻¹) = ((d - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_apply]
  simp [sq]

/-- At a root of the free equation `γ⟨|(e − z)⁻¹|²⟩_L = 1`, `z = E + γm`. -/
private lemma gap_normalization {L : ℕ} [NeZero L] {E γ : ℝ} (hγ : 0 < γ) {m : ℂ}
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
    Finset.sum_congr rfl fun k _ => gap_inv_im (dispersion L k) ((E : ℂ) + γ * m),
    ← Finset.mul_sum, mul_left_comm, hzim] at h2
  refine mul_left_cancel₀ hmpos.ne' ?_
  linear_combination (-1 : ℝ) * h2

/-- `Re P̂₀(ξ) = γ⟨Re (r \bar{r(· + ξ)})⟩_L` with `r = (e − z)⁻¹`. -/
private lemma gap_freePhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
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
private lemma gap_freeQhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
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
private lemma gap_parseval {L : ℕ} [NeZero L] (r : Site L → ℂ) {γ : ℝ}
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
private lemma gap_dos_nonneg (s : ℝ) : 0 ≤ dos s := by
  unfold dos
  split_ifs with h
  · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith [h.2]) ?_)
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith [h.1]) ht.1
    positivity
  · exact le_rfl

/-- The density of the symbol is integrable on `[−4, 4]`. -/
private lemma gap_dos_integrable : IntervalIntegrable dos MeasureTheory.volume (-4) 4 := by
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
private lemma gap_gridAvg_ofReal (L : ℕ) [NeZero L] (G : ℝ × ℝ → ℝ) :
    gridAvg L (fun p => (G p : ℂ)) =
      ((((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, G (freq L k.1, freq L k.2) : ℝ) : ℂ) := by
  unfold gridAvg; push_cast; ring

/-- The torus integral of a real function, as a complex number. -/
private lemma gap_torusAvg_ofReal (G : ℝ × ℝ → ℝ) :
    torusAvg (fun p => (G p : ℂ)) =
      ((((2 * π) ^ 2)⁻¹ * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, G (p₁, p₂) :
        ℝ) : ℂ) := by
  unfold torusAvg
  simp only [intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- Grid error of a real Lipschitz function with torus integral `A`. -/
private lemma gap_grid_error (L : ℕ) [NeZero L] (G : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hG : ∀ p q, |G p - G q| ≤ K * dist p q) (A : ℝ)
    (hA : torusAvg (fun p => (G p : ℂ)) = (A : ℂ)) :
    |((L : ℝ) ^ 2)⁻¹ * (∑ k : Site L, G (freq L k.1, freq L k.2)) - A| ≤ 2 * π / L * K := by
  have hlip : LipschitzWith K.toNNReal (fun p => (G p : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ hK, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hG p q
  have h := gridAvg_sub_torusAvg_le (L := L) _ _ hlip
  rwa [gap_gridAvg_ofReal, hA, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.coe_toNNReal _ hK] at h

/-- The grid mean of `(Im r)²`: if `ρ ≥ h/(4π²)` on `0 < |s| ≤ |α| + η`, then
`⟨(Im r)²⟩_L ≥ (ηh/(8π²) − 8π/(Lη))/(4η²)`. -/
private lemma gap_imSq_avg (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (h : ℝ)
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
    rw [gap_inv_im, gap_normSq_inv, ← hη, ← hαdef]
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
      _ ≤ 4 * dist p q / η := by gcongr; exact gap_symbol_lipschitz p q
      _ = 4 / η * dist p q := by ring
  set A : ℝ := ∫ s in (-4 : ℝ)..4, dos s * ψ s with hAdef
  have hA : torusAvg (fun p => ((ψ (symbol p) : ℝ) : ℂ)) = (A : ℂ) := by
    rw [torusAvg_comp_symbol (fun s => (ψ s : ℂ)) (Complex.continuous_ofReal.comp hψc), hAdef,
      ← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul]
  have hgrid := gap_grid_error L (fun p => ψ (symbol p)) (4 / η) (by positivity) hlip A hA
  have hA' : η * h / (8 * π ^ 2) ≤ A := by
    have hint : IntervalIntegrable (fun s => dos s * ψ s) MeasureTheory.volume (-4) 4 :=
      gap_dos_integrable.mul_continuousOn hψc.continuousOn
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
        (Filter.Eventually.of_forall fun s => mul_nonneg (gap_dos_nonneg s) (hψ0 s)) hint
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
      exact mul_le_mul (hdos s hs0 hs1) hψs (by norm_num) (gap_dos_nonneg s)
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

/-! ### The window: the height and `Y` -/

/-- The bounds of the window used here, from Lemma 2 [fr:root]: for large `𝔪` the height `h_E` is at
least `H` and `16`, `1 ≤ Y ≤ h_E`, `4πY ≤ 3h_E`, `|α| ≤ |E| + γ/2`, `|E| ≤ 1` and `γY ≤ 1/2`. -/
private lemma gap_scales (H : ℝ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    100 ≤ 𝔪 ∧ H ≤ freeHeight E (1 / 𝔪) ∧ 16 ≤ freeHeight E (1 / 𝔪) ∧ 1 ≤ m.im ∧
      m.im ≤ freeHeight E (1 / 𝔪) ∧ 4 * π * m.im ≤ 3 * freeHeight E (1 / 𝔪) ∧
      |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| ≤ |E| + 1 / 𝔪 / 2 ∧ |E| ≤ 1 ∧
      1 / 𝔪 * m.im ≤ 1 / 2 := by
  obtain ⟨𝔪₁, h₁⟩ := freeRoot_central 0.003 (by norm_num) (1 / 2) (by norm_num)
  refine ⟨max (max 𝔪₁ 100) (Real.exp (max H 16 / 0.003)),
    fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  have h1 : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h100 : 100 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hexp : Real.exp (max H 16 / 0.003) ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hm0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hEγ : 0 < |E| + 1 / 𝔪 := by positivity
  have hlog : max H 16 / 0.003 ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (max H 16 / 0.003)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have hpow1 : 𝔪 ^ (-(0.003 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hγpow : 1 / 𝔪 ≤ 𝔪 ^ (-(0.003 : ℝ)) := by
    have : 1 / 𝔪 = 𝔪 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set h := freeHeight E (1 / 𝔪) with hh
  have hHh : max H 16 ≤ h := by
    have h2 : 𝔪 ^ (0.003 : ℝ) ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hEγ]
      have hmul : 𝔪 ^ (0.003 : ℝ) * 𝔪 ^ (-(0.003 : ℝ)) = 1 := by
        rw [← Real.rpow_add hm0, add_neg_cancel, Real.rpow_zero]
      calc 𝔪 ^ (0.003 : ℝ) * (|E| + 1 / 𝔪)
          ≤ 𝔪 ^ (0.003 : ℝ) * (2 * 𝔪 ^ (-(0.003 : ℝ))) := by gcongr; linarith
        _ = 2 := by rw [mul_left_comm, hmul, mul_one]
        _ ≤ 16 := by norm_num
    have h3 := Real.log_le_log (Real.rpow_pos_of_pos hm0 _) h2
    rw [Real.log_rpow hm0] at h3
    have h4 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.003)).mp hlog
    rw [hh, freeHeight]
    linarith
  have hH : H ≤ h := (le_max_left _ _).trans hHh
  have h16 : 16 ≤ h := (le_max_right _ _).trans hHh
  obtain ⟨-, hY, hα, -⟩ := (h₁ 𝔪 h1 L hL E hE).2 m hm
  rw [← hh] at hY
  have hY' := abs_le.mp hY
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hYlow : h ≤ 4 * π * m.im := by nlinarith [hY'.1]
  have hYup : 4 * π * m.im ≤ 3 * h := by nlinarith [hY'.2]
  have hY1 : 1 ≤ m.im := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.mp hc) (by positivity : (0 : ℝ) < 4 * π)
    linarith
  have hYh : m.im ≤ h := by
    have := mul_le_mul_of_nonneg_right hpi2 (by linarith : (0 : ℝ) ≤ m.im)
    linarith
  have hE1 : |E| ≤ 1 := hE.trans hpow1
  have hre : |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| ≤ |E| + 1 / 𝔪 / 2 := by
    have := abs_sub_abs_le_abs_sub ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re E
    linarith
  have hhm : h ≤ 𝔪 / 2 := by
    set s := Real.sqrt 𝔪 with hs
    have hs2 : s ^ 2 = 𝔪 := Real.sq_sqrt hm0.le
    have hs10 : 10 ≤ s := by
      rw [hs]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h2 : h ≤ Real.log (16 * 𝔪) := by
      rw [hh, freeHeight]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hEγ]
      have : 16 * 𝔪 * (1 / 𝔪) = 16 := by field_simp
      nlinarith [abs_nonneg E]
    have h3 : Real.log (16 * 𝔪) = Real.log 16 + 2 * Real.log s := by
      rw [Real.log_mul (by norm_num) hm0.ne', ← hs2, Real.log_pow]
      norm_num
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
    have h5 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    have h6 : 2 * s + 13 ≤ s ^ 2 / 2 := by nlinarith
    linarith
  have hγY : 1 / 𝔪 * m.im ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]
    linarith
  exact ⟨h100, hH, h16, hY1, hYh, hYup, hre, hE1, hγY⟩

/-- The two uniform gaps of (12.2): `1 − Re Q̂₀(ξ) ≳ 1` and `1 + P̂₀(ξ) ≳ 1`. -/
theorem freeGap_uniform : ∃ c 𝔪₀ : ℝ, 0 < c ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    ∀ ξ : Site L,
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      c ≤ 1 - (freeQhat L (1 / 𝔪) z ξ).re ∧ c ≤ 1 + (freePhat L (1 / 𝔪) z ξ).re := by
  obtain ⟨C, hC, hR⟩ := dosRemainder_le
  obtain ⟨𝔪₀, h𝔪₀⟩ := gap_scales (32 * C + 48)
  refine ⟨1 / (96 * π), 𝔪₀, by positivity, fun 𝔪 h𝔪 L _ hL E hE m hm ξ => ?_⟩
  intro z
  obtain ⟨h100, hHh, h16, hY1, hYh, hYup, hre, hE1, hγY⟩ := h𝔪₀ 𝔪 h𝔪 L hL E hE m hm
  have hm0 : 0 < 𝔪 := by linarith
  set γ : ℝ := 1 / 𝔪 with hγdef
  set h := freeHeight E γ with hh
  set Y := m.im with hYdef
  have hγ : 0 < γ := by positivity
  have hzim : z.im = γ * Y := by
    change ((E : ℂ) + (γ : ℂ) * m).im = γ * m.im
    simp
  have hη : 0 < z.im := by rw [hzim]; exact mul_pos hγ (by linarith)
  have hγsmall : γ ≤ 1 / 100 := by
    rw [hγdef]; exact one_div_le_one_div_of_le (by norm_num) h100
  have hpi : 0 < π := Real.pi_pos
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hα : |z.re| + z.im ≤ 2 := by
    rw [hzim]
    have : |z.re| ≤ |E| + γ / 2 := hre
    linarith
  have hdos : ∀ s : ℝ, s ≠ 0 → |s| ≤ |z.re| + z.im → h / (4 * π ^ 2) ≤ dos s := by
    intro s hs0 hs
    have hs0' : 0 < |s| := abs_pos.mpr hs0
    have hs2 : |s| ≤ 2 := hs.trans hα
    have hEγ : 0 < |E| + γ := by positivity
    have hsY : |s| ≤ (|E| + γ) * (1 + Y) := by
      have h1 : |z.re| ≤ |E| + γ / 2 := hre
      rw [hzim] at hs
      have h2 : 0 ≤ |E| * Y := mul_nonneg (abs_nonneg E) (by linarith)
      nlinarith
    have hlog1 : h - Real.log (1 + Y) ≤ Real.log (16 / |s|) := by
      have h3 := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) hs0' hsY)
      rw [← div_div, Real.log_div (by positivity) (by positivity)] at h3
      rw [hh, freeHeight]
      linarith
    have hlog2 : Real.log (1 + Y) ≤ h / 4 := by
      have h3 : Real.log (1 + Y) ≤ Real.log (1 + h) :=
        Real.log_le_log (by linarith) (by linarith)
      set s := Real.sqrt (1 + h) with hs
      have hs2 : s ^ 2 = 1 + h := Real.sq_sqrt (by linarith)
      have hs7 : 7 ≤ s := by
        rw [hs]
        exact Real.le_sqrt_of_sq_le (by linarith)
      have h4 : Real.log (1 + h) = 2 * Real.log s := by
        rw [← hs2, Real.log_pow]; norm_num
      have h5 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
      have h6 : 0 ≤ (s - 1) * (s - 7) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hRs : |dosRemainder s| ≤ h / 4 := by
      have h3 := (hR s hs0' hs2).2.1
      have h4 : s ^ 2 * (1 + Real.log (4 / |s|)) ≤ 8 := by
        have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / |s| by positivity)
        have h6 : s ^ 2 * (1 + Real.log (4 / |s|)) ≤ s ^ 2 * (4 / |s|) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
        have h7 : s ^ 2 * (4 / |s|) = 4 * |s| := by
          rw [← sq_abs]; field_simp
        linarith
      have h8 := mul_le_mul_of_nonneg_left h4 hC.le
      rw [← mul_assoc] at h8
      linarith
    have hdef : 2 * π ^ 2 * dos s = Real.log (16 / |s|) + dosRemainder s := by
      unfold dosRemainder; ring
    have hlow : h / 2 ≤ 2 * π ^ 2 * dos s := by
      rw [hdef]; linarith [(abs_le.mp hRs).1]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have havg := gap_imSq_avg L z hη h hα hdos
  set V : ℝ := ((L : ℝ) ^ 2)⁻¹ with hV
  set r : Site L → ℂ := fun k => ((dispersion L k : ℂ) - z)⁻¹ with hr
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hnorm : γ * (V * ∑ k, Complex.normSq (r k)) = 1 := gap_normalization hγ hm
  have hmain : 1 / (96 * π) ≤ γ / 2 * (V * ∑ k, (r k).im ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left havg (by positivity))
    have e : γ / 2 * ((z.im * h / (8 * π ^ 2) - 8 * π / (L * z.im)) / (4 * z.im ^ 2)) =
        h / (64 * π ^ 2 * Y) - π / (L * γ ^ 2 * Y ^ 3) := by
      rw [hzim]
      have hY0 : Y ≠ 0 := by positivity
      have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
      field_simp
      ring
    rw [e]
    have h1 : 1 / (48 * π) ≤ h / (64 * π ^ 2 * Y) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hYup (by positivity : (0 : ℝ) ≤ 16 * π)
      linear_combination this
    have h2 : π / (L * γ ^ 2 * Y ^ 3) ≤ 1 / (96 * π) := by
      have hLγ : 𝔪 ^ 2 ≤ L * γ ^ 2 := by
        have : 𝔪 ^ 2 = 𝔪 ^ 4 * γ ^ 2 := by rw [hγdef]; field_simp
        rw [this]; gcongr
      have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
      have h3 : 𝔪 ^ 2 ≤ L * γ ^ 2 * Y ^ 3 :=
        calc 𝔪 ^ 2 = 𝔪 ^ 2 * 1 := (mul_one _).symm
          _ ≤ L * γ ^ 2 * Y ^ 3 := mul_le_mul hLγ hY3 zero_le_one (by positivity)
      have h4 : 96 * π ^ 2 ≤ 𝔪 ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h5 : 1 / (48 * π) - 1 / (96 * π) = 1 / (96 * π) := by ring
    linarith
  have himnn : ∀ k, 0 ≤ (r k).im := by
    intro k
    simp only [hr, gap_inv_im]
    exact mul_nonneg hη.le (Complex.normSq_nonneg _)
  have hsq : ∀ (w : ℂ) (t : ℝ), 0 ≤ t → t ≤ |w.im| → t ^ 2 ≤ Complex.normSq w := by
    intro w t ht htw
    have h1 := pow_le_pow_left₀ ht htw 2
    rw [sq_abs] at h1
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg w.re]
  have hlow : ∀ f : Site L → ℂ, (∀ k, (r k).im ≤ |(f k).im|) →
      1 / (96 * π) ≤ γ / 2 * (V * ∑ k, Complex.normSq (f k)) := by
    intro f hf
    refine hmain.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    exact hsq _ _ (himnn k) (hf k)
  obtain ⟨-, hP, hQ⟩ := gap_parseval r hnorm ξ
  constructor
  · rw [gap_freeQhat_re]
    change 1 / (96 * π) ≤ 1 - γ * (V * ∑ k, (r k * r (k + ξ)).re)
    rw [hQ]
    refine hlow _ fun k => ?_
    refine le_trans ?_ (le_abs_self _)
    rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    linarith [himnn (k + ξ)]
  · rw [gap_freePhat_re]
    change 1 / (96 * π) ≤ 1 + γ * (V * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re)
    rw [hP]
    refine hlow _ fun k => ?_
    refine le_trans ?_ (le_abs_self _)
    rw [Complex.add_im]
    linarith [himnn (k + ξ)]

/-! ### The increment of the resolvent symbol -/

/-- Cauchy–Schwarz along the segment: `|r(p + τ) − r(p)|² ≤ |τ|² ∫₀¹ g(p + tτ) dt`, where
`r = (e − z)⁻¹`, `z = α + iη` and `g = 4(sin² p₁ + sin² p₂)|e − z|⁻⁴` bounds `|∇r|²`. -/
private lemma gap_increment (z : ℂ) (hz : 0 < z.im) (hz0 : ∀ d : ℝ, (d : ℂ) - z ≠ 0)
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
      have h2 := gap_normSq_inv (e t) z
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
private lemma gap_integral_sin_sq (a α η : ℝ) (hη : 0 < η) :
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
private lemma gap_torus_grad (α η : ℝ) (hη : 0 < η) :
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
    exact gap_integral_sin_sq (2 * Real.cos x) α η hη
  have h2 : ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, A x y ≤ 8 * π ^ 2 / η ^ 3 := by
    refine hbound _ ?_ fun y => ?_
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => A x y) (hAc.comp continuous_swap) _ _
    · have h := gap_integral_sin_sq (2 * Real.cos y) α η hη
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
private lemma gap_integral_shift (G : ℝ → ℝ → ℝ)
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
private lemma gap_lipschitz_grad (α η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (p q : ℝ × ℝ) :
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
    have h3 := gap_symbol_lipschitz p q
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
private lemma gap_cyclicDist_zero {L : ℕ} [NeZero L] (j : ZMod L) :
    cyclicDist j 0 = j.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The square of the periodic distance to `0`. -/
private lemma gap_cyclicDist_sq {L : ℕ} [NeZero L] (j : ZMod L) :
    (cyclicDist j 0 : ℝ) ^ 2 = (j.valMinAbs : ℝ) ^ 2 := by
  rw [gap_cyclicDist_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- A shift of the frequency index by `ξ` moves the grid point by the principal representative
of `ξ`, up to periods. -/
private lemma gap_dispersion_add (L : ℕ) [NeZero L] (k ξ : Site L) :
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
private lemma gap_freqNorm_sq (L : ℕ) [NeZero L] (ξ : Site L) :
    freqNorm L ξ ^ 2 = (2 * π * (ξ.1.valMinAbs : ℝ) / L) ^ 2 +
      (2 * π * (ξ.2.valMinAbs : ℝ) / L) ^ 2 := by
  rw [freqNorm, mul_pow, Real.sq_sqrt (by positivity), gap_cyclicDist_sq, gap_cyclicDist_sq]
  ring

/-- The grid mean of `|r(p + ξ) − r(p)|²`, `r = (e − z)⁻¹`, for `0 < η ≤ 1`. -/
private lemma gap_increment_avg (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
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
      have h := gap_lipschitz_grad z.re z.im hz hz1 (p.1 + t * τ₁, p.2 + t * τ₂)
        (q.1 + t * τ₁, q.2 + t * τ₂)
      have e : dist (p.1 + t * τ₁, p.2 + t * τ₂) (q.1 + t * τ₁, q.2 + t * τ₂) = dist p q := by
        simp only [Prod.dist_eq, dist_add_right]
      rw [e] at h
      exact h
    set A : ℝ := ((2 * π) ^ 2)⁻¹ *
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, G (x, y) with hAdef
    have hA : torusAvg (fun p => (G p : ℂ)) = (A : ℂ) := gap_torusAvg_ofReal G
    have hA4 : A ≤ 4 / z.im ^ 3 := by
      have h := gap_integral_shift (fun x y => g (x, y))
        (fun x y => by simp only [hg, symbol, Real.sin_add_two_pi, Real.cos_add_two_pi])
        (fun x y => by simp only [hg, symbol, Real.sin_add_two_pi, Real.cos_add_two_pi])
        (t * τ₁) (t * τ₂)
      rw [hAdef]
      simp only [hG]
      rw [h]
      exact gap_torus_grad z.re z.im hz
    have herr := gap_grid_error L G (80 / z.im ^ 5) (by positivity) hlip A hA
    have := (abs_le.mp herr).2
    simp only [hG] at this
    linarith
  have hk : ∀ k : Site L, Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) ≤
      freqNorm L ξ ^ 2 * ∫ t in (0 : ℝ)..1, g (freq L k.1 + t * τ₁, freq L k.2 + t * τ₂) := by
    intro k
    have h := gap_increment z hz hz0 (freq L k.1, freq L k.2) (τ₁, τ₂)
    rw [gap_dispersion_add, gap_freqNorm_sq]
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

/-- The upper bound `a₀(ξ) ≲ v_ξ²/Y` of (12.2), `v_ξ = |ξ|/η`. -/
theorem freeGap_upper : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    ∀ ξ : Site L,
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      1 - (freePhat L (1 / 𝔪) z ξ).re ≤ C * (freqNorm L ξ / z.im) ^ 2 / m.im := by
  obtain ⟨𝔪₀, h𝔪₀⟩ := gap_scales 16
  refine ⟨4, 𝔪₀, by norm_num, fun 𝔪 h𝔪 L _ hL E hE m hm ξ => ?_⟩
  intro z
  obtain ⟨h100, -, -, hY1, -, -, -, -, hγY⟩ := h𝔪₀ 𝔪 h𝔪 L hL E hE m hm
  have hm0 : 0 < 𝔪 := by linarith
  set γ : ℝ := 1 / 𝔪 with hγdef
  set Y := m.im with hYdef
  have hγ : 0 < γ := by positivity
  have hY0 : 0 < Y := by linarith
  have hzim : z.im = γ * Y := by
    change ((E : ℂ) + (γ : ℂ) * m).im = γ * m.im
    simp
  have hη : 0 < z.im := by rw [hzim]; exact mul_pos hγ hY0
  have hη1 : z.im ≤ 1 := by rw [hzim]; linarith
  have hnorm : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1 := gap_normalization hγ hm
  have hid := (gap_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hnorm ξ).1
  rw [gap_freePhat_re, hid]
  refine (mul_le_mul_of_nonneg_left (gap_increment_avg L z hη hη1 (gap_sub_ne z hη) ξ)
    (by positivity)).trans ?_
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have herr : 2 * π / L * (80 / z.im ^ 5) ≤ 4 / z.im ^ 3 := by
    have hLη : 𝔪 ^ 2 ≤ L * z.im ^ 2 := by
      have h1 : 𝔪 ^ 2 = 𝔪 ^ 4 * γ ^ 2 := by rw [hγdef]; field_simp
      have h2 : γ ≤ z.im := by rw [hzim]; exact le_mul_of_one_le_right hγ.le hY1
      rw [h1]; gcongr
    have h40 : 40 * π ≤ L * z.im ^ 2 := by
      have := Real.pi_le_four
      nlinarith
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

/-! ### The second moment -/

/-- `1 − cos t ≥ 2t²/π²` at the grid point of `j`, in the periodic distance. -/
private lemma gap_one_sub_re_char {L : ℕ} [NeZero L] (j : ZMod L) :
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
    rw [gap_cyclicDist_sq, ← hv, ht]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hre]
  linarith

/-- The two unit frequencies `(1, 0)` and `(0, 1)` have `|ξ| ≤ 2π/L`. -/
private lemma gap_freqNorm_unit (L : ℕ) [NeZero L] :
    freqNorm L ((1, 0) : Site L) ≤ 2 * π / L ∧ freqNorm L ((0, 1) : Site L) ≤ 2 * π / L := by
  have h1 : (cyclicDist (1 : ZMod L) 0 : ℝ) ≤ 1 := by
    have : cyclicDist (1 : ZMod L) 0 ≤ 1 := by
      rw [gap_cyclicDist_zero, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    exact_mod_cast this
  have h0 : (cyclicDist (0 : ZMod L) 0 : ℝ) = 0 := by
    rw [gap_cyclicDist_zero, ZMod.valMinAbs_zero]; simp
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

/-- Last clause of Lemma 3: the second moment of the shortest lift of
`P₀(x) = γ|F_{0x}|²` is `O(1/(Yη²))`. -/
theorem freeGap_moment : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      ∑ x : Site L, 1 / 𝔪 * ‖freeKernel L z 0 x‖ ^ 2 *
          ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2) ≤
        C / (m.im * z.im ^ 2) := by
  obtain ⟨C, 𝔪₀, hC, hup⟩ := freeGap_upper
  refine ⟨C * π ^ 2, max 𝔪₀ 1, by positivity, fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  intro z
  have hm0 : 0 < 𝔪 := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h𝔪)
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hη : 0 < z.im := hm.1
  have hY0 : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set P : Site L → ℝ := fun x => 1 / 𝔪 * ‖freeKernel L z 0 x‖ ^ 2 with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
  have hre : ∀ ξ : Site L, (freePhat L (1 / 𝔪) z ξ).re = ∑ x, P x * (phase L ξ x).re := by
    intro ξ
    rw [freePhat, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => Complex.re_ofReal_mul _ _
  have hmass : ∑ x, P x = 1 := by
    have h0 : ∀ x : Site L, (phase L 0 x).re = 1 := fun x => by simp [phase]
    have h1 := hre 0
    simp only [h0, mul_one] at h1
    rw [← h1, gap_freePhat_re]
    have h2 : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + 0) : ℂ) - z)⁻¹)).re =
        Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := by
      intro k
      rw [add_zero, Complex.mul_conj, Complex.ofReal_re]
    simp only [h2]
    exact gap_normalization hγ hm
  have hcoord : ∀ (ξ : Site L) (d : Site L → ℕ),
      (∀ x, 8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (phase L ξ x).re) →
      freqNorm L ξ ≤ 2 * π / L →
      ∑ x, P x * (d x : ℝ) ^ 2 ≤ C * π ^ 2 / (2 * (m.im * z.im ^ 2)) := by
    intro ξ d hd hξ
    have h1 : 1 - (freePhat L (1 / 𝔪) z ξ).re ≤ C * (freqNorm L ξ / z.im) ^ 2 / m.im :=
      hup 𝔪 ((le_max_left _ _).trans h𝔪) L hL E hE m hm ξ
    have h2 : 8 / (L : ℝ) ^ 2 * ∑ x, P x * (d x : ℝ) ^ 2 ≤
        1 - (freePhat L (1 / 𝔪) z ξ).re := by
      rw [hre, ← hmass, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 := mul_le_mul_of_nonneg_left (hd x) (hP0 x)
      calc 8 / (L : ℝ) ^ 2 * (P x * (d x : ℝ) ^ 2)
          = P x * (8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
        _ ≤ P x * (1 - (phase L ξ x).re) := h3
        _ = P x - P x * (phase L ξ x).re := by ring
    have h4 : C * (freqNorm L ξ / z.im) ^ 2 / m.im ≤ C * (2 * π / L / z.im) ^ 2 / m.im := by
      have h5 : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
      gcongr
    have h6 := h2.trans (h1.trans h4)
    have e : C * (2 * π / L / z.im) ^ 2 / m.im =
        8 / (L : ℝ) ^ 2 * (C * π ^ 2 / (2 * (m.im * z.im ^ 2))) := by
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
    rw [e]; exact gap_one_sub_re_char x.1) (gap_freqNorm_unit L).1
  have h2 := hcoord (0, 1) (fun x => cyclicDist x.2 0) (fun x => by
    have e : phase L (0, 1) x = ZMod.stdAddChar x.2 := by
      simp only [phase, one_mul, zero_mul, AddChar.map_zero_eq_one]
    rw [e]; exact gap_one_sub_re_char x.2) (gap_freqNorm_unit L).2
  have e : C * π ^ 2 / (m.im * z.im ^ 2) =
      C * π ^ 2 / (2 * (m.im * z.im ^ 2)) + C * π ^ 2 / (2 * (m.im * z.im ^ 2)) := by ring
  have e2 : ∑ x : Site L, 1 / 𝔪 * ‖freeKernel L z 0 x‖ ^ 2 *
      ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2) =
      (∑ x, P x * (cyclicDist x.1 0 : ℝ) ^ 2) + ∑ x, P x * (cyclicDist x.2 0 : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
  rw [e, e2]
  exact add_le_add h1 h2

end Anderson2D.Free
