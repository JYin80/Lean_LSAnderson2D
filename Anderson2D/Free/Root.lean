module

public import Anderson2D.Fourier.Torus
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The free equation of Lemma 2

The root `m = F_L(E + γm)` with `Im(E + γm) > 0`, the scales `h_E`, `w`, `c` and the error budget
`δ` of Lemma 2 [fr:root]; at most one root exists, and a holomorphic map that moves a disk by at
most `δw` about its centre has a fixed point near the centre.
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Free

open Anderson2D.Fourier

/-- The free equation of Lemma 2 [fr:root]: `m = ⟨(h − z)⁻¹⟩_L` with `z = E + γm`, `Im z > 0`. -/
def FreeRoot (L : ℕ) [NeZero L] (E γ : ℝ) (m : ℂ) : Prop :=
  0 < ((E : ℂ) + γ * m).im ∧ m = freeGreenAvg L ((E : ℂ) + γ * m)

/-- The height `h_E = log(16/(|E| + γ))` of Lemma 2 [fr:root]. -/
def freeHeight (E γ : ℝ) : ℝ := Real.log (16 / (|E| + γ))

/-- The width `w = γ h_E/(2π)` of Lemma 2 [fr:root]. -/
def freeWidth (E γ : ℝ) : ℝ := γ * freeHeight E γ / (2 * π)

/-- The centre `c = E + iw`, so that `−ic = w − iE` in (12.1) [fr:exp]. -/
def freeCenter (E γ : ℝ) : ℂ := E + Complex.I * freeWidth E γ

/-- The relative error `δ` of the disk map `z ↦ E + γ F_L(z)` around `c` (horizontal, vertical,
continuum and grid parts), for a continuum constant `C₀`. -/
def freeBudget (L : ℕ) (E γ C₀ : ℝ) : ℝ :=
  (π / 2 + Real.log 4 + Real.log (1 + freeHeight E γ)) / freeHeight E γ +
    2 * π * C₀ * |E| / freeHeight E γ + 3 * C₀ * γ / 2 +
    256 * π ^ 4 / (L * γ ^ 2 * freeHeight E γ ^ 3)

/-- The free grid average as a sum over the frequencies `k ∈ (ℤ/L)²`. -/
private lemma freeGreenAvg_eq_sum (L : ℕ) [NeZero L] (z : ℂ) :
    freeGreenAvg L z =
      ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ k : Site L, ((dispersion L k : ℂ) - z)⁻¹ := by
  have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
  rw [hc]
  rfl

/-- At a root of the free equation `γ ⟨|(h − z)⁻¹|²⟩_L = 1`, the imaginary part of the
equation. -/
private lemma freeRoot_normSq_avg {L : ℕ} [NeZero L] {E γ : ℝ} (hγ : 0 < γ) {m : ℂ}
    (h : FreeRoot L E γ m) :
    γ * (((L : ℝ) ^ 2)⁻¹ *
      ∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - ((E : ℂ) + γ * m))⁻¹)) = 1 := by
  obtain ⟨hη, hm⟩ := h
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have him : ∀ (z : ℂ) (k : Site L), (((dispersion L k : ℂ) - z)⁻¹).im =
      z.im * Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := fun z k => by
    rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub,
      neg_neg, div_eq_mul_inv]
  have h2 := congrArg Complex.im hm
  rw [freeGreenAvg_eq_sum, Complex.im_ofReal_mul, Complex.im_sum,
    Finset.sum_congr rfl fun k _ => him ((E : ℂ) + γ * m) k, ← Finset.mul_sum, mul_left_comm,
    hzim] at h2
  have hmpos : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  refine mul_left_cancel₀ hmpos.ne' ?_
  linear_combination (-1 : ℝ) * h2

/-- Uniqueness in Lemma 2 [fr:root]: the free equation has at most one root with `η > 0`, for
every side, energy and `γ > 0`. -/
theorem freeRoot_unique (L : ℕ) [NeZero L] (E γ : ℝ) (hγ : 0 < γ) {m₁ m₂ : ℂ}
    (h₁ : FreeRoot L E γ m₁) (h₂ : FreeRoot L E γ m₂) : m₁ = m₂ := by
  by_contra hne
  have hS₁ := freeRoot_normSq_avg hγ h₁
  have hS₂ := freeRoot_normSq_avg hγ h₂
  set z₁ : ℂ := (E : ℂ) + γ * m₁ with hz₁
  set z₂ : ℂ := (E : ℂ) + γ * m₂ with hz₂
  have hη₁ : 0 < z₁.im := h₁.1
  have hη₂ : 0 < z₂.im := h₂.1
  have hden : ∀ z : ℂ, 0 < z.im → ∀ k : Site L, (dispersion L k : ℂ) - z ≠ 0 := by
    intro z hz k h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    exact hz.ne' this
  have hres : ∀ k : Site L,
      ((dispersion L k : ℂ) - z₁)⁻¹ - ((dispersion L k : ℂ) - z₂)⁻¹ =
        (z₁ - z₂) * (((dispersion L k : ℂ) - z₁)⁻¹ * ((dispersion L k : ℂ) - z₂)⁻¹) := by
    intro k
    rw [inv_sub_inv (hden z₁ hη₁ k) (hden z₂ hη₂ k), div_eq_mul_inv, mul_inv]
    ring
  set P : ℂ := ∑ k : Site L,
    ((dispersion L k : ℂ) - z₁)⁻¹ * ((dispersion L k : ℂ) - z₂)⁻¹ with hP
  have hdiff : m₁ - m₂ = (z₁ - z₂) * (((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * P) := by
    conv_lhs => rw [h₁.2, h₂.2, ← hz₁, ← hz₂]
    rw [freeGreenAvg_eq_sum, freeGreenAvg_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun k _ => hres k, ← Finset.mul_sum, mul_left_comm]
  have hPone : (γ : ℂ) * (((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * P) = 1 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr hne) ?_
    have hzz : z₁ - z₂ = γ * (m₁ - m₂) := by rw [hz₁, hz₂]; ring
    rw [hzz] at hdiff
    linear_combination (-1 : ℂ) * hdiff
  have hPre : γ * (((L : ℝ) ^ 2)⁻¹ * P.re) = 1 := by
    have := congrArg Complex.re hPone
    rwa [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.one_re] at this
  have hsq : ∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z₁)⁻¹ -
        (starRingEnd ℂ) (((dispersion L k : ℂ) - z₂)⁻¹)) =
      (∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z₁)⁻¹)) +
        (∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z₂)⁻¹)) - 2 * P.re := by
    rw [hP, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.normSq_sub, Complex.normSq_conj, Complex.conj_conj]
  have hzero : γ * ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, Complex.normSq
      (((dispersion L k : ℂ) - z₁)⁻¹ -
        (starRingEnd ℂ) (((dispersion L k : ℂ) - z₂)⁻¹)) = 0 := by
    rw [hsq]
    linear_combination hS₁ + hS₂ - 2 * hPre
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hsum := (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have h0 := Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hsum 0
      (Finset.mem_univ _))
  rw [sub_eq_zero, map_inv₀, map_sub, Complex.conj_ofReal, inv_inj] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.conj_im] at him
  linarith

/-- Fixed point on a disk: a holomorphic map with `|f − c| ≤ δw` on `|z − c| ≤ w/2`, `δ ≤ 1/8`,
has a fixed point in `|z − c| ≤ δw` (Cauchy estimate and contraction). -/
theorem exists_fixedPt_of_closedBall (f : ℂ → ℂ) (c : ℂ) (w δ : ℝ) (hw : 0 < w)
    (hδ : δ ≤ 1 / 8) (hf : DifferentiableOn ℂ f (Metric.closedBall c (w / 2)))
    (hmap : ∀ z ∈ Metric.closedBall c (w / 2), ‖f z - c‖ ≤ δ * w) :
    ∃ z, f z = z ∧ ‖z - c‖ ≤ δ * w := by
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hmap c (Metric.mem_closedBall_self (by linarith)))) hw
  have hsub : Metric.closedBall c (w / 4) ⊆ Metric.closedBall c (w / 2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hdiff : ∀ z ∈ Metric.closedBall c (w / 4), DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (Metric.closedBall_mem_nhds_of_mem
      (Metric.closedBall_subset_ball (by linarith) hz))
  have hderiv : ∀ z ∈ Metric.closedBall c (w / 4), ‖deriv f z‖ ≤ 4 * δ := fun z hz => by
    have hz' : dist z c ≤ w / 4 := hz
    have hball : Metric.closedBall z (w / 4) ⊆ Metric.closedBall c (w / 2) :=
      Metric.closedBall_subset_closedBall' (by linarith)
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun y => f y - c)
      (c := z) (R := w / 4) (C := δ * w) (by linarith)
      ((hf.sub_const c).diffContOnCl_ball hball)
      fun y hy => hmap y (hball (Metric.sphere_subset_closedBall hy))
    rw [deriv_sub_const] at h
    refine h.trans_eq ?_
    field_simp
  let K : NNReal := ⟨4 * δ, by linarith⟩
  have hmaps : Set.MapsTo f (Metric.closedBall c (w / 4)) (Metric.closedBall c (w / 4)) :=
    fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hmap z (hsub hz)).trans (by nlinarith)
  have hlip : LipschitzOnWith K f (Metric.closedBall c (w / 4)) :=
    (convex_closedBall c (w / 4)).lipschitzOnWith_of_nnNorm_deriv_le hdiff
      fun z hz => hderiv z hz
  have hcontr : ContractingWith K (hmaps.restrict f _ _) := by
    refine ⟨?_, hlip.mapsToRestrict hmaps⟩
    change 4 * δ < 1
    linarith
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmaps (Metric.mem_closedBall_self (by linarith)) (edist_ne_top _ _)
  refine ⟨y, hfix, ?_⟩
  have h := hmap y (hsub hy)
  rwa [hfix.eq] at h

end Anderson2D.Free
