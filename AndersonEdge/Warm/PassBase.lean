module

public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.Stage.PassDiagNode

/-!
# The passive diagonals at small widths and the base inequality (§18.1)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-- A positive root at the remaining variance gives a root state in the units of §17.2. -/
private theorem passBase_rootState {L : ℕ} [NeZero L] {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hY : 0 < Y) (p : (Site L → ℝ) × ℝ) (ν : Site L → ℂ)
    (h : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) : RootState (clData E u γ Y p ν) := by
  have hreal : RealSym (hopping L) := ⟨hopping_isHermitian, fun x z => by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp⟩
  obtain ⟨hβ, -, H, E', hH, hr, hG⟩ := passDiagNode_baseRoot hreal hγ hY p ν h
  exact ⟨hβ, div_pos hu hY, H, E', hH, hr, hG⟩

/-- Under the node conditions of §17.3 the data is a root state. -/
theorem edgeNode_rootState {L : ℕ} [NeZero L] {E u γ cg : ℝ} {m : ℂ} (hu : 0 < u) (hγ : 0 < γ)
    (hm : 0 < m.im) (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ)
    (h : comparisonNode_margin E u γ cg m p ν₀) : RootState (clData E u γ m.im p ν₀) :=
  passBase_rootState hu hγ hm p ν₀ h.1

/-- The widths `1 ≤ ω ≤ 2` of §18.1: `p_{ω,x} ≤ ωp_{1,x} ≤ 2`. -/
theorem edgePass_small {L : ℕ} [NeZero L] (d : RespData L) (hd : RootState d) (w : ℝ) (hw : 1 ≤ w)
    (hw' : w ≤ 2) (x : Site L) : (passiveN d.C w x x).re / (d.m * d.mass x) ≤ 2 := by
  obtain ⟨R, hR, hC, ha, hp1⟩ := passDiagNode_rootState d hd
  exact (passDiagBase_p_le_width R hR d.C hC (fun x => d.m * d.mass x) x (ha x) (hp1 x) hw).trans
    hw'

/-- The row identity of §18.1: `(C²)_{xx} = Kc_x (𝒬1)_x` at a root state. -/
private theorem passBase_row_sq {L : ℕ} [NeZero L] (d : RespData L) (hd : RootState d)
    (x : Site L) :
    (d.C * d.C) x x = ((d.m * d.mass x : ℝ) : ℂ) * (d.Qd *ᵥ fun _ => 1) x := by
  obtain ⟨-, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hsym : ∀ z, d.G z x = d.G x z := fun z => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  have ha : d.m * d.mass x = d.β * d.y x ^ 2 := by
    simp only [RespData.mass, RespData.h]
    field_simp
  have hsq : ∀ a, (Real.sqrt (d.y a) : ℂ) ^ 2 = (d.y a : ℂ) := fun a => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hy a).le]
  have hyx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
  rw [Matrix.mul_apply, ha]
  simp only [mulVec, dotProduct, mul_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RespData.C, RespData.Qd, Matrix.of_apply, hsym b]
  push_cast
  field_simp
  rw [hsq x, hsq b]
  ring

/-- The spectral step of §18.1: `N_2/2 ≼ N_1 − ¾N_1²`, on the diagonal. -/
private theorem passBase_half {L : ℕ} [NeZero L] (R : Matrix (Site L) (Site L) ℂ)
    (hR : R.IsHermitian) (C : Matrix (Site L) (Site L) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site L) (Site L) ℂ))⁻¹) (x : Site L) :
    (passiveN C 2 x x).re / 2 ≤
      (passiveN C 1 x x).re - 3 / 4 * ((passiveN C 1 * passiveN C 1) x x).re := by
  obtain ⟨lam, wt, h0, -, hN, hN2, -, -, -⟩ := passDiagBase_entries R hR C hC
  have hA : (passiveN C 1 x x).re = ∑ k, 1 / (lam k ^ 2 + 1) * wt x k := by
    rw [hN 1 one_pos x]
    simp only [one_pow]
  rw [hA, hN2 x, hN 2 two_pos x, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hu0 : 0 < lam k ^ 2 + 1 := by positivity
  have key : 2 / (lam k ^ 2 + 2 ^ 2) / 2 ≤
      1 / (lam k ^ 2 + 1) - 3 / 4 * (1 / (lam k ^ 2 + 1)) ^ 2 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have e : (1 / (lam k ^ 2 + 1) - 3 / 4 * (1 / (lam k ^ 2 + 1)) ^ 2) =
        (lam k ^ 2 + 1 - 3 / 4) / (lam k ^ 2 + 1) ^ 2 := by
      field_simp
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (lam k), mul_nonneg (sq_nonneg (lam k)) (sq_nonneg (lam k))]
  calc 2 / (lam k ^ 2 + 2 ^ 2) * wt x k / 2 = 2 / (lam k ^ 2 + 2 ^ 2) / 2 * wt x k := by ring
    _ ≤ (1 / (lam k ^ 2 + 1) - 3 / 4 * (1 / (lam k ^ 2 + 1)) ^ 2) * wt x k :=
      mul_le_mul_of_nonneg_right key (h0 x k)
    _ = _ := by ring

/-- The base inequality of §18.1 for `ω ≥ 2`: with `‖𝒬1‖_∞ ≤ δ`,
`(p_{ω,x} + .01)/ω ≤ .63 + .375δ`. -/
theorem edgePass_base {L : ℕ} [NeZero L] (d : RespData L) (hd : RootState d) {δ : ℝ}
    (h : ∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ δ) (w : ℝ) (hw : 2 ≤ w) (x : Site L) :
    ((passiveN d.C w x x).re / (d.m * d.mass x) + 0.01) / w ≤ 0.63 + 0.375 * δ := by
  obtain ⟨R, hR, hC, ha, hp1⟩ := passDiagNode_rootState d hd
  have hw0 : (0 : ℝ) < w := by linarith
  have hsq := passDiagBase_C_sq R hR d.C hC x
  rw [passBase_row_sq d hd x, Complex.re_ofReal_mul, hp1 x] at hsq
  have h2 := passBase_half R hR d.C hC x
  rw [hp1 x] at h2
  have hQ : ((d.Qd *ᵥ fun _ => 1) x).re ≤ δ := (Complex.re_le_norm _).trans (h x)
  have hQ' := mul_le_mul_of_nonneg_left hQ (ha x).le
  have hanti := passDiagBase_ratio_anti R hR d.C hC two_pos hw x
  have h3 : (passiveN d.C w x x).re / (d.m * d.mass x) / w ≤ 5 / 8 + 3 / 8 * δ := by
    rw [div_div, mul_comm, ← div_div, div_le_iff₀ (ha x)]
    refine hanti.trans ?_
    linarith
  have h4 : (0.01 : ℝ) / w ≤ 0.005 := by
    rw [div_le_iff₀ hw0]
    linarith
  rw [add_div]
  have h5 : (0.625 : ℝ) + 0.005 = 0.63 := by norm_num
  linarith

end AndersonEdge
