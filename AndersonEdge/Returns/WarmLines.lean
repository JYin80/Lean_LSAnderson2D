module

public import AndersonEdge.Returns.Elapsed
public import AndersonEdge.Lists.EdgeLists

/-!
# The lines of the warm stage at its last time (§17.4 [sub:warm-4], §25 and §34)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The state of §17.2 [sub:warm-2] in the physical units of §25: the size `u`, the width `γe^{−s}`,
the resolvent of the pencil and the field `ν`, from `K = u/Y`, `β = Y²γe^{−s}`, `Y⁻¹(·)⁻¹`, `ν/Y`.
-/
def physData (d : RespData l) (Y : ℝ) : RespData l :=
  ⟨d.m * Y, d.β / Y ^ 2, (Y : ℂ) • d.G, fun x => (Y : ℂ) * d.ν x⟩

/-- The change of units: `C` and `Q` are the same, the masses are divided by `Y`, the diffusion
length is multiplied by `Y^{3/2}`, the moments change by a power of `Y`, and
`RG` becomes `√Y RG`. -/
theorem physData_scale (d : RespData l) {Y : ℝ} (hY : 0 < Y) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) :
    (physData d Y).C = d.C ∧ (∀ x, (physData d Y).mass x = d.mass x / Y) ∧
      analyticQ (physData d Y).G (physData d Y).β = analyticQ d.G d.β ∧
      (physData d Y).h = d.h / Y ^ 3 ∧ (∀ j, (physData d Y).J j = d.J j * Y / Y ^ (3 * j)) ∧
      Rmat (physData d Y) * (physData d Y).G = (Real.sqrt Y : ℂ) • (Rmat d * d.G) := by
  have hY0 := hY.ne'
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0
  have hs : (Real.sqrt Y : ℂ) * Real.sqrt Y = Y := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hY.le]
  have e1 : ∀ x, (physData d Y).y x = Y * d.y x := fun x => by simp [physData, RespData.y]
  have e2 : (physData d Y).h = d.h / Y ^ 3 := by
    simp only [RespData.h, physData]; field_simp
  have e3 : (physData d Y).C = d.C := by
    ext a b
    simp only [RespData.C, of_apply, e1, Real.sqrt_mul hY.le, Complex.ofReal_mul]
    simp only [physData, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow]
    calc _ = ((Real.sqrt Y : ℂ) * Real.sqrt Y) * Y / Y ^ 2 * (d.β * Real.sqrt (d.y a) * d.G a b *
          Real.sqrt (d.y b)) := by ring
      _ = _ := by rw [hs]; field_simp
  have e4 : ∀ x, (physData d Y).mass x = d.mass x / Y := fun x => by
    simp only [RespData.mass, e1, e2]; field_simp
  refine ⟨e3, e4, ?_, e2, fun j => ?_, ?_⟩
  · ext a b
    simp only [analyticQ, of_apply, physData, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_pow]
    field_simp
  · have hD : ∀ a b, (physData d Y).D a b = Y * d.D a b := fun a b => by
      simp only [RespData.D, e3, e4]
      simp only [physData]
      field_simp
    have hr : ∀ a b, (physData d Y).rho a b ^ (2 * j) = d.rho a b ^ (2 * j) / Y ^ (3 * j) :=
      fun a b => by
        have : (physData d Y).rho a b = d.rho a b / Real.sqrt (Y ^ 3) := by
          simp only [RespData.rho, e2, Real.sqrt_div' _ (pow_pos hY 3).le]
          ring
        rw [this, div_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (pow_pos hY 3).le, ← pow_mul]
    simp only [RespData.J, e4, hD, hr]
    rw [mul_div_assoc, Real.iSup_mul_of_nonneg (by positivity)]
    refine iSup_congr fun a => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  · ext a b
    have h5 : Real.sqrt (d.β / Y ^ 2 * (Y * d.y a)) = Real.sqrt (d.β * d.y a) / Real.sqrt Y := by
      have h7 : d.β / Y ^ 2 * (Y * d.y a) = d.β * d.y a / Y := by field_simp
      rw [h7, Real.sqrt_div (mul_pos hβ (hy a)).le]
    have h6 : (Real.sqrt Y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hY).ne'
    simp only [Rmat, e1, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [physData, Matrix.smul_apply, smul_eq_mul, h5, Complex.ofReal_div]
    field_simp
    rw [← hs]; ring

end AndersonEdge
