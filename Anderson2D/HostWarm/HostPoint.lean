module

public import Anderson2D.Assign.Frame
public import Anderson2D.Host.Entrance
public import Anderson2D.Free.Central

/-!
# A reference host with all its premises

The matrix after the last join by entries, the free matrix of a square with the bounds of Lemma 13
[as:entrance], and an assignment of §27.4 on a host of `16` tiles at an arbitrarily large base
mass, whose assigned draws are the native draws below a level.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ}

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-! ### The matrix after the last join and the hopping matrix -/

section RefMat

variable {l : ℕ} [NeZero l]

/-- The matrix after the last join, by entries. -/
theorem host_ref_apply (Yo : ℝ) (F : Fr n) (c : StageCorr' l Ω κ) (ω : Ω)
    (G : Fin n → Site l → ℝ) (x z : Site l) :
    refMat Yo F c ω G x z = (Yo : ℂ) * (hopping l x z + ((F.m.im⁻¹ : ℝ) : ℂ) *
      ((∑ j ∈ Finset.range (F.N + 1), stageCorrE' c j ω x z : ℝ) : ℂ) +
        (if x = z then ((gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G) x : ℝ) : ℂ) else 0) -
          (F.E : ℂ) * (if x = z then 1 else 0)) := by
  simp only [refMat, stageBase', stageBaseE, respHam', Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]

/-- The hopping matrix by coordinates. -/
theorem host_hopping_apply {l : ℕ} [NeZero l] (x z : Site l) : hopping l x z =
    (if z.1 = x.1 + 1 ∧ z.2 = x.2 then 1 else 0) + (if x.1 = z.1 + 1 ∧ z.2 = x.2 then 1 else 0) +
      (if z.1 = x.1 ∧ z.2 = x.2 + 1 then 1 else 0) +
        (if z.1 = x.1 ∧ x.2 = z.2 + 1 then 1 else 0) := by
  have h1 : z = x + (1, 0) ↔ z.1 = x.1 + 1 ∧ z.2 = x.2 := by simp [Prod.ext_iff]
  have h2 : z = x - (1, 0) ↔ x.1 = z.1 + 1 ∧ z.2 = x.2 := by
    simp [Prod.ext_iff, eq_sub_iff_add_eq, eq_comm]
  have h3 : z = x + (0, 1) ↔ z.1 = x.1 ∧ z.2 = x.2 + 1 := by simp [Prod.ext_iff]
  have h4 : z = x - (0, 1) ↔ z.1 = x.1 ∧ x.2 = z.2 + 1 := by
    simp [Prod.ext_iff, eq_sub_iff_add_eq, eq_comm]
  simp only [hopping, of_apply, h1, h2, h3, h4]

/-- A nonzero entry of the hopping matrix joins sites at distance at most `1`. -/
theorem host_hopping_range {l : ℕ} [NeZero l] {x z : Site l} (h : hopping l x z ≠ 0) :
    torusDist x z ≤ 1 := by
  have hc : ∀ {s t : ZMod l}, t = s → cyclicDist s t ≤ 1 := by
    rintro s t rfl
    simp [cyclicDist]
  have h1 : ((1 : ZMod l)).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hc1 : ∀ {s t : ZMod l}, t = s + 1 → cyclicDist s t ≤ 1 := by
    rintro s t rfl
    refine (min_le_right _ _).trans ?_
    rwa [add_sub_cancel_left]
  have hc2 : ∀ {s t : ZMod l}, s = t + 1 → cyclicDist s t ≤ 1 := by
    rintro s t rfl
    refine (min_le_left _ _).trans ?_
    rwa [add_sub_cancel_left]
  rw [host_hopping_apply] at h
  unfold torusDist
  by_cases c1 : z.1 = x.1 + 1 ∧ z.2 = x.2
  · exact max_le (hc1 c1.1) (hc c1.2)
  by_cases c2 : x.1 = z.1 + 1 ∧ z.2 = x.2
  · exact max_le (hc2 c2.1) (hc c2.2)
  by_cases c3 : z.1 = x.1 ∧ z.2 = x.2 + 1
  · exact max_le (hc c3.1) (hc1 c3.2)
  by_cases c4 : z.1 = x.1 ∧ x.2 = z.2 + 1
  · exact max_le (hc c4.1) (hc2 c4.2)
  · simp [c1, c2, c3, c4] at h

end RefMat

end Anderson2D.Assign
