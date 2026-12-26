module

public import AndersonEdge.High.Lattice

/-!
# Instances of the statements of Theorem 7 at a fixed exterior energy

One nondegenerate point for each statement with a hypothesis, Theorem 7 [main:lattice]: `δ = 1`,
the largest disorder that the statement allows, energies of absolute value in the window from `5`
to `5 + δ'`, at both edges, on the plane and on a torus; the rate and the profile at `ε = 1/10`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Inst

/-- The upper edge. -/
private theorem highLatticeInst_up : IsEdgeSign 1 := Or.inl rfl

/-- The lower edge. -/
private theorem highLatticeInst_dn : IsEdgeSign (-1) := Or.inr rfl

/-! ### The rate and the profile -/

/-- The first clause of Theorem 7 [main:lattice] on the plane, at the upper edge, `δ = 1`,
`ε = 1/10`. -/
example : ∃ cε δ' lam : ℝ, 0 < cε ∧ 0 < δ' ∧ 0 < lam ∧
    ENNReal.ofReal (Real.exp (-(latticeRate 1 + 1 / 10) / lam ^ 2)) *
        volume (Set.Icc (5 : ℝ) (5 + δ')) ≤
      Space.plane.total (invDisorder lam) (Set.Icc 5 (5 + δ')) (fun _ => 1) ∧
    Space.plane.total (invDisorder lam) (Set.Icc 5 (5 + δ')) (fun _ => 1) ≤
      ENNReal.ofReal (Real.exp (-(latticeRate 1 - 1 / 10) / lam ^ 2)) *
        volume (Set.Icc (5 : ℝ) (5 + δ')) ∧
    Space.plane.FarBound (invDisorder lam) (Set.Icc 5 (5 + δ')) 1 (NearMinimizer 1 (1 / 10))
      (Real.exp (-cε / lam ^ 2)) := by
  obtain ⟨c, hc, δ', hδ, lam, hl, S, h⟩ := lattice_rate (δ := 1) one_pos (1 / 10) (by norm_num)
  exact ⟨c, δ', lam, hc, hδ, hl, h lam hl le_rfl 1 highLatticeInst_up _ measurableSet_Icc
    (by simp [hδ]) (fun E hE => by rw [abs_le]; constructor <;> linarith [hE.1, hE.2])
    Space.plane trivial⟩

/-- The first clause of Theorem 7 [main:lattice] on a torus of side at least five and above the
threshold, at the lower edge, `δ = 1`, `ε = 1/10`. -/
example : ∃ cε δ' lam : ℝ, ∃ l : ℕ, ∃ hl0 : 0 < l, 0 < cε ∧ 0 < δ' ∧ 0 < lam ∧ 5 ≤ l ∧
    ENNReal.ofReal (Real.exp (-(latticeRate 1 + 1 / 10) / lam ^ 2)) *
        volume (Set.Icc (-(5 + δ')) (-5 : ℝ)) ≤
      (Space.torus l hl0).total (invDisorder lam) (Set.Icc (-(5 + δ')) (-5)) (fun _ => 1) ∧
    (Space.torus l hl0).total (invDisorder lam) (Set.Icc (-(5 + δ')) (-5)) (fun _ => 1) ≤
      ENNReal.ofReal (Real.exp (-(latticeRate 1 - 1 / 10) / lam ^ 2)) *
        volume (Set.Icc (-(5 + δ')) (-5 : ℝ)) ∧
    (Space.torus l hl0).FarBound (invDisorder lam) (Set.Icc (-(5 + δ')) (-5)) (-1)
      (NearMinimizer 1 (1 / 10)) (Real.exp (-cε / lam ^ 2)) := by
  obtain ⟨c, hc, δ', hδ, lam, hl, S, h⟩ := lattice_rate (δ := 1) one_pos (1 / 10) (by norm_num)
  have hS : S ≤ ((⌈S⌉₊ + 5 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil S]
  exact ⟨c, δ', lam, ⌈S⌉₊ + 5, by omega, hc, hδ, hl, by omega,
    h lam hl le_rfl (-1) highLatticeInst_dn _ measurableSet_Icc (by simp [hδ])
      (fun E hE => by rw [abs_le]; constructor <;> linarith [hE.1, hE.2])
      (Space.torus (⌈S⌉₊ + 5) (by omega)) hS⟩

/-! ### The radius -/

/-- The bounded radius of Theorem 7 [main:lattice] on the plane, at the upper edge, `δ = 1`. -/
example : ∃ R c δ' lam : ℝ, 0 < c ∧ 0 < δ' ∧ 0 < lam ∧
    Space.plane.IntensityTail (invDisorder lam) (Set.Icc 5 (5 + δ')) (fun _ r => R < r)
      (Real.exp (-c / lam ^ 2)) := by
  obtain ⟨R, c, δ', lam, S, hc, hδ, hl, h⟩ := lattice_radius (δ := 1) one_pos
  exact ⟨R, c, δ', lam, hc, hδ, hl, h lam hl le_rfl 1 highLatticeInst_up _ measurableSet_Icc
    (by simp [hδ]) (fun E hE => by rw [abs_le]; constructor <;> linarith [hE.1, hE.2])
    Space.plane trivial⟩

/-- The bounded radius of Theorem 7 [main:lattice] on a torus of side at least five and above the
threshold, at the lower edge, `δ = 1`. -/
example : ∃ R c δ' lam : ℝ, ∃ l : ℕ, ∃ hl0 : 0 < l, 0 < c ∧ 0 < δ' ∧ 0 < lam ∧ 5 ≤ l ∧
    (Space.torus l hl0).IntensityTail (invDisorder lam) (Set.Icc (-(5 + δ')) (-5))
      (fun _ r => R < r) (Real.exp (-c / lam ^ 2)) := by
  obtain ⟨R, c, δ', lam, S, hc, hδ, hl, h⟩ := lattice_radius (δ := 1) one_pos
  have hS : S ≤ ((⌈S⌉₊ + 5 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil S]
  exact ⟨R, c, δ', lam, ⌈S⌉₊ + 5, by omega, hc, hδ, hl, by omega,
    h lam hl le_rfl (-1) highLatticeInst_dn _ measurableSet_Icc (by simp [hδ])
      (fun E hE => by rw [abs_le]; constructor <;> linarith [hE.1, hE.2])
      (Space.torus (⌈S⌉₊ + 5) (by omega)) hS⟩

end AndersonEdge.Inst
