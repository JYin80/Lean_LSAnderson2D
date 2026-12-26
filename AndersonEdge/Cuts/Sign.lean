module

public import AndersonEdge.Bridge
public import AndersonEdge.Cuts.Operator

/-!
# The two edges

The relation between the matrix `K` at the sign `sg` and the operator of (2.2) [eq:model] near the
edge of that sign, §4 [ext:3], and the alternating sign on a torus of even side.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The matrix `K` at the sign `sg` and the energy `sg E` is a multiple of `H - E` with the
Gaussian variables multiplied by `sg`, §4 [ext:3]. -/
theorem torusK_eq_pencil {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (κ E : ℝ)
    (V : Site l → ℝ) :
    torusK sg lam κ (sg * E) V =
      ((-(κ * sg) : ℝ) : ℂ) • pencil (invDisorder lam) E fun x => sg * V x := by
  rw [torusK, torusH, pencil, hamiltonian_invDisorder hlam]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  rcases hsg with rfl | rfl <;> split_ifs <;> push_cast <;> ring

/-- The noise law is invariant under a common sign, §4 [ext:3]. -/
theorem noiseLaw_sign {sg : ℝ} (hsg : IsEdgeSign sg) :
    MeasurePreserving (fun (V : Site l → ℝ) x => sg * V x) (noiseLaw l) (noiseLaw l) := by
  have h : MeasurePreserving (fun a : ℝ => sg * a) (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal 0 1) := by
    refine ⟨measurable_const_mul sg, ?_⟩
    rcases hsg with rfl | rfl
    · simp
    · simp [ProbabilityTheory.gaussianReal_map_neg]
  exact measurePreserving_pi _ _ fun _ => h

/-- On a torus of even side the sum of the two coordinates modulo 2 changes at every step of the
hopping, §4 [ext:3]. -/
private lemma sign_parity (f : ZMod l →+* ZMod 2) (x y : Site l) (hA : hopping l x y ≠ 0) :
    f y.1 + f y.2 = f x.1 + f x.2 + 1 := by
  have hn : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra h
    simp only [not_or] at h
    exact hA (by simp [hopping, h.1, h.2.1, h.2.2.1, h.2.2.2])
  have key : ∀ a b : ZMod 2, a + 1 + b = a + b + 1 ∧ a - 1 + b = a + b + 1 ∧
      a + (b + 1) = a + b + 1 ∧ a + (b - 1) = a + b + 1 := by decide
  obtain ⟨h1, h2, h3, h4⟩ := key (f x.1) (f x.2)
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, map_add, map_sub, map_one,
      add_zero, sub_zero] <;> assumption

/-- On a torus of even side the alternating sign is global, §4 [ext:3]. On an odd side only the
form on embedded squares, `torusK_square`, holds. -/
theorem torusK_even (hl : Even l) : ∃ sn : Site l → ℝ, (∀ x, sn x = 1 ∨ sn x = -1) ∧
    ∀ (lam κ E : ℝ) (V : Site l → ℝ) (x y : Site l),
      torusK (-1) lam κ E V x y = sn x * sn y * torusK 1 lam κ E V x y := by
  let f : ZMod l →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.1 hl) (ZMod 2)
  let sn : Site l → ℝ := fun x => if f x.1 + f x.2 = 0 then 1 else -1
  have hsn : ∀ x, sn x = 1 ∨ sn x = -1 := fun x => by
    by_cases h : f x.1 + f x.2 = 0 <;> simp [sn, h]
  have hsq : ∀ x, sn x * sn x = 1 := fun x => by
    rcases hsn x with h | h <;> rw [h] <;> norm_num
  have hadj : ∀ x y : Site l, hopping l x y = 0 ∨ sn x * sn y = -1 := fun x y => by
    refine or_iff_not_imp_left.2 fun hA => ?_
    have flip : ∀ a : ZMod 2, (a = 0 ∧ a + 1 ≠ 0) ∨ (a ≠ 0 ∧ a + 1 = 0) := by decide
    rcases flip (f x.1 + f x.2) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [sn, sign_parity f x y hA, h0, h1, ite_true, ite_false] <;> norm_num
  refine ⟨sn, hsn, fun lam κ E V x y => ?_⟩
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    have h0 : hopping l x x = 0 := by
      refine (hadj x x).resolve_right fun hc => ?_
      rw [hsq x] at hc
      norm_num at hc
    have hc : (sn x : ℂ) * (sn x : ℂ) = 1 := by exact_mod_cast hsq x
    simp only [h0, mul_zero, zero_add, hc, one_mul]
  · simp only [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, mul_zero, add_zero, zero_sub]
    rcases hadj x y with h0 | h1
    · simp [h0]
    · have hc : (sn x : ℂ) * (sn y : ℂ) = -1 := by exact_mod_cast h1
      rw [hc]
      push_cast
      ring

end AndersonEdge
