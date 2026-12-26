module

public import AndersonEdge.Response.Kernel
public import AndersonEdge.Lift.ResDecay
public import AndersonEdge.Lower.DiagonalPoint

/-!
# The potentials of the outstanding matrix

§34.1 [sub:response-1], before (34.4) [eq:L17]: the marked diagonal before the insertion, and the
partial point supports of (35.19) [eq:I20] after it, as potentials that are small against the form.
-/

@[expose] public section

open Anderson2D Anderson2D.Flow Anderson2D.Grid
open AndersonEdge.Packet AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- `PotForm` is monotone in the scale and passes to smaller masses of a small form: the bound of
(35.19) [eq:I20] for every subcollection, every sign and every partial restoration. -/
theorem potForm_rules {l : ℕ} [NeZero l] {κ κ' ε : ℝ} (hκ : κ ≤ κ') (hε : ε ≤ 1 / 4) :
    (∀ Z : Site l → ℝ, PotForm κ Z → PotForm κ' Z) ∧
      ∀ Z Z' : Site l → ℝ, FormSmall ε κ Z → (∀ x, |Z' x| ≤ |Z x|) → PotForm κ' Z' := by
  have mono : ∀ Z : Site l → ℝ, PotForm κ Z → PotForm κ' Z := fun Z hZ f =>
    (hZ f).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  refine ⟨mono, fun Z Z' hZ hle => mono Z' ?_⟩
  have h : FormSmall ε κ Z' := (formSmall_rules hZ hZ).2.1 Z' hle
  exact (formSmall_rules h h).2.2 hε

open Classical in
/-- The points after the insertion: signed masses `z_j` at sites `p_j` of cells of scaled side at
most `2e^{−L}`, bounded by the masses of the parent diagonal, for any subcollection `J'` and any
factors `θ_j ∈ [−1, 1]`; (35.19) [eq:I20] in the form that (34.4) [eq:L17] uses. -/
theorem points_potForm (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) : ∃ κ u₀ : ℝ, 0 < κ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (h : ℝ), 0 < h → h ≤ 1 → 1 ≤ h * l →
      Real.log (1 / h) ≤ C₂ * u → ∀ (ι : Type) (J J' : Finset ι) (corner : ι → Site l)
        (s₁ s₂ : ι → ℕ) (n : ℕ), CellFamily J corner s₁ s₂ n →
        h * n ≤ 2 * Real.exp (-listCost u) → J' ⊆ J →
      ∀ d : Site l → ℝ, LocalSq h (u ^ C₁) d → ∀ (z θ : ι → ℝ) (p : ι → Site l),
        (∀ j ∈ J, |z j| ≤ ∑ x ∈ latBox (corner j) (s₁ j) (s₂ j), |d x|) → (∀ j ∈ J, |θ j| ≤ 1) →
        (∀ j ∈ J, p j ∈ latBox (corner j) (s₁ j) (s₂ j)) →
          PotForm (u ^ κ * h ^ 2) (pointDiag J' p fun j => θ j * z j) := by
  obtain ⟨Cε, u₁, H⟩ := schedule_formSmall (ε := 1 / 4) hC₁ hC₂ (by norm_num) (by norm_num)
  refine ⟨max Cε 1, max u₁ 1, lt_max_of_lt_right one_pos, fun u hu l _ h hh h1 hN hlog ι J J'
    corner s₁ s₂ n hJ hn hsub d hd z θ p hz hθ hp => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hJ' : CellFamily J' corner s₁ s₂ n :=
    ⟨fun j hj => hJ.side_fst j (hsub hj), fun j hj => hJ.side_snd j (hsub hj), hJ.fit,
      fun j hj => hJ.ratio j (hsub hj), hJ.disjoint.subset (Finset.coe_subset.2 hsub)⟩
  have hF := H u ((le_max_left _ _).trans hu) l h hh h1 hN hlog ι J' corner s₁ s₂ n hJ' hn d hd
    (fun j => θ j * z j) p (fun j hj => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hθ j (hsub hj))).trans (hz j (hsub hj)))
    fun j hj => hp j (hsub hj)
  have hscale : u ^ Cε * h ^ 2 ≤ u ^ (max Cε 1) * h ^ 2 :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _))
      (sq_nonneg h)
  exact (potForm_rules hscale le_rfl).2 _ _ hF fun _ => le_rfl

end AndersonEdge
