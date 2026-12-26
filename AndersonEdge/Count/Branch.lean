module

public import AndersonEdge.Bridge
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The two branches of the energy

The set `J_±(I)` of §2.1 [sec:intro] and the scaled set `I` determine each other; `J_±(I)` is an
interval or a Borel set exactly when `I` is, and has measure `λ² |I|`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

variable {sg lam : ℝ}

/-- The scaled energy of the energy `±(B_λ - λ² v)` of §2.1 [sec:intro] is `v`. -/
private theorem invDisorder_mul_sub_branchEnergy (hs : IsEdgeSign sg) (h : 0 < lam) (v : ℝ) :
    invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam v) = v := by
  have hsq : sg ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold branchEnergy invDisorder
  rw [← mul_assoc sg sg, ← sq, hsq, one_mul, sub_sub_cancel,
    inv_mul_cancel_left₀ (pow_ne_zero 2 h.ne')]

/-- The energy on the branch of §2.1 [sec:intro] with scaled energy `M (B_λ ∓ E)` is `E`. -/
private theorem branchEnergy_invDisorder_mul (hs : IsEdgeSign sg) (h : 0 < lam) (E : ℝ) :
    branchEnergy sg lam (invDisorder lam * (shiftedEdge lam - sg * E)) = E := by
  have hsq : sg ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold branchEnergy invDisorder
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 h.ne'), sub_sub_cancel, ← mul_assoc, ← sq, hsq,
    one_mul]

/-- The map `v ↦ ±(B_λ - λ² v)` of §2.1 [sec:intro] is a measurable isomorphism of `ℝ`. -/
private theorem exists_measurableEquiv_branchEnergy (hs : IsEdgeSign sg) (h : 0 < lam) :
    ∃ e : ℝ ≃ᵐ ℝ, ⇑e = branchEnergy sg lam :=
  ⟨{ toFun := branchEnergy sg lam
     invFun := fun E => invDisorder lam * (shiftedEdge lam - sg * E)
     left_inv := invDisorder_mul_sub_branchEnergy hs h
     right_inv := branchEnergy_invDisorder_mul hs h
     measurable_toFun := by
       change Measurable fun v => sg * (shiftedEdge lam - lam ^ 2 * v)
       fun_prop
     measurable_invFun := by
       change Measurable fun E => invDisorder lam * (shiftedEdge lam - sg * E)
       fun_prop }, rfl⟩

/-- Lebesgue measure `dE` is `λ²` times the image of `dv` under `v ↦ ±(B_λ - λ² v)`,
§2.1 [sec:intro]. -/
private theorem volume_eq_smul_map_branchEnergy (hs : IsEdgeSign sg) (h : 0 < lam) :
    (volume : Measure ℝ) =
      ENNReal.ofReal (lam ^ 2) • Measure.map (branchEnergy sg lam) volume := by
  have hsg : sg ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ha : -(sg * lam ^ 2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hsg (pow_ne_zero 2 h.ne'))
  have habs : |(-(sg * lam ^ 2))⁻¹| = (lam ^ 2)⁻¹ := by
    have h1 : |sg| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [abs_inv, abs_neg, abs_mul, h1, one_mul, abs_of_pos (pow_pos h 2)]
  have hb : branchEnergy sg lam =
      (fun x => sg * shiftedEdge lam + x) ∘ fun v => -(sg * lam ^ 2) * v := by
    funext v
    simp only [branchEnergy, Function.comp_apply]
    ring
  rw [hb, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left ha,
    Measure.map_smul _ (by fun_prop), map_add_left_eq_self, habs, smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg lam), mul_inv_cancel₀ (pow_ne_zero 2 h.ne'),
    ENNReal.ofReal_one, one_smul]

/-- `J_±(I)`, §2.1 [sec:intro], as the set of the energies whose scaled energy on the branch lies
in `I`. -/
theorem mem_branchSet_iff (hs : IsEdgeSign sg) (h : 0 < lam) (I : Set ℝ) (E : ℝ) :
    E ∈ branchSet sg lam I ↔ invDisorder lam * (shiftedEdge lam - sg * E) ∈ I := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [invDisorder_mul_sub_branchEnergy hs h]
  · intro hv
    exact ⟨_, hv, branchEnergy_invDisorder_mul hs h E⟩

/-- Every set of energies is `J_±(I)`, §2.1 [sec:intro], for one scaled set `I`. -/
theorem branchSet_preimage (hs : IsEdgeSign sg) (h : 0 < lam) (J : Set ℝ) :
    branchSet sg lam (branchEnergy sg lam ⁻¹' J) = J :=
  Set.image_preimage_eq J fun E => ⟨_, branchEnergy_invDisorder_mul hs h E⟩

/-- The physical width of `J_±(I)`, §2.1 [sec:intro], is `λ² |I|`. -/
theorem volume_branchSet (hs : IsEdgeSign sg) (h : 0 < lam) (I : Set ℝ) :
    volume (branchSet sg lam I) = ENNReal.ofReal (lam ^ 2) * volume I := by
  obtain ⟨e, he⟩ := exists_measurableEquiv_branchEnergy hs h
  conv_lhs => rw [volume_eq_smul_map_branchEnergy hs h]
  rw [smul_apply, smul_eq_mul, branchSet, ← he, e.map_apply,
    Set.preimage_image_eq I e.injective]

/-- `J_±(I)`, §2.1 [sec:intro], is Borel exactly when `I` is. -/
theorem measurableSet_branchSet_iff (hs : IsEdgeSign sg) (h : 0 < lam) (I : Set ℝ) :
    MeasurableSet (branchSet sg lam I) ↔ MeasurableSet I := by
  obtain ⟨e, he⟩ := exists_measurableEquiv_branchEnergy hs h
  rw [branchSet, ← he]
  exact e.measurableSet_image

/-- `J_±(I)`, §2.1 [sec:intro], is an interval exactly when `I` is. -/
theorem ordConnected_branchSet_iff (hs : IsEdgeSign sg) (h : 0 < lam) (I : Set ℝ) :
    (branchSet sg lam I).OrdConnected ↔ I.OrdConnected := by
  have hM : 0 ≤ invDisorder lam := by unfold invDisorder; positivity
  have h2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hb : Monotone (branchEnergy sg lam) ∨ Antitone (branchEnergy sg lam) := by
    rcases hs with rfl | rfl
    · refine .inr fun x y hxy => ?_
      have := mul_le_mul_of_nonneg_left hxy h2
      unfold branchEnergy
      linarith
    · refine .inl fun x y hxy => ?_
      have := mul_le_mul_of_nonneg_left hxy h2
      unfold branchEnergy
      linarith
  have ht : Monotone (fun E => invDisorder lam * (shiftedEdge lam - sg * E)) ∨
      Antitone (fun E => invDisorder lam * (shiftedEdge lam - sg * E)) := by
    rcases hs with rfl | rfl
    · exact .inr fun x y hxy => mul_le_mul_of_nonneg_left (by linarith) hM
    · exact .inl fun x y hxy => mul_le_mul_of_nonneg_left (by linarith) hM
  have hpre : branchSet sg lam I =
      (fun E => invDisorder lam * (shiftedEdge lam - sg * E)) ⁻¹' I :=
    Set.ext (mem_branchSet_iff hs h I)
  obtain ⟨e, he⟩ := exists_measurableEquiv_branchEnergy hs h
  have hinj : Function.Injective (branchEnergy sg lam) := he ▸ e.injective
  constructor
  · intro hJ
    rw [← Set.preimage_image_eq I hinj]
    exact hb.elim hJ.preimage_mono hJ.preimage_anti
  · intro hI
    rw [hpre]
    exact ht.elim hI.preimage_mono hI.preimage_anti

/-- Change of variables from the energy to the scaled energy on one branch, §2.1 [sec:intro]. -/
theorem lintegral_branchSet (hs : IsEdgeSign sg) (h : 0 < lam) (I : Set ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ E in branchSet sg lam I, f E =
      ENNReal.ofReal (lam ^ 2) * ∫⁻ v in I, f (branchEnergy sg lam v) := by
  obtain ⟨e, he⟩ := exists_measurableEquiv_branchEnergy hs h
  conv_lhs => rw [volume_eq_smul_map_branchEnergy hs h]
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, branchSet, ← he,
    e.restrict_map, Set.preimage_image_eq I e.injective, lintegral_map_equiv]

end AndersonEdge
