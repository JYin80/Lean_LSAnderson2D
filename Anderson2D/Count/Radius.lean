module

public import Anderson2D.MainDefs
public import Anderson2D.FrameBound

/-!
# The half-mass radius

The closed half-mass radius of (2.2) [eq:radius] is the least integer `r ≥ 0` such that some
closed max-distance ball of radius `r` carries at least half the mass of the state, the center
being chosen after the state. For a unit vector the real-cutoff test `halfMassWithin ψ r` of the
statement surface holds exactly when this radius is at most `r`, which is how the two radius tests
of (2.4) [bulk:tests] are encoded.
-/

@[expose] public section

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

open Classical in
/-- The closed half-mass radius of (2.2): the least natural `r` with `halfMassWithin ψ r`, and
`0` when there is none (which does not happen for a unit vector). -/
def halfMassRadius (ψ : Site l → ℂ) : ℕ :=
  if h : ∃ r : ℕ, halfMassWithin ψ r then Nat.find h else 0

/-- The test is monotone in the cutoff. -/
theorem halfMassWithin_mono {ψ : Site l → ℂ} {r s : ℝ} (hrs : r ≤ s)
    (h : halfMassWithin ψ r) : halfMassWithin ψ s := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, hz.trans (Finset.sum_le_sum fun y _ => ?_)⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hrs) h2
  · exact sq_nonneg _
  · exact le_rfl

/-- Distances are natural numbers, so a nonnegative real cutoff can be replaced by its floor. -/
theorem halfMassWithin_floor (ψ : Site l → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    halfMassWithin ψ r ↔ halfMassWithin ψ (⌊r⌋₊ : ℝ) := by
  have h : ∀ d : ℕ, (d : ℝ) ≤ r ↔ (d : ℝ) ≤ (⌊r⌋₊ : ℝ) := fun d => by
    rw [Nat.cast_le, Nat.le_floor_iff hr]
  simp only [halfMassWithin, h]

/-- A unit vector passes the test at every cutoff at least the side. -/
theorem halfMassWithin_of_unit {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {r : ℝ}
    (hr : (l : ℝ) ≤ r) : halfMassWithin ψ r := by
  have hc : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  have hd : ∀ y : Site l, (torusDist y 0 : ℝ) ≤ r := fun y =>
    le_trans (Nat.cast_le.mpr (max_le (hc _ _) (hc _ _))) hr
  refine ⟨0, ?_⟩
  simp only [ite_eq_left (hd _), hψ]
  norm_num

/-- For a unit vector the real-cutoff test is the comparison of the radius (2.2) with the cutoff. -/
theorem halfMassWithin_iff_radius_le {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (r : ℝ) :
    halfMassWithin ψ r ↔ (halfMassRadius ψ : ℝ) ≤ r := by
  classical
  rcases lt_or_ge r 0 with hr | hr
  · refine iff_of_false ?_ (not_le.mpr (hr.trans_le (Nat.cast_nonneg _)))
    rintro ⟨z, hz⟩
    have h : ∀ y : Site l, ¬(torusDist y z : ℝ) ≤ r := fun y =>
      not_le.mpr (hr.trans_le (Nat.cast_nonneg _))
    simp only [ite_eq_right (h _), Finset.sum_const_zero] at hz
    norm_num at hz
  · have hex : ∃ n : ℕ, halfMassWithin ψ n := ⟨l, halfMassWithin_of_unit hψ le_rfl⟩
    have hrad : halfMassRadius ψ = Nat.find hex := dite_eq_left hex
    rw [halfMassWithin_floor ψ hr, ← Nat.le_floor_iff hr, hrad, Nat.find_le_iff]
    exact ⟨fun h => ⟨_, le_rfl, h⟩,
      fun ⟨_, hm, h⟩ => halfMassWithin_mono (Nat.cast_le.mpr hm) h⟩

/-- The test is a measurable condition on the state. -/
theorem measurableSet_halfMassWithin (r : ℝ) :
    MeasurableSet {ψ : Site l → ℂ | halfMassWithin ψ r} := by
  have h : {ψ : Site l → ℂ | halfMassWithin ψ r} = ⋃ z : Site l,
      {ψ | (1 : ℝ) / 2 ≤ ∑ y : Site l, if (torusDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0} := by
    ext ψ
    simp [halfMassWithin]
  rw [h]
  refine MeasurableSet.iUnion fun z => (isClosed_le continuous_const ?_).measurableSet
  refine continuous_finsetSum _ fun y _ => ?_
  split_ifs
  · exact (continuous_apply y).norm.pow 2
  · exact continuous_const

end Anderson2D
end
