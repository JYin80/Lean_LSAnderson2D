module

public import AndersonEdge.Bridge

/-!
# The half-mass radius

The radius (2.3) [eq:radius] as a family of tests, on the plane and on tori, and its invariance
under phases and translations.
-/

@[expose] public section

namespace AndersonEdge

/-- A closed ball of the max distance on the plane, as in (2.3) [eq:radius], is finite. -/
private theorem finite_planeBall (z : Plane) (r : ℝ) :
    {y : Plane | (planeDist y z : ℝ) ≤ r}.Finite := by
  refine Set.Finite.subset ((Set.finite_Icc (z.1 - ⌊r⌋₊) (z.1 + ⌊r⌋₊)).prod
    (Set.finite_Icc (z.2 - ⌊r⌋₊) (z.2 + ⌊r⌋₊))) fun y hy => ?_
  have h : planeDist y z ≤ ⌊r⌋₊ := Nat.le_floor hy
  simp only [planeDist, max_le_iff] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- The sum in the half-mass test of (2.3) [eq:radius] on the plane is summable for every vector. -/
private theorem summable_planeBall (ψ : Plane → ℂ) (z : Plane) (r : ℝ) :
    Summable fun y => if (planeDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0 :=
  summable_of_ne_finset_zero (s := (finite_planeBall z r).toFinset) fun _ hy =>
    ite_eq_right fun h => hy ((finite_planeBall z r).mem_toFinset.2 h)

/-- The half-mass test on the plane is monotone in the cutoff. -/
theorem planeHalfMassWithin_mono {ψ : Plane → ℂ} {r s : ℝ} (hrs : r ≤ s)
    (h : planeHalfMassWithin ψ r) : planeHalfMassWithin ψ s := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, hz.trans ((summable_planeBall ψ z r).tsum_le_tsum (fun y => ?_)
    (summable_planeBall ψ z s))⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hrs) h2
  · exact sq_nonneg _
  · exact le_rfl

/-- A unit vector on the plane passes the test (2.3) [eq:radius] at some natural cutoff. -/
theorem exists_planeHalfMassWithin {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) :
    ∃ m : ℕ, planeHalfMassWithin ψ m := by
  have hs : Summable fun y => ‖ψ y‖ ^ 2 := by
    by_contra h
    exact zero_ne_one ((tsum_eq_zero_of_not_summable h).symm.trans hψ.2)
  obtain ⟨F, hF⟩ := (hs.hasSum.eventually_const_le
    (show (1 : ℝ) / 2 < ∑' y, ‖ψ y‖ ^ 2 by rw [hψ.2]; norm_num)).exists
  refine ⟨F.sup fun y => planeDist y 0, 0, hF.trans ?_⟩
  refine le_of_eq_of_le (Finset.sum_congr rfl fun y hy => ?_)
    ((summable_planeBall ψ 0 _).sum_le_tsum F fun y _ => ?_)
  · exact (ite_eq_left (Nat.cast_le.2 (Finset.le_sup (f := fun y => planeDist y 0) hy))).symm
  · split_ifs
    · exact sq_nonneg _
    · exact le_rfl

/-- The test at a real cutoff compares the radius (2.3) [eq:radius] with the cutoff. -/
theorem planeHalfMassWithin_iff_radius_le {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) (r : ℝ) :
    planeHalfMassWithin ψ r ↔ (planeRadius ψ : ℝ) ≤ r := by
  refine ⟨fun h => ?_, fun h => planeHalfMassWithin_mono h
    (Nat.sInf_mem (s := {m : ℕ | planeHalfMassWithin ψ m}) (exists_planeHalfMassWithin hψ))⟩
  have hr : 0 ≤ r := by
    by_contra hr
    obtain ⟨z, hz⟩ := h
    have h0 : ∀ y : Plane, ¬(planeDist y z : ℝ) ≤ r := fun y hy =>
      hr ((Nat.cast_nonneg _).trans hy)
    simp only [ite_eq_right (h0 _), tsum_zero] at hz
    norm_num at hz
  have hfloor : planeHalfMassWithin ψ (⌊r⌋₊ : ℝ) := by
    have h' : ∀ d : ℕ, (d : ℝ) ≤ (⌊r⌋₊ : ℝ) ↔ (d : ℝ) ≤ r := fun d => by
      rw [Nat.cast_le, Nat.le_floor_iff hr]
    simpa only [planeHalfMassWithin, h'] using h
  exact (Nat.le_floor_iff hr).1 (Nat.sInf_le hfloor)

/-- The two strict tests of the radius (2.3) [eq:radius] on the plane at a real `R`. -/
theorem planeRadius_tests {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) (R : ℝ) :
    ((planeRadius ψ : ℝ) < R ↔ ∃ j : ℕ, (j : ℝ) < R ∧ planeHalfMassWithin ψ j) ∧
      (R < planeRadius ψ ↔ ¬planeHalfMassWithin ψ R) := by
  refine ⟨⟨fun h => ⟨_, h, (planeHalfMassWithin_iff_radius_le hψ _).2 le_rfl⟩,
    fun ⟨j, hj, h⟩ => ((planeHalfMassWithin_iff_radius_le hψ _).1 h).trans_lt hj⟩, ?_⟩
  rw [planeHalfMassWithin_iff_radius_le hψ, not_le]

/-- The radius (2.3) [eq:radius] on the plane does not depend on the phase. -/
theorem planeRadius_smul (ψ : Plane → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    planeRadius (c • ψ) = planeRadius ψ := by
  have h : planeHalfMassWithin (c • ψ) = planeHalfMassWithin ψ := by
    funext r
    simp only [planeHalfMassWithin, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  simp only [planeRadius, h]

/-- The radius (2.3) [eq:radius] on the plane is invariant under translations. -/
theorem planeRadius_shift (ψ : Plane → ℂ) (a : Plane) :
    planeRadius (fun y => ψ (y + a)) = planeRadius ψ := by
  have hd : ∀ y z : Plane, planeDist (y + a) (z + a) = planeDist y z := fun y z => by
    simp only [planeDist, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  have h : planeHalfMassWithin (fun y => ψ (y + a)) = planeHalfMassWithin ψ := by
    funext r
    refine propext ((Equiv.addRight a).exists_congr fun z => ?_)
    rw [← (Equiv.addRight a).tsum_eq fun y =>
      if (planeDist y ((Equiv.addRight a) z) : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0]
    simp only [Equiv.coe_addRight, hd]
  simp only [planeRadius, h]

/-- The half-mass test on the plane is a Borel condition on the vector. -/
theorem measurableSet_planeHalfMassWithin (r : ℝ) :
    MeasurableSet {ψ : Plane → ℂ | planeHalfMassWithin ψ r} := by
  have h : {ψ : Plane → ℂ | planeHalfMassWithin ψ r} = ⋃ z : Plane,
      {ψ | (1 : ℝ) / 2 ≤ ∑ y ∈ (finite_planeBall z r).toFinset,
        if (planeDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0} := by
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, planeHalfMassWithin]
    refine exists_congr fun z => ?_
    rw [tsum_eq_sum (s := (finite_planeBall z r).toFinset) fun y hy =>
      ite_eq_right fun h : (planeDist y z : ℝ) ≤ r =>
        hy ((finite_planeBall z r).mem_toFinset.2 h)]
  rw [h]
  refine MeasurableSet.iUnion fun z => measurableSet_le measurable_const ?_
  refine Finset.measurable_sum _ fun y _ => ?_
  split_ifs
  · exact (measurable_pi_apply y).norm.pow_const 2
  · exact measurable_const

/-- The radius (2.3) [eq:radius] on a torus does not depend on the phase. -/
theorem torusRadius_smul {l : ℕ} [NeZero l] (ψ : Site l → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    torusRadius (c • ψ) = torusRadius ψ := by
  have h : halfMassWithin (c • ψ) = halfMassWithin ψ := by
    funext r
    simp only [halfMassWithin, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  simp only [torusRadius, h]

/-- The radius (2.3) [eq:radius] on a torus is invariant under translations. -/
theorem torusRadius_shift {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (a : Site l) :
    torusRadius (fun y => ψ (y + a)) = torusRadius ψ := by
  have hd : ∀ y z : Site l, torusDist (y + a) (z + a) = torusDist y z := fun y z => by
    simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  have h : halfMassWithin (fun y => ψ (y + a)) = halfMassWithin ψ := by
    funext r
    refine propext ((Equiv.addRight a).exists_congr fun z => ?_)
    rw [← Equiv.sum_comp (Equiv.addRight a) fun y =>
      if (torusDist y ((Equiv.addRight a) z) : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0]
    simp only [Equiv.coe_addRight, hd]
  simp only [torusRadius, h]

/-- The periodic distance on `ℤ/lℤ`, as in (2.3) [eq:radius], is at most `l / 2`. -/
private theorem cyclicDist_le_half {l : ℕ} [NeZero l] (x y : ZMod l) : cyclicDist x y ≤ l / 2 := by
  have h := ZMod.val_lt (x - y)
  rw [cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs <;> omega

/-- The radius of a unit vector on the torus of side `l` is at most `l / 2`. -/
theorem two_mul_torusRadius_le {l : ℕ} [NeZero l] {ψ : Site l → ℂ}
    (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) : 2 * torusRadius ψ ≤ l := by
  have hd : ∀ y : Site l, (torusDist y 0 : ℝ) ≤ ((l / 2 : ℕ) : ℝ) := fun y =>
    Nat.cast_le.2 (max_le (cyclicDist_le_half _ _) (cyclicDist_le_half _ _))
  have h : halfMassWithin ψ ((l / 2 : ℕ) : ℝ) := by
    refine ⟨0, ?_⟩
    simp only [ite_eq_left (hd _), hψ]
    norm_num
  have : torusRadius ψ ≤ l / 2 := Nat.sInf_le h
  omega

end AndersonEdge
