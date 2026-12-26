module

public import Anderson2D.Count.Transport
public import AndersonEdge.Count.PlaneTally
public import AndersonEdge.Count.Positive
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# The spectrum on the plane is the whole line

The support clause of Corollary 9 [cor:global], from the positivity of the density of states and the
mixing of the translations.
-/

@[expose] public section

open MeasureTheory

namespace AndersonEdge

/-- A translation-invariant event of the plane law of (2.2) [eq:model] has probability zero or
one. -/
theorem planeLaw_zero_or_one {A : Set (Plane → ℝ)} (hA : MeasurableSet A)
    (hinv : ∀ a : Plane, (fun (ω : Plane → ℝ) (z : Plane) => ω (z + a)) ⁻¹' A = A) :
    planeLaw A = 0 ∨ planeLaw A = 1 := by
  have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  suffices h : planeLaw.real A = 0 ∨ planeLaw.real A = 1 by
    exact h.imp (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (ENNReal.toReal_eq_one_iff _).1
  by_contra hc
  rw [not_or] at hc
  set p := planeLaw.real A with hp
  have hp0 : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hc.1)
  have hp1 : p < 1 := lt_of_le_of_ne measureReal_le_one hc.2
  set ε := p * (1 - p) / 10 with hε
  have hε0 : 0 < ε := div_pos (mul_pos hp0 (sub_pos.2 hp1)) (by norm_num)
  -- `A` is close to a cylinder set on a finite set `s` of sites
  obtain ⟨C, hC, hCA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := planeLaw)
    (isSetRing_measurableCylinders (α := fun _ : Plane => ℝ))
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hA (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε0)
  have hCm : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  -- a translate of `s` that is disjoint from `s`
  let a : Plane := (((2 * s.sup (fun x : Plane => x.1.natAbs) + 1 : ℕ) : ℤ), 0)
  have hd : Disjoint s (s.image fun x => x + a) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    have h1 := Finset.le_sup (f := fun x : Plane => x.1.natAbs) hx
    have h2 := Finset.le_sup (f := fun x : Plane => x.1.natAbs) hy
    simp only [a, Prod.fst_add] at h1 h2
    omega
  have hind : ProbabilityTheory.IndepFun (fun (ω : Plane → ℝ) (i : s) => ω i)
      (fun (ω : Plane → ℝ) (i : s.image fun x => x + a) => ω i) planeLaw :=
    ProbabilityTheory.iIndepFun.indepFun_finset s _ hd
      (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : Plane => ProbabilityTheory.gaussianReal 0 1) (X := fun _ x => x)
        fun _ => measurable_id)
      fun i => measurable_pi_apply i
  set T : (Plane → ℝ) → (Plane → ℝ) := fun ω z => ω (z + a) with hTd
  have hT : MeasurePreserving T planeLaw planeLaw := Anderson2D.measurePreserving_planeShift a
  let S' : Set ((s.image fun x => x + a) → ℝ) :=
    (fun f (i : s) => f ⟨i.val + a, Finset.mem_image_of_mem (fun x => x + a) i.property⟩) ⁻¹' S
  have hS' : MeasurableSet S' := (Measurable.of_eval fun _ => measurable_pi_apply _) hS
  have hprod : planeLaw.real (cylinder s S ∩ T ⁻¹' cylinder s S) =
      planeLaw.real (cylinder s S) * planeLaw.real (cylinder s S) := by
    have h : planeLaw (cylinder s S ∩ T ⁻¹' cylinder s S) =
        planeLaw (cylinder s S) * planeLaw (T ⁻¹' cylinder s S) :=
      hind.measure_inter_preimage_eq_mul S S' hS hS'
    rw [hT.measure_preimage hCm.nullMeasurableSet] at h
    rw [measureReal_def, h, ENNReal.toReal_mul]
    rfl
  have h1 : planeLaw.real (symmDiff (cylinder s S) A) ≤ ε :=
    ENNReal.toReal_le_of_le_ofReal hε0.le hCA.le
  have h2 : planeLaw.real (symmDiff (T ⁻¹' cylinder s S) A) ≤ ε := by
    have h : symmDiff (T ⁻¹' cylinder s S) A = T ⁻¹' symmDiff (cylinder s S) A := by
      conv_lhs => rw [← hinv a]
      rfl
    rw [h, measureReal_def,
      hT.measure_preimage (hCm.symmDiff hA).nullMeasurableSet]
    exact h1
  have h3 : planeLaw.real (cylinder s S) ≤ p + ε := by
    have h : cylinder s S ⊆ A ∪ symmDiff (cylinder s S) A := fun ω hω => by
      by_cases h : ω ∈ A
      · exact .inl h
      · exact .inr (.inl ⟨hω, h⟩)
    exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h1))
  have h4 : p ≤ planeLaw.real (cylinder s S ∩ T ⁻¹' cylinder s S) + ε + ε := by
    have h : A ⊆ (cylinder s S ∩ T ⁻¹' cylinder s S) ∪ symmDiff (cylinder s S) A ∪
        symmDiff (T ⁻¹' cylinder s S) A := fun ω hω => by
      by_cases hC1 : ω ∈ cylinder s S
      · by_cases hC2 : ω ∈ T ⁻¹' cylinder s S
        · exact .inl (.inl ⟨hC1, hC2⟩)
        · exact .inr (.inr ⟨hω, hC2⟩)
      · exact .inl (.inr (.inr ⟨hω, hC1⟩))
    refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans (add_le_add ?_ h2))
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl h1)
  rw [hprod] at h4
  have h5 : planeLaw.real (cylinder s S) * planeLaw.real (cylinder s S) ≤ (p + ε) * (p + ε) :=
    mul_le_mul h3 h3 measureReal_nonneg (by positivity)
  have h6 : ε < 1 := by rw [hε]; nlinarith
  have h7 : 0 < ε * (8 - 2 * p - ε) := mul_pos hε0 (by linarith)
  have h8 : p * p = p - 10 * ε := by rw [hε]; ring
  nlinarith

/-- For one Borel set of positive measure, almost surely some diagonal spectral measure charges it;
used for Corollary 9 [cor:global]. -/
theorem ae_exists_planeKernel_ne_zero {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (hv : 0 < volume J) : ∀ᵐ ω ∂planeLaw, ∃ x, (planeKernel M ω x x).variation J ≠ 0 := by
  have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  set A := {ω | ∃ x, (planeKernel M ω x x).variation J ≠ 0} with hAd
  have hA : MeasurableSet A := by
    have h : A = ⋃ x, {ω | (planeKernel M ω x x).variation J ≠ 0} := by ext; simp [A]
    rw [h]
    exact .iUnion fun x => (measurable_planeKernel_variation M x x hJ)
      (measurableSet_singleton 0).compl
  have hinv : ∀ a : Plane, (fun (ω : Plane → ℝ) (z : Plane) => ω (z + a)) ⁻¹' A = A := fun a => by
    ext ω
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, planeKernel_eq,
      Anderson2D.spectralKernel_shift]
    exact ⟨fun ⟨x, h⟩ => ⟨x + a, h⟩, fun ⟨x, h⟩ => ⟨x - a, by simpa using h⟩⟩
  rcases planeLaw_zero_or_one hA hinv with h | h
  · refine absurd ?_ (lintegral_planeKernel_pos hM 0 hJ hv).ne'
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
    by_contra hc
    exact hω ⟨0, hc⟩
  · exact (prob_compl_eq_zero_iff hA).2 h

/-- The support clause of Corollary 9 [cor:global]: almost surely every nonempty open set of
energies carries some diagonal spectral measure. -/
theorem ae_support_univ {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂planeLaw, ∀ V : Set ℝ, IsOpen V → V.Nonempty →
      ∃ x, (planeKernel M ω x x).variation V ≠ 0 := by
  have h : ∀ᵐ ω ∂planeLaw, ∀ p : ℚ × ℚ, (p.1 : ℝ) < p.2 →
      ∃ x, (planeKernel M ω x x).variation (Set.Ioo (p.1 : ℝ) p.2) ≠ 0 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : (p.1 : ℝ) < p.2
    · filter_upwards [ae_exists_planeKernel_ne_zero hM (J := Set.Ioo (p.1 : ℝ) p.2)
        measurableSet_Ioo (by simpa using hp)] with ω h _ using h
    · exact ae_of_all _ fun ω h => absurd h hp
  filter_upwards [h] with ω hω V hV ⟨v, hv⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV v hv
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show v - ε < v by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show v < v + ε by linarith)
  obtain ⟨x, hx⟩ := hω (a, b) (ha2.trans hb1)
  refine ⟨x, fun h0 => hx (measure_mono_null (fun e he => hb ?_) h0)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [he.1, he.2]

end AndersonEdge
