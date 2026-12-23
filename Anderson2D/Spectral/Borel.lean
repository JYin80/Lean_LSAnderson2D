module

public import Anderson2D.MainDefs
public import Anderson2D.Count.Radius
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Borel measurability of frame statistics

A function that agrees, on a Borel set of full measure, with a Borel function along a Borel
relation with sections is almost everywhere strongly measurable (projection of analytic sets).
The simple frames form a Borel relation, and the counts of (2.5) [bulk:counts] and the total
variation and time supremum of (2.7) [bulk:variation] are Borel functions of the frame.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- If a Borel relation `R` has a section over every point of a Borel set `G` of full measure,
and `f` agrees on `G` with a Borel function `F` along `R`, then `f` is a.e. strongly
measurable. -/
theorem aestronglyMeasurable_of_measurableSet_graph {Ω Y : Type*} [TopologicalSpace Ω]
    [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure Ω} {R : Set (Ω × Y)} {G : Set Ω} {F : Y → ℝ}
    {f : Ω → ℝ} (hR : MeasurableSet R) (hG : MeasurableSet G) (hF : Measurable F)
    (hGμ : ∀ᵐ ω ∂μ, ω ∈ G) (hex : ∀ ω ∈ G, ∃ y, (ω, y) ∈ R)
    (hf : ∀ ω ∈ G, ∀ y, (ω, y) ∈ R → f ω = F y) :
    AEStronglyMeasurable f μ := by
  -- The part of `G` where `f` lies in `B` is the projection of a Borel set, hence analytic.
  have hA : ∀ B : Set ℝ, MeasurableSet B → AnalyticSet (G ∩ f ⁻¹' B) := by
    intro B hB
    have himg : Prod.fst '' (R ∩ (G ×ˢ (F ⁻¹' B))) = G ∩ f ⁻¹' B := by
      ext ω
      constructor
      · rintro ⟨⟨ω', y⟩, ⟨hy, hωG, hyB⟩, rfl⟩
        exact ⟨hωG, by rw [Set.mem_preimage, hf ω' hωG y hy]; exact hyB⟩
      · rintro ⟨hωG, hωB⟩
        obtain ⟨y, hy⟩ := hex ω hωG
        refine ⟨(ω, y), ⟨hy, hωG, ?_⟩, rfl⟩
        rw [Set.mem_preimage, ← hf ω hωG y hy]
        exact hωB
    rw [← himg]
    exact (hR.inter (hG.prod (hF hB))).analyticSet_image measurable_fst
  -- Its complement in `G` is analytic too, so measurable separation makes it Borel.
  have hmeas : ∀ B : Set ℝ, MeasurableSet B → MeasurableSet (G ∩ f ⁻¹' B) := by
    intro B hB
    have hdis : Disjoint (G ∩ f ⁻¹' B) (G ∩ f ⁻¹' Bᶜ) :=
      Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
    obtain ⟨W, hsub, hW, hWm⟩ := (hA B hB).measurablySeparable (hA Bᶜ hB.compl) hdis
    have heq : G ∩ f ⁻¹' B = G ∩ W := by
      refine Set.Subset.antisymm (fun _ h => ⟨h.1, hsub h⟩) fun ω h => ⟨h.1, ?_⟩
      by_contra hn
      exact Set.disjoint_left.mp hW ⟨h.1, hn⟩ h.2
    rw [heq]
    exact hG.inter hWm
  have hg : Measurable (G.indicator f) := by
    intro B hB
    rw [Set.indicator_preimage, Set.ite, Set.inter_comm]
    exact (hmeas B hB).union ((measurable_zero hB).diff hG)
  exact ⟨G.indicator f, hg.stronglyMeasurable,
    hGμ.mono fun _ hω => (Set.indicator_of_mem hω f).symm⟩

/-- Two matrix-valued maps with measurable entries agree on a measurable set. -/
private theorem borel_measurableSet_matrix_eq {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {A B : α → Matrix ι ι ℂ} (hA : ∀ i j, Measurable fun p => A p i j)
    (hB : ∀ i j, Measurable fun p => B p i j) : MeasurableSet {p | A p = B p} := by
  have h : {p | A p = B p} = ⋂ i, ⋂ j, {p | A p i j = B p i j} := by
    ext p
    simp [← Matrix.ext_iff]
  rw [h]
  exact .iInter fun i => .iInter fun j => measurableSet_eq_fun (hA i j) (hB i j)

/-- The simple frames form a Borel set of samples, eigenvalues and eigenvector arrays. -/
theorem measurableSet_simpleFrame (M : ℝ) :
    MeasurableSet {p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) |
      simpleFrame M p.1 p.2.1 p.2.2} := by
  have hv : ∀ j : Site l, Measurable
      fun p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) => p.2.1 j :=
    fun j => (measurable_pi_apply j).comp measurable_snd.fst
  have hU : ∀ i j : Site l, Measurable
      fun p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) => p.2.2 i j :=
    fun _ _ => measurable_snd.snd.eval_matrix
  have hH : ∀ i j : Site l, Measurable
      fun p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) =>
        hamiltonian M p.1 i j := by
    intro i j
    simp only [hamiltonian, Matrix.add_apply, Matrix.diagonal_apply]
    refine measurable_const.add ?_
    split_ifs
    · exact Complex.measurable_ofReal.comp
        (((measurable_pi_apply i).comp measurable_fst).div_const _)
    · exact measurable_const
  have hinj : MeasurableSet
      {p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) |
        Function.Injective p.2.1} := by
    have h : {p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) |
        Function.Injective p.2.1} = ⋂ i, ⋂ j, {p | p.2.1 i = p.2.1 j → i = j} := by
      ext p
      simp [Function.Injective]
    rw [h]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun (hv i) (hv j)).compl
  have horth : MeasurableSet
      {p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) |
        p.2.2.conjTranspose * p.2.2 = 1} := by
    refine borel_measurableSet_matrix_eq (fun i j => ?_) (fun _ _ => measurable_const)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (continuous_star.measurable.comp (hU k i)).mul (hU k j)
  have heig : MeasurableSet
      {p : (Site l → ℝ) × ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) |
        hamiltonian M p.1 * p.2.2 = p.2.2 * Matrix.diagonal (fun j => (p.2.1 j : ℂ))} := by
    refine borel_measurableSet_matrix_eq (fun i j => ?_) (fun i j => ?_)
    · simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ => (hH i k).mul (hU k j)
    · simp only [Matrix.mul_diagonal]
      exact (hU i j).mul (Complex.measurable_ofReal.comp (hv j))
  exact hinj.inter (horth.inter heig)

/-- A count of the columns satisfying Borel conditions is a Borel function. -/
private theorem borel_measurable_tally {α : Type*} [MeasurableSpace α] {p : α → Site l → Prop}
    (h : ∀ j, MeasurableSet {a | p a j}) : Measurable fun a => tally (p a) := by
  classical
  have hsum : (fun a => tally (p a)) = fun a => ∑ j, if p a j then (1 : ℝ) else 0 := by
    funext a
    rw [Finset.sum_boole]
    unfold tally
    congr
  rw [hsum]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite (h j) measurable_const measurable_const

/-- The radius test of (2.4) [bulk:tests] at the eigenvalue of a column is a Borel condition on
the frame. -/
private theorem borel_measurableSet_halfMass (M c : ℝ) (j : Site l) :
    MeasurableSet {p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ |
      halfMassWithin (fun x => p.2 x j) (Real.exp (c * scale M (p.1 j)))} := by
  have hr : Measurable fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      Real.exp (c * scale M (p.1 j)) := by
    unfold scale height
    fun_prop
  have hcol : Measurable fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      fun x => p.2 x j :=
    Measurable.of_eval fun _ => measurable_snd.eval_matrix
  -- The cutoff depends on the frame; natural cutoffs below it suffice.
  have h : {p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ |
        halfMassWithin (fun x => p.2 x j) (Real.exp (c * scale M (p.1 j)))} =
      ⋃ n : ℕ, {p | (n : ℝ) ≤ Real.exp (c * scale M (p.1 j))} ∩
        {p | halfMassWithin (fun x => p.2 x j) n} := by
    ext p
    refine ⟨fun hp => Set.mem_iUnion.mpr ?_, fun hp => ?_⟩
    · have h0 := (Real.exp_pos (c * scale M (p.1 j))).le
      exact ⟨_, Nat.floor_le h0, (halfMassWithin_floor _ h0).mp hp⟩
    · obtain ⟨n, hn, hm⟩ := Set.mem_iUnion.mp hp
      exact halfMassWithin_mono hn hm
  rw [h]
  exact .iUnion fun n => (hr measurableSet_Ici).inter (hcol (measurableSet_halfMassWithin _))

/-- The three counts are Borel functions of the frame. -/
theorem measurable_frameCounts (M a E cLow cHigh : ℝ) :
    Measurable (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
        (frameCounts M a E cLow cHigh p.1 p.2).total) ∧
      Measurable (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
        (frameCounts M a E cLow cHigh p.1 p.2).small) ∧
      Measurable (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
        (frameCounts M a E cLow cHigh p.1 p.2).large) := by
  have hw : ∀ j : Site l, MeasurableSet
      {p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ | p.1 j ∈ energyWindow M a E} :=
    fun j => ((measurable_pi_apply j).comp measurable_fst) measurableSet_Icc
  exact ⟨borel_measurable_tally hw,
    borel_measurable_tally fun j => (hw j).inter (borel_measurableSet_halfMass M cLow j),
    borel_measurable_tally fun j => (hw j).inter (borel_measurableSet_halfMass M cHigh j).compl⟩

/-- The total variation on a Borel set is a Borel function of the frame. -/
theorem measurable_frameVariation {J : Set ℝ} (hJ : MeasurableSet J) (x y : Site l) :
    Measurable (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      frameVariation J p.1 p.2 x y) := by
  classical
  refine Finset.measurable_sum _ fun j _ => Measurable.ite
    (((measurable_pi_apply j).comp measurable_fst) hJ) ?_ measurable_const
  exact (measurable_snd.eval_matrix.mul
    (continuous_star.measurable.comp measurable_snd.eval_matrix)).norm

/-- The time supremum of the evolved kernel on a Borel set is a Borel function of the frame. -/
theorem measurable_frameOrbit_sSup {J : Set ℝ} (hJ : MeasurableSet J) (x y : Site l) :
    Measurable (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      sSup (frameOrbit J p.1 p.2 x y)) := by
  classical
  have : Countable (Set.range ((↑) : ℚ → ℝ)) := (Set.countable_range _).to_subtype
  let g : ℝ → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ → ℝ := fun t p =>
    ‖∑ j : Site l, if p.1 j ∈ J then
      Complex.exp (-Complex.I * (t : ℂ) * (p.1 j : ℂ)) * atomEntry p.2 x y j else 0‖
  -- The kernel is continuous in time, so rational times give the same supremum.
  have h : (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      sSup (frameOrbit J p.1 p.2 x y)) = fun p => ⨆ t : Set.range ((↑) : ℚ → ℝ), g t p := by
    funext p
    have hc : Continuous fun t => g t p := by
      refine (continuous_finsetSum _ fun j _ => ?_).norm
      split_ifs
      · fun_prop
      · exact continuous_const
    exact (Dense.ciSup' (Rat.denseRange_cast (𝕜 := ℝ)) hc).symm
  rw [h]
  refine .iSup fun t => (Finset.measurable_sum _ fun j _ => Measurable.ite
    (((measurable_pi_apply j).comp measurable_fst) hJ) ?_ measurable_const).norm
  have hv : Measurable fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ => (p.1 j : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_fst)
  exact (Complex.measurable_exp.comp (measurable_const.mul hv)).mul
    (measurable_snd.eval_matrix.mul
      (continuous_star.measurable.comp measurable_snd.eval_matrix))

end Anderson2D
end
