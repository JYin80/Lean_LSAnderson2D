module

public import Anderson2D.Plane.Parseval
public import Anderson2D.Count.Transport
public import Anderson2D.Plane.CountMeasurable
public import Anderson2D.Plane.HalfMassTest
public import Anderson2D.Spectral.Reset
public import Anderson2D.Spectral.VariationOpen
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The anchored density

(3.2) [sp:density]: the mean anchored count is the mean local mass at the origin.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### Translation of vectors -/

private theorem summable_sq {ψ : Plane → ℂ} (h : Memℓp ψ 2) :
    Summable fun y => ‖ψ y‖ ^ 2 := by
  have := h.summable (by norm_num)
  simpa using this

private theorem memlp_shift {ψ : Plane → ℂ} (h : Memℓp ψ 2) (a : Plane) :
    Memℓp (fun y => ψ (y + a)) 2 := by
  refine memℓp_gen ?_
  have := (Equiv.addRight a).summable_iff.2 (h.summable (by norm_num))
  simpa [Function.comp_def] using this

private theorem isUnitVec_shift {ψ : Plane → ℂ} (h : IsUnitVec ψ) (a : Plane) :
    IsUnitVec fun y => ψ (y + a) :=
  ⟨memlp_shift h.1 a, ((Equiv.addRight a).tsum_eq fun y => ‖ψ y‖ ^ 2).trans h.2⟩

private theorem isPlaneEigen_shift {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ}
    (h : IsPlaneEigen M ω e ψ) (a : Plane) :
    IsPlaneEigen M (fun z => ω (z + a)) e fun y => ψ (y + a) := by
  refine ⟨memlp_shift h.1 a, fun h0 => h.2.1 ?_, fun x => ?_⟩
  · funext y
    simpa using congrFun h0 (y - a)
  · have := h.2.2 (x + a)
    simp only [planeApply] at this ⊢
    rw [← this]
    simp only [add_right_comm x _ a, sub_add_eq_add_sub]

/-! ### The first maximizer -/

/-- The lexicographic order on the plane is invariant under translation. -/
private theorem lex_sub_nonneg (y z : Plane) :
    toLex (0 : Plane) ≤ toLex (z - y) ↔ toLex y ≤ toLex z := by
  simp only [Prod.Lex.toLex_le_toLex, Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub]
  omega

/-- A nonzero square-summable vector has a first maximizer in the lexicographic order. -/
theorem densityMass_exists_anchor {ψ : Plane → ℂ} (h : Memℓp ψ 2) (h0 : ψ ≠ 0) :
    ∃ y : Plane, AnchoredAtOrigin fun z => ψ (z + y) := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 h0
  have hpos : 0 < ‖ψ y₀‖ := norm_pos_iff.2 hy₀
  have hfin : {y | ‖ψ y₀‖ ≤ ‖ψ y‖}.Finite := by
    have hev : ∀ᶠ y in Filter.cofinite, ‖ψ y‖ ^ 2 < ‖ψ y₀‖ ^ 2 :=
      (summable_sq h).tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
    refine (Filter.eventually_cofinite.1 hev).subset fun y hy => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢
    exact pow_le_pow_left₀ hpos.le hy 2
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ (fun y => ‖ψ y‖) hfin
    ⟨y₀, le_refl ‖ψ y₀‖⟩
  have hmax' : ∀ y, ‖ψ y‖ ≤ ‖ψ m‖ := fun y => by
    by_cases hy : ‖ψ y₀‖ ≤ ‖ψ y‖
    · exact hmax y hy
    · exact (not_le.1 hy).le.trans hm
  have hfin' : {y | ‖ψ y‖ = ‖ψ m‖}.Finite :=
    hfin.subset fun y hy => (show ‖ψ y₀‖ ≤ ‖ψ m‖ from hm).trans (le_of_eq (Eq.symm hy))
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image _ (fun y : Plane => toLex y) hfin' ⟨m, rfl⟩
  have hk' : ‖ψ k‖ = ‖ψ m‖ := hk
  refine ⟨k, fun y => ?_, fun y hy => ?_⟩
  · simpa only [zero_add, hk'] using hmax' (y + k)
  · have h1 : toLex k ≤ toLex (y + k) := hmin (y + k)
      (show ‖ψ (y + k)‖ = ‖ψ m‖ by simpa only [zero_add, hk'] using hy)
    simpa only [add_sub_cancel_right] using (lex_sub_nonneg k (y + k)).2 h1

/-- The first maximizer is unique, also for two proportional vectors. -/
theorem densityMass_anchor_unique {ψ φ : Plane → ℂ} {s : ℂ} (hs : s ≠ 0) (hφ : φ = s • ψ)
    {y y' : Plane} (h : AnchoredAtOrigin fun z => ψ (z + y))
    (h' : AnchoredAtOrigin fun z => φ (z + y')) : y = y' := by
  have hs' : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hφn : ∀ z, ‖φ z‖ = ‖s‖ * ‖ψ z‖ := fun z => by simp [hφ]
  have h1 : ∀ z, ‖ψ z‖ ≤ ‖ψ y‖ := fun z => by simpa using h.1 (z - y)
  have h1' : ∀ z, ‖ψ z‖ ≤ ‖ψ y'‖ := fun z => by
    have := h'.1 (z - y')
    simp only [sub_add_cancel, zero_add, hφn] at this
    exact le_of_mul_le_mul_left this hs'
  have heq : ‖ψ y‖ = ‖ψ y'‖ := le_antisymm (h1' y) (h1 y')
  have h2 : toLex (0 : Plane) ≤ toLex (y' - y) := h.2 _ (by simpa using heq.symm)
  have h2' : toLex (0 : Plane) ≤ toLex (y - y') := h'.2 _ (by simp [hφn, heq])
  exact toLex.injective (le_antisymm ((lex_sub_nonneg _ _).1 h2) ((lex_sub_nonneg _ _).1 h2'))

/-! ### Energies with first maximizer `y` and the transported mass -/

/-- Energies in `W` with a unit eigenvector that passes `test` and has first maximizer `y`. -/
def densityMass_energies (M : ℝ) (W : Set ℝ) (test : ℝ → (Plane → ℂ) → Prop) (y : Plane)
    (ω : Plane → ℝ) : Set ℝ :=
  {e | e ∈ W ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧
    (AnchoredAtOrigin fun z => ψ (z + y)) ∧ test e ψ}

/-- Energies in `W` with a unit eigenvector that passes `test`. -/
def densityMass_states (M : ℝ) (W : Set ℝ) (test : ℝ → (Plane → ℂ) → Prop)
    (ω : Plane → ℝ) : Set ℝ :=
  {e | e ∈ W ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧ test e ψ}

/-- The mass at `x` of the states with first maximizer `y`: the weight sent from `x` to `y`
in the proof of (3.2) [sp:density]. -/
def densityMass_flow (M : ℝ) (W : Set ℝ) (test : ℝ → (Plane → ℂ) → Prop) (x y : Plane)
    (ω : Plane → ℝ) : ℝ≥0∞ :=
  ∑' e : densityMass_energies M W test y ω, (spectralKernel M ω x x).variation {(e : ℝ)}

/-- The energies with first maximizer at the origin are those counted by `anchoredCount`. -/
theorem densityMass_encard_zero (M : ℝ) (W : Set ℝ) (test : ℝ → (Plane → ℂ) → Prop)
    (ω : Plane → ℝ) :
    ((densityMass_energies M W test 0 ω).encard : ℝ≥0∞) = anchoredCount M W test ω := by
  simp only [densityMass_energies, anchoredCount, add_zero]

private theorem energies_shift_subset {M : ℝ} {W : Set ℝ} {test : ℝ → (Plane → ℂ) → Prop}
    (hshift : ∀ e ψ (a : Plane), (test e (fun y => ψ (y + a)) ↔ test e ψ))
    (y a : Plane) (ω : Plane → ℝ) :
    densityMass_energies M W test (y + a) ω ⊆
      densityMass_energies M W test y fun z => ω (z + a) := by
  rintro e ⟨he, ψ, h1, h2, h3, h4⟩
  refine ⟨he, fun z => ψ (z + a), isPlaneEigen_shift h1 a, isUnitVec_shift h2 a, ?_,
    (hshift e ψ a).2 h4⟩
  simpa only [add_assoc] using h3

/-- Covariance of the energies with a given first maximizer. -/
theorem densityMass_energies_shift {M : ℝ} {W : Set ℝ} {test : ℝ → (Plane → ℂ) → Prop}
    (hshift : ∀ e ψ (a : Plane), (test e (fun y => ψ (y + a)) ↔ test e ψ))
    (y a : Plane) (ω : Plane → ℝ) :
    densityMass_energies M W test (y + a) ω =
      densityMass_energies M W test y fun z => ω (z + a) := by
  refine (energies_shift_subset hshift y a ω).antisymm ?_
  have := energies_shift_subset (M := M) (W := W) hshift (y + a) (-a) fun z => ω (z + a)
  simpa only [add_neg_cancel_right, neg_add_cancel_right] using this

/-- Covariance of the transported mass, for every sample. -/
theorem densityMass_flow_shift {M : ℝ} {W : Set ℝ} {test : ℝ → (Plane → ℂ) → Prop}
    (hshift : ∀ e ψ (a : Plane), (test e (fun y => ψ (y + a)) ↔ test e ψ))
    (x y a : Plane) (ω : Plane → ℝ) :
    densityMass_flow M W test (x + a) (y + a) ω =
      densityMass_flow M W test x y fun z => ω (z + a) := by
  unfold densityMass_flow
  rw [densityMass_energies_shift hshift, spectralKernel_shift]

/-! ### Measurability of the transported mass -/

private theorem isProbabilityMeasure_variation (M : ℝ) (ω : Plane → ℝ) (x : Plane) :
    IsProbabilityMeasure (spectralKernel M ω x x).variation :=
  ⟨(spectralKernel_diag M ω x).1⟩

private theorem variation_singleton_ne_zero {M : ℝ} {ω : Plane → ℝ} {x : Plane} {e : ℝ} :
    (spectralKernel M ω x x).variation {e} ≠ 0 ↔ spectralKernel M ω x x {e} ≠ 0 := by
  have := isProbabilityMeasure_variation M ω x
  rw [(spectralKernel_diag M ω x).2 _ (measurableSet_singleton e), Ne, Ne,
    Complex.ofReal_eq_zero, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)]

private theorem countable_atoms (ν : Measure ℝ) [IsFiniteMeasure ν] :
    {e : ℝ | ν {e} ≠ 0}.Countable := by
  have := Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  simpa [pos_iff_ne_zero] using this

/-- The sum of the atoms of a finite measure over any set of reals is the measure of the atoms
in that set. -/
theorem densityMass_tsum_atoms (ν : Measure ℝ) [IsFiniteMeasure ν] (A : Set ℝ) :
    ∑' e : A, ν {(e : ℝ)} = ν (A ∩ {e | ν {e} ≠ 0}) := by
  have hc : (A ∩ {e | ν {e} ≠ 0}).Countable := (countable_atoms ν).mono Set.inter_subset_right
  have h1 : ν (A ∩ {e | ν {e} ≠ 0}) =
      ∑' e : (A ∩ {e | ν {e} ≠ 0} : Set ℝ), ν {(e : ℝ)} := by
    conv_lhs => rw [← Set.biUnion_of_singleton (A ∩ {e | ν {e} ≠ 0})]
    exact measure_biUnion hc (fun a _ b _ hab => Set.disjoint_singleton.2 hab)
      fun e _ => measurableSet_singleton e
  rw [h1, tsum_subtype A fun e => ν {e}, tsum_subtype _ fun e => ν {e}]
  refine tsum_congr fun e => ?_
  by_cases he : e ∈ A <;> by_cases h0 : ν {e} = 0 <;> simp [he, h0]

/-- The diagonal spectral measure is a measurable function of the sample. -/
theorem densityMass_measurable_variation (M : ℝ) (x : Plane) :
    Measurable fun ω => (spectralKernel M ω x x).variation := by
  have := fun ω => isProbabilityMeasure_variation M ω x
  exact Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := ℝ)) isPiSystem_isOpen
    fun s hs => variationOpen_measurable M x x hs

private theorem measurable_flow_zero (M : ℝ) {W : Set ℝ} (hW : IsClosed W)
    {test : ℝ → (Plane → ℂ) → Prop} (ht : AdmissibleTest test) (x : Plane) :
    Measurable (densityMass_flow M W test x 0) := by
  obtain ⟨T, hT, h⟩ := ht
  have hprob := fun ω => isProbabilityMeasure_variation M ω x
  have hP : MeasurableSet (Prod.fst '' anchoredGraph M W T) :=
    (isFsigma_image_fst (isFsigma_anchoredGraph M hW hT) isCompact_unitPolydisc
      (anchoredGraph_subset M W T)).measurableSet
  have hD : MeasurableSet {p : (Plane → ℝ) × ℝ | spectralKernel M p.1 x x {p.2} ≠ 0} :=
    ((reset_measurable_atom M x x).comp measurable_swap) (measurableSet_singleton 0).compl
  let κ : ProbabilityTheory.Kernel (Plane → ℝ) ℝ :=
    ⟨fun ω => (spectralKernel M ω x x).variation, densityMass_measurable_variation M x⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨hprob⟩
  have hm := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) (hP.inter hD)
  convert hm using 1
  funext ω
  have hset : densityMass_energies M W test 0 ω =
      {e | (ω, e) ∈ Prod.fst '' anchoredGraph M W T} := by
    simp only [densityMass_energies, add_zero]
    exact anchoredCount_set_eq M W h ω
  unfold densityMass_flow
  rw [densityMass_tsum_atoms, hset]
  change _ = (spectralKernel M ω x x).variation _
  congr 1
  ext e
  exact and_congr_right fun _ => variation_singleton_ne_zero

/-- The transported mass is a measurable function of the sample. -/
theorem densityMass_measurable_flow (M : ℝ) {W : Set ℝ} (hW : IsClosed W)
    {test : ℝ → (Plane → ℂ) → Prop} (ht : AdmissibleTest test)
    (hshift : ∀ e ψ (a : Plane), (test e (fun y => ψ (y + a)) ↔ test e ψ)) (x y : Plane) :
    Measurable (densityMass_flow M W test x y) := by
  have h : densityMass_flow M W test x y =
      fun ω => densityMass_flow M W test (x - y) 0 fun z => ω (z + y) := by
    funext ω
    simpa using densityMass_flow_shift (M := M) (W := W) hshift (x - y) 0 y ω
  rw [h]
  exact (measurable_flow_zero M hW ht (x - y)).comp (measurePreserving_planeShift y).measurable

/-! ### Outgoing and incoming mass -/

private theorem eigen_ne_zero_smul {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ φ : Plane → ℂ} {s : ℂ}
    (hφ : IsPlaneEigen M ω e φ) (h : φ = s • ψ) : s ≠ 0 := by
  rintro rfl
  exact hφ.2.1 (by simpa using h)

/-- The total mass sent from `x` is the mass at `x` of all states that pass the test. -/
theorem densityMass_tsum_out {M : ℝ} {W : Set ℝ} {test : ℝ → (Plane → ℂ) → Prop}
    {ω : Plane → ℝ} (hS : SimpleOn M ω W) (x : Plane) :
    ∑' y, densityMass_flow M W test x y ω =
      ∑' e : densityMass_states M W test ω, (spectralKernel M ω x x).variation {(e : ℝ)} := by
  unfold densityMass_flow
  simp_rw [tsum_subtype _ fun e => (spectralKernel M ω x x).variation {e}]
  rw [tsum_comm]
  refine tsum_congr fun e => ?_
  by_cases he : e ∈ densityMass_states M W test ω
  · rw [Set.indicator_of_mem he]
    obtain ⟨heW, ψ, h1, h2, h4⟩ := he
    obtain ⟨y, hy⟩ := densityMass_exists_anchor h1.1 h1.2.1
    have hy' : e ∈ densityMass_energies M W test y ω := ⟨heW, ψ, h1, h2, hy, h4⟩
    rw [tsum_eq_single y, Set.indicator_of_mem hy']
    intro y' hne
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨-, φ, g1, -, g3, -⟩
    obtain ⟨s, hs⟩ := hS e heW ψ φ h1 g1
    exact hne (densityMass_anchor_unique (eigen_ne_zero_smul g1 hs) hs hy g3).symm
  · rw [Set.indicator_of_notMem he, tsum_eq_zero_iff]
    refine fun y => Set.indicator_of_notMem ?_ _
    rintro ⟨heW, ψ, h1, h2, -, h4⟩
    exact he ⟨heW, ψ, h1, h2, h4⟩

/-- The atoms at a simple eigenvalue sum to one over the plane. -/
theorem densityMass_tsum_atom_eq_one {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ}
    (hS : SimpleOn M ω {e}) (hψ : IsPlaneEigen M ω e ψ) (hu : IsUnitVec ψ) :
    ∑' y, (spectralKernel M ω y y).variation {e} = 1 := by
  have hterm : ∀ y, (spectralKernel M ω y y).variation {e} = ENNReal.ofReal (‖ψ y‖ ^ 2) := by
    intro y
    have := isProbabilityMeasure_variation M ω y
    have h1 := (spectralKernel_diag M ω y).2 _ (measurableSet_singleton e)
    rw [spectralKernel_atom_eq hS hψ hu y y, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at h1
    rw [Complex.ofReal_injective h1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_sq hu.1), hu.2,
    ENNReal.ofReal_one]

/-- The total mass received at `y` is the number of energies with first maximizer `y`. -/
theorem densityMass_tsum_in {M : ℝ} {W : Set ℝ} {test : ℝ → (Plane → ℂ) → Prop}
    {ω : Plane → ℝ} (hS : SimpleOn M ω W) (y : Plane) :
    ∑' x, densityMass_flow M W test x y ω =
      ((densityMass_energies M W test y ω).encard : ℝ≥0∞) := by
  unfold densityMass_flow
  rw [tsum_comm]
  have h1 : ∀ e : densityMass_energies M W test y ω,
      ∑' x, (spectralKernel M ω x x).variation {(e : ℝ)} = 1 := by
    rintro ⟨e, heW, ψ, h1, h2, -⟩
    refine densityMass_tsum_atom_eq_one (fun e' he' => ?_) h1 h2
    rw [Set.mem_singleton_iff.1 he']
    exact hS e heW
  simp_rw [h1]
  exact ENNReal.tsum_set_one _

/-! ### The density -/

/-- (3.2) [sp:density]: the mean anchored count equals the mean local mass at the origin of the
states that pass a phase- and shift-invariant test. -/
theorem lintegral_anchoredCount_eq {M : ℝ} (hM : 0 < M) {W : Set ℝ} (hW : IsClosed W)
    {test : ℝ → (Plane → ℂ) → Prop} (ht : AdmissibleTest test)
    (hphase : ∀ e ψ (s : ℂ), ‖s‖ = 1 → (test e (s • ψ) ↔ test e ψ))
    (hshift : ∀ e ψ (a : Plane), (test e (fun y => ψ (y + a)) ↔ test e ψ))
    (hS : ∀ᵐ ω ∂planeLaw, SimpleOn M ω W) :
    ∫⁻ ω, anchoredCount M W test ω ∂planeLaw =
      ∫⁻ ω, ∑' e : {e : ℝ | e ∈ W ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧ test e ψ},
        (spectralKernel M ω 0 0).variation {(e : ℝ)} ∂planeLaw := by
  have _ := hM
  have _ := hphase
  have h := lintegral_tsum_transport (F := densityMass_flow M W test)
    (densityMass_measurable_flow M hW ht hshift) (densityMass_flow_shift hshift)
  calc ∫⁻ ω, anchoredCount M W test ω ∂planeLaw
      = ∫⁻ ω, ∑' y, densityMass_flow M W test y 0 ω ∂planeLaw :=
        lintegral_congr_ae (hS.mono fun ω hω =>
          ((densityMass_tsum_in hω 0).trans (densityMass_encard_zero M W test ω)).symm)
    _ = ∫⁻ ω, ∑' y, densityMass_flow M W test 0 y ω ∂planeLaw := h.symm
    _ = _ := lintegral_congr_ae (hS.mono fun ω hω => densityMass_tsum_out hω 0)

/-- An atom of a diagonal spectral measure is the energy of a unit eigenvector. -/
theorem densityMass_exists_unit_of_atom {M : ℝ} {ω : Plane → ℝ} {x : Plane} {e : ℝ}
    (he : (spectralKernel M ω x x).variation {e} ≠ 0) :
    ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ := by
  have hφ := isPlaneEigen_of_atom (isSpectralKernel_spectralKernel M ω)
    (variation_singleton_ne_zero.1 he)
  set φ : Plane → ℂ := fun y => spectralKernel M ω y x {e}
  have hsum := summable_sq hφ.1
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hφ.2.1
  have hpos : 0 < ∑' y, ‖φ y‖ ^ 2 :=
    hsum.tsum_pos (fun _ => sq_nonneg _) y₀ (pow_pos (norm_pos_iff.2 hy₀) 2)
  set r : ℝ := Real.sqrt (∑' y, ‖φ y‖ ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hrC : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.2 hr0).ne'
  have hmem : Memℓp (((r⁻¹ : ℝ) : ℂ) • φ) 2 := hφ.1.const_smul _
  refine ⟨((r⁻¹ : ℝ) : ℂ) • φ, ⟨hmem, smul_ne_zero hrC hφ.2.1, fun x => ?_⟩, hmem, ?_⟩
  · have := hφ.2.2 x
    simp only [planeApply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination ((r⁻¹ : ℝ) : ℂ) * this
  · have : ∀ y, ‖(((r⁻¹ : ℝ) : ℂ) • φ) y‖ ^ 2 = (r ^ 2)⁻¹ * ‖φ y‖ ^ 2 := fun y => by
      rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr0), mul_pow, inv_pow]
    simp_rw [this]
    rw [tsum_mul_left, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- A finite measure that is the sum of its atoms on `I` is the sum of its atoms on every
subset of `I`. -/
theorem densityMass_tsum_atoms_mono {ν : Measure ℝ} [IsFiniteMeasure ν] {I W : Set ℝ}
    (hWI : W ⊆ I) (h : ν I = ∑' e : I, ν {(e : ℝ)}) :
    ν W = ∑' e : W, ν {(e : ℝ)} := by
  have hD : MeasurableSet {e : ℝ | ν {e} ≠ 0} := (countable_atoms ν).measurableSet
  rw [densityMass_tsum_atoms] at h ⊢
  have h0 : ν (I \ {e | ν {e} ≠ 0}) = 0 := by
    have h1 := measure_inter_add_sdiff (μ := ν) I hD
    rw [← h] at h1
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 (h1.trans (add_zero _).symm)
  have h2 := measure_inter_add_sdiff (μ := ν) W hD
  rw [measure_mono_null (Set.sdiff_subset_sdiff_left hWI) h0, add_zero] at h2
  exact h2.symm

/-- (3.2) [sp:density] for the trivial test under pure point spectrum: the mean anchored count
in a closed `W` is the mean of `μ_oo(W)`. -/
theorem lintegral_anchoredCount_true {M : ℝ} (hM : 0 < M) {I W : Set ℝ} (hW : IsClosed W)
    (hWI : W ⊆ I)
    (h : ∀ᵐ ω ∂planeLaw, PurePointOn I (spectralKernel M ω) ∧ SimpleOn M ω I) :
    ∫⁻ ω, anchoredCount M W (fun _ _ => True) ω ∂planeLaw =
      ∫⁻ ω, (spectralKernel M ω 0 0).variation W ∂planeLaw := by
  rw [lintegral_anchoredCount_eq hM hW admissibleTest_true (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (h.mono fun ω hω e he => hω.2 e (hWI he))]
  refine lintegral_congr_ae (h.mono fun ω hω => ?_)
  have := isProbabilityMeasure_variation M ω 0
  dsimp only
  rw [densityMass_tsum_atoms_mono hWI (hω.1 0),
    tsum_subtype _ fun e => (spectralKernel M ω 0 0).variation {e},
    tsum_subtype _ fun e => (spectralKernel M ω 0 0).variation {e}]
  refine tsum_congr fun e => ?_
  by_cases he : e ∈ densityMass_states M W (fun _ _ => True) ω
  · exact (Set.indicator_of_mem he _).trans
      (Set.indicator_of_mem he.1 fun e => (spectralKernel M ω 0 0).variation {e}).symm
  · refine (Set.indicator_of_notMem he _).trans (Eq.symm ?_)
    refine Set.indicator_apply_eq_zero.2 fun heW => ?_
    by_contra h0
    obtain ⟨ψ, h1, h2⟩ := densityMass_exists_unit_of_atom h0
    exact he ⟨heW, ψ, h1, h2, trivial⟩

end Anderson2D
