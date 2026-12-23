module

public import Anderson2D.Plane.Construct
public import Anderson2D.Spectral.Statistics
public import Anderson2D.Spectral.Frame
public import Anderson2D.Spectral.Simple
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Spectral.VariationOpen
public import Anderson2D.Count.WindowScales

/-!
# The window mass on the plane

(48.2) [win:den] on the plane as a limit of the torus densities of two concentric windows.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### The torus density is the mean mass at the origin -/

section Torus

open scoped Matrix

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The diagonal coefficient of a column is its squared modulus. -/
private theorem windowMass_atom (U : Matrix (Site l) (Site l) ℂ) (x j : Site l) :
    ‖atomEntry U x x j‖ = ‖U x j‖ ^ 2 := by
  rw [atomEntry, norm_mul, norm_star, sq]

/-- The total count of a frame with orthonormal columns is the sum over the sites of the
diagonal masses of the window. -/
private theorem windowMass_total (M a E cLow cHigh : ℝ) (v : Site l → ℝ)
    {U : Matrix (Site l) (Site l) ℂ} (hU : Uᴴ * U = 1) :
    (frameCounts M a E cLow cHigh v U).total =
      ∑ x, frameVariation (energyWindow M a E) v U x x := by
  classical
  have hcol : ∀ j, ∑ x, ‖U x j‖ ^ 2 = 1 := fun j => by
    have h := congrArg (fun A : Matrix (Site l) (Site l) ℂ => A j j) hU
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_one] using h
  simp only [frameVariation, windowMass_atom]
  rw [Finset.sum_comm]
  simp only [frameCounts, tally, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [hcol j, Nat.cast_one]
  · simp

/-- The diagonal masses of a set and of its complement add up to one. -/
private theorem windowMass_compl (J : Set ℝ) (v : Site l → ℝ) {U : Matrix (Site l) (Site l) ℂ}
    (hU : Uᴴ * U = 1) (x : Site l) :
    frameVariation J v U x x + frameVariation Jᶜ v U x x = 1 := by
  classical
  have hrow : ∑ j, ‖U x j‖ ^ 2 = 1 := by
    have h := congrArg (fun A : Matrix (Site l) (Site l) ℂ => A x x) (mul_eq_one_comm.mp hU)
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_one] using h
  rw [frameVariation, frameVariation, ← Finset.sum_add_distrib, ← hrow]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : v j ∈ J
  · simp [h, windowMass_atom]
  · simp [h, windowMass_atom]

/-- The noise law is invariant under the translations of the torus. -/
private theorem windowMass_shift_law (x : Site l) :
    MeasurePreserving (fun (ω : Site l → ℝ) i => ω (i + x)) (noiseLaw l) (noiseLaw l) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) (Equiv.addRight x).symm
  unfold noiseLaw
  convert h using 1
  funext ω i
  obtain ⟨j, rfl⟩ := (Equiv.addRight x).symm.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp

/-- A simple frame of a sample, read from the site `x`, is a simple frame of the translated
sample. -/
private theorem windowMass_shift_frame {M : ℝ} {ω : Site l → ℝ} {v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (x : Site l) :
    simpleFrame M (fun i => ω (i + x)) v (Matrix.of fun i j => U (i + x) j) := by
  obtain ⟨hv, hU, hH⟩ := h
  have hham : ∀ i k, hamiltonian M (fun i => ω (i + x)) i k =
      hamiltonian M ω (i + x) (k + x) := fun i k => by
    simp only [hamiltonian, hopping, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
      add_left_inj, add_right_comm i x, add_sub_right_comm i x]
  refine ⟨hv, ?_, ?_⟩
  · ext i j
    rw [← hU]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact Equiv.sum_comp (Equiv.addRight x) fun k => star (U k i) * U k j
  · ext i j
    have h1 := congrFun (congrFun hH (i + x)) j
    rw [Matrix.mul_diagonal] at h1 ⊢
    rw [Matrix.of_apply, ← h1]
    simp only [Matrix.mul_apply, Matrix.of_apply, hham]
    exact Equiv.sum_comp (Equiv.addRight x) fun k => hamiltonian M ω (i + x) k * U k j

/-- The mean diagonal mass of a Borel set is the same at every site. -/
private theorem windowMass_shift {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x : Site l) :
    ∫ ω, torusVariation M J x x ω ∂noiseLaw l = ∫ ω, torusVariation M J 0 0 ω ∂noiseLaw l := by
  have hmp := windowMass_shift_law x
  have h1 : ∫ ω, torusVariation M J 0 0 (fun i => ω (i + x)) ∂noiseLaw l =
      ∫ ω, torusVariation M J 0 0 ω ∂noiseLaw l := by
    have hf := (torusVariation_integrable (l := l) hM hJ 0 0).2.aestronglyMeasurable
    rw [← hmp.map_eq] at hf
    have h := integral_map hmp.measurable.aemeasurable hf
    rw [hmp.map_eq] at h
    exact h.symm
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [torusVariation_realizes (l := l) hM J x x,
    hmp.quasiMeasurePreserving.ae (torusVariation_realizes (l := l) hM J 0 0)] with ω h2 h3
  obtain ⟨⟨v, U, h⟩, h4⟩ := h2
  rw [(h4 v U h).2.2, (h3.2 v _ (windowMass_shift_frame h x)).2.2]
  simp only [frameVariation, atomEntry, Matrix.of_apply, zero_add]

/-- On the torus `l⁻² E n` is the mean mass of the window at the origin. -/
private theorem windowMass_density {M a E cLow cHigh : ℝ} (hM : 0 < M)
    {N : (Site l → ℝ) → Counts} (hN : realizesCounts M a E cLow cHigh N) :
    (∫ ω, (N ω).total ∂noiseLaw l) / (l : ℝ) ^ 2 =
      ∫ ω, torusVariation M (energyWindow M a E) (0 : Site l) 0 ω ∂noiseLaw l := by
  have hW : MeasurableSet (energyWindow M a E) := measurableSet_Icc
  have h1 : ∫ ω, (N ω).total ∂noiseLaw l =
      ∫ ω, ∑ x : Site l, torusVariation M (energyWindow M a E) x x ω ∂noiseLaw l := by
    refine integral_congr_ae ?_
    filter_upwards [hN, ae_all_iff.2 fun x : Site l =>
      torusVariation_realizes (l := l) hM (energyWindow M a E) x x] with ω h2 h3
    obtain ⟨⟨v, U, h⟩, h4⟩ := h2
    rw [h4 v U h, windowMass_total _ _ _ _ _ _ h.2.1]
    exact Finset.sum_congr rfl fun x _ => ((h3 x).2 v U h).2.2.symm
  rw [h1, integral_finsetSum _ fun x _ => (torusVariation_integrable hM hW x x).2,
    Finset.sum_congr rfl fun x _ => windowMass_shift hM hW x, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, ZMod.card]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  push_cast
  field_simp

/-- The mean masses of a Borel set and of its complement add up to one. -/
private theorem windowMass_mean_compl {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x : Site l) :
    ∫ ω, torusVariation M Jᶜ x x ω ∂noiseLaw l =
      1 - ∫ ω, torusVariation M J x x ω ∂noiseLaw l := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  rw [eq_sub_iff_add_eq', ← integral_add (torusVariation_integrable hM hJ x x).2
    (torusVariation_integrable hM hJ.compl x x).2]
  have h : ∀ᵐ ω ∂noiseLaw l, torusVariation M J x x ω + torusVariation M Jᶜ x x ω = 1 := by
    filter_upwards [torusVariation_realizes (l := l) hM J x x,
      torusVariation_realizes (l := l) hM Jᶜ x x] with ω h1 h2
    obtain ⟨⟨v, U, h⟩, h3⟩ := h1
    rw [(h3 v U h).2.2, (h2.2 v U h).2.2, windowMass_compl J v h.2.1]
  rw [integral_congr_ae h]
  simp

/-- The torus variation is nonnegative. -/
private theorem windowMass_nonneg (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) :
    0 ≤ torusVariation M J x y ω :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> simp

/-- The mean mass is monotone in the set. -/
private theorem windowMass_mean_mono {M : ℝ} (hM : 0 < M) {J J' : Set ℝ} (hJ : MeasurableSet J)
    (hJ' : MeasurableSet J') (h : J ⊆ J') (x : Site l) :
    ∫ ω, torusVariation M J x x ω ∂noiseLaw l ≤ ∫ ω, torusVariation M J' x x ω ∂noiseLaw l := by
  refine integral_mono (torusVariation_integrable hM hJ x x).2
    (torusVariation_integrable hM hJ' x x).2 fun ω => Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact norm_nonneg _
  · exact le_rfl

end Torus

/-! ### Open sets along the centred tori -/

/-- The mean plane mass of an open set at the origin is at most any number that bounds its mean
torus masses at all large sides. -/
private theorem windowMass_open_le {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) {q : ℝ}
    (hq : ∀ᶠ n : ℕ in atTop,
      ∫ ω, torusVariation M G (0 : Site (n + 1)) 0 ω ∂noiseLaw (n + 1) ≤ q) :
    ∫⁻ ω, (spectralKernel M ω 0 0).variation G ∂planeLaw ≤ ENNReal.ofReal q := by
  have hmp := fun n : ℕ => measurePreserving_planeSquare (n + 1) 0
  have h0 : ∀ n : ℕ, torusSite (n + 1) 0 = 0 := fun n => by simp [torusSite]
  have hpt : ∀ᵐ ω ∂planeLaw, (spectralKernel M ω 0 0).variation G ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal (torusVariation M G (0 : Site (n + 1)) 0 (planeSquare (n + 1) ω 0)))
        atTop := by
    have h1 := ae_all_iff.2 fun n => (hmp n).quasiMeasurePreserving.ae
      (torusVariation_realizes (l := n + 1) hM G 0 0)
    filter_upwards [h1] with ω hω
    choose v U hU using fun n => (hω n).1
    have h2 := variationOpen_le_liminf hU 0 0 hG
    simp only [h0] at h2
    simpa only [fun n => ((hω n).2 (v n) (U n) (hU n)).2.2] using h2
  have hi := fun n : ℕ => (torusVariation_integrable (l := n + 1) hM hG.measurableSet 0 0).2
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.ofReal
      (torusVariation M G (0 : Site (n + 1)) 0 ω)) (noiseLaw (n + 1)) := fun n =>
    (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hint : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal
      (torusVariation M G (0 : Site (n + 1)) 0 (planeSquare (n + 1) ω 0)) ∂planeLaw =
      ENNReal.ofReal (∫ ω, torusVariation M G (0 : Site (n + 1)) 0 ω ∂noiseLaw (n + 1)) :=
    fun n => by
      rw [ofReal_integral_eq_lintegral_ofReal (hi n)
        (ae_of_all _ fun ω => windowMass_nonneg M G 0 0 ω), ← (hmp n).map_eq,
        lintegral_map' ((hmp n).map_eq ▸ hm n) (hmp n).measurable.aemeasurable]
  calc ∫⁻ ω, (spectralKernel M ω 0 0).variation G ∂planeLaw
      ≤ ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (torusVariation M G (0 : Site (n + 1)) 0
          (planeSquare (n + 1) ω 0))) atTop ∂planeLaw := lintegral_mono_ae hpt
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (torusVariation M G (0 : Site (n + 1)) 0
          (planeSquare (n + 1) ω 0)) ∂planeLaw) atTop :=
        lintegral_liminf_le' fun n =>
          (hm n).comp_quasiMeasurePreserving (hmp n).quasiMeasurePreserving
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal q) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [hq] with n hn
        rw [hint n]
        exact ENNReal.ofReal_le_ofReal hn
    _ = _ := liminf_const _

/-! ### The window mass -/

/-- The window mass `E μ_oo(W_a(E))` between the torus densities of `W_a(E)` and `W_{2a}(E)`. -/
theorem windowMass_of_torusCount {M a E cLow cHigh c C cLow' cHigh' c' C' : ℝ} (hM : 0 < M)
    (ha : 0 < a)
    (hlo : ∀ (l : ℕ) [NeZero l], Real.exp (scale M E) ≤ (l : ℝ) →
      countBound l M a E cLow cHigh c C)
    (hhi : ∀ (l : ℕ) [NeZero l], Real.exp (scale M E) ≤ (l : ℝ) →
      countBound l M (2 * a) E cLow' cHigh' c' C') :
    ENNReal.ofReal (c * height M E ^ 2 / M) ≤
        ∫⁻ ω, (spectralKernel M ω 0 0).variation (energyWindow M a E) ∂planeLaw ∧
      ∫⁻ ω, (spectralKernel M ω 0 0).variation (energyWindow M a E) ∂planeLaw ≤
        ENNReal.ofReal (C' * height M E ^ 2 / M) := by
  have hP : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  have hW : ∀ b, MeasurableSet (energyWindow M b E) := fun b => measurableSet_Icc
  have hside : ∀ᶠ n : ℕ in atTop, Real.exp (scale M E) ≤ ((n + 1 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop _
  have hlow : ∀ᶠ n : ℕ in atTop, c * height M E ^ 2 / M ≤
      ∫ ω, torusVariation M (energyWindow M a E) (0 : Site (n + 1)) 0 ω ∂noiseLaw (n + 1) := by
    filter_upwards [hside] with n hn
    obtain ⟨N, hN, -, hden, -⟩ := hlo (n + 1) hn
    exact windowMass_density hM hN ▸ hden.1
  have hhigh : ∀ᶠ n : ℕ in atTop,
      ∫ ω, torusVariation M (energyWindow M (2 * a) E) (0 : Site (n + 1)) 0 ω
        ∂noiseLaw (n + 1) ≤ C' * height M E ^ 2 / M := by
    filter_upwards [hside] with n hn
    obtain ⟨N, hN, -, hden, -⟩ := hhi (n + 1) hn
    exact windowMass_density hM hN ▸ hden.2
  constructor
  · -- the complement of the closed window is open
    have hGo : IsOpen (energyWindow M a E)ᶜ := isClosed_Icc.isOpen_compl
    have hc := windowMass_open_le hM hGo (q := 1 - c * height M E ^ 2 / M) <| by
      filter_upwards [hlow] with n hn
      rw [windowMass_mean_compl hM (hW a)]
      linarith
    have hle : c * height M E ^ 2 / M ≤ 1 := by
      obtain ⟨n, hn⟩ := hlow.exists
      have h1 := windowMass_mean_compl hM (hW a) (0 : Site (n + 1))
      have h2 : 0 ≤ ∫ ω, torusVariation M (energyWindow M a E)ᶜ (0 : Site (n + 1)) 0 ω
          ∂noiseLaw (n + 1) := integral_nonneg (windowMass_nonneg M _ 0 0)
      linarith
    have hsum : ∫⁻ ω, (spectralKernel M ω 0 0).variation (energyWindow M a E) ∂planeLaw +
        ∫⁻ ω, (spectralKernel M ω 0 0).variation (energyWindow M a E)ᶜ ∂planeLaw = 1 := by
      rw [← lintegral_add_right _ (variationOpen_measurable M 0 0 hGo)]
      simp only [measure_add_measure_compl (hW a), (spectralKernel_diag M _ 0).1]
      simp
    calc ENNReal.ofReal (c * height M E ^ 2 / M)
        = 1 - ENNReal.ofReal (1 - c * height M E ^ 2 / M) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.2 hle), sub_sub_cancel]
      _ ≤ 1 - ∫⁻ ω, (spectralKernel M ω 0 0).variation (energyWindow M a E)ᶜ ∂planeLaw :=
          tsub_le_tsub_left hc 1
      _ ≤ _ := tsub_le_iff_right.2 hsum.ge
  · -- the closed window lies in the interior of the doubled one
    set r := a / scale M E with hr
    have hr0 : 0 < r := div_pos ha (scale_bounds hM E).1
    have h2 : 2 * a / scale M E = 2 * r := mul_div_assoc _ _ _
    have hsub : energyWindow M a E ⊆ Set.Ioo (E - 2 * r) (E + 2 * r) := fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hsub' : Set.Ioo (E - 2 * r) (E + 2 * r) ⊆ energyWindow M (2 * a) E := by
      rw [energyWindow, h2]
      exact Set.Ioo_subset_Icc_self
    refine (lintegral_mono fun ω => measure_mono hsub).trans
      (windowMass_open_le hM isOpen_Ioo ?_)
    filter_upwards [hhigh] with n hn
    exact (windowMass_mean_mono hM measurableSet_Ioo (hW _) hsub' 0).trans hn

/-- (48.2) [win:den] on the plane: the window mass is of order `h(E)²/M`. -/
theorem windowMass_of_torus (h : TorusCountTarget) :
    ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a →
      ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ,
        ENNReal.ofReal (c * height M E ^ 2 / M) ≤
            ∫⁻ ω, (spectralKernel M ω 0 0).variation (energyWindow M a E) ∂planeLaw ∧
          ∫⁻ ω, (spectralKernel M ω 0 0).variation (energyWindow M a E) ∂planeLaw ≤
            ENNReal.ofReal (C * height M E ^ 2 / M) := by
  intro κ a hκ hκ4 ha
  obtain ⟨_, _, c, _, M₁, _, _, hc, _, hM₁, h1⟩ := h κ a 1 hκ hκ4 ha one_pos
  obtain ⟨_, _, _, C, M₂, _, _, _, hC, _, h2⟩ := h κ (2 * a) 1 hκ hκ4 (by positivity) one_pos
  refine ⟨c, C, max M₁ M₂, hc, hC, hM₁.trans_le (le_max_left _ _), fun M hM E hE => ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hM
  refine windowMass_of_torusCount (one_pos.trans (hM₁.trans_le hM1)) ha
    (fun l _ hl => h1 M hM1 E hE l ?_)
    (fun l _ hl => h2 M ((le_max_right _ _).trans hM) E hE l ?_)
  · rwa [one_mul]
  · rwa [one_mul]

end Anderson2D
