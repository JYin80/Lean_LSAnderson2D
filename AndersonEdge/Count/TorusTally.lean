module

public import Anderson2D.Spectral.Measurable
public import AndersonEdge.Count.Radius

/-!
# Sums over states on a torus

Measurability of the sums over states of (2.4) [eq:intensity] for every Borel set of energies and
every Borel phase-invariant weight, and the form of (2.4) at one site.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The half-mass test of (2.3) [eq:radius] on a torus at any cutoff implies the test at the cutoff
`l`, since no torus distance exceeds `l`. -/
private theorem torusTally_halfMass_top {ψ : Site l → ℂ} {r : ℝ} (h : halfMassWithin ψ r) :
    halfMassWithin ψ (l : ℝ) := by
  obtain ⟨z, hz⟩ := h
  have hd : ∀ y : Site l, (torusDist y z : ℝ) ≤ l := fun y => by
    have hc : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
      (min_le_left _ _).trans (ZMod.val_lt _).le
    exact_mod_cast max_le (hc y.1 z.1) (hc y.2 z.2)
  refine ⟨z, hz.trans (Finset.sum_le_sum fun y _ => ?_)⟩
  rw [ite_eq_left (hd y)]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- The radius (2.3) [eq:radius] on a torus is a Borel function of the vector. -/
theorem measurable_torusRadius : Measurable (torusRadius : (Site l → ℂ) → ℕ) := by
  have hm : ∀ r : ℝ, MeasurableSet {ψ : Site l → ℂ | halfMassWithin ψ r} := fun r =>
    Anderson2D.measurableSet_halfMassWithin r
  refine measurable_of_Iic fun k => ?_
  have h : (torusRadius : (Site l → ℂ) → ℕ) ⁻¹' Set.Iic k =
      {ψ | halfMassWithin ψ (k : ℝ)} ∪ {ψ | halfMassWithin ψ (l : ℝ)}ᶜ := by
    ext ψ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro hk
      by_cases hl : halfMassWithin ψ (l : ℝ)
      · have hne : {m : ℕ | halfMassWithin ψ m}.Nonempty := ⟨l, hl⟩
        exact Or.inl (Anderson2D.halfMassWithin_mono (Nat.cast_le.2 hk) (Nat.sInf_mem hne))
      · exact Or.inr hl
    · rintro (hk | hl)
      · exact Nat.sInf_le hk
      · have he : {m : ℕ | halfMassWithin ψ m} = ∅ :=
          Set.eq_empty_of_forall_notMem fun m hm => hl (torusTally_halfMass_top hm)
        simp [torusRadius, he]
  rw [h]
  exact (hm _).union (hm _).compl

/-- The sum over states of (2.4) [eq:intensity] on a torus is a.e. measurable, for every Borel set
of energies and every Borel phase-invariant weight. -/
theorem aemeasurable_torusSum {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : ℝ → (Site l → ℂ) → ℝ≥0∞} (hg : Measurable fun p : ℝ × (Site l → ℂ) => g p.1 p.2)
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    AEMeasurable (torusSum M J g) (noiseLaw l) := by
  classical
  -- A frame is coded by its eigenvalues and the array of its entries, a standard Borel space.
  let κ : (Site l → ℝ) × (Site l × Site l → ℂ) → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ :=
    fun y => (y.1, Matrix.of fun i j => y.2 (i, j))
  have hκ : Measurable κ :=
    measurable_fst.prodMk (Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply (i, j)).comp measurable_snd)
  let F : (Site l → ℝ) × (Site l × Site l → ℂ) → ℝ≥0∞ :=
    fun y => ∑ j, if y.1 j ∈ J then g (y.1 j) (fun x => y.2 (x, j)) else 0
  have hF : Measurable F := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hv : Measurable fun y : (Site l → ℝ) × (Site l × Site l → ℂ) => y.1 j :=
      (measurable_pi_apply j).comp measurable_fst
    have hcol : Measurable fun y : (Site l → ℝ) × (Site l × Site l → ℂ) => fun x => y.2 (x, j) :=
      Measurable.of_eval fun x => (measurable_pi_apply (x, j)).comp measurable_snd
    exact Measurable.ite (hv hJ) (hg.comp (hv.prodMk hcol)) measurable_const
  -- The weight may take the value `∞`, so the sum is moved into `ℝ` by a measurable embedding.
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real ℝ≥0∞
  refine hφ.aemeasurable_comp_iff.1 ?_
  -- A measurable null set that contains the samples with no simple frame.
  set N : Set (Site l → ℝ) := toMeasurable (noiseLaw l)
    {ω | ¬∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M ω v U} with hN
  have hN0 : noiseLaw l N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (Anderson2D.ae_exists_simpleFrame hM)
  have hex : ∀ ω ∈ Nᶜ, ∃ y : (Site l → ℝ) × (Site l × Site l → ℂ),
      simpleFrame M ω (κ y).1 (κ y).2 := by
    intro ω hω
    have h : ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M ω v U := by
      by_contra h
      exact hω (subset_toMeasurable _ _ h)
    obtain ⟨v, U, h⟩ := h
    exact ⟨(v, fun p => U p.1 p.2), h⟩
  refine (Anderson2D.aestronglyMeasurable_of_measurableSet_graph
    (R := {p : (Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ)) |
      simpleFrame M p.1 (κ p.2).1 (κ p.2).2})
    (G := Nᶜ) (F := φ ∘ F)
    ((Anderson2D.measurableSet_simpleFrame M).preimage
      (measurable_fst.prodMk (hκ.comp measurable_snd)))
    (measurableSet_toMeasurable _ _).compl (hφ.measurable.comp hF)
    (compl_mem_ae_iff.2 hN0) hex fun ω _ y hy => ?_).aemeasurable
  exact congrArg φ (torusSum_eq_frame hy J hph)

/-- There are at most `l²` eigenvalues, for every sample: a bound of the sum over states of
(2.4) [eq:intensity]. -/
theorem torusSum_le (M : ℝ) (J : Set ℝ) {g : ℝ → (Site l → ℂ) → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ e ψ, g e ψ ≤ C) (ω : Site l → ℝ) : torusSum M J g ω ≤ (l : ℝ≥0∞) ^ 2 * C := by
  set H := hamiltonian M ω with hH
  -- The real roots of the characteristic polynomial contain all eigenvalues.
  set s : Finset ℝ := H.charpoly.roots.toFinset.preimage ((↑) : ℝ → ℂ)
    Complex.ofReal_injective.injOn with hs
  have hmem : ∀ e ψ, TorusState M ω e ψ → e ∈ s := by
    intro e ψ ⟨hψ, hn⟩
    rw [hs, Finset.mem_preimage, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero, Polynomial.IsRoot.def,
      Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨ψ, fun h0 => by simp [h0] at hn, ?_⟩
    rw [Matrix.sub_mulVec, ← hH] at *
    rw [hψ]
    funext x
    simp
  have hcard : s.card ≤ l ^ 2 := by
    have h1 : s.card ≤ H.charpoly.roots.toFinset.card :=
      Finset.card_le_card_of_injOn ((↑) : ℝ → ℂ) (fun e he => Finset.mem_preimage.1 he)
        Complex.ofReal_injective.injOn
    refine h1.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_))
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_prod, ZMod.card, sq]
  have h0 : ∀ e ∉ s, (⨆ (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ), g e ψ) = 0 :=
    fun e he => by
      simp only [ENNReal.iSup_eq_zero]
      exact fun ψ hψ => absurd (hmem e ψ hψ.2) he
  unfold torusSum
  rw [tsum_eq_sum h0]
  calc _ ≤ s.card • C := Finset.sum_le_card_nsmul _ _ _ fun e _ => iSup₂_le fun ψ _ => h e ψ
    _ ≤ (l : ℝ≥0∞) ^ 2 * C := by
      rw [nsmul_eq_mul]
      have : (s.card : ℝ≥0∞) ≤ (l : ℝ≥0∞) ^ 2 := by exact_mod_cast hcard
      gcongr

/-- Each column of a unitary matrix on the torus has unit mass, as for the normalized eigenstates of
(2.4) [eq:intensity]. -/
private theorem torusTally_col_mass {U : Matrix (Site l) (Site l) ℂ}
    (hU : U.conjTranspose * U = 1) (j : Site l) : ∑ x, ‖U x j‖ₑ ^ 2 = 1 := by
  have h5 : ∑ x, ‖U x j‖ ^ 2 = 1 := by
    have := congrFun (congrFun hU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h6 : ((∑ x, ‖U x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← this]
      push_cast
      exact Finset.sum_congr rfl fun x _ => by
        rw [Matrix.conjTranspose_apply, ← Complex.conj_mul']; rfl
    exact_mod_cast h6
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _, h5, ENNReal.ofReal_one]

omit [NeZero l] in
/-- The weight of (2.4) [eq:intensity] multiplied by the mass at one site is still invariant under
phases. -/
private theorem torusTally_site_phase {g : ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) (x : Site l) :
    ∀ e ψ (c : ℂ), ‖c‖ = 1 → ‖(c • ψ) x‖ₑ ^ 2 * g e (c • ψ) = ‖ψ x‖ₑ ^ 2 * g e ψ := by
  intro e ψ c hc
  have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  rw [hph e ψ c hc, Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]

/-- The sum over states is the sum over the sites of the sums weighted by the mass at the site,
§2.1 [sec:intro]. -/
theorem torusSum_eq_sum_site {M : ℝ} (hM : 0 < M) (J : Set ℝ) {g : ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    ∀ᵐ ω ∂noiseLaw l, torusSum M J g ω =
      ∑ x : Site l, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω := by
  classical
  filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with ω hω
  obtain ⟨v, U, h⟩ := hω
  have h' : simpleFrame M ω v U := h
  rw [torusSum_eq_frame h' J hph,
    Finset.sum_congr rfl fun x _ => torusSum_eq_frame h' J (torusTally_site_phase hph x),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← Finset.sum_mul, torusTally_col_mass h'.2.1, one_mul]
  · rw [Finset.sum_const_zero]

/-- Translating the sample by `a` moves the site of the weighted sum of (2.4) [eq:intensity] by `a`,
the translation invariance on a torus of §2.1 [sec:intro]. -/
private theorem torusTally_shift (M : ℝ) (J : Set ℝ) {g : ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hsh : ∀ e ψ (a : Site l), g e (fun y => ψ (y + a)) = g e ψ) (a x : Site l)
    (ω : Site l → ℝ) :
    torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) (fun y => ω (y + a)) =
      torusSum M J (fun e ψ => ‖ψ (x + a)‖ₑ ^ 2 * g e ψ) ω := by
  have hH : hamiltonian M (fun y => ω (y + a)) =
      (hamiltonian M ω).submatrix (Equiv.addRight a) (Equiv.addRight a) := by
    ext i j
    have h1 : ∀ d : Site l, (j + a = i + a + d ↔ j = i + d) := fun d => by
      rw [add_right_comm, add_left_inj]
    have h2 : ∀ d : Site l, (j + a = i + a - d ↔ j = i - d) := fun d => by
      rw [add_sub_right_comm, add_left_inj]
    simp only [hamiltonian, hopping, Matrix.submatrix_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Equiv.coe_addRight, h1, h2, add_left_inj]
  have hstate : ∀ e φ, TorusState M (fun y => ω (y + a)) e (fun y => φ (y + a)) ↔
      TorusState M ω e φ := by
    intro e φ
    have hmv : (hamiltonian M fun y => ω (y + a)).mulVec (fun y => φ (y + a)) =
        fun y => (hamiltonian M ω).mulVec φ (y + a) := by
      have hφ : (fun y => φ (y + a)) ∘ (Equiv.addRight a).symm = φ := by
        funext y; simp
      rw [hH, Matrix.submatrix_mulVec_equiv, hφ]
      rfl
    refine and_congr ?_ ?_
    · rw [hmv]
      refine ⟨fun h => funext fun y => ?_, fun h => by rw [h]; rfl⟩
      simpa using congrFun h (y - a)
    · exact Iff.of_eq (congrArg (· = 1) (Equiv.sum_comp (Equiv.addRight a) fun y => ‖φ y‖ ^ 2))
  unfold torusSum
  refine tsum_congr fun e => ?_
  let E : (Site l → ℂ) ≃ (Site l → ℂ) :=
    Equiv.arrowCongr (Equiv.addRight a).symm (Equiv.refl ℂ)
  rw [← E.iSup_comp]
  refine iSup_congr fun φ => ?_
  have hE : E φ = fun y => φ (y + a) := rfl
  rw [hE]
  refine iSup_congr_Prop (and_congr_right fun _ => hstate e φ) fun _ => ?_
  simp only [hsh e φ a]

/-- `ν_F(J) = l⁻² E n_J(F)`, §2.1 [sec:intro]: the mean of the sum weighted by the mass at any site,
for a weight that is invariant under phases and translations. -/
theorem lintegral_torusSum_site {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : ℝ → (Site l → ℂ) → ℝ≥0∞} (hg : Measurable fun p : ℝ × (Site l → ℂ) => g p.1 p.2)
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ)
    (hsh : ∀ e ψ (a : Site l), g e (fun y => ψ (y + a)) = g e ψ) (x : Site l) :
    ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω ∂noiseLaw l =
      (∫⁻ ω, torusSum M J g ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
  have hS : ∀ y : Site l,
      AEMeasurable (torusSum M J fun e ψ => ‖ψ y‖ₑ ^ 2 * g e ψ) (noiseLaw l) := fun y =>
    aemeasurable_torusSum hM hJ
      ((((measurable_pi_apply y).comp measurable_snd).eNorm.pow_const 2).mul hg)
      (torusTally_site_phase hph y)
  -- The law of the sample is invariant under translations, so all sites have the same mean.
  have heq : ∀ y : Site l,
      ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ y‖ₑ ^ 2 * g e ψ) ω ∂noiseLaw l =
        ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω ∂noiseLaw l := by
    intro y
    let T := MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.subRight (y - x))
    have hT : MeasurePreserving T (noiseLaw l) (noiseLaw l) :=
      measurePreserving_piCongrLeft (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1)
        (Equiv.subRight (y - x))
    have hTω : ∀ ω : Site l → ℝ, T ω = fun z => ω (z + (y - x)) := fun ω => funext fun z => by
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site l => ℝ)
        (Equiv.subRight (y - x)) ω (z + (y - x))
      simpa using this
    have h := hT.lintegral_comp_emb T.measurableEmbedding
      (torusSum M J fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ)
    simp only [hTω, torusTally_shift M J hsh, add_sub_cancel] at h
    exact h
  have htot : ∫⁻ ω, torusSum M J g ω ∂noiseLaw l =
      (l : ℝ≥0∞) ^ 2 *
        ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω ∂noiseLaw l := by
    rw [lintegral_congr_ae (torusSum_eq_sum_site hM J hph),
      lintegral_finsetSum' _ fun y _ => hS y, Finset.sum_congr rfl fun y _ => heq y,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul, sq]
  have h0 : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne l))
  exact (ENNReal.eq_div_iff h0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top l))).2 htot.symm

end AndersonEdge
