module

public import Anderson2D.Count.Fraction
public import AndersonEdge.Count.Tail

/-!
# From the ratio of intensities to the mean fraction

(6.2) [plane:fraction] on tori, for an interval of energies and any condition on the energy and the
radius, with the constant `1/8`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The torus operator of (2.2) [eq:model] is Hermitian. -/
private theorem fraction_hermitian (M : ℝ) (V : Site l → ℝ) : (hamiltonian M V).IsHermitian :=
  Anderson2D.hamiltonian_isHermitian M V

/-- An eigenvalue of a Hermitian matrix is at most the sum of the moduli of the entries, for the
levels of §6.4 [ext:5.4]. -/
private theorem fraction_abs_eigenvalue_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ ∑ x, ∑ y, ‖A x y‖ := by
  have hu : ∀ x, ‖hA.eigenvectorBasis i x‖ ≤ 1 := fun x => by
    have := PiLp.norm_apply_le (hA.eigenvectorBasis i) x
    rwa [hA.eigenvectorBasis.orthonormal.1 i] at this
  rw [hA.eigenvalues_eq i]
  refine (RCLike.abs_re_le_norm _).trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hu x)).trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu y)

/-- The ordered eigenvalues of the torus operator are continuous in the sample, §6.4 [ext:5.4]. -/
private theorem fraction_continuous_ordered (M : ℝ) :
    Continuous fun V : Site l → ℝ => (fraction_hermitian M V).eigenvalues₀ := by
  have hH : Continuous fun V : Site l → ℝ => hamiltonian M V := by
    unfold hamiltonian
    exact continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun x =>
      Complex.continuous_ofReal.comp ((continuous_apply x).div_const _)))
  refine continuous_iff_continuousAt.2 fun V₀ => ?_
  set B : (Site l → ℝ) → ℝ := fun V => ∑ x, ∑ y, ‖hamiltonian M V x y‖ with hB
  have hBc : Continuous B :=
    continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => (hH.matrix_elem x y).norm
  refine IsCompact.tendsto_nhds_of_unique_mapClusterPt
    (s := Set.univ.pi fun _ => Set.Icc (-(B V₀ + 1)) (B V₀ + 1))
    (isCompact_univ_pi fun _ => isCompact_Icc) ?_ fun a _ ha => ?_
  · filter_upwards [hBc.continuousAt.eventually_le_const (lt_add_one (B V₀))] with V hV k _
    refine abs_le.1 (le_trans ?_ hV)
    have := fraction_abs_eigenvalue_le (fraction_hermitian M V)
      (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    simpa [Matrix.IsHermitian.eigenvalues] using this
  · obtain ⟨U, hU, ha⟩ := mapClusterPt_iff_ultrafilter.1 ha
    rw [tendsto_pi_nhds] at ha
    have hanti : Antitone a := fun i k hik =>
      le_of_tendsto_of_tendsto' (ha k) (ha i) fun V =>
        (fraction_hermitian M V).eigenvalues₀_antitone hik
    have hchar : ∀ V : Site l → ℝ, (hamiltonian M V).charpoly =
        ∏ k, (Polynomial.X - Polynomial.C (((fraction_hermitian M V).eigenvalues₀ k : ℝ) : ℂ)) :=
      fun V => by
        rw [(fraction_hermitian M V).charpoly_eq]
        exact Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
          fun k => Polynomial.X - Polynomial.C (((fraction_hermitian M V).eigenvalues₀ k : ℝ) : ℂ)
    have hlim : (hamiltonian M V₀).charpoly =
        ∏ k, (Polynomial.X - Polynomial.C ((a k : ℝ) : ℂ)) := by
      refine Polynomial.funext fun z => ?_
      have h1 : Filter.Tendsto (fun V : Site l → ℝ => (hamiltonian M V).charpoly.eval z) U
          (nhds ((hamiltonian M V₀).charpoly.eval z)) := by
        simp_rw [Matrix.eval_charpoly]
        exact ((continuous_const.sub hH).matrix_det.tendsto V₀).mono_left hU
      refine tendsto_nhds_unique h1 ?_
      simp_rw [hchar, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact tendsto_finsetProd _ fun k _ =>
        tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto _).comp (ha k))
    have hroots := congrArg Polynomial.roots ((hchar V₀).symm.trans hlim)
    rw [Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.2 fun _ _ => Polynomial.X_sub_C_ne_zero _),
      Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.2 fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hroots
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
    have hms : Finset.univ.val.map (fraction_hermitian M V₀).eigenvalues₀ =
        Finset.univ.val.map a := by
      refine Multiset.map_injective Complex.ofReal_injective ?_
      rw [Multiset.map_map, Multiset.map_map]
      exact hroots
    rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hms
    exact List.ofFn_inj.1 (List.Perm.eq_of_sortedGE hanti.sortedGE_ofFn
      (fraction_hermitian M V₀).eigenvalues₀_antitone.sortedGE_ofFn hms.symm)

/-- The number of levels in a Borel set, counted with multiplicity, is a Borel function of the
sample, for the bounded differences in the proof of (6.2) [plane:fraction]. -/
private theorem fraction_measurable_levels (M : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun V : Site l → ℝ =>
      ∑ j, J.indicator (fun _ => (1 : ℝ)) ((fraction_hermitian M V).eigenvalues j) :=
  Finset.measurable_sum _ fun _ _ => (measurable_const.indicator hJ).comp
    ((continuous_apply _).comp (fraction_continuous_ordered M)).measurable

/-- Changing the potential at one site changes the number of levels in an interval, counted with
multiplicity, by at most two, §6.4 [ext:5.4]. -/
private theorem fraction_levels_sub_le (M : ℝ) {J : Set ℝ} (hJ : J.OrdConnected) (x : Site l)
    {V W : Site l → ℝ} (h : ∀ y, y ≠ x → V y = W y) :
    |(∑ j, J.indicator (fun _ => (1 : ℝ)) ((fraction_hermitian M V).eigenvalues j)) -
      ∑ j, J.indicator (fun _ => (1 : ℝ)) ((fraction_hermitian M W).eigenvalues j)| ≤ 2 := by
  classical
  have key : ∀ (A B : Matrix (Site l) (Site l) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (s : ℝ), B = A + Matrix.diagonal (Pi.single x (s : ℂ)) →
      |(∑ j, J.indicator (fun _ => (1 : ℝ)) (hA.eigenvalues j)) -
        ∑ j, J.indicator (fun _ => (1 : ℝ)) (hB.eigenvalues j)| ≤ 2 := by
    intro A B hA hB s hBA
    subst hBA
    -- A closed interval that holds the same levels of both matrices as `J`.
    obtain ⟨a, b, hab⟩ : ∃ a b : ℝ,
        ∀ e ∈ Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues,
          (e ∈ J ↔ e ∈ Set.Icc a b) := by
      set S := (Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues).filter
        (· ∈ J) with hS
      rcases S.eq_empty_or_nonempty with h0 | h0
      · refine ⟨1, 0, fun e he => ⟨fun heJ => ?_, fun h => absurd (h.1.trans h.2) (by norm_num)⟩⟩
        have : e ∈ S := Finset.mem_filter.2 ⟨he, heJ⟩
        simp [h0] at this
      · refine ⟨S.min' h0, S.max' h0, fun e he => ⟨fun heJ => ?_, fun h => ?_⟩⟩
        · have : e ∈ S := Finset.mem_filter.2 ⟨he, heJ⟩
          exact ⟨S.min'_le _ this, S.le_max' _ this⟩
        · exact hJ.out (Finset.mem_filter.1 (S.min'_mem h0)).2
            (Finset.mem_filter.1 (S.max'_mem h0)).2 h
    have hcount : ∀ f : Site l → ℝ, (∀ j, f j ∈ J ↔ f j ∈ Set.Icc a b) →
        ∑ j, J.indicator (fun _ => (1 : ℝ)) (f j) =
          (Finset.univ.filter fun j => f j ∈ Set.Icc a b).card := fun f hf => by
      rw [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun j _ => by simp only [Set.indicator_apply, hf j]
    rw [hcount _ fun j => hab _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
      hcount _ fun j => hab _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
    exact_mod_cast Anderson2D.interlace_card_Icc hA x s hB a b
  exact key _ _ (fraction_hermitian M V) (fraction_hermitian M W) _
    (Anderson2D.fraction_hamiltonian_update M x h)

/-- On a simple frame the number of distinct levels in `J` is the number counted with
multiplicity, §6.4 [ext:5.4]. -/
private theorem fraction_count_frame {M : ℝ} (J : Set ℝ) {V v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M V v U) :
    torusSum M J (fun _ _ => 1) V =
      ENNReal.ofReal
        (∑ j, J.indicator (fun _ => (1 : ℝ)) ((fraction_hermitian M V).eigenvalues j)) := by
  classical
  obtain ⟨-, hU, hHU⟩ := id h
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hHeq : hamiltonian M V =
      U * (Matrix.diagonal (fun j => (v j : ℂ)) * U.conjTranspose) := by
    rw [← Matrix.mul_assoc, ← hHU, Matrix.mul_assoc, hU', Matrix.mul_one]
  have hchar : (hamiltonian M V).charpoly = (Matrix.diagonal fun j => (v j : ℂ)).charpoly := by
    rw [hHeq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hms : Finset.univ.val.map (fraction_hermitian M V).eigenvalues = Finset.univ.val.map v := by
    refine Multiset.map_injective Complex.ofReal_injective ?_
    have hroots := (fraction_hermitian M V).roots_charpoly_eq_eigenvalues
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.2 fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hroots
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots.symm
  have hsum : ∑ j, J.indicator (fun _ => (1 : ℝ)) ((fraction_hermitian M V).eigenvalues j) =
      ∑ j, J.indicator (fun _ => (1 : ℝ)) (v j) := by
    have := congrArg (fun s => (s.map (J.indicator fun _ => (1 : ℝ))).sum) hms
    simpa only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] using this
  rw [torusSum_eq_frame h J fun _ _ _ _ => Eq.refl (1 : ℝ≥0∞), hsum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : v j ∈ J <;> simp [hj]

/-- For almost every sample the spectrum is simple, so the number of distinct levels in `J` is the
number counted with multiplicity, §6.4 [ext:5.4]. -/
private theorem fraction_count_ae {M : ℝ} (hM : 0 < M) (J : Set ℝ) :
    ∀ᵐ V ∂noiseLaw l, torusSum M J (fun _ _ => 1) V =
      ENNReal.ofReal
        (∑ j, J.indicator (fun _ => (1 : ℝ)) ((fraction_hermitian M V).eigenvalues j)) := by
  filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with V hV
  obtain ⟨v, U, h⟩ := hV
  exact fraction_count_frame J h

/-- The probability that the number of levels in an interval is at most half of its mean, by bounded
differences, proof of (6.2) [plane:fraction]. -/
theorem count_half_le {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : J.OrdConnected) :
    noiseLaw l {V | 2 * torusSum M J (fun _ _ => 1) V ≤
        ∫⁻ W, torusSum M J (fun _ _ => 1) W ∂noiseLaw l} ≤
      ENNReal.ofReal (Real.exp (-((l : ℝ) ^ 2 *
        ((Space.torus l (NeZero.pos l)).total M J fun _ => 1).toReal ^ 2 / 8))) := by
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  set f : (Site l → ℝ) → ℝ := fun V =>
    ∑ j, J.indicator (fun _ => (1 : ℝ)) ((fraction_hermitian M V).eigenvalues j) with hf
  have hfm : Measurable f := fraction_measurable_levels M hJ.measurableSet
  have hf0 : ∀ V, 0 ≤ f V := fun V =>
    Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hfl : ∀ V, f V ≤ (l : ℝ) ^ 2 := fun V => by
    have h1 : ∀ e : ℝ, J.indicator (fun _ => (1 : ℝ)) e ≤ 1 := fun e =>
      Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) e
    refine (Finset.sum_le_sum fun j _ => h1 _).trans_eq ?_
    simp [sq]
  have hfi : Integrable f (noiseLaw l) :=
    Integrable.of_bound hfm.aestronglyMeasurable ((l : ℝ) ^ 2)
      (ae_of_all _ fun V => by rw [Real.norm_of_nonneg (hf0 V)]; exact hfl V)
  have hn : ∀ᵐ V ∂noiseLaw l, torusSum M J (fun _ _ => 1) V = ENNReal.ofReal (f V) :=
    fraction_count_ae hM J
  have hmean : ∫⁻ W, torusSum (l := l) M J (fun _ _ => 1) W ∂noiseLaw l =
      ENNReal.ofReal (∫ W, f W ∂noiseLaw l) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)]
    exact lintegral_congr_ae hn
  set m := ∫ W, f W ∂noiseLaw l with hm
  have hm0 : 0 ≤ m := integral_nonneg hf0
  have htot : ((Space.torus l (NeZero.pos l)).total M J fun _ => 1).toReal = m / (l : ℝ) ^ 2 := by
    simp only [Space.total, Space.intensity]
    rw [hmean, ENNReal.toReal_div, ENNReal.toReal_ofReal hm0, ENNReal.toReal_pow,
      ENNReal.toReal_natCast]
  have hmc : (noiseLaw l).real {V | f V ≤ m - m / 2} ≤
      Real.exp (-2 * (m / 2) ^ 2 / ∑ _i : Site l, (2 : ℝ) ^ 2) :=
    Anderson2D.mcdiarmid_lower (ι := Site l) (ν := gaussianReal 0 1) hfm (c := fun _ => 2)
      (fun x _ _ h => fraction_levels_sub_le M hJ x h) (t := m / 2) (by positivity)
  have hset : {V : Site l → ℝ | 2 * torusSum M J (fun _ _ => 1) V ≤
      ∫⁻ W, torusSum (l := l) M J (fun _ _ => 1) W ∂noiseLaw l} =ᵐ[noiseLaw l]
        {V | f V ≤ m - m / 2} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hn] with V hV
    rw [hV, hmean, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_le_ofReal_iff hm0]
    constructor <;> intro h <;> linarith
  rw [measure_congr hset, htot, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hmc.trans_eq (congrArg Real.exp ?_))
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- (6.2) [plane:fraction]. -/
theorem fraction_le {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : J.OrdConnected) {F : ℝ → ℕ → Prop}
    (hF : ∀ r, MeasurableSet {e | F e r}) :
    let X := Space.torus l (NeZero.pos l)
    ∫⁻ V, torusSum (l := l) M J (fun e ψ => Space.ind F e (torusRadius ψ)) V /
        max (torusSum (l := l) M J (fun _ _ => 1) V) 1 ∂noiseLaw l ≤
      2 * (X.intensity M J (Space.ind F) / X.total M J fun _ => 1) +
        ENNReal.ofReal (Real.exp (-((l : ℝ) ^ 2 * (X.total M J fun _ => 1).toReal ^ 2 / 8))) := by
  intro X
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  set n : (Site l → ℝ) → ℝ≥0∞ := torusSum M J (fun _ _ => 1) with hn
  set s : (Site l → ℝ) → ℝ≥0∞ :=
    torusSum M J (fun e ψ => Space.ind F e (torusRadius ψ)) with hs
  have hind : ∀ e r, Space.ind F e r ≤ 1 := fun e r => by
    unfold Space.ind
    split_ifs <;> simp
  have hsn : ∀ V, s V ≤ n V := fun V =>
    tsum_le_tsum fun e => iSup₂_mono fun _ _ => hind _ _
  have hX1 : X.total M J (fun _ => 1) = (∫⁻ V, n V ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
    simp only [X, Space.total, Space.intensity, hn]
  have hXF : X.intensity M J (Space.ind F) = (∫⁻ V, s V ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
    simp only [X, Space.intensity, hs]
  have hquot : ∀ V, s V / max (n V) 1 ≤ 1 := fun V =>
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (hsn V).trans (le_max_left _ _))
  by_cases h0 : ∫⁻ V, n V ∂noiseLaw l = 0
  · have ht : X.total M J (fun _ => 1) = 0 := by rw [hX1, h0, ENNReal.zero_div]
    have hone : ∫⁻ V, s V / max (n V) 1 ∂noiseLaw l ≤ 1 :=
      (lintegral_mono hquot).trans_eq (by simp)
    rw [ht]
    refine le_add_of_le_right (hone.trans_eq ?_)
    simp
  have hratio : X.intensity M J (Space.ind F) / X.total M J (fun _ => 1) =
      (∫⁻ V, s V ∂noiseLaw l) / (∫⁻ V, n V ∂noiseLaw l) := by
    have hl0 : ((l : ℝ≥0∞) ^ 2)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top l))
    have hltop : ((l : ℝ≥0∞) ^ 2)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne l)))
    rw [hXF, hX1, div_eq_mul_inv (∫⁻ V, s V ∂noiseLaw l),
      div_eq_mul_inv (∫⁻ V, n V ∂noiseLaw l)]
    exact ENNReal.mul_div_mul_right _ _ hl0 hltop
  set N := ∫⁻ V, n V ∂noiseLaw l with hN
  set T := toMeasurable (noiseLaw l) {V | 2 * n V ≤ N} with hT
  have hpt : ∀ V, s V / max (n V) 1 ≤ 2 * (s V / N) + T.indicator 1 V := fun V => by
    by_cases hV : V ∈ T
    · rw [Set.indicator_of_mem hV, Pi.one_apply]
      exact le_add_of_le_right (hquot V)
    · rw [Set.indicator_of_notMem hV, add_zero]
      have h2 : N < 2 * n V := not_le.1 fun h => hV (subset_toMeasurable _ _ h)
      have h3 : N / 2 ≤ max (n V) 1 :=
        (ENNReal.div_le_of_le_mul' h2.le).trans (le_max_left _ _)
      refine (ENNReal.div_le_div_left h3 _).trans_eq ?_
      rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
        div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
  have hsm : AEMeasurable (fun V => 2 * (s V / N)) (noiseLaw l) := by
    have hmark : Measurable fun p : ℝ × ℕ => Space.ind F p.1 p.2 :=
      measurable_from_prod_countable_left fun r => by
        classical
        unfold Space.ind
        exact Measurable.ite (hF r) measurable_const measurable_const
    exact ((aemeasurable_torusSum hM hJ.measurableSet
      (g := fun e ψ => Space.ind F e (torusRadius ψ))
      (hmark.comp (measurable_fst.prodMk (measurable_torusRadius.comp measurable_snd)))
      fun e ψ c hc => by simp only [torusRadius_smul ψ hc]).div_const N).const_mul 2
  calc ∫⁻ V, s V / max (n V) 1 ∂noiseLaw l
      ≤ ∫⁻ V, (2 * (s V / N) + T.indicator 1 V) ∂noiseLaw l := lintegral_mono hpt
    _ = 2 * ((∫⁻ V, s V ∂noiseLaw l) / N) + noiseLaw l {V | 2 * n V ≤ N} := by
        rw [lintegral_add_left' hsm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0)]
    _ ≤ _ := by
        rw [hratio]
        exact add_le_add le_rfl (count_half_le hM hJ)

end AndersonEdge
