module

public import AndersonEdge.Plane.Fraction
public import Anderson2D.Prob.McDiarmid

/-!
# The variance of the count of a window

The resampling of one site changes the count of an interval by at most two, so that the variance of
the count is at most four times the number of sites, uniformly in the disorder, §74 [pow:sec].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The levels counted with multiplicity -/

section Levels

variable {l : ℕ} [NeZero l]

/-- The torus operator of (2.2) [eq:model] is Hermitian. -/
private theorem variance_hermitian (M : ℝ) (V : Site l → ℝ) : (hamiltonian M V).IsHermitian :=
  Anderson2D.hamiltonian_isHermitian M V

/-- An eigenvalue of a Hermitian matrix is at most the sum of the moduli of the entries, for the
count of §74 [pow:sec]. -/
private theorem variance_abs_eigenvalue_le {n : Type*} [Fintype n] [DecidableEq n]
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

/-- The ordered eigenvalues of the torus operator are continuous in the sample, for the count of
§74 [pow:sec]. -/
private theorem variance_continuous_ordered (M : ℝ) :
    Continuous fun V : Site l → ℝ => (variance_hermitian M V).eigenvalues₀ := by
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
    have := variance_abs_eigenvalue_le (variance_hermitian M V)
      (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    simpa [Matrix.IsHermitian.eigenvalues] using this
  · obtain ⟨U, hU, ha⟩ := mapClusterPt_iff_ultrafilter.1 ha
    rw [tendsto_pi_nhds] at ha
    have hanti : Antitone a := fun i k hik =>
      le_of_tendsto_of_tendsto' (ha k) (ha i) fun V =>
        (variance_hermitian M V).eigenvalues₀_antitone hik
    have hchar : ∀ V : Site l → ℝ, (hamiltonian M V).charpoly =
        ∏ k, (Polynomial.X - Polynomial.C (((variance_hermitian M V).eigenvalues₀ k : ℝ) : ℂ)) :=
      fun V => by
        rw [(variance_hermitian M V).charpoly_eq]
        exact Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
          fun k => Polynomial.X - Polynomial.C (((variance_hermitian M V).eigenvalues₀ k : ℝ) : ℂ)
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
    have hms : Finset.univ.val.map (variance_hermitian M V₀).eigenvalues₀ =
        Finset.univ.val.map a := by
      refine Multiset.map_injective Complex.ofReal_injective ?_
      rw [Multiset.map_map, Multiset.map_map]
      exact hroots
    rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hms
    exact List.ofFn_inj.1 (List.Perm.eq_of_sortedGE hanti.sortedGE_ofFn
      (variance_hermitian M V₀).eigenvalues₀_antitone.sortedGE_ofFn hms.symm)

/-- The number of levels in a Borel set, counted with multiplicity, is a Borel function of the
sample, §74 [pow:sec]. -/
private theorem variance_measurable_levels (M : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun V : Site l → ℝ =>
      ∑ j, J.indicator (fun _ => (1 : ℝ)) ((variance_hermitian M V).eigenvalues j) :=
  Finset.measurable_sum _ fun _ _ => (measurable_const.indicator hJ).comp
    ((continuous_apply _).comp (variance_continuous_ordered M)).measurable

/-- Changing the potential at one site changes the number of levels in an interval, counted with
multiplicity, by at most two, §74 [pow:sec]. -/
private theorem variance_levels_sub_le (M : ℝ) {J : Set ℝ} (hJ : J.OrdConnected) (x : Site l)
    {V W : Site l → ℝ} (h : ∀ y, y ≠ x → V y = W y) :
    |(∑ j, J.indicator (fun _ => (1 : ℝ)) ((variance_hermitian M V).eigenvalues j)) -
      ∑ j, J.indicator (fun _ => (1 : ℝ)) ((variance_hermitian M W).eigenvalues j)| ≤ 2 := by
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
  exact key _ _ (variance_hermitian M V) (variance_hermitian M W) _
    (Anderson2D.fraction_hamiltonian_update M x h)

/-- On a simple frame the number of distinct levels in `J` is the number counted with
multiplicity, §74 [pow:sec]. -/
private theorem variance_count_frame {M : ℝ} (J : Set ℝ) {V v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M V v U) :
    torusSum M J (fun _ _ => 1) V =
      ENNReal.ofReal
        (∑ j, J.indicator (fun _ => (1 : ℝ)) ((variance_hermitian M V).eigenvalues j)) := by
  classical
  obtain ⟨-, hU, hHU⟩ := id h
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hHeq : hamiltonian M V =
      U * (Matrix.diagonal (fun j => (v j : ℂ)) * U.conjTranspose) := by
    rw [← Matrix.mul_assoc, ← hHU, Matrix.mul_assoc, hU', Matrix.mul_one]
  have hchar : (hamiltonian M V).charpoly = (Matrix.diagonal fun j => (v j : ℂ)).charpoly := by
    rw [hHeq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hms : Finset.univ.val.map (variance_hermitian M V).eigenvalues = Finset.univ.val.map v := by
    refine Multiset.map_injective Complex.ofReal_injective ?_
    have hroots := (variance_hermitian M V).roots_charpoly_eq_eigenvalues
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.2 fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hroots
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots.symm
  have hsum : ∑ j, J.indicator (fun _ => (1 : ℝ)) ((variance_hermitian M V).eigenvalues j) =
      ∑ j, J.indicator (fun _ => (1 : ℝ)) (v j) := by
    have := congrArg (fun s => (s.map (J.indicator fun _ => (1 : ℝ))).sum) hms
    simpa only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] using this
  rw [torusSum_eq_frame h J fun _ _ _ _ => Eq.refl (1 : ℝ≥0∞), hsum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : v j ∈ J <;> simp [hj]

/-- For almost every sample the spectrum is simple, so the number of distinct levels in `J` is the
number counted with multiplicity, §74 [pow:sec]. -/
private theorem variance_count_ae {M : ℝ} (hM : 0 < M) (J : Set ℝ) :
    ∀ᵐ V ∂noiseLaw l, torusSum M J (fun _ _ => 1) V =
      ENNReal.ofReal
        (∑ j, J.indicator (fun _ => (1 : ℝ)) ((variance_hermitian M V).eigenvalues j)) := by
  filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with V hV
  obtain ⟨v, U, h⟩ := hV
  exact variance_count_frame J h

end Levels

/-! ### The variance -/

/-- The variance inequality for independent coordinates, for a function that changes by at most
`c i` with the coordinate `i`, §74 [pow:sec]. -/
theorem variance_le_of_diff {ι : Type*} [Fintype ι] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hc : ∀ i, ∀ x y : ι → ℝ, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    ∫⁻ x, ENNReal.ofReal ((f x - ∫ y, f y ∂Measure.pi fun _ => ν) ^ 2) ∂Measure.pi (fun _ => ν) ≤
      ENNReal.ofReal (∑ i, c i ^ 2) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ => ν with hμ
  set m : ℝ := ∫ y, f y ∂μ with hm
  set σ : ℝ := ∑ i, c i ^ 2 with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- The centred function is bounded.
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |f x - m| ≤ C := by
    refine ⟨(∑ i, c i) + |f 0 - m|, fun x => ?_⟩
    have h1 := Anderson2D.mcdiarmid_abs_sub_le_sum hc x 0
    calc |f x - m| = |(f x - f 0) + (f 0 - m)| := by rw [sub_add_sub_cancel]
      _ ≤ |f x - f 0| + |f 0 - m| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 le_rfl
  have hint : ∀ g : ℝ → ℝ, Continuous g → Integrable (fun x => g (f x - m)) μ := by
    intro g hg
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
      hg.continuousOn
    exact Integrable.of_bound (hg.measurable.comp (hf.sub_const m)).aestronglyMeasurable D
      (ae_of_all _ fun x => hD _ (abs_le.1 (hC x)))
  -- The exponential moment at one small `t`, on both sides.
  set t : ℝ := (σ + 1)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hy1 : σ / 8 * t ^ 2 ≤ 1 := by
    have h1 : σ * t ^ 2 ≤ 1 := by
      rw [ht, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    linarith
  have hy0 : 0 ≤ σ / 8 * t ^ 2 := by positivity
  have hplus : ∫ x, Real.exp (t * (f x - m)) ∂μ ≤ Real.exp (σ / 8 * t ^ 2) :=
    Anderson2D.mcdiarmid_integral_exp_le (ν := ν) hf hc t
  have hminus : ∫ x, Real.exp (-t * (f x - m)) ∂μ ≤ Real.exp (σ / 8 * t ^ 2) := by
    rw [← neg_sq t]
    exact Anderson2D.mcdiarmid_integral_exp_le (ν := ν) hf hc (-t)
  have hcosh : ∀ u : ℝ, u ^ 2 / 2 + 1 ≤ (Real.exp u + Real.exp (-u)) / 2 := by
    intro u
    have h1 : (u / 2) ^ 2 ≤ Real.sinh (u / 2) ^ 2 := by
      rw [sq_le_sq, Real.abs_sinh]
      exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    have h2 : Real.cosh u = 2 * Real.sinh (u / 2) ^ 2 + 1 := by
      have h3 := Real.cosh_two_mul (u / 2)
      rw [mul_div_cancel₀ u two_ne_zero, Real.cosh_sq] at h3
      rw [h3]
      ring
    rw [← Real.cosh_eq, h2]
    nlinarith
  have hI : ∫ x, (f x - m) ^ 2 ∂μ ≤ σ := by
    have i2 : Integrable (fun x => (f x - m) ^ 2) μ := hint (fun u => u ^ 2) (continuous_pow 2)
    have ip : Integrable (fun x => Real.exp (t * (f x - m))) μ :=
      hint (fun u => Real.exp (t * u)) (by fun_prop)
    have im : Integrable (fun x => Real.exp (-t * (f x - m))) μ :=
      hint (fun u => Real.exp (-t * u)) (by fun_prop)
    have h1 : ∫ x, (t ^ 2 / 2 * (f x - m) ^ 2 + 1) ∂μ ≤
        ∫ x, (Real.exp (t * (f x - m)) + Real.exp (-t * (f x - m))) / 2 ∂μ := by
      refine integral_mono ((i2.const_mul _).fun_add (integrable_const 1))
        ((ip.fun_add im).div_const 2) fun x => ?_
      refine le_trans (le_of_eq (by ring)) (le_trans (hcosh (t * (f x - m))) (le_of_eq ?_))
      rw [neg_mul]
    rw [integral_add (i2.const_mul _) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_div, integral_add ip im] at h1
    have h2 := (le_abs_self _).trans
      (Real.abs_exp_sub_one_le (x := σ / 8 * t ^ 2) (by rw [abs_of_nonneg hy0]; exact hy1))
    rw [abs_of_nonneg hy0] at h2
    have h3 : t ^ 2 / 2 * ∫ x, (f x - m) ^ 2 ∂μ ≤ t ^ 2 / 2 * (σ / 2) := by linarith
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hint (fun u => u ^ 2) (continuous_pow 2)) (ae_of_all _ fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hI

/-- The number of levels in an interval agrees almost surely with a Borel function that changes by
at most two when one site is resampled, at every sample, §74 [pow:sec]. -/
theorem exists_count_version {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {S : Set ℝ}
    (hS : S.OrdConnected) : ∃ f : (Site l → ℝ) → ℝ, Measurable f ∧
      (∀ x : Site l, ∀ V W : Site l → ℝ, (∀ y, y ≠ x → V y = W y) → |f V - f W| ≤ 2) ∧
      (∀ V, 0 ≤ f V ∧ f V ≤ (l : ℝ) ^ 2) ∧
      ∀ᵐ V ∂noiseLaw l, torusSum M S (fun _ _ => 1) V = ENNReal.ofReal (f V) := by
  refine ⟨fun V => ∑ j, S.indicator (fun _ => (1 : ℝ)) ((variance_hermitian M V).eigenvalues j),
    variance_measurable_levels M hS.measurableSet,
    fun x V W h => variance_levels_sub_le M hS x h, fun V => ⟨?_, ?_⟩, variance_count_ae hM S⟩
  · exact Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · have h1 : ∀ e : ℝ, S.indicator (fun _ => (1 : ℝ)) e ≤ 1 := fun e =>
      Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) e
    refine (Finset.sum_le_sum fun j _ => h1 _).trans_eq ?_
    simp [sq]

/-- The normalized count agrees almost surely with a bounded Borel function with bounded
differences, (74.1) [pow:count]. -/
private theorem variance_normCount_version {l : ℕ} [NeZero l] {lam w : ℝ} (hlam : 0 < lam)
    (hw : 0 < w) {S : Set ℝ} (hS : S.OrdConnected) :
    ∃ g : (Site l → ℝ) → ℝ, Measurable g ∧
      (∀ x : Site l, ∀ V W : Site l → ℝ, (∀ y, y ≠ x → V y = W y) →
        |g V - g W| ≤ 2 / ((l : ℝ) ^ 2 * lam ^ 2 * w)) ∧
      (∀ V, |g V| ≤ (l : ℝ) ^ 2 / ((l : ℝ) ^ 2 * lam ^ 2 * w)) ∧
      normCount l lam w S =ᵐ[noiseLaw l] g := by
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hD : 0 < (l : ℝ) ^ 2 * lam ^ 2 * w := by positivity
  obtain ⟨f, hf, hd, hb, hae⟩ := exists_count_version (l := l) hM hS
  refine ⟨fun V => f V / ((l : ℝ) ^ 2 * lam ^ 2 * w), hf.div_const _, fun x V W h => ?_,
    fun V => ?_, ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hd x V W h) hD.le
  · rw [abs_div, abs_of_pos hD, abs_of_nonneg (hb V).1]
    exact div_le_div_of_nonneg_right (hb V).2 hD.le
  · filter_upwards [hae] with V hV
    rw [normCount, hV, ENNReal.toReal_ofReal (hb V).1]

/-- The mean of the normalized count is the ratio of (74.1) [pow:count]. -/
theorem normCount_mean {l : ℕ} [NeZero l] {lam w : ℝ} (hlam : 0 < lam) (hw : 0 < w) {S : Set ℝ}
    (hS : S.OrdConnected) :
    Integrable (normCount l lam w S) (noiseLaw l) ∧ ∫ ω, normCount l lam w S ω ∂noiseLaw l =
      ((Space.torus l (NeZero.pos l)).total (invDisorder lam) S fun _ => 1).toReal /
        (lam ^ 2 * w) := by
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  obtain ⟨g, hg, -, hgb, hgae⟩ := variance_normCount_version (l := l) hlam hw hS
  refine ⟨(Integrable.of_bound hg.aestronglyMeasurable _ (ae_of_all _ fun V =>
    (Real.norm_eq_abs _).trans_le (hgb V))).congr hgae.symm, ?_⟩
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  obtain ⟨f, hf, -, -, hae⟩ := exists_count_version (l := l) hM hS
  have h1 : AEMeasurable (torusSum (invDisorder lam) S (fun _ _ => 1)) (noiseLaw l) :=
    hf.ennreal_ofReal.aemeasurable.congr (Filter.EventuallyEq.symm hae)
  have h2 : ∀ᵐ V ∂noiseLaw l, torusSum (l := l) (invDisorder lam) S (fun _ _ => 1) V < ∞ := by
    filter_upwards [hae] with V hV
    rw [hV]
    exact ENNReal.ofReal_lt_top
  have h3 : (Space.torus l (NeZero.pos l)).total (invDisorder lam) S (fun _ => 1) =
      (∫⁻ V, torusSum (l := l) (invDisorder lam) S (fun _ _ => 1) V ∂noiseLaw l) /
        (l : ℝ≥0∞) ^ 2 := by simp only [Space.total, Space.intensity]
  simp only [normCount]
  rw [integral_div, integral_toReal h1 h2, h3, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, div_div, mul_assoc]

/-- The second moment about `m` is the variance plus the square of the distance from `m` to the
mean, for the last step of the proof of Theorem 33 [pow:main]. -/
private theorem variance_second_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hgb : ∀ a, |g a| ≤ C)
    {K : ℝ} (hK : 0 ≤ K)
    (hv : ∫⁻ a, ENNReal.ofReal ((g a - ∫ b, g b ∂μ) ^ 2) ∂μ ≤ ENNReal.ofReal K) (m : ℝ) :
    ∫⁻ a, ENNReal.ofReal ((g a - m) ^ 2) ∂μ ≤ ENNReal.ofReal (K + (∫ b, g b ∂μ - m) ^ 2) := by
  set e := ∫ b, g b ∂μ with he
  have hbd : ∀ᵐ a ∂μ, ‖g a‖ ≤ C := ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (hgb a)
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C hbd
  have hmem : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable C hbd
  have hsq : ∀ r : ℝ, Integrable (fun a => (g a - r) ^ 2) μ := fun r =>
    (hmem.sub (memLp_const r)).integrable_sq
  have hV : ∫ a, (g a - e) ^ 2 ∂μ ≤ K := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hsq e) (ae_of_all _ fun _ => sq_nonneg _)] at hv
    exact (ENNReal.ofReal_le_ofReal_iff hK).1 hv
  have hexp : ∫ a, (g a - m) ^ 2 ∂μ = ∫ a, (g a - e) ^ 2 ∂μ + (e - m) ^ 2 := by
    have h1 : (fun a => (g a - m) ^ 2) =
        fun a => (g a - e) ^ 2 + (2 * (e - m) * (g a - e) + (e - m) ^ 2) := by
      funext a
      ring
    have h2 : Integrable (fun a => 2 * (e - m) * (g a - e)) μ :=
      (hgi.sub (integrable_const e)).const_mul _
    rw [h1, integral_add (hsq e) (h2.fun_add (integrable_const _)),
      integral_add h2 (integrable_const _), integral_const_mul,
      integral_sub hgi (integrable_const _)]
    simp [← he]
  rw [← ofReal_integral_eq_lintegral_ofReal (hsq m) (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by rw [hexp]; linarith)

/-- The variance of the normalized count is `O((l² λ⁴ w²)⁻¹)`; the second moment about any point `m`
has in addition the square of the distance from `m` to the mean, §74 [pow:sec]. -/
theorem normCount_second {l : ℕ} [NeZero l] {lam w : ℝ} (hlam : 0 < lam) (hw : 0 < w) {S : Set ℝ}
    (hS : S.OrdConnected) :
    (∫⁻ ω, ENNReal.ofReal ((normCount l lam w S ω -
        ∫ ω', normCount l lam w S ω' ∂noiseLaw l) ^ 2) ∂noiseLaw l ≤
          ENNReal.ofReal (4 / ((l : ℝ) ^ 2 * lam ^ 4 * w ^ 2))) ∧
      ∀ m : ℝ, ∫⁻ ω, ENNReal.ofReal ((normCount l lam w S ω - m) ^ 2) ∂noiseLaw l ≤
        ENNReal.ofReal (4 / ((l : ℝ) ^ 2 * lam ^ 4 * w ^ 2) +
          (∫ ω', normCount l lam w S ω' ∂noiseLaw l - m) ^ 2) := by
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  obtain ⟨g, hg, hgd, hgb, hgae⟩ := variance_normCount_version (l := l) hlam hw hS
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hmean : ∫ ω, normCount l lam w S ω ∂noiseLaw l = ∫ ω, g ω ∂noiseLaw l :=
    integral_congr_ae hgae
  have htr : ∀ m : ℝ, ∫⁻ ω, ENNReal.ofReal ((normCount l lam w S ω - m) ^ 2) ∂noiseLaw l =
      ∫⁻ ω, ENNReal.ofReal ((g ω - m) ^ 2) ∂noiseLaw l := fun m =>
    lintegral_congr_ae (by
      filter_upwards [hgae] with V hV
      rw [hV])
  have hvar : ∫⁻ ω, ENNReal.ofReal ((g ω - ∫ ω', g ω' ∂noiseLaw l) ^ 2) ∂noiseLaw l ≤
      ENNReal.ofReal (4 / ((l : ℝ) ^ 2 * lam ^ 4 * w ^ 2)) := by
    have h : ∫⁻ ω, ENNReal.ofReal ((g ω - ∫ ω', g ω' ∂noiseLaw l) ^ 2) ∂noiseLaw l ≤
        ENNReal.ofReal (∑ _x : Site l, (2 / ((l : ℝ) ^ 2 * lam ^ 2 * w)) ^ 2) :=
      variance_le_of_diff (ν := ProbabilityTheory.gaussianReal 0 1) hg
        (c := fun _ => 2 / ((l : ℝ) ^ 2 * lam ^ 2 * w)) hgd
    have hsum : (∑ _x : Site l, (2 / ((l : ℝ) ^ 2 * lam ^ 2 * w)) ^ 2) =
        4 / ((l : ℝ) ^ 2 * lam ^ 4 * w ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    rwa [hsum] at h
  refine ⟨?_, fun m => ?_⟩
  · rw [htr, hmean]
    exact hvar
  · rw [htr, hmean]
    exact variance_second_le (noiseLaw l) hg hgb (by positivity) hvar m

end AndersonEdge
