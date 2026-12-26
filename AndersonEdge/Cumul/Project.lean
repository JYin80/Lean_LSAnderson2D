module

public import AndersonEdge.Cumul.Spectral
public import Anderson2D.Count.Interlace

/-!
# Counts under a map that is almost isometric off a small set

The removal of the eigenspaces of `P 1_Γ P` above `η²` and the min-max step in the change of period
of §74 [pow:sec], for two Hermitian matrices on arbitrary finite sets.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The level `(v + max(a, v) η + 2 η²) / (1 - η²)` reached by the change of period from the window
`[-a, v]`, §74 [pow:sec]. -/
def periodLevel (a v η : ℝ) : ℝ := (v + max a v * η + 2 * η ^ 2) / (1 - η ^ 2)

/-- With `a = 3s` and `v ≤ 2s` the level is at most `v + 7 s η`, §74 [pow:sec]. -/
theorem periodLevel_le {s v η : ℝ} (hs : 1 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 2 * s) (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 2) : periodLevel (3 * s) v η ≤ v + 7 * s * η := by
  have h1 : η ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : max (3 * s) v = 3 * s := max_eq_left (by linarith)
  rw [periodLevel, h2, div_le_iff₀ (by linarith)]
  have h3 : η ^ 2 ≤ η / 2 := by nlinarith
  have h4 : 0 ≤ s * η := by positivity
  have h5 : v * η ^ 2 ≤ 2 * s * (η / 2) := by gcongr
  have h6 : s * η * η ^ 2 ≤ s * η * (1 / 4) := by gcongr
  nlinarith

omit [DecidableEq n] in
/-- `u* u` is the sum of the squared moduli of the entries of `u`. -/
private theorem project_dot_self (u : n → ℂ) :
    star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul', Complex.ofReal_pow]

/-- The form of a real diagonal matrix. -/
private theorem project_dot_diagonal (d : n → ℝ) (u : n → ℂ) :
    star u ⬝ᵥ (diagonal (fun j => (d j : ℂ)) *ᵥ u) = ((∑ j, d j * ‖u j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, ← starRingEnd_apply, mul_left_comm, Complex.conj_mul',
    Complex.ofReal_mul, Complex.ofReal_pow]

omit [DecidableEq m] in
/-- A matrix `V` with `V* V = 1` preserves the inner product. -/
private theorem project_dot_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (c d : n → ℂ) :
    star (V *ᵥ c) ⬝ᵥ (V *ᵥ d) = star c ⬝ᵥ d := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec]

omit [DecidableEq m] in
/-- A matrix `V` with `V* V = 1` preserves the sum of the squared moduli. -/
private theorem project_sum_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (c : n → ℂ) :
    ∑ x, ‖(V *ᵥ c) x‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← project_dot_self, ← project_dot_self, project_dot_isometry hV]

omit [DecidableEq n] in
/-- The form of `V* 1_Γ V` at `c` is the mass of `V c` on `Γ`. -/
private theorem project_dot_collar (V : Matrix m n ℂ) (Γ : Finset m) (c : n → ℂ) :
    star c ⬝ᵥ ((Vᴴ * diagonal (fun x => ((if x ∈ Γ then 1 else 0 : ℝ) : ℂ)) * V) *ᵥ c) =
      ((∑ x ∈ Γ, ‖(V *ᵥ c) x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, project_dot_diagonal]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- For a Hermitian `M` with nonnegative eigenvalues and `t > 0`, the eigenvectors with eigenvalue
at most `t` span a space of codimension at most `t⁻¹ Tr M` on which the form of `M` is at most
`t`. -/
private theorem project_removal {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (h0 : ∀ i, 0 ≤ hM.eigenvalues i) {t : ℝ} (ht : 0 < t) : ∃ E : Submodule ℂ (n → ℂ),
    (Fintype.card n : ℝ) ≤ Module.finrank ℂ E + t⁻¹ * M.trace.re ∧
      ∀ c ∈ E, (star c ⬝ᵥ (M *ᵥ c)).re ≤ t * ∑ j, ‖c j‖ ^ 2 := by
  classical
  refine ⟨Anderson2D.interlace_span hM fun i => hM.eigenvalues i ≤ t, ?_, fun c hc => ?_⟩
  · have htr : M.trace.re = ∑ i, hM.eigenvalues i := by
      rw [hM.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have hbig : ((Finset.univ.filter fun i => ¬ hM.eigenvalues i ≤ t).card : ℝ) * t ≤
        ∑ i, hM.eigenvalues i := by
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ _ t fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => h0 i)
      exact (not_le.1 (Finset.mem_filter.1 hi).2).le
    rw [← le_div_iff₀ ht, div_eq_inv_mul] at hbig
    rw [Anderson2D.interlace_finrank_span, htr,
      ← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun i => hM.eigenvalues i ≤ t, Nat.cast_add]
    exact add_le_add le_rfl hbig
  · have hq := Anderson2D.interlace_quad hM c t
    have hsum : ∑ j, (hM.eigenvalues j - t) *
        ‖(star (hM.eigenvectorUnitary : Matrix n n ℂ) *ᵥ c) j‖ ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hj : hM.eigenvalues j ≤ t
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hj) (sq_nonneg _)
      · rw [Anderson2D.interlace_coord_eq_zero hM _ hc hj, norm_zero, zero_pow two_ne_zero,
          mul_zero]
    have hre := congrArg Complex.re hq
    rw [project_dot_self, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re] at hre
    linarith

/-- Min-max: a space on which the map `T` is injective and the form at `T f` is at most
`w ‖T f‖²` has dimension at most the count through `w`, §74 [pow:sec]. -/
theorem finrank_le_specCount {m : Type*} [Finite m] {K' : Matrix n n ℂ} (hK' : K'.IsHermitian)
    (S : Submodule ℂ (m → ℂ)) (T : (m → ℂ) →ₗ[ℂ] (n → ℂ)) {w : ℝ} (hT : ∀ f ∈ S, T f = 0 → f = 0)
    (hq : ∀ f ∈ S, (∑ y, star (T f y) * K'.mulVec (T f) y).re ≤ w * ∑ y, ‖T f y‖ ^ 2) :
    Module.finrank ℂ S ≤ specCount hK' w := by
  classical
  have hinj : Function.Injective (T.domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (hT f f.property hf)
  have hR : Module.finrank ℂ (S.map T) = Module.finrank ℂ S := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinj
  have hdis : Disjoint (S.map T)
      (Anderson2D.interlace_span hK' fun j => ¬ hK'.eigenvalues j ≤ w) := by
    rw [Submodule.disjoint_def]
    rintro u ⟨f, hf, rfl⟩ hN
    set U : Matrix n n ℂ := (hK'.eigenvectorUnitary : Matrix n n ℂ) with hUdef
    set y := star U *ᵥ T f with hy
    have hy0 : ∀ j, hK'.eigenvalues j ≤ w → y j = 0 := fun j hj =>
      Anderson2D.interlace_coord_eq_zero hK' _ hN (not_not_intro hj)
    have hterm : ∀ j, 0 ≤ (hK'.eigenvalues j - w) * ‖y j‖ ^ 2 := fun j => by
      by_cases hj : hK'.eigenvalues j ≤ w
      · rw [hy0 j hj, norm_zero, zero_pow two_ne_zero, mul_zero]
      · exact mul_nonneg (sub_nonneg.2 (not_le.1 hj).le) (sq_nonneg _)
    have hsum : ∑ j, (hK'.eigenvalues j - w) * ‖y j‖ ^ 2 ≤ 0 := by
      have hre := congrArg Complex.re (Anderson2D.interlace_quad hK' (T f) w)
      rw [project_dot_self, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_re] at hre
      have hle : (star (T f) ⬝ᵥ (K' *ᵥ T f)).re ≤ w * ∑ x, ‖T f x‖ ^ 2 := hq f hf
      exact hre.symm.le.trans (sub_nonpos.2 hle)
    have hall : y = 0 := by
      funext j
      have hj0 : (hK'.eigenvalues j - w) * ‖y j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1
          (le_antisymm hsum (Finset.sum_nonneg fun i _ => hterm i)) j (Finset.mem_univ j)
      by_cases hj : hK'.eigenvalues j ≤ w
      · exact hy0 j hj
      · rcases mul_eq_zero.1 hj0 with h | h
        · exact absurd (sub_eq_zero.1 h).le hj
        · exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero h)
    have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hK'.eigenvectorUnitary.prop
    calc T f = (U * star U) *ᵥ T f := by rw [hU, one_mulVec]
      _ = U *ᵥ y := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hall, mulVec_zero]
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdis
  rw [hR, Anderson2D.interlace_finrank_span, Module.finrank_fintype_fun_eq_card,
    ← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun j => hK'.eigenvalues j ≤ w] at h1
  exact Nat.le_of_add_le_add_right h1

/-- After the eigenspaces of `P 1_Γ P` above `η²` are removed from the range of the projection `P`
on `[-a, v]`, the mass on `Γ` is at most `η²`, the form is at most `v`, and `‖K f‖` is at most
`max(a, v) ‖f‖`. The codimension is at most `η⁻² Tr(P 1_Γ)`, §74 [pow:sec]. -/
theorem exists_small_collar {K : Matrix m m ℂ} (hK : K.IsHermitian) (Γ : Finset m) {a v η : ℝ}
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hη : 0 < η) : ∃ S : Submodule ℂ (m → ℂ),
    (specIn hK (Set.Icc (-a) v) : ℝ) ≤
        Module.finrank ℂ S + (η ^ 2)⁻¹ * ∑ x ∈ Γ, specMass hK (Set.Icc (-a) v) x ∧
      ∀ f ∈ S, ∑ x ∈ Γ, ‖f x‖ ^ 2 ≤ η ^ 2 * ∑ x, ‖f x‖ ^ 2 ∧
        (∑ x, star (f x) * K.mulVec f x).re ≤ v * ∑ x, ‖f x‖ ^ 2 ∧
        ∑ x, ‖K.mulVec f x‖ ^ 2 ≤ max a v ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  classical
  set U : Matrix m m ℂ := (hK.eigenvectorUnitary : Matrix m m ℂ) with hUdef
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  set V : Matrix m {i // hK.eigenvalues i ∈ Set.Icc (-a) v} ℂ :=
    U.submatrix id Subtype.val with hVdef
  have hV : Vᴴ * V = 1 := by
    rw [hVdef, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU,
      submatrix_one _ Subtype.val_injective]
  set lam : {i // hK.eigenvalues i ∈ Set.Icc (-a) v} → ℝ := fun j => hK.eigenvalues j.val with hlam
  have hKV : K * V = V * diagonal fun j => (lam j : ℂ) := by
    ext x j
    have h := congrFun (hK.mulVec_eigenvectorBasis j.val) x
    rw [mul_diagonal, mul_comm]
    simpa [hVdef, hUdef, hlam, Matrix.mul_apply, mulVec, dotProduct, Complex.real_smul] using h
  set M := Vᴴ * diagonal (fun x => ((if x ∈ Γ then 1 else 0 : ℝ) : ℂ)) * V with hMdef
  have hM : M.IsHermitian := isHermitian_conjTranspose_mul_mul V
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))
  have h0 : ∀ i, 0 ≤ hM.eigenvalues i := fun i => by
    have e := project_dot_collar V Γ (hM.eigenvectorBasis i)
    rw [← hMdef] at e
    rw [hM.eigenvalues_eq i, e, RCLike.re_to_complex, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiag : ∀ j, M j j = ((∑ x ∈ Γ, ‖V x j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    have h := project_dot_collar V Γ (Pi.single j 1)
    rw [← hMdef] at h
    simpa [mulVec_single_one, ← Pi.single_star] using h
  have htr : M.trace.re = ∑ x ∈ Γ, specMass hK (Set.Icc (-a) v) x := by
    simp only [trace, diag_apply, hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [specMass, Finset.sum_subtype (p := fun i => hK.eigenvalues i ∈ Set.Icc (-a) v) _
      (fun i => by simp)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hVdef, submatrix_apply, hUdef, IsHermitian.eigenvectorUnitary_apply, id]
  have hcard : Fintype.card {i // hK.eigenvalues i ∈ Set.Icc (-a) v} =
      specIn hK (Set.Icc (-a) v) := by
    unfold specIn
    convert Fintype.card_subtype fun i => hK.eigenvalues i ∈ Set.Icc (-a) v
  obtain ⟨E, hE1, hE2⟩ := project_removal hM h0 (pow_pos hη 2)
  rw [hcard, htr] at hE1
  have hVinj : Function.Injective V.mulVecLin := fun c d h => by
    have h' := congrArg (fun u => Vᴴ *ᵥ u) h
    simpa only [mulVecLin_apply, mulVec_mulVec, hV, one_mulVec] using h'
  refine ⟨E.map V.mulVecLin, ?_, ?_⟩
  · rw [← (Submodule.equivMapOfInjective V.mulVecLin hVinj E).finrank_eq]
    exact hE1
  · rintro f ⟨c, hc, rfl⟩
    rw [mulVecLin_apply]
    have hnorm : ∑ x, ‖(V *ᵥ c) x‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := project_sum_isometry hV c
    have hKf : K *ᵥ (V *ᵥ c) = V *ᵥ (diagonal (fun j => (lam j : ℂ)) *ᵥ c) := by
      rw [mulVec_mulVec, hKV, ← mulVec_mulVec]
    refine ⟨?_, ?_, ?_⟩
    · have h := hE2 c hc
      rw [hMdef, project_dot_collar, Complex.ofReal_re] at h
      rwa [hnorm]
    · have hform : ∑ x, star ((V *ᵥ c) x) * (K *ᵥ (V *ᵥ c)) x =
          ((∑ j, lam j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← project_dot_diagonal, ← project_dot_isometry hV, ← hKf]
        simp only [dotProduct, Pi.star_apply]
      rw [hform, Complex.ofReal_re, hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right j.property.2 (sq_nonneg _)
    · rw [hKf, project_sum_isometry hV, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
      exact abs_le.2 ⟨(neg_le_neg (le_max_left a v)).trans j.property.1,
        j.property.2.trans (le_max_right a v)⟩

/-- The count with a projection in the change of period of §74 [pow:sec]: the map `T` loses mass
only on `Γ`, and the form at `T f` exceeds the form at `f` by at most
`‖1_Γ f‖ ‖K f‖ + 2 ‖1_Γ f‖²`. -/
theorem count_project {K : Matrix m m ℂ} {K' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (T : (m → ℂ) →ₗ[ℂ] (n → ℂ)) (Γ : Finset m) {a v η : ℝ} (ha : 0 ≤ a)
    (hv : 0 ≤ v) (hη : 0 < η) (hη' : η < 1)
    (hT : ∀ f, (∑ x, ‖f x‖ ^ 2) - ∑ x ∈ Γ, ‖f x‖ ^ 2 ≤ ∑ y, ‖T f y‖ ^ 2)
    (hq : ∀ f, (∑ y, star (T f y) * K'.mulVec (T f) y).re ≤
      (∑ x, star (f x) * K.mulVec f x).re +
        Real.sqrt (∑ x ∈ Γ, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖K.mulVec f x‖ ^ 2) +
        2 * ∑ x ∈ Γ, ‖f x‖ ^ 2) :
    (specIn hK (Set.Icc (-a) v) : ℝ) ≤ specCount hK' (periodLevel a v η) +
      (η ^ 2)⁻¹ * ∑ x ∈ Γ, specMass hK (Set.Icc (-a) v) x := by
  obtain ⟨S, hS, hf⟩ := exists_small_collar hK Γ ha hv hη
  have hη2 : 0 < 1 - η ^ 2 := by nlinarith
  have hm : 0 ≤ max a v := ha.trans (le_max_left _ _)
  have key : Module.finrank ℂ S ≤ specCount hK' (periodLevel a v η) := by
    refine finrank_le_specCount hK' S T (fun f hfS h0 => ?_) fun f hfS => ?_
    · obtain ⟨h1, -, -⟩ := hf f hfS
      have h2 := hT f
      rw [h0] at h2
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at h2
      have h3 : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h4 : ∑ x, ‖f x‖ ^ 2 = 0 := by nlinarith
      funext x
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖f x‖).1 h4 x
        (Finset.mem_univ x)
      simpa using this
    · obtain ⟨h1, h2, h3⟩ := hf f hfS
      set A := ∑ x, ‖f x‖ ^ 2 with hA
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have s1 : Real.sqrt (∑ x ∈ Γ, ‖f x‖ ^ 2) ≤ η * Real.sqrt A := by
        refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le]
      have s2 : Real.sqrt (∑ x, ‖K.mulVec f x‖ ^ 2) ≤ max a v * Real.sqrt A := by
        refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]
      have s3 : Real.sqrt (∑ x ∈ Γ, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖K.mulVec f x‖ ^ 2) ≤
          max a v * η * A := by
        refine (mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
        calc η * Real.sqrt A * (max a v * Real.sqrt A)
            = max a v * η * (Real.sqrt A * Real.sqrt A) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hA0]
      have s4 : (1 - η ^ 2) * A ≤ ∑ y, ‖T f y‖ ^ 2 := by have := hT f; linarith
      have hw : 0 ≤ periodLevel a v η := by unfold periodLevel; positivity
      calc _ ≤ (v + max a v * η + 2 * η ^ 2) * A := by have := hq f; nlinarith
        _ = periodLevel a v η * ((1 - η ^ 2) * A) := by unfold periodLevel; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left s4 hw
  have : (Module.finrank ℂ S : ℝ) ≤ specCount hK' (periodLevel a v η) := by exact_mod_cast key
  linarith

end AndersonEdge
