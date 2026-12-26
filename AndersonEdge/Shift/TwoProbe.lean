module

public import AndersonEdge.Removal.Caps

/-!
# Entries of the inverse without probes

The formula for the entry between two added unit probes, and the bound of all far entries of the
inverse without probes outside a small probability, §61.4 [ss:screencheck:4].
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Sampling

/-! ### Finite matrices -/

section Finite

variable {N : ℕ} [NeZero N]

/-- The Hamiltonian on the torus is symmetric. -/
private lemma twoProbe_ham_symm (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  simpa [physHam] using
    Anderson2D.Variation.physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)

omit [NeZero N] in
/-- Added strengths lower the argument of the inverse by `i` times a diagonal matrix. -/
private lemma twoProbe_scatArg_add (H : Matrix (Site N) (Site N) ℝ) (a δ : Site N → ℝ) (E : ℝ) :
    scatArg H (a + δ) E 0 =
      scatArg H a E 0 - Complex.I • Matrix.diagonal (fun z => ((δ z : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [scatArg]
    ring
  · simp [scatArg, h]

/-- A vector in the kernel of the argument vanishes where the strength is positive: the imaginary
part of the quadratic form is minus the sum of the strengths times the squared moduli. -/
private lemma twoProbe_ker {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ z, 0 ≤ a z) (E : ℝ) {w : Site N → ℂ} (hw : scatArg H a E 0 *ᵥ w = 0) {z : Site N}
    (hz : 0 < a z) : w z = 0 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have h := congrFun (congrFun hH i) j
    simp only [Matrix.transpose_apply] at h
    simp [Matrix.conjTranspose_apply, h]
  have h1 : (star w ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ w).im = 0 :=
    hHerm.im_star_dotProduct_mulVec_self w
  have hs : star w ⬝ᵥ w = ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star w ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ w) =
      ((∑ x, a x * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  have h0 : star w ⬝ᵥ (scatArg H a E 0 *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, ht] at h0
  have h2 := congrArg Complex.im h0
  simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, h1] at h2
  have h3 : ∑ x, a x * ‖w x‖ ^ 2 = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    fun x _ => mul_nonneg (ha x) (sq_nonneg ‖w x‖)).1 h3 z (Finset.mem_univ z)
  simpa [hz.ne'] using h4

/-- The argument with two added unit probes is invertible if the argument without them is. -/
private lemma twoProbe_isUnit {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ z, 0 ≤ a z) (E : ℝ) (x y : Site N) (hu : IsUnit (scatArg H a E 0).det) :
    IsUnit (scatArg H (a + Pi.single x 1 + Pi.single y 1) E 0).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hδ : ∀ z t : Site N, (0 : ℝ) ≤ (Pi.single z 1 : Site N → ℝ) t := fun z t => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have ha' : ∀ z, 0 ≤ (a + Pi.single x 1 + Pi.single y 1 : Site N → ℝ) z := fun z =>
    add_nonneg (add_nonneg (ha z) (hδ x z)) (hδ y z)
  have hx : w x = 0 := twoProbe_ker hH ha' E hw (by
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith [ha x, hδ y x])
  have hy : w y = 0 := twoProbe_ker hH ha' E hw (by
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith [ha y, hδ x y])
  apply hw0
  have h1 : scatArg H a E 0 *ᵥ w = 0 := by
    have h2 : (Complex.I • Matrix.diagonal (fun z =>
        (((Pi.single x 1 + Pi.single y 1 : Site N → ℝ) z : ℝ) : ℂ))) *ᵥ w = 0 := by
      funext z
      rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases h3 : z = x
      · rw [h3, hx, mul_zero, smul_zero]
      by_cases h4 : z = y
      · rw [h4, hy, mul_zero, smul_zero]
      simp [h3, h4]
    rw [add_assoc, twoProbe_scatArg_add, Matrix.sub_mulVec, h2, sub_zero] at hw
    exact hw
  have h5 := congrArg (fun v => (scatArg H a E 0)⁻¹ *ᵥ v) h1
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
    Matrix.mulVec_zero] using h5

/-- The resolvent identity of the two inverses, entry by entry. -/
private lemma twoProbe_resolvent {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ z, 0 ≤ a z) (E : ℝ) {x y : Site N} (hu : IsUnit (scatArg H a E 0).det)
    (s t : Site N) :
    scatResolvent H (a + Pi.single x 1 + Pi.single y 1) E 0 s t =
      scatResolvent H a E 0 s t + Complex.I *
        (scatResolvent H a E 0 s x * scatResolvent H (a + Pi.single x 1 + Pi.single y 1) E 0 x t +
          scatResolvent H a E 0 s y *
            scatResolvent H (a + Pi.single x 1 + Pi.single y 1) E 0 y t) := by
  have hu' := twoProbe_isUnit hH ha E x y hu
  set D : Matrix (Site N) (Site N) ℂ := Matrix.diagonal
    (fun z => (((Pi.single x 1 + Pi.single y 1 : Site N → ℝ) z : ℝ) : ℂ)) with hD
  have hA : scatArg H a E 0 =
      scatArg H (a + Pi.single x 1 + Pi.single y 1) E 0 + Complex.I • D := by
    rw [add_assoc, twoProbe_scatArg_add, hD, sub_add_cancel]
  set G := scatResolvent H a E 0 with hG
  set G' := scatResolvent H (a + Pi.single x 1 + Pi.single y 1) E 0 with hG'
  have h1 : G * scatArg H a E 0 = 1 := Matrix.nonsing_inv_mul _ hu
  have h2 : scatArg H (a + Pi.single x 1 + Pi.single y 1) E 0 * G' = 1 :=
    Matrix.mul_nonsing_inv _ hu'
  have h3 : G' = G + Complex.I • (G * D * G') :=
    calc G' = (G * scatArg H a E 0) * G' := by rw [h1, Matrix.one_mul]
      _ = G * (scatArg H (a + Pi.single x 1 + Pi.single y 1) E 0 * G') +
          Complex.I • (G * D * G') := by
        rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc G (scatArg H (a + Pi.single x 1 + Pi.single y 1) E 0)]
      _ = _ := by rw [h2, Matrix.mul_one]
  have h4 : (G * D * G') s t = G s x * G' x t + G s y * G' y t := by
    have h5 : ∀ z, (G * D) s z * G' z t =
        (if z = x then G s z * G' z t else 0) + (if z = y then G s z * G' z t else 0) := by
      intro z
      rw [hD, Matrix.mul_diagonal, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> push_cast <;> ring
    rw [Matrix.mul_apply]
    simp only [h5, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_lhs => rw [h3]
  rw [Matrix.add_apply, Matrix.smul_apply, h4, smul_eq_mul]

/-- Two entries of one column have squared moduli of sum at most the squared operator norm. -/
private lemma twoProbe_col {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) {i j : ι}
    (hij : i ≠ j) (k : ι) : ‖M i k‖ ^ 2 + ‖M j k‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single k (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at h2
  refine le_trans ?_ h2
  rw [← Finset.sum_pair (f := fun z => ‖M z k‖ ^ 2) hij]
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq
    (Finset.sum_congr rfl fun z _ => ?_)
  simp

/-- The determinant of `1 - i R` for a `2 × 2` matrix `R` whose columns have norm at most `n`. -/
private lemma twoProbe_det_le (g11 g12 g21 g22 : ℂ) {n : ℝ} (hn : 0 ≤ n)
    (h1 : ‖g11‖ ^ 2 + ‖g21‖ ^ 2 ≤ n ^ 2) (h2 : ‖g12‖ ^ 2 + ‖g22‖ ^ 2 ≤ n ^ 2) :
    ‖(1 - Complex.I * g11) * (1 - Complex.I * g22) + g12 * g21‖ ≤ (1 + n) ^ 2 := by
  have a : ‖g11‖ ≤ n := by nlinarith [sq_nonneg ‖g21‖, norm_nonneg g11]
  have b : ‖g22‖ ≤ n := by nlinarith [sq_nonneg ‖g12‖, norm_nonneg g22]
  have c : ∀ g : ℂ, ‖1 - Complex.I * g‖ ≤ 1 + ‖g‖ := fun g =>
    (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, Complex.norm_I, one_mul])
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  nlinarith [mul_le_mul (c g11) (c g22) (norm_nonneg _)
    (add_nonneg zero_le_one (norm_nonneg g11)), two_mul_le_add_sq ‖g11‖ ‖g22‖,
    two_mul_le_add_sq ‖g12‖ ‖g21‖]

/-- With unit probes at two different sites the entry between them has modulus at most one, by
unitarity of the scattering matrix. -/
private lemma twoProbe_entry_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ z, 0 ≤ a z) (E : ℝ) {x y : Site N} (hxy : x ≠ y) (hx : 1 ≤ a x) (hy : 1 ≤ a y) :
    ‖scatResolvent H a E 0 x y‖ ≤ 1 := by
  by_cases hu : IsUnit (scatArg H a E 0).det
  · have h := entry_norm_bound_of_unitary (scatMatrix_mem_unitaryGroup hH ha E hu) x y
    have e : scatMatrix H a E 0 x y = 2 * Complex.I * ((Real.sqrt (a x) : ℂ) *
        scatResolvent H a E 0 x y * (Real.sqrt (a y) : ℂ)) := by
      simp [scatMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, hxy]
    rw [e] at h
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
    have h1 : 1 ≤ Real.sqrt (a x) := Real.one_le_sqrt.2 hx
    have h2 : 1 ≤ Real.sqrt (a y) := Real.one_le_sqrt.2 hy
    have h3 : ‖scatResolvent H a E 0 x y‖ ≤
        Real.sqrt (a x) * ‖scatResolvent H a E 0 x y‖ * Real.sqrt (a y) :=
      (le_mul_of_one_le_left (norm_nonneg _) h1).trans
        (le_mul_of_one_le_right (by positivity) h2)
    linarith [norm_nonneg (scatResolvent H a E 0 x y)]
  · rw [scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hu]
    simp

end Finite

/-- The measured entry between two added unit probes, §61.4 [ss:screencheck:4]:
`(R₀)₁₂ / det(1 - i R₀)` with `R₀ = Jᵀ G J`, `J = (e_x, e_y)`. The determinant is not zero and is at
most `(1 + ‖G‖)²`. -/
theorem probe_entry {N : ℕ} [NeZero N] (v : Site N → ℝ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x)
    (E : ℝ) {x y : Site N} (hxy : x ≠ y) (hu : IsUnit (scatArg (torusHam N v) a E 0).det) :
    let G := scatResolvent (torusHam N v) a E 0
    let d := (1 - Complex.I * G x x) * (1 - Complex.I * G y y) + G x y * G y x
    d ≠ 0 ∧ ‖d‖ ≤ (1 + ‖G‖) ^ 2 ∧
      scatResolvent (torusHam N v) (a + Pi.single x 1 + Pi.single y 1) E 0 x y = G x y / d := by
  intro G d
  have h := twoProbe_resolvent (twoProbe_ham_symm v) ha E (x := x) (y := y) hu
  set G' := scatResolvent (torusHam N v) (a + Pi.single x 1 + Pi.single y 1) E 0 with hG'
  have e11 := h x x
  have e12 := h x y
  have e21 := h y x
  have e22 := h y y
  have hmul : !![1 - Complex.I * G x x, -(Complex.I * G x y);
        -(Complex.I * G y x), 1 - Complex.I * G y y] *
      !![1 + Complex.I * G' x x, Complex.I * G' x y;
        Complex.I * G' y x, 1 + Complex.I * G' y y] = 1 := by
    have h11 : (1 - Complex.I * G x x) * (1 + Complex.I * G' x x) +
        -(Complex.I * G x y) * (Complex.I * G' y x) = 1 := by
      linear_combination Complex.I * e11
    have h12 : (1 - Complex.I * G x x) * (Complex.I * G' x y) +
        -(Complex.I * G x y) * (1 + Complex.I * G' y y) = 0 := by
      linear_combination Complex.I * e12
    have h21 : -(Complex.I * G y x) * (1 + Complex.I * G' x x) +
        (1 - Complex.I * G y y) * (Complex.I * G' y x) = 0 := by
      linear_combination Complex.I * e21
    have h22 : -(Complex.I * G y x) * (Complex.I * G' x y) +
        (1 - Complex.I * G y y) * (1 + Complex.I * G' y y) = 1 := by
      linear_combination Complex.I * e22
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, h11, h12, h21, h22]
  have hd : d ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two_of] at h1
    have h2 : (1 - Complex.I * G x x) * (1 - Complex.I * G y y) -
        -(Complex.I * G x y) * -(Complex.I * G y x) = d := by
      linear_combination (-(G x y * G y x)) * Complex.I_sq
    rw [h2, h0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨hd, ?_, ?_⟩
  · exact twoProbe_det_le _ _ _ _ (norm_nonneg _) (twoProbe_col G hxy x) (twoProbe_col G hxy y)
  · rw [eq_div_iff hd]
    linear_combination (1 - Complex.I * G y y) * e12 + Complex.I * G x y * e22 +
      G x y * G y x * G' x y * Complex.I_sq

/-! ### The tile law -/

section Law

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {s : TileScale} {t : Tile b q}

omit [NeZero m] in
/-- The strengths at the centres before every closure are nonnegative. -/
private lemma twoProbe_str_nonneg (h : t.IsTileLaw s) (w : Site m → t.Sample)
    (z : Site (b * m * q)) : 0 ≤ atCentres b q m (startStr s w) z := by
  unfold atCentres startStr
  split_ifs
  exacts [h.p_pos.le, h.late_nonneg.2, le_rfl, le_rfl]

/-- Entries of the inverses of a measurable family of matrices are measurable. -/
private lemma twoProbe_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {M : α → Matrix ι ι ℂ} (hM : ∀ i j, Measurable fun w => M w i j) (i j : ι) :
    Measurable fun w => (M w)⁻¹ i j := by
  have hdet : ∀ M' : α → Matrix ι ι ℂ, (∀ i j, Measurable fun w => M' w i j) →
      Measurable fun w => (M' w).det := fun M' h => by
    simp only [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ => h _ _)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (hdet _ hM).inv.mul (hdet _ fun a c => ?_)
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a c

/-- The entries of the argument of the inverse are measurable in the parameters. -/
private lemma twoProbe_meas_arg {α : Type*} [MeasurableSpace α] {N : ℕ}
    {H : α → Matrix (Site N) (Site N) ℝ} {a : α → Site N → ℝ} (E : ℝ)
    (hH : ∀ i j, Measurable fun w => H w i j) (ha : ∀ x, Measurable fun w => a w x)
    (i j : Site N) : Measurable fun w => scatArg (H w) (a w) E 0 i j := by
  have h1 := hH i j
  have h2 := ha i
  by_cases h : i = j
  · subst h
    simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
    fun_prop
  · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
    fun_prop

/-- The entries of the inverse with two added unit probes are measurable in the sample. -/
private lemma twoProbe_meas (x y i j : Site (b * m * q)) :
    Measurable fun w : Site m → t.Sample => startProbe s t m x y w i j := by
  have hstr : ∀ c, Measurable fun w : Site m → t.Sample => startStr s w c := fun c => by
    have hc : ∀ k : Fin 3, MeasurableSet {w : Site m → t.Sample | (w c).1 = k} := fun k =>
      (measurable_fst.comp (measurable_pi_apply c)) (measurableSet_singleton k)
    unfold startStr
    exact Measurable.ite (hc 1) measurable_const
      (Measurable.ite (hc 2) measurable_const measurable_const)
  have ha : ∀ z : Site (b * m * q), Measurable fun w : Site m → t.Sample =>
      (atCentres b q m (startStr s w) + Pi.single x 1 + Pi.single y 1 : Site (b * m * q) → ℝ) z :=
    fun z => ((masked_meas_atCentres _ hstr z).add measurable_const).add measurable_const
  have hv : ∀ z : Site (b * m * q), Measurable fun w : Site m → t.Sample =>
      gluePot b q m s.M (fun c => (w c).2.2) z := fun z =>
    ((measurable_pi_apply (tilePos b q m z)).comp (measurable_snd.comp (measurable_snd.comp
      (measurable_pi_apply (tileOf b q m z))))).div_const _
  have hH : ∀ k l, Measurable fun w : Site m → t.Sample => startHam s t m w k l := fun k l => by
    simp only [startHam, torusHam, Matrix.add_apply, Matrix.diagonal_apply]
    exact measurable_const.add (Measurable.ite (MeasurableSet.const _) (hv k) measurable_const)
  exact twoProbe_meas_inv (twoProbe_meas_arg s.E hH ha) i j

/-- Markov's inequality for the entry between unit probes at two different sites. -/
private lemma twoProbe_markov (h : t.IsTileLaw s) {ν : Measure ℝ} (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {x y : Site (b * m * q)} (hxy : x ≠ y) {ε c : ℝ} (hc : 0 < c)
    (hmean : ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤ ε) :
    (startLaw s t ν m).real {w | c ≤ ‖startProbe s t m x y w x y‖} ≤ ε / c ^ 2 := by
  have := t.law_isProbability h hν hR
  have hP : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  have hle : ∀ w, ‖startProbe s t m x y w x y‖ ≤ 1 := fun w => by
    have h0 := twoProbe_str_nonneg h w
    have hδ : ∀ z u : Site (b * m * q), (0 : ℝ) ≤ (Pi.single z 1 : Site (b * m * q) → ℝ) u :=
      fun z u => by
        rw [Pi.single_apply]
        split_ifs <;> norm_num
    simp only [startProbe, startHam]
    refine twoProbe_entry_le (twoProbe_ham_symm _)
      (fun z => add_nonneg (add_nonneg (h0 z) (hδ x z)) (hδ y z)) _ hxy ?_ ?_
    · simp only [Pi.single_eq_same]
      linarith [h0 x, hδ y x]
    · simp only [Pi.single_eq_same]
      linarith [h0 y, hδ x y]
  have hint : Integrable (fun w => ‖startProbe s t m x y w x y‖ ^ 2) (startLaw s t ν m) :=
    masked_integrable ((twoProbe_meas x y x y).norm.pow_const 2) (C := 1) fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hle w)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := startLaw s t ν m)
    (ae_of_all _ fun w => sq_nonneg ‖startProbe s t m x y w x y‖) hint (c ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun w hw => ?_) (sq_nonneg c))
    (hmk.trans hmean)
  exact pow_le_pow_left₀ hc.le hw 2

end Law

/-- The entries without probes, §61.4 [ss:screencheck:4]: if the mean square between any two unit
probes at distance at least `r` units is at most `ε`, then all entries of the inverse at these
distances are at most `θ`, outside a probability given by the bound `L₁` of the inverse and a union
over the pairs of sites. -/
theorem bare_entries : ∃ C : ℝ, 0 < C ∧ ∀ (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m]
    (s : TileScale) (t : Tile b q) (ν : Measure ℝ) (r ε θ L₁ : ℝ), t.IsTileLaw s →
    IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) → 0 < r → 0 ≤ ε →
    0 < θ → 0 < L₁ →
    (∀ x y : Site (b * m * q), r ≤ unitDist x y →
      ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤ ε) →
    (startLaw s t ν m).real {w | ∃ x y : Site (b * m * q), r ≤ unitDist x y ∧
        θ < ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0 x y‖} ≤
      ((b * m * q : ℕ) : ℝ) ^ 4 * ((1 + L₁) ^ 4 * ε / θ ^ 2) +
        C * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / L₁ := by
  classical
  obtain ⟨C, hC, hcap⟩ := start_cap
  refine ⟨C, hC, fun b q m _ _ _ s t ν r ε θ L₁ h hν hR hr hε hθ hL hmean => ?_⟩
  set P : Finset (Site (b * m * q) × Site (b * m * q)) :=
    Finset.univ.filter fun p => r ≤ unitDist p.1 p.2 with hP
  have hne : ∀ x y : Site (b * m * q), r ≤ unitDist x y → x ≠ y := by
    rintro x y hxy rfl
    have h0 : unitDist x x = 0 := by simp [unitDist, torusDist, cyclicDist]
    linarith
  set c := θ / (1 + L₁) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hsub : {w : Site m → t.Sample | ∃ x y : Site (b * m * q), r ≤ unitDist x y ∧
        θ < ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0 x y‖} ⊆
      {w | L₁ < ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w) + 0) s.E 0‖} ∪
        ⋃ p ∈ P, {w | c ≤ ‖startProbe s t m p.1 p.2 w p.1 p.2‖} := by
    rintro w ⟨x, y, hxy, hlt⟩
    by_cases hbig :
        L₁ < ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0‖
    · left
      rwa [Set.mem_ofPred_eq, add_zero]
    refine Or.inr (Set.mem_iUnion₂.2 ⟨(x, y), by simpa [hP] using hxy, ?_⟩)
    rw [Set.mem_ofPred_eq]
    simp only [startProbe]
    simp only [startHam] at hlt hbig ⊢
    have hu : IsUnit (scatArg (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
        (atCentres b q m (startStr s w)) s.E 0).det := by
      by_contra hu
      rw [scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hu] at hlt
      simp only [Matrix.zero_apply, norm_zero] at hlt
      linarith
    obtain ⟨hd, hle, he⟩ := probe_entry _ (twoProbe_str_nonneg h w) s.E (hne x y hxy) hu
    rw [he, norm_div]
    refine div_le_div₀ (norm_nonneg _) hlt.le (norm_pos_iff.2 hd) (hle.trans ?_)
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _))
      (by linarith [not_lt.1 hbig]) 2
  have hpair : ∀ p ∈ P, (startLaw s t ν m).real {w | c ≤ ‖startProbe s t m p.1 p.2 w p.1 p.2‖} ≤
      ε / c ^ 2 := fun p hp => by
    have hp' := (Finset.mem_filter.1 hp).2
    exact twoProbe_markov h hν hR (hne _ _ hp') hc0 (hmean _ _ hp')
  have hcard : P.card ≤ (b * m * q) ^ 4 := by
    refine (Finset.card_le_univ P).trans_eq ?_
    simp only [Fintype.card_prod, ZMod.card]
    ring
  have hval : ε / c ^ 2 = (1 + L₁) ^ 4 * ε / θ ^ 2 := by
    have h1 : (1 + L₁) ≠ 0 := (add_pos zero_lt_one hL).ne'
    rw [hc]
    field_simp
  have hunion : (startLaw s t ν m).real
        (⋃ p ∈ P, {w | c ≤ ‖startProbe s t m p.1 p.2 w p.1 p.2‖}) ≤
      ((b * m * q : ℕ) : ℝ) ^ 4 * ((1 + L₁) ^ 4 * ε / θ ^ 2) := by
    refine (measureReal_biUnion_finset_le P _).trans
      ((Finset.sum_le_card_nsmul P _ _ hpair).trans ?_)
    rw [nsmul_eq_mul, hval]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
    positivity
  have := t.law_isProbability h hν hR
  have hprob : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  have hinv := hcap b q m s L₁ t ν 0 h hν hR (fun _ => le_rfl) hL
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- The entries without probes at an exponential order, §61.4 [ss:screencheck:4]: a mean square
`e^{-D₁ κ}` with probes gives entries at most `e^{-D κ}` at all indicated distances at once, outside
probability `e^{-D κ}`. -/
theorem bare_exp (L D : ℝ) (hL : 0 < L) (hD : 0 < D) : ∃ D₁ κ₀ : ℝ, 0 < D₁ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    ∀ (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (t : Tile b q) (ν : Measure ℝ)
    (r : ℝ), t.IsTileLaw s → IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) → 0 < r →
    ((b * m * q : ℕ) : ℝ) ≤ Real.exp (L * κ) → s.M ≤ Real.exp (L * κ) →
    (∀ x y : Site (b * m * q), r ≤ unitDist x y →
      ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤ Real.exp (-(D₁ * κ))) →
    (startLaw s t ν m).real {w | ∃ x y : Site (b * m * q), r ≤ unitDist x y ∧
        Real.exp (-(D * κ)) <
          ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0 x y‖} ≤
      Real.exp (-(D * κ)) := by
  obtain ⟨C, hC, H⟩ := bare_entries
  refine ⟨3 * D + 4 * (D + 3 * L + 1) + 4 * L + 1, max (Real.log 32) (Real.log (2 * C)),
    by positivity, fun κ hκ b q m _ _ _ s t ν r h hν hR hr hN hM hmean => ?_⟩
  have h32 : 32 ≤ Real.exp κ :=
    (Real.log_le_iff_le_exp (by norm_num)).1 ((le_max_left _ _).trans hκ)
  have h2C : 2 * C ≤ Real.exp κ :=
    (Real.log_le_iff_le_exp (by positivity)).1 ((le_max_right _ _).trans hκ)
  have hκ0 : 0 ≤ κ :=
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32)).trans ((le_max_left _ _).trans hκ)
  refine (H b q m s t ν r _ (Real.exp (-(D * κ))) (Real.exp ((D + 3 * L + 1) * κ)) h hν hR hr
    (Real.exp_pos _).le (Real.exp_pos _) (Real.exp_pos _) hmean).trans ?_
  set L₁ := Real.exp ((D + 3 * L + 1) * κ) with hL₁
  have hL1 : 1 ≤ L₁ := Real.one_le_exp (by positivity)
  have hinv : ∀ u : ℝ, 32 ≤ u → ∀ y : ℝ, 0 ≤ y → y * 16 * u⁻¹ ≤ y / 2 := fun u hu y hy => by
    have h1 : u⁻¹ ≤ 32⁻¹ := inv_anti₀ (by norm_num) hu
    nlinarith [mul_le_mul_of_nonneg_left h1 hy]
  have t1 : ((b * m * q : ℕ) : ℝ) ^ 4 * ((1 + L₁) ^ 4 *
      Real.exp (-((3 * D + 4 * (D + 3 * L + 1) + 4 * L + 1) * κ)) / Real.exp (-(D * κ)) ^ 2) ≤
      Real.exp (-(D * κ)) / 2 := by
    have h1 : (1 + L₁) ^ 4 ≤ 16 * L₁ ^ 4 := by
      have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + L₁)
        (show 1 + L₁ ≤ 2 * L₁ by linarith) 4
      linarith [show (2 * L₁) ^ 4 = 16 * L₁ ^ 4 by ring]
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg (b * m * q)) hN 4
    refine le_trans (mul_le_mul h3 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)) (by positivity)
      (by positivity)) ?_
    have h4 : Real.exp (L * κ) ^ 4 * (16 * L₁ ^ 4 *
          Real.exp (-((3 * D + 4 * (D + 3 * L + 1) + 4 * L + 1) * κ)) /
          Real.exp (-(D * κ)) ^ 2) =
        Real.exp (-(D * κ)) * 16 * (Real.exp κ)⁻¹ := by
      have e1 : Real.exp (L * κ) ^ 4 * L₁ ^ 4 *
            Real.exp (-((3 * D + 4 * (D + 3 * L + 1) + 4 * L + 1) * κ)) =
          Real.exp (-(D * κ)) * Real.exp (-(D * κ)) ^ 2 * (Real.exp κ)⁻¹ := by
        rw [hL₁, ← Real.exp_neg κ, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
          ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      have e2 : Real.exp (-(D * κ)) ^ 2 ≠ 0 := by positivity
      rw [mul_div_assoc', div_eq_iff e2]
      linear_combination 16 * e1
    rw [h4]
    exact hinv _ h32 _ (Real.exp_pos _).le
  have t2 : C * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / L₁ ≤ Real.exp (-(D * κ)) / 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (b * m * q)) hN 2
    have h2 : Real.sqrt s.M ≤ Real.exp (L * κ / 2) := by
      rw [Real.exp_half]
      exact Real.sqrt_le_sqrt hM
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le)
      h2 (Real.sqrt_nonneg _) (by positivity)) (Real.exp_pos _).le) ?_
    have h3 : C * Real.exp (L * κ) ^ 2 * Real.exp (L * κ / 2) / L₁ ≤
        C * (Real.exp (-(D * κ)) * (Real.exp κ)⁻¹) := by
      rw [mul_assoc, mul_div_assoc, hL₁, ← Real.exp_neg κ, ← Real.exp_natCast_mul, ← Real.exp_add,
        ← Real.exp_sub, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
      push_cast
      nlinarith [mul_nonneg hL.le hκ0]
    refine h3.trans ?_
    have h4 : C * (Real.exp κ)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos κ)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(D * κ))).le]
  linarith

end AndersonEdge
