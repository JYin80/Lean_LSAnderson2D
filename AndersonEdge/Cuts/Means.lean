module

public import AndersonEdge.Cuts.Operator

/-!
# Gaussian means, resampling and measurability on the torus

The decomposition of the noise into the mean over a set and the independent residual field,
§4.2 [ext:3.2], the midpoint of two means of §4.3 [ext:3.3], the resampling on `D` of
§4.4 [ext:3.4], and the measurability and invertibility that the averages need.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The potential with its mean over `B` replaced by `g / √|B|`, §4.2 [ext:3.2]. -/
def withMean {l : ℕ} [NeZero l] (B : Finset (Site l)) (g : ℝ) (V : Site l → ℝ) (x : Site l) : ℝ :=
  if x ∈ B then centreOn B V x + g / Real.sqrt B.card else V x

/-- The shift of `K` on `D` caused by the mean over `D`, §4.2 [ext:3.2]. -/
def meanShift {l : ℕ} [NeZero l] (lam κ : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) : ℝ :=
  -(κ * lam * ((∑ y ∈ D, V y) / D.card))

variable {l : ℕ} [NeZero l]

/-! ### Laws of Gaussian vectors -/

/-- The noise law of §4 [ext:3] is a probability measure. -/
private theorem means_prob : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The component of a standard Gaussian vector along a unit vector may be drawn afresh: the law is
unchanged, §4.2 [ext:3.2]. -/
private theorem means_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (fun p : E × ℝ => p.1 - inner ℝ e p.1 • e + p.2 • e)
      ((stdGaussian E).prod (gaussianReal 0 1)) (stdGaussian E) := by
  have hm : Measurable fun p : E × ℝ => p.1 - inner ℝ e p.1 • e + p.2 • e := by fun_prop
  refine ⟨hm, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have h1 : ∀ p : E × ℝ,
      Complex.exp ((inner ℝ (p.1 - inner ℝ e p.1 • e + p.2 • e) t : ℝ) * Complex.I) =
        Complex.exp ((inner ℝ p.1 (t - inner ℝ e t • e) : ℝ) * Complex.I) *
          Complex.exp ((inner ℝ p.2 (inner ℝ e t) : ℝ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm e p.1]
    ring
  have h2 : ‖t - inner ℝ e t • e‖ ^ 2 + (inner ℝ e t) ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e t, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h3 : charFun (((stdGaussian E).prod (gaussianReal 0 1)).map
        fun p : E × ℝ => p.1 - inner ℝ e p.1 • e + p.2 • e) t =
      charFun (stdGaussian E) (t - inner ℝ e t • e) *
        charFun (gaussianReal 0 1) (inner ℝ e t) := by
    simp only [charFun]
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simp only [h1]
    exact integral_prod_mul
      (fun v : E => Complex.exp ((inner ℝ v (t - inner ℝ e t • e) : ℝ) * Complex.I))
      (fun g : ℝ => Complex.exp ((inner ℝ g (inner ℝ e t) : ℝ) * Complex.I))
  have h4 : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖t - inner ℝ e t • e‖ : ℝ) : ℂ) ^ 2 +
      ((inner ℝ e t : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast h2.symm
  rw [h3, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal, ← Complex.exp_add, h4]
  congr 1
  push_cast
  ring

/-- The field with the mean over `B` drawn afresh from a standard Gaussian variable has the law of
the noise, §4.2 [ext:3.2]. -/
private theorem means_preserving (B : Finset (Site l)) :
    MeasurePreserving (fun p : (Site l → ℝ) × ℝ => withMean B p.2 p.1)
      ((noiseLaw l).prod (gaussianReal 0 1)) (noiseLaw l) := by
  have := means_prob (l := l)
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have e : (fun p : (Site l → ℝ) × ℝ => withMean ∅ p.2 p.1) = Prod.fst := by
      funext p x
      simp [withMean]
    rw [e]
    exact measurePreserving_fst
  have hn : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  set e : EuclideanSpace ℝ (Site l) :=
    WithLp.toLp 2 fun x => if x ∈ B then (Real.sqrt B.card)⁻¹ else 0 with he
  have hsq : (Real.sqrt B.card)⁻¹ * (Real.sqrt B.card)⁻¹ = (B.card : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn.le]
  have hnorm : ‖e‖ = 1 := by
    have h : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [he, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      rw [sq, hsq, mul_inv_cancel₀ hn.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Site l → ℝ)) (noiseLaw l)
      (stdGaussian (EuclideanSpace ℝ (Site l))) :=
    ⟨(MeasurableEquiv.toLp 2 (Site l → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have h2 := h1.symm.comp ((means_stdGaussian hnorm).comp
    (h1.prod (MeasurePreserving.id (gaussianReal 0 1))))
  have hc : ∀ V : Site l → ℝ, inner ℝ e (WithLp.toLp 2 V) =
      (∑ y ∈ B, V y) * (Real.sqrt B.card)⁻¹ := by
    intro V
    rw [PiLp.inner_apply, Finset.sum_mul]
    simp only [he, RCLike.inner_apply, conj_trivial, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  have e2 : (fun p : (Site l → ℝ) × ℝ => withMean B p.2 p.1) =
      (MeasurableEquiv.toLp 2 (Site l → ℝ)).symm ∘
        (fun q : EuclideanSpace ℝ (Site l) × ℝ => q.1 - inner ℝ e q.1 • e + q.2 • e) ∘
          Prod.map (MeasurableEquiv.toLp 2 (Site l → ℝ)) id := by
    funext p x
    change withMean B p.2 p.1 x =
      p.1 x - inner ℝ e (WithLp.toLp 2 p.1) * e x + p.2 * e x
    rw [hc]
    by_cases hx : x ∈ B
    · have hex : e x = (Real.sqrt B.card)⁻¹ := by simp [he, hx]
      rw [hex, mul_assoc, hsq]
      simp only [withMean, hx, ite_true, centreOn, div_eq_mul_inv]
    · have hex : e x = 0 := by simp [he, hx]
      simp [withMean, hx, hex]
  rw [e2]
  exact h2

/-- The variables on `D` are independent standard Gaussian variables, §4.2 [ext:3.2]. -/
private theorem means_restrict (D : Finset (Site l)) :
    MeasurePreserving (fun (V : Site l → ℝ) (x : D) => V x) (noiseLaw l)
      (Measure.pi fun _ : D => gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.infinitePi_map_restrict (fun _ : Site l => gaussianReal 0 1) (I := D)
  rwa [Measure.infinitePi_eq_pi] at h

/-- Exchanging the values on `D` of two independent samples of the noise keeps their joint law,
§4.4 [ext:3.4]. -/
private theorem means_exchange (D : Finset (Site l)) :
    MeasurePreserving (fun p : (Site l → ℝ) × (Site l → ℝ) =>
        (fun x => if x ∈ D then p.2 x else p.1 x, fun x => if x ∈ D then p.1 x else p.2 x))
      ((noiseLaw l).prod (noiseLaw l)) ((noiseLaw l).prod (noiseLaw l)) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Site l)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have h2 : ∀ x : Site l, MeasurePreserving
      (fun q : ℝ × ℝ => if x ∈ D then q.swap else q)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    intro x
    by_cases hx : x ∈ D
    · simp only [hx, ite_true]
      exact Measure.measurePreserving_swap
    · simp only [hx, ite_false]
      exact MeasurePreserving.id _
  have h3 := h1.comp ((measurePreserving_pi _ _ h2).comp h1.symm)
  have e : (fun p : (Site l → ℝ) × (Site l → ℝ) =>
        (fun x => if x ∈ D then p.2 x else p.1 x, fun x => if x ∈ D then p.1 x else p.2 x)) =
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Site l) ∘
        (fun (a : Site l → ℝ × ℝ) x => if x ∈ D then (a x).swap else a x) ∘
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Site l)).symm := by
    funext p
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · change (if x ∈ D then p.2 x else p.1 x) =
        (if x ∈ D then (p.1 x, p.2 x).swap else (p.1 x, p.2 x)).1
      split_ifs <;> rfl
    · change (if x ∈ D then p.1 x else p.2 x) =
        (if x ∈ D then (p.1 x, p.2 x).swap else (p.1 x, p.2 x)).2
      split_ifs <;> rfl
  rw [e]
  exact h3

/-! ### Means and resampling -/

/-- The mean over `B` is Gaussian with standard deviation `1 / √|B|` and independent of the
residual field, §4.2 [ext:3.2], as an identity of integrals. -/
theorem noise_split_mean (B : Finset (Site l)) {F : (Site l → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, F V ∂noiseLaw l = ∫⁻ V, ∫⁻ g, F (withMean B g V) ∂gaussianReal 0 1 ∂noiseLaw l := by
  have := means_prob (l := l)
  have h := means_preserving B
  rw [← h.lintegral_comp hF]
  exact lintegral_prod _ (hF.comp h.measurable).aemeasurable

/-- The mean over `D` enters `K` as the common shift `t` on `D`, §4.2 [ext:3.2]: the coefficient is
`κλ / √|D|`. -/
theorem torusK_withMean (sg lam κ E : ℝ) (D : Finset (Site l)) (g : ℝ) (V : Site l → ℝ) :
    torusK sg lam κ E (withMean D g V) = torusK sg lam κ E (withMean D 0 V) +
      Matrix.diagonal fun x => if x ∈ D then ((-(κ * lam / Real.sqrt D.card * g) : ℝ) : ℂ)
        else 0 := by
  ext x y
  simp only [torusK, torusH, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    by_cases hx : x ∈ D
    · simp only [withMean, hx, ite_true]
      push_cast
      ring
    · simp only [withMean, hx, ite_false, add_zero]
  · simp only [Matrix.diagonal_apply_ne _ h, add_zero]

/-- `W(D) ≤ (1 + |t|) W̄(D)`, used before (4.12) [fmm:recursion]. -/
theorem boxWeight_le_bar (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    boxWeight sg lam κ E D V ≤ (1 + |meanShift lam κ D V|) * barWeight sg lam κ E D V := by
  refine opWeight_shift_le
    (compress_isHermitian (torusK_isHermitian sg lam κ E (centreOn D V)) D)
    (compress_isHermitian (torusK_isHermitian sg lam κ E V) D) ?_
  ext x y
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, meanShift, centreOn]
    push_cast
    ring
  · have h' : (x : Site l) ≠ y := fun hxy => h (Subtype.ext hxy)
    simp only [Matrix.diagonal_apply_ne _ h', Matrix.one_apply_ne h, mul_zero, add_zero]

/-- Resampling on `D`, §4.4 [ext:3.4]: the field with fresh values on `D` has the original law and
is independent of the original values on `D`. -/
theorem noise_resample (D : Finset (Site l)) {F G : (Site l → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) (hD : ∀ V V' : Site l → ℝ, (∀ x ∈ D, V x = V' x) → F V = F V') :
    ∫⁻ V, ∫⁻ V', F V * G (fun x => if x ∈ D then V' x else V x) ∂noiseLaw l ∂noiseLaw l =
      (∫⁻ V, F V ∂noiseLaw l) * ∫⁻ V, G V ∂noiseLaw l := by
  have := means_prob (l := l)
  have h := means_exchange D
  have hGF : Measurable fun q : (Site l → ℝ) × (Site l → ℝ) => G q.1 * F q.2 :=
    (hG.comp measurable_fst).mul (hF.comp measurable_snd)
  have e : ∀ p : (Site l → ℝ) × (Site l → ℝ),
      F p.1 * G (fun x => if x ∈ D then p.2 x else p.1 x) =
        G (fun x => if x ∈ D then p.2 x else p.1 x) *
          F (fun x => if x ∈ D then p.1 x else p.2 x) := by
    intro p
    rw [mul_comm, hD p.1 (fun x => if x ∈ D then p.1 x else p.2 x)
      fun x hx => (ite_eq_left hx).symm]
  have hm : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) =>
      F p.1 * G (fun x => if x ∈ D then p.2 x else p.1 x) := by
    simp only [e]
    exact hGF.comp h.measurable
  rw [← lintegral_prod _ hm.aemeasurable, lintegral_congr e, h.lintegral_comp hGF,
    lintegral_prod_mul hG.aemeasurable hF.aemeasurable, mul_comm]

/-! ### Invertibility and measurability -/

/-- At a fixed energy every compression of `K` is almost surely invertible, §4.2 [ext:3.2]. -/
theorem torusK_ae_isUnit (sg E : ℝ) {lam κ : ℝ} (hlam : lam ≠ 0) (hκ : κ ≠ 0) :
    ∀ᵐ V ∂noiseLaw l, IsUnit (torusK sg lam κ E V).det ∧
      ∀ D : Finset (Site l), IsUnit (compress (torusK sg lam κ E V) D).det := by
  have hc : -(κ * lam) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hκ hlam)
  have hK : ∀ V : Site l → ℝ, torusK sg lam κ E V = torusK sg lam κ E 0 +
      Matrix.diagonal fun x => ((-(κ * lam) * V x : ℝ) : ℂ) := by
    intro V
    ext x y
    simp only [torusK, torusH, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    by_cases h : x = y
    · subst h
      simp only [Matrix.diagonal_apply_eq, Pi.zero_apply, mul_zero]
      push_cast
      ring
    · simp only [Matrix.diagonal_apply_ne _ h, add_zero]
  have h1 : ∀ᵐ V ∂noiseLaw l, IsUnit (torusK sg lam κ E V).det :=
    (Anderson2D.finite_ae_isUnit_det (torusK sg lam κ E (0 : Site l → ℝ)) hc).mono fun V hV => by
      rwa [hK V]
  have h2 : ∀ D : Finset (Site l),
      ∀ᵐ V ∂noiseLaw l, IsUnit (compress (torusK sg lam κ E V) D).det := by
    intro D
    have h := (means_restrict D).quasiMeasurePreserving.ae
      (Anderson2D.finite_ae_isUnit_det (compress (torusK sg lam κ E (0 : Site l → ℝ)) D) hc)
    refine h.mono fun V hV => ?_
    have e : compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E 0) D +
        Matrix.diagonal fun x : D => ((-(κ * lam) * V x : ℝ) : ℂ) := by
      rw [hK V]
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [compress, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply_eq]
      · have hxy' : (x : Site l) ≠ y := fun h => hxy (Subtype.ext h)
        simp only [compress, Matrix.submatrix_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy']
    rwa [e]
  exact h1.and (ae_all_iff.2 h2)

/-- The determinant of a measurable matrix is measurable. -/
private theorem means_det_measurable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {A : Ω → Matrix n n ℂ} (hA : ∀ x y, Measurable fun ω => A ω x y) :
    Measurable fun ω => (A ω).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA (σ i) i).const_mul _

/-- The entries of the inverse of a measurable matrix are measurable. -/
theorem matrix_inv_measurable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {A : Ω → Matrix n n ℂ} (hA : ∀ x y, Measurable fun ω => A ω x y) (x y : n) :
    Measurable fun ω => (A ω)⁻¹ x y := by
  have e : (fun ω => (A ω)⁻¹ x y) =
      fun ω => (A ω).det⁻¹ * ((A ω).updateRow y (Pi.single x 1)).det := by
    funext ω
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [e]
  refine (means_det_measurable hA).inv.mul (means_det_measurable fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hA i j

end AndersonEdge
