module

public import AndersonEdge.Count.TorusTally
public import AndersonEdge.Cuts.Means
public import AndersonEdge.Cuts.Sign
public import AndersonEdge.Decay.Crossing

/-!
# The averaging rule on a torus

(5.1) [pt:schur] for the operator on a torus: the Gaussian vector is split along a positive profile
on a set `D` of any size, and the sum over the states with a mark becomes an integral over the
energy, as an equality. A lower bound of the density from one root near zero follows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The norm `‖a‖₂` of a profile on `D`. -/
def profNorm (D : Finset (Site l)) (a : Site l → ℝ) : ℝ := Real.sqrt (∑ x ∈ D, a x ^ 2)

/-- The potential with its component along the normalized profile `a / ‖a‖₂` on `D` replaced by `g`,
§5.1 [ext:4.1]. With `g = 0` it is the residual field `V⁰`. -/
def withProf (D : Finset (Site l)) (a : Site l → ℝ) (g : ℝ) (V : Site l → ℝ) (x : Site l) : ℝ :=
  if x ∈ D then V x + (g / profNorm D a - (∑ y ∈ D, a y * V y) / profNorm D a ^ 2) * a x else V x

/-- The eigenvalues `u_i` of the Schur complement on `D` of `K = κ (sg E - H)` at the residual
field, in the coordinates of the profile, §5.1 [ext:4.1]. -/
def windowRoot (sg lam κ E : ℝ) (D : Finset (Site l)) (a : Site l → ℝ) (V : Site l → ℝ) (i : D) :
    ℝ :=
  (schurW_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withProf D a 0 V)) D a).eigenvalues i

/-- The vector on the torus that belongs to `u_i`: on `D` it is `a^{-1/2} f_i`, and off `D` it
solves the eigenvalue equation, §5.1 [ext:4.1]. -/
def windowVec (sg lam κ E : ℝ) (D : Finset (Site l)) (a : Site l → ℝ) (V : Site l → ℝ) (i : D) :
    Site l → ℂ :=
  crossVecW (torusK sg lam κ (sg * E) (withProf D a 0 V)) D a
    ⇑((schurW_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withProf D a 0 V)) D
      a).eigenvectorBasis i)

/-! ### The split of the Gaussian vector -/

/-- The noise law is a probability measure. -/
private theorem window_prob : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The component of a standard Gaussian vector along a unit vector may be drawn afresh: the law is
unchanged, §5.1 [ext:4.1]. -/
private theorem window_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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

omit [NeZero l] in
/-- The square of the norm of a profile. -/
private theorem window_norm_sq (D : Finset (Site l)) (a : Site l → ℝ) :
    profNorm D a ^ 2 = ∑ x ∈ D, a x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [NeZero l] in
/-- A positive profile on a nonempty set has a positive norm. -/
private theorem window_norm_pos {D : Finset (Site l)} (hD : D.Nonempty) {a : Site l → ℝ}
    (ha : ∀ x ∈ D, 0 < a x) : 0 < profNorm D a :=
  Real.sqrt_pos.2 (Finset.sum_pos (fun x hx => pow_pos (ha x hx) 2) hD)

/-- The component along a profile is standard Gaussian and independent of the residual field, §5.1
[ext:4.1]. -/
theorem withProf_measurePreserving {D : Finset (Site l)} {a : Site l → ℝ} (ha : 0 < profNorm D a) :
    MeasurePreserving (fun p : (Site l → ℝ) × ℝ => withProf D a p.2 p.1)
      ((noiseLaw l).prod (gaussianReal 0 1)) (noiseLaw l) := by
  have := window_prob (l := l)
  set N := profNorm D a with hN
  set e : EuclideanSpace ℝ (Site l) :=
    WithLp.toLp 2 fun x => if x ∈ D then N⁻¹ * a x else 0 with he
  have hnorm : ‖e‖ = 1 := by
    have h : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [he, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter, mul_pow]
      rw [← Finset.mul_sum, ← window_norm_sq, ← hN, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Site l → ℝ)) (noiseLaw l)
      (stdGaussian (EuclideanSpace ℝ (Site l))) :=
    ⟨(MeasurableEquiv.toLp 2 (Site l → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have h2 := h1.symm.comp ((window_stdGaussian hnorm).comp
    (h1.prod (MeasurePreserving.id (gaussianReal 0 1))))
  have hc : ∀ V : Site l → ℝ, inner ℝ e (WithLp.toLp 2 V) = N⁻¹ * ∑ y ∈ D, a y * V y := by
    intro V
    rw [PiLp.inner_apply, Finset.mul_sum]
    simp only [he, RCLike.inner_apply, conj_trivial, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : (fun p : (Site l → ℝ) × ℝ => withProf D a p.2 p.1) =
      (MeasurableEquiv.toLp 2 (Site l → ℝ)).symm ∘
        (fun q : EuclideanSpace ℝ (Site l) × ℝ => q.1 - inner ℝ e q.1 • e + q.2 • e) ∘
          Prod.map (MeasurableEquiv.toLp 2 (Site l → ℝ)) id := by
    funext p x
    change withProf D a p.2 p.1 x =
      p.1 x - inner ℝ e (WithLp.toLp 2 p.1) * e x + p.2 * e x
    rw [hc]
    by_cases hx : x ∈ D
    · have hex : e x = N⁻¹ * a x := by simp [he, hx]
      rw [hex]
      simp only [withProf, hx, ite_true, ← hN]
      field_simp
      ring
    · have hex : e x = 0 := by simp [he, hx]
      simp [withProf, hx, hex]
  rw [e2]
  exact h2

omit [NeZero l] in
/-- The norm of the constant profile. -/
private theorem window_norm_one (D : Finset (Site l)) :
    profNorm D (fun _ => 1) = Real.sqrt D.card := by
  simp [profNorm]

/-- For the constant profile the split is the one along the mean, §4.2 [ext:3.2]. -/
theorem withProf_one (D : Finset (Site l)) (g : ℝ) (V : Site l → ℝ) :
    withProf D (fun _ => 1) g V = withMean D g V := by
  funext x
  simp only [withProf, withMean, window_norm_one, centreOn, one_mul, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg D.card)]
  split_ifs <;> ring

/-! ### Sums over states with a mark of the configuration -/

/-- The sum over states in (5.1) [pt:schur] is almost everywhere measurable when the mark depends on
the configuration as well. -/
theorem torusSum_mark_aemeasurable {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {m : ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => m p.1 p.2.1 p.2.2)
    (hph : ∀ e V ψ (c : ℂ), ‖c‖ = 1 → m e V (c • ψ) = m e V ψ) :
    AEMeasurable (fun V => torusSum M J (fun e ψ => m e V ψ) V) (noiseLaw l) := by
  classical
  -- The code is a frame, given by its eigenvalues and its entries, together with the sample.
  let κ : (Site l → ℝ) × (Site l × Site l → ℂ) → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ :=
    fun y => (y.1, Matrix.of fun i j => y.2 (i, j))
  have hκ : Measurable κ :=
    measurable_fst.prodMk (Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply (i, j)).comp measurable_snd)
  let F : ((Site l → ℝ) × (Site l × Site l → ℂ)) × (Site l → ℝ) → ℝ≥0∞ :=
    fun y => ∑ j, if y.1.1 j ∈ J then m (y.1.1 j) y.2 (fun x => y.1.2 (x, j)) else 0
  have hF : Measurable F := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hv : Measurable fun y : ((Site l → ℝ) × (Site l × Site l → ℂ)) × (Site l → ℝ) =>
        y.1.1 j := (measurable_pi_apply j).comp measurable_fst.fst
    have hcol : Measurable fun y : ((Site l → ℝ) × (Site l × Site l → ℂ)) × (Site l → ℝ) =>
        fun x => y.1.2 (x, j) :=
      Measurable.of_eval fun x => (measurable_pi_apply (x, j)).comp measurable_fst.snd
    exact Measurable.ite (hv hJ) (hm.comp (hv.prodMk (measurable_snd.prodMk hcol)))
      measurable_const
  -- The mark may take the value `∞`, so the sum is moved into `ℝ` by a measurable embedding.
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real ℝ≥0∞
  refine hφ.aemeasurable_comp_iff.1 ?_
  -- A measurable null set that contains the samples with no simple frame.
  set N : Set (Site l → ℝ) := toMeasurable (noiseLaw l)
    {ω | ¬∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M ω v U} with hN
  have hN0 : noiseLaw l N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (Anderson2D.ae_exists_simpleFrame hM)
  have hex : ∀ ω ∈ Nᶜ, ∃ y : ((Site l → ℝ) × (Site l × Site l → ℂ)) × (Site l → ℝ),
      simpleFrame M ω (κ y.1).1 (κ y.1).2 ∧ y.2 = ω := by
    intro ω hω
    have h : ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M ω v U := by
      by_contra h
      exact hω (subset_toMeasurable _ _ h)
    obtain ⟨v, U, h⟩ := h
    exact ⟨((v, fun p => U p.1 p.2), ω), h, rfl⟩
  refine (Anderson2D.aestronglyMeasurable_of_measurableSet_graph
    (R := {p : (Site l → ℝ) × (((Site l → ℝ) × (Site l × Site l → ℂ)) × (Site l → ℝ)) |
      simpleFrame M p.1 (κ p.2.1).1 (κ p.2.1).2 ∧ p.2.2 = p.1})
    (G := Nᶜ) (F := φ ∘ F)
    (((Anderson2D.measurableSet_simpleFrame M).preimage
      (measurable_fst.prodMk (hκ.comp measurable_snd.fst))).inter
        (measurableSet_eq_fun measurable_snd.snd measurable_fst))
    (measurableSet_toMeasurable _ _).compl (hφ.measurable.comp hF)
    (compl_mem_ae_iff.2 hN0) hex fun ω _ y hy => ?_).aemeasurable
  obtain ⟨y, V⟩ := y
  obtain ⟨hy, rfl⟩ : _ ∧ V = ω := hy
  exact congrArg φ (torusSum_eq_frame hy J (hph · V))

/-- A frame of the translated sample. -/
private theorem window_frame_shift {M : ℝ} {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (h : simpleFrame M ω v U) (x : Site l) :
    simpleFrame M (fun y => ω (x + y)) v (U.submatrix (Equiv.addLeft x) id) := by
  obtain ⟨hinj, hU, hH⟩ := h
  have hH' : hamiltonian M (fun y => ω (x + y)) =
      (hamiltonian M ω).submatrix (Equiv.addLeft x) (Equiv.addLeft x) := by
    ext i j
    have h1 : ∀ d : Site l, (x + j = x + i + d ↔ j = i + d) := fun d => by
      rw [add_assoc, add_right_inj]
    have h2 : ∀ d : Site l, (x + j = x + i - d ↔ j = i - d) := fun d => by
      rw [add_sub_assoc, add_right_inj]
    simp only [hamiltonian, hopping, Matrix.submatrix_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Equiv.coe_addLeft, h1, h2, add_right_inj]
  refine ⟨hinj, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU]
    exact Matrix.submatrix_id_id _
  · rw [hH', Matrix.submatrix_mul_equiv, hH]
    rfl

/-- The mean of a sum over the translates of a mark is `l²` times the mean of the mark, for the
averages over the centres of a ball in §§5.4–5.6. -/
theorem torusSum_translates {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {m : ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => m p.1 p.2.1 p.2.2)
    (hph : ∀ e V ψ (c : ℂ), ‖c‖ = 1 → m e V (c • ψ) = m e V ψ) :
    ∫⁻ V, torusSum M J (fun e ψ => ∑ x, m e (fun y => V (x + y)) fun y => ψ (x + y)) V
        ∂noiseLaw l =
      (l : ℝ≥0∞) ^ 2 * ∫⁻ V, torusSum M J (fun e ψ => m e V ψ) V ∂noiseLaw l := by
  classical
  have hT : ∀ x : Site l,
      MeasurePreserving (fun (V : Site l → ℝ) y => V (x + y)) (noiseLaw l) (noiseLaw l) := by
    intro x
    have h := measurePreserving_piCongrLeft (fun _ : Site l => gaussianReal 0 1)
      (Equiv.addLeft x).symm
    have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.addLeft x).symm) =
        fun (V : Site l → ℝ) y => V (x + y) := by
      funext V y
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site l => ℝ)
        (Equiv.addLeft x).symm V (x + y)
      simpa using this
    rw [e] at h
    exact h
  have hS := torusSum_mark_aemeasurable hM hJ hm hph
  have hae : ∀ᵐ V ∂noiseLaw l,
      torusSum M J (fun e ψ => ∑ x, m e (fun y => V (x + y)) fun y => ψ (x + y)) V =
        ∑ x : Site l, torusSum M J (fun e ψ => m e (fun y => V (x + y)) ψ)
          (fun y => V (x + y)) := by
    filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with V hV
    obtain ⟨v, U, h⟩ := hV
    have h' : simpleFrame M V v U := h
    rw [torusSum_eq_frame h' J fun e ψ c hc => Finset.sum_congr rfl fun x _ =>
        hph e _ (fun y => ψ (x + y)) c hc,
      Finset.sum_congr rfl fun x _ => torusSum_eq_frame (window_frame_shift h' x) J (hph · _),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [Finset.sum_const_zero]
  have hSx : ∀ x : Site l, AEMeasurable (fun V : Site l → ℝ => torusSum M J
      (fun e ψ => m e (fun y => V (x + y)) ψ) (fun y => V (x + y))) (noiseLaw l) := fun x =>
    hS.comp_quasiMeasurePreserving (hT x).quasiMeasurePreserving
  rw [lintegral_congr_ae hae, lintegral_finsetSum' _ fun x _ => hSx x]
  have h1 : ∀ x : Site l, ∫⁻ V, torusSum M J (fun e ψ => m e (fun y => V (x + y)) ψ)
      (fun y => V (x + y)) ∂noiseLaw l =
        ∫⁻ V, torusSum M J (fun e ψ => m e V ψ) V ∂noiseLaw l := fun x => by
    have h2 := (hT x).map_eq
    conv_rhs => rw [← h2]
    exact (lintegral_map' (by rw [h2]; exact hS) (hT x).measurable.aemeasurable).symm
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul, Nat.cast_mul, sq]

/-! ### The averaging rule -/

/-- The eigenvalues and the eigenbasis depend on the matrix only. -/
private theorem window_congr {n : Type*} [Fintype n] [DecidableEq n] {M M' : Matrix n n ℂ}
    (h : M = M') (hM : M.IsHermitian) (hM' : M'.IsHermitian) :
    hM.eigenvalues = hM'.eigenvalues ∧
      ∀ i, ⇑(hM.eigenvectorBasis i) = ⇑(hM'.eigenvectorBasis i) := by
  subst h
  exact ⟨rfl, fun _ => rfl⟩

/-- The component along the profile enters the operator as the shift `t = -κλz / ‖a‖₂` along the
profile, §5.1 [ext:4.1]. -/
private theorem window_line (sg lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (D : Finset (Site l))
    (a : Site l → ℝ) (V : Site l → ℝ) (z : ℝ) :
    crossHW (torusH sg lam (withProf D a 0 V)) D a κ (-(κ * lam / profNorm D a) * z) =
      torusH sg lam (withProf D a z V) := by
  have h : κ⁻¹ * (-(κ * lam / profNorm D a) * z) = -(lam / profNorm D a * z) := by
    field_simp
  ext x y
  simp only [crossHW, torusH, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, withProf, h]
  split_ifs <;> push_cast <;> ring

/-- The families along the profile through a sample and through its residual field agree up to a
translation of the shift, §5.1 [ext:4.1]. -/
private theorem window_family (sg lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (D : Finset (Site l))
    (a : Site l → ℝ) (V : Site l → ℝ) (t : ℝ) :
    crossHW (torusH sg lam (withProf D a 0 V)) D a κ t =
      crossHW (torusH sg lam V) D a κ
        (t + κ * (lam * ((∑ y ∈ D, a y * V y) / profNorm D a ^ 2))) := by
  have h : κ⁻¹ * (t + κ * (lam * ((∑ y ∈ D, a y * V y) / profNorm D a ^ 2))) =
      κ⁻¹ * t + lam * ((∑ y ∈ D, a y * V y) / profNorm D a ^ 2) := by
    rw [mul_add, inv_mul_cancel_left₀ hκ]
  ext x y
  simp only [crossHW, torusH, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, withProf, h]
  split_ifs <;> push_cast <;> ring

/-- On a simple spectrum the sum over states is the sum over the listed eigenvalues of the operator
of either sign. -/
private theorem window_states {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (W : Site l → ℝ)
    (hinj : Function.Injective (torusH_isHermitian sg lam W).eigenvalues) (J : Set ℝ)
    {g : ℝ → (Site l → ℂ) → ℝ≥0∞} (hg : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    torusSum (invDisorder lam) J g (fun x => sg * W x) =
      ∑ i, {e | sg * e ∈ J}.indicator
        (fun e => g (sg * e) ⇑((torusH_isHermitian sg lam W).eigenvectorBasis i))
        ((torusH_isHermitian sg lam W).eigenvalues i) := by
  classical
  set hH := torusH_isHermitian sg lam W
  have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  have h1 : hamiltonian (invDisorder lam) (fun x => sg * W x) = (sg : ℂ) • torusH sg lam W := by
    rw [hamiltonian_invDisorder hlam, torusH, smul_add]
    congr 1
    · rcases hsg with rfl | rfl <;> simp
    · ext x y
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
  obtain ⟨h2, h3⟩ := Anderson2D.simple_frame_of_injective hH
  have hF : simpleFrame (invDisorder lam) (fun x => sg * W x) (fun i => sg * hH.eigenvalues i)
      (hH.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) := by
    refine ⟨fun i j hij => hinj (mul_left_cancel₀ hsg0 hij), h2, ?_⟩
    rw [h1, Matrix.smul_mul, h3, ← Matrix.mul_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [torusSum_eq_frame hF J hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Set.indicator_apply]
  rfl

/-- The linear change of variables on the line, for every function. -/
private theorem window_subst {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t = ENNReal.ofReal |c| * ∫⁻ z, f (c * z) := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left hc]
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_map_equiv f (MeasurableEquiv.mulLeft₀ c hc)

/-- A sign in the energy, for every function. -/
private theorem window_reflect {sg : ℝ} (hsg : IsEdgeSign sg) {J : Set ℝ} (hJ : MeasurableSet J)
    (f : ℝ → ℝ≥0∞) : ∫⁻ e in {e | sg * e ∈ J}, f e = ∫⁻ E in J, f (sg * E) := by
  have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  have habs : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
  have hsq : ∀ e : ℝ, sg * (sg * e) = e := fun e => by rcases hsg with rfl | rfl <;> simp
  have hJ' : MeasurableSet {e : ℝ | sg * e ∈ J} := measurable_const_mul sg hJ
  rw [← lintegral_indicator hJ', window_subst hsg0, habs, ENNReal.ofReal_one, one_mul,
    ← lintegral_indicator hJ]
  refine lintegral_congr fun E => ?_
  have h : sg * E ∈ {e : ℝ | sg * e ∈ J} ↔ E ∈ J := by rw [Set.mem_ofPred_eq, hsq]
  by_cases hE : E ∈ J
  · rw [Set.indicator_of_mem hE, Set.indicator_of_mem (h.2 hE)]
  · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem (mt h.1 hE)]

/-- The standard Gaussian mean of any function as an integral against the density. -/
private theorem window_gauss (f : ℝ → ℝ≥0∞) :
    ∫⁻ z, f z ∂gaussianReal 0 1 = ∫⁻ z, gaussianPDF 0 1 z * f z := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  rfl

/-- (5.1) [pt:schur] with a positive profile `a` on a nonempty set `D` of any size, any coefficient
`κ`, both signs, and any mark of the energy, the configuration and the state. The exceptional set of
residual fields depends on none of the marks and windows. -/
theorem window_schur {sg lam κ : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hκ : 0 < κ)
    {D : Finset (Site l)} (hD : D.Nonempty) {a : Site l → ℝ} (ha : ∀ x ∈ D, 0 < a x) :
    ∀ᵐ V ∂noiseLaw l, ∀ m : ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞,
      (Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => m p.1 p.2.1 p.2.2) →
      (∀ e W, StateMark D (m e W)) → ∀ J : Set ℝ, MeasurableSet J →
        ∫⁻ z, torusSum (invDisorder lam) J (fun e ψ => m e (withProf D a z V) ψ)
            (fun x => sg * withProf D a z V x) ∂gaussianReal 0 1 =
          ENNReal.ofReal (profNorm D a / lam) * ∫⁻ E in J, ∑ i : D,
            gaussianPDF 0 1 (windowRoot sg lam κ E D a V i / (κ * lam / profNorm D a)) *
              m E (withProf D a (windowRoot sg lam κ E D a V i / (κ * lam / profNorm D a)) V)
                (windowVec sg lam κ E D a V i) := by
  have hN := window_norm_pos hD ha
  have hsq : ∀ e : ℝ, sg * (sg * e) = e := fun e => by rcases hsg with rfl | rfl <;> simp
  filter_upwards [crossing_weighted_simple hsg hlam D a hκ] with V hV m hm hmark J hJ
  set θ : ℝ := κ * lam / profNorm D a with hθdef
  have hθ : 0 < θ := by positivity
  set H := torusH sg lam (withProf D a 0 V) with hHdef
  have hH : H.IsHermitian := torusH_isHermitian sg lam (withProf D a 0 V)
  -- The finite set of shifts with a multiple eigenvalue, for the residual field.
  have hfin :
      {t : ℝ | ¬Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues}.Finite := by
    refine (hV.preimage (f := fun t =>
      t + κ * (lam * ((∑ y ∈ D, a y * V y) / profNorm D a ^ 2)))
      (add_left_injective _).injOn).subset fun t ht => ?_
    have h := (window_congr (window_family sg lam hκ.ne' D a V t)
      (crossHW_isHermitian hH D a κ t)
      (crossHW_isHermitian (torusH_isHermitian sg lam V) D a κ _)).1
    exact fun hi => ht (by rw [h]; exact hi)
  have hWm : Measurable fun z : ℝ => withProf D a z V :=
    (withProf_measurePreserving hN).measurable.comp (measurable_const.prodMk measurable_id)
  have key := crossing_weighted hH D ha hκ hfin
    (ρ := fun t => gaussianPDF 0 1 (t / -θ))
    ((measurable_gaussianPDF 0 1).comp (measurable_id.div_const _))
    (m := fun t e ψ => m (sg * e) (withProf D a (t / -θ) V) ψ)
    (hm.comp ((measurable_snd.fst.const_mul sg).prodMk
      ((hWm.comp (measurable_fst.div_const _)).prodMk measurable_snd.snd)))
    (fun t e => hmark _ _) (J := {e | sg * e ∈ J}) (measurable_const_mul sg hJ)
  have hcancel : ∀ z : ℝ, -θ * z / -θ = z := fun z => mul_div_cancel_left₀ z (neg_ne_zero.2 hθ.ne')
  have hleft : ∫⁻ z, torusSum (invDisorder lam) J (fun e ψ => m e (withProf D a z V) ψ)
      (fun x => sg * withProf D a z V x) ∂gaussianReal 0 1 =
      ∫⁻ z, gaussianPDF 0 1 (-θ * z / -θ) * ∑ i, {e | sg * e ∈ J}.indicator
        (fun e => m (sg * e) (withProf D a (-θ * z / -θ) V)
          ⇑((crossHW_isHermitian hH D a κ (-θ * z)).eigenvectorBasis i))
        ((crossHW_isHermitian hH D a κ (-θ * z)).eigenvalues i) := by
    rw [window_gauss]
    have hbad := hfin.preimage (f := fun z : ℝ => -θ * z)
      (mul_right_injective₀ (neg_ne_zero.2 hθ.ne')).injOn
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hbad.measure_zero volume)] with z hz
    obtain ⟨h1, h2⟩ := window_congr (window_line sg lam hκ.ne' D a V z)
      (crossHW_isHermitian hH D a κ (-θ * z)) (torusH_isHermitian sg lam (withProf D a z V))
    have hinj : Function.Injective (torusH_isHermitian sg lam (withProf D a z V)).eigenvalues := by
      rw [← h1]
      exact not_not.1 hz
    rw [hcancel, h1, window_states hsg hlam _ hinj J fun e ψ c hc => by
      rw [(hmark e _).smul, hc, one_pow, ENNReal.ofReal_one, one_mul]]
    simp only [h2]
  have hright : ∫⁻ E in {e | sg * e ∈ J}, ∑ i : D,
      gaussianPDF 0 1
          (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i / -θ) *
        m (sg * E) (withProf D a
            (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i / -θ) V)
          (crossVecW (crossK H κ E) D a
            ⇑((schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvectorBasis i)) =
      ∫⁻ E in J, ∑ i : D, gaussianPDF 0 1 (windowRoot sg lam κ E D a V i / θ) *
        m E (withProf D a (windowRoot sg lam κ E D a V i / θ) V)
          (windowVec sg lam κ E D a V i) := by
    rw [window_reflect hsg hJ]
    refine lintegral_congr fun E => Finset.sum_congr rfl fun i _ => ?_
    rw [neg_div_neg_eq, hsq]
    rfl
  rw [window_subst (neg_ne_zero.2 hθ.ne'), ← hleft, hright, abs_neg, abs_of_pos hθ] at key
  have h1 : ENNReal.ofReal θ⁻¹ * ENNReal.ofReal θ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hθ).le, inv_mul_cancel₀ hθ.ne', ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal θ⁻¹ * ENNReal.ofReal κ = ENNReal.ofReal (profNorm D a / lam) := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hθ).le]
    congr 1
    rw [hθdef]
    field_simp
  have h3 := congrArg (ENNReal.ofReal θ⁻¹ * ·) key
  simp only [← mul_assoc, h1, h2, one_mul] at h3
  exact h3

/-- The mass on a set is a Borel function of the vector. -/
private theorem window_vecOn_measurable {n : Type*} (C : Finset n) :
    Measurable fun ψ : n → ℂ => vecOn ψ C := by
  unfold vecOn
  fun_prop

/-- The mass on a subset `C` of `D` is a mark. -/
private theorem window_mark_mass {n : Type*} {C D : Finset n} (hC : C ⊆ D) (c : ℝ≥0∞) :
    StateMark D fun ψ => c * ENNReal.ofReal (vecOn ψ C ^ 2) := by
  have hv : ∀ ψ : n → ℂ, vecOn ψ C ^ 2 = ∑ x ∈ C, ‖ψ x‖ ^ 2 := fun ψ =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro d ψ
    have h : vecOn (d • ψ) C ^ 2 = ‖d‖ ^ 2 * vecOn ψ C ^ 2 := by
      simp only [hv, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [h, ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm]
  · intro ψ h
    rw [hv, Finset.sum_eq_zero fun x hx => by rw [h x (hC hx), norm_zero, zero_pow two_ne_zero],
      ENNReal.ofReal_zero, mul_zero]

/-- The weighted mass on `D` is a mark. -/
private theorem window_mark_prof {n : Type*} {D : Finset n} {a : n → ℝ} (c : ℝ≥0∞) :
    StateMark D fun ψ => c * ENNReal.ofReal (profMass a D ψ) := by
  constructor
  · intro d ψ
    have h : profMass a D (d • ψ) = ‖d‖ ^ 2 * profMass a D ψ := by
      rw [profMass, profMass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      ring
    rw [h, ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm]
  · intro ψ h
    rw [profMass, Finset.sum_eq_zero fun x hx => by
      rw [h x hx, norm_zero, zero_pow two_ne_zero, mul_zero], ENNReal.ofReal_zero, mul_zero]

/-- For the constant profile the roots and the vectors on `D` are those of the Schur complement
itself, §5.1 [ext:4.1]. -/
private theorem window_one (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ)
    (hS : (schurOn (torusK sg lam κ (sg * E) (withMean D 0 V)) D).IsHermitian) (i : D) :
    windowRoot sg lam κ E D (fun _ => 1) V i = hS.eigenvalues i ∧
      ∀ x : D, windowVec sg lam κ E D (fun _ => 1) V i x = hS.eigenvectorBasis i x := by
  have h : schurW (torusK sg lam κ (sg * E) (withProf D (fun _ => 1) 0 V)) D (fun _ => 1) =
      schurOn (torusK sg lam κ (sg * E) (withMean D 0 V)) D := by
    rw [withProf_one]
    ext x y
    simp [schurW]
  obtain ⟨h1, h2⟩ := window_congr h
    (schurW_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withProf D (fun _ => 1) 0 V)) D
      fun _ => 1) hS
  refine ⟨congrFun h1 i, fun x => ?_⟩
  rw [← h2 i]
  simp [windowVec, crossVecW, crossVec]

/-- (5.1) [pt:schur] as printed: the constant profile, a weight `F` of the energy and the
configuration, and the mass on a subset `C` of `D`; `C = D` is allowed. -/
theorem window_schur_mass {sg lam κ : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hκ : 0 < κ)
    {D : Finset (Site l)} (hD : D.Nonempty) :
    ∀ᵐ V ∂noiseLaw l, ∀ F : ℝ → (Site l → ℝ) → ℝ≥0∞,
      (Measurable fun p : ℝ × (Site l → ℝ) => F p.1 p.2) → ∀ C ⊆ D, ∀ J : Set ℝ,
      MeasurableSet J →
        ∫⁻ z, torusSum (invDisorder lam) J
            (fun e ψ => F e (withMean D z V) * ENNReal.ofReal (vecOn ψ C ^ 2))
            (fun x => sg * withMean D z V x) ∂gaussianReal 0 1 =
          ENNReal.ofReal (Real.sqrt D.card / lam) * ∫⁻ E in J,
            let hS := schurOn_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withMean D 0 V)) D
            ∑ i : D, gaussianPDF 0 1 (hS.eigenvalues i / (κ * lam / Real.sqrt D.card)) *
              F E (withMean D (hS.eigenvalues i / (κ * lam / Real.sqrt D.card)) V) *
                ENNReal.ofReal
                  (vecOn ⇑(hS.eigenvectorBasis i) (Finset.univ.filter fun x => (x : Site l) ∈ C) ^
                    2) := by
  filter_upwards [window_schur hsg hlam hκ hD (a := fun _ => 1) fun _ _ => one_pos] with
    V hV F hF C hC J hJ
  have h := hV (fun e W ψ => F e W * ENNReal.ofReal (vecOn ψ C ^ 2))
    ((hF.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (((window_vecOn_measurable C).comp measurable_snd.snd).pow_const 2).ennreal_ofReal)
    (fun e W => window_mark_mass hC _) J hJ
  simp only [withProf_one, window_norm_one] at h
  rw [h]
  congr 1
  refine lintegral_congr fun E => ?_
  set hS := schurOn_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withMean D 0 V)) D
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := window_one sg lam κ E D V hS i
  have h3 : vecOn (windowVec sg lam κ E D (fun _ => 1) V i) C =
      vecOn ⇑(hS.eigenvectorBasis i) (Finset.univ.filter fun x => (x : Site l) ∈ C) := by
    unfold vecOn
    congr 1
    refine (Finset.sum_bij (fun (x : D) _ => (x : Site l)) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x _ y _ hxy => Subtype.ext hxy)
      (fun x hx => ⟨⟨x, hC hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      fun x _ => by rw [h2 x]).symm
  rw [h1, h3, mul_assoc]

/-! ### One root near zero -/

/-- The weighted mass of the vector of a root is `1`, §5.1 [ext:4.1], at every energy. -/
private theorem window_vec_mass (sg lam κ E : ℝ) {D : Finset (Site l)} {a : Site l → ℝ}
    (ha : ∀ x ∈ D, 0 < a x) (V : Site l → ℝ) (i : D) :
    profMass a D (windowVec sg lam κ E D a V i) = 1 := by
  set hS := schurW_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withProf D a 0 V)) D a
  have h1 : ∑ x, ‖hS.eigenvectorBasis i x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [← h1, profMass, ← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h4 := ha x x.property
  have h3 : windowVec sg lam κ E D a V i x =
      (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) * hS.eigenvectorBasis i x := by
    simp [windowVec, crossVecW, crossVec]
  rw [h3, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt h4.le, mul_inv_cancel_left₀ h4.ne']

/-- A self-adjoint matrix has an eigenvalue of modulus at most `c` if and only if it maps some unit
vector to a vector of length at most `c`. -/
private theorem window_eig_iff {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) (c : ℝ) : (∃ i, |hS.eigenvalues i| ≤ c) ↔
      ∃ v : Metric.sphere (0 : EuclideanSpace ℂ n) 1,
        0 ≤ c ∧ ∑ x, ‖∑ y, S x y * (v : EuclideanSpace ℂ n) y‖ ^ 2 ≤ c ^ 2 := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨hS.eigenvectorBasis i, by simp [hS.eigenvectorBasis.orthonormal.1 i]⟩,
      (abs_nonneg _).trans hi, ?_⟩
    have h1 : ∀ x, ∑ y, S x y * hS.eigenvectorBasis i y =
        hS.eigenvalues i * hS.eigenvectorBasis i x := fun x => by
      have := congrFun (hS.mulVec_eigenvectorBasis i) x
      simpa [Matrix.mulVec, dotProduct] using this
    simp only [h1, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← EuclideanSpace.norm_sq_eq, hS.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  · rintro ⟨⟨v, hv⟩, hc, h⟩
    by_contra! hne
    have hv1 : ‖v‖ = 1 := by simpa using hv
    have h1 : ∀ i, inner ℂ (hS.eigenvectorBasis i) (WithLp.toLp 2 (S.mulVec v)) =
        (hS.eigenvalues i : ℂ) * inner ℂ (hS.eigenvectorBasis i) v := fun i => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change S.mulVec v ⬝ᵥ star ⇑(hS.eigenvectorBasis i) =
        (hS.eigenvalues i : ℂ) * (⇑v ⬝ᵥ star ⇑(hS.eigenvectorBasis i))
      have h : Matrix.vecMul (star ⇑(hS.eigenvectorBasis i)) S =
          star (S.mulVec ⇑(hS.eigenvectorBasis i)) := by
        rw [Matrix.star_mulVec, hS.eq]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, h, hS.mulVec_eigenvectorBasis,
        star_smul, star_trivial, smul_dotProduct, Complex.real_smul, dotProduct_comm]
    have h2 := hS.eigenvectorBasis.sum_sq_norm_inner_right v
    have h3 := hS.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 (S.mulVec v))
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (S.mulVec v))] at h3
    rw [hv1, one_pow] at h2
    obtain ⟨j, hj⟩ : ∃ j, inner ℂ (hS.eigenvectorBasis j) v ≠ 0 := by
      by_contra! h0
      simp [h0] at h2
    have h4 : ∑ i, c ^ 2 * ‖inner ℂ (hS.eigenvectorBasis i) v‖ ^ 2 <
        ∑ i, ‖inner ℂ (hS.eigenvectorBasis i) (WithLp.toLp 2 (S.mulVec v))‖ ^ 2 := by
      have h5 : ∀ i, c ^ 2 < |hS.eigenvalues i| ^ 2 := fun i =>
        pow_lt_pow_left₀ (hne i) hc two_ne_zero
      simp only [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (h5 i).le (sq_nonneg _))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right (h5 j) ?_⟩
      exact pow_pos (norm_pos_iff.2 hj) 2
    rw [← Finset.mul_sum, h2, mul_one, h3] at h4
    exact absurd h (not_le.2 h4)

/-- The set where a self-adjoint matrix with Borel entries has an eigenvalue of modulus at most a
Borel bound is a Borel set. -/
private theorem window_eig_measurable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {S : Ω → Matrix n n ℂ} (hS : ∀ ω, (S ω).IsHermitian)
    (hm : ∀ x y, Measurable fun ω => S ω x y) {c : Ω → ℝ} (hc : Measurable c) :
    MeasurableSet {ω | ∃ i, |(hS ω).eigenvalues i| ≤ c ω} := by
  set Q : Set ((n → n → ℂ) × ℝ) := Prod.snd ''
    {q : Metric.sphere (0 : EuclideanSpace ℂ n) 1 × ((n → n → ℂ) × ℝ) |
      0 ≤ q.2.2 ∧ ∑ x, ‖∑ y, q.2.1 x y * (q.1 : EuclideanSpace ℂ n) y‖ ^ 2 ≤ q.2.2 ^ 2} with hQ
  have hQc : IsClosed Q := by
    have h1 : Continuous
        fun q : Metric.sphere (0 : EuclideanSpace ℂ n) 1 × ((n → n → ℂ) × ℝ) => q.2.2 := by
      fun_prop
    have h2 : Continuous
        fun q : Metric.sphere (0 : EuclideanSpace ℂ n) 1 × ((n → n → ℂ) × ℝ) =>
          ∑ x, ‖∑ y, q.2.1 x y * (q.1 : EuclideanSpace ℂ n) y‖ ^ 2 := by
      fun_prop
    exact isClosedMap_snd_of_compactSpace _
      ((isClosed_le continuous_const h1).inter (isClosed_le h2 (h1.pow 2)))
  have hf : Measurable fun ω => ((fun x y => S ω x y, c ω) : (n → n → ℂ) × ℝ) :=
    (Measurable.of_eval fun x => Measurable.of_eval fun y => hm x y).prodMk hc
  convert hf hQc.measurableSet using 1
  ext ω
  rw [Set.mem_ofPred_eq, window_eig_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v, _), hv, rfl⟩
  · rintro ⟨⟨v, q⟩, hv, rfl⟩
    exact ⟨v, hv⟩

/-- The entries of the Schur complement in the coordinates of the profile are Borel functions of
the energy and the field. -/
private theorem window_schurW_measurable (sg lam κ : ℝ) {D : Finset (Site l)} {a : Site l → ℝ}
    (hN : 0 < profNorm D a) (x y : D) : Measurable fun p : ℝ × (Site l → ℝ) =>
      schurW (torusK sg lam κ (sg * p.1) (withProf D a 0 p.2)) D a x y := by
  have hW : Measurable fun V : Site l → ℝ => withProf D a 0 V :=
    (withProf_measurePreserving hN).measurable.comp (measurable_id.prodMk measurable_const)
  have hK : ∀ u v : Site l, Measurable fun p : ℝ × (Site l → ℝ) =>
      torusK sg lam κ (sg * p.1) (withProf D a 0 p.2) u v := fun u v => by
    have h1 : Measurable fun p : ℝ × (Site l → ℝ) => withProf D a 0 p.2 u :=
      (measurable_pi_apply u).comp (hW.comp measurable_snd)
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    refine Measurable.const_mul (Measurable.sub (by fun_prop) (Measurable.const_add ?_ _)) _
    split_ifs
    · exact Complex.measurable_ofReal.comp (h1.const_mul lam)
    · exact measurable_const
  simp only [schurW, Matrix.of_apply, schurOn, Matrix.sub_apply, Matrix.mul_apply]
  refine Measurable.const_mul (Measurable.sub (hK _ _) ?_) _
  exact Finset.measurable_sum _ fun u _ => (Finset.measurable_sum _ fun v _ =>
    (hK _ _).mul (matrix_inv_measurable (fun _ _ => hK _ _) v u)).mul (hK _ _)

/-- The Gaussian density decreases in the modulus. -/
private theorem window_pdf_le {u r : ℝ} (h : |u| ≤ r) :
    gaussianPDF 0 1 r ≤ gaussianPDF 0 1 u := by
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : u ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2
  simp only [NNReal.coe_one, mul_one]
  linarith

/-- The lower bound from one root in (5.1) [pt:schur], used for (5.4) [pt:lower] and
(5.9) [pt:localdos]: where the weight `G` of the residual field is not zero, `S` has an eigenvalue
within `κ λ r / ‖a‖₂` of zero, and then the mean mass is at least the Gaussian density at `r`. No
condition on the energies. -/
theorem window_root_ge {sg lam κ : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hκ : 0 < κ)
    {D : Finset (Site l)} (hD : D.Nonempty) {a : Site l → ℝ} (ha : ∀ x ∈ D, 0 < a x) {J : Set ℝ}
    (hJ : MeasurableSet J) {G : ℝ → (Site l → ℝ) → ℝ≥0∞}
    (hG : Measurable fun p : ℝ × (Site l → ℝ) => G p.1 p.2)
    (hG' : ∀ E z V, G E (withProf D a z V) = G E V) {r : ℝ → ℝ} (hr : Measurable r)
    (h : ∀ E ∈ J, ∀ᵐ V ∂noiseLaw l, G E V ≠ 0 →
      ∃ i, |windowRoot sg lam κ E D a V i| ≤ κ * lam / profNorm D a * r E) :
    ENNReal.ofReal (profNorm D a / lam) *
        ∫⁻ E in J, gaussianPDF 0 1 (r E) * ∫⁻ V, G E V ∂noiseLaw l ≤
      ∫⁻ V, torusSum (invDisorder lam) J
        (fun e ψ => G e V * ENNReal.ofReal (profMass a D ψ)) (fun x => sg * V x) ∂noiseLaw l := by
  have := window_prob (l := l)
  have hN := window_norm_pos hD ha
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  set θ : ℝ := κ * lam / profNorm D a with hθdef
  have hθ : 0 < θ := by positivity
  have hsq : ∀ e : ℝ, sg * (sg * e) = e := fun e => by rcases hsg with rfl | rfl <;> simp
  have hmass : Measurable fun ψ : Site l → ℂ => ENNReal.ofReal (profMass a D ψ) := by
    unfold profMass
    fun_prop
  -- The integrand on the right is almost everywhere measurable, and the split applies to it.
  set Φ : (Site l → ℝ) → ℝ≥0∞ := fun V => torusSum (invDisorder lam) J
    (fun e ψ => G e V * ENNReal.ofReal (profMass a D ψ)) (fun x => sg * V x) with hΦ
  have hsgm := noiseLaw_sign (l := l) hsg
  have hΦm : AEMeasurable Φ (noiseLaw l) := by
    have h1 := torusSum_mark_aemeasurable hM hJ
      (m := fun e W ψ => G e (fun x => sg * W x) * ENNReal.ofReal (profMass a D ψ))
      ((hG.comp (measurable_fst.prodMk (hsgm.measurable.comp measurable_snd.fst))).mul
        (hmass.comp measurable_snd.snd))
      fun e W ψ c hc => by
        rw [(window_mark_prof (G e fun x => sg * W x)).smul, hc, one_pow, ENNReal.ofReal_one,
          one_mul]
    have h2 := h1.comp_quasiMeasurePreserving hsgm.quasiMeasurePreserving
    refine h2.congr (ae_of_all _ fun V => ?_)
    simp only [Function.comp_def, hsq, hΦ]
  have hsplit : ∫⁻ V, Φ V ∂noiseLaw l =
      ∫⁻ V, ∫⁻ z, Φ (withProf D a z V) ∂gaussianReal 0 1 ∂noiseLaw l := by
    have h1 := withProf_measurePreserving hN
    have h2 : AEMeasurable Φ
        (((noiseLaw l).prod (gaussianReal 0 1)).map fun p => withProf D a p.2 p.1) := by
      rw [h1.map_eq]
      exact hΦm
    conv_lhs => rw [← h1.map_eq]
    rw [lintegral_map' h2 h1.measurable.aemeasurable]
    exact lintegral_prod _ (h2.comp_measurable h1.measurable)
  -- For almost every field the root exists at almost every energy.
  have hswap : ∀ᵐ V ∂noiseLaw l, ∀ᵐ E ∂volume.restrict J,
      G E V ≠ 0 → ∃ i, |windowRoot sg lam κ E D a V i| ≤ θ * r E := by
    have hset : MeasurableSet {p : ℝ × (Site l → ℝ) | G p.1 p.2 ≠ 0 →
        ∃ i, |windowRoot sg lam κ p.1 D a p.2 i| ≤ θ * r p.1} := by
      have h1 : MeasurableSet {p : ℝ × (Site l → ℝ) | G p.1 p.2 = 0} :=
        hG (measurableSet_singleton 0)
      have h2 := window_eig_measurable (Ω := ℝ × (Site l → ℝ))
        (fun p => schurW_isHermitian
          (torusK_isHermitian sg lam κ (sg * p.1) (withProf D a 0 p.2)) D a)
        (window_schurW_measurable sg lam κ hN) (c := fun p => θ * r p.1)
        ((hr.comp measurable_fst).const_mul θ)
      convert h1.union h2 using 1
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, windowRoot]
      tauto
    exact (Measure.ae_ae_comm (p := fun (E : ℝ) (V : Site l → ℝ) => G E V ≠ 0 →
      ∃ i, |windowRoot sg lam κ E D a V i| ≤ θ * r E) hset).1
        ((ae_restrict_iff' hJ).2 (ae_of_all _ h))
  have hpdf : Measurable fun E => gaussianPDF 0 1 (r E) := (measurable_gaussianPDF 0 1).comp hr
  have hGV : ∀ E, Measurable (G E) := fun E => hG.comp (measurable_const.prodMk measurable_id)
  calc ENNReal.ofReal (profNorm D a / lam) *
        ∫⁻ E in J, gaussianPDF 0 1 (r E) * ∫⁻ V, G E V ∂noiseLaw l
      = ENNReal.ofReal (profNorm D a / lam) *
        ∫⁻ V, (∫⁻ E in J, gaussianPDF 0 1 (r E) * G E V) ∂noiseLaw l := by
        congr 1
        rw [← lintegral_lintegral_swap ((hpdf.comp measurable_fst).mul hG).aemeasurable]
        exact lintegral_congr fun E => (lintegral_const_mul _ (hGV E)).symm
    _ = ∫⁻ V, (ENNReal.ofReal (profNorm D a / lam) *
        ∫⁻ E in J, gaussianPDF 0 1 (r E) * G E V) ∂noiseLaw l :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ V, ∫⁻ z, Φ (withProf D a z V) ∂gaussianReal 0 1 ∂noiseLaw l := by
        refine lintegral_mono_ae ?_
        filter_upwards [window_schur hsg hlam hκ hD ha, hswap] with V hV hroot
        have h1 := hV (fun e W ψ => G e W * ENNReal.ofReal (profMass a D ψ))
          ((hG.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hmass.comp measurable_snd.snd))
          (fun e W => window_mark_prof _) J hJ
        rw [hΦ, h1]
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [hroot] with E hE
        by_cases hGE : G E V = 0
        · rw [hGE, mul_zero]
          exact zero_le
        obtain ⟨i, hi⟩ := hE hGE
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
        rw [hG', window_vec_mass sg lam κ E ha V i, ENNReal.ofReal_one, mul_one]
        refine mul_le_mul_left (window_pdf_le ?_) _
        rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ, mul_comm]
        exact hi
    _ = ∫⁻ V, Φ V ∂noiseLaw l := hsplit.symm

end AndersonEdge
