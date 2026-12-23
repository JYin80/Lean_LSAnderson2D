module

public import Anderson2D.Resp.Defs
public import Anderson2D.Return.JointSteps

/-!
# The random frame of a patch

The Gaussian test frame of §30.1 and the passage from one prescribed frame to the whole patch.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif

noncomputable section

namespace Anderson2D.Resp

/-- The Gaussian test frame of §30.1: a measurable family of frames of a fixed `S`, `d ≤ |S|`,
such that for every matrix with a real Gram matrix the frame keeps the `d`-th singular value up to
the factor `8|S|^{1/2}d²` with probability at least `1/2`. -/
def GaussFrameStmt : Prop :=
  ∀ (l : ℕ) [NeZero l] (S : Finset (Site l)) (d : ℕ), 1 ≤ d → d ≤ S.card →
    ∃ U : (Site l × Fin d → ℝ) → Matrix (Site l) (Fin d) ℝ, Measurable U ∧
      (∀ z, IsFrame (U z) S) ∧
      ∀ (M : Matrix (Site l) (Site l) ℂ) (ε : ℝ), (∀ x z, ((Mᴴ * M) x z).im = 0) → 0 ≤ ε →
        8 * Real.sqrt S.card * (d : ℝ) ^ 2 * ε <
          (Matrix.toEuclideanLin (M * projOn S)).singularValues (d - 1) →
        1 / 2 ≤ (stdGauss (Site l × Fin d)).real
          {z | ∀ v : Fin d → ℝ, ∑ i, v i ^ 2 = 1 → ε ^ 2 < l2sq (M *ᵥ realVec (U z *ᵥ v))}

section Law

variable {ι : Type*} [Fintype ι]

/-- A linear form of a standard Gaussian vector with unit coefficients is standard Gaussian. -/
private theorem gaussFrame_law (w : ι → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    (stdGauss ι).map (fun a => ∑ i, w i * a i) = gaussianReal 0 1 := by
  have h1 : (fun a : ι → ℝ => ∑ i, w i * a i) =
      (innerSL ℝ (WithLp.toLp 2 w)) ∘ (WithLp.toLp 2) := by
    funext a
    simp [PiLp.inner_apply, mul_comm]
  have h2 : (stdGauss ι).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) :=
    map_pi_eq_stdGaussian
  have h3 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [hw]
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), h2,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm, h3]
  simp

/-- A unit linear form of a standard Gaussian vector is below `t` in modulus with probability at
most `t`. -/
private theorem gaussFrame_strip (w : ι → ℝ) (hw : ∑ i, w i ^ 2 = 1) (t : ℝ) :
    stdGauss ι {a | |∑ i, w i * a i| < t} ≤ ENNReal.ofReal t := by
  have hsub : {a : ι → ℝ | |∑ i, w i * a i| < t} ⊆
      (fun a => ∑ i, w i * a i) ⁻¹' Set.Icc (0 - t) (0 + t) := fun a ha => by
    have := abs_lt.mp (show |∑ i, w i * a i| < t from ha)
    simp only [Set.mem_preimage, Set.mem_Icc, zero_sub, zero_add]
    exact ⟨this.1.le, this.2.le⟩
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (by fun_prop) measurableSet_Icc, gaussFrame_law w hw]
  exact joint_gaussianReal_Icc_le 0 t

/-- The second moment of a coordinate of a standard Gaussian vector is `1`. -/
private theorem gaussFrame_moment (i : ι) :
    Integrable (fun a => a i ^ 2) (stdGauss ι) ∧ ∫ a, a i ^ 2 ∂stdGauss ι = 1 := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at h
    simpa using h
  have hmp : MeasurePreserving (Function.eval i) (stdGauss ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  refine ⟨hmp.integrable_comp_of_integrable hsq, ?_⟩
  rw [← h2, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]

/-- Markov's inequality for the squared norm of a block of a standard Gaussian vector. -/
private theorem gaussFrame_frob (s : Finset ι) (hs : s.Nonempty) :
    (stdGauss ι).real {a | 10 * (s.card : ℝ) ≤ ∑ i ∈ s, a i ^ 2} ≤ 1 / 10 := by
  have hint : Integrable (fun a => ∑ i ∈ s, a i ^ 2) (stdGauss ι) :=
    integrable_finsetSum _ fun i _ => (gaussFrame_moment i).1
  have hI : ∫ a, ∑ i ∈ s, a i ^ 2 ∂stdGauss ι = s.card := by
    rw [integral_finsetSum _ fun i _ => (gaussFrame_moment i).1]
    simp [(gaussFrame_moment _).2]
  have h := mul_meas_ge_le_integral_of_nonneg (μ := stdGauss ι)
    (f := fun a => ∑ i ∈ s, a i ^ 2) (Filter.Eventually.of_forall fun a =>
      Finset.sum_nonneg fun i _ => sq_nonneg _) hint (10 * (s.card : ℝ))
  rw [hI] at h
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  nlinarith

end Law

/-- `d` vectors of `ℝ^d` have a unit vector orthogonal to all of them except one. -/
private theorem gaussFrame_perp {d : ℕ} (j : Fin d) (a : Fin d → Fin d → ℝ) :
    ∃ u : Fin d → ℝ, ∑ k, u k ^ 2 = 1 ∧ ∀ i, i ≠ j → ∑ k, u k * a i k = 0 := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ
    ((Finset.univ.erase j).image fun i => WithLp.toLp 2 (a i) : Set _) with hW
  have hdim : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    refine lt_of_le_of_lt (finrank_span_finset_le_card _) ?_
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      finrank_euclideanSpace_fin]
    have := j.pos
    omega
  have hne : Wᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff.mp h, finrank_top] at hdim
    exact lt_irrefl _ hdim
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set u := ‖v‖⁻¹ • v with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have huW : u ∈ Wᗮ := Submodule.smul_mem _ _ hv
  refine ⟨u.ofLp, ?_, fun i hi => ?_⟩
  · have h := EuclideanSpace.real_norm_sq_eq u
    rw [hu1, one_pow] at h
    exact h.symm
  · have hmem : WithLp.toLp 2 (a i) ∈ W := Submodule.subset_span (by
      rw [Finset.coe_image]
      exact ⟨i, by simp [hi], rfl⟩)
    have := Submodule.inner_right_of_mem_orthogonal hmem huW
    simpa [PiLp.inner_apply] using this

/-- The event that a column of `VᵀZ` is within `t` of the span of the others has probability at
most `t`, for a real frame `V`: the column estimate of §30.1. -/
private theorem gaussFrame_column {l : ℕ} [NeZero l] {d : ℕ} (V : Matrix (Site l) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    stdGauss (Site l × Fin d) {z | ∃ c : Fin d → ℝ, c j = 1 ∧
      ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < t ^ 2} ≤ ENNReal.ofReal t := by
  classical
  set E : Set (Site l × Fin d → ℝ) := {z | ∃ c : Fin d → ℝ, c j = 1 ∧
      ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < t ^ 2} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋃ c ∈ {c : Fin d → ℝ | c j = 1},
        {z | ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < t ^ 2} := by
      ext z
      simp [hE]
    rw [this]
    exact (isOpen_biUnion fun c _ => isOpen_lt (by fun_prop) continuous_const).measurableSet
  set p : Site l × Fin d → Prop := fun q => q.2 = j with hp
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site l × Fin d => ℝ) p with he
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Site l × Fin d => gaussianReal 0 1) p
  change (Measure.pi fun _ : Site l × Fin d => gaussianReal 0 1) E ≤ _
  rw [← (hmp.symm _).measure_preimage hEm.nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hEm)]
  refine (lintegral_mono fun b => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  -- a unit vector orthogonal to the other columns
  obtain ⟨u, hu1, hu0⟩ := gaussFrame_perp j fun i k =>
    ∑ x, V x k * (if h : p (x, i) then 0 else b ⟨(x, i), h⟩)
  have hw : ∑ x, (V *ᵥ u) x ^ 2 = 1 := by
    have h : (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = u ⬝ᵥ u := by
      rw [dotProduct_mulVec, vecMul_mulVec, hV, vecMul_one]
    simp only [dotProduct, ← sq] at h
    rw [h, hu1]
  let r : Site l ≃ {q : Site l × Fin d // p q} :=
    { toFun := fun x => ⟨(x, j), rfl⟩
      invFun := fun q => q.val.1
      left_inv := fun _ => rfl
      right_inv := fun q => by
        obtain ⟨⟨x, i⟩, h⟩ := q
        change i = j at h
        subst h
        rfl }
  have hw' : ∑ q : {q : Site l × Fin d // p q}, (V *ᵥ u) q.val.1 ^ 2 = 1 := by
    rw [← hw]
    exact (Equiv.sum_comp r fun q => (V *ᵥ u) q.val.1 ^ 2).symm
  refine (measure_mono ?_).trans (gaussFrame_strip _ hw' t)
  intro a ha
  obtain ⟨c, hcj, hlt⟩ := ha
  set z : Site l × Fin d → ℝ := e.symm (a, b) with hz
  change ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < t ^ 2 at hlt
  have hza : ∀ x, z (x, j) = a (r x) := fun x => dite_eq_left (show p (x, j) from rfl)
  have hzb : ∀ x i, i ≠ j →
      z (x, i) = if h : p (x, i) then 0 else b ⟨(x, i), h⟩ := fun x i hi => by
    have h : ¬ p (x, i) := hi
    rw [dite_eq_right h]
    exact dite_eq_right h
  set g : Fin d → ℝ := fun k => ∑ x, V x k * ∑ i, z (x, i) * c i with hg
  have hgi : ∀ k, g k = ∑ i, c i * ∑ x, V x k * z (x, i) := by
    intro k
    simp only [hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hug : ∑ k, u k * g k = ∑ q : {q : Site l × Fin d // p q}, (V *ᵥ u) q.val.1 * a q := by
    have h1 : ∑ k, u k * g k = ∑ i, c i * ∑ k, u k * ∑ x, V x k * z (x, i) := by
      simp only [hgi, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun x _ => by ring
    rw [h1, Finset.sum_eq_single j]
    · rw [hcj, one_mul,
        ← Equiv.sum_comp r fun q : {q : Site l × Fin d // p q} => (V *ᵥ u) q.val.1 * a q]
      simp only [hza, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ∑ k, u k * (V x k * a (r x)) = (∑ k, V x k * u k) * a (r x)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro i _ hi
      have h0 : ∑ k, u k * ∑ x, V x k * z (x, i) = 0 := by
        rw [← hu0 i hi]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        exact Finset.sum_congr rfl fun x _ => by rw [hzb x i hi]
      rw [h0, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hcs : (∑ k, u k * g k) ^ 2 < t ^ 2 := by
    refine lt_of_le_of_lt (Finset.sum_mul_sq_le_sq_mul_sq _ u g) ?_
    rw [hu1, one_mul]
    exact hlt
  change |∑ q : {q : Site l × Fin d // p q}, (V *ᵥ u) q.val.1 * a q| < t
  rw [← hug]
  exact abs_lt_of_sq_lt_sq hcs ht

/-- The top `d` right singular vectors of `MP_S` form a real frame of `S` if `M` has a real Gram
matrix: the frame `V_d` of §30.1. -/
private theorem gaussFrame_top {l : ℕ} [NeZero l] (M : Matrix (Site l) (Site l) ℂ)
    (S : Finset (Site l)) {d : ℕ} (hd : 1 ≤ d) (hdS : d ≤ S.card)
    (hM : ∀ x z, ((Mᴴ * M) x z).im = 0) {σ : ℝ} (hσ : 0 < σ)
    (hσs : σ ≤ (Matrix.toEuclideanLin (M * projOn S)).singularValues (d - 1)) :
    ∃ V : Matrix (Site l) (Fin d) ℝ, IsFrame V S ∧ ∀ w : Site l → ℝ, (∀ x ∉ S, w x = 0) →
      σ ^ 2 * ∑ k, (∑ x, V x k * w x) ^ 2 ≤ l2sq (M *ᵥ realVec w) := by
  classical
  set n : Matrix (Site l) (Site l) ℝ := (Mᴴ * M).map Complex.re with hn
  set Γ : Matrix (Site l) (Site l) ℝ :=
    of fun x z => if x ∈ S ∧ z ∈ S then n x z else 0 with hΓ
  have hnsym : ∀ x z, n z x = n x z := fun x z => by
    have h := (Matrix.isHermitian_conjTranspose_mul_self M).apply x z
    have h' := congrArg Complex.re h
    rw [Complex.star_def, Complex.conj_re] at h'
    exact h'
  have hΓT : Γᵀ = Γ := by
    ext x z
    simp only [hΓ, transpose_apply, of_apply, and_comm, hnsym]
  have hquad : ∀ a : Site l → ℂ, l2sq (M *ᵥ a) =
      ∑ x, ∑ z, n x z * ((a x).re * (a z).re + (a x).im * (a z).im) := by
    intro a
    have h1 : ((l2sq (M *ᵥ a) : ℝ) : ℂ) = star a ⬝ᵥ ((Mᴴ * M) *ᵥ a) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, l2sq]
      push_cast
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    rw [h2, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : (Mᴴ * M) x z = ((n x z : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hn]
      · rw [hM x z, Complex.ofReal_im]
    rw [this]
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- the form of `Γ` on a real vector
  have hform : ∀ w : Site l → ℝ, w ⬝ᵥ (Γ *ᵥ w) =
      ∑ x, ∑ z, n x z * ((if x ∈ S then w x else 0) * (if z ∈ S then w z else 0)) := by
    intro w
    simp only [dotProduct, mulVec, Finset.mul_sum, hΓ, of_apply, ite_and]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;> simp [hx, hz]
    ring
  have hsplit : ∀ a : Site l → ℂ, l2sq (M *ᵥ (projOn S *ᵥ a)) =
      (fun x => (a x).re) ⬝ᵥ (Γ *ᵥ fun x => (a x).re) +
        (fun x => (a x).im) ⬝ᵥ (Γ *ᵥ fun x => (a x).im) := by
    intro a
    rw [hquad, hform, hform, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [projOn, mulVec_diagonal]
    by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;> simp [hx, hz]
    ring
  have hreal : ∀ w : Site l → ℝ, w ⬝ᵥ (Γ *ᵥ w) =
      l2sq (M *ᵥ (projOn S *ᵥ realVec w)) := by
    intro w
    rw [hsplit]
    have h0 : (fun x => (realVec w x).im) = 0 := by
      funext x
      simp [realVec]
    have h1 : (fun x => (realVec w x).re) = w := by
      funext x
      simp [realVec]
    rw [h0, h1, zero_dotProduct, add_zero]
  -- the eigenbasis of `Γ`
  have hΓh : Γ.IsHermitian := by
    refine Matrix.IsHermitian.ext fun x z => ?_
    rw [star_trivial]
    exact congrFun (congrFun hΓT x) z
  set b := hΓh.eigenvectorBasis with hb
  set lam := hΓh.eigenvalues with hlam
  have hsymm : ∀ u v : Site l → ℝ, (Γ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Γ *ᵥ v) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hΓT]
  have heig : ∀ i, Γ *ᵥ (b i).ofLp = lam i • (b i).ofLp := fun i =>
    hΓh.mulVec_eigenvectorBasis i
  have hpars : ∀ u v : Site l → ℝ,
      u ⬝ᵥ v = ∑ i, ((b i).ofLp ⬝ᵥ u) * ((b i).ofLp ⬝ᵥ v) := by
    intro u v
    have h := b.sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm u v, ← h]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm v]
  have hexp : ∀ w : Site l → ℝ, w ⬝ᵥ (Γ *ᵥ w) = ∑ i, lam i * ((b i).ofLp ⬝ᵥ w) ^ 2 := by
    intro w
    rw [hpars]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsymm, heig, smul_dotProduct, smul_eq_mul]
    ring
  have hunit : ∀ i i', (b i).ofLp ⬝ᵥ (b i').ofLp = if i = i' then 1 else 0 := by
    intro i i'
    have h := orthonormal_iff_ite.mp b.orthonormal i' i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [h]
    exact if_congr eq_comm rfl rfl
  have hlam0 : ∀ i, 0 ≤ lam i := by
    intro i
    have h1 : (b i).ofLp ⬝ᵥ (Γ *ᵥ (b i).ofLp) = lam i := by
      rw [heig, dotProduct_smul, hunit, ite_eq_left rfl, smul_eq_mul, mul_one]
    rw [← h1, hreal]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- at least `d` eigenvalues are `≥ σ²`
  set J : Finset (Site l) := Finset.univ.filter fun i => σ ^ 2 ≤ lam i with hJ
  have hJd : d ≤ J.card := by
    by_contra hcon
    push Not at hcon
    let L : EuclideanSpace ℂ (Site l) →ₗ[ℂ] (J → ℂ) :=
      { toFun := fun u i => realVec (b i.val).ofLp ⬝ᵥ u.ofLp
        map_add' := fun u v => by
          funext i
          simp [dotProduct_add]
        map_smul' := fun c u => by
          funext i
          simp [dotProduct_smul] }
    have hker : Module.finrank ℂ (EuclideanSpace ℂ (Site l)) ≤
        Module.finrank ℂ (LinearMap.ker L) + (d - 1) := by
      have h1 := L.finrank_range_add_finrank_ker
      have h2 : Module.finrank ℂ (LinearMap.range L) ≤ J.card := by
        refine (Submodule.finrank_le _).trans_eq ?_
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      omega
    have hk : d - 1 < Module.finrank ℂ (EuclideanSpace ℂ (Site l)) := by
      rw [finrank_euclideanSpace]
      have := S.card_le_univ
      omega
    obtain ⟨u, huk, hu0, hle⟩ := TwoGauss.singularValues_exists_ge
      (Matrix.toEuclideanLin (M * projOn S)) hk (LinearMap.ker L) hker
    set a : Site l → ℝ := fun x => (u.ofLp x).re with ha
    set c : Site l → ℝ := fun x => (u.ofLp x).im with hc
    have hJ0 : ∀ i ∈ J, (b i).ofLp ⬝ᵥ a = 0 ∧ (b i).ofLp ⬝ᵥ c = 0 := by
      intro i hi
      have h : realVec (b i).ofLp ⬝ᵥ u.ofLp = 0 :=
        congrFun (LinearMap.mem_ker.mp huk) ⟨i, hi⟩
      constructor
      · have h' := congrArg Complex.re h
        simpa [dotProduct, realVec, ha, Complex.re_sum] using h'
      · have h' := congrArg Complex.im h
        simpa [dotProduct, realVec, hc, Complex.im_sum] using h'
    have hTu : ‖Matrix.toEuclideanLin (M * projOn S) u‖ ^ 2 =
        a ⬝ᵥ (Γ *ᵥ a) + c ⬝ᵥ (Γ *ᵥ c) := by
      rw [EuclideanSpace.norm_sq_eq]
      change l2sq ((M * projOn S) *ᵥ u.ofLp) = _
      rw [← mulVec_mulVec, hsplit]
    have hun : ‖u‖ ^ 2 = a ⬝ᵥ a + c ⬝ᵥ c := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hlow : σ ^ 2 * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (M * projOn S) u‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hσ.le (norm_nonneg _))
        ((mul_le_mul_of_nonneg_right hσs (norm_nonneg _)).trans hle) 2
    have hsum : ∑ i, (σ ^ 2 - lam i) *
        (((b i).ofLp ⬝ᵥ a) ^ 2 + ((b i).ofLp ⬝ᵥ c) ^ 2) =
        σ ^ 2 * ‖u‖ ^ 2 - ‖Matrix.toEuclideanLin (M * projOn S) u‖ ^ 2 := by
      rw [hTu, hun, hexp, hexp, hpars a a, hpars c c, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ (σ ^ 2 - lam i) *
        (((b i).ofLp ⬝ᵥ a) ^ 2 + ((b i).ofLp ⬝ᵥ c) ^ 2) := by
      intro i _
      by_cases hi : i ∈ J
      · rw [(hJ0 i hi).1, (hJ0 i hi).2]
        simp
      · have : lam i < σ ^ 2 := by simpa [hJ] using hi
        exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp
      (le_antisymm (by rw [hsum]; linarith) (Finset.sum_nonneg hterm))
    have hall : ∀ i, (b i).ofLp ⬝ᵥ a = 0 ∧ (b i).ofLp ⬝ᵥ c = 0 := by
      intro i
      by_cases hi : i ∈ J
      · exact hJ0 i hi
      · have h1 : lam i < σ ^ 2 := by simpa [hJ] using hi
        have h2 : ((b i).ofLp ⬝ᵥ a) ^ 2 + ((b i).ofLp ⬝ᵥ c) ^ 2 = 0 :=
          (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (by linarith)
        have h3 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h2
        exact ⟨sq_eq_zero_iff.mp h3.1, sq_eq_zero_iff.mp h3.2⟩
    have hu2 : ‖u‖ ^ 2 = 0 := by
      rw [hun, hpars a a, hpars c c]
      simp [(hall _).1, (hall _).2]
    exact hu0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hu2))
  -- the frame
  set f : Fin d ↪ J := (Fin.castLEEmb hJd).trans J.equivFin.symm.toEmbedding with hf
  set V : Matrix (Site l) (Fin d) ℝ := of fun x k => (b (f k).val).ofLp x with hV
  have hfJ : ∀ k, σ ^ 2 ≤ lam (f k).val := fun k => (Finset.mem_filter.mp (f k).property).2
  have hfinj : Function.Injective fun k => (f k).val := fun k k' h =>
    f.injective (Subtype.ext h)
  refine ⟨V, ⟨?_, fun x hx k => ?_⟩, fun w hw => ?_⟩
  · ext k k'
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (b (f k).val).ofLp ⬝ᵥ (b (f k').val).ofLp = _
    rw [hunit]
    exact if_congr hfinj.eq_iff rfl rfl
  · have h1 := congrFun (heig (f k).val) x
    have h2 : (Γ *ᵥ (b (f k).val).ofLp) x = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [hΓ, hx]
    rw [h2, Pi.smul_apply, smul_eq_mul] at h1
    have h3 : 0 < lam (f k).val := lt_of_lt_of_le (pow_pos hσ 2) (hfJ k)
    exact (mul_eq_zero.mp h1.symm).resolve_left h3.ne'
  · have hPw : projOn S *ᵥ realVec w = realVec w := by
      funext x
      simp only [projOn, mulVec_diagonal, realVec]
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, one_mul]
      · rw [hw x hx, Complex.ofReal_zero, mul_zero]
    rw [← hPw, ← hreal, hexp, Finset.mul_sum]
    have himg := Finset.sum_image (s := Finset.univ)
      (f := fun i => lam i * ((b i).ofLp ⬝ᵥ w) ^ 2) (g := fun k => (f k).val) hfinj.injOn
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (himg.symm.le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (hlam0 i) (sq_nonneg _)))
    exact mul_le_mul_of_nonneg_right (hfJ k) (sq_nonneg _)

/-- A measurable family of frames of `S` whose range is that of `P_SZ` when `P_SZ` has full
column rank: the measurable orthonormalization of the test matrix of §30.1. -/
private theorem gaussFrame_exists {l : ℕ} [NeZero l] (S : Finset (Site l)) {d : ℕ}
    (hdS : d ≤ S.card) :
    ∃ U : (Site l × Fin d → ℝ) → Matrix (Site l) (Fin d) ℝ, Measurable U ∧
      (∀ z, IsFrame (U z) S) ∧
      ∀ z, (∀ c : Fin d → ℝ, (∀ x ∈ S, ∑ j, z (x, j) * c j = 0) → c = 0) →
        ∀ v : Fin d → ℝ, ∃ c : Fin d → ℝ,
          U z *ᵥ v = fun x => if x ∈ S then ∑ j, z (x, j) * c j else 0 := by
  classical
  set col : (Site l × Fin d → ℝ) → Fin d → EuclideanSpace ℝ (Site l) :=
    fun z j => WithLp.toLp 2 fun x => if x ∈ S then z (x, j) else 0 with hcol
  have hcolc : Continuous col := by
    refine continuous_pi fun j => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [ite_eq_left hx]
      exact continuous_apply _
    · simp only [ite_eq_right hx]
      exact continuous_const
  have hli : MeasurableSet {z | LinearIndependent ℝ (col z)} :=
    (isOpen_setOfPred_linearIndependent.preimage hcolc).measurableSet
  have hc : ∀ j, Measurable fun z => col z j := fun j =>
    ((continuous_apply j).comp hcolc).measurable
  have hgs : ∀ j, Measurable fun z => InnerProductSpace.gramSchmidt ℝ (col z) j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have : (fun z => InnerProductSpace.gramSchmidt ℝ (col z) j) = fun z => col z j -
          ∑ i ∈ Finset.Iio j,
            (ℝ ∙ InnerProductSpace.gramSchmidt ℝ (col z) i).starProjection (col z j) := by
        funext z
        exact InnerProductSpace.gramSchmidt_def ℝ (col z) j
      rw [this]
      refine (hc j).sub (Finset.measurable_sum _ fun i hi => ?_)
      have hi' := ih i (Finset.mem_Iio.mp hi)
      simp only [Submodule.starProjection_singleton]
      have hin : Measurable fun z => inner ℝ (InnerProductSpace.gramSchmidt ℝ (col z) i)
          (col z j) := continuous_inner.measurable.comp (hi'.prodMk (hc j))
      exact (Measurable.div hin (Measurable.pow_const (Measurable.norm hi') 2)).smul hi'
  have hgsn : ∀ j, Measurable fun z => InnerProductSpace.gramSchmidtNormed ℝ (col z) j :=
    fun j => (Measurable.inv (Measurable.norm (hgs j))).smul (hgs j)
  -- the fixed frame on the null set of rank deficiency
  set f : Fin d ↪ S := (Fin.castLEEmb hdS).trans S.equivFin.symm.toEmbedding with hf
  set U₀ : Matrix (Site l) (Fin d) ℝ := of fun x j => if x = (f j).val then 1 else 0 with hU₀
  refine ⟨fun z => if LinearIndependent ℝ (col z) then
    of (fun x j => (InnerProductSpace.gramSchmidtNormed ℝ (col z) j).ofLp x) else U₀,
    ?_, fun z => ?_, fun z hz v => ?_⟩
  · refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun j => ?_
    have h : (fun z => (if LinearIndependent ℝ (col z) then
          of (fun x j => (InnerProductSpace.gramSchmidtNormed ℝ (col z) j).ofLp x) else U₀) x j) =
        fun z => if LinearIndependent ℝ (col z) then
          (InnerProductSpace.gramSchmidtNormed ℝ (col z) j).ofLp x else U₀ x j := by
      funext z
      split_ifs <;> rfl
    rw [h]
    exact Measurable.ite hli ((PiLp.continuous_apply 2 _ x).measurable.comp (hgsn j))
      measurable_const
  · have hspan : ∀ y ∈ Submodule.span ℝ (Set.range (col z)), ∀ x ∉ S, y.ofLp x = 0 := by
      intro y hy x hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact ite_eq_right hx
      | zero => rfl
      | add y y' _ _ h h' => simp [h, h']
      | smul a y _ h => simp [h]
    by_cases h : LinearIndependent ℝ (col z)
    · simp only [ite_eq_left h]
      refine ⟨?_, fun x hx j => ?_⟩
      · ext j k
        have horth := orthonormal_iff_ite.mp
          (InnerProductSpace.gramSchmidtNormed_orthonormal h) j k
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact horth
      · change (InnerProductSpace.gramSchmidtNormed ℝ (col z) j).ofLp x = 0
        refine hspan _ ?_ x hx
        rw [← InnerProductSpace.span_gramSchmidt ℝ (col z),
          ← InnerProductSpace.span_gramSchmidtNormed_range]
        exact Submodule.subset_span ⟨j, rfl⟩
    · simp only [ite_eq_right h]
      refine ⟨?_, fun x hx j => ?_⟩
      · ext j k
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [hU₀, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact if_congr (Subtype.val_injective.eq_iff.trans f.injective.eq_iff) rfl rfl
      · change (if x = (f j).val then (1 : ℝ) else 0) = 0
        refine ite_eq_right fun h => hx ?_
        rw [h]
        exact (f j).property
  · have h : LinearIndependent ℝ (col z) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc0 => ?_
      have : c = 0 := hz c fun x hx => by
        have h := congrArg (fun y : EuclideanSpace ℝ (Site l) => y.ofLp x) hc0
        simpa [hcol, hx, mul_comm] using h
      exact fun i => congrFun this i
    have hmem : ∑ j, v j • InnerProductSpace.gramSchmidtNormed ℝ (col z) j ∈
        Submodule.span ℝ (Set.range (col z)) := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← InnerProductSpace.span_gramSchmidt ℝ (col z),
        ← InnerProductSpace.span_gramSchmidtNormed_range]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc'⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
    refine ⟨c, funext fun x => ?_⟩
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Site l) => y.ofLp x) hc'
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    simp only [ite_eq_left h]
    change ∑ j, (InnerProductSpace.gramSchmidtNormed ℝ (col z) j).ofLp x * v j = _
    rw [Finset.sum_congr rfl fun j _ => mul_comm _ (v j), ← h1]
    split_ifs with hx
    · exact Finset.sum_congr rfl fun j _ => by
        change c j * (if x ∈ S then z (x, j) else 0) = _
        rw [ite_eq_left hx, mul_comm]
    · exact Finset.sum_eq_zero fun j _ => by
        change c j * (if x ∈ S then z (x, j) else 0) = 0
        rw [ite_eq_right hx, mul_zero]

/-- Scaling the coefficient vector scales the squared norm of `VᵀZc`. -/
private theorem gaussFrame_scale {l : ℕ} [NeZero l] {d : ℕ} (V : Matrix (Site l) (Fin d) ℝ)
    (z : Site l × Fin d → ℝ) (c : Fin d → ℝ) (a : ℝ) :
    ∑ k, (∑ x, V x k * ∑ i, z (x, i) * (a * c i)) ^ 2 =
      a ^ 2 * ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 := by
  have h : ∀ x, ∑ i, z (x, i) * (a * c i) = a * ∑ i, z (x, i) * c i := fun x => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_pow, Finset.mul_sum (a := a)]
  refine congrArg (· ^ 2) (Finset.sum_congr rfl fun x _ => ?_)
  rw [h, mul_left_comm]

/-- The constant of §30.1: `(2/(5d^{3/2}))²` times `1/(10|S|d)` exceeds `(8|S|^{1/2}d²)^{-2}`. -/
private theorem gaussFrame_arith {n d σ ε C : ℝ} (hn : 0 < n) (hd : 0 < d) (hσ : 0 < σ)
    (hσ2 : 64 * n * d ^ 4 * ε ^ 2 ≤ σ ^ 2) (hC : 1 < 10 * (n * d) * C) :
    ε ^ 2 < σ ^ 2 * ((2 / (5 * d)) ^ 2 / d * C) := by
  have h4 : σ ^ 2 * ((2 / (5 * d)) ^ 2 / d * C) =
      σ ^ 2 * (2 / (125 * n * d ^ 4)) * (10 * (n * d) * C) := by
    field_simp
    ring
  have h5 : ε ^ 2 ≤ σ ^ 2 * (2 / (125 * n * d ^ 4)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have : 0 ≤ ε ^ 2 * (n * d ^ 4) := by positivity
    linarith
  have h6 : 0 < σ ^ 2 * (2 / (125 * n * d ^ 4)) := by
    have := pow_pos hσ 2
    positivity
  rw [h4]
  exact lt_of_le_of_lt h5 (lt_mul_of_one_lt_right h6 hC)

/-- The least singular value of `VᵀZ`, for a real frame `V`, is below `2/(5d^{3/2})` with
probability at most `2/5`: the union over the columns in §30.1. -/
private theorem gaussFrame_least {l : ℕ} [NeZero l] {d : ℕ} (hd : 1 ≤ d)
    (V : Matrix (Site l) (Fin d) ℝ) (hV : Vᵀ * V = 1) :
    stdGauss (Site l × Fin d) {z | ∃ c : Fin d → ℝ, ∑ i, c i ^ 2 = 1 ∧
      ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < (2 / (5 * d)) ^ 2 / d} ≤
      ENNReal.ofReal (2 / 5) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : {z : Site l × Fin d → ℝ | ∃ c : Fin d → ℝ, ∑ i, c i ^ 2 = 1 ∧
        ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < (2 / (5 * d)) ^ 2 / d} ⊆
      ⋃ j : Fin d, {z | ∃ c : Fin d → ℝ, c j = 1 ∧
        ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < (2 / (5 * d)) ^ 2} := by
    rintro z ⟨c, hc1, hlt⟩
    have hbig : ∃ j, 1 / (d : ℝ) ≤ c j ^ 2 := by
      by_contra hcon
      push Not at hcon
      have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hd⟩ : Fin d)⟩) fun j _ => hcon j
      rw [hc1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hd0.ne'] at h
      exact lt_irrefl _ h
    obtain ⟨j, hj⟩ := hbig
    have hcj2 : 0 < c j ^ 2 := lt_of_lt_of_le (by positivity) hj
    have hcj : c j ≠ 0 := fun h => by simp [h] at hcj2
    refine Set.mem_iUnion.mpr ⟨j, fun i => (c j)⁻¹ * c i, inv_mul_cancel₀ hcj, ?_⟩
    rw [gaussFrame_scale V z c (c j)⁻¹, inv_pow, inv_mul_lt_iff₀ hcj2]
    refine lt_of_lt_of_le hlt ?_
    rw [div_eq_mul_one_div, mul_comm (c j ^ 2)]
    exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => gaussFrame_column V hV j
    (t := 2 / (5 * d)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Off the two bad events the test frame keeps the `d`-th singular value `σ` up to
`8|S|^{1/2}d²`: the lower bound of §30.1, "From one frame to the whole patch". -/
private theorem gaussFrame_good {l : ℕ} [NeZero l] {S : Finset (Site l)} {d : ℕ} (hd : 1 ≤ d)
    (hcard : 1 ≤ S.card) (M : Matrix (Site l) (Site l) ℂ) {V : Matrix (Site l) (Fin d) ℝ}
    (hVf : IsFrame V S) {σ ε : ℝ} (hε : 0 ≤ ε)
    (hσ : 8 * Real.sqrt S.card * (d : ℝ) ^ 2 * ε < σ)
    (hVw : ∀ w : Site l → ℝ, (∀ x ∉ S, w x = 0) →
      σ ^ 2 * ∑ k, (∑ x, V x k * w x) ^ 2 ≤ l2sq (M *ᵥ realVec w))
    {z : Site l × Fin d → ℝ} {U : Matrix (Site l) (Fin d) ℝ} (hU : IsFrame U S)
    (hUc : (∀ c : Fin d → ℝ, (∀ x ∈ S, ∑ j, z (x, j) * c j = 0) → c = 0) →
      ∀ v : Fin d → ℝ, ∃ c : Fin d → ℝ,
        U *ᵥ v = fun x => if x ∈ S then ∑ j, z (x, j) * c j else 0)
    (hzB : ∀ c : Fin d → ℝ, ∑ i, c i ^ 2 = 1 →
      (2 / (5 * d)) ^ 2 / d ≤ ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2)
    (hzF : ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin d)), z p ^ 2 < 10 * (S.card * d : ℝ))
    (v : Fin d → ℝ) (hv : ∑ i, v i ^ 2 = 1) : ε ^ 2 < l2sq (M *ᵥ realVec (U *ᵥ v)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < S.card := by exact_mod_cast hcard
  have hσ0 : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  have htd : (0 : ℝ) < (2 / (5 * d)) ^ 2 / d := by positivity
  have hlow : ∀ c : Fin d → ℝ, (2 / (5 * d)) ^ 2 / d * ∑ i, c i ^ 2 ≤
      ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 := by
    intro c
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (c i))
      with h0 | h0
    · rw [← h0, mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hs0 : 0 < Real.sqrt (∑ i, c i ^ 2) := Real.sqrt_pos.mpr h0
      have hs2 : Real.sqrt (∑ i, c i ^ 2) ^ 2 = ∑ i, c i ^ 2 := Real.sq_sqrt h0.le
      have h1 : ∑ i, ((Real.sqrt (∑ i, c i ^ 2))⁻¹ * c i) ^ 2 = 1 := by
        simp_rw [mul_pow]
        rw [← Finset.mul_sum, inv_pow, hs2, inv_mul_cancel₀ h0.ne']
      have h3 := hzB _ h1
      rw [gaussFrame_scale V z c, inv_pow, hs2, le_inv_mul_iff₀ h0] at h3
      rwa [mul_comm]
  have hfull : ∀ c : Fin d → ℝ, (∀ x ∈ S, ∑ j, z (x, j) * c j = 0) → c = 0 := by
    intro c hc
    have h0 : ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ∑ x, V x k * ∑ i, z (x, i) * c i = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ S
        · rw [hc x hx, mul_zero]
        · rw [hVf.2 x hx k, zero_mul]
      rw [this, zero_pow two_ne_zero]
    have h1 := hlow c
    rw [h0] at h1
    have h2 : ∑ i, c i ^ 2 = 0 := le_antisymm (le_of_not_gt fun h =>
      absurd h1 (not_le.mpr (mul_pos htd h))) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2 i
      (Finset.mem_univ i))
  obtain ⟨c, hUv⟩ := hUc hfull v
  -- `|c|` is bounded below by the Frobenius norm
  have hnorm : ∑ x, (U *ᵥ v) x ^ 2 = 1 := by
    have h : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, vecMul_mulVec, hU.1, vecMul_one]
    simp only [dotProduct, ← sq] at h
    rw [h, hv]
  have hsupp : ∀ x ∉ S, (U *ᵥ v) x = 0 := fun x hx => by
    rw [hUv]
    exact ite_eq_right hx
  have hUv' : ∀ x ∈ S, (U *ᵥ v) x = ∑ j, z (x, j) * c j := fun x hx => by
    rw [hUv]
    exact ite_eq_left hx
  have hcs : 1 ≤ (∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin d)), z p ^ 2) * ∑ i, c i ^ 2 := by
    have h1 : ∑ x ∈ S, (U *ᵥ v) x ^ 2 = 1 := by
      rw [← hnorm]
      exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by
        rw [hsupp x hx, zero_pow two_ne_zero]
    rw [← h1, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [hUv' x hx]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => z (x, j)) c
  have hcpos : 0 < ∑ i, c i ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => ?_
    rw [← h, mul_zero] at hcs
    exact absurd hcs (by norm_num)
  have hclow : 1 < 10 * (S.card * d : ℝ) * ∑ i, c i ^ 2 :=
    lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right hzF hcpos)
  -- the lower bound of `‖MUv‖`
  have hVU : ∀ k, ∑ x, V x k * (U *ᵥ v) x = ∑ x, V x k * ∑ i, z (x, i) * c i := by
    intro k
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · rw [hUv' x hx]
    · rw [hVf.2 x hx k, zero_mul, zero_mul]
  have h1 := hVw _ hsupp
  simp only [hVU] at h1
  have h2 := (mul_le_mul_of_nonneg_left (hlow c) (sq_nonneg σ)).trans h1
  have hσ2 : 64 * (S.card : ℝ) * (d : ℝ) ^ 4 * ε ^ 2 ≤ σ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hσ.le 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn0.le] at h
    linear_combination h
  refine lt_of_lt_of_le ?_ h2
  exact gaussFrame_arith hn0 hd0 hσ0 hσ2 hclow

/-- The Gaussian test frame of §30.1. -/
theorem gauss_frame : GaussFrameStmt := by
  intro l _ S d hd hdS
  obtain ⟨U, hUm, hUf, hUc⟩ := gaussFrame_exists S hdS
  refine ⟨U, hUm, hUf, fun M ε hM hε hσ => ?_⟩
  have : IsProbabilityMeasure (stdGauss (Site l × Fin d)) := by unfold stdGauss; infer_instance
  have hcard : 1 ≤ S.card := le_trans hd hdS
  obtain ⟨V, hVf, hVw⟩ := gaussFrame_top M S hd hdS hM (lt_of_le_of_lt (by positivity) hσ)
    le_rfl
  -- the two bad events
  set B : Set (Site l × Fin d → ℝ) := {z | ∃ c : Fin d → ℝ, ∑ i, c i ^ 2 = 1 ∧
    ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < (2 / (5 * d)) ^ 2 / d} with hB
  set F : Set (Site l × Fin d → ℝ) :=
    {z | 10 * ((S ×ˢ (Finset.univ : Finset (Fin d))).card : ℝ) ≤
      ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin d)), z p ^ 2} with hF
  have hBm : MeasurableSet B := by
    have : B = ⋃ c ∈ {c : Fin d → ℝ | ∑ i, c i ^ 2 = 1},
        {z | ∑ k, (∑ x, V x k * ∑ i, z (x, i) * c i) ^ 2 < (2 / (5 * d)) ^ 2 / d} := by
      ext z
      simp [hB]
    rw [this]
    exact (isOpen_biUnion fun c _ => isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hFm : MeasurableSet F := measurableSet_le measurable_const (by fun_prop)
  have hFsmall : (stdGauss (Site l × Fin d)).real F ≤ 1 / 10 := by
    refine gaussFrame_frob _ (Finset.Nonempty.product (Finset.card_pos.mp hcard) ?_)
    exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hBsmall : (stdGauss (Site l × Fin d)).real B ≤ 2 / 5 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (gaussFrame_least hd V hVf.1)
  have hsub : (B ∪ F)ᶜ ⊆ {z | ∀ v : Fin d → ℝ, ∑ i, v i ^ 2 = 1 →
      ε ^ 2 < l2sq (M *ᵥ realVec (U z *ᵥ v))} := by
    intro z hz v hv
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hz
    obtain ⟨hzB, hzF⟩ := hz
    refine gaussFrame_good hd hcard M hVf hε hσ hVw (hUf z) (hUc z)
      (fun c hc => not_lt.mp fun h => hzB ⟨c, hc, h⟩) ?_ v hv
    have h : ¬ (10 * ((S ×ˢ (Finset.univ : Finset (Fin d))).card : ℝ) ≤
        ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin d)), z p ^ 2) := hzF
    rw [not_le, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul] at h
    exact h
  refine le_trans ?_ (measureReal_mono hsub)
  rw [probReal_compl_eq_one_sub (hBm.union hFm)]
  have := measureReal_union_le (μ := stdGauss (Site l × Fin d)) B F
  linarith

/-- From prescribed frames to the patch (§30.1, "From one frame to the whole patch"): a bound for
every frame measurable at the restart gives twice the bound for the `d`-th singular value on the
patch. -/
def FrameTransferStmt : Prop :=
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT d : ℕ)
    (A : Set (GridSpace (Site l) n Ωs)) (S : GridSpace (Site l) n Ωs → Finset (Site l))
    (θ c ε N : ℝ) (δ' : ENNReal),
    RunHyps r gp aH Ng N0 AF D → 0 < gp.q → gp.q < 1 → r.IsStop τ → r.AliveBefore τ → j' ≤ jT →
    MeasurableSet[gridPast (r.k₀ + j')] A → SetMeas (r.k₀ + j') S → 1 ≤ d → 0 ≤ ε →
    (∀ ω ∈ A, d ≤ (S ω).card ∧ ((S ω).card : ℝ) ≤ N) →
    (∀ U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ,
      Measurable[gridPast (r.k₀ + j')] U → (∀ ω ∈ A, IsFrame (U ω) (S ω)) →
      gridMeasure P (A ∩ {ω | jT < τ ω ∧ CapOn r ω jT θ c ∧
        ¬ FrameSmall (r.dat ω jT) (U ω) ε}) ≤ δ') →
    gridMeasure P (A ∩ {ω | jT < τ ω ∧ CapOn r ω jT θ c ∧
      ¬ SingLe (r.dat ω jT) (S ω) d (8 * Real.sqrt N * (d : ℝ) ^ 2 * ε)}) ≤ 2 * δ'

/-- On a frozen state the Gram matrix of `RG` is the imaginary part of `G` (§30.1, "its Gram is
real"). -/
private theorem gaussFrame_gram {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) (x z : Site l) :
    ((Rmat d * d.G)ᴴ * (Rmat d * d.G)) x z = ((d.G x z).im : ℂ) := by
  obtain ⟨⟨hH, hHr⟩, -, hβ, ⟨hu, -, hy⟩, hG⟩ := hd
  set K := fieldPencil H E d.β d.ν with hK
  have hKG : K * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hu
  have hGK : d.Gᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, hKG, conjTranspose_one]
  have hHT : Hᵀ = H := by
    ext a c
    have h := hH.apply a c
    rw [transpose_apply, ← h]
    exact (Complex.conj_eq_iff_im.mpr (hHr c a)).symm
  have hKT : Kᵀ = K := by
    rw [hK, fieldPencil, transpose_sub, transpose_sub, transpose_smul, transpose_smul,
      transpose_one, diagonal_transpose, hHT]
  have hGT : d.Gᵀ = d.G := by rw [hG, transpose_nonsing_inv, hKT]
  have hdiff : Kᴴ - K = (2 * Complex.I) • diagonal fun a => ((d.β * (d.ν a).im : ℝ) : ℂ) := by
    ext a c
    have h1 := hH.apply a c
    rw [hK, fieldPencil]
    simp only [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul, star_sub, star_mul', h1, Complex.star_def,
      Complex.conj_ofReal]
    by_cases h : a = c
    · subst h
      simp only [ite_true, map_one, Complex.ofReal_mul]
      have h3 : d.ν a - (starRingEnd ℂ) (d.ν a) = 2 * Complex.I * ((d.ν a).im : ℂ) := by
        rw [Complex.sub_conj]
        push_cast
        ring
      linear_combination (d.β : ℂ) * h3
    · simp [h, Ne.symm h]
  have hkey : d.Gᴴ * (Kᴴ - K) * d.G = d.G - d.Gᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hGK, Matrix.one_mul, Matrix.mul_assoc, hKG,
      Matrix.mul_one]
  have hgram : (Rmat d * d.G)ᴴ * (Rmat d * d.G) =
      d.Gᴴ * (diagonal fun a => ((d.β * (d.ν a).im : ℝ) : ℂ)) * d.G := by
    have h : (Rmat d)ᴴ * Rmat d = diagonal fun a => ((d.β * (d.ν a).im : ℝ) : ℂ) := by
      rw [Rmat, diagonal_conjTranspose, diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun a => ?_)
      rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show 0 ≤ d.β * d.y a from mul_nonneg hβ.le (hy a).le)]
      rfl
    rw [conjTranspose_mul, ← h]
    simp only [Matrix.mul_assoc]
  rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, ← hgram] at hkey
  have h := congrFun (congrFun hkey x) z
  have hGc : d.Gᴴ x z = (starRingEnd ℂ) (d.G x z) := by
    rw [conjTranspose_apply, show d.G z x = d.G x z from congrFun (congrFun hGT x) z,
      Complex.star_def]
  rw [Matrix.smul_apply, Matrix.sub_apply, hGc, Complex.sub_conj, smul_eq_mul] at h
  have h2 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine mul_left_cancel₀ h2 (h.trans ?_)
  push_cast
  ring

/-- A strict lower bound on a compact set of parameters, for a family measurable in the point and
continuous in the parameter, is a measurable condition. -/
private theorem gaussFrame_measurable_forall {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → (Fin d → ℝ) → ℝ) (hm : ∀ v, Measurable fun a => f a v)
    (hc : ∀ a, Continuous (f a)) {K : Set (Fin d → ℝ)} (hK : IsCompact K) (b : ℝ) :
    MeasurableSet {a | ∀ v ∈ K, b < f a v} := by
  obtain ⟨Dn, hDK, hDc, hKD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have h : {a | ∀ v ∈ K, b < f a v} =
      ⋃ q : {q : ℚ // b < q}, ⋂ v ∈ Dn, {a | (q.val : ℝ) ≤ f a v} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      rcases K.eq_empty_or_nonempty with hKe | hne
      · obtain ⟨q, hq⟩ := exists_rat_gt b
        refine ⟨⟨q, hq⟩, fun v hv => absurd (hDK hv) ?_⟩
        rw [hKe]
        exact Set.notMem_empty v
      · obtain ⟨v0, hv0, hmin⟩ := hK.exists_isMinOn hne (hc a).continuousOn
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (h v0 hv0)
        exact ⟨⟨q, hq1⟩, fun v hv => hq2.le.trans (hmin (hDK hv))⟩
    · rintro ⟨q, hq⟩ v hv
      have hcl : closure Dn ⊆ {v | (q.val : ℝ) ≤ f a v} :=
        closure_minimal hq (isClosed_le continuous_const (hc a))
      exact lt_of_lt_of_le q.property (hcl (hKD hv))
  rw [h]
  exact MeasurableSet.iUnion fun q =>
    MeasurableSet.biInter hDc fun v _ => measurableSet_le measurable_const (hm v)

/-- The resolvent and the field of the state of a run are measurable in the history. -/
private theorem gaussFrame_state_meas {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    (∀ x z, Measurable fun ω => (r.dat ω j).G x z) ∧
      ∀ x, Measurable fun ω => (r.dat ω j).ν x := by
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hB : r.BaseOK := hR.2.1
  obtain ⟨-, hν, hGm⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hZ : Measurable fun ω => (r.st ω j).2 :=
    (run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ _ => 0) j hR measurable_const).1.mono
      (gridPast_le _) le_rfl
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_le _) le_rfl).subtype_mk
  have hq : Measurable fun ω =>
      ((⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
        ((r.st ω j).2, r.t j)) := hH.prodMk (hZ.prodMk measurable_const)
  have h1 : Measurable fun ω => stateG' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) := by
    have h := Measurable.comp hGm hq
    exact h
  have h2 : Measurable fun ω => rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) := by
    have h := Measurable.comp hν hq
    exact h
  exact ⟨fun x z => measurable_pi_iff.mp (measurable_pi_iff.mp h1 x) z,
    fun x => measurable_pi_iff.mp h2 x⟩

/-- At a node where the run is alive and in the guard the Gram matrix of `RG` is real. -/
private theorem gaussFrame_node_gram {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) {τ : GridSpace (Site l) n Ωs → ℕ}
    (halive : r.AliveBefore τ) {j : ℕ} {ω : GridSpace (Site l) n Ωs} (hω : j < τ ω)
    (x z : Site l) :
    (((Rmat (r.dat ω j) * (r.dat ω j).G)ᴴ * (Rmat (r.dat ω j) * (r.dat ω j).G)) x z).im =
      0 := by
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hB : r.BaseOK := hR.2.1
  have hdom : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := (halive ω j hω).2.1
  obtain ⟨hm, hβ, hroot, hGeq, -⟩ :=
    dynGenR_state (r.H0 ω) r.E r.γ (r.st ω j).2 (r.t j) (hB.2 ω) hγ hdom
  have h := gaussFrame_gram (H := respHam' (r.H0 ω) (r.st ω j).2) (E := r.E)
    (d := r.dat ω j) ⟨dynGenR_ham (r.H0 ω) (hB.2 ω) _, hm, hβ, hroot, hGeq⟩ x z
  rw [h, Complex.ofReal_im]

/-- The cap event of a run is measurable. -/
private theorem gaussFrame_cap_meas {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (jT : ℕ) (θ c : ℝ) :
    MeasurableSet {ω | CapOn r ω jT θ c} := by
  have h : {ω | CapOn r ω jT θ c} = ⋂ j, ⋂ (_ : j ≤ jT), ⋂ (_ : θ * r.t jT ≤ r.t j),
      ⋂ x, ⋂ x', ⋂ z, {ω | max 2 (max (‖(r.dat ω j).ν x‖ + 1 / ((r.dat ω j).ν x).im)
        ‖(r.dat ω j).G x' z‖) ≤ Real.exp c} := by
    ext ω
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun x => MeasurableSet.iInter fun x' =>
      MeasurableSet.iInter fun z => measurableSet_le ?_ measurable_const
  obtain ⟨hG, hν⟩ := gaussFrame_state_meas hR j
  exact measurable_const.max (((hν x).norm.add
    (measurable_const.div (Complex.measurable_im.comp (hν x)))).max (hG x' z).norm)

/-- `RGU` not small at a node is a measurable condition on the history and a measurable
parameter of the frame. -/
private theorem gaussFrame_small_meas {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (jT : ℕ) {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    {U : GridSpace (Site l) n Ωs × Y → Matrix (Site l) (Fin d) ℝ} (hU : Measurable U) (ε : ℝ) :
    MeasurableSet {p : GridSpace (Site l) n Ωs × Y |
      ¬ FrameSmall (r.dat p.1 jT) (U p) ε} := by
  obtain ⟨hG, hν⟩ := gaussFrame_state_meas hR jT
  have h : {p : GridSpace (Site l) n Ωs × Y | ¬ FrameSmall (r.dat p.1 jT) (U p) ε} =
      {p | ∀ v ∈ {v : Fin d → ℝ | ∑ i, v i ^ 2 = 1}, ε ^ 2 <
        l2sq ((Rmat (r.dat p.1 jT) * (r.dat p.1 jT).G) *ᵥ realVec (U p *ᵥ v))} := by
    ext p
    simp only [FrameSmall, not_exists, not_and, not_le]
    rfl
  rw [h]
  have hK : IsCompact {v : Fin d → ℝ | ∑ i, v i ^ 2 = 1} := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (isClosed_eq (by fun_prop) continuous_const) fun v hv i _ => ?_
    have h : v i ^ 2 ≤ 1 := hv ▸ Finset.single_le_sum (f := fun i => v i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h)
  refine gaussFrame_measurable_forall _ (fun v => ?_) (fun p => ?_) hK _
  · have hRG : ∀ a b, Measurable fun p : GridSpace (Site l) n Ωs × Y =>
        (Rmat (r.dat p.1 jT) * (r.dat p.1 jT).G) a b := by
      intro a b
      simp only [Rmat, diagonal_mul]
      refine Measurable.mul ?_ ((hG a b).comp measurable_fst)
      refine Complex.measurable_ofReal.comp (Measurable.sqrt ?_)
      exact (measurable_const (a := remVar r.γ (r.t jT))).mul
        (Complex.measurable_im.comp ((hν a).comp measurable_fst))
    have hUe : ∀ a i, Measurable fun p => U p a i := fun a i =>
      measurable_pi_iff.mp (measurable_pi_iff.mp hU a) i
    have hv : ∀ b, Measurable fun p => realVec (U p *ᵥ v) b := fun b => by
      refine Complex.measurable_ofReal.comp ?_
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum _ fun i _ => (hUe b i).mul_const (v i)
    refine Finset.measurable_sum _ fun a _ => (Measurable.norm ?_).pow_const 2
    exact Finset.measurable_sum _ fun b _ => (hRG a b).mul (hv b)
  · simp only [l2sq, realVec, mulVec, dotProduct]
    fun_prop

/-- Integration of a random test object (§30.1): if every fixed test object is bad with measure at
most `δ`, and at each point of `E` at least half of the test objects are bad, then `μ E ≤ 2δ`. -/
private theorem gaussFrame_fubini {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν] {B : Set (α × β)}
    (hB : MeasurableSet B) {δ : ENNReal} (hsec : ∀ z, μ ((fun ω => (ω, z)) ⁻¹' B) ≤ δ)
    {E : Set α} (hE : ∀ ω ∈ E, 2⁻¹ ≤ ν (Prod.mk ω ⁻¹' B)) : μ E ≤ 2 * δ := by
  have hint : (μ.prod ν) B ≤ δ := by
    rw [Measure.prod_apply_symm hB]
    refine (lintegral_mono hsec).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := ν) hB) 2⁻¹
  rw [← Measure.prod_apply hB] at hmarkov
  have hsub : E ⊆ {ω | 2⁻¹ ≤ ν (Prod.mk ω ⁻¹' B)} := hE
  have h : 2⁻¹ * μ E ≤ δ :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hint)
  have h2 := mul_le_mul_right h 2
  rwa [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at h2

/-- From prescribed frames to the patch, §30.1. -/
theorem frame_transfer (hG : GaussFrameStmt) : FrameTransferStmt := by
  intro l _ n Ωs _ P _ r gp aH Ng N0 AF D τ j' jT d A S θ c ε N δ' hR _ _ hτ halive _ hA hS hd hε
    hAS hframe
  classical
  have : IsProbabilityMeasure (stdGauss (Site l × Fin d)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  -- one test frame for each patch
  have hchoice : ∀ Sg : Finset (Site l),
      ∃ U : (Site l × Fin d → ℝ) → Matrix (Site l) (Fin d) ℝ, Measurable U ∧
        (d ≤ Sg.card → (∀ z, IsFrame (U z) Sg) ∧
          ∀ (M : Matrix (Site l) (Site l) ℂ) (ε : ℝ), (∀ x z, ((Mᴴ * M) x z).im = 0) → 0 ≤ ε →
            8 * Real.sqrt Sg.card * (d : ℝ) ^ 2 * ε <
              (Matrix.toEuclideanLin (M * projOn Sg)).singularValues (d - 1) →
            1 / 2 ≤ (stdGauss (Site l × Fin d)).real {z | ∀ v : Fin d → ℝ, ∑ i, v i ^ 2 = 1 →
              ε ^ 2 < l2sq (M *ᵥ realVec (U z *ᵥ v))}) := by
    intro Sg
    by_cases h : d ≤ Sg.card
    · obtain ⟨U, h1, h2, h3⟩ := hG l Sg d hd h
      exact ⟨U, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨fun _ => 0, measurable_const, fun h' => absurd h' h⟩
  choose U hUm hU using hchoice
  let : MeasurableSpace (Finset (Site l)) := ⊤
  have hSm : Measurable[gridPast (r.k₀ + j')] S := by
    let : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j')
    exact measurable_to_countable' fun Sg => hS Sg
  have hτm : MeasurableSet {ω | jT < τ ω} := by
    have h : {ω | jT < τ ω} = {ω | τ ω ≤ jT}ᶜ := by
      ext ω
      exact (not_le (a := τ ω) (b := jT)).symm
    rw [h]
    exact (gridPast_le _ _ (hτ.1 jT)).compl
  -- the bad set in the product of the grid space and the test matrices
  set Bad : Set (GridSpace (Site l) n Ωs × (Site l × Fin d → ℝ)) :=
    {p | p.1 ∈ A ∧ jT < τ p.1 ∧ CapOn r p.1 jT θ c ∧
      ¬ FrameSmall (r.dat p.1 jT) (U (S p.1) p.2) ε} with hBad
  have hUjoint : Measurable fun p : GridSpace (Site l) n Ωs × (Site l × Fin d → ℝ) =>
      U (S p.1) p.2 := by
    have h1 : Measurable fun q : Finset (Site l) × (Site l × Fin d → ℝ) => U q.1 q.2 :=
      measurable_from_prod_countable_right hUm
    exact h1.comp (((hSm.mono (gridPast_le _) le_rfl).comp measurable_fst).prodMk measurable_snd)
  have hBadm : MeasurableSet Bad :=
    (measurable_fst (gridPast_le _ _ hA)).inter ((measurable_fst hτm).inter
      ((measurable_fst (gaussFrame_cap_meas hR jT θ c)).inter
        (gaussFrame_small_meas hR jT hUjoint ε)))
  -- every test matrix is bad with probability at most `δ'`
  have hsec : ∀ z, gridMeasure P ((fun ω => (ω, z)) ⁻¹' Bad) ≤ δ' := by
    intro z
    have hUz : Measurable[gridPast (r.k₀ + j')] fun ω => U (S ω) z :=
      (measurable_from_top (f := fun Sg => U Sg z)).comp hSm
    exact hframe (fun ω => U (S ω) z) hUz fun ω hω => (hU (S ω) (hAS ω hω).1).1 z
  -- on the bad event of the patch half of the test matrices are bad
  refine gaussFrame_fubini _ (stdGauss (Site l × Fin d)) hBadm hsec ?_
  rintro ω ⟨hω, hτω, hcω, hs⟩
  have hle : 8 * Real.sqrt (S ω).card * (d : ℝ) ^ 2 * ε ≤
      8 * Real.sqrt N * (d : ℝ) ^ 2 * ε := by
    have := Real.sqrt_le_sqrt (hAS ω hω).2
    gcongr
  have h := (hU (S ω) (hAS ω hω).1).2 (Rmat (r.dat ω jT) * (r.dat ω jT).G) ε
    (gaussFrame_node_gram hR halive hτω) hε (lt_of_le_of_lt hle (not_le.mp hs))
  have hset : Prod.mk ω ⁻¹' Bad = {z | ∀ v : Fin d → ℝ, ∑ i, v i ^ 2 = 1 → ε ^ 2 <
      l2sq ((Rmat (r.dat ω jT) * (r.dat ω jT).G) *ᵥ realVec (U (S ω) z *ᵥ v))} := by
    ext z
    change (ω ∈ A ∧ jT < τ ω ∧ CapOn r ω jT θ c ∧
      ¬ FrameSmall (r.dat ω jT) (U (S ω) z) ε) ↔ _
    simp only [hω, hτω, hcω, true_and, FrameSmall, not_exists, not_and, not_le]
    rfl
  rw [hset, ← ofReal_measureReal,
    show (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  exact ENNReal.ofReal_le_ofReal h

end Anderson2D.Resp
