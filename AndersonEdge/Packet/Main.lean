module

public import AndersonEdge.Packet.Adaptive
public import AndersonEdge.Packet.Solve

/-!
# The law of the packet

The joint density (45.1) [eq:P41] with the form bounds and the compact witness (45.2) [eq:P42], and
their persistence under a small independent rotation, §45.1 [sub:packet-1].

The law is also stated for `|d| ≤ d₀` and `log M ≤ Λ u`, `Λ` free, the source of the late tile of
§66.1 [ss:growing:1].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Packet

/-! ### Linear images of a standard Gaussian vector -/

/-- The standard Gaussian law is a probability measure. -/
private lemma main_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The second moment of a linear functional of the standard Gaussian vector. -/
private lemma main_second {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Integrable (fun U : ι → ℝ => (∑ i, a i * U i) ^ 2) (stdGauss ι) ∧
      ∫ U, (∑ i, a i * U i) ^ 2 ∂stdGauss ι = ∑ i, a i ^ 2 := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := main_prob ι
  have hmp : ∀ i, MeasurePreserving (fun U : ι → ℝ => U i) (stdGauss ι)
      (ProbabilityTheory.gaussianReal 0 1) := fun i =>
    measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) i
  have hL : ∀ i, MemLp (fun x : ℝ => a i * x) 2 (ProbabilityTheory.gaussianReal 0 1) := fun i =>
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul (a i)
  have hS : MemLp (fun U : ι → ℝ => ∑ i, a i * U i) 2 (stdGauss ι) :=
    memLp_finsetSum _ fun i _ => (hL i).comp_measurePreserving (hmp i)
  have hmean : ∫ U, ∑ i, a i * U i ∂stdGauss ι = 0 := by
    have hi : ∀ i, Integrable (fun U : ι → ℝ => a i * U i) (stdGauss ι) := fun i =>
      ((hL i).comp_measurePreserving (hmp i)).integrable one_le_two
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have h2 : ∫ U : ι → ℝ, U i ∂stdGauss ι = ∫ x, x ∂ProbabilityTheory.gaussianReal 0 1 := by
      rw [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable (by fun_prop)]
    rw [h2, ProbabilityTheory.integral_id_gaussianReal, mul_zero]
  refine ⟨hS.integrable_sq, ?_⟩
  have hvar : ProbabilityTheory.variance (∑ i, fun U : ι → ℝ => a i * U i) (stdGauss ι) =
      ∑ i, ProbabilityTheory.variance (fun x : ℝ => a i * x)
        (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.variance_sum_pi hL
  have e : (∑ i, fun U : ι → ℝ => a i * U i) = fun U => ∑ i, a i * U i := by
    funext U
    rw [Finset.sum_apply]
  rw [e, ProbabilityTheory.variance_of_integral_eq_zero hS.aestronglyMeasurable.aemeasurable
    hmean] at hvar
  rw [hvar]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ProbabilityTheory.variance_const_mul]
  have := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
  rw [show (fun x : ℝ => x) = id from rfl, this, NNReal.coe_one, mul_one]

/-- The Euclidean norm of a linear image of a standard Gaussian vector exceeds
`(1 + √(2p))` times the Hilbert–Schmidt norm with probability at most `e^{-p}`. -/
private lemma main_hs {ι κ : Type*} [Fintype ι] [Fintype κ] (w : κ → ι → ℝ) {ℓ p : ℝ}
    (hℓ : 0 < ℓ) (hw : ∑ q, ∑ i, w q i ^ 2 ≤ ℓ ^ 2) (hp : 0 ≤ p) :
    stdGauss ι {U | ℓ * (1 + Real.sqrt (2 * p)) < Real.sqrt (∑ q, (∑ i, w q i * U i) ^ 2)} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  have : IsProbabilityMeasure (stdGauss ι) := main_prob ι
  set V : (ι → ℝ) → EuclideanSpace ℝ κ := fun U => WithLp.toLp 2 fun q => ∑ i, w q i * U i with hV
  set φ : (ι → ℝ) → ℝ := fun U => Real.sqrt (∑ q, (∑ i, w q i * U i) ^ 2) with hφ
  have hnorm : ∀ U, φ U = ‖V U‖ := by
    intro U
    rw [EuclideanSpace.norm_eq]
    simp only [hφ, hV, Real.norm_eq_abs, sq_abs]
  have hsub : ∀ X Y, V X - V Y = V (X - Y) := by
    intro X Y
    ext q
    simp only [hV, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, PiLp.sub_apply]
  have hbd : ∀ U, φ U ≤ ℓ * Real.sqrt (∑ i, U i ^ 2) := by
    intro U
    rw [← Real.sqrt_sq hℓ.le, ← Real.sqrt_mul (sq_nonneg ℓ)]
    refine Real.sqrt_le_sqrt ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hlip : ∀ X Y, |φ X - φ Y| ≤ ℓ * Real.sqrt (∑ i, (X i - Y i) ^ 2) := by
    intro X Y
    rw [hnorm, hnorm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [hsub, ← hnorm]
    exact hbd (X - Y)
  set s := Real.sqrt (2 * p) with hs
  have hss : s * s = 2 * p := Real.mul_self_sqrt (by linarith)
  obtain ⟨hint, hexp, hmgf⟩ := gauss_conc φ ℓ (s / ℓ) hℓ.le hlip
  set a := ∫ U, φ U ∂stdGauss ι with ha
  have hmean : a ≤ ℓ := by
    have hsq : ∀ U, φ U ^ 2 = ∑ q, (∑ i, w q i * U i) ^ 2 := fun U =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hI2 : Integrable (fun U => φ U ^ 2) (stdGauss ι) := by
      simp only [hsq]
      exact integrable_finsetSum _ fun q _ => (main_second (w q)).1
    have hE2 : ∫ U, φ U ^ 2 ∂stdGauss ι ≤ ℓ ^ 2 := by
      simp only [hsq]
      rw [integral_finsetSum _ fun q _ => (main_second (w q)).1]
      simpa only [(main_second _).2] using hw
    have h1 : ∫ U, 2 * ℓ * φ U ∂stdGauss ι ≤ ∫ U, (φ U ^ 2 + ℓ ^ 2) ∂stdGauss ι :=
      integral_mono (hint.const_mul _) (hI2.add (integrable_const _)) fun U => by
        have := sq_nonneg (φ U - ℓ)
        simp only
        nlinarith
    rw [integral_const_mul, integral_add hI2 (integrable_const _), integral_const, probReal_univ,
      one_smul, ← ha] at h1
    nlinarith
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := stdGauss ι)
    (f := fun U => Real.exp (s / ℓ * (φ U - a)))
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp (Real.exp (2 * p))
  have h2 : (s / ℓ) ^ 2 * ℓ ^ 2 / 2 = p := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity), sq, hss]
    ring
  have h3 := h1.trans hmgf
  rw [h2, show Real.exp p = Real.exp (2 * p) * Real.exp (-p) by
    rw [← Real.exp_add]; congr 1; ring] at h3
  have h4 := le_of_mul_le_mul_left h3 (Real.exp_pos _)
  refine (measure_mono fun U hU => ?_).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h4)
  refine Real.exp_le_exp.2 ?_
  have h5 : ℓ * (1 + s) < φ U := hU
  have h6 : ℓ * s ≤ φ U - a := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hℓ, ← hss]
  have := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (2 * p))
  rw [← hs] at this
  linarith

/-- The tail of one coordinate. -/
private lemma main_coord {ι : Type*} [Fintype ι] (i : ι) {p : ℝ} (hp : 0 ≤ p) :
    stdGauss ι {U | 1 + Real.sqrt (2 * p) < |U i|} ≤ ENNReal.ofReal (Real.exp (-p)) := by
  classical
  have h := main_hs (fun (_ : Unit) (j : ι) => if j = i then (1 : ℝ) else 0) one_pos
    (by simp) hp
  simpa [Real.sqrt_sq_eq_abs] using h

/-! ### The Hilbert–Schmidt norm of the noise -/

/-- An orthonormal basis for the `H¹` norm. -/
private lemma main_basis {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) :
    ∃ (m : ℕ) (e : Fin m → Site N → ℝ),
      (∀ c : Fin m → ℝ, latH1 h (fun x => ∑ k, c k * e k x) = ∑ k, c k ^ 2) ∧
      ∀ f : Site N → ℝ, ∃ c : Fin m → ℝ, f = fun x => ∑ k, c k * e k x := by
  set T : (Site N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Site N × Fin 3) :=
    { toFun := fun f => WithLp.toLp 2 fun q =>
        ![h * f q.1, f (q.1 + (1, 0)) - f q.1, f (q.1 + (0, 1)) - f q.1] q.2
      map_add' := by
        intro f g
        ext ⟨x, i⟩
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro r f
        ext ⟨x, i⟩
        fin_cases i <;> simp <;> ring } with hT
  have hnorm : ∀ f, ‖T f‖ ^ 2 = latH1 h f := by
    intro f
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, latH1, latMass, latGrad,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hT, Fin.sum_univ_three]
    ring
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext x
    have h1 := congrFun (congrArg WithLp.ofLp hf) (x, 0)
    simpa [hT, hh.ne'] using h1
  set b := stdOrthonormalBasis ℝ (LinearMap.range T) with hb
  have hpre : ∀ k, ∃ f, T f = (b k : EuclideanSpace ℝ (Site N × Fin 3)) := fun k => (b k).property
  choose e he using hpre
  have hsum : ∀ c : Fin (Module.finrank ℝ (LinearMap.range T)) → ℝ,
      T (fun x => ∑ k, c k * e k x) =
        ((∑ k, c k • b k : LinearMap.range T) : EuclideanSpace ℝ (Site N × Fin 3)) := by
    intro c
    have h1 : (fun x => ∑ k, c k * e k x) = ∑ k, c k • e k := by
      funext x
      simp
    rw [h1, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, he, Submodule.coe_smul]
  refine ⟨_, e, fun c => ?_, fun f => ?_⟩
  · rw [← hnorm, hsum, Submodule.norm_coe, ← real_inner_self_eq_norm_sq,
      b.orthonormal.inner_sum c c Finset.univ]
    exact Finset.sum_congr rfl fun k _ => by simp [sq]
  · refine ⟨fun k => inner ℝ (b k) ⟨T f, LinearMap.mem_range_self T f⟩, hinj ?_⟩
    rw [hsum, b.sum_repr']

/-- The scales of §45.1 [sub:packet-1] for a distance of either sign, as §66.1 [ss:growing:1] uses
them: the mesh and the side of the core in terms of `u`. -/
private lemma main_frame {M d : ℝ} (hM : 1 ≤ M) (hd' : d ≤ 1 / 5) (hu : 1 ≤ edgeU M (4 - d)) :
    0 < packH M d ∧ packH M d ≤ 1 ∧ 1 ≤ packH M d * coreSide M ∧
      packH M d * coreSide M ≤ 18 * Real.sqrt (edgeU M (4 - d)) ∧
      packH M d ^ 2 = edgeU M (4 - d) / M := by
  obtain ⟨hR, -, h18⟩ := Annular.core_range' hM hd' hu
  exact ⟨hR.h_pos, hR.h_le.trans (by norm_num), hR.side, h18,
    Real.sq_sqrt (div_nonneg (zero_le_one.trans hu) (zero_le_one.trans hM))⟩

/-- The scales of §45.1: the mesh, the side and the logarithms in terms of `u`. -/
private lemma main_scale {M d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d) (hd' : d ≤ 1 / 5)
    (hu : 1 ≤ edgeU M (4 - d)) :
    0 < packH M d ∧ packH M d ≤ 1 ∧ 1 ≤ packH M d * coreSide M ∧
      packH M d * coreSide M ≤ 18 * Real.sqrt (edgeU M (4 - d)) ∧
      packH M d ^ 2 = edgeU M (4 - d) / M ∧ Real.log M ≤ 13 * edgeU M (4 - d) ∧
      d / packH M d ^ 2 ≤ 1 := by
  obtain ⟨hh, hh1, hside, h18, hsq⟩ := main_frame hM hd' hu
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < edgeU M (4 - d) := by linarith
  have hue : edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) := by
    rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
  have hl := Real.log_nonneg hM
  have hpi := Real.pi_pos
  refine ⟨hh, hh1, hside, h18, hsq, ?_, ?_⟩
  · have h1 : Real.log M / (4 * Real.pi) ≤ edgeU M (4 - d) := by
      rw [hue]
      linarith [mul_nonneg hM0.le hd]
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
    have := mul_le_mul_of_nonneg_left h2 hu0.le
    linarith
  · rw [hsq, div_div_eq_mul_div, div_le_one hu0]
    have : 0 ≤ Real.log M / (4 * Real.pi) := by positivity
    linarith [mul_comm d M]

/-- The kinetic form of an independent standard normal field on `D₀` is at most a power of `u`,
outside probability `e^{-D'u}` for each fixed `D'`, §45.5 [sub:packet-5]. -/
theorem noise_form_tail : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ D' : ℝ, ∃ C u₀ : ℝ, ∀ M d : ℝ, 1 ≤ M → 0 ≤ d →
    d ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    stdGauss (Site (coreSide M)) {U | ¬ ∀ f g : Site (coreSide M) → ℝ,
      |latPair (packH M d) f (fun x => U x / (packH M d * Real.sqrt (edgeU M (4 - d))) * g x)| ≤
        edgeU M (4 - d) ^ C *
          (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g))} ≤
      ENNReal.ofReal (Real.exp (-(D' * edgeU M (4 - d)))) := by
  obtain ⟨CL, hCL, HL⟩ := lat_sup_le
  refine ⟨1 / 5, by norm_num, fun D' => ?_⟩
  set D := max D' 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  refine ⟨2, max 1 ((756 * CL) ^ 2 * D), fun M d hM hd hd' hu => ?_⟩
  have hu1 : 1 ≤ edgeU M (4 - d) := (le_max_left _ _).trans hu
  have hu2 : (756 * CL) ^ 2 * D ≤ edgeU M (4 - d) := (le_max_right _ _).trans hu
  obtain ⟨hh, hh1, hside, h18, hsq, hlog, -⟩ := main_scale hM hd hd' hu1
  set u := edgeU M (4 - d) with hudef
  set h := packH M d with hhdef
  have hu0 : 0 < u := by linarith
  have hM0 : 0 < M := by linarith
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  obtain ⟨m, e, he1, he2⟩ := main_basis (N := coreSide M) hh
  have hloginv : 1 + Real.log (1 / h) ≤ 14 * u := by
    have h1 : 1 / h ≤ M := by
      rw [div_le_iff₀ hh]
      have h2 : 1 ≤ M * h ^ 2 := by
        rw [hsq, mul_div_cancel₀ _ hM0.ne']
        exact hu1
      have h3 : M * h ^ 2 ≤ M * h := by
        refine mul_le_mul_of_nonneg_left ?_ hM0.le
        nlinarith
      linarith
    have := Real.log_le_log (by positivity) h1
    linarith
  have hS : ∀ x, ∑ k, e k x ^ 2 ≤ 14 * CL * u := by
    intro x
    have h1 := HL (coreSide M) h hh hh1 hside (fun y => ∑ k, e k x * e k y) x
    rw [he1] at h1
    simp only [← sq] at h1
    set S := ∑ k, e k x ^ 2 with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg (e k x)
    rcases hS0.eq_or_lt with h0 | h0
    · have : 0 ≤ 14 * CL * u := by positivity
      linarith
    · have h2 : S ≤ CL * (1 + Real.log (1 / h)) := by
        refine le_of_mul_le_mul_right ?_ h0
        rw [← sq]
        exact h1
      have := mul_le_mul_of_nonneg_left hloginv hCL.le
      linarith
  set c := h / Real.sqrt u with hc
  have hc0 : 0 < c := by positivity
  set ℓ := 252 * CL * u with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hcard : c ^ 2 * (coreSide M : ℝ) ^ 2 ≤ 324 := by
    rw [hc, div_pow, hsu2, div_mul_eq_mul_div, ← mul_pow, div_le_iff₀ hu0]
    refine (pow_le_pow_left₀ (by positivity) h18 2).trans (le_of_eq ?_)
    rw [mul_pow, hsu2]
    norm_num
  have hw : ∑ q : Fin m × Fin m, ∑ x, (c * (e q.1 x * e q.2 x)) ^ 2 ≤ ℓ ^ 2 := by
    rw [Finset.sum_comm]
    have h1 : ∀ x, ∑ q : Fin m × Fin m, (c * (e q.1 x * e q.2 x)) ^ 2 ≤
        c ^ 2 * (14 * CL * u) ^ 2 := by
      intro x
      have h2 : ∑ q : Fin m × Fin m, (c * (e q.1 x * e q.2 x)) ^ 2 =
          c ^ 2 * (∑ k, e k x ^ 2) ^ 2 := by
        rw [Fintype.sum_prod_type, sq (∑ k, e k x ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hS x) 2) (sq_nonneg _)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    have h3 := mul_le_mul_of_nonneg_right hcard (sq_nonneg (14 * CL * u))
    refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
    rw [hℓ]
    ring
  have hDu : 1 ≤ D * u := by nlinarith
  have hthr : ℓ * (1 + Real.sqrt (2 * (D * u))) ≤ u ^ 2 := by
    have h1 : 1 + Real.sqrt (2 * (D * u)) ≤ 3 * Real.sqrt (D * u) := by
      have h2 : 1 ≤ Real.sqrt (D * u) := Real.one_le_sqrt.2 hDu
      have h3 : Real.sqrt (2 * (D * u)) ≤ 2 * Real.sqrt (D * u) := by
        rw [Real.sqrt_mul zero_le_two]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
          (Real.sqrt_nonneg _)
      linarith
    have h4 : 756 * CL * Real.sqrt (D * u) ≤ u := by
      refine (abs_le_of_sq_le_sq' ?_ hu0.le).2
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc, sq u]
      exact mul_le_mul_of_nonneg_right hu2 hu0.le
    calc ℓ * (1 + Real.sqrt (2 * (D * u))) ≤ ℓ * (3 * Real.sqrt (D * u)) :=
          mul_le_mul_of_nonneg_left h1 hℓ0.le
      _ = u * (756 * CL * Real.sqrt (D * u)) := by rw [hℓ]; ring
      _ ≤ u * u := mul_le_mul_of_nonneg_left h4 hu0.le
      _ = u ^ 2 := (sq u).symm
  have htail := main_hs (fun (q : Fin m × Fin m) x => c * (e q.1 x * e q.2 x)) hℓ0 hw
    (by positivity : 0 ≤ D * u)
  refine (measure_mono fun U hU => ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0.le)))))
  by_contra hcon
  refine hU fun f g => ?_
  have hφ := (not_lt.1 hcon).trans hthr
  obtain ⟨a, rfl⟩ := he2 f
  obtain ⟨b, rfl⟩ := he2 g
  rw [he1, he1]
  have e1 : latPair h (fun x => ∑ k, a k * e k x)
      (fun x => U x / (h * Real.sqrt u) * ∑ k, b k * e k x) =
      ∑ q : Fin m × Fin m, a q.1 * b q.2 * ∑ x, c * (e q.1 x * e q.2 x) * U x := by
    have e2 : ∀ x, h ^ 2 * ((∑ k, a k * e k x) * (U x / (h * Real.sqrt u) * ∑ k, b k * e k x)) =
        ∑ q : Fin m × Fin m, a q.1 * b q.2 * (c * (e q.1 x * e q.2 x) * U x) := by
      intro x
      have e3 : h ^ 2 * ((∑ k, a k * e k x) * (U x / (h * Real.sqrt u) * ∑ k, b k * e k x)) =
          c * U x * ((∑ k, a k * e k x) * ∑ k, b k * e k x) := by
        rw [hc]
        field_simp
      rw [e3, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [latPair, Finset.mul_sum, Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  rw [e1, Real.rpow_ofNat]
  have h5 : ∑ q : Fin m × Fin m, (a q.1 * b q.2) ^ 2 = (∑ k, a k ^ 2) * ∑ k, b k ^ 2 := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_pow _ _ _
  have h6 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : Fin m × Fin m => a q.1 * b q.2)
    fun q => ∑ x, c * (e q.1 x * e q.2 x) * U x
  have h7 := Real.abs_le_sqrt h6
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), h5,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h7
  refine h7.trans ?_
  rw [mul_comm (u ^ 2)]
  exact mul_le_mul_of_nonneg_left hφ (by positivity)

/-! ### The rotated field -/

/-- The Cauchy–Schwarz inequality for the pairing. -/
private lemma main_pair_le {N : ℕ} [NeZero N] (h : ℝ) (f g : Site N → ℝ) :
    |latPair h f g| ≤ Real.sqrt (latMass h f) * Real.sqrt (latMass h g) := by
  rw [latPair, latMass, latMass, Real.sqrt_mul (sq_nonneg h), Real.sqrt_mul (sq_nonneg h),
    abs_mul, abs_of_nonneg (sq_nonneg h)]
  have h1 := Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans (le_of_eq ?_)
  have h2 := Real.mul_self_sqrt (sq_nonneg h)
  linear_combination (-(Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, g x ^ 2))) * h2

/-- The two parts of the `H¹` norm are nonnegative. -/
private lemma main_parts {N : ℕ} [NeZero N] (h : ℝ) (f : Site N → ℝ) :
    0 ≤ latMass h f ∧ 0 ≤ latGrad f := by
  unfold latMass latGrad
  constructor <;> positivity

/-- The kinetic form is at most the product of the `H¹` norms. -/
private lemma main_lap_le {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) (f g : Site N → ℝ) :
    |latPair h f (latLap h g)| ≤ Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g) := by
  have h1 : (latPair h f (latLap h g)) ^ 2 ≤ latGrad f * latGrad g := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Site N × Fin 2))
      (fun q => ![f (q.1 + (1, 0)) - f q.1, f (q.1 + (0, 1)) - f q.1] q.2)
      fun q => ![g (q.1 + (1, 0)) - g q.1, g (q.1 + (0, 1)) - g q.1] q.2
    simp only [Fintype.sum_prod_type (α₁ := Site N), Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h2
    rw [latPair_latLap hh]
    exact h2
  have h3 := Real.abs_le_sqrt h1
  rw [Real.sqrt_mul (main_parts h f).2] at h3
  refine h3.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))
  · exact le_add_of_nonneg_left (main_parts h f).1
  · exact le_add_of_nonneg_left (main_parts h g).1

/-- The form of the rotated field: the change is the sum of a multiple of the potential of `X`
and a multiple of the noise of `U`, §45.5 [sub:packet-5]. -/
private lemma main_rot_pair {N : ℕ} [NeZero N] (M d r : ℝ) (X U f g : Site N → ℝ) :
    latPair (packH M d) f (packOp M d (rotField r X U) g) =
      latPair (packH M d) f (packOp M d X g) +
        (1 - Real.exp (-r)) * (latPair (packH M d) f (latLap (packH M d) g) -
          d / packH M d ^ 2 * latPair (packH M d) f g -
          latPair (packH M d) f (packOp M d X g)) -
        Real.sqrt (1 - Real.exp (-(2 * r))) * latPair (packH M d) f
          (fun x => U x / (packH M d * Real.sqrt (edgeU M (4 - d))) * g x) := by
  simp only [latPair, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold packOp rotField
  ring

/-- The change of the form under the rotation, relative to the `H¹` norms. -/
private lemma main_rot_le {M d r K : ℝ} {N : ℕ} [NeZero N] {X U : Site N → ℝ}
    (hh : 0 < packH M d) (hd : 0 ≤ d) (hdh : d / packH M d ^ 2 ≤ 1) (hr : 0 ≤ r)
    (hX : FormOK (3 / 4) (edgeU M (4 - d) ^ 6 / 2) M d X)
    (hU : ∀ f g : Site N → ℝ,
      |latPair (packH M d) f (fun x => U x / (packH M d * Real.sqrt (edgeU M (4 - d))) * g x)| ≤
        K * (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g)))
    {f g : Site N → ℝ} (hf : SuppIn (innerSq M d 0) f) (hg : SuppIn (innerSq M d 0) g) :
    |latPair (packH M d) f (packOp M d (rotField r X U) g) -
        latPair (packH M d) f (packOp M d X g)| ≤
      ((1 - Real.exp (-r)) * (2 + edgeU M (4 - d) ^ 6 / 2) +
        Real.sqrt (1 - Real.exp (-(2 * r))) * K) *
        (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g)) := by
  set h := packH M d with hhdef
  set n := Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g) with hn
  have hn0 : 0 ≤ n := by positivity
  have h1 := main_lap_le hh.ne' f g
  have h2 : |latPair h f g| ≤ n := (main_pair_le h f g).trans
    (mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_right (main_parts h f).2))
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (main_parts h g).2)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  have h3 := (hX f g hf hg).2
  have h4 := hU f g
  have hdh0 : 0 ≤ d / h ^ 2 := by positivity
  have h5 : |d / h ^ 2 * latPair h f g| ≤ n := by
    rw [abs_mul, abs_of_nonneg hdh0]
    exact (mul_le_mul hdh h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul n)
  have h6 : |latPair h f (latLap h g) - d / h ^ 2 * latPair h f g - latPair h f (packOp M d X g)| ≤
      (2 + edgeU M (4 - d) ^ 6 / 2) * n := by
    refine (abs_sub _ _).trans ?_
    have := abs_sub (latPair h f (latLap h g)) (d / h ^ 2 * latPair h f g)
    linarith
  have h7 : 0 ≤ 1 - Real.exp (-r) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hr)
    linarith
  rw [main_rot_pair, ← hhdef, add_sub_assoc, add_sub_cancel_left]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h7, abs_of_nonneg (Real.sqrt_nonneg _), add_mul, mul_assoc,
    mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h6 h7)
    (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))

/-- The exponents of the rotation: `e^{-u^{0.4}/2}` absorbs every power of `u` and
`e^{(c/2) u^{0.005}}`. -/
private lemma main_small {c : ℝ} (hc : 0 < c) (C : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    Real.sqrt 2 * Real.exp (-u ^ (0.4 : ℝ) / 2) * (2 + u ^ 6 / 2 + u ^ C) * u ^ 6 ≤
      (1 - Real.exp (-(c / 2))) * Real.exp (-(c / 2 * u ^ (0.005 : ℝ))) / 4 := by
  set A : ℝ := |C| + 12 with hA
  have hη : 0 < 1 - Real.exp (-(c / 2)) := by
    have : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h1 : Filter.Tendsto (fun u : ℝ => (u ^ (0.4 : ℝ)) ^ (A / 0.4) *
      Real.exp (-(1 / 4) * u ^ (0.4 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A / 0.4) (1 / 4) (by norm_num)).comp
      (tendsto_rpow_atTop (by norm_num))
  have h2 : ∀ᶠ u : ℝ in Filter.atTop, c / 2 * u ^ (0.005 : ℝ) ≤ u ^ (0.4 : ℝ) / 4 := by
    have h3 : Filter.Tendsto (fun u : ℝ => u ^ (0.395 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [h3.eventually_ge_atTop (2 * c), Filter.eventually_gt_atTop 0] with u hu hu0
    have e : u ^ (0.4 : ℝ) = u ^ (0.395 : ℝ) * u ^ (0.005 : ℝ) := by
      rw [← Real.rpow_add hu0]
      norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hu0.le 0.005)
    linarith
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1 (h2.and
    (h1.eventually (gt_mem_nhds (by positivity : 0 < (1 - Real.exp (-(c / 2))) / 32))))
  refine ⟨max 1 u₁, le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨h4, h5⟩ := H u ((le_max_right _ _).trans hu)
  rw [← Real.rpow_mul hu0.le, mul_div_cancel₀ _ (by norm_num : (0.4 : ℝ) ≠ 0)] at h5
  have h6 : (2 + u ^ 6 / 2 + u ^ C) * u ^ 6 ≤ 4 * u ^ A := by
    have e : u ^ A = u ^ (|C| + 6) * u ^ 6 := by
      rw [← Real.rpow_natCast u 6, ← Real.rpow_add hu0, hA]
      congr 1
      push_cast
      ring
    have a1 : (1 : ℝ) ≤ u ^ (|C| + 6) := Real.one_le_rpow hu1 (by positivity)
    have a2 : u ^ 6 ≤ u ^ (|C| + 6) := by
      rw [← Real.rpow_natCast u 6]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith [abs_nonneg C])
    have a3 : u ^ C ≤ u ^ (|C| + 6) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [le_abs_self C])
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h7 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h8 : Real.exp (-u ^ (0.4 : ℝ) / 2) ≤
      Real.exp (-(1 / 4) * u ^ (0.4 : ℝ)) * Real.exp (-(c / 2 * u ^ (0.005 : ℝ))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hA0 : 0 < u ^ A := Real.rpow_pos_of_pos hu0 _
  calc Real.sqrt 2 * Real.exp (-u ^ (0.4 : ℝ) / 2) * (2 + u ^ 6 / 2 + u ^ C) * u ^ 6
      = Real.sqrt 2 * Real.exp (-u ^ (0.4 : ℝ) / 2) * ((2 + u ^ 6 / 2 + u ^ C) * u ^ 6) := by ring
    _ ≤ 2 * (Real.exp (-(1 / 4) * u ^ (0.4 : ℝ)) * Real.exp (-(c / 2 * u ^ (0.005 : ℝ)))) *
          (4 * u ^ A) := by gcongr
    _ = 8 * (u ^ A * Real.exp (-(1 / 4) * u ^ (0.4 : ℝ))) *
          Real.exp (-(c / 2 * u ^ (0.005 : ℝ))) := by ring
    _ ≤ 8 * ((1 - Real.exp (-(c / 2))) / 32) * Real.exp (-(c / 2 * u ^ (0.005 : ℝ))) := by
        gcongr
    _ = _ := by ring

/-- The last assertion of §45.1 [sub:packet-1]: after the independent rotation by
`r = e^{-u^{0.4}}` the form bounds and the witness hold with the residual in `H⁻¹(D₀)`, outside
probability `e^{-D'u}` in the new normal, for every field that has them before. -/
theorem packet_rotated : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ c D' : ℝ, 0 < c → ∃ u₀ : ℝ, ∀ M d : ℝ, 1 ≤ M →
    0 ≤ d → d ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    let u := edgeU M (4 - d)
    ∀ X ψ : Site (coreSide M) → ℝ, FormOK (3 / 4) (u ^ 6 / 2) M d X →
      IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d X ψ →
    stdGauss (Site (coreSide M)) {U |
      let X' := rotField (Real.exp (-u ^ (0.4 : ℝ))) X U
      ¬ (FormOK (1 / 2) (u ^ 6) M d X' ∧
        IsDualWitness (Real.exp (-(c / 2 * u ^ (0.005 : ℝ)))) M d X' ψ)} ≤
      ENNReal.ofReal (Real.exp (-(D' * u))) := by
  obtain ⟨d₁, hd₁, HN⟩ := noise_form_tail
  refine ⟨min d₁ (1 / 5), lt_min hd₁ (by norm_num), fun c D' hc => ?_⟩
  obtain ⟨C, u₁, HN⟩ := HN D'
  obtain ⟨u₂, hu₂, HS⟩ := main_small hc C
  refine ⟨max u₁ u₂, fun M d hM hd hd' hu => ?_⟩
  intro u X ψ hX hψ
  refine (measure_mono fun U hU => ?_).trans
    (HN M d hM hd (hd'.trans (min_le_left _ _)) ((le_max_left _ _).trans hu))
  intro hnoise
  refine hU ?_
  have hsmall := HS u ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := hu₂.trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  obtain ⟨hh, -, -, -, -, -, hdh⟩ := main_scale hM hd (hd'.trans (min_le_right _ _)) hu1
  set r := Real.exp (-u ^ (0.4 : ℝ)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hX' := fun (f g : Site (coreSide M) → ℝ) (hf : SuppIn (innerSq M d 0) f)
    (hg : SuppIn (innerSq M d 0) g) => main_rot_le hh hd hdh hr0.le hX hnoise hf hg
  set κ := (1 - Real.exp (-r)) * (2 + u ^ 6 / 2) +
    Real.sqrt (1 - Real.exp (-(2 * r))) * u ^ C with hκ
  set t' := Real.exp (-(c / 2 * u ^ (0.005 : ℝ))) with ht'
  have ht0 : 0 < t' := Real.exp_pos _
  have hp5 : 1 ≤ u ^ (0.005 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have ht1 : t' ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ c / 2 * u ^ (0.005 : ℝ) := by positivity
    linarith)
  have hκle : κ ≤ Real.sqrt 2 * Real.exp (-u ^ (0.4 : ℝ) / 2) * (2 + u ^ 6 / 2 + u ^ C) := by
    have hq : Real.sqrt 2 * Real.exp (-u ^ (0.4 : ℝ) / 2) = Real.sqrt (2 * r) := by
      rw [Real.sqrt_mul zero_le_two, hr, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
      congr 2
      ring
    have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Real.rpow_nonneg hu0.le 0.4
      linarith)
    have a1 : 1 - Real.exp (-r) ≤ Real.sqrt (2 * r) := by
      have h1 := Real.add_one_le_exp (-r)
      have h2 : r ≤ Real.sqrt (2 * r) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    have a2 : Real.sqrt (1 - Real.exp (-(2 * r))) ≤ Real.sqrt (2 * r) :=
      Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-(2 * r))])
    have hC0 : 0 < u ^ C := Real.rpow_pos_of_pos hu0 _
    rw [hq, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right a1 (by positivity))
      (mul_le_mul_of_nonneg_right a2 hC0.le)
  have hκ6 : κ * u ^ 6 ≤ (1 - Real.exp (-(c / 2))) * t' / 4 :=
    (mul_le_mul_of_nonneg_right hκle (by positivity)).trans hsmall
  have hη0 : 0 < 1 - Real.exp (-(c / 2)) := by
    have : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hη1 : 1 - Real.exp (-(c / 2)) ≤ 1 := by linarith [Real.exp_pos (-(c / 2))]
  have hu6 : 1 ≤ u ^ 6 := one_le_pow₀ hu1
  have hκ0 : 0 ≤ κ := by
    have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 0 ≤ u ^ C := Real.rpow_nonneg hu0.le _
    have h3 : 0 ≤ 1 - Real.exp (-r) := by linarith
    positivity
  have hκ4 : κ ≤ 1 / 4 := by
    have h1 : κ ≤ κ * u ^ 6 := le_mul_of_one_le_right hκ0 hu6
    have h2 : (1 - Real.exp (-(c / 2))) * t' ≤ 1 := 
      (mul_le_mul hη1 ht1 ht0.le zero_le_one).trans_eq (one_mul 1)
    linarith
  obtain ⟨w1, w2, w3, w4⟩ := hψ
  have hψ0 : SuppIn (innerSq M d 0) ψ := by
    intro x hx
    refine w1 x fun hx1 => hx ?_
    exact ⟨hx1.1.trans (by linarith), hx1.2.trans (by linarith)⟩
  refine ⟨fun f g hf hg => ⟨?_, ?_⟩, w1, w2, w3, fun f hf => ?_⟩
  · have h1 := (hX f f hf hf).1
    have h2 := (abs_le.1 (hX' f f hf hf)).1
    obtain ⟨m0, g0⟩ := main_parts (packH M d) f
    rw [Real.mul_self_sqrt (show 0 ≤ latH1 (packH M d) f from add_nonneg m0 g0), latH1] at h2
    have h3 := mul_le_mul_of_nonneg_right hκ4 (add_nonneg m0 g0)
    have h4 := mul_le_mul_of_nonneg_right hu6 m0
    linarith
  · have h1 := (hX f g hf hg).2
    have h2 := hX' f g hf hg
    set n := Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g) with hn
    have hn0 : 0 ≤ n := by positivity
    have h3 := mul_le_mul_of_nonneg_right hκ4 hn0
    have h4 := mul_le_mul_of_nonneg_right hu6 hn0
    have h5 := abs_sub_abs_le_abs_sub
      (latPair (packH M d) f (packOp M d (rotField r X U) g))
      (latPair (packH M d) f (packOp M d X g))
    linarith
  · have h2 := hX' f ψ hf hψ0
    set F := Real.sqrt (latH1 (packH M d) f) with hF
    have hF0 : 0 ≤ F := Real.sqrt_nonneg _
    have h3 : Real.sqrt (latH1 (packH M d) ψ) ≤ u ^ 6 := Real.sqrt_le_iff.2 ⟨by positivity, w3⟩
    have h4 : |latPair (packH M d) f (packOp M d X ψ)| ≤ F * (t' * Real.exp (-(c / 2))) := by
      refine (main_pair_le _ _ _).trans (mul_le_mul
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (main_parts (packH M d) f).2)) ?_
        (Real.sqrt_nonneg _) hF0)
      refine (Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, w4⟩).trans ?_
      rw [ht', ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp5 hc.le
      linarith
    have h5 : κ * (F * Real.sqrt (latH1 (packH M d) ψ)) ≤ F * (κ * u ^ 6) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ0 hF0)
      linarith
    have h6 := mul_le_mul_of_nonneg_left hκ6 hF0
    have h7 : 0 ≤ F * ((1 - Real.exp (-(c / 2))) * t') := by positivity
    have h8 := abs_sub_abs_le_abs_sub
      (latPair (packH M d) f (packOp M d (rotField r X U) ψ))
      (latPair (packH M d) f (packOp M d X ψ))
    rw [mul_comm t' F]
    linarith

/-! ### Closed sets of fields -/

/-- The operator is continuous in the field and in the function. -/
private lemma main_cont_op {N : ℕ} [NeZero N] (M d : ℝ) (x : Site N) :
    Continuous fun p : (Site N → ℝ) × (Site N → ℝ) => packOp M d p.1 p.2 x := by
  unfold packOp latLap
  fun_prop

/-- The fields with the form bounds are a closed set. -/
private lemma main_form_closed {N : ℕ} [NeZero N] (a b M d : ℝ) :
    IsClosed {X : Site N → ℝ | FormOK a b M d X} := by
  have hc : ∀ f g : Site N → ℝ,
      Continuous fun X : Site N → ℝ => latPair (packH M d) f (packOp M d X g) := by
    intro f g
    unfold latPair
    exact continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul
      ((main_cont_op M d x).comp (continuous_id.prodMk continuous_const)))
  simp only [FormOK, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (isClosed_le continuous_const (hc f f)).inter
      (isClosed_le (hc f g).abs continuous_const)

/-- The fields that have a witness are a closed set. -/
private lemma main_witness_closed {N : ℕ} [NeZero N] (t : ℝ) {M d : ℝ} (hh : 0 < packH M d) :
    IsClosed {X : Site N → ℝ | ∃ ψ, IsWitness t M d X ψ} := by
  set B : ℝ := edgeU M (4 - d) ^ 6 / packH M d with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ X ψ : Site N → ℝ, IsWitness t M d X ψ → ψ ∈ Metric.closedBall 0 B := by
    intro X ψ h
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB0]
    intro x
    rw [Real.norm_eq_abs, hB, le_div_iff₀ hh]
    refine (abs_le_of_sq_le_sq (a := |ψ x| * packH M d) ?_ (by positivity)).trans' (le_abs_self _)
    refine le_trans ?_ h.2.2.1
    refine le_trans ?_ (le_add_of_nonneg_right (main_parts (packH M d) ψ).2)
    rw [mul_pow, sq_abs, mul_comm, latMass]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun y => ψ y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)) (sq_nonneg _)
  have hcl : IsClosed {p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B |
      IsWitness t M d p.1 p.2} := by
    have hψ : ∀ x, Continuous fun p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B =>
        (p.2 : Site N → ℝ) x := fun x =>
      (continuous_apply x).comp (continuous_subtypeVal.comp continuous_snd)
    have hop : ∀ x, Continuous fun p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B =>
        packOp M d p.1 (p.2 : Site N → ℝ) x := fun x =>
      (main_cont_op M d x).comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    simp only [IsWitness, Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · simp only [SuppIn, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hψ x) continuous_const
    · exact isClosed_eq (hψ 0) continuous_const
    · refine isClosed_le ?_ continuous_const
      unfold latH1 latMass latGrad
      fun_prop
    · refine isClosed_le ?_ continuous_const
      unfold latMass
      fun_prop
  have : CompactSpace (Metric.closedBall (0 : Site N → ℝ) B) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have himg := isClosedMap_fst_of_compactSpace _ hcl
  convert himg using 1
  ext X
  constructor
  · rintro ⟨ψ, h⟩
    exact ⟨(X, ⟨ψ, hbd X ψ h⟩), h, rfl⟩
  · rintro ⟨p, h, rfl⟩
    exact ⟨_, h⟩

/-! ### The probability of the retained event -/

/-- `max |X_x| ≤ u²/2` fails with small probability under the prior if `log M ≤ L u` and `u` is at
least `21` and `L`, §45.5 [sub:packet-5]. -/
private lemma main_guard_exp {M d L : ℝ} (hM : 1 ≤ M) (hd' : d ≤ 1 / 5)
    (hu : 21 ≤ edgeU M (4 - d)) (hL : L ≤ edgeU M (4 - d))
    (hlog : Real.log M ≤ L * edgeU M (4 - d)) :
    stdGauss (Site (coreSide M)) {X | ¬ ∀ x, |X x| ≤ edgeU M (4 - d) ^ 2 / 2} ≤
      ENNReal.ofReal (1 / 8) := by
  obtain ⟨hh, -, -, h18, hsq⟩ := main_frame hM hd' (by linarith)
  set u := edgeU M (4 - d) with hudef
  have hu0 : 0 < u := by linarith
  have hM0 : 0 < M := by linarith
  have hLu : 0 ≤ L * u := (Real.log_nonneg hM).trans hlog
  set p := (u ^ 2 / 2 - 1) ^ 2 / 2 with hp
  have h1 : 10 * u ≤ u ^ 2 / 2 - 1 := by nlinarith
  have hp1 : 2592 + L * u ≤ p := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    have := mul_le_mul_of_nonneg_right hL hu0.le
    nlinarith
  have h2 : 1 + Real.sqrt (2 * p) = u ^ 2 / 2 := by
    rw [hp, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (by linarith)]
    ring
  have hN : (coreSide M : ℝ) ^ 2 ≤ 324 * M := by
    have h3 := pow_le_pow_left₀ (by positivity) h18 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hu0.le, hsq, div_mul_eq_mul_div, div_le_iff₀ hM0] at h3
    refine le_of_mul_le_mul_left ?_ hu0
    linarith
  have hMe : M ≤ Real.exp (L * u) := by
    rw [← Real.exp_log hM0]
    exact Real.exp_le_exp.2 hlog
  have hsub : {X : Site (coreSide M) → ℝ | ¬ ∀ x, |X x| ≤ u ^ 2 / 2} ⊆
      ⋃ x, {X | 1 + Real.sqrt (2 * p) < |X x|} := by
    intro X hX
    obtain ⟨x, hx⟩ := not_forall.1 hX
    refine Set.mem_iUnion.2 ⟨x, ?_⟩
    rw [Set.mem_ofPred_eq, h2]
    exact not_le.1 hx
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun x _ => main_coord x (by linarith : 0 ≤ p)).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [← sq]
  have h4 : (2592 : ℝ) ≤ Real.exp (p - L * u) := by
    linarith [Real.add_one_le_exp (p - L * u)]
  calc (coreSide M : ℝ) ^ 2 * Real.exp (-p) ≤ 324 * Real.exp (L * u) * Real.exp (-p) :=
        mul_le_mul_of_nonneg_right (hN.trans (by linarith)) (Real.exp_pos _).le
    _ = 324 * (Real.exp (p - L * u))⁻¹ := by
        rw [← Real.exp_neg, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ 324 * (2592 : ℝ)⁻¹ := by gcongr
    _ = 1 / 8 := by norm_num

/-- `max |X_x| ≤ u²/2` fails with small probability under the prior for `0 ≤ d`,
§45.5 [sub:packet-5]. -/
private lemma main_guard {M d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d) (hd' : d ≤ 1 / 5)
    (hu : 21 ≤ edgeU M (4 - d)) :
    stdGauss (Site (coreSide M)) {X | ¬ ∀ x, |X x| ≤ edgeU M (4 - d) ^ 2 / 2} ≤
      ENNReal.ofReal (1 / 8) := by
  obtain ⟨-, -, -, -, -, hlog, -⟩ := main_scale hM hd hd' (by linarith)
  exact main_guard_exp hM hd' hu (by linarith) hlog

/-- The law of the ball is a probability measure. -/
private lemma main_ball {J : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (ballLaw (Fin J) δ) ∧
      ∀ᵐ θ ∂ballLaw (Fin J) δ, ∑ j, θ j ^ 2 ≤ δ ^ 2 := by
  have hm : MeasurableSet {θ : Fin J → ℝ | ∑ j, θ j ^ 2 ≤ δ ^ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  have h0 : volume {θ : Fin J → ℝ | ∑ j, θ j ^ 2 ≤ δ ^ 2} ≠ 0 := by
    have ho : IsOpen {θ : Fin J → ℝ | ∑ j, θ j ^ 2 < δ ^ 2} :=
      isOpen_lt (by fun_prop) continuous_const
    have h1 := ho.measure_pos volume ⟨0, by simpa using pow_pos hδ 2⟩
    exact (h1.trans_le (measure_mono fun θ (hθ : ∑ j, θ j ^ 2 < δ ^ 2) =>
      show ∑ j, θ j ^ 2 ≤ δ ^ 2 from hθ.le)).ne'
  have h1 : volume {θ : Fin J → ℝ | ∑ j, θ j ^ 2 ≤ δ ^ 2} ≠ ∞ := by
    refine ((measure_mono fun θ hθ => ?_).trans_lt
      (measure_closedBall_lt_top (x := (0 : Fin J → ℝ)) (r := δ))).ne
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hδ.le]
    intro j
    refine abs_le_of_sq_le_sq ?_ hδ.le
    exact (Finset.single_le_sum (f := fun j => θ j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans hθ
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1, ?_⟩
  exact ProbabilityTheory.ae_cond_mem hm

/-- The assertion of §45.1 [sub:packet-1] for a distance `d` of either sign with `|d| ≤ d₀` and for
`log M ≤ Λ u`, as §66.1 uses it: a law `β` of the field on the core and of the labels, carried by at
most `Ct u^41` tests on a mask of area at most `u^{-60}`, with density at most
`exp (C (1 + u^{0.816} + u^{0.75} (log u + u^{0.005})))`. The exponent `Λ` comes first; `c`, `C` do
not depend on `Ct`. -/
theorem packet_law' (Λ : ℝ) (hΛ : 0 < Λ) : ∃ d₀ c C : ℝ, 0 < d₀ ∧ 0 < c ∧ 0 < C ∧ ∀ Ct : ℝ,
    0 < Ct → ∃ u₀ : ℝ,
    ∀ M d : ℝ, 1 ≤ M → |d| ≤ d₀ → u₀ ≤ edgeU M (4 - d) → Real.log M ≤ Λ * edgeU M (4 - d) →
    ∀ mask : Finset (Site (coreSide M)), packH M d ^ 2 * mask.card ≤ edgeU M (4 - d) ^ (-60 : ℝ) →
    ∀ (Υ : Type) [MeasurableSpace Υ] (π : Measure Υ) [IsProbabilityMeasure π]
      (T : Type) [Fintype T] (test : T → Set ((Site (coreSide M) → ℝ) × Υ)),
      (Fintype.card T : ℝ) ≤ Ct * edgeU M (4 - d) ^ (41 : ℝ) → (∀ a, MeasurableSet (test a)) →
      (∀ a X X' Y, (∀ x ∈ mask, X x = X' x) → ((X, Y) ∈ test a ↔ (X', Y) ∈ test a)) →
      (∀ a, ((stdGauss (Site (coreSide M))).prod π) (test a)ᶜ ≤
        ENNReal.ofReal (edgeU M (4 - d) ^ (-200 : ℝ))) →
      let u := edgeU M (4 - d)
      ∃ β : Measure ((Site (coreSide M) → ℝ) × Υ), IsProbabilityMeasure β ∧
        β ≤ ENNReal.ofReal (Real.exp (C * (1 + u ^ (0.816 : ℝ) +
          u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))))) •
            (stdGauss (Site (coreSide M))).prod π ∧
        ∀ᵐ w ∂β, (∀ a, w ∈ test a) ∧ (∀ x, |w.1 x| ≤ u ^ 2) ∧ FormOK (3 / 4) (u ^ 6 / 2) M d w.1 ∧
          ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d w.1 ψ := by
  obtain ⟨d₁, Cb, hd₁, hCb, HB⟩ := background_prob' Λ hΛ
  obtain ⟨u₁, HB⟩ := HB (1 / 8) (by norm_num)
  obtain ⟨d₂, c, hd₂, hc, HS⟩ := packet_solve' Λ hΛ
  obtain ⟨Cs, u₂, hCs, HS⟩ := HS Cb hCb
  set C₁ := max Cs 1 with hC₁
  have hC1 : 1 ≤ C₁ := le_max_right _ _
  have hCs1 : Cs ≤ C₁ := le_max_left _ _
  have hC0 : 0 < C₁ := by linarith
  obtain ⟨C, u₃, hC, HA⟩ := adaptBound_le C₁ hC0
  refine ⟨min (min d₁ d₂) (1 / 5), c, C, by positivity, hc, hC, fun Ct hCt => ?_⟩
  refine ⟨max (max (max u₁ u₂) u₃) (max (max 21 (Real.exp 3)) (max (8 * Ct) Λ)),
    fun M d hM hd hu hΛM mask hmask Υ _ π _ T _ test hcard htm hloc hfail => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨hu1, hu2⟩, hu3⟩, ⟨hu21, hue⟩, hu8, huΛ⟩ := hu
  simp only [le_min_iff] at hd
  obtain ⟨⟨hd1, hd2⟩, hd5⟩ := hd
  have hd5' : d ≤ 1 / 5 := (le_abs_self d).trans hd5
  intro u
  obtain ⟨hh, -⟩ := main_frame hM hd5' (by linarith : 1 ≤ u)
  have hu0 : 0 < u := by linarith [show (21 : ℝ) ≤ u from hu21]
  have hu1' : 1 ≤ u := by linarith [show (21 : ℝ) ≤ u from hu21]
  have hlogu : 3 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hue
  obtain ⟨J, dst, b, ctl, hJ, hdst, hctm, hb0, hbd, hbm, hsol⟩ := HS M d hM hd2 hu2 hΛM mask hmask
  have : IsProbabilityMeasure (stdGauss (Site (coreSide M))) := main_prob _
  set μ := (stdGauss (Site (coreSide M))).prod π with hμ
  set ρ := C₁ * Real.sqrt (J + 1) * Real.log u with hρ
  have hρ0 : 0 < ρ := by positivity
  set r := Real.sqrt (C₁ * u ^ (0.81 : ℝ)) with hr
  set δ := Real.exp (-u ^ (0.005 : ℝ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  -- The exceptional fields.
  set B₁ : Set (Site (coreSide M) → ℝ) := {X | ¬ BackgroundOK Cb M d X} with hB₁
  set B₂ : Set (Site (coreSide M) → ℝ) := {X | ¬ ∀ x, |X x| ≤ u ^ 2 / 2} with hB₂
  set B₃ : Set (Site (coreSide M) → ℝ) := {X | ¬ ∀ v ∈ Submodule.span ℝ (insert dst (Set.range b)),
    |∑ i, v i * X i| ≤ ρ * Chart.vlen v} with hB₃
  have m1 : stdGauss _ B₁ ≤ ENNReal.ofReal (1 / 8) := HB M d hM hd1 hu1 hΛM
  have m2 : stdGauss _ B₂ ≤ ENNReal.ofReal (1 / 8) := main_guard_exp hM hd5' hu21 huΛ hΛM
  have m3 : stdGauss _ B₃ ≤ ENNReal.ofReal (1 / 8) := by
    have h := projection_tail (Fin.cons dst b : Fin (J + 1) → Site (coreSide M) → ℝ) hρ0
    rw [Fin.range_cons] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hρ, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one,
      div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC1
    have h2 : 3 ^ 2 ≤ Real.log u ^ 2 := pow_le_pow_left₀ (by norm_num) hlogu 2
    have h3 : 1 * 3 ^ 2 ≤ C₁ ^ 2 * Real.log u ^ 2 := mul_le_mul h1 h2 (by norm_num) (by positivity)
    have h4 : (0 : ℝ) ≤ J + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  set B := toMeasurable (stdGauss (Site (coreSide M))) (B₁ ∪ B₂ ∪ B₃) with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBsub : B₁ ∪ B₂ ∪ B₃ ⊆ B := subset_toMeasurable _ _
  have hBle : stdGauss _ B ≤ ENNReal.ofReal (3 / 8) := by
    rw [hB, measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add m1 m2)) m3).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  set 𝒢 : Set ((Site (coreSide M) → ℝ) × Υ) := (Prod.fst ⁻¹' B)ᶜ ∩ ⋂ a, test a with h𝒢
  have h𝒢m : MeasurableSet 𝒢 :=
    (measurable_fst hBm).compl.inter (MeasurableSet.iInter htm)
  have htests : μ (⋃ a, (test a)ᶜ) ≤ ENNReal.ofReal (1 / 8) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun a _ => hfail a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hu0.le _)).trans ?_
    rw [mul_assoc, ← Real.rpow_add hu0]
    have h1 : u ^ ((41 : ℝ) + -200) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1' (by norm_num)
    refine (mul_le_mul_of_nonneg_left h1 hCt.le).trans ?_
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hu0]
    linarith [show 8 * Ct ≤ u from hu8]
  have h𝒢c : μ 𝒢ᶜ ≤ 1 / 2 := by
    have h1 : 𝒢ᶜ = Prod.fst ⁻¹' B ∪ ⋃ a, (test a)ᶜ := by
      rw [h𝒢, Set.compl_inter, compl_compl, Set.compl_iInter]
    have h2 : μ (Prod.fst ⁻¹' B) = stdGauss _ B := by
      rw [← Measure.map_apply measurable_fst hBm, hμ, Measure.map_fst_prod, measure_univ, one_smul]
    rw [h1]
    refine (measure_union_le _ _).trans ((add_le_add (h2.trans_le hBle) htests).trans
      (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (3 / 8 + 1 / 8 : ℝ) = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h𝒢half : 1 / 2 ≤ μ 𝒢 := by
    by_contra hlt
    have h1 := ENNReal.add_lt_add_of_lt_of_le (by finiteness) (not_le.1 hlt) h𝒢c
    rw [prob_add_prob_compl h𝒢m, ENNReal.add_halves] at h1
    exact lt_irrefl _ h1
  have h𝒢B : ∀ w ∈ 𝒢, BackgroundOK Cb M d w.1 ∧ (∀ x, |w.1 x| ≤ u ^ 2 / 2) ∧
      ∀ v ∈ Submodule.span ℝ (insert dst (Set.range b)),
        |∑ i, v i * w.1 i| ≤ ρ * Chart.vlen v := by
    intro w hw
    have h1 : w.1 ∉ B₁ ∪ B₂ ∪ B₃ := fun h => hw.1 (hBsub h)
    simp only [Set.mem_union, not_or] at h1
    exact ⟨not_not.1 h1.1.1, not_not.1 h1.1.2, not_not.1 h1.2⟩
  -- The density.
  have hden := adaptive_density π dst b hb0 hbd (fun w => ctl w.1) (hctm.comp measurable_fst)
    h𝒢m h𝒢half hρ0.le (Real.sqrt_nonneg (C₁ * u ^ (0.81 : ℝ))) hδ0 (fun w hw => (h𝒢B w hw).2.2)
    fun w hw => Real.le_sqrt_of_sq_le (((hsol w.1 (h𝒢B w hw).1).1).trans
      (mul_le_mul_of_nonneg_right hCs1 (Real.rpow_nonneg hu0.le _)))
  rw [Fintype.card_fin] at hden
  have hbound := HA u (Chart.vlen dst) r J hu3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (hJ.trans (mul_le_mul_of_nonneg_right hCs1 (Real.rpow_nonneg hu0.le _)))
    (hdst.trans (mul_le_mul_of_nonneg_right hCs1 (Real.rpow_nonneg hu0.le _)))
    (Real.sq_sqrt (by positivity)).le
  have hout : Measurable (adaptOut dst b fun w : (Site (coreSide M) → ℝ) × Υ => ctl w.1) := by
    have h1 : ∀ j, Measurable fun w : ((Site (coreSide M) → ℝ) × Υ) × (Fin J → ℝ) =>
        ctl w.1.1 j := fun j =>
      (measurable_pi_apply j).comp (hctm.comp (measurable_fst.comp measurable_fst))
    unfold adaptOut
    fun_prop
  obtain ⟨hball, hballae⟩ := main_ball (J := J) hδ0
  have hcond : IsProbabilityMeasure (ProbabilityTheory.cond μ 𝒢) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h => by
      rw [h] at h𝒢half
      simp at h𝒢half
  refine ⟨((ProbabilityTheory.cond μ 𝒢).prod (ballLaw (Fin J) δ)).map
    (adaptOut dst b fun w => ctl w.1), (Measure.isProbabilityMeasure_map_iff hout.aemeasurable).2
      inferInstance,
    hden.trans (Measure.le_iff.2 fun s _ => ?_), ?_⟩
  · rw [smul_apply, smul_apply]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbound) _
  have hPm : MeasurableSet {w : (Site (coreSide M) → ℝ) × Υ | (∀ a, w ∈ test a) ∧
      (∀ x, |w.1 x| ≤ u ^ 2) ∧ FormOK (3 / 4) (u ^ 6 / 2) M d w.1 ∧
        ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d w.1 ψ} := by
    simp only [Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter htm
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x => measurableSet_le (by fun_prop) measurable_const
    · exact measurable_fst (main_form_closed _ _ M d).measurableSet
    · exact measurable_fst (main_witness_closed _ hh).measurableSet
  rw [ae_map_iff hout.aemeasurable hPm]
  have hae1 : ∀ᵐ p ∂(ProbabilityTheory.cond μ 𝒢).prod (ballLaw (Fin J) δ), p.1 ∈ 𝒢 :=
    Measure.quasiMeasurePreserving_fst.ae (ProbabilityTheory.ae_cond_mem h𝒢m)
  have hae2 : ∀ᵐ p ∂(ProbabilityTheory.cond μ 𝒢).prod (ballLaw (Fin J) δ),
      ∑ j, p.2 j ^ 2 ≤ δ ^ 2 := Measure.quasiMeasurePreserving_snd.ae hballae
  filter_upwards [hae1, hae2] with p hp1 hp2
  obtain ⟨g1, g2, -⟩ := h𝒢B p.1 hp1
  obtain ⟨s1, s2, s3⟩ := (hsol p.1.1 g1).2 p.2 hp2
  refine ⟨fun a => ?_, fun x => ?_, s2, s3⟩
  · have h1 : p.1 ∈ test a := Set.mem_iInter.1 hp1.2 a
    refine (hloc a p.1.1 _ p.1.2 fun x hx => ?_).1 h1
    obtain ⟨z1, z2⟩ := hbm x hx
    simp only [z1, z2, mul_zero, Finset.sum_const_zero, add_zero]
  · have h1 := s1 x
    have h2 := g2 x
    have h3 := abs_sub_abs_le_abs_sub
      (p.1.1 x + dst x + ∑ j, (ctl p.1.1 j + p.2 j / Chart.vlen (b j)) * b j x) (p.1.1 x)
    have h4 : u ≤ u ^ 2 / 2 := by nlinarith [show (21 : ℝ) ≤ u from hu21]
    simp only [adaptOut]
    linarith

/-- The assertion of §45.1 [sub:packet-1], in form of a law `β` of the field on the core and of the
labels: at most `Ct u^41` tests on a mask of area at most `u^{-60}`, each of failure probability at
most `u^{-200}` under the prior. The constants `c`, `C` do not depend on `Ct`. -/
theorem packet_law : ∃ d₀ c C : ℝ, 0 < d₀ ∧ 0 < c ∧ 0 < C ∧ ∀ Ct : ℝ, 0 < Ct → ∃ u₀ : ℝ,
    ∀ M d : ℝ, 1 ≤ M → 0 ≤ d → d ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    ∀ mask : Finset (Site (coreSide M)), packH M d ^ 2 * mask.card ≤ edgeU M (4 - d) ^ (-60 : ℝ) →
    ∀ (Υ : Type) [MeasurableSpace Υ] (π : Measure Υ) [IsProbabilityMeasure π]
      (T : Type) [Fintype T] (test : T → Set ((Site (coreSide M) → ℝ) × Υ)),
      (Fintype.card T : ℝ) ≤ Ct * edgeU M (4 - d) ^ (41 : ℝ) → (∀ a, MeasurableSet (test a)) →
      (∀ a X X' Y, (∀ x ∈ mask, X x = X' x) → ((X, Y) ∈ test a ↔ (X', Y) ∈ test a)) →
      (∀ a, ((stdGauss (Site (coreSide M))).prod π) (test a)ᶜ ≤
        ENNReal.ofReal (edgeU M (4 - d) ^ (-200 : ℝ))) →
      let u := edgeU M (4 - d)
      ∃ β : Measure ((Site (coreSide M) → ℝ) × Υ), IsProbabilityMeasure β ∧
        β ≤ ENNReal.ofReal (Real.exp (C * (1 + u ^ (0.816 : ℝ) +
          u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))))) •
            (stdGauss (Site (coreSide M))).prod π ∧
        ∀ᵐ w ∂β, (∀ a, w ∈ test a) ∧ (∀ x, |w.1 x| ≤ u ^ 2) ∧ FormOK (3 / 4) (u ^ 6 / 2) M d w.1 ∧
          ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d w.1 ψ := by
  obtain ⟨d₁, Cb, hd₁, hCb, HB⟩ := background_prob
  obtain ⟨u₁, HB⟩ := HB (1 / 8) (by norm_num)
  obtain ⟨d₂, c, hd₂, hc, HS⟩ := packet_solve
  obtain ⟨Cs, u₂, hCs, HS⟩ := HS Cb hCb
  set C₁ := max Cs 1 with hC₁
  have hC1 : 1 ≤ C₁ := le_max_right _ _
  have hCs1 : Cs ≤ C₁ := le_max_left _ _
  have hC0 : 0 < C₁ := by linarith
  obtain ⟨C, u₃, hC, HA⟩ := adaptBound_le C₁ hC0
  refine ⟨min (min d₁ d₂) (1 / 5), c, C, by positivity, hc, hC, fun Ct hCt => ?_⟩
  refine ⟨max (max (max u₁ u₂) u₃) (max (max 21 (Real.exp 3)) (8 * Ct)),
    fun M d hM hd hd' hu mask hmask Υ _ π _ T _ test hcard htm hloc hfail => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨hu1, hu2⟩, hu3⟩, ⟨hu21, hue⟩, hu8⟩ := hu
  simp only [le_min_iff] at hd'
  obtain ⟨⟨hd1, hd2⟩, hd5⟩ := hd'
  intro u
  obtain ⟨hh, -⟩ := main_scale hM hd hd5 (by linarith : 1 ≤ u)
  have hu0 : 0 < u := by linarith [show (21 : ℝ) ≤ u from hu21]
  have hu1' : 1 ≤ u := by linarith [show (21 : ℝ) ≤ u from hu21]
  have hlogu : 3 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hue
  obtain ⟨J, dst, b, ctl, hJ, hdst, hctm, hb0, hbd, hbm, hsol⟩ := HS M d hM hd hd2 hu2 mask hmask
  have : IsProbabilityMeasure (stdGauss (Site (coreSide M))) := main_prob _
  set μ := (stdGauss (Site (coreSide M))).prod π with hμ
  set ρ := C₁ * Real.sqrt (J + 1) * Real.log u with hρ
  have hρ0 : 0 < ρ := by positivity
  set r := Real.sqrt (C₁ * u ^ (0.81 : ℝ)) with hr
  set δ := Real.exp (-u ^ (0.005 : ℝ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  -- The exceptional fields.
  set B₁ : Set (Site (coreSide M) → ℝ) := {X | ¬ BackgroundOK Cb M d X} with hB₁
  set B₂ : Set (Site (coreSide M) → ℝ) := {X | ¬ ∀ x, |X x| ≤ u ^ 2 / 2} with hB₂
  set B₃ : Set (Site (coreSide M) → ℝ) := {X | ¬ ∀ v ∈ Submodule.span ℝ (insert dst (Set.range b)),
    |∑ i, v i * X i| ≤ ρ * Chart.vlen v} with hB₃
  have m1 : stdGauss _ B₁ ≤ ENNReal.ofReal (1 / 8) := HB M d hM hd hd1 hu1
  have m2 : stdGauss _ B₂ ≤ ENNReal.ofReal (1 / 8) := main_guard hM hd hd5 hu21
  have m3 : stdGauss _ B₃ ≤ ENNReal.ofReal (1 / 8) := by
    have h := projection_tail (Fin.cons dst b : Fin (J + 1) → Site (coreSide M) → ℝ) hρ0
    rw [Fin.range_cons] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hρ, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one,
      div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC1
    have h2 : 3 ^ 2 ≤ Real.log u ^ 2 := pow_le_pow_left₀ (by norm_num) hlogu 2
    have h3 : 1 * 3 ^ 2 ≤ C₁ ^ 2 * Real.log u ^ 2 := mul_le_mul h1 h2 (by norm_num) (by positivity)
    have h4 : (0 : ℝ) ≤ J + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  set B := toMeasurable (stdGauss (Site (coreSide M))) (B₁ ∪ B₂ ∪ B₃) with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBsub : B₁ ∪ B₂ ∪ B₃ ⊆ B := subset_toMeasurable _ _
  have hBle : stdGauss _ B ≤ ENNReal.ofReal (3 / 8) := by
    rw [hB, measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add m1 m2)) m3).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  set 𝒢 : Set ((Site (coreSide M) → ℝ) × Υ) := (Prod.fst ⁻¹' B)ᶜ ∩ ⋂ a, test a with h𝒢
  have h𝒢m : MeasurableSet 𝒢 :=
    (measurable_fst hBm).compl.inter (MeasurableSet.iInter htm)
  have htests : μ (⋃ a, (test a)ᶜ) ≤ ENNReal.ofReal (1 / 8) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun a _ => hfail a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hu0.le _)).trans ?_
    rw [mul_assoc, ← Real.rpow_add hu0]
    have h1 : u ^ ((41 : ℝ) + -200) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1' (by norm_num)
    refine (mul_le_mul_of_nonneg_left h1 hCt.le).trans ?_
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hu0]
    linarith [show 8 * Ct ≤ u from hu8]
  have h𝒢c : μ 𝒢ᶜ ≤ 1 / 2 := by
    have h1 : 𝒢ᶜ = Prod.fst ⁻¹' B ∪ ⋃ a, (test a)ᶜ := by
      rw [h𝒢, Set.compl_inter, compl_compl, Set.compl_iInter]
    have h2 : μ (Prod.fst ⁻¹' B) = stdGauss _ B := by
      rw [← Measure.map_apply measurable_fst hBm, hμ, Measure.map_fst_prod, measure_univ, one_smul]
    rw [h1]
    refine (measure_union_le _ _).trans ((add_le_add (h2.trans_le hBle) htests).trans
      (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (3 / 8 + 1 / 8 : ℝ) = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h𝒢half : 1 / 2 ≤ μ 𝒢 := by
    by_contra hlt
    have h1 := ENNReal.add_lt_add_of_lt_of_le (by finiteness) (not_le.1 hlt) h𝒢c
    rw [prob_add_prob_compl h𝒢m, ENNReal.add_halves] at h1
    exact lt_irrefl _ h1
  have h𝒢B : ∀ w ∈ 𝒢, BackgroundOK Cb M d w.1 ∧ (∀ x, |w.1 x| ≤ u ^ 2 / 2) ∧
      ∀ v ∈ Submodule.span ℝ (insert dst (Set.range b)),
        |∑ i, v i * w.1 i| ≤ ρ * Chart.vlen v := by
    intro w hw
    have h1 : w.1 ∉ B₁ ∪ B₂ ∪ B₃ := fun h => hw.1 (hBsub h)
    simp only [Set.mem_union, not_or] at h1
    exact ⟨not_not.1 h1.1.1, not_not.1 h1.1.2, not_not.1 h1.2⟩
  -- The density.
  have hden := adaptive_density π dst b hb0 hbd (fun w => ctl w.1) (hctm.comp measurable_fst)
    h𝒢m h𝒢half hρ0.le (Real.sqrt_nonneg (C₁ * u ^ (0.81 : ℝ))) hδ0 (fun w hw => (h𝒢B w hw).2.2)
    fun w hw => Real.le_sqrt_of_sq_le (((hsol w.1 (h𝒢B w hw).1).1).trans
      (mul_le_mul_of_nonneg_right hCs1 (Real.rpow_nonneg hu0.le _)))
  rw [Fintype.card_fin] at hden
  have hbound := HA u (Chart.vlen dst) r J hu3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (hJ.trans (mul_le_mul_of_nonneg_right hCs1 (Real.rpow_nonneg hu0.le _)))
    (hdst.trans (mul_le_mul_of_nonneg_right hCs1 (Real.rpow_nonneg hu0.le _)))
    (Real.sq_sqrt (by positivity)).le
  have hout : Measurable (adaptOut dst b fun w : (Site (coreSide M) → ℝ) × Υ => ctl w.1) := by
    have h1 : ∀ j, Measurable fun w : ((Site (coreSide M) → ℝ) × Υ) × (Fin J → ℝ) =>
        ctl w.1.1 j := fun j =>
      (measurable_pi_apply j).comp (hctm.comp (measurable_fst.comp measurable_fst))
    unfold adaptOut
    fun_prop
  obtain ⟨hball, hballae⟩ := main_ball (J := J) hδ0
  have hcond : IsProbabilityMeasure (ProbabilityTheory.cond μ 𝒢) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h => by
      rw [h] at h𝒢half
      simp at h𝒢half
  refine ⟨((ProbabilityTheory.cond μ 𝒢).prod (ballLaw (Fin J) δ)).map
    (adaptOut dst b fun w => ctl w.1), (Measure.isProbabilityMeasure_map_iff hout.aemeasurable).2
      inferInstance,
    hden.trans (Measure.le_iff.2 fun s _ => ?_), ?_⟩
  · rw [smul_apply, smul_apply]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbound) _
  have hPm : MeasurableSet {w : (Site (coreSide M) → ℝ) × Υ | (∀ a, w ∈ test a) ∧
      (∀ x, |w.1 x| ≤ u ^ 2) ∧ FormOK (3 / 4) (u ^ 6 / 2) M d w.1 ∧
        ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d w.1 ψ} := by
    simp only [Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter htm
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x => measurableSet_le (by fun_prop) measurable_const
    · exact measurable_fst (main_form_closed _ _ M d).measurableSet
    · exact measurable_fst (main_witness_closed _ hh).measurableSet
  rw [ae_map_iff hout.aemeasurable hPm]
  have hae1 : ∀ᵐ p ∂(ProbabilityTheory.cond μ 𝒢).prod (ballLaw (Fin J) δ), p.1 ∈ 𝒢 :=
    Measure.quasiMeasurePreserving_fst.ae (ProbabilityTheory.ae_cond_mem h𝒢m)
  have hae2 : ∀ᵐ p ∂(ProbabilityTheory.cond μ 𝒢).prod (ballLaw (Fin J) δ),
      ∑ j, p.2 j ^ 2 ≤ δ ^ 2 := Measure.quasiMeasurePreserving_snd.ae hballae
  filter_upwards [hae1, hae2] with p hp1 hp2
  obtain ⟨g1, g2, -⟩ := h𝒢B p.1 hp1
  obtain ⟨s1, s2, s3⟩ := (hsol p.1.1 g1).2 p.2 hp2
  refine ⟨fun a => ?_, fun x => ?_, s2, s3⟩
  · have h1 : p.1 ∈ test a := Set.mem_iInter.1 hp1.2 a
    refine (hloc a p.1.1 _ p.1.2 fun x hx => ?_).1 h1
    obtain ⟨z1, z2⟩ := hbm x hx
    simp only [z1, z2, mul_zero, Finset.sum_const_zero, add_zero]
  · have h1 := s1 x
    have h2 := g2 x
    have h3 := abs_sub_abs_le_abs_sub
      (p.1.1 x + dst x + ∑ j, (ctl p.1.1 j + p.2 j / Chart.vlen (b j)) * b j x) (p.1.1 x)
    have h4 : u ≤ u ^ 2 / 2 := by nlinarith [show (21 : ℝ) ≤ u from hu21]
    change |p.1.1 x + dst x + ∑ j, (ctl p.1.1 j + p.2 j / Chart.vlen (b j)) * b j x| ≤ u ^ 2
    linarith

end AndersonEdge.Packet
