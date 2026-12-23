module

public import Anderson2D.Sampling.OUMehler
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The Ornstein–Uhlenbeck generator, §39.1.2

The derivative of the Mehler semigroup in time, the preservation of a vanishing root marginal by
every power of the generator, and the growth of the powers of the generator on the unit box.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

section Calc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A coordinate is smooth. -/
private lemma ouGen_coord_smooth (j : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → ℝ => x j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contDiff

omit [DecidableEq ι] in
/-- A smooth function has a smooth directional derivative. -/
private lemma ouGen_pd_smooth {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (v : ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ G z v) :=
  (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The generator in terms of iterated directional derivatives:
`𝓛 G = Σ_j (M⁻¹ ∂_j ∂_j G - y_j ∂_j G)`. -/
private lemma ouGen_eq_pd (M : ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ouGen M G = fun y => ∑ j, (M⁻¹ * fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) y
      (Pi.single j 1) - y j * fderiv ℝ G y (Pi.single j 1)) := by
  funext y
  unfold ouGen
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have hd : DifferentiableAt ℝ (fderiv ℝ G) y :=
    ((hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) y
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The generator keeps smoothness. -/
private lemma ouGen_smooth (M : ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (ouGen M G) := by
  rw [ouGen_eq_pd M hG]
  refine ContDiff.sum fun j _ => ?_
  exact (contDiff_const.mul (ouGen_pd_smooth (ouGen_pd_smooth hG _) _)).sub
    ((ouGen_coord_smooth j).mul
      (ouGen_pd_smooth hG _))

/-- The generator does not enlarge the topological support. -/
private lemma ouGen_tsupport (M : ℝ) (G : (ι → ℝ) → ℝ) :
    tsupport (ouGen M G) ⊆ tsupport G := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra hzG
  apply hz
  have h2 : iteratedFDeriv ℝ 2 G z = 0 := by
    by_contra h
    exact hzG (support_iteratedFDeriv_subset 2 h)
  have h1 : fderiv ℝ G z = 0 := by
    by_contra h
    exact hzG (support_fderiv_subset ℝ h)
  simp [ouGen, h1, h2]

/-- The powers of the generator keep smoothness. -/
private lemma ouGen_iter_smooth (M : ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) ((ouGen M)^[j] G) := by
  induction j with
  | zero => simpa using hG
  | succ j ih => rw [Function.iterate_succ_apply']; exact ouGen_smooth M ih

/-- The powers of the generator do not enlarge the topological support. -/
private lemma ouGen_iter_tsupport (M : ℝ) (G : (ι → ℝ) → ℝ) (j : ℕ) :
    tsupport ((ouGen M)^[j] G) ⊆ tsupport G := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply']; exact (ouGen_tsupport M _).trans ih

omit [Fintype ι] [DecidableEq ι] in
/-- A directional derivative vanishes off the topological support. -/
private lemma ouGen_pd_tsupport (G : (ι → ℝ) → ℝ) (v : ι → ℝ) :
    tsupport (fun z => fderiv ℝ G z v) ⊆ tsupport G := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra hzG
  apply hz
  have h1 : fderiv ℝ G z = 0 := by
    by_contra h
    exact hzG (support_fderiv_subset ℝ h)
  simp [h1]

omit [Fintype ι] [DecidableEq ι] in
/-- A directional derivative of a compactly supported function is compactly supported. -/
private lemma ouGen_pd_hcs {G : (ι → ℝ) → ℝ} (hG : HasCompactSupport G) (v : ι → ℝ) :
    HasCompactSupport (fun z => fderiv ℝ G z v) :=
  hG.mono' (subset_tsupport _ |>.trans (ouGen_pd_tsupport G v))

omit [DecidableEq ι] in
/-- `‖D^k ∂_v G(y)‖ ≤ ‖D^{k+1} G(y)‖ ‖v‖`. -/
private lemma ouGen_norm_pd {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (v y : ι → ℝ)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => fderiv ℝ G z v) y‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) G y‖ * ‖v‖ := by
  have hfun : (fun z => fderiv ℝ G z v) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ G := rfl
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ G) := hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_left _ hd.contDiffAt (by simp)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_comm]
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => ?_
  rw [mul_comm]
  exact L.le_opNorm v

omit [DecidableEq ι] in
/-- Leibniz rule against a coordinate:
`‖D^k (y_i H)(y)‖ ≤ |y_i| ‖D^k H(y)‖ + k ‖D^{k-1} H(y)‖`. -/
private lemma ouGen_norm_coord_mul {H : (ι → ℝ) → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (i : ι)
    (y : ι → ℝ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => z i * H z) y‖ ≤
      |y i| * ‖iteratedFDeriv ℝ k H y‖ + k * ‖iteratedFDeriv ℝ (k - 1) H y‖ := by
  set p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i with hpdef
  have hpf : (fun z : ι → ℝ => z i) = ⇑p := rfl
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun z : ι → ℝ => z i) := by rw [hpf]; exact p.contDiff
  have hfd : fderiv ℝ (fun z : ι → ℝ => z i) = fun _ => p := by
    rw [hpf]; funext z; exact p.fderiv
  have h0 : ‖iteratedFDeriv ℝ 0 (fun z : ι → ℝ => z i) y‖ = |y i| := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  have h1 : ‖iteratedFDeriv ℝ 1 (fun z : ι → ℝ => z i) y‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_one, hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul, hpdef, ContinuousLinearMap.proj_apply]
    exact norm_le_pi_norm z i
  have h2 : ∀ l : ℕ, ‖iteratedFDeriv ℝ (l + 2) (fun z : ι → ℝ => z i) y‖ = 0 := by
    intro l
    rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply,
      norm_zero]
  refine (norm_iteratedFDeriv_mul_le hp hH y (by exact_mod_cast le_top)).trans ?_
  rcases k with _ | m
  · simp [h0]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero (fun l _ => by
      rw [h2, mul_zero, zero_mul])]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, h0, Nat.choose_one_right,
      Nat.sub_zero, Nat.cast_add]
    have e1 : ‖iteratedFDeriv ℝ (0 + 1) (fun z : ι → ℝ => z i) y‖ ≤ 1 := h1
    have e2 : ‖iteratedFDeriv ℝ (m + 1 - (0 + 1)) H y‖ = ‖iteratedFDeriv ℝ m H y‖ := rfl
    simp only [e2]
    have hn : 0 ≤ ‖iteratedFDeriv ℝ m H y‖ := norm_nonneg _
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e1 hn]

/-- One application of the generator at a point of the unit box, `M ≥ 1`:
`‖D^k 𝓛G(y)‖ ≤ d (‖D^{k+2}G(y)‖ + ‖D^{k+1}G(y)‖ + k ‖D^k G(y)‖)`. -/
private lemma ouGen_norm_step (M : ℝ) (hM : 1 ≤ M) {G : (ι → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (ouGen M G) y‖ ≤ Fintype.card ι *
      (‖iteratedFDeriv ℝ (k + 2) G y‖ + ‖iteratedFDeriv ℝ (k + 1) G y‖ +
        k * ‖iteratedFDeriv ℝ k G y‖) := by
  have hA : ∀ j : ι, ContDiff ℝ (⊤ : ℕ∞)
      (fun z => fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z (Pi.single j 1)) :=
    fun j => ouGen_pd_smooth (ouGen_pd_smooth hG _) _
  have hB : ∀ j : ι, ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ G z (Pi.single j 1)) :=
    fun j => ouGen_pd_smooth hG _
  have hBj : ∀ j : ι, ContDiff ℝ (⊤ : ℕ∞) (fun z : ι → ℝ => z j * fderiv ℝ G z (Pi.single j 1)) :=
    fun j => (ouGen_coord_smooth j).mul (hB j)
  have hAj : ∀ j : ι, ContDiff ℝ (⊤ : ℕ∞) (fun z => M⁻¹ *
      fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z (Pi.single j 1)) :=
    fun j => contDiff_const.mul (hA j)
  have hkle : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [ouGen_eq_pd M hG, iteratedFDeriv_fun_sum_apply
    (fun j _ => ((hAj j).sub (hBj j)).contDiffAt.of_le hkle)]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsub := iteratedFDeriv_sub_apply (x := y) ((hAj j).contDiffAt.of_le hkle)
    ((hBj j).contDiffAt.of_le hkle)
  have hfun : (fun z => M⁻¹ * fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z
      (Pi.single j 1) - z j * fderiv ℝ G z (Pi.single j 1)) =
      (fun z => M⁻¹ * fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z (Pi.single j 1)) -
      (fun z : ι → ℝ => z j * fderiv ℝ G z (Pi.single j 1)) := rfl
  rw [hfun, hsub]
  refine (norm_sub_le _ _).trans ?_
  have hM0 : 0 < M := by linarith
  have hsm : (fun z => M⁻¹ * fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z
      (Pi.single j 1)) = fun z => M⁻¹ • fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z
      (Pi.single j 1) := rfl
  have he : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  have hT1 : ‖iteratedFDeriv ℝ k (fun z => M⁻¹ *
      fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z (Pi.single j 1)) y‖ ≤
      ‖iteratedFDeriv ℝ (k + 2) G y‖ := by
    rw [hsm, iteratedFDeriv_const_smul_apply' ((hA j).contDiffAt.of_le hkle), norm_smul]
    have h1 := ouGen_norm_pd (ouGen_pd_smooth hG (Pi.single j 1)) (Pi.single j 1) y k
    have h2 := ouGen_norm_pd hG (Pi.single j 1) y (k + 1)
    rw [he, mul_one] at h1 h2
    have hMi : ‖M⁻¹‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM0)]; exact inv_le_one_of_one_le₀ hM
    calc ‖M⁻¹‖ * _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1 + 1) G y‖ :=
          mul_le_mul hMi (h1.trans h2) (norm_nonneg _) zero_le_one
      _ = _ := by rw [one_mul]
  have hT2 : ‖iteratedFDeriv ℝ k (fun z : ι → ℝ => z j * fderiv ℝ G z (Pi.single j 1)) y‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) G y‖ + k * ‖iteratedFDeriv ℝ k G y‖ := by
    refine (ouGen_norm_coord_mul (hB j) j y k).trans ?_
    have h1 := ouGen_norm_pd hG (Pi.single j 1) y k
    rw [he, mul_one] at h1
    have h3 : (k : ℝ) * ‖iteratedFDeriv ℝ (k - 1) (fun z => fderiv ℝ G z (Pi.single j 1)) y‖ ≤
        k * ‖iteratedFDeriv ℝ k G y‖ := by
      rcases k with _ | m
      · simp
      · have h4 := ouGen_norm_pd hG (Pi.single j 1) y m
        rw [he, mul_one] at h4
        simpa using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (m + 1))
    have := mul_le_mul (hy j) h1 (norm_nonneg _) zero_le_one
    linarith
  linarith

/-- Iterated bound at a point of the unit box, `M ≥ 1`: if `‖D^m F(y)‖ ≤ B` for `m ≤ k + 2j`,
then `‖D^k 𝓛^j F(y)‖ ≤ (d (k + 2j))^j B`. -/
private lemma ouGen_iter_norm (M : ℝ) (hM : 1 ≤ M) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    ∀ (j k : ℕ) (B : ℝ), (∀ m ≤ k + 2 * j, ‖iteratedFDeriv ℝ m F y‖ ≤ B) →
      ‖iteratedFDeriv ℝ k ((ouGen M)^[j] F) y‖ ≤
        ((Fintype.card ι : ℝ) * ((k : ℝ) + 2 * j)) ^ j * B := by
  intro j
  induction j with
  | zero =>
    intro k B hB
    simpa using hB k (by omega)
  | succ j ih =>
    intro k B hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega))
    set d : ℝ := (Fintype.card ι : ℝ) with hd
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    rw [Function.iterate_succ_apply']
    refine (ouGen_norm_step M hM (ouGen_iter_smooth M hF j) y hy k).trans ?_
    have e2 := ih (k + 2) B (fun m hm => hB m (by omega))
    have e1 := ih (k + 1) B (fun m hm => hB m (by omega))
    have e0 := ih k B (fun m hm => hB m (by omega))
    set a : ℝ := (d * (((k + 2 : ℕ) : ℝ) + 2 * j)) ^ j with ha
    have ha0 : 0 ≤ a := pow_nonneg (mul_nonneg hd0 (by positivity)) _
    have ha1 : (d * (((k + 1 : ℕ) : ℝ) + 2 * j)) ^ j ≤ a :=
      pow_le_pow_left₀ (mul_nonneg hd0 (by positivity))
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) hd0) _
    have ha0' : (d * ((k : ℝ) + 2 * j)) ^ j ≤ a :=
      pow_le_pow_left₀ (mul_nonneg hd0 (by positivity))
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) hd0) _
    have f1 := e1.trans (mul_le_mul_of_nonneg_right ha1 hB0)
    have f0 := e0.trans (mul_le_mul_of_nonneg_right ha0' hB0)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsum : ‖iteratedFDeriv ℝ (k + 2) ((ouGen M)^[j] F) y‖ +
        ‖iteratedFDeriv ℝ (k + 1) ((ouGen M)^[j] F) y‖ +
        k * ‖iteratedFDeriv ℝ k ((ouGen M)^[j] F) y‖ ≤ ((k : ℝ) + 2) * (a * B) := by
      have := mul_le_mul_of_nonneg_left f0 hk0
      nlinarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hfin : ((k : ℝ) + 2) * (a * B) ≤ ((k : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) * (a * B) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ha0 hB0)
      push_cast; linarith
    have hpow : (d * ((k : ℝ) + 2 * ((j + 1 : ℕ) : ℝ))) ^ (j + 1) =
        d * ((k : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) * a := by
      rw [pow_succ, mul_comm, ha]
      congr 2
      push_cast; ring
    rw [hpow]
    calc d * (‖iteratedFDeriv ℝ (k + 2) ((ouGen M)^[j] F) y‖ +
          ‖iteratedFDeriv ℝ (k + 1) ((ouGen M)^[j] F) y‖ +
          k * ‖iteratedFDeriv ℝ k ((ouGen M)^[j] F) y‖)
        ≤ d * (((k : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) * (a * B)) :=
          mul_le_mul_of_nonneg_left (hsum.trans hfin) hd0
      _ = _ := by ring

end Calc

/-- The derivative of the centred Gaussian density: `ψ_v'(x) = -(x/v) ψ_v(x)`. -/
private lemma ouGen_hasDerivAt_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * (v : ℝ))) (-(x / v)) x := by
    have h0 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h1 := h0.neg.div_const (2 * (v : ℝ))
    simp only [sub_zero]
    convert h1 using 1
    field_simp
  have h2 := h.exp.const_mul (√(2 * Real.pi * v))⁻¹
  rw [gaussianPDFReal_def]
  convert h2 using 1
  ring

/-- The centred Gaussian density is continuous. -/
private lemma ouGen_continuous_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (gaussianPDFReal 0 v) :=
  continuous_iff_continuousAt.2 fun x => (ouGen_hasDerivAt_gaussianPDFReal hv x).continuousAt

section Root

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A compactly supported function restricted to a root line is compactly supported. -/
private lemma ouGen_hcs_update {Φ : (Option κ → ℝ) → ℝ} (hΦ : HasCompactSupport Φ)
    (y : Option κ → ℝ) : HasCompactSupport (fun s : ℝ => Φ (Function.update y none s)) := by
  obtain ⟨R, hR⟩ := hΦ.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun s hs => ?_
  refine image_eq_zero_of_notMem_tsupport fun hmem => hs ?_
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  calc ‖s‖ = ‖Function.update y none s none‖ := by simp
    _ ≤ ‖Function.update y none s‖ := norm_le_pi_norm _ none
    _ ≤ R := h1

/-- Integrability on a root line of a continuous compactly supported function against a
continuous density. -/
private lemma ouGen_int_update {Φ : (Option κ → ℝ) → ℝ} (hc : Continuous Φ)
    (hΦ : HasCompactSupport Φ) (y : Option κ → ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Integrable (fun s => Φ (Function.update y none s) * ρ s) :=
  ((hc.comp (continuous_const.update none continuous_id)).mul hρ).integrable_of_hasCompactSupport
    (ouGen_hcs_update hΦ y).mul_right

/-- The root part of the generator integrates to zero against `ψ_{M⁻¹}` on every root line
(Gaussian integration by parts in the root, §39.1.2). -/
private lemma ouGen_root_part (M : ℝ) (hM : 0 < M) {G : (Option κ → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hcs : HasCompactSupport G) (y : Option κ → ℝ) :
    ∫ s, (M⁻¹ * fderiv ℝ (fun z => fderiv ℝ G z (Pi.single none 1)) (Function.update y none s)
        (Pi.single none 1) - s * fderiv ℝ G (Function.update y none s) (Pi.single none 1)) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0 := by
  set e : Option κ → ℝ := Pi.single none 1 with he
  set ρ := gaussianPDFReal 0 (Real.toNNReal M⁻¹) with hρdef
  set G1 : (Option κ → ℝ) → ℝ := fun z => fderiv ℝ G z e with hG1def
  set G2 : (Option κ → ℝ) → ℝ := fun z => fderiv ℝ G1 z e with hG2def
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by simp [hM]
  have hvM : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) = M⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hM.le)
  have hρ : ∀ s, HasDerivAt ρ (-(M * s) * ρ s) s := by
    intro s
    have := ouGen_hasDerivAt_gaussianPDFReal hv s
    rw [hvM] at this
    convert this using 2
    field_simp
  have hρc : Continuous ρ := ouGen_continuous_gaussianPDFReal hv
  have hG1 : ContDiff ℝ (⊤ : ℕ∞) G1 := ouGen_pd_smooth hG e
  have hG2 : ContDiff ℝ (⊤ : ℕ∞) G2 := ouGen_pd_smooth hG1 e
  have hd1 : ∀ s, HasDerivAt (fun s => G1 (Function.update y none s))
      (G2 (Function.update y none s)) s := fun s =>
    ((hG1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update y none s)
  set f : ℝ → ℝ := fun s => G1 (Function.update y none s) * ρ s with hfdef
  set f' : ℝ → ℝ := fun s => G2 (Function.update y none s) * ρ s +
    G1 (Function.update y none s) * (-(M * s) * ρ s) with hf'def
  have hf : ∀ s, HasDerivAt f (f' s) s := fun s => (hd1 s).mul (hρ s)
  have hcs1 : HasCompactSupport (fun s : ℝ => G1 (Function.update y none s)) :=
    ouGen_hcs_update (ouGen_pd_hcs hcs e) y
  have hcs2 : HasCompactSupport (fun s : ℝ => G2 (Function.update y none s)) :=
    ouGen_hcs_update (ouGen_pd_hcs (ouGen_pd_hcs hcs e) e) y
  have hcu : Continuous (fun s : ℝ => Function.update y none s) :=
    continuous_const.update none continuous_id
  have hf'i : Integrable f' := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hG2.continuous.comp hcu).mul hρc).add
        ((hG1.continuous.comp hcu).mul ((continuous_const.mul continuous_id).neg.mul hρc))
    · exact hcs2.mul_right.add hcs1.mul_right
  have hfi : Integrable f :=
    ((hG1.continuous.comp hcu).mul hρc).integrable_of_hasCompactSupport hcs1.mul_right
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hf hf'i hfi
  calc _ = ∫ s, M⁻¹ * f' s := by
        congr 1; funext s
        simp only [hf'def, hG2def, hG1def]
        field_simp
        ring
    _ = 0 := by rw [integral_const_mul, h0, mul_zero]

/-- Directional derivatives in a nonroot coordinate keep a vanishing root marginal. -/
private lemma ouGen_nonroot_pd {Φ : (Option κ → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hcs : HasCompactSupport Φ) {ρ : ℝ → ℝ} (hρi : Integrable ρ) (hρc : Continuous ρ)
    (h0 : ∀ y, ∫ s, Φ (Function.update y none s) * ρ s = 0) (k : κ) (y : Option κ → ℝ) :
    ∫ s, fderiv ℝ Φ (Function.update y none s) (Pi.single (some k) 1) * ρ s = 0 := by
  set w : Option κ → ℝ := Pi.single (some k) 1 with hw
  have hupd : ∀ t s : ℝ, Function.update (y + t • w) none s = Function.update y none s + t • w := by
    intro t s; funext i
    rcases i with _ | j
    · simp [hw]
    · simp [hw]
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖fderiv ℝ Φ z w‖ ≤ C :=
    (ouGen_pd_smooth hΦ w).continuous.bounded_above_of_compact_support (ouGen_pd_hcs hcs w)
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hcu : Continuous (fun s : ℝ => Function.update y none s) :=
    continuous_const.update none continuous_id
  have hFc : ∀ t : ℝ, Continuous (fun s => Φ (Function.update y none s + t • w) * ρ s) :=
    fun t => (hΦ.continuous.comp (hcu.add continuous_const)).mul hρc
  have hF'c : Continuous (fun s => fderiv ℝ Φ (Function.update y none s + (0 : ℝ) • w) w * ρ s) :=
    ((ouGen_pd_smooth hΦ w).continuous.comp (hcu.add continuous_const)).mul hρc
  have hF0 : Integrable (fun s => Φ (Function.update y none s + (0 : ℝ) • w) * ρ s) := by
    simp only [zero_smul, add_zero]
    exact ouGen_int_update hΦ.continuous hcs y hρc
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := fun t s => Φ (Function.update y none s + t • w) * ρ s)
    (F' := fun t s => fderiv ℝ Φ (Function.update y none s + t • w) w * ρ s)
    (bound := fun s => C * ‖ρ s‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hFc t).aestronglyMeasurable) hF0
    hF'c.aestronglyMeasurable
    (ae_of_all _ fun s t _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    (hρi.norm.const_mul C)
    (ae_of_all _ fun s t _ => by
      have h1 : HasDerivAt (fun t : ℝ => Function.update y none s + t • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add (Function.update y none s)
      exact ((hΦd _).hasFDerivAt.comp_hasDerivAt t h1).mul_const (ρ s))
  have hconst : (fun t : ℝ => ∫ s, Φ (Function.update y none s + t • w) * ρ s) = fun _ => 0 := by
    funext t; rw [← h0 (y + t • w)]; simp only [hupd]
  rw [hconst] at key
  have := key.2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa using this

/-- One application of the generator keeps a vanishing root marginal. -/
private lemma ouGen_root_step (M : ℝ) (hM : 0 < M) {G : (Option κ → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hcs : HasCompactSupport G)
    (h0 : ∀ y, ∫ s, G (Function.update y none s) * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    (y : Option κ → ℝ) :
    ∫ s, ouGen M G (Function.update y none s) * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0 := by
  set ρ := gaussianPDFReal 0 (Real.toNNReal M⁻¹) with hρdef
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by simp [hM]
  have hρc : Continuous ρ := ouGen_continuous_gaussianPDFReal hv
  have hρi : Integrable ρ := integrable_gaussianPDFReal 0 _
  have hT : ∀ j : Option κ, Integrable (fun s =>
      (M⁻¹ * fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) (Function.update y none s)
        (Pi.single j 1) - Function.update y none s j *
        fderiv ℝ G (Function.update y none s) (Pi.single j 1)) * ρ s) := by
    intro j
    have hc : Continuous (fun z : Option κ → ℝ => M⁻¹ *
        fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z (Pi.single j 1) -
        z j * fderiv ℝ G z (Pi.single j 1)) :=
      (continuous_const.mul (ouGen_pd_smooth (ouGen_pd_smooth hG _) _).continuous).sub
        ((continuous_apply j).mul (ouGen_pd_smooth hG _).continuous)
    have hcsj : HasCompactSupport (fun z : Option κ → ℝ => M⁻¹ *
        fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) z (Pi.single j 1) -
        z j * fderiv ℝ G z (Pi.single j 1)) :=
      ((ouGen_pd_hcs (ouGen_pd_hcs hcs _) _).mul_left (f := fun _ => M⁻¹)).sub
        ((ouGen_pd_hcs hcs _).mul_left (f := fun z : Option κ → ℝ => z j))
    exact ouGen_int_update hc hcsj y hρc
  rw [ouGen_eq_pd M hG]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => hT j, Fintype.sum_option]
  simp only [Function.update_self]
  rw [ouGen_root_part M hM hG hcs y, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Function.update_of_ne (Option.some_ne_none _)]
  have hB := ouGen_nonroot_pd hG hcs hρi hρc h0 k
  have hA := ouGen_nonroot_pd (ouGen_pd_smooth hG _) (ouGen_pd_hcs hcs _) hρi hρc hB k y
  have hAi : Integrable (fun s => fderiv ℝ (fun z => fderiv ℝ G z (Pi.single (some k) 1))
      (Function.update y none s) (Pi.single (some k) 1) * ρ s) :=
    ouGen_int_update (ouGen_pd_smooth (ouGen_pd_smooth hG _) _).continuous
      (ouGen_pd_hcs (ouGen_pd_hcs hcs _) _) y hρc
  have hBi : Integrable (fun s => fderiv ℝ G (Function.update y none s) (Pi.single (some k) 1) *
      ρ s) :=
    ouGen_int_update (ouGen_pd_smooth hG _).continuous (ouGen_pd_hcs hcs _) y hρc
  calc _ = ∫ s, (M⁻¹ * (fderiv ℝ (fun z => fderiv ℝ G z (Pi.single (some k) 1))
          (Function.update y none s) (Pi.single (some k) 1) * ρ s) -
        y (some k) * (fderiv ℝ G (Function.update y none s) (Pi.single (some k) 1) * ρ s)) := by
        congr 1; funext s; ring
    _ = 0 := by
        rw [integral_sub (hAi.const_mul _) (hBi.const_mul _), integral_const_mul,
          integral_const_mul, hA, hB y]
        ring

end Root


section Mehler

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A continuous function that vanishes wherever a compactly supported function vanishes is
integrable. -/
private lemma ouGen_int_of_hcs {f Q : (ι → ℝ) → ℝ} (hf : Continuous f) (hQ : HasCompactSupport Q)
    (h : ∀ w, Q w = 0 → f w = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (hQ.mono fun w hw hq => hw (h w hq))

/-- A linear form on `ℝ^ι` in coordinates: `L v = Σ_i v_i L(e_i)`. -/
private lemma ouGen_clm_expand (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Pi.single i (v i) : ι → ℝ) = v i • (Pi.single i 1 : ι → ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h, map_smul, smul_eq_mul]

omit [DecidableEq ι] in
/-- The product of standard Gaussian laws has density `w ↦ Π_i ψ_1(w_i)`. -/
private lemma ouGen_pi_std_eq_withDensity :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      volume.withDensity fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 1)) :=
    fun i => (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) x :=
    fun i x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 1 y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply 0 one_ne_zero, ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx, gaussianPDF]
  · simp [Set.indicator_of_notMem hx]

omit [DecidableEq ι] in
/-- Integrals against the product of standard Gaussian laws as Lebesgue integrals. -/
private lemma ouGen_integral_pi_std (h : (ι → ℝ) → ℝ) :
    ∫ w, h w ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ w, h w * ∏ i, gaussianPDFReal 0 1 (w i) := by
  rw [ouGen_pi_std_eq_withDensity, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext w
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _),
    smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- For `s > 0` the Mehler semigroup is an integral against the standard Gaussian density:
`P_s h(y) = ∫ h(e^{-s} y + √((1 - e^{-2s})/M) w) Π_i ψ_1(w_i) dw`. -/
private lemma ouGen_semigroup_std (M : ℝ) (hM : 0 < M) {s : ℝ} (hs : 0 < s)
    (h : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    ouSemigroup M s h y = ∫ w, h (Real.exp (-s) • y + √((1 - Real.exp (-(2 * s))) / M) • w) *
      ∏ i, gaussianPDFReal 0 1 (w i) := by
  unfold ouSemigroup
  set v := (1 - Real.exp (-(2 * s))) / M with hvdef
  have hv : 0 < v := div_pos (by rw [sub_pos, Real.exp_lt_one_iff]; linarith) hM
  set σ := √v with hσdef
  have hσ : σ ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have h1 : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 (Real.toNNReal v) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [hσdef, Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  have h2 : Measure.pi (fun _ : ι => gaussianReal 0 (Real.toNNReal v)) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map (Homeomorph.smulOfNeZero σ hσ) := by
    have h3 := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ => (σ * ·))
      (fun _ => (continuous_const.mul continuous_id).measurable.aemeasurable)
    simp only [h1] at h3
    rw [← h3]
    rfl
  rw [h2, (Homeomorph.smulOfNeZero σ hσ).measurableEmbedding.integral_map]
  exact ouGen_integral_pi_std _

omit [Fintype ι] [DecidableEq ι] in
/-- Compact support survives the affine change of variables `w ↦ b + σ w`, `σ ≠ 0`. -/
private lemma ouGen_hcs_affine {Φ : (ι → ℝ) → ℝ} (hΦ : HasCompactSupport Φ) (b : ι → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) : HasCompactSupport (fun w => Φ (b + σ • w)) :=
  hΦ.comp_homeomorph ((Homeomorph.smulOfNeZero σ hσ).trans (Homeomorph.addLeft b))

omit [DecidableEq ι] in
/-- The standard Gaussian density on `ℝ^ι` is smooth. -/
private lemma ouGen_std_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (w i)) := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]; fun_prop
  exact contDiff_prod fun i _ => hψ.comp (ouGen_coord_smooth i)

omit [DecidableEq ι] in
/-- The standard Gaussian density on `ℝ^ι` is integrable. -/
private lemma ouGen_std_integrable :
    Integrable (fun w : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (w i)) :=
  Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
    fun _ => integrable_gaussianPDFReal 0 1

/-- `∂_i g(w) = -w_i g(w)` for the standard Gaussian density `g`. -/
private lemma ouGen_std_fderiv (w : ι → ℝ) (i : ι) :
    fderiv ℝ (fun w : ι → ℝ => ∏ j, gaussianPDFReal 0 1 (w j)) w (Pi.single i 1) =
      -(w i) * ∏ j, gaussianPDFReal 0 1 (w j) := by
  set g := fun w : ι → ℝ => ∏ j, gaussianPDFReal 0 1 (w j) with hg
  set K := ∏ j ∈ Finset.univ.erase i, gaussianPDFReal 0 1 (w j) with hK
  have hw : g w = gaussianPDFReal 0 1 (w i) * K := by
    rw [hg, hK]; exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hline : ∀ t : ℝ, g (w + t • Pi.single i 1) = gaussianPDFReal 0 1 (w i + t) * K := by
    intro t
    simp only [hg]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
  have h1 : HasDerivAt (fun t : ℝ => g (w + t • Pi.single i 1)) (fderiv ℝ g w (Pi.single i 1))
      0 := by
    have hd : HasDerivAt (fun t : ℝ => w + t • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add w
    exact ((ouGen_std_contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hd (by simp)
  have h2 : HasDerivAt (fun t : ℝ => g (w + t • Pi.single i 1)) (-(w i) * g w) 0 := by
    simp only [hline]
    have h3 := ((ouGen_hasDerivAt_gaussianPDFReal one_ne_zero (w i + 0)).comp_const_add
      (w i) 0).mul_const K
    convert h3 using 1
    rw [hw]
    simp only [add_zero, NNReal.coe_one, div_one]
    ring
  exact h1.unique h2

/-- Gaussian integration by parts in the coordinate `i` after the change of variables
`w ↦ b + σ w`: `∫ w_i Φ(b + σ w) g(w) dw = σ ∫ ∂_iΦ(b + σ w) g(w) dw`. -/
private lemma ouGen_gauss_ibp {Φ : (ι → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hcs : HasCompactSupport Φ) (b : ι → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (i : ι) :
    ∫ w, w i * Φ (b + σ • w) * ∏ j, gaussianPDFReal 0 1 (w j) =
      σ * ∫ w, fderiv ℝ Φ (b + σ • w) (Pi.single i 1) * ∏ j, gaussianPDFReal 0 1 (w j) := by
  set g := fun w : ι → ℝ => ∏ j, gaussianPDFReal 0 1 (w j) with hg
  set P := fun w : ι → ℝ => Φ (b + σ • w) with hP
  set Q := fun w : ι → ℝ => fderiv ℝ Φ (b + σ • w) (Pi.single i 1) with hQ
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hA : ∀ w, HasFDerivAt (fun w : ι → ℝ => b + σ • w)
      (σ • ContinuousLinearMap.id ℝ (ι → ℝ)) w :=
    fun w => ((hasFDerivAt_id w).const_smul σ).const_add b
  have hPd : ∀ w, HasFDerivAt P
      ((fderiv ℝ Φ (b + σ • w)).comp (σ • ContinuousLinearMap.id ℝ (ι → ℝ))) w :=
    fun w => (hΦd _).hasFDerivAt.comp w (hA w)
  have hPfd : ∀ w, fderiv ℝ P w (Pi.single i 1) = σ * Q w := by
    intro w
    rw [(hPd w).fderiv]
    simp [hQ]
  have hgfd : ∀ w, fderiv ℝ g w (Pi.single i 1) = -(w i) * g w :=
    fun w => ouGen_std_fderiv w i
  have hgc : Continuous g := ouGen_std_contDiff.continuous
  have hcA : Continuous (fun w : ι → ℝ => b + σ • w) := by fun_prop
  have hPc : Continuous P := hΦ.continuous.comp hcA
  have hQc : Continuous Q := (ouGen_pd_smooth hΦ _).continuous.comp hcA
  have hPcs : HasCompactSupport P := ouGen_hcs_affine hcs b hσ
  have hQcs : HasCompactSupport Q := ouGen_hcs_affine (ouGen_pd_hcs hcs _) b hσ
  have hint1 : Integrable (fun w => fderiv ℝ P w (Pi.single i 1) * g w) := by
    simp_rw [hPfd]
    exact ouGen_int_of_hcs ((continuous_const.mul hQc).mul hgc) hQcs
      fun w hw => by simp [hw]
  have hint2 : Integrable (fun w => P w * fderiv ℝ g w (Pi.single i 1)) := by
    simp_rw [hgfd]
    exact ouGen_int_of_hcs (hPc.mul ((continuous_apply i).neg.mul hgc)) hPcs
      fun w hw => by simp [hw]
  have hint3 : Integrable (fun w => P w * g w) :=
    ouGen_int_of_hcs (hPc.mul hgc) hPcs fun w hw => by simp [hw]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2 hint3
    (fun w _ => (hPd w).differentiableAt)
    (fun w _ => (ouGen_std_contDiff.differentiable (by simp)) w)
  simp_rw [hPfd, hgfd] at key
  have e1 : ∫ w, w i * P w * g w = -∫ w, P w * (-(w i) * g w) := by
    rw [← integral_neg]
    congr 1
    funext w
    ring
  rw [e1, key, neg_neg, ← integral_const_mul]
  congr 1
  funext w
  ring

omit [DecidableEq ι] in
/-- Differentiation under the integral of `t ↦ ∫ F(a(t) y + σ(t) w) g(w) dw` for smooth compactly
supported `F`, when `|a|, |a'| ≤ 1`, `σ > 0` and `|σ'| ≤ K σ` near `s`. -/
private lemma ouGen_deriv_std {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hcs : HasCompactSupport F) (y : ι → ℝ) {a σ a' σ' : ℝ → ℝ} {S : Set ℝ} {s K : ℝ}
    (hS : S ∈ nhds s) (hsS : s ∈ S) (ha : ∀ t ∈ S, HasDerivAt a (a' t) t)
    (hσd : ∀ t ∈ S, HasDerivAt σ (σ' t) t) (hσ : ∀ t ∈ S, 0 < σ t) (ha1 : ∀ t ∈ S, |a t| ≤ 1)
    (ha'1 : ∀ t ∈ S, |a' t| ≤ 1) (hσ' : ∀ t ∈ S, |σ' t| ≤ K * σ t) :
    Integrable (fun w => fderiv ℝ F (a s • y + σ s • w) (a' s • y + σ' s • w) *
        ∏ i, gaussianPDFReal 0 1 (w i)) ∧
      HasDerivAt (fun t => ∫ w, F (a t • y + σ t • w) * ∏ i, gaussianPDFReal 0 1 (w i))
        (∫ w, fderiv ℝ F (a s • y + σ s • w) (a' s • y + σ' s • w) *
          ∏ i, gaussianPDFReal 0 1 (w i)) s := by
  set g := fun w : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (w i) with hg
  have hgc : Continuous g := ouGen_std_contDiff.continuous
  have hgi : Integrable g := ouGen_std_integrable
  have hg0 : ∀ w, 0 ≤ g w := fun w => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hFc1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  obtain ⟨C0, hC0⟩ := hF.continuous.bounded_above_of_compact_support hcs
  obtain ⟨C1, hC1⟩ := hFc1.bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 0 with hRdef
  have hR : tsupport F ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hK : 0 ≤ K := (mul_nonneg_iff_of_pos_right (hσ s hsS)).mp
    ((abs_nonneg _).trans (hσ' s hsS))
  set B := C1 * (‖y‖ + K * (R + ‖y‖)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hcX : ∀ t, Continuous (fun w : ι → ℝ => a t • y + σ t • w) := fun t => by fun_prop
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
    (F := fun t w => F (a t • y + σ t • w) * g w)
    (F' := fun t w => fderiv ℝ F (a t • y + σ t • w) (a' t • y + σ' t • w) * g w)
    (bound := fun w => B * g w) hS
    (Filter.Eventually.of_forall fun t =>
      ((hF.continuous.comp (hcX t)).mul hgc).aestronglyMeasurable)
    (hgi.bdd_mul (c := C0) (hF.continuous.comp (hcX s)).aestronglyMeasurable
      (ae_of_all _ fun w => hC0 _))
    ((Continuous.clm_apply (𝕜 := ℝ) (hFc1.comp (hcX s))
      (show Continuous (fun w : ι → ℝ => a' s • y + σ' s • w) by fun_prop)).mul
        hgc).aestronglyMeasurable
    (ae_of_all _ fun w t ht => ?_) (hgi.const_mul B)
    (ae_of_all _ fun w t ht => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (hg0 w)]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 w)
    by_cases hX : a t • y + σ t • w ∈ tsupport F
    · have hXR : ‖a t • y + σ t • w‖ ≤ R := mem_closedBall_zero_iff.1 (hR hX)
      have hσw : σ t * ‖w‖ ≤ R + ‖y‖ := by
        have he : σ t • w = (a t • y + σ t • w) - a t • y := by abel
        have hay : ‖a t • y‖ ≤ ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (ha1 t ht)
        calc σ t * ‖w‖ = ‖σ t • w‖ := by rw [norm_smul, Real.norm_of_nonneg (hσ t ht).le]
          _ = ‖(a t • y + σ t • w) - a t • y‖ := by rw [← he]
          _ ≤ ‖a t • y + σ t • w‖ + ‖a t • y‖ := norm_sub_le _ _
          _ ≤ R + ‖y‖ := add_le_add hXR hay
      have hv : ‖a' t • y + σ' t • w‖ ≤ ‖y‖ + K * (R + ‖y‖) := by
        calc ‖a' t • y + σ' t • w‖ ≤ ‖a' t • y‖ + ‖σ' t • w‖ := norm_add_le _ _
          _ = |a' t| * ‖y‖ + |σ' t| * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * ‖y‖ + (K * σ t) * ‖w‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (ha'1 t ht) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hσ' t ht) (norm_nonneg _))
          _ ≤ ‖y‖ + K * (R + ‖y‖) := by
            rw [one_mul, mul_assoc]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hσw hK)
      calc ‖fderiv ℝ F (a t • y + σ t • w) (a' t • y + σ' t • w)‖
          ≤ ‖fderiv ℝ F (a t • y + σ t • w)‖ * ‖a' t • y + σ' t • w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C1 * (‖y‖ + K * (R + ‖y‖)) := mul_le_mul (hC1 _) hv (norm_nonneg _) hC1'
    · have h0 : fderiv ℝ F (a t • y + σ t • w) = 0 := by
        by_contra h
        exact hX (support_fderiv_subset ℝ h)
      simpa [h0] using hB0
  · have hX : HasDerivAt (fun t => a t • y + σ t • w) (a' t • y + σ' t • w) t :=
      ((ha t ht).smul_const y).add ((hσd t ht).smul_const w)
    exact ((hFd _).hasFDerivAt.comp_hasDerivAt t hX).mul_const (g w)

/-- The time derivative of the standard Gaussian form is the generator under the integral:
if `dσ σ = M⁻¹ - σ²` then `∫ DF(x)(-a y + dσ w) g = ∫ 𝓛F(x) g` with `x = a y + σ w`. -/
private lemma ouGen_deriv_identity (M : ℝ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hcs : HasCompactSupport F) (y : ι → ℝ) {a σ dσ : ℝ} (hσ : σ ≠ 0)
    (hrel : dσ * σ = M⁻¹ - σ ^ 2)
    (hint : Integrable (fun w => fderiv ℝ F (a • y + σ • w) (-a • y + dσ • w) *
      ∏ i, gaussianPDFReal 0 1 (w i))) :
    ∫ w, fderiv ℝ F (a • y + σ • w) (-a • y + dσ • w) * ∏ i, gaussianPDFReal 0 1 (w i) =
      ∫ w, ouGen M F (a • y + σ • w) * ∏ i, gaussianPDFReal 0 1 (w i) := by
  set b := a • y with hb
  have hgc : Continuous (fun w : ι → ℝ => ∏ j, gaussianPDFReal 0 1 (w j)) :=
    ouGen_std_contDiff.continuous
  have hcA : Continuous (fun w : ι → ℝ => b + σ • w) := by fun_prop
  have hLc : HasCompactSupport (ouGen M F) := hcs.mono' ((subset_tsupport _).trans
    (ouGen_tsupport M F))
  have hRi : Integrable (fun w => ouGen M F (b + σ • w) * ∏ j, gaussianPDFReal 0 1 (w j)) :=
    ouGen_int_of_hcs (((ouGen_smooth M hF).continuous.comp hcA).mul hgc)
      (ouGen_hcs_affine hLc b hσ) fun w hw => by simp [hw]
  have hPi : ∀ i : ι, Integrable (fun w => w i * fderiv ℝ F (b + σ • w) (Pi.single i 1) *
      ∏ j, gaussianPDFReal 0 1 (w j)) :=
    fun i => ouGen_int_of_hcs
      (((continuous_apply i).mul ((ouGen_pd_smooth hF _).continuous.comp hcA)).mul hgc)
      (ouGen_hcs_affine (ouGen_pd_hcs hcs (Pi.single i 1)) b hσ) fun w hw => by simp [hw]
  have hQi : ∀ i : ι, Integrable (fun w => fderiv ℝ (fun z => fderiv ℝ F z (Pi.single i 1))
      (b + σ • w) (Pi.single i 1) * ∏ j, gaussianPDFReal 0 1 (w j)) :=
    fun i => ouGen_int_of_hcs
      (((ouGen_pd_smooth (ouGen_pd_smooth hF _) _).continuous.comp hcA).mul hgc)
      (ouGen_hcs_affine (ouGen_pd_hcs (ouGen_pd_hcs hcs (Pi.single i 1)) (Pi.single i 1)) b hσ)
      fun w hw => by simp [hw]
  have hpt : ∀ w, fderiv ℝ F (b + σ • w) (-a • y + dσ • w) * (∏ j, gaussianPDFReal 0 1 (w j)) -
      ouGen M F (b + σ • w) * ∏ j, gaussianPDFReal 0 1 (w j) = ∑ i, (dσ + σ) *
        (w i * fderiv ℝ F (b + σ • w) (Pi.single i 1) * (∏ j, gaussianPDFReal 0 1 (w j)) - σ *
          (fderiv ℝ (fun z => fderiv ℝ F z (Pi.single i 1)) (b + σ • w) (Pi.single i 1) *
            ∏ j, gaussianPDFReal 0 1 (w j))) := by
    intro w
    rw [ouGen_eq_pd M hF, ouGen_clm_expand (fderiv ℝ F _), Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hM' : M⁻¹ = dσ * σ + σ ^ 2 := by linarith
    rw [hM']
    ring
  rw [← sub_eq_zero, ← integral_sub hint hRi]
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, integral_sub (hPi i) ((hQi i).const_mul σ), integral_const_mul,
      ouGen_gauss_ibp (ouGen_pd_smooth hF _) (ouGen_pd_hcs hcs _) b hσ i]
    ring
  · intro i _
    exact ((hPi i).sub ((hQi i).const_mul σ)).const_mul _

end Mehler

section OU

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `d/ds P_s F = P_s 𝓛 F` for smooth compactly supported `F`. -/
theorem ou_deriv (M : ℝ) (hM : 0 < M) (F : (ι → ℝ) → ℝ) (hF : ∀ n : ℕ, ContDiff ℝ n F)
    (hcs : HasCompactSupport F) (s : ℝ) (hs : 0 < s) (y : ι → ℝ) :
    HasDerivAt (fun s' => ouSemigroup M s' F y) (ouSemigroup M s (ouGen M F) y) s := by
  have hF' : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty.mpr hF
  set S : Set ℝ := Set.Ioi (s / 2) with hSdef
  have hv : ∀ t, 0 < t → 0 < (1 - Real.exp (-(2 * t))) / M := fun t ht =>
    div_pos (by rw [sub_pos, Real.exp_lt_one_iff]; linarith) hM
  have hσpos : ∀ t ∈ S, 0 < √((1 - Real.exp (-(2 * t))) / M) := fun t ht =>
    Real.sqrt_pos.2 (hv t (by simp only [hSdef, Set.mem_Ioi] at ht; linarith))
  have ha : ∀ t ∈ S, HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := fun t _ => by
    simpa using (hasDerivAt_neg t).exp
  have hvd : ∀ t, HasDerivAt (fun t => (1 - Real.exp (-(2 * t))) / M)
      (2 * Real.exp (-(2 * t)) / M) t := by
    intro t
    have := (((hasDerivAt_id' t).const_mul 2).neg.exp.const_sub 1).div_const M
    convert this using 1
    simp only [Pi.neg_apply]
    ring
  have hσd : ∀ t ∈ S, HasDerivAt (fun t => √((1 - Real.exp (-(2 * t))) / M))
      (2 * Real.exp (-(2 * t)) / M / (2 * √((1 - Real.exp (-(2 * t))) / M))) t :=
    fun t ht => (hvd t).sqrt (hv t (by simp only [hSdef, Set.mem_Ioi] at ht; linarith)).ne'
  have ha1 : ∀ t ∈ S, |Real.exp (-t)| ≤ 1 := by
    intro t ht
    simp only [hSdef, Set.mem_Ioi] at ht
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  have ha'1 : ∀ t ∈ S, |-Real.exp (-t)| ≤ 1 := fun t ht => by rw [abs_neg]; exact ha1 t ht
  have hc : 0 < 1 - Real.exp (-s) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hσ' : ∀ t ∈ S, |2 * Real.exp (-(2 * t)) / M / (2 * √((1 - Real.exp (-(2 * t))) / M))| ≤
      (1 / (1 - Real.exp (-s))) * √((1 - Real.exp (-(2 * t))) / M) := by
    intro t ht
    have hσt := hσpos t ht
    simp only [hSdef, Set.mem_Ioi] at ht
    set σt := √((1 - Real.exp (-(2 * t))) / M) with hσtdef
    have hsq : σt ^ 2 = (1 - Real.exp (-(2 * t))) / M := Real.sq_sqrt (hv t (by linarith)).le
    have he : Real.exp (-(2 * t)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
    have he0 := Real.exp_pos (-(2 * t))
    have hs1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by positivity)]
    have h1 : 2 * Real.exp (-(2 * t)) / M / (2 * σt) = Real.exp (-(2 * t)) / (M * σt) := by
      field_simp
    have h2 : 1 / (1 - Real.exp (-s)) * σt * (M * σt) =
        (1 - Real.exp (-(2 * t))) / (1 - Real.exp (-s)) := by
      rw [show 1 / (1 - Real.exp (-s)) * σt * (M * σt) = M * σt ^ 2 / (1 - Real.exp (-s)) by
        ring, hsq]
      field_simp
    rw [h1, div_le_iff₀ (by positivity), h2, le_div_iff₀ hc]
    nlinarith [mul_nonneg (sub_nonneg.2 he) (by linarith : (0 : ℝ) ≤ 2 - Real.exp (-s)),
      sq_nonneg (1 - Real.exp (-s))]
  have hsS : s ∈ S := by simp only [hSdef, Set.mem_Ioi]; linarith
  obtain ⟨hint, hderiv⟩ := ouGen_deriv_std hF' hcs y (Ioi_mem_nhds (by linarith)) hsS ha hσd
    hσpos ha1 ha'1 hσ'
  have hσs := hσpos s hsS
  have hrel : 2 * Real.exp (-(2 * s)) / M / (2 * √((1 - Real.exp (-(2 * s))) / M)) *
      √((1 - Real.exp (-(2 * s))) / M) = M⁻¹ - √((1 - Real.exp (-(2 * s))) / M) ^ 2 := by
    rw [Real.sq_sqrt (hv s hs).le]
    field_simp
    ring
  have hid := ouGen_deriv_identity M hF' hcs y hσs.ne' hrel hint
  rw [hid] at hderiv
  rw [ouGen_semigroup_std M hM hs]
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact ouGen_semigroup_std M hM ht F y

/-- Every power of the generator keeps a vanishing root marginal (Gaussian integration by
parts in the root, §39.1.2). -/
theorem ou_root_ibp {κ : Type*} [Fintype κ] [DecidableEq κ] (M : ℝ) (hM : 0 < M)
    (G : (Option κ → ℝ) → ℝ) (hG : ∀ n : ℕ, ContDiff ℝ n G) (hcs : HasCompactSupport G)
    (h0 : ∀ y, ∫ s, G (Function.update y none s) * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    (j : ℕ) (y : Option κ → ℝ) :
    ∫ s, (ouGen M)^[j] G (Function.update y none s) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0 := by
  induction j generalizing G with
  | zero => simpa using h0 y
  | succ j ih =>
    have hG' : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_infty.mpr hG
    rw [Function.iterate_succ_apply]
    exact ih (ouGen M G) (fun n => (ouGen_smooth M hG').of_le (by exact_mod_cast le_top))
      (hcs.mono' ((subset_tsupport _).trans (ouGen_tsupport M G)))
      (fun y => ouGen_root_step M hM hG' hcs h0 y)

end OU

/-- One more generator costs `C d (1 + j)²` in the sum of coefficients on the unit box:
`|𝓛^j F(y)| ≤ (C (d + 1) (1 + j)²)^j max_{k ≤ 2j} ‖D^k F(y)‖`, §39.1.2. -/
theorem gen_iter_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ), 1 ≤ M →
      ∀ F : (ι → ℝ) → ℝ, (∀ n : ℕ, ContDiff ℝ n F) → tsupport F ⊆ {y | ∀ i, |y i| ≤ 1} →
      ∀ (j : ℕ) (y : ι → ℝ) (B : ℝ), (∀ k ≤ 2 * j, ‖iteratedFDeriv ℝ k F y‖ ≤ B) →
        |(ouGen M)^[j] F y| ≤ (C * (Fintype.card ι + 1) * (1 + j) ^ 2) ^ j * B := by
  refine ⟨1, one_pos, ?_⟩
  intro ι _ _ M hM F hF hsupp j y B hB
  have hF' : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty.mpr hF
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  by_cases hy : y ∈ tsupport F
  · have hbox : ∀ i, |y i| ≤ 1 := hsupp hy
    have h := ouGen_iter_norm M hM hF' y hbox j 0 B (fun m hm => hB m (by omega))
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ j) hB0)
    push_cast
    nlinarith [mul_nonneg hd0 hj0, mul_nonneg hd0 (mul_nonneg hj0 hj0)]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hy (ouGen_iter_tsupport M F j h), abs_zero]
    positivity

end Anderson2D.Sampling
