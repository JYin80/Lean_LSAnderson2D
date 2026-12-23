module

public import Anderson2D.Sampling.OUGen

/-!
# The truncated reverse flow, §39.1.2

The truncated reversed series `Q_* F = Σ_{j ≤ J} (-t 𝓛)^j F / j!`, its sup bound, and the error
of the truncated reverse flow with the control of its negative set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

section Reverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Q_* F = Σ_{j ≤ J} (-t 𝓛)^j F / j!`. -/
def revSeries (M t : ℝ) (J : ℕ) (F : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (-t) ^ j / (j.factorial : ℝ) * (ouGen M)^[j] F y

omit [DecidableEq ι] in
/-- A coordinate is smooth. -/
private lemma reverseFlow_coord_smooth (j : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → ℝ => x j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contDiff

omit [DecidableEq ι] in
/-- A smooth function has a smooth directional derivative. -/
private lemma reverseFlow_pd_smooth {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (v : ι → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ G z v) :=
  (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The generator in terms of iterated directional derivatives:
`𝓛 G = Σ_j (M⁻¹ ∂_j ∂_j G - y_j ∂_j G)`. -/
private lemma reverseFlow_eq_pd (M : ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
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
private lemma reverseFlow_gen_smooth (M : ℝ) {G : (ι → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) : ContDiff ℝ (⊤ : ℕ∞) (ouGen M G) := by
  rw [reverseFlow_eq_pd M hG]
  refine ContDiff.sum fun j _ => ?_
  exact (contDiff_const.mul (reverseFlow_pd_smooth (reverseFlow_pd_smooth hG _) _)).sub
    ((reverseFlow_coord_smooth j).mul (reverseFlow_pd_smooth hG _))

/-- The generator does not enlarge the topological support. -/
private lemma reverseFlow_gen_tsupport (M : ℝ) (G : (ι → ℝ) → ℝ) :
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
private lemma reverseFlow_iter_smooth (M : ℝ) {G : (ι → ℝ) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) ((ouGen M)^[j] G) := by
  induction j with
  | zero => simpa using hG
  | succ j ih => rw [Function.iterate_succ_apply']; exact reverseFlow_gen_smooth M ih

/-- The powers of the generator do not enlarge the topological support. -/
private lemma reverseFlow_iter_tsupport (M : ℝ) (G : (ι → ℝ) → ℝ) (j : ℕ) :
    tsupport ((ouGen M)^[j] G) ⊆ tsupport G := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply']; exact (reverseFlow_gen_tsupport M _).trans ih

omit [DecidableEq ι] in
/-- The product of point masses at `0` is the point mass at `0`. -/
private lemma reverseFlow_pi_dirac :
    Measure.pi (fun _ : ι => Measure.dirac (0 : ℝ)) = Measure.dirac 0 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · rw [Set.indicator_of_mem (show (0 : ι → ℝ) ∈ Set.univ.pi s from
      Set.mem_univ_pi.2 fun i => h i)]
    simp [Set.indicator_of_mem (h _)]
  · simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [Set.indicator_of_notMem (fun hm => hi (Set.mem_univ_pi.1 hm i)),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

omit [DecidableEq ι] in
/-- At `s = 0` the Mehler semigroup is the identity: `P_0 = id`. -/
private lemma reverseFlow_semigroup_zero (M : ℝ) (f : (ι → ℝ) → ℝ) :
    ouSemigroup M 0 f = f := by
  funext y
  unfold ouSemigroup
  have h0 : Real.toNNReal ((1 - Real.exp (-(2 * 0))) / M) = 0 := by simp
  rw [h0, gaussianReal_zero_var, reverseFlow_pi_dirac, integral_dirac]
  simp

omit [DecidableEq ι] in
/-- For `s ≥ 0` the Mehler semigroup is an integral against standard Gaussian coordinates:
`P_s h(y) = E h(e^{-s} y + √((1 - e^{-2s})/M) Z)`, `Z` standard. -/
private lemma reverseFlow_semigroup_std (M : ℝ) (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s)
    {h : (ι → ℝ) → ℝ} (hh : Continuous h) (y : ι → ℝ) :
    ouSemigroup M s h y = ∫ w, h (Real.exp (-s) • y + √((1 - Real.exp (-(2 * s))) / M) • w)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  unfold ouSemigroup
  set v := (1 - Real.exp (-(2 * s))) / M with hvdef
  have hv : 0 ≤ v := div_nonneg (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith) hM.le
  set σ := √v with hσdef
  have h1 : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 (Real.toNNReal v) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [hσdef, Real.sq_sqrt hv, Real.coe_toNNReal _ hv]
  have h2 : Measure.pi (fun _ : ι => gaussianReal 0 (Real.toNNReal v)) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun w => σ • w) := by
    have h3 := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ => (σ * ·))
      (fun _ => (continuous_const.mul continuous_id).measurable.aemeasurable)
    simp only [h1] at h3
    rw [← h3]
    rfl
  rw [h2, integral_map (f := fun z => h (Real.exp (-s) • y + z))
    (continuous_const_smul σ).measurable.aemeasurable
    (hh.comp (continuous_const.add continuous_id)).aestronglyMeasurable]

omit [DecidableEq ι] in
/-- For bounded continuous `h`, `s ↦ P_s h(y)` is continuous on `[0, ∞)`. -/
private lemma reverseFlow_semigroup_cont (M : ℝ) (hM : 0 < M) {h : (ι → ℝ) → ℝ}
    (hh : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) (y : ι → ℝ) :
    ContinuousOn (fun s => ouSemigroup M s h y) (Set.Ici 0) := by
  have hc : Continuous fun s : ℝ => ∫ w, h (Real.exp (-s) • y +
      √((1 - Real.exp (-(2 * s))) / M) • w) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
    refine continuous_of_dominated (bound := fun _ => C) (fun s => ?_)
      (fun s => ae_of_all _ fun w => hC _) (integrable_const C) (ae_of_all _ fun w => ?_)
    · exact (hh.comp (by fun_prop)).aestronglyMeasurable
    · exact hh.comp (by fun_prop)
  exact hc.continuousOn.congr fun s hs => reverseFlow_semigroup_std M hM hs hh y

omit [DecidableEq ι] in
/-- The Mehler semigroup is linear on finite combinations of continuous compactly supported
functions. -/
private lemma reverseFlow_semigroup_sum (M s : ℝ) (n : ℕ) (c : ℕ → ℝ)
    (G : ℕ → (ι → ℝ) → ℝ) (hG : ∀ j, Continuous (G j)) (hcs : ∀ j, HasCompactSupport (G j))
    (y : ι → ℝ) :
    ouSemigroup M s (fun x => ∑ j ∈ Finset.range n, c j * G j x) y =
      ∑ j ∈ Finset.range n, c j * ouSemigroup M s (G j) y := by
  unfold ouSemigroup
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro j _
    refine Integrable.const_mul ?_ _
    exact ((hG j).comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      ((hcs j).comp_homeomorph (Homeomorph.addLeft _))

/-- `d/ds ((-s)^j / j!) = -(j (-s)^{j-1}) / j!`. -/
private lemma reverseFlow_coef_deriv (j : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (-s) ^ j / (j.factorial : ℝ))
      (-((j : ℝ) * (-s) ^ (j - 1)) / (j.factorial : ℝ)) s := by
  have h := ((hasDerivAt_id' s).neg.pow j).div_const (j.factorial : ℝ)
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- `|Q_* G| ≤ e^t B` when `|𝓛^j G| ≤ B` for `j ≤ J`; with `G = F₁ - F_c` this is the bound on
`W - 1` of §39.1.2. -/
theorem rev_series_abs (M t B : ℝ) (J : ℕ) (ht : 0 ≤ t) (G : (ι → ℝ) → ℝ)
    (hG : ∀ j ≤ J, ∀ y, |(ouGen M)^[j] G y| ≤ B) (y : ι → ℝ) :
    |revSeries M t J G y| ≤ Real.exp t * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hG 0 (Nat.zero_le _) y)
  unfold revSeries
  calc |∑ j ∈ Finset.range (J + 1), (-t) ^ j / (j.factorial : ℝ) * (ouGen M)^[j] G y|
      ≤ ∑ j ∈ Finset.range (J + 1), |(-t) ^ j / (j.factorial : ℝ) * (ouGen M)^[j] G y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (J + 1), t ^ j / (j.factorial : ℝ) * B := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg ht,
          abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos j))]
        exact mul_le_mul_of_nonneg_left
          (hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) y) (by positivity)
    _ = (∑ j ∈ Finset.range (J + 1), t ^ j / (j.factorial : ℝ)) * B := by
        rw [Finset.sum_mul]
    _ ≤ Real.exp t * B := mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg ht _) hB

/-- The truncated reverse flow of §39.1.2: `‖P_t Q_* F - F‖ ≤ t^{J+1}/(J+1)!
‖𝓛^{J+1} F‖`, `|Q_* F - F| ≤ H F^{1-θ}` with `H = t e^t H₀`, and on the negative set of
`Q_* F` both `F` and `|Q_* F|` are at most `H^{1/θ}`. -/
theorem rev_flow (M t θ H₀ B : ℝ) (J : ℕ) (hM : 0 < M) (ht : 0 ≤ t) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hH : 0 ≤ H₀) (F : (ι → ℝ) → ℝ) (hF : ∀ n : ℕ, ContDiff ℝ n F) (hcs : HasCompactSupport F)
    (hF0 : ∀ y, 0 ≤ F y) (habs : ∀ y, |(ouGen M)^[J + 1] F y| ≤ B)
    (hrel : ∀ j, 1 ≤ j → j ≤ J → ∀ y, |(ouGen M)^[j] F y| ≤ H₀ * F y ^ (1 - θ)) :
    (∀ y, |ouSemigroup M t (revSeries M t J F) y - F y| ≤
      t ^ (J + 1) / ((J + 1).factorial : ℝ) * B) ∧
    (∀ y, |revSeries M t J F y - F y| ≤ t * Real.exp t * H₀ * F y ^ (1 - θ)) ∧
    ∀ y, revSeries M t J F y < 0 →
      F y ≤ (t * Real.exp t * H₀) ^ θ⁻¹ ∧ |revSeries M t J F y| ≤ (t * Real.exp t * H₀) ^ θ⁻¹ := by
  have hF' : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty.mpr hF
  have hGs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) ((ouGen M)^[j] F) := fun j =>
    reverseFlow_iter_smooth M hF' j
  have hGc : ∀ j, Continuous ((ouGen M)^[j] F) := fun j => (hGs j).continuous
  have hGcs : ∀ j, HasCompactSupport ((ouGen M)^[j] F) := fun j =>
    hcs.mono' ((subset_tsupport _).trans (reverseFlow_iter_tsupport M F j))
  have hGsucc : ∀ j, ouGen M ((ouGen M)^[j] F) = (ouGen M)^[j + 1] F := fun j =>
    (Function.iterate_succ_apply' _ _ _).symm
  -- second conjunct
  have h2 : ∀ y, |revSeries M t J F y - F y| ≤ t * Real.exp t * H₀ * F y ^ (1 - θ) := by
    intro y
    have hsplit : revSeries M t J F y - F y = ∑ i ∈ Finset.range J,
        (-t) ^ (i + 1) / ((i + 1).factorial : ℝ) * (ouGen M)^[i + 1] F y := by
      unfold revSeries
      rw [Finset.sum_range_succ']
      simp
    have hR : 0 ≤ H₀ * F y ^ (1 - θ) := mul_nonneg hH (Real.rpow_nonneg (hF0 y) _)
    rw [hsplit]
    calc |∑ i ∈ Finset.range J, (-t) ^ (i + 1) / ((i + 1).factorial : ℝ) * (ouGen M)^[i + 1] F y|
        ≤ ∑ i ∈ Finset.range J,
            |(-t) ^ (i + 1) / ((i + 1).factorial : ℝ) * (ouGen M)^[i + 1] F y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range J, t * (t ^ i / (i.factorial : ℝ)) * (H₀ * F y ^ (1 - θ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiJ : i + 1 ≤ J := Finset.mem_range.1 hi
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg ht,
            abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos (i + 1)))]
          refine mul_le_mul ?_ (hrel (i + 1) (by omega) hiJ y) (abs_nonneg _) (by positivity)
          have hfac : (i.factorial : ℝ) ≤ ((i + 1).factorial : ℝ) :=
            Nat.cast_le.2 (Nat.factorial_le (Nat.le_succ i))
          calc t ^ (i + 1) / ((i + 1).factorial : ℝ) ≤ t ^ (i + 1) / (i.factorial : ℝ) :=
                div_le_div_of_nonneg_left (by positivity)
                  (Nat.cast_pos.2 (Nat.factorial_pos i)) hfac
            _ = t * (t ^ i / (i.factorial : ℝ)) := by ring
      _ = t * (∑ i ∈ Finset.range J, t ^ i / (i.factorial : ℝ)) * (H₀ * F y ^ (1 - θ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ t * Real.exp t * (H₀ * F y ^ (1 - θ)) := by
          gcongr
          exact Real.sum_le_exp_of_nonneg ht J
      _ = t * Real.exp t * H₀ * F y ^ (1 - θ) := by ring
  refine ⟨?_, h2, ?_⟩
  · -- first conjunct
    intro y
    set ψ : ℝ → ℝ := fun s => ∑ j ∈ Finset.range (J + 1),
      (-s) ^ j / (j.factorial : ℝ) * ouSemigroup M s ((ouGen M)^[j] F) y with hψdef
    have hlin : ∀ s, ouSemigroup M s (revSeries M s J F) y = ψ s := fun s =>
      reverseFlow_semigroup_sum M s (J + 1) (fun j => (-s) ^ j / (j.factorial : ℝ))
        (fun j => (ouGen M)^[j] F) hGc hGcs y
    have hψ0 : ψ 0 = F y := by
      rw [← hlin, reverseFlow_semigroup_zero]
      unfold revSeries
      rw [Finset.sum_range_succ']
      simp
    have hderiv : ∀ s, 0 < s → HasDerivAt ψ ((-s) ^ J / (J.factorial : ℝ) *
        ouSemigroup M s ((ouGen M)^[J + 1] F) y) s := by
      intro s hs
      have hterm : ∀ j ∈ Finset.range (J + 1), HasDerivAt
          (fun s => (-s) ^ j / (j.factorial : ℝ) * ouSemigroup M s ((ouGen M)^[j] F) y)
          (-((j : ℝ) * (-s) ^ (j - 1)) / (j.factorial : ℝ) *
              ouSemigroup M s ((ouGen M)^[j] F) y +
            (-s) ^ j / (j.factorial : ℝ) * ouSemigroup M s ((ouGen M)^[j + 1] F) y) s := by
        intro j _
        refine (reverseFlow_coef_deriv j s).mul ?_
        rw [← hGsucc]
        exact ou_deriv M hM _ (fun n => (hGs j).of_le (by exact_mod_cast le_top)) (hGcs j) s hs y
      have hsum := HasDerivAt.fun_sum hterm
      convert hsum using 1
      rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ
        (fun j => (-s) ^ j / (j.factorial : ℝ) * ouSemigroup M s ((ouGen M)^[j + 1] F) y)]
      have htel : ∀ i ∈ Finset.range J,
          -(((i + 1 : ℕ) : ℝ) * (-s) ^ (i + 1 - 1)) / ((i + 1).factorial : ℝ) *
              ouSemigroup M s ((ouGen M)^[i + 1] F) y =
            -((-s) ^ i / (i.factorial : ℝ) * ouSemigroup M s ((ouGen M)^[i + 1] F) y) := by
        intro i _
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
        field_simp
      rw [Finset.sum_congr rfl htel, Finset.sum_neg_distrib]
      simp
    have hbound : ∀ s, 0 < s → |(-s) ^ J / (J.factorial : ℝ) *
        ouSemigroup M s ((ouGen M)^[J + 1] F) y| ≤ s ^ J / (J.factorial : ℝ) * B := by
      intro s hs
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hs,
        abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos J))]
      exact mul_le_mul_of_nonneg_left (ou_contract M s B hM hs.le _ habs y) (by positivity)
    set g : ℝ → ℝ := fun s => s ^ (J + 1) / ((J + 1).factorial : ℝ) * B with hgdef
    have hg : ∀ s, HasDerivAt g (s ^ J / (J.factorial : ℝ) * B) s := by
      intro s
      have h := ((hasDerivAt_pow (J + 1) s).div_const ((J + 1).factorial : ℝ)).mul_const B
      convert h using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have : (J.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero J)
      field_simp
    have hψc : ContinuousOn ψ (Set.Icc 0 t) := by
      refine (continuousOn_finsetSum _ fun j _ => ?_).mono Set.Icc_subset_Ici_self
      obtain ⟨C, hC⟩ := (hGc j).bounded_above_of_compact_support (hGcs j)
      exact (by fun_prop : Continuous fun s : ℝ => (-s) ^ j / (j.factorial : ℝ)).continuousOn.mul
        (reverseFlow_semigroup_cont M hM (hGc j) hC y)
    have hgc : Continuous g := by rw [hgdef]; fun_prop
    have hint : interior (Set.Icc 0 t) = Set.Ioo 0 t := interior_Icc
    have hmono : MonotoneOn (fun s => ψ s + g s) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hψc.add hgc.continuousOn) ?_ ?_
      · rw [hint]
        exact fun s hs => ((hderiv s hs.1).add (hg s)).differentiableAt.differentiableWithinAt
      · rw [hint]
        intro s hs
        rw [show (fun s => ψ s + g s) = ψ + g from rfl, ((hderiv s hs.1).add (hg s)).deriv]
        have := (abs_le.1 (hbound s hs.1)).1
        linarith
    have hanti : AntitoneOn (fun s => ψ s - g s) (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hψc.sub hgc.continuousOn) ?_ ?_
      · rw [hint]
        exact fun s hs => ((hderiv s hs.1).sub (hg s)).differentiableAt.differentiableWithinAt
      · rw [hint]
        intro s hs
        rw [show (fun s => ψ s - g s) = ψ - g from rfl, ((hderiv s hs.1).sub (hg s)).deriv]
        have := (abs_le.1 (hbound s hs.1)).2
        linarith
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 t := Set.left_mem_Icc.2 ht
    have htmem : t ∈ Set.Icc 0 t := Set.right_mem_Icc.2 ht
    have hm := hmono h0mem htmem ht
    have ha := hanti h0mem htmem ht
    have hg0 : g 0 = 0 := by simp [hgdef]
    simp only [hg0] at hm ha
    rw [hlin, ← hψ0, abs_le]
    constructor <;> simp only [hgdef] at hm ha ⊢ <;> linarith
  · -- third conjunct
    intro y hneg
    set H := t * Real.exp t * H₀ with hHdef
    set x := F y with hxdef
    set q := revSeries M t J F y with hqdef
    have hx0 : 0 ≤ x := hF0 y
    have hq := h2 y
    rw [← hqdef, ← hxdef, abs_sub_comm, abs_of_pos (by linarith : 0 < x - q)] at hq
    have hθ' : 1 - θ ≠ 0 := by linarith
    rcases hx0.eq_or_lt with hx | hx
    · rw [← hx, Real.zero_rpow hθ', mul_zero] at hq
      linarith
    · have hxle : x ≤ H * x ^ (1 - θ) := by linarith
      have hxr : 0 < x ^ (1 - θ) := Real.rpow_pos_of_pos hx _
      have hxsplit : x = x ^ θ * x ^ (1 - θ) := by
        rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
      have hxθ : x ^ θ ≤ H := by
        have h' : x ^ θ * x ^ (1 - θ) ≤ H * x ^ (1 - θ) := hxsplit ▸ hxle
        exact le_of_mul_le_mul_right h' hxr
      have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hx θ) hxθ
      have hxH : x ≤ H ^ θ⁻¹ := by
        calc x = (x ^ θ) ^ θ⁻¹ := (Real.rpow_rpow_inv hx.le hθ.ne').symm
          _ ≤ H ^ θ⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hxθ (inv_nonneg.2 hθ.le)
      refine ⟨hxH, ?_⟩
      rw [abs_of_neg hneg]
      calc -q ≤ H * x ^ (1 - θ) := by linarith
        _ ≤ H * (H ^ θ⁻¹) ^ (1 - θ) := by
            gcongr
        _ = H ^ θ⁻¹ := by
            rw [← Real.rpow_mul hHpos.le]
            conv_rhs => rw [show θ⁻¹ = 1 + θ⁻¹ * (1 - θ) by field_simp; ring]
            rw [Real.rpow_add hHpos, Real.rpow_one]

end Reverse

end Anderson2D.Sampling
