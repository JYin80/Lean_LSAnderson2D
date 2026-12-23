module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Count.PoissonMass
public import Anderson2D.Count.HostTransfer

/-!
# The density of the window on tori

(48.2) [win:den] on tori from (48.3) [win:short], §48.1 [win:mass].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-! ### The window mass at one sample -/

/-- The diagonal at height `τ` in the eigenframe:
`Im G_xx(E + iτ) = ∑_j τ/((λ_j − E)² + τ²) |U_xj|²`. -/
private theorem windowDensity_poisson_eq (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) (ω : Site l → ℝ)
    (x : Site l) :
    poissonDiag M E τ ω x =
      ∑ j, τ / (((hamiltonian_isHermitian M ω).eigenvalues j - E) ^ 2 + τ ^ 2) *
        ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary :
          Matrix (Site l) (Site l) ℂ) x j‖ ^ 2 := by
  set hA := hamiltonian_isHermitian M ω
  obtain ⟨hU, hH⟩ := simple_frame_of_injective hA
  set U : Matrix (Site l) (Site l) ℂ := (hA.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hz : ((E : ℂ) + (τ : ℂ) * Complex.I).im ≠ 0 := by simpa using hτ.ne'
  rw [poissonDiag, ← coupling_frame_resolvent hU hH hz x x, frameIntegral, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : atomEntry U x x j = ((‖U x j‖ ^ 2 : ℝ) : ℂ) := by
    rw [atomEntry, Complex.ofReal_pow, ← Complex.mul_conj']
    rfl
  rw [h2, Complex.im_mul_ofReal, Complex.inv_im, Complex.normSq_apply]
  congr 1
  simp
  ring

open Classical in
/-- The window mass at `x` is the weight `∑_j |U_xj|²` of the eigenvalues in the set. -/
private theorem windowDensity_variation_eq (M : ℝ) (J : Set ℝ) (ω : Site l → ℝ) (x : Site l) :
    torusVariation M J x x ω =
      ∑ j, if (hamiltonian_isHermitian M ω).eigenvalues j ∈ J then
        ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary :
          Matrix (Site l) (Site l) ℂ) x j‖ ^ 2 else 0 := by
  unfold torusVariation frameVariation
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [atomEntry, norm_mul, norm_star, sq]
  · rfl

/-- The two widths at one eigenvalue, at distance `d` from the centre, with `w = K_E⁻¹`. -/
private theorem windowDensity_kernel {a t w d : ℝ} (ha : 0 < a) (ht : 0 < t) (hw : 0 < w) :
    t * w * (t * w / (d ^ 2 + (t * w) ^ 2) - t * (1 + (a ^ 2)⁻¹) * (w / (d ^ 2 + w ^ 2))) ≤
        (if |d| ≤ a * w then (1 : ℝ) else 0) ∧
      (if |d| ≤ a * w then (1 : ℝ) else 0) ≤ (1 + a ^ 2) * w * (w / (d ^ 2 + w ^ 2)) := by
  have hw2 : 0 < d ^ 2 + w ^ 2 := by positivity
  have htw : 0 < d ^ 2 + (t * w) ^ 2 := by positivity
  split_ifs with h
  · have h2 : d ^ 2 ≤ (a * w) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg d) h 2
    constructor
    · have h3 : t * w * (t * w / (d ^ 2 + (t * w) ^ 2)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one htw]
        nlinarith [sq_nonneg d]
      have h4 : 0 ≤ t * w * (t * (1 + (a ^ 2)⁻¹) * (w / (d ^ 2 + w ^ 2))) := by positivity
      rw [mul_sub]
      linarith
    · rw [← mul_div_assoc, le_div_iff₀ hw2]
      nlinarith
  · have h2 : (a * w) ^ 2 < d ^ 2 := by
      rw [← sq_abs d]
      exact pow_lt_pow_left₀ (lt_of_not_ge h) (by positivity) two_ne_zero
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ?_), by positivity⟩
    have h3 : w ^ 2 ≤ (a ^ 2)⁻¹ * d ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h4 : d ^ 2 + w ^ 2 ≤ (1 + (a ^ 2)⁻¹) * (d ^ 2 + (t * w) ^ 2) := by
      have : 0 ≤ (1 + (a ^ 2)⁻¹) * (t * w) ^ 2 := by positivity
      nlinarith
    rw [mul_div_assoc', div_le_div_iff₀ htw hw2]
    calc t * w * (d ^ 2 + w ^ 2)
        ≤ t * w * ((1 + (a ^ 2)⁻¹) * (d ^ 2 + (t * w) ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = t * (1 + (a ^ 2)⁻¹) * w * (d ^ 2 + (t * w) ^ 2) := by ring

/-- §48.1 [win:mass], the two widths: the mass at `x` of the window between the Poisson averages
at the heights `t/K_E` and `1/K_E`. -/
theorem windowDensity_two_widths {l : ℕ} [NeZero l] {M a E t : ℝ} (hM : 0 < M) (ha : 0 < a)
    (ht : 0 < t) (ω : Site l → ℝ) (x : Site l) :
    t / scale M E * (poissonDiag M E (t / scale M E) ω x -
          t * (1 + (a ^ 2)⁻¹) * poissonDiag M E (1 / scale M E) ω x) ≤
        torusVariation M (energyWindow M a E) x x ω ∧
      torusVariation M (energyWindow M a E) x x ω ≤
        (1 + a ^ 2) / scale M E * poissonDiag M E (1 / scale M E) ω x := by
  classical
  have hs0 : 0 < scale M E := div_pos hM (zero_lt_one.trans_le (one_le_height M E))
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / scale M E := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ one_div_pos.2 hs0
  have e1 : t / scale M E = t * w := by rw [hw]; ring
  have e2 : (1 + a ^ 2) / scale M E = (1 + a ^ 2) * w := by rw [hw]; ring
  have hmem : ∀ v : ℝ, v ∈ energyWindow M a E ↔ |v - E| ≤ a * w := fun v => by
    have e3 : a / scale M E = a * w := by rw [hw]; ring
    rw [energyWindow, Set.mem_Icc, e3, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e1, e2, ← hw, windowDensity_variation_eq,
    windowDensity_poisson_eq M E (mul_pos ht hw0), windowDensity_poisson_eq M E hw0]
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := (windowDensity_kernel
      (d := (hamiltonian_isHermitian M ω).eigenvalues j - E) ha ht hw0).1
    simp only [hmem]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h (sq_nonneg
      ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary :
        Matrix (Site l) (Site l) ℂ) x j‖)).trans (le_of_eq ?_))
    · ring
    · rw [ite_mul, one_mul, zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := (windowDensity_kernel
      (d := (hamiltonian_isHermitian M ω).eigenvalues j - E) ha ht hw0).2
    simp only [hmem]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h (sq_nonneg
      ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary :
        Matrix (Site l) (Site l) ℂ) x j‖)).trans (le_of_eq ?_))
    · rw [ite_mul, one_mul, zero_mul]
    · ring

/-- The sum over the sites of the window masses is the number of eigenvalues in the window. -/
theorem windowDensity_sum_eq {l : ℕ} [NeZero l] (M a E cLow cHigh : ℝ) (ω : Site l → ℝ) :
    ∑ x, torusVariation M (energyWindow M a E) x x ω =
      (torusCounts M a E cLow cHigh ω).total := by
  classical
  have hU := (simple_frame_of_injective (hamiltonian_isHermitian M ω)).1
  have hcol : ∀ j, ∑ x, ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary :
      Matrix (Site l) (Site l) ℂ) x j‖ ^ 2 = 1 := fun j => by
    have h := congrFun (congrFun hU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at h
    exact_mod_cast h
  have hsite : ∀ j, (∑ x, if (hamiltonian_isHermitian M ω).eigenvalues j ∈ energyWindow M a E then
      ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary :
        Matrix (Site l) (Site l) ℂ) x j‖ ^ 2 else 0) =
      if (hamiltonian_isHermitian M ω).eigenvalues j ∈ energyWindow M a E then 1 else 0 :=
    fun j => by
      split_ifs
      · exact hcol j
      · simp
  simp only [windowDensity_variation_eq]
  rw [Finset.sum_comm]
  simp only [hsite, torusCounts, frameCounts, tally, Finset.sum_boole]

/-! ### The comparison side -/

/-- `10M^{200} ≤ N ≤ 20M^{200}` for the comparison side `N`. -/
private theorem windowDensity_compSide_bounds {M : ℝ} (hM : 1 ≤ M) :
    10 * M ^ 200 ≤ (compSide M : ℝ) ∧ (compSide M : ℝ) ≤ 20 * M ^ 200 := by
  have h1 : 1 ≤ M ^ 200 := one_le_pow₀ hM
  have h2 := Nat.le_ceil (M ^ 200)
  have h3 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  unfold compSide
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The transfer error of §48.1 [win:mass] on the comparison side, `CNτ⁻²e^{−cτN}`, tends to zero
uniformly in the heights `τ ≥ t/M`. -/
private theorem windowDensity_transfer_err {C c t ε : ℝ} (hC : 0 < C) (hc : 0 < c) (ht : 0 < t)
    (hε : 0 < ε) : ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ τ : ℝ, t / M ≤ τ →
      C * compSide M / τ ^ 2 * Real.exp (-c * τ * compSide M) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 202 (10 * c * t)
    (by positivity)).const_mul (20 * C / t ^ 2)
  rw [mul_zero] at h
  obtain ⟨M₁, h1⟩ := eventually_atTop.1 (h.eventually (eventually_le_nhds hε))
  refine ⟨max M₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun M hM τ hτ => ?_⟩
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hτ0 : 0 < τ := (div_pos ht hM0).trans_le hτ
  obtain ⟨hN1, hN2⟩ := windowDensity_compSide_bounds hM1
  have e : M ^ (202 : ℝ) = M ^ 202 := by exact_mod_cast Real.rpow_natCast M 202
  have h2 : C * compSide M / τ ^ 2 ≤ 20 * C / t ^ 2 * M ^ 202 := by
    have h3 : (t / M) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) hτ 2
    calc C * compSide M / τ ^ 2 ≤ C * (20 * M ^ 200) / (t / M) ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN2 hC.le) (by positivity) h3
      _ = 20 * C / t ^ 2 * M ^ 202 := by
          rw [div_pow, show M ^ 202 = M ^ 200 * M ^ 2 from pow_add M 200 2]
          field_simp
  have h4 : Real.exp (-c * τ * compSide M) ≤ Real.exp (-(10 * c * t) * M) := by
    refine Real.exp_le_exp.2 ?_
    have h5 : 10 * t * M ≤ τ * compSide M := by
      calc 10 * t * M ≤ 10 * t * M ^ 199 :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ hM1 (by norm_num)) (by positivity)
        _ = t / M * (10 * M ^ 200) := by
            rw [show M ^ 200 = M ^ 199 * M from pow_succ M 199]
            field_simp
        _ ≤ τ * compSide M := mul_le_mul hτ hN1 (by positivity) hτ0.le
    have h6 := mul_le_mul_of_nonneg_left h5 hc.le
    linarith
  have h7 := h1 M ((le_max_left _ _).trans hM)
  rw [e, ← mul_assoc] at h7
  exact (mul_le_mul h2 h4 (Real.exp_pos _).le (by positivity)).trans h7

/-- The comparison side fits into every torus of side at least `e^{BK_E}`, §48.1 [win:mass]. -/
private theorem windowDensity_side_le {B : ℝ} (hB : 0 < B) : ∃ M₀ : ℝ, 1 < M₀ ∧
    ∀ M : ℝ, M₀ ≤ M → ∀ E : ℝ, (compSide M : ℝ) ≤ Real.exp (B * scale M E) := by
  obtain ⟨M₁, -, h⟩ := log_le_mul_scale (ε := B / 203) (by positivity)
  refine ⟨max M₁ 3, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun M hM E => ?_⟩
  have hM3 : 3 ≤ M := (le_max_right _ _).trans hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have h2 : (compSide M : ℝ) ≤ M ^ 203 := by
    have h3 : (20 : ℝ) ≤ M ^ 3 := by
      calc (20 : ℝ) ≤ 3 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM3 3
    calc (compSide M : ℝ) ≤ 20 * M ^ 200 := (windowDensity_compSide_bounds hM1).2
      _ ≤ M ^ 3 * M ^ 200 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = M ^ 203 := (pow_add M 3 200).symm
  have h4 : M ^ 203 = Real.exp ((203 : ℕ) * Real.log M) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hM0 _)]
  refine h2.trans (h4.le.trans (Real.exp_le_exp.2 ?_))
  have h5 := mul_le_mul_of_nonneg_left (h M ((le_max_left _ _).trans hM) E)
    (show (0 : ℝ) ≤ 203 by norm_num)
  refine h5.trans (le_of_eq ?_)
  ring

/-! ### The density -/

/-- (48.2) [win:den] on tori from (48.3) [win:short]. -/
theorem torusDensity_of_shortField (h : ∀ κ : ℝ, 0 < κ → κ < 4 → ShortFieldHyp κ) :
    TorusDensityTarget := by
  intro κ a hκ hκ4 ha
  obtain ⟨c₁, C₁, hc1, hcC, hP⟩ := poissonMass_of_shortField (h κ hκ hκ4)
  obtain ⟨Ch, ch, hCh, hch, hT⟩ := hostTransfer_le
  have hC1 : 0 < C₁ := hc1.trans_le hcC
  have hb : 0 < 1 + (a ^ 2)⁻¹ := by positivity
  -- the small width `t`, chosen after `c₁, C₁, a`
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = c₁ / (4 * (1 + (a ^ 2)⁻¹) * C₁) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  have htb : t * (1 + (a ^ 2)⁻¹) = c₁ / (4 * C₁) := by rw [htdef]; field_simp
  have hq : c₁ / (4 * C₁) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht1 : t ≤ 1 := by
    have h1 : t ≤ t * (1 + (a ^ 2)⁻¹) :=
      le_mul_of_one_le_right ht0.le (le_add_of_nonneg_right (by positivity))
    linarith
  refine ⟨t * c₁ / 4, (1 + a ^ 2) * (C₁ + 1), by positivity, by positivity, fun B hB => ?_⟩
  obtain ⟨M₁, hM₁, h1⟩ := hP t (1 / 8) ht0 ht1 (by norm_num)
  obtain ⟨M₂, -, h2⟩ := hP 1 (1 / 8) one_pos le_rfl (by norm_num)
  obtain ⟨M₃, -, h3⟩ := windowDensity_transfer_err (ε := min (c₁ / 5) 1) hCh hch ht0
    (lt_min (by positivity) one_pos)
  obtain ⟨M₄, -, h4⟩ := windowDensity_side_le hB
  refine ⟨max (max M₁ M₂) (max M₃ M₄),
    hM₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)),
    fun M hM E hE l _ hl cLow cHigh => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨hm1, hm2⟩, hm3, hm4⟩ := hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hh1 := one_le_height M E
  have hs0 : 0 < scale M E := div_pos hM0 (zero_lt_one.trans_le hh1)
  -- the comparison side
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = compSide M := ⟨_, rfl⟩
  have hN4 : 4 ≤ N := by
    have h5 := (windowDensity_compSide_bounds hM1).1
    have h6 : (10 : ℝ) ≤ compSide M := by linarith [one_le_pow₀ hM1 (n := 200)]
    rw [← hN] at h6
    have : 10 ≤ N := by exact_mod_cast h6
    omega
  have : NeZero N := ⟨by omega⟩
  have hNl : N ≤ l := by
    have h5 := (h4 M hm4 E).trans hl
    rw [← hN] at h5
    exact_mod_cast h5
  have hτ : ∀ u : ℝ, t ≤ u → u ≤ 1 →
      t / M ≤ u / scale M E ∧ 0 < u / scale M E ∧ u / scale M E ≤ 1 := by
    intro u hu hu1
    have hu0 : 0 < u := ht0.trans_le hu
    have e : u / scale M E = u * height M E / M := by rw [scale, div_div_eq_mul_div]
    refine ⟨?_, div_pos hu0 hs0, ?_⟩
    · rw [e]
      exact div_le_div_of_nonneg_right (hu.trans (le_mul_of_one_le_right hu0.le hh1)) hM0.le
    · rw [e, div_le_one hM0]
      have h5 := height_le_one_add_log hM1 E
      have h6 := Real.log_le_sub_one_of_pos hM0
      have h7 := mul_le_mul_of_nonneg_right hu1 (zero_le_one.trans hh1)
      linarith
  -- host and periodic square at both widths
  have htr : ∀ u : ℝ, t ≤ u → u ≤ 1 → ∀ (ω : Site l → ℝ) (x : Site l),
      |poissonDiag M E (u / scale M E) ω x -
          poissonDiag M E (u / scale M E) (ω ∘ restriction_site (L := N) x) 0| ≤
        min (c₁ / 5) 1 := by
    intro u hu hu1 ω x
    refine (hT N l hN4 hNl M E _ ω x (hτ u hu hu1).2.1 (hτ u hu hu1).2.2).trans ?_
    have h5 := h3 M hm3 _ (hτ u hu hu1).1
    rwa [← hN] at h5
  obtain ⟨hbad1, -, -⟩ := h1 M hm1 E hE N hN
  obtain ⟨hbad2, hint2, hmean2⟩ := h2 M hm2 E hE N hN
  have hmp := fun x : Site l => hostTransfer_law (N := N) hNl x
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  have hint : ∀ x : Site l,
      Integrable (torusVariation M (energyWindow M a E) x x) (noiseLaw l) := fun x =>
    (torusVariation_integrable hM0 measurableSet_Icc x x).2
  -- the upper bound at one site
  have hup : ∀ x : Site l,
      ∫ ω, torusVariation M (energyWindow M a E) x x ω ∂noiseLaw l ≤
        (1 + a ^ 2) / scale M E * ((C₁ + 1) * height M E) := by
    intro x
    have hQ : Integrable (fun ω : Site l → ℝ =>
        poissonDiag M E (1 / scale M E) (ω ∘ restriction_site (L := N) x) 0) (noiseLaw l) :=
      (hmp x).integrable_comp_of_integrable hint2
    have hQm : ∫ ω, poissonDiag M E (1 / scale M E) (ω ∘ restriction_site (L := N) x) 0
        ∂noiseLaw l = ∫ ω, poissonDiag (l := N) M E (1 / scale M E) ω 0 ∂noiseLaw N := by
      rw [← (hmp x).map_eq, integral_map (hmp x).measurable.aemeasurable]
      rw [(hmp x).map_eq]
      exact hint2.aestronglyMeasurable
    have hpt : ∀ ω : Site l → ℝ, torusVariation M (energyWindow M a E) x x ω ≤
        (1 + a ^ 2) / scale M E *
          (poissonDiag M E (1 / scale M E) (ω ∘ restriction_site (L := N) x) 0 + 1) := by
      intro ω
      refine (windowDensity_two_widths hM0 ha ht0 ω x).2.trans
        (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hs0.le))
      have h5 := (abs_le.1 (htr 1 ht1 le_rfl ω x)).2
      have h6 := min_le_right (c₁ / 5) 1
      linarith
    refine (integral_mono (hint x) ((hQ.add (integrable_const 1)).const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hs0.le)
    simp only [Pi.add_apply]
    rw [integral_add hQ (integrable_const 1), hQm, integral_const, probReal_univ, one_smul]
    linarith
  -- the lower bound at one site
  have hlow : ∀ x : Site l,
      3 / 4 * (t / scale M E * (c₁ * height M E / 2)) ≤
        ∫ ω, torusVariation M (energyWindow M a E) x x ω ∂noiseLaw l := by
    intro x
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = t / scale M E * (c₁ * height M E / 2) := ⟨_, rfl⟩
    rw [← hv]
    have hv0 : 0 ≤ v := by
      rw [hv]
      exact mul_nonneg (div_nonneg ht0.le hs0.le)
        (div_nonneg (mul_nonneg hc1.le (zero_le_one.trans hh1)) zero_le_two)
    obtain ⟨D, hD⟩ : ∃ D : ℝ → Set (Site N → ℝ), D = fun u => {ω | ¬ ∀ y : Site N,
        c₁ * height M E ≤ poissonDiag M E (u / scale M E) ω y ∧
          poissonDiag M E (u / scale M E) ω y ≤ C₁ * height M E} := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : Set (Site l → ℝ),
        S = (fun ω => ω ∘ restriction_site (L := N) x) ⁻¹' (D t ∪ D 1) := ⟨_, rfl⟩
    have hSle : noiseLaw l S ≤ ENNReal.ofReal (1 / 4) := by
      have h5 : noiseLaw l S ≤ noiseLaw N (D t ∪ D 1) := by
        rw [hS, ← (hmp x).map_eq]
        exact Measure.le_map_apply (hmp x).measurable.aemeasurable _
      have h6 : noiseLaw N (D t) ≤ ENNReal.ofReal (1 / 8) := by rw [hD]; exact hbad1
      have h7 : noiseLaw N (D 1) ≤ ENNReal.ofReal (1 / 8) := by rw [hD]; exact hbad2
      refine h5.trans ((measure_union_le _ _).trans ((add_le_add h6 h7).trans (le_of_eq ?_)))
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    obtain ⟨T, hTdef⟩ : ∃ T, T = toMeasurable (noiseLaw l) S := ⟨_, rfl⟩
    have hTm : MeasurableSet T := hTdef ▸ measurableSet_toMeasurable _ _
    have hTr : (noiseLaw l).real T ≤ 1 / 4 := by
      rw [measureReal_def, hTdef, measure_toMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hSle
    have hpt : ∀ ω : Site l → ℝ,
        v ≤ torusVariation M (energyWindow M a E) x x ω + T.indicator (fun _ => v) ω := by
      intro ω
      have h2w := (windowDensity_two_widths (E := E) hM0 ha ht0 ω x).1
      by_cases hω : ω ∈ T
      · rw [Set.indicator_of_mem hω]
        refine le_add_of_nonneg_left ?_
        rw [windowDensity_variation_eq]
        exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hωS : ω ∉ S := fun h5 => hω (hTdef ▸ subset_toMeasurable _ _ h5)
        rw [hS, Set.mem_preimage, Set.mem_union, not_or] at hωS
        obtain ⟨hg1, hg2⟩ := hωS
        rw [hD] at hg1 hg2
        have hg1' := (not_not.1 hg1 0).1
        have hg2' := (not_not.1 hg2 0).2
        have h5 := (abs_le.1 (htr t le_rfl ht1 ω x)).1
        have h6 := (abs_le.1 (htr 1 ht1 le_rfl ω x)).2
        have he0 : 0 ≤ min (c₁ / 5) 1 := le_min (by positivity) zero_le_one
        have he5 : min (c₁ / 5) 1 ≤ c₁ / 5 := min_le_left _ _
        rw [hv]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg ht0.le hs0.le)) h2w
        rw [htb]
        have h7 : poissonDiag M E (1 / scale M E) ω x ≤
            C₁ * height M E + min (c₁ / 5) 1 := by linarith
        have h8 := mul_le_mul_of_nonneg_left h7
          (show 0 ≤ c₁ / (4 * C₁) by positivity)
        have h9 : c₁ / (4 * C₁) * (C₁ * height M E + min (c₁ / 5) 1) =
            c₁ * height M E / 4 + c₁ / (4 * C₁) * min (c₁ / 5) 1 := by field_simp
        have h10 := mul_le_mul_of_nonneg_right hq he0
        have h11 := le_mul_of_one_le_right hc1.le hh1
        linarith
    have hi : Integrable (T.indicator fun _ => v) (noiseLaw l) :=
      (integrable_const v).indicator hTm
    have h5 := integral_mono (integrable_const v) ((hint x).add hi) hpt
    simp only [Pi.add_apply] at h5
    rw [integral_add (hint x) hi, integral_indicator_const v hTm, integral_const,
      probReal_univ, one_smul, smul_eq_mul] at h5
    have h6 := mul_le_mul_of_nonneg_right hTr hv0
    linarith
  -- summation over the sites
  have hsum : ∫ ω, (torusCounts (l := l) M a E cLow cHigh ω).total ∂noiseLaw l =
      ∑ x : Site l, ∫ ω, torusVariation M (energyWindow M a E) x x ω ∂noiseLaw l := by
    simp only [← windowDensity_sum_eq M a E cLow cHigh]
    exact integral_finsetSum _ fun x _ => hint x
  have hcard : ∀ r : ℝ, ∑ _x : Site l, r = r * (l : ℝ) ^ 2 := fun r => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  rw [hsum, le_div_iff₀ hl2, div_le_iff₀ hl2]
  constructor
  · have h5 : t * c₁ / 4 * height M E ^ 2 / M ≤
        3 / 4 * (t / scale M E * (c₁ * height M E / 2)) := by
      have e : 3 / 4 * (t / scale M E * (c₁ * height M E / 2)) =
          3 / 2 * (t * c₁ / 4 * height M E ^ 2 / M) := by
        rw [scale, div_div_eq_mul_div]
        ring
      have h6 : 0 ≤ t * c₁ / 4 * height M E ^ 2 / M := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_right h5 hl2.le).trans ?_
    rw [← hcard]
    exact Finset.sum_le_sum fun x _ => hlow x
  · have e : (1 + a ^ 2) / scale M E * ((C₁ + 1) * height M E) =
        (1 + a ^ 2) * (C₁ + 1) * height M E ^ 2 / M := by
      rw [scale, div_div_eq_mul_div]
      ring
    rw [← e, ← hcard]
    exact Finset.sum_le_sum fun x _ => hup x

end Anderson2D
