module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.TestMartingale
public import AndersonEdge.Removal.SphereDrift
public import AndersonEdge.Removal.SphereEnds
public import AndersonEdge.Removal.InitialSelected
public import AndersonEdge.Removal.ApertureTail
public import AndersonEdge.Removal.MovingEnergy
public import Anderson2D.Profiles.MovingEnergy

/-!
# The energy inequality of the moving profile

The moving profile of §56.2 along the removal process, on the clock grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Signs of the moving quantities -/

section Signs

variable {N : ℕ} [NeZero N]

private theorem mvS_fsQ_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r := by
  unfold fsQ fsPsi
  split_ifs <;> positivity

/-- `d_b^ψ ≥ 0` for `β ≥ 0` and `g ≥ 0`. -/
private theorem mvS_energy_nonneg {β : ℝ} (hβ : 0 ≤ β) {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveEnergy N β g S m b y := by
  rw [movingEnergy_energy_eq]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact setIntegral_nonneg (is_tm_box_meas N) fun z _ =>
      mul_nonneg (hg _) ((kerK_mass N).2 m z (siteEmb j)).1
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun k _ => mul_nonneg
      (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mvS_fsQ_nonneg hβ b _)

/-- `𝒵_b ≥ 0` for `g ≥ 0`. -/
private theorem mvS_cen_nonneg {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (Bs : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveCen N Bs g S m b y :=
  setIntegral_nonneg (is_tm_box_meas N) fun x _ => mul_nonneg (hg _)
    (is_se_convPrev_nonneg N (fun z => Finset.sum_nonneg fun i _ =>
      (is_rowZ_nonneg_le (S := S) _ z i).1) m x)

/-- `Σ_{l<a} ω_b(l) = Ψ(a − b)` collapsed at the endpoints. -/
private theorem mvS_weight_tail (β : ℝ) (m : ℕ) (b : ℝ) (a : ℕ) :
    ∑ l ∈ Finset.range a, moveW β m b l = moveCdfAt β m b a := by
  unfold moveW
  rw [Finset.sum_range_sub (fun j => moveCdfAt β m b j) a]
  simp [moveCdfAt]

/-- `Ψ(a − b) = e^{β(a − b)}/2` for `1 ≤ a ≤ m` and `a ≤ b`. -/
private theorem mvS_cdf_eq (β : ℝ) {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) {b : ℝ}
    (hab : (a : ℝ) ≤ b) : moveCdfAt β m b a = Real.exp (β * ((a : ℝ) - b)) / 2 := by
  have h0 : a ≠ 0 := by omega
  have h2 : (a : ℝ) - b ≤ 0 := by linarith
  unfold moveCdfAt moveCdf
  simp [h0, ham, h2]

private theorem mvS_siteEnergy_nonneg (S : Matrix (Site N) (Site N) ℂ) (j : Site N) :
    0 ≤ siteEnergy S j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by rw [chordSq_eq_sum]; positivity)

/-- `∫ Q_n = ∫ 𝓑_n + d` with `𝓑_n = Q_n − P_n ∗ d_•(·)`, at a unitary state. -/
private theorem mvS_Q_split {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) :
    ∫ x in torusBox N, testQ (scatW S) n x =
      (∫ x in torusBox N, (testQ (scatW S) n x -
        ∑ j, kerP N n x (siteEmb j) * siteEnergy S j)) + transEnergy S := by
  have hfin := is_tm_box_finite N
  have hQm : Measurable fun x => testQ (scatW S) n x :=
    (is_Q_meas (X := Unit) (N := N) (S := fun _ => S) (fun i k => measurable_const) n).comp
      (f := fun x : ℝ × ℝ => ((), x)) (measurable_const.prodMk measurable_id)
  have hQi : IntegrableOn (fun x => testQ (scatW S) n x) (torusBox N) :=
    is_tm_integrableOn_box hQm (B := 256 * (N : ℝ) ^ 2) fun x => by
      rw [abs_of_nonneg (is_Q_bound hS hn x).1]; exact (is_Q_bound hS hn x).2
  have hkm : ∀ j : Site N, Measurable fun x => kerP N n x (siteEmb j) := fun j =>
    (is_tm_kerP (N := N) n).1.comp (measurable_id.prodMk measurable_const)
  have hki : ∀ j : Site N, IntegrableOn (fun x => kerP N n x (siteEmb j)) (torusBox N) :=
    fun j => is_tm_integrableOn_box (hkm j) (B := sphereC N 1 ^ 2 * 4) fun x => by
      rw [abs_of_nonneg ((is_tm_kerP (N := N) n).2.1 x _).1]
      exact ((is_tm_kerP (N := N) n).2.1 x _).2
  have hPi : IntegrableOn (fun x => ∑ j, kerP N n x (siteEmb j) * siteEnergy S j)
      (torusBox N) := integrable_finsetSum _ fun j _ => (hki j).mul_const _
  rw [integral_sub hQi hPi, integral_finsetSum _ fun j _ => (hki j).mul_const _]
  simp only [integral_mul_const, is_tm_kerP_left, one_mul]
  rw [transEnergy_eq_sum_siteEnergy]
  ring

omit [NeZero N] in
/-- `ω ↦ ∫_{box} F(ω, x)` is integrable for jointly measurable, almost surely bounded `F`. -/
private theorem mvS_xint_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : X → ℝ × ℝ → ℝ} (hF : Measurable fun p : X × (ℝ × ℝ) => F p.1 p.2) {B : ℝ}
    (hb : ∀ᵐ a ∂μ, ∀ x, |F a x| ≤ B) :
    Integrable (fun a => ∫ x in torusBox N, F a x) μ := by
  have hfin := is_tm_box_finite N
  refine Integrable.of_bound (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox N))).aestronglyMeasurable
    (B * (volume.restrict (torusBox N)).real Set.univ) ?_
  filter_upwards [hb] with a ha
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact ha x)

end Signs

/-! ### The angular test at a sample with nonnegative strengths -/

section Weights

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

private theorem mvS_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) : openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem mvS_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

private theorem mvS_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (mvS_beta_nonneg hτ1) (Nat.cast_nonneg _))

private theorem mvS_copyP_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (mvS_beta_nonneg hτ1) (mvS_copyT_nonneg hτ0 hτ1 A i)

private theorem mvS_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := mvS_beta_nonneg hτ1
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn
    unfold copyT; linarith
  refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  unfold copyOmega copyP
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  linarith

private theorem mvS_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT
    nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  refine ⟨div_pos hβ ht0, ?_⟩
  rw [copyP, div_lt_one ht0]; linarith

private theorem mvS_pp_ge (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast mvS_openCount_le A i
  set t := copyT τ A i with htdef
  have hte : t = τ + copyBeta τ ncp * openCount A i := by rw [htdef]; unfold copyT; ring
  have ht1 : t ≤ 1 := by
    rw [hte]; nlinarith
  have htβ : τ ≤ t - copyBeta τ ncp := by rw [hte]; nlinarith
  have ht0 : 0 < t := by linarith
  have hpe : copyP τ A i * (1 - copyP τ A i) = copyBeta τ ncp * (t - copyBeta τ ncp) / t ^ 2 := by
    unfold copyP
    rw [← htdef]
    field_simp
  rw [hpe, le_div_iff₀ (by positivity)]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h2 : copyBeta τ ncp * τ ≤ copyBeta τ ncp * (t - copyBeta τ ncp) :=
    mul_le_mul_of_nonneg_left htβ hβ.le
  nlinarith [mul_pos hβ hτ0]

private theorem mvS_row_sum {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

private theorem mvS_alpha_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) : scatAlpha S i = 2 * (1 - (S i i).re) := by
  unfold scatAlpha scatW
  have hrow := mvS_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
  ring

private theorem mvS_diag_le {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) : ‖S i i‖ ≤ 1 := by
  have hrow := mvS_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

private theorem mvS_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
    (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
  have hb' : ¬ ‖b‖ = 1 := hb.ne
  simp only [closeMean, hb', ↓reduceIte]
  have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
    intro y
    have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this
      linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    rw [closeGamma, norm_div, hz]
    exact one_div_le_one_div_of_le hpos hden
  have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
  rwa [probReal_univ, mul_one] at this

/-- `‖μ‖ α_i ≤ 2/(p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary `S`. -/
private theorem mvS_mean_alpha_le {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * scatAlpha S i ≤ 2 / (p * (1 - p)) := by
  have hd := mvS_alpha_eq hS i
  have hs := mvS_diag_le hS i
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hR : 0 < 2 / (p * (1 - p)) := by positivity
  have hα0 : 0 ≤ scatAlpha S i := Finset.sum_nonneg fun j _ => sq_nonneg _
  set s := S i i with hsdef
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have : scatAlpha S i = 0 := by rw [hd, heq]; ring
    rw [this, mul_zero]
    exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have h1s : 0 < 1 - s.re := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ := mvS_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hbsq
  calc ‖closeMean ν β b‖ * scatAlpha S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) * (2 * (1 - s.re)) := by
        rw [hd]
        exact mul_le_mul (hμ.trans (h2.trans h3)) le_rfl (by linarith) (by positivity)
    _ = 2 / (p * (1 - p)) := by
        field_simp

private theorem mvS_E_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} {η : Site N → ℝ}
    (hη : ∀ i, 0 ≤ η i) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    0 ≤ testE (scatW S) η n x ∧
      testE (scatW S) η n x ≤ 64 * ∑ i, η i * scatAlpha S i := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨is_E_nonneg hη n x, ?_⟩
  have hb : ∀ y, ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤
      64 * ∑ i, η i * scatAlpha S i := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (is_rowEn_le (S := S) hR hn y i) (hη i)
    linarith
  have huc : Continuous fun y => ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (is_sd_rowEn_cont _ _ i)
  have := is_se_convPrev_mono N huc continuous_const hb n x
  unfold testE
  rwa [is_convPrev_const] at this

end Weights

section Eta

variable (e : Removal) [e.IsRegular]

omit [e.IsRegular] in
private theorem mvS_eta_nonneg (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (w : e.Ω) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (i : Site e.N) : 0 ≤ initialSelected_eta e w A y i := by
  have h1 := (mvS_copyOmega_mem hτ0 hτ1.le (e.closed A) i).2
  have h2 := mvS_copyP_nonneg hτ0.le hτ1.le (e.closed A) i
  unfold initialSelected_eta
  have := norm_nonneg (e.copyMean w A y i)
  linarith

private theorem mvS_eta_meas [SFinite e.shift] (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => initialSelected_eta e p.1 A p.2 i := by
  have hμ : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
    unfold Removal.copyMean
    split_ifs
    · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
      exact measurable_const.add (measurable_const.mul
        ((initialSelected_state_meas e A i i).sub measurable_const))
    · exact measurable_const
  exact ((hμ.norm.add measurable_const).sub measurable_const).add measurable_const

/-- `η_i α_i` is bounded at a sample with nonnegative strengths when `n_cp τ ≥ 1`. -/
private theorem mvS_eta_alpha_le [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) :
    initialSelected_eta e w A y i * scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) + 8 := by
  have hS := initialSelected_state_unit' e hw hτ0 hτ1.le A y
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hω := mvS_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i
  have hp0 := mvS_copyP_nonneg (ncp := e.ncp) hτ0.le hτ1.le (e.closed A) i
  have hp1 : copyP e.τ (e.closed A) i ≤ 1 := by
    refine (copyP_le hτ0 hτ1.le hncp (e.closed A) i).trans ?_
    rw [div_le_one (by positivity)]
    exact hp
  have hα0 : 0 ≤ scatAlpha (e.state w A y) i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hα4 := is_se_alpha_le hS i
  have hB0 : 0 ≤ 2 / (copyBeta e.τ e.ncp * e.τ) := by
    have := mul_pos hβ hτ0
    positivity
  have hmu : ‖e.copyMean w A y i‖ * scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) := by
    unfold Removal.copyMean
    split_ifs with hn
    · obtain ⟨hq0, hq1⟩ := mvS_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      have hpp := mvS_pp_ge hncp hτ0 hτ1 (e.closed A) i hn
      refine (mvS_mean_alpha_le hS i hq0 hq1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      exact div_le_div_of_nonneg_left (by norm_num) this hpp
    · simp only [norm_zero, zero_mul]; exact hB0
  have h2 : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤ 2 := by
    linarith [hω.1]
  have h2' : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
      scatAlpha (e.state w A y) i ≤ 2 * 4 :=
    mul_le_mul h2 hα4 hα0 (by norm_num)
  unfold initialSelected_eta
  nlinarith

/-- A pointwise bound for the angular test `E_m` at a sample with nonnegative strengths. -/
private theorem mvS_E_pt [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ) :
    0 ≤ testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m x ∧
      testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m x ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  have h := mvS_E_le (S := e.state w A y) (η := initialSelected_eta e w A y)
    (fun i => mvS_eta_nonneg e hτ0 hτ1 w A y i) hm x
  refine ⟨h.1, h.2.trans ?_⟩
  have hsum : ∑ i, initialSelected_eta e w A y i * scatAlpha (e.state w A y) i ≤
      ∑ _i : Site e.N, (2 / (copyBeta e.τ e.ncp * e.τ) + 8) :=
    Finset.sum_le_sum fun i _ => mvS_eta_alpha_le e hτ0 hτ1 hncp hp hw A y i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul] at hsum
  push_cast at hsum
  nlinarith

end Eta

/-! ### The averaged tests of the experiment: measurability and bounds -/

section Tests

variable (e : Removal) [e.IsRegular]

omit [e.IsRegular] in
private theorem mvS_grid_meas2 {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {G : Z → e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ A, Measurable fun p : Z × (e.Ω × (Fin e.m → ℝ)) => G p.1 p.2.1 A p.2.2)
    (k : ℕ) :
    Measurable fun p : Z × e.GridΩ n => G p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) := by
  have hY : Measurable fun ω : e.GridΩ n => clockY ω.2 k := by
    refine Measurable.of_eval fun a => ?_
    exact e.grid_measurable (G := fun _ _ y => y a)
      (fun _ => (measurable_pi_apply a).comp measurable_snd) k
  have hR : ∀ A : Finset (Fin e.m), MeasurableSet {ω : e.GridΩ n | clockRung ω.2 k = A} := by
    intro A
    have h : Measurable fun ω : e.GridΩ n => if clockRung ω.2 k = A then (1 : ℝ) else 0 :=
      e.grid_measurable (G := fun _ B _ => if B = A then (1 : ℝ) else 0)
        (fun _ => measurable_const) k
    have he : {ω : e.GridΩ n | clockRung ω.2 k = A} =
        (fun ω : e.GridΩ n => if clockRung ω.2 k = A then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext ω
      by_cases hω : clockRung ω.2 k = A <;> simp [hω]
    rw [he]
    exact h (measurableSet_singleton (1 : ℝ))
  have hsum : (fun p : Z × e.GridΩ n => G p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k)) =
      fun p => ∑ A : Finset (Fin e.m),
        if clockRung p.2.2 k = A then G p.1 p.2.1 A (clockY p.2.2 k) else 0 := by
    funext p
    simp
  rw [hsum]
  refine Finset.measurable_sum _ fun A _ => ?_
  exact Measurable.ite (measurable_snd (hR A))
    ((hG A).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (hY.comp measurable_snd))))
    measurable_const

private theorem mvS_Phi_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ)
    (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      initialSelected_phi e g m q.1 q.2.1 A q.2.2 :=
  is_gint_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ)) hg
    (F := fun a x => testQ (scatW (e.state a.1 A a.2)) m x)
    (is_Q_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => initialSelected_state_meas e A i k) m)

private theorem mvS_Ebar_meas [SFinite e.shift] {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ)
    (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      initialSelected_ebar e g m q.1 q.2.1 A q.2.2 :=
  is_gint_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ)) hg
    (F := fun a x => testE (scatW (e.state a.1 A a.2)) (initialSelected_eta e a.1 A a.2) m x)
    (is_E_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => initialSelected_state_meas e A i k)
      (η := fun a => initialSelected_eta e a.1 A a.2) (fun i => mvS_eta_meas e A i) m)

private theorem mvS_gen_meas [IsProbabilityMeasure e.shift] {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initialSelected_phi e g m q.1 q.2.1 A' y'') A
          q.2.2 0 := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have hup : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ =>
      (r.1.1, (r.1.2.1, Function.update r.1.2.2 a r.2)) := by
    have h1 : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ =>
        Function.update r.1.2.2 a r.2 :=
      (measurable_update' (a := a)).comp (measurable_fst.snd.snd.prodMk measurable_snd)
    exact measurable_fst.fst.prodMk ((measurable_fst.snd.fst).prodMk h1)
  have hF : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ =>
      initialSelected_phi e g m r.1.1 r.1.2.1 (insert a A) (Function.update r.1.2.2 a r.2) -
        initialSelected_phi e g m r.1.1 r.1.2.1 A r.1.2.2 := by
    have h1 := (mvS_Phi_meas e hg m (insert a A)).comp hup
    have hfst : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ => r.1 :=
      measurable_fst
    have h2 := (mvS_Phi_meas e hg m A).comp hfst
    exact h1.sub h2
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := e.shift)).measurable

private theorem mvS_nodePhi_meas {ng : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable (initialSelected_nodePhi (ng := ng) e g m k) :=
  mvS_grid_meas2 e (G := fun y0 w A y' => initialSelected_phi e g m y0 w A y')
    (mvS_Phi_meas e hg m) k

private theorem mvS_nodeE_meas [SFinite e.shift] {ng : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (m k : ℕ) : Measurable (initialSelected_nodeE (ng := ng) e g m k) :=
  mvS_grid_meas2 e (G := fun y0 w A y' => initialSelected_ebar e g m y0 w A y')
    (mvS_Ebar_meas e hg m) k

private theorem mvS_mart_meas [IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m jt : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      e.gridMart gr (fun _ ω A y' => initialSelected_phi e g m p.1 ω.1 A y') jt p.2 := by
  unfold Removal.gridMart
  refine Finset.measurable_sum _ fun k _ => ?_
  have hgen : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initialSelected_phi e g m p.1 p.2.1 A' y'')
        (clockRung p.2.2 k) (clockY p.2.2 k) 0 :=
    mvS_grid_meas2 e (G := fun y0 w A y' =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initialSelected_phi e g m y0 w A' y'') A y' 0)
      (mvS_gen_meas e hg m) k
  exact (((mvS_nodePhi_meas e hg m (k + 1)).sub (mvS_nodePhi_meas e hg m k)).sub
    (measurable_const.mul hgen))

omit [e.IsRegular] in
/-- The generator of a bounded functional is bounded. -/
private theorem mvS_clockGen_bound [IsProbabilityMeasure e.shift]
    {F : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hF : ∀ A y, |F A y| ≤ B) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |clockGen (fun _ => e.shift) (fun A y _ => F A y) A y 0| ≤ e.m * (2 * B) := by
  unfold clockGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF A y)
  have h1 : ∀ a ∈ Aᶜ, |∫ z, (F (insert a A) (Function.update y a z) - F A y) ∂e.shift| ≤ 2 * B :=
    fun a _ => by
      have := norm_integral_le_of_norm_le_const (μ := e.shift)
        (f := fun z => F (insert a A) (Function.update y a z) - F A y) (C := 2 * B)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]
          calc |F (insert a A) (Function.update y a z) - F A y|
              ≤ |F (insert a A) (Function.update y a z)| + |F A y| := abs_sub _ _
            _ ≤ B + B := add_le_add (hF _ _) (hF _ _)
            _ = 2 * B := by ring)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have : (Aᶜ).card ≤ e.m := by
    calc (Aᶜ).card ≤ (Finset.univ : Finset (Fin e.m)).card := Finset.card_le_univ _
      _ = e.m := by simp
  exact_mod_cast this

omit [e.IsRegular] in
private theorem mvS_gaverage_le {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B)
    (y0 : ℝ × ℝ) :
    0 ≤ ∫ x in torusBox e.N, g (y0 - x) * f x ∧
      ∫ x in torusBox e.N, g (y0 - x) * f x ≤ B := by
  have hfin := is_tm_box_finite e.N
  have hB : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hBg : 0 ≤ C₀ / L ^ 2 := le_trans (hg.nonneg 0) (hg.le 0)
  refine ⟨setIntegral_nonneg (is_tm_box_meas e.N) fun x _ => mul_nonneg (hg.nonneg _) (hf0 x), ?_⟩
  have hi : IntegrableOn (fun x => g (y0 - x) * f x) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hf) (B := C₀ / L ^ 2 * B) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) (hf0 x))]
      exact mul_le_mul (hg.le _) (hfB x) (hf0 x) hBg
  have hi2 : IntegrableOn (fun x => g (y0 - x) * B) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul measurable_const) (B := C₀ / L ^ 2 * B) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) hB)]
      exact mul_le_mul_of_nonneg_right (hg.le _) hB
  calc ∫ x in torusBox e.N, g (y0 - x) * f x ≤ ∫ x in torusBox e.N, g (y0 - x) * B :=
        setIntegral_mono_on hi hi2 (is_tm_box_meas e.N) fun x _ =>
          mul_le_mul_of_nonneg_left (hfB x) (hg.nonneg _)
    _ = B := by rw [integral_mul_const, is_tm_dens_flip hg y0, one_mul]

private theorem mvS_Phi_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initialSelected_phi e g m y0 w A y ∧
      initialSelected_phi e g m y0 w A y ≤ 256 * (e.N : ℝ) ^ 2 := by
  have hU := initialSelected_state_unit' e hw hτ0 hτ1.le A y
  have hQm : Measurable fun x => testQ (scatW (e.state w A y)) m x :=
    (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  exact mvS_gaverage_le e hg hQm (fun x => (is_Q_bound hU hm x).1)
    (fun x => (is_Q_bound hU hm x).2) y0

private theorem mvS_Ebar_bound [IsProbabilityMeasure e.shift] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initialSelected_ebar e g m y0 w A y ∧
      initialSelected_ebar e g m y0 w A y ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  have hEm : Measurable fun x =>
      testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m x :=
    (is_E_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) (η := fun _ => initialSelected_eta e w A y)
      (fun i => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  exact mvS_gaverage_le e hg hEm (fun x => (mvS_E_pt e hτ0 hτ1 hncp hp hw hm A y x).1)
    (fun x => (mvS_E_pt e hτ0 hτ1 hncp hp hw hm A y x).2) y0

/-- The compensator of the `g`-averaged sphere test is bounded at a good sample. -/
private theorem mvS_mart_bound [IsProbabilityMeasure e.shift] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {ng : ℕ} (gr : GridNodes ng)
    (jt : ℕ) (c : ClockSpace (Fin 1) ng e.m) (y0 : ℝ × ℝ) :
    |e.gridMart gr (fun _ ω A y' => initialSelected_phi e g m y0 ω.1 A y') jt (w, c)| ≤
      ∑ k ∈ Finset.range jt, (2 * (256 * (e.N : ℝ) ^ 2) +
        clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) := by
  unfold Removal.gridMart
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hb : ∀ A y, |initialSelected_phi e g m y0 w A y| ≤ 256 * (e.N : ℝ) ^ 2 := fun A y => by
    have := mvS_Phi_bound e hg hτ0 hτ1 hw hm A y y0
    rw [abs_of_nonneg this.1]; exact this.2
  have hgen := mvS_clockGen_bound e (F := fun A y => initialSelected_phi e g m y0 w A y) hb
    (clockRung c k) (clockY c k)
  have hh := is_tm_step_nonneg gr k
  have h1 := hb (clockRung c (k + 1)) (clockY c (k + 1))
  have h2 := hb (clockRung c k) (clockY c k)
  calc |initialSelected_phi e g m y0 (w, c).1 (clockRung (w, c).2 (k + 1))
            (clockY (w, c).2 (k + 1)) -
        initialSelected_phi e g m y0 (w, c).1 (clockRung (w, c).2 k) (clockY (w, c).2 k) -
        clockStep gr k * clockGen (fun _ => e.shift)
          (fun A y _ => initialSelected_phi e g m y0 (w, c).1 A y)
          (clockRung (w, c).2 k) (clockY (w, c).2 k) 0|
      ≤ |initialSelected_phi e g m y0 w (clockRung c (k + 1)) (clockY c (k + 1))| +
        |initialSelected_phi e g m y0 w (clockRung c k) (clockY c k)| +
        clockStep gr k * |clockGen (fun _ => e.shift)
          (fun A y _ => initialSelected_phi e g m y0 w A y) (clockRung c k) (clockY c k) 0| := by
        refine (abs_sub _ _).trans ?_
        refine add_le_add ((abs_sub _ _).trans le_rfl) ?_
        rw [abs_mul, abs_of_nonneg hh]
    _ ≤ 256 * (e.N : ℝ) ^ 2 + 256 * (e.N : ℝ) ^ 2 + clockStep gr k *
        (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) :=
        add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left hgen hh)
    _ = _ := by ring

end Tests

/-! ### Integrability against the box and the grid law -/

section Lambda

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

/-- A jointly measurable function that is almost surely bounded is integrable against the
product of the box and the grid law. -/
private theorem mvS_integrable_prod {G : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hG : Measurable G) {B : ℝ}
    (hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |G (y, ω)| ≤ B) :
    Integrable G ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have := is_tm_box_finite e.N
  refine Integrable.of_bound hG.aestronglyMeasurable B ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (torusBox e.N)) (ν := e.gridLaw hν gr)).ae hb] with p hp
  rw [Real.norm_eq_abs]
  exact hp p.1

private theorem mvS_nodePhi_ae {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (k : ℕ) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y : ℝ × ℝ,
      |initialSelected_nodePhi e g m k (y, ω)| ≤ 256 * (e.N : ℝ) ^ 2 := by
  filter_upwards [e.grid_str_nonneg hν gr] with ω hω y
  have := mvS_Phi_bound e hg hτ0 hτ1 hω hm (clockRung ω.2 k) (clockY ω.2 k) y
  unfold initialSelected_nodePhi
  rw [abs_of_nonneg this.1]
  exact this.2

private theorem mvS_nodeE_ae {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (k : ℕ) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y : ℝ × ℝ,
      |initialSelected_nodeE e g m k (y, ω)| ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  filter_upwards [e.grid_str_nonneg hν gr] with ω hω y
  have := mvS_Ebar_bound e hg hτ0 hτ1 hncp hp hω hm (clockRung ω.2 k) (clockY ω.2 k) y
  unfold initialSelected_nodeE
  rw [abs_of_nonneg this.1]
  exact this.2

/-- The centre average is `V⁻¹` times the integral over the box and the grid law, for an
integrable selected integrand. -/
private theorem mvS_cAvg_eq' {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)} {F : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hint : Integrable ({p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
      (fun p => F p.1 p.2)) ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr 𝒜 F = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
      (fun p => F p.1 p.2) p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  unfold Removal.cAvg
  congr 1
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Set.indicator, Set.mem_ofPred_eq]

/-- The average over all events: no selection. -/
private theorem mvS_cAvg_univ {F : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hint : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr (fun _ => Set.univ) F = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, F p.1 p.2
      ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have hset : {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ (fun _ : ℝ × ℝ => (Set.univ : Set (e.GridΩ ng)))
      p.1}
      = Set.univ := by
    ext p; simp
  have h1 : ({p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ (fun _ : ℝ × ℝ => (Set.univ : Set (e.GridΩ ng)))
      p.1}.indicator
      (fun p => F p.1 p.2)) = fun p => F p.1 p.2 := by
    rw [hset]; exact Set.indicator_univ _
  rw [mvS_cAvg_eq' e gr (by rw [h1]; exact hint), h1]

end Lambda

/-! ### The sphere test as a functional of the copy matrix -/

section CopySum

variable {N : ℕ} [NeZero N] {ncp : ℕ}

private theorem mvS_se_alphaSum_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) : ∑ x, scatAlpha S x ≤ 4 * (N : ℝ) ^ 2 := by
  calc ∑ x, scatAlpha S x ≤ ∑ _x : Site N, (4 : ℝ) :=
        Finset.sum_le_sum fun x _ => is_se_alpha_le hS x
    _ = 4 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

private theorem mvS_tm_sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem mvS_tm_copy_energy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (Site N × Fin ncp)) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (X : Site N → EuclideanSpace ℝ (Fin 5)) :
    ∑ a, cRowE (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1) a =
      ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 := by
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hk : ∀ u v : EuclideanSpace ℝ (Fin 5), ‖u - v‖ ^ 2 = ∑ k, (u k - v k) ^ 2 := fun u v => by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have h1 : ∀ a : CopyIdx (Site N) ncp,
      cRowE (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1) a =
        ∑ l, ∑ k : Fin 5, ‖copyMatrix τ A S a l‖ ^ 2 * (X a.1 k - X l.1 k) ^ 2 := fun a => by
    rw [is_tm_cRowE_eq hU]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_sub_rev, hk, Finset.mul_sum]
  have h2 : ∑ a : CopyIdx (Site N) ncp, cRowE (copyMatrix τ A S)
      (fun c : CopyIdx (Site N) ncp => X c.1) a =
      ∑ k : Fin 5, dataEnergy (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1 k) := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, mvS_tm_sum_comm3]
    rfl
  have h3 : ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
      ∑ k : Fin 5, dataEnergy S (fun i : Site N => X i k) := by
    unfold dataEnergy
    have : ∀ i j : Site N, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
        ∑ k : Fin 5, ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2 := fun i j => by
      rw [hk, Finset.mul_sum]
    simp only [this]
    exact mvS_tm_sum_comm3 (fun i j k => ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2)
  rw [h2, h3]
  exact Finset.sum_congr rfl fun k _ => dataEnergy_copyMatrix hτ0 hτ1.le hncp A S
      (fun i : Site N => X i k)

private theorem mvS_gKer_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    ∫ x in torusBox N, gKer N n g y x * u x =
      ∫ z in torusBox N, g (y - z) * convPrev N n u z := by
  have hfin := is_tm_box_finite N
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := is_tm_kerP (N := N) n
    change ∫ x in torusBox N, (∫ z in torusBox N, g (y - z) * kerP N n z x) * u x =
      ∫ z in torusBox N, g (y - z) * ∫ x in torusBox N, kerP N n z x * u x
    have hint : Integrable (Function.uncurry fun x z => g (y - z) * kerP N n z x * u x)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4) * B)
          (ae_of_all _ fun r => ?_)
      · exact (((hg.meas.comp (measurable_const.sub measurable_snd)).mul
          (hkm.comp (measurable_snd.prodMk measurable_fst))).mul
          (hu.comp measurable_fst)).aestronglyMeasurable
      · change ‖g (y - r.2) * kerP N n r.2 r.1 * u r.1‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hkb r.2 r.1).1)]
        have hg0 : 0 ≤ g (y - r.2) := hg.nonneg _
        have hg1 : 0 ≤ C₀ / L ^ 2 := le_trans hg0 (hg.le _)
        refine mul_le_mul (mul_le_mul (hg.le _) (hkb r.2 r.1).2 (hkb r.2 r.1).1 hg1) (hB _)
          (abs_nonneg _) ?_
        exact mul_nonneg hg1 (mul_nonneg (sq_nonneg _) (by norm_num))
    have h1 : ∀ x, (∫ z in torusBox N, g (y - z) * kerP N n z x) * u x =
        ∫ z in torusBox N, g (y - z) * kerP N n z x * u x := fun x => by
      rw [← integral_mul_const]
    simp_rw [h1]
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change ∫ x in torusBox N, g (y - z) * kerP N n z x * u x = _
    simp_rw [mul_assoc]
    rw [integral_const_mul]

private theorem mvS_rowEn_sum_eq (S : Matrix (Site N) (Site N) ℂ)
    (X : Site N → EuclideanSpace ℝ (Fin 5)) :
    ∑ i, rowEn (scatW S) X i = ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 := by
  unfold rowEn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · unfold scatW
    simp [Matrix.sub_apply, h]

end CopySum

section Bridge

variable (e : Removal) [e.IsRegular]

private theorem mvS_bridge {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    initialSelected_phi e g m y0 w A y = testAt e.N m g y0 fun X => ∑ a, cRowE
      (copyMatrix e.τ (e.closed A) (e.state w A y)) (fun c : CopyIdx (Site e.N) e.ncp => X c.1) a
          := by
  have hU := initialSelected_state_unit' e hw hτ0 hτ1.le A y
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  have hen : ∀ x, ∑ a, cRowE (copyMatrix e.τ (e.closed A) (e.state w A y))
      (fun c : CopyIdx (Site e.N) e.ncp => sphereTest e.N (2 ^ m) x c.1) a =
      ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i := fun x => by
    rw [mvS_tm_copy_energy hτ0 hτ1 hncp (e.closed A) hU, mvS_rowEn_sum_eq]
  unfold testAt initialSelected_phi
  simp_rw [hen]
  have hum : Measurable fun x => ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i :=
    (continuous_finsetSum _ fun i _ => is_sd_rowEn_cont _ _ i).measurable
  have hub : ∀ x, |∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i| ≤
      256 * (e.N : ℝ) ^ 2 := fun x => by
    have hnn : 0 ≤ ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i :=
      Finset.sum_nonneg fun i _ => is_sd_rowEn_nonneg (fun j k => sq_nonneg _) _ i
    rw [abs_of_nonneg hnn]
    calc ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i
        ≤ ∑ i, 64 * scatAlpha (e.state w A y) i :=
          Finset.sum_le_sum fun i _ => is_rowEn_le hR hm x i
      _ = 64 * ∑ i, scatAlpha (e.state w A y) i := by rw [Finset.mul_sum]
      _ ≤ 64 * (4 * (e.N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (mvS_se_alphaSum_le hU) (by norm_num)
      _ = 256 * (e.N : ℝ) ^ 2 := by ring
  rw [mvS_gKer_eq hg m y0 hum hub]
  rfl

variable {ng : ℕ} (gr : GridNodes ng)

/-- At a good sample the compensated martingale of the test-form functional is the one of the
`g`-averaged sphere test. -/
private theorem mvS_test_mart {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (jt : ℕ) (c : ClockSpace (Fin 1) ng e.m) (y0 : ℝ × ℝ) :
    e.gridMart gr (fun _ ω A y' => testAt e.N m g y0 fun X => ∑ a, cRowE
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
        (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt (w, c) =
      e.gridMart gr (fun _ ω A y' => initialSelected_phi e g m y0 ω.1 A y') jt (w, c) := by
  have hbr : ∀ A y', testAt e.N m g y0 (fun X => ∑ a, cRowE
      (copyMatrix e.τ (e.closed A) (e.state w A y'))
      (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) = initialSelected_phi e g m y0 w A y' := fun
          A y' =>
    (mvS_bridge e hg hτ0 hτ1 hncp hw hm A y' y0).symm
  unfold Removal.gridMart
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hbr]

end Bridge

/-! ### The initial state of the grid -/

section Start

variable (e : Removal) [e.IsRegular]

omit [e.IsRegular] in
private theorem mvS_copyT_empty (hncp : 0 < e.ncp) (x : Site e.N) : copyT e.τ (∅ : Finset e.Lab) x
    = 1 := by
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  have hc : openCount (∅ : Finset e.Lab) x = e.ncp := by
    unfold openCount
    simp
  unfold copyT copyBeta
  rw [hc]
  field_simp
  ring

omit [e.IsRegular] in
private theorem mvS_state_init (hncp : 0 < e.ncp) (w : e.Ω) : e.state w ∅ 0 = e.initial w := by
  unfold Removal.state Removal.initial physCopyState
  have h1 : e.closed ∅ = ∅ := by simp [Removal.closed]
  rw [h1]
  have h2 : physAbsorb (e.str w) e.τ (∅ : Finset e.Lab) = e.str w := by
    funext x
    unfold physAbsorb
    rw [mvS_copyT_empty e hncp x, mul_one]
  have h3 : ∀ y : e.Lab → ℝ, physHam (e.ham w) (e.str w) (∅ : Finset e.Lab) y =
      e.ham w := fun y => by
    simp [physHam]
  rw [h2, h3]

omit [e.IsRegular] in
/-- The state at node `0` of the grid is `S(0)`. -/
private theorem mvS_state_zero (hncp : 0 < e.ncp) {ng : ℕ} (w : e.Ω)
    (c : ClockSpace (Fin 1) ng e.m) :
    e.state w (clockRung c 0) (clockY c 0) = e.initial w := by
  have hr : clockRung c 0 = ∅ := by simp [clockRung]
  have hy : clockY c 0 = 0 := by
    funext a
    simp [clockY, hr]
  rw [hr, hy, mvS_state_init e hncp]

private theorem mvS_initial_meas (hncp : 0 < e.ncp) (i j : Site e.N) :
    Measurable fun w : e.Ω => e.initial w i j := by
  have e1 : (fun w : e.Ω => e.initial w i j) = fun w => e.state w ∅ 0 i j :=
    funext fun w => by rw [mvS_state_init e hncp]
  rw [e1]
  exact (initialSelected_state_meas e ∅ i j).comp (f := fun w : e.Ω => (w, (0 : Fin e.m → ℝ)))
    (measurable_id.prodMk measurable_const)

private theorem mvS_initial_unitary (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) : e.initial w ∈ unitaryGroup (Site e.N) ℂ := by
  rw [← mvS_state_init e hncp]
  exact initialSelected_state_unit' e hw hτ0 hτ1.le ∅ 0

end Start

/-! ### The initial value -/

section Init

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

/-- The initial value of the grid form of (56.3) [eq:C18]: by the entrance bound of the sphere test
at the levels `l ≥ a` and the weight `Σ_{l<a} ω_b(l) = Ψ(a − b)` below, for `V⁻¹ E F⁽⁴⁾(0) ≤ X`
and `V⁻¹ E d(0) ≤ Y`. -/
private theorem mvS_init {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {m a : ℕ} (ham : a ≤ m)
    (hm : (2 : ℝ) ^ m ≤ e.N) {β : ℝ} (hβ : 0 < β) (b₀ : ℝ) {Ci X Y : ℝ} (hCi : 0 ≤ Ci)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hini : ∀ n : ℕ, (2 : ℝ) ^ n ≤ e.N →
      ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
          ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law ≤
        Ci / ((2 : ℝ) ^ n * (e.N : ℝ) ^ 2) *
          Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
            ∫ w, transEnergy (e.initial w) ∂e.law))
    (hX : ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ (e.N : ℝ) ^ 2 * X)
    (hY : ∫ w, transEnergy (e.initial w) ∂e.law ≤ (e.N : ℝ) ^ 2 * Y) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, (∑ l ∈ Finset.range (m + 1), moveW β m b₀ l *
        (initialSelected_nodePhi e (movingEnergy_dens e.N g m m) m 0 p -
          initialSelected_nodePhi e (movingEnergy_dens e.N g m l) l 0 p))
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) ≤
      2 * (Ci * ((2 : ℝ) ^ a)⁻¹ * Real.sqrt (X * Y)) + Y * moveCdfAt β m b₀ a := by
  classical
  have hfinB := is_tm_box_finite e.N
  set V : ℝ := (e.N : ℝ) ^ 2 with hV
  have hVpos : 0 < V := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  set μ : Measure (e.GridΩ ng) := e.gridLaw hν gr with hμ
  set Λ : Measure ((ℝ × ℝ) × e.GridΩ ng) := (volume.restrict (torusBox e.N)).prod μ with hΛ
  set Gd : ℕ → ℝ × ℝ → ℝ := movingEnergy_dens e.N g m with hGd
  have hGdd : ∀ l, TorusDensity e.N C₀ L (Gd l) := fun l => movingEnergy_dens_density hg m l
  have hlN : ∀ l ≤ m, (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have hgood : ∀ᵐ ω ∂μ, ∀ x, 0 ≤ e.str ω.1 x :=
    e.grid_str_nonneg hν gr
  have hgoodw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x :=
    e.str_nonneg
  have hU : ∀ w : e.Ω, (∀ x, 0 ≤ e.str w x) → e.initial w ∈ unitaryGroup (Site e.N) ℂ :=
    fun w hw => mvS_initial_unitary e hncp hτ0 hτ1 hw
  have hIm : ∀ i j, Measurable fun ω : e.GridΩ ng => e.initial ω.1 i j := fun i j =>
    (mvS_initial_meas e hncp i j).comp measurable_fst
  have hIm' : ∀ i j, Measurable fun w : e.Ω => e.initial w i j := mvS_initial_meas e hncp
  -- the integrals over the grid law of functions of the sample
  have hfst : ∀ φ : e.Ω → ℝ, ∫ ω, φ ω.1 ∂μ = ∫ w, φ w ∂e.law := fun φ => by
    rw [hμ]
    unfold Removal.gridLaw
    rw [integral_fun_fst]
    simp
  -- the total masses `f_l = ∫ Q_l(0)` and the errors `𝓑_n`
  set f : ℕ → e.GridΩ ng → ℝ := fun l ω => ∫ x in torusBox e.N, testQ (scatW (e.initial ω.1)) l x
    with hf
  set Bn : ℕ → e.Ω → ℝ × ℝ → ℝ := fun n w x => testQ (scatW (e.initial w)) n x -
      ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j with hBn
  have hQm : ∀ n, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
      testQ (scatW (e.initial p.1.1)) n p.2 := fun n =>
    is_Q_meas (X := e.GridΩ ng) (S := fun ω => e.initial ω.1) hIm n
  have hsiteM : ∀ j : Site e.N, Measurable fun ω : e.GridΩ ng => siteEnergy (e.initial ω.1) j :=
    fun j => Finset.measurable_sum _ fun k _ => (is_W_meas hIm j k).mul_const _
  have hBm : ∀ n, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => Bn n p.1.1 p.2 := fun n =>
    (hQm n).sub (Finset.measurable_sum _ fun j _ =>
      ((is_tm_kerP (N := e.N) n).1.comp (measurable_snd.prodMk measurable_const)).mul
        ((hsiteM j).comp measurable_fst))
  set BB : ℝ := 256 * V + sphereC e.N 1 ^ 2 * 4 * (V * (8 * V / Real.pi ^ 2)) with hBB
  have hBb : ∀ n ≤ m, ∀ w : e.Ω, (∀ x, 0 ≤ e.str w x) → ∀ x, |Bn n w x| ≤ BB := by
    intro n hn w hw x
    have hQ := is_Q_bound (hU w hw) (hlN n hn) x
    have hk := fun j : Site e.N => (is_tm_kerP (N := e.N) n).2.1 x (siteEmb j)
    have hd := fun j : Site e.N => mvS_siteEnergy_nonneg (e.initial w) j
    have hP0 : 0 ≤ ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hk j).1 (hd j)
    have hP1 : ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j ≤
        sphereC e.N 1 ^ 2 * 4 * (V * (8 * V / Real.pi ^ 2)) := by
      calc ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j
          ≤ ∑ j, sphereC e.N 1 ^ 2 * 4 * siteEnergy (e.initial w) j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk j).2 (hd j)
        _ = sphereC e.N 1 ^ 2 * 4 * transEnergy (e.initial w) := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (transEnergy_le (hU w hw)) (by positivity)
    simp only [hBn]
    rw [abs_le]
    constructor <;> linarith [hQ.1, hQ.2]
  -- integrability on the grid law
  have hfi : ∀ l ≤ m, Integrable (f l) μ := fun l hl =>
    mvS_xint_int (N := e.N) μ (F := fun ω x => testQ (scatW (e.initial ω.1)) l x) (hQm l)
      (B := 256 * V) (by
        filter_upwards [hgood] with ω hω x
        rw [abs_of_nonneg (is_Q_bound (hU ω.1 hω) (hlN l hl) x).1]
        exact (is_Q_bound (hU ω.1 hω) (hlN l hl) x).2)
  set cB : ℕ → e.GridΩ ng → ℝ := fun n ω => cNorm1 e.N (Bn n ω.1) with hcB
  have hcBi : ∀ n ≤ m, Integrable (cB n) μ := fun n hn => by
    have h := (mvS_xint_int (N := e.N) μ (F := fun ω x => |Bn n ω.1 x|)
      (continuous_abs.measurable.comp (hBm n)) (B := BB) (by
        filter_upwards [hgood] with ω hω x
        rw [abs_abs]; exact hBb n hn ω.1 hω x)).const_mul V⁻¹
    exact h
  set dE : e.GridΩ ng → ℝ := fun ω => transEnergy (e.initial ω.1) with hdE
  have hdEi : Integrable dE μ := by
    refine Integrable.of_bound ?_ (V * (8 * V / Real.pi ^ 2)) ?_
    · have : Measurable dE := by
        simp only [hdE, transEnergy_eq_sum_siteEnergy]
        exact Finset.measurable_sum _ fun j _ => hsiteM j
      exact this.aestronglyMeasurable
    · filter_upwards [hgood] with ω hω
      have h0 : 0 ≤ transEnergy (e.initial ω.1) :=
        Finset.sum_nonneg fun j _ => mvS_siteEnergy_nonneg (e.initial ω.1) j
      change ‖transEnergy (e.initial ω.1)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact transEnergy_le (hU ω.1 hω)
  -- the node-`0` averages are the total masses
  have hΦ : ∀ l ≤ m, ∫ p, initialSelected_nodePhi e (Gd l) l 0 p ∂Λ = ∫ ω, f l ω ∂μ := by
    intro l hl
    have e1 : ∀ p : (ℝ × ℝ) × e.GridΩ ng, initialSelected_nodePhi e (Gd l) l 0 p =
        ∫ x in torusBox e.N, Gd l (p.1 - x) * testQ (scatW (e.initial p.2.1)) l x := fun p => by
      unfold initialSelected_nodePhi initialSelected_phi
      rw [mvS_state_zero e hncp]
    simp only [e1]
    exact is_gavg_int (hGdd l) μ (F := fun ω x => testQ (scatW (e.initial ω.1)) l x)
      (hQm l) (B := 256 * V) (by
        filter_upwards [hgood] with ω hω x
        rw [abs_of_nonneg (is_Q_bound (hU ω.1 hω) (hlN l hl) x).1]
        exact (is_Q_bound (hU ω.1 hω) (hlN l hl) x).2)
  have hΦi : ∀ l ≤ m, Integrable (initialSelected_nodePhi e (Gd l) l 0) Λ := fun l hl =>
    mvS_integrable_prod e gr (mvS_nodePhi_meas e (hGdd l).meas l 0) (B := 256 * V)
      (mvS_nodePhi_ae e gr (hGdd l) hτ0 hτ1 (hlN l hl) 0)
  have hsplit : ∫ p, (∑ l ∈ Finset.range (m + 1), moveW β m b₀ l *
      (initialSelected_nodePhi e (Gd m) m 0 p - initialSelected_nodePhi e (Gd l) l 0 p)) ∂Λ =
      ∑ l ∈ Finset.range (m + 1), moveW β m b₀ l * (∫ ω, f m ω ∂μ - ∫ ω, f l ω ∂μ) := by
    rw [integral_finsetSum (Finset.range (m + 1)) (f := fun l p => moveW β m b₀ l *
      (initialSelected_nodePhi e (Gd m) m 0 p - initialSelected_nodePhi e (Gd l) l 0 p)) fun l hl =>
      ((hΦi m le_rfl).sub (hΦi l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))).const_mul _]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [integral_const_mul, integral_sub (hΦi m le_rfl) (hΦi l hl'), hΦ m le_rfl, hΦ l hl']
  -- the pointwise bounds on the total masses
  have hpt : ∀ l ≤ m, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ e.str ω.1 x) →
      f m ω - f l ω ≤ V * cB m ω + V * cB l ω ∧ f m ω - f l ω ≤ V * cB m ω + dE ω := by
    intro l hl ω hω
    have hS := hU ω.1 hω
    have hm' := mvS_Q_split hS (hlN m le_rfl)
    have hl'' := mvS_Q_split hS (hlN l hl)
    have hVc : ∀ n, V * cB n ω = ∫ x in torusBox e.N, |Bn n ω.1 x| := fun n => by
      simp only [hcB, cNorm1]
      rw [← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
    have hB1 : ∀ n, ∫ x in torusBox e.N, Bn n ω.1 x ≤ V * cB n ω := fun n => by
      rw [hVc]
      exact (le_abs_self _).trans abs_integral_le_integral_abs
    have hB2 : ∀ n, -(V * cB n ω) ≤ ∫ x in torusBox e.N, Bn n ω.1 x := fun n => by
      rw [hVc]
      exact neg_le_of_abs_le abs_integral_le_integral_abs
    have hf0 : 0 ≤ f l ω := setIntegral_nonneg (is_tm_box_meas e.N) fun x _ =>
      (is_Q_bound hS (hlN l hl) x).1
    have em : f m ω = (∫ x in torusBox e.N, Bn m ω.1 x) + dE ω := hm'
    have el : f l ω = (∫ x in torusBox e.N, Bn l ω.1 x) + dE ω := hl''
    constructor
    · linarith [hB1 m, hB2 l]
    · linarith [hB1 m]
  -- the expectations
  have hBlaw : ∀ n ≤ m, ∫ ω, cB n ω ∂μ ≤ Ci * ((2 : ℝ) ^ n)⁻¹ * Real.sqrt (X * Y) := by
    intro n hn
    have e1 : ∫ ω, cB n ω ∂μ = ∫ w, cNorm1 e.N (Bn n w) ∂e.law :=
      hfst (fun w => cNorm1 e.N (Bn n w))
    rw [e1]
    refine (hini n (hlN n hn)).trans ?_
    have hF0 : 0 ≤ ∫ w, fourthEnergy (e.initial w) ∂e.law :=
      integral_nonneg fun w => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hFE : (∫ w, fourthEnergy (e.initial w) ∂e.law) * ∫ w, transEnergy (e.initial w) ∂e.law ≤
        V ^ 2 * (X * Y) := by
      rcases le_total 0 (∫ w, transEnergy (e.initial w) ∂e.law) with hE | hE
      · calc _ ≤ (V * X) * (V * Y) := mul_le_mul hX hY hE (by positivity)
          _ = V ^ 2 * (X * Y) := by ring
      · have : (∫ w, fourthEnergy (e.initial w) ∂e.law) *
            ∫ w, transEnergy (e.initial w) ∂e.law ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hF0 hE
        exact this.trans (by positivity)
    have hsq : Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
        ∫ w, transEnergy (e.initial w) ∂e.law) ≤ V * Real.sqrt (X * Y) := by
      refine (Real.sqrt_le_sqrt hFE).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hVpos.le]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    calc Ci / ((2 : ℝ) ^ n * V) * Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
          ∫ w, transEnergy (e.initial w) ∂e.law)
        ≤ Ci / ((2 : ℝ) ^ n * V) * (V * Real.sqrt (X * Y)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Ci * ((2 : ℝ) ^ n)⁻¹ * Real.sqrt (X * Y) := by
          field_simp
  have hdlaw : ∫ ω, dE ω ∂μ ≤ V * Y := by
    rw [hfst (fun w => transEnergy (e.initial w))]
    exact hY
  -- the bounds on `D_l = V⁻¹ (∫ f_m − ∫ f_l)`
  set U : ℕ → ℝ := fun n => Ci * ((2 : ℝ) ^ n)⁻¹ * Real.sqrt (X * Y) with hUdef
  have hU0 : ∀ n, 0 ≤ U n := fun n => by positivity
  have hUa : ∀ n, a ≤ n → U n ≤ U a := fun n hn => by
    simp only [hUdef]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCi) (Real.sqrt_nonneg _)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have hD1 : ∀ l ≤ m, V⁻¹ * (∫ ω, f m ω ∂μ - ∫ ω, f l ω ∂μ) ≤ U m + U l := by
    intro l hl
    have h1 : ∫ ω, f m ω ∂μ - ∫ ω, f l ω ∂μ ≤ V * ∫ ω, cB m ω ∂μ + V * ∫ ω, cB l ω ∂μ := by
      rw [← integral_sub (hfi m le_rfl) (hfi l hl), ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hcBi m le_rfl).const_mul V) ((hcBi l hl).const_mul V)]
      refine integral_mono_ae ((hfi m le_rfl).sub (hfi l hl))
        (((hcBi m le_rfl).const_mul V).add ((hcBi l hl).const_mul V)) ?_
      filter_upwards [hgood] with ω hω
      exact (hpt l hl ω hω).1
    have h2 := hBlaw m le_rfl
    have h3 := hBlaw l hl
    rw [inv_mul_le_iff₀ hVpos]
    nlinarith
  have hD2 : ∀ l ≤ m, V⁻¹ * (∫ ω, f m ω ∂μ - ∫ ω, f l ω ∂μ) ≤ U m + Y := by
    intro l hl
    have h1 : ∫ ω, f m ω ∂μ - ∫ ω, f l ω ∂μ ≤ V * ∫ ω, cB m ω ∂μ + ∫ ω, dE ω ∂μ := by
      rw [← integral_sub (hfi m le_rfl) (hfi l hl), ← integral_const_mul,
        ← integral_add ((hcBi m le_rfl).const_mul V) hdEi]
      refine integral_mono_ae ((hfi m le_rfl).sub (hfi l hl))
        (((hcBi m le_rfl).const_mul V).add hdEi) ?_
      filter_upwards [hgood] with ω hω
      exact (hpt l hl ω hω).2
    have h2 := hBlaw m le_rfl
    rw [inv_mul_le_iff₀ hVpos]
    nlinarith
  -- the sum over the levels
  have hw := moveW_prob hβ m b₀
  rw [hsplit, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le ham)]
  have hlow : ∑ l ∈ Finset.range a, V⁻¹ * (moveW β m b₀ l * (∫ ω, f m ω ∂μ - ∫ ω, f l ω ∂μ)) ≤
      ∑ l ∈ Finset.range a, moveW β m b₀ l * (2 * U a + Y) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hl' : l ≤ m := (Finset.mem_range.1 hl).le.trans ham
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hD2 l hl').trans ?_) (hw.1 l)
    linarith [hUa m ham, hU0 a]
  have hhigh : ∑ l ∈ Finset.Ico a (m + 1), V⁻¹ * (moveW β m b₀ l *
      (∫ ω, f m ω ∂μ - ∫ ω, f l ω ∂μ)) ≤
        ∑ l ∈ Finset.Ico a (m + 1), moveW β m b₀ l * (2 * U a) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hl' := Finset.mem_Ico.1 hl
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hD1 l (Nat.lt_succ_iff.1 hl'.2)).trans ?_) (hw.1 l)
    linarith [hUa m ham, hUa l hl'.1]
  have htot : (∑ l ∈ Finset.range a, moveW β m b₀ l * (2 * U a + Y)) +
      ∑ l ∈ Finset.Ico a (m + 1), moveW β m b₀ l * (2 * U a) =
      2 * U a * (∑ l ∈ Finset.range (m + 1), moveW β m b₀ l) +
        Y * ∑ l ∈ Finset.range a, moveW β m b₀ l := by
    have h1 : ∑ l ∈ Finset.range a, moveW β m b₀ l * (2 * U a + Y) =
        2 * U a * (∑ l ∈ Finset.range a, moveW β m b₀ l) +
          Y * ∑ l ∈ Finset.range a, moveW β m b₀ l := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h2 : ∑ l ∈ Finset.Ico a (m + 1), moveW β m b₀ l * (2 * U a) =
        2 * U a * ∑ l ∈ Finset.Ico a (m + 1), moveW β m b₀ l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le ham)]
    ring
  rw [hw.2, mvS_weight_tail] at htot
  have : 2 * U a = 2 * (Ci * ((2 : ℝ) ^ a)⁻¹ * Real.sqrt (X * Y)) := rfl
  linarith

end Init

/-! ### The right side of the grid inequality -/

private theorem mvS_box_vol (N : ℕ) : volume (torusBox N) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
  rw [torusBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), sq]

section GridE

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

private theorem mvS_gridE_meas (m k : ℕ) :
    Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
      testE (scatW (e.state p.1.1 (clockRung p.1.2 k) (clockY p.1.2 k)))
        (initialSelected_eta e p.1.1 (clockRung p.1.2 k) (clockY p.1.2 k)) m p.2 :=
  is_E_meas (N := e.N) (X := e.GridΩ ng)
    (S := fun ω => e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k))
    (fun i j => e.grid_measurable (G := fun w A y => e.state w A y i j)
      (fun A => initialSelected_state_meas e A i j) k)
    (η := fun ω i => initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k) i)
    (fun i => e.grid_measurable (G := fun w A y => initialSelected_eta e w A y i)
      (fun A => mvS_eta_meas e A i) k) m

private theorem mvS_f_meas (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      cNorm1 e.N (testE (scatW (e.state p.1 A p.2)) (initialSelected_eta e p.1 A p.2) m) := by
  have h := is_E_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ))
    (S := fun a => e.state a.1 A a.2) (fun i k => initialSelected_state_meas e A i k)
    (η := fun a => initialSelected_eta e a.1 A a.2) (fun i => mvS_eta_meas e A i) m
  unfold cNorm1
  exact measurable_const.mul ((continuous_abs.measurable.comp h).stronglyMeasurable
    |>.integral_prod_right' (ν := volume.restrict (torusBox e.N))).measurable

private theorem mvS_f_bound (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) :
    ∀ᵐ w ∂e.law, ∀ A y,
      |cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m)| ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have hfin := is_tm_box_finite e.N
  filter_upwards [e.str_nonneg] with w hw A y
  set B : ℝ := 64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) with hB
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (torusBox e.N))
    (f := fun x => |testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m x|) (C := B)
    (ae_of_all _ fun x => by
      have := mvS_E_pt e hτ0 hτ1 hncp hp hw hm A y x
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg this.1]
      exact this.2)
  have hvol : (volume.restrict (torusBox e.N)).real Set.univ = (e.N : ℝ) ^ 2 := by
    rw [measureReal_def, Measure.restrict_apply_univ, mvS_box_vol,
      ENNReal.toReal_ofReal hN.le]
  rw [hvol, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)] at h
  unfold cNorm1
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN.le) (integral_nonneg fun x => abs_nonneg _)),
    inv_mul_le_iff₀ hN, mul_comm]
  exact h

private theorem mvS_E_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (k : ℕ) :
    ∫ q, initialSelected_ebar e g m q.1 q.2.1 (clockRung q.2.2 k) (clockY q.2.2 k)
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) =
      (e.N : ℝ) ^ 2 * e.mean (fun w A y =>
        cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m))
            (clockTime gr k) := by
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ e.str ω.1 x := e.grid_str_nonneg hν gr
  have hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, |testE (scatW (e.state ω.1 (clockRung ω.2 k)
      (clockY ω.2 k))) (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x| ≤
      64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
    filter_upwards [hgood] with ω hω x
    have := mvS_E_pt e hτ0 hτ1 hncp hp hω hm (clockRung ω.2 k)
      (clockY ω.2 k) x
    rw [abs_of_nonneg this.1]
    exact this.2
  have h1 := is_gavg_int (N := e.N) hg (e.gridLaw hν gr)
    (F := fun ω x => testE (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
      (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x) (mvS_gridE_meas e m k) hb
  have h2 : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ e.str ω.1 x) →
      ∫ x in torusBox e.N, testE (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
        (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x =
      (e.N : ℝ) ^ 2 * cNorm1 e.N (testE (scatW (e.state ω.1 (clockRung ω.2 k)
        (clockY ω.2 k))) (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m) := by
    intro ω hω'
    unfold cNorm1
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    refine setIntegral_congr_fun (is_tm_box_meas e.N) fun x _ => ?_
    exact (abs_of_nonneg (mvS_E_pt e hτ0 hτ1 hncp hp hω' hm _ _ x).1).symm
  have hnm := (initialSelected_node_mean e gr (G := fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m)) (mvS_f_meas e m)
    (mvS_f_bound e hτ0 hτ1 hncp hp hm) k).2
  change ∫ q, (∫ x in torusBox e.N, g (q.1 - x) * testE (scatW (e.state q.2.1
      (clockRung q.2.2 k) (clockY q.2.2 k))) (initialSelected_eta e q.2.1 (clockRung q.2.2 k)
      (clockY q.2.2 k)) m x) ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) = _
  rw [h1]
  have h3 : ∫ ω, (∫ x in torusBox e.N, testE (scatW (e.state ω.1 (clockRung ω.2 k)
      (clockY ω.2 k))) (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x)
          ∂(e.gridLaw hν gr) =
      ∫ ω, (e.N : ℝ) ^ 2 * cNorm1 e.N (testE (scatW (e.state ω.1 (clockRung ω.2 k)
        (clockY ω.2 k))) (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m)
            ∂(e.gridLaw hν gr) :=
    integral_congr_ae (by filter_upwards [hgood] with ω hω using h2 ω hω)
  rw [h3, integral_const_mul]
  exact congrArg _ hnm

end GridE

section Rhs

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

private theorem mvS_mass_le (hmass : e.law Set.univ ≤ 1) :
    ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)).real Set.univ ≤
      (e.N : ℝ) ^ 2 := by
  have hμ : e.gridLaw hν gr Set.univ ≤ 1 := by
    unfold Removal.gridLaw
    have h1 : (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) Set.univ = 1 :=
      measure_univ
    rw [← Set.univ_prod_univ, Measure.prod_prod, h1, mul_one]
    exact hmass
  rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    mvS_box_vol]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ENNReal.ofReal ((e.N : ℝ) ^ 2) * e.gridLaw hν gr Set.univ
      ≤ ENNReal.ofReal ((e.N : ℝ) ^ 2) * 1 := mul_le_mul_right hμ _
    _ = _ := mul_one _

/-- The right side of the grid inequality, term by term: the initial value `I₀`, the angular
terms at `m + 2` tests (each node sum at most `A₀`), the discretization error at mesh `h₀`, and
the compensated processes summed by parts (each average at most `M₀`). -/
private theorem mvS_rhs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (hmass : e.law Set.univ ≤ 1) (J : ℕ) {β ν Cd Gb Λb : ℝ}
    (hβ : 0 ≤ β) (hν0 : 0 ≤ ν) (hCd : 0 ≤ Cd) (hGb : 0 ≤ Gb) (hΛb : 0 ≤ Λb) (b : ℕ → ℝ)
    {T h₀ I₀ A₀ M₀ : ℝ} (hh₀ : 0 ≤ h₀) (hsteps : ∑ k ∈ Finset.range J, clockStep gr k ≤ T)
    (hmesh : ∀ k < J, clockStep gr k ≤ h₀)
    (hI : ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, (∑ l ∈ Finset.range (m + 1), moveW β m (b 0) l *
        (initialSelected_nodePhi e (movingEnergy_dens e.N g m m) m 0 p -
          initialSelected_nodePhi e (movingEnergy_dens e.N g m l) l 0 p))
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) ≤ I₀)
    (hA : ∀ l ≤ m, ∑ k ∈ Finset.range J, clockStep gr k * e.mean (fun w A y =>
        cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l))
        (clockTime gr k) ≤ A₀)
    (hM : ∀ l ≤ m, ∀ j ≤ J, ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |movingEnergy_mart e gr g m l j p|
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) ≤ M₀) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, movingEnergy_rhs e gr g m J β ν Cd Gb Λb b p
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) ≤
      I₀ + Cd * ((m + 2) * A₀) + h₀ * T * ((m + 1) * (β * ν) * Gb + β ^ 2 / 2 * Λb * ν ^ 2) +
        (1 + (m + 1) * (1 + β * ν * T)) * M₀ := by
  classical
  have hfinB := is_tm_box_finite e.N
  set V : ℝ := (e.N : ℝ) ^ 2 with hV
  have hVpos : 0 < V := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  set Λ : Measure ((ℝ × ℝ) × e.GridΩ ng) :=
    (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) with hΛ
  set Gd : ℕ → ℝ × ℝ → ℝ := movingEnergy_dens e.N g m with hGd
  have hGdd : ∀ l, TorusDensity e.N C₀ L (Gd l) := fun l => movingEnergy_dens_density hg m l
  have hlN : ∀ l ≤ m, (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ e.str ω.1 x :=
    e.grid_str_nonneg hν gr
  have hh : ∀ k, 0 ≤ clockStep gr k := is_tm_step_nonneg gr
  -- the four parts
  set P1 : (ℝ × ℝ) × e.GridΩ ng → ℝ := fun p => ∑ l ∈ Finset.range (m + 1), moveW β m (b 0) l *
      (initialSelected_nodePhi e (Gd m) m 0 p - initialSelected_nodePhi e (Gd l) l 0 p) with hP1
  set P2 : (ℝ × ℝ) × e.GridΩ ng → ℝ := fun p => ∑ k ∈ Finset.range J, clockStep gr k *
      (initialSelected_nodeE e (Gd m) m k p +
        ∑ l ∈ Finset.range (m + 1), initialSelected_nodeE e (Gd l) l k p)
    with hP2
  set c3 : ℝ := ∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) * Gb) +
      β ^ 2 / 2 * Λb * (ν * clockStep gr k) ^ 2) with hc3
  set Mg : ℕ → ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun l j p => |movingEnergy_mart e gr g m l j p|
    with hMg
  set P4 : (ℝ × ℝ) × e.GridΩ ng → ℝ := fun p => Mg m J p + ∑ l ∈ Finset.range (m + 1),
      (Mg l J p + ∑ k ∈ Finset.range J, β * ν * clockStep gr k * Mg l k p) with hP4
  have hR : (fun p => movingEnergy_rhs e gr g m J β ν Cd Gb Λb b p) =
      fun p => P1 p + Cd * P2 p + c3 + P4 p := rfl
  -- integrability
  have iΦ : ∀ l ≤ m, ∀ k, Integrable (initialSelected_nodePhi e (Gd l) l k) Λ := fun l hl k =>
    mvS_integrable_prod e gr (mvS_nodePhi_meas e (hGdd l).meas l k) (B := 256 * V)
      (mvS_nodePhi_ae e gr (hGdd l) hτ0 hτ1 (hlN l hl) k)
  have iE : ∀ l ≤ m, ∀ k, Integrable (initialSelected_nodeE e (Gd l) l k) Λ := fun l hl k =>
    mvS_integrable_prod e gr (mvS_nodeE_meas e (hGdd l).meas l k)
      (mvS_nodeE_ae e gr (hGdd l) hτ0 hτ1 hncp hp (hlN l hl) k)
  have iM : ∀ l ≤ m, ∀ j, Integrable (Mg l j) Λ := fun l hl j =>
    mvS_integrable_prod e gr (continuous_abs.measurable.comp (mvS_mart_meas e gr (hGdd l).meas l j))
    (by
      filter_upwards [hgood] with ω hω y
      rw [abs_abs]
      exact mvS_mart_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) gr j ω.2 y)
  have hmem : ∀ l ∈ Finset.range (m + 1), l ≤ m := fun l hl =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have iP1 : Integrable P1 Λ := integrable_finsetSum _ fun l hl =>
    ((iΦ m le_rfl 0).sub (iΦ l (hmem l hl) 0)).const_mul _
  have iSE : ∀ k,
      Integrable (fun p => ∑ l ∈ Finset.range (m + 1), initialSelected_nodeE e (Gd l) l k p) Λ :=
    fun k => integrable_finsetSum _ fun l hl => iE l (hmem l hl) k
  have iP2 : Integrable P2 Λ := integrable_finsetSum _ fun k _ =>
    ((iE m le_rfl k).add (iSE k)).const_mul _
  have iS4 : ∀ l ≤ m, Integrable (fun p => ∑ k ∈ Finset.range J,
      β * ν * clockStep gr k * Mg l k p) Λ := fun l hl =>
    integrable_finsetSum _ fun k _ => (iM l hl k).const_mul _
  have iT4 : Integrable (fun p => ∑ l ∈ Finset.range (m + 1), (Mg l J p +
      ∑ k ∈ Finset.range J, β * ν * clockStep gr k * Mg l k p)) Λ :=
    integrable_finsetSum _ fun l hl => (iM l (hmem l hl) J).add (iS4 l (hmem l hl))
  have iP4 : Integrable P4 Λ := (iM m le_rfl J).add iT4
  -- the integral of each part
  have hsplit : ∫ p, movingEnergy_rhs e gr g m J β ν Cd Gb Λb b p ∂Λ =
      (∫ p, P1 p ∂Λ) + Cd * (∫ p, P2 p ∂Λ) + Λ.real Set.univ * c3 + ∫ p, P4 p ∂Λ := by
    rw [hR, integral_add (f := fun p => P1 p + Cd * P2 p + c3) (g := P4)
        ((iP1.add (iP2.const_mul Cd)).add (integrable_const c3)) iP4,
      integral_add (f := fun p => P1 p + Cd * P2 p) (g := fun _ => c3)
        (iP1.add (iP2.const_mul Cd)) (integrable_const c3),
      integral_add (f := P1) (g := fun p => Cd * P2 p) iP1 (iP2.const_mul Cd),
      integral_const_mul, integral_const, smul_eq_mul]
  have hE : ∀ l ≤ m, ∀ k, V⁻¹ * ∫ p, initialSelected_nodeE e (Gd l) l k p ∂Λ = e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l))
        (clockTime gr k) :=
    fun l hl k => by
      have := mvS_E_int e gr (hGdd l) hτ0 hτ1 hncp hp (hlN l hl) k
      change ∫ p, initialSelected_nodeE e (Gd l) l k p ∂Λ = _ at this
      rw [this, ← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul]
  set fA : ℕ → ℕ → ℝ := fun l k => e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l)) (clockTime gr k)
    with hfA
  have hP2v : V⁻¹ * ∫ p, P2 p ∂Λ = (∑ k ∈ Finset.range J, clockStep gr k * fA m k) +
      ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range J, clockStep gr k * fA l k := by
    have e0 : ∫ p, P2 p ∂Λ = ∑ k ∈ Finset.range J, ∫ p, clockStep gr k *
        (initialSelected_nodeE e (Gd m) m k p +
          ∑ l ∈ Finset.range (m + 1), initialSelected_nodeE e (Gd l) l k p)
        ∂Λ := integral_finsetSum (Finset.range J) (f := fun k p => clockStep gr k *
          (initialSelected_nodeE e (Gd m) m k p +
            ∑ l ∈ Finset.range (m + 1), initialSelected_nodeE e (Gd l) l k p))
          fun k _ => ((iE m le_rfl k).add (iSE k)).const_mul _
    rw [e0, Finset.mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_add (iE m le_rfl k) (iSE k),
      integral_finsetSum _ fun l hl => iE l (hmem l hl) k, mul_left_comm, mul_add, hE m le_rfl k,
      Finset.mul_sum, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hE l (hmem l hl) k]
  have hP2b : V⁻¹ * ∫ p, P2 p ∂Λ ≤ (m + 2) * A₀ := by
    rw [hP2v]
    have h1 := hA m le_rfl
    have h2 : ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range J, clockStep gr k * fA l k ≤
        ∑ l ∈ Finset.range (m + 1), A₀ := Finset.sum_le_sum fun l hl => hA l (hmem l hl)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  -- the compensated processes
  have hM0 : 0 ≤ M₀ := (mul_nonneg (inv_nonneg.2 hVpos.le)
    (integral_nonneg fun p => abs_nonneg _)).trans (hM 0 (Nat.zero_le m) 0 (Nat.zero_le J))
  have hP4b : V⁻¹ * ∫ p, P4 p ∂Λ ≤ (1 + (m + 1) * (1 + β * ν * T)) * M₀ := by
    have hS : ∀ l ≤ m, V⁻¹ * ∫ p, (Mg l J p + ∑ k ∈ Finset.range J,
        β * ν * clockStep gr k * Mg l k p) ∂Λ ≤ (1 + β * ν * T) * M₀ := by
      intro l hl
      rw [integral_add (f := Mg l J) (g := fun p => ∑ k ∈ Finset.range J,
          β * ν * clockStep gr k * Mg l k p) (iM l hl J) (iS4 l hl),
        integral_finsetSum (Finset.range J) (f := fun k p => β * ν * clockStep gr k * Mg l k p)
          fun k _ => (iM l hl k).const_mul _, mul_add, Finset.mul_sum]
      have h1 : ∑ k ∈ Finset.range J, V⁻¹ * ∫ p, β * ν * clockStep gr k * Mg l k p ∂Λ ≤
          ∑ k ∈ Finset.range J, β * ν * clockStep gr k * M₀ := Finset.sum_le_sum fun k hk => by
        rw [integral_const_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hM l hl k (Finset.mem_range.1 hk).le)
          (mul_nonneg (mul_nonneg hβ hν0) (hh k))
      have h2 : ∑ k ∈ Finset.range J, β * ν * clockStep gr k * M₀ ≤ β * ν * T * M₀ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsteps
          (mul_nonneg hβ hν0)) hM0
      have h3 := hM l hl J le_rfl
      linarith
    have e0 : ∫ p, P4 p ∂Λ = (∫ p, Mg m J p ∂Λ) + ∑ l ∈ Finset.range (m + 1),
        ∫ p, (Mg l J p + ∑ k ∈ Finset.range J, β * ν * clockStep gr k * Mg l k p) ∂Λ := by
      rw [← integral_finsetSum (Finset.range (m + 1)) (f := fun l p => Mg l J p +
        ∑ k ∈ Finset.range J, β * ν * clockStep gr k * Mg l k p)
        fun l hl => (iM l (hmem l hl) J).add (iS4 l (hmem l hl))]
      exact integral_add (iM m le_rfl J) iT4
    rw [e0, mul_add, Finset.mul_sum]
    have h1 : ∑ l ∈ Finset.range (m + 1), V⁻¹ * ∫ p, (Mg l J p + ∑ k ∈ Finset.range J,
        β * ν * clockStep gr k * Mg l k p) ∂Λ ≤ ∑ l ∈ Finset.range (m + 1), (1 + β * ν * T) * M₀ :=
      Finset.sum_le_sum fun l hl => hS l (hmem l hl)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    push_cast at h1
    have h2 := hM m le_rfl J le_rfl
    linarith
  -- the discretization error
  have hc3 : c3 ≤ h₀ * T * ((m + 1) * (β * ν) * Gb + β ^ 2 / 2 * Λb * ν ^ 2) := by
    set D : ℝ := (m + 1) * (β * ν) * Gb + β ^ 2 / 2 * Λb * ν ^ 2 with hD
    have hD0 : 0 ≤ D := by positivity
    calc c3 = ∑ k ∈ Finset.range J, clockStep gr k * (clockStep gr k * D) :=
          Finset.sum_congr rfl fun k _ => by rw [hD]; ring
      _ ≤ ∑ k ∈ Finset.range J, clockStep gr k * (h₀ * D) := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hmesh k (Finset.mem_range.1 hk)) hD0) (hh k)
      _ = (∑ k ∈ Finset.range J, clockStep gr k) * (h₀ * D) := by rw [Finset.sum_mul]
      _ ≤ T * (h₀ * D) := mul_le_mul_of_nonneg_right hsteps (mul_nonneg hh₀ hD0)
      _ = h₀ * T * D := by ring
  have hc30 : 0 ≤ c3 := Finset.sum_nonneg fun k _ => by
    have := hh k
    positivity
  have hmassΛ := mvS_mass_le e gr hmass
  have hc3b : V⁻¹ * (Λ.real Set.univ * c3) ≤ c3 := by
    rw [← mul_assoc]
    refine mul_le_of_le_one_left hc30 ?_
    rw [inv_mul_le_iff₀ hVpos, mul_one]
    exact hmassΛ
  rw [hsplit]
  have hP1' : V⁻¹ * ∫ p, P1 p ∂Λ ≤ I₀ := hI
  have hP2' : Cd * (V⁻¹ * ∫ p, P2 p ∂Λ) ≤ Cd * ((m + 2) * A₀) :=
    mul_le_mul_of_nonneg_left hP2b hCd
  calc V⁻¹ * ((∫ p, P1 p ∂Λ) + Cd * (∫ p, P2 p ∂Λ) + Λ.real Set.univ * c3 + ∫ p, P4 p ∂Λ)
      = V⁻¹ * ∫ p, P1 p ∂Λ + Cd * (V⁻¹ * ∫ p, P2 p ∂Λ) + V⁻¹ * (Λ.real Set.univ * c3) +
          V⁻¹ * ∫ p, P4 p ∂Λ := by ring
    _ ≤ _ := by linarith

end Rhs

/-! ### The compensated processes -/

section Mart

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

/-- The average of the compensated process of `Q_l^y` is the one of the martingale cost of §54.5
[sub:clock-5] at the density `g̃_l`. -/
private theorem mvS_mart_avg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (m : ℕ) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) (j : ℕ) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |movingEnergy_mart e gr g m l j p|
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) =
      e.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e.gridMart gr (fun _ ω A y' =>
        testAt e.N l (movingEnergy_dens e.N g m l) y fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c : CopyIdx (Site e.N) e.ncp => X c.1) a) j ω|) := by
  set Gd := movingEnergy_dens e.N g m l with hGddef
  have hGd : TorusDensity e.N C₀ L Gd := movingEnergy_dens_density hg m l
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ e.str ω.1 x :=
    e.grid_str_nonneg hν gr
  have hae : (fun p : (ℝ × ℝ) × e.GridΩ ng => |movingEnergy_mart e gr g m l j p|)
      =ᵐ[(volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)]
      fun p => |e.gridMart gr (fun _ ω A y' => testAt e.N l Gd p.1 fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c : CopyIdx (Site e.N) e.ncp => X c.1) a) j p.2| := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := e.gridLaw hν gr)).ae hgood] with p hp
    have h := mvS_test_mart e gr hGd hτ0 hτ1 hncp hp hl j p.2.2 p.1
    simp only [Prod.mk.eta] at h
    unfold movingEnergy_mart
    rw [h]
  have hint : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => |movingEnergy_mart e gr g m l j p|)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) :=
    mvS_integrable_prod e gr (continuous_abs.measurable.comp (mvS_mart_meas e gr hGd.meas l j)) (by
      filter_upwards [hgood] with ω hω y
      rw [abs_abs]
      exact mvS_mart_bound e hGd hτ0 hτ1 hω hl gr j ω.2 y)
  rw [mvS_cAvg_univ e gr (hint.congr hae), integral_congr_ae hae]

end Mart

/-! ### The mean energy and the centre averages -/

section Energy

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

omit [e.IsRegular] in
private theorem mvS_cw_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

private theorem mvS_energy_cont (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) : Continuous e.energy := by
  unfold Removal.energy
  exact continuous_const.mul (e.mean_continuous (Removal.IsRegular.mass) hν
    (G := fun w A y => transEnergy (e.state w A y))
    (fun A => initialSelected_trans_meas e A) (initialSelected_D_bound e hτ0 hτ1))

omit [e.IsRegular] hν in
private theorem mvS_mean_nonneg {s : ℝ} (hs : 0 ≤ s)
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hG : ∀ w A y, 0 ≤ G w A y) :
    0 ≤ e.mean G s :=
  integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
    mul_nonneg (mvS_cw_nonneg e.m hs A) (integral_nonneg fun y => hG w A y)

omit [e.IsRegular] hν in
private theorem mvS_fbar_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.energy s := by
  unfold Removal.energy
  refine mul_nonneg (by positivity) (mvS_mean_nonneg e hs fun w A y => ?_)
  rw [transEnergy_eq_sum_siteEnergy]
  exact Finset.sum_nonneg fun i _ => mvS_siteEnergy_nonneg _ i

private theorem mvS_energy_le (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {T s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    e.energy s ≤ e.fsup T :=
  le_csSup (isCompact_Icc.image (mvS_energy_cont e hτ0 hτ1)).bddAbove ⟨s, hs, rfl⟩

/-- The grid law integrates functions of the sample as the law does. -/
private theorem mvS_fst {ng : ℕ} (gr : GridNodes ng) (φ : e.Ω → ℝ) :
    ∫ ω, φ ω.1 ∂(e.gridLaw hν gr) = ∫ w, φ w ∂e.law := by
  unfold Removal.gridLaw
  rw [integral_fun_fst]
  simp

/-- `E d(0) = V f̄(0)`. -/
private theorem mvS_energy_zero (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {ng : ℕ}
    (gr : GridNodes ng) :
    ∫ w, transEnergy (e.initial w) ∂e.law = (e.N : ℝ) ^ 2 * e.energy 0 := by
  have hVpos : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have h := (initialSelected_node_mean e gr (G := fun w A y => transEnergy (e.state w A y))
    (fun A => initialSelected_trans_meas e A) (initialSelected_D_bound e hτ0 hτ1) 0).2
  rw [is_time_zero] at h
  simp only [mvS_state_zero e hncp] at h
  have hfst := mvS_fst e gr fun w => transEnergy (e.initial w)
  unfold Removal.energy
  rw [← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul, ← h, hfst]

end Energy

private theorem mvS_cAvg_nonneg (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ}
    (gr : GridNodes ng) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {H : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hH : ∀ y, ∀ᵐ ω ∂(e.gridLaw hν gr), 0 ≤ H y ω) : 0 ≤ e.cAvg hν gr 𝒜 H := by
  unfold Removal.cAvg
  refine mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (integral_nonneg fun y => ?_)
  refine integral_nonneg_of_ae ?_
  filter_upwards [hH y] with ω hω
  unfold Set.indicator
  split_ifs
  · exact hω
  · exact le_rfl

/-! ### Finitely many levels -/

/-- A property of the mesh, inherited by finer meshes, holding at some positive mesh at each level
`l ≤ m` holds at one positive mesh at all levels `l ≤ m`. -/
private theorem mvS_small_all {R : ℕ → ℝ → Prop}
    (hR : ∀ l (h₀ h₁ : ℝ), h₁ ≤ h₀ → R l h₀ → R l h₁) (m : ℕ)
    (h : ∀ l ≤ m, ∃ h₀ : ℝ, 0 < h₀ ∧ R l h₀) : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ l ≤ m, R l h₀ := by
  induction m with
  | zero =>
    obtain ⟨h₀, hp, hr⟩ := h 0 le_rfl
    exact ⟨h₀, hp, fun l hl => by rw [Nat.le_zero.1 hl]; exact hr⟩
  | succ k ih =>
    obtain ⟨h₁, hp₁, hr₁⟩ := ih fun l hl => h l (hl.trans k.le_succ)
    obtain ⟨h₂, hp₂, hr₂⟩ := h (k + 1) le_rfl
    refine ⟨min h₁ h₂, lt_min hp₁ hp₂, fun l hl => ?_⟩
    rcases Nat.lt_or_ge l (k + 1) with hl' | hl'
    · exact hR l h₁ _ (min_le_left _ _) (hr₁ l (Nat.lt_succ_iff.1 hl'))
    · rw [le_antisymm hl hl']
      exact hR _ h₂ _ (min_le_right _ _) hr₂

private theorem mvS_frac {X Y c : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 < c) :
    X * (Y / (c * X + 1)) ≤ Y / c := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hc]
  nlinarith

/-! ### The large-`K` conditions -/

/-- The large-`K` rows of (56.3) [eq:C18] for `K⁴ ≤ ℬ` and `h = log ℬ ≤ (log K)⁴`: `h` exceeds
`h₁` and `5`, `K² ≤ ℬ`, `D K⁷ ≤ ℬ²` and `D K⁷ ℬ⁸ ≤ e^K`. -/
private theorem mvS_asym (D h₁ : ℝ) (hD : 0 ≤ D) : ∃ K₁ : ℝ, 3 ≤ K₁ ∧ ∀ K ℬ : ℝ, K₁ ≤ K →
    K ^ 4 ≤ ℬ → Real.log ℬ ≤ Real.log K ^ 4 →
    h₁ ≤ Real.log ℬ ∧ 5 ≤ Real.log ℬ ∧ K ^ 2 ≤ ℬ ∧
      D * K ^ 7 ≤ ℬ ^ 2 ∧ D * K ^ 7 * ℬ ^ 8 ≤ Real.exp K := by
  set ℓ₀ : ℝ := 120 * (D + 16) + max h₁ 5 + 1 with hℓ₀
  have hmx := le_max_left h₁ 5
  have hmx5 := le_max_right h₁ 5
  have hℓ₀1 : 1920 ≤ ℓ₀ := by linarith
  refine ⟨Real.exp ℓ₀, by linarith [Real.add_one_le_exp ℓ₀], fun K ℬ hK hlow hup => ?_⟩
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hK1 : 1 ≤ K := (Real.one_le_exp (by linarith)).trans hK
  set ℓ := Real.log K with hℓ
  have hℓ0 : ℓ₀ ≤ ℓ := by
    rw [hℓ, ← Real.log_exp ℓ₀]
    exact Real.log_le_log (Real.exp_pos _) hK
  have hKe : K = Real.exp ℓ := (Real.exp_log hKpos).symm
  have hBpos : 0 < ℬ := lt_of_lt_of_le (by positivity) hlow
  have h4 : 4 * ℓ ≤ Real.log ℬ := by
    have := Real.log_le_log (by positivity) hlow
    rw [Real.log_pow] at this
    exact_mod_cast this
  have hBle : ℬ ≤ Real.exp (ℓ ^ 4) := by
    rw [← Real.exp_log hBpos]
    exact Real.exp_le_exp.2 hup
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hK7 : K ^ 7 = Real.exp (7 * ℓ) := by
    rw [hKe, ← Real.exp_natCast_mul]
    norm_num
  have hDe : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hDK : D ≤ K := by
    have := Real.add_one_le_exp ℓ₀
    linarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · exact (pow_le_pow_right₀ hK1 (by norm_num)).trans hlow
  · have h1 : D * K ^ 7 ≤ K * K ^ 7 := mul_le_mul_of_nonneg_right hDK (by positivity)
    have h2 : K * K ^ 7 = (K ^ 4) ^ 2 := by ring
    exact h1.trans (h2 ▸ pow_le_pow_left₀ (by positivity) hlow 2)
  · have hB8 : ℬ ^ 8 ≤ Real.exp (8 * ℓ ^ 4) := by
      refine (pow_le_pow_left₀ hBpos.le hBle 8).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      norm_num
    have h1 : D * K ^ 7 * ℬ ^ 8 ≤ Real.exp (D + 7 * ℓ + 8 * ℓ ^ 4) := by
      rw [hK7, Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hDe (Real.exp_pos _).le) hB8
        (by positivity) (by positivity)
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have h5 := Real.pow_div_factorial_le_exp ℓ (by linarith) 5
    rw [← hKe] at h5
    norm_num [Nat.factorial] at h5
    have h6 : ℓ ^ 4 * ℓ₀ ≤ ℓ ^ 5 := by
      have : ℓ ^ 5 = ℓ ^ 4 * ℓ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hℓ0 (by positivity)
    have h7 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
    have h8 : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ1 (by norm_num)
    have h9 : ℓ ^ 4 * (120 * (D + 16)) ≤ ℓ ^ 4 * ℓ₀ :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10 : D ≤ D * ℓ ^ 4 := le_mul_of_one_le_right hD h7
    nlinarith

/-! ### The error rows -/

/-- The initial row: `2 C 2^{−a} √(e^{a_f K} K²) ≤ 2 C K⁷ e^{−K}` for `a ≥ C_s K` with
`C_s log 2 > a_f + 1`. -/
private theorem mvS_row_init {K Ci af Cs : ℝ} {a : ℕ} (hK1 : 1 ≤ K) (hCi : 0 ≤ Ci)
    (haf : 0 < af) (hCs : af + 1 < Cs * Real.log 2) (ha : Cs * K ≤ a) :
    2 * (Ci * ((2 : ℝ) ^ a)⁻¹ * Real.sqrt (Real.exp (af * K) * K ^ 2)) ≤
      2 * Ci * (K ^ 7 * Real.exp (-K)) := by
  have hK0 : 0 ≤ K := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2a : ((2 : ℝ) ^ a)⁻¹ ≤ Real.exp (-((af + 1) * K)) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    rw [show (2 : ℝ) ^ a = Real.exp (a * Real.log 2) by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
    refine Real.exp_le_exp.2 ?_
    calc (af + 1) * K ≤ Cs * Real.log 2 * K := mul_le_mul_of_nonneg_right hCs.le hK0
      _ = Cs * K * Real.log 2 := by ring
      _ ≤ a * Real.log 2 := mul_le_mul_of_nonneg_right ha hl2.le
  have hsq : Real.sqrt (Real.exp (af * K) * K ^ 2) ≤ K * Real.exp (af * K) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 := Real.one_le_exp (mul_nonneg haf.le hK0)
    have h2 : 0 ≤ Real.exp (af * K) * K ^ 2 := by positivity
    calc Real.exp (af * K) * K ^ 2 = 1 * (Real.exp (af * K) * K ^ 2) := (one_mul _).symm
      _ ≤ Real.exp (af * K) * (Real.exp (af * K) * K ^ 2) := mul_le_mul_of_nonneg_right h1 h2
      _ = (K * Real.exp (af * K)) ^ 2 := by ring
  have e1 : Real.exp (-((af + 1) * K)) * (K * Real.exp (af * K)) = K * Real.exp (-K) := by
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have hK17 : K ≤ K ^ 7 := le_self_pow₀ hK1 (by norm_num)
  calc 2 * (Ci * ((2 : ℝ) ^ a)⁻¹ * Real.sqrt (Real.exp (af * K) * K ^ 2))
      ≤ 2 * (Ci * Real.exp (-((af + 1) * K)) * (K * Real.exp (af * K))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h2a hCi) hsq
          (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
    _ = 2 * Ci * (K * Real.exp (-K)) := by rw [mul_assoc Ci, e1]; ring
    _ ≤ 2 * Ci * (K ^ 7 * Real.exp (-K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK17 (Real.exp_pos _).le)
          (by positivity)

/-- The weight row: `K² Ψ(a − b) ≤ K⁷ ℬ^{−10}` at `b = a + 2h³ + u`, `β = 1/h`, `ℬ = e^h`,
`h ≥ 5`. -/
private theorem mvS_row_cdf {K h u : ℝ} {m a : ℕ} (hK1 : 1 ≤ K) (hh5 : 5 ≤ h) (hu : 0 ≤ u)
    (ha1 : 1 ≤ a) (ham : a ≤ m) :
    K ^ 2 * moveCdfAt (1 / h) m (a + 2 * h ^ 3 + u) a ≤ K ^ 7 * (Real.exp h ^ 10)⁻¹ := by
  have hh0 : 0 < h := by linarith
  have hh3 := pow_pos hh0 3
  rw [mvS_cdf_eq (1 / h) ha1 ham (by linarith)]
  have hex : 1 / h * ((a : ℝ) - (a + 2 * h ^ 3 + u)) ≤ -(10 * h) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hh0]
    nlinarith [mul_le_mul_of_nonneg_right hh5 (sq_nonneg h)]
  have hE : Real.exp (-(10 * h)) = (Real.exp h ^ 10)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    norm_num
  have h1 : Real.exp (1 / h * ((a : ℝ) - (a + 2 * h ^ 3 + u))) / 2 ≤ (Real.exp h ^ 10)⁻¹ := by
    rw [← hE]
    have := Real.exp_le_exp.2 hex
    linarith [Real.exp_pos (1 / h * ((a : ℝ) - (a + 2 * h ^ 3 + u)))]
  exact mul_le_mul (pow_le_pow_right₀ hK1 (by norm_num)) h1 (by positivity) (by positivity)

/-- The angular row: `C_d (m + 2)(C_a (ε + e^{−T}) T 𝔣 + 2η_A)` is at most
`2 C_d C_a K⁷ (ℬ^{−10} + e^{−K})` plus the share `Y` of `η`. -/
private theorem mvS_row_ang {K T fs ε E10 Cd Ca ηA m Y : ℝ} (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hTK : T ≤ K ^ 2) (hfs0 : 0 ≤ fs) (hfs : fs ≤ K ^ 2) (hε0 : 0 ≤ ε) (hε : ε ≤ E10)
    (hE10 : 0 ≤ E10)
    (hCd : 0 ≤ Cd) (hCa : 0 ≤ Ca) (hmK : m + 2 ≤ 2 * K ^ 2)
    (hηA : Cd * ((m + 2) * (2 * ηA)) ≤ Y) :
    Cd * ((m + 2) * (Ca * (ε + Real.exp (-T)) * T * fs + 2 * ηA)) ≤
      2 * (Cd * Ca) * (K ^ 7 * E10) + 2 * (Cd * Ca) * (K ^ 7 * Real.exp (-K)) + Y := by
  set Ek := Real.exp (-K) with hEk
  have hEk0 : 0 ≤ Ek := (Real.exp_pos _).le
  have hTk : Real.exp (-T) ≤ Ek := Real.exp_le_exp.2 (by linarith)
  have hT0 : 0 ≤ T := by linarith
  have hTf : T * fs ≤ K ^ 4 := by
    calc T * fs ≤ K ^ 2 * K ^ 2 := mul_le_mul hTK hfs hfs0 (by positivity)
      _ = K ^ 4 := by ring
  have h1 : Ca * (ε + Real.exp (-T)) * T * fs ≤ Ca * (E10 + Ek) * K ^ 4 := by
    rw [mul_assoc _ T]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hε hTk) hCa) hTf
      (mul_nonneg hT0 hfs0) (by positivity)
  have h2 : (m + 2) * (Ca * (ε + Real.exp (-T)) * T * fs) ≤
      2 * K ^ 2 * (Ca * (E10 + Ek) * K ^ 4) :=
    mul_le_mul hmK h1 (mul_nonneg (mul_nonneg (mul_nonneg hCa
      (add_nonneg hε0 (Real.exp_pos _).le)) hT0) hfs0) (by positivity)
  have h3 : 2 * K ^ 2 * (Ca * (E10 + Ek) * K ^ 4) ≤ 2 * (Ca * (E10 + Ek)) * K ^ 7 := by
    have : 2 * K ^ 2 * (Ca * (E10 + Ek) * K ^ 4) = 2 * (Ca * (E10 + Ek)) * K ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 (by norm_num)) (by positivity)
  have h4 : Cd * ((m + 2) * (Ca * (ε + Real.exp (-T)) * T * fs)) ≤
      Cd * (2 * (Ca * (E10 + Ek)) * K ^ 7) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) hCd
  have e1 : Cd * ((m + 2) * (Ca * (ε + Real.exp (-T)) * T * fs + 2 * ηA)) =
      Cd * ((m + 2) * (Ca * (ε + Real.exp (-T)) * T * fs)) + Cd * ((m + 2) * (2 * ηA)) := by
    ring
  have e2 : Cd * (2 * (Ca * (E10 + Ek)) * K ^ 7) =
      2 * (Cd * Ca) * (K ^ 7 * E10) + 2 * (Cd * Ca) * (K ^ 7 * Ek) := by ring
  rw [e1]
  linarith

/-- The martingale row: `W (C_m ℬ^{−10} K³ + η_M) ≤ 5 C_m K⁷ ℬ^{−10}` plus the share `Y` of `η`,
with `W = 1 + (m + 1)(1 + β T/16)` the summation-by-parts weight. -/
private theorem mvS_row_mart {K T β Cm E10 ηM m W Y : ℝ}
    (hW : W = 1 + (m + 1) * (1 + β * (1 / 16) * T)) (hK1 : 1 ≤ K) (hTK : T ≤ K ^ 2)
    (hT0 : 0 ≤ T) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hm0 : 0 ≤ m) (hmK : m + 2 ≤ 2 * K ^ 2)
    (hCm : 0 ≤ Cm) (hE10 : 0 ≤ E10) (hηM : W * ηM ≤ Y) :
    W * (Cm * E10 * K ^ 3 + ηM) ≤ 5 * Cm * (K ^ 7 * E10) + Y := by
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
  have hW5 : W ≤ 5 * K ^ 4 := by
    have h1 : m + 1 ≤ 2 * K ^ 2 := by linarith
    have h2 : 1 + β * (1 / 16) * T ≤ 2 * K ^ 2 := by
      have : β * (1 / 16) * T ≤ T := by
        have h0 : β * (1 / 16) ≤ 1 := by linarith
        nlinarith
      nlinarith
    have h3 : (m + 1) * (1 + β * (1 / 16) * T) ≤ 2 * K ^ 2 * (2 * K ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [hW]
    nlinarith
  have h1 : W * (Cm * E10 * K ^ 3) ≤ 5 * K ^ 4 * (Cm * E10 * K ^ 3) :=
    mul_le_mul_of_nonneg_right hW5 (by positivity)
  have e1 : 5 * K ^ 4 * (Cm * E10 * K ^ 3) = 5 * Cm * (K ^ 7 * E10) := by ring
  have e2 : W * (Cm * E10 * K ^ 3 + ηM) = W * (Cm * E10 * K ^ 3) + W * ηM := by ring
  rw [e2]
  linarith

/-- The closing row: `C K⁷ (ℬ^{−10} + e^{−K}) ≤ κ ℬ^{−8}` from `2C/κ · K⁷ ≤ ℬ²` and
`2C/κ · K⁷ ℬ⁸ ≤ e^K`. -/
private theorem mvS_row_close {κ Ctot K Bs : ℝ} (hκ : 0 < κ) (hBs : 0 < Bs)
    (hD1 : 2 * Ctot / κ * K ^ 7 ≤ Bs ^ 2) (hD2 : 2 * Ctot / κ * K ^ 7 * Bs ^ 8 ≤ Real.exp K) :
    Ctot * (K ^ 7 * (Bs ^ 10)⁻¹) + Ctot * (K ^ 7 * Real.exp (-K)) ≤ κ * (Bs ^ 8)⁻¹ := by
  have e0 : ∀ X : ℝ, κ / 2 * (2 * Ctot / κ * X) = Ctot * X := fun X => by
    field_simp
  have h1 : Ctot * K ^ 7 ≤ κ / 2 * Bs ^ 2 := by
    rw [← e0]
    exact mul_le_mul_of_nonneg_left hD1 (by positivity)
  have h2 : Ctot * (K ^ 7 * Bs ^ 8) ≤ κ / 2 * Real.exp K := by
    have e1 : Ctot * (K ^ 7 * Bs ^ 8) = κ / 2 * (2 * Ctot / κ * K ^ 7 * Bs ^ 8) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left hD2 (by positivity)
  have h3 : Ctot * (K ^ 7 * (Bs ^ 10)⁻¹) ≤ κ / 2 * (Bs ^ 8)⁻¹ := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (Bs ^ 10)⁻¹)
    have e1 : κ / 2 * Bs ^ 2 * (Bs ^ 10)⁻¹ = κ / 2 * (Bs ^ 8)⁻¹ := by
      field_simp
    rw [← mul_assoc]
    linarith
  have h4 : Ctot * (K ^ 7 * Real.exp (-K)) ≤ κ / 2 * (Bs ^ 8)⁻¹ := by
    have := mul_le_mul_of_nonneg_right h2
      (by positivity : (0 : ℝ) ≤ Real.exp (-K) * (Bs ^ 8)⁻¹)
    have e1 : κ / 2 * Real.exp K * (Real.exp (-K) * (Bs ^ 8)⁻¹) = κ / 2 * (Bs ^ 8)⁻¹ := by
      rw [Real.exp_neg]
      field_simp
    have e2 : Ctot * (K ^ 7 * Bs ^ 8) * (Real.exp (-K) * (Bs ^ 8)⁻¹) =
        Ctot * (K ^ 7 * Real.exp (-K)) := by
      field_simp
    linarith
  linarith

/-! ### (56.3) along the curves -/

set_option maxHeartbeats 400000 in
-- one proof term combines the grid inequality with the bounds of all its rows in one context
/-- The energy inequality of the moving profile. -/
theorem moving_energy {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (af Cs : ℝ) :
    ∃ cs Cν : ℝ, 0 < cs ∧ 0 < Cν ∧ ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ K₀ : ℝ, ∀ K ℬ : ℝ, K₀ ≤ K →
    ∀ (T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N →
    ∀ a : ℕ, Cs * K ≤ a → ∀ m : ℕ, ℬ ^ G₀ * 2 ^ m ≤ N → ∀ η : ℝ, 0 < η →
    ∀ κc q ε : ℝ, ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular →
      e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar → e.τ = τ → n₀ ≤ e.ncp →
      StageHyp e K ℬ af T κc q ε →
      let h := Real.log ℬ
      let g := stageG e.N (ℬ ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng → ∀ 𝒜 : ℝ × ℝ → Set (e.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      ∀ u : ℝ, 0 ≤ u → a + 2 * h ^ 3 + u + clockTime gr jt / 16 ≤ m - 2 * h ^ 3 →
      let b := moveCurve a h (1 / 16) u (clockTime gr jt)
      e.cAvg hν gr 𝒜 (fun y ω => moveD e.N (1 / h) g (scatW (e.nodeS ω jt)) m
          (b (clockTime gr jt)) y) +
        e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N ℬ g (e.nodeS ω k) m
          (b (clockTime gr k)) y) jt +
        e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N (1 / h) g (e.nodeS ω k) m
          (b (clockTime gr k)) y) jt ≤
      Cν * e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N (1 / h) g (e.nodeS ω k) m
          (b (clockTime gr k)) cs y) jt + ℬ ^ (-8 : ℝ) + η := by
  obtain ⟨ca, hca, h₀a, hlowT⟩ := move_lower
  obtain ⟨c₁, C₁, hc₁, hC₁, h₀c, hcenT⟩ := move_centroid
  obtain ⟨Cd, hCd, hsplitT⟩ := sphere_grid_split hχ
  obtain ⟨Ca, hCa, hangT⟩ := sphere_angular_cost hχ
  obtain ⟨Cm, hCm, htmT⟩ := test_martingale hχ 64 (by norm_num)
  obtain ⟨Ci, hCi, hiniT⟩ := sphere_initial
  set κ : ℝ := min 1 (min (2 * c₁) (1 / 16 * ca / 2)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ 2 * c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ 1 / 16 * ca / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set cs : ℝ := (1 / 16 * ca / (4 * C₁)) ^ 2 with hcs
  have hcsq : 2 * C₁ * Real.sqrt cs ≤ 1 / 16 * ca / 2 := by
    rw [hcs, Real.sqrt_sq (by positivity)]
    refine le_of_eq ?_
    field_simp
    ring
  set Ctot : ℝ := 4 * Ci + 4 * (Cd * Ca) + 5 * Cm + 4 with hCtot
  obtain ⟨K₁, hK₁3, hK₁⟩ := mvS_asym (2 * Ctot / κ) (max h₀a h₀c) (by positivity)
  refine ⟨cs, 2 * C₁ / κ, by positivity, by positivity, fun G₀ hG₀ => ⟨K₁, ?_⟩⟩
  intro K ℬ hK T τ N _ sig Astar hsig hAstar hsc a ha m hL η hη κc q ε
  have hK3 : 3 ≤ K := hK₁3.trans hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨hh₁, hh5, hK2B, hD1, hD2⟩ := hK₁ K ℬ hK hsc.box_ge hsc.box_le
  have hKT := hsc.time_ge
  have hTK := hsc.time_le
  have hτ0 := hsc.tau_pos
  have hτT := hsc.tau_le
  have hlogN := hsc.side
  have hT0 : 0 < T := by linarith
  have hT2 : 2 < T := by linarith
  have hτ1 : τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  set h : ℝ := Real.log ℬ with hhdef
  have hBpos : 0 < ℬ := lt_of_lt_of_le (by positivity) hsc.box_ge
  have hBexp : Real.exp h = ℬ := Real.exp_log hBpos
  have hh0 : 0 < h := by linarith
  have hha : h₀a ≤ h := (le_max_left _ _).trans hh₁
  have hhc : h₀c ≤ h := (le_max_right _ _).trans hh₁
  have hBs1 : 1 ≤ ℬ := by rw [← hBexp]; exact Real.one_le_exp hh0.le
  have hBG : 1 ≤ ℬ ^ G₀ := Real.one_le_rpow hBs1 (by linarith)
  set L : ℝ := ℬ ^ G₀ * 2 ^ m with hLdef
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h2mL : (2 : ℝ) ^ m ≤ L := le_mul_of_one_le_left (by positivity) hBG
  have hLpos : 0 < L := by positivity
  have hm : (2 : ℝ) ^ m ≤ N := h2mL.trans hL
  have hlN : ∀ l ≤ m, (2 : ℝ) ^ l ≤ N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have hlL : ∀ l ≤ m, (2 : ℝ) ^ l ≤ L := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans h2mL
  have hN1 : (1 : ℝ) ≤ N := h2m.trans hm
  have hBN : 1 + Real.log N ≤ ℬ := hlogN.trans hK2B
  have hmK : (m : ℝ) + 2 ≤ 2 * K ^ 2 := by
    have h1 : (m : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hm
    have h2 := Real.log_two_gt_d9
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_le_mul_of_nonneg_left h2.le hm0]
  set g : ℝ × ℝ → ℝ := stageG N L with hgdef
  have hg : TorusDensity N 64 L g := stageG_density N hLpos hL
  have hβ : 0 < 1 / h := by positivity
  have hβ1 : 1 / h ≤ 1 := by rw [div_le_one hh0]; linarith
  -- the parts of `η`
  set W : ℝ := 1 + (m + 1) * (1 + 1 / h * (1 / 16) * T) with hW
  have hW1 : 1 ≤ W := by
    have : 0 ≤ (m + 1 : ℝ) * (1 + 1 / h * (1 / 16) * T) := by positivity
    linarith
  set ηA : ℝ := κ * η / (16 * (Cd * ((m : ℝ) + 2)) + 1) with hηA
  set ηM : ℝ := κ * η / (8 * W + 1) with hηM
  have hηA0 : 0 < ηA := by positivity
  have hηM0 : 0 < ηM := by positivity
  have hηAb : Cd * (((m : ℝ) + 2) * (2 * ηA)) ≤ κ * η / 8 := by
    have := mvS_frac (X := Cd * ((m : ℝ) + 2)) (Y := κ * η) (c := 16) (by positivity)
      (by positivity) (by norm_num)
    have e1 : Cd * (((m : ℝ) + 2) * (2 * ηA)) = 2 * (Cd * ((m : ℝ) + 2) * ηA) := by ring
    rw [e1]
    linarith
  have hηMb : W * ηM ≤ κ * η / 8 :=
    mvS_frac (X := W) (Y := κ * η) (c := 8) (by linarith) (by positivity) (by norm_num)
  -- the copy counts
  obtain ⟨nS, hnS⟩ := hsplitT N sig Astar τ hsig hAstar hτ0 hτ1
  choose nA hnA using fun (l : ℕ) (hl : l ≤ m) => hangT N τ T hT2 hτ0 hτT l (hlN l hl) ηA hηA0
  choose nM hnM using fun (l : ℕ) (hl : l ≤ m) => htmT N sig Astar τ hsig hAstar T hT0 hτ0 hτ1
    l L (hlL l hl) hL (movingEnergy_dens N g m l) (movingEnergy_dens_density hg m l) ηM hηM0
  set nAm : ℕ := (Finset.range (m + 1)).sup fun l => if hl : l ≤ m then nA l hl else 0 with hnAm
  set nMm : ℕ := (Finset.range (m + 1)).sup fun l => if hl : l ≤ m then nM l hl else 0 with hnMm
  have hnAle : ∀ l (hl : l ≤ m), nA l hl ≤ nAm := fun l hl => by
    have := Finset.le_sup (f := fun l => if hl : l ≤ m then nA l hl else 0)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    simpa [hnAm, hl] using this
  have hnMle : ∀ l (hl : l ≤ m), nM l hl ≤ nMm := fun l hl => by
    have := Finset.le_sup (f := fun l => if hl : l ≤ m then nM l hl else 0)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    simpa [hnMm, hl] using this
  refine ⟨max (max nS nAm) (max nMm (⌈1 / τ⌉₊ + 1)),
    fun e hreg heχ heN hesig heA heτ hncp hhyp => ?_⟩
  subst heχ heN hesig heA heτ
  have hnS' : nS ≤ e.ncp := ((le_max_left _ _).trans (le_max_left _ _)).trans hncp
  have hnA' : nAm ≤ e.ncp := ((le_max_right _ _).trans (le_max_left _ _)).trans hncp
  have hnM' : nMm ≤ e.ncp := ((le_max_left _ _).trans (le_max_right _ _)).trans hncp
  have hnP : ⌈1 / e.τ⌉₊ + 1 ≤ e.ncp := ((le_max_right _ _).trans (le_max_right _ _)).trans hncp
  have hncp0 : 0 < e.ncp := by omega
  have hp : 1 ≤ (e.ncp : ℝ) * e.τ := by
    have h1 : 1 / e.τ ≤ e.ncp :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / e.τ⌉₊ ≤ e.ncp))
    rw [div_le_iff₀ hτ0] at h1
    linarith
  have hν : IsProbabilityMeasure e.shift := e.shift_isProb hχ
  have hfs := hhyp.fsup_le
  have hε0 := hhyp.eps_nonneg
  have hε := hhyp.eps_le
  have hfs0 : 0 ≤ e.fsup T :=
    (mvS_fbar_nonneg e le_rfl).trans (mvS_energy_le e hτ0 hτ1 ⟨le_rfl, hT0.le⟩)
  -- the mesh
  set R : ℕ → ℝ → Prop := fun l h₀ => ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T →
    (∀ jt, jt ≤ ng → ∑ k ∈ Finset.range jt, clockStep gr k * e.mean (fun w A y =>
        cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l))
          (clockTime gr k) ≤
      (∫ s in (0 : ℝ)..T, e.mean (fun w A y =>
        cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l)) s) + ηA) ∧
    ∀ j, j ≤ ng → e.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e.gridMart gr (fun _ ω A y' =>
        testAt e.N l (movingEnergy_dens e.N g m l) y fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c : CopyIdx (Site e.N) e.ncp => X c.1) a) j ω|) ≤
      Cm * (2 ^ l / L) * Real.sqrt ((1 + Real.log (L / 2 ^ l)) * T * e.fsup T) + ηM
    with hRdef
  have hRmono : ∀ l (h₀ h₁ : ℝ), h₁ ≤ h₀ → R l h₀ → R l h₁ := fun l h₀ h₁ hle hr ng gr hfit =>
    hr ng gr (gridFits_mono hfit hle)
  obtain ⟨h₀L, hh₀L, hRL⟩ := mvS_small_all hRmono m fun l hl => by
    obtain ⟨h₁, hh₁, hr₁⟩ := is_riemann
      (initialSelected_f_cont e hτ0 hτ1 hncp0 hp (hlN l hl)) hT0
      (fun s hs => mvS_mean_nonneg e hs.1 fun w A y =>
        mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _)) hηA0
    obtain ⟨_, h₂, hh₂, hr₂⟩ := hnM l hl e hreg rfl rfl rfl rfl rfl ((hnMle l hl).trans hnM')
    refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun ng gr hfit => ⟨fun jt hjt => ?_, fun j hj => ?_⟩⟩
    · exact hr₁ gr (gridFits_mono hfit (min_le_left _ _)) jt hjt
    · exact (hr₂ ng gr (gridFits_mono hfit (min_le_right _ _)) 0 le_rfl (fun _ => 0) j hj).1
  set β : ℝ := 1 / h with hβdef
  set Gb : ℝ := e.m * (2 * (256 * (e.N : ℝ) ^ 2)) with hGb
  set Λb : ℝ := m * (256 * (e.N : ℝ) ^ 2) with hΛb
  set D' : ℝ := (m + 1) * (β * (1 / 16)) * Gb + β ^ 2 / 2 * Λb * (1 / 16) ^ 2 with hD'
  have hD'0 : 0 ≤ D' := by positivity
  set h₀X : ℝ := κ * η / (8 * (T * D') + 1) with hh₀X
  have hh₀X0 : 0 < h₀X := by positivity
  have hh₀Xb : h₀X * (T * D') ≤ κ * η / 8 := by
    rw [mul_comm]
    exact mvS_frac (by positivity) (by positivity) (by norm_num)
  refine ⟨hν, min h₀X h₀L, lt_min hh₀X0 hh₀L, ?_⟩
  intro ng gr hfit jt hjt 𝒜 hS u hu hcurve
  set b : ℕ → ℝ := fun k => moveCurve a h (1 / 16) u (clockTime gr jt) (clockTime gr k) with hbdef
  change e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω jt)) m (b jt) y) +
      e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N ℬ g (e.nodeS ω k) m (b k) y) jt +
      e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) jt ≤
    2 * C₁ / κ * e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) jt +
      ℬ ^ (-8 : ℝ) + η
  -- the nodes and the curve
  have ht0 : ∀ k, 0 ≤ clockTime gr k := fun k => by
    rw [← is_time_zero gr]; exact is_tm_time_mono gr (Nat.zero_le k)
  have htj : ∀ k ≤ jt, clockTime gr k ≤ clockTime gr jt := fun k hk => is_tm_time_mono gr hk
  have hjT : clockTime gr jt ≤ T := hfit.2 ▸ is_tm_time_mono gr hjt
  have hbk : ∀ k ≤ jt, b k = a + 2 * h ^ 3 + 1 / 16 * clockTime gr k + u := fun k hk => by
    simp only [hbdef, moveCurve, max_eq_left (ht0 k), min_eq_left (htj k hk)]
  have hb : ∀ k < jt, b (k + 1) - b k = 1 / 16 * clockStep gr k := fun k hk => by
    rw [hbk k hk.le, hbk (k + 1) hk, clockStep]; ring
  have hb1 : ∀ k ≤ jt, 2 * h ^ 3 ≤ b k := fun k hk => by
    rw [hbk k hk]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith [ht0 k]
  have hb2 : ∀ k ≤ jt, b k ≤ m - 2 * h ^ 3 := fun k hk => by
    rw [hbk k hk]
    linarith [htj k hk]
  -- the grid inequality
  have hgrid := movingEnergy_grid e gr hg hτ0 hτ1 hncp0 hp hm (β := β) (ν := 1 / 16) (Cd := Cd)
    (ca := ca) (c₁ := c₁) (C₁ := C₁) (cs := cs) (Bs := ℬ) hβ (by norm_num) hCd.le hC₁.le hcsq
    (J := jt) (b := b) hb ?hdr ?hlow ?hcen hS
  case hdr =>
    filter_upwards [hnS e hreg rfl rfl rfl rfl rfl hnS' hν ng gr] with ω hω l hl k _ x
    exact (hω l (hlN l hl) x).2.1 k
  case hlow =>
    intro k hk S hSu hSs φ hφm hφ
    exact hlowT e.N m ℬ G₀ (b k) hBpos hha hG₀ hL (hb1 k hk.le) (hb2 k hk.le) S hSu hSs φ hφm hφ
  case hcen =>
    intro k hk S hSu hSs φ hφm hφ
    exact hcenT e.N m ℬ G₀ (b k) hhc hG₀ hL hBN (hb1 k hk.le) (hb2 k hk.le) S hSu hSs φ hφm hφ
  -- the right side
  have hVpos : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have hmesh : ∀ k < jt, clockStep gr k ≤ min h₀X h₀L := fun k hk =>
    hfit.1 k (lt_of_lt_of_le hk hjt)
  have hsteps := is_tm_steps_le gr hfit.2 hjt
  have hY : ∫ w, transEnergy (e.initial w) ∂e.law ≤ (e.N : ℝ) ^ 2 * K ^ 2 := by
    rw [mvS_energy_zero e hncp0 hτ0 hτ1 gr]
    exact mul_le_mul_of_nonneg_left
      ((mvS_energy_le e hτ0 hτ1 ⟨le_rfl, hT0.le⟩).trans hfs) hVpos.le
  have hX : ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ (e.N : ℝ) ^ 2 * Real.exp (af * K) := by
    have hF4 := hhyp.fourth
    rw [inv_mul_le_iff₀ hVpos] at hF4
    exact hF4
  have ham : a ≤ m := by
    have h3 : 0 ≤ h ^ 3 := by positivity
    have : (a : ℝ) ≤ m := by linarith [ht0 jt]
    exact_mod_cast this
  have hI := mvS_init e gr hg hτ0 hτ1 hncp0 ham hm hβ (b 0) hCi.le (Real.exp_pos (af * K)).le
    (sq_nonneg K) (fun n hn => hiniT e n hn) hX hY
  have hA : ∀ l ≤ m, ∑ k ∈ Finset.range jt, clockStep gr k * e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l))
        (clockTime gr k) ≤
      Ca * (ε + Real.exp (-T)) * T * e.fsup T + 2 * ηA := fun l hl => by
    have h1 := (hRL l hl ng gr (gridFits_mono hfit (min_le_right _ _))).1 jt hjt
    have h2 : (∫ s in (0 : ℝ)..T, e.mean (fun w A y => cNorm1 e.N
        (testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l)) s) ≤
        Ca * (ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
          (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) + ηA :=
      hnA l hl e hreg rfl rfl rfl ((hnAle l hl).trans hnA') κc q ε hhyp.incident
    have h3 : Ca * (ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
        (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) ≤
        Ca * (ε + Real.exp (-T)) * T * e.fsup T := by
      have h4 : ∫ s in (0 : ℝ)..T, e.energy s ≤ ∫ _s in (0 : ℝ)..T, e.fsup T :=
        intervalIntegral.integral_mono_on hT0.le
          ((mvS_energy_cont e hτ0 hτ1).intervalIntegrable (μ := volume) _ _)
          (continuous_const.intervalIntegrable (μ := volume) _ _)
          fun s hs => mvS_energy_le e hτ0 hτ1 hs
      unfold Removal.energy at h4
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero] at h4
      have h5 : 0 ≤ Ca * (ε + Real.exp (-T)) :=
        mul_nonneg hCa.le (add_nonneg hε0 (Real.exp_pos _).le)
      refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left h4 h5).trans_eq (by ring))
    linarith
  have hlog : ∀ l ≤ m, Cm * (2 ^ l / L) * Real.sqrt ((1 + Real.log (L / 2 ^ l)) * T * e.fsup T) ≤
      Cm * (ℬ ^ 10)⁻¹ * K ^ 3 := fun l hl => by
    have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    have hq : (2 : ℝ) ^ l / L ≤ (ℬ ^ 10)⁻¹ := by
      have e1 : (2 : ℝ) ^ m / L = (ℬ ^ G₀)⁻¹ := by
        rw [hLdef]; field_simp
      have e2 : (ℬ ^ 10 : ℝ) = ℬ ^ (10 : ℝ) := by norm_cast
      calc (2 : ℝ) ^ l / L ≤ 2 ^ m / L :=
            div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hLpos.le
        _ = (ℬ ^ G₀)⁻¹ := e1
        _ ≤ (ℬ ^ 10)⁻¹ := by
          rw [e2]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow_of_exponent_le hBs1 (by linarith))
    have hLl : 1 ≤ L / 2 ^ l := by rw [le_div_iff₀ (by positivity), one_mul]; exact hlL l hl
    have hlg0 : 0 ≤ Real.log (L / 2 ^ l) := Real.log_nonneg hLl
    have hlg : 1 + Real.log (L / 2 ^ l) ≤ K ^ 2 := by
      have : Real.log (L / 2 ^ l) ≤ Real.log e.N :=
        Real.log_le_log (by positivity) ((div_le_self hLpos.le h2l).trans hL)
      linarith
    have hTf : T * e.fsup T ≤ K ^ 2 * K ^ 2 := mul_le_mul hTK hfs hfs0 (by positivity)
    have hs : Real.sqrt ((1 + Real.log (L / 2 ^ l)) * T * e.fsup T) ≤ K ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), mul_assoc]
      calc (1 + Real.log (L / 2 ^ l)) * (T * e.fsup T) ≤ K ^ 2 * (K ^ 2 * K ^ 2) :=
            mul_le_mul hlg hTf (by positivity) (by positivity)
        _ = (K ^ 3) ^ 2 := by ring
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq hCm.le) hs (Real.sqrt_nonneg _)
      (by positivity)
  have hM : ∀ l ≤ m, ∀ j ≤ jt, ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |movingEnergy_mart e gr g m l j p|
      ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) ≤
      Cm * (ℬ ^ 10)⁻¹ * K ^ 3 + ηM := fun l hl j hj => by
    rw [mvS_mart_avg e gr hg hτ0 hτ1 hncp0 m (hlN l hl) j]
    have := (hRL l hl ng gr (gridFits_mono hfit (min_le_right _ _))).2 j (hj.trans hjt)
    refine le_trans this ?_
    linarith [hlog l hl]
  have hR := mvS_rhs e gr hg hτ0 hτ1 hncp0 hp hm Removal.IsRegular.mass jt (β := β) (ν := 1 / 16)
    (Gb := (e.m : ℝ) * (2 * (256 * (e.N : ℝ) ^ 2))) (Λb := (m : ℝ) * (256 * (e.N : ℝ) ^ 2))
    hβ.le (by norm_num) hCd.le (by positivity) (by positivity) b
    (le_of_lt (lt_min hh₀X0 hh₀L)) hsteps hmesh hI hA hM
  rw [← hW] at hR
  -- the error rows
  set E10 : ℝ := (ℬ ^ 10)⁻¹ with hE10d
  set Ek : ℝ := Real.exp (-K) with hEkd
  have hE10 : 0 ≤ E10 := by positivity
  have hEk0 : 0 ≤ Ek := (Real.exp_pos _).le
  have hK0 : 0 ≤ K := by linarith
  have hKp : ∀ j : ℕ, j ≤ 7 → K ^ j ≤ K ^ 7 := fun j hj => pow_le_pow_right₀ hK1 hj
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
  have hTf : T * e.fsup T ≤ K ^ 4 := by
    calc T * e.fsup T ≤ K ^ 2 * K ^ 2 := mul_le_mul hTK hfs hfs0 (by positivity)
      _ = K ^ 4 := by ring
  have hTf0 : 0 ≤ T * e.fsup T := mul_nonneg hT0.le hfs0
  -- the initial value
  have hTI1 := mvS_row_init hK1 hCi.le hsc.af_pos hsc.first ha
  have hb0 : b 0 = a + 2 * h ^ 3 + u := by
    rw [hbk 0 (Nat.zero_le _), is_time_zero]; ring
  have ha1 : 1 ≤ a := by
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hCs1 : 1 ≤ Cs := by
      by_contra hcon
      push Not at hcon
      have h1 : Cs * Real.log 2 ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hcon.le hl20.le
      linarith [hsc.first, hsc.af_pos]
    have : (1 : ℝ) ≤ a := by
      have h1 : 1 * 1 ≤ Cs * K := mul_le_mul hCs1 hK1 zero_le_one (by linarith)
      linarith
    exact_mod_cast this
  have hTI2 : K ^ 2 * moveCdfAt β m (b 0) a ≤ K ^ 7 * E10 := by
    rw [hb0, hβdef, hE10d, ← hBexp]
    exact mvS_row_cdf hK1 hh5 hu ha1 ham
  -- the angular terms
  have hεE : ε ≤ E10 := by
    refine hε.trans ?_
    rw [Real.rpow_neg hBpos.le, hE10d]
    norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hBs1 (by norm_num))
  have hTA := mvS_row_ang (Cd := Cd) (Ca := Ca) (ηA := ηA) hK1 hKT hTK hfs0 hfs hε0 hεE hE10
    hCd.le hCa.le hmK hηAb
  -- the discretization error
  have hTC : min h₀X h₀L * T * D' ≤ κ * η / 8 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hh₀Xb
  -- the compensated processes
  have hTM := mvS_row_mart (Cm := Cm) (E10 := E10) (ηM := ηM) hW hK1 hTK hT0.le hβ.le hβ1
    (Nat.cast_nonneg m) hmK hCm.le hE10 hηMb
  -- the mean energy
  have hTE : ∑ k ∈ Finset.range jt, clockStep gr k * ((1 / 16 + 2) * (ℬ ^ (-20 : ℝ) *
      (((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => transEnergy (e.state w A y))
        (clockTime gr k)))) ≤ 3 * (K ^ 7 * E10) := by
    have hB20 : ℬ ^ (-20 : ℝ) ≤ E10 := by
      rw [Real.rpow_neg hBpos.le, hE10d]
      norm_cast
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hBs1 (by norm_num))
    have hB200 : 0 ≤ ℬ ^ (-20 : ℝ) := by positivity
    have hterm : ∀ k ∈ Finset.range jt, clockStep gr k * ((1 / 16 + 2) * (ℬ ^ (-20 : ℝ) *
        (((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => transEnergy (e.state w A y))
          (clockTime gr k)))) ≤ clockStep gr k * (3 * (E10 * K ^ 2)) := fun k hk => by
      have hk' : k ≤ jt := (Finset.mem_range.1 hk).le
      have hen : e.energy (clockTime gr k) ≤ K ^ 2 :=
        (mvS_energy_le e hτ0 hτ1 ⟨ht0 k, (htj k hk').trans hjT⟩).trans hfs
      have hen0 := mvS_fbar_nonneg e (ht0 k)
      have h1 : ℬ ^ (-20 : ℝ) * e.energy (clockTime gr k) ≤ E10 * K ^ 2 :=
        mul_le_mul hB20 hen hen0 hE10
      refine mul_le_mul_of_nonneg_left ?_ (is_tm_step_nonneg gr k)
      have h2 : 0 ≤ ℬ ^ (-20 : ℝ) * e.energy (clockTime gr k) := mul_nonneg hB200 hen0
      unfold Removal.energy at h1 h2
      linarith only [h1, h2]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have h1 : (∑ k ∈ Finset.range jt, clockStep gr k) * (3 * (E10 * K ^ 2)) ≤
        K ^ 2 * (3 * (E10 * K ^ 2)) :=
      mul_le_mul_of_nonneg_right (hsteps.trans hTK) (by positivity)
    have h2 : K ^ 2 * (3 * (E10 * K ^ 2)) = 3 * (K ^ 4 * E10) := by ring
    have h3 : K ^ 4 * E10 ≤ K ^ 7 * E10 := mul_le_mul_of_nonneg_right (hKp 4 (by norm_num)) hE10
    linarith
  have hTC' : min h₀X h₀L * T * ((m + 1) * (β * (1 / 16)) *
      ((e.m : ℝ) * (2 * (256 * (e.N : ℝ) ^ 2))) +
        β ^ 2 / 2 * ((m : ℝ) * (256 * (e.N : ℝ) ^ 2)) * (1 / 16) ^ 2) ≤ κ * η / 8 := hTC
  have hclose := mvS_row_close hκ0 hBpos hD1 hD2
  rw [← hE10d] at hclose
  -- the left side
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ e.str ω.1 x := e.grid_str_nonneg hν gr
  have hD0 : 0 ≤ e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω jt)) m (b jt) y) :=
    mvS_cAvg_nonneg e hν gr 𝒜 fun y => hgood.mono fun ω hω => by
      have hU := e.state_unitary hτ0.le hτ1.le hω (clockRung ω.2 jt) (clockY ω.2 jt)
      exact (move_nonneg e.N hβ g hg m hm _ hU.1 hU.2 (b jt) y).2
  have hC0 : ∀ k, 0 ≤ e.cAvg hν gr 𝒜 (fun y ω => moveCen e.N ℬ g (e.nodeS ω k) m (b k) y) :=
    fun k => mvS_cAvg_nonneg e hν gr 𝒜 fun y =>
      ae_of_all _ fun ω => mvS_cen_nonneg hg.nonneg ℬ _ m _ y
  have hE0 : ∀ k, 0 ≤ e.cAvg hν gr 𝒜 (fun y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) :=
    fun k => mvS_cAvg_nonneg e hν gr 𝒜 fun y =>
      ae_of_all _ fun ω => mvS_energy_nonneg hβ.le hg.nonneg _ m _ y
  have hL1 : (∑ k ∈ Finset.range jt, clockStep gr k *
      (1 / 16 * ca / 2 * e.cAvg hν gr 𝒜 (fun y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
        2 * c₁ * e.cAvg hν gr 𝒜 (fun y ω => moveCen e.N ℬ g (e.nodeS ω k) m (b k) y))) =
      1 / 16 * ca / 2 *
          e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) jt +
        2 * c₁ * e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N ℬ g (e.nodeS ω k) m (b k) y) jt := by
    unfold Removal.cInt
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hR1 : (∑ k ∈ Finset.range jt, clockStep gr k *
      (2 * C₁ * e.cAvg hν gr 𝒜 (fun y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
        (1 / 16 + 2) * (ℬ ^ (-20 : ℝ) * (((e.N : ℝ) ^ 2)⁻¹ *
          e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k))))) =
      2 * C₁ * e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) jt +
        ∑ k ∈ Finset.range jt, clockStep gr k * ((1 / 16 + 2) * (ℬ ^ (-20 : ℝ) *
          (((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => transEnergy (e.state w A y))
            (clockTime gr k)))) := by
    unfold Removal.cInt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcC0 : 0 ≤ e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N ℬ g (e.nodeS ω k) m (b k) y) jt :=
    Finset.sum_nonneg fun k _ => mul_nonneg (is_tm_step_nonneg gr k) (hC0 k)
  have hcE0 : 0 ≤ e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) jt :=
    Finset.sum_nonneg fun k _ => mul_nonneg (is_tm_step_nonneg gr k) (hE0 k)
  set Dj := e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω jt)) m (b jt) y)
    with hDj
  set cC := e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N ℬ g (e.nodeS ω k) m (b k) y) jt
    with hcC
  set cE := e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) jt
    with hcE
  set cB := e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) jt
    with hcB
  have hκD : κ * Dj ≤ Dj := mul_le_of_le_one_left hD0 hκ1
  have hκC : κ * cC ≤ 2 * c₁ * cC := mul_le_mul_of_nonneg_right hκ2 hcC0
  have hκE : κ * cE ≤ 1 / 16 * ca / 2 * cE := mul_le_mul_of_nonneg_right hκ3 hcE0
  -- the rows
  have hK7 : 0 ≤ K ^ 7 := by positivity
  have p1 : 0 ≤ (4 * Ci + 2 * (Cd * Ca)) * (K ^ 7 * E10) := by positivity
  have p2 : 0 ≤ (2 * Ci + 2 * (Cd * Ca) + 5 * Cm + 4) * (K ^ 7 * Real.exp (-K)) := by positivity
  have eC1 : Ctot * (K ^ 7 * E10) = (4 * Ci + 4 * (Cd * Ca) + 5 * Cm + 4) * (K ^ 7 * E10) := by
    rw [hCtot]
  have eC2 : Ctot * (K ^ 7 * Real.exp (-K)) =
      (4 * Ci + 4 * (Cd * Ca) + 5 * Cm + 4) * (K ^ 7 * Real.exp (-K)) := by rw [hCtot]
  have hB8 : ℬ ^ (-8 : ℝ) = (ℬ ^ 8)⁻¹ := by
    rw [Real.rpow_neg hBpos.le]
    norm_cast
  have eB : κ * (2 * C₁ / κ * cB) = 2 * C₁ * cB := by
    field_simp
  rw [hB8]
  refine le_of_mul_le_mul_left ?_ hκ0
  have s1 := hgrid
  rw [hL1, hR1] at s1
  have s2 := s1.trans (add_le_add hR le_rfl)
  linarith only [s2, hTI1, hTI2, hTA, hTC', hTM, hTE, hclose, p1, p2, eC1, eC2,
    hκD, hκC, hκE, eB, mul_pos hκ0 hη]

end AndersonEdge
