module

public import AndersonEdge.Form.Compare
public import AndersonEdge.Form.Fields
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Local form comparison

Proposition 10 [gauge:form] on the plane, and the transfer to an embedded square of a torus.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Moments and tails -/

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A function with a finite `L^p` norm is measurable up to a null set. -/
private lemma local_aesm {f : Ω → ℝ} {p : ℝ≥0∞} {B : ℝ}
    (h : eLpNorm f p μ ≤ ENNReal.ofReal B) : AEStronglyMeasurable f μ := by
  by_contra hf
  simp [eLpNorm, hf] at h

/-- A bound of the `L^n` norm as a bound of the moment of order `n`; the order zero is included. -/
private lemma local_moment [IsProbabilityMeasure μ] {f : Ω → ℝ} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : n ≠ 0 → eLpNorm f (ENNReal.ofReal n) μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (|f ω| ^ n) ∂μ ≤ ENNReal.ofReal (B ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h1 := h hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hn)
    ENNReal.ofReal_ne_top (local_aesm h1), ENNReal.toReal_ofReal hn0.le, one_div,
    ENNReal.rpow_inv_le_iff hn0, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hB] at h1
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h1
  rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]

/-- Markov's inequality at an order `p` for which the `L^p` norm is at most `δ / e`. -/
private lemma local_tail {f : Ω → ℝ} {p B δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hB : B ≤ δ * Real.exp (-1)) (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    μ {ω | δ ≤ f ω} ≤ ENNReal.ofReal (Real.exp (-p)) := by
  have h1 := mul_meas_ge_le_pow_eLpNorm' μ (p := ENNReal.ofReal p) (f := f) (by simpa using hp)
    ENNReal.ofReal_ne_top (ENNReal.ofReal δ)
  rw [ENNReal.toReal_ofReal hp.le] at h1
  have h2 : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal δ ^ p * ENNReal.ofReal (Real.exp (-p)) := by
    refine (ENNReal.rpow_le_rpow (h.trans (ENNReal.ofReal_le_ofReal hB)) hp.le).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hδ.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le, ← Real.exp_mul]
    ring_nf
  have h0 : ENNReal.ofReal δ ^ p ≠ 0 := by
    rw [ENNReal.ofReal_rpow_of_pos hδ]
    simpa using Real.rpow_pos_of_pos hδ p
  have ht : ENNReal.ofReal δ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  refine (measure_mono fun ω hω => ?_).trans ((ENNReal.mul_le_mul_iff_right h0 ht).1 (h1.trans h2))
  have hω' : δ ≤ f ω := hω
  change ENNReal.ofReal δ ≤ ‖f ω‖ₑ
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hω'.trans (le_abs_self _))

/-- The coefficients of the exponential series against the moments of a variable with `L^p` norms
of order `√p`. -/
private lemma local_coeff (x : ℝ) (n : ℕ) :
    (x * Real.sqrt ((2 * n : ℕ) : ℝ)) ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
      (2 * x ^ 2) ^ n / (n.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ n * n.factorial ≤ (2 * n).factorial := by
    have h := (Nat.factorial_mul_pow_le_factorial (m := n) (n := n))
    rw [← two_mul] at h
    have h' : (n : ℝ) ^ n * n.factorial ≤ n.factorial * (n + 1) ^ n := by
      rw [mul_comm]
      gcongr
      linarith
    exact h'.trans (by exact_mod_cast h)
  have h2 : (x * Real.sqrt ((2 * n : ℕ) : ℝ)) ^ (2 * n) = (2 * x ^ 2) ^ n * (n : ℝ) ^ n := by
    rw [pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_pow]
    push_cast
    ring
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Exponential moments of a nonnegative variable with `L^p` norms at most `B√p`, end of the proof
of Proposition 10 [gauge:form]. -/
private lemma local_exp_moment [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (h : ∀ p : ℝ, 2 ≤ p →
      eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B * Real.sqrt p)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * f ω)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (2 * (θ * B) ^ 2)) := by
  have hm : AEMeasurable f μ := (local_aesm (h 2 le_rfl)).aemeasurable
  have hs := Real.summable_pow_div_factorial (2 * (θ * B) ^ 2)
  have hexp : ∑' n : ℕ, (2 * (θ * B) ^ 2) ^ n / (n.factorial : ℝ) =
      Real.exp (2 * (θ * B) ^ 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((θ * f ω) ^ (2 * n) / ((2 * n).factorial : ℝ)) ∂μ ≤
      ENNReal.ofReal ((2 * (θ * B) ^ 2) ^ n / (n.factorial : ℝ)) := by
    intro n
    have h1 := local_moment (μ := μ) (f := f) (n := 2 * n)
      (B := B * Real.sqrt ((2 * n : ℕ) : ℝ)) (by positivity) fun hn => h _ (by
        have : 1 ≤ n := by omega
        exact_mod_cast (by omega : 2 ≤ 2 * n))
    have h2 : ∀ ω, ENNReal.ofReal ((θ * f ω) ^ (2 * n) / ((2 * n).factorial : ℝ)) =
        ENNReal.ofReal (θ ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          ENNReal.ofReal (|f ω| ^ (2 * n)) := by
      intro ω
      rw [← ENNReal.ofReal_mul (by positivity), abs_of_nonneg (hf ω)]
      congr 1
      ring
    simp only [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (local_coeff (θ * B) n))
    rw [mul_pow, mul_pow, mul_pow]
    ring
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * f ω)) ∂μ
      ≤ ∫⁻ ω, 2 * ∑' n : ℕ,
          ENNReal.ofReal ((θ * f ω) ^ (2 * n) / ((2 * n).factorial : ℝ)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        have h0 := mul_nonneg hθ (hf ω)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (Real.hasSum_cosh (θ * f ω)).summable, (Real.hasSum_cosh (θ * f ω)).tsum_eq,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-(θ * f ω))]
    _ = 2 * ∑' n : ℕ, ∫⁻ ω,
          ENNReal.ofReal ((θ * f ω) ^ (2 * n) / ((2 * n).factorial : ℝ)) ∂μ := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum fun n => by fun_prop]
    _ ≤ 2 * ∑' n : ℕ, ENNReal.ofReal ((2 * (θ * B) ^ 2) ^ n / (n.factorial : ℝ)) := by
        gcongr with n
        exact hterm n
    _ = ENNReal.ofReal (2 * Real.exp (2 * (θ * B) ^ 2)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, hexp,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- Two expectations combined. -/
private lemma local_add {f g : Ω → ℝ} {c A B : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) (hm : AEMeasurable f μ)
    (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal A)
    (h2 : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (c * (f ω + g ω)) ∂μ ≤ ENNReal.ofReal (c * (A + B)) := by
  have e : ∀ ω, ENNReal.ofReal (c * (f ω + g ω)) =
      ENNReal.ofReal c * (ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) := fun ω => by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add (hf ω) (hg ω)]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm.ennreal_ofReal,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_add hA hB]
  gcongr

/-- `(1 + x)^{2k} ≤ 4^k (1 + x^{2k})` for `x ≥ 0`. -/
private lemma local_one_add_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ (2 * k) ≤ 4 ^ k * (1 + x ^ (2 * k)) := by
  have h := add_pow_le zero_le_one hx (2 * k)
  rw [one_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc (2 : ℝ) ^ (2 * k - 1) ≤ 2 ^ (2 * k) := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    _ = 4 ^ k := by rw [pow_mul]; norm_num

/-- Moments of order `2k` of `1 + x`. -/
private lemma local_one_add_moment [IsProbabilityMeasure μ] {x : Ω → ℝ} (hx : ∀ ω, 0 ≤ x ω)
    {k : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ ω, ENNReal.ofReal (x ω ^ (2 * k)) ∂μ ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ENNReal.ofReal ((1 + x ω) ^ (2 * k)) ∂μ ≤ ENNReal.ofReal (4 ^ k * (1 + A)) := by
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (local_one_add_pow (hx ω) k)).trans ?_
  exact local_add (f := fun _ => 1) (by positivity) zero_le_one hA (fun _ => zero_le_one)
    (fun ω => pow_nonneg (hx ω) _) aemeasurable_const (by simp) h

end Moments

/-! ### The variables `T` and `U` -/

private lemma local_plane_prob : IsProbabilityMeasure planeLaw := by
  unfold planeLaw
  infer_instance

private lemma local_noise_prob (N : ℕ) [NeZero N] : IsProbabilityMeasure (noiseLaw N) := by
  unfold noiseLaw
  infer_instance

section Fields

variable {N : ℕ} [NeZero N]

private lemma local_gaugeT_nonneg (lam : ℝ) (V : Site N → ℝ) : 0 ≤ gaugeT lam V :=
  (norm_nonneg _).trans (holderNorm_bounds (α := 3 / 4) (by norm_num)
    (fun x => lam * N * gridField V x) 0 0).1

private lemma local_gaugeU_nonneg (lam : ℝ) (V : Site N → ℝ) : 0 ≤ gaugeU lam V :=
  mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

private lemma local_gaugeT_eq {lam : ℝ} (hlam : 0 < lam) (V : Site N → ℝ) :
    gaugeT lam V = lam * N * holderNorm (3 / 4) (gridField V) := by
  have h : 0 ≤ lam * N := by positivity
  simp only [gaugeT, holderNorm, holderSemi, ← mul_sub, norm_mul, mul_div_assoc,
    Real.norm_of_nonneg h, ← Real.mul_iSup_of_nonneg h, mul_add]

end Fields

/-- `σ = λN ≤ K / √s`. -/
private lemma local_sigma {K lam s : ℝ} {N : ℕ} (hs : 0 < s) (h : lam * Real.sqrt s * N ≤ K) :
    lam * N ≤ K / Real.sqrt s := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hs)]
  linarith

/-- (3.8) [gauge:tails] for `T`, with `σ ≤ K / √s`. -/
private lemma local_gaugeT_le : ∃ C : ℝ, 0 < C ∧ ∀ (K lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam →
    0 < s → lam * Real.sqrt s * N ≤ K → ∀ (a : Plane) (p : ℝ), 2 ≤ p →
      eLpNorm (fun ω => gaugeT lam (auxNoise N a ω)) (ENNReal.ofReal p) planeLaw ≤
        ENNReal.ofReal (C * K * Real.sqrt (p / s)) := by
  obtain ⟨C, hC, h⟩ := gridField_holder_le
  refine ⟨C, hC, fun K lam s N _ hlam hs hK a p hp => ?_⟩
  have h1 := h N p hp
  have h2 := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) (local_aesm h1)
    (auxNoise_measurePreserving (N := N) a)
  have e : (fun ω => gaugeT lam (auxNoise N a ω)) = (lam * N) •
      ((fun V => holderNorm (3 / 4) (gridField (N := N) V)) ∘ auxNoise N a) := by
    funext ω
    exact local_gaugeT_eq hlam _
  rw [e, eLpNorm_const_smul, h2, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc lam * N * (C * Real.sqrt p) ≤ K / Real.sqrt s * (C * Real.sqrt p) :=
        mul_le_mul_of_nonneg_right (local_sigma hs hK) (by positivity)
    _ = C * K * Real.sqrt (p / s) := by
        rw [Real.sqrt_div (by linarith)]
        ring

/-- (3.8) [gauge:tails] for `U`, with `σ ≤ K / √s`. -/
private lemma local_gaugeU_le : ∃ C : ℝ, 0 < C ∧ ∀ (K lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam →
    0 < s → lam * Real.sqrt s * N ≤ K → ∀ (a : Plane) (p : ℝ), 2 ≤ p →
      eLpNorm (fun ω => gaugeU lam (auxNoise N a ω)) (ENNReal.ofReal p) planeLaw ≤
        ENNReal.ofReal (C * K ^ 2 * (p / s)) := by
  obtain ⟨C, hC, h⟩ := gridQuad_sobolev_le
  refine ⟨C, hC, fun K lam s N _ hlam hs hK a p hp => ?_⟩
  have h1 := h N p hp
  have h2 := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) (local_aesm h1)
    (auxNoise_measurePreserving (N := N) a)
  have e : (fun ω => gaugeU lam (auxNoise N a ω)) = ((lam * N) ^ 2) •
      ((fun V => Real.sqrt (sobSq (-(1 / 4)) fun x : Site N =>
        ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ))) ∘ auxNoise N a) := rfl
  rw [e, eLpNorm_const_smul, h2, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (lam * N) ^ 2 * (C * p) ≤ (K / Real.sqrt s) ^ 2 * (C * p) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (local_sigma hs hK) 2) (by positivity)
    _ = C * K ^ 2 * (p / s) := by
        rw [div_pow, Real.sq_sqrt hs.le]
        ring

/-! ### The auxiliary periodic square -/

/-- The side `N = max(8, m + 2, L)` of the auxiliary periodic square; `1 ≤ hN ≤ 2a₀ + 8`. -/
private lemma local_side {a₀ h : ℝ} (ha₀ : 1 ≤ a₀) (hh : 0 < h) (hh1 : h ≤ 1) {m : ℕ}
    (hm : (m : ℝ) ≤ a₀ * formLen h) :
    ∃ N : ℕ, N ≠ 0 ∧ m + 2 ≤ N ∧ 1 ≤ h * N ∧ h * N ≤ 2 * a₀ + 8 := by
  have hL1 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL0 : 1 / h ≤ (formLen h : ℝ) := Nat.le_ceil _
  have hh' : h * (1 / h) = 1 := mul_one_div_cancel hh.ne'
  have hL2 : h * formLen h ≤ 2 := by nlinarith
  refine ⟨max 8 (max (m + 2) (formLen h)), by positivity, by omega, ?_, ?_⟩
  · have h1 : (formLen h : ℝ) ≤ (max 8 (max (m + 2) (formLen h)) : ℕ) := by
      exact_mod_cast (le_max_right (m + 2) (formLen h)).trans (le_max_right 8 _)
    calc 1 = h * (1 / h) := hh'.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hL0.trans h1) hh.le
  · have h2 : h * m ≤ 2 * a₀ := by
      calc h * m ≤ h * (a₀ * formLen h) := mul_le_mul_of_nonneg_left hm hh.le
        _ = a₀ * (h * formLen h) := by ring
        _ ≤ a₀ * 2 := mul_le_mul_of_nonneg_left hL2 (by linarith)
        _ = 2 * a₀ := by ring
    rcases max_choice 8 (max (m + 2) (formLen h)) with e | e
    · rw [e]
      push_cast
      linarith
    · rw [e]
      rcases max_choice (m + 2) (formLen h) with e' | e'
      · rw [e']
        push_cast
        linarith
      · rw [e']
        linarith

/-- The offset (3.5) [gauge:offset] is small for large `s`. -/
private lemma local_offset {δ s : ℝ} (hδ : 0 < δ) (hs : 4 / δ ^ 2 ≤ s) :
    (1 + Real.log s) / s ≤ δ := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hsq := Real.sq_sqrt hs0.le
  have h1 : Real.log s ≤ 2 * (Real.sqrt s - 1) := by
    have h := Real.log_le_sub_one_of_pos hr
    rw [Real.log_sqrt hs0.le] at h
    linarith
  have h2 : 2 / δ ≤ Real.sqrt s := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow]
    norm_num
    exact hs
  rw [div_le_iff₀ hδ] at h2
  rw [div_le_iff₀ hs0]
  nlinarith

/-- A small `T`, `U` and offset give the event of (3.2) [gauge:close]. -/
private lemma local_close_event {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam → 1 ≤ s →
      1 ≤ lam * Real.sqrt s * N → lam * Real.sqrt s * N ≤ K → 4 / δ ^ 2 ≤ s →
      ∀ (a : Plane) (m : ℕ), m + 2 ≤ N → ∀ ω : Plane → ℝ, gaugeT lam (auxNoise N a ω) < δ →
        gaugeU lam (auxNoise N a ω) < δ →
        FormClose lam (lam * Real.sqrt s) ε (square a m) ω := by
  obtain ⟨C, hC, h⟩ := auxGauge_close hK
  have hE : 0 < C * Real.exp C := by positivity
  set δ := ε / (4 * (C * Real.exp C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : 4 * (C * Real.exp C + 1) * δ = ε := by
    rw [hδ]
    field_simp
  have hδ1 : δ ≤ ε := by nlinarith
  refine ⟨δ, hδ0, fun lam s N _ hlam hs h1 h2 hsδ a m hm ω hT hU => ?_⟩
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hT0 := local_gaugeT_nonneg lam (auxNoise N a ω)
  have hU0 := local_gaugeU_nonneg lam (auxNoise N a ω)
  have hoff := local_offset hδ0 hsδ
  refine ⟨auxGauge N lam a ω, fun x hx => ?_, fun v hv => ?_⟩
  · exact ((auxGauge_bounds hh h1 hm ω hx hx).1.trans hT.le).trans hδ1
  refine (h lam s N hlam hs h1 h2 a m hm ω v hv).trans ?_
  set T := gaugeT lam (auxNoise N a ω)
  set U := gaugeU lam (auxNoise N a ω)
  have hdb : 0 ≤ kinetic (lam * Real.sqrt s) v + mass v :=
    add_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
      (tsum_nonneg fun _ => by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hdb
  have hexp : Real.exp (C * T) ≤ Real.exp C :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right hC.le (by linarith))
  have hT3 : T ^ 3 ≤ δ := by
    have : T ^ 3 ≤ T := by
      simpa using pow_le_pow_of_le_one hT0 (by linarith) (by norm_num : 1 ≤ 3)
    linarith
  calc C * Real.exp (C * T) * (T + U + T ^ 3 + (1 + Real.log s) / s)
      ≤ C * Real.exp (C * T) * (4 * δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C * Real.exp C * (4 * δ) := by gcongr
    _ ≤ ε := by nlinarith

/-- The explicit weight at the end of the proof of Proposition 10 [gauge:form] is admissible. -/
private lemma local_weight_le {K : ℝ} (hK : 1 ≤ K) : ∃ D : ℝ, 0 < D ∧
    ∀ (lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam → 1 ≤ s → 1 ≤ lam * Real.sqrt s * N →
      lam * Real.sqrt s * N ≤ K → ∀ (a : Plane) (m : ℕ), m + 2 ≤ N → ∀ ω : Plane → ℝ,
        formWeight lam (lam * Real.sqrt s) (square a m) ω ≤
          D * (Real.exp (D * gaugeT lam (auxNoise N a ω)) *
            (1 + gaugeU lam (auxNoise N a ω) ^ 4)) := by
  obtain ⟨Cl, hCl, hl⟩ := auxGauge_lower hK
  obtain ⟨Cc, hCc, hc⟩ := auxGauge_close hK
  set B := 3 + Cl + 3 * Cc with hB
  refine ⟨7 * B, by positivity, fun lam s N _ hlam hs h1 h2 a m hm ω => ?_⟩
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hT := local_gaugeT_nonneg lam (auxNoise N a ω)
  have hU := local_gaugeU_nonneg lam (auxNoise N a ω)
  have hbd := fun {x y : Plane} (hx : x ∈ square a m) (hy : y ∈ square a m) =>
    auxGauge_bounds (lam := lam) hh h1 hm ω hx hy
  have hl' := hl lam s N hlam hs h1 h2 a m hm ω
  have hc' := hc lam s N hlam hs h1 h2 a m hm ω
  set T := gaugeT lam (auxNoise N a ω)
  set U := gaugeU lam (auxNoise N a ω)
  set P := 1 + U ^ 4 + T ^ 3 with hP
  have hT3 : 0 ≤ T ^ 3 := by positivity
  have hU4 : 0 ≤ U ^ 4 := by positivity
  have hP1 : 1 ≤ P := by linarith
  have hmono : ∀ {c : ℝ}, c ≤ B → Real.exp (c * T) ≤ Real.exp (B * T) := fun hc =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hT)
  have hE : 1 ≤ Real.exp (B * T) := Real.one_le_exp (by positivity)
  have hEP : Real.exp (B * T) ≤ Real.exp (B * T) * P := le_mul_of_one_le_right (by linarith) hP1
  set W := B * (Real.exp (B * T) * P) with hW
  have hW2 : 2 * Real.exp (2 * T) ≤ W := by
    have := hmono (c := 2) (by linarith)
    exact mul_le_mul (by linarith) (this.trans hEP) (Real.exp_pos _).le (by linarith)
  have he2 := Real.exp_pos (2 * T)
  have hW1 : 1 ≤ W := by
    have := Real.one_le_exp (show 0 ≤ 2 * T by linarith)
    linarith
  have hadm : FormWeight lam (lam * Real.sqrt s) (square a m) ω W := by
    refine ⟨hW1, auxGauge N lam a ω, fun x hx => ?_, fun x hx y hy => ?_, fun v hv => ?_⟩
    · have := (hbd hx hx).1
      refine (Real.exp_le_exp.2 (by linarith : _ ≤ 2 * T)).trans (by linarith)
    · refine (hbd hx hy).2.trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) _))
      have h3 : T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
      have h4 : Real.exp (2 * T) = Real.exp T * Real.exp T := by rw [← Real.exp_add]; ring_nf
      have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos T).le
      linarith
    · have hd : 0 ≤ kinetic (lam * Real.sqrt s) v :=
        mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
      have hb : 0 ≤ mass v := tsum_nonneg fun _ => by positivity
      have hlow := hl' v hv
      have hclose := hc' v hv
      constructor
      · refine le_trans (sub_le_sub ?_ ?_) hlow
        · refine mul_le_mul_of_nonneg_right ?_ hd
          calc W⁻¹ ≤ (2 * Real.exp (2 * T))⁻¹ := inv_anti₀ (by positivity) hW2
            _ = Real.exp (-(2 * T)) / 2 := by
                rw [Real.exp_neg, mul_inv]
                ring
        · refine mul_le_mul_of_nonneg_right ?_ hb
          rw [hW, mul_assoc]
          exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (hmono (by linarith))
            (by linarith)) (by positivity) (by linarith)
      · have hoff : (1 + Real.log s) / s ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith [Real.log_le_sub_one_of_pos (show 0 < s by linarith)]
        have hT1 : T ≤ 1 + T ^ 3 := by
          nlinarith [sq_nonneg (T - 1), mul_nonneg hT (sq_nonneg (T - 1))]
        have hU1 : U ≤ 1 + U ^ 4 := by
          nlinarith [sq_nonneg (U ^ 2 - 1), sq_nonneg (U - 1)]
        have h6 : Cc * Real.exp (Cc * T) * (T + U + T ^ 3 + (1 + Real.log s) / s) ≤
            3 * Cc * (Real.exp (B * T) * P) := by
          calc _ ≤ Cc * Real.exp (B * T) * (3 * P) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (hmono (by linarith)) hCc.le)
                  (by linarith) ?_ (by positivity)
                have : 0 ≤ (1 + Real.log s) / s :=
                  div_nonneg (by linarith [Real.log_nonneg hs]) (by linarith)
                positivity
            _ = _ := by ring
        have h7 : 1 + 3 * Cc * (Real.exp (B * T) * P) ≤ W := by
          have : 1 ≤ Real.exp (B * T) * P := hE.trans hEP
          rw [hW, hB]
          nlinarith
        have h8 := (abs_le.1 (hclose.trans (mul_le_mul_of_nonneg_right h6 (add_nonneg hd hb))))
        have h9 := mul_le_mul_of_nonneg_right h7 (add_nonneg hd hb)
        rw [add_mul, one_mul] at h9
        exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ((formWeight_spec hh _ ω).1 hadm).trans ?_
  have h3 : T ^ 3 ≤ 6 * Real.exp T := by
    have := Real.pow_div_factorial_le_exp T hT 3
    norm_num [Nat.factorial] at this
    linarith
  have h4 : P ≤ 7 * (Real.exp T * (1 + U ^ 4)) := by
    have := Real.one_le_exp hT
    nlinarith [mul_nonneg hU4 (Real.exp_pos T).le]
  have h5 : Real.exp (B * T) * Real.exp T ≤ Real.exp (7 * B * T) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  calc W ≤ B * (Real.exp (B * T) * (7 * (Real.exp T * (1 + U ^ 4)))) := by rw [hW]; gcongr
    _ = 7 * B * (Real.exp (B * T) * Real.exp T * (1 + U ^ 4)) := by ring
    _ ≤ 7 * B * (Real.exp (7 * B * T) * (1 + U ^ 4)) := by gcongr

/-- Proposition 10 [gauge:form], (3.2) [gauge:close]. -/
theorem localForm_close {a₀ ε : ℝ} (ha₀ : 1 ≤ a₀) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam s : ℝ, 0 < lam → lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 →
      ∀ (a : Plane) (m : ℕ), (m : ℝ) ≤ a₀ * formLen (lam * Real.sqrt s) →
        planeLaw {ω | ¬FormClose lam (lam * Real.sqrt s) ε (square a m) ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * s)) := by
  set K := 2 * a₀ + 8 with hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨δ, hδ, hev⟩ := local_close_event hK1 hε hε'
  obtain ⟨CT, hCT, hT⟩ := local_gaugeT_le
  obtain ⟨CU, hCU, hU⟩ := local_gaugeU_le
  set η := δ * Real.exp (-1) with hη
  have hη0 : 0 < η := by positivity
  set c := min ((η / (CT * K)) ^ 2) (η / (CU * K ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  set s₀ := max (4 / δ ^ 2) (2 / c) with hs₀
  refine ⟨c, 2 * Real.exp (c * s₀), hc0, by positivity, fun lam s hlam _ hs hh1 a m hm => ?_⟩
  have hs0 : 0 < s := by linarith
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs0)
  rcases lt_or_ge s s₀ with hlt | hge
  · have := local_plane_prob
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← Real.exp_add]
    have := Real.one_le_exp (show 0 ≤ c * s₀ + -c * s by nlinarith)
    linarith
  obtain ⟨N, hN0, hmN, hN1, hN2⟩ := local_side ha₀ hh hh1 hm
  have : NeZero N := ⟨hN0⟩
  have := local_plane_prob
  have hp : 2 ≤ c * s := by
    have := (le_max_right (4 / δ ^ 2) (2 / c)).trans hge
    rw [div_le_iff₀ hc0] at this
    linarith
  have hps : c * s / s = c := mul_div_cancel_right₀ c hs0.ne'
  have tT : planeLaw {ω | δ ≤ gaugeT lam (auxNoise N a ω)} ≤
      ENNReal.ofReal (Real.exp (-(c * s))) := by
    refine local_tail (by linarith) hδ ?_ (hT K lam s N hlam hs0 hN2 a (c * s) hp)
    rw [hps]
    have h1 : Real.sqrt c ≤ η / (CT * K) :=
      (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have tU : planeLaw {ω | δ ≤ gaugeU lam (auxNoise N a ω)} ≤
      ENNReal.ofReal (Real.exp (-(c * s))) := by
    refine local_tail (by linarith) hδ ?_ (hU K lam s N hlam hs0 hN2 a (c * s) hp)
    rw [hps]
    have h1 : c ≤ η / (CU * K ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hsub : {ω | ¬FormClose lam (lam * Real.sqrt s) ε (square a m) ω} ⊆
      {ω | δ ≤ gaugeT lam (auxNoise N a ω)} ∪ {ω | δ ≤ gaugeU lam (auxNoise N a ω)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    exact hω (hev lam s N hlam hs hN1 hN2 ((le_max_left _ _).trans hge) a m hmN ω hcon.1 hcon.2)
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add tT tU).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ Real.exp (c * s₀) := Real.one_le_exp (by positivity)
  have h2 := Real.exp_pos (-(c * s))
  rw [neg_mul]
  nlinarith

/-- Proposition 10 [gauge:form], (3.3) [gauge:moment-form] and the upper bound after it: all
moments of the least weight, uniformly down to `s = 1`. -/
theorem localForm_weight {a₀ : ℝ} (ha₀ : 1 ≤ a₀) : ∃ C : ℕ → ℝ, ∀ lam s : ℝ, 0 < lam → lam ≤ 1 →
    1 ≤ s → lam * Real.sqrt s ≤ 1 → ∀ (a : Plane) (m : ℕ),
    (m : ℝ) ≤ a₀ * formLen (lam * Real.sqrt s) → ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (formWeight lam (lam * Real.sqrt s) (square a m) ω ^ k) ∂planeLaw ≤
        ENNReal.ofReal (C k) := by
  set K := 2 * a₀ + 8 with hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨D, hD, hW⟩ := local_weight_le hK1
  obtain ⟨CT, hCT, hT⟩ := local_gaugeT_le
  obtain ⟨CU, hCU, hU⟩ := local_gaugeU_le
  refine ⟨fun k => D ^ k * (2 * Real.exp (2 * (2 * k * D * (CT * K)) ^ 2) +
    4 ^ k * (1 + (CU * K ^ 2 * (8 * k : ℕ)) ^ (8 * k))), fun lam s hlam _ hs hh1 a m hm k => ?_⟩
  have hs0 : 0 < s := by linarith
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs0)
  obtain ⟨N, hN0, hmN, hN1, hN2⟩ := local_side ha₀ hh hh1 hm
  have : NeZero N := ⟨hN0⟩
  have := local_plane_prob
  have hT0 := fun ω => local_gaugeT_nonneg lam (auxNoise N a ω)
  have hU0 := fun ω => local_gaugeU_nonneg lam (auxNoise N a ω)
  have hT' : ∀ p : ℝ, 2 ≤ p → eLpNorm (fun ω => gaugeT lam (auxNoise N a ω))
      (ENNReal.ofReal p) planeLaw ≤ ENNReal.ofReal (CT * K * Real.sqrt p) := fun p hp =>
    (hT K lam s N hlam hs0 hN2 a p hp).trans (ENNReal.ofReal_le_ofReal (by
      have := div_le_self (show 0 ≤ p by linarith) hs
      gcongr))
  have hTm : AEMeasurable (fun ω => gaugeT lam (auxNoise N a ω)) planeLaw :=
    (local_aesm (hT' 2 le_rfl)).aemeasurable
  have mT := local_exp_moment (μ := planeLaw) hT0 (B := CT * K) (θ := 2 * k * D) (by positivity)
    (by positivity) hT'
  have mU : ∫⁻ ω, ENNReal.ofReal ((gaugeU lam (auxNoise N a ω) ^ 4) ^ (2 * k)) ∂planeLaw ≤
      ENNReal.ofReal ((CU * K ^ 2 * (8 * k : ℕ)) ^ (8 * k)) := by
    have h1 := local_moment (μ := planeLaw) (f := fun ω => gaugeU lam (auxNoise N a ω))
      (n := 8 * k) (B := CU * K ^ 2 * (8 * k : ℕ)) (by positivity) fun hk => by
        have h2 : (2 : ℝ) ≤ (8 * k : ℕ) := by exact_mod_cast (by omega : 2 ≤ 8 * k)
        refine (hU K lam s N hlam hs0 hN2 a _ h2).trans (ENNReal.ofReal_le_ofReal ?_)
        have := div_le_self (show (0 : ℝ) ≤ (8 * k : ℕ) by linarith) hs
        gcongr
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h1
    rw [abs_of_nonneg (hU0 ω), ← pow_mul]
    congr 2
    ring
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans
    (local_add (by positivity) (by positivity) (by positivity) (fun ω => (Real.exp_pos _).le)
      (fun ω => by positivity) (by fun_prop) mT
      (local_one_add_moment (fun ω => by positivity) (by positivity) mU))
  have hw0 : 0 ≤ formWeight lam (lam * Real.sqrt s) (square a m) ω :=
    zero_le_one.trans ((formWeight_spec hh (square a m) ω).2 le_rfl).1
  refine (pow_le_pow_left₀ hw0 (hW lam s N hlam hs hN1 hN2 a m hmN ω) k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set T := gaugeT lam (auxNoise N a ω)
  set V := 1 + gaugeU lam (auxNoise N a ω) ^ 4
  have e1 : Real.exp (2 * k * D * T) = (Real.exp (D * T) ^ k) ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e2 : V ^ (2 * k) = (V ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [mul_pow, e1, e2]
  nlinarith [sq_nonneg (Real.exp (D * T) ^ k - V ^ k), sq_nonneg (Real.exp (D * T) ^ k),
    sq_nonneg (V ^ k)]

/-! ### Embedded squares of a torus -/

/-- The potential of a torus seen from the site `z`, as a potential on the plane. -/
def torusPull {l : ℕ} (z : Site l) (V : Site l → ℝ) (x : Plane) : ℝ :=
  V (z.1 + (x.1 : ZMod l), z.2 + (x.2 : ZMod l))

/-- Independent standard Gaussians read along an injective map of the indices. -/
private lemma local_reindex {ι κ : Type*} {φ : κ → ι} (hφ : Function.Injective φ) :
    MeasurePreserving (fun (ω : ι → ℝ) i => ω (φ i))
      (Measure.infinitePi fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
      (Measure.infinitePi fun _ : κ => ProbabilityTheory.gaussianReal 0 1) := by
  classical
  have hmeas : Measurable fun (ω : ι → ℝ) (i : κ) => ω (φ i) := by fun_prop
  refine ⟨hmeas, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hset : (fun (ω : ι → ℝ) i => ω (φ i)) ⁻¹' (s : Set κ).pi t =
      ((s.image φ : Finset ι) : Set ι).pi (Function.extend φ t fun _ => Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image,
      hφ.extend_apply]
  have ht' : ∀ i ∈ s.image φ, MeasurableSet (Function.extend φ t (fun _ => Set.univ) i) := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    rw [hφ.extend_apply]
    exact ht j
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hset,
    Measure.infinitePi_pi _ ht', Finset.prod_image fun x _ y _ h => hφ h]
  simp only [hφ.extend_apply]

/-- The sites of a square of side at most `l` are distinct on the torus of side `l`. -/
private lemma local_embed {l : ℕ} (z : Site l) {a : Plane} {m : ℕ} (hm : m ≤ l) :
    Function.Injective fun x : square a m =>
      ((z.1 + (x.val.1 : ZMod l), z.2 + (x.val.2 : ZMod l)) : Site l) := by
  have key : ∀ {b p q : ℤ}, b ≤ p → p < b + m → b ≤ q → q < b + m → (p : ZMod l) = q → p = q := by
    intro b p q h1 h2 h3 h4 h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub p q l).1 h
    have hm' : (m : ℤ) ≤ l := by exact_mod_cast hm
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  simp only [square, Finset.mem_product, Finset.mem_Ico] at hx hy
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Subtype.ext (Prod.ext (key hx.1.1 hx.1.2 hy.1.1 hy.1.2 h.1)
    (key hx.2.1 hx.2.2 hy.2.1 hy.2.2 h.2))

/-- Equality in law of the restrictions to an embedded square of a torus and to the plane square,
§3 [ext:2]. -/
theorem lintegral_torusPull {l : ℕ} [NeZero l] (z : Site l) {a : Plane} {m : ℕ} (hm : m ≤ l)
    {F : (Plane → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hD : ∀ ω ω' : Plane → ℝ, (∀ x ∈ square a m, ω x = ω' x) → F ω = F ω') :
    ∫⁻ V, F (torusPull z V) ∂noiseLaw l = ∫⁻ ω, F ω ∂planeLaw := by
  set G : (square a m → ℝ) → ℝ≥0∞ := fun w =>
    F fun x => if h : x ∈ square a m then w ⟨x, h⟩ else 0 with hG
  have hGm : Measurable G := by
    refine hF.comp (Measurable.of_eval fun x => ?_)
    by_cases h : x ∈ square a m
    · simp only [h, dite_true]
      fun_prop
    · simp only [h, dite_false]
      fun_prop
  have hFG : ∀ ω : Plane → ℝ, F ω = G fun x => ω x := fun ω =>
    hD _ _ fun x hx => by simp [hx]
  have h1 := (local_reindex (local_embed z (a := a) hm)).lintegral_comp hGm
  have h2 := (local_reindex (φ := fun x : square a m => (x : Plane))
    Subtype.val_injective).lintegral_comp hGm
  rw [Measure.infinitePi_eq_pi] at h1
  simp only [hFG]
  exact h1.trans h2.symm

/-- The `L^p` norm of `λM / h²` is at most `2√p`, where `M` is the mean of the potential over a set
`B` of at least `L²` sites, §4.2 [ext:3.2]. -/
private lemma local_mean_le {lam s : ℝ} (hlam : 0 < lam) (hs : 1 ≤ s) {l : ℕ} [NeZero l]
    {B : Finset (Site l)} (hB : (formLen (lam * Real.sqrt s) : ℝ) ^ 2 ≤ B.card) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun V : Site l → ℝ => lam * ((∑ y ∈ B, V y) / B.card) / (lam * Real.sqrt s) ^ 2)
      (ENNReal.ofReal p) (noiseLaw l) ≤ ENNReal.ofReal (2 * Real.sqrt p) := by
  classical
  have hs0 : 0 < s := by linarith
  set h := lam * Real.sqrt s with hh
  have hh0 : 0 < h := mul_pos hlam (Real.sqrt_pos.2 hs0)
  have hhsq : h ^ 2 = lam ^ 2 * s := by rw [hh, mul_pow, Real.sq_sqrt hs0.le]
  have hL : 1 / h ≤ (formLen h : ℝ) := Nat.le_ceil _
  have hBc : 1 ≤ h ^ 2 * B.card := by
    have h1 : (1 / h) ^ 2 ≤ B.card := (pow_le_pow_left₀ (by positivity) hL 2).trans hB
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at h1
    linarith
  have hB0 : (0 : ℝ) < B.card := by
    by_contra hcon
    have : (B.card : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    rw [this] at hBc
    linarith
  have h1 := gaussLinear_eLpNorm_le (ι := Site l)
    (fun y => if y ∈ B then lam / (h ^ 2 * B.card) else 0) hp
  have e : (fun V : Site l → ℝ => ∑ y, (if y ∈ B then lam / (h ^ 2 * B.card) else 0) * V y) =
      fun V => lam * ((∑ y ∈ B, V y) / B.card) / h ^ 2 := by
    funext V
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.mul_sum]
    field_simp
  rw [e] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_))
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  have e2 : ∑ y : Site l, (if y ∈ B then lam / (h ^ 2 * B.card) else 0) ^ 2 =
      lam ^ 2 / (h ^ 2 * (h ^ 2 * B.card)) := by
    simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e2, one_pow, div_le_one (by positivity)]
  nlinarith [sq_nonneg lam, sq_nonneg h]

/-- Moments of the least weight after the mean over a set `B` of at least `L²` sites is removed
and the operator is shifted by `u`, §4.2 [ext:3.2]. -/
theorem formWeight_centred_moment {a₀ : ℝ} (ha₀ : 1 ≤ a₀) : ∃ C : ℕ → ℝ, ∀ lam s : ℝ, 0 < lam →
    lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 → ∀ (l : ℕ) [NeZero l] (z : Site l) (a : Plane)
    (m : ℕ), m ≤ l → (m : ℝ) ≤ a₀ * formLen (lam * Real.sqrt s) → ∀ B : Finset (Site l),
    formLen (lam * Real.sqrt s) ^ 2 ≤ B.card → ∀ (u : ℝ) (k : ℕ),
      ∫⁻ V, ENNReal.ofReal (formWeight lam (lam * Real.sqrt s) (square a m)
          (fun x => torusPull z V x - (∑ y ∈ B, V y) / B.card + lam * s * u) ^ k) ∂noiseLaw l ≤
        ENNReal.ofReal (C k * (1 + |u|) ^ k) := by
  obtain ⟨C, hC⟩ := localForm_weight ha₀
  refine ⟨fun k => |C (2 * k)| + 4 ^ k * (1 + (2 * Real.sqrt (2 * k : ℕ)) ^ (2 * k)),
    fun lam s hlam hlam1 hs hh1 l _ z a m hml hm B hB u k => ?_⟩
  have hs0 : 0 < s := by linarith
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs0)
  have hhsq : (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs0.le]
  have hB' : (formLen (lam * Real.sqrt s) : ℝ) ^ 2 ≤ B.card := by exact_mod_cast hB
  have hmean := fun {p : ℝ} (hp : 1 ≤ p) => local_mean_le hlam hs hB' hp
  set h := lam * Real.sqrt s
  set g : (Site l → ℝ) → ℝ := fun V => lam * ((∑ y ∈ B, V y) / B.card) / h ^ 2 with hg
  have hWm : Measurable (formWeight lam h (square a m)) := (formWeight_isClosed hh _ 0).2
  have hpull : Measurable (torusPull z : (Site l → ℝ) → Plane → ℝ) :=
    Measurable.of_eval fun x => measurable_pi_apply _
  have mW : ∫⁻ V, ENNReal.ofReal (formWeight lam h (square a m) (torusPull z V) ^ (2 * k))
      ∂noiseLaw l ≤ ENNReal.ofReal |C (2 * k)| := by
    rw [lintegral_torusPull z hml
      (F := fun ω => ENNReal.ofReal (formWeight lam h (square a m) ω ^ (2 * k)))
      (by fun_prop) fun ω ω' hω => by rw [(form_congr (ε := 1) hω).2]]
    exact (hC lam s hlam hlam1 hs hh1 a m hm (2 * k)).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self _))
  have := local_noise_prob l
  have mg := local_moment (μ := noiseLaw l) (f := g) (n := 2 * k)
    (B := 2 * Real.sqrt (2 * k : ℕ)) (by positivity) fun hk =>
      hmean (by exact_mod_cast (by omega : 1 ≤ 2 * k))
  refine (lintegral_mono fun V => ENNReal.ofReal_le_ofReal ?_).trans
    ((local_add (c := (1 + |u|) ^ k) (by positivity) (abs_nonneg _) (by positivity)
      (fun V => (even_two_mul k).pow_nonneg _) (fun V => by positivity)
      ((hWm.comp hpull).pow_const (2 * k)).aemeasurable mW
      (local_one_add_moment (fun V => abs_nonneg (g V)) (by positivity) mg)).trans_eq
      (by rw [mul_comm]))
  have hw1 : ∀ ω, 0 ≤ formWeight lam h (square a m) ω := fun ω =>
    zero_le_one.trans ((formWeight_spec hh (square a m) ω).2 le_rfl).1
  have hshift := formWeight_shift_le (lam := lam) hh (square a m) (ω := torusPull z V)
    (ω' := fun x => torusPull z V x - (∑ y ∈ B, V y) / B.card + lam * s * u)
    (c := -((∑ y ∈ B, V y) / B.card) + lam * s * u) fun x _ => by ring
  set w := formWeight lam h (square a m) (torusPull z V)
  have hw : 0 ≤ w := hw1 _
  have hfac : |lam * (-((∑ y ∈ B, V y) / B.card) + lam * s * u)| / h ^ 2 ≤ |g V| + |u| := by
    have e : lam * (-((∑ y ∈ B, V y) / B.card) + lam * s * u) / h ^ 2 = -g V + u := by
      have h1 : lam ^ 2 * s ≠ 0 := by positivity
      rw [hg]
      simp only [hhsq]
      field_simp
    have e' : ∀ x : ℝ, |x| / h ^ 2 = |x / h ^ 2| := fun x => by
      rw [abs_div, abs_of_pos (show 0 < h ^ 2 by positivity)]
    rw [e', e, ← abs_neg (g V)]
    exact abs_add_le (-g V) u
  have hle : formWeight lam h (square a m)
      (fun x => torusPull z V x - (∑ y ∈ B, V y) / B.card + lam * s * u) ≤
        (1 + |u|) * (w * (1 + |g V|)) := by
    refine hshift.trans ?_
    calc _ ≤ (1 + (|g V| + |u|)) * w := by gcongr
      _ ≤ (1 + |u|) * (w * (1 + |g V|)) := by
        nlinarith [mul_nonneg (mul_nonneg (abs_nonneg u) (abs_nonneg (g V))) hw]
  refine (pow_le_pow_left₀ (hw1 _) hle k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e1 : ∀ x : ℝ, x ^ (2 * k) = (x ^ k) ^ 2 := fun x => by rw [← pow_mul, mul_comm]
  change _ ≤ w ^ (2 * k) + (1 + |g V|) ^ (2 * k)
  rw [mul_pow, e1, e1]
  nlinarith [sq_nonneg (w ^ k - (1 + |g V|) ^ k), sq_nonneg (w ^ k), sq_nonneg ((1 + |g V|) ^ k)]

end AndersonEdge
