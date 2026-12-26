module

public import AndersonEdge.Form.Gauss
public import AndersonEdge.Restart.Sampling
public import AndersonEdge.Annular.Quadratic

/-!
# The local form of a Gaussian potential at one time

§22.1 [sub:restart-1]: a potential with independent centered Gaussian coordinates, the variances of
the original, the grouped and the interpolated field, and (22.2) [eq:G28] with a free order `q` of
the moment.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Spatial
open AndersonEdge.Annular AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The law of a potential with independent centered Gaussian coordinates of variances `v_x`,
§22.1 [sub:restart-1]. -/
def fieldLaw (v : Site l → ℝ) : Measure (Site l → ℝ) :=
  Measure.pi fun x => gaussianReal 0 (v x).toNNReal

/-- The variances of the grouped field `X̃` of §22.1 [sub:restart-1]: `n²v` at the representatives
and `0` elsewhere. -/
def groupVar (o : Site l → Site l) (n v : ℝ) (x : Site l) : ℝ := if o x = x then n ^ 2 * v else 0

/-- The variances of the first field of the pair in §22.2 [sub:restart-2] at the parameter `τ`:
grouped at `τ = 0`, original at `τ = 1`. -/
def mixVar (o : Site l → Site l) (n v τ : ℝ) (x : Site l) : ℝ :=
  (1 - τ) * groupVar o n v x + τ * v

/-- `Σ_k w(k)⁻¹ ≤ Cu(hL)²` for the periodic weight `w`, by (21.3) [eq:W27]; the dual norm of one
site in (22.1) [eq:G25]. -/
private lemma localForm_sum_inv : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ),
    RestartScale l u h E → ∑ k : Site l, (perW (h * l) k)⁻¹ ≤ C * u * (h * l) ^ 2 := by
  obtain ⟨A, hA, hcw⟩ := countWeight_periodic
  obtain ⟨Cs, hCs, hsum⟩ := sum_inv_le hA
  have h9 : 1 ≤ Real.log 9 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  refine ⟨8 * Cs * (1 + Real.log 9), by have := Real.log_nonneg (x := 9) (by norm_num); positivity,
    fun l _ u h E hs => ?_⟩
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hR : 1 ≤ h * l := by linarith [hs.side]
  have h2 : (0 : ℝ) < h ^ 2 := by positivity
  have h21 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
  have ht : (1 : ℝ) ≤ 9 / h ^ 2 := by
    rw [le_div_iff₀ h2]
    linarith
  have hw : ∀ k : Site l, perW (h * l) k ≤ 9 / h ^ 2 := fun k => by
    have hg : gridSymbol k ≤ 8 * (l : ℝ) ^ 2 := by
      unfold gridSymbol
      have h1 := Real.sin_sq_le_one (Real.pi * k.1.val / l)
      have h2 := Real.sin_sq_le_one (Real.pi * k.2.val / l)
      nlinarith [sq_nonneg (l : ℝ)]
    have h3 : gridSymbol k / (h * l) ^ 2 ≤ 8 / h ^ 2 := by
      have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
      rw [div_le_div_iff₀ (by positivity) h2]
      calc gridSymbol k * h ^ 2 ≤ 8 * (l : ℝ) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hg h2.le
        _ = 8 * (h * l) ^ 2 := by ring
    have h4 : (1 : ℝ) ≤ 1 / h ^ 2 := by
      rw [le_div_iff₀ h2]
      linarith
    have e : (9 : ℝ) / h ^ 2 = 1 / h ^ 2 + 8 / h ^ 2 := by ring
    unfold perW
    rw [e]
    exact add_le_add h4 h3
  have hS := hsum l (h * l) (perW (h * l)) hR (hcw l (h * l) hR) (9 / h ^ 2) ht
  rw [Finset.filter_true_of_mem fun k _ => hw k] at hS
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hlt : 1 + Real.log (9 / h ^ 2) ≤ (1 + Real.log 9) * (8 * u) := by
    have e : Real.log (9 / h ^ 2) = Real.log 9 + 2 * Real.log (1 / h) := by
      rw [Real.log_div (by norm_num) h2.ne', Real.log_pow, one_div, Real.log_inv]
      push_cast
      ring
    have h5 : (1 + Real.log 9) * (1 + Real.log (1 / h)) ≤ (1 + Real.log 9) * (8 * u) :=
      mul_le_mul_of_nonneg_left hs.log_le (by linarith)
    have h6 : Real.log (1 / h) ≤ Real.log 9 * Real.log (1 / h) := le_mul_of_one_le_left hlog h9
    rw [e]
    nlinarith
  refine hS.trans ?_
  calc Cs * (h * l) ^ 2 * (1 + Real.log (9 / h ^ 2))
      ≤ Cs * (h * l) ^ 2 * ((1 + Real.log 9) * (8 * u)) :=
        mul_le_mul_of_nonneg_left hlt (by positivity)
    _ = 8 * Cs * (1 + Real.log 9) * u * (h * l) ^ 2 := by ring

/-- `fieldLaw v` is the image of the standard product Gaussian under `g ↦ (√v_x g_x)`, the
coordinates of §22.1 [sub:restart-1]. -/
private lemma localForm_map {v : Site l → ℝ} (hv : ∀ x, 0 ≤ v x) :
    (stdGauss (Site l)).map (fun g x => Real.sqrt (v x) * g x) = fieldLaw v := by
  have hm : ∀ x, (gaussianReal 0 1).map (fun t => Real.sqrt (v x) * t) =
      gaussianReal 0 (v x).toNNReal := fun x => by
    have e : NNReal.mk (Real.sqrt (v x) ^ 2) (sq_nonneg _) * 1 = (v x).toNNReal := by
      rw [mul_one]
      refine NNReal.eq ?_
      rw [NNReal.coe_mk, Real.coe_toNNReal _ (hv x), Real.sq_sqrt (hv x)]
    rw [gaussianReal_map_const_mul, mul_zero, e]
  have : ∀ x, SigmaFinite ((gaussianReal 0 1).map (fun t => Real.sqrt (v x) * t)) := fun x => by
    rw [hm]
    infer_instance
  unfold stdGauss fieldLaw
  rw [Measure.pi_map_pi (fun x => (measurable_const_mul (Real.sqrt (v x))).aemeasurable)]
  simp only [hm]

/-- The moment of order `q ≥ 2` of the square of a linear Gaussian form, in the Minkowski step
before (22.2) [eq:G28]. -/
private lemma localForm_sq_moment {ι : Type*} [Fintype ι] (a : ι → ℝ) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun g : ι → ℝ => (∑ i, a i * g i) ^ 2) (ENNReal.ofReal (q / 2)) (stdGauss ι) ≤
      ENNReal.ofReal (4 * q * ∑ i, a i ^ 2) := by
  have hm : AEStronglyMeasurable (fun g : ι → ℝ => ∑ i, a i * g i) (stdGauss ι) :=
    (by fun_prop : Measurable fun g : ι → ℝ => ∑ i, a i * g i).aestronglyMeasurable
  have e : (fun g : ι → ℝ => (∑ i, a i * g i) ^ 2) =
      fun g => ‖∑ i, a i * g i‖ ^ (2 : ℝ) := by
    funext g
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have ep : ENNReal.ofReal (q / 2) * ENNReal.ofReal 2 = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by linarith), div_mul_cancel₀ q two_ne_zero]
  rw [e, eLpNorm_norm_rpow _ hm two_pos, ep]
  refine (ENNReal.rpow_le_rpow (gaussLinear_eLpNorm_le a (by linarith : (1 : ℝ) ≤ q))
    (by norm_num)).trans_eq ?_
  have e2 : (2 * Real.sqrt q * Real.sqrt (∑ i, a i ^ 2)) ^ 2 = 4 * q * ∑ i, a i ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    ring
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, e2]

/-- The tail of `Σ_p |Σ_i z_{pi} g_i|²` beyond `t ≥ 4e²q Σ|z_{pi}|²`, by Minkowski in `L^{q/2}` and
Markov; the Hilbert–Schmidt step of (22.2) [eq:G28]. -/
private lemma localForm_tail {ι P : Type*} [Fintype ι] [Fintype P] (z : P → ι → ℂ) {q t : ℝ}
    (hq : 2 ≤ q) (ht : 0 < t) (hσ : 4 * Real.exp 1 ^ 2 * q * (∑ p, ∑ i, ‖z p i‖ ^ 2) ≤ t) :
    stdGauss ι {g | t < ∑ p, ‖∑ i, z p i * (g i : ℂ)‖ ^ 2} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  set X : (ι → ℝ) → ℝ := fun g => ∑ p, ‖∑ i, z p i * (g i : ℂ)‖ ^ 2 with hX
  have hX0 : ∀ g, 0 ≤ X g := fun g => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal (q / 2) := ENNReal.one_le_ofReal.2 (by linarith)
  have hp0 : ENNReal.ofReal (q / 2) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hsplit : ∀ (p : P) (g : ι → ℝ), ‖∑ i, z p i * (g i : ℂ)‖ ^ 2 =
      (∑ i, (z p i).re * g i) ^ 2 + (∑ i, (z p i).im * g i) ^ 2 := fun p g => by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal, sq]
  have hnorm : ∀ (p : P), (∑ i, ‖z p i‖ ^ 2) =
      (∑ i, (z p i).re ^ 2) + ∑ i, (z p i).im ^ 2 := fun p => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hterm : ∀ p : P, eLpNorm (fun g : ι → ℝ => ‖∑ i, z p i * (g i : ℂ)‖ ^ 2)
      (ENNReal.ofReal (q / 2)) (stdGauss ι) ≤
        ENNReal.ofReal (4 * q * ∑ i, ‖z p i‖ ^ 2) := fun p => by
    have e : (fun g : ι → ℝ => ‖∑ i, z p i * (g i : ℂ)‖ ^ 2) =
        (fun g : ι → ℝ => (∑ i, (z p i).re * g i) ^ 2) +
          fun g : ι → ℝ => (∑ i, (z p i).im * g i) ^ 2 := funext fun g => hsplit p g
    rw [e]
    refine (eLpNorm_add_le hp1).trans ?_
    refine (add_le_add (localForm_sq_moment _ hq) (localForm_sq_moment _ hq)).trans_eq ?_
    have h1 : 0 ≤ ∑ i, (z p i).re ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, (z p i).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hq0 : 0 ≤ 4 * q := by linarith
    rw [← ENNReal.ofReal_add (mul_nonneg hq0 h1) (mul_nonneg hq0 h2), ← mul_add, hnorm p]
  have hsum : eLpNorm X (ENNReal.ofReal (q / 2)) (stdGauss ι) ≤
      ENNReal.ofReal (4 * q * ∑ p, ∑ i, ‖z p i‖ ^ 2) := by
    have e : X = ∑ p, fun g : ι → ℝ => ‖∑ i, z p i * (g i : ℂ)‖ ^ 2 := by
      funext g
      rw [Finset.sum_apply]
    rw [e, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun p _ => hterm p)
  have hM := mul_meas_ge_le_pow_eLpNorm' (stdGauss ι) (p := ENNReal.ofReal (q / 2)) hp0
    ENNReal.ofReal_ne_top (f := X) (ENNReal.ofReal t)
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q / 2)] at hM
  have hsub : {g | t < X g} ⊆ {g | ENNReal.ofReal t ≤ ‖X g‖ₑ} := fun g hg => by
    rw [Set.mem_ofPred_eq, Real.eNorm_of_nonneg (hX0 g)]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hg)
  have hlevel : 4 * q * (∑ p, ∑ i, ‖z p i‖ ^ 2) ≤ t * Real.exp (-2) := by
    have h2 : Real.exp 1 ^ 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    have h3 := mul_le_mul_of_nonneg_right hσ (Real.exp_pos (-2)).le
    refine le_of_eq_of_le ?_ h3
    linear_combination (-(4 * q * ∑ p, ∑ i, ‖z p i‖ ^ 2)) * h2
  have hpow : ENNReal.ofReal (t * Real.exp (-2)) ^ (q / 2) =
      ENNReal.ofReal t ^ (q / 2) * ENNReal.ofReal (Real.exp (-q)) := by
    rw [ENNReal.ofReal_mul ht.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos (-2)), ← Real.exp_mul]
    ring_nf
  have hchain : ENNReal.ofReal t ^ (q / 2) * stdGauss ι {g | t < X g} ≤
      ENNReal.ofReal t ^ (q / 2) * ENNReal.ofReal (Real.exp (-q)) := by
    refine (mul_le_mul_right (measure_mono hsub) _).trans (hM.trans ?_)
    rw [← hpow]
    exact ENNReal.rpow_le_rpow (hsum.trans (ENNReal.ofReal_le_ofReal hlevel)) (by linarith)
  have h0 : ENNReal.ofReal t ^ (q / 2) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne'
  have htop : ENNReal.ofReal t ^ (q / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_right h0 htop).1 hchain

/-- (22.2) [eq:G28] at the order `q` on any set `S`: if the variances on `S` sum to at most `V`, the
form norm exceeds `C√q·u√V` with probability at most `e^{−q}`. -/
theorem restart_form_tail : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ),
    RestartScale l u h E → ∀ (v : Site l → ℝ), (∀ x, 0 ≤ v x) → ∀ (S : Finset (Site l)) (V q : ℝ),
      ∑ x ∈ S, v x ≤ V → 2 ≤ q →
      fieldLaw v {Z | ¬ FormOn h S Z (C * Real.sqrt q * u * Real.sqrt V)} ≤
        ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨C₀, hC₀, hdual⟩ := localForm_sum_inv
  refine ⟨2 * Real.exp 1 * C₀, by positivity, fun l _ u h E hs v hv S V q hV hq => ?_⟩
  obtain ⟨hh, _⟩ := hs.mesh
  have hu : 0 < u := by linarith [hs.size]
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hw : ∀ k : Site l, 0 < perW (h * l) k := fun k => by
    have : 0 ≤ gridSymbol k / (h * l) ^ 2 := by
      unfold gridSymbol
      positivity
    unfold perW
    linarith
  set w : Site l → ℝ := perW (h * l) with hwdef
  set a : ℝ := 2 * Real.exp 1 * C₀ * Real.sqrt q * u * Real.sqrt V with ha
  have hS0 : 0 ≤ ∑ x ∈ S, v x := Finset.sum_nonneg fun x _ => hv x
  have hV0 : 0 ≤ V := hS0.trans hV
  have ha0 : 0 ≤ a := by positivity
  set c : Site l → ℝ := fun x => if x ∈ S then (h ^ 2)⁻¹ else 0 with hc
  -- the form on `S` is the form of the potential `h⁻² 1_S Z` with mass `h²`
  have hbad : {Z : Site l → ℝ | ¬ FormOn h S Z a} ⊆
      {Z | a ^ 2 < hsSq (annMat w fun x => c x * Z x)} := by
    intro Z hZ
    by_contra hnot
    refine hZ fun f g => ?_
    have hF := formLe_of_hsSq hh hw ha0 (le_of_not_gt hnot) f g
    have e : (h : ℂ) ^ 2 * ∑ x, star (f x) * ((c x * Z x : ℝ) : ℂ) * g x =
        ∑ x ∈ S, star (f x) * ((Z x : ℝ) : ℂ) * g x := by
      have hh2 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
      rw [Finset.mul_sum, ← Finset.univ_inter S, ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hc]
      split_ifs
      · push_cast
        field_simp
      · simp
    rw [e, hwdef, wForm_periodic hh f, wForm_periodic hh g] at hF
    exact hF
  -- the entries of the matrix of the potential `h⁻² 1_S (√v g)`
  set z : Site l → Site l → ℂ := fun n x =>
    ((l : ℂ) ^ 2)⁻¹ * star (Anderson2D.Fourier.phase l n x) *
      ((c x * Real.sqrt (v x) : ℝ) : ℂ) with hz
  set Z' : Site l × Site l → Site l → ℂ := fun p x =>
    z (p.1 - p.2) x / ((Real.sqrt (w p.1 * w p.2) : ℝ) : ℂ) with hZ'
  have hent : ∀ (g : Site l → ℝ) (n : Site l),
      gridHat (fun x => ((c x * (Real.sqrt (v x) * g x) : ℝ) : ℂ)) n =
        ∑ x, z n x * (g x : ℂ) := fun g n => by
    rw [gridHat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hz]
    push_cast
    ring
  have hX : ∀ g : Site l → ℝ, hsSq (annMat w fun x => c x * (Real.sqrt (v x) * g x)) =
      ∑ p : Site l × Site l, ‖∑ x, Z' p x * (g x : ℂ)‖ ^ 2 := fun g => by
    rw [hsSq]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have e : annMat w (fun x => c x * (Real.sqrt (v x) * g x)) k j =
        ∑ x, Z' (k, j) x * (g x : ℂ) := by
      simp only [annMat, Matrix.of_apply, hent, Finset.sum_div, hZ']
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
  -- the sum of the squared coefficients
  have hzn : ∀ n x : Site l, ‖z n x‖ ^ 2 =
      ((h * l) ^ 4)⁻¹ * (if x ∈ S then v x else 0) := fun n x => by
    have hp : ‖Anderson2D.Fourier.phase l n x‖ = 1 := by
      simp [Anderson2D.Fourier.phase, ZMod.stdAddChar_apply]
    simp only [hz, norm_mul, norm_star, norm_inv, norm_pow, Complex.norm_natCast, hp, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hv x), hc]
    split_ifs
    · field_simp
    · simp
  have hσ : ∑ p : Site l × Site l, ∑ x, ‖Z' p x‖ ^ 2 =
      (∑ k, (w k)⁻¹) ^ 2 * (((h * l) ^ 4)⁻¹ * ∑ x ∈ S, v x) := by
    have e : ∀ p : Site l × Site l, ∑ x, ‖Z' p x‖ ^ 2 =
        ((w p.1)⁻¹ * (w p.2)⁻¹) * (((h * l) ^ 4)⁻¹ * ∑ x ∈ S, v x) := fun p => by
      have hww : 0 ≤ w p.1 * w p.2 := mul_nonneg (hw _).le (hw _).le
      have e1 : ∀ x, ‖Z' p x‖ ^ 2 =
          ((w p.1)⁻¹ * (w p.2)⁻¹) * (((h * l) ^ 4)⁻¹ * (if x ∈ S then v x else 0)) := fun x => by
        simp only [hZ']
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt hww, hzn, div_eq_inv_mul, mul_inv]
      rw [Finset.sum_congr rfl fun x _ => e1 x, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_mul, sq, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
  have hσle : ∑ p : Site l × Site l, ∑ x, ‖Z' p x‖ ^ 2 ≤ (C₀ * u) ^ 2 * ∑ x ∈ S, v x := by
    have hG0 : 0 ≤ ∑ k, (w k)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.2 (hw k)).le
    have hG : ∑ k, (w k)⁻¹ ≤ C₀ * u * (h * l) ^ 2 := hdual l u h E hs
    have hR : (0 : ℝ) < h * l := mul_pos hh hl
    rw [hσ]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hG 2)
      (mul_nonneg (by positivity) hS0)).trans_eq ?_
    field_simp
  have hmeas : Measurable fun Z : Site l → ℝ => hsSq (annMat w fun x => c x * Z x) := by
    unfold hsSq annMat gridHat
    simp only [Matrix.of_apply]
    fun_prop
  have hT : Measurable fun (g : Site l → ℝ) x => Real.sqrt (v x) * g x := by fun_prop
  have hset : MeasurableSet {Z : Site l → ℝ | a ^ 2 < hsSq (annMat w fun x => c x * Z x)} :=
    measurableSet_lt measurable_const hmeas
  refine (measure_mono hbad).trans ?_
  rw [← localForm_map hv, Measure.map_apply hT hset]
  have hpre : (fun (g : Site l → ℝ) x => Real.sqrt (v x) * g x) ⁻¹'
      {Z | a ^ 2 < hsSq (annMat w fun x => c x * Z x)} =
      {g | a ^ 2 < ∑ p : Site l × Site l, ‖∑ x, Z' p x * (g x : ℂ)‖ ^ 2} := by
    ext g
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hX g]
  rw [hpre]
  rcases hV0.eq_or_lt with hV1 | hV1
  · -- `V = 0`: every coefficient vanishes and the set is empty
    have hS1 : ∑ x ∈ S, v x = 0 := le_antisymm (hV.trans hV1.symm.le) hS0
    have h0 : ∑ p : Site l × Site l, ∑ x, ‖Z' p x‖ ^ 2 = 0 := by
      rw [hσ, hS1, mul_zero, mul_zero]
    have hz0 : ∀ p x, Z' p x = 0 := fun p x => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        Finset.sum_nonneg fun x _ => sq_nonneg ‖Z' p x‖).1 h0 p (Finset.mem_univ p)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖Z' p x‖).1 h1 x
        (Finset.mem_univ x)
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    have hempty : {g : Site l → ℝ |
        a ^ 2 < ∑ p : Site l × Site l, ‖∑ x, Z' p x * (g x : ℂ)‖ ^ 2} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun g hg => ?_
      have h1 : ∑ p : Site l × Site l, ‖∑ x, Z' p x * (g x : ℂ)‖ ^ 2 = 0 := by
        simp [hz0]
      rw [Set.mem_ofPred_eq, h1] at hg
      exact absurd hg (not_lt.2 (sq_nonneg a))
    rw [hempty, measure_empty]
    exact zero_le
  · have hq0 : 0 < q := by linarith
    have hapos : 0 < a := by
      have h1 := Real.sqrt_pos.2 hq0
      have h2 := Real.sqrt_pos.2 hV1
      positivity
    refine localForm_tail Z' hq (pow_pos hapos 2) ?_
    have ha2 : a ^ 2 = 4 * Real.exp 1 ^ 2 * q * ((C₀ * u) ^ 2 * V) := by
      rw [ha, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt hV0]
      ring
    rw [ha2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hσle.trans (mul_le_mul_of_nonneg_left hV (sq_nonneg _))

/-- The original field satisfies the packing bound with `δ = 0`, before (22.2) [eq:G28]. -/
theorem packVar_native {l : ℕ} [NeZero l] {h u Cv v : ℝ} (hh : 0 < h) (hu : 0 < u) (hv : 0 ≤ v)
    (hvC : v ≤ Cv * h ^ 2 / u) : PackVar h u 0 Cv (fun _ : Site l => v) := by
  intro x m₁ m₂ _ _ _ _
  have hCv : 0 ≤ Cv := by
    have h1 := hv.trans hvC
    rw [mul_div_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hcard : ((latBox x m₁ m₂).card : ℝ) ≤ max (m₁ : ℝ) m₂ ^ 2 := by
    have h1 : (latBox x m₁ m₂).card ≤ m₁ * m₂ := by
      unfold latBox
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have h2 : ((latBox x m₁ m₂).card : ℝ) ≤ m₁ * m₂ := by exact_mod_cast h1
    refine h2.trans ?_
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _)
      (le_max_of_le_left (Nat.cast_nonneg _))
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul hcard hvC hv (sq_nonneg _)).trans_eq ?_
  ring

/-- An interval of `m` sites meets at most `m/d + 2` arcs of a partition whose arcs have at least
`d` sites, for the representatives in a rectangle before (22.2) [eq:G28]. -/
private lemma localForm_arc_count {k m : ℕ} (cz : ZMod l → Fin k) {d : ℝ} (hd : 0 < d)
    (harc : ∀ i, ∃ a : ZMod l, ∃ len : ℕ, d ≤ len ∧ ∀ t, cz t = i ↔ (t - a).val < len)
    (x : ZMod l) :
    (((Finset.range m).image fun j : ℕ => cz (x + j)).card : ℝ) ≤ m / d + 2 := by
  choose a len hlen hmem using harc
  set I := (Finset.range m).image fun j : ℕ => cz (x + j) with hI
  have hself : ∀ i, cz (a i) = i := fun i => by
    have h0 : (0 : ℝ) < len i := hd.trans_le (hlen i)
    refine (hmem i (a i)).2 ?_
    rw [sub_self, ZMod.val_zero]
    exact_mod_cast h0
  -- every arc of `I` other than the one of `x` starts inside the interval
  have hstart : ∀ i ∈ I.erase (cz x), ∃ j : ℕ, j < m ∧ a i = x + j := by
    intro i hi
    obtain ⟨hne, hiI⟩ := Finset.mem_erase.1 hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hiI
    rw [Finset.mem_range] at hj
    have h1 := (hmem i _).1 hji
    set r := (x + (j : ZMod l) - a i).val with hr
    have hr' : (r : ZMod l) = x + j - a i := by rw [hr, ZMod.natCast_zmod_val]
    rcases le_or_gt r j with h2 | h2
    · refine ⟨j - r, by omega, ?_⟩
      rw [Nat.cast_sub h2, hr']
      ring
    · refine absurd ((hmem i x).2 ?_) (Ne.symm hne)
      have h3 : x - a i = ((r - j : ℕ) : ZMod l) := by
        rw [Nat.cast_sub h2.le, hr']
        ring
      have h4 : r < l := ZMod.val_lt _
      rw [h3, ZMod.val_natCast_of_lt (by omega)]
      omega
  choose! off hoff hoffa using hstart
  have hsep : ∀ i ∈ I.erase (cz x), ∀ i' ∈ I.erase (cz x), i ≠ i' → off i ≤ off i' →
      (off i : ℝ) + d ≤ off i' := by
    intro i hi i' hi' hne hle
    have h1 : a i' - a i = ((off i' - off i : ℕ) : ZMod l) := by
      rw [hoffa i hi, hoffa i' hi', Nat.cast_sub hle]
      ring
    have h2 : ¬ (a i' - a i).val < len i := fun hc =>
      hne (((hmem i (a i')).2 hc).symm.trans (hself i'))
    have h3 : (a i' - a i).val ≤ off i' - off i := by
      rw [h1, ZMod.val_natCast]
      exact Nat.mod_le _ _
    have h4 : len i + off i ≤ off i' := by omega
    have h5 : (len i : ℝ) + off i ≤ off i' := by exact_mod_cast h4
    linarith [hlen i]
  have hcount : (I.erase (cz x)).card ≤ ⌊(m : ℝ) / d⌋₊ + 1 := by
    have hmaps : ∀ i ∈ I.erase (cz x), ⌊(off i : ℝ) / d⌋₊ ∈ Finset.range (⌊(m : ℝ) / d⌋₊ + 1) := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hd.le)
      exact_mod_cast (hoff i hi).le
    have hfar : ∀ s t : ℕ, (s : ℝ) + d ≤ t → ⌊(s : ℝ) / d⌋₊ < ⌊(t : ℝ) / d⌋₊ := by
      intro s t hst
      have h1 : (s : ℝ) / d + 1 ≤ (t : ℝ) / d := by
        rw [div_add_one hd.ne']
        exact div_le_div_of_nonneg_right hst hd.le
      have h2 := Nat.floor_le_floor h1
      rw [Nat.floor_add_one (by positivity)] at h2
      omega
    have hinj : Set.InjOn (fun i => ⌊(off i : ℝ) / d⌋₊) (I.erase (cz x)) := by
      intro i hi i' hi' he
      by_contra hne
      rcases le_total (off i) (off i') with hle | hle
      · exact (hfar _ _ (hsep i hi i' hi' hne hle)).ne he
      · exact (hfar _ _ (hsep i' hi' i hi (Ne.symm hne) hle)).ne he.symm
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range _)
  have h1 : I.card ≤ ⌊(m : ℝ) / d⌋₊ + 2 := by
    have := Finset.card_le_card_sdiff_add_card (s := I) (t := {cz x})
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_singleton] at this
    omega
  have h2 : (I.card : ℝ) ≤ (⌊(m : ℝ) / d⌋₊ : ℝ) + 2 := by exact_mod_cast h1
  have h3 : (⌊(m : ℝ) / d⌋₊ : ℝ) ≤ m / d := Nat.floor_le (by positivity)
  linarith

omit [NeZero l] in
/-- The arcs of a partition with sides within one step of `n` have at least `n/2` sites, §22.1
[sub:restart-1]. -/
private lemma localForm_arc_half {k : ℕ} {cz : ZMod l → Fin k} {n : ℝ} (hn : 1 ≤ n)
    (hnl : n ≤ l) (h : ArcComparable cz (1 - 1 / n) (1 + 1 / n) n) (i : Fin k) :
    ∃ a : ZMod l, ∃ len : ℕ, n / 2 ≤ len ∧ ∀ t, cz t = i ↔ (t - a).val < len := by
  obtain ⟨a, len, hpos, _, hmem, hlow, _⟩ := h i
  refine ⟨a, len, ?_, hmem⟩
  have h1 : (1 : ℝ) ≤ len := by exact_mod_cast hpos
  rcases hlow with h2 | h2
  · have h3 : (1 - 1 / n) * n = n - 1 := by
      rw [sub_mul, one_mul, one_div_mul_cancel (by linarith : n ≠ 0)]
    linarith
  · rw [h2]
    linarith

/-- A rectangle of `m₁ × m₂` sites holds at most `4(max(m₁,m₂)/n + 1)²` representatives, before
(22.2) [eq:G28]. -/
private lemma localForm_rep_count {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (x : Site l) (m₁ m₂ : ℕ) :
    (((latBox x m₁ m₂).filter fun y => o y = y).card : ℝ) ≤
      4 * (max (m₁ : ℝ) m₂ / n + 1) ^ 2 := by
  have hn : 0 < n := by linarith [hs.side.1]
  have hinj : ((latBox x m₁ m₂).filter fun y => o y = y).card ≤
      ((latBox x m₁ m₂).image cg.cell).card := by
    refine Finset.card_le_card_of_injOn cg.cell
      (fun y hy => Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).1) ?_
    intro y hy y' hy' he
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).2
    exact h1.symm.trans ((hs.rep_const y y' he).trans h2)
  have hsub : (latBox x m₁ m₂).image cg.cell ⊆
      ((Finset.range m₁).image fun j : ℕ => cg.cx (x.1 + j)) ×ˢ
        ((Finset.range m₂).image fun j : ℕ => cg.cy (x.2 + j)) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    unfold latBox at hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product] at hj
    exact Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨j.1, hj.1, rfl⟩, Finset.mem_image.2 ⟨j.2, hj.2, rfl⟩⟩
  have hcard := hinj.trans (Finset.card_le_card hsub)
  rw [Finset.card_product] at hcard
  have h1 := localForm_arc_count (m := m₁) cg.cx (half_pos hn)
    (localForm_arc_half hs.side.1 hs.side.2 hs.cells.1) x.1
  have h2 := localForm_arc_count (m := m₂) cg.cy (half_pos hn)
    (localForm_arc_half hs.side.1 hs.side.2 hs.cells.2) x.2
  have hm : ∀ m : ℝ, m ≤ max (m₁ : ℝ) m₂ → m / (n / 2) + 2 ≤ 2 * (max (m₁ : ℝ) m₂ / n + 1) := by
    intro m hm
    have h3 : m / (n / 2) = 2 * (m / n) := by
      field_simp
    have h4 : m / n ≤ max (m₁ : ℝ) m₂ / n := div_le_div_of_nonneg_right hm hn.le
    linarith
  have h5 := h1.trans (hm _ (le_max_left _ _))
  have h6 := h2.trans (hm _ (le_max_right _ _))
  refine (Nat.cast_le.2 hcard).trans ?_
  rw [Nat.cast_mul]
  have h7 : (0 : ℝ) ≤ max (m₁ : ℝ) m₂ := le_max_of_le_left (Nat.cast_nonneg _)
  refine (mul_le_mul h5 h6 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- The grouped field and every interpolated field satisfy the packing bound with `δ = hn`, before
(22.2) [eq:G28]. -/
theorem packVar_mix : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h u Cv v n τ : ℝ) (cg : CellGrid l)
    (o : Site l → Site l), 0 < h → 0 < u → 0 ≤ v → v ≤ Cv * h ^ 2 / u → CellSampling cg o n →
    0 ≤ τ → τ ≤ 1 →
      (∀ x, 0 ≤ mixVar o n v τ x) ∧ PackVar h u (h * n) (C * Cv) (mixVar o n v τ) := by
  refine ⟨4, by norm_num, fun l _ h u Cv v n τ cg o hh hu hv hvC hs hτ0 hτ1 =>
    ⟨fun x => ?_, fun x m₁ m₂ h1 h2 _ _ => ?_⟩⟩
  · have hg : 0 ≤ groupVar o n v x := by
      unfold groupVar
      split_ifs
      · exact mul_nonneg (sq_nonneg _) hv
      · exact le_rfl
    exact add_nonneg (mul_nonneg (by linarith) hg) (mul_nonneg hτ0 hv)
  have hn : 0 < n := by linarith [hs.side.1]
  have hCv : 0 ≤ Cv := by
    have h3 := hv.trans hvC
    rw [mul_div_assoc] at h3
    exact nonneg_of_mul_nonneg_left h3 (by positivity)
  set M : ℝ := max (m₁ : ℝ) m₂ with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (Nat.cast_nonneg _)
  set X : ℝ := Cv * (h * M + h * n) ^ 2 / u with hX
  have hgroup : ∑ y ∈ latBox x m₁ m₂, groupVar o n v y ≤ 4 * X := by
    have e : ∑ y ∈ latBox x m₁ m₂, groupVar o n v y =
        (((latBox x m₁ m₂).filter fun y => o y = y).card : ℝ) * (n ^ 2 * v) := by
      unfold groupVar
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [e]
    refine (mul_le_mul_of_nonneg_right (localForm_rep_count hs x m₁ m₂)
      (mul_nonneg (sq_nonneg _) hv)).trans ?_
    have e2 : 4 * (M / n + 1) ^ 2 * (n ^ 2 * v) = 4 * (M + n) ^ 2 * v := by
      field_simp
    rw [← hM, e2]
    refine (mul_le_mul_of_nonneg_left hvC (by positivity)).trans_eq ?_
    rw [hX]
    ring
  have horig : ∑ _y ∈ latBox x m₁ m₂, v ≤ 4 * X := by
    have h3 := packVar_native (l := l) hh hu hv hvC x m₁ m₂ h1 h2 ‹_› ‹_›
    refine h3.trans ?_
    rw [add_zero, ← hM]
    have h4 : Cv * (h * M) ^ 2 / u ≤ X := by
      have h5 : h * M ≤ h * M + h * n := le_add_of_nonneg_right (mul_nonneg hh.le hn.le)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hh.le hM0) h5 2) hCv) hu.le
    have h6 : 0 ≤ X := div_nonneg (mul_nonneg hCv (sq_nonneg _)) hu.le
    linarith
  have esum : ∑ y ∈ latBox x m₁ m₂, mixVar o n v τ y =
      (1 - τ) * (∑ y ∈ latBox x m₁ m₂, groupVar o n v y) +
        τ * ∑ _y ∈ latBox x m₁ m₂, v := by
    unfold mixVar
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have efin : 4 * Cv * (h * M + h * n) ^ 2 / u = (1 - τ) * (4 * X) + τ * (4 * X) := by
    rw [hX]
    ring
  rw [esum, efin]
  exact add_le_add (mul_le_mul_of_nonneg_left hgroup (by linarith))
    (mul_le_mul_of_nonneg_left horig hτ0)

/-- (22.2) [eq:G28] on one rectangle: the form norm exceeds `C√q·√u(r₀ + δ)` with probability at
most `e^{−q}`; `q = D₁u` gives the bound `C_{D₁}u(r₀ + δ)`. -/
theorem restart_form_box (Cv : ℝ) (hCv : 0 < Cv) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (u h E δ q : ℝ) (v : Site l → ℝ), RestartScale l u h E → 0 ≤ δ → (∀ x, 0 ≤ v x) →
    PackVar h u δ Cv v → 2 ≤ q → ∀ (x : Site l) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ l → m₂ ≤ l →
      fieldLaw v {Z | ¬ FormOn h (latBox x m₁ m₂) Z
        (C * Real.sqrt q * Real.sqrt u * (h * max (m₁ : ℝ) m₂ + δ))} ≤
        ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨C, hC, H⟩ := restart_form_tail
  refine ⟨C * Real.sqrt Cv, mul_pos hC (Real.sqrt_pos.2 hCv),
    fun l _ u h E δ q v hs hδ hv hP hq x m₁ m₂ h1 h2 hl1 hl2 => ?_⟩
  have hu : 0 < u := by linarith [hs.size]
  set r : ℝ := h * max (m₁ : ℝ) m₂ + δ with hr
  have hr0 : 0 ≤ r :=
    add_nonneg (mul_nonneg hs.mesh.1.le (le_max_of_le_left (Nat.cast_nonneg _))) hδ
  have key := H l u h E hs v hv (latBox x m₁ m₂) (Cv * r ^ 2 / u) q
    (hP x m₁ m₂ h1 h2 hl1 hl2) hq
  have e : C * Real.sqrt q * u * Real.sqrt (Cv * r ^ 2 / u) =
      C * Real.sqrt Cv * Real.sqrt q * Real.sqrt u * r := by
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
    have e1 : u / Real.sqrt u = Real.sqrt u := Real.div_sqrt
    calc C * Real.sqrt q * u * Real.sqrt (Cv * r ^ 2 / u)
        = C * Real.sqrt q * u * (Real.sqrt Cv * r / Real.sqrt u) := by
          rw [Real.sqrt_div (mul_nonneg hCv.le (sq_nonneg _)), Real.sqrt_mul hCv.le,
            Real.sqrt_sq hr0]
      _ = C * Real.sqrt Cv * Real.sqrt q * (u / Real.sqrt u) * r := by ring
      _ = C * Real.sqrt Cv * Real.sqrt q * Real.sqrt u * r := by rw [e1]
  rwa [e] at key

end AndersonEdge
