module

public import AndersonEdge.Form.Fields
public import AndersonEdge.Form.Identity
public import AndersonEdge.Form.Sobolev
public import AndersonEdge.Mesh.Cells

/-!
# The conjugated form with the mass `r²`

The field `Y`, the counterterm `d_N(r)`, the centred quadratic form `Z`, the exact form
(8.3) [disp:proxy:3] and the pathwise bounds that are polynomial in the Hölder seminorm of `Y`.
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- `Y = r(r² + L_N)⁻¹ ξ` with `ξ = N V`, §8.2 [ss:proxy:2]. -/
def massField (r : ℝ) (V : Site N → ℝ) : Site N → ℝ :=
  gridMult (fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) V

variable (N) in
/-- `d_N(r) = Σ_k ρ(k) / (r² + ρ(k))²`, §8.2 [ss:proxy:2]. -/
def massCounter (r : ℝ) : ℝ := ∑ k : Site N, gridSymbol k / (r ^ 2 + gridSymbol k) ^ 2

variable (N) in
/-- `d = c_h - d_N(r)` at `r = N h`, §8.2 [ss:proxy:2]. -/
def meshOffset (h : ℝ) : ℝ := edgeShift h - massCounter N (N * h)

/-- `Z = Q - d_N(r)`, §8.2 [ss:proxy:2]. -/
def meshZ (r : ℝ) (V : Site N → ℝ) (x : Site N) : ℝ :=
  (r ^ 2)⁻¹ * gridQuad (massField r V) x - massCounter N r

/-- The Taylor term `𝓔` of (8.3) [disp:proxy:3]. -/
def meshRem (r : ℝ) (V : Site N → ℝ) (x : Site N) : ℝ := (r ^ 2)⁻¹ * gridRem (massField r V) x

/-- `a_N(v, w) = ⟨e^Y v, K_N e^Y w⟩` for the probability measure `m_N`, the left side of
(8.3) [disp:proxy:3]. -/
def meshForm (h u : ℝ) (V : Site N → ℝ) (v w : Site N → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (massField (N * h) V x) : ℂ) * v x) *
    (meshK h u V).mulVec (fun y => (Real.exp (massField (N * h) V y) : ℂ) * w y) x

/-- The supremum norm on the grid. -/
def gridSup (f : Site N → ℝ) : ℝ := ⨆ x, |f x|

/-- The multiplier `N(e^{2πi k·e/N} - 1) / (r² + ρ(k))` of the directed gradient of `Y / r` along
the step `e`, before (8.7) [disp:proxy:7]. -/
def gradSymbol (r : ℝ) (e k : Site N) : ℂ :=
  N * (phase N k e - 1) * ((r ^ 2 + gridSymbol k : ℝ) : ℂ)⁻¹

/-! ### Characters and the symbol of `L_N` -/

omit [NeZero N] in
/-- The symbol `ρ` is nonnegative, §3.1 [ext:2.1]. -/
private lemma gauge_symbol_nonneg (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- A character is symmetric in the frequency and the site, §3.1 [ext:2.1]. -/
private lemma gauge_phase_comm (k x : Site N) : phase N k x = phase N x k := by
  simp only [phase, mul_comm]

/-- A character is multiplicative in the site, §3.1 [ext:2.1]. -/
private lemma gauge_phase_add (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site, §3.1 [ext:2.1]. -/
private lemma gauge_phase_star (k x : Site N) : star (phase N k x) = phase N k (-x) := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

/-- Reflecting the frequency conjugates a character, §3.1 [ext:2.1]. -/
private lemma gauge_phase_neg_freq (k x : Site N) :
    phase N (-k) x = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul, AddChar.map_neg_eq_conj]

/-- The squared distance of a character of `ℤ/N` from one, §3.1 [ext:2.1]. -/
private lemma gauge_norm_sub_one (j : ZMod N) :
    ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
  ring

/-- `ρ(k)` through the characters at the two unit steps, §3.1 [ext:2.1]. -/
private lemma gauge_symbol_eq_norm (k : Site N) :
    gridSymbol k = (N : ℝ) ^ 2 * (‖phase N k (1, 0) - 1‖ ^ 2 + ‖phase N k (0, 1) - 1‖ ^ 2) := by
  have h1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [phase]
  have h2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [phase]
  rw [h1, h2, gauge_norm_sub_one, gauge_norm_sub_one, gridSymbol]
  ring

/-- A reflected step has the same distance from one, §3.1 [ext:2.1]. -/
private lemma gauge_norm_step_neg (k e : Site N) :
    ‖phase N k (-e) - 1‖ = ‖phase N k e - 1‖ := by
  have h : phase N k (-e) - 1 = (starRingEnd ℂ) (phase N k e - 1) := by
    rw [map_sub, map_one, starRingEnd_apply, gauge_phase_star]
  rw [h, RCLike.norm_conj]

/-- The symbol `ρ` is even, §3.1 [ext:2.1]. -/
private lemma gauge_symbol_neg (k : Site N) : gridSymbol (-k) = gridSymbol k := by
  have h : ∀ e : Site N, ‖phase N (-k) e - 1‖ = ‖phase N k e - 1‖ := fun e => by
    have h1 : phase N (-k) e - 1 = (starRingEnd ℂ) (phase N k e - 1) := by
      rw [map_sub, map_one, gauge_phase_neg_freq]
    rw [h1, RCLike.norm_conj]
  rw [gauge_symbol_eq_norm, gauge_symbol_eq_norm, h, h]

/-- One directed step costs at most the symbol: `|N(e_k(e) - 1)|² ≤ ρ(k)`, before
(8.7) [disp:proxy:7]. -/
private lemma gauge_step_le (k : Site N) {e : Site N}
    (he : e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1)) :
    ((N : ℝ) * ‖phase N k e - 1‖) ^ 2 ≤ gridSymbol k := by
  have h1 : 0 ≤ (N : ℝ) ^ 2 * ‖phase N k (1, 0) - 1‖ ^ 2 := by positivity
  have h2 : 0 ≤ (N : ℝ) ^ 2 * ‖phase N k (0, 1) - 1‖ ^ 2 := by positivity
  rw [mul_pow, gauge_symbol_eq_norm k, mul_add]
  rcases he with h | h | h | h <;> rw [h]
  · exact le_add_of_nonneg_right h2
  · rw [gauge_norm_step_neg]
    exact le_add_of_nonneg_right h2
  · exact le_add_of_nonneg_left h1
  · rw [gauge_norm_step_neg]
    exact le_add_of_nonneg_left h1

/-- A character is an eigenfunction of `L_N` with eigenvalue `ρ(k)`, §3.1 [ext:2.1]. -/
private lemma gauge_lap_phase (k x : Site N) :
    gridLap (phase N k) x = (gridSymbol k : ℂ) * phase N k x := by
  have hunit : ∀ u : Site N, phase N k u + phase N k (-u) =
      2 - ((‖phase N k u - 1‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have h0 : phase N k u * phase N k (-u) = 1 := by
      rw [← gauge_phase_add, add_neg_cancel]
      simp [phase]
    have hs : (starRingEnd ℂ) (phase N k u) = phase N k (-u) := by
      rw [starRingEnd_apply, gauge_phase_star]
    push_cast
    rw [← Complex.mul_conj', map_sub, map_one, hs]
    linear_combination h0
  have h1 := hunit (1, 0)
  have h2 := hunit (0, 1)
  rw [gauge_symbol_eq_norm]
  simp only [gridLap, nbrSum, sub_eq_add_neg x, gauge_phase_add, Complex.real_smul]
  push_cast at h1 h2 ⊢
  linear_combination (-((N : ℂ) ^ 2 * phase N k x)) * h1 -
    ((N : ℂ) ^ 2 * phase N k x) * h2

/-- `L_N` acts on the field with multiplier `a` as the multiplier `ρ a`, §8.2 [ss:proxy:2]. -/
private lemma gauge_lap_mult (a : Site N → ℂ) (V : Site N → ℝ) (x : Site N) :
    gridLap (gridMult a V) x = gridMult (fun k => (gridSymbol k : ℂ) * a k) V x := by
  set c : Site N → ℂ := fun k => a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k with hc
  have hfield : gridMult a V = fun y => (∑ k, c k * phase N k y).re := rfl
  have hre : ∀ F : Site N → ℂ, gridLap (fun y => (F y).re) x = (gridLap F x).re := by
    intro F
    simp only [gridLap, nbrSum, Complex.smul_re, Complex.add_re, Complex.sub_re]
  have hsum : gridLap (fun y => ∑ k, c k * phase N k y) x =
      ∑ k, c k * ((gridSymbol k : ℂ) * phase N k x) := by
    simp only [← gauge_lap_phase, gridLap, nbrSum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.real_smul]
    ring
  rw [hfield, hre, hsum, gridMult]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc]
  ring

/-! ### The second moment of a field -/

/-- Parseval for the characters in the normalization of the noise `ξ = N V`, §8.2
[ss:proxy:2]. -/
private lemma gauge_parseval (g : Site N → ℂ) :
    ∑ y : Site N, ‖(N : ℂ)⁻¹ * ∑ k, g k * phase N k (-y)‖ ^ 2 = ∑ k, ‖g k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ y : Site N, ‖(N : ℂ)⁻¹ * ∑ k, g k * phase N k (-y)‖ ^ 2 =
      (N : ℝ) ^ 2 * ‖gridHat g y‖ ^ 2 := by
    intro y
    have h1 : ∑ k, g k * phase N k (-y) = ∑ k, star (phase N y k) * g k :=
      Finset.sum_congr rfl fun k _ => by
        rw [gauge_phase_comm y k, gauge_phase_star, mul_comm]
    rw [h1, gridHat, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast]
    field_simp
  rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.mul_sum, gridHat_parseval, gridMass,
    mul_inv_cancel_left₀ (pow_ne_zero 2 hN)]

/-- The second moment of a linear form in the noise, §8.2 [ss:proxy:2]. -/
private lemma gauge_linear_sq (d : Site N → ℝ) :
    Integrable (fun V => (∑ y, d y * V y) ^ 2) (noiseLaw N) ∧
      ∫ V, (∑ y, d y * V y) ^ 2 ∂noiseLaw N = ∑ y, d y ^ 2 := by
  have hmem : MemLp (fun V => ∑ y, d y * V y) 2 (noiseLaw N) := by
    refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (d y)
    exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
  refine ⟨hmem.integrable_sq, ?_⟩
  have hX : ∀ y : Site N, MemLp (fun t : ℝ => d y * t) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (d y)
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) hX
  have hmean : ∫ V, (∑ y, d y * V y) ∂noiseLaw N = 0 := by
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun y _ => ?_
      have h0 : ∫ V, V y ∂noiseLaw N = 0 :=
        (integral_comp_eval (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (i := y)
          aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
      rw [integral_const_mul, h0, mul_zero]
    · intro y _
      refine Integrable.const_mul ?_ (d y)
      exact ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
        ).integrable one_le_two
  rw [← ProbabilityTheory.variance_of_integral_eq_zero
    hmem.aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : Site N → ℝ => ∑ y, d y * V y) = ∑ y, fun V : Site N → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- The mean square of a field with a Hermitian multiplier is the square sum of the multiplier,
§8.2 [ss:proxy:2]. -/
private lemma gauge_mult_sq (a : Site N → ℂ) (ha : ∀ q, (starRingEnd ℂ) (a (-q)) = a q)
    (x : Site N) :
    Integrable (fun V => gridMult a V x ^ 2) (noiseLaw N) ∧
      ∫ V, gridMult a V x ^ 2 ∂noiseLaw N = ∑ q, ‖a q‖ ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set w : Site N → ℂ := fun y => (N : ℂ)⁻¹ * ∑ q, a q * phase N q x * phase N q (-y) with hw
  have hlin : ∀ V, gridMult a V x = ∑ y, (w y).re * V y := by
    intro V
    have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
        ∑ y, w y * (V y : ℂ) := by
      have h1 : ∀ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
          ∑ y, (N : ℂ)⁻¹ * (a k * phase N k x * phase N k (-y)) * (V y : ℂ) := by
        intro k
        simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [gauge_phase_star]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
      simp only [hw, Finset.mul_sum, Finset.sum_mul]
    rw [gridMult, h, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]
  have hreal : ∀ y, (starRingEnd ℂ) (w y) = w y := by
    intro y
    simp only [hw, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_
    simp only [Equiv.neg_apply, gauge_phase_neg_freq]
    rw [← ha (-q), neg_neg]
  have hsq : ∑ y, (w y).re ^ 2 = ∑ q, ‖a q‖ ^ 2 := by
    have h : ∀ y, (w y).re ^ 2 = ‖w y‖ ^ 2 := by
      intro y
      conv_rhs => rw [← Complex.conj_eq_iff_re.mp (hreal y)]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun y _ => h y]
    refine (gauge_parseval fun q => a q * phase N q x).trans
      (Finset.sum_congr rfl fun q _ => ?_)
    have h1 : ‖phase N q x‖ = 1 := by
      simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    rw [norm_mul, h1, mul_one]
  simp only [hlin]
  exact ⟨(gauge_linear_sq _).1, (gauge_linear_sq _).2.trans hsq⟩

/-! ### The exact form -/

/-- `L_N Y = r²(ξ/r - Y)`, §8.2 [ss:proxy:2]. -/
theorem gridLap_massField {r : ℝ} (hr : 0 < r) (V : Site N → ℝ) (x : Site N) :
    gridLap (massField r V) x = r ^ 2 * (N * V x / r - massField r V x) := by
  have hmul : ∀ k : Site N, (gridSymbol k : ℂ) * ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) =
      (r : ℂ) - ((r ^ 2 : ℝ) : ℂ) * ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) := by
    intro k
    have hρ := gauge_symbol_nonneg k
    have h : r ^ 2 + gridSymbol k ≠ 0 := by positivity
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hsplit : gridMult (fun k => (r : ℂ) - ((r ^ 2 : ℝ) : ℂ) *
        ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) V x =
      r * (N * V x) - r ^ 2 * massField r V x := by
    set ξ : Site N → ℂ := fun y => ((N * V y : ℝ) : ℂ) with hξ
    have h : ∀ k : Site N, ((r : ℂ) - ((r ^ 2 : ℝ) : ℂ) *
          ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) * gridHat ξ k * phase N k x =
        (r : ℂ) * (gridHat ξ k * phase N k x) - ((r ^ 2 : ℝ) : ℂ) *
          (((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * gridHat ξ k * phase N k x) :=
      fun k => by ring
    simp only [massField, gridMult, ← hξ, h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, gridHat_inversion,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hξ]
    simp only [Complex.ofReal_re]
  calc gridLap (massField r V) x
      = r * (N * V x) - r ^ 2 * massField r V x := by
        rw [← hsplit, massField, gauge_lap_mult]
        simp only [hmul]
    _ = r ^ 2 * (N * V x / r - massField r V x) := by
        have hr' : r ≠ 0 := hr.ne'
        field_simp

/-- The neighbour matrix applied to a function is the sum over the four neighbours, §8.1
[ss:proxy:1]. -/
private lemma gauge_hopping_mulVec (f : Site N → ℂ) (x : Site N) :
    (hopping N).mulVec f x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `K_N = r⁻²(L_N + r²(c_h - u) - r² ξ/r)` at `r = N h`, §8.2 [ss:proxy:2]. -/
private lemma gauge_meshK_mulVec {h : ℝ} (hh : 0 < h) (u : ℝ) (V : Site N → ℝ) (f : Site N → ℂ)
    (x : Site N) :
    (meshK h u V).mulVec f x = (((((N : ℝ) * h) ^ 2)⁻¹ : ℝ) : ℂ) *
      (gridLap f x + (((((N : ℝ) * h) ^ 2 * (edgeShift h - u) -
        (N * h) ^ 2 * (N * V x / (N * h))) : ℝ) : ℂ) * f x) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hc : edgeShift h = Real.log (1 / h) / (2 * Real.pi) := by
    unfold edgeShift invDisorder
    rw [Real.log_inv, Real.log_pow, one_div h, Real.log_inv]
    push_cast
    ring
  rw [(meshK_eq hh u V).1, ← hc]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec_diagonal,
    gauge_hopping_mulVec, smul_eq_mul]
  simp only [gridLap, nbrSum, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- (8.3) [disp:proxy:3], for every mesh, every real `u` and all complex tests. The first term is
`Σ_j ⟨D_j v, A_j D_j w⟩` with `A_j = r⁻² e^{Y + τ_j Y}`. -/
theorem meshForm_eq {h : ℝ} (hh : 0 < h) (u : ℝ) (V : Site N → ℝ) (v w : Site N → ℂ) :
    meshForm h u V v w =
      ((((N * h) ^ 2)⁻¹ : ℝ) : ℂ) * gaugeEnergy (massField (N * h) V) v w +
        ((N : ℂ) ^ 2)⁻¹ * ∑ x, ((Real.exp (2 * massField (N * h) V x) *
          (meshOffset N h - u - massField (N * h) V x - meshZ (N * h) V x -
            meshRem (N * h) V x) : ℝ) : ℂ) * (star (v x) * w x) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hr : 0 < (N : ℝ) * h := mul_pos hN hh
  have hid := gridLap_conj_mass (ζ := fun x => (N : ℝ) * V x / (N * h))
    (gridLap_massField hr V) (((N : ℝ) * h) ^ 2 * (edgeShift h - u)) v w
  have hleft : meshForm h u V v w = (((((N : ℝ) * h) ^ 2)⁻¹ : ℝ) : ℂ) *
      (((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (massField (N * h) V x) : ℂ) * v x) *
        (gridLap (fun y => (Real.exp (massField (N * h) V y) : ℂ) * w y) x +
          (((((N : ℝ) * h) ^ 2 * (edgeShift h - u) -
            (N * h) ^ 2 * (N * V x / (N * h))) : ℝ) : ℂ) *
              ((Real.exp (massField (N * h) V x) : ℂ) * w x))) := by
    rw [meshForm, mul_left_comm (((((N : ℝ) * h) ^ 2)⁻¹ : ℝ) : ℂ), Finset.mul_sum
      Finset.univ _ (((((N : ℝ) * h) ^ 2)⁻¹ : ℝ) : ℂ)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [gauge_meshK_mulVec hh, mul_left_comm]
  rw [hleft, hid, mul_add, mul_left_comm (((((N : ℝ) * h) ^ 2)⁻¹ : ℝ) : ℂ) (((N : ℂ) ^ 2)⁻¹),
    Finset.mul_sum Finset.univ _ (((((N : ℝ) * h) ^ 2)⁻¹ : ℝ) : ℂ)]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hr' : ((N : ℝ) * h) ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  unfold meshOffset meshZ meshRem
  linear_combination (Real.exp (2 * massField (N * h) V x) *
    (edgeShift h - u - massField (N * h) V x)) * inv_mul_cancel₀ hr'

/-! ### The multipliers -/

/-- The directed gradients of `Y / r` are fields with multipliers at most `⟨k⟩⁻¹`, before
(8.7) [disp:proxy:7]. -/
theorem massField_gradient {r : ℝ} (hr : 0 < r) {e : Site N}
    (he : e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1)) :
    (∀ k, ‖gradSymbol r e k‖ ≤ (1 + freqSq k) ^ (-(1 / 2) : ℝ)) ∧
      ∀ V x, r⁻¹ * (N * (massField r V (x + e) - massField r V x)) =
        gridMult (gradSymbol r e) V x := by
  refine ⟨fun k => ?_, fun V x => ?_⟩
  · have hρ := gauge_symbol_nonneg k
    have hf : 0 ≤ freqSq k := by
      unfold freqSq
      positivity
    have hpos : 0 < r ^ 2 + gridSymbol k := by positivity
    have hint : freqSq k = 0 ∨ 1 ≤ freqSq k := by
      have h : freqSq k = ((k.1.valMinAbs ^ 2 + k.2.valMinAbs ^ 2 : ℤ) : ℝ) := by
        unfold freqSq
        push_cast
        ring
      have h0 : 0 ≤ k.1.valMinAbs ^ 2 + k.2.valMinAbs ^ 2 := by positivity
      rcases (show k.1.valMinAbs ^ 2 + k.2.valMinAbs ^ 2 = 0 ∨
          1 ≤ k.1.valMinAbs ^ 2 + k.2.valMinAbs ^ 2 by omega) with h1 | h1
      · exact Or.inl (by rw [h, h1, Int.cast_zero])
      · exact Or.inr (by rw [h]; exact_mod_cast h1)
    have hb : gridSymbol k * (1 + freqSq k) ≤ gridSymbol k ^ 2 := by
      rcases hint with h | h
      · have h0 : gridSymbol k = 0 := by
          have := (gridSymbol_bounds k).2
          rw [h, mul_zero] at this
          linarith
        simp [h0]
      · have h16 := (gridSymbol_bounds k).1
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by linarith) hρ
    have hsq : ((N : ℝ) * ‖phase N k e - 1‖ * Real.sqrt (1 + freqSq k)) ^ 2 ≤
        (r ^ 2 + gridSymbol k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine (mul_le_mul_of_nonneg_right (gauge_step_le k he) (by positivity)).trans
        (hb.trans ?_)
      exact pow_le_pow_left₀ hρ (le_add_of_nonneg_left (sq_nonneg r)) 2
    have h1 := (sq_le_sq₀ (by positivity) hpos.le).mp hsq
    rw [gradSymbol, norm_mul, norm_mul, Complex.norm_natCast, norm_inv,
      Complex.norm_of_nonneg hpos.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div,
      le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    exact h1
  · have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [massField, gridMult]
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib, ← mul_assoc, ← Complex.re_ofReal_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gradSymbol, gauge_phase_add]
    have hρ := gauge_symbol_nonneg k
    have hne : (r : ℂ) ^ 2 + (gridSymbol k : ℂ) ≠ 0 := by
      have h : r ^ 2 + gridSymbol k ≠ 0 := by positivity
      exact_mod_cast h
    push_cast
    field_simp

/-- The multiplier of `Y` is at most `(r + 1/r)⟨k⟩⁻²`, §8.3 [ss:proxy:3]. -/
theorem massSymbol_le {r : ℝ} (hr : 0 < r) (k : Site N) :
    ‖((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)‖ ≤ (r + r⁻¹) * (1 + freqSq k)⁻¹ := by
  have hρ := gauge_symbol_nonneg k
  have hf : 0 ≤ freqSq k := by
    unfold freqSq
    positivity
  have hpos : 0 < r ^ 2 + gridSymbol k := by positivity
  rw [Complex.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ hpos (by positivity)]
  have h1 : r * freqSq k ≤ r * gridSymbol k := by
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have := (gridSymbol_bounds k).1
    linarith
  have h2 : (r + r⁻¹) * (r ^ 2 + gridSymbol k) =
      r ^ 3 + r * gridSymbol k + r + gridSymbol k / r := by
    have hr' : r ≠ 0 := hr.ne'
    field_simp
    ring
  have h3 : 0 ≤ gridSymbol k / r := div_nonneg hρ hr.le
  have h4 : 0 ≤ r ^ 3 := by positivity
  rw [h2]
  linarith

/-! ### The mean of the quadratic form -/

omit [NeZero N] in
/-- The four directed unit steps of the grid, §8.2 [ss:proxy:2]. -/
private lemma gauge_step_cases (i : Fin 4) :
    let e : Site N := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] i
    e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1) := by
  fin_cases i <;> simp

/-- `d_N(r) = E Q_x` for the reference law, §8.2 [ss:proxy:2]. -/
theorem massQuad_mean {r : ℝ} (hr : 0 < r) (x : Site N) :
    Integrable (fun V => (r ^ 2)⁻¹ * gridQuad (massField r V) x) (noiseLaw N) ∧
      ∫ V, (r ^ 2)⁻¹ * gridQuad (massField r V) x ∂noiseLaw N = massCounter N r := by
  set E : Fin 4 → Site N := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] with hE
  have hg : ∀ (i : Fin 4) (V : Site N → ℝ), gridMult (gradSymbol r (E i)) V x =
      r⁻¹ * (N * (massField r V (x + E i) - massField r V x)) :=
    fun i V => ((massField_gradient hr (gauge_step_cases i)).2 V x).symm
  have hquad : (fun V => (r ^ 2)⁻¹ * gridQuad (massField r V) x) =
      fun V => 1 / 2 * ∑ i, gridMult (gradSymbol r (E i)) V x ^ 2 := by
    funext V
    simp only [hg]
    simp only [hE, gridQuad, nbrSum, Fin.sum_univ_four, Matrix.cons_val, sub_eq_add_neg x]
    ring
  have hherm : ∀ e q : Site N,
      (starRingEnd ℂ) (gradSymbol r e (-q)) = gradSymbol r e q := by
    intro e q
    rw [gradSymbol, gradSymbol, gauge_symbol_neg, gauge_phase_neg_freq]
    simp only [map_mul, map_sub, map_one, map_inv₀, map_natCast, Complex.conj_conj,
      Complex.conj_ofReal]
  have hmom := fun i => gauge_mult_sq (gradSymbol r (E i)) (hherm (E i)) x
  refine ⟨?_, ?_⟩
  · rw [hquad]
    exact (integrable_finsetSum _ fun i _ => (hmom i).1).const_mul _
  rw [hquad, integral_const_mul, integral_finsetSum _ fun i _ => (hmom i).1,
    Finset.sum_congr rfl fun i _ => (hmom i).2, Finset.sum_comm, massCounter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hρ := gauge_symbol_nonneg q
  have hnorm : ∀ e : Site N, ‖gradSymbol r e q‖ ^ 2 =
      (N : ℝ) ^ 2 * ‖phase N q e - 1‖ ^ 2 * ((r ^ 2 + gridSymbol q) ^ 2)⁻¹ := by
    intro e
    rw [gradSymbol, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow]
  simp only [hE, hnorm, Fin.sum_univ_four, Matrix.cons_val, gauge_norm_step_neg]
  rw [div_eq_mul_inv]
  linear_combination (-((r ^ 2 + gridSymbol q) ^ 2)⁻¹) * gauge_symbol_eq_norm q

/-! ### The pathwise bounds -/

/-- The third order Taylor bound of the exponential with constant `1/6`, for the term `𝓔` of
(8.3) [disp:proxy:3]. -/
private lemma gauge_exp_taylor (t : ℝ) :
    |Real.exp t - 1 - t - t ^ 2 / 2| ≤ |t| ^ 3 / 6 * Real.exp |t| := by
  have hsum : ∀ s : ℝ, HasSum (fun n => s ^ n / (n.factorial : ℝ)) (Real.exp s) := by
    intro s
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  have htail := (hasSum_nat_add_iff' 3).mpr (hsum t)
  have hhead : ∑ i ∈ Finset.range 3, t ^ i / (i.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hhead] at htail
  have hle : ∀ n : ℕ, ‖t ^ (n + 3) / ((n + 3).factorial : ℝ)‖ ≤
      |t| ^ 3 / 6 * (|t| ^ n / (n.factorial : ℝ)) := by
    intro n
    have hfac : 6 * n.factorial ≤ (n + 3).factorial := by
      rw [add_comm n 3]
      exact Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add 3 n)
    have hfac' : (6 : ℝ) * n.factorial ≤ (n + 3).factorial := by exact_mod_cast hfac
    have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, div_mul_div_comm, ← pow_add,
      add_comm 3 n]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac'
  have h := htail.norm_le_of_bounded ((hsum |t|).mul_left (|t| ^ 3 / 6)) hle
  rw [Real.norm_eq_abs] at h
  have e : Real.exp t - 1 - t - t ^ 2 / 2 = Real.exp t - (1 + t + t ^ 2 / 2) := by ring
  rwa [e]

omit [NeZero N] in
/-- Two sites joined by a lattice step are at periodic distance at most `1/N`, §8.2
[ss:proxy:2]. -/
private lemma gauge_dist_le (x y : Site N)
    (h : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1)) :
    gridDist y x ≤ (N : ℝ)⁻¹ := by
  have h1 : (1 : ZMod N).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hd : torusDist y x ≤ 1 := by
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        add_zero, sub_zero, add_sub_cancel_left, sub_add_cancel_left, sub_sub_cancel_left,
        sub_sub_cancel, sub_self, ZMod.val_zero, min_self] <;>
      omega
  rw [gridDist, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hd)

/-- A value of `Y` is at most the supremum norm, §8.2 [ss:proxy:2]. -/
private lemma gauge_abs_le_sup (Y : Site N → ℝ) (x : Site N) : |Y x| ≤ gridSup Y :=
  le_ciSup (Finite.bddAbove_range fun z => |Y z|) x

/-- The Taylor bound after (8.3) [disp:proxy:3]: the exponential carries the supremum of `Y` and
not its Hölder seminorm. -/
theorem gridRem_le_sup (Y : Site N → ℝ) (x : Site N) :
    |gridRem Y x| ≤ Real.exp (2 * gridSup Y) * holderSemi (3 / 4) Y ^ 3 *
      (N : ℝ) ^ (-(1 / 4) : ℝ) := by
  set S := holderSemi (3 / 4) Y with hS
  set T := gridSup Y with hT
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hS0 : 0 ≤ S := (holderNorm_bounds (α := 3 / 4) (by norm_num) Y x x).2.2.1
  set m := S * ((N : ℝ)⁻¹) ^ (3 / 4 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hterm : ∀ y : Site N,
      (y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1)) →
      |Real.exp (Y y - Y x) - 1 - (Y y - Y x) - (Y y - Y x) ^ 2 / 2| ≤
        m ^ 3 / 6 * Real.exp (2 * T) := by
    intro y hy
    have hdist0 : 0 ≤ gridDist y x := by
      unfold gridDist
      positivity
    have hδ : |Y y - Y x| ≤ m := by
      have h := (holderNorm_bounds (α := 3 / 4) (by norm_num) Y y x).2.1
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hdist0 (gauge_dist_le x y hy) (by norm_num)) hS0)
    have hδT : |Y y - Y x| ≤ 2 * T := by
      have h1 := gauge_abs_le_sup Y y
      have h2 := gauge_abs_le_sup Y x
      have h3 := abs_sub (Y y) (Y x)
      linarith
    refine (gauge_exp_taylor _).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hδ 3) (by norm_num)
    · exact Real.exp_le_exp.mpr hδT
  have h1 := hterm _ (Or.inl rfl)
  have h2 := hterm _ (Or.inr (Or.inl rfl))
  have h3 := hterm _ (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := hterm _ (Or.inr (Or.inr (Or.inr rfl)))
  have hpow : (N : ℝ) ^ 2 * (((N : ℝ)⁻¹) ^ (3 / 4 : ℝ)) ^ 3 = (N : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [Real.inv_rpow hN.le, ← Real.rpow_neg hN.le, ← Real.rpow_natCast (N : ℝ) 2,
      ← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 4) : ℝ)) 3, ← Real.rpow_mul hN.le,
      ← Real.rpow_add hN]
    norm_num
  have hsum : |gridRem Y x| ≤ (N : ℝ) ^ 2 * (4 * (m ^ 3 / 6 * Real.exp (2 * T))) := by
    rw [gridRem, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [nbrSum]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left ((abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) _).trans ?_
    linarith
  have hbound : 0 ≤ Real.exp (2 * T) * S ^ 3 * (N : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  have e : (N : ℝ) ^ 2 * (4 * (m ^ 3 / 6 * Real.exp (2 * T))) =
      2 / 3 * (Real.exp (2 * T) * S ^ 3 * (N : ℝ) ^ (-(1 / 4) : ℝ)) := by
    rw [← hpow, hm]
    ring
  rw [e] at hsum
  linarith

/-- The Hölder norm of `e^{2Y}` in (8.10) [disp:proxy:10], linear in the Hölder seminorm
of `Y`. -/
theorem holderNorm_exp_le_sup (Y : Site N → ℝ) :
    holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) ≤
      Real.exp (2 * gridSup Y) * (1 + 2 * holderSemi (3 / 4) Y) := by
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  set S := gridSup Y with hS
  set H := holderSemi (3 / 4) Y with hH
  have hH0 : 0 ≤ H := (holderNorm_bounds h34 Y 0 0).2.2.1
  have hYS : ∀ x, Y x ≤ S := fun x => (le_abs_self _).trans (gauge_abs_le_sup Y x)
  have hlip : ∀ a b : ℝ, b ≤ a → a ≤ S →
      |Real.exp (2 * a) - Real.exp (2 * b)| ≤ 2 * Real.exp (2 * S) * |a - b| := by
    intro a b hba haS
    have h1 : Real.exp (2 * b) ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (2 * a) ≤ Real.exp (2 * S) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (2 * b) = Real.exp (2 * a) * Real.exp (2 * b - 2 * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := Real.add_one_le_exp (2 * b - 2 * a)
    have h5 : Real.exp (2 * a) - Real.exp (2 * b) ≤ Real.exp (2 * a) * (2 * (a - b)) := by
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (2 * a)).le
      rw [← h3] at this
      nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * (a - b) by linarith)
    linarith
  have hlip' : ∀ x y, |Real.exp (2 * Y x) - Real.exp (2 * Y y)| ≤
      2 * Real.exp (2 * S) * |Y x - Y y| := by
    intro x y
    rcases le_total (Y y) (Y x) with h | h
    · exact hlip _ _ h (hYS x)
    · rw [abs_sub_comm, abs_sub_comm (Y x)]
      exact hlip _ _ h (hYS y)
  set f : Site N → ℂ := fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ) with hf
  have hsup : (⨆ x, ‖f x‖) ≤ Real.exp (2 * S) := by
    refine ciSup_le fun x => ?_
    rw [hf]
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hYS x])
  have hsemi : holderSemi (3 / 4) f ≤ 2 * Real.exp (2 * S) * H := by
    refine ciSup_le fun p => ?_
    have hd : 0 ≤ gridDist p.1 p.2 ^ (3 / 4 : ℝ) := by
      refine Real.rpow_nonneg ?_ _
      unfold gridDist
      positivity
    refine div_le_of_le_mul₀ hd (mul_nonneg (by positivity) hH0) ?_
    have h1 : ‖f p.1 - f p.2‖ = |Real.exp (2 * Y p.1) - Real.exp (2 * Y p.2)| := by
      simp only [hf, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |Y p.1 - Y p.2| ≤ H * gridDist p.1 p.2 ^ (3 / 4 : ℝ) :=
      (holderNorm_bounds h34 Y p.1 p.2).2.1
    rw [h1, mul_assoc]
    exact (hlip' _ _).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine (add_le_add hsup hsemi).trans (le_of_eq ?_)
  ring

end AndersonEdge
