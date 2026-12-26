module

public import AndersonEdge.Annular.Mean
public import AndersonEdge.Annular.Weight
public import AndersonEdge.Form.Fields
public import AndersonEdge.Packet.Space
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bounds of the massive corrector

The equation of the corrector, the variances of §21.3 [sub:propagate-3], and (21.6) [eq:W30] with
explicit failure probabilities.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

open Anderson2D.Fourier (phase)
open Packet (latMass latGrad latH1 latLap latPair)

variable {N : ℕ} [NeZero N]

/-! ### Linear forms in the noise -/

/-- The law of the noise is a probability measure (§21.1 [sub:propagate-1]). -/
private lemma field_prob : IsProbabilityMeasure (noiseLaw N) := by
  unfold noiseLaw
  infer_instance

/-- A linear form in the noise is square integrable. -/
private lemma field_lin_memLp (c : Site N → ℝ) :
    MemLp (fun V => ∑ y, c y * V y) 2 (noiseLaw N) := by
  refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (c y)
  exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)

/-- A linear form in the noise has mean zero. -/
private lemma field_lin_mean (c : Site N → ℝ) : ∫ V, (∑ y, c y * V y) ∂noiseLaw N = 0 := by
  have hmem : ∀ y : Site N, Integrable (fun V : Site N → ℝ => V y) (noiseLaw N) := fun y => by
    have := field_prob (N := N)
    exact ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
      ).integrable one_le_two
  rw [integral_finsetSum _ fun y _ => (hmem y).const_mul (c y)]
  refine Finset.sum_eq_zero fun y _ => ?_
  have h0 : ∫ V, V y ∂noiseLaw N = 0 :=
    (integral_comp_eval (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (i := y)
      aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
  rw [integral_const_mul, h0, mul_zero]

/-- The second moment of a linear form in the noise. -/
private lemma field_lin_sq (c : Site N → ℝ) :
    ∫ V, (∑ y, c y * V y) ^ 2 ∂noiseLaw N = ∑ y, c y ^ 2 := by
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1)
    (X := fun y t => c y * t)
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (c y)
  rw [← ProbabilityTheory.variance_of_integral_eq_zero
    (field_lin_memLp c).aestronglyMeasurable.aemeasurable (field_lin_mean c)]
  have e : (fun V : Site N → ℝ => ∑ y, c y * V y) = ∑ y, fun V : Site N → ℝ => c y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- The fourth moment of a linear form in the noise, for (21.6) [eq:W30]. -/
private lemma field_lin_four (c : Site N → ℝ) :
    Integrable (fun V => (∑ y, c y * V y) ^ 4) (noiseLaw N) ∧
      ∫ V, (∑ y, c y * V y) ^ 4 ∂noiseLaw N ≤ 256 * (∑ y, c y ^ 2) ^ 2 := by
  have hS : 0 ≤ ∑ y, c y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := gaussLinear_eLpNorm_le c (p := 4) (by norm_num)
  have hm : Measurable fun V : Site N → ℝ => ∑ y, c y * V y := by fun_prop
  have h4 : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4, hs4] at h
  have hL : MemLp (fun V : Site N → ℝ => ∑ y, c y * V y) 4 (noiseLaw N) :=
    h.trans_lt ENNReal.ofReal_lt_top
  have he := hL.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have ht : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have habs : ∀ V : Site N → ℝ, ‖∑ y, c y * V y‖ ^ (4 : ℕ) = (∑ y, c y * V y) ^ 4 := fun V => by
    rw [Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]
  rw [ht] at he
  simp only [Real.rpow_natCast, habs] at he
  have hI : 0 ≤ ∫ V, (∑ y, c y * V y) ^ 4 ∂noiseLaw N :=
    integral_nonneg fun V => Even.pow_nonneg ⟨2, rfl⟩ _
  refine ⟨?_, ?_⟩
  · have := hL.integrable_norm_pow (p := 4) (by norm_num)
    simpa only [habs] using this
  · have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (he.symm.trans_le h)
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [Real.rpow_inv_natCast_pow hI (by norm_num)] at h2
    refine h2.trans_eq ?_
    have h3 := Real.sq_sqrt hS
    calc _ = 256 * (Real.sqrt (∑ y, c y ^ 2) ^ 2) ^ 2 := by ring
      _ = _ := by rw [h3]

/-- The concentration bound for a Lipschitz function of the noise, as in the proof of
(21.6) [eq:W30]. -/
private lemma field_tail {F : (Site N → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hF : ∀ X X', |F X - F X'| ≤ L * Real.sqrt (∑ y, (X y - X' y) ^ 2)) {s : ℝ} (hs : 0 ≤ s) :
    Integrable F (noiseLaw N) ∧
      noiseLaw N {X | (∫ X', F X' ∂noiseLaw N) + s ≤ F X} ≤
        ENNReal.ofReal (Real.exp (-(s ^ 2 / (2 * L ^ 2)))) := by
  have := field_prob (N := N)
  obtain ⟨h1, h2, h3⟩ := Anderson2D.Grid.gauss_conc F L (s / L ^ 2) hL.le hF
  refine ⟨h1, ?_⟩
  set E := ∫ X', F X' ∂noiseLaw N with hE
  have h4 := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := noiseLaw N)
    (X := fun X => F X - E) s (show 0 ≤ s / L ^ 2 by positivity) h2
  have h5 : {X | E + s ≤ F X} = {X | s ≤ F X - E} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [h5, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-! ### The corrector as a linear form -/

/-- The characters have modulus one. -/
private lemma field_norm_phase (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- A field with a multiplier is a linear form in the noise at each site. -/
private lemma field_repr (a : Site N → ℂ) (x : Site N) :
    ∃ c : Site N → ℝ, ∀ V, gridMult a V x = ∑ y, c y * V y := by
  refine ⟨fun y => (∑ k, a k * (((N : ℂ) ^ 2)⁻¹ * (star (phase N k y) * N)) * phase N k x).re,
    fun V => ?_⟩
  have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
      ∑ y, (∑ k, a k * (((N : ℂ) ^ 2)⁻¹ * (star (phase N k y) * N)) * phase N k x) *
        (V y : ℂ) := by
    simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [gridMult, h, Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => Complex.re_mul_ofReal _ _

/-- The value of a field at a site, by Parseval. -/
private lemma field_value_le (a : Site N → ℂ) (V : Site N → ℝ) (x : Site N) :
    |gridMult a V x| ≤ Real.sqrt (∑ k, ‖a k‖ ^ 2) * Real.sqrt (∑ y, V y ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : ∑ k, ‖gridHat (fun y => ((N * V y : ℝ) : ℂ)) k‖ ^ 2 = ∑ y, V y ^ 2 := by
    rw [gridHat_parseval, gridMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_mul_cancel_left₀
      (pow_ne_zero 2 hN)]
  rw [gridMult, ← hp]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine le_trans (le_of_eq ?_) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_mul, norm_mul, field_norm_phase, mul_one]

/-- The corrector depends linearly on the noise. -/
private lemma field_corr_sub (h u γ : ℝ) (X X' : Site N → ℝ) (x : Site N) :
    corr h u γ (fun y => X y - X' y) x = corr h u γ X x - corr h u γ X' x := by
  obtain ⟨c, hc⟩ := field_repr (fun k : Site N => ((Real.sqrt γ /
    (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)) x
  simp only [corr, hc, mul_sub, Finset.sum_sub_distrib]

omit [NeZero N] in
/-- The symbol is nonnegative. -/
private lemma field_symbol_nonneg (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- The corrector at one site against the Euclidean norm of the noise; the sum of
`(u + ρ)⁻²` of §21.3 [sub:propagate-3]. -/
private lemma field_corr_value : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ),
    AnnRange N h u γ → ∀ (X : Site N → ℝ) (x : Site N),
      |corr h u γ X x| ≤ Real.sqrt (C / u ^ 2) * Real.sqrt (∑ y, X y ^ 2) := by
  obtain ⟨A, hA, hcount⟩ := countWeight_periodic
  obtain ⟨C, hC, hsum⟩ := sum_pow_le hA 2
  refine ⟨2 * C, by positivity, fun N _ h u γ hR X x => ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  have hh := hR.h_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hR.one_le_u
  have hsq := Real.sq_sqrt hu0.le
  have hRu : (h * N * Real.sqrt u) ^ 2 = (h * N) ^ 2 * u := by rw [mul_pow, hsq]
  have hR' : 1 ≤ h * N * Real.sqrt u := one_le_mul_of_one_le_of_one_le hR.side hsu
  have h1 := (hsum N _ _ hR' (hcount N _ hR')).2 le_rfl fun k => by
    have := field_symbol_nonneg k
    unfold perW
    exact le_add_of_nonneg_right (by positivity)
  refine (field_value_le _ X x).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have h2 : ∀ k : Site N, ‖((Real.sqrt γ /
      (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)‖ ^ 2 =
      γ / ((h * N) ^ 2 * u ^ 3) * (perW (h * N * Real.sqrt u) k ^ 2)⁻¹ := by
    intro k
    have hk := field_symbol_nonneg k
    have e : u + gridSymbol k / (h * N) ^ 2 = u * perW (h * N * Real.sqrt u) k := by
      rw [perW, hRu]
      field_simp
    have hp : 0 < perW (h * N * Real.sqrt u) k := by
      unfold perW
      positivity
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, e, div_pow, Real.sq_sqrt hγ,
      show (h * Real.sqrt u * N * (u * perW (h * N * Real.sqrt u) k)) ^ 2 =
        (h * N) ^ 2 * Real.sqrt u ^ 2 * u ^ 2 * perW (h * N * Real.sqrt u) k ^ 2 by ring, hsq]
    field_simp
  simp only [h2]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [hRu]
  have e : γ / ((h * N) ^ 2 * u ^ 3) * (C * ((h * N) ^ 2 * u)) = γ * C / u ^ 2 := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR.le_two hC.le) (by positivity)

/-! ### The equation -/

/-- The character is multiplicative in the site. -/
private lemma field_phase_add (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- The character `j` of `ℤ/N` and its inverse add up to `2 - 4 sin²(π j / N)`. -/
private lemma field_char_pair (j : ZMod N) :
    (ZMod.stdAddChar j : ℂ) + ZMod.stdAddChar (-j) =
      2 - 4 * ((Real.sin (Real.pi * j.val / N) ^ 2 : ℝ) : ℂ) := by
  have h1 : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (((2 * (Real.pi * j.val / N) : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have h2 : (ZMod.stdAddChar (-j) : ℂ) = (starRingEnd ℂ) (ZMod.stdAddChar j) :=
    AddChar.map_neg_eq_conj _ _
  rw [h2, Complex.add_conj, h1, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_sq']
  push_cast
  ring

/-- A character is an eigenfunction of the lattice Laplacian. -/
private lemma field_lap_phase (k x : Site N) :
    gridLap (phase N k) x = (gridSymbol k : ℂ) * phase N k x := by
  have e1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by simp [phase]
  have e2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by simp [phase]
  have e3 : phase N k (-(1, 0)) = ZMod.stdAddChar (-k.1) := by simp [phase]
  have e4 : phase N k (-(0, 1)) = ZMod.stdAddChar (-k.2) := by simp [phase]
  have h1 := field_char_pair k.1
  have h2 := field_char_pair k.2
  simp only [gridLap, nbrSum, sub_eq_add_neg x, field_phase_add, e1, e2, e3, e4,
    Complex.real_smul, gridSymbol]
  push_cast at h1 h2 ⊢
  linear_combination (-((N : ℂ) ^ 2 * phase N k x)) * (h1 + h2)

/-- The equation `L Y + u Y = Z` of the corrector, §21.3 [sub:propagate-3]. -/
theorem corr_eq {N : ℕ} [NeZero N] {h u γ : ℝ} (hh : 0 < h) (hu : 0 < u) (X : Site N → ℝ)
    (x : Site N) : gridLap (corr h u γ X) x / (h * N) ^ 2 + u * corr h u γ X x =
      noiseZ h u γ X x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg _) hN.symm
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  set a : Site N → ℝ := fun k =>
    Real.sqrt γ / (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) with ha
  set f : Site N → ℂ := fun y => ((N * X y : ℝ) : ℂ) with hf
  have hY : ∀ y, corr h u γ X y = (∑ k, (a k : ℂ) * gridHat f k * phase N k y).re := fun y => by
    simp only [corr, gridMult, ha, hf]
  have hlap : gridLap (corr h u γ X) x =
      (∑ k, (a k : ℂ) * gridHat f k * ((gridSymbol k : ℂ) * phase N k x)).re := by
    simp only [← field_lap_phase, gridLap, nbrSum, hY, ← Complex.sub_re, ← Complex.add_re,
      ← Complex.smul_re, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.real_smul]
    ring
  have hak : ∀ k, a k * (gridSymbol k / (h * N) ^ 2 + u) =
      Real.sqrt γ / (h * Real.sqrt u * N) := fun k => by
    have hk := field_symbol_nonneg k
    have h1 : u + gridSymbol k / (h * N) ^ 2 ≠ 0 := by positivity
    rw [ha, add_comm (gridSymbol k / (h * N) ^ 2) u]
    simp only
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h1]
  have hmul : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z =>
    (Complex.re_ofReal_mul r z).symm
  rw [hlap, hY, div_eq_inv_mul, hmul, hmul, ← Complex.add_re, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hterm : ∀ k : Site N, ((((h * N) ^ 2)⁻¹ : ℝ) : ℂ) * ((a k : ℂ) * gridHat f k *
      ((gridSymbol k : ℂ) * phase N k x)) + (u : ℂ) * ((a k : ℂ) * gridHat f k * phase N k x) =
      ((Real.sqrt γ / (h * Real.sqrt u * N) : ℝ) : ℂ) * (gridHat f k * phase N k x) := by
    intro k
    rw [← hak k]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, gridHat_inversion,
    ← hmul, hf, Complex.ofReal_re, noiseZ]
  field_simp

/-! ### The variances -/

/-- The variances of `Y`, `V = uY` and `∇_h Y` at one site, after (21.6) [eq:W30]. The variance of
the gradient contains `log(1/h)/u`, so the constant depends on the bound `B` of this ratio; for the
parameters of §21.1 [sub:propagate-1] one can take `B = 2π`. -/
theorem corr_var (B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ), AnnRange N h u γ →
    Real.log (1 / h) ≤ B * u → ∀ (x e : Site N), e = (1, 0) ∨ e = (0, 1) →
      ∫ X, corr h u γ X x ^ 2 ∂noiseLaw N ≤ C / u ^ 2 ∧
      ∫ X, ((corr h u γ X (x + e) - corr h u γ X x) / h) ^ 2 ∂noiseLaw N ≤ C := by
  obtain ⟨C₁, hC₁, H₁⟩ := field_corr_value
  obtain ⟨C₂, hC₂, H₂⟩ := corrMean_log
  refine ⟨C₁ + 2 * (|B| + C₂), by positivity, fun N _ h u γ hR hB x e he => ⟨?_, ?_⟩⟩
  · have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
    obtain ⟨c, hc⟩ := field_repr (fun k : Site N => ((Real.sqrt γ /
      (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)) x
    have hY : ∀ X, corr h u γ X x = ∑ y, c y * X y := hc
    simp only [hY]
    rw [field_lin_sq]
    have h1 := H₁ N h u γ hR c x
    have hS : 0 ≤ ∑ y, c y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∑ y, c y ^ 2 ≤ C₁ / u ^ 2 := by
      rw [hY] at h1
      simp only [← pow_two] at h1
      rw [abs_of_nonneg hS] at h1
      rcases hS.eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      · have h3 : Real.sqrt (∑ y, c y ^ 2) ≤ Real.sqrt (C₁ / u ^ 2) := by
          refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr h0)
          rwa [Real.mul_self_sqrt hS]
        exact (Real.sqrt_le_sqrt_iff (by positivity)).mp h3
    exact h2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
  · have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
    have hh := hR.h_pos
    have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    obtain ⟨hQ1, hQ2⟩ := corrQ_mean (N := N) hh hu0 hγ x
    have hle : ∀ X : Site N → ℝ, ((corr h u γ X (x + e) - corr h u γ X x) / h) ^ 2 ≤
        2 * corrQ h (corr h u γ X) x := by
      intro X
      have h1 : 2 * corrQ h (corr h u γ X) x =
          ((corr h u γ X (x + (1, 0)) - corr h u γ X x) / h) ^ 2 +
          ((corr h u γ X (x - (1, 0)) - corr h u γ X x) / h) ^ 2 +
          ((corr h u γ X (x + (0, 1)) - corr h u γ X x) / h) ^ 2 +
          ((corr h u γ X (x - (0, 1)) - corr h u γ X x) / h) ^ 2 := by
        simp only [corrQ, gridQuad, nbrSum]
        field_simp
      rw [h1]
      rcases he with rfl | rfl
      · nlinarith [sq_nonneg ((corr h u γ X (x - (1, 0)) - corr h u γ X x) / h),
          sq_nonneg ((corr h u γ X (x + (0, 1)) - corr h u γ X x) / h),
          sq_nonneg ((corr h u γ X (x - (0, 1)) - corr h u γ X x) / h)]
      · nlinarith [sq_nonneg ((corr h u γ X (x - (1, 0)) - corr h u γ X x) / h),
          sq_nonneg ((corr h u γ X (x + (1, 0)) - corr h u γ X x) / h),
          sq_nonneg ((corr h u γ X (x - (0, 1)) - corr h u γ X x) / h)]
    have h1 : ∫ X, ((corr h u γ X (x + e) - corr h u γ X x) / h) ^ 2 ∂noiseLaw N ≤
        2 * corrMean N h u γ := by
      rw [← hQ2, ← integral_const_mul]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => sq_nonneg _)
        (hQ1.const_mul 2) (Filter.Eventually.of_forall hle)
    have h2 := (abs_le.mp (H₂ N h u γ hR)).2
    have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hR.one_le_u
    have hh1 : 1 ≤ 1 / h := by
      rw [le_div_iff₀ hh]
      linarith [hR.h_le]
    have h3 : Real.posLog (1 / (h * Real.sqrt u)) ≤ B * u := by
      have h4 : 1 / (h * Real.sqrt u) ≤ 1 / h :=
        one_div_le_one_div_of_le hh (le_mul_of_one_le_right hh.le hsu)
      have h5 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) h4
      rw [Real.posLog_eq_log (hh1.trans (le_abs_self _))] at h5
      exact h5.trans hB
    have h4 : γ / (2 * Real.pi * u) ≤ 1 / u := by
      rw [div_le_div_iff₀ (by positivity) hu0]
      nlinarith [Real.pi_gt_three, hR.le_two]
    have h5 : γ / (2 * Real.pi * u) * Real.posLog (1 / (h * Real.sqrt u)) ≤ B := by
      refine (mul_le_mul h4 h3 Real.posLog_nonneg (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h6 : C₂ / u ≤ C₂ := div_le_self hC₂.le hR.one_le_u
    linarith [le_abs_self B]

/-! ### Nets and balls on the torus -/

/-- The triangle inequality for the cyclic distance. -/
private lemma field_cyc_tri (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  have key : ∀ s t : ZMod N, cyclicDist s t = (s - t).valMinAbs.natAbs := by
    intro s t
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub s t, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  rw [key, key, key]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The triangle inequality for the distance on the torus. -/
private lemma field_dist_tri (a b c : Site N) :
    torusDist a c ≤ torusDist a b + torusDist b c :=
  max_le
    ((field_cyc_tri a.1 b.1 c.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((field_cyc_tri a.2 b.2 c.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero N] in
/-- A backward step has length at most one. -/
private lemma field_dist_step (x : Site N) :
    torusDist x (x - (1, 0)) ≤ 1 ∧ torusDist x (x - (0, 1)) ≤ 1 := by
  have h0 : ∀ t : ZMod N, cyclicDist t (t - 0) ≤ 1 := fun t => by simp [cyclicDist]
  have h1 : ∀ t : ZMod N, cyclicDist t (t - 1) ≤ 1 := fun t => by
    refine (min_le_left _ _).trans ?_
    rw [sub_sub_cancel, ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  exact ⟨max_le (h1 _) (h0 _), max_le (h0 _) (h1 _)⟩

/-- Every `s`-th site in both directions: every site is at distance at most `s - 1` from one of
them (§21.3 [sub:propagate-3]). -/
private lemma field_net (N : ℕ) [NeZero N] {s : ℕ} (hs : 0 < s) : ∃ S : Finset (Site N),
    S.card ≤ (N / s + 1) ^ 2 ∧ ∀ x, ∃ b ∈ S, torusDist b x + 1 ≤ s := by
  set T : Finset (ZMod N) := (Finset.range (N / s + 1)).image fun j => ((s * j : ℕ) : ZMod N)
    with hT
  have hcard : T.card ≤ N / s + 1 := Finset.card_image_le.trans (Finset.card_range _).le
  have hnear : ∀ t : ZMod N, ∃ b ∈ T, cyclicDist b t + 1 ≤ s := by
    intro t
    have hlt := ZMod.val_lt t
    refine ⟨((s * (t.val / s) : ℕ) : ZMod N), Finset.mem_image.mpr ⟨t.val / s,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)), rfl⟩, ?_⟩
    have h1 : t - ((s * (t.val / s) : ℕ) : ZMod N) = ((t.val % s : ℕ) : ZMod N) := by
      rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    have h2 : cyclicDist ((s * (t.val / s) : ℕ) : ZMod N) t ≤ t.val % s := by
      refine (min_le_right _ _).trans ?_
      rw [h1, ZMod.val_natCast]
      exact Nat.mod_le _ _
    have h3 := Nat.mod_lt t.val hs
    omega
  refine ⟨T ×ˢ T, ?_, fun x => ?_⟩
  · rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul hcard hcard
  · obtain ⟨b₁, hb₁, h₁⟩ := hnear x.1
    obtain ⟨b₂, hb₂, h₂⟩ := hnear x.2
    refine ⟨(b₁, b₂), Finset.mem_product.mpr ⟨hb₁, hb₂⟩, ?_⟩
    simp only [torusDist]
    omega

/-- A ball of radius `r` has at most `(2r + 1)²` sites. -/
private lemma field_ball_card (b : Site N) (r : ℕ) :
    (Finset.univ.filter fun x : Site N => torusDist b x ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have key : ∀ s t : ZMod N, cyclicDist s t ≤ r →
      t ∈ (Finset.range (2 * r + 1)).image fun j : ℕ => s + (j : ZMod N) - (r : ZMod N) := by
    intro s t h
    rw [Finset.mem_image]
    rcases min_le_iff.mp h with h1 | h1
    · refine ⟨r - (s - t).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]
      ring
    · refine ⟨r + (t - s).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
  have hc : ∀ s : ZMod N, ((Finset.range (2 * r + 1)).image
      fun j : ℕ => s + (j : ZMod N) - (r : ZMod N)).card ≤ 2 * r + 1 := fun s =>
    Finset.card_image_le.trans (Finset.card_range _).le
  refine (Finset.card_le_card (t := ((Finset.range (2 * r + 1)).image
    fun j : ℕ => b.1 + (j : ZMod N) - (r : ZMod N)) ×ˢ ((Finset.range (2 * r + 1)).image
    fun j : ℕ => b.2 + (j : ZMod N) - (r : ZMod N))) fun x hx => ?_).trans ?_
  · have hx := (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr ⟨key _ _ ((le_max_left _ _).trans hx),
      key _ _ ((le_max_right _ _).trans hx)⟩
  · rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul (hc _) (hc _)

/-- The mass of a ball of scaled radius `5/2`. -/
private lemma field_ball_mass {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (b : Site N) :
    h ^ 2 * ((Finset.univ.filter fun x : Site N => h * torusDist b x ≤ 5 / 2).card : ℝ) ≤ 31 := by
  set r := ⌊5 / 2 / h⌋₊ with hr
  have hrh : h * r ≤ 5 / 2 := by
    have := Nat.floor_le (show 0 ≤ 5 / 2 / h by positivity)
    rw [le_div_iff₀ hh] at this
    linarith
  have hsub : (Finset.univ.filter fun x : Site N => h * torusDist b x ≤ 5 / 2) ⊆
      Finset.univ.filter fun x : Site N => torusDist b x ≤ r := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    rw [le_div_iff₀' hh]
    exact (Finset.mem_filter.mp hx).2
  have h1 : ((Finset.univ.filter fun x : Site N => h * torusDist b x ≤ 5 / 2).card : ℝ) ≤
      (2 * r + 1) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (field_ball_card b r)
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans ?_
  have h2 : 0 ≤ h * r := by positivity
  nlinarith

/-- A sum over a unit ball about `a` of a function shifted by one step is at most the sum over the
ball of radius `5/2` about a site `b` at distance at most one. -/
private lemma field_ball_shift {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) {a b : Site N}
    (hab : h * torusDist b a ≤ 1) {G : Site N → ℝ} (hG : ∀ x, 0 ≤ G x) {v : Site N}
    (hv : ∀ x : Site N, torusDist x (x - v) ≤ 1) :
    ∑ x with h * torusDist a x ≤ 1, G (x - v) ≤
      ∑ x with h * torusDist b x ≤ 5 / 2, G x := by
  rw [← Finset.sum_image (f := G) (g := fun x => x - v) fun x _ y _ e => sub_left_injective e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun x _ _ => hG x
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hx := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have h1 : torusDist b (x - v) ≤ torusDist b a + torusDist a x + 1 :=
    (field_dist_tri b x _).trans (add_le_add (field_dist_tri b a x) (hv x))
  have h2 : (torusDist b (x - v) : ℝ) ≤ torusDist b a + torusDist a x + 1 := by
    exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left h2 hh.le
  linarith

/-! ### The supremum -/

/-- The multiplier of the corrector against `⟨k⟩⁻²`, for (21.6) [eq:W30]. -/
private lemma field_mult_le {h u γ : ℝ} (hR : AnnRange N h u γ) (k : Site N) :
    ‖((Real.sqrt γ / (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)‖ ≤
      2 * (h * N) / Real.sqrt u * (1 + freqSq k)⁻¹ := by
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  have hh := hR.h_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hk := field_symbol_nonneg k
  have hf : 0 ≤ freqSq k := by
    unfold freqSq
    positivity
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hden : 1 + freqSq k ≤ (h * N) ^ 2 * u + gridSymbol k := by
    have h1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hR.side) hR.one_le_u
    have h2 := (gridSymbol_bounds k).1
    linarith
  have hsγ : Real.sqrt γ ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    linarith [hR.le_two]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e : Real.sqrt γ / (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) =
      Real.sqrt γ * (h * N) / Real.sqrt u * ((h * N) ^ 2 * u + gridSymbol k)⁻¹ := by
    field_simp
  rw [e]
  exact mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsγ (by positivity)) hsu.le)
    (inv_anti₀ (by positivity) hden) (by positivity) (by positivity)

/-- The moments of the Hölder seminorm of exponent `3/4` of the corrector (§21.3
[sub:propagate-3]). -/
private lemma field_holder : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ),
    AnnRange N h u γ → ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun X => holderSemi (3 / 4) (corr (N := N) h u γ X)) (ENNReal.ofReal p)
        (noiseLaw N) ≤ ENNReal.ofReal (C * (h * N) / Real.sqrt u * Real.sqrt p) := by
  obtain ⟨C₁, hC₁, H₁⟩ := gridMult_eLpNorm_le
  obtain ⟨C₂, hC₂, H₂⟩ := holderSemi_eLpNorm_le (α := 3 / 4) (α' := 7 / 8) (by norm_num)
    (by norm_num)
  refine ⟨C₂ * C₁ * 2, by positivity, fun N _ h u γ hR p hp => ?_⟩
  have hh := hR.h_pos
  have hprob := field_prob (N := N)
  have h1 := H₂ N (noiseLaw N) (fun x X => corr h u γ X x) (C₁ * (2 * (h * N) / Real.sqrt u))
    (by positivity) (fun q hq x y => (H₁ N _ _ (field_mult_le hR) q (by linarith) x y).2) p hp
  refine h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- Two-sided Gaussian tail of the corrector at one site. -/
private lemma field_point_tail {h u γ C : ℝ} (hC : 0 < C) (hu : 0 < u)
    (hY : ∀ (X : Site N → ℝ) (x : Site N),
      |corr h u γ X x| ≤ Real.sqrt (C / u ^ 2) * Real.sqrt (∑ y, X y ^ 2)) {s : ℝ} (hs : 0 ≤ s)
    (x : Site N) : noiseLaw N {X | s ≤ |corr h u γ X x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(s ^ 2 * u ^ 2 / (2 * C)))) := by
  have hL : 0 < Real.sqrt (C / u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨c, hc⟩ := field_repr (fun k : Site N => ((Real.sqrt γ /
    (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)) x
  have hm : ∫ X, corr h u γ X x ∂noiseLaw N = 0 := by
    have hY' : ∀ X, corr h u γ X x = ∑ y, c y * X y := hc
    simp only [hY']
    exact field_lin_mean c
  have hlip : ∀ X X' : Site N → ℝ, |corr h u γ X x - corr h u γ X' x| ≤
      Real.sqrt (C / u ^ 2) * Real.sqrt (∑ y, (X y - X' y) ^ 2) := fun X X' => by
    rw [← field_corr_sub]
    exact hY _ x
  have h1 := (field_tail hL hlip hs).2
  have h2 := (field_tail (F := fun X => -corr h u γ X x) hL (fun X X' => by
    rw [← abs_neg, neg_sub_neg, neg_sub]
    exact hlip X X') hs).2
  rw [integral_neg, hm, neg_zero] at h2
  rw [hm] at h1
  simp only [zero_add] at h1 h2
  have hsub : {X | s ≤ |corr h u γ X x|} ⊆
      {X | s ≤ corr h u γ X x} ∪ {X | s ≤ -corr h u γ X x} := by
    intro X hX
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hX ⊢
    exact le_abs.mp hX
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, Real.sq_sqrt (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← two_mul]
  congr 3
  field_simp

/-- (21.6) [eq:W30], first bound, on squares of side `R ≤ C_* u`, with failure probability
`C u^{-a}` for every power `a`. -/
theorem corr_sup_tail (Cs a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ),
    AnnRange N h u γ → h * N ≤ Cs * u →
    noiseLaw N {X | ¬ ∀ x, |corr h u γ X x| ≤ C * Real.sqrt (1 + Real.log u) / u} ≤
      ENNReal.ofReal (C * u ^ (-a)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := field_corr_value
  obtain ⟨C₂, hC₂, H₂⟩ := field_holder
  set p : ℝ := max 2 a with hp
  have hp2 : 2 ≤ p := le_max_left _ _
  have hpa : a ≤ p := le_max_right _ _
  set m : ℝ := 8 + |a| with hm
  have hm0 : 0 < m := by positivity
  set K : ℝ := Real.sqrt (2 * C₁ * m) with hK
  set D : ℝ := C₂ * Real.sqrt p * |Cs| ^ (1 / 4 : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨K + 1 + 8 * Cs ^ 2 + D ^ p, by positivity, fun N _ h u γ hR hside => ?_⟩
  have hu1 := hR.one_le_u
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hh := hR.h_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR0 : 0 < h * N := by positivity
  have hCs : 0 < Cs := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hu0.le
    linarith [hR.side]
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  set g : ℝ := Real.sqrt (1 + Real.log u) with hg
  have hg1 : 1 ≤ g := Real.one_le_sqrt.mpr (by linarith)
  have hg2 : g ^ 2 = 1 + Real.log u := Real.sq_sqrt (by linarith)
  -- the net
  set s : ℕ := ⌊(u ^ 3)⁻¹ / h⌋₊ + 1 with hs
  obtain ⟨S, hScard, hSnear⟩ := field_net N (s := s) (Nat.succ_pos _)
  have hs1 : (u ^ 3)⁻¹ / h ≤ s := by
    rw [hs, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hNs : ((N / s : ℕ) : ℝ) ≤ h * N * u ^ 3 := by
    refine Nat.cast_div_le.trans ((div_le_div_of_nonneg_left hN.le (by positivity) hs1).trans
      (le_of_eq ?_))
    field_simp
  have hScard' : (S.card : ℝ) ≤ 4 * Cs ^ 2 * u ^ 8 := by
    have h1 : (S.card : ℝ) ≤ (((N / s : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast hScard
    have h2 : 1 ≤ h * N * u ^ 3 := one_le_mul_of_one_le_of_one_le hR.side (one_le_pow₀ hu1)
    have h3 : h * N * u ^ 3 ≤ Cs * u * u ^ 3 :=
      mul_le_mul_of_nonneg_right hside (by positivity)
    have h4 : ((N / s : ℕ) : ℝ) + 1 ≤ 2 * (Cs * u * u ^ 3) := by linarith
    refine h1.trans ((pow_le_pow_left₀ (by positivity) h4 2).trans (le_of_eq ?_))
    ring
  have hdist : ∀ b x : Site N, torusDist b x + 1 ≤ s → gridDist x b ≤ (u ^ 3)⁻¹ / (h * N) := by
    intro b x hbx
    have h1 : torusDist x b ≤ ⌊(u ^ 3)⁻¹ / h⌋₊ := by
      have : torusDist x b = torusDist b x := by simp only [torusDist, cyclicDist, min_comm]
      omega
    have h2 : (torusDist x b : ℝ) ≤ (u ^ 3)⁻¹ / h :=
      (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    rw [gridDist, ← div_div]
    exact div_le_div_of_nonneg_right h2 hN.le
  -- the two events
  set T : ℝ := u ^ (5 / 4 : ℝ) * (h * N) ^ (3 / 4 : ℝ) with hT
  have hT0 : 0 < T := by positivity
  have hsub : {X | ¬ ∀ x, |corr h u γ X x| ≤ (K + 1 + 8 * Cs ^ 2 + D ^ p) * g / u} ⊆
      (⋃ b ∈ S, {X | K * g / u ≤ |corr h u γ X b|}) ∪
        {X | ENNReal.ofReal T ≤ ‖holderSemi (3 / 4) (corr (N := N) h u γ X)‖ₑ} := by
    intro X hX
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine hX fun x => ?_
    obtain ⟨b, hb, hbx⟩ := hSnear x
    have h3 := h1 b hb
    obtain ⟨-, h4, h5, -⟩ := holderNorm_bounds (α := 3 / 4) (by norm_num) (corr h u γ X) x b
    rw [Real.eNorm_eq_ofReal h5, ENNReal.ofReal_lt_ofReal_iff hT0] at h2
    have hg0 : 0 ≤ gridDist x b := by
      unfold gridDist
      positivity
    have h6 : gridDist x b ^ (3 / 4 : ℝ) ≤ ((u ^ 3)⁻¹ / (h * N)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hg0 (hdist b x hbx) (by norm_num)
    have h7 : T * ((u ^ 3)⁻¹ / (h * N)) ^ (3 / 4 : ℝ) = 1 / u := by
      have e1 : (u ^ 3 : ℝ) ^ (3 / 4 : ℝ) = u ^ (9 / 4 : ℝ) := by
        rw [← Real.rpow_natCast_mul hu0.le]
        norm_num
      have e2 : u ^ (9 / 4 : ℝ) = u ^ (5 / 4 : ℝ) * u := by
        rw [← Real.rpow_add_one hu0.ne']
        norm_num
      rw [Real.div_rpow (by positivity) hR0.le, Real.inv_rpow (by positivity), e1, e2, hT]
      field_simp
    have h8 : ‖corr h u γ X x - corr h u γ X b‖ ≤ 1 / u := by
      rw [← h7]
      exact h4.trans (mul_le_mul h2.le h6 (by positivity) hT0.le)
    rw [Real.norm_eq_abs] at h8
    have h9 : |corr h u γ X x| ≤ K * g / u + 1 / u := by
      have := abs_sub_abs_le_abs_sub (corr h u γ X x) (corr h u γ X b)
      linarith
    refine h9.trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hu0.le
    have h10 : 0 ≤ (8 * Cs ^ 2 + D ^ p) * g := by positivity
    linarith
  -- the net event
  have hu8 : 0 ≤ u ^ (-a) := Real.rpow_nonneg hu0.le _
  have hnet : noiseLaw N (⋃ b ∈ S, {X | K * g / u ≤ |corr h u γ X b|}) ≤
      ENNReal.ofReal (8 * Cs ^ 2 * u ^ (-a)) := by
    refine (measure_biUnion_finset_le S _).trans ((Finset.sum_le_sum fun b _ =>
      field_point_tail hC₁ hu0 (H₁ N h u γ hR) (by positivity) b).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK2 : K ^ 2 = 2 * C₁ * m := Real.sq_sqrt (by positivity)
    have e1 : (K * g / u) ^ 2 * u ^ 2 / (2 * C₁) = m * (1 + Real.log u) := by
      rw [div_pow, mul_pow, hK2, hg2]
      field_simp
    have h1 : Real.exp (-(m * (1 + Real.log u))) ≤ u ^ (-m) := by
      rw [Real.rpow_def_of_pos hu0]
      refine Real.exp_le_exp.mpr ?_
      linarith
    have h2 : u ^ 8 * u ^ (-m) ≤ u ^ (-a) := by
      rw [← Real.rpow_natCast u 8, ← Real.rpow_add hu0]
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      push_cast
      linarith [neg_abs_le a, le_abs_self a]
    rw [e1]
    calc (S.card : ℝ) * (2 * Real.exp (-(m * (1 + Real.log u))))
        ≤ 4 * Cs ^ 2 * u ^ 8 * (2 * u ^ (-m)) := by gcongr
      _ = 8 * Cs ^ 2 * (u ^ 8 * u ^ (-m)) := by ring
      _ ≤ _ := by gcongr
  -- the oscillation
  have hosc : noiseLaw N
      {X | ENNReal.ofReal T ≤ ‖holderSemi (3 / 4) (corr (N := N) h u γ X)‖ₑ} ≤
        ENNReal.ofReal (D ^ p * u ^ (-a)) := by
    have hp0 : 0 < p := by linarith
    have hT' : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
    have h1 := meas_ge_le_mul_pow_eLpNorm_eNorm (noiseLaw N)
      (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (f := fun X => holderSemi (3 / 4) (corr (N := N) h u γ X)) hT'
      (fun h => absurd h ENNReal.ofReal_ne_top)
    refine h1.trans ?_
    rw [ENNReal.toReal_ofReal hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine (ENNReal.rpow_le_rpow (mul_le_mul_right (H₂ N h u γ hR p hp2) _) hp0.le).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos hT0, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (h * N) = (h * N) ^ (3 / 4 : ℝ) * (h * N) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hR0]
      norm_num
    have e2 : T⁻¹ * (C₂ * (h * N) / Real.sqrt u * Real.sqrt p) =
        C₂ * Real.sqrt p * ((h * N) ^ (1 / 4 : ℝ) * u ^ (-(7 / 4) : ℝ)) := by
      have e3 : u ^ (-(7 / 4) : ℝ) = (u ^ (5 / 4 : ℝ) * Real.sqrt u)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu0, ← Real.rpow_neg hu0.le]
        norm_num
      have h3 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      rw [e3, hT]
      nth_rewrite 2 [e1]
      field_simp
    have h2 : (h * N) ^ (1 / 4 : ℝ) * u ^ (-(7 / 4) : ℝ) ≤
        |Cs| ^ (1 / 4 : ℝ) * u ^ (-(3 / 2) : ℝ) := by
      have h3 : (h * N) ^ (1 / 4 : ℝ) ≤ (Cs * u) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hR0.le hside (by norm_num)
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
      rw [Real.mul_rpow hCs.le hu0.le, abs_of_pos hCs, mul_assoc, ← Real.rpow_add hu0]
      norm_num
    have h3 : T⁻¹ * (C₂ * (h * N) / Real.sqrt u * Real.sqrt p) ≤ D * u ^ (-(3 / 2) : ℝ) := by
      rw [e2, hD, mul_assoc (C₂ * Real.sqrt p)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    refine (Real.rpow_le_rpow (by positivity) h3 hp0.le).trans ?_
    rw [Real.mul_rpow hD0 (by positivity), ← Real.rpow_mul hu0.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 ?_) (by positivity)
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hnet hosc).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ (K + 1) * u ^ (-a) := by positivity
  linarith

/-! ### The energy of the corrector -/

omit [NeZero N] in
/-- The two normalizations of the lattice Laplacian. -/
private lemma field_lap_eq (hN : (N : ℝ) ≠ 0) {h : ℝ} (hh : 0 < h) (Y : Site N → ℝ) (x : Site N) :
    gridLap Y x / (h * N) ^ 2 = latLap h Y x := by
  simp only [gridLap, nbrSum, latLap, smul_eq_mul]
  field_simp
  ring

/-- The energy identity of the equation `L Y + u Y = Z` (§21.3 [sub:propagate-3]). -/
private lemma field_energy {h : ℝ} (hh : 0 < h) (u : ℝ) {Y Z : Site N → ℝ}
    (hY : ∀ x, latLap h Y x + u * Y x = Z x) :
    latMass h (latLap h Y) + 2 * u * latGrad Y + latMass h (fun x => u * Y x) = latMass h Z := by
  have h1 : latPair h Y (latLap h Y) = latGrad Y := by
    rw [Packet.latPair_latLap hh.ne', latGrad]
    simp only [← pow_two]
  rw [← h1]
  simp only [latMass, latPair, ← hY]
  have h2 : ∀ x, (latLap h Y x + u * Y x) ^ 2 =
      latLap h Y x ^ 2 + 2 * u * (Y x * latLap h Y x) + (u * Y x) ^ 2 := fun x => by ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The scaled gradient fields have together the gradient norm of the Laplacian. -/
private lemma field_second {h : ℝ} (hh : 0 < h) (Y : Site N → ℝ) :
    latGrad (fun x => (Y (x + (1, 0)) - Y x) / h) + latGrad (fun x => (Y (x + (0, 1)) - Y x) / h) =
      latMass h (latLap h Y) := by
  have hstep : ∀ e : Site N, latGrad (fun x => (Y (x + e) - Y x) / h) =
      ∑ x, (latLap h Y (x + e) - latLap h Y x) * (Y (x + e) - Y x) := by
    intro e
    have h1 := Packet.latPair_latLap hh.ne' (fun x => Y (x + e) - Y x) (fun x => Y (x + e) - Y x)
    have h2 : latGrad (fun x => (Y (x + e) - Y x) / h) =
        (h ^ 2)⁻¹ * latPair h (fun x => Y (x + e) - Y x) (latLap h fun x => Y (x + e) - Y x) := by
      rw [h1, latGrad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp
    rw [h2, latPair, inv_mul_cancel_left₀ (pow_ne_zero 2 hh.ne')]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [latLap, add_right_comm x _ e, add_sub_right_comm x e]
    ring
  have h3 := Packet.latPair_latLap hh.ne' (latLap h Y) Y
  have h4 : latMass h (latLap h Y) = latPair h (latLap h Y) (latLap h Y) := by
    simp only [latMass, latPair, pow_two]
  rw [hstep, hstep, h4, h3, Finset.sum_add_distrib]

/-- The scaled norms of `V = uY` and of the gradient of the corrector against the noise: the two
Lipschitz bounds in the proof of (21.6) [eq:W30]. -/
private lemma field_lip : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ), AnnRange N h u γ →
    ∀ X : Site N → ℝ, h ^ 2 * ∑ x, (u * corr h u γ X x) ^ 2 ≤ 2 / u * ∑ y, X y ^ 2 ∧
      ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
        h ^ 2 * ∑ x, ((corr h u γ X (x + e) - corr h u γ X x) / h) ^ 4 ≤
          C / u ^ 3 * (∑ y, X y ^ 2) ^ 2 := by
  obtain ⟨C, hC, H⟩ := Packet.lat_ladyzhenskaya
  refine ⟨2 * C, by positivity, fun N _ h u γ hR X => ?_⟩
  have hu1 := hR.one_le_u
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hh := hR.h_pos
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
  set Y := corr h u γ X with hY
  set S := ∑ y, X y ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE := field_energy hh u (Y := Y) (Z := noiseZ h u γ X) fun x => by
    rw [← field_lap_eq hN hh]
    exact corr_eq hh hu0 X x
  have hZ : latMass h (noiseZ h u γ X) = γ / u * S := by
    simp only [latMass, noiseZ, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hγ, Real.sq_sqrt hu0.le]
    field_simp
  have hZ' : γ / u * S ≤ 2 / u * S :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR.le_two hu0.le) hS0
  have hm : ∀ f : Site N → ℝ, 0 ≤ latMass h f := fun f => by
    unfold latMass
    positivity
  have hg : ∀ f : Site N → ℝ, 0 ≤ latGrad f := fun f =>
    Finset.sum_nonneg fun _ _ => by positivity
  have h1 := hm (latLap h Y)
  have h2 := hm (fun x => u * Y x)
  have h3 := hg Y
  have h4 : 0 ≤ 2 * u * latGrad Y := by positivity
  rw [hZ] at hE
  refine ⟨?_, fun e he => ?_⟩
  · have : latMass h (fun x => u * Y x) ≤ 2 / u * S := by linarith
    exact this
  set D : Site N → ℝ := fun x => (Y (x + e) - Y x) / h with hD
  have hsec := field_second hh Y
  have h5 : latGrad D ≤ latMass h (latLap h Y) := by
    rw [← hsec]
    rcases he with rfl | rfl
    · exact le_add_of_nonneg_right (hg _)
    · exact le_add_of_nonneg_left (hg _)
  have h6 : latMass h D ≤ latGrad Y := by
    have e1 : latMass h D = ∑ x, (Y (x + e) - Y x) ^ 2 := by
      rw [latMass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hD]
      field_simp
    rw [e1, latGrad]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases he with rfl | rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have h7 : latMass h D ≤ S / u ^ 2 := by
    refine h6.trans ?_
    have : 2 * u * latGrad Y ≤ 2 / u * S := by linarith
    rw [le_div_iff₀ (by positivity)]
    have h8 := mul_le_mul_of_nonneg_left this hu0.le
    have e2 : u * (2 / u * S) = 2 * S := by field_simp
    rw [e2] at h8
    linarith
  have h8 : latH1 h D ≤ 2 / u * S := by
    have : latGrad Y ≤ 2 * u * latGrad Y := by nlinarith
    rw [latH1]
    linarith
  refine (H N h hh (by linarith [hR.h_le]) hR.side D).trans ?_
  have h9 := mul_le_mul h7 h8 (add_nonneg (hm D) (hg D)) (by positivity)
  calc C * latMass h D * latH1 h D = C * (latMass h D * latH1 h D) := by ring
    _ ≤ C * (S / u ^ 2 * (2 / u * S)) := mul_le_mul_of_nonneg_left h9 hC.le
    _ = _ := by
      field_simp

/-! ### The local norms -/

/-- Concentration of a local norm of a linear field, as in the proof of (21.6) [eq:W30]. -/
private lemma field_conc {n : ℕ} (hn : n ≠ 0) (S : Finset (Site N))
    (D : (Site N → ℝ) → Site N → ℝ)
    (hD : ∀ X X' x, D (fun y => X y - X' y) x = D X x - D X' x) {L m M : ℝ} (hL : 0 < L)
    (hLip : ∀ X, ∑ x, |D X x| ^ n ≤ (L * Real.sqrt (∑ y, X y ^ 2)) ^ n)
    (hm : ∀ x, Integrable (fun X => |D X x| ^ n) (noiseLaw N) ∧
      ∫ X, |D X x| ^ n ∂noiseLaw N ≤ m) (hM : S.card * m ≤ M) :
    noiseLaw N {X | (2 + M) ^ n < ∑ x ∈ S, |D X x| ^ n} ≤
      ENNReal.ofReal (Real.exp (-(1 / (2 * L ^ 2)))) := by
  have := field_prob (N := N)
  set G : (Site N → ℝ) → ℝ := fun X => ∑ x ∈ S, |D X x| ^ n with hG
  set F : (Site N → ℝ) → ℝ := fun X => G X ^ ((n : ℝ)⁻¹) with hF
  have hG0 : ∀ X, 0 ≤ G X := fun X => Finset.sum_nonneg fun _ _ => by positivity
  have hF0 : ∀ X, 0 ≤ F X := fun X => Real.rpow_nonneg (hG0 X) _
  have hFn : ∀ X, F X ^ n = G X := fun X => Real.rpow_inv_natCast_pow (hG0 X) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hstep : ∀ X X', F X - F X' ≤ L * Real.sqrt (∑ y, (X y - X' y) ^ 2) := by
    intro X X'
    have h1 := Real.Lp_add_le S (fun x => D X' x) (fun x => D (fun y => X y - X' y) x) hn1
    simp only [hD, add_sub_cancel, Real.rpow_natCast, one_div] at h1
    have h2 : (∑ x ∈ S, |D X x - D X' x| ^ n) ^ ((n : ℝ)⁻¹) ≤
        L * Real.sqrt (∑ y, (X y - X' y) ^ 2) := by
      have h3 : ∑ x ∈ S, |D X x - D X' x| ^ n ≤
          (L * Real.sqrt (∑ y, (X y - X' y) ^ 2)) ^ n := by
        refine le_trans ?_ (hLip fun y => X y - X' y)
        simp only [hD]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h3
        (by positivity)).trans (le_of_eq ?_)
      exact Real.pow_rpow_inv_natCast (by positivity) hn
    have h4 : F X ≤ F X' + (∑ x ∈ S, |D X x - D X' x| ^ n) ^ ((n : ℝ)⁻¹) := h1
    linarith
  have hlip : ∀ X X', |F X - F X'| ≤ L * Real.sqrt (∑ y, (X y - X' y) ^ 2) := by
    intro X X'
    refine abs_le.mpr ⟨?_, hstep X X'⟩
    have h1 := hstep X' X
    have h2 : ∀ y, (X' y - X y) ^ 2 = (X y - X' y) ^ 2 := fun y => by ring
    simp only [h2] at h1
    linarith
  obtain ⟨hint, htail⟩ := field_tail hL hlip zero_le_one
  have hGint : Integrable G (noiseLaw N) := integrable_finsetSum _ fun x _ => (hm x).1
  have hGm : ∫ X, G X ∂noiseLaw N ≤ M := by
    refine le_trans ?_ hM
    rw [hG, integral_finsetSum _ fun x _ => (hm x).1, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => (hm x).2
  have hmean : ∫ X, F X ∂noiseLaw N ≤ 1 + M := by
    have h1 : ∀ X, F X ≤ 1 + G X := by
      intro X
      rw [← hFn]
      rcases le_total (F X) 1 with h | h
      · exact h.trans (le_add_of_nonneg_right (pow_nonneg (hF0 X) n))
      · exact (le_self_pow₀ h hn).trans (le_add_of_nonneg_left zero_le_one)
    have h2 : ∫ X, F X ∂noiseLaw N ≤ ∫ X, (1 + G X) ∂noiseLaw N :=
      integral_mono hint ((integrable_const (1 : ℝ)).add hGint) h1
    rw [integral_add (integrable_const _) hGint, integral_const, probReal_univ, one_smul] at h2
    linarith
  rw [one_pow] at htail
  refine (measure_mono fun X hX => ?_).trans htail
  simp only [Set.mem_ofPred_eq] at hX ⊢
  by_contra hcon
  have h1 : F X ≤ 2 + M := by linarith
  have h2 := pow_le_pow_left₀ (hF0 X) h1 n
  rw [hFn] at h2
  exact absurd hX (not_lt.mpr h2)

/-- (21.6) [eq:W30], second bound, with failure probability `C R² e^{-cu}`. The mesh satisfies
`log(1/h) ≤ B u`, as in `corr_var`. -/
theorem corr_local_tail (B : ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ),
    AnnRange N h u γ → Real.log (1 / h) ≤ B * u →
    noiseLaw N {X | ¬ CorrLoc C h u (corr h u γ X)} ≤
      ENNReal.ofReal (C * (h * N) ^ 2 * Real.exp (-(c * u))) := by
  obtain ⟨Cv, hCv, Hv⟩ := corr_var B
  obtain ⟨Cl, hCl, Hl⟩ := field_lip
  set M : ℝ := 31 * (Cv + 256 * Cv ^ 2) with hM
  have hM0 : 0 < M := by positivity
  set c : ℝ := min (1 / 4) (1 / (2 * Real.sqrt Cl)) with hc
  have hsCl : 0 < Real.sqrt Cl := Real.sqrt_pos.mpr hCl
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨7 * (2 + M) ^ 4 + 12, c, by positivity, hc0, fun N _ h u γ hR hB => ?_⟩
  have hu1 := hR.one_le_u
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hh := hR.h_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR0 : 0 < h * N := by positivity
  set ball : Site N → Finset (Site N) := fun b =>
    Finset.univ.filter fun x : Site N => h * torusDist b x ≤ 5 / 2 with hball
  have hmass : ∀ b, h ^ 2 * ((ball b).card : ℝ) ≤ 31 := field_ball_mass hh hR.h_le
  -- the potential part
  have hV : ∀ b, noiseLaw N {X | (2 + M) ^ 2 < ∑ x ∈ ball b, |h * (u * corr h u γ X x)| ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(c * u))) := by
    intro b
    have hL : 0 < Real.sqrt (2 / u) := Real.sqrt_pos.mpr (by positivity)
    have hLs : Real.sqrt (2 / u) ^ 2 = 2 / u := Real.sq_sqrt (by positivity)
    refine (field_conc two_ne_zero (ball b) (fun X x => h * (u * corr h u γ X x))
      (fun X X' x => by rw [field_corr_sub]; ring) hL (fun X => ?_) (m := h ^ 2 * Cv)
      (fun x => ?_) ?_).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    · rw [mul_pow, hLs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine le_trans (le_of_eq ?_) (Hl N h u γ hR X).1
      simp only [sq_abs, mul_pow h, Finset.mul_sum]
    · obtain ⟨d, hd⟩ := field_repr (fun k : Site N => ((Real.sqrt γ /
        (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)) x
      have hY : ∀ X, corr h u γ X x = ∑ y, d y * X y := hd
      have e1 : ∀ X, |h * (u * corr h u γ X x)| ^ 2 = h ^ 2 * u ^ 2 * corr h u γ X x ^ 2 :=
        fun X => by rw [sq_abs]; ring
      simp only [e1]
      refine ⟨?_, ?_⟩
      · simp only [hY]
        exact (field_lin_memLp d).integrable_sq.const_mul _
      · rw [integral_const_mul]
        have h1 := (Hv N h u γ hR hB x (1, 0) (Or.inl rfl)).1
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
        field_simp
    · have h1 := mul_le_mul_of_nonneg_right (hmass b) hCv.le
      have h2 : 0 ≤ 256 * Cv ^ 2 := by positivity
      rw [hM]
      linarith
    · rw [hLs]
      have h1 : c * u ≤ 1 / 4 * u := mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le
      have e1 : 1 / (2 * (2 / u)) = 1 / 4 * u := by
        field_simp
        norm_num
      rw [e1]
      linarith
  -- the gradient part
  have hG : ∀ (e : Site N), e = (1, 0) ∨ e = (0, 1) → ∀ b, noiseLaw N {X | (2 + M) ^ 4 <
      ∑ x ∈ ball b, |Real.sqrt h * ((corr h u γ X (x + e) - corr h u γ X x) / h)| ^ 4} ≤
      ENNReal.ofReal (Real.exp (-(c * u))) := by
    intro e he b
    set q : ℝ := Real.sqrt (Cl / u ^ 3) with hq
    have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have hq2 : q ^ 2 = Cl / u ^ 3 := Real.sq_sqrt (by positivity)
    have hL : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hLs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    have hsh : Real.sqrt h ^ 4 = h ^ 2 := by
      have := Real.sq_sqrt hh.le
      calc Real.sqrt h ^ 4 = (Real.sqrt h ^ 2) ^ 2 := by ring
        _ = _ := by rw [this]
    have e1 : ∀ X x, |Real.sqrt h * ((corr h u γ X (x + e) - corr h u γ X x) / h)| ^ 4 =
        h ^ 2 * ((corr h u γ X (x + e) - corr h u γ X x) / h) ^ 4 := fun X x => by
      rw [Even.pow_abs ⟨2, rfl⟩, mul_pow, hsh]
    refine (field_conc four_ne_zero (ball b)
      (fun X x => Real.sqrt h * ((corr h u γ X (x + e) - corr h u γ X x) / h))
      (fun X X' x => by rw [field_corr_sub, field_corr_sub]; ring) hL (fun X => ?_)
      (m := h ^ 2 * (256 * Cv ^ 2)) (fun x => ?_) ?_).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    · simp only [e1]
      rw [← Finset.mul_sum]
      refine ((Hl N h u γ hR X).2 e he).trans (le_of_eq ?_)
      have h1 := Real.sq_sqrt (Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => sq_nonneg (X y))
      calc Cl / u ^ 3 * (∑ y, X y ^ 2) ^ 2
          = (Real.sqrt q ^ 2) ^ 2 * (Real.sqrt (∑ y, X y ^ 2) ^ 2) ^ 2 := by rw [h1, hLs, hq2]
        _ = _ := by ring
    · obtain ⟨d, hd⟩ := field_repr (fun k : Site N => ((Real.sqrt γ /
        (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)) x
      obtain ⟨d', hd'⟩ := field_repr (fun k : Site N => ((Real.sqrt γ /
        (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)) (x + e)
      have hY : ∀ X, (corr h u γ X (x + e) - corr h u γ X x) / h =
          ∑ y, (d' y - d y) / h * X y := by
        intro X
        have h1 : corr h u γ X x = ∑ y, d y * X y := hd X
        have h2 : corr h u γ X (x + e) = ∑ y, d' y * X y := hd' X
        rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by ring
      have h3 := (Hv N h u γ hR hB x e he).2
      simp only [e1]
      simp only [hY] at h3 ⊢
      rw [field_lin_sq] at h3
      obtain ⟨h4, h5⟩ := field_lin_four fun y => (d' y - d y) / h
      refine ⟨h4.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (h5.trans ?_) (sq_nonneg h)
      gcongr
    · have h1 := mul_le_mul_of_nonneg_right (hmass b) (by positivity : 0 ≤ 256 * Cv ^ 2)
      rw [hM]
      linarith
    · rw [hLs]
      have h1 : c * u ≤ 1 / (2 * Real.sqrt Cl) * u :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le
      have h2 : q ≤ Real.sqrt Cl / u := by
        rw [hq, Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hCl.le]
        exact div_le_div_of_nonneg_left hCl.le (by positivity)
          (pow_le_pow_right₀ hu1 (by norm_num))
      have h3 : 1 / (2 * Real.sqrt Cl) * u ≤ 1 / (2 * q) := by
        rw [le_div_iff₀ (by positivity)]
        calc 1 / (2 * Real.sqrt Cl) * u * (2 * q)
            ≤ 1 / (2 * Real.sqrt Cl) * u * (2 * (Real.sqrt Cl / u)) := by gcongr
          _ = 1 := by field_simp
      linarith
  -- the cover
  set s : ℕ := ⌊1 / h⌋₊ + 1 with hs
  obtain ⟨S, hScard, hSnear⟩ := field_net N (s := s) (Nat.succ_pos _)
  have hs1 : 1 / h ≤ s := by
    rw [hs, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hNs : ((N / s : ℕ) : ℝ) ≤ h * N := by
    refine Nat.cast_div_le.trans ((div_le_div_of_nonneg_left hN.le (by positivity) hs1).trans
      (le_of_eq ?_))
    field_simp
  have hScard' : (S.card : ℝ) ≤ 4 * (h * N) ^ 2 := by
    have h1 : (S.card : ℝ) ≤ (((N / s : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast hScard
    have h4 : ((N / s : ℕ) : ℝ) + 1 ≤ 2 * (h * N) := by linarith [hR.side]
    refine h1.trans ((pow_le_pow_left₀ (by positivity) h4 2).trans (le_of_eq ?_))
    ring
  set EV : Site N → Set (Site N → ℝ) := fun b =>
    {X | (2 + M) ^ 2 < ∑ x ∈ ball b, |h * (u * corr h u γ X x)| ^ 2} with hEV
  set EG : Site N → Site N → Set (Site N → ℝ) := fun e b => {X | (2 + M) ^ 4 <
      ∑ x ∈ ball b, |Real.sqrt h * ((corr h u γ X (x + e) - corr h u γ X x) / h)| ^ 4} with hEG
  have hsub : {X | ¬ CorrLoc (7 * (2 + M) ^ 4 + 12) h u (corr h u γ X)} ⊆
      ⋃ b ∈ S, (EV b ∪ (EG (1, 0) b ∪ EG (0, 1) b)) := by
    intro X hX
    by_contra hcon
    simp only [hEV, hEG, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt] at hcon
    refine hX fun a => ?_
    obtain ⟨b, hb, hbx⟩ := hSnear a
    obtain ⟨h1, h2, h3⟩ := hcon b hb
    have hab : h * torusDist b a ≤ 1 := by
      have h4 : torusDist b a ≤ ⌊1 / h⌋₊ := by omega
      have h5 : (torusDist b a : ℝ) ≤ 1 / h :=
        (Nat.cast_le.mpr h4).trans (Nat.floor_le (by positivity))
      rwa [le_div_iff₀' hh] at h5
    set Y := corr h u γ X with hY
    set D₁ : Site N → ℝ := fun x => ((Y (x + (1, 0)) - Y x) / h) ^ 4 with hD₁
    set D₂ : Site N → ℝ := fun x => ((Y (x + (0, 1)) - Y x) / h) ^ 4 with hD₂
    have hsh : Real.sqrt h ^ 4 = h ^ 2 := by
      have := Real.sq_sqrt hh.le
      calc Real.sqrt h ^ 4 = (Real.sqrt h ^ 2) ^ 2 := by ring
        _ = _ := by rw [this]
    have h1' : h ^ 2 * ∑ x ∈ ball b, (u * Y x) ^ 2 ≤ (2 + M) ^ 2 := by
      refine le_trans (le_of_eq ?_) h1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [sq_abs]; ring
    have h2' : h ^ 2 * ∑ x ∈ ball b, D₁ x ≤ (2 + M) ^ 4 := by
      refine le_trans (le_of_eq ?_) h2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Even.pow_abs ⟨2, rfl⟩, mul_pow, hsh]
    have h3' : h ^ 2 * ∑ x ∈ ball b, D₂ x ≤ (2 + M) ^ 4 := by
      refine le_trans (le_of_eq ?_) h3
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Even.pow_abs ⟨2, rfl⟩, mul_pow, hsh]
    have hD0 : (∀ x, 0 ≤ D₁ x) ∧ ∀ x, 0 ≤ D₂ x :=
      ⟨fun x => Even.pow_nonneg ⟨2, rfl⟩ _, fun x => Even.pow_nonneg ⟨2, rfl⟩ _⟩
    have h00 : ∀ x : Site N, torusDist x (x - 0) ≤ 1 := fun x => by simp [torusDist, cyclicDist]
    have s1 := field_ball_shift hh hR.h_le hab hD0.1 h00
    have s2 := field_ball_shift hh hR.h_le hab hD0.2 h00
    have s3 := field_ball_shift hh hR.h_le hab hD0.1 fun x => (field_dist_step x).1
    have s4 := field_ball_shift hh hR.h_le hab hD0.2 fun x => (field_dist_step x).2
    have s5 := field_ball_shift hh hR.h_le hab (fun x => sq_nonneg (u * Y x)) h00
    simp only [sub_zero] at s1 s2 s5
    have hpt : ∀ x : Site N, ((Y (x + (1, 0)) - Y x) / h) ^ 4 + ((Y (x + (0, 1)) - Y x) / h) ^ 4 +
        (u * Y x) ^ 2 + corrQ h Y x ^ 2 ≤
        2 * D₁ x + 2 * D₂ x + D₁ (x - (1, 0)) + D₂ (x - (0, 1)) + (u * Y x) ^ 2 := by
      intro x
      have e1 : corrQ h Y x = (((Y (x + (1, 0)) - Y x) / h) ^ 2 +
          ((Y x - Y (x - (1, 0))) / h) ^ 2 + ((Y (x + (0, 1)) - Y x) / h) ^ 2 +
          ((Y x - Y (x - (0, 1))) / h) ^ 2) / 2 := by
        simp only [corrQ, gridQuad, nbrSum]
        field_simp
        ring
      have e2 : corrQ h Y x ^ 2 ≤ D₁ x + D₁ (x - (1, 0)) + D₂ x + D₂ (x - (0, 1)) := by
        rw [e1]
        simp only [hD₁, hD₂, sub_add_cancel]
        set p := (Y (x + (1, 0)) - Y x) / h
        set q := (Y x - Y (x - (1, 0))) / h
        set r := (Y (x + (0, 1)) - Y x) / h
        set t := (Y x - Y (x - (0, 1))) / h
        nlinarith [sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (p ^ 2 - r ^ 2),
          sq_nonneg (p ^ 2 - t ^ 2), sq_nonneg (q ^ 2 - r ^ 2), sq_nonneg (q ^ 2 - t ^ 2),
          sq_nonneg (r ^ 2 - t ^ 2)]
      simp only [hD₁, hD₂] at e2 ⊢
      linarith
    have h6 := Finset.sum_le_sum fun x
      (_ : x ∈ Finset.univ.filter fun x : Site N => h * torusDist a x ≤ 1) => hpt x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h6
    have h7 : ∑ x with h * torusDist a x ≤ 1, (((Y (x + (1, 0)) - Y x) / h) ^ 4 +
        ((Y (x + (0, 1)) - Y x) / h) ^ 4 + (u * Y x) ^ 2 + corrQ h Y x ^ 2) ≤
        3 * (∑ x ∈ ball b, D₁ x) + 3 * (∑ x ∈ ball b, D₂ x) + ∑ x ∈ ball b, (u * Y x) ^ 2 := by
      simp only [Finset.sum_add_distrib]
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg h)
    have h9 : (2 + M) ^ 2 ≤ (2 + M) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans
    ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (3 * Real.exp (-(c * u)))) fun b _ =>
      ?_).trans ?_))
  · refine (measure_union_le _ _).trans ((add_le_add (hV b) ((measure_union_le _ _).trans
      (add_le_add (hG _ (Or.inl rfl) b) (hG _ (Or.inr rfl) b)))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    congr 1
    ring
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx := Real.exp_pos (-(c * u))
    calc (S.card : ℝ) * (3 * Real.exp (-(c * u)))
        ≤ 4 * (h * N) ^ 2 * (3 * Real.exp (-(c * u))) := by gcongr
      _ = 12 * ((h * N) ^ 2 * Real.exp (-(c * u))) := by ring
      _ ≤ (7 * (2 + M) ^ 4 + 12) * ((h * N) ^ 2 * Real.exp (-(c * u))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_add_of_nonneg_left (by positivity)
      _ = _ := by ring

end AndersonEdge.Annular
