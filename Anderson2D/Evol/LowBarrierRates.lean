module

public import Anderson2D.Evol.LowBarrierProc

/-!
# Noise rates, drifts and injections of the scalar column processes, §13.8

The noise rates (13.37), the drifts (13.39) and the injections of `‖w_x‖⁴_{4,μ}` and
`‖p_ow_x‖²_{2,μ}` at a node, and the two real-analysis rows that close the barriers of these
processes after `T₀`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Norms in `μ` -/

/-- `η∑_x|f_x|^p ≥ 0` for `η ≥ 0`. -/
private lemma lbr_sum_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site l → ℂ) :
    0 ≤ η * ∑ x, ‖f x‖ ^ p :=
  mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- `‖f‖_{p,μ} ≥ 0`. -/
private lemma lbr_muNorm_nonneg {η p : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    0 ≤ muNorm l η p f :=
  Real.rpow_nonneg (lbr_sum_nonneg hη p f) _

/-- `‖f‖_{p,μ}^p = η∑_x|f_x|^p`. -/
private lemma lbr_muNorm_rpow {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (f : Site l → ℂ) :
    muNorm l η p f ^ p = η * ∑ x, ‖f x‖ ^ p := by
  rw [muNorm, ← Real.rpow_mul (lbr_sum_nonneg hη p f), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Pointwise domination `|a| ≤ c|b|` gives `‖a‖_{p,μ} ≤ c‖b‖_{p,μ}`. -/
private lemma lbr_muNorm_le {η p c : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hc : 0 ≤ c)
    {a b : Site l → ℂ} (hab : ∀ x, ‖a x‖ ≤ c * ‖b x‖) :
    muNorm l η p a ≤ c * muNorm l η p b := by
  have h0 : ∑ x, ‖a x‖ ^ p ≤ c ^ p * ∑ x, ‖b x‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Real.mul_rpow hc (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hab x) hp.le
  have h1 : η * ∑ x, ‖a x‖ ^ p ≤ c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by
    calc η * ∑ x, ‖a x‖ ^ p ≤ η * (c ^ p * ∑ x, ‖b x‖ ^ p) :=
          mul_le_mul_of_nonneg_left h0 hη
      _ = c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by ring
  calc muNorm l η p a ≤ (c ^ p * (η * ∑ x, ‖b x‖ ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (lbr_sum_nonneg hη p a) h1 (by positivity)
    _ = c * muNorm l η p b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) (lbr_sum_nonneg hη p b),
          ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one, muNorm]

/-- `‖ |a|^s ‖_{q,μ} = ‖a‖_{p,μ}^s` for `qs = p`. -/
private lemma lbr_muNorm_pow_norm {η p s q : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hq : 0 < q)
    (hqs : q * s = p) (a : Site l → ℂ) :
    muNorm l η q (fun x => ((‖a x‖ ^ s : ℝ) : ℂ)) = muNorm l η p a ^ s := by
  have e : ∀ x, ‖(((‖a x‖ ^ s : ℝ)) : ℂ)‖ ^ q = ‖a x‖ ^ p := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_comm, hqs]
  simp only [muNorm, e]
  rw [← Real.rpow_mul (lbr_sum_nonneg hη p a)]
  congr 1
  rw [← hqs]
  field_simp

/-- Hölder's inequality for products in `μ`: `‖ab‖_{r,μ} ≤ ‖a‖_{p,μ}‖b‖_{q,μ}` for
`1/r = 1/p + 1/q`. -/
private lemma lbr_holder {η r p q : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hrpq : 1 / r = 1 / p + 1 / q) (a b : Site l → ℂ) :
    muNorm l η r (fun x => a x * b x) ≤ muNorm l η p a * muNorm l η q b := by
  have hc : (p / r).HolderConjugate (q / r) := by
    refine ⟨?_, div_pos hp hr, div_pos hq hr⟩
    rw [inv_div, inv_div, inv_one]
    have : r / p + r / q = r * (1 / p + 1 / q) := by ring
    rw [this, ← hrpq, mul_one_div_cancel hr.ne']
  have h := hls_mu_holder hη hc (fun x => ((‖a x‖ ^ r : ℝ) : ℂ))
    (fun x => ((‖b x‖ ^ r : ℝ) : ℂ))
  rw [lbr_muNorm_pow_norm hη hr (div_pos hp hr) (div_mul_cancel₀ p hr.ne') a,
    lbr_muNorm_pow_norm hη hr (div_pos hq hr) (div_mul_cancel₀ q hr.ne') b,
    ← Real.mul_rpow (lbr_muNorm_nonneg hη a) (lbr_muNorm_nonneg hη b)] at h
  have hl : η * ∑ x, ‖(((‖a x‖ ^ r : ℝ)) : ℂ)‖ * ‖(((‖b x‖ ^ r : ℝ)) : ℂ)‖ =
      muNorm l η r (fun x => a x * b x) ^ r := by
    rw [lbr_muNorm_rpow hη hr]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hl] at h
  have hn := lbr_muNorm_nonneg (p := r) hη (fun x => a x * b x)
  have hm := mul_nonneg (lbr_muNorm_nonneg (p := p) hη a) (lbr_muNorm_nonneg (p := q) hη b)
  exact (Real.rpow_le_rpow_iff hn hm hr).1 h

/-- `‖f‖_{n,μ}^n = η∑_j|f_j|^n` for `η ≥ 0` and a natural exponent `n ≠ 0`. -/
private theorem lbr_muNorm_pow {η : ℝ} (hη : 0 ≤ η) {p : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hp : p = n) (f : Site l → ℂ) : muNorm l η p f ^ n = η * ∑ j, ‖f j‖ ^ n := by
  subst hp
  unfold muNorm
  have h0 : 0 ≤ η * ∑ j, ‖f j‖ ^ (n : ℝ) :=
    mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [one_div, Real.rpow_inv_natCast_pow h0 hn]
  simp only [Real.rpow_natCast]

/-- `‖f‖_{2,μ} = √(η∑_j|f_j|²)`. -/
private lemma lbr_muNorm_two {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 2 f = Real.sqrt (η * ∑ j, ‖f j‖ ^ 2) := by
  rw [← lbr_muNorm_pow hη (p := 2) (n := 2) (by norm_num) (by norm_num) f,
    Real.sqrt_sq (lbr_muNorm_nonneg hη f)]

/-- Hölder's inequality for a cube: `η∑_j|w_j|³|v_j| ≤ ‖w‖_{4,μ}³‖v‖_{4,μ}`. -/
private lemma lbr_holder3 {η : ℝ} (hη : 0 ≤ η) (w v : Site l → ℂ) :
    η * ∑ j, ‖w j‖ ^ 3 * ‖v j‖ ≤ muNorm l η 4 w ^ 3 * muNorm l η 4 v := by
  have hc : (4 / 3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := hls_mu_holder hη hc (fun j => ((‖w j‖ ^ (3 : ℝ) : ℝ) : ℂ)) v
  rw [lbr_muNorm_pow_norm hη (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 4 / 3)
    (by norm_num : (4 / 3 : ℝ) * 3 = 4) w] at h
  simp only [Real.rpow_ofNat] at h
  have e : ∀ j, ‖(((‖w j‖ ^ 3 : ℝ)) : ℂ)‖ = ‖w j‖ ^ 3 := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  simp only [e] at h
  exact h

/-- Hölder's inequality in `L²(μ)`: `η∑_j|a_j||b_j| ≤ ‖a‖_{2,μ}‖b‖_{2,μ}`. -/
private lemma lbr_holder2 {η : ℝ} (hη : 0 ≤ η) (a b : Site l → ℂ) :
    η * ∑ j, ‖a j‖ * ‖b j‖ ≤ muNorm l η 2 a * muNorm l η 2 b :=
  hls_mu_holder hη Real.HolderConjugate.two_two a b

/-- `X ≤ K√X` with `X ≥ 0` gives `X ≤ K²`. -/
private lemma lbr_le_sq {X K : ℝ} (hX : 0 ≤ X) (h : X ≤ K * Real.sqrt X) : X ≤ K ^ 2 := by
  have hs := Real.sq_sqrt hX
  rcases (Real.sqrt_nonneg X).eq_or_lt with h0 | h0
  · have : X = 0 := by rw [← hs, ← h0]; ring
    rw [this]; positivity
  · have : Real.sqrt X ≤ K := by
      have : Real.sqrt X * Real.sqrt X ≤ K * Real.sqrt X := by nlinarith
      exact le_of_mul_le_mul_right this h0
    nlinarith

/-- `‖Su‖_{2,μ} ≤ C_S√η|u|` for `‖S‖ ≤ C_S` and a real vector `u`. -/
private lemma lbr_Su {η CS : ℝ} (hη : 0 ≤ η) (hCS : 0 ≤ CS) {S : Matrix (Site l) (Site l) ℂ}
    (hS : OpNormLe S CS) (u : Site l → ℝ) :
    muNorm l η 2 (S *ᵥ fun y => (u y : ℂ)) ≤ CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2) := by
  rw [lbr_muNorm_two hη]
  have h := hS (fun y => (u y : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  calc Real.sqrt (η * ∑ j, ‖(S *ᵥ fun y => (u y : ℂ)) j‖ ^ 2)
      ≤ Real.sqrt (η * (CS ^ 2 * ∑ y, u y ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hη)
    _ = CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2) := by
        rw [show η * (CS ^ 2 * ∑ y, u y ^ 2) = CS ^ 2 * (η * ∑ y, u y ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCS, Real.sqrt_mul hη, mul_assoc]


/-- The directional sum: for a real vector `u`, `∑_y u_y(−G diag(Se_y)G)_{jx} = −(G(Su·g_x))_j`. -/
private lemma lbr_dir (G S : Matrix (Site l) (Site l) ℂ) (u : Site l → ℝ) (j x : Site l) :
    ∑ y, (u y : ℂ) * -(G * diagonal (fun i => S i y) * G) j x =
      -(G *ᵥ fun i => (S *ᵥ fun y => (u y : ℂ)) i * G i x) j := by
  have e : ∀ y, (G * diagonal (fun i => S i y) * G) j x = ∑ i, G j i * S i y * G i x := by
    intro y
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  simp only [e, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_neg,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_)
  ring

/-- `∑_y u_y·4η∑_j c_jRe(z_jD_y(j)) = 4η∑_j c_jRe(z_j∑_y u_yD_y(j))` for real `u_y`, `c_j`. -/
private lemma lbr_lin (η : ℝ) (c : Site l → ℝ) (zc : Site l → ℂ) (D : Site l → Site l → ℂ)
    (u : Site l → ℝ) (k : ℝ) :
    ∑ y, u y * (k * η * ∑ j, c j * (zc j * D y j).re) =
      k * η * ∑ j, c j * (zc j * ∑ y, (u y : ℂ) * D y j).re := by
  simp only [Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show zc j * ((u y : ℂ) * D y j) = (u y : ℂ) * (zc j * D y j) by ring,
    Complex.re_ofReal_mul]
  ring

/-- The `μ`-operator of `G` on `f`: `η(Gf)_j`. -/
private lemma lbr_muApply (η : ℝ) (G : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ) (j : Site l) :
    muApply l η G f j = (η : ℂ) * (G *ᵥ f) j := rfl

omit [NeZero l] in
/-- The split `f = p h` of a function dominated by `C_P p`: `h = f/p` off the zeros of `p`. -/
private lemma lbr_split {CP : ℝ} (hCP : 0 ≤ CP) {p : Site l → ℝ} {g v : Site l → ℂ}
    (hP : ∀ j, ‖g j‖ ≤ CP * p j) :
    ∃ h : Site l → ℂ, (∀ j, (p j : ℂ) * h j = v j * g j) ∧ ∀ j, ‖h j‖ ≤ CP * ‖v j‖ := by
  classical
  refine ⟨fun j => if p j = 0 then 0 else v j * g j / (p j : ℂ), fun j => ?_, fun j => ?_⟩
  · by_cases hp : p j = 0
    · have : g j = 0 := norm_le_zero_iff.mp (by simpa [hp] using hP j)
      simp [hp, this]
    · simp only [hp, ite_false]
      field_simp [Complex.ofReal_ne_zero.mpr hp]
  · by_cases hp : p j = 0
    · simp only [hp, ite_true, norm_zero]
      positivity
    · simp only [hp, ite_false, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpa : 0 < |p j| := abs_pos.mpr hp
      rw [div_le_iff₀ hpa]
      have h1 : ‖g j‖ ≤ CP * |p j| :=
        (hP j).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hCP)
      calc ‖v j‖ * ‖g j‖ ≤ ‖v j‖ * (CP * |p j|) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = CP * ‖v j‖ * |p j| := by ring

/-- The noise of `‖w_x‖⁴_{4,μ}` in a real direction `u`: with `D_y = −G diag(Se_y)G`,
`‖w_x‖_{4,μ} ≤ L`, `|F_jx| ≤ C_Pp_x(j)`, `‖S‖ ≤ C_S`, `‖𝖠‖_{4/3→4} ≤ c_A` and
`‖𝖠p_x‖_{2→4} ≤ c_B`, the sum `∑_y u_y·4η∑_j|w_j|²Re(w̄_jD_y(j, x))` is at most
`4L³C_S(C_Pc_B + c_AL)|u|/√η`. -/
private lemma lbr_dirL {η CS CP cA cB L : ℝ} (hη : 0 < η) (hCS : 0 ≤ CS) (hCP : 0 ≤ CP)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hL : 0 ≤ L)
    (G S F : Matrix (Site l) (Site l) ℂ) (p : Site l → ℝ) (x : Site l)
    (hw : muNorm l η 4 (fun j => G j x - F j x) ≤ L)
    (hP : ∀ j, ‖F j x‖ ≤ CP * p j) (hS : OpNormLe S CS)
    (hA : MuBounded l η (4 / 3) 4 cA G) (hB : MuBounded l η 2 4 cB (weightedKernel l 1 p G))
    (u : Site l → ℝ) :
    ∑ y, u y * (4 * η * ∑ j, ‖G j x - F j x‖ ^ 2 *
      (starRingEnd ℂ (G j x - F j x) * -(G * diagonal (fun i => S i y) * G) j x).re) ≤
      4 * L ^ 3 * CS * (CP * cB + cA * L) / Real.sqrt η * Real.sqrt (∑ y, u y ^ 2) := by
  set w : Site l → ℂ := fun j => G j x - F j x with hwdef
  set v : Site l → ℂ := S *ᵥ fun y => (u y : ℂ) with hvdef
  have hη0 := hη.le
  rw [lbr_lin η (fun j => ‖w j‖ ^ 2) (fun j => starRingEnd ℂ (w j))
    (fun y j => -(G * diagonal (fun i => S i y) * G) j x) u 4]
  simp only [lbr_dir]
  -- the pieces
  obtain ⟨h, hh, hhn⟩ := lbr_split (v := v) hCP hP
  set f1 : Site l → ℂ := fun i => v i * w i with hf1
  set V0 := muApply l η (weightedKernel l 1 p G) h with hV0
  set V1 := muApply l η G f1 with hV1
  have hsplit : ∀ j, (η : ℂ) * (G *ᵥ fun i => v i * G i x) j = V0 j + V1 j := by
    intro j
    simp only [hV0, hV1, muApply, weightedKernel, Matrix.of_apply, Matrix.mulVec, dotProduct,
      ← mul_add, ← Finset.sum_add_distrib, Pi.one_apply, Complex.ofReal_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc (G j i), hh i, hf1, hwdef]
    ring
  have hSu := lbr_Su hη0 hCS hS u
  have hvn : muNorm l η 2 v ≤ CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2) := hSu
  have hV0n : muNorm l η 4 V0 ≤ cB * (CP * (CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2))) :=
    (hB h).trans (mul_le_mul_of_nonneg_left ((lbr_muNorm_le hη0 (by norm_num) hCP hhn).trans
      (mul_le_mul_of_nonneg_left hvn hCP)) hcB)
  have hV1n : muNorm l η 4 V1 ≤ cA * ((CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2)) * L) := by
    refine (hA f1).trans (mul_le_mul_of_nonneg_left ?_ hcA)
    refine (lbr_holder (r := 4 / 3) (p := 2) (q := 4) hη0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) v w).trans ?_
    exact mul_le_mul hvn hw (lbr_muNorm_nonneg hη0 _) (by positivity)
  have hw3 : muNorm l η 4 w ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (lbr_muNorm_nonneg hη0 _) hw 3
  -- the main estimate
  have hterm : ∀ j, ‖w j‖ ^ 2 * (starRingEnd ℂ (w j) *
      -(G *ᵥ fun i => v i * G i x) j).re ≤ ‖w j‖ ^ 3 * (‖V0 j‖ + ‖V1 j‖) / η := by
    intro j
    have e1 : ‖(G *ᵥ fun i => v i * G i x) j‖ = ‖V0 j + V1 j‖ / η := by
      rw [← hsplit j, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      field_simp
    have e2 := Complex.re_le_norm (starRingEnd ℂ (w j) * -(G *ᵥ fun i => v i * G i x) j)
    rw [norm_mul, norm_neg, RCLike.norm_conj, e1] at e2
    calc ‖w j‖ ^ 2 * _ ≤ ‖w j‖ ^ 2 * (‖w j‖ * (‖V0 j + V1 j‖ / η)) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ ≤ ‖w j‖ ^ 2 * (‖w j‖ * ((‖V0 j‖ + ‖V1 j‖) / η)) := by
          gcongr
          exact norm_add_le _ _
      _ = _ := by ring
  have hsum : η * ∑ j, ‖w j‖ ^ 3 * (‖V0 j‖ + ‖V1 j‖) ≤
      L ^ 3 * (muNorm l η 4 V0 + muNorm l η 4 V1) := by
    have e : η * ∑ j, ‖w j‖ ^ 3 * (‖V0 j‖ + ‖V1 j‖) =
        η * (∑ j, ‖w j‖ ^ 3 * ‖V0 j‖) + η * ∑ j, ‖w j‖ ^ 3 * ‖V1 j‖ := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp only [mul_add]
    rw [e, mul_add]
    have h0 := lbr_holder3 hη0 w V0
    have h1 := lbr_holder3 hη0 w V1
    have n0 := lbr_muNorm_nonneg (p := 4) hη0 V0
    have n1 := lbr_muNorm_nonneg (p := 4) hη0 V1
    nlinarith [mul_le_mul_of_nonneg_right hw3 n0, mul_le_mul_of_nonneg_right hw3 n1]
  have hsη : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη0
  have hsη0 : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  calc 4 * η * ∑ j, ‖w j‖ ^ 2 * (starRingEnd ℂ (w j) * -(G *ᵥ fun i => v i * G i x) j).re
      ≤ 4 * η * ∑ j, ‖w j‖ ^ 3 * (‖V0 j‖ + ‖V1 j‖) / η :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by positivity)
    _ = 4 / η * (η * ∑ j, ‖w j‖ ^ 3 * (‖V0 j‖ + ‖V1 j‖)) := by
        rw [← Finset.sum_div]; field_simp
    _ ≤ 4 / η * (L ^ 3 * (muNorm l η 4 V0 + muNorm l η 4 V1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 4 / η * (L ^ 3 * (cB * (CP * (CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2))) +
          cA * ((CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2)) * L))) := by
        gcongr
    _ = _ := by
        have e : (4 : ℝ) / η = 4 / (Real.sqrt η * Real.sqrt η) := by rw [hsη]
        rw [e]
        field_simp

/-- The noise of `‖p_ow_x‖²_{2,μ}` in a real direction `u`: with `D_y = −G diag(Se_y)G`,
`‖w_x‖_{4,μ} ≤ L`, `‖p_ow_x‖_{2,μ} ≤ H`, `|F_jx| ≤ C_Pp_x(j)`, `‖S‖ ≤ C_S`,
`‖p_o𝖠p_x‖ ≤ U` and `‖p_o𝖠‖_{4/3→2} ≤ c_B`, the sum
`∑_y u_y·2η∑_j p_o(j)²Re(w̄_jD_y(j, x))` is at most `2HC_S(C_PU + c_BL)|u|/√η`. -/
private lemma lbr_dirH {η CS CP U cB L H : ℝ} (hη : 0 < η) (hCS : 0 ≤ CS) (hCP : 0 ≤ CP)
    (hU : 0 ≤ U) (hcB : 0 ≤ cB) (hH : 0 ≤ H)
    (G S F : Matrix (Site l) (Site l) ℂ) (p q : Site l → ℝ) (x : Site l)
    (hw : muNorm l η 4 (fun j => G j x - F j x) ≤ L)
    (hwH : muNorm l η 2 (fun j => (q j : ℂ) * (G j x - F j x)) ≤ H)
    (hP : ∀ j, ‖F j x‖ ≤ CP * p j) (hS : OpNormLe S CS)
    (hU' : MuBounded l η 2 2 U (weightedKernel l q p G))
    (hB : MuBounded l η (4 / 3) 2 cB (weightedKernel l q 1 G))
    (u : Site l → ℝ) :
    ∑ y, u y * (2 * η * ∑ j, q j ^ 2 *
      (starRingEnd ℂ (G j x - F j x) * -(G * diagonal (fun i => S i y) * G) j x).re) ≤
      2 * H * CS * (CP * U + cB * L) / Real.sqrt η * Real.sqrt (∑ y, u y ^ 2) := by
  set w : Site l → ℂ := fun j => G j x - F j x with hwdef
  set v : Site l → ℂ := S *ᵥ fun y => (u y : ℂ) with hvdef
  have hη0 := hη.le
  rw [lbr_lin η (fun j => q j ^ 2) (fun j => starRingEnd ℂ (w j))
    (fun y j => -(G * diagonal (fun i => S i y) * G) j x) u 2]
  simp only [lbr_dir]
  obtain ⟨h, hh, hhn⟩ := lbr_split (v := v) hCP hP
  set f1 : Site l → ℂ := fun i => v i * w i with hf1
  set W0 := muApply l η (weightedKernel l q p G) h with hW0
  set W1 := muApply l η (weightedKernel l q 1 G) f1 with hW1
  have hsplit : ∀ j, (η : ℂ) * ((q j : ℂ) * (G *ᵥ fun i => v i * G i x) j) = W0 j + W1 j := by
    intro j
    simp only [hW0, hW1, muApply, weightedKernel, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Pi.one_apply, Complex.ofReal_one]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : G i x = F i x + w i := by simp only [hwdef]; ring
    rw [hg, hf1]
    linear_combination (-(q j : ℂ) * G j i) * hh i
  have hvn : muNorm l η 2 v ≤ CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2) := lbr_Su hη0 hCS hS u
  have hW0n : muNorm l η 2 W0 ≤ U * (CP * (CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2))) :=
    (hU' h).trans (mul_le_mul_of_nonneg_left ((lbr_muNorm_le hη0 (by norm_num) hCP hhn).trans
      (mul_le_mul_of_nonneg_left hvn hCP)) hU)
  have hW1n : muNorm l η 2 W1 ≤ cB * ((CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2)) * L) := by
    refine (hB f1).trans (mul_le_mul_of_nonneg_left ?_ hcB)
    refine (lbr_holder (r := 4 / 3) (p := 2) (q := 4) hη0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) v w).trans ?_
    exact mul_le_mul hvn hw (lbr_muNorm_nonneg hη0 _) (by positivity)
  set qw : Site l → ℂ := fun j => (q j : ℂ) * w j with hqw
  have hterm : ∀ j, q j ^ 2 * (starRingEnd ℂ (w j) *
      -(G *ᵥ fun i => v i * G i x) j).re ≤ ‖qw j‖ * (‖W0 j‖ + ‖W1 j‖) / η := by
    intro j
    have e1 : ‖(q j : ℂ) * (G *ᵥ fun i => v i * G i x) j‖ = ‖W0 j + W1 j‖ / η := by
      rw [← hsplit j, norm_mul (η : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      field_simp
    have e2 := Complex.re_le_norm (starRingEnd ℂ (w j) * -(G *ᵥ fun i => v i * G i x) j)
    rw [norm_mul, norm_neg, RCLike.norm_conj] at e2
    have e3 : q j ^ 2 * (‖w j‖ * ‖(G *ᵥ fun i => v i * G i x) j‖) =
        ‖qw j‖ * ‖(q j : ℂ) * (G *ᵥ fun i => v i * G i x) j‖ := by
      simp only [hqw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [show q j ^ 2 = |q j| * |q j| by rw [← sq_abs]; ring]
      ring
    calc q j ^ 2 * _ ≤ q j ^ 2 * (‖w j‖ * ‖(G *ᵥ fun i => v i * G i x) j‖) :=
          mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
      _ = ‖qw j‖ * (‖W0 j + W1 j‖ / η) := by rw [e3, e1]
      _ ≤ ‖qw j‖ * ((‖W0 j‖ + ‖W1 j‖) / η) := by
          gcongr
          exact norm_add_le _ _
      _ = _ := by ring
  have hsum : η * ∑ j, ‖qw j‖ * (‖W0 j‖ + ‖W1 j‖) ≤
      H * (muNorm l η 2 W0 + muNorm l η 2 W1) := by
    have e : η * ∑ j, ‖qw j‖ * (‖W0 j‖ + ‖W1 j‖) =
        η * (∑ j, ‖qw j‖ * ‖W0 j‖) + η * ∑ j, ‖qw j‖ * ‖W1 j‖ := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp only [mul_add]
    rw [e, mul_add]
    have h0 := lbr_holder2 hη0 qw W0
    have h1 := lbr_holder2 hη0 qw W1
    have n0 := lbr_muNorm_nonneg (p := 2) hη0 W0
    have n1 := lbr_muNorm_nonneg (p := 2) hη0 W1
    nlinarith [mul_le_mul_of_nonneg_right hwH n0, mul_le_mul_of_nonneg_right hwH n1]
  have hsη : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη0
  have hsη0 : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  calc 2 * η * ∑ j, q j ^ 2 * (starRingEnd ℂ (w j) * -(G *ᵥ fun i => v i * G i x) j).re
      ≤ 2 * η * ∑ j, ‖qw j‖ * (‖W0 j‖ + ‖W1 j‖) / η :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by positivity)
    _ = 2 / η * (η * ∑ j, ‖qw j‖ * (‖W0 j‖ + ‖W1 j‖)) := by
        rw [← Finset.sum_div]; field_simp
    _ ≤ 2 / η * (H * (muNorm l η 2 W0 + muNorm l η 2 W1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 / η * (H * (U * (CP * (CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2))) +
          cB * ((CS * Real.sqrt η * Real.sqrt (∑ y, u y ^ 2)) * L))) := by
        gcongr
    _ = _ := by
        have e : (2 : ℝ) / η = 2 / (Real.sqrt η * Real.sqrt η) := by rw [hsη]
        rw [e]
        field_simp

/-- A real vector `a` with `∑_y u_ya_y ≤ K|u|` for `u = a` has `∑_y a_y² ≤ K²`. -/
private lemma lbr_sumsq {K : ℝ} (a : Site l → ℝ)
    (h : ∑ y, a y * a y ≤ K * Real.sqrt (∑ y, a y ^ 2)) : ∑ y, a y ^ 2 ≤ K ^ 2 := by
  refine lbr_le_sq (Finset.sum_nonneg fun y _ => sq_nonneg _) ?_
  simpa only [sq] using h

/-- `‖Zg‖_{2,μ} ≤ z_b‖g‖_{2,μ}` for `‖Z‖ ≤ z_b`. -/
private lemma lbr_Zg {η zb : ℝ} (hη : 0 ≤ η) (hzb : 0 ≤ zb) {Z : Matrix (Site l) (Site l) ℂ}
    (hZ : OpNormLe Z zb) (g : Site l → ℂ) :
    muNorm l η 2 (Z *ᵥ g) ≤ zb * Real.sqrt (η * ∑ i, ‖g i‖ ^ 2) := by
  rw [lbr_muNorm_two hη]
  calc Real.sqrt (η * ∑ j, ‖(Z *ᵥ g) j‖ ^ 2) ≤ Real.sqrt (η * (zb ^ 2 * ∑ i, ‖g i‖ ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hZ g) hη)
    _ = _ := by
        rw [show η * (zb ^ 2 * ∑ i, ‖g i‖ ^ 2) = zb ^ 2 * (η * ∑ i, ‖g i‖ ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hzb]

/-- The drift of `‖w_x‖⁴_{4,μ}` for `D_{jx} = c(G𝒵G)_{jx}`, `c ≥ 0`: with `‖w_x‖_{4,μ} ≤ L`,
`‖𝒵‖ ≤ z_b` and `‖𝖠‖_{2→4} ≤ c_G`, it is at most `4(c/η)L³c_Gz_b‖g_x‖_{2,μ}`. -/
private lemma lbr_driftL {η c cG zb L : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (hcG : 0 ≤ cG)
    (hzb : 0 ≤ zb) (G Z F D : Matrix (Site l) (Site l) ℂ) (x : Site l)
    (hw : muNorm l η 4 (fun j => G j x - F j x) ≤ L)
    (hZ : OpNormLe Z zb) (hG : MuBounded l η 2 4 cG G)
    (hD : ∀ j, D j x = (c : ℂ) * (G *ᵥ (Z *ᵥ fun i => G i x)) j) :
    |4 * η * ∑ j, ‖G j x - F j x‖ ^ 2 * (starRingEnd ℂ (G j x - F j x) * D j x).re| ≤
      4 * (c / η) * L ^ 3 * (cG * (zb * Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2))) := by
  set w : Site l → ℂ := fun j => G j x - F j x with hwdef
  set V := muApply l η G (Z *ᵥ fun i => G i x) with hV
  have hη0 := hη.le
  have hL : 0 ≤ L := (lbr_muNorm_nonneg hη0 _).trans hw
  have hterm : ∀ j, |‖w j‖ ^ 2 * (starRingEnd ℂ (w j) * D j x).re| ≤
      c / η * (‖w j‖ ^ 3 * ‖V j‖) := by
    intro j
    have e1 : ‖D j x‖ = c / η * ‖V j‖ := by
      rw [hD j, hV, lbr_muApply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_pos hη]
      field_simp
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ‖w j‖ ^ 2 * |(starRingEnd ℂ (w j) * D j x).re|
        ≤ ‖w j‖ ^ 2 * ‖starRingEnd ℂ (w j) * D j x‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ = _ := by rw [norm_mul, RCLike.norm_conj, e1]; ring
  have hVn : muNorm l η 4 V ≤ cG * (zb * Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2)) :=
    (hG _).trans (mul_le_mul_of_nonneg_left (lbr_Zg hη0 hzb hZ _) hcG)
  have hw3 : muNorm l η 4 w ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (lbr_muNorm_nonneg hη0 _) hw 3
  have hh := lbr_holder3 hη0 w V
  have hn := lbr_muNorm_nonneg (p := 4) hη0 V
  calc |4 * η * ∑ j, ‖w j‖ ^ 2 * (starRingEnd ℂ (w j) * D j x).re|
      ≤ 4 * η * ∑ j, |‖w j‖ ^ 2 * (starRingEnd ℂ (w j) * D j x).re| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 4 * η * ∑ j, c / η * (‖w j‖ ^ 3 * ‖V j‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by positivity)
    _ = 4 * (c / η) * (η * ∑ j, ‖w j‖ ^ 3 * ‖V j‖) := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * (c / η) * (L ^ 3 * muNorm l η 4 V) := by
        refine mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hw3 hn
    _ ≤ _ := by
        rw [mul_assoc (4 * (c / η))]
        gcongr

/-- The drift of `‖p_ow_x‖²_{2,μ}` for `D_{jx} = c(G𝒵G)_{jx}`, `c ≥ 0`: with
`‖p_ow_x‖_{2,μ} ≤ H`, `‖𝒵‖ ≤ z_b` and `‖p_o𝖠‖ ≤ c_G`, it is at most
`2(c/η)Hc_Gz_b‖g_x‖_{2,μ}`. -/
private lemma lbr_driftH {η c cG zb H : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (hcG : 0 ≤ cG)
    (hzb : 0 ≤ zb) (G Z F D : Matrix (Site l) (Site l) ℂ) (q : Site l → ℝ) (x : Site l)
    (hwH : muNorm l η 2 (fun j => (q j : ℂ) * (G j x - F j x)) ≤ H)
    (hZ : OpNormLe Z zb) (hG : MuBounded l η 2 2 cG (weightedKernel l q 1 G))
    (hD : ∀ j, D j x = (c : ℂ) * (G *ᵥ (Z *ᵥ fun i => G i x)) j) :
    |2 * η * ∑ j, q j ^ 2 * (starRingEnd ℂ (G j x - F j x) * D j x).re| ≤
      2 * (c / η) * H * (cG * (zb * Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2))) := by
  set qw : Site l → ℂ := fun j => (q j : ℂ) * (G j x - F j x) with hqw
  set V := muApply l η (weightedKernel l q 1 G) (Z *ᵥ fun i => G i x) with hV
  have hη0 := hη.le
  have hterm : ∀ j, |q j ^ 2 * (starRingEnd ℂ (G j x - F j x) * D j x).re| ≤
      c / η * (‖qw j‖ * ‖V j‖) := by
    intro j
    have e1 : ‖(q j : ℂ) * D j x‖ = c / η * ‖V j‖ := by
      have eV : V j = (η : ℂ) * ((q j : ℂ) * (G *ᵥ (Z *ᵥ fun i => G i x)) j) := by
        simp only [hV, muApply, weightedKernel, Matrix.of_apply, Pi.one_apply,
          Complex.ofReal_one, mul_one]
        rw [Matrix.mulVec, dotProduct]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hD j, eV]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_pos hη]
      field_simp
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc q j ^ 2 * |(starRingEnd ℂ (G j x - F j x) * D j x).re|
        ≤ q j ^ 2 * ‖starRingEnd ℂ (G j x - F j x) * D j x‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)
      _ = ‖qw j‖ * ‖(q j : ℂ) * D j x‖ := by
          simp only [hqw, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
          rw [show q j ^ 2 = |q j| * |q j| by rw [← sq_abs]; ring]
          ring
      _ = _ := by rw [e1]; ring
  have hVn : muNorm l η 2 V ≤ cG * (zb * Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2)) :=
    (hG _).trans (mul_le_mul_of_nonneg_left (lbr_Zg hη0 hzb hZ _) hcG)
  have hh := lbr_holder2 hη0 qw V
  have hn := lbr_muNorm_nonneg (p := 2) hη0 V
  calc |2 * η * ∑ j, q j ^ 2 * (starRingEnd ℂ (G j x - F j x) * D j x).re|
      ≤ 2 * η * ∑ j, |q j ^ 2 * (starRingEnd ℂ (G j x - F j x) * D j x).re| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 2 * η * ∑ j, c / η * (‖qw j‖ * ‖V j‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by positivity)
    _ = 2 * (c / η) * (η * ∑ j, ‖qw j‖ * ‖V j‖) := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 * (c / η) * (H * muNorm l η 2 V) := by
        refine mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hwH hn
    _ ≤ _ := by
        rw [mul_assoc (2 * (c / η))]
        have hH : 0 ≤ H := (lbr_muNorm_nonneg hη0 _).trans hwH
        gcongr

/-! ### The injection bounds -/

/-- `‖f‖_{n,μ} ≤ L` gives `η∑_j|f_j|^n ≤ L^n` for a natural exponent `n ≠ 0`. -/
private lemma lbr_pow_le {η L : ℝ} (hη : 0 ≤ η) {p : ℝ} {n : ℕ} (hn : n ≠ 0) (hp : p = n)
    (f : Site l → ℂ) (h : muNorm l η p f ≤ L) : η * ∑ j, ‖f j‖ ^ n ≤ L ^ n := by
  rw [← lbr_muNorm_pow hη hn hp]
  exact pow_le_pow_left₀ (lbr_muNorm_nonneg hη f) h n

/-- Cauchy–Schwarz in `L²(μ)` for real functions: `η∑_ia_ib_i ≤ √(η∑a²)√(η∑b²)`. -/
private lemma lbr_cs {η : ℝ} (hη : 0 ≤ η) (a b : Site l → ℝ) :
    η * ∑ i, a i * b i ≤ Real.sqrt (η * ∑ i, a i ^ 2) * Real.sqrt (η * ∑ i, b i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt η * a i)
    (fun i => Real.sqrt η * b i)
  have hs : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη
  have hs' : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη
  simp only [mul_pow, hs, ← Finset.mul_sum] at h
  calc η * ∑ i, a i * b i = ∑ i, Real.sqrt η * a i * (Real.sqrt η * b i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by linear_combination (-(a i * b i)) * hs'
    _ ≤ _ := h

/-- `|G|² ≤ 2|F|² + 2|G − F|²`. -/
private lemma lbr_sq_split (g f : ℂ) : ‖g‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 2 * ‖g - f‖ ^ 2 := by
  have h := norm_add_le f (g - f)
  rw [add_sub_cancel] at h
  have h0 := norm_nonneg g
  nlinarith [sq_nonneg (‖f‖ - ‖g - f‖), norm_nonneg f, norm_nonneg (g - f)]

/-- The injection bound of `‖p_ow_x‖²_{2,μ}`: with `∑_y|N_y(j, x)|² ≤ βC₁²∑_i|G_ji|²|G_ix|²`,
`G`, `F` symmetric, `|F_ix| ≤ C_Pp_x(i)`, the profile bounds of (12.7) and the tests (13.18) at
levels `L, H`, `η∑_jp_o(j)²∑_y|N_y(j, x)|² ≤ 4C₁²(β/η)Y(C₀^{3/2} + C_P²C₀H² + C₀L² + C₀L⁴)`. -/
private lemma lbr_injH {η β Y C₁ C₀ CP L H : ℝ} (hη : 0 < η) (hβ : 0 ≤ β) (hY : 1 ≤ Y)
    (hC₀ : 0 ≤ C₀) (hL : 1 ≤ L)
    (G F : Matrix (Site l) (Site l) ℂ) (N : Site l → Matrix (Site l) (Site l) ℂ)
    (q p : Site l → ℝ) (x : Site l)
    (hGs : ∀ a b, G b a = G a b) (hFs : ∀ a b, F b a = F a b)
    (hP : ∀ i, ‖F i x‖ ≤ CP * p i)
    (hp2 : η * ∑ i, p i ^ 2 ≤ C₀ * Y) (hq2 : η * ∑ i, q i ^ 2 ≤ C₀ * Y)
    (hq4 : η * ∑ i, q i ^ 4 ≤ C₀ * Y)
    (hFF : η * ∑ j, (η * ∑ i, ‖F x i‖ ^ 2 * ‖F i j‖ ^ 2) ^ 2 ≤ C₀ ^ 2 * Y)
    (hFq : η * ∑ j, (η * ∑ i, ‖F j i‖ ^ 2 * q i ^ 2) ^ 2 ≤ C₀ ^ 2 * Y)
    (hWL : ∀ i, η * ∑ j, ‖G j i - F j i‖ ^ 4 ≤ L ^ 4)
    (hWH : ∀ i, η * ∑ j, q j ^ 2 * ‖G j i - F j i‖ ^ 2 ≤ H ^ 2)
    (hN : ∀ j, ∑ y, ‖N y j x‖ ^ 2 ≤ β * C₁ ^ 2 * ∑ i, ‖G j i‖ ^ 2 * ‖G i x‖ ^ 2) :
    η * ∑ j, q j ^ 2 * ∑ y, ‖N y j x‖ ^ 2 ≤
      4 * C₁ ^ 2 * (β / η) * Y *
        (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ * H ^ 2 + C₀ * L ^ 2 + C₀ * L ^ 4) := by
  have hη0 := hη.le
  set f2 : Site l → Site l → ℝ := fun j i => ‖F j i‖ ^ 2 with hf2
  set w2 : Site l → Site l → ℝ := fun j i => ‖G j i - F j i‖ ^ 2 with hw2
  have hf2s : ∀ a b, f2 b a = f2 a b := fun a b => by simp only [hf2, hFs]
  have hw2s : ∀ a b, w2 b a = w2 a b := fun a b => by simp only [hw2, hFs, hGs]
  have hf0 : ∀ a b, 0 ≤ f2 a b := fun a b => sq_nonneg _
  have hw0 : ∀ a b, 0 ≤ w2 a b := fun a b => sq_nonneg _
  have hg : ∀ a b, ‖G a b‖ ^ 2 ≤ 2 * (f2 a b + w2 a b) := fun a b => by
    have := lbr_sq_split (G a b) (F a b); simp only [hf2, hw2]; linarith
  -- the four sums
  set FF := η * ∑ j, q j ^ 2 * (η * ∑ i, f2 j i * f2 i x) with hFFd
  set WF := η * ∑ j, q j ^ 2 * (η * ∑ i, w2 j i * f2 i x) with hWFd
  set FW := η * ∑ j, q j ^ 2 * (η * ∑ i, f2 j i * w2 i x) with hFWd
  set WW := η * ∑ j, q j ^ 2 * (η * ∑ i, w2 j i * w2 i x) with hWWd
  have hstep : η * ∑ j, q j ^ 2 * ∑ y, ‖N y j x‖ ^ 2 ≤
      4 * C₁ ^ 2 * (β / η) * (FF + WF + FW + WW) := by
    have e : 4 * C₁ ^ 2 * (β / η) * (FF + WF + FW + WW) =
        η * ∑ j, q j ^ 2 * (β * C₁ ^ 2 * ∑ i, 4 * ((f2 j i + w2 j i) * (f2 i x + w2 i x))) := by
      simp only [hFFd, hWFd, hFWd, hWWd, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hη0
    refine mul_le_mul_of_nonneg_left ((hN j).trans ?_) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    have h1 := hg j i
    have h2 := hg i x
    calc ‖G j i‖ ^ 2 * ‖G i x‖ ^ 2 ≤ (2 * (f2 j i + w2 j i)) * (2 * (f2 i x + w2 i x)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by linarith [hf0 j i, hw0 j i])
      _ = _ := by ring
  -- `FF`
  have hFFb : FF ≤ C₀ * Real.sqrt C₀ * Y := by
    refine le_of_mul_le_mul_right ?_ hη
    have e : FF = η * ∑ j, q j ^ 2 * (η * ∑ i, ‖F x i‖ ^ 2 * ‖F i j‖ ^ 2) := by
      simp only [hFFd]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hf2]
      rw [hFs j i, hFs i x]
      ring
    have hcs := lbr_cs hη0 (fun j => q j ^ 2) (fun j => η * ∑ i, ‖F x i‖ ^ 2 * ‖F i j‖ ^ 2)
    have hq4' : η * ∑ j, (q j ^ 2) ^ 2 ≤ C₀ * Y := by
      simpa only [← pow_mul] using hq4
    have h1 := Real.sqrt_le_sqrt hq4'
    have h2 := Real.sqrt_le_sqrt hFF
    have hY0 : 0 ≤ Y := by linarith
    calc FF * η = η * (η * ∑ j, q j ^ 2 * (η * ∑ i, ‖F x i‖ ^ 2 * ‖F i j‖ ^ 2)) := by
          rw [e]; ring
      _ ≤ η * (Real.sqrt (C₀ * Y) * Real.sqrt (C₀ ^ 2 * Y)) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) hη0
          exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = C₀ * Real.sqrt C₀ * Y * η := by
          rw [Real.sqrt_mul hC₀, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC₀]
          have := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ Y)
          linear_combination (η * C₀ * Real.sqrt C₀) * this
  -- `WF`
  have hWFb : WF ≤ CP ^ 2 * C₀ * H ^ 2 * Y := by
    refine le_of_mul_le_mul_right ?_ hη
    have e : WF = η * ∑ i, f2 i x * (η * ∑ j, q j ^ 2 * w2 j i) := by
      simp only [hWFd, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hb : ∀ i, f2 i x * (η * ∑ j, q j ^ 2 * w2 j i) ≤ CP ^ 2 * p i ^ 2 * H ^ 2 := fun i => by
      have h1 : f2 i x ≤ CP ^ 2 * p i ^ 2 := by
        simp only [hf2]
        have := hP i
        have := norm_nonneg (F i x)
        nlinarith
      exact mul_le_mul h1 (hWH i) (by positivity) (by positivity)
    calc WF * η = η * (η * ∑ i, f2 i x * (η * ∑ j, q j ^ 2 * w2 j i)) := by rw [e]; ring
      _ ≤ η * (η * ∑ i, CP ^ 2 * p i ^ 2 * H ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => hb i) hη0) hη0
      _ = η * (CP ^ 2 * H ^ 2 * (η * ∑ i, p i ^ 2)) := by
          have : ∑ i, CP ^ 2 * p i ^ 2 * H ^ 2 = CP ^ 2 * H ^ 2 * ∑ i, p i ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; ring
      _ ≤ η * (CP ^ 2 * H ^ 2 * (C₀ * Y)) := by gcongr
      _ = CP ^ 2 * C₀ * H ^ 2 * Y * η := by ring
  -- `FW`
  have hFWb : FW ≤ C₀ * L ^ 2 * Y := by
    refine le_of_mul_le_mul_right ?_ hη
    have e : FW = η * ∑ i, w2 i x * (η * ∑ j, ‖F i j‖ ^ 2 * q j ^ 2) := by
      simp only [hFWd, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [hf2]
      rw [hFs j i]
      ring
    have hcs := lbr_cs hη0 (fun i => w2 i x) (fun i => η * ∑ j, ‖F i j‖ ^ 2 * q j ^ 2)
    have hw4 : η * ∑ i, w2 i x ^ 2 ≤ (L ^ 2) ^ 2 := by
      simpa only [hw2, ← pow_mul] using hWL x
    have h1 := Real.sqrt_le_sqrt hw4
    have h2 := Real.sqrt_le_sqrt hFq
    rw [Real.sqrt_sq (by positivity)] at h1
    have hY0 : 0 ≤ Y := by linarith
    have hsY : Real.sqrt Y ≤ Y := by
      rw [Real.sqrt_le_left hY0]
      nlinarith
    calc FW * η = η * (η * ∑ i, w2 i x * (η * ∑ j, ‖F i j‖ ^ 2 * q j ^ 2)) := by rw [e]; ring
      _ ≤ η * (L ^ 2 * Real.sqrt (C₀ ^ 2 * Y)) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) hη0
          exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = η * (C₀ * L ^ 2 * Real.sqrt Y) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC₀]; ring
      _ ≤ η * (C₀ * L ^ 2 * Y) := by gcongr
      _ = C₀ * L ^ 2 * Y * η := by ring
  -- `WW`
  have hWWb : WW ≤ C₀ * L ^ 4 * Y := by
    refine le_of_mul_le_mul_right ?_ hη
    have hb : ∀ j, η * ∑ i, w2 j i * w2 i x ≤ L ^ 4 := fun j => by
      have hcs := lbr_cs hη0 (fun i => w2 j i) (fun i => w2 i x)
      have hw4 : ∀ k, η * ∑ i, w2 i k ^ 2 ≤ (L ^ 2) ^ 2 := fun k => by
        simpa only [hw2, ← pow_mul] using hWL k
      have h1 : η * ∑ i, w2 j i ^ 2 ≤ (L ^ 2) ^ 2 := by
        have := hw4 j
        simpa only [hw2s] using this
      have e1 := Real.sqrt_le_sqrt h1
      have e2 := Real.sqrt_le_sqrt (hw4 x)
      rw [Real.sqrt_sq (by positivity)] at e1 e2
      calc η * ∑ i, w2 j i * w2 i x ≤ L ^ 2 * L ^ 2 :=
            hcs.trans (mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity))
        _ = L ^ 4 := by ring
    calc WW * η = η * (η * ∑ j, q j ^ 2 * (η * ∑ i, w2 j i * w2 i x)) := by rw [hWWd]; ring
      _ ≤ η * (η * ∑ j, q j ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (sq_nonneg _)) hη0) hη0
      _ = η * (L ^ 4 * (η * ∑ j, q j ^ 2)) := by
          have : ∑ j, q j ^ 2 * L ^ 4 = L ^ 4 * ∑ j, q j ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; ring
      _ ≤ η * (L ^ 4 * (C₀ * Y)) := by gcongr
      _ = C₀ * L ^ 4 * Y * η := by ring
  refine hstep.trans ?_
  have hsum : FF + WF + FW + WW ≤
      Y * (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ * H ^ 2 + C₀ * L ^ 2 + C₀ * L ^ 4) := by
    linarith
  calc 4 * C₁ ^ 2 * (β / η) * (FF + WF + FW + WW)
      ≤ 4 * C₁ ^ 2 * (β / η) *
          (Y * (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ * H ^ 2 + C₀ * L ^ 2 + C₀ * L ^ 4)) := by
        gcongr
    _ = _ := by ring

/-- The injection bound of `‖w_x‖⁴_{4,μ}`: with `∑_y|N_y(j, x)|² ≤ βC₁²∑_i|G_ji|²|G_ix|²`,
`F` symmetric, `|F_ix| ≤ C_Pp_x(i)`, the profile bounds of (12.7), the test (13.18) at level `L`
and the form bound `η∑_{ij}f_i β|G_ij|² f_j ≤ Q` at `f = |w_x|²`, the injection is at most
`12C₁²(Q + 2(β/η)(C₀L²√Y + C_P²C₀L⁴Y))`. -/
private lemma lbr_injL {η β Y C₁ C₀ CP L Q : ℝ} (hη : 0 < η) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (G F : Matrix (Site l) (Site l) ℂ) (N : Site l → Matrix (Site l) (Site l) ℂ)
    (p : Site l → ℝ) (x : Site l) (hFs : ∀ a b, F b a = F a b)
    (hP : ∀ i, ‖F i x‖ ≤ CP * p i) (hp2 : η * ∑ i, p i ^ 2 ≤ C₀ * Y)
    (hFF : η * ∑ j, (η * ∑ i, ‖F x i‖ ^ 2 * ‖F i j‖ ^ 2) ^ 2 ≤ C₀ ^ 2 * Y)
    (hWL : ∀ i, η * ∑ j, ‖G j i - F j i‖ ^ 4 ≤ L ^ 4)
    (hN : ∀ j, ∑ y, ‖N y j x‖ ^ 2 ≤ β * C₁ ^ 2 * ∑ i, ‖G j i‖ ^ 2 * ‖G i x‖ ^ 2)
    (hQ : η * ∑ i, ∑ j, ‖G i x - F i x‖ ^ 2 * (β * ‖G i j‖ ^ 2) * ‖G j x - F j x‖ ^ 2 ≤ Q) :
    6 * η * ∑ j, ‖G j x - F j x‖ ^ 2 * ∑ y, ‖N y j x‖ ^ 2 ≤
      12 * C₁ ^ 2 * (Q + 2 * (β / η) * (C₀ * L ^ 2 * Real.sqrt Y + CP ^ 2 * C₀ * L ^ 4 * Y)) := by
  have hη0 := hη.le
  set f : Site l → ℝ := fun j => ‖G j x - F j x‖ ^ 2 with hf
  set f2 : Site l → Site l → ℝ := fun j i => ‖F j i‖ ^ 2 with hf2
  set w2 : Site l → Site l → ℝ := fun j i => ‖G j i - F j i‖ ^ 2 with hw2
  have hf0 : ∀ j, 0 ≤ f j := fun j => sq_nonneg _
  have hf20 : ∀ a b, 0 ≤ f2 a b := fun a b => sq_nonneg _
  have hw0 : ∀ a b, 0 ≤ w2 a b := fun a b => sq_nonneg _
  have hfL : Real.sqrt (η * ∑ j, f j ^ 2) ≤ L ^ 2 := by
    have h : η * ∑ j, f j ^ 2 ≤ (L ^ 2) ^ 2 := by simpa only [hf, ← pow_mul] using hWL x
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by positivity)] at this
  set P := η * ∑ j, f j * (β * ∑ i, ‖G j i‖ ^ 2 * f2 i x) with hPd
  set Q' := η * ∑ j, f j * (β * ∑ i, ‖G j i‖ ^ 2 * f i) with hQd
  have hstep : 6 * η * ∑ j, f j * ∑ y, ‖N y j x‖ ^ 2 ≤ 12 * C₁ ^ 2 * (P + Q') := by
    have e : 12 * C₁ ^ 2 * (P + Q') =
        6 * η * ∑ j, f j * (β * C₁ ^ 2 * ∑ i, ‖G j i‖ ^ 2 * (2 * f2 i x + 2 * f i)) := by
      simp only [hPd, hQd, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e, mul_assoc 6 η, mul_assoc 6 η]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => ?_) hη0) (by norm_num)
    refine mul_le_mul_of_nonneg_left ((hN j).trans ?_) (hf0 j)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    have := lbr_sq_split (G i x) (F i x)
    exact mul_le_mul_of_nonneg_left (by simp only [hf, hf2]; linarith) (sq_nonneg _)
  have hQ'Q : Q' ≤ Q := by
    refine le_trans (le_of_eq ?_) hQ
    simp only [hQd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  -- the free part
  set A1 := η * ∑ j, f j * (η * ∑ i, f2 j i * f2 i x) with hA1
  set A2 := η * ∑ j, f j * (η * ∑ i, w2 j i * f2 i x) with hA2
  have hPA : P ≤ 2 * (β / η) * (A1 + A2) := by
    have e : 2 * (β / η) * (A1 + A2) =
        η * ∑ j, f j * (β * ∑ i, (2 * (f2 j i + w2 j i)) * f2 i x) := by
      simp only [hA1, hA2, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hη0
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => ?_) hβ) (hf0 j)
    have := lbr_sq_split (G j i) (F j i)
    exact mul_le_mul_of_nonneg_right (by simp only [hf2, hw2]; linarith) (hf20 i x)
  have hA1b : A1 ≤ C₀ * L ^ 2 * Real.sqrt Y := by
    have e : A1 = η * ∑ j, f j * (η * ∑ i, ‖F x i‖ ^ 2 * ‖F i j‖ ^ 2) := by
      simp only [hA1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hf2]
      rw [hFs j i, hFs i x]
      ring
    rw [e]
    refine (lbr_cs hη0 f _).trans ?_
    have h2 := Real.sqrt_le_sqrt hFF
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC₀] at h2
    calc Real.sqrt (η * ∑ j, f j ^ 2) *
          Real.sqrt (η * ∑ j, (η * ∑ i, ‖F x i‖ ^ 2 * ‖F i j‖ ^ 2) ^ 2)
        ≤ L ^ 2 * (C₀ * Real.sqrt Y) := mul_le_mul hfL h2 (Real.sqrt_nonneg _) (by positivity)
      _ = C₀ * L ^ 2 * Real.sqrt Y := by ring
  have hA2b : A2 ≤ CP ^ 2 * C₀ * L ^ 4 * Y := by
    have e : A2 = η * ∑ i, f2 i x * (η * ∑ j, f j * w2 j i) := by
      simp only [hA2, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hb : ∀ i, η * ∑ j, f j * w2 j i ≤ L ^ 4 := fun i => by
      refine (lbr_cs hη0 f (fun j => w2 j i)).trans ?_
      have h : η * ∑ j, w2 j i ^ 2 ≤ (L ^ 2) ^ 2 := by
        simpa only [hw2, ← pow_mul] using hWL i
      have h2 := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq (by positivity)] at h2
      calc Real.sqrt (η * ∑ j, f j ^ 2) * Real.sqrt (η * ∑ j, w2 j i ^ 2) ≤ L ^ 2 * L ^ 2 :=
            mul_le_mul hfL h2 (Real.sqrt_nonneg _) (by positivity)
        _ = L ^ 4 := by ring
    have hc : ∀ i, f2 i x ≤ CP ^ 2 * p i ^ 2 := fun i => by
      simp only [hf2]
      have := hP i
      have := norm_nonneg (F i x)
      nlinarith
    rw [e]
    calc η * ∑ i, f2 i x * (η * ∑ j, f j * w2 j i) ≤ η * ∑ i, CP ^ 2 * p i ^ 2 * L ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul (hc i) (hb i) (by positivity) (by positivity)) hη0
      _ = CP ^ 2 * L ^ 4 * (η * ∑ i, p i ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ CP ^ 2 * L ^ 4 * (C₀ * Y) := by gcongr
      _ = CP ^ 2 * C₀ * L ^ 4 * Y := by ring
  refine hstep.trans ?_
  have hβη : 0 ≤ 2 * (β / η) := by positivity
  have : P ≤ 2 * (β / η) * (C₀ * L ^ 2 * Real.sqrt Y + CP ^ 2 * C₀ * L ^ 4 * Y) :=
    hPA.trans (mul_le_mul_of_nonneg_left (add_le_add hA1b hA2b) hβη)
  have hC : 0 ≤ 12 * C₁ ^ 2 := by positivity
  nlinarith

/-- `(1 - e)A ≤ (1 - e')A` for `A ≥ 0` and `e' ≤ e`. -/
private lemma lbr_loewner_lo {A B : Matrix (Site l) (Site l) ℝ} {e e' : ℝ} (hA : LoewnerLe 0 A)
    (he : e' ≤ e) (h : LoewnerLe ((1 - e') • A) B) : LoewnerLe ((1 - e) • A) B := fun f => by
  have h1 := hA f
  have h2 := h f
  simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h1 h2 ⊢
  nlinarith

/-- `B ≤ (1 + e')A` gives `B ≤ (1 + e)A` for `A ≥ 0` and `e' ≤ e`. -/
private lemma lbr_loewner_hi {A B : Matrix (Site l) (Site l) ℝ} {e e' : ℝ} (hA : LoewnerLe 0 A)
    (he : e' ≤ e) (h : LoewnerLe B ((1 + e') • A)) : LoewnerLe B ((1 + e) • A) := fun f => by
  have h1 := hA f
  have h2 := h f
  simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h1 h2 ⊢
  nlinarith

/-- `t^{13/10} ≤ e^{t/3}` for `t ≥ 162`. -/
private lemma lbr_log_pow {t : ℝ} (ht : 162 ≤ t) : t ^ (1.3 : ℝ) ≤ Real.exp (t / 3) := by
  have ht1 : 1 ≤ t := by linarith
  have h1 : t ^ (1.3 : ℝ) ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have h2 := Real.pow_div_factorial_le_exp (x := t / 3) (by linarith) 3
  refine h1.trans ?_
  rw [Real.rpow_two]
  refine le_trans ?_ h2
  norm_num [Nat.factorial]
  nlinarith

/-- The error scale of (13.3) against `Y^{−.15}`: if `1 ≤ Y ≤ log 𝔪 ≤ Y/c_Y` and
`log 𝔪 ≥ 162`, then `Y^{−.45} + √((Y^{−1.3} + 𝔪^{−1/3})log 𝔪) ≤ (1 + √(1 + 1/c_Y))Y^{−.15}`. -/
private lemma lbr_delta {cY 𝔪 Y : ℝ} (hcY : 0 < cY) (h𝔪 : 0 < 𝔪) (hY : 1 ≤ Y)
    (hYl : Y ≤ Real.log 𝔪) (hlY : Real.log 𝔪 ≤ Y / cY) (h162 : 162 ≤ Real.log 𝔪) :
    Y ^ (-(0.45 : ℝ)) + Real.sqrt ((Y ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ≤
      (1 + Real.sqrt (1 + 1 / cY)) * Y ^ (-(0.15 : ℝ)) := by
  set t := Real.log 𝔪 with ht
  have hY0 : 0 < Y := by linarith
  have ht0 : 0 < t := by linarith
  have ha : Y ^ (-(0.45 : ℝ)) ≤ Y ^ (-(0.15 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hb : Y ^ (-(1.3 : ℝ)) * t ≤ Y ^ (-(0.3 : ℝ)) / cY := by
    have e : Y ^ (-(0.3 : ℝ)) = Y ^ (-(1.3 : ℝ)) * Y := by
      rw [← Real.rpow_add_one hY0.ne']; norm_num
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlY (by positivity)
  have hc : 𝔪 ^ (-(1 / 3 : ℝ)) * t ≤ Y ^ (-(0.3 : ℝ)) := by
    have e1 : 𝔪 ^ (-(1 / 3 : ℝ)) = Real.exp (-(t / 3)) := by
      rw [Real.rpow_def_of_pos h𝔪, ht]; ring_nf
    have h1 : t ^ (1.3 : ℝ) ≤ Real.exp (t / 3) := lbr_log_pow h162
    have e2 : t ^ (1.3 : ℝ) = t * t ^ (0.3 : ℝ) := by
      rw [show (1.3 : ℝ) = 0.3 + 1 by norm_num, Real.rpow_add_one ht0.ne', mul_comm]
    have e3 : t ^ (-(0.3 : ℝ)) = (t ^ (0.3 : ℝ))⁻¹ := Real.rpow_neg ht0.le _
    have hp : 0 < t ^ (0.3 : ℝ) := Real.rpow_pos_of_pos ht0 _
    have h2 : Real.exp (-(t / 3)) * t ≤ t ^ (-(0.3 : ℝ)) := by
      rw [e3, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
        le_div_iff₀ hp]
      linarith
    rw [e1]
    exact h2.trans (Real.rpow_le_rpow_of_nonpos hY0 hYl (by norm_num))
  have hsum : (Y ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * t ≤
      (1 + 1 / cY) * Y ^ (-(0.3 : ℝ)) := by
    have : Y ^ (-(0.3 : ℝ)) / cY = 1 / cY * Y ^ (-(0.3 : ℝ)) := by ring
    nlinarith
  have hsq : Real.sqrt (Y ^ (-(0.3 : ℝ))) = Y ^ (-(0.15 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]; norm_num
  have hd : Real.sqrt ((Y ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * t) ≤
      Real.sqrt (1 + 1 / cY) * Y ^ (-(0.15 : ℝ)) := by
    rw [← hsq, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsum
  linarith

/-- The counting matrix of the paper data is `β̃|G̃|^{∘2}` in terms of the branch data:
`Re 𝒫^♮_{ij} = remVar γ s · |G̃_{ij}|²` for `Y > 0`. -/
private lemma lbr_pNat {N E γ Y : ℝ} (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (i j : Site l) :
    (pNat (clData E γ Y p ν) i j).re =
      remVar γ p.2 * ‖(branchData N E γ (fun _ => ν) p).G i j‖ ^ 2 := by
  simp only [pNat, clData, branchData, Matrix.of_apply, Complex.ofReal_re, Matrix.smul_apply,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hY]
  field_simp

/-! ### The node data -/

/-- The free kernel is symmetric: `F_ba = F_ab`. -/
private lemma lbr_F_symm (z : ℂ) (a b : Site l) : freeKernel l z b a = freeKernel l z a b := by
  simp only [freeKernel, Matrix.of_apply]
  refine congrArg (fun t => ((l : ℂ) ^ 2)⁻¹ * t) ?_
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k => ?_
  simp only [Equiv.neg_apply, dispersion_neg]
  refine congrArg (fun t => t * _) ?_
  simp only [phase, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  rw [show k.1 * (b.1 - a.1) = -k.1 * (a.1 - b.1) by ring,
    show k.2 * (b.2 - a.2) = -k.2 * (a.2 - b.2) by ring]

set_option maxHeartbeats 1000000 in -- the window facts, the branch, the legs and the profile
/-- The data of `G̃` at a node in the window and the low ratio, at a state with
`0 ≤ s ≤ C_T log 𝔪` where the node conditions hold: `η = β̃TY`, `G̃` is symmetric with the
Ward bound, its noise is `−G̃ diag(Se_y)G̃` with `‖S‖ ≤ C_S` and squared size
`≤ β̃C₁²∑_i|G̃_ai|²|G̃_ib|²`, its drift is `e^{−s}ηG̃𝒵G̃`, the bounds (13.19) hold under the
tests (13.18), `|F_iu| ≤ C_Pp_u(i)`, and the profile bounds of (12.7) hold. -/
private lemma lbr_node (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCL : 4 ≤ CL)
    (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C₁ CS Cl CP C₀ 𝔪₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ CS ∧ 0 ≤ Cl ∧ 0 ≤ CP ∧ 0 ≤ C₀ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    let T := Real.exp p.2
    0 < z.im ∧ 1 ≤ m.im ∧ 0 < remVar (1 / 𝔪) p.2 ∧ z.im = remVar (1 / 𝔪) p.2 * (T * m.im) ∧
      (∀ a b, d.G b a = d.G a b) ∧ (∀ a, remVar (1 / 𝔪) p.2 * ∑ b, ‖d.G a b‖ ^ 2 ≤ 4) ∧
      (∀ a b y, lowBarrierGrid_d1 (fun q => Gf q a b) p y =
        -(d.G * diagonal (fun i => physS d i y) * d.G) a b) ∧ OpNormLe (physS d) CS ∧
      (∀ a b, genM (1 / 𝔪) Gf p a b =
        ((Real.exp (-p.2) * z.im : ℝ) : ℂ) * (d.G *ᵥ (physZ d m.im *ᵥ fun i => d.G i b)) a) ∧
      (∀ a b, ∑ y, ‖noiseM (1 / 𝔪) Gf p y a b‖ ^ 2 ≤
        remVar (1 / 𝔪) p.2 * C₁ ^ 2 * ∑ i, ‖d.G a i‖ ^ 2 * ‖d.G i b‖ ^ 2) ∧
      (∀ Lb Hb Ub : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → ColTests l z d.G Lb Hb Ub →
        MuBounded l z.im (4 / 3) 4 (Cl * T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ)) d.G ∧
        MuBounded l z.im 2 4 (Cl * Real.sqrt (T * (T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ)))) d.G ∧
        ∀ o, MuBounded l z.im 2 2 (Cl * Real.sqrt (T * Ub))
            (weightedKernel l (colProfile l z o) 1 d.G) ∧
          MuBounded l z.im (4 / 3) 2 (Cl * Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ))
            (weightedKernel l (colProfile l z o) 1 d.G) ∧
          MuBounded l z.im 2 4 (Cl * Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ))
            (weightedKernel l 1 (colProfile l z o) d.G)) ∧
      (∀ i u, ‖freeKernel l z i u‖ ≤ CP * colProfile l z u i) ∧
      ∀ u, z.im * ∑ i, colProfile l z u i ^ 2 ≤ C₀ * m.im ∧
        z.im * ∑ i, colProfile l z u i ^ 4 ≤ C₀ * m.im ∧
        z.im * ∑ j, (z.im * ∑ i, ‖freeKernel l z u i‖ ^ 2 * ‖freeKernel l z i j‖ ^ 2) ^ 2 ≤
          C₀ ^ 2 * m.im ∧
        z.im * ∑ j, (z.im * ∑ i, ‖freeKernel l z j i‖ ^ 2 * colProfile l z u i ^ 2) ^ 2 ≤
          C₀ ^ 2 * m.im := by
  obtain ⟨C₁, A₁, 𝔪t, hC₁, -, -, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨CS, 𝔪n, hCS, hnoise⟩ := lowBarrierGrid_noise aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbr⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cl, 𝔪l, hCl, hlegs⟩ := cl_legs aE haE
  obtain ⟨r₀, CP, hr₀, hCP, hprof⟩ := colProfile_le
  obtain ⟨Cw, -, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪w, hwin⟩ := hW r₀ hr₀
  obtain ⟨C₀, 𝔪c, hC₀, hconv⟩ := colProfile_conv aE haE
  refine ⟨C₁, CS, Cl, CP, C₀, max (max (max 𝔪t 𝔪n) (max 𝔪b 𝔪l)) (max 𝔪w 𝔪c), by linarith,
    hCS.le, hCl.le, hCP.le, hC₀.le, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow p ν₀ hs0 hsT hmarg ρ Gf d T
  have h𝔪t : 𝔪t ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪l : 𝔪l ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪w : 𝔪w ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  obtain ⟨hY, hY𝔪, -, -, -, -, -, hGp, hgen, hnz, hsym, hward⟩ :=
    hnode 𝔪 h𝔪t l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨hd1, hS⟩ := hnoise 𝔪 h𝔪n l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, -, -, hy, -, -⟩ := hbr 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨hη, hr, hL2, -⟩ := hwin 𝔪 h𝔪w l hl E hE m hm
  have h𝔪0 : 0 < 𝔪 := by
    have : (0 : ℝ) < 1 / 𝔪 * m.im := by simpa [z] using hη
    by_contra h
    push Not at h
    have : 1 / 𝔪 ≤ 0 := one_div_nonpos.mpr h
    nlinarith
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hβ : 0 < remVar (1 / 𝔪) p.2 := mul_pos (by positivity) (Real.exp_pos _)
  have hY0 : 0 < m.im := by linarith
  have hyν : ∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 2 * m.im := fun x => by
    obtain ⟨h1, h2⟩ := hy x
    have e : (clData E (1 / 𝔪) m.im p ν₀).y x = (ν₀ x).im / m.im := by
      simp only [RespData.y, clData, Complex.div_ofReal_im]
    rw [e, le_div_iff₀ hY0] at h1
    rw [e, div_le_iff₀ hY0] at h2
    constructor <;> linarith
  refine ⟨hη, hY, hβ, ?_, fun a b => hsym a b, hward, hd1, hS, fun a b => ?_, fun a b => ?_,
    ?_, fun i u => hprof l z hη hr hL2 u |>.1 i, fun u => ?_⟩
  · rw [hzim]
    simp only [T, remVar, Real.exp_neg]
    field_simp
  · have h : gen (1 / 𝔪) (fun q => Gf q a b) p =
        (((Real.exp (-p.2) * (1 / 𝔪 * m.im) : ℝ) : ℂ) • (d.G * physZ d m.im * d.G)) a b :=
      hgen a b
    have e : genM (1 / 𝔪) Gf p a b = gen (1 / 𝔪) (fun q => Gf q a b) p := rfl
    rw [e, h, Matrix.smul_apply, smul_eq_mul, hzim, Matrix.mul_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · exact hnz a b
  · intro Lb Hb Ub hL hH hU hcol
    exact hlegs 𝔪 h𝔪l l hl E hE m hm hlow p.1 p.2 ν₀ Lb Hb Ub hs0 hmarg.1 hyν hL hH hU hcol
  · obtain ⟨c1, -, -, c4, -⟩ := hconv 𝔪 h𝔪c l hl E hE m hm u
    have hη0 : 0 ≤ z.im := hη.le
    have e2 : muNorm l z.im 2 (fun x => (colProfile l z u x : ℂ)) ^ 2 =
        z.im * ∑ i, colProfile l z u i ^ 2 := by
      rw [lbr_muNorm_pow hη0 (by norm_num) (by norm_num)]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e4 : muNorm l z.im 4 (fun x => (colProfile l z u x : ℂ)) ^ 4 =
        z.im * ∑ i, colProfile l z u i ^ 4 := by
      rw [lbr_muNorm_pow hη0 (by norm_num) (by norm_num)]
      simp only [Complex.norm_real, Real.norm_eq_abs, pow_abs]
      congr 1
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (by positivity)
    have hsq : ∀ X : Site l → ℂ, muNorm l z.im 2 X ≤ C₀ * Real.sqrt m.im →
        z.im * ∑ j, ‖X j‖ ^ 2 ≤ C₀ ^ 2 * m.im := fun X hX => by
      rw [← lbr_muNorm_pow hη0 (p := 2) (by norm_num) (by norm_num)]
      have h0 : 0 ≤ muNorm l z.im 2 X :=
        Real.rpow_nonneg (mul_nonneg hη0 (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _)) _
      calc muNorm l z.im 2 X ^ 2 ≤ (C₀ * Real.sqrt m.im) ^ 2 := pow_le_pow_left₀ h0 hX 2
        _ = C₀ ^ 2 * m.im := by rw [mul_pow, Real.sq_sqrt hY0.le]
    have hn2 : 0 ≤ muNorm l z.im 2 (fun x => (colProfile l z u x : ℂ)) ^ 2 := sq_nonneg _
    have hn4 : 0 ≤ muNorm l z.im 4 (fun x => (colProfile l z u x : ℂ)) ^ 4 := by positivity
    have hm1 : 0 ≤ muNorm l z.im 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) u y) :=
      Real.rpow_nonneg (mul_nonneg hη0 (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _)) _
    have hm2 : 0 ≤ muNorm l z.im 2 (muApply l z.im (kernelSq l z)
        (fun x => ((colProfile l z u x ^ 2 : ℝ) : ℂ))) :=
      Real.rpow_nonneg (mul_nonneg hη0 (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _)) _
    have hm3 : 0 ≤ muNorm l z.im 2 (muApply l z.im (muComp l z.im (kernelSq l z) (kernelSq l z))
        (fun x => ((colProfile l z u x ^ 2 : ℝ) : ℂ))) :=
      Real.rpow_nonneg (mul_nonneg hη0 (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _)) _
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have h := hsq (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) u y) (by linarith)
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [muComp, kernelSq, Matrix.of_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · have h := hsq (muApply l z.im (kernelSq l z) (fun x => ((colProfile l z u x ^ 2 : ℝ) : ℂ)))
        (by linarith)
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [muApply, kernelSq, Matrix.of_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 1000000 in -- the node data and both processes in one proof
/-- (13.37): in the window and the low ratio, at a state with
`0 ≤ s ≤ C_T log 𝔪` where the node conditions hold and `G̃` passes the tests (13.18)
 at levels `L_b, H_b, U_b ≥ 1`, `T = e^s`, the squared noise rates
`β̃∑_y|∂_yΦ(G̃)|²` of `‖w_x‖⁴_{4,μ}` and `‖p_ow_x‖²_{2,μ}` are at most
`C L_b⁶(B_b + A_bL_b)²/(TY)` and `C H_b²(U_b + B_bL_b)²/(TY)`, `A_b = T^{1/3}L_b^{2/3}`,
`B_b = H_b^{1/2}(TU_b)^{1/4}`. -/
theorem lowBarrierRates_rate (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ C 𝔪₁ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G
    let T := Real.exp p.2
    ∀ Lb Hb Ub : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → ColTests l z G Lb Hb Ub →
    let A := T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ)
    let B := Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ)
    ∀ o x : Site l,
      remVar (1 / 𝔪) p.2 * ∑ y, ‖lowBarrierGrid_d1 (fun q => lowBarrierProc_L z x (Gf q)) p y‖ ^ 2
          ≤ C * Lb ^ 6 * (B + A * Lb) ^ 2 / (T * m.im) ∧
        remVar (1 / 𝔪) p.2 *
            ∑ y, ‖lowBarrierGrid_d1 (fun q => lowBarrierProc_H z o x (Gf q)) p y‖ ^ 2
          ≤ C * Hb ^ 2 * (Ub + B * Lb) ^ 2 / (T * m.im) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, CS, Cl, CP, C₀, 𝔪a, -, hCS, hCl, hCP, -, hnd⟩ :=
    lbr_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, hproc⟩ := lowBarrierProc_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  set K := 16 * CS ^ 2 * ((CP + 1) * (Cl + 1)) ^ 2 with hK
  refine ⟨K + 1, max 𝔪a 𝔪b, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap
  dsimp only
  intro hlow p ν₀ hs0 hsT hmarg Lb Hb Ub hL hH hU hcol o x
  obtain ⟨hη, hY, hβ, hηβ, -, -, hd1, hS, -, -, hlegs, hP, -⟩ :=
    hnd 𝔪 (le_trans (le_max_left _ _) h𝔪) l hl hlC E hE m hm hgap hlow p ν₀ hs0 hsT hmarg
  obtain ⟨hΦL, hΦH, -, -⟩ :=
    hproc 𝔪 (le_trans (le_max_right _ _) h𝔪) l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg o x
  obtain ⟨hA, -, hlo⟩ := hlegs Lb Hb Ub hL hH hU hcol
  clear hnd hproc hlegs
  set η := (↑E + ↑(1 / 𝔪) * m : ℂ).im with hηdef
  set G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G with hGdef
  set S := physS (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) with hSdef
  set F := freeKernel l (↑E + ↑(1 / 𝔪) * m) with hFdef
  set T := Real.exp p.2 with hT
  set A := T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ) with hAdef
  set B := Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ) with hBdef
  set β := remVar (1 / 𝔪) p.2 with hβdef
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hT0 : 0 < T := Real.exp_pos _
  have hY0 : 0 < m.im := by linarith
  -- `β/η = 1/(TY)`
  have hfin : ∀ X R : ℝ, 0 ≤ X → X ≤ (R / Real.sqrt η) ^ 2 → β * X ≤ R ^ 2 / (T * m.im) := by
    intro X R hX hXR
    rw [div_pow, Real.sq_sqrt hη.le] at hXR
    calc β * X ≤ β * (R ^ 2 / η) := mul_le_mul_of_nonneg_left hXR hβ.le
      _ = R ^ 2 / (T * m.im) := by rw [hηβ]; field_simp
  obtain ⟨hcolL, hcolH, hcolU⟩ := hcol
  have hLB : muNorm l η 4 (fun j => G j x - F j x) ≤ Lb := hcolL x
  have hd1' : ∀ a b y, lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ))
      ν₀ q a b) p y = -(G * diagonal (fun i => S i y) * G) a b := hd1
  constructor
  · -- `‖w_x‖⁴_{4,μ}`
    set a : Site l → ℝ := fun y => 4 * η * ∑ j, ‖G j x - F j x‖ ^ 2 *
      (starRingEnd ℂ (G j x - F j x) * -(G * diagonal (fun i => S i y) * G) j x).re with hadef
    have hnorm : ∀ y, ‖lowBarrierGrid_d1 (fun q => lowBarrierProc_L (↑E + ↑(1 / 𝔪) * m) x
        (lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ν₀ q)) p y‖ ^ 2 = a y ^ 2 := by
      intro y
      rw [hΦL y]
      simp only [hd1', Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl
    simp only [hnorm]
    have hB' : MuBounded l η 2 4 (Cl * B)
        (weightedKernel l 1 (colProfile l (↑E + ↑(1 / 𝔪) * m) x) G) := by
      have := (hlo x).2.2
      rw [mul_assoc] at this
      exact this
    have hA' : MuBounded l η (4 / 3) 4 (Cl * A) G := by
      have := hA
      rw [mul_assoc] at this
      exact this
    have hP' : ∀ j, ‖F j x‖ ≤ CP * colProfile l (↑E + ↑(1 / 𝔪) * m) x j := fun j => hP j x
    have hcA : 0 ≤ Cl * A := by positivity
    have hcB : 0 ≤ Cl * B := by positivity
    have hL0 : 0 ≤ Lb := by linarith
    have hdir := lbr_dirL (l := l) hη hCS hCP hcA hcB hL0 G S F
      (colProfile l (↑E + ↑(1 / 𝔪) * m) x) x hLB hP' hS hA' (by exact hB') a
    have hsq := lbr_sumsq a hdir
    refine (hfin _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq).trans ?_
    have hLb : 0 ≤ Lb := by linarith
    have h1 : 0 ≤ CP * (Cl * B) + Cl * A * Lb := by positivity
    have h2 : CP * (Cl * B) + Cl * A * Lb ≤ (CP + 1) * (Cl + 1) * (B + A * Lb) := by
      nlinarith [mul_nonneg hCP hCl, mul_nonneg hCl hB0, mul_nonneg hCP hB0,
        mul_nonneg (mul_nonneg hCl hA0) hLb, mul_nonneg hA0 hLb,
        mul_nonneg hCP (mul_nonneg hA0 hLb)]
    have h3 := pow_le_pow_left₀ h1 h2 2
    have hTY : 0 < T * m.im := by positivity
    rw [div_le_div_iff_of_pos_right hTY]
    calc (4 * Lb ^ 3 * CS * (CP * (Cl * B) + Cl * A * Lb)) ^ 2
        = 16 * (Lb ^ 3) ^ 2 * CS ^ 2 * (CP * (Cl * B) + Cl * A * Lb) ^ 2 := by ring
      _ ≤ 16 * (Lb ^ 3) ^ 2 * CS ^ 2 * ((CP + 1) * (Cl + 1) * (B + A * Lb)) ^ 2 := by gcongr
      _ ≤ (K + 1) * Lb ^ 6 * (B + A * Lb) ^ 2 := by
          rw [hK]
          have : 0 ≤ Lb ^ 6 * (B + A * Lb) ^ 2 := by positivity
          nlinarith
  · -- `‖p_ow_x‖²_{2,μ}`
    set b : Site l → ℝ := fun y => 2 * η * ∑ j, colProfile l (↑E + ↑(1 / 𝔪) * m) o j ^ 2 *
      (starRingEnd ℂ (G j x - F j x) * -(G * diagonal (fun i => S i y) * G) j x).re with hbdef
    have hnorm : ∀ y, ‖lowBarrierGrid_d1 (fun q => lowBarrierProc_H (↑E + ↑(1 / 𝔪) * m) o x
        (lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ν₀ q)) p y‖ ^ 2 = b y ^ 2 := by
      intro y
      rw [hΦH y]
      simp only [hd1', Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl
    simp only [hnorm]
    have hB' : MuBounded l η (4 / 3) 2 (Cl * B)
        (weightedKernel l (colProfile l (↑E + ↑(1 / 𝔪) * m) o) 1 G) := by
      have := (hlo o).2.1
      rw [mul_assoc] at this
      exact this
    have hP' : ∀ j, ‖F j x‖ ≤ CP * colProfile l (↑E + ↑(1 / 𝔪) * m) x j := fun j => hP j x
    have hcB : 0 ≤ Cl * B := by positivity
    have hU0 : 0 ≤ Ub := by linarith
    have hH0 : 0 ≤ Hb := by linarith
    have hdir := lbr_dirH (l := l) hη hCS hCP hU0 hcB hH0 G S F
      (colProfile l (↑E + ↑(1 / 𝔪) * m) x) (colProfile l (↑E + ↑(1 / 𝔪) * m) o) x hLB
      (by exact hcolH o x) hP' hS (by exact hcolU o x) (by exact hB') b
    have hsq := lbr_sumsq b hdir
    refine (hfin _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq).trans ?_
    have hLb : 0 ≤ Lb := by linarith
    have hUb : 0 ≤ Ub := by linarith
    have h1 : 0 ≤ CP * Ub + Cl * B * Lb := by positivity
    have h2 : CP * Ub + Cl * B * Lb ≤ (CP + 1) * (Cl + 1) * (Ub + B * Lb) := by
      nlinarith [mul_nonneg hCP hCl, mul_nonneg hCl hUb, mul_nonneg hCP hUb,
        mul_nonneg (mul_nonneg hCl hB0) hLb, mul_nonneg hB0 hLb,
        mul_nonneg hCP (mul_nonneg hB0 hLb),
        mul_nonneg (mul_nonneg hCP hCl) hUb]
    have h3 := pow_le_pow_left₀ h1 h2 2
    have hTY : 0 < T * m.im := by positivity
    rw [div_le_div_iff_of_pos_right hTY]
    calc (2 * Hb * CS * (CP * Ub + Cl * B * Lb)) ^ 2
        = 4 * Hb ^ 2 * CS ^ 2 * (CP * Ub + Cl * B * Lb) ^ 2 := by ring
      _ ≤ 4 * Hb ^ 2 * CS ^ 2 * ((CP + 1) * (Cl + 1) * (Ub + B * Lb)) ^ 2 := by gcongr
      _ ≤ (K + 1) * Hb ^ 2 * (Ub + B * Lb) ^ 2 := by
          rw [hK]
          have : 0 ≤ Hb ^ 2 * (Ub + B * Lb) ^ 2 := by positivity
          have : 0 ≤ CS ^ 2 * ((CP + 1) * (Cl + 1)) ^ 2 * (Hb ^ 2 * (Ub + B * Lb) ^ 2) := by
            positivity
          nlinarith

set_option maxHeartbeats 1000000 in -- the node data and both processes in one proof
/-- (13.39), first two terms: in the window and the low ratio, at a state where the
node conditions hold and `G̃` passes the tests (13.18) at levels
`L_b, H_b, U_b ≥ 1`, with `‖𝒵‖ ≤ z_b`, `z_b ≥ 0`, for `𝒵` of (13.21), the drifts of
`‖w_x‖⁴_{4,μ}` and `‖p_ow_x‖²_{2,μ}` are at most `C L_b³(A_bY)^{1/2}z_b` and
`C H_b(U_bY)^{1/2}z_b`. -/
theorem lowBarrierRates_drift (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ C 𝔪₁ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    let T := Real.exp p.2
    ∀ Lb Hb Ub zb : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → 0 ≤ zb → ColTests l z d.G Lb Hb Ub →
    OpNormLe (physZ d m.im) zb →
    ∀ o x : Site l,
      |lowBarrierProc_driftL z x d.G (genM (1 / 𝔪) Gf p)| ≤
          C * Lb ^ 3 * Real.sqrt (T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ) * m.im) * zb ∧
        |lowBarrierProc_driftH z o x d.G (genM (1 / 𝔪) Gf p)| ≤
          C * Hb * Real.sqrt (Ub * m.im) * zb := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, CS, Cl, CP, C₀, 𝔪a, -, hCS, hCl, hCP, -, hnd⟩ :=
    lbr_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨8 * Cl + 1, 𝔪a, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap
  dsimp only
  intro hlow p ν₀ hs0 hsT hmarg Lb Hb Ub zb hL hH hU hzb hcol hZ o x
  obtain ⟨hη, hY, hβ, hηβ, hsym, hward, -, -, hgen, -, hlegs, -, -⟩ :=
    hnd 𝔪 h𝔪 l hl hlC E hE m hm hgap hlow p ν₀ hs0 hsT hmarg
  obtain ⟨-, hA2, hlo⟩ := hlegs Lb Hb Ub hL hH hU hcol
  clear hnd hlegs
  obtain ⟨hcolL, hcolH, -⟩ := hcol
  set η := (↑E + ↑(1 / 𝔪) * m : ℂ).im with hηdef
  set G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G with hGdef
  set Z := physZ (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) m.im with hZdef
  set F := freeKernel l (↑E + ↑(1 / 𝔪) * m) with hFdef
  set T := Real.exp p.2 with hT
  set β := remVar (1 / 𝔪) p.2 with hβdef
  set c := Real.exp (-p.2) * η with hc
  have hT0 : 0 < T := Real.exp_pos _
  have hY0 : 0 < m.im := by linarith
  have hc0 : 0 ≤ c := by positivity
  have hcη : c / η * T = 1 := by
    rw [hc, hT]
    field_simp
    rw [← Real.exp_add]
    simp
  -- `‖g_x‖²_{2,μ} ≤ 4TY`
  have hg : Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2) ≤ 2 * (Real.sqrt T * Real.sqrt m.im) := by
    have e : ∑ i, ‖G i x‖ ^ 2 = ∑ b, ‖G x b‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [show G i x = G x i from hsym x i]
    have h4 : η * ∑ i, ‖G i x‖ ^ 2 ≤ 2 ^ 2 * (T * m.im) := by
      rw [e, hηβ]
      have := hward x
      have hTY : 0 ≤ T * m.im := by positivity
      nlinarith
    calc Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2) ≤ Real.sqrt (2 ^ 2 * (T * m.im)) := Real.sqrt_le_sqrt h4
      _ = 2 * (Real.sqrt T * Real.sqrt m.im) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul hT0.le]
  have hsT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have hD : ∀ j, genM (1 / 𝔪) (lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ν₀) p j x =
      (c : ℂ) * (G *ᵥ (Z *ᵥ fun i => G i x)) j := fun j => hgen j x
  have hLB : muNorm l η 4 (fun j => G j x - F j x) ≤ Lb := hcolL x
  have hsg := Real.sqrt_nonneg (η * ∑ i, ‖G i x‖ ^ 2)
  constructor
  · have hcG : 0 ≤ Cl * Real.sqrt (T * (T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ))) := by positivity
    have h := lbr_driftL (l := l) hη hc0 hcG hzb G Z F
      (genM (1 / 𝔪) (lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ν₀) p) x hLB
      (by exact hZ) (by exact hA2) hD
    unfold lowBarrierProc_driftL
    refine h.trans ?_
    set A := T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ) with hA
    have hA0 : 0 ≤ A := by positivity
    have hL0 : 0 ≤ Lb := by linarith
    rw [Real.sqrt_mul hT0.le, Real.sqrt_mul hA0]
    calc 4 * (c / η) * Lb ^ 3 * (Cl * (Real.sqrt T * Real.sqrt A) *
          (zb * Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2)))
        ≤ 4 * (c / η) * Lb ^ 3 * (Cl * (Real.sqrt T * Real.sqrt A) *
          (zb * (2 * (Real.sqrt T * Real.sqrt m.im)))) := by gcongr
      _ = 8 * Cl * Lb ^ 3 * (Real.sqrt A * Real.sqrt m.im) * zb *
          (c / η * (Real.sqrt T * Real.sqrt T)) := by ring
      _ = 8 * Cl * Lb ^ 3 * (Real.sqrt A * Real.sqrt m.im) * zb := by rw [hsT, hcη, mul_one]
      _ ≤ (8 * Cl + 1) * Lb ^ 3 * (Real.sqrt A * Real.sqrt m.im) * zb := by
          have : 0 ≤ Lb ^ 3 * (Real.sqrt A * Real.sqrt m.im) * zb := by positivity
          nlinarith
  · have hcG : 0 ≤ Cl * Real.sqrt (T * Ub) := by positivity
    have h := lbr_driftH (l := l) hη hc0 hcG hzb G Z F
      (genM (1 / 𝔪) (lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ν₀) p)
      (colProfile l (↑E + ↑(1 / 𝔪) * m) o) x (by exact hcolH o x)
      (by exact hZ) (by exact (hlo o).1) hD
    unfold lowBarrierProc_driftH
    refine h.trans ?_
    have hU0 : 0 ≤ Ub := by linarith
    have hH0 : 0 ≤ Hb := by linarith
    rw [Real.sqrt_mul hT0.le, Real.sqrt_mul hU0]
    calc 2 * (c / η) * Hb * (Cl * (Real.sqrt T * Real.sqrt Ub) *
          (zb * Real.sqrt (η * ∑ i, ‖G i x‖ ^ 2)))
        ≤ 2 * (c / η) * Hb * (Cl * (Real.sqrt T * Real.sqrt Ub) *
          (zb * (2 * (Real.sqrt T * Real.sqrt m.im)))) := by gcongr
      _ = 4 * Cl * Hb * (Real.sqrt Ub * Real.sqrt m.im) * zb *
          (c / η * (Real.sqrt T * Real.sqrt T)) := by ring
      _ = 4 * Cl * Hb * (Real.sqrt Ub * Real.sqrt m.im) * zb := by rw [hsT, hcη, mul_one]
      _ ≤ (8 * Cl + 1) * Hb * (Real.sqrt Ub * Real.sqrt m.im) * zb := by
          have : 0 ≤ Hb * (Real.sqrt Ub * Real.sqrt m.im) * zb := by positivity
          nlinarith

set_option maxHeartbeats 1000000 in -- the node data, the form bound and the transfer
/-- The injection of `‖w_x‖⁴_{4,μ}` in §13.8: in the window and the low ratio,
with `0 < δ ≤ 1/4`, at a state with `log Y^{δ/2} ≤ s ≤ C_T log 𝔪` where the node conditions
hold, (13.3) holds with error `C_*Δ`,
`Δ = Y^{−.45} + √((Y^{−1.3} + 𝔪^{−1/3})log 𝔪)`, and `G̃` passes the tests (13.18)
at levels `L_b, H_b, U_b ≥ 1`: the injection bound is at most
`C(Y^{−δ/4}L_b⁴ + 𝔪^{−1/4}T²Y² + L_b²(√Y + YL_b²)/(TY))`, `T = e^s`. -/
theorem lowBarrierRates_injectL (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ Cs : ℝ, 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < Cs →
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    Real.log (m.im ^ (δ / 2)) ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G
    let dc := clData E (1 / 𝔪) m.im p ν₀
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let Δ := m.im ^ (-(0.45 : ℝ)) +
      Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)
    let T := Real.exp p.2
    supNorm (fun x => dc.ν x - m / (m.im : ℂ)) +
      opNorm (analyticQ dc.G dc.β - refQ (analyticQ d0.G d0.β) p.2) ≤ Cs * Δ →
    LoewnerLe ((1 - Cs * Δ) • refL d0.Lap c₀ p.2) dc.Lap →
    LoewnerLe dc.Lap ((1 + Cs * Δ) • refL d0.Lap c₀ p.2) →
    ∀ Lb Hb Ub : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → ColTests l z G Lb Hb Ub →
    ∀ x : Site l,
      lowBarrierProc_injL z x G (noiseM (1 / 𝔪) Gf p) ≤
          C * (m.im ^ (-(δ / 4)) * Lb ^ 4 + 𝔪 ^ (-(1 / 4 : ℝ)) * (T * m.im) ^ 2 +
            Lb ^ 2 * (Real.sqrt m.im + m.im * Lb ^ 2) / (T * m.im)) := by
  intro CL CT aρ Cs hCL hCT haρ hCs
  obtain ⟨C₁, CS, Cl, CP, C₀, 𝔪a, -, -, -, hCP, hC₀, hnd⟩ :=
    lbr_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨12 * C₁ ^ 2 * (1 + (8 + 2 * CP ^ 2 * C₀) ^ 2 + 2 * C₀ * (1 + CP ^ 2)) + 1,
    by positivity, ?_⟩
  intro δ hδ0 hδ
  have hcY : 0 < min aE 1 / (4 * Real.pi) := by
    have := lt_min haE one_pos
    positivity
  obtain ⟨𝔪c, hcf⟩ := cl_compactForm aE cg Cg haE hcg hCg CL CT aρ
    (Cs * (1 + Real.sqrt (1 + 1 / (min aE 1 / (4 * Real.pi))))) hCL hCT haρ (by positivity)
    (δ / 2) (by positivity) (by linarith)
  obtain ⟨𝔪y, -, hlarge⟩ := typicalImproveSteps_largeY aE haE 1
  refine ⟨max (max 𝔪a 𝔪c) (max 𝔪y (Real.exp 162)), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap
  dsimp only
  intro hlow p ν₀ hs1 hsT hmarg herr hLo hHi Lb Hb Ub hL hH hU hcol x
  have h𝔪a : 𝔪a ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪e : Real.exp 162 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪0 : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪e
  have h162 : 162 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]; exact h𝔪e
  obtain ⟨-, hY1, hYl, hlY, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hs0 : 0 ≤ p.2 :=
    le_trans (Real.log_nonneg (Real.one_le_rpow hY1 (by positivity))) hs1
  obtain ⟨hη, hY, hβ, hηβ, hsym, hward, -, -, -, hN, -, hP, hconv⟩ :=
    hnd 𝔪 h𝔪a l hl hlC E hE m hm hgap hlow p ν₀ hs0 hsT hmarg
  clear hnd
  have hroot := hmarg.1
  have hΔ := lbr_delta hcY h𝔪0 hY1 hYl hlY h162
  have hCsΔ : Cs * (m.im ^ (-(0.45 : ℝ)) +
      Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)) ≤
      Cs * (1 + Real.sqrt (1 + 1 / (min aE 1 / (4 * Real.pi)))) * m.im ^ (-(0.15 : ℝ)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΔ hCs.le
  have hR := low_refL_nonneg h𝔪0 hcg hm hgap hs0
  obtain ⟨hcolL, -, -⟩ := hcol
  set η := (↑E + ↑(1 / 𝔪) * m : ℂ).im with hηdef
  set G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G with hGdef
  set F := freeKernel l (↑E + ↑(1 / 𝔪) * m) with hFdef
  set T := Real.exp p.2 with hT
  set β := remVar (1 / 𝔪) p.2 with hβdef
  have hT1 : 1 ≤ T := Real.one_le_exp hs0
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < m.im := by linarith
  have hη0 : 0 ≤ η := hη.le
  have hQ := hcf 𝔪 h𝔪c l hl hlC E hE m hm hgap hlow p.1 p.2 ν₀ (by exact hs1) (by exact hsT)
    (by exact hroot)
    (by exact herr.trans hCsΔ) (by exact lbr_loewner_lo hR hCsΔ hLo)
    (by exact lbr_loewner_hi hR hCsΔ hHi) (fun j => ‖G j x - F j x‖ ^ 2)
  clear hcf
  have hQ' : η * ∑ i, ∑ j, ‖G i x - F i x‖ ^ 2 * (β * ‖G i j‖ ^ 2) * ‖G j x - F j x‖ ^ 2 ≤
      m.im ^ (-(δ / 4)) * (η * ∑ i, (‖G i x - F i x‖ ^ 2) ^ 2) +
        𝔪 ^ (-(1 / 4 : ℝ)) * (η * ∑ i, |‖G i x - F i x‖ ^ 2|) ^ 2 := by
    have e : (-(δ / 4)) = -(δ / 2 / 2) := by ring
    rw [e]
    refine le_trans (le_of_eq ?_) hQ
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [lbr_pNat (N := 𝔪) hY0 (p.1, p.2) ν₀ i j]
  clear hQ
  obtain ⟨hp2, -, hFF, -⟩ := hconv x
  have hWL : ∀ i, η * ∑ j, ‖G j i - F j i‖ ^ 4 ≤ Lb ^ 4 := fun i =>
    lbr_pow_le hη0 (n := 4) (by norm_num) (by norm_num) _ (hcolL i)
  have h := lbr_injL (l := l) hη hβ.le hC₀ G F (fun y => noiseM (1 / 𝔪)
      (lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ν₀) p y)
    (colProfile l (↑E + ↑(1 / 𝔪) * m) x) x (fun a b => lbr_F_symm _ a b)
    (by exact fun i => hP i x) (by exact hp2) (by exact hFF) (by exact hWL)
    (by exact fun j => hN j x) (by exact hQ')
  unfold lowBarrierProc_injL
  refine h.trans ?_
  -- the three terms
  have hf2 : η * ∑ i, (‖G i x - F i x‖ ^ 2) ^ 2 ≤ Lb ^ 4 := by
    simpa only [← pow_mul] using hWL x
  have hf1 : η * ∑ i, |‖G i x - F i x‖ ^ 2| ≤ (8 + 2 * CP ^ 2 * C₀) * (T * m.im) := by
    have hG : η * ∑ i, ‖G i x‖ ^ 2 ≤ 4 * (T * m.im) := by
      have e : ∑ i, ‖G i x‖ ^ 2 = ∑ b, ‖G x b‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [show G i x = G x i from hsym x i]
      rw [e, hηβ]
      have := hward x
      have hTY : 0 ≤ T * m.im := by positivity
      calc β * (T * m.im) * ∑ b, ‖G x b‖ ^ 2 = (T * m.im) * (β * ∑ b, ‖G x b‖ ^ 2) := by ring
        _ ≤ (T * m.im) * 4 := mul_le_mul_of_nonneg_left this hTY
        _ = 4 * (T * m.im) := by ring
    have hF : η * ∑ i, ‖F i x‖ ^ 2 ≤ CP ^ 2 * (C₀ * m.im) := by
      calc η * ∑ i, ‖F i x‖ ^ 2 ≤ η * ∑ i, CP ^ 2 * colProfile l (↑E + ↑(1 / 𝔪) * m) x i ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hη0
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hP i x) 2
        _ = CP ^ 2 * (η * ∑ i, colProfile l (↑E + ↑(1 / 𝔪) * m) x i ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ CP ^ 2 * (C₀ * m.im) := by gcongr
    have hw : η * ∑ i, |‖G i x - F i x‖ ^ 2| ≤
        2 * (η * ∑ i, ‖G i x‖ ^ 2) + 2 * (η * ∑ i, ‖F i x‖ ^ 2) := by
      have hpt : ∀ i, |‖G i x - F i x‖ ^ 2| ≤ 2 * ‖G i x‖ ^ 2 + 2 * ‖F i x‖ ^ 2 := fun i => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := norm_sub_le (G i x) (F i x)
        nlinarith only [h1, norm_nonneg (G i x), norm_nonneg (F i x),
          norm_nonneg (G i x - F i x), sq_nonneg (‖G i x‖ - ‖F i x‖)]
      calc η * ∑ i, |‖G i x - F i x‖ ^ 2| ≤ η * ∑ i, (2 * ‖G i x‖ ^ 2 + 2 * ‖F i x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) hη0
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hTY : m.im ≤ T * m.im := le_mul_of_one_le_left hY0.le hT1
    have : 0 ≤ CP ^ 2 * C₀ := by positivity
    nlinarith only [hw, hG, hF, hTY, this, mul_le_mul_of_nonneg_left hTY this]
  have hβη : β / η = 1 / (T * m.im) := by
    rw [hηβ]; field_simp
  set a := m.im ^ (-(δ / 4)) * Lb ^ 4 with ha
  set b := 𝔪 ^ (-(1 / 4 : ℝ)) * (T * m.im) ^ 2 with hb
  set c := Lb ^ 2 * (Real.sqrt m.im + m.im * Lb ^ 2) / (T * m.im) with hc
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hYd : 0 ≤ m.im ^ (-(δ / 4)) := by positivity
  have h𝔪d : 0 ≤ 𝔪 ^ (-(1 / 4 : ℝ)) := by positivity
  have hQb : m.im ^ (-(δ / 4)) * (η * ∑ i, (‖G i x - F i x‖ ^ 2) ^ 2) +
      𝔪 ^ (-(1 / 4 : ℝ)) * (η * ∑ i, |‖G i x - F i x‖ ^ 2|) ^ 2 ≤
      a + (8 + 2 * CP ^ 2 * C₀) ^ 2 * b := by
    have h0 : 0 ≤ η * ∑ i, |‖G i x - F i x‖ ^ 2| :=
      mul_nonneg hη0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hsq : (η * ∑ i, |‖G i x - F i x‖ ^ 2|) ^ 2 ≤
        ((8 + 2 * CP ^ 2 * C₀) * (T * m.im)) ^ 2 := pow_le_pow_left₀ h0 hf1 2
    have e : (8 + 2 * CP ^ 2 * C₀) ^ 2 * b =
        𝔪 ^ (-(1 / 4 : ℝ)) * ((8 + 2 * CP ^ 2 * C₀) * (T * m.im)) ^ 2 := by rw [hb]; ring
    rw [e, ha]
    exact add_le_add (mul_le_mul_of_nonneg_left hf2 hYd) (mul_le_mul_of_nonneg_left hsq h𝔪d)
  have hPb : 2 * (β / η) * (C₀ * Lb ^ 2 * Real.sqrt m.im + CP ^ 2 * C₀ * Lb ^ 4 * m.im) ≤
      2 * C₀ * (1 + CP ^ 2) * c := by
    rw [hβη, hc]
    have hs := Real.sqrt_nonneg m.im
    have hL2 : 0 ≤ Lb ^ 2 := sq_nonneg _
    have hnum : C₀ * Lb ^ 2 * Real.sqrt m.im + CP ^ 2 * C₀ * Lb ^ 4 * m.im ≤
        C₀ * (1 + CP ^ 2) * (Lb ^ 2 * (Real.sqrt m.im + m.im * Lb ^ 2)) := by
      have h1 : 0 ≤ CP ^ 2 * C₀ * Lb ^ 2 * Real.sqrt m.im := by positivity
      have h2 : 0 ≤ C₀ * Lb ^ 4 * m.im := by positivity
      nlinarith only [h1, h2]
    have hTY : 0 < T * m.im := by positivity
    rw [div_eq_mul_one_div (Lb ^ 2 * _) (T * m.im)]
    calc 2 * (1 / (T * m.im)) * (C₀ * Lb ^ 2 * Real.sqrt m.im + CP ^ 2 * C₀ * Lb ^ 4 * m.im)
        ≤ 2 * (1 / (T * m.im)) *
            (C₀ * (1 + CP ^ 2) * (Lb ^ 2 * (Real.sqrt m.im + m.im * Lb ^ 2))) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = _ := by ring
  have hK : 0 ≤ (8 + 2 * CP ^ 2 * C₀) ^ 2 := sq_nonneg _
  have hC2 : 0 ≤ 2 * C₀ * (1 + CP ^ 2) := by positivity
  have hC1 : 0 ≤ 12 * C₁ ^ 2 := by positivity
  calc 12 * C₁ ^ 2 * (m.im ^ (-(δ / 4)) * (η * ∑ i, (‖G i x - F i x‖ ^ 2) ^ 2) +
        𝔪 ^ (-(1 / 4 : ℝ)) * (η * ∑ i, |‖G i x - F i x‖ ^ 2|) ^ 2 +
        2 * (β / η) * (C₀ * Lb ^ 2 * Real.sqrt m.im + CP ^ 2 * C₀ * Lb ^ 4 * m.im))
      ≤ 12 * C₁ ^ 2 * (a + (8 + 2 * CP ^ 2 * C₀) ^ 2 * b + 2 * C₀ * (1 + CP ^ 2) * c) :=
        mul_le_mul_of_nonneg_left (add_le_add hQb hPb) hC1
    _ ≤ 12 * C₁ ^ 2 * ((1 + (8 + 2 * CP ^ 2 * C₀) ^ 2 + 2 * C₀ * (1 + CP ^ 2)) * (a + b + c)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC1
        nlinarith only [mul_nonneg hK ha0, mul_nonneg hK hc0, mul_nonneg hC2 ha0,
          mul_nonneg hC2 hb0, ha0, hb0, hc0]
    _ ≤ (12 * C₁ ^ 2 * (1 + (8 + 2 * CP ^ 2 * C₀) ^ 2 + 2 * C₀ * (1 + CP ^ 2)) + 1) *
          (a + b + c) := by
        have habc : 0 ≤ a + b + c := by positivity
        nlinarith only [habc]

set_option maxHeartbeats 1000000 in -- the node data and both processes in one proof
/-- The injection of `‖p_ow_x‖²_{2,μ}` in §13.8: in the window and the low
ratio, at a state with `0 ≤ s ≤ C_T log 𝔪` where the node conditions hold and `G̃` passes the
tests (13.18) at levels `L_b, H_b, U_b ≥ 1`, the injection bound is at most
`C(1 + H_b² + L_b⁴)/T`, `T = e^s`. -/
theorem lowBarrierRates_injectH (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ C 𝔪₁ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G
    let T := Real.exp p.2
    ∀ Lb Hb Ub : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → ColTests l z G Lb Hb Ub →
    ∀ o x : Site l,
      lowBarrierProc_injH z o x (noiseM (1 / 𝔪) Gf p) ≤ C * (1 + Hb ^ 2 + Lb ^ 4) / T := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, CS, Cl, CP, C₀, 𝔪a, -, -, -, hCP, hC₀, hnd⟩ :=
    lbr_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨4 * C₁ ^ 2 * (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ + 2 * C₀) + 1, 𝔪a, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap
  dsimp only
  intro hlow p ν₀ hs0 hsT hmarg Lb Hb Ub hL hH hU hcol o x
  obtain ⟨hη, hY, hβ, hηβ, hsym, -, -, -, -, hN, -, hP, hconv⟩ :=
    hnd 𝔪 h𝔪 l hl hlC E hE m hm hgap hlow p ν₀ hs0 hsT hmarg
  clear hnd
  obtain ⟨hcolL, hcolH, -⟩ := hcol
  set η := (↑E + ↑(1 / 𝔪) * m : ℂ).im with hηdef
  set G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G with hGdef
  set F := freeKernel l (↑E + ↑(1 / 𝔪) * m) with hFdef
  set T := Real.exp p.2 with hT
  set β := remVar (1 / 𝔪) p.2 with hβdef
  have hT0 : 0 < T := Real.exp_pos _
  have hη0 : 0 ≤ η := hη.le
  obtain ⟨hp2, -, hFF, -⟩ := hconv x
  obtain ⟨hq2, hq4, -, hFq⟩ := hconv o
  have hWL : ∀ i, η * ∑ j, ‖G j i - F j i‖ ^ 4 ≤ Lb ^ 4 := fun i =>
    lbr_pow_le hη0 (n := 4) (by norm_num) (by norm_num) _ (hcolL i)
  have hWH : ∀ i, η * ∑ j, colProfile l (↑E + ↑(1 / 𝔪) * m) o j ^ 2 * ‖G j i - F j i‖ ^ 2 ≤
      Hb ^ 2 := fun i => by
    have h := lbr_pow_le hη0 (n := 2) (by norm_num) (by norm_num) _ (hcolH o i)
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [wCol, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  have h := lbr_injH (l := l) hη hβ.le hY hC₀ hL G F (fun y => noiseM (1 / 𝔪)
      (lowBarrierGrid_fn E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ν₀) p y)
    (colProfile l (↑E + ↑(1 / 𝔪) * m) o) (colProfile l (↑E + ↑(1 / 𝔪) * m) x) x
    (by exact hsym) (fun a b => lbr_F_symm _ a b) (by exact fun i => hP i x) (by exact hp2)
    (by exact hq2) (by exact hq4) (by exact hFF) (by exact hFq) (by exact hWL) (by exact hWH)
    (by exact fun j => hN j x)
  unfold lowBarrierProc_injH
  refine h.trans ?_
  have hβη : β / η * m.im = 1 / T := by
    rw [hηβ]
    have : 0 < m.im := by linarith
    field_simp
  have hS : C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ * Hb ^ 2 + C₀ * Lb ^ 2 + C₀ * Lb ^ 4 ≤
      (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ + 2 * C₀) * (1 + Hb ^ 2 + Lb ^ 4) := by
    have hl2 : 1 ≤ Lb ^ 2 := one_le_pow₀ hL
    have h1 : Lb ^ 2 ≤ Lb ^ 4 := by nlinarith
    have h2 : 0 ≤ C₀ * Real.sqrt C₀ := by positivity
    have h3 : 0 ≤ CP ^ 2 * C₀ := by positivity
    have h4 : 0 ≤ Hb ^ 2 := sq_nonneg _
    have h5 : 0 ≤ Lb ^ 4 := by positivity
    nlinarith [mul_nonneg h2 h4, mul_nonneg h2 h5, mul_nonneg h3 h5, mul_nonneg hC₀ h4,
      mul_le_mul_of_nonneg_left h1 hC₀]
  calc 4 * C₁ ^ 2 * (β / η) * m.im *
        (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ * Hb ^ 2 + C₀ * Lb ^ 2 + C₀ * Lb ^ 4)
      = 4 * C₁ ^ 2 * (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ * Hb ^ 2 + C₀ * Lb ^ 2 + C₀ * Lb ^ 4) *
          (β / η * m.im) := by ring
    _ = 4 * C₁ ^ 2 * (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ * Hb ^ 2 + C₀ * Lb ^ 2 + C₀ * Lb ^ 4) /
          T := by rw [hβη]; ring
    _ ≤ (4 * C₁ ^ 2 * (C₀ * Real.sqrt C₀ + CP ^ 2 * C₀ + 2 * C₀) + 1) *
          (1 + Hb ^ 2 + Lb ^ 4) / T := by
        refine div_le_div_of_nonneg_right ?_ hT0.le
        have : 0 ≤ 1 + Hb ^ 2 + Lb ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 4 * C₁ ^ 2)]

/-! ### The closing rows -/

/-- `(e^a)^n = e^{an}`. -/
private lemma lbr_exp_pow (a : ℝ) (n : ℕ) : Real.exp a ^ n = Real.exp (a * n) := by
  rw [← Real.rpow_natCast, ← Real.exp_mul]

/-- `(e^a)^r = e^{ar}`. -/
private lemma lbr_exp_rpow (a r : ℝ) : Real.exp a ^ r = Real.exp (a * r) := (Real.exp_mul a r).symm

/-- The node times are monotone. -/
private lemma lbr_mono {n : ℕ} (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    gridTime g a ≤ gridTime g b := by
  simp only [gridTime]
  refine g.strictMono.monotone ?_
  rw [Fin.mk_le_mk]
  exact min_le_min_right n hab

/-- The nodes `j ≤ n` after `k_{T₀}` have `s_j > log T₀`. -/
private lemma lbr_after {n : ℕ} (g : GridNodes n) {T₀ : ℝ} {j : ℕ} (hj : j ≤ n)
    (hk : nodeT0 g T₀ < j) : Real.log T₀ < gridTime g j := by
  classical
  by_contra h
  push Not at h
  have : j ≤ nodeT0 g T₀ := by
    unfold nodeT0
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), h⟩)
  omega

/-- A node `k_{T₀} ≤ j < n` of a grid with mesh `≤ 1` has `s_j ≥ log T₀ − 1`. -/
private lemma lbr_lower {n : ℕ} (g : GridNodes n) (hg : g.mesh ≤ 1) {T₀ : ℝ} {j : ℕ}
    (hk : nodeT0 g T₀ ≤ j) (hj : j < n) : Real.log T₀ - 1 ≤ gridTime g j := by
  have h1 := lbr_after g (T₀ := T₀) (j := nodeT0 g T₀ + 1) (by omega) (by omega)
  obtain ⟨-, -, -, hΔ, -⟩ := typicalImproveSteps_time g (nodeT0 g T₀)
  have h2 := lbr_mono g hk
  linarith

/-- The Riemann bound of the closing rows: on the nodes `k_{T₀} ≤ j < n` of a grid with mesh
`≤ 1`, `∑_jΔs_je^{−κ(s_j − log T₀)} ≤ e^{2κ}/κ`. -/
private lemma lbr_riemann {n : ℕ} (g : GridNodes n) (hg : g.mesh ≤ 1) {T₀ κ : ℝ} (hκ : 0 < κ)
    (S : Finset ℕ) (hS : ∀ j ∈ S, nodeT0 g T₀ ≤ j ∧ j < n) :
    ∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
      Real.exp (-(κ * (gridTime g j - Real.log T₀))) ≤ Real.exp (2 * κ) / κ := by
  set k₀ := nodeT0 g T₀ with hk₀
  set a : ℕ → ℝ := fun j => Real.exp (-(κ * (gridTime g j - Real.log T₀))) with ha
  by_cases hn : k₀ < n
  · have hstep : ∀ j, (gridTime g (j + 1) - gridTime g j) * a j ≤
        Real.exp κ / κ * (a j - a (j + 1)) := fun j => by
      obtain ⟨-, -, hΔ0, hΔ, -⟩ := typicalImproveSteps_time g j
      set Δ := gridTime g (j + 1) - gridTime g j with hΔd
      have hΔ1 : Δ ≤ 1 := hΔ.trans hg
      have ea : a (j + 1) = a j * Real.exp (-(κ * Δ)) := by
        simp only [ha, hΔd, ← Real.exp_add]
        congr 1
        ring
      have h1 := Real.add_one_le_exp (κ * Δ)
      have h2 : Real.exp (κ * Δ) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith)
      have h3 : Real.exp (κ * Δ) * Real.exp (-(κ * Δ)) = 1 := by
        rw [← Real.exp_add]; simp
      have h4 : Real.exp (-(κ * Δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have key : κ * Δ ≤ Real.exp κ * (1 - Real.exp (-(κ * Δ))) := by
        have : Real.exp (κ * Δ) * (1 - Real.exp (-(κ * Δ))) ≤
            Real.exp κ * (1 - Real.exp (-(κ * Δ))) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        nlinarith
      have hapos : 0 < a j := Real.exp_pos _
      rw [ea]
      have e : Real.exp κ / κ * (a j - a j * Real.exp (-(κ * Δ))) =
          a j / κ * (Real.exp κ * (1 - Real.exp (-(κ * Δ)))) := by
        field_simp
      rw [e]
      calc Δ * a j = a j / κ * (κ * Δ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
    have hsub : S ⊆ Finset.Ico k₀ n := fun j hj => by
      obtain ⟨h1, h2⟩ := hS j hj
      exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    have hnn : ∀ j ∈ Finset.Ico k₀ n, j ∉ S →
        0 ≤ (gridTime g (j + 1) - gridTime g j) * a j := fun j _ _ => by
      obtain ⟨-, -, hΔ0, -, -⟩ := typicalImproveSteps_time g j
      exact mul_nonneg hΔ0 (Real.exp_pos _).le
    have htel : ∑ j ∈ Finset.Ico k₀ n, (a j - a (j + 1)) = a k₀ - a n := by
      rw [Finset.sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub' (fun i => a (k₀ + i)) (n - k₀)
      simp only [← add_assoc] at this
      rw [this, Nat.add_sub_cancel' hn.le]
      simp
    have hak : a k₀ ≤ Real.exp κ := by
      have := lbr_lower g hg (le_refl k₀) hn
      simp only [ha]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) * a j
        ≤ ∑ j ∈ Finset.Ico k₀ n, (gridTime g (j + 1) - gridTime g j) * a j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
      _ ≤ ∑ j ∈ Finset.Ico k₀ n, Real.exp κ / κ * (a j - a (j + 1)) :=
          Finset.sum_le_sum fun j _ => hstep j
      _ = Real.exp κ / κ * (a k₀ - a n) := by rw [← Finset.mul_sum, htel]
      _ ≤ Real.exp κ / κ * Real.exp κ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 < a n := Real.exp_pos _
          linarith
      _ = Real.exp (2 * κ) / κ := by
          rw [show 2 * κ = κ + κ by ring, Real.exp_add]; ring
  · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      obtain ⟨h1, h2⟩ := hS j hj
      omega
    rw [this, Finset.sum_empty]
    positivity

/-- The column level `lowBar` after `T₀ ≥ 1` against an exponential barrier
`b(T₀, e^s) = e^{a log T₀ + c(s − log T₀)}` with `a ≥ 0`, `0 ≤ c ≤ 1`: for
`s ≥ log T₀ − 1`, `0 ≤ lowBar ≤ e^{log L₁ + 1 + a log T₀ + c(s − log T₀)}`. -/
private lemma lbr_lowBar {L₁ T₀ s a c : ℝ} (b : ℝ → ℝ → ℝ)
    (hb : b T₀ (Real.exp s) = Real.exp (a * Real.log T₀ + c * (s - Real.log T₀)))
    (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀) (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hs : Real.log T₀ - 1 ≤ s) :
    0 ≤ lowBar L₁ T₀ b s ∧ lowBar L₁ T₀ b s ≤
      Real.exp (Real.log L₁ + 1 + (a * Real.log T₀ + c * (s - Real.log T₀))) := by
  have hlT := Real.log_nonneg hT₀
  have hl := Real.log_nonneg hL₁
  unfold lowBar
  split_ifs with h
  · refine ⟨by linarith, ?_⟩
    calc L₁ = Real.exp (Real.log L₁) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  · rw [hb]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith)⟩

/-- The barriers of (13.34) as exponentials: `T₀^a(e^s/T₀)^c = e^{a log T₀ + c(s − log T₀)}`
for `T₀ > 0`. -/
private lemma lbr_bar_exp {T₀ s a c : ℝ} (hT₀ : 0 < T₀) :
    T₀ ^ a * (Real.exp s / T₀) ^ c = Real.exp (a * Real.log T₀ + c * (s - Real.log T₀)) := by
  rw [Real.rpow_def_of_pos hT₀, show Real.exp s / T₀ = Real.exp (s - Real.log T₀) by
    rw [Real.exp_sub, Real.exp_log hT₀], lbr_exp_rpow, Real.exp_add]
  ring_nf

/-- `√(e^a) = e^{a/2}`. -/
private lemma lbr_sqrt_exp (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a / 2) := by
  rw [show Real.exp a = Real.exp (a / 2) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

/-- `(x + y)² ≤ 2e^{2a} + 2e^{2b}` for `0 ≤ x ≤ e^a`, `0 ≤ y ≤ e^b`. -/
private lemma lbr_sq_exp {x y a b : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp a) (hy0 : 0 ≤ y)
    (hy : y ≤ Real.exp b) : (x + y) ^ 2 ≤ 2 * Real.exp (2 * a) + 2 * Real.exp (2 * b) := by
  have ea : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have eb : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [ea, eb]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b), mul_le_mul hx hy hy0 (Real.exp_pos a).le]

/-- The summand of the (13.37) row for `‖w_x‖⁴_{4,μ}` at a node `s ≥ log T₀ − 1`, with the
levels below their barriers times `e^k`: it is at most
`4C_re^{10k+1}Y^{−1}e^{−log T₀/75}e^{−κ(s − log T₀)}` for `0 ≤ κ ≤ 1/96`. -/
private lemma lbr_ptRateL {Cr Y k lt s κ lL lH lU : ℝ} (hY : 0 < Y) (hCr : 0 ≤ Cr) (hk : 0 ≤ k)
    (hlt : 0 ≤ lt) (hs : lt - 1 ≤ s) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 96)
    (h0L : 0 ≤ lL) (hL : lL ≤ Real.exp (k + (0.24 * lt + 0.04 * (s - lt))))
    (h0H : 0 ≤ lH) (hH : lH ≤ Real.exp (k + (0.46 * lt + 0.03 * (s - lt))))
    (h0U : 0 ≤ lU) (hU : lU ≤ Real.exp (k + (0.93 * lt + 0.08 * (s - lt)))) :
    Cr * lL ^ 6 * (lH ^ (1 / 2 : ℝ) * (Real.exp s * lU) ^ (1 / 4 : ℝ) +
        Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ) * lL) ^ 2 / (Real.exp s * Y) /
        (Real.exp (0.24 * lt + 0.04 * (s - lt)) ^ 4) ^ 2 ≤
      4 * Cr * Real.exp (10 * k + 1) / Y *
        (Real.exp (-(lt / 75)) * Real.exp (-(κ * (s - lt)))) := by
  set pL := k + (0.24 * lt + 0.04 * (s - lt)) with hpL
  set pH := k + (0.46 * lt + 0.03 * (s - lt)) with hpH
  set pU := k + (0.93 * lt + 0.08 * (s - lt)) with hpU
  have e1 : lH ^ (1 / 2 : ℝ) ≤ Real.exp (pH * (1 / 2)) :=
    (Real.rpow_le_rpow h0H hH (by norm_num)).trans_eq (lbr_exp_rpow _ _)
  have e2 : (Real.exp s * lU) ^ (1 / 4 : ℝ) ≤ Real.exp ((s + pU) * (1 / 4)) := by
    refine (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hU
      (Real.exp_pos _).le) (by norm_num)).trans_eq ?_
    rw [← Real.exp_add, lbr_exp_rpow]
  have e4 : lL ^ (2 / 3 : ℝ) ≤ Real.exp (pL * (2 / 3)) :=
    (Real.rpow_le_rpow h0L hL (by norm_num)).trans_eq (lbr_exp_rpow _ _)
  have hA : lH ^ (1 / 2 : ℝ) * (Real.exp s * lU) ^ (1 / 4 : ℝ) ≤
      Real.exp (pH * (1 / 2) + (s + pU) * (1 / 4)) := by
    rw [Real.exp_add]; exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have hB : Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ) * lL ≤
      Real.exp (s * (1 / 3) + pL * (2 / 3) + pL) := by
    rw [Real.exp_add, Real.exp_add, lbr_exp_rpow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left e4 (by positivity)) hL h0L (by positivity)
  have hsq := lbr_sq_exp (by positivity) hA (by positivity) hB
  have h6 : lL ^ 6 ≤ Real.exp (pL * 6) :=
    (pow_le_pow_left₀ h0L hL 6).trans_eq (by rw [lbr_exp_pow]; norm_num)
  rw [div_div, div_le_iff₀ (by positivity), lbr_exp_pow, lbr_exp_pow]
  set E := 10 * k + 1 + -(lt / 75) + -(κ * (s - lt)) + s + (0.24 * lt + 0.04 * (s - lt)) * 4 * 2
    with hE
  have hE1 : Real.exp (pL * 6) * Real.exp (2 * (pH * (1 / 2) + (s + pU) * (1 / 4))) ≤
      Real.exp E := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.51 - κ)
        (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  have hE2 : Real.exp (pL * 6) * Real.exp (2 * (s * (1 / 3) + pL * (2 / 3) + pL)) ≤
      Real.exp E := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.28 - κ)
        (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  calc Cr * lL ^ 6 * (lH ^ (1 / 2 : ℝ) * (Real.exp s * lU) ^ (1 / 4 : ℝ) +
        Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ) * lL) ^ 2
      ≤ Cr * Real.exp (pL * 6) * (2 * Real.exp (2 * (pH * (1 / 2) + (s + pU) * (1 / 4))) +
          2 * Real.exp (2 * (s * (1 / 3) + pL * (2 / 3) + pL))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h6 hCr) hsq (sq_nonneg _) (by positivity)
    _ = 2 * Cr * (Real.exp (pL * 6) * Real.exp (2 * (pH * (1 / 2) + (s + pU) * (1 / 4))) +
          Real.exp (pL * 6) * Real.exp (2 * (s * (1 / 3) + pL * (2 / 3) + pL))) := by ring
    _ ≤ 2 * Cr * (Real.exp E + Real.exp E) := by gcongr
    _ = _ := by
        rw [hE, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        field_simp
        ring_nf

/-- The summand of the (13.37) row for `‖p_ow_x‖²_{2,μ}` at a node `s ≥ log T₀ − 1`: it is at
most `4C_re^{6k+1}Y^{−1}e^{−log T₀/75}e^{−κ(s − log T₀)}` for `0 ≤ κ ≤ 1/96`. -/
private lemma lbr_ptRateH {Cr Y k lt s κ lL lH lU : ℝ} (hY : 0 < Y) (hCr : 0 ≤ Cr) (hk : 0 ≤ k)
    (hlt : 0 ≤ lt) (hs : lt - 1 ≤ s) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 96)
    (h0L : 0 ≤ lL) (hL : lL ≤ Real.exp (k + (0.24 * lt + 0.04 * (s - lt))))
    (h0H : 0 ≤ lH) (hH : lH ≤ Real.exp (k + (0.46 * lt + 0.03 * (s - lt))))
    (h0U : 0 ≤ lU) (hU : lU ≤ Real.exp (k + (0.93 * lt + 0.08 * (s - lt)))) :
    Cr * lH ^ 2 * (lU + lH ^ (1 / 2 : ℝ) * (Real.exp s * lU) ^ (1 / 4 : ℝ) * lL) ^ 2 /
        (Real.exp s * Y) / (Real.exp (0.46 * lt + 0.03 * (s - lt)) ^ 2) ^ 2 ≤
      4 * Cr * Real.exp (6 * k + 1) / Y * (Real.exp (-(lt / 75)) * Real.exp (-(κ * (s - lt)))) := by
  set pL := k + (0.24 * lt + 0.04 * (s - lt)) with hpL
  set pH := k + (0.46 * lt + 0.03 * (s - lt)) with hpH
  set pU := k + (0.93 * lt + 0.08 * (s - lt)) with hpU
  have e1 : lH ^ (1 / 2 : ℝ) ≤ Real.exp (pH * (1 / 2)) :=
    (Real.rpow_le_rpow h0H hH (by norm_num)).trans_eq (lbr_exp_rpow _ _)
  have e2 : (Real.exp s * lU) ^ (1 / 4 : ℝ) ≤ Real.exp ((s + pU) * (1 / 4)) := by
    refine (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hU
      (Real.exp_pos _).le) (by norm_num)).trans_eq ?_
    rw [← Real.exp_add, lbr_exp_rpow]
  have hB : lH ^ (1 / 2 : ℝ) * (Real.exp s * lU) ^ (1 / 4 : ℝ) * lL ≤
      Real.exp (pH * (1 / 2) + (s + pU) * (1 / 4) + pL) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) hL h0L (by positivity)
  have hsq := lbr_sq_exp h0U hU (by positivity) hB
  have h2 : lH ^ 2 ≤ Real.exp (pH * 2) :=
    (pow_le_pow_left₀ h0H hH 2).trans_eq (by rw [lbr_exp_pow]; norm_num)
  rw [div_div, div_le_iff₀ (by positivity), lbr_exp_pow, lbr_exp_pow]
  set E := 6 * k + 1 + -(lt / 75) + -(κ * (s - lt)) + s + (0.46 * lt + 0.03 * (s - lt)) * 2 * 2
    with hE
  have hE1 : Real.exp (pH * 2) * Real.exp (2 * pU) ≤ Real.exp E := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.9 - κ) (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  have hE2 : Real.exp (pH * 2) * Real.exp (2 * (pH * (1 / 2) + (s + pU) * (1 / 4) + pL)) ≤
      Real.exp E := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.41 - κ)
        (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  calc Cr * lH ^ 2 * (lU + lH ^ (1 / 2 : ℝ) * (Real.exp s * lU) ^ (1 / 4 : ℝ) * lL) ^ 2
      ≤ Cr * Real.exp (pH * 2) * (2 * Real.exp (2 * pU) +
          2 * Real.exp (2 * (pH * (1 / 2) + (s + pU) * (1 / 4) + pL))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hCr) hsq (sq_nonneg _) (by positivity)
    _ = 2 * Cr * (Real.exp (pH * 2) * Real.exp (2 * pU) +
          Real.exp (pH * 2) * Real.exp (2 * (pH * (1 / 2) + (s + pU) * (1 / 4) + pL))) := by ring
    _ ≤ 2 * Cr * (Real.exp E + Real.exp E) := by gcongr
    _ = _ := by
        rw [hE, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        field_simp
        ring_nf

/-- The drift part of the summands of the second rows: for `Y ≥ 1`, `0 ≤ ℓ_H ≤ e^{p_H}`,
`0 ≤ ℓ_L ≤ e^{p_L}`, `p_H, p_L ≥ 0`,
`C_zY^{−1/2}(1 + log Y)⁶((1 + ℓ_H)/e^s + (1 + ℓ_L²)/e^{s/2})√Y ≤
2C_z(1 + log Y)⁶(e^{p_H − s} + e^{2p_L − s/2})`. -/
private lemma lbr_zb {Cz Y s pH pL lH lL : ℝ} (hY : 1 ≤ Y) (hCz : 0 ≤ Cz) (hpH : 0 ≤ pH)
    (hpL : 0 ≤ pL) (hH : lH ≤ Real.exp pH) (h0L : 0 ≤ lL)
    (hL : lL ≤ Real.exp pL) :
    Real.sqrt Y * (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
      ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s))) ≤
      2 * Cz * (1 + Real.log Y) ^ 6 * (Real.exp (pH - s) + Real.exp (2 * pL - s / 2)) := by
  have hY0 : 0 < Y := by linarith
  have hYY : Real.sqrt Y * Y ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]; norm_num
  have hlog : 0 ≤ (1 + Real.log Y) ^ 6 := by
    have := Real.log_nonneg hY; positivity
  have h1 : 1 + lH ≤ 2 * Real.exp pH := by
    have := Real.one_le_exp hpH; linarith
  have h2 : 1 + lL ^ 2 ≤ 2 * Real.exp (2 * pL) := by
    have := Real.one_le_exp (by linarith : 0 ≤ 2 * pL)
    have : lL ^ 2 ≤ Real.exp (2 * pL) :=
      (pow_le_pow_left₀ h0L hL 2).trans_eq (by rw [lbr_exp_pow]; ring_nf)
    linarith
  have e1 : (1 + lH) / Real.exp s ≤ 2 * Real.exp (pH - s) := by
    rw [Real.exp_sub, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (Real.exp_pos _).le
  have e2 : (1 + lL ^ 2) / Real.sqrt (Real.exp s) ≤ 2 * Real.exp (2 * pL - s / 2) := by
    rw [lbr_sqrt_exp, Real.exp_sub, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (Real.exp_pos _).le
  calc Real.sqrt Y * (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
        ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)))
      = Real.sqrt Y * Y ^ (-(1 / 2 : ℝ)) * (Cz * (1 + Real.log Y) ^ 6 *
        ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s))) := by ring
    _ = Cz * (1 + Real.log Y) ^ 6 *
        ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)) := by rw [hYY, one_mul]
    _ ≤ Cz * (1 + Real.log Y) ^ 6 * (2 * Real.exp (pH - s) + 2 * Real.exp (2 * pL - s / 2)) := by
        gcongr
    _ = _ := by ring

/-- The summand of the second row for `‖w_x‖⁴_{4,μ}` (the (13.39) drift with `z_b` of (13.36)
and the injection, over `L_b⁴`) at a node `log T₀ − 1 ≤ s ≤ 3 log Y`: it is at most
`(4C_dC_z(1 + log Y)⁶e^{6k+1} + C_i(3e^{4k+2} + e^{1 − Y/4}Y⁹))e^{−log T₀/75}e^{−κ(s − log T₀)}`
for `0 ≤ κ ≤ 1/96` with `κ(s − log T₀) ≤ log T₀/8`. -/
private lemma lbr_ptDriftL {Cd Cz Ci Y 𝔪 δ k lt s κ lL lH : ℝ} (hY : 1 ≤ Y) (hCd : 0 ≤ Cd)
    (hCz : 0 ≤ Cz) (hCi : 0 ≤ Ci) (hk : 1 ≤ k) (hlt : 0 ≤ lt) (hs : lt - 1 ≤ s)
    (hs3 : s ≤ 3 * Real.log Y) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 96) (hκσ : κ * (s - lt) ≤ lt / 8)
    (hYδ : Y ^ (-(δ / 4)) = Real.exp (-(lt / 4))) (h𝔪 : 𝔪 ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-(Y / 4)))
    (h0L : 0 ≤ lL) (hL : lL ≤ Real.exp (k + (0.24 * lt + 0.04 * (s - lt))))
    (h0H : 0 ≤ lH) (hH : lH ≤ Real.exp (k + (0.46 * lt + 0.03 * (s - lt)))) :
    (Cd * lL ^ 3 * Real.sqrt (Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ) * Y) *
        (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
          ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s))) +
      Ci * (Y ^ (-(δ / 4)) * lL ^ 4 + 𝔪 ^ (-(1 / 4 : ℝ)) * (Real.exp s * Y) ^ 2 +
        lL ^ 2 * (Real.sqrt Y + Y * lL ^ 2) / (Real.exp s * Y))) /
      Real.exp (0.24 * lt + 0.04 * (s - lt)) ^ 4 ≤
      (4 * Cd * Cz * (1 + Real.log Y) ^ 6 * Real.exp (6 * k + 1) +
        Ci * (3 * Real.exp (4 * k + 2) + Real.exp (1 - Y / 4 + 9 * Real.log Y))) *
        (Real.exp (-(lt / 75)) * Real.exp (-(κ * (s - lt)))) := by
  set u := Real.log Y with hu
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 ≤ u := Real.log_nonneg hY
  have hYu : Y = Real.exp u := (Real.exp_log hY0).symm
  set pL := k + (0.24 * lt + 0.04 * (s - lt)) with hpL
  set pH := k + (0.46 * lt + 0.03 * (s - lt)) with hpH
  set lb := 0.24 * lt + 0.04 * (s - lt) with hlb
  have hpL0 : 0 ≤ pL := by linarith
  have hpH0 : 0 ≤ pH := by linarith
  have hlog : 0 ≤ (1 + u) ^ 6 := by positivity
  -- the drift part
  have hZ := lbr_zb (s := s) hY hCz hpH0 hpL0 hH h0L hL
  have hr : Real.sqrt (Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ)) ≤
      Real.exp ((s * (1 / 3) + pL * (2 / 3)) / 2) := by
    rw [← lbr_sqrt_exp, Real.exp_add, lbr_exp_rpow]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact (Real.rpow_le_rpow h0L hL (by norm_num)).trans_eq (lbr_exp_rpow _ _)
  have h3 : lL ^ 3 ≤ Real.exp (pL * 3) :=
    (pow_le_pow_left₀ h0L hL 3).trans_eq (by rw [lbr_exp_pow]; norm_num)
  have hZ0 : 0 ≤ Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
      ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)) := by positivity
  set ED := 6 * k + 1 + -(lt / 75) + -(κ * (s - lt)) + lb * 4 with hED
  set EI := 4 * k + 2 + -(lt / 75) + -(κ * (s - lt)) + lb * 4 with hEI
  set Em := 1 - Y / 4 + 9 * u + -(lt / 75) + -(κ * (s - lt)) + lb * 4 with hEm
  have hD1 : Real.exp (pL * 3) * Real.exp ((s * (1 / 3) + pL * (2 / 3)) / 2) *
      Real.exp (pH - s) ≤ Real.exp ED := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.83 - κ) (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  have hD2 : Real.exp (pL * 3) * Real.exp ((s * (1 / 3) + pL * (2 / 3)) / 2) *
      Real.exp (2 * pL - s / 2) ≤ Real.exp ED := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.28 - κ) (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  have hD : Cd * lL ^ 3 * Real.sqrt (Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ) * Y) *
      (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
        ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s))) ≤
      4 * Cd * Cz * (1 + u) ^ 6 * Real.exp ED := by
    rw [Real.sqrt_mul (by positivity) Y]
    calc Cd * lL ^ 3 * (Real.sqrt (Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ)) * Real.sqrt Y) *
          (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
            ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)))
        = Cd * lL ^ 3 * Real.sqrt (Real.exp s ^ (1 / 3 : ℝ) * lL ^ (2 / 3 : ℝ)) *
          (Real.sqrt Y * (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
            ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)))) := by ring
      _ ≤ Cd * Real.exp (pL * 3) * Real.exp ((s * (1 / 3) + pL * (2 / 3)) / 2) *
          (2 * Cz * (1 + u) ^ 6 * (Real.exp (pH - s) + Real.exp (2 * pL - s / 2))) := by
          gcongr
      _ = 2 * Cd * Cz * (1 + u) ^ 6 *
          (Real.exp (pL * 3) * Real.exp ((s * (1 / 3) + pL * (2 / 3)) / 2) * Real.exp (pH - s) +
            Real.exp (pL * 3) * Real.exp ((s * (1 / 3) + pL * (2 / 3)) / 2) *
              Real.exp (2 * pL - s / 2)) := by ring
      _ ≤ 2 * Cd * Cz * (1 + u) ^ 6 * (Real.exp ED + Real.exp ED) := by gcongr
      _ = 4 * Cd * Cz * (1 + u) ^ 6 * Real.exp ED := by ring
  -- the injection part
  have hI1 : Y ^ (-(δ / 4)) * lL ^ 4 ≤ Real.exp EI := by
    rw [hYδ]
    have h4 : lL ^ 4 ≤ Real.exp (pL * 4) :=
      (pow_le_pow_left₀ h0L hL 4).trans_eq (by rw [lbr_exp_pow]; norm_num)
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hI2 : 𝔪 ^ (-(1 / 4 : ℝ)) * (Real.exp s * Y) ^ 2 ≤ Real.exp Em := by
    refine (mul_le_mul_of_nonneg_right h𝔪 (sq_nonneg _)).trans ?_
    rw [hYu, ← Real.exp_add, lbr_exp_pow, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1.84) (by linarith : (0 : ℝ) ≤ 3 * u - s)])
  have hI3 : lL ^ 2 * (Real.sqrt Y + Y * lL ^ 2) / (Real.exp s * Y) ≤ 2 * Real.exp EI := by
    have hsY : Real.sqrt Y ≤ Y := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : lL ^ 2 ≤ Real.exp (pL * 2) :=
      (pow_le_pow_left₀ h0L hL 2).trans_eq (by rw [lbr_exp_pow]; norm_num)
    have h4 : lL ^ 4 ≤ Real.exp (pL * 4) :=
      (pow_le_pow_left₀ h0L hL 4).trans_eq (by rw [lbr_exp_pow]; norm_num)
    have k1' : lL ^ 2 ≤ Real.exp EI * Real.exp s := h2.trans (by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1.08 - κ)
          (by linarith : (0 : ℝ) ≤ s - lt + 1)]))
    have k2' : lL ^ 4 ≤ Real.exp EI * Real.exp s := h4.trans (by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - κ) (by linarith : (0 : ℝ) ≤ s - lt + 1)]))
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * Real.exp EI * (Real.exp s * Y) =
        Y * (Real.exp EI * Real.exp s + Real.exp EI * Real.exp s) := by ring
    rw [e]
    calc lL ^ 2 * (Real.sqrt Y + Y * lL ^ 2) ≤ lL ^ 2 * (Y + Y * lL ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = Y * (lL ^ 2 + lL ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hY0.le
  rw [div_le_iff₀ (by positivity), lbr_exp_pow, Nat.cast_ofNat]
  have e : (4 * Cd * Cz * (1 + u) ^ 6 * Real.exp (6 * k + 1) +
        Ci * (3 * Real.exp (4 * k + 2) + Real.exp (1 - Y / 4 + 9 * u))) *
        (Real.exp (-(lt / 75)) * Real.exp (-(κ * (s - lt)))) * Real.exp (lb * 4) =
      4 * Cd * Cz * (1 + u) ^ 6 * Real.exp ED + Ci * (3 * Real.exp EI + Real.exp Em) := by
    rw [hED, hEI, hEm]
    simp only [Real.exp_add]
    ring
  rw [e]
  have hI : Y ^ (-(δ / 4)) * lL ^ 4 + 𝔪 ^ (-(1 / 4 : ℝ)) * (Real.exp s * Y) ^ 2 +
      lL ^ 2 * (Real.sqrt Y + Y * lL ^ 2) / (Real.exp s * Y) ≤ 3 * Real.exp EI + Real.exp Em := by
    linarith
  exact add_le_add hD (mul_le_mul_of_nonneg_left hI hCi)

/-- The summand of the second row for `‖p_ow_x‖²_{2,μ}` (the (13.39) drift with `z_b` of
(13.36) and the injection, over `H_b²`) at a node `s ≥ log T₀ − 1`: it is at most
`(4C_dC_z(1 + log Y)⁶e^{4k+1} + 3C_ie^{4k+2})e^{−log T₀/75}e^{−κ(s − log T₀)}`
for `0 ≤ κ ≤ 1/96`. -/
private lemma lbr_ptDriftH {Cd Cz Ci Y k lt s κ lL lH lU : ℝ} (hY : 1 ≤ Y) (hCd : 0 ≤ Cd)
    (hCz : 0 ≤ Cz) (hCi : 0 ≤ Ci) (hk : 1 ≤ k) (hlt : 0 ≤ lt) (hs : lt - 1 ≤ s)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 96)
    (h0L : 0 ≤ lL) (hL : lL ≤ Real.exp (k + (0.24 * lt + 0.04 * (s - lt))))
    (h0H : 0 ≤ lH) (hH : lH ≤ Real.exp (k + (0.46 * lt + 0.03 * (s - lt))))
    (h0U : 0 ≤ lU) (hU : lU ≤ Real.exp (k + (0.93 * lt + 0.08 * (s - lt)))) :
    (Cd * lH * Real.sqrt (lU * Y) * (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
        ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s))) +
      Ci * (1 + lH ^ 2 + lL ^ 4) / Real.exp s) / Real.exp (0.46 * lt + 0.03 * (s - lt)) ^ 2 ≤
      (4 * Cd * Cz * (1 + Real.log Y) ^ 6 * Real.exp (4 * k + 1) + 3 * Ci * Real.exp (4 * k + 2)) *
        (Real.exp (-(lt / 75)) * Real.exp (-(κ * (s - lt)))) := by
  set u := Real.log Y with hu
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 ≤ u := Real.log_nonneg hY
  set pL := k + (0.24 * lt + 0.04 * (s - lt)) with hpL
  set pH := k + (0.46 * lt + 0.03 * (s - lt)) with hpH
  set pU := k + (0.93 * lt + 0.08 * (s - lt)) with hpU
  set lb := 0.46 * lt + 0.03 * (s - lt) with hlb
  have hpL0 : 0 ≤ pL := by linarith
  have hpH0 : 0 ≤ pH := by linarith
  have hlog : 0 ≤ (1 + u) ^ 6 := by positivity
  have hZ := lbr_zb (s := s) hY hCz hpH0 hpL0 hH h0L hL
  have hr : Real.sqrt lU ≤ Real.exp (pU / 2) := by
    rw [← lbr_sqrt_exp]; exact Real.sqrt_le_sqrt hU
  have hZ0 : 0 ≤ Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
      ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)) := by positivity
  set ED := 4 * k + 1 + -(lt / 75) + -(κ * (s - lt)) + lb * 2 with hED
  set EI := 4 * k + 2 + -(lt / 75) + -(κ * (s - lt)) + lb * 2 with hEI
  have hD1 : Real.exp pH * Real.exp (pU / 2) * Real.exp (pH - s) ≤ Real.exp ED := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.96 - κ) (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  have hD2 : Real.exp pH * Real.exp (pU / 2) * Real.exp (2 * pL - s / 2) ≤ Real.exp ED := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.41 - κ) (by linarith : (0 : ℝ) ≤ s - lt + 1)])
  have hD : Cd * lH * Real.sqrt (lU * Y) * (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
      ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s))) ≤
      4 * Cd * Cz * (1 + u) ^ 6 * Real.exp ED := by
    rw [Real.sqrt_mul h0U Y]
    calc Cd * lH * (Real.sqrt lU * Real.sqrt Y) * (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
          ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)))
        = Cd * lH * Real.sqrt lU * (Real.sqrt Y * (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + u) ^ 6 *
          ((1 + lH) / Real.exp s + (1 + lL ^ 2) / Real.sqrt (Real.exp s)))) := by ring
      _ ≤ Cd * Real.exp pH * Real.exp (pU / 2) *
          (2 * Cz * (1 + u) ^ 6 * (Real.exp (pH - s) + Real.exp (2 * pL - s / 2))) := by gcongr
      _ = 2 * Cd * Cz * (1 + u) ^ 6 *
          (Real.exp pH * Real.exp (pU / 2) * Real.exp (pH - s) +
            Real.exp pH * Real.exp (pU / 2) * Real.exp (2 * pL - s / 2)) := by ring
      _ ≤ 2 * Cd * Cz * (1 + u) ^ 6 * (Real.exp ED + Real.exp ED) := by gcongr
      _ = 4 * Cd * Cz * (1 + u) ^ 6 * Real.exp ED := by ring
  have hI : Ci * (1 + lH ^ 2 + lL ^ 4) / Real.exp s ≤ 3 * Ci * Real.exp EI := by
    have k0 : (1 : ℝ) ≤ Real.exp EI * Real.exp s := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1.06 - κ)
          (by linarith : (0 : ℝ) ≤ s - lt + 1)])
    have k1 : lH ^ 2 ≤ Real.exp EI * Real.exp s :=
      ((pow_le_pow_left₀ h0H hH 2).trans_eq
        (show Real.exp pH ^ 2 = Real.exp (pH * 2) by rw [lbr_exp_pow]; norm_num)).trans (by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - κ)
            (by linarith : (0 : ℝ) ≤ s - lt + 1)]))
    have k2 : lL ^ 4 ≤ Real.exp EI * Real.exp s :=
      ((pow_le_pow_left₀ h0L hL 4).trans_eq
        (show Real.exp pL ^ 4 = Real.exp (pL * 4) by rw [lbr_exp_pow]; norm_num)).trans (by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.9 - κ)
            (by linarith : (0 : ℝ) ≤ s - lt + 1)]))
    rw [div_le_iff₀ (Real.exp_pos _)]
    calc Ci * (1 + lH ^ 2 + lL ^ 4) ≤ Ci * (3 * (Real.exp EI * Real.exp s)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCi
      _ = 3 * Ci * Real.exp EI * Real.exp s := by ring
  rw [div_le_iff₀ (by positivity), lbr_exp_pow, Nat.cast_ofNat]
  have e : (4 * Cd * Cz * (1 + u) ^ 6 * Real.exp (4 * k + 1) + 3 * Ci * Real.exp (4 * k + 2)) *
        (Real.exp (-(lt / 75)) * Real.exp (-(κ * (s - lt)))) * Real.exp (lb * 2) =
      4 * Cd * Cz * (1 + u) ^ 6 * Real.exp ED + 3 * Ci * Real.exp EI := by
    rw [hED, hEI]
    simp only [Real.exp_add]
    ring
  rw [e]
  exact add_le_add hD hI

/-- `(1 + log Y)⁶ ≤ (1 + 1/ε)⁶Y^{6ε}` for `ε > 0`, `Y ≥ 1`. -/
private lemma lbr_log6 {Y ε : ℝ} (hY : 1 ≤ Y) (hε : 0 < ε) :
    (1 + Real.log Y) ^ 6 ≤ (1 + 1 / ε) ^ 6 * Y ^ (6 * ε) := by
  have hY0 : 0 < Y := by linarith
  have h1 : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε.le
  have h2 : Real.log (Y ^ ε) ≤ Y ^ ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hY0] at h2
  have h3 : Real.log Y ≤ Y ^ ε / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have h4 : 1 + Real.log Y ≤ (1 + 1 / ε) * Y ^ ε := by
    have : Y ^ ε / ε = 1 / ε * Y ^ ε := by ring
    nlinarith
  have h0 : 0 ≤ 1 + Real.log Y := by have := Real.log_nonneg hY; linarith
  calc (1 + Real.log Y) ^ 6 ≤ ((1 + 1 / ε) * Y ^ ε) ^ 6 := pow_le_pow_left₀ h0 h4 6
    _ = (1 + 1 / ε) ^ 6 * Y ^ (6 * ε) := by
        rw [mul_pow, ← Real.rpow_natCast (Y ^ ε), ← Real.rpow_mul hY0.le]
        congr 2
        push_cast
        ring

/-- `e^{1 − Y/4 + 9 log Y} ≤ e·10!·4¹⁰/Y` for `Y ≥ 1`. -/
private lemma lbr_expY {Y : ℝ} (hY : 1 ≤ Y) :
    Real.exp (1 - Y / 4 + 9 * Real.log Y) ≤ Real.exp 1 * (Nat.factorial 10 * 4 ^ 10) / Y := by
  have hY0 : 0 < Y := by linarith
  have h := Real.pow_div_factorial_le_exp (x := Y / 4) (by linarith) 10
  have e9 : Real.exp (9 * Real.log Y) = Y ^ 9 := by
    rw [mul_comm, ← Nat.cast_ofNat, ← lbr_exp_pow, Real.exp_log hY0]
  rw [Real.exp_add, Real.exp_sub, e9, le_div_iff₀ hY0]
  have hf : (0 : ℝ) < Nat.factorial 10 := by positivity
  have h' : Y ^ 10 ≤ Nat.factorial 10 * 4 ^ 10 * Real.exp (Y / 4) := by
    rw [div_le_iff₀ hf, div_pow] at h
    have : (4 : ℝ) ^ 10 > 0 := by positivity
    rw [div_le_iff₀ this] at h
    linarith
  have hE := Real.exp_pos (Y / 4)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hE]
  calc Real.exp 1 * Y ^ 9 * Y = Real.exp 1 * Y ^ 10 := by ring
    _ ≤ Real.exp 1 * (Nat.factorial 10 * 4 ^ 10 * Real.exp (Y / 4)) :=
        mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
    _ = _ := by ring

/-- `A·Y^{−r} ≤ 1` once `Y ≥ (A + 1)^{1/r}`, for `A ≥ 0`, `r > 0`. -/
private lemma lbr_small {A r Y : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hY : (A + 1) ^ (1 / r) ≤ Y) :
    A * Y ^ (-r) ≤ 1 := by
  have h0 : 0 < (A + 1) ^ (1 / r) := Real.rpow_pos_of_pos (by linarith) _
  have hY0 : 0 < Y := lt_of_lt_of_le h0 hY
  have h1 : A + 1 ≤ Y ^ r := by
    have := Real.rpow_le_rpow h0.le hY hr.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hr.ne', Real.rpow_one] at this
  rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hY0 _)]
  linarith

/-- The closing rows for `‖w_x‖⁴_{4,μ}`, after the normalization by `b = L_b⁴`, on the nodes
`k_{T₀} ≤ j < n` with `s_j ≤ 3 log Y`, at the column levels `ℓ` of §13.8, for every grid with
mesh `≤ 1`, once `Y ≥ Y₀(δ)`, `Y ≤ log 𝔪 ≤ Y/c_Y`: the sum of `Δs_j` times the (13.37)
 rate over `b²` times `10⁴(D_* + 2)log 𝔪` is at most `1`, and the sum of `Δs_j`
times the (13.39) drift (with `z_b` of (13.36), second line) plus the injection,
over `b`, is at most `1/100`. -/
theorem lowBarrierRates_rowsL (cY L₁ DS Cr Cd Ci Cz : ℝ) (hcY : 0 < cY) (hL₁ : 1 ≤ L₁)
    (hDS : 0 < DS) (hCr : 0 < Cr) (hCd : 0 < Cd) (hCi : 0 < Ci) (hCz : 0 < Cz) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ Y₀ : ℝ, ∀ 𝔪 Y : ℝ, Y₀ ≤ Y → Y ≤ Real.log 𝔪 →
    Real.log 𝔪 ≤ Y / cY → ∀ (n : ℕ) (g : GridNodes n), g.mesh ≤ 1 →
    (∑ j ∈ (Finset.range n).filter
        (fun j => nodeT0 g (Y ^ δ) ≤ j ∧ gridTime g j ≤ 3 * Real.log Y),
      (gridTime g (j + 1) - gridTime g j) *
        (Cr * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 6 *
          (lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ (1 / 2 : ℝ) *
              (Real.exp (gridTime g j) * lowBar L₁ (Y ^ δ) barU (gridTime g j)) ^ (1 / 4 : ℝ) +
            Real.exp (gridTime g j) ^ (1 / 3 : ℝ) *
              lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ (2 / 3 : ℝ) *
              lowBar L₁ (Y ^ δ) barL (gridTime g j)) ^ 2 / (Real.exp (gridTime g j) * Y)) /
        (barL (Y ^ δ) (Real.exp (gridTime g j)) ^ 4) ^ 2) * (10000 * (DS + 2) * Real.log 𝔪) ≤ 1 ∧
    ∑ j ∈ (Finset.range n).filter
        (fun j => nodeT0 g (Y ^ δ) ≤ j ∧ gridTime g j ≤ 3 * Real.log Y),
      (gridTime g (j + 1) - gridTime g j) *
        (Cd * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 3 *
            Real.sqrt (Real.exp (gridTime g j) ^ (1 / 3 : ℝ) *
              lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ (2 / 3 : ℝ) * Y) *
            (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
              ((1 + lowBar L₁ (Y ^ δ) barH (gridTime g j)) / Real.exp (gridTime g j) +
                (1 + lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2) /
                  Real.sqrt (Real.exp (gridTime g j)))) +
          Ci * (Y ^ (-(δ / 4)) * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 4 +
            𝔪 ^ (-(1 / 4 : ℝ)) * (Real.exp (gridTime g j) * Y) ^ 2 +
            lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2 *
              (Real.sqrt Y + Y * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2) /
              (Real.exp (gridTime g j) * Y))) /
        barL (Y ^ δ) (Real.exp (gridTime g j)) ^ 4 ≤ 1 / 100 := by
  intro δ hδ0 hδ
  set κ := δ / 24 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 96 := by rw [hκ]; linarith
  set k := Real.log L₁ + 1 with hk
  have hk1 : 1 ≤ k := by have := Real.log_nonneg hL₁; linarith
  set R := Real.exp (2 * κ) / κ with hR
  have hR0 : 0 ≤ R := by positivity
  set M10 : ℝ := Real.exp 1 * (Nat.factorial 10 * 4 ^ 10) with hM10d
  have hM10 : 0 ≤ M10 := by positivity
  set A₁ := 4 * Cr * Real.exp (10 * k + 1) * R * (10000 * (DS + 2)) / cY with hA₁
  set A₂ := (4 * Cd * Cz * (1 + 1 / (δ / 900)) ^ 6 * Real.exp (6 * k + 1) +
    Ci * (3 * Real.exp (4 * k + 2) + M10)) * R with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨max 1 (max ((A₁ + 1) ^ (1 / (δ / 75))) ((100 * A₂ + 1) ^ (1 / (δ / 150)))), ?_⟩
  intro 𝔪 Y hY0 hYl hlY n g hg
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY0
  have hYa : (A₁ + 1) ^ (1 / (δ / 75)) ≤ Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY0
  have hYb : (100 * A₂ + 1) ^ (1 / (δ / 150)) ≤ Y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY0
  have hYpos : 0 < Y := by linarith
  have hu0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hT₀ : 1 ≤ Y ^ δ := Real.one_le_rpow hY1 hδ0.le
  have hT₀0 : 0 < Y ^ δ := by linarith
  set lt := Real.log (Y ^ δ) with hlt
  have hlt_eq : lt = δ * Real.log Y := Real.log_rpow hYpos δ
  have hlt0 : 0 ≤ lt := by rw [hlt_eq]; positivity
  have hexp75 : Real.exp (-(lt / 75)) = Y ^ (-(δ / 75)) := by
    rw [Real.rpow_def_of_pos hYpos, hlt_eq]; ring_nf
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := by linarith
  set S := (Finset.range n).filter
    (fun j => nodeT0 g (Y ^ δ) ≤ j ∧ gridTime g j ≤ 3 * Real.log Y) with hS
  have hmem : ∀ j ∈ S, nodeT0 g (Y ^ δ) ≤ j ∧ j < n ∧ gridTime g j ≤ 3 * Real.log Y :=
    fun j hj => by
      rw [hS, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨hj.2.1, hj.1, hj.2.2⟩
  have hRie := lbr_riemann g hg hκ0 S (fun j hj => ⟨(hmem j hj).1, (hmem j hj).2.1⟩)
  have hfacts : ∀ j ∈ S, 0 ≤ gridTime g (j + 1) - gridTime g j ∧ lt - 1 ≤ gridTime g j ∧
      (0 ≤ lowBar L₁ (Y ^ δ) barL (gridTime g j) ∧ lowBar L₁ (Y ^ δ) barL (gridTime g j) ≤
        Real.exp (k + (0.24 * lt + 0.04 * (gridTime g j - lt)))) ∧
      (0 ≤ lowBar L₁ (Y ^ δ) barH (gridTime g j) ∧ lowBar L₁ (Y ^ δ) barH (gridTime g j) ≤
        Real.exp (k + (0.46 * lt + 0.03 * (gridTime g j - lt)))) ∧
      (0 ≤ lowBar L₁ (Y ^ δ) barU (gridTime g j) ∧ lowBar L₁ (Y ^ δ) barU (gridTime g j) ≤
        Real.exp (k + (0.93 * lt + 0.08 * (gridTime g j - lt)))) ∧
      barL (Y ^ δ) (Real.exp (gridTime g j)) = Real.exp (0.24 * lt + 0.04 * (gridTime g j - lt)) ∧
      barH (Y ^ δ) (Real.exp (gridTime g j)) = Real.exp (0.46 * lt + 0.03 * (gridTime g j - lt)) :=
    fun j hj => by
      obtain ⟨h1, h2, -⟩ := hmem j hj
      obtain ⟨-, -, hΔ0, -, -⟩ := typicalImproveSteps_time g j
      have hs := lbr_lower g hg h1 h2
      have bL : barL (Y ^ δ) (Real.exp (gridTime g j)) =
          Real.exp (0.24 * lt + 0.04 * (gridTime g j - lt)) := by
        unfold barL; exact lbr_bar_exp hT₀0
      have bH : barH (Y ^ δ) (Real.exp (gridTime g j)) =
          Real.exp (0.46 * lt + 0.03 * (gridTime g j - lt)) := by
        unfold barH; exact lbr_bar_exp hT₀0
      have bU : barU (Y ^ δ) (Real.exp (gridTime g j)) =
          Real.exp (0.93 * lt + 0.08 * (gridTime g j - lt)) := by
        unfold barU; exact lbr_bar_exp hT₀0
      exact ⟨hΔ0, hs, lbr_lowBar barL bL hL₁ hT₀ (by norm_num) (by norm_num) (by norm_num) hs,
        lbr_lowBar barH bH hL₁ hT₀ (by norm_num) (by norm_num) (by norm_num) hs,
        lbr_lowBar barU bU hL₁ hT₀ (by norm_num) (by norm_num) (by norm_num) hs, bL, bH⟩
  constructor
  · set c := 4 * Cr * Real.exp (10 * k + 1) / Y with hc
    have hc0 : 0 ≤ c := by positivity
    calc (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (Cr * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 6 *
            (lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ (1 / 2 : ℝ) *
                (Real.exp (gridTime g j) * lowBar L₁ (Y ^ δ) barU (gridTime g j)) ^ (1 / 4 : ℝ) +
              Real.exp (gridTime g j) ^ (1 / 3 : ℝ) *
                lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ (2 / 3 : ℝ) *
                lowBar L₁ (Y ^ δ) barL (gridTime g j)) ^ 2 / (Real.exp (gridTime g j) * Y)) /
          (barL (Y ^ δ) (Real.exp (gridTime g j)) ^ 4) ^ 2) * (10000 * (DS + 2) * Real.log 𝔪)
        ≤ (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (c * (Real.exp (-(lt / 75)) * Real.exp (-(κ * (gridTime g j - lt)))))) *
            (10000 * (DS + 2) * Real.log 𝔪) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j hj => ?_) (by positivity)
          obtain ⟨hΔ0, hs, ⟨h0L, hL⟩, ⟨h0H, hH⟩, ⟨h0U, hU⟩, bL, -⟩ := hfacts j hj
          rw [mul_div_assoc, bL]
          exact mul_le_mul_of_nonneg_left (lbr_ptRateL hYpos hCr.le (by linarith) hlt0 hs
            hκ0.le hκ1 h0L hL h0H hH h0U hU) hΔ0
      _ = c * Real.exp (-(lt / 75)) * (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(κ * (gridTime g j - lt)))) * (10000 * (DS + 2) * Real.log 𝔪) := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ c * Real.exp (-(lt / 75)) * R * (10000 * (DS + 2) * (Y / cY)) := by
          gcongr
      _ = A₁ * Y ^ (-(δ / 75)) := by
          rw [hexp75, hc, hA₁]
          field_simp
      _ ≤ 1 := lbr_small hA₁0 (by positivity) hYa
  · set M := 4 * Cd * Cz * (1 + Real.log Y) ^ 6 * Real.exp (6 * k + 1) +
      Ci * (3 * Real.exp (4 * k + 2) + Real.exp (1 - Y / 4 + 9 * Real.log Y)) with hM
    have hM0 : 0 ≤ M := by
      have : 0 ≤ (1 + Real.log Y) ^ 6 := by positivity
      positivity
    have hYδ : Y ^ (-(δ / 4)) = Real.exp (-(lt / 4)) := by
      rw [Real.rpow_def_of_pos hYpos, hlt_eq]; ring_nf
    have h𝔪 : 𝔪 ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-(Y / 4)) := by
      refine (le_abs_self _).trans ((Real.abs_rpow_le_exp_log_mul _ _).trans ?_)
      exact Real.exp_le_exp.mpr (by linarith)
    calc ∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (Cd * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 3 *
              Real.sqrt (Real.exp (gridTime g j) ^ (1 / 3 : ℝ) *
                lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ (2 / 3 : ℝ) * Y) *
              (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
                ((1 + lowBar L₁ (Y ^ δ) barH (gridTime g j)) / Real.exp (gridTime g j) +
                  (1 + lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2) /
                    Real.sqrt (Real.exp (gridTime g j)))) +
            Ci * (Y ^ (-(δ / 4)) * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 4 +
              𝔪 ^ (-(1 / 4 : ℝ)) * (Real.exp (gridTime g j) * Y) ^ 2 +
              lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2 *
                (Real.sqrt Y + Y * lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2) /
                (Real.exp (gridTime g j) * Y))) /
          barL (Y ^ δ) (Real.exp (gridTime g j)) ^ 4
        ≤ ∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (M * (Real.exp (-(lt / 75)) * Real.exp (-(κ * (gridTime g j - lt))))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hΔ0, hs, ⟨h0L, hL⟩, ⟨h0H, hH⟩, -, bL, -⟩ := hfacts j hj
          obtain ⟨-, -, hs3⟩ := hmem j hj
          have hκσ : κ * (gridTime g j - lt) ≤ lt / 8 := by
            rw [hlt_eq, hκ]
            nlinarith [mul_le_mul_of_nonneg_left hs3 hδ0.le, mul_nonneg hδ0.le hu0]
          rw [mul_div_assoc, bL]
          exact mul_le_mul_of_nonneg_left (lbr_ptDriftL hY1 hCd.le hCz.le hCi.le hk1 hlt0 hs
            hs3 hκ0.le hκ1 hκσ hYδ h𝔪 h0L hL h0H hH) hΔ0
      _ = M * Real.exp (-(lt / 75)) * (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(κ * (gridTime g j - lt)))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ M * Real.exp (-(lt / 75)) * R := by gcongr
      _ ≤ A₂ * Y ^ (-(δ / 150)) := by
          rw [hexp75, hA₂]
          have hp1 : Y ^ (-(δ / 75)) ≤ Y ^ (-(δ / 150)) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
          have hp2 : Y ^ (-(δ / 75)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
          have hp3 : Y⁻¹ ≤ Y ^ (-(δ / 150)) := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
          have hl6 : (1 + Real.log Y) ^ 6 * Y ^ (-(δ / 75)) ≤
              (1 + 1 / (δ / 900)) ^ 6 * Y ^ (-(δ / 150)) := by
            have h := lbr_log6 hY1 (by positivity : 0 < δ / 900)
            calc (1 + Real.log Y) ^ 6 * Y ^ (-(δ / 75))
                ≤ (1 + 1 / (δ / 900)) ^ 6 * Y ^ (6 * (δ / 900)) * Y ^ (-(δ / 75)) :=
                  mul_le_mul_of_nonneg_right h (by positivity)
              _ = (1 + 1 / (δ / 900)) ^ 6 * Y ^ (-(δ / 150)) := by
                  rw [mul_assoc, ← Real.rpow_add hYpos]; ring_nf
          have hE := lbr_expY hY1
          have hEY : Real.exp (1 - Y / 4 + 9 * Real.log Y) * Y ^ (-(δ / 75)) ≤
              M10 * Y ^ (-(δ / 150)) := by
            calc Real.exp (1 - Y / 4 + 9 * Real.log Y) * Y ^ (-(δ / 75))
                ≤ Real.exp (1 - Y / 4 + 9 * Real.log Y) * 1 :=
                  mul_le_mul_of_nonneg_left hp2 (Real.exp_pos _).le
              _ ≤ M10 / Y := by rw [mul_one]; exact hE
              _ = M10 * Y⁻¹ := by ring
              _ ≤ M10 * Y ^ (-(δ / 150)) := mul_le_mul_of_nonneg_left hp3 hM10
          have hpos : 0 ≤ Y ^ (-(δ / 150)) := by positivity
          have e : M * Y ^ (-(δ / 75)) * R = R * (4 * Cd * Cz * Real.exp (6 * k + 1) *
              ((1 + Real.log Y) ^ 6 * Y ^ (-(δ / 75))) + Ci * (3 * Real.exp (4 * k + 2) *
                Y ^ (-(δ / 75)) + Real.exp (1 - Y / 4 + 9 * Real.log Y) * Y ^ (-(δ / 75)))) := by
            rw [hM]; ring
          rw [e]
          have e2 : (4 * Cd * Cz * (1 + 1 / (δ / 900)) ^ 6 * Real.exp (6 * k + 1) +
              Ci * (3 * Real.exp (4 * k + 2) + M10)) * R * Y ^ (-(δ / 150)) =
              R * (4 * Cd * Cz * Real.exp (6 * k + 1) * ((1 + 1 / (δ / 900)) ^ 6 *
                Y ^ (-(δ / 150))) + Ci * (3 * Real.exp (4 * k + 2) * Y ^ (-(δ / 150)) +
                  M10 * Y ^ (-(δ / 150)))) := by ring
          rw [e2]
          gcongr
      _ ≤ 1 / 100 := by
          have := lbr_small (by positivity : 0 ≤ 100 * A₂) (by positivity : 0 < δ / 150) hYb
          linarith

/-- The closing rows for `‖p_ow_x‖²_{2,μ}`, after the normalization by `b = H_b²`, on the same
nodes and in the same range as `lowBarrierRates_rowsL`: the sum of `Δs_j` times the (13.37)
 rate over `b²` times `10⁴(D_* + 2)log 𝔪` is at most `1`, and the sum of `Δs_j`
times the (13.39) drift plus the injection, over `b`, is at most `1/100`. -/
theorem lowBarrierRates_rowsH (cY L₁ DS Cr Cd Ci Cz : ℝ) (hcY : 0 < cY) (hL₁ : 1 ≤ L₁)
    (hDS : 0 < DS) (hCr : 0 < Cr) (hCd : 0 < Cd) (hCi : 0 < Ci) (hCz : 0 < Cz) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ Y₀ : ℝ, ∀ 𝔪 Y : ℝ, Y₀ ≤ Y → Y ≤ Real.log 𝔪 →
    Real.log 𝔪 ≤ Y / cY → ∀ (n : ℕ) (g : GridNodes n), g.mesh ≤ 1 →
    (∑ j ∈ (Finset.range n).filter
        (fun j => nodeT0 g (Y ^ δ) ≤ j ∧ gridTime g j ≤ 3 * Real.log Y),
      (gridTime g (j + 1) - gridTime g j) *
        (Cr * lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ 2 *
          (lowBar L₁ (Y ^ δ) barU (gridTime g j) +
            lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ (1 / 2 : ℝ) *
              (Real.exp (gridTime g j) * lowBar L₁ (Y ^ δ) barU (gridTime g j)) ^ (1 / 4 : ℝ) *
              lowBar L₁ (Y ^ δ) barL (gridTime g j)) ^ 2 / (Real.exp (gridTime g j) * Y)) /
        (barH (Y ^ δ) (Real.exp (gridTime g j)) ^ 2) ^ 2) * (10000 * (DS + 2) * Real.log 𝔪) ≤ 1 ∧
    ∑ j ∈ (Finset.range n).filter
        (fun j => nodeT0 g (Y ^ δ) ≤ j ∧ gridTime g j ≤ 3 * Real.log Y),
      (gridTime g (j + 1) - gridTime g j) *
        (Cd * lowBar L₁ (Y ^ δ) barH (gridTime g j) *
            Real.sqrt (lowBar L₁ (Y ^ δ) barU (gridTime g j) * Y) *
            (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
              ((1 + lowBar L₁ (Y ^ δ) barH (gridTime g j)) / Real.exp (gridTime g j) +
                (1 + lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2) /
                  Real.sqrt (Real.exp (gridTime g j)))) +
          Ci * (1 + lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ 2 +
            lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 4) / Real.exp (gridTime g j)) /
        barH (Y ^ δ) (Real.exp (gridTime g j)) ^ 2 ≤ 1 / 100 := by
  intro δ hδ0 hδ
  set κ := δ / 24 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 96 := by rw [hκ]; linarith
  set k := Real.log L₁ + 1 with hk
  have hk1 : 1 ≤ k := by have := Real.log_nonneg hL₁; linarith
  set R := Real.exp (2 * κ) / κ with hR
  have hR0 : 0 ≤ R := by positivity
  set A₁ := 4 * Cr * Real.exp (6 * k + 1) * R * (10000 * (DS + 2)) / cY with hA₁
  set A₂ := (4 * Cd * Cz * (1 + 1 / (δ / 900)) ^ 6 * Real.exp (4 * k + 1) +
    3 * Ci * Real.exp (4 * k + 2)) * R with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨max 1 (max ((A₁ + 1) ^ (1 / (δ / 75))) ((100 * A₂ + 1) ^ (1 / (δ / 150)))), ?_⟩
  intro 𝔪 Y hY0 hYl hlY n g hg
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY0
  have hYa : (A₁ + 1) ^ (1 / (δ / 75)) ≤ Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY0
  have hYb : (100 * A₂ + 1) ^ (1 / (δ / 150)) ≤ Y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY0
  have hYpos : 0 < Y := by linarith
  have hu0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hT₀ : 1 ≤ Y ^ δ := Real.one_le_rpow hY1 hδ0.le
  have hT₀0 : 0 < Y ^ δ := by linarith
  set lt := Real.log (Y ^ δ) with hlt
  have hlt_eq : lt = δ * Real.log Y := Real.log_rpow hYpos δ
  have hlt0 : 0 ≤ lt := by rw [hlt_eq]; positivity
  have hexp75 : Real.exp (-(lt / 75)) = Y ^ (-(δ / 75)) := by
    rw [Real.rpow_def_of_pos hYpos, hlt_eq]; ring_nf
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := by linarith
  set S := (Finset.range n).filter
    (fun j => nodeT0 g (Y ^ δ) ≤ j ∧ gridTime g j ≤ 3 * Real.log Y) with hS
  have hmem : ∀ j ∈ S, nodeT0 g (Y ^ δ) ≤ j ∧ j < n ∧ gridTime g j ≤ 3 * Real.log Y :=
    fun j hj => by
      rw [hS, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨hj.2.1, hj.1, hj.2.2⟩
  have hRie := lbr_riemann g hg hκ0 S (fun j hj => ⟨(hmem j hj).1, (hmem j hj).2.1⟩)
  have hfacts : ∀ j ∈ S, 0 ≤ gridTime g (j + 1) - gridTime g j ∧ lt - 1 ≤ gridTime g j ∧
      (0 ≤ lowBar L₁ (Y ^ δ) barL (gridTime g j) ∧ lowBar L₁ (Y ^ δ) barL (gridTime g j) ≤
        Real.exp (k + (0.24 * lt + 0.04 * (gridTime g j - lt)))) ∧
      (0 ≤ lowBar L₁ (Y ^ δ) barH (gridTime g j) ∧ lowBar L₁ (Y ^ δ) barH (gridTime g j) ≤
        Real.exp (k + (0.46 * lt + 0.03 * (gridTime g j - lt)))) ∧
      (0 ≤ lowBar L₁ (Y ^ δ) barU (gridTime g j) ∧ lowBar L₁ (Y ^ δ) barU (gridTime g j) ≤
        Real.exp (k + (0.93 * lt + 0.08 * (gridTime g j - lt)))) ∧
      barL (Y ^ δ) (Real.exp (gridTime g j)) = Real.exp (0.24 * lt + 0.04 * (gridTime g j - lt)) ∧
      barH (Y ^ δ) (Real.exp (gridTime g j)) = Real.exp (0.46 * lt + 0.03 * (gridTime g j - lt)) :=
    fun j hj => by
      obtain ⟨h1, h2, -⟩ := hmem j hj
      obtain ⟨-, -, hΔ0, -, -⟩ := typicalImproveSteps_time g j
      have hs := lbr_lower g hg h1 h2
      have bL : barL (Y ^ δ) (Real.exp (gridTime g j)) =
          Real.exp (0.24 * lt + 0.04 * (gridTime g j - lt)) := by
        unfold barL; exact lbr_bar_exp hT₀0
      have bH : barH (Y ^ δ) (Real.exp (gridTime g j)) =
          Real.exp (0.46 * lt + 0.03 * (gridTime g j - lt)) := by
        unfold barH; exact lbr_bar_exp hT₀0
      have bU : barU (Y ^ δ) (Real.exp (gridTime g j)) =
          Real.exp (0.93 * lt + 0.08 * (gridTime g j - lt)) := by
        unfold barU; exact lbr_bar_exp hT₀0
      exact ⟨hΔ0, hs, lbr_lowBar barL bL hL₁ hT₀ (by norm_num) (by norm_num) (by norm_num) hs,
        lbr_lowBar barH bH hL₁ hT₀ (by norm_num) (by norm_num) (by norm_num) hs,
        lbr_lowBar barU bU hL₁ hT₀ (by norm_num) (by norm_num) (by norm_num) hs, bL, bH⟩
  constructor
  · set c := 4 * Cr * Real.exp (6 * k + 1) / Y with hc
    have hc0 : 0 ≤ c := by positivity
    calc (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (Cr * lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ 2 *
            (lowBar L₁ (Y ^ δ) barU (gridTime g j) +
              lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ (1 / 2 : ℝ) *
                (Real.exp (gridTime g j) * lowBar L₁ (Y ^ δ) barU (gridTime g j)) ^ (1 / 4 : ℝ) *
                lowBar L₁ (Y ^ δ) barL (gridTime g j)) ^ 2 / (Real.exp (gridTime g j) * Y)) /
          (barH (Y ^ δ) (Real.exp (gridTime g j)) ^ 2) ^ 2) * (10000 * (DS + 2) * Real.log 𝔪)
        ≤ (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (c * (Real.exp (-(lt / 75)) * Real.exp (-(κ * (gridTime g j - lt)))))) *
            (10000 * (DS + 2) * Real.log 𝔪) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j hj => ?_) (by positivity)
          obtain ⟨hΔ0, hs, ⟨h0L, hL⟩, ⟨h0H, hH⟩, ⟨h0U, hU⟩, -, bH⟩ := hfacts j hj
          rw [mul_div_assoc, bH]
          exact mul_le_mul_of_nonneg_left (lbr_ptRateH hYpos hCr.le (by linarith) hlt0 hs
            hκ0.le hκ1 h0L hL h0H hH h0U hU) hΔ0
      _ = c * Real.exp (-(lt / 75)) * (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(κ * (gridTime g j - lt)))) * (10000 * (DS + 2) * Real.log 𝔪) := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ c * Real.exp (-(lt / 75)) * R * (10000 * (DS + 2) * (Y / cY)) := by
          gcongr
      _ = A₁ * Y ^ (-(δ / 75)) := by
          rw [hexp75, hc, hA₁]
          field_simp
      _ ≤ 1 := lbr_small hA₁0 (by positivity) hYa
  · set M := 4 * Cd * Cz * (1 + Real.log Y) ^ 6 * Real.exp (4 * k + 1) +
      3 * Ci * Real.exp (4 * k + 2) with hM
    calc ∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (Cd * lowBar L₁ (Y ^ δ) barH (gridTime g j) *
              Real.sqrt (lowBar L₁ (Y ^ δ) barU (gridTime g j) * Y) *
              (Cz * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 *
                ((1 + lowBar L₁ (Y ^ δ) barH (gridTime g j)) / Real.exp (gridTime g j) +
                  (1 + lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 2) /
                    Real.sqrt (Real.exp (gridTime g j)))) +
            Ci * (1 + lowBar L₁ (Y ^ δ) barH (gridTime g j) ^ 2 +
              lowBar L₁ (Y ^ δ) barL (gridTime g j) ^ 4) / Real.exp (gridTime g j)) /
          barH (Y ^ δ) (Real.exp (gridTime g j)) ^ 2
        ≤ ∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          (M * (Real.exp (-(lt / 75)) * Real.exp (-(κ * (gridTime g j - lt))))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hΔ0, hs, ⟨h0L, hL⟩, ⟨h0H, hH⟩, ⟨h0U, hU⟩, -, bH⟩ := hfacts j hj
          rw [mul_div_assoc, bH]
          exact mul_le_mul_of_nonneg_left (lbr_ptDriftH hY1 hCd.le hCz.le hCi.le hk1 hlt0 hs
            hκ0.le hκ1 h0L hL h0H hH h0U hU) hΔ0
      _ = M * Real.exp (-(lt / 75)) * (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(κ * (gridTime g j - lt)))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ M * Real.exp (-(lt / 75)) * R := by
          have : 0 ≤ (1 + Real.log Y) ^ 6 := by positivity
          gcongr
      _ ≤ A₂ * Y ^ (-(δ / 150)) := by
          rw [hexp75, hA₂]
          have hp1 : Y ^ (-(δ / 75)) ≤ Y ^ (-(δ / 150)) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
          have hl6 : (1 + Real.log Y) ^ 6 * Y ^ (-(δ / 75)) ≤
              (1 + 1 / (δ / 900)) ^ 6 * Y ^ (-(δ / 150)) := by
            have h := lbr_log6 hY1 (by positivity : 0 < δ / 900)
            calc (1 + Real.log Y) ^ 6 * Y ^ (-(δ / 75))
                ≤ (1 + 1 / (δ / 900)) ^ 6 * Y ^ (6 * (δ / 900)) * Y ^ (-(δ / 75)) :=
                  mul_le_mul_of_nonneg_right h (by positivity)
              _ = (1 + 1 / (δ / 900)) ^ 6 * Y ^ (-(δ / 150)) := by
                  rw [mul_assoc, ← Real.rpow_add hYpos]; ring_nf
          have e : M * Y ^ (-(δ / 75)) * R = R * (4 * Cd * Cz * Real.exp (4 * k + 1) *
              ((1 + Real.log Y) ^ 6 * Y ^ (-(δ / 75))) +
                3 * Ci * Real.exp (4 * k + 2) * Y ^ (-(δ / 75))) := by
            rw [hM]; ring
          rw [e]
          have e2 : (4 * Cd * Cz * (1 + 1 / (δ / 900)) ^ 6 * Real.exp (4 * k + 1) +
              3 * Ci * Real.exp (4 * k + 2)) * R * Y ^ (-(δ / 150)) =
              R * (4 * Cd * Cz * Real.exp (4 * k + 1) * ((1 + 1 / (δ / 900)) ^ 6 *
                Y ^ (-(δ / 150))) + 3 * Ci * Real.exp (4 * k + 2) * Y ^ (-(δ / 150))) := by ring
          rw [e2]
          gcongr
      _ ≤ 1 / 100 := by
          have := lbr_small (by positivity : 0 ≤ 100 * A₂) (by positivity : 0 < δ / 150) hYb
          linarith


end Anderson2D.Evol
