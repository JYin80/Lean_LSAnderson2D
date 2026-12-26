module

public import AndersonEdge.Mesh.Count

/-!
# High frequencies of the solutions

(8.13) [disp:proxy:13] for every sample at which the inverse exists. The norm of the inverse enters
the bounds as a second random constant.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- `v = e^{-Y} K_N⁻¹ f`, before (8.13) [disp:proxy:13]. -/
def meshSol (h u : ℝ) (V : Site N → ℝ) (f : Site N → ℂ) (x : Site N) : ℂ :=
  (Real.exp (-massField (N * h) V x) : ℂ) * (meshK h u V)⁻¹.mulVec f x

/-- The random constant of one mesh with the Hilbert–Schmidt norm of the inverse, §8.6
[ss:proxy:6]. -/
def meshInvP (h u : ℝ) (V : Site N → ℝ) : ℝ :=
  meshP (N * h) V * (1 + hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ)

/-! ### The size of the mesh and the random constants -/

/-- The scaled side `r = N h` of a mesh, §8.1 [ss:proxy:1]. -/
private lemma highFreq_side {A R h : ℝ} {N : ℕ} (hA : 1 ≤ A) (H : IsMesh A R h N) :
    0 < N * h ∧ (N * h) ^ 2 ≤ A ^ 2 * R ^ 2 ∧ ((N * h) ^ 2)⁻¹ ≤ A ^ 2 ∧
      |Real.log (N * h)| ≤ A * R := by
  obtain ⟨h2, -, -, hl, hs⟩ := H
  set r := (N : ℝ) * h
  have hr : 0 < r := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ A by linarith) (not_lt.1 hcon)
    linarith
  have h1 : 1 ≤ A * r := by linarith
  have hAR : A ≤ A * R := le_mul_of_one_le_right (by linarith) (by linarith)
  have hinv : r⁻¹ ≤ A := (inv_le_iff_one_le_mul₀ hr).2 h1
  refine ⟨hr, ?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hr.le hs 2
  · rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hr.le) hinv 2
  · have := Real.log_le_self (inv_nonneg.2 hr.le)
    rw [Real.log_inv] at this
    linarith
  · exact (Real.log_le_self hr.le).trans hs

/-- Each term of the random constant of (8.5) [disp:proxy:5] is bounded by it. -/
private lemma highFreq_const {N : ℕ} [NeZero N] (r : ℝ) (V : Site N → ℝ) :
    1 ≤ meshP r V ∧ (∀ x, |massField r V x| ≤ gridSup (massField r V)) ∧
      Real.exp (gridSup (massField r V)) ≤ meshP r V ∧ 0 ≤ holderSemi (3 / 4) (massField r V) ∧
      holderSemi (3 / 4) (massField r V) ≤ meshP r V ∧
      Real.sqrt (sobSq (-(1 / 8)) fun x => ((meshZ r V x : ℝ) : ℂ)) ≤ meshP r V := by
  have h1 : ∀ x, |massField r V x| ≤ gridSup (massField r V) := fun x =>
    le_ciSup (f := fun x => |massField r V x|) (Set.finite_range _).bddAbove x
  have h2 : 0 ≤ holderSemi (3 / 4) (massField r V) :=
    (holderNorm_bounds (α := 3 / 4) (by norm_num) (massField r V) 0 0).2.2.1
  have h3 := Real.sqrt_nonneg (sobSq (-(1 / 8)) fun x => ((meshZ r V x : ℝ) : ℂ))
  have h4 : 1 ≤ Real.exp (gridSup (massField r V)) :=
    Real.one_le_exp ((abs_nonneg _).trans (h1 0))
  unfold meshP
  exact ⟨by linarith, h1, by linarith, h2, by linarith, by linarith⟩

/-- Powers of a number at least one are absorbed in the bound `B` of §8.6 [ss:proxy:6]. -/
private lemma highFreq_absorb {c e C b : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) (hcC : c ≤ C) (he : e ≤ C) :
    c * b ^ e ≤ C * b ^ C :=
  mul_le_mul hcC (Real.rpow_le_rpow_of_exponent_le hb he) (Real.rpow_nonneg (by linarith) _)
    (hc.trans hcC)

/-- The random constant with the inverse dominates its factors, §8.6 [ss:proxy:6]. -/
private lemma highFreq_invP (h u : ℝ) (V : Site N → ℝ) :
    0 ≤ hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ∧ meshP (N * h) V ≤ meshInvP h u V ∧
      hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ≤ meshInvP h u V ∧
      meshP (N * h) V * hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ≤ meshInvP h u V := by
  have hP := (highFreq_const (N * h) V).1
  have hH : 0 ≤ hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ := Real.sqrt_nonneg _
  unfold meshInvP
  set H := hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ
  have h1 : 1 * H ≤ meshP (N * h) V * H := mul_le_mul_of_nonneg_right hP hH
  have h2 : 0 ≤ meshP (N * h) V * H := by positivity
  rw [mul_add, mul_one]
  exact ⟨hH, by linarith, by linarith, by linarith⟩

/-- The base of the bound `B` of §8.6 [ss:proxy:6] dominates its factors. -/
private lemma highFreq_base {R u P : ℝ} (hR : 1 ≤ R) (hP : 1 ≤ P) :
    1 ≤ R * (1 + |u|) * P ∧ R ≤ R * (1 + |u|) * P ∧ 1 + |u| ≤ R * (1 + |u|) * P ∧
      P ≤ R * (1 + |u|) * P := by
  have hu : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have h1 : 1 ≤ R * (1 + |u|) := one_le_mul_of_one_le_of_one_le hR hu
  refine ⟨one_le_mul_of_one_le_of_one_le h1 hP, ?_, ?_, le_mul_of_one_le_left (by linarith) h1⟩
  · exact (le_mul_of_one_le_right (by linarith) hu).trans (le_mul_of_one_le_right (by linarith) hP)
  · exact (le_mul_of_one_le_left (by linarith) hR).trans (le_mul_of_one_le_right (by linarith) hP)

/-! ### Discrete Sobolev norms -/

/-- The squared Sobolev norm is nonnegative, §3.1 [ext:2.1]. -/
private lemma highFreq_sob_nonneg {N : ℕ} [NeZero N] (α : ℝ) (f : Site N → ℂ) :
    0 ≤ sobSq α f := by
  unfold sobSq freqSq
  positivity

/-- The Sobolev norms increase with the exponent, §3.1 [ext:2.1]. -/
private lemma highFreq_sob_mono {N : ℕ} [NeZero N] {α β : ℝ} (h : α ≤ β) (f : Site N → ℂ) :
    sobSq α f ≤ sobSq β f := by
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine Real.rpow_le_rpow_of_exponent_le ?_ h
  have : 0 ≤ freqSq k := by unfold freqSq; positivity
  linarith

/-- The norm at exponent zero is the mass, §3.1 [ext:2.1]. -/
private lemma highFreq_sob_zero {N : ℕ} [NeZero N] (f : Site N → ℂ) :
    sobSq 0 f = gridMass f := by
  rw [← gridHat_parseval]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.rpow_zero, one_mul]

/-- The mass is nonnegative, §3.1 [ext:2.1]. -/
private lemma highFreq_mass_nonneg {N : ℕ} [NeZero N] (f : Site N → ℂ) : 0 ≤ gridMass f := by
  unfold gridMass
  positivity

/-- The mass is monotone in the modulus, §3.1 [ext:2.1]. -/
private lemma highFreq_mass_le {N : ℕ} [NeZero N] {f g : Site N → ℂ} {P : ℝ}
    (h : ∀ x, ‖f x‖ ≤ P * ‖g x‖) : gridMass f ≤ P ^ 2 * gridMass g := by
  unfold gridMass
  rw [mul_left_comm, Finset.mul_sum _ _ (P ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg (f x)) (h x) 2

/-- The mass of a bounded function, §3.1 [ext:2.1]. -/
private lemma highFreq_mass_sup {N : ℕ} [NeZero N] {f : Site N → ℂ} {M : ℝ}
    (h : ∀ x, ‖f x‖ ≤ M) : gridMass f ≤ M ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 2
  unfold gridMass
  rw [inv_mul_le_iff₀ hN]
  calc ∑ x, ‖f x‖ ^ 2 ≤ ∑ _x : Site N, M ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    _ = _ := by
        simp [Fintype.card_prod, ZMod.card, sq]

/-- The discrete energy is bounded by the `H¹` norm, §3.1 [ext:2.1]. -/
private lemma highFreq_energy_le {N : ℕ} [NeZero N] (f : Site N → ℂ) :
    gridEnergy f ≤ 4 * Real.pi ^ 2 * sobSq 1 f := by
  rw [← gridSymbol_energy, sobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.rpow_one, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((gridSymbol_bounds k).2.trans ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### The two parts of the form -/

/-- The weights of the kinetic term of (8.3) [disp:proxy:3]. -/
private lemma highFreq_weight {N : ℕ} {Y : Site N → ℝ} {S P : ℝ} (hY : ∀ x, |Y x| ≤ S)
    (hP : Real.exp S ≤ P) (x y : Site N) :
    (P ^ 2)⁻¹ ≤ Real.exp (Y x + Y y) ∧ Real.exp (Y x + Y y) ≤ P ^ 2 := by
  have h1 : Real.exp (2 * S) ≤ P ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
    exact mul_le_mul hP hP (Real.exp_pos _).le ((Real.exp_pos _).le.trans hP)
  have hx := abs_le.1 (hY x)
  have hy := abs_le.1 (hY y)
  constructor
  · refine (inv_anti₀ (Real.exp_pos _) h1).trans ?_
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  · exact (Real.exp_le_exp.2 (by linarith)).trans h1

/-- A weighted kinetic term is bounded in `H¹` by the maximum of the weights,
(8.3) [disp:proxy:3]. -/
private lemma highFreq_edge_le {a b : Site N → ℂ} {M : ℝ} (ha : ∀ x, ‖a x‖ ≤ M)
    (hb : ∀ x, ‖b x‖ ≤ M) (v w : Site N → ℂ) :
    ‖∑ x, (a x * (star (v (x + (1, 0)) - v x) * (w (x + (1, 0)) - w x)) +
        b x * (star (v (x + (0, 1)) - v x) * (w (x + (0, 1)) - w x)))‖ ≤
      M * (4 * Real.pi ^ 2 * (Real.sqrt (sobSq 1 v) * Real.sqrt (sobSq 1 w))) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha 0)
  set D : (Site N → ℂ) → Site N → ℝ := fun f x =>
    ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2 with hD
  have hD0 : ∀ f x, 0 ≤ D f x := fun f x => by positivity
  have hcs : ∀ a b c d : ℝ,
      a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
    intro a b c d
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - c * b)])
  have h1 : ‖∑ x, (a x * (star (v (x + (1, 0)) - v x) * (w (x + (1, 0)) - w x)) +
        b x * (star (v (x + (0, 1)) - v x) * (w (x + (0, 1)) - w x)))‖ ≤
      M * ∑ x, Real.sqrt (D v x) * Real.sqrt (D w x) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcs _ _ _ _) hM)
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_ <;> rw [norm_mul, norm_mul, norm_star]
    · exact mul_le_mul_of_nonneg_right (ha x) (by positivity)
    · exact mul_le_mul_of_nonneg_right (hb x) (by positivity)
  have h2 : ∑ x, Real.sqrt (D v x) * Real.sqrt (D w x) ≤
      Real.sqrt (gridEnergy v) * Real.sqrt (gridEnergy w) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => Real.sqrt (D v x))
      fun x => Real.sqrt (D w x)
    simp only [Real.sq_sqrt (hD0 _ _)] at this
    exact this
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hM)
  have h3 := Real.sqrt_le_sqrt (highFreq_energy_le v)
  have h4 := Real.sqrt_le_sqrt (highFreq_energy_le w)
  refine (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  have hc : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, mul_mul_mul_comm, Real.mul_self_sqrt hc]

/-- Ellipticity of the kinetic term of (8.3) [disp:proxy:3]. -/
private lemma highFreq_kin_ge {N : ℕ} [NeZero N] {Y : Site N → ℝ} {S P : ℝ}
    (hY : ∀ x, |Y x| ≤ S) (hP : Real.exp S ≤ P) (v : Site N → ℂ) :
    (P ^ 2)⁻¹ * (sobSq 1 v - gridMass v) ≤ (gaugeEnergy Y v v).re := by
  have h1 : (P ^ 2)⁻¹ * gridEnergy v ≤ (gaugeEnergy Y v v).re := by
    unfold gaugeEnergy gridEnergy
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∀ (a : ℝ) (z : ℂ), ((a : ℂ) * (star z * z)).re = a * ‖z‖ ^ 2 := by
      intro a z
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [Complex.add_re, e, e, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (highFreq_weight hY hP _ _).1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (highFreq_weight hY hP _ _).1 (sq_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
  linarith [sobSq_one_le v]

/-- The potential term of (8.3) [disp:proxy:3] is bounded in `H^{3/4}`, by duality and
(8.10) [disp:proxy:10]. -/
private lemma highFreq_pot_le {A : ℝ} (hA : 1 ≤ A) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ (u : ℝ) (V : Site N → ℝ) (v w : Site N → ℂ),
      ‖meshForm h u V v w -
          (((N * h) ^ 2)⁻¹ : ℂ) * gaugeEnergy (massField (N * h) V) v w‖ ≤
        D * (R ^ 2 * (1 + |u|) * meshP (N * h) V ^ 8) *
          (Real.sqrt (sobSq (3 / 4) v) * Real.sqrt (sobSq (3 / 4) w)) := by
  obtain ⟨C₁, hC₁, hprod⟩ := sobSq_mul_le
  obtain ⟨C₂, hC₂, hoff⟩ := meshOffset_abs_le
  refine ⟨(3 * C₂ + 4) * A ^ 2 * (Real.sqrt C₁ * 3), by positivity, ?_⟩
  intro R h N _ H u V v w
  obtain ⟨hr, hr2, hri, hlog⟩ := highFreq_side hA H
  obtain ⟨hP1, hY, hPe, hS0, hS, hZ⟩ := highFreq_const (N * h) V
  have hR : 1 ≤ R := by linarith [H.two_le]
  have hh := H.pos
  have key := meshForm_eq hh u V v w
  set r := (N : ℝ) * h with hrdef
  set P := meshP r V with hPdef
  set Y := massField r V with hYdef
  set U := 1 + |u| with hU
  have hU1 : 1 ≤ U := by linarith [abs_nonneg u]
  have hsup : Real.exp (2 * gridSup Y) ≤ P ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
    exact mul_le_mul hPe hPe (Real.exp_pos _).le (by linarith)
  -- the function paired with the potential
  set F : Site N → ℂ := fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ) * star (v x) * w x with hF
  have hv0 := highFreq_sob_nonneg (3 / 4) v
  have hw0 := highFreq_sob_nonneg (3 / 4) w
  have hF1 : Real.sqrt (sobSq (1 / 4) F) ≤
      Real.sqrt C₁ * 3 * P ^ 3 * (Real.sqrt (sobSq (3 / 4) v) * Real.sqrt (sobSq (3 / 4) w)) := by
    have h1 := hprod N (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) v w
    have h2 : holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) ≤ 3 * P ^ 3 := by
      refine (holderNorm_exp_le_sup Y).trans ?_
      calc _ ≤ P ^ 2 * (1 + 2 * P) :=
            mul_le_mul hsup (by linarith) (by linarith) (sq_nonneg _)
        _ ≤ P ^ 2 * (3 * P) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = _ := by ring
    have h0 : 0 ≤ holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) :=
      (norm_nonneg ((Real.exp (2 * Y 0) : ℝ) : ℂ)).trans (holderNorm_bounds (α := 3 / 4)
        (by norm_num) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) 0 0).1
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    have e : (Real.sqrt C₁ * 3 * P ^ 3 *
        (Real.sqrt (sobSq (3 / 4) v) * Real.sqrt (sobSq (3 / 4) w))) ^ 2 =
        C₁ * (3 * P ^ 3) ^ 2 * sobSq (3 / 4) v * sobSq (3 / 4) w := by
      rw [mul_pow, mul_pow (Real.sqrt (sobSq (3 / 4) v)), Real.sq_sqrt hv0, Real.sq_sqrt hw0,
        mul_pow, mul_pow, Real.sq_sqrt hC₁.le]
      ring
    rw [e]
    have h3 := pow_le_pow_left₀ h0 h2 2
    gcongr
  have hF0 : Real.sqrt (sobSq 0 F) ≤ Real.sqrt (sobSq (1 / 4) F) :=
    Real.sqrt_le_sqrt (highFreq_sob_mono (by norm_num) F)
  -- the bounded part of the potential
  set M := A ^ 2 * R ^ 2 * U * P ^ 5 with hM
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hP5 : 1 ≤ P ^ 5 := one_le_pow₀ hP1
  have hAR2 : 1 ≤ A ^ 2 * R ^ 2 := one_le_mul_of_one_le_of_one_le hA2 hR2
  have hARU : 1 ≤ A ^ 2 * R ^ 2 * U := one_le_mul_of_one_le_of_one_le hAR2 hU1
  have hMd : A ^ 2 * R ^ 2 ≤ M := by
    rw [hM, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hU1 hP5)
  have hMu : U ≤ M := by
    rw [hM]
    calc U ≤ A ^ 2 * R ^ 2 * U := le_mul_of_one_le_left (by linarith) hAR2
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hP5
  have hMP : P ^ 5 ≤ M := le_mul_of_one_le_left (by positivity) hARU
  have hMP1 : P ≤ M := (le_self_pow₀ hP1 (by norm_num)).trans hMP
  have hMe : A ^ 2 * P ^ 5 ≤ M := by
    rw [hM]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hR2 hU1)
  have hM0 : 0 ≤ M := by linarith
  set q : Site N → ℂ := fun x => ((meshOffset N h - u - Y x - meshRem r V x : ℝ) : ℂ) with hq
  have hqle : ∀ x, ‖q x‖ ≤ (3 * C₂ + 3) * M := by
    intro x
    have h1 : |meshOffset N h| ≤ 3 * C₂ * M := by
      have h2 := hoff N h hh
      have h3 : A * R ≤ A ^ 2 * R ^ 2 := by
        rw [← mul_pow]
        exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le hA hR) (by norm_num)
      have h4 : 1 + |Real.log r| + r ^ 2 ≤ 3 * M := by linarith
      calc _ ≤ C₂ * (3 * M) := h2.trans (mul_le_mul_of_nonneg_left h4 hC₂.le)
        _ = _ := by ring
    have h2 : |Y x| ≤ M := by
      have := Real.add_one_le_exp (gridSup Y)
      linarith [hY x]
    have h3 : |meshRem r V x| ≤ M := by
      have hN1 : (N : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast NeZero.one_le) (by norm_num)
      have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
      have h4 : |gridRem Y x| ≤ P ^ 5 := by
        refine (gridRem_le_sup Y x).trans ?_
        calc _ ≤ P ^ 2 * P ^ 3 * 1 := by gcongr
          _ = _ := by ring
      unfold meshRem
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul hri h4 (abs_nonneg _) (by positivity)).trans hMe
    have h4 : |u| ≤ M := by linarith
    rw [hq]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    calc |meshOffset N h - u - Y x - meshRem r V x| ≤
          |meshOffset N h| + |u| + |Y x| + |meshRem r V x| := by
          refine (abs_sub _ _).trans (add_le_add_left ?_ _)
          refine (abs_sub _ _).trans (add_le_add_left ?_ _)
          exact abs_sub _ _
      _ ≤ _ := by linarith
  have hq0 : Real.sqrt (sobSq (-0) q) ≤ (3 * C₂ + 3) * M := by
    rw [neg_zero, highFreq_sob_zero]
    exact Real.sqrt_le_iff.2 ⟨by positivity, highFreq_mass_sup hqle⟩
  set Z : Site N → ℂ := fun x => ((meshZ r V x : ℝ) : ℂ) with hZdef
  have hZ0 : Real.sqrt (sobSq (-(1 / 4)) Z) ≤ M :=
    (Real.sqrt_le_sqrt (highFreq_sob_mono (by norm_num) Z)).trans (hZ.trans hMP1)
  -- duality
  have hsplit : meshForm h u V v w - (((r : ℝ) : ℂ) ^ 2)⁻¹ * gaugeEnergy Y v w =
      (((N : ℂ) ^ 2)⁻¹ * ∑ x, star (q x) * F x) - ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (Z x) * F x := by
    rw [key, ← mul_sub, ← Finset.sum_sub_distrib]
    push_cast
    rw [add_sub_cancel_left]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    simp only [hq, hZdef, hF, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hrc : (((N : ℂ) * (h : ℂ)) ^ 2)⁻¹ = (((r : ℝ) : ℂ) ^ 2)⁻¹ := by
    rw [hrdef]; push_cast; rfl
  rw [hrc, hsplit]
  have h1 := sobSq_duality 0 q F
  have h2 := sobSq_duality (1 / 4) Z F
  have hFn := Real.sqrt_nonneg (sobSq (1 / 4) F)
  set E := Real.sqrt (sobSq (3 / 4) v) * Real.sqrt (sobSq (3 / 4) w) with hE
  have hE0 : 0 ≤ E := by positivity
  calc _ ≤ (3 * C₂ + 3) * M * Real.sqrt (sobSq (1 / 4) F) + M * Real.sqrt (sobSq (1 / 4) F) := by
        refine (norm_sub_le _ _).trans (add_le_add (h1.trans ?_) (h2.trans ?_))
        · exact mul_le_mul hq0 hF0 (Real.sqrt_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right hZ0 hFn
    _ = (3 * C₂ + 4) * M * Real.sqrt (sobSq (1 / 4) F) := by ring
    _ ≤ (3 * C₂ + 4) * M * (Real.sqrt C₁ * 3 * P ^ 3 * E) :=
        mul_le_mul_of_nonneg_left hF1 (by positivity)
    _ = _ := by rw [hM]; ring

/-! ### The solution -/

/-- `e^Y v = K_N⁻¹ f`, §8.6 [ss:proxy:6]. -/
private lemma highFreq_exp_sol (h u : ℝ) (V : Site N → ℝ) (f : Site N → ℂ) (x : Site N) :
    (Real.exp (massField (N * h) V x) : ℂ) * meshSol h u V f x = (meshK h u V)⁻¹.mulVec f x := by
  rw [meshSol, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

/-- The weak equation of `v` in both slots of the form, §8.6 [ss:proxy:6]. -/
theorem meshSol_weak {h u : ℝ} {V : Site N → ℝ} (hK : IsUnit (meshK h u V).det)
    (f φ : Site N → ℂ) :
    meshForm h u V φ (meshSol h u V f) = ((N : ℂ) ^ 2)⁻¹ *
        ∑ x, star ((Real.exp (massField (N * h) V x) : ℂ) * φ x) * f x ∧
      meshForm h u V (meshSol h u V f) φ = ((N : ℂ) ^ 2)⁻¹ *
        ∑ x, star (f x) * ((Real.exp (massField (N * h) V x) : ℂ) * φ x) := by
  have hf : (meshK h u V).mulVec ((meshK h u V)⁻¹.mulVec f) = f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec]
  unfold meshForm
  simp only [highFreq_exp_sol]
  refine ⟨?_, ?_⟩
  · rw [show (fun y => (meshK h u V)⁻¹.mulVec f y) = (meshK h u V)⁻¹.mulVec f from rfl, hf]
  · congr 1
    have h1 := Matrix.dotProduct_mulVec (star ((meshK h u V)⁻¹.mulVec f)) (meshK h u V)
      fun y => (Real.exp (massField (N * h) V y) : ℂ) * φ y
    have h2 := Matrix.star_mulVec (meshK h u V) ((meshK h u V)⁻¹.mulVec f)
    rw [(meshK_isHermitian h u V).eq, hf] at h2
    rw [← h2] at h1
    exact h1

/-- The mass of the solution and of its image under `e^Y`, before (8.13) [disp:proxy:13]. -/
private lemma highFreq_sol_mass (h u : ℝ) (V : Site N → ℝ) (f : Site N → ℂ) :
    gridMass ((meshK h u V)⁻¹.mulVec f) ≤
        hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ^ 2 * gridMass f ∧
      gridMass (meshSol h u V f) ≤
        meshP (N * h) V ^ 2 * gridMass ((meshK h u V)⁻¹.mulVec f) := by
  obtain ⟨-, hY, hPe, -⟩ := highFreq_const (N * h) V
  constructor
  · set G := (meshK h u V)⁻¹
    have h1 : ∀ x, ‖G.mulVec f x‖ ^ 2 ≤ (∑ y, ‖G x y‖ ^ 2) * ∑ y, ‖f y‖ ^ 2 := by
      intro x
      have h2 : ‖G.mulVec f x‖ ≤ ∑ y, ‖G x y‖ * ‖f y‖ :=
        (norm_sum_le Finset.univ fun y => G x y * f y).trans_eq
          (Finset.sum_congr rfl fun y _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    rw [hsOn, Real.sq_sqrt (by positivity), gridMass, gridMass, mul_left_comm, Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h1 x) (by positivity)
  · refine highFreq_mass_le fun x => ?_
    rw [meshSol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans hPe) (norm_nonneg _)
    exact (neg_le_abs _).trans (hY x)

/-- Schwarz's inequality for the weak equation, §8.6 [ss:proxy:6]. -/
private lemma highFreq_pair (f g : Site N → ℂ) :
    ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, star (g x) * f x‖ ≤
      Real.sqrt (gridMass g) * Real.sqrt (gridMass f) := by
  have h := sobSq_duality 0 g f
  rwa [neg_zero, highFreq_sob_zero, highFreq_sob_zero] at h

/-- `‖v‖_{H¹} ≤ B`, before (8.13) [disp:proxy:13]. -/
theorem meshSol_one_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N],
    IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ), IsUnit (meshK h u V).det →
      ∀ f : Site N → ℂ, sobSq 1 (meshSol h u V f) ≤
        meshBd C R u (meshInvP h u V) * gridMass f := by
  obtain ⟨C, hC, hlow⟩ := meshForm_lower hA
  refine ⟨C + C ^ 2 + (2 * C + 2), by positivity, ?_⟩
  intro R h N _ H u V hK f
  have hl := hlow R h N H u V (meshSol h u V f)
  obtain ⟨hm1, hm2⟩ := highFreq_sol_mass h u V f
  have hP1 := (highFreq_const (N * h) V).1
  have hR : 1 ≤ R := by linarith [H.two_le]
  obtain ⟨hH0, hPP, hHP, hPH⟩ := highFreq_invP h u V
  have hM := highFreq_mass_nonneg f
  have hre : (meshForm h u V (meshSol h u V f) (meshSol h u V f)).re ≤
      hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ * gridMass f := by
    rw [(meshSol_weak hK f _).1]
    refine (Complex.re_le_norm _).trans ((highFreq_pair _ _).trans ?_)
    simp only [highFreq_exp_sol]
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm1) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hH0, mul_assoc, Real.mul_self_sqrt hM]
  have hP' : 1 ≤ meshInvP h u V := hP1.trans hPP
  set H₁ := hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ
  set P := meshP (N * h) V
  set P' := meshInvP h u V
  set M := gridMass f
  set s := sobSq 1 (meshSol h u V f)
  obtain ⟨hq1, -, -, hq4⟩ := highFreq_base (u := u) hR hP'
  unfold meshBd at hl ⊢
  set q := R * (1 + |u|) * P' with hq
  have hU : 0 ≤ 1 + |u| := by positivity
  have hb0 : 0 < R * (1 + |u|) * P := by
    have := (highFreq_base (u := u) hR hP1).1
    linarith
  set B := C * (R * (1 + |u|) * P) ^ C with hB
  have hB0 : 0 < B := mul_pos hC (Real.rpow_pos_of_pos hb0 _)
  have hBq : B ≤ C * q ^ C := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb0.le ?_ hC.le) hC.le
    exact mul_le_mul_of_nonneg_left hPP (by positivity)
  have h1 : gridMass (meshSol h u V f) ≤ q ^ 2 * M := by
    refine hm2.trans ((mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)).trans ?_)
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hPH.trans hq4) 2) hM
  have h2 : s ≤ B * (H₁ * M + B * (q ^ 2 * M)) := by
    have h3 : B⁻¹ * s ≤ H₁ * M + B * (q ^ 2 * M) := by
      have := mul_le_mul_of_nonneg_left h1 hB0.le
      linarith
    rwa [inv_mul_le_iff₀ hB0] at h3
  have hqC : 1 ≤ q ^ C := Real.one_le_rpow hq1 hC.le
  have h3 : s ≤ (C + C ^ 2) * q ^ (2 * C + 2) * M := by
    have e : q ^ (2 * C + 2) = (q ^ C) ^ 2 * q ^ 2 := by
      rw [Real.rpow_add (by linarith), mul_comm 2 C, Real.rpow_mul (by linarith), Real.rpow_two,
        Real.rpow_two]
    have h4 : H₁ * M ≤ q * M := mul_le_mul_of_nonneg_right (hHP.trans hq4) hM
    have h5 : q ≤ q ^ C * q ^ 2 := by nlinarith
    calc s ≤ C * q ^ C * (q * M + C * q ^ C * (q ^ 2 * M)) := by
          refine h2.trans (mul_le_mul hBq (add_le_add h4 ?_) (by positivity) (by positivity))
          exact mul_le_mul_of_nonneg_right hBq (by positivity)
      _ ≤ C * q ^ C * (q ^ C * q ^ 2 * M + C * q ^ C * (q ^ 2 * M)) := by gcongr
      _ = _ := by rw [e]; ring
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hM)
  exact highFreq_absorb hq1 (by positivity) (by linarith) (by nlinarith [sq_nonneg C])

/-! ### Translations -/

/-- The Fourier coefficients of a translate, §3.1 [ext:2.1]. -/
private lemma highFreq_hat_shift (f : Site N → ℂ) (z k : Site N) :
    gridHat (fun x => f (x + z)) k = Anderson2D.Fourier.phase N k z * gridHat f k := by
  have hadd : ∀ x y : Site N, Anderson2D.Fourier.phase N k (x + y) =
      Anderson2D.Fourier.phase N k x * Anderson2D.Fourier.phase N k y := by
    intro x y
    simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]
    ring
  have hone : star (Anderson2D.Fourier.phase N k z) * Anderson2D.Fourier.phase N k z = 1 := by
    rw [Complex.star_def, Complex.conj_mul']
    simp [Anderson2D.Fourier.phase]
  have hs : ∑ x, star (Anderson2D.Fourier.phase N k x) * f (x + z) =
      Anderson2D.Fourier.phase N k z * ∑ x, star (Anderson2D.Fourier.phase N k x) * f x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [hadd, star_mul']
    linear_combination (-(star (Anderson2D.Fourier.phase N k x) * f (x + z))) * hone
  rw [gridHat, gridHat, hs]
  ring

/-- The Fourier coefficients of a difference, §3.1 [ext:2.1]. -/
private lemma highFreq_hat_diff (f : Site N → ℂ) (z k : Site N) :
    gridHat (fun x => f (x + z) - f x) k =
      (Anderson2D.Fourier.phase N k z - 1) * gridHat f k := by
  have h := highFreq_hat_shift f z k
  simp only [gridHat, mul_sub, Finset.sum_sub_distrib] at h ⊢
  rw [h]
  ring

/-- Translations preserve the Sobolev norms, §3.1 [ext:2.1]. -/
private lemma highFreq_sob_shift (α : ℝ) (f : Site N → ℂ) (z : Site N) :
    sobSq α (fun x => f (x + z)) = sobSq α f := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ‖Anderson2D.Fourier.phase N k z‖ = 1 := by simp [Anderson2D.Fourier.phase]
  rw [highFreq_hat_shift, norm_mul, h, one_mul]

omit [NeZero N] in
/-- `|z|_∞² ≤ |z|² ≤ 2|z|_∞²`, §3.1 [ext:2.1]. -/
private lemma highFreq_shell_bounds (z : Site N) :
    (lattice_shell z : ℝ) ^ 2 ≤ freqSq z ∧ freqSq z ≤ 2 * (lattice_shell z : ℝ) ^ 2 := by
  have hsq : ∀ a : ℤ, (a.natAbs : ℝ) ^ 2 = (a : ℝ) ^ 2 := fun a => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h1 := hsq z.1.valMinAbs
  have h2 := hsq z.2.valMinAbs
  unfold freqSq lattice_shell
  rw [← h1, ← h2, Nat.cast_max]
  rcases le_total (z.1.valMinAbs.natAbs : ℝ) (z.2.valMinAbs.natAbs : ℝ) with h | h
  · rw [max_eq_right h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (z.1.valMinAbs.natAbs : ℝ)]
  · rw [max_eq_left h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (z.2.valMinAbs.natAbs : ℝ)]

/-- The length of a step, its reflection and the increments along it, §3.2 [ext:2.2]. -/
private lemma highFreq_dist (z : Site N) :
    gridDist z 0 = (lattice_shell z : ℝ) / N ∧ gridDist (-z) 0 = gridDist z 0 ∧
      (∀ x, gridDist (x + z) x = gridDist z 0) ∧ 0 ≤ gridDist z 0 ∧ gridDist z 0 ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : ∀ a : ZMod N, cyclicDist a 0 = a.valMinAbs.natAbs := by
    intro a
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h1 : gridDist z 0 = (lattice_shell z : ℝ) / N := by
    unfold gridDist torusDist lattice_shell
    rw [Prod.fst_zero, Prod.snd_zero, hc, hc]
  refine ⟨h1, ?_, fun x => ?_, ?_, ?_⟩
  · unfold gridDist torusDist cyclicDist
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg, sub_zero, zero_sub,
      neg_neg, min_comm]
  · unfold gridDist torusDist cyclicDist
    simp
  · unfold gridDist
    positivity
  · rw [h1, div_le_one hN]
    have h2 : lattice_shell z ≤ N / 2 :=
      max_le (ZMod.natAbs_valMinAbs_le z.1) (ZMod.natAbs_valMinAbs_le z.2)
    exact_mod_cast h2.trans (Nat.div_le_self _ _)

/-- `|e_k(z) - 1|² ≤ 9 (1 + |k|²)^{1/4} |z|^{1/2}`, the multiplier of a translation before
(8.13) [disp:proxy:13]. -/
private lemma highFreq_phase_le (k z : Site N) :
    ‖Anderson2D.Fourier.phase N k z - 1‖ ^ 2 ≤
      9 * ((1 + freqSq k) ^ (1 / 4 : ℝ) * gridDist z 0 ^ (1 / 2 : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨hd, -, -, hd0, -⟩ := highFreq_dist z
  have hk0 : 0 ≤ freqSq k := by unfold freqSq; positivity
  set t := ‖Anderson2D.Fourier.phase N k z - 1‖ ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have h4 : t ≤ 4 := by
    have h1 : ‖Anderson2D.Fourier.phase N k z‖ = 1 := by simp [Anderson2D.Fourier.phase]
    have h2 := norm_sub_le (Anderson2D.Fourier.phase N k z) 1
    rw [h1, norm_one] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  have h5 : t ≤ 8 * Real.pi ^ 2 * freqSq k * gridDist z 0 ^ 2 := by
    set m : ℤ := k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs with hm
    set θ : ℝ := 2 * Real.pi * (m : ℝ) / N with hθ
    have he : Anderson2D.Fourier.phase N k z = Complex.exp (Complex.I * (θ : ℂ)) := by
      have hcast : k.1 * z.1 + k.2 * z.2 = ((m : ℤ) : ZMod N) := by
        rw [hm]
        push_cast [ZMod.coe_valMinAbs]
        ring
      rw [Anderson2D.Fourier.phase, ← AddChar.map_add_eq_mul, hcast, ZMod.stdAddChar_coe]
      congr 1
      rw [hθ]
      push_cast
      ring
    have h1 : ‖Anderson2D.Fourier.phase N k z - 1‖ ≤ ‖θ‖ := by
      rw [he]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have h2 : t ≤ θ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [Real.norm_eq_abs, sq_abs] at this
    have h3 : (m : ℝ) ^ 2 ≤ freqSq k * freqSq z := by
      rw [hm]
      unfold freqSq
      push_cast
      nlinarith [sq_nonneg ((k.1.valMinAbs : ℝ) * z.2.valMinAbs -
        k.2.valMinAbs * z.1.valMinAbs)]
    have h6 := h3.trans (mul_le_mul_of_nonneg_left (highFreq_shell_bounds z).2 hk0)
    refine h2.trans ?_
    have e1 : θ ^ 2 = 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      rw [hθ]
      ring
    have e2 : 8 * Real.pi ^ 2 * freqSq k * gridDist z 0 ^ 2 =
        4 * Real.pi ^ 2 / (N : ℝ) ^ 2 * (freqSq k * (2 * (lattice_shell z : ℝ) ^ 2)) := by
      rw [hd]
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have hw : 0 ≤ 1 + freqSq k := by linarith
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have e1 : ((1 + freqSq k) ^ (1 / 4 : ℝ)) ^ 4 = 1 + freqSq k := by
    rw [← Real.rpow_mul_natCast hw]
    norm_num
  have e2 : (gridDist z 0 ^ (1 / 2 : ℝ)) ^ 4 = gridDist z 0 ^ 2 := by
    rw [← Real.rpow_mul_natCast hd0, ← Real.rpow_natCast]
    norm_num
  rw [mul_pow, mul_pow, e1, e2]
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h6 : t ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ ht0 h4 3
  have h7 : 0 ≤ freqSq k * gridDist z 0 ^ 2 := by positivity
  have h8 : 0 ≤ gridDist z 0 ^ 2 := by positivity
  calc t ^ 4 = t ^ 3 * t := by ring
    _ ≤ 4 ^ 3 * (8 * Real.pi ^ 2 * freqSq k * gridDist z 0 ^ 2) :=
        mul_le_mul h6 h5 ht0 (by positivity)
    _ = 512 * Real.pi ^ 2 * (freqSq k * gridDist z 0 ^ 2) := by ring
    _ ≤ 9 ^ 4 * (freqSq k * gridDist z 0 ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) h7
    _ ≤ _ := by nlinarith

/-- A translation gains `|z|^{1/2}` for one fourth of a derivative in squared norms, before
(8.13) [disp:proxy:13]. -/
private lemma highFreq_sob_diff (α : ℝ) (f : Site N → ℂ) (z : Site N) :
    sobSq α (fun x => f (x + z) - f x) ≤
      9 * gridDist z 0 ^ (1 / 2 : ℝ) * sobSq (α + 1 / 4) f := by
  rw [sobSq, sobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hw : 0 < 1 + freqSq k := by unfold freqSq; positivity
  have h := highFreq_phase_le k z
  rw [highFreq_hat_diff, norm_mul, mul_pow, Real.rpow_add hw]
  calc _ = (1 + freqSq k) ^ α * ‖gridHat f k‖ ^ 2 *
        ‖Anderson2D.Fourier.phase N k z - 1‖ ^ 2 := by ring
    _ ≤ (1 + freqSq k) ^ α * ‖gridHat f k‖ ^ 2 *
        (9 * ((1 + freqSq k) ^ (1 / 4 : ℝ) * gridDist z 0 ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The kinetic term with a translate in the second slot: the paper's identity for `𝓛(τ_z - 1)v`,
before (8.13) [disp:proxy:13], in the form language. -/
private lemma highFreq_gauge_split (Y : Site N → ℝ) (w v : Site N → ℂ) (z : Site N) :
    gaugeEnergy Y w (fun x => v (x + z) - v x) =
      gaugeEnergy Y (fun x => w (x + -z) - w x) v -
        ∑ x, (((Real.exp (Y (x + z) + Y (x + (1, 0) + z)) -
              Real.exp (Y x + Y (x + (1, 0))) : ℝ) : ℂ) *
            (star (w (x + (1, 0)) - w x) * (v (x + (1, 0) + z) - v (x + z))) +
          ((Real.exp (Y (x + z) + Y (x + (0, 1) + z)) -
              Real.exp (Y x + Y (x + (0, 1))) : ℝ) : ℂ) *
            (star (w (x + (0, 1)) - w x) * (v (x + (0, 1) + z) - v (x + z)))) := by
  set F : Site N → ℂ := fun x => ((Real.exp (Y x + Y (x + (1, 0))) : ℂ) *
      (star (w (x + (1, 0) + -z) - w (x + -z)) * (v (x + (1, 0)) - v x)) +
    (Real.exp (Y x + Y (x + (0, 1))) : ℂ) *
      (star (w (x + (0, 1) + -z) - w (x + -z)) * (v (x + (0, 1)) - v x))) with hF
  have h1 : ∑ x, F x = ∑ x, F (x + z) := (Equiv.sum_comp (Equiv.addRight z) F).symm
  have h2 : gaugeEnergy Y (fun x => w (x + -z) - w x) v =
      (∑ x, F x) - gaugeEnergy Y w v := by
    unfold gaugeEnergy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hF, star_sub]
    ring
  rw [h2, h1]
  unfold gaugeEnergy
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ e : Site N, x + z + e = x + e + z := fun e => add_right_comm _ _ _
  simp only [hF, e, add_neg_cancel_right, neg_add_cancel_right, star_sub, Complex.ofReal_sub]
  ring

/-- The increment of the weights of (8.3) [disp:proxy:3] under a translation. -/
private lemma highFreq_weight_diff {Y : Site N → ℝ} {S P : ℝ} (hY : ∀ x, |Y x| ≤ S)
    (hP : Real.exp S ≤ P) (hS : holderSemi (3 / 4) Y ≤ P) (x e z : Site N) :
    ‖((Real.exp (Y (x + z) + Y (x + e + z)) - Real.exp (Y x + Y (x + e)) : ℝ) : ℂ)‖ ≤
      2 * P ^ 3 * gridDist z 0 ^ (3 / 4 : ℝ) := by
  obtain ⟨-, -, hd, hd0, -⟩ := highFreq_dist z
  set t := gridDist z 0 ^ (3 / 4 : ℝ) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hd0 _
  have key : ∀ a b : ℝ, Real.exp a ≤ P ^ 2 → Real.exp a - Real.exp b ≤ P ^ 2 * |a - b| := by
    intro a b ha
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
    rw [← Real.exp_add, add_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (a - b)) (Real.exp_pos a).le
    have h3 := mul_le_mul_of_nonneg_right ha (abs_nonneg (a - b))
    linarith
  have hinc : ∀ y, |Y (y + z) - Y y| ≤ P * t := by
    intro y
    have h := (holderNorm_bounds (α := 3 / 4) (by norm_num) Y (y + z) y).2.1
    rw [hd, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right hS ht0)
  have h1 := (highFreq_weight hY hP (x + z) (x + e + z)).2
  have h2 := (highFreq_weight hY hP x (x + e)).2
  have h3 : |Y (x + z) + Y (x + e + z) - (Y x + Y (x + e))| ≤ 2 * (P * t) := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith [hinc x, hinc (x + e)])
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg P)
  have h5 := key _ (Y x + Y (x + e)) h1
  have h6 := key _ (Y (x + z) + Y (x + e + z)) h2
  rw [abs_sub_comm] at h6
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The quadratic inequality that closes the estimate of the translate, before
(8.13) [disp:proxy:13]. -/
private lemma highFreq_quad {κ L P X s b d m : ℝ} (hκ : 0 < κ) (hL : κ⁻¹ ≤ L) (hP : 1 ≤ P)
    (hX : 0 ≤ X) (hs : 0 ≤ s) (hd : 0 ≤ d) (hm : m ≤ 9 * d ^ 2 * b ^ 2)
    (h : κ * ((P ^ 2)⁻¹ * (s ^ 2 - m)) ≤
      X * (3 * d * s) + κ * (8 * Real.pi ^ 2 * P ^ 3 * d * b * s)) :
    s ^ 2 ≤ d ^ 2 * (18 * b ^ 2 + (3 * L * P ^ 2 * X + 8 * Real.pi ^ 2 * P ^ 5 * b) ^ 2) := by
  have hP2 : P ^ 2 ≠ 0 := by positivity
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ κ⁻¹ * P ^ 2 by positivity)
  have e1 : κ⁻¹ * P ^ 2 * (κ * ((P ^ 2)⁻¹ * (s ^ 2 - m))) = s ^ 2 - m := by
    field_simp
  have e2 : κ⁻¹ * P ^ 2 * (X * (3 * d * s) + κ * (8 * Real.pi ^ 2 * P ^ 3 * d * b * s)) =
      κ⁻¹ * (P ^ 2 * X * (3 * d * s)) + 8 * Real.pi ^ 2 * P ^ 5 * b * (d * s) := by
    field_simp
  rw [e1, e2] at h1
  have h2 := mul_le_mul_of_nonneg_right hL (show 0 ≤ P ^ 2 * X * (3 * d * s) by positivity)
  set Λ := 3 * L * P ^ 2 * X + 8 * Real.pi ^ 2 * P ^ 5 * b with hΛ
  have h3 : s ^ 2 - m ≤ Λ * (d * s) := by
    refine h1.trans ((add_le_add h2 le_rfl).trans_eq ?_)
    rw [hΛ]
    ring
  nlinarith [sq_nonneg (s - Λ * d)]

/-- The constants of the estimate of the translate are absorbed in the bound `B` of
§8.6 [ss:proxy:6]. -/
private lemma highFreq_collect {A D C₁ R U P q M b : ℝ} (hD : 0 ≤ D) (hC₁ : 0 < C₁)
    (hR : 1 ≤ R) (hU : 1 ≤ U) (hP : 1 ≤ P) (hq : 1 ≤ q) (hRq : R ≤ q) (hUq : U ≤ q) (hPq : P ≤ q)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hb1 : b ^ 2 ≤ C₁ * q ^ C₁ * M) :
    18 * b ^ 2 + (3 * (A ^ 2 * R ^ 2) * P ^ 2 *
        (P * Real.sqrt M + D * (R ^ 2 * U * P ^ 8) * b) + 8 * Real.pi ^ 2 * P ^ 5 * b) ^ 2 ≤
      (18 + 2 * (3 * A ^ 2 + 3 * A ^ 2 * D + 8 * Real.pi ^ 2) ^ 2) * (1 + C₁) *
        q ^ (30 + C₁) * M := by
  set c := 3 * A ^ 2 + 3 * A ^ 2 * D + 8 * Real.pi ^ 2 with hc
  set m := Real.sqrt M with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmM : m ^ 2 = M := Real.sq_sqrt hM
  have hc0 : 0 ≤ c := by positivity
  have hq5 : q ^ 5 ≤ q ^ 15 := pow_le_pow_right₀ hq (by norm_num)
  have h1 : R ^ 2 * P ^ 3 ≤ q ^ 15 := by
    calc R ^ 2 * P ^ 3 ≤ q ^ 2 * q ^ 3 := by gcongr
      _ = q ^ 5 := by ring
      _ ≤ _ := hq5
  have h2 : R ^ 4 * U * P ^ 10 ≤ q ^ 15 := by
    calc R ^ 4 * U * P ^ 10 ≤ q ^ 4 * q * q ^ 10 := by gcongr
      _ = q ^ 15 := by ring
  have h3 : P ^ 5 ≤ q ^ 15 := (pow_le_pow_left₀ (by linarith) hPq 5).trans hq5
  have h4 : 3 * (A ^ 2 * R ^ 2) * P ^ 2 * (P * m + D * (R ^ 2 * U * P ^ 8) * b) +
      8 * Real.pi ^ 2 * P ^ 5 * b ≤ c * q ^ 15 * (m + b) := by
    calc _ = 3 * A ^ 2 * (R ^ 2 * P ^ 3) * m + 3 * A ^ 2 * D * (R ^ 4 * U * P ^ 10) * b +
          8 * Real.pi ^ 2 * P ^ 5 * b := by ring
      _ ≤ 3 * A ^ 2 * q ^ 15 * m + 3 * A ^ 2 * D * q ^ 15 * b + 8 * Real.pi ^ 2 * q ^ 15 * b := by
          gcongr
      _ ≤ c * q ^ 15 * (m + b) := by
          rw [hc]
          have h5 : 0 ≤ q ^ 15 * m := by positivity
          have h6 : 0 ≤ q ^ 15 * b := by positivity
          have h7 : 0 ≤ (3 * A ^ 2 * D + 8 * Real.pi ^ 2) * (q ^ 15 * m) := by positivity
          have h8 : 0 ≤ 3 * A ^ 2 * (q ^ 15 * b) := by positivity
          linarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  have hq30 : 1 ≤ q ^ 30 := one_le_pow₀ hq
  have hqC : 1 ≤ q ^ C₁ := Real.one_le_rpow hq hC₁.le
  have h6 : b ^ 2 ≤ q ^ 30 * b ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hq30
  have h7 : M + b ^ 2 ≤ (1 + C₁) * q ^ C₁ * M := by
    have := mul_le_mul_of_nonneg_right hqC hM
    linarith
  have e : q ^ (30 + C₁) = q ^ 30 * q ^ C₁ := by
    rw [Real.rpow_add (by linarith)]
    norm_cast
  calc _ ≤ 18 * (q ^ 30 * b ^ 2) + (c * q ^ 15 * (m + b)) ^ 2 := by linarith
    _ ≤ (18 + 2 * c ^ 2) * q ^ 30 * (M + b ^ 2) := by
        rw [← hmM]
        have h8 : 0 ≤ c ^ 2 * q ^ 30 * (m - b) ^ 2 := by positivity
        have h9 : 0 ≤ q ^ 30 * m ^ 2 := by positivity
        linarith
    _ ≤ (18 + 2 * c ^ 2) * q ^ 30 * ((1 + C₁) * q ^ C₁ * M) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by rw [e]; ring

/-- `‖(τ_z - 1)v‖_{H¹} ≤ B|z|^{1/4}`, before (8.13) [disp:proxy:13]. -/
theorem meshSol_translate_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ),
      IsUnit (meshK h u V).det → ∀ (f : Site N → ℂ) (z : Site N),
        sobSq 1 (fun x => meshSol h u V f (x + z) - meshSol h u V f x) ≤
          meshBd C R u (meshInvP h u V) * gridDist z 0 ^ (1 / 2 : ℝ) * gridMass f := by
  obtain ⟨C₁, hC₁, hone⟩ := meshSol_one_le hA
  obtain ⟨D, hD, hpot⟩ := highFreq_pot_le hA
  refine ⟨(18 + 2 * (3 * A ^ 2 + 3 * A ^ 2 * D + 8 * Real.pi ^ 2) ^ 2) * (1 + C₁) + (30 + C₁),
    by positivity, ?_⟩
  intro R h N _ H u V hK f z
  have hb := hone R h N H u V hK f
  have hweak := fun φ => (meshSol_weak hK f φ).1
  have hpot' := fun φ => hpot R h N H u V φ (meshSol h u V f)
  obtain ⟨hr, hr2, -, -⟩ := highFreq_side hA H
  obtain ⟨hP1, hY, hPe, -, hS, -⟩ := highFreq_const (N * h) V
  have hPP := (highFreq_invP h u V).2.1
  have hR : 1 ≤ R := by linarith [H.two_le]
  obtain ⟨hq1, hq2, hq3, hq4⟩ := highFreq_base (u := u) hR (hP1.trans hPP)
  obtain ⟨-, hdneg, -, hd0, hd1⟩ := highFreq_dist z
  have hM := highFreq_mass_nonneg f
  set v := meshSol h u V f
  set w : Site N → ℂ := fun x => v (x + z) - v x with hw
  set Y := massField (N * h) V
  set P := meshP (N * h) V
  set κ := ((N * h) ^ 2)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set d := gridDist z 0 ^ (1 / 4 : ℝ) with hd
  have hdd : d ^ 2 = gridDist z 0 ^ (1 / 2 : ℝ) := by
    rw [hd, ← Real.rpow_mul_natCast hd0]
    norm_num
  have hd' : 0 ≤ d := Real.rpow_nonneg hd0 _
  set b := Real.sqrt (sobSq 1 v) with hbdef
  set s := Real.sqrt (sobSq 1 w) with hsdef
  have hb2 : b ^ 2 = sobSq 1 v := Real.sq_sqrt (highFreq_sob_nonneg 1 v)
  have hs2 : s ^ 2 = sobSq 1 w := Real.sq_sqrt (highFreq_sob_nonneg 1 w)
  have hU : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  set X := P * Real.sqrt (gridMass f) + D * (R ^ 2 * (1 + |u|) * P ^ 8) * b with hX
  have hX0 : 0 ≤ X := by positivity
  -- the kinetic term as a functional of the test
  have hF : ∀ φ : Site N → ℂ, κ * ‖gaugeEnergy Y φ v‖ ≤ X * Real.sqrt (sobSq (3 / 4) φ) := by
    intro φ
    have h1 : ‖meshForm h u V φ v‖ ≤
        P * Real.sqrt (gridMass f) * Real.sqrt (sobSq (3 / 4) φ) := by
      rw [hweak φ]
      refine (highFreq_pair f _).trans ?_
      have h2 : gridMass (fun x => (Real.exp (Y x) : ℂ) * φ x) ≤ P ^ 2 * sobSq (3 / 4) φ := by
        refine (highFreq_mass_le (P := P) (g := φ) fun x => ?_).trans ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.2 ((le_abs_self _).trans (hY x))).trans hPe) (norm_nonneg _)
        · rw [← highFreq_sob_zero]
          exact mul_le_mul_of_nonneg_left (highFreq_sob_mono (by norm_num) φ) (sq_nonneg _)
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at h3
      refine (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans_eq ?_
      ring
    have h2 : ‖meshForm h u V φ v - (((N * h) ^ 2)⁻¹ : ℂ) * gaugeEnergy Y φ v‖ ≤
        D * (R ^ 2 * (1 + |u|) * P ^ 8) * b * Real.sqrt (sobSq (3 / 4) φ) := by
      have h3 := Real.sqrt_le_sqrt (highFreq_sob_mono (show (3 / 4 : ℝ) ≤ 1 by norm_num) v)
      refine (hpot' φ).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
        (Real.sqrt_nonneg _)) (by positivity)).trans_eq ?_)
      ring
    have h3 : κ * ‖gaugeEnergy Y φ v‖ = ‖(((N * h) ^ 2)⁻¹ : ℂ) * gaugeEnergy Y φ v‖ := by
      have e : (((N * h) ^ 2)⁻¹ : ℂ) = (κ : ℂ) := by rw [hκ]; push_cast; rfl
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
    have h4 := norm_sub_le (meshForm h u V φ v)
      (meshForm h u V φ v - (((N * h) ^ 2)⁻¹ : ℂ) * gaugeEnergy Y φ v)
    rw [sub_sub_cancel] at h4
    rw [h3, hX, add_mul]
    exact h4.trans (add_le_add h1 h2)
  -- the first term
  have hT1 : Real.sqrt (sobSq (3 / 4) fun x => w (x + -z) - w x) ≤ 3 * d * s := by
    have h1 := highFreq_sob_diff (3 / 4) w (-z)
    rw [hdneg, ← hdd, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, ← hs2] at h1
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans_eq ?_⟩
    ring
  -- the commutator
  have hd34 : gridDist z 0 ^ (3 / 4 : ℝ) ≤ d :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 (by norm_num) (by norm_num)
  have hT2 := highFreq_edge_le (M := 2 * P ^ 3 * gridDist z 0 ^ (3 / 4 : ℝ))
    (fun x => highFreq_weight_diff hY hPe hS x (1, 0) z)
    (fun x => highFreq_weight_diff hY hPe hS x (0, 1) z) w fun x => v (x + z)
  rw [highFreq_sob_shift, ← hsdef, ← hbdef] at hT2
  have hT3 := highFreq_kin_ge hY hPe w
  have hsplit := highFreq_gauge_split Y w v z
  have hmass : gridMass w ≤ 9 * d ^ 2 * b ^ 2 := by
    have h1 := highFreq_sob_diff 0 v z
    rw [highFreq_sob_zero, ← hdd] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hb2]
    exact highFreq_sob_mono (by norm_num) v
  have hmain : κ * ((P ^ 2)⁻¹ * (s ^ 2 - gridMass w)) ≤
      X * (3 * d * s) + κ * (8 * Real.pi ^ 2 * P ^ 3 * d * b * s) := by
    rw [hs2]
    have h1 := (Complex.re_le_norm _).trans ((congrArg norm hsplit).trans_le (norm_sub_le _ _))
    have h2 := mul_le_mul_of_nonneg_left (hT3.trans h1) hκ0.le
    rw [mul_add] at h2
    refine h2.trans (add_le_add ?_ ?_)
    · exact (hF _).trans (mul_le_mul_of_nonneg_left hT1 hX0)
    · refine mul_le_mul_of_nonneg_left (hT2.trans ?_) hκ0.le
      calc _ ≤ 2 * P ^ 3 * d * (4 * Real.pi ^ 2 * (s * b)) := by gcongr
        _ = _ := by ring
  have hκi : κ⁻¹ ≤ A ^ 2 * R ^ 2 := by rwa [hκ, inv_inv]
  have hq := highFreq_quad hκ0 hκi hP1 hX0 (Real.sqrt_nonneg _) hd' hmass hmain
  rw [← hsdef, hs2, hdd] at hq
  have hcol := highFreq_collect (A := A) (M := gridMass f) (b := b) hD hC₁ hR hU hP1 hq1 hq2 hq3
    (hPP.trans hq4) hM (Real.sqrt_nonneg _) (by rw [hb2]; exact hb)
  refine hq.trans ((mul_le_mul_of_nonneg_left hcol (Real.rpow_nonneg hd0 _)).trans ?_)
  have hab := highFreq_absorb (c := (18 + 2 * (3 * A ^ 2 + 3 * A ^ 2 * D + 8 * Real.pi ^ 2) ^ 2) *
      (1 + C₁)) (e := 30 + C₁)
    (C := (18 + 2 * (3 * A ^ 2 + 3 * A ^ 2 * D + 8 * Real.pi ^ 2) ^ 2) * (1 + C₁) + (30 + C₁))
    hq1 (by positivity) (by linarith) (le_add_of_nonneg_left (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hab
    (mul_nonneg (Real.rpow_nonneg hd0 (1 / 2 : ℝ)) hM)
  unfold meshBd
  linarith

/-! ### Regularity and the cutoff -/

/-- The function with Fourier coefficients `(1 + |k|²)^{1/2} v̂(k)`, for (8.13) [disp:proxy:13]. -/
private lemma highFreq_lift (v : Site N → ℂ) : ∃ g : Site N → ℂ,
    sobSq (1 / 8) g = sobSq (1 + 1 / 8) v ∧ gridMass g = sobSq 1 v ∧
      ∀ z, gridMass (fun x => g (x + z) - g x) = sobSq 1 fun x => v (x + z) - v x := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hw : ∀ k : Site N, 0 < 1 + freqSq k := fun k => by unfold freqSq; positivity
  have horth : ∀ κ κ' : Site N,
      ∑ x, star (Anderson2D.Fourier.phase N κ x) * Anderson2D.Fourier.phase N κ' x =
        if κ' = κ then (N : ℂ) ^ 2 else 0 := by
    intro κ κ'
    have h : ∀ x, star (Anderson2D.Fourier.phase N κ x) * Anderson2D.Fourier.phase N κ' x =
        Anderson2D.Fourier.phase N (κ' - κ) x := by
      intro x
      simp only [Anderson2D.Fourier.phase, ← starRingEnd_apply, map_mul, sub_eq_add_neg,
        Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_mul, neg_mul,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      ring
    rw [Finset.sum_congr rfl fun x _ => h x, Anderson2D.Fourier.phase_sum]
    simp only [sub_eq_zero]
  set c : Site N → ℂ := fun k => ((Real.sqrt (1 + freqSq k) : ℝ) : ℂ) * gridHat v k with hc
  set g : Site N → ℂ := fun x => ∑ k, c k * Anderson2D.Fourier.phase N k x with hg
  have hhat : ∀ κ, gridHat g κ = c κ := by
    intro κ
    simp only [gridHat, hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h : ∀ k, ∑ x, ((N : ℂ) ^ 2)⁻¹ * (star (Anderson2D.Fourier.phase N κ x) *
        (c k * Anderson2D.Fourier.phase N k x)) = if k = κ then c k else 0 := by
      intro k
      have e : ∀ x, ((N : ℂ) ^ 2)⁻¹ * (star (Anderson2D.Fourier.phase N κ x) *
          (c k * Anderson2D.Fourier.phase N k x)) = ((N : ℂ) ^ 2)⁻¹ * c k *
            (star (Anderson2D.Fourier.phase N κ x) * Anderson2D.Fourier.phase N k x) :=
        fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum, horth]
      split_ifs
      · rw [mul_right_comm, inv_mul_cancel₀ hN, one_mul]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_eq' Finset.univ κ c]
    simp
  have hn : ∀ k, ‖c k‖ ^ 2 = (1 + freqSq k) * ‖gridHat v k‖ ^ 2 := by
    intro k
    rw [hc, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw k).le]
  refine ⟨g, ?_, ?_, fun z => ?_⟩
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hhat, hn, Real.rpow_add (hw k), Real.rpow_one]
    ring
  · rw [← gridHat_parseval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hhat, hn, Real.rpow_one]
  · rw [← gridHat_parseval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [highFreq_hat_diff, highFreq_hat_diff, hhat, norm_mul, mul_pow, hn, Real.rpow_one,
      norm_mul, mul_pow]
    ring

/-- The shell `j ≥ 1` has at most `8j` sites, for the sum over `z` in (8.13) [disp:proxy:13]. -/
private lemma highFreq_shell_card {j : ℕ} (hj : 1 ≤ j) :
    (Finset.univ.filter fun z : Site N => lattice_shell z = j).card ≤ 8 * j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set A := Finset.Icc (-((i + 1 : ℕ) : ℤ)) (i + 1 : ℕ) with hA
  set B := Finset.Icc (-(i : ℤ)) i with hB
  have hAc : A.card = 2 * i + 3 := by
    rw [hA, Int.card_Icc]
    omega
  have hBc : B.card = 2 * i + 1 := by
    rw [hB, Int.card_Icc]
    omega
  have hsub : B ×ˢ B ⊆ A ×ˢ A := by
    refine Finset.product_subset_product ?_ ?_ <;>
      exact Finset.Icc_subset_Icc (by omega) (by omega)
  have hinj : Function.Injective fun z : Site N => (z.1.valMinAbs, z.2.valMinAbs) := by
    intro a b h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  have hmaps : ∀ z ∈ Finset.univ.filter fun z : Site N => lattice_shell z = i + 1,
      (z.1.valMinAbs, z.2.valMinAbs) ∈ (A ×ˢ A) \ (B ×ˢ B) := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    unfold lattice_shell at h
    refine Finset.mem_sdiff.mpr ⟨?_, fun hmem => ?_⟩
    · rw [Finset.mem_product, hA, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · rw [Finset.mem_product, hB, Finset.mem_Icc, Finset.mem_Icc] at hmem
      omega
  refine (Finset.card_le_card_of_injOn _ hmaps hinj.injOn).trans (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product, hAc, hBc]
  have e : (2 * i + 3) * (2 * i + 3) = (2 * i + 1) * (2 * i + 1) + 8 * (i + 1) := by ring
  omega

/-- `Σ_{j ≤ J} j^{-3/4} ≤ 4 J^{1/4}`, for the sum over `z` in (8.13) [disp:proxy:13]. -/
private lemma highFreq_series (J : ℕ) :
    ∑ j ∈ Finset.Ioc 0 J, (j : ℝ) ^ (-(3 / 4) : ℝ) ≤ 4 * (J : ℝ) ^ (1 / 4 : ℝ) := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set a := ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) with ha
    set b := (n : ℝ) ^ (1 / 4 : ℝ) with hb
    have ha0 : 0 < a := Real.rpow_pos_of_pos hm _
    have hb0 : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hba : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) (by norm_num)
    have ha4 : a ^ 4 = n + 1 := by
      rw [ha, ← Real.rpow_mul_natCast hm.le]
      norm_num
    have hb4 : b ^ 4 = n := by
      rw [hb, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    have e : ((n + 1 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) = (a ^ 3)⁻¹ := by
      rw [ha, ← Real.rpow_mul_natCast hm.le, ← Real.rpow_neg hm.le]
      norm_num
    have h1 : 1 ≤ 4 * (a - b) * a ^ 3 := by
      have h2 : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = 1 := by
        linear_combination ha4 - hb4
      have h3 : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by
        have h4 : a ^ 2 * b ≤ a ^ 2 * a := mul_le_mul_of_nonneg_left hba (sq_nonneg _)
        have h5 : a * b ^ 2 ≤ a * a ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba 2) ha0.le
        have h6 := pow_le_pow_left₀ hb0 hba 3
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hba)
      linarith
    have h2 : (a ^ 3)⁻¹ ≤ 4 * (a - b) := (inv_le_iff_one_le_mul₀ (by positivity)).2 h1
    rw [e]
    linarith

/-- `N⁻² Σ_{z ≠ 0} (|z| / N)^{-7/4} ≤ 32`, the sum over `z` in (8.13) [disp:proxy:13]. -/
private lemma highFreq_shell_sum (N : ℕ) [NeZero N] :
    ((N : ℝ) ^ 2)⁻¹ * ∑ z ∈ Finset.univ.erase (0 : Site N),
      gridDist z 0 ^ (-(7 / 4) : ℝ) ≤ 32 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set g : ℕ → ℝ := fun j => ((j : ℝ) / N) ^ (-(7 / 4) : ℝ) with hg
  have hpos : ∀ z ∈ Finset.univ.erase (0 : Site N), lattice_shell z ∈ Finset.Ioc 0 (N / 2) := by
    intro z hz
    refine Finset.mem_Ioc.2 ⟨Nat.pos_of_ne_zero fun h => Finset.ne_of_mem_erase hz ?_,
      max_le (ZMod.natAbs_valMinAbs_le z.1) (ZMod.natAbs_valMinAbs_le z.2)⟩
    unfold lattice_shell at h
    rw [Nat.max_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero,
      ZMod.valMinAbs_eq_zero] at h
    exact Prod.ext h.1 h.2
  have h1 : ∑ z ∈ Finset.univ.erase (0 : Site N), gridDist z 0 ^ (-(7 / 4) : ℝ) ≤
      ∑ j ∈ Finset.Ioc 0 (N / 2), 8 * (N : ℝ) ^ (7 / 4 : ℝ) * (j : ℝ) ^ (-(3 / 4) : ℝ) := by
    rw [Finset.sum_congr rfl fun z _ => by rw [(highFreq_dist z).1],
      ← Finset.sum_fiberwise_of_maps_to' hpos g]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ioc.1 hj).1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (((Finset.univ.erase (0 : Site N)).filter fun z => lattice_shell z = j).card : ℝ) ≤
        8 * j := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ _))).trans (highFreq_shell_card (N := N) hj1)
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
    have e : (j : ℝ) ^ (-(3 / 4) : ℝ) = j * (j : ℝ) ^ (-(7 / 4) : ℝ) := by
      rw [← Real.rpow_one_add' hj0.le (by norm_num)]
      norm_num
    rw [e, Real.div_rpow hj0.le hN.le, Real.rpow_neg hN.le, div_inv_eq_mul]
    ring
  rw [← Finset.mul_sum] at h1
  have h2 := highFreq_series (N / 2)
  have h3 : ((N / 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self N 2) (by norm_num)
  have e : (N : ℝ) ^ (7 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add hN, ← Real.rpow_natCast]
    norm_num
  rw [inv_mul_le_iff₀ (pow_pos hN 2)]
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans
    (mul_le_mul_of_nonneg_left h3 (by norm_num))) (by positivity)).trans_eq ?_)
  linear_combination 32 * e

/-- (8.13) [disp:proxy:13], both bounds; the second is for every cutoff `m ≥ 1`. -/
theorem meshSol_high_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N],
    IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ), IsUnit (meshK h u V).det → ∀ f : Site N → ℂ,
      sobSq (1 + 1 / 8) (meshSol h u V f) ≤ meshBd C R u (meshInvP h u V) * gridMass f ∧
        ∀ m : ℕ, 1 ≤ m →
          sobSq 1 (fun x => meshSol h u V f x - lowPass m (meshSol h u V f) x) ≤
            meshBd C R u (meshInvP h u V) * (m : ℝ) ^ (-(1 / 4) : ℝ) * gridMass f := by
  obtain ⟨C₁, hC₁, hone⟩ := meshSol_one_le hA
  obtain ⟨C₂, hC₂, htr⟩ := meshSol_translate_le hA
  obtain ⟨c, _, hc, -, hdiff⟩ := sobSq_difference (α := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨c⁻¹ * (C₁ + 32 * C₂) + (C₁ + C₂), by positivity, ?_⟩
  intro R h N _ H u V hK f
  have h1 := hone R h N H u V hK f
  have h2 := htr R h N H u V hK f
  have hR : 1 ≤ R := by linarith [H.two_le]
  have hq := (highFreq_base (u := u) hR
    ((highFreq_const (N * h) V).1.trans (highFreq_invP h u V).2.1)).1
  have hM := highFreq_mass_nonneg f
  set v := meshSol h u V f
  obtain ⟨g, hg1, hg2, hg3⟩ := highFreq_lift v
  have h3 := (hdiff N g).1
  rw [hg1, hg2] at h3
  unfold meshBd at h1 h2 ⊢
  set q := R * (1 + |u|) * meshInvP h u V
  set M := gridMass f
  set B := C₂ * q ^ C₂ with hB
  have hB0 : 0 ≤ B := mul_nonneg hC₂.le (Real.rpow_nonneg (by linarith) _)
  have h4 : diffSq (1 / 8) g ≤ 32 * (B * M) := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hterm : ∀ z ∈ Finset.univ.erase (0 : Site N),
        gridMass (fun x => g (x + z) - g x) / (freqSq z / (N : ℝ) ^ 2) ^ (1 + 1 / 8 : ℝ) ≤
          B * M * gridDist z 0 ^ (-(7 / 4) : ℝ) := by
      intro z hz
      obtain ⟨hd, -, -, hd0, -⟩ := highFreq_dist z
      have hs : (lattice_shell z : ℝ) ≠ 0 := by
        intro h0
        refine Finset.ne_of_mem_erase hz ?_
        have h := Nat.cast_eq_zero.1 h0
        unfold lattice_shell at h
        rw [Nat.max_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero,
          ZMod.valMinAbs_eq_zero] at h
        exact Prod.ext h.1 h.2
      have hdp : 0 < gridDist z 0 := by
        rw [hd]
        positivity
      have h5 : gridDist z 0 ^ 2 ≤ freqSq z / (N : ℝ) ^ 2 := by
        rw [hd, div_pow]
        exact div_le_div_of_nonneg_right (highFreq_shell_bounds z).1 (sq_nonneg _)
      have h6 : gridDist z 0 ^ (9 / 4 : ℝ) ≤ (freqSq z / (N : ℝ) ^ 2) ^ (1 + 1 / 8 : ℝ) := by
        refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (sq_nonneg _) h5 (by norm_num))
        rw [← Real.rpow_natCast_mul hd0]
        norm_num
      rw [hg3]
      refine (div_le_div₀ (by positivity) (h2 z) (Real.rpow_pos_of_pos hdp _) h6).trans_eq ?_
      have e : gridDist z 0 ^ (-(7 / 4) : ℝ) =
          gridDist z 0 ^ (1 / 2 : ℝ) / gridDist z 0 ^ (9 / 4 : ℝ) := by
        rw [← Real.rpow_sub hdp]
        norm_num
      rw [e]
      ring
    have h5 := mul_le_mul_of_nonneg_left (highFreq_shell_sum N) (mul_nonneg hB0 hM)
    calc diffSq (1 / 8) g ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ z ∈ Finset.univ.erase (0 : Site N),
          B * M * gridDist z 0 ^ (-(7 / 4) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = B * M * (((N : ℝ) ^ 2)⁻¹ * ∑ z ∈ Finset.univ.erase (0 : Site N),
          gridDist z 0 ^ (-(7 / 4) : ℝ)) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := h5.trans_eq (by ring)
  set C := c⁻¹ * (C₁ + 32 * C₂) + (C₁ + C₂) with hC
  have hC' : 0 ≤ c⁻¹ * (C₁ + 32 * C₂) := by positivity
  have hfirst : sobSq (1 + 1 / 8) v ≤ C * q ^ C * M := by
    have h5 : sobSq (1 + 1 / 8) v ≤ c⁻¹ * (C₁ * q ^ C₁ * M + 32 * (B * M)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact h3.trans (add_le_add h1 h4)
    have h6 : q ^ C₁ ≤ q ^ C := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
    have h7 : q ^ C₂ ≤ q ^ C := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
    have h8 : 0 ≤ q ^ C := Real.rpow_nonneg (by linarith) _
    calc _ ≤ c⁻¹ * (C₁ * q ^ C * M + 32 * (C₂ * q ^ C * M)) := by
          rw [hB] at h5
          exact h5.trans (by gcongr)
      _ = c⁻¹ * (C₁ + 32 * C₂) * (q ^ C * M) := by ring
      _ ≤ C * (q ^ C * M) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨hfirst, fun m hm => ?_⟩
  have h5 := (sobSq_lowPass hm v).2.2 1 (1 + 1 / 8) (by norm_num)
  rw [show (-(2 * (1 + 1 / 8 - 1)) : ℝ) = -(1 / 4) by norm_num] at h5
  refine h5.trans ((mul_le_mul_of_nonneg_left hfirst
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_)
  ring

end AndersonEdge
