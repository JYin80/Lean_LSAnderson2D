module

public import AndersonEdge.Mesh.Folding
public import AndersonEdge.Mesh.Moments
public import AndersonEdge.Mesh.Offset

/-!
# The form bounds and the count

(8.12) [disp:proxy:12] for every sample and every real `u`, with the random constant of
(8.5) [disp:proxy:5].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-! ### The size of the mesh and the random constant -/

/-- The scaled side `r = N h` of a mesh, §8.1 [ss:proxy:1]. -/
private lemma meshCount_side {A R h : ℝ} {N : ℕ} (hA : 1 ≤ A) (H : IsMesh A R h N) :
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
private lemma meshCount_const {N : ℕ} [NeZero N] (r : ℝ) (V : Site N → ℝ) :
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

/-- The bound `B` of §8.6 [ss:proxy:6] grows with its constant and with `|u|`. -/
private lemma meshCount_mono {C C' R u u' P : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') (hR : 1 ≤ R)
    (hP : 1 ≤ P) (hu : |u| ≤ |u'|) : meshBd C R u P ≤ meshBd C' R u' P := by
  have hu0 := abs_nonneg u
  have h1 : 1 ≤ R * (1 + |u|) * P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR (by linarith)) hP
  have h2 : R * (1 + |u|) * P ≤ R * (1 + |u'|) * P := by gcongr
  unfold meshBd
  refine mul_le_mul hCC ?_ (Real.rpow_nonneg (by linarith) _) (hC.trans hCC)
  exact (Real.rpow_le_rpow_of_exponent_le h1 hCC).trans
    (Real.rpow_le_rpow (by linarith) h2 (hC.trans hCC))

/-- Monomials in `R`, `1 + |u|` and the random constant are absorbed in `B`,
§8.6 [ss:proxy:6]. -/
private lemma meshCount_absorb {c C R u P : ℝ} {i j k n : ℕ} (hc : 0 ≤ c) (hcC : c ≤ C)
    (hn : (n : ℝ) ≤ C) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hR : 1 ≤ R) (hP : 1 ≤ P) :
    c * (R ^ i * (1 + |u|) ^ j * P ^ k) ≤ meshBd C R u P := by
  have hu : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have h1 : 1 ≤ R * (1 + |u|) * P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR hu) hP
  have h2 : R ^ i * (1 + |u|) ^ j * P ^ k ≤ (R * (1 + |u|) * P) ^ n := by
    rw [mul_pow, mul_pow]
    gcongr
  unfold meshBd
  refine mul_le_mul hcC (h2.trans ?_) (by positivity) (hc.trans hcC)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 hn

/-! ### Discrete Sobolev norms -/

/-- The squared Sobolev norm is nonnegative, §3.1 [ext:2.1]. -/
private lemma meshCount_sob_nonneg {N : ℕ} [NeZero N] (α : ℝ) (f : Site N → ℂ) :
    0 ≤ sobSq α f := by
  unfold sobSq freqSq
  positivity

/-- The Sobolev norms increase with the exponent, §3.1 [ext:2.1]. -/
private lemma meshCount_sob_mono {N : ℕ} [NeZero N] {α β : ℝ} (h : α ≤ β) (f : Site N → ℂ) :
    sobSq α f ≤ sobSq β f := by
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine Real.rpow_le_rpow_of_exponent_le ?_ h
  have : 0 ≤ freqSq k := by unfold freqSq; positivity
  linarith

/-- The norm at exponent zero is the mass, §3.1 [ext:2.1]. -/
private lemma meshCount_sob_zero {N : ℕ} [NeZero N] (f : Site N → ℂ) :
    sobSq 0 f = gridMass f := by
  rw [← gridHat_parseval]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.rpow_zero, one_mul]

/-- The mass is nonnegative, §3.1 [ext:2.1]. -/
private lemma meshCount_mass_nonneg {N : ℕ} [NeZero N] (f : Site N → ℂ) : 0 ≤ gridMass f := by
  unfold gridMass
  positivity

/-- The mass is monotone in the modulus, §3.1 [ext:2.1]. -/
private lemma meshCount_mass_le {N : ℕ} [NeZero N] {f g : Site N → ℂ} {P : ℝ}
    (h : ∀ x, ‖f x‖ ≤ P * ‖g x‖) : gridMass f ≤ P ^ 2 * gridMass g := by
  unfold gridMass
  rw [mul_left_comm, Finset.mul_sum _ _ (P ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg (f x)) (h x) 2

/-- The mass of a bounded function, §3.1 [ext:2.1]. -/
private lemma meshCount_mass_sup {N : ℕ} [NeZero N] {f : Site N → ℂ} {M : ℝ}
    (h : ∀ x, ‖f x‖ ≤ M) : gridMass f ≤ M ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 2
  unfold gridMass
  rw [inv_mul_le_iff₀ hN]
  calc ∑ x, ‖f x‖ ^ 2 ≤ ∑ _x : Site N, M ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    _ = _ := by
        simp [Fintype.card_prod, ZMod.card, sq]

/-- The discrete energy is bounded by the `H¹` norm, §3.1 [ext:2.1]. -/
private lemma meshCount_energy_le {N : ℕ} [NeZero N] (f : Site N → ℂ) :
    gridEnergy f ≤ 4 * Real.pi ^ 2 * sobSq 1 f := by
  rw [← gridSymbol_energy, sobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.rpow_one, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((gridSymbol_bounds k).2.trans ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### The two parts of the form -/

/-- The weights of the kinetic term of (8.3) [disp:proxy:3]. -/
private lemma meshCount_weight {N : ℕ} {Y : Site N → ℝ} {S P : ℝ} (hY : ∀ x, |Y x| ≤ S)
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

/-- The kinetic term of (8.3) [disp:proxy:3] is bounded in `H¹`. -/
private lemma meshCount_kin_le {N : ℕ} [NeZero N] {Y : Site N → ℝ} {S P : ℝ}
    (hY : ∀ x, |Y x| ≤ S) (hP : Real.exp S ≤ P) (v w : Site N → ℂ) :
    ‖gaugeEnergy Y v w‖ ≤
      P ^ 2 * (4 * Real.pi ^ 2 * (Real.sqrt (sobSq 1 v) * Real.sqrt (sobSq 1 w))) := by
  set D : (Site N → ℂ) → Site N → ℝ := fun f x =>
    ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2 with hD
  have hD0 : ∀ f x, 0 ≤ D f x := fun f x => by positivity
  have hcs : ∀ a b c d : ℝ,
      a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
    intro a b c d
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - c * b)])
  have h1 : ‖gaugeEnergy Y v w‖ ≤ P ^ 2 * ∑ x, Real.sqrt (D v x) * Real.sqrt (D w x) := by
    unfold gaugeEnergy
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcs _ _ _ _) (sq_nonneg P))
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_ <;>
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] <;>
      exact mul_le_mul_of_nonneg_right (meshCount_weight hY hP _ _).2 (by positivity)
  have h2 : ∑ x, Real.sqrt (D v x) * Real.sqrt (D w x) ≤
      Real.sqrt (gridEnergy v) * Real.sqrt (gridEnergy w) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => Real.sqrt (D v x))
      fun x => Real.sqrt (D w x)
    simp only [Real.sq_sqrt (hD0 _ _)] at this
    exact this
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (sq_nonneg P))
  have h3 := Real.sqrt_le_sqrt (meshCount_energy_le v)
  have h4 := Real.sqrt_le_sqrt (meshCount_energy_le w)
  refine (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  have hc : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, mul_mul_mul_comm, Real.mul_self_sqrt hc]

/-- Ellipticity of the kinetic term of (8.3) [disp:proxy:3]. -/
private lemma meshCount_kin_ge {N : ℕ} [NeZero N] {Y : Site N → ℝ} {S P : ℝ}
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
    exact add_le_add (mul_le_mul_of_nonneg_right (meshCount_weight hY hP _ _).1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (meshCount_weight hY hP _ _).1 (sq_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
  linarith [sobSq_one_le v]

/-- The potential term of (8.3) [disp:proxy:3] is bounded in `H^{3/4}`, by duality and
(8.10) [disp:proxy:10]. -/
private lemma meshCount_pot_le {A : ℝ} (hA : 1 ≤ A) : ∃ D : ℝ, 0 ≤ D ∧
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
  obtain ⟨hr, hr2, hri, hlog⟩ := meshCount_side hA H
  obtain ⟨hP1, hY, hPe, hS0, hS, hZ⟩ := meshCount_const (N * h) V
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
  have hv0 := meshCount_sob_nonneg (3 / 4) v
  have hw0 := meshCount_sob_nonneg (3 / 4) w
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
    Real.sqrt_le_sqrt (meshCount_sob_mono (by norm_num) F)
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
    rw [neg_zero, meshCount_sob_zero]
    exact Real.sqrt_le_iff.2 ⟨by positivity, meshCount_mass_sup hqle⟩
  set Z : Site N → ℂ := fun x => ((meshZ r V x : ℝ) : ℂ) with hZdef
  have hZ0 : Real.sqrt (sobSq (-(1 / 4)) Z) ≤ M :=
    (Real.sqrt_le_sqrt (meshCount_sob_mono (by norm_num) Z)).trans (hZ.trans hMP1)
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

/-! ### The form bounds -/

/-- The first bound of (8.12) [disp:proxy:12]. -/
theorem meshForm_abs_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N],
    IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ) (v w : Site N → ℂ),
      ‖meshForm h u V v w‖ ≤ meshBd C R u (meshP (N * h) V) *
        Real.sqrt (sobSq 1 v) * Real.sqrt (sobSq 1 w) := by
  obtain ⟨D, hD, hpot⟩ := meshCount_pot_le hA
  refine ⟨A ^ 2 * (4 * Real.pi ^ 2) + D + 8, by positivity, ?_⟩
  intro R h N _ H u V v w
  obtain ⟨hr, hr2, hri, -⟩ := meshCount_side hA H
  obtain ⟨hP1, hY, hPe, -⟩ := meshCount_const (N * h) V
  have hR : 1 ≤ R := by linarith [H.two_le]
  have h1 := hpot R h N H u V v w
  have h2 := meshCount_kin_le hY hPe v w
  set P := meshP (N * h) V
  set G := gaugeEnergy (massField (N * h) V) v w
  have hv := Real.sqrt_le_sqrt (meshCount_sob_mono (show (3 / 4 : ℝ) ≤ 1 by norm_num) v)
  have hw := Real.sqrt_le_sqrt (meshCount_sob_mono (show (3 / 4 : ℝ) ≤ 1 by norm_num) w)
  have hE := mul_le_mul hv hw (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  set E := Real.sqrt (sobSq 1 v) * Real.sqrt (sobSq 1 w)
  have hE0 : 0 ≤ E := by positivity
  have h3 : ‖(((N * h) ^ 2)⁻¹ : ℂ) * G‖ ≤ A ^ 2 * (P ^ 2 * (4 * Real.pi ^ 2 * E)) := by
    have e : (((N * h) ^ 2)⁻¹ : ℂ) = ((((N * h) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul hri h2 (norm_nonneg _) (by positivity)
  have hU1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have h4 : P ^ 2 ≤ R ^ 2 * (1 + |u|) * P ^ 8 := by
    calc P ^ 2 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hU1)
  have h5 : (A ^ 2 * (4 * Real.pi ^ 2) + D) * (R ^ 2 * (1 + |u|) ^ 1 * P ^ 8) ≤
      meshBd (A ^ 2 * (4 * Real.pi ^ 2) + D + 8) R u P :=
    meshCount_absorb (n := 8) (by positivity) (by linarith)
      (by push_cast; linarith [show 0 ≤ A ^ 2 * (4 * Real.pi ^ 2) by positivity])
      (by norm_num) (by norm_num) le_rfl hR hP1
  rw [pow_one] at h5
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 hE0)
  set Q := R ^ 2 * (1 + |u|) * P ^ 8
  have hQ : 0 ≤ Q := by positivity
  calc _ = ‖(((N * h) ^ 2)⁻¹ : ℂ) * G + (meshForm h u V v w - (((N * h) ^ 2)⁻¹ : ℂ) * G)‖ := by
        rw [add_sub_cancel]
    _ ≤ A ^ 2 * (P ^ 2 * (4 * Real.pi ^ 2 * E)) + D * Q * E :=
        (norm_add_le _ _).trans (add_le_add h3
          (h1.trans (mul_le_mul_of_nonneg_left hE (by positivity))))
    _ ≤ A ^ 2 * (Q * (4 * Real.pi ^ 2 * E)) + D * Q * E := by gcongr
    _ = _ := by ring

/-- Young's inequality for the interpolation in the proof of (8.12) [disp:proxy:12]. -/
private lemma meshCount_young {κ X s m : ℝ} (hκ : 0 < κ) (hX : 0 ≤ X) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    X * (s ^ (3 / 4 : ℝ) * m ^ (1 / 4 : ℝ)) ≤ κ / 2 * s + X ^ 4 * κ⁻¹ ^ 3 * m := by
  set t := 2 * κ / 3 with ht
  have ht0 : 0 < t := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (mul_nonneg ht0.le hs)
    (show 0 ≤ (X * t⁻¹ ^ (3 / 4 : ℝ)) ^ 4 * m by positivity) (by norm_num)
  have h4 : ∀ a : ℝ, 0 ≤ a → (a ^ 4) ^ (1 / 4 : ℝ) = a := by
    intro a ha
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hti : (t⁻¹ ^ (3 / 4 : ℝ)) ^ 4 = t⁻¹ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h1 : t ^ (3 / 4 : ℝ) * t⁻¹ ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.mul_rpow ht0.le (by positivity), mul_inv_cancel₀ ht0.ne', Real.one_rpow]
  rw [Real.mul_rpow ht0.le hs, Real.mul_rpow (by positivity) hm, h4 _ (by positivity), mul_pow,
    hti] at h
  have h2 : t⁻¹ ^ 3 = 27 / 8 * κ⁻¹ ^ 3 := by rw [ht]; field_simp; norm_num
  have h3 : 0 ≤ X ^ 4 * κ⁻¹ ^ 3 * m := by positivity
  calc _ = t ^ (3 / 4 : ℝ) * s ^ (3 / 4 : ℝ) * (X * t⁻¹ ^ (3 / 4 : ℝ) * m ^ (1 / 4 : ℝ)) := by
        linear_combination (-(X * s ^ (3 / 4 : ℝ) * m ^ (1 / 4 : ℝ))) * h1
    _ ≤ _ := h
    _ ≤ _ := by rw [h2, ht]; linarith

/-- The second bound of (8.12) [disp:proxy:12]. -/
theorem meshForm_lower {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N],
    IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ) (v : Site N → ℂ),
      (meshBd C R u (meshP (N * h) V))⁻¹ * sobSq 1 v -
          meshBd C R u (meshP (N * h) V) * gridMass v ≤ (meshForm h u V v v).re := by
  obtain ⟨D, hD, hpot⟩ := meshCount_pot_le hA
  refine ⟨2 * A ^ 2 + D ^ 4 * A ^ 6 + 38, by positivity, ?_⟩
  intro R h N _ H u V v
  obtain ⟨hr, hr2, hri, -⟩ := meshCount_side hA H
  obtain ⟨hP1, hY, hPe, -⟩ := meshCount_const (N * h) V
  have hR : 1 ≤ R := by linarith [H.two_le]
  have h1 := hpot R h N H u V v v
  have h2 := meshCount_kin_ge hY hPe v
  set P := meshP (N * h) V
  set G := gaugeEnergy (massField (N * h) V) v v
  set C := 2 * A ^ 2 + D ^ 4 * A ^ 6 + 38 with hC
  set B := meshBd C R u P
  set X := D * (R ^ 2 * (1 + |u|) * P ^ 8) with hX
  have hU0 : 0 ≤ 1 + |u| := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hs := meshCount_sob_nonneg 1 v
  have hm := meshCount_mass_nonneg v
  have hs34 := meshCount_sob_nonneg (3 / 4) v
  rw [Real.mul_self_sqrt hs34] at h1
  set κ := ((N * h) ^ 2)⁻¹ * (P ^ 2)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκi : κ⁻¹ ≤ A ^ 2 * R ^ 2 * P ^ 2 := by
    rw [hκ, mul_inv, inv_inv, inv_inv]
    exact mul_le_mul_of_nonneg_right hr2 (by positivity)
  have hκA : κ ≤ A ^ 2 := by
    calc κ ≤ A ^ 2 * 1 := mul_le_mul hri (inv_le_one_of_one_le₀ (one_le_pow₀ hP1))
          (by positivity) (by positivity)
      _ = _ := mul_one _
  -- the two rows
  have hB1 : 2 * κ⁻¹ ≤ B := by
    have h3 : 2 * A ^ 2 * (R ^ 2 * (1 + |u|) ^ 0 * P ^ 2) ≤ B :=
      meshCount_absorb (n := 38) (by positivity)
        (by linarith [show 0 ≤ D ^ 4 * A ^ 6 by positivity])
        (by push_cast; linarith [show 0 ≤ 2 * A ^ 2 + D ^ 4 * A ^ 6 by positivity])
        (by norm_num) (by norm_num) (by norm_num) hR hP1
    refine le_trans ?_ h3
    rw [pow_zero, mul_one]
    linarith
  have hB2 : κ + X ^ 4 * κ⁻¹ ^ 3 ≤ B := by
    have h3 : (A ^ 2 + D ^ 4 * A ^ 6) * (R ^ 14 * (1 + |u|) ^ 4 * P ^ 38) ≤ B :=
      meshCount_absorb (n := 38) (by positivity) (by linarith [sq_nonneg A])
        (by push_cast; linarith [show 0 ≤ 2 * A ^ 2 + D ^ 4 * A ^ 6 by positivity])
        (by norm_num) (by norm_num) le_rfl hR hP1
    refine le_trans ?_ h3
    have h4 : 1 ≤ R ^ 14 * (1 + |u|) ^ 4 * P ^ 38 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR)
        (one_le_pow₀ (by linarith [abs_nonneg u]))) (one_le_pow₀ hP1)
    have h5 : X ^ 4 * κ⁻¹ ^ 3 ≤ X ^ 4 * (A ^ 2 * R ^ 2 * P ^ 2) ^ 3 := by gcongr
    have h6 : X ^ 4 * (A ^ 2 * R ^ 2 * P ^ 2) ^ 3 =
        D ^ 4 * A ^ 6 * (R ^ 14 * (1 + |u|) ^ 4 * P ^ 38) := by rw [hX]; ring
    have h7 := le_mul_of_one_le_right (sq_nonneg A) h4
    rw [add_mul]
    linarith
  have hBi : B⁻¹ ≤ κ / 2 := by
    have := inv_anti₀ (by positivity) hB1
    rwa [mul_inv, inv_inv, inv_mul_eq_div] at this
  -- the form
  have h3 : κ * (sobSq 1 v - gridMass v) - X * sobSq (3 / 4) v ≤ (meshForm h u V v v).re := by
    have e : (((N * h) ^ 2)⁻¹ : ℂ) = ((((N * h) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e] at h1
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    rw [Complex.sub_re, Complex.re_ofReal_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((N * h) ^ 2)⁻¹ by positivity)
    rw [← mul_assoc] at h5
    linarith
  have h4 : X * sobSq (3 / 4) v ≤ κ / 2 * sobSq 1 v + X ^ 4 * κ⁻¹ ^ 3 * gridMass v := by
    have h5 := sobSq_interpolation v
    rw [meshCount_sob_zero] at h5
    exact (mul_le_mul_of_nonneg_left h5 hX0).trans (meshCount_young hκ0 hX0 hs hm)
  have h5 := mul_le_mul_of_nonneg_right hBi hs
  have h6 := mul_le_mul_of_nonneg_right hB2 hm
  linarith

/-- The second bound of (8.12) [disp:proxy:12] with a constant at least one. -/
private lemma meshCount_lower {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N],
    IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ) (v : Site N → ℂ),
      1 ≤ meshBd C R u (meshP (N * h) V) ∧
      (meshBd C R u (meshP (N * h) V))⁻¹ * sobSq 1 v -
          meshBd C R u (meshP (N * h) V) * gridMass v ≤ (meshForm h u V v v).re := by
  obtain ⟨C, hC, hlow⟩ := meshForm_lower hA
  refine ⟨max C 1, le_max_right _ _, fun R h N _ H u V v => ?_⟩
  have hP1 := (meshCount_const (N * h) V).1
  have hR : 1 ≤ R := by linarith [H.two_le]
  set P := meshP (N * h) V
  have h1 : meshBd C R u P ≤ meshBd (max C 1) R u P :=
    meshCount_mono hC.le (le_max_left _ _) hR hP1 le_rfl
  have hb : 1 ≤ R * (1 + |u|) * P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hR (by linarith [abs_nonneg u])) hP1
  have h0 : 0 < meshBd C R u P := mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  constructor
  · exact one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_rpow hb (zero_le_one.trans (le_max_right _ _)))
  · have h2 := mul_le_mul_of_nonneg_right (inv_anti₀ h0 h1) (meshCount_sob_nonneg 1 v)
    have h3 := mul_le_mul_of_nonneg_right h1 (meshCount_mass_nonneg v)
    linarith [hlow R h N H u V v]

/-! ### The count -/

/-- The number of frequencies of bounded length, for the count of (8.12) [disp:proxy:12]. -/
private lemma meshCount_low_card {N : ℕ} [NeZero N] {L : ℝ} (hL : 1 ≤ L) :
    ((Finset.univ.filter fun k : Site N => 1 + freqSq k ≤ L).card : ℝ) ≤ 9 * L := by
  set n := ⌊Real.sqrt L⌋₊ with hn
  have hL0 : 0 ≤ L := by linarith
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_sqrt.2 hL)
  have hn2 : (n : ℝ) ^ 2 ≤ L := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.floor_le (Real.sqrt_nonneg L)) 2
    rwa [Real.sq_sqrt hL0] at this
  have hbox : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ L → z ∈ Finset.Icc (-(n : ℤ)) n := by
    intro z hz
    have h1 : z.natAbs ≤ n := by
      refine Nat.le_floor (Real.le_sqrt_of_sq_le ?_)
      rwa [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [Finset.mem_Icc]
    omega
  have h1 : (Finset.univ.filter fun k : Site N => 1 + freqSq k ≤ L).card ≤
      (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).card := by
    refine Finset.card_le_card_of_injOn (fun k => (k.1.valMinAbs, k.2.valMinAbs)) ?_ ?_
    · intro k hk
      have hk' : 1 + freqSq k ≤ L := by simpa using hk
      unfold freqSq at hk'
      have h3 := sq_nonneg (k.1.valMinAbs : ℝ)
      have h4 := sq_nonneg (k.2.valMinAbs : ℝ)
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hbox _ (by linarith), hbox _ (by linarith)⟩)
    · intro k _ l _ hkl
      have h3 := Prod.ext_iff.1 hkl
      exact Prod.ext (ZMod.injective_valMinAbs h3.1) (ZMod.injective_valMinAbs h3.2)
  have h2 : (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).card =
      (2 * n + 1) * (2 * n + 1) := by
    rw [Finset.card_product, Int.card_Icc]
    congr 1 <;> omega
  rw [h2] at h1
  have h3 : ((Finset.univ.filter fun k : Site N => 1 + freqSq k ≤ L).card : ℝ) ≤
      (2 * n + 1) * (2 * n + 1) := by exact_mod_cast h1
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  nlinarith

/-- The form of `K` on the span of the eigenvectors with eigenvalue at most `T`, for the count of
(8.12) [disp:proxy:12]. -/
private lemma meshCount_span {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (T : ℝ) (c : {j // hK.eigenvalues j ≤ T} → ℂ)
    (u : EuclideanSpace ℂ n) (hu : u = ∑ j, c j • hK.eigenvectorBasis j.val) :
    (∑ p, star (u p) * K.mulVec u p).re ≤ T * ∑ p, ‖u p‖ ^ 2 := by
  have he : Orthonormal ℂ fun j : {j // hK.eigenvalues j ≤ T} => hK.eigenvectorBasis j.val :=
    hK.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective
  set z : EuclideanSpace ℂ n :=
    ∑ j, ((hK.eigenvalues j.val : ℂ) * c j) • hK.eigenvectorBasis j.val with hz
  have hKu : K.mulVec u = z := by
    rw [hu, hz]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun j _ => funext fun x => ?_
    rw [hK.mulVec_eigenvectorBasis]
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have huz : ∑ p, star (u p) * z p = inner ℂ u z := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hnorm : ‖u‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hu, he.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  rw [hKu, huz, ← EuclideanSpace.norm_sq_eq, hnorm, hu, hz, he.inner_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right j.property (sq_nonneg _)

/-- The pull-back `v = e^{-Y} ψ` of §8.2 [ss:proxy:2]: the form of `v`, and the comparison of the
moduli. -/
private lemma meshCount_pull {N : ℕ} [NeZero N] (h u : ℝ) (V : Site N → ℝ) (ψ : Site N → ℂ) :
    ∃ v : Site N → ℂ, v = (fun x => ((Real.exp (-massField (N * h) V x) : ℝ) : ℂ) * ψ x) ∧
      meshForm h u V v v =
        ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (ψ x) * (meshK h u V).mulVec ψ x ∧
      (∀ x, ‖ψ x‖ ≤ meshP (N * h) V * ‖v x‖) ∧ ∀ x, ‖v x‖ ≤ meshP (N * h) V * ‖ψ x‖ := by
  obtain ⟨-, hY, hPe, -⟩ := meshCount_const (N * h) V
  set Y := massField (N * h) V
  set v : Site N → ℂ := fun x => ((Real.exp (-Y x) : ℝ) : ℂ) * ψ x with hv
  have hψ : ∀ x, ((Real.exp (Y x) : ℝ) : ℂ) * v x = ψ x := by
    intro x
    rw [hv, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hle : ∀ t : ℝ, |t| ≤ gridSup Y → Real.exp t ≤ meshP (N * h) V := fun t ht =>
    (Real.exp_le_exp.2 (le_of_abs_le ht)).trans hPe
  refine ⟨v, rfl, ?_, fun x => ?_, fun x => ?_⟩
  · unfold meshForm
    simp only [hψ, Y]
  · rw [← hψ x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hle _ (hY x)) (norm_nonneg _)
  · rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hle _ (by rw [abs_neg]; exact hY x)) (norm_nonneg _)

/-- A function without frequencies of length at most `L`, in the count of
(8.12) [disp:proxy:12]. -/
private lemma meshCount_high {N : ℕ} [NeZero N] {L : ℝ} {v : Site N → ℂ}
    (h : ∀ k, 1 + freqSq k ≤ L → gridHat v k = 0) : L * gridMass v ≤ sobSq 1 v := by
  rw [← gridHat_parseval, sobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.rpow_one]
  by_cases hk : 1 + freqSq k ≤ L
  · rw [h k hk]
    simp
  · exact mul_le_mul_of_nonneg_right (not_le.1 hk).le (sq_nonneg _)

/-- The count of (8.12) [disp:proxy:12] from a lower bound of the form. -/
private lemma meshCount_count {N : ℕ} [NeZero N] {h u B : ℝ} {V : Site N → ℝ} (hB : 1 ≤ B)
    (hlow : ∀ v : Site N → ℂ, B⁻¹ * sobSq 1 v - B * gridMass v ≤ (meshForm h u V v v).re)
    {T : ℝ} (hT : 0 ≤ T) :
    (specCount (meshK_isHermitian h u V) T : ℝ) ≤
      18 * (B ^ 2 * meshP (N * h) V ^ 2) * (1 + T) := by
  set hK := meshK_isHermitian h u V
  have hP1 := (meshCount_const (N * h) V).1
  set P := meshP (N * h) V with hP
  set L := B ^ 2 * P ^ 2 * (1 + T) with hL
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hP1)) (by linarith)
  set J := {j : Site N // hK.eigenvalues j ≤ T}
  set Φ : (J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Site N) :=
    Fintype.linearCombination ℂ fun j : J => hK.eigenvectorBasis j.val with hΦ
  set Ψ : (J → ℂ) →ₗ[ℂ] ({k : Site N // 1 + freqSq k ≤ 2 * L} → ℂ) :=
    LinearMap.pi fun k => ∑ x, (((N : ℂ) ^ 2)⁻¹ * star (Anderson2D.Fourier.phase N k.val x) *
      ((Real.exp (-massField (N * h) V x) : ℝ) : ℂ)) •
        (LinearMap.proj x ∘ₗ (WithLp.linearEquiv 2 ℂ (Site N → ℂ)).toLinearMap ∘ₗ Φ) with hΨ
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun c hc => ?_
    set ψ : EuclideanSpace ℂ (Site N) := Φ c with hψ
    have hψ' : ψ = ∑ j, c j • hK.eigenvectorBasis j.val := Fintype.linearCombination_apply ..
    obtain ⟨v, hvdef, hform, h1, h2⟩ := meshCount_pull h u V ψ
    have hhat : ∀ k, 1 + freqSq k ≤ 2 * L → gridHat v k = 0 := by
      intro k hk
      have h3 : Ψ c ⟨k, hk⟩ = 0 := congrFun hc ⟨k, hk⟩
      rw [hΨ, LinearMap.pi_apply, LinearMap.sum_apply] at h3
      rw [gridHat, hvdef, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h3
      rw [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc]
      rfl
    have hm := meshCount_mass_nonneg v
    have h3 := meshCount_high hhat
    have h4 : (meshForm h u V v v).re ≤ T * P ^ 2 * gridMass v := by
      have h5 := meshCount_span hK T c ψ hψ'
      have h6 := meshCount_mass_le h1
      have e : (((N : ℂ) ^ 2)⁻¹) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hform, e, Complex.re_ofReal_mul]
      calc _ ≤ ((N : ℝ) ^ 2)⁻¹ * (T * ∑ p, ‖ψ p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = T * gridMass ψ := by rw [gridMass]; ring
        _ ≤ T * (P ^ 2 * gridMass v) := mul_le_mul_of_nonneg_left h6 hT
        _ = _ := by ring
    have h5 : sobSq 1 v ≤ L * gridMass v := by
      have h6 : B⁻¹ * sobSq 1 v ≤ (B + T * P ^ 2) * gridMass v := by linarith [hlow v]
      rw [inv_mul_le_iff₀ (by linarith)] at h6
      refine h6.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hm
      have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
      have h7 : B ^ 2 * 1 ≤ B ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_left hP2 (sq_nonneg _)
      have h8 : B * (T * P ^ 2) ≤ B ^ 2 * (T * P ^ 2) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by norm_num)) (by positivity)
      rw [hL]
      linarith
    have hv0 : gridMass v = 0 := by
      have h6 : L * gridMass v ≤ 0 := by linarith
      have h7 := le_mul_of_one_le_left hm hL1
      linarith
    have hψ0 : ψ = 0 := by
      have hN : (0 : ℝ) < ((N : ℝ) ^ 2)⁻¹ := by
        have : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
        positivity
      have h6 : gridMass ψ = 0 := by
        refine le_antisymm ?_ (meshCount_mass_nonneg _)
        have := meshCount_mass_le h1
        rwa [hv0, mul_zero] at this
      have h7 := (mul_eq_zero.1 h6).resolve_left hN.ne'
      refine PiLp.ext fun x => ?_
      have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖ψ x‖).1 h7 x
        (Finset.mem_univ x)
      simpa using h8
    have he : LinearIndependent ℂ fun j : J => hK.eigenvectorBasis j.val :=
      (hK.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective).linearIndependent
    funext j
    exact Fintype.linearIndependent_iff.1 he c (hψ'.symm.trans hψ0) j
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype, Fintype.card_subtype] at hdim
  have h1 : (specCount hK T : ℝ) ≤
      (Finset.univ.filter fun k : Site N => 1 + freqSq k ≤ 2 * L).card := by exact_mod_cast hdim
  refine h1.trans ((meshCount_low_card (by linarith)).trans_eq ?_)
  rw [hL]
  ring

/-- The lower end of the spectrum from a lower bound of the form, (8.12) [disp:proxy:12]. -/
private lemma meshCount_eigen_ge {N : ℕ} [NeZero N] {h u B : ℝ} {V : Site N → ℝ} (hB : 1 ≤ B)
    (hlow : ∀ v : Site N → ℂ, B⁻¹ * sobSq 1 v - B * gridMass v ≤ (meshForm h u V v v).re)
    (i : Site N) :
    -(B * meshP (N * h) V ^ 2) ≤ (meshK_isHermitian h u V).eigenvalues i := by
  set hK := meshK_isHermitian h u V
  set ψ : Site N → ℂ := ⇑(hK.eigenvectorBasis i) with hψ
  obtain ⟨v, -, hform, h1, h2⟩ := meshCount_pull h u V ψ
  set P := meshP (N * h) V with hP
  have hN : (0 : ℝ) < ((N : ℝ) ^ 2)⁻¹ := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    positivity
  have hψ1 : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
    rw [hψ, ← EuclideanSpace.norm_sq_eq, hK.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hψm : 0 < gridMass ψ := by
    rw [gridMass, hψ1, mul_one]
    exact hN
  have hre : (meshForm h u V v v).re = hK.eigenvalues i * gridMass ψ := by
    have h3 : ∀ x, star (ψ x) * (meshK h u V).mulVec ψ x =
        ((hK.eigenvalues i * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [hψ, hK.mulVec_eigenvectorBasis, Pi.smul_apply, Complex.real_smul, mul_left_comm,
        Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have e : (((N : ℂ) ^ 2)⁻¹) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hform, Finset.sum_congr rfl fun x _ => h3 x, ← Complex.ofReal_sum, e,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← Finset.mul_sum, gridMass]
    ring
  have h3 := hlow v
  rw [hre] at h3
  have h4 : 0 ≤ B⁻¹ * sobSq 1 v :=
    mul_nonneg (inv_nonneg.2 (by linarith)) (meshCount_sob_nonneg 1 v)
  have h5 := mul_le_mul_of_nonneg_left (meshCount_mass_le h2) (show 0 ≤ B by linarith)
  refine le_of_mul_le_mul_right ?_ hψm
  linarith

/-- A change of `u` is a shift of `K_N`, §8.1 [ss:proxy:1]. -/
private lemma meshCount_shift {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (u t : ℝ)
    (V : Site N → ℝ) : meshK h (u + t) V = meshK h u V + ((-t : ℝ) : ℂ) • 1 := by
  rw [(meshK_eq hh (u + t) V).1, (meshK_eq hh u V).1, add_assoc, ← add_smul]
  congr 2
  push_cast
  ring

/-- The weight of §4.1 [ext:3.1] for the whole mesh: the count of (8.12) [disp:proxy:12] and the
lower end of the spectrum, linear in `1 + |u|`. -/
theorem meshK_weight_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N],
    IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ),
      opWeight (meshK_isHermitian h u V) ≤ (1 + |u|) * meshBd C R 0 (meshP (N * h) V) := by
  obtain ⟨C, hC, hlow⟩ := meshCount_lower hA
  refine ⟨20 * C ^ 2 + (2 * C + 2), by positivity, ?_⟩
  intro R h N _ H u V
  have hP1 := (meshCount_const (N * h) V).1
  have hR : 1 ≤ R := by linarith [H.two_le]
  have hB := (hlow R h N H 0 V 0).1
  have hl := fun v => (hlow R h N H 0 V v).2
  have hc := fun T (hT : 0 ≤ T) => meshCount_count hB hl hT
  have he := fun i => meshCount_eigen_ge hB hl i
  set P := meshP (N * h) V
  set B := meshBd C R 0 P with hBdef
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB (by norm_num)
  have h0 : opWeight (meshK_isHermitian h 0 V) ≤ 20 * (B ^ 2 * P ^ 2) := by
    have h1 := (opWeight_spec (meshK_isHermitian h 0 V)).2.2.2 (18 * (B ^ 2 * P ^ 2)) (B * P ^ 2)
      (by positivity) hc he
    have h2 : B * P ^ 2 ≤ B ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right hB2 (by positivity)
    have h3 : 1 ≤ B ^ 2 * P ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hP2
    linarith
  have h1 : 20 * (B ^ 2 * P ^ 2) ≤ meshBd (20 * C ^ 2 + (2 * C + 2)) R 0 P := by
    have hb : 1 ≤ R * (1 + |0|) * P := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hR (by simp)) hP1
    have hPb : P ≤ R * (1 + |0|) * P :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hR (by simp))
    unfold meshBd at hBdef ⊢
    set b := R * (1 + |0|) * P
    have hb0 : 0 < b := by linarith
    have e : b ^ (2 * C + 2) = (b ^ C) ^ 2 * b ^ 2 := by
      rw [Real.rpow_add hb0, mul_comm 2 C, Real.rpow_mul hb0.le, Real.rpow_two, Real.rpow_two]
    calc 20 * (B ^ 2 * P ^ 2) ≤ 20 * (B ^ 2 * b ^ 2) := by gcongr
      _ = 20 * C ^ 2 * b ^ (2 * C + 2) := by rw [e, hBdef]; ring
      _ ≤ _ := by
        refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hb ?_)
          (Real.rpow_nonneg hb0.le _) (by positivity)
        linarith [sq_nonneg C]
  have hs := opWeight_shift_le (meshK_isHermitian h 0 V) (meshK_isHermitian h u V)
    (t := -u) (by rw [← meshCount_shift H.pos 0 u V, zero_add])
  rw [abs_neg] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (h0.trans h1) (by positivity))

/-- The count of (8.12) [disp:proxy:12]. -/
theorem meshK_count_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N],
    IsMesh A R h N → ∀ (u : ℝ) (V : Site N → ℝ) (T : ℝ), 0 ≤ T →
      (specCount (meshK_isHermitian h u V) T : ℝ) ≤
        meshBd C R u (meshP (N * h) V) * (1 + T) := by
  obtain ⟨C, hC, hw⟩ := meshK_weight_le hA
  refine ⟨max C 1, by positivity, ?_⟩
  intro R h N _ H u V T hT
  have hP1 := (meshCount_const (N * h) V).1
  have hR : 1 ≤ R := by linarith [H.two_le]
  refine ((opWeight_spec (meshK_isHermitian h u V)).2.1 T hT).trans
    (mul_le_mul_of_nonneg_right ((hw R h N H u V).trans ?_) (by linarith))
  set P := meshP (N * h) V
  have hU : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have h1 := meshCount_mono (u := 0) (u' := 0) hC.le (le_max_left C 1) hR hP1 le_rfl
  refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
  unfold meshBd
  have e : R * (1 + |u|) * P = (1 + |u|) * (R * (1 + |0|) * P) := by
    rw [abs_zero, add_zero]
    ring
  have hb : 0 ≤ R * (1 + |0|) * P := by positivity
  rw [e, Real.mul_rpow (by linarith) hb, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith)
  exact Real.self_le_rpow_of_one_le hU hC1

/-- The fourth norm of an eigenvector from (8.12) [disp:proxy:12], in the normalization of `m_N`,
as it is used in §69 [limit]. -/
theorem meshK_eigen_four_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ (u v : ℝ) (V : Site N → ℝ) (ψ : Site N → ℂ),
      (meshK h u V).mulVec ψ = (fun x => (v : ℂ) * ψ x) →
        ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖ψ x‖ ^ 4 ≤
          meshBd C R (|u| + |v|) (meshP (N * h) V) * gridMass ψ ^ 2 := by
  obtain ⟨C, hC, hlow⟩ := meshCount_lower hA
  obtain ⟨C₄, hC₄, hfour⟩ := gridFour_le
  refine ⟨C₄ * C ^ 4 + (4 * C + 8), by positivity, ?_⟩
  intro R h N _ H u v V ψ hψ
  have hP1 := (meshCount_const (N * h) V).1
  have hR : 1 ≤ R := by linarith [H.two_le]
  obtain ⟨φ, -, hform, h1, h2⟩ := meshCount_pull h (u + v) V ψ
  obtain ⟨hB1, hl⟩ := hlow R h N H (u + v) V φ
  have h4 := hfour N φ
  have hm1 := meshCount_mass_le h2
  set P := meshP (N * h) V
  have hker : ∀ x, (meshK h (u + v) V).mulVec ψ x = 0 := by
    intro x
    rw [meshCount_shift H.pos, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hψ]
    simp
  have hre : (meshForm h (u + v) V φ φ).re = 0 := by
    rw [hform]
    simp [hker]
  rw [hre] at hl
  have hmono : meshBd C R (u + v) P ≤ meshBd C R (|u| + |v|) P :=
    meshCount_mono (by linarith) le_rfl hR hP1
      ((abs_add_le u v).trans_eq (abs_of_nonneg (by positivity)).symm)
  set B₁ := meshBd C R (u + v) P
  set B := meshBd C R (|u| + |v|) P with hB
  have hmφ := meshCount_mass_nonneg φ
  have hmψ := meshCount_mass_nonneg ψ
  have h5 : sobSq 1 φ ≤ B ^ 2 * gridMass φ := by
    have h6 : B₁⁻¹ * sobSq 1 φ ≤ B₁ * gridMass φ := by linarith
    rw [inv_mul_le_iff₀ (by linarith), ← mul_assoc, ← sq] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hmono 2) hmφ)
  have h6 : sobSq (3 / 4) φ ≤ B ^ 2 * (P ^ 2 * gridMass ψ) :=
    (meshCount_sob_mono (by norm_num) φ).trans
      (h5.trans (mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)))
  have h7 : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖ψ x‖ ^ 4 ≤ P ^ 4 * (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖φ x‖ ^ 4) := by
    rw [mul_left_comm, Finset.mul_sum _ _ (P ^ 4)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h1 x) 4
  have hrow : C₄ * (B ^ 4 * P ^ 8) ≤ meshBd (C₄ * C ^ 4 + (4 * C + 8)) R (|u| + |v|) P := by
    have hU : 1 ≤ 1 + |(|u| + |v|)| := by linarith [abs_nonneg (|u| + |v|)]
    have hb : 1 ≤ R * (1 + |(|u| + |v|)|) * P := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hR hU) hP1
    have hPb : P ≤ R * (1 + |(|u| + |v|)|) * P :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hR hU)
    unfold meshBd at hB ⊢
    set b := R * (1 + |(|u| + |v|)|) * P
    have hb0 : 0 < b := by linarith
    have e : b ^ (4 * C + 8) = (b ^ C) ^ 4 * b ^ 8 := by
      rw [Real.rpow_add hb0, mul_comm 4 C, Real.rpow_mul hb0.le]
      norm_cast
    calc C₄ * (B ^ 4 * P ^ 8) ≤ C₄ * (B ^ 4 * b ^ 8) := by gcongr
      _ = C₄ * C ^ 4 * b ^ (4 * C + 8) := by rw [e, hB]; ring
      _ ≤ _ := by
        have h8 : 0 ≤ C₄ * C ^ 4 := by positivity
        exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hb (by linarith))
          (Real.rpow_nonneg hb0.le _) (by positivity)
  calc _ ≤ P ^ 4 * (C₄ * (B ^ 2 * (P ^ 2 * gridMass ψ)) ^ 2) := by
        refine h7.trans (mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity))
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (meshCount_sob_nonneg _ _) h6 2) hC₄.le
    _ = C₄ * (B ^ 4 * P ^ 8) * gridMass ψ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrow (sq_nonneg _)

end AndersonEdge
