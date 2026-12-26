module

public import AndersonEdge.MainDefs
public import Anderson2D.Fourier.Torus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The periodic grid of §3.1

The operator `L_N = N²(4 - A)`, the Fourier coefficients for the probability measure `m_N`, the
Sobolev and Hölder norms of §3.2 [ext:2.2], the field `X = (1 + L_N)⁻¹ ξ` with `ξ = N V`, its
quadratic form `Q` and the counterterm `c_N` of (3.4) [gauge:counter].
-/

@[expose] public section

open Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- Periodic distance divided by `N`, §3.2 [ext:2.2]. -/
def gridDist (x y : Site N) : ℝ := (torusDist x y : ℝ) / N

/-- The Hölder seminorm of exponent `α` on the grid, §3.2 [ext:2.2]. -/
def holderSemi {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : Site N → E) : ℝ :=
  ⨆ p : Site N × Site N, ‖f p.1 - f p.2‖ / gridDist p.1 p.2 ^ α

/-- The Hölder norm on the grid: the supremum plus the seminorm, §3.2 [ext:2.2]. -/
def holderNorm {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : Site N → E) : ℝ :=
  (⨆ x, ‖f x‖) + holderSemi α f

/-- `|k|²` for the representative of least absolute coordinate values, §3.1 [ext:2.1]. -/
def freqSq (k : Site N) : ℝ := (k.1.valMinAbs : ℝ) ^ 2 + (k.2.valMinAbs : ℝ) ^ 2

/-- The symbol `ρ(k) = 4N² Σ_j sin²(π k_j / N)` of `L_N`, §3.1 [ext:2.1]. -/
def gridSymbol (k : Site N) : ℝ :=
  4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * k.1.val / N) ^ 2 + Real.sin (Real.pi * k.2.val / N) ^ 2)

/-- The Fourier coefficient `∫ conj(e_k) f dm_N`, §3.1 [ext:2.1]. -/
def gridHat (f : Site N → ℂ) (k : Site N) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N k x) * f x

/-- The squared `H^α` norm with weight `⟨k⟩^{2α}`, `⟨k⟩² = 1 + |k|²`, §3.2 [ext:2.2]. -/
def sobSq (α : ℝ) (f : Site N → ℂ) : ℝ := ∑ k, (1 + freqSq k) ^ α * ‖gridHat f k‖ ^ 2

/-- The squared `L²(m_N)` norm. -/
def gridMass (f : Site N → ℂ) : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖f x‖ ^ 2

/-- The kinetic energy; each unoriented edge is counted once. -/
def gridEnergy (f : Site N → ℂ) : ℝ :=
  ∑ x, (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2)

/-- The sum of `F x y` over the four neighbours `y` of `x`. -/
def nbrSum {E : Type*} [AddCommMonoid E] (F : Site N → Site N → E) (x : Site N) : E :=
  F x (x + (1, 0)) + F x (x - (1, 0)) + F x (x + (0, 1)) + F x (x - (0, 1))

/-- `L_N f = N²(4 - A) f`, §3.1 [ext:2.1]. -/
def gridLap {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Site N → E) (x : Site N) : E :=
  ((N : ℝ) ^ 2) • nbrSum (fun a b => f a - f b) x

/-- `Q[Y]_x = ½ Σ_{y∼x} N² (Y_y - Y_x)²`, (3.4) [gauge:counter]. -/
def gridQuad (Y : Site N → ℝ) (x : Site N) : ℝ :=
  (N : ℝ) ^ 2 / 2 * nbrSum (fun a b => (Y b - Y a) ^ 2) x

/-- The Taylor remainder `𝓡_x` of (3.6) [gauge:identity]. -/
def gridRem (Y : Site N → ℝ) (x : Site N) : ℝ :=
  (N : ℝ) ^ 2 * nbrSum
    (fun a b => Real.exp (Y b - Y a) - 1 - (Y b - Y a) - (Y b - Y a) ^ 2 / 2) x

/-- The real field with multiplier `a` on the noise `ξ = N V`. -/
def gridMult (a : Site N → ℂ) (V : Site N → ℝ) (x : Site N) : ℝ :=
  (∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x).re

/-- `X = (1 + L_N)⁻¹ ξ`, §3.1 [ext:2.1]. -/
def gridField (V : Site N → ℝ) (x : Site N) : ℝ :=
  gridMult (fun k => ((1 + gridSymbol k : ℝ) : ℂ)⁻¹) V x

variable (N) in
/-- `c_N = Σ_k ρ(k) / (1 + ρ(k))²`, (3.4) [gauge:counter]. -/
def gridCounter : ℝ := ∑ k : Site N, gridSymbol k / (1 + gridSymbol k) ^ 2

/-- The character is symmetric in the frequency and the site. -/
private lemma gridPhase_comm (k x : Site N) : phase N k x = phase N x k := by
  simp only [phase, mul_comm]

/-- The character is multiplicative in the site. -/
private lemma gridPhase_add (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site. -/
private lemma gridPhase_star (k x : Site N) : star (phase N k x) = phase N k (-x) := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

/-- Fourier inversion on the grid. -/
theorem gridHat_inversion (f : Site N → ℂ) (x : Site N) :
    ∑ k, gridHat f k * phase N k x = f x := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have horth : ∀ y : Site N, ∑ k, star (phase N k y) * phase N k x =
      if y = x then (N : ℂ) ^ 2 else 0 := by
    intro y
    have h : ∀ k : Site N, star (phase N k y) * phase N k x = phase N (x - y) k := by
      intro k
      rw [gridPhase_star, ← gridPhase_add, neg_add_eq_sub, gridPhase_comm]
    have hsum := phase_sum (L := N) (x - y)
    rw [Finset.sum_congr rfl fun k _ => h k, hsum]
    simp only [sub_eq_zero, eq_comm]
  have h1 : ∀ k : Site N, gridHat f k * phase N k x =
      ((N : ℂ) ^ 2)⁻¹ * ∑ y, f y * (star (phase N k y) * phase N k x) := by
    intro k
    rw [gridHat, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [mul_comm (f x), inv_mul_cancel_left₀ hN]

/-- Parseval on the grid, for the measure `m_N`. -/
theorem gridHat_parseval (f : Site N → ℂ) :
    ∑ k, ‖gridHat f k‖ ^ 2 = gridMass f := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := sum_norm_sq_fourier (L := N) (gridHat f) 0
  have hinv : ∀ b : Site N, ∑ k, phase N k (0 - b) * gridHat f k = f (-b) := by
    intro b
    rw [zero_sub, ← gridHat_inversion f (-b)]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hneg : ∑ b : Site N, ‖f (-b)‖ ^ 2 = ∑ x : Site N, ‖f x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.neg (Site N)) fun x => ‖f x‖ ^ 2
  have hl : ∑ b : Site N, ‖((N : ℂ) ^ 2)⁻¹ * ∑ k, phase N k (0 - b) * gridHat f k‖ ^ 2 =
      (((N : ℝ) ^ 2)⁻¹) ^ 2 * ∑ x : Site N, ‖f x‖ ^ 2 := by
    have hterm : ∀ b : Site N, ‖((N : ℂ) ^ 2)⁻¹ * ∑ k, phase N k (0 - b) * gridHat f k‖ ^ 2 =
        (((N : ℝ) ^ 2)⁻¹) ^ 2 * ‖f (-b)‖ ^ 2 := by
      intro b
      rw [hinv, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
    rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum, hneg]
  have h' := hl.symm.trans h
  rw [pow_two (((N : ℝ) ^ 2)⁻¹), mul_assoc] at h'
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hN)) h').symm

/-- The bounds of `ρ(k) ≍ |k|²` of §3.1 [ext:2.1] in one coordinate. -/
private lemma gridSymbol_coord_bounds (j : ZMod N) :
    16 * (j.valMinAbs : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 * Real.sin (Real.pi * j.val / N) ^ 2 ∧
      4 * (N : ℝ) ^ 2 * Real.sin (Real.pi * j.val / N) ^ 2 ≤
        4 * Real.pi ^ 2 * (j.valMinAbs : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have hsin : Real.sin (Real.pi * j.val / N) ^ 2 =
      Real.sin (Real.pi * |(j.valMinAbs : ℝ)| / N) ^ 2 := by
    have h1 : Real.sin (Real.pi * j.val / N) ^ 2 =
        Real.sin (Real.pi * (j.valMinAbs : ℝ) / N) ^ 2 := by
      rw [ZMod.valMinAbs_def_pos]
      split_ifs
      · simp
      · have : Real.pi * (((j.val : ℤ) - (N : ℤ) : ℤ) : ℝ) / N =
            Real.pi * j.val / N - Real.pi := by
          push_cast
          field_simp
        rw [this, Real.sin_sub_pi, neg_sq]
    rw [h1]
    rcases abs_choice (j.valMinAbs : ℝ) with h | h
    · rw [h]
    · rw [h, mul_neg, neg_div, Real.sin_neg, neg_sq]
  have hhalf : |(j.valMinAbs : ℝ)| ≤ N / 2 := by
    have h := ZMod.natAbs_valMinAbs_le j
    have h2 : j.valMinAbs.natAbs * 2 ≤ N := (Nat.le_div_iff_mul_le two_pos).mp h
    have h3 : (j.valMinAbs.natAbs : ℝ) * 2 ≤ N := by exact_mod_cast h2
    rw [Nat.cast_natAbs, Int.cast_abs] at h3
    linarith
  rw [hsin, ← sq_abs (j.valMinAbs : ℝ)]
  set t := |(j.valMinAbs : ℝ)| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have hθ0 : 0 ≤ Real.pi * t / N := by positivity
  have hθ1 : Real.pi * t / N ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hlow := Real.mul_le_sin hθ0 hθ1
  have hup := Real.sin_le hθ0
  have hlow' : 2 * t / N ≤ Real.sin (Real.pi * t / N) := by
    refine le_of_eq_of_le ?_ hlow
    field_simp
  have h0 : 0 ≤ 2 * t / N := by positivity
  constructor
  · have h := pow_le_pow_left₀ h0 hlow' 2
    have e : 16 * t ^ 2 = 4 * (N : ℝ) ^ 2 * (2 * t / N) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h := pow_le_pow_left₀ (h0.trans hlow') hup 2
    have e : 4 * Real.pi ^ 2 * t ^ 2 = 4 * (N : ℝ) ^ 2 * (Real.pi * t / N) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `ρ(k) ≍ |k|²` with explicit constants, §3.1 [ext:2.1]. -/
theorem gridSymbol_bounds (k : Site N) :
    16 * freqSq k ≤ gridSymbol k ∧ gridSymbol k ≤ 4 * Real.pi ^ 2 * freqSq k := by
  have h1 := gridSymbol_coord_bounds k.1
  have h2 := gridSymbol_coord_bounds k.2
  simp only [freqSq, gridSymbol, mul_add]
  exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

/-- The squared distance of a character of `ℤ/N` from one. -/
private lemma gridSymbol_norm_sub_one (j : ZMod N) :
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

/-- `ρ(k)` through the characters at the two unit steps. -/
private lemma gridSymbol_eq_norm (k : Site N) :
    gridSymbol k = (N : ℝ) ^ 2 * (‖phase N k (1, 0) - 1‖ ^ 2 + ‖phase N k (0, 1) - 1‖ ^ 2) := by
  have h1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [phase]
  have h2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [phase]
  rw [h1, h2, gridSymbol_norm_sub_one, gridSymbol_norm_sub_one, gridSymbol]
  ring

/-- The Fourier coefficient of a difference along a step `u`. -/
private lemma gridHat_diff (f : Site N → ℂ) (u k : Site N) :
    gridHat (fun x => f (x + u) - f x) k = (phase N k u - 1) * gridHat f k := by
  have hshift : ∑ x, star (phase N k x) * f (x + u) =
      phase N k u * ∑ x, star (phase N k x) * f x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc, gridPhase_star, gridPhase_star, ← gridPhase_add, neg_add_rev,
      add_neg_cancel_left]
  simp only [gridHat, mul_sub, Finset.sum_sub_distrib, hshift]
  ring

/-- The kinetic energy in Fourier variables. -/
theorem gridSymbol_energy (f : Site N → ℂ) :
    ∑ k, gridSymbol k * ‖gridHat f k‖ ^ 2 = gridEnergy f := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ k : Site N, gridSymbol k * ‖gridHat f k‖ ^ 2 =
      (N : ℝ) ^ 2 * (‖gridHat (fun x => f (x + (1, 0)) - f x) k‖ ^ 2 +
        ‖gridHat (fun x => f (x + (0, 1)) - f x) k‖ ^ 2) := by
    intro k
    rw [gridHat_diff, gridHat_diff, norm_mul, norm_mul, gridSymbol_eq_norm]
    ring
  simp only [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, gridHat_parseval, gridHat_parseval]
  simp only [gridMass, gridEnergy, Finset.sum_add_distrib]
  field_simp

/-- A character is an eigenfunction of `L_N` with eigenvalue `ρ(k)`, §3.1 [ext:2.1]. -/
private lemma gridLap_phase (k x : Site N) :
    gridLap (phase N k) x = (gridSymbol k : ℂ) * phase N k x := by
  have hunit : ∀ u : Site N, phase N k u + phase N k (-u) =
      2 - ((‖phase N k u - 1‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have h0 : phase N k u * phase N k (-u) = 1 := by
      rw [← gridPhase_add, add_neg_cancel]
      simp [phase]
    have hs : (starRingEnd ℂ) (phase N k u) = phase N k (-u) := by
      rw [starRingEnd_apply, gridPhase_star]
    push_cast
    rw [← Complex.mul_conj', map_sub, map_one, hs]
    linear_combination h0
  have h1 := hunit (1, 0)
  have h2 := hunit (0, 1)
  rw [gridSymbol_eq_norm]
  simp only [gridLap, nbrSum, sub_eq_add_neg x, gridPhase_add, Complex.real_smul]
  push_cast at h1 h2 ⊢
  linear_combination (-((N : ℂ) ^ 2 * phase N k x)) * h1 -
    ((N : ℂ) ^ 2 * phase N k x) * h2

omit [NeZero N] in
/-- `L_N` commutes with the real part. -/
private lemma gridLap_re (F : Site N → ℂ) (x : Site N) :
    gridLap (fun y => (F y).re) x = (gridLap F x).re := by
  simp only [gridLap, nbrSum, Complex.smul_re, Complex.add_re, Complex.sub_re]

/-- `L_N` on a trigonometric sum. -/
private lemma gridLap_sum (c : Site N → ℂ) (x : Site N) :
    gridLap (fun y => ∑ k, c k * phase N k y) x =
      ∑ k, c k * ((gridSymbol k : ℂ) * phase N k x) := by
  simp only [← gridLap_phase, gridLap, nbrSum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.real_smul]
  ring

/-- `L_N X = ξ - X`, §3.1 [ext:2.1]. -/
theorem gridLap_gridField (V : Site N → ℝ) (x : Site N) :
    gridLap (gridField V) x = N * V x - gridField V x := by
  set ξ : Site N → ℂ := fun y => ((N * V y : ℝ) : ℂ) with hξ
  set a : Site N → ℂ := fun k => ((1 + gridSymbol k : ℝ) : ℂ)⁻¹ with ha
  have hfield : gridField V = fun y => (∑ k, (a k * gridHat ξ k) * phase N k y).re := rfl
  have hmul : ∀ k : Site N, a k * gridHat ξ k * ((gridSymbol k : ℂ) * phase N k x) =
      gridHat ξ k * phase N k x - a k * gridHat ξ k * phase N k x := by
    intro k
    have hρ : 0 ≤ gridSymbol k := by
      unfold gridSymbol
      positivity
    have hne : ((1 + gridSymbol k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have h1 : a k * ((1 + gridSymbol k : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hne
    push_cast at h1
    linear_combination (gridHat ξ k * phase N k x) * h1
  rw [hfield, gridLap_re, gridLap_sum]
  simp only [hmul]
  rw [Finset.sum_sub_distrib, Complex.sub_re, gridHat_inversion]
  simp [hξ]

/-- Distinct sites are at positive periodic distance. -/
private lemma gridDist_pos {x y : Site N} (h : x ≠ y) : 0 < gridDist x y := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : ∀ a b : ZMod N, cyclicDist a b = 0 → a = b := by
    intro a b hab
    rcases min_choice (a - b).val (b - a).val with hm | hm <;>
      rw [cyclicDist, hm, ZMod.val_eq_zero, sub_eq_zero] at hab
    · exact hab
    · exact hab.symm
  have hd : torusDist x y ≠ 0 := by
    intro h0
    rw [torusDist, Nat.max_eq_zero_iff] at h0
    exact h (Prod.ext (hc _ _ h0.1) (hc _ _ h0.2))
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) hN

/-- The two bounds contained in the Hölder norm. -/
theorem holderNorm_bounds {E : Type*} [NormedAddCommGroup E] {α : ℝ} (hα : 0 < α)
    (f : Site N → E) (x y : Site N) :
    ‖f x‖ ≤ holderNorm α f ∧ ‖f x - f y‖ ≤ holderSemi α f * gridDist x y ^ α ∧
      0 ≤ holderSemi α f ∧ holderSemi α f ≤ holderNorm α f := by
  have hdist : ∀ a b : Site N, 0 ≤ gridDist a b := fun a b => by
    unfold gridDist
    positivity
  have hsemi : 0 ≤ holderSemi α f :=
    Real.iSup_nonneg fun p => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hdist _ _) _)
  have hsup : 0 ≤ ⨆ z, ‖f z‖ := Real.iSup_nonneg fun z => norm_nonneg _
  have hx : ‖f x‖ ≤ ⨆ z, ‖f z‖ := le_ciSup (Finite.bddAbove_range fun z => ‖f z‖) x
  refine ⟨hx.trans (le_add_of_nonneg_right hsemi), ?_, hsemi, le_add_of_nonneg_left hsup⟩
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, norm_zero]
    exact mul_nonneg hsemi (Real.rpow_nonneg (hdist _ _) _)
  · have hpos : 0 < gridDist x y ^ α := Real.rpow_pos_of_pos (gridDist_pos hxy) _
    rw [← div_le_iff₀ hpos]
    exact le_ciSup (Finite.bddAbove_range fun p : Site N × Site N =>
      ‖f p.1 - f p.2‖ / gridDist p.1 p.2 ^ α) (x, y)

end AndersonEdge
