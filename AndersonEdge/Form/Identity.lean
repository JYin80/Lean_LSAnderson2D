module

public import AndersonEdge.Form.Grid

/-!
# The conjugated form on the grid

The exact identity (3.6) [gauge:identity] for two functions, its form with a mass, which gives
(8.3) [disp:proxy:3], and the Taylor bound (3.7) [gauge:taylor].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The weighted kinetic term `Σ e^{Y_x + Y_y} conj(∂v) ∂w` of (3.6) [gauge:identity]. -/
def gaugeEnergy (Y : Site N → ℝ) (v w : Site N → ℂ) : ℂ :=
  ∑ x, ((Real.exp (Y x + Y (x + (1, 0))) : ℂ) *
      (star (v (x + (1, 0)) - v x) * (w (x + (1, 0)) - w x)) +
    (Real.exp (Y x + Y (x + (0, 1))) : ℂ) *
      (star (v (x + (0, 1)) - v x) * (w (x + (0, 1)) - w x)))

/-- The identity (3.6) [gauge:identity] on the edges of one lattice direction `e`: summation by
parts, then the subtraction of the weighted edge term. -/
private lemma gaugeEnergy_direction (Y : Site N → ℝ) (v w : Site N → ℂ) (e : Site N) :
    ∑ x, star ((Real.exp (Y x) : ℂ) * v x) *
        (((Real.exp (Y x) : ℂ) * w x - (Real.exp (Y (x + e)) : ℂ) * w (x + e)) +
          ((Real.exp (Y x) : ℂ) * w x - (Real.exp (Y (x - e)) : ℂ) * w (x - e))) =
      (∑ x, (Real.exp (Y x + Y (x + e)) : ℂ) * (star (v (x + e) - v x) * (w (x + e) - w x))) +
        ∑ x, ((Real.exp (2 * Y x) *
          ((1 - Real.exp (Y (x + e) - Y x)) + (1 - Real.exp (Y (x - e) - Y x))) : ℝ) : ℂ) *
            (star (v x) * w x) := by
  have shift : ∀ g : Site N → ℂ, ∑ x, g x = ∑ x, g (x + e) := fun g =>
    (Equiv.sum_comp (Equiv.addRight e) g).symm
  have hl : ∑ x, star ((Real.exp (Y x) : ℂ) * v x) *
        ((Real.exp (Y x) : ℂ) * w x - (Real.exp (Y (x - e)) : ℂ) * w (x - e)) =
      ∑ x, star ((Real.exp (Y (x + e)) : ℂ) * v (x + e)) *
        ((Real.exp (Y (x + e)) : ℂ) * w (x + e) - (Real.exp (Y x) : ℂ) * w x) := by
    rw [shift]
    simp only [add_sub_cancel_right]
  have hr : ∑ x, ((Real.exp (2 * Y x) * (1 - Real.exp (Y (x - e) - Y x)) : ℝ) : ℂ) *
        (star (v x) * w x) =
      ∑ x, ((Real.exp (2 * Y (x + e)) * (1 - Real.exp (Y x - Y (x + e))) : ℝ) : ℂ) *
        (star (v (x + e)) * w (x + e)) := by
    rw [shift]
    simp only [add_sub_cancel_right]
  have split : ∀ x : Site N, ((Real.exp (2 * Y x) *
        ((1 - Real.exp (Y (x + e) - Y x)) + (1 - Real.exp (Y (x - e) - Y x))) : ℝ) : ℂ) *
          (star (v x) * w x) =
      ((Real.exp (2 * Y x) * (1 - Real.exp (Y (x + e) - Y x)) : ℝ) : ℂ) * (star (v x) * w x) +
        ((Real.exp (2 * Y x) * (1 - Real.exp (Y (x - e) - Y x)) : ℝ) : ℂ) *
          (star (v x) * w x) := by
    intro x
    push_cast
    ring
  rw [Finset.sum_congr (s₂ := Finset.univ) rfl fun x _ => split x]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hl, hr]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : ∀ z : Site N, Real.exp (2 * Y z) = Real.exp (Y z) * Real.exp (Y z) := fun z => by
    rw [two_mul, Real.exp_add]
  have hq : ∀ a b : Site N,
      Real.exp (2 * Y a) * (1 - Real.exp (Y b - Y a)) =
        Real.exp (Y a) * Real.exp (Y a) - Real.exp (Y a) * Real.exp (Y b) := by
    intro a b
    have h : Real.exp (Y a) * Real.exp (Y b - Y a) = Real.exp (Y b) := by
      rw [← Real.exp_add, add_sub_cancel]
    rw [h2]
    linear_combination (-Real.exp (Y a)) * h
  rw [hq, hq, Real.exp_add]
  simp only [star_mul', star_sub, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- The kinetic part of (3.6) [gauge:identity], for every real `Y` and two functions. -/
theorem gridLap_conj (Y : Site N → ℝ) (v w : Site N → ℂ) :
    ((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (Y x) : ℂ) * v x) *
        gridLap (fun y => (Real.exp (Y y) : ℂ) * w y) x =
      gaugeEnergy Y v w +
      ((N : ℂ) ^ 2)⁻¹ * ∑ x, ((Real.exp (2 * Y x) * (gridLap Y x - gridQuad Y x - gridRem Y x) :
        ℝ) : ℂ) * (star (v x) * w x) := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  set f : Site N → ℂ := fun y => (Real.exp (Y y) : ℂ) * w y with hf
  have hlap : ∀ x, gridLap f x = (N : ℂ) ^ 2 *
      (((f x - f (x + (1, 0))) + (f x - f (x - (1, 0)))) +
        ((f x - f (x + (0, 1))) + (f x - f (x - (0, 1))))) := by
    intro x
    simp only [gridLap, nbrSum, Complex.real_smul]
    push_cast
    ring
  have hpot : ∀ x, gridLap Y x - gridQuad Y x - gridRem Y x = (N : ℝ) ^ 2 *
      (((1 - Real.exp (Y (x + (1, 0)) - Y x)) + (1 - Real.exp (Y (x - (1, 0)) - Y x))) +
        ((1 - Real.exp (Y (x + (0, 1)) - Y x)) + (1 - Real.exp (Y (x - (0, 1)) - Y x)))) := by
    intro x
    simp only [gridLap, gridQuad, gridRem, nbrSum, smul_eq_mul]
    ring
  have hL : ((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (Y x) : ℂ) * v x) * gridLap f x =
      (∑ x, star ((Real.exp (Y x) : ℂ) * v x) *
          ((f x - f (x + (1, 0))) + (f x - f (x - (1, 0))))) +
        ∑ x, star ((Real.exp (Y x) : ℂ) * v x) *
          ((f x - f (x + (0, 1))) + (f x - f (x - (0, 1)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hlap, mul_left_comm, inv_mul_cancel_left₀ hN, mul_add]
  have hR : ((N : ℂ) ^ 2)⁻¹ * ∑ x, ((Real.exp (2 * Y x) *
        (gridLap Y x - gridQuad Y x - gridRem Y x) : ℝ) : ℂ) * (star (v x) * w x) =
      (∑ x, ((Real.exp (2 * Y x) * ((1 - Real.exp (Y (x + (1, 0)) - Y x)) +
          (1 - Real.exp (Y (x - (1, 0)) - Y x))) : ℝ) : ℂ) * (star (v x) * w x)) +
        ∑ x, ((Real.exp (2 * Y x) * ((1 - Real.exp (Y (x + (0, 1)) - Y x)) +
          (1 - Real.exp (Y (x - (0, 1)) - Y x))) : ℝ) : ℂ) * (star (v x) * w x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hpot, inv_mul_eq_iff_eq_mul₀ hN]
    push_cast
    ring
  rw [hL, hR, gaugeEnergy, Finset.sum_add_distrib]
  simp only [hf]
  rw [gaugeEnergy_direction Y v w (1, 0), gaugeEnergy_direction Y v w (0, 1)]
  ring

/-- The identity with mass `r²` and noise `ζ`: if `L_N Y = r²(ζ - Y)` then `ζ` cancels. With
`r = 1`, `ζ = σξ` it is (3.6) [gauge:identity]; with `ζ = ξ / r` it is (8.3) [disp:proxy:3]. -/
theorem gridLap_conj_mass {Y ζ : Site N → ℝ} {r : ℝ}
    (hY : ∀ x, gridLap Y x = r ^ 2 * (ζ x - Y x)) (c : ℝ) (v w : Site N → ℂ) :
    ((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (Y x) : ℂ) * v x) *
        (gridLap (fun y => (Real.exp (Y y) : ℂ) * w y) x +
          ((c - r ^ 2 * ζ x : ℝ) : ℂ) * ((Real.exp (Y x) : ℂ) * w x)) =
      gaugeEnergy Y v w +
      ((N : ℂ) ^ 2)⁻¹ * ∑ x, ((Real.exp (2 * Y x) *
        (c - r ^ 2 * Y x - gridQuad Y x - gridRem Y x) : ℝ) : ℂ) * (star (v x) * w x) := by
  have hterm : ∀ x, ((Real.exp (2 * Y x) *
        (c - r ^ 2 * Y x - gridQuad Y x - gridRem Y x) : ℝ) : ℂ) * (star (v x) * w x) =
      ((Real.exp (2 * Y x) * (gridLap Y x - gridQuad Y x - gridRem Y x) : ℝ) : ℂ) *
          (star (v x) * w x) +
        star ((Real.exp (Y x) : ℂ) * v x) *
          (((c - r ^ 2 * ζ x : ℝ) : ℂ) * ((Real.exp (Y x) : ℂ) * w x)) := by
    intro x
    have h2 : Real.exp (2 * Y x) = Real.exp (Y x) * Real.exp (Y x) := by
      rw [two_mul, Real.exp_add]
    rw [hY x, h2]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [hterm, mul_add, Finset.sum_add_distrib]
  rw [gridLap_conj, add_assoc]

/-- The hopping matrix applied to a function is the sum over the four neighbours, §3.1
[ext:2.1]. -/
private lemma gaugeHopping_mulVec (f : Site N → ℂ) (x : Site N) :
    (hopping N).mulVec f x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The operator of (3.6) [gauge:identity]: `N²(4 + λ²c - H)` is `L_N` plus the potential
`σ²c - σξ`, with `σ = λN` and `ξ = N V`. -/
private lemma gaugeHamiltonian_apply {lam : ℝ} (hlam : 0 < lam) (c : ℝ) (V : Site N → ℝ)
    (u : Site N → ℂ) (x : Site N) :
    (N : ℂ) ^ 2 * (((4 + lam ^ 2 * c : ℝ) : ℂ) * u x -
        (hamiltonian (invDisorder lam) V).mulVec u x) =
      gridLap u x + (((lam * N) ^ 2 * c - (1 : ℝ) ^ 2 * (lam * N * (N * V x)) : ℝ) : ℂ) * u x := by
  have hsqrt : Real.sqrt (invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hlam.le)]
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, gaugeHopping_mulVec,
    Matrix.mulVec_diagonal, hsqrt, div_inv_eq_mul]
  simp only [gridLap, nbrSum, Complex.real_smul]
  push_cast
  ring

/-- (3.6) [gauge:identity] for `H` on the torus of side `N`, with `σ = λN`, `Y = σX` and
`Z = Q - c_N`. -/
theorem gauge_identity {lam : ℝ} (hlam : 0 < lam) (V : Site N → ℝ) (v : Site N → ℂ) :
    ((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (lam * N * gridField V x) : ℂ) * v x) *
        ((N : ℂ) ^ 2 * (((4 + lam ^ 2 * gridCounter N : ℝ) : ℂ) *
            ((Real.exp (lam * N * gridField V x) : ℂ) * v x) -
          (hamiltonian (invDisorder lam) V).mulVec
            (fun y => (Real.exp (lam * N * gridField V y) : ℂ) * v y) x)) =
      gaugeEnergy (fun y => lam * N * gridField V y) v v -
        ((N : ℂ) ^ 2)⁻¹ * ∑ x, ((Real.exp (2 * (lam * N * gridField V x)) * ‖v x‖ ^ 2 *
          (lam * N * gridField V x +
            (lam * N) ^ 2 * (gridQuad (gridField V) x - gridCounter N) +
            gridRem (fun y => lam * N * gridField V y) x) : ℝ) : ℂ) := by
  have hY : ∀ x, gridLap (fun y => lam * N * gridField V y) x =
      (1 : ℝ) ^ 2 * (lam * N * (N * V x) - lam * N * gridField V x) := by
    intro x
    have hlin : gridLap (fun y => lam * N * gridField V y) x =
        lam * N * gridLap (gridField V) x := by
      simp only [gridLap, nbrSum, smul_eq_mul]
      ring
    rw [hlin, gridLap_gridField]
    ring
  have hquad : ∀ x, gridQuad (fun y => lam * N * gridField V y) x =
      (lam * N) ^ 2 * gridQuad (gridField V) x := by
    intro x
    simp only [gridQuad, nbrSum]
    ring
  have key := gridLap_conj_mass hY ((lam * N) ^ 2 * gridCounter N) v v
  have hop := gaugeHamiltonian_apply hlam (gridCounter N) V
    (fun y => (Real.exp (lam * N * gridField V y) : ℂ) * v y)
  simp only [hop]
  rw [key, sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hquad, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- The third order Taylor bound of the exponential with constant `1/6`, used for (3.7)
[gauge:taylor]. -/
private lemma gridRem_exp_taylor (t : ℝ) :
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
/-- Two sites joined by a lattice step, in either order, are at distance at most `1/N` in the
periodic distance of §3.2 [ext:2.2]. -/
private lemma gridRem_dist_le (x y : Site N)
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

/-- (3.7) [gauge:taylor]. -/
theorem gridRem_le (Y : Site N → ℝ) (x : Site N) :
    |gridRem Y x| ≤ Real.exp (holderSemi (3 / 4) Y) * holderSemi (3 / 4) Y ^ 3 *
      (N : ℝ) ^ (-(1 / 4) : ℝ) := by
  set S := holderSemi (3 / 4) Y with hS
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hS0 : 0 ≤ S := (holderNorm_bounds (α := 3 / 4) (by norm_num) Y x x).2.2.1
  set m := S * ((N : ℝ)⁻¹) ^ (3 / 4 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hmS : m ≤ S :=
    mul_le_of_le_one_right hS0
      (Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hN1) (by norm_num))
  have hterm : ∀ y : Site N,
      (y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1)) →
      |Real.exp (Y y - Y x) - 1 - (Y y - Y x) - (Y y - Y x) ^ 2 / 2| ≤
        m ^ 3 / 6 * Real.exp S := by
    intro y hy
    have hdist0 : 0 ≤ gridDist y x := by
      unfold gridDist
      positivity
    have hδ : |Y y - Y x| ≤ m := by
      have h := (holderNorm_bounds (α := 3 / 4) (by norm_num) Y y x).2.1
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hdist0 (gridRem_dist_le x y hy) (by norm_num)) hS0)
    refine (gridRem_exp_taylor _).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hδ 3) (by norm_num)
    · exact Real.exp_le_exp.mpr (hδ.trans hmS)
  have h1 := hterm _ (Or.inl rfl)
  have h2 := hterm _ (Or.inr (Or.inl rfl))
  have h3 := hterm _ (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := hterm _ (Or.inr (Or.inr (Or.inr rfl)))
  have hpow : (N : ℝ) ^ 2 * (((N : ℝ)⁻¹) ^ (3 / 4 : ℝ)) ^ 3 = (N : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [Real.inv_rpow hN.le, ← Real.rpow_neg hN.le, ← Real.rpow_natCast (N : ℝ) 2,
      ← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 4) : ℝ)) 3, ← Real.rpow_mul hN.le,
      ← Real.rpow_add hN]
    norm_num
  have hsum : |gridRem Y x| ≤ (N : ℝ) ^ 2 * (4 * (m ^ 3 / 6 * Real.exp S)) := by
    rw [gridRem, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [nbrSum]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left ((abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) _).trans ?_
    linarith
  have hbound : 0 ≤ Real.exp S * S ^ 3 * (N : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  have e : (N : ℝ) ^ 2 * (4 * (m ^ 3 / 6 * Real.exp S)) =
      2 / 3 * (Real.exp S * S ^ 3 * (N : ℝ) ^ (-(1 / 4) : ℝ)) := by
    rw [← hpow, hm]
    ring
  rw [e] at hsum
  linarith

end AndersonEdge
