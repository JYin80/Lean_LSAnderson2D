module

public import Anderson2D.Transmission.Resonant.Profile
public import Anderson2D.Transmission.Resonant.Slope
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A common deformation parameter, §37.4.3

The sign function `f`, the deformed profile and potential, the matrices `A(z)` on `J` and
`A₀(z)` on `C ∖ {0}`, and the choice of one small `z` with polynomial inverse bounds for both,
profile ratios within a factor two and a small change of the potential.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

/-- `f` of §37.4.3: `f_0 = 0`, `f_j + f_{j+1} = sgn(s_j s_{j+1})`. -/
def signF (E α : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then
    ∑ i ∈ Finset.range j.toNat, (-1 : ℝ) ^ (j.toNat - 1 - i) *
      Real.sign (carrier E α i * carrier E α (i + 1))
  else
    ∑ i ∈ Finset.range j.natAbs, (-1 : ℝ) ^ (j.natAbs - 1 - i) *
      Real.sign (carrier E α (-(i : ℤ) - 1) * carrier E α (-(i : ℤ)))

/-- The deformed profile `φ_x(z) = φ_x e^{z f_t}` of §37.4.3. -/
def defProfile (B E α z : ℝ) (x : Plane) : ℝ :=
  profile B E α x * Real.exp (z * signF E α (x.1 + x.2))

/-- The deformed potential of §37.4.3: the core formula with `φ(z)` on `C`, and
`-L⁶ z` on the shell. -/
def defPot (L : ℕ) (B E α z : ℝ) (x : Plane) : ℝ :=
  if x ∈ coreSet L then E - nbrSum (defProfile B E α z) x / defProfile B E α z x
  else -((L : ℝ) ^ 6 * z)

/-- The comparison potential of §37.4.3: profile values outside `C` set to zero. -/
def defPotCore (L : ℕ) (B E α z : ℝ) (x : Plane) : ℝ :=
  E - nbrSum (fun y => if y ∈ coreSet L then defProfile B E α z y else 0) x /
    defProfile B E α z x

/-- `A(z)` on `J` of §37.4.3. -/
def defMat (L : ℕ) (B E α z : ℝ) : Matrix (punctSet L) (punctSet L) ℝ :=
  cellMat L (fun x => defPot L B E α z x) E

/-- `A₀(z)` on `C ∖ {0}` of §37.4.3. -/
def defMatCore (L : ℕ) (B E α z : ℝ) :
    Matrix ((coreSet L).erase 0) ((coreSet L).erase 0) ℝ :=
  cellAdj ((coreSet L).erase 0) +
    Matrix.diagonal (fun x : ((coreSet L).erase 0) => defPotCore L B E α z x) - E • 1

/-! ### The recursion for `f` -/

/-- `f` at a nonnegative integer `n`. -/
private theorem deform_signF_nat (E α : ℝ) (n : ℕ) :
    signF E α n = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) *
      Real.sign (carrier E α i * carrier E α (i + 1)) := by
  rw [signF, ite_eq_left (by positivity)]
  simp

/-- `f` at a nonpositive integer `-m`. -/
private theorem deform_signF_neg_nat (E α : ℝ) (m : ℕ) :
    signF E α (-(m : ℤ)) = ∑ i ∈ Finset.range m, (-1 : ℝ) ^ (m - 1 - i) *
      Real.sign (carrier E α (-(i : ℤ) - 1) * carrier E α (-(i : ℤ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [signF]
  · rw [signF, ite_eq_right (by omega)]
    simp

/-- The alternating sum identity behind the recursion for `f`. -/
private theorem deform_alt_step (n : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) * a i) +
      ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n + 1 - 1 - i) * a i = a n := by
  rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul,
    ← add_assoc, ← Finset.sum_add_distrib]
  have : ∑ i ∈ Finset.range n, ((-1 : ℝ) ^ (n - 1 - i) * a i +
      (-1 : ℝ) ^ (n + 1 - 1 - i) * a i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
    ring
  rw [this, zero_add]

/-- The recursion `f_j + f_{j+1} = sgn(s_j s_{j+1})` of §37.4.3, for every `j ∈ ℤ`. -/
private theorem deform_signF_succ (E α : ℝ) (j : ℤ) :
    signF E α j + signF E α (j + 1) = Real.sign (carrier E α j * carrier E α (j + 1)) := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, deform_signF_nat,
      deform_signF_nat, deform_alt_step n (fun i => Real.sign (carrier E α i *
        carrier E α (i + 1)))]
    push_cast; ring_nf
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m + 1 : ℕ) : ℤ) := ⟨(-j - 1).toNat, by omega⟩
    subst hm
    rw [show -(((m + 1 : ℕ) : ℤ)) + 1 = -((m : ℕ) : ℤ) by push_cast; ring,
      deform_signF_neg_nat, deform_signF_neg_nat, add_comm,
      deform_alt_step m (fun i => Real.sign (carrier E α (-(i : ℤ) - 1) *
        carrier E α (-(i : ℤ))))]
    congr 2
    push_cast
    ring_nf

/-- A finite alternating sum of signs has modulus at most its length. -/
private theorem deform_abs_alt_le (n : ℕ) (a : ℕ → ℝ) :
    |∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) * Real.sign (a i)| ≤ n := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have h : ∀ i ∈ Finset.range n, |(-1 : ℝ) ^ (n - 1 - i) * Real.sign (a i)| ≤ 1 := by
    intro i _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rcases Real.sign_apply_eq (a i) with h | h | h <;> rw [h] <;> norm_num
  refine le_trans (Finset.sum_le_sum h) ?_
  simp

/-- `|f_j| ≤ |j|`. -/
private theorem deform_signF_abs_le (E α : ℝ) (j : ℤ) : |signF E α j| ≤ |(j : ℝ)| := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [deform_signF_nat]
    simpa using deform_abs_alt_le n (fun i => carrier E α i * carrier E α (i + 1))
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hm
    rw [deform_signF_neg_nat]
    simpa using deform_abs_alt_le m (fun i => carrier E α (-(i : ℤ) - 1) * carrier E α (-(i : ℤ)))

/-! ### Signs of adjacent profile values -/

/-- `sgn(a) a = |a|`. -/
private theorem deform_sign_mul_self (a : ℝ) : Real.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · subst h; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- The product of two profile values is `s_t s_{t'}` times a nonnegative factor. -/
private theorem deform_profile_mul (B E α : ℝ) (x y : Plane) :
    ∃ q : ℝ, 0 ≤ q ∧ profile B E α x * profile B E α y =
      carrier E α (x.1 + x.2) * carrier E α (y.1 + y.2) * q := by
  refine ⟨Real.exp (-(profR B E α x ^ (1 / 10 : ℝ))) * Real.exp (-(profR B E α y ^ (1 / 10 : ℝ))) /
    (carrier E α 0 * Real.exp (-(B ^ (1 / 10 : ℝ)))) ^ 2, by positivity, ?_⟩
  simp only [profile]
  ring

/-- For adjacent `x, y`: `(f_{t_x} + f_{t_y}) φ_x φ_y = |φ_x φ_y|`, §37.4.3. -/
private theorem deform_signF_adj (B E α : ℝ) (x y : Plane) (hxy : planeAdj x y) :
    (signF E α (x.1 + x.2) + signF E α (y.1 + y.2)) * (profile B E α x * profile B E α y) =
      |profile B E α x * profile B E α y| := by
  obtain ⟨q, hq, h⟩ := deform_profile_mul B E α x y
  have hs : signF E α (x.1 + x.2) + signF E α (y.1 + y.2) =
      Real.sign (carrier E α (x.1 + x.2) * carrier E α (y.1 + y.2)) := by
    unfold planeAdj at hxy
    rcases (by omega : y.1 + y.2 = x.1 + x.2 + 1 ∨ x.1 + x.2 = y.1 + y.2 + 1) with h1 | h1
    · rw [h1]; exact deform_signF_succ E α _
    · rw [h1, add_comm (signF E α _), mul_comm (carrier E α _)]
      exact deform_signF_succ E α _
  rw [hs, h, abs_mul, abs_of_nonneg hq, ← deform_sign_mul_self]
  ring

/-! ### Elementary facts on `g` -/

/-- `g ≥ 0`. -/
private theorem deform_carrierG_nonneg (E α : ℝ) (j : ℤ) : 0 ≤ carrierG E α j := by
  unfold carrierG
  split_ifs <;> exact Finset.sum_nonneg fun i _ => by positivity

/-- `g(0) = 0`. -/
private theorem deform_carrierG_zero (E α : ℝ) : carrierG E α 0 = 0 := by
  simp [carrierG]

/-- `g` is monotone in `|j|` on each half-line. -/
private theorem deform_carrierG_mono (E α : ℝ) (i j : ℤ)
    (h : (0 ≤ i ∧ i ≤ j) ∨ (j ≤ i ∧ i ≤ 0)) : carrierG E α i ≤ carrierG E α j := by
  rcases h with ⟨h0, hij⟩ | ⟨hji, h0⟩
  · unfold carrierG
    rw [ite_eq_left h0, ite_eq_left (le_trans h0 hij)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun _ _ _ => by positivity)
  · rcases eq_or_lt_of_le h0 with h0 | h0
    · subst h0
      rw [deform_carrierG_zero]
      exact deform_carrierG_nonneg E α j
    · unfold carrierG
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => by positivity)

/-- `g(1) ≤ 1`. -/
private theorem deform_carrierG_one (E α : ℝ) : carrierG E α 1 ≤ 1 := by
  have h0 := Real.sin_sq_le_one (Real.arccos (E / 4) * ((0 : ℕ) : ℤ) + α)
  have h1 := Real.sin_sq_le_one (Real.arccos (E / 4) * (((0 : ℕ) : ℤ) + 1) + α)
  simp only [carrierG, carrier, zero_le_one, ite_true, Int.toNat_one, Finset.range_one,
    Finset.sum_singleton]
  push_cast at h0 h1 ⊢
  nlinarith [sq_nonneg (Real.sin (Real.arccos (E / 4) * 0 + α)),
    sq_nonneg (Real.sin (Real.arccos (E / 4) * (0 + 1) + α))]

/-! ### Paths to the root -/

/-- The next point on the path from `x` to the root in §37.4.3: each of `t = x₁ + x₂` and
`u = x₁ - x₂` decreases by one when it is positive and increases by one otherwise; the root
is fixed. -/
def deform_par (x : Plane) : Plane :=
  if x = 0 then 0
  else if 0 < x.1 + x.2 then
    (if 0 < x.1 - x.2 then (x.1 - 1, x.2) else (x.1, x.2 - 1))
  else (if 0 < x.1 - x.2 then (x.1, x.2 + 1) else (x.1 + 1, x.2))

/-- One step of the path in the coordinates `t`, `u`. -/
private theorem deform_par_step (x : Plane) :
    (x = 0 → deform_par x = 0) ∧
    (x ≠ 0 →
      (0 < x.1 + x.2 → (deform_par x).1 + (deform_par x).2 = x.1 + x.2 - 1) ∧
      (x.1 + x.2 ≤ 0 → (deform_par x).1 + (deform_par x).2 = x.1 + x.2 + 1) ∧
      (0 < x.1 - x.2 → (deform_par x).1 - (deform_par x).2 = x.1 - x.2 - 1) ∧
      (x.1 - x.2 ≤ 0 → (deform_par x).1 - (deform_par x).2 = x.1 - x.2 + 1)) := by
  refine ⟨fun h => by simp [deform_par, h], fun h => ?_⟩
  unfold deform_par
  rw [ite_eq_right h]
  split_ifs <;> simp only [] <;> omega

/-- A nonroot point is adjacent to the next point of its path. -/
private theorem deform_par_adj (x : Plane) (hx : x ≠ 0) : planeAdj x (deform_par x) := by
  have h := (deform_par_step x).2 hx
  have hx' : ¬ (x.1 = 0 ∧ x.2 = 0) := fun h' => hx (Prod.ext h'.1 h'.2)
  unfold planeAdj
  omega

/-- The path stays in the core. -/
private theorem deform_par_mem (L : ℕ) (x : Plane) (hx : x ∈ coreSet L) :
    deform_par x ∈ coreSet L := by
  by_cases h0 : x = 0
  · rw [(deform_par_step x).1 h0]
    simp [coreSet]
  have h := (deform_par_step x).2 h0
  have hx' : ¬ (x.1 = 0 ∧ x.2 = 0) := fun h' => h0 (Prod.ext h'.1 h'.2)
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc] at hx ⊢
  omega

/-- The path of a point with `|x₁| + |x₂| ≤ n` reaches the root in `n` steps. -/
private theorem deform_par_iter_zero (n : ℕ) :
    ∀ x : Plane, x.1.natAbs + x.2.natAbs ≤ n → deform_par^[n] x = 0 := by
  induction n with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero, id]
    exact Prod.ext (by simp; omega) (by simp; omega)
  | succ n ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      exact Function.iterate_fixed ((deform_par_step 0).1 rfl) _
    rw [Function.iterate_succ_apply]
    apply ih
    have h := (deform_par_step x).2 h0
    have hx' : ¬ (x.1 = 0 ∧ x.2 = 0) := fun h' => h0 (Prod.ext h'.1 h'.2)
    omega

/-- The path of a core point stays in the core. -/
private theorem deform_par_iter_mem (L : ℕ) (x : Plane) (hx : x ∈ coreSet L) (k : ℕ) :
    deform_par^[k] x ∈ coreSet L := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact deform_par_mem L _ ih

/-- Along the path from `x`, `t` stays between `0` and `t_x` or in `{0, 1}`, and likewise `u`. -/
private theorem deform_par_iter_inv (x : Plane) (k : ℕ) :
    ((0 ≤ (deform_par^[k] x).1 + (deform_par^[k] x).2 ∧
        ((deform_par^[k] x).1 + (deform_par^[k] x).2 ≤ x.1 + x.2 ∨
          (deform_par^[k] x).1 + (deform_par^[k] x).2 ≤ 1)) ∨
      (x.1 + x.2 ≤ (deform_par^[k] x).1 + (deform_par^[k] x).2 ∧
        (deform_par^[k] x).1 + (deform_par^[k] x).2 ≤ 0)) ∧
    ((0 ≤ (deform_par^[k] x).1 - (deform_par^[k] x).2 ∧
        ((deform_par^[k] x).1 - (deform_par^[k] x).2 ≤ x.1 - x.2 ∨
          (deform_par^[k] x).1 - (deform_par^[k] x).2 ≤ 1)) ∨
      (x.1 - x.2 ≤ (deform_par^[k] x).1 - (deform_par^[k] x).2 ∧
        (deform_par^[k] x).1 - (deform_par^[k] x).2 ≤ 0)) := by
  induction k with
  | zero => simp only [Function.iterate_zero, id]; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set y := deform_par^[k] x
    by_cases h0 : y = 0
    · rw [(deform_par_step y).1 h0]
      simp only [Prod.fst_zero, Prod.snd_zero]
      omega
    have h := (deform_par_step y).2 h0
    omega

/-- Along the path from `x`, `g(t)` grows by at most one. -/
private theorem deform_par_iter_g (E α : ℝ) (x : Plane) (k : ℕ) :
    carrierG E α ((deform_par^[k] x).1 + (deform_par^[k] x).2) ≤ carrierG E α (x.1 + x.2) + 1 := by
  have h := (deform_par_iter_inv x k).1
  have hg0 := deform_carrierG_nonneg E α (x.1 + x.2)
  set s := (deform_par^[k] x).1 + (deform_par^[k] x).2
  rcases h with ⟨h0, h1 | h1⟩ | ⟨h0, h1⟩
  · linarith [deform_carrierG_mono E α s (x.1 + x.2) (Or.inl ⟨h0, h1⟩)]
  · rcases (by omega : s = 0 ∨ s = 1) with hs | hs
    · rw [hs, deform_carrierG_zero]; linarith
    · rw [hs]; linarith [deform_carrierG_one E α]
  · linarith [deform_carrierG_mono E α s (x.1 + x.2) (Or.inr ⟨h0, h1⟩)]

/-- Along the path from `x`, `u²` grows by at most one. -/
private theorem deform_par_iter_u (x : Plane) (k : ℕ) :
    (((deform_par^[k] x).1 - (deform_par^[k] x).2 : ℤ) : ℝ) ^ 2 ≤
      ((x.1 - x.2 : ℤ) : ℝ) ^ 2 + 1 := by
  have h := (deform_par_iter_inv x k).2
  have : ((deform_par^[k] x).1 - (deform_par^[k] x).2) ^ 2 ≤ (x.1 - x.2) ^ 2 + 1 := by
    set s := (deform_par^[k] x).1 - (deform_par^[k] x).2
    rcases h with ⟨h0, h1 | h1⟩ | ⟨h0, h1⟩ <;> nlinarith
  exact_mod_cast this

/-- Along the path from `x`, `r` grows by at most two. -/
private theorem deform_par_iter_profR (B E α : ℝ) (x : Plane) (k : ℕ) :
    profR B E α (deform_par^[k] x) ≤ profR B E α x + 2 := by
  unfold profR
  linarith [deform_par_iter_g E α x k, deform_par_iter_u x k]

/-- `(r + 2)^{1/10} ≤ r^{1/10} + 2` for `r ≥ 0`. -/
private theorem deform_rpow_add_two (r : ℝ) (hr : 0 ≤ r) :
    (r + 2) ^ (1 / 10 : ℝ) ≤ r ^ (1 / 10 : ℝ) + 2 := by
  have h := NNReal.rpow_add_le_add_rpow r.toNNReal (2 : NNReal)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
  have h' := NNReal.coe_le_coe.mpr h
  simp only [NNReal.coe_rpow, NNReal.coe_add, Real.coe_toNNReal r hr, NNReal.coe_ofNat] at h'
  have h2 : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  linarith

/-- `e² ≤ 8`. -/
private theorem deform_exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- A profile ratio from a carrier lower bound and `r_y ≤ r_x + 2`. -/
private theorem deform_profile_path (L : ℕ) (B E α c₁ : ℝ) (hB : 1 ≤ B) (hc₁ : 0 < c₁)
    (hL : 0 < (L : ℝ))
    (hs0 : carrier E α 0 ≠ 0) (x y : Plane) (hy : c₁ / L ≤ |carrier E α (y.1 + y.2)|)
    (hr : profR B E α y ≤ profR B E α x + 2) :
    c₁ / (8 * L) * |profile B E α x| ≤ |profile B E α y| := by
  have hrx : 0 ≤ profR B E α x := by
    unfold profR
    linarith [deform_carrierG_nonneg E α (x.1 + x.2), sq_nonneg (((x.1 - x.2 : ℤ) : ℝ))]
  have hry : 0 ≤ profR B E α y := by
    unfold profR
    linarith [deform_carrierG_nonneg E α (y.1 + y.2), sq_nonneg (((y.1 - y.2 : ℤ) : ℝ))]
  have hpow : profR B E α y ^ (1 / 10 : ℝ) ≤ profR B E α x ^ (1 / 10 : ℝ) + 2 :=
    le_trans (Real.rpow_le_rpow hry hr (by norm_num)) (deform_rpow_add_two _ hrx)
  have hD : 0 < |carrier E α 0 * Real.exp (-(B ^ (1 / 10 : ℝ)))| :=
    abs_pos.mpr (mul_ne_zero hs0 (Real.exp_pos _).ne')
  have hsx : |carrier E α (x.1 + x.2)| ≤ 1 := Real.abs_sin_le_one _
  have hex : Real.exp (-(profR B E α x ^ (1 / 10 : ℝ))) ≤
      8 * Real.exp (-(profR B E α y ^ (1 / 10 : ℝ))) := by
    have h1 : Real.exp (-(profR B E α x ^ (1 / 10 : ℝ))) =
        Real.exp 2 * Real.exp (-(profR B E α x ^ (1 / 10 : ℝ)) - 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1]
    have h2 : Real.exp (-(profR B E α x ^ (1 / 10 : ℝ)) - 2) ≤
        Real.exp (-(profR B E α y ^ (1 / 10 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have h3 := deform_exp_two_le
    have h4 := Real.exp_pos (-(profR B E α x ^ (1 / 10 : ℝ)) - 2)
    nlinarith
  simp only [profile, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)] at hD ⊢
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hD]
  have hc : 0 ≤ c₁ / L := by positivity
  have hey := Real.exp_pos (-(profR B E α y ^ (1 / 10 : ℝ)))
  have hex0 := Real.exp_pos (-(profR B E α x ^ (1 / 10 : ℝ)))
  calc c₁ / (8 * L) * (|carrier E α (x.1 + x.2)| * Real.exp (-(profR B E α x ^ (1 / 10 : ℝ))))
      ≤ c₁ / (8 * L) * (1 * (8 * Real.exp (-(profR B E α y ^ (1 / 10 : ℝ))))) := by
        have : 0 ≤ c₁ / (8 * L) := by
          rw [show c₁ / (8 * L) = (c₁ / L) / 8 by field_simp]; positivity
        gcongr
    _ = c₁ / L * Real.exp (-(profR B E α y ^ (1 / 10 : ℝ))) := by field_simp
    _ ≤ |carrier E α (y.1 + y.2)| * Real.exp (-(profR B E α y ^ (1 / 10 : ℝ))) := by gcongr

/-! ### Neighbour sums, quadratic forms and inverses -/

/-- `1/2 ≤ e^w ≤ 2` for `|w| ≤ 1/2`. -/
private theorem deform_exp_bounds (w : ℝ) (hw : |w| ≤ 1 / 2) :
    1 / 2 ≤ Real.exp w ∧ Real.exp w ≤ 2 := by
  rw [abs_le] at hw
  have h1 := Real.add_one_le_exp w
  have h2 := Real.add_one_le_exp (-w)
  have h3 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos w
  constructor
  · linarith
  · nlinarith

/-- Lattice adjacency in coordinates. -/
private theorem deform_adj_iff (x y : Plane) : planeAdj x y ↔
    y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
  simp only [planeAdj, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> omega

/-- Adjacency is symmetric. -/
private theorem deform_adj_symm (x y : Plane) (h : planeAdj x y) : planeAdj y x := by
  unfold planeAdj at h ⊢
  omega

/-- The neighbour sum as a sum over a finite set containing the four neighbours. -/
private theorem deform_nbrSum_eq (S : Finset Plane) (h : Plane → ℝ) (x : Plane)
    (hS : x + (1, 0) ∈ S ∧ x - (1, 0) ∈ S ∧ x + (0, 1) ∈ S ∧ x - (0, 1) ∈ S) :
    ∑ y ∈ S, (if planeAdj x y then h y else 0) = nbrSum h x := by
  rw [← Finset.sum_filter]
  have hf : S.filter (planeAdj x) = {x + (1, 0), x - (1, 0), x + (0, 1), x - (0, 1)} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, deform_adj_iff]
    constructor
    · exact fun h => h.2
    · rintro (h | h | h | h) <;> subst h <;> simp [hS]
  rw [hf, Finset.sum_insert (by simp [Prod.ext_iff]; omega),
    Finset.sum_insert (by simp [Prod.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff]; omega), Finset.sum_singleton]
  unfold nbrSum
  ring

/-- Every point has at most four neighbours. -/
private theorem deform_adj_count (S : Finset Plane) (y : Plane) (c : ℝ) (hc : 0 ≤ c) :
    ∑ x ∈ S, (if planeAdj x y then c else 0) ≤ 4 * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : S.filter (fun x => planeAdj x y) ⊆
      {y + (1, 0), y - (1, 0), y + (0, 1), y - (0, 1)} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have := (deform_adj_iff y x).mp (deform_adj_symm x y hx.2)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact this
  have hcard : (S.filter (fun x => planeAdj x y)).card ≤ 4 := by
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.succ_le_succ (Finset.card_insert_le _ _)) ?_
    refine le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))) ?_
    simp
  have : ((S.filter (fun x => planeAdj x y)).card : ℝ) ≤ 4 := by exact_mod_cast hcard
  nlinarith

/-- The extension by zero to the plane of a vector indexed by a finite set `S`. -/
def deform_ext (S : Finset Plane) (u : S → ℝ) (x : Plane) : ℝ :=
  if h : x ∈ S then u ⟨x, h⟩ else 0

/-- `deform_ext` vanishes off `S`. -/
private theorem deform_ext_out (S : Finset Plane) (u : S → ℝ) (x : Plane) (hx : x ∉ S) :
    deform_ext S u x = 0 := by
  simp [deform_ext, hx]

/-- `deform_ext` extends `u`. -/
private theorem deform_ext_coe (S : Finset Plane) (u : S → ℝ) (x : S) :
    deform_ext S u x = u x := by
  simp [deform_ext]

/-- The quadratic form of a matrix given by a kernel on the plane. -/
private theorem deform_qf (S : Finset Plane) (K : Plane → Plane → ℝ) (u : S → ℝ) :
    u ⬝ᵥ ((Matrix.of fun x y : S => K x y) *ᵥ u) =
      ∑ x ∈ S, ∑ y ∈ S, deform_ext S u x * K x y * deform_ext S u y := by
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [deform_ext_coe, deform_ext_coe]
  ring

/-- The squared norm in terms of the extension by zero. -/
private theorem deform_sq_ext (S : Finset Plane) (u : S → ℝ) :
    ∑ i, u i ^ 2 = ∑ x ∈ S, deform_ext S u x ^ 2 := by
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [deform_ext]

/-- A lower bound `‖Hu‖ ≥ ε‖u‖` for `H = -DAD` with `1/2 ≤ D ≤ 2` diagonal gives invertibility of
`A` and `‖A⁻¹‖ ≤ 4/ε`. -/
private theorem deform_inv_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (e : ι → ℝ) (he : ∀ i, 1 / 2 ≤ e i ∧ e i ≤ 2) (ε t : ℝ) (hε : 0 < ε) (ht : 4 / ε ≤ t)
    (h : ∀ u : ι → ℝ, ε ^ 2 * ∑ i, u i ^ 2 ≤
      ∑ i, ((Matrix.of fun i j => -(e i * A i j * e j)) *ᵥ u) i ^ 2) :
    IsUnit A.det ∧ resOpLe A⁻¹ t := by
  have key : ∀ v : ι → ℝ, ε ^ 2 * ∑ i, v i ^ 2 ≤ 16 * ∑ i, (A *ᵥ v) i ^ 2 := by
    intro v
    have hv := h (fun j => v j / e j)
    have hH : ∀ i, ((Matrix.of fun i j => -(e i * A i j * e j)) *ᵥ (fun j => v j / e j)) i =
        -(e i * (A *ᵥ v) i) := by
      intro i
      simp only [mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : e j ≠ 0 := by linarith [(he j).1]
      field_simp
    simp only [hH] at hv
    have h1 : ∑ i, v i ^ 2 ≤ 4 * ∑ i, (v i / e i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 : 0 < e i := by linarith [(he i).1]
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      have he2 : e i ^ 2 ≤ 4 := by nlinarith [(he i).2]
      nlinarith [mul_nonneg (sub_nonneg.mpr he2) (sq_nonneg (v i))]
    have h2 : ∑ i, (-(e i * (A *ᵥ v) i)) ^ 2 ≤ 4 * ∑ i, (A *ᵥ v) i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 : 0 < e i := by linarith [(he i).1]
      rw [neg_sq, mul_pow]
      have he2 : e i ^ 2 ≤ 4 := by nlinarith [(he i).2]
      nlinarith [mul_nonneg (sub_nonneg.mpr he2) (sq_nonneg ((A *ᵥ v) i))]
    nlinarith [sq_nonneg ε]
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro hd
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have := key v
    rw [hAv] at this
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at this
    have hs : ∑ i, v i ^ 2 = 0 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i))
      nlinarith [sq_pos_of_pos hε]
    apply hv
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hs i
      (Finset.mem_univ i)
    simpa using this
  refine ⟨hdet, fun w => ?_⟩
  have hAw : A *ᵥ (A⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have := key (A⁻¹ *ᵥ w)
  rw [hAw] at this
  simp only [Real.norm_eq_abs, sq_abs]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ht2 : 16 / ε ^ 2 ≤ t ^ 2 := by
    have : (4 / ε) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
    rw [div_pow] at this
    norm_num at this
    exact this
  have hw0 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : ∑ i, (A⁻¹ *ᵥ w) i ^ 2 ≤ 16 / ε ^ 2 * ∑ i, w i ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc ∑ i, (A⁻¹ *ᵥ w) i ^ 2 ≤ 16 / ε ^ 2 * ∑ i, w i ^ 2 := h3
    _ ≤ t ^ 2 * ∑ i, w i ^ 2 := mul_le_mul_of_nonneg_right ht2 hw0

/-- The Poincaré inequality along paths to the root of §37.4.3: if every point of `C` reaches
the root in `n` steps of `par` inside `C`, and the weights along each path stay above `λ` times
the weight at its start, then `λ² Σ_C a²β² ≤ n² |C|` times the edge form with weights `a_x a_y`,
for `β` vanishing at the root. -/
private theorem deform_poincare (C Ω : Finset Plane) (hCΩ : C ⊆ Ω) (par : Plane → Plane) (n : ℕ)
    (hpar0 : par 0 = 0) (hparC : ∀ x ∈ C, par x ∈ C)
    (hadj : ∀ x ∈ C, x ≠ 0 → planeAdj x (par x)) (hn : ∀ x ∈ C, par^[n] x = 0)
    (a β : Plane → ℝ) (ha : ∀ x, 0 ≤ a x) (lam : ℝ) (hlam : 0 < lam)
    (hpath : ∀ x ∈ C, ∀ k, lam * a x ≤ a (par^[k] x)) (hβ0 : β 0 = 0) :
    lam ^ 2 * ∑ x ∈ C, a x ^ 2 * β x ^ 2 ≤ ((n : ℝ) ^ 2 * C.card) *
      ∑ x ∈ Ω, ∑ y ∈ Ω, (if planeAdj x y ∧ x ∈ C ∧ y ∈ C then
        a x * a y * (β x - β y) ^ 2 else 0) := by
  set G : Plane → ℝ := fun b => a b * a (par b) * (β b - β (par b)) ^ 2 with hG
  have hG0 : ∀ b, 0 ≤ G b := fun b => by
    simp only [hG]; exact mul_nonneg (mul_nonneg (ha _) (ha _)) (sq_nonneg _)
  have hiterC : ∀ x ∈ C, ∀ k, par^[k] x ∈ C := by
    intro x hx k
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hparC _ ih
  have hT0 : ∀ x y : Plane, 0 ≤ (if planeAdj x y ∧ x ∈ C ∧ y ∈ C then
      a x * a y * (β x - β y) ^ 2 else 0) := by
    intro x y; split_ifs
    · exact mul_nonneg (mul_nonneg (ha _) (ha _)) (sq_nonneg _)
    · exact le_rfl
  -- one starting point
  have hone : ∀ x ∈ C, lam ^ 2 * (a x ^ 2 * β x ^ 2) ≤
      n * ∑ k ∈ Finset.range n, G (par^[k] x) := by
    intro x hx
    have htel : β x = ∑ k ∈ Finset.range n, (β (par^[k] x) - β (par^[k + 1] x)) := by
      rw [Finset.sum_range_sub', Function.iterate_zero, id, hn x hx, hβ0, sub_zero]
    have hcs : β x ^ 2 ≤ n * ∑ k ∈ Finset.range n, (β (par^[k] x) - β (par^[k + 1] x)) ^ 2 := by
      rw [htel]
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
        (fun k => β (par^[k] x) - β (par^[k + 1] x))
      simpa using this
    have hterm : ∀ k ∈ Finset.range n, lam ^ 2 * a x ^ 2 *
        (β (par^[k] x) - β (par^[k + 1] x)) ^ 2 ≤ G (par^[k] x) := by
      intro k _
      simp only [hG]
      rw [← Function.iterate_succ_apply' par k x]
      have h1 := hpath x hx k
      have h2 := hpath x hx (k + 1)
      have h0 : 0 ≤ lam * a x := mul_nonneg hlam.le (ha x)
      have : lam ^ 2 * a x ^ 2 ≤ a (par^[k] x) * a (par^[k + 1] x) := by
        rw [show lam ^ 2 * a x ^ 2 = (lam * a x) * (lam * a x) by ring]
        exact mul_le_mul h1 h2 h0 (le_trans h0 h1)
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    calc lam ^ 2 * (a x ^ 2 * β x ^ 2) = lam ^ 2 * a x ^ 2 * β x ^ 2 := by ring
      _ ≤ lam ^ 2 * a x ^ 2 *
          (n * ∑ k ∈ Finset.range n, (β (par^[k] x) - β (par^[k + 1] x)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = n * ∑ k ∈ Finset.range n, lam ^ 2 * a x ^ 2 *
          (β (par^[k] x) - β (par^[k + 1] x)) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ n * ∑ k ∈ Finset.range n, G (par^[k] x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
  -- summing over starting points
  have hSG : ∑ b ∈ C, G b ≤ ∑ x ∈ Ω, ∑ y ∈ Ω, (if planeAdj x y ∧ x ∈ C ∧ y ∈ C then
      a x * a y * (β x - β y) ^ 2 else 0) := by
    calc ∑ b ∈ C, G b ≤ ∑ b ∈ C, ∑ y ∈ Ω, (if planeAdj b y ∧ b ∈ C ∧ y ∈ C then
          a b * a y * (β b - β y) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun b hb => ?_
          by_cases hb0 : b = 0
          · subst hb0
            simp only [hG, hpar0, sub_self]
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
            exact Finset.sum_nonneg fun y _ => hT0 _ _
          · have hpb := hparC b hb
            have := Finset.single_le_sum (fun y _ => hT0 b y) (hCΩ hpb)
            rw [ite_eq_left ⟨hadj b hb hb0, hb, hpb⟩] at this
            exact this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hCΩ
          (fun x _ _ => Finset.sum_nonneg fun y _ => hT0 _ _)
  calc lam ^ 2 * ∑ x ∈ C, a x ^ 2 * β x ^ 2 = ∑ x ∈ C, lam ^ 2 * (a x ^ 2 * β x ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ x ∈ C, n * ∑ k ∈ Finset.range n, G (par^[k] x) := Finset.sum_le_sum hone
    _ ≤ ∑ x ∈ C, n * ∑ k ∈ Finset.range n, ∑ b ∈ C, G b := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        exact Finset.single_le_sum (fun b _ => hG0 b) (hiterC x hx k)
    _ = ((n : ℝ) ^ 2 * C.card) * ∑ b ∈ C, G b := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSG (by positivity)

/-! ### The conjugated matrices and their derivatives -/

/-- The diagonal of `D_φ(z) D_φ(0)⁻¹` of §37.4.3: `e^{z f_t}` on the core and `1` on the
shell. -/
def deform_fac (L : ℕ) (E α z : ℝ) (x : Plane) : ℝ :=
  if x ∈ coreSet L then Real.exp (z * signF E α (x.1 + x.2)) else 1

/-- The `z`-derivative of `deform_fac`. -/
def deform_facD (L : ℕ) (E α z : ℝ) (x : Plane) : ℝ :=
  if x ∈ coreSet L then signF E α (x.1 + x.2) * Real.exp (z * signF E α (x.1 + x.2)) else 0

/-- The matrix `D_φ(0)⁻¹ Q(z) D_φ(0)⁻¹` of §37.4.3 on `J`, where `Q(z) = -D_φ(z) A(z) D_φ(z)`. -/
def deform_conj (L : ℕ) (B E α z : ℝ) : Matrix (punctSet L) (punctSet L) ℝ :=
  Matrix.of fun x y => -(deform_fac L E α z x * defMat L B E α z x y * deform_fac L E α z y)

/-- The matrix `D_φ(0)⁻¹ Q₀(z) D_φ(0)⁻¹` of §37.4.3 on `C ∖ {0}`, where
`Q₀(z) = -D_φ(z) A₀(z) D_φ(z)`. -/
def deform_conjCore (L : ℕ) (B E α z : ℝ) :
    Matrix ((coreSet L).erase 0) ((coreSet L).erase 0) ℝ :=
  Matrix.of fun x y => -(deform_fac L E α z x * defMatCore L B E α z x y * deform_fac L E α z y)

/-- The kernel on the plane of the `z`-derivative of `deform_conj`. -/
def deform_ker (L : ℕ) (B E α z : ℝ) (x y : Plane) : ℝ :=
  if x = y then
    (if x ∈ coreSet L then
      (nbrSum (fun w => profile B E α w *
          (signF E α (w.1 + w.2) * Real.exp (z * signF E α (w.1 + w.2)))) x *
          Real.exp (z * signF E α (x.1 + x.2)) +
        nbrSum (fun w => profile B E α w * Real.exp (z * signF E α (w.1 + w.2))) x *
          (signF E α (x.1 + x.2) * Real.exp (z * signF E α (x.1 + x.2)))) / profile B E α x
    else (L : ℝ) ^ 6)
  else -(deform_facD L E α z x * (if planeAdj x y then 1 else 0) * deform_fac L E α z y +
    deform_fac L E α z x * (if planeAdj x y then 1 else 0) * deform_facD L E α z y)

/-- The kernel on the plane of the `z`-derivative of `deform_conjCore`. -/
def deform_kerCore (L : ℕ) (B E α z : ℝ) (x y : Plane) : ℝ :=
  if x = y then
    (nbrSum (fun w => if w ∈ coreSet L then profile B E α w *
        (signF E α (w.1 + w.2) * Real.exp (z * signF E α (w.1 + w.2))) else 0) x *
        Real.exp (z * signF E α (x.1 + x.2)) +
      nbrSum (fun w => if w ∈ coreSet L then
        profile B E α w * Real.exp (z * signF E α (w.1 + w.2)) else 0) x *
        (signF E α (x.1 + x.2) * Real.exp (z * signF E α (x.1 + x.2)))) / profile B E α x
  else -(deform_facD L E α z x * (if planeAdj x y then 1 else 0) * deform_fac L E α z y +
    deform_fac L E α z x * (if planeAdj x y then 1 else 0) * deform_facD L E α z y)

/-- No point is adjacent to itself. -/
private theorem deform_not_adj_self (x : Plane) : ¬ planeAdj x x := by
  unfold planeAdj; simp

/-- The entries of `A(z)`. -/
private theorem deform_defMat_apply (L : ℕ) (B E α z : ℝ) (x y : punctSet L) :
    defMat L B E α z x y = (if planeAdj (x : Plane) y then 1 else 0) +
      (if x = y then defPot L B E α z x - E else 0) := by
  unfold defMat cellMat cellAdj
  by_cases h : x = y
  · subst h
    simp [deform_not_adj_self]
  · simp [h]

/-- The entries of `A₀(z)`. -/
private theorem deform_defMatCore_apply (L : ℕ) (B E α z : ℝ) (x y : (coreSet L).erase 0) :
    defMatCore L B E α z x y = (if planeAdj (x : Plane) y then 1 else 0) +
      (if x = y then defPotCore L B E α z x - E else 0) := by
  unfold defMatCore cellAdj
  by_cases h : x = y
  · subst h
    simp [deform_not_adj_self]
  · simp [h]

/-- `deform_conj` is symmetric. -/
private theorem deform_conj_symm (L : ℕ) (B E α z : ℝ) : (deform_conj L B E α z).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [deform_conj, Matrix.of_apply, star_trivial, deform_defMat_apply]
  have h1 : planeAdj (y : Plane) x ↔ planeAdj (x : Plane) y :=
    ⟨deform_adj_symm _ _, deform_adj_symm _ _⟩
  by_cases h : x = y
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp only [h1]
    ring

/-- `deform_conjCore` is symmetric. -/
private theorem deform_conjCore_symm (L : ℕ) (B E α z : ℝ) :
    (deform_conjCore L B E α z).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [deform_conjCore, Matrix.of_apply, star_trivial, deform_defMatCore_apply]
  have h1 : planeAdj (y : Plane) x ↔ planeAdj (x : Plane) y :=
    ⟨deform_adj_symm _ _, deform_adj_symm _ _⟩
  by_cases h : x = y
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp only [h1]
    ring

/-- The derivative of `w ↦ c e^{wk}`. -/
private theorem deform_hasDerivAt_exp (c k z : ℝ) :
    HasDerivAt (fun w => c * Real.exp (w * k)) (c * (k * Real.exp (z * k))) z := by
  have := ((hasDerivAt_mul_const k).exp).const_mul c (x := z)
  convert this using 1
  ring

/-- The derivative of `deform_fac`. -/
private theorem deform_fac_hasDerivAt (L : ℕ) (E α z : ℝ) (x : Plane) :
    HasDerivAt (fun w => deform_fac L E α w x) (deform_facD L E α z x) z := by
  unfold deform_fac deform_facD
  split_ifs
  · simpa using deform_hasDerivAt_exp 1 (signF E α (x.1 + x.2)) z
  · exact hasDerivAt_const _ _

/-- Derivatives of neighbour sums. -/
private theorem deform_nbrSum_hasDerivAt (g : ℝ → Plane → ℝ) (g' : Plane → ℝ) (x : Plane) (z : ℝ)
    (h : ∀ y, HasDerivAt (fun w => g w y) (g' y) z) :
    HasDerivAt (fun w => nbrSum (g w) x) (nbrSum g' x) z := by
  unfold nbrSum
  exact (((h _).add (h _)).add (h _)).add (h _)

/-- The derivative of the entries of `deform_conj`. -/
private theorem deform_conj_hasDerivAt (L : ℕ) (B E α : ℝ)
    (hφ : ∀ x ∈ coreSet L, profile B E α x ≠ 0)
    (z : ℝ) (x y : punctSet L) :
    HasDerivAt (fun w => deform_conj L B E α w x y) (deform_ker L B E α z x y) z := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hC : (x : Plane) ∈ coreSet L
    · have hfun : (fun w => deform_conj L B E α w x x) = fun w =>
          nbrSum (fun v => profile B E α v * Real.exp (w * signF E α (v.1 + v.2))) x *
            Real.exp (w * signF E α ((x : Plane).1 + (x : Plane).2)) / profile B E α x := by
        funext w
        simp only [deform_conj, Matrix.of_apply, deform_defMat_apply, deform_not_adj_self,
          ite_true, ite_false, zero_add, defPot, hC, deform_fac, defProfile, nbrSum]
        have he := (Real.exp_pos (w * signF E α ((x : Plane).1 + (x : Plane).2))).ne'
        have hp := hφ x hC
        field_simp
        ring
      rw [hfun]
      have hN := deform_nbrSum_hasDerivAt
        (fun w v => profile B E α v * Real.exp (w * signF E α (v.1 + v.2)))
        (fun v => profile B E α v * (signF E α (v.1 + v.2) * Real.exp (z * signF E α (v.1 + v.2))))
        x z (fun v => deform_hasDerivAt_exp _ _ z)
      have hE := deform_hasDerivAt_exp 1 (signF E α ((x : Plane).1 + (x : Plane).2)) z
      simp only [one_mul] at hE
      have := (hN.mul hE).div_const (profile B E α x)
      convert this using 1
      simp only [deform_ker, ite_true, hC]
    · have hfun : (fun w => deform_conj L B E α w x x) = fun w => (L : ℝ) ^ 6 * w + E := by
        funext w
        simp only [deform_conj, Matrix.of_apply, deform_defMat_apply, deform_not_adj_self,
          ite_true, ite_false, zero_add, defPot, hC, deform_fac]
        ring
      rw [hfun]
      exact (((hasDerivAt_id z).const_mul ((L : ℝ) ^ 6)).add_const E).congr_deriv
        (by simp [deform_ker, hC])
  · have hfun : (fun w => deform_conj L B E α w x y) = fun w =>
        -(deform_fac L E α w x * (if planeAdj (x : Plane) y then 1 else 0) *
          deform_fac L E α w y) := by
      funext w
      simp only [deform_conj, Matrix.of_apply, deform_defMat_apply, hxy, ite_false, add_zero]
    rw [hfun]
    have := (((deform_fac_hasDerivAt L E α z x).mul_const
      (if planeAdj (x : Plane) y then (1 : ℝ) else 0)).mul (deform_fac_hasDerivAt L E α z y)).neg
    convert this using 1
    have : (x : Plane) ≠ y := fun h => hxy (Subtype.ext h)
    simp only [deform_ker, this, ite_false]

/-- The derivative of the entries of `deform_conjCore`. -/
private theorem deform_conjCore_hasDerivAt (L : ℕ) (B E α : ℝ)
    (hφ : ∀ x ∈ coreSet L, profile B E α x ≠ 0) (z : ℝ) (x y : (coreSet L).erase 0) :
    HasDerivAt (fun w => deform_conjCore L B E α w x y) (deform_kerCore L B E α z x y) z := by
  have hxC : (x : Plane) ∈ coreSet L := Finset.mem_of_mem_erase x.property
  by_cases hxy : x = y
  · subst hxy
    have hfun : (fun w => deform_conjCore L B E α w x x) = fun w =>
        nbrSum (fun v => if v ∈ coreSet L then
          profile B E α v * Real.exp (w * signF E α (v.1 + v.2)) else 0) x *
          Real.exp (w * signF E α ((x : Plane).1 + (x : Plane).2)) / profile B E α x := by
      funext w
      simp only [deform_conjCore, Matrix.of_apply, deform_defMatCore_apply, deform_not_adj_self,
        ite_true, ite_false, zero_add, defPotCore, hxC, deform_fac, defProfile, nbrSum]
      have he := (Real.exp_pos (w * signF E α ((x : Plane).1 + (x : Plane).2))).ne'
      have hp := hφ x hxC
      field_simp
      ring
    rw [hfun]
    have hN := deform_nbrSum_hasDerivAt
      (fun w v => if v ∈ coreSet L then profile B E α v * Real.exp (w * signF E α (v.1 + v.2))
        else 0)
      (fun v => if v ∈ coreSet L then profile B E α v *
        (signF E α (v.1 + v.2) * Real.exp (z * signF E α (v.1 + v.2))) else 0)
      x z (fun v => by
        by_cases hv : v ∈ coreSet L
        · simp only [hv, ite_true]; exact deform_hasDerivAt_exp _ _ z
        · simp only [hv, ite_false]; exact hasDerivAt_const _ _)
    have hE := deform_hasDerivAt_exp 1 (signF E α ((x : Plane).1 + (x : Plane).2)) z
    simp only [one_mul] at hE
    have := (hN.mul hE).div_const (profile B E α x)
    convert this using 1
    simp only [deform_kerCore, ite_true]
  · have hfun : (fun w => deform_conjCore L B E α w x y) = fun w =>
        -(deform_fac L E α w x * (if planeAdj (x : Plane) y then 1 else 0) *
          deform_fac L E α w y) := by
      funext w
      simp only [deform_conjCore, Matrix.of_apply, deform_defMatCore_apply, hxy, ite_false,
        add_zero]
    rw [hfun]
    have := (((deform_fac_hasDerivAt L E α z x).mul_const
      (if planeAdj (x : Plane) y then (1 : ℝ) else 0)).mul (deform_fac_hasDerivAt L E α z y)).neg
    convert this using 1
    have : (x : Plane) ≠ y := fun h => hxy (Subtype.ext h)
    simp only [deform_kerCore, this, ite_false]

/-! ### Membership in the core and the cell -/

/-- Membership in `C`. -/
private theorem deform_mem_core (L : ℕ) (x : Plane) :
    x ∈ coreSet L ↔ x.1.natAbs ≤ L ∧ x.2.natAbs ≤ L := by
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Points with both coordinates at most `L + 1` lie in `Ω`. -/
private theorem deform_mem_cell (L : ℕ) (hL : 1 ≤ L) (x : Plane) (h1 : x.1.natAbs ≤ L + 1)
    (h2 : x.2.natAbs ≤ L + 1) : x ∈ cellSet L := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- `|x|_∞` in coordinates. -/
private theorem deform_planeDist (x : Plane) :
    planeDist x 0 = max x.1.natAbs x.2.natAbs := by
  simp [planeDist]

/-- `C ⊆ Ω`. -/
private theorem deform_core_sub (L : ℕ) (hL : 1 ≤ L) : coreSet L ⊆ cellSet L := by
  intro x hx
  rw [deform_mem_core] at hx
  exact deform_mem_cell L hL x (by omega) (by omega)

/-- The neighbours of a core point lie in `Ω` and within `|·|_∞ ≤ L + 1`. -/
private theorem deform_adj_core (L : ℕ) (hL : 1 ≤ L) (x y : Plane) (hx : x ∈ coreSet L)
    (hxy : planeAdj x y) : y ∈ cellSet L ∧ planeDist y 0 ≤ L + 1 := by
  rw [deform_mem_core] at hx
  unfold planeAdj at hxy
  refine ⟨deform_mem_cell L hL y (by omega) (by omega), ?_⟩
  rw [deform_planeDist]
  omega

/-- The four neighbours of a core point lie in `Ω`. -/
private theorem deform_nbrs_cell (L : ℕ) (hL : 1 ≤ L) (x : Plane) (hx : x ∈ coreSet L) :
    x + (1, 0) ∈ cellSet L ∧ x - (1, 0) ∈ cellSet L ∧ x + (0, 1) ∈ cellSet L ∧
      x - (0, 1) ∈ cellSet L := by
  refine ⟨(deform_adj_core L hL x _ hx ?_).1, (deform_adj_core L hL x _ hx ?_).1,
    (deform_adj_core L hL x _ hx ?_).1, (deform_adj_core L hL x _ hx ?_).1⟩ <;>
  · rw [deform_adj_iff]; simp

/-- Core points satisfy `|x|_∞ ≤ L + 1`. -/
private theorem deform_core_dist (L : ℕ) (x : Plane) (hx : x ∈ coreSet L) :
    planeDist x 0 ≤ L + 1 := by
  rw [deform_mem_core] at hx
  rw [deform_planeDist]
  omega

/-- `|t| ≤ 2L` on the core. -/
private theorem deform_core_t (L : ℕ) (x : Plane) (hx : x ∈ coreSet L) :
    |((x.1 + x.2 : ℤ) : ℝ)| ≤ 2 * L := by
  rw [deform_mem_core] at hx
  have : |x.1 + x.2| ≤ 2 * (L : ℤ) := by rw [abs_le]; omega
  exact_mod_cast this

/-! ### The kernels in terms of edge weights -/

/-- The edge weight `φ_x φ_y (f_{t_x} + f_{t_y}) e^{z f_{t_x}} e^{z f_{t_y}}` of §37.4.3; on
lattice edges it equals `|φ_x(z) φ_y(z)|`. -/
def deform_W (B E α z : ℝ) (x y : Plane) : ℝ :=
  profile B E α x * profile B E α y * (signF E α (x.1 + x.2) + signF E α (y.1 + y.2)) *
    (Real.exp (z * signF E α (x.1 + x.2)) * Real.exp (z * signF E α (y.1 + y.2)))

/-- The off-diagonal entry `-(e'_x e_y + e_x e'_y)` of the derivative kernels, with `e` given
by `deform_fac` and `e'` by `deform_facD`. -/
def deform_K (L : ℕ) (E α z : ℝ) (x y : Plane) : ℝ :=
  -(deform_facD L E α z x * deform_fac L E α z y + deform_fac L E α z x * deform_facD L E α z y)

/-- On lattice edges the weight is `|φ_x(z)| |φ_y(z)|`. -/
private theorem deform_W_adj (B E α z : ℝ) (x y : Plane) (hxy : planeAdj x y) :
    deform_W B E α z x y = |defProfile B E α z x| * |defProfile B E α z y| := by
  have := deform_signF_adj B E α x y hxy
  unfold deform_W defProfile
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    show profile B E α x * profile B E α y * (signF E α (x.1 + x.2) + signF E α (y.1 + y.2)) *
      (Real.exp (z * signF E α (x.1 + x.2)) * Real.exp (z * signF E α (y.1 + y.2))) =
      ((signF E α (x.1 + x.2) + signF E α (y.1 + y.2)) * (profile B E α x * profile B E α y)) *
      (Real.exp (z * signF E α (x.1 + x.2)) * Real.exp (z * signF E α (y.1 + y.2))) by ring,
    this, abs_mul]
  ring

/-- The weight is symmetric. -/
private theorem deform_W_symm (B E α z : ℝ) (x y : Plane) :
    deform_W B E α z y x = deform_W B E α z x y := by
  unfold deform_W; ring

/-- `deform_K` is symmetric. -/
private theorem deform_K_symm (L : ℕ) (E α z : ℝ) (x y : Plane) :
    deform_K L E α z y x = deform_K L E α z x y := by
  unfold deform_K; ring

/-- The diagonal of `deform_ker` at a core point as a sum of edge weights. -/
private theorem deform_ker_diag (L : ℕ) (hL : 1 ≤ L) (B E α z : ℝ) (x : Plane)
    (hx : x ∈ coreSet L) (hφ : profile B E α x ≠ 0) :
    deform_ker L B E α z x x = ∑ y ∈ cellSet L,
      (if planeAdj x y then deform_W B E α z x y / profile B E α x ^ 2 else 0) := by
  rw [deform_nbrSum_eq _ _ _ (deform_nbrs_cell L hL x hx)]
  simp only [deform_ker, ite_true, hx, nbrSum, deform_W]
  field_simp
  ring

/-- The diagonal of `deform_kerCore` at a core point as a sum of edge weights. -/
private theorem deform_kerCore_diag (L : ℕ) (hL : 1 ≤ L) (B E α z : ℝ) (x : Plane)
    (hx : x ∈ coreSet L) (hφ : profile B E α x ≠ 0) :
    deform_kerCore L B E α z x x = ∑ y ∈ cellSet L, (if planeAdj x y then
      (if y ∈ coreSet L then deform_W B E α z x y / profile B E α x ^ 2 else 0) else 0) := by
  rw [deform_nbrSum_eq _ _ _ (deform_nbrs_cell L hL x hx)]
  have key : ∀ y : Plane, ((if y ∈ coreSet L then profile B E α y *
      (signF E α (y.1 + y.2) * Real.exp (z * signF E α (y.1 + y.2))) else 0) *
        Real.exp (z * signF E α (x.1 + x.2)) +
      (if y ∈ coreSet L then profile B E α y * Real.exp (z * signF E α (y.1 + y.2)) else 0) *
        (signF E α (x.1 + x.2) * Real.exp (z * signF E α (x.1 + x.2)))) / profile B E α x =
      (if y ∈ coreSet L then deform_W B E α z x y / profile B E α x ^ 2 else 0) := by
    intro y
    split_ifs
    · unfold deform_W; field_simp; ring
    · simp
  simp only [deform_kerCore, ite_true, nbrSum]
  rw [← key (x + (1, 0)), ← key (x - (1, 0)), ← key (x + (0, 1)), ← key (x - (0, 1))]
  ring

/-- Off the diagonal, `deform_ker` is the adjacency times `deform_K`. -/
private theorem deform_ker_off (L : ℕ) (B E α z : ℝ) (x y : Plane) (h : x ≠ y) :
    deform_ker L B E α z x y = if planeAdj x y then deform_K L E α z x y else 0 := by
  simp only [deform_ker, deform_K, h, ite_false]
  split_ifs <;> ring

/-- Off the diagonal, `deform_kerCore` is the adjacency times `deform_K`. -/
private theorem deform_kerCore_off (L : ℕ) (B E α z : ℝ) (x y : Plane) (h : x ≠ y) :
    deform_kerCore L B E α z x y = if planeAdj x y then deform_K L E α z x y else 0 := by
  simp only [deform_kerCore, deform_K, h, ite_false]
  split_ifs <;> ring

/-- A double sum of a kernel that vanishes off the diagonal and the edges, for a function
supported in `S ⊆ Ω`. -/
private theorem deform_double_sum (S Ω : Finset Plane) (hS : S ⊆ Ω) (U : Plane → ℝ)
    (hU : ∀ x, x ∉ S → U x = 0) (K : Plane → Plane → ℝ)
    (hK : ∀ x y, x ≠ y → ¬ planeAdj x y → K x y = 0) :
    ∑ x ∈ S, ∑ y ∈ S, U x * K x y * U y = ∑ x ∈ Ω, (U x * K x x * U x +
      ∑ y ∈ Ω, (if planeAdj x y then U x * K x y * U y else 0)) := by
  have h1 : ∑ x ∈ S, ∑ y ∈ S, U x * K x y * U y = ∑ x ∈ Ω, ∑ y ∈ Ω, U x * K x y * U y := by
    rw [Finset.sum_subset hS (fun x _ hx => by simp [hU x hx])]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_subset hS (fun y _ hy => by simp [hU y hy])
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h2 : ∀ y, U x * K x y * U y = (if x = y then U x * K x x * U x else 0) +
      (if planeAdj x y then U x * K x y * U y else 0) := by
    intro y
    by_cases hxy : x = y
    · subst hxy; simp [deform_not_adj_self]
    · by_cases ha : planeAdj x y
      · simp [hxy, ha]
      · simp [hxy, ha, hK x y hxy ha]
  rw [Finset.sum_congr rfl (fun y _ => h2 y), Finset.sum_add_distrib, Finset.sum_ite_eq,
    ite_eq_left hx]


/-! ### The slope of the conjugated matrices, (37.15) -/

/-- The crossing estimate: `W A² - 2PAV ≥ -ρV²` when `W > 0` and `P² ≤ ρW`. -/
private theorem deform_cross (W P A V ρ : ℝ) (hW : 0 < W) (hP : P ^ 2 ≤ ρ * W) :
    -(ρ * V ^ 2) ≤ W * A ^ 2 - 2 * P * A * V := by
  have h1 : W * (W * A ^ 2 - 2 * P * A * V + ρ * V ^ 2) =
      (W * A - P * V) ^ 2 + (ρ * W - P ^ 2) * V ^ 2 := by ring
  have h2 : 0 ≤ (W * A - P * V) ^ 2 + (ρ * W - P ^ 2) * V ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have h3 : 0 ≤ W * A ^ 2 - 2 * P * A * V + ρ * V ^ 2 := by
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg hW h
    linarith
  linarith

/-- A double sum equals half its symmetrization. -/
private theorem deform_sym2 (S : Finset Plane) (T : Plane → Plane → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, T x y = (∑ x ∈ S, ∑ y ∈ S, (T x y + T y x)) / 2 := by
  have h1 : ∑ x ∈ S, ∑ y ∈ S, T y x = ∑ x ∈ S, ∑ y ∈ S, T x y := Finset.sum_comm
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_add_distrib), Finset.sum_add_distrib, h1]
  ring

/-- The core edge term `|φ_x(z)| |φ_y(z)| (U_x/φ_x - U_y/φ_y)²` of (37.15). -/
def deform_G (L : ℕ) (B E α z : ℝ) (U : Plane → ℝ) (x y : Plane) : ℝ :=
  if planeAdj x y ∧ x ∈ coreSet L ∧ y ∈ coreSet L then
    |defProfile B E α z x| * |defProfile B E α z y| *
      (U x / profile B E α x - U y / profile B E α y) ^ 2
  else 0

/-- The edge term of the derivative form of `deform_conj` at the ordered edge `(x, y)`. -/
def deform_T (L : ℕ) (B E α z : ℝ) (U : Plane → ℝ) (x y : Plane) : ℝ :=
  if planeAdj x y then
    (if x ∈ coreSet L then deform_W B E α z x y * (U x / profile B E α x) ^ 2 else 0) +
      U x * deform_K L E α z x y * U y
  else 0

/-- The edge term of the derivative form of `deform_conjCore` at the ordered edge `(x, y)`. -/
def deform_TCore (L : ℕ) (B E α z : ℝ) (U : Plane → ℝ) (x y : Plane) : ℝ :=
  if planeAdj x y then
    (if y ∈ coreSet L then deform_W B E α z x y * (U x / profile B E α x) ^ 2 else 0) +
      U x * deform_K L E α z x y * U y
  else 0

/-- The Poincaré inequality (37.15) along the paths `deform_par`: the core form with weights
`|φ_x(z) φ_y(z)|` dominates `λ²/(4 (2L)² |C|) Σ_C U²`, for `U` vanishing at the root. -/
private theorem deform_poinc (L : ℕ) (hL : 1 ≤ L) (B E α z lam : ℝ) (hlam : 0 < lam)
    (hφ : ∀ x ∈ coreSet L, profile B E α x ≠ 0)
    (he : ∀ x ∈ coreSet L, 1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)))
    (hpath : ∀ x ∈ coreSet L, ∀ k : ℕ,
      lam * |defProfile B E α z x| ≤ |defProfile B E α z (deform_par^[k] x)|)
    (U : Plane → ℝ) (hU0 : U 0 = 0) :
    lam ^ 2 / (4 * ((2 * L) ^ 2 * (coreSet L).card)) * ∑ x ∈ coreSet L, U x ^ 2 ≤
      ∑ x ∈ cellSet L, ∑ y ∈ cellSet L, deform_G L B E α z U x y := by
  have hP := deform_poincare (coreSet L) (cellSet L) (deform_core_sub L hL) deform_par (2 * L)
    ((deform_par_step 0).1 rfl) (fun x hx => deform_par_mem L x hx)
    (fun x _ hx0 => deform_par_adj x hx0)
    (fun x hx => deform_par_iter_zero (2 * L) x (by rw [deform_mem_core] at hx; omega))
    (fun x => |defProfile B E α z x|) (fun x => U x / profile B E α x) (fun x => abs_nonneg _)
    lam hlam hpath (by simp [hU0])
  have hcard : (0 : ℝ) < (2 * L) ^ 2 * (coreSet L).card := by
    have : 0 < (coreSet L).card := Finset.card_pos.mpr ⟨0, by rw [deform_mem_core]; simp⟩
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have hlow : ∑ x ∈ coreSet L, U x ^ 2 ≤
      4 * ∑ x ∈ coreSet L, |defProfile B E α z x| ^ 2 * (U x / profile B E α x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hφx := hφ x hx
    have hex := he x hx
    rw [sq_abs, defProfile, mul_pow, div_pow]
    field_simp
    have h4 : 1 / 4 ≤ Real.exp (z * signF E α (x.1 + x.2)) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (U x))]
  have hG : ∑ x ∈ cellSet L, ∑ y ∈ cellSet L, deform_G L B E α z U x y =
      ∑ x ∈ cellSet L, ∑ y ∈ cellSet L, (if planeAdj x y ∧ x ∈ coreSet L ∧ y ∈ coreSet L then
        |defProfile B E α z x| * |defProfile B E α z y| *
          (U x / profile B E α x - U y / profile B E α y) ^ 2 else 0) := rfl
  rw [hG]
  push_cast at hP
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [hP, hlow, sq_nonneg lam]

/-- The identity on core edges: the two ordered edge terms add up to the core edge term. -/
private theorem deform_edge_core (L : ℕ) (B E α z : ℝ) (U : Plane → ℝ) (x y : Plane)
    (hxy : planeAdj x y) (hx : x ∈ coreSet L) (hy : y ∈ coreSet L)
    (hφx : profile B E α x ≠ 0) (hφy : profile B E α y ≠ 0) :
    (deform_W B E α z x y * (U x / profile B E α x) ^ 2 + U x * deform_K L E α z x y * U y) +
      (deform_W B E α z y x * (U y / profile B E α y) ^ 2 + U y * deform_K L E α z y x * U x) =
      |defProfile B E α z x| * |defProfile B E α z y| *
        (U x / profile B E α x - U y / profile B E α y) ^ 2 := by
  rw [← deform_W_adj B E α z x y hxy, deform_W_symm, deform_K_symm]
  simp only [deform_K, deform_fac, deform_facD, hx, hy, ite_true, deform_W]
  field_simp
  ring

/-- The crossing estimate on an edge from `x ∈ C` to `y ∉ C`: the two ordered edge terms are at
least `-16 C L³ U_y²`. -/
private theorem deform_edge_cross (L : ℕ) (hL : 1 ≤ L) (B E α z Cp : ℝ)
    (hφ : ∀ x : Plane, planeDist x 0 ≤ L + 1 → profile B E α x ≠ 0)
    (hratio : ∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
      |profile B E α y| ≤ Cp * L * |profile B E α x|)
    (he : ∀ x : Plane, planeDist x 0 ≤ L + 1 →
      1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)) ∧ Real.exp (z * signF E α (x.1 + x.2)) ≤ 2)
    (hF : ∀ x ∈ coreSet L, |signF E α (x.1 + x.2)| ≤ 2 * L)
    (U : Plane → ℝ) (p q : Plane) (hpq : planeAdj p q) (hp : p ∈ coreSet L) (hq : q ∉ coreSet L) :
    -(16 * Cp * (L : ℝ) ^ 3 * U q ^ 2) ≤
      deform_W B E α z p q * (U p / profile B E α p) ^ 2 + U p * deform_K L E α z p q * U q +
        U q * deform_K L E α z q p * U p := by
  have hdp := deform_core_dist L p hp
  have hdq := (deform_adj_core L hL p q hp hpq).2
  have hφp := hφ p hdp
  have hφq := hφ q hdq
  have hep := he p hdp
  have heq := he q hdq
  have hFp := hF p hp
  have hrat := hratio q p hdq hdp (deform_adj_symm p q hpq)
  set ep := Real.exp (z * signF E α (p.1 + p.2)) with hep_def
  set eq' := Real.exp (z * signF E α (q.1 + q.2)) with heq_def
  set P := signF E α (p.1 + p.2) * ep * profile B E α p with hP
  have hep0 : 0 < ep := Real.exp_pos _
  have heq0 : 0 < eq' := Real.exp_pos _
  have hWe : deform_W B E α z p q = |profile B E α p| * ep * (|profile B E α q| * eq') := by
    rw [deform_W_adj B E α z p q hpq, defProfile, defProfile, abs_mul, abs_mul,
      abs_of_pos hep0, abs_of_pos heq0]
  have hWpos : 0 < deform_W B E α z p q := by
    rw [hWe]
    have : 0 < |profile B E α p| := abs_pos.mpr hφp
    have : 0 < |profile B E α q| := abs_pos.mpr hφq
    positivity
  have hPW : P ^ 2 ≤ 16 * Cp * (L : ℝ) ^ 3 * deform_W B E α z p q := by
    rw [hWe]
    have hF2 : signF E α (p.1 + p.2) ^ 2 ≤ (2 * L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hFp 2
    have h1 : P ^ 2 = signF E α (p.1 + p.2) ^ 2 * ep * (ep * |profile B E α p| *
        |profile B E α p|) := by
      rw [hP, mul_pow, mul_pow, ← sq_abs (profile B E α p)]; ring
    have h2 : ep * |profile B E α p| * |profile B E α p| ≤
        ep * |profile B E α p| * (Cp * L * |profile B E α q|) :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    have h3 : signF E α (p.1 + p.2) ^ 2 * ep ≤ (2 * L) ^ 2 * 2 :=
      mul_le_mul hF2 hep.2 hep0.le (by positivity)
    have hCp0 : 0 ≤ Cp * L * |profile B E α q| := le_trans (abs_nonneg _) hrat
    rw [h1]
    calc signF E α (p.1 + p.2) ^ 2 * ep * (ep * |profile B E α p| * |profile B E α p|)
        ≤ (2 * L) ^ 2 * 2 * (ep * |profile B E α p| * (Cp * L * |profile B E α q|)) :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 8 * (L : ℝ) ^ 2 * (|profile B E α p| * ep) * (Cp * L * |profile B E α q|) := by ring
      _ ≤ 8 * (L : ℝ) ^ 2 * (|profile B E α p| * ep) *
          (Cp * L * |profile B E α q| * (2 * eq')) := by
          have h2e : 1 ≤ 2 * eq' := by linarith [heq.1]
          have hX : 0 ≤ 8 * (L : ℝ) ^ 2 * (|profile B E α p| * ep) := by positivity
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hCp0 h2e) hX
      _ = 16 * Cp * (L : ℝ) ^ 3 * (|profile B E α p| * ep * (|profile B E α q| * eq')) := by
          ring
  have hk1 : U p * deform_K L E α z p q * U q + U q * deform_K L E α z q p * U p =
      -(2 * P * (U p / profile B E α p) * U q) := by
    simp only [deform_K, deform_fac, deform_facD, hp, hq, ite_true, ite_false, hP, hep_def]
    field_simp
    ring
  rw [add_assoc, hk1]
  have := deform_cross (deform_W B E α z p q) P (U p / profile B E α p) (U q)
    (16 * Cp * (L : ℝ) ^ 3) hWpos hPW
  linarith

/-- The row identity for the derivative kernel of `deform_conj`. -/
private theorem deform_row (L : ℕ) (hL : 1 ≤ L) (B E α z : ℝ)
    (hφ : ∀ x ∈ coreSet L, profile B E α x ≠ 0) (U : Plane → ℝ) (x : Plane) :
    U x * deform_ker L B E α z x x * U x + ∑ y ∈ cellSet L,
      (if planeAdj x y then U x * deform_ker L B E α z x y * U y else 0) =
      (if x ∈ coreSet L then 0 else (L : ℝ) ^ 6 * U x ^ 2) +
        ∑ y ∈ cellSet L, deform_T L B E α z U x y := by
  have hoff : ∑ y ∈ cellSet L, (if planeAdj x y then U x * deform_ker L B E α z x y * U y else 0) =
      ∑ y ∈ cellSet L, (if planeAdj x y then U x * deform_K L E α z x y * U y else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : planeAdj x y
    · have hxy : x ≠ y := fun h => deform_not_adj_self x (h ▸ ha)
      rw [ite_eq_left ha, ite_eq_left ha, deform_ker_off L B E α z x y hxy, ite_eq_left ha]
    · rw [ite_eq_right ha, ite_eq_right ha]
  rw [hoff]
  unfold deform_T
  by_cases hxC : x ∈ coreSet L
  · have hφx := hφ x hxC
    rw [deform_ker_diag L hL B E α z x hxC hφx, ite_eq_left hxC, zero_add, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : planeAdj x y
    · simp only [ha, hxC, ite_true]
      field_simp
    · simp [ha]
  · have hK : deform_ker L B E α z x x = (L : ℝ) ^ 6 := by
      simp [deform_ker, hxC]
    rw [hK, ite_eq_right hxC]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp [hxC]

/-- The row identity for the derivative kernel of `deform_conjCore`, for `U` vanishing off `C`. -/
private theorem deform_row_core (L : ℕ) (hL : 1 ≤ L) (B E α z : ℝ)
    (hφ : ∀ x ∈ coreSet L, profile B E α x ≠ 0) (U : Plane → ℝ)
    (hUC : ∀ x, x ∉ coreSet L → U x = 0) (x : Plane) :
    U x * deform_kerCore L B E α z x x * U x + ∑ y ∈ cellSet L,
      (if planeAdj x y then U x * deform_kerCore L B E α z x y * U y else 0) =
      ∑ y ∈ cellSet L, deform_TCore L B E α z U x y := by
  have hoff : ∑ y ∈ cellSet L,
      (if planeAdj x y then U x * deform_kerCore L B E α z x y * U y else 0) =
      ∑ y ∈ cellSet L, (if planeAdj x y then U x * deform_K L E α z x y * U y else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : planeAdj x y
    · have hxy : x ≠ y := fun h => deform_not_adj_self x (h ▸ ha)
      rw [ite_eq_left ha, ite_eq_left ha, deform_kerCore_off L B E α z x y hxy, ite_eq_left ha]
    · rw [ite_eq_right ha, ite_eq_right ha]
  rw [hoff]
  unfold deform_TCore
  by_cases hxC : x ∈ coreSet L
  · have hφx := hφ x hxC
    rw [deform_kerCore_diag L hL B E α z x hxC hφx, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : planeAdj x y
    · by_cases hyC : y ∈ coreSet L
      · simp only [ha, hyC, ite_true]
        field_simp
      · simp [ha, hyC]
    · simp [ha]
  · simp [hUC x hxC]

/-- The pointwise lower bound of the symmetrized edge terms of `deform_conj`. -/
private theorem deform_pt (L : ℕ) (hL : 1 ≤ L) (B E α z Cp : ℝ)
    (hφ : ∀ x : Plane, planeDist x 0 ≤ L + 1 → profile B E α x ≠ 0)
    (hratio : ∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
      |profile B E α y| ≤ Cp * L * |profile B E α x|)
    (he : ∀ x : Plane, planeDist x 0 ≤ L + 1 →
      1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)) ∧ Real.exp (z * signF E α (x.1 + x.2)) ≤ 2)
    (hF : ∀ x ∈ coreSet L, |signF E α (x.1 + x.2)| ≤ 2 * L) (U : Plane → ℝ) (x y : Plane) :
    deform_G L B E α z U x y -
      (if planeAdj x y ∧ x ∈ coreSet L ∧ y ∉ coreSet L then
        16 * Cp * (L : ℝ) ^ 3 * U y ^ 2 else 0) -
      (if planeAdj x y ∧ x ∉ coreSet L ∧ y ∈ coreSet L then
        16 * Cp * (L : ℝ) ^ 3 * U x ^ 2 else 0) ≤
      deform_T L B E α z U x y + deform_T L B E α z U y x := by
  unfold deform_G deform_T
  by_cases ha : planeAdj x y
  · have ha' := deform_adj_symm x y ha
    by_cases hxC : x ∈ coreSet L <;> by_cases hyC : y ∈ coreSet L
    · simp only [ha, ha', hxC, hyC, and_true, not_true_eq_false, and_false, ite_true,
        ite_false, sub_zero]
      exact (deform_edge_core L B E α z U x y ha hxC hyC
        (hφ x (deform_core_dist L x hxC)) (hφ y (deform_core_dist L y hyC))).ge
    · simp only [ha, ha', hxC, hyC, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ite_true, ite_false, zero_sub, sub_zero]
      have := deform_edge_cross L hL B E α z Cp hφ hratio he hF U x y ha hxC hyC
      linarith
    · simp only [ha, ha', hxC, hyC, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ite_true, ite_false, zero_sub, sub_zero, zero_add]
      have := deform_edge_cross L hL B E α z Cp hφ hratio he hF U y x ha' hyC hxC
      linarith
    · simp only [ha, ha', hxC, hyC, and_false, false_and, ite_true, ite_false, sub_zero, zero_add,
        deform_K, deform_fac, deform_facD]
      simp
  · have ha' : ¬ planeAdj y x := fun h => ha (deform_adj_symm y x h)
    simp [ha, ha']

/-- The symmetrized edge terms of `deform_conjCore` are the core edge terms, for `U` vanishing
off `C`. -/
private theorem deform_pt_core (L : ℕ) (B E α z : ℝ)
    (hφ : ∀ x ∈ coreSet L, profile B E α x ≠ 0) (U : Plane → ℝ)
    (hUC : ∀ x, x ∉ coreSet L → U x = 0) (x y : Plane) :
    deform_TCore L B E α z U x y + deform_TCore L B E α z U y x = deform_G L B E α z U x y := by
  unfold deform_G deform_TCore
  by_cases ha : planeAdj x y
  · have ha' := deform_adj_symm x y ha
    by_cases hxC : x ∈ coreSet L <;> by_cases hyC : y ∈ coreSet L
    · simp only [ha, ha', hxC, hyC, ite_true, and_self]
      exact deform_edge_core L B E α z U x y ha hxC hyC (hφ x hxC) (hφ y hyC)
    · simp [ha, ha', hxC, hyC, hUC y hyC]
    · simp [ha, ha', hxC, hyC, hUC x hxC]
    · simp [ha, ha', hxC, hyC, hUC x hxC, hUC y hyC]
  · have ha' : ¬ planeAdj y x := fun h => ha (deform_adj_symm y x h)
    simp [ha, ha']

/-- The quadratic form of the `z`-derivative of `deform_conj` dominates
`μ = λ²/(8 (2L)² |C|)`, §37.4.3. -/
private theorem deform_pos (L : ℕ) (hL : 1 ≤ L) (B E α z Cp lam : ℝ) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hCp : 0 ≤ Cp)
    (hφ : ∀ x : Plane, planeDist x 0 ≤ L + 1 → profile B E α x ≠ 0)
    (hratio : ∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
      |profile B E α y| ≤ Cp * L * |profile B E α x|)
    (he : ∀ x : Plane, planeDist x 0 ≤ L + 1 →
      1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)) ∧ Real.exp (z * signF E α (x.1 + x.2)) ≤ 2)
    (hF : ∀ x ∈ coreSet L, |signF E α (x.1 + x.2)| ≤ 2 * L)
    (hpath : ∀ x ∈ coreSet L, ∀ k : ℕ,
      lam * |defProfile B E α z x| ≤ |defProfile B E α z (deform_par^[k] x)|)
    (hbig : 64 * Cp * (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 6 / 4) (u : punctSet L → ℝ) :
    lam ^ 2 / (8 * (2 * L) ^ 2 * (coreSet L).card) * ∑ i, u i ^ 2 ≤
      u ⬝ᵥ ((Matrix.of fun x y : punctSet L => deform_ker L B E α z x y) *ᵥ u) := by
  have hCΩ := deform_core_sub L hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hφC : ∀ x ∈ coreSet L, profile B E α x ≠ 0 := fun x hx => hφ x (deform_core_dist L x hx)
  set U := deform_ext (punctSet L) u with hUdef
  have hU : ∀ x, x ∉ punctSet L → U x = 0 := fun x hx => deform_ext_out _ u x hx
  have hU0 : U 0 = 0 := hU 0 (by simp [punctSet])
  have hJΩ : punctSet L ⊆ cellSet L := Finset.erase_subset _ _
  have hρ0 : 0 ≤ 16 * Cp * (L : ℝ) ^ 3 := by positivity
  rw [deform_qf, deform_sq_ext, deform_double_sum _ (cellSet L) hJΩ U hU _
    (fun x y hxy hna => by rw [deform_ker_off L B E α z x y hxy, ite_eq_right hna]),
    Finset.sum_congr rfl (fun x _ => deform_row L hL B E α z hφC U x), Finset.sum_add_distrib,
    deform_sym2]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ cellSet L) => Finset.sum_le_sum
    fun y (_ : y ∈ cellSet L) => deform_pt L hL B E α z Cp hφ hratio he hF U x y
  simp only [Finset.sum_sub_distrib] at hsum
  have hRx : ∑ x ∈ cellSet L, ∑ y ∈ cellSet L,
      (if planeAdj x y ∧ x ∈ coreSet L ∧ y ∉ coreSet L then 16 * Cp * (L : ℝ) ^ 3 * U y ^ 2
        else 0) ≤
        4 * ∑ y ∈ cellSet L, (if y ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U y ^ 2) := by
    calc _ ≤ ∑ x ∈ cellSet L, ∑ y ∈ cellSet L, (if planeAdj x y then
          (if y ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U y ^ 2) else 0) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          split_ifs <;> first | exact le_rfl | exact mul_nonneg hρ0 (sq_nonneg _) |
            (exfalso; tauto)
      _ = ∑ y ∈ cellSet L, ∑ x ∈ cellSet L, (if planeAdj x y then
          (if y ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U y ^ 2) else 0) := Finset.sum_comm
      _ ≤ ∑ y ∈ cellSet L, 4 * (if y ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U y ^ 2) :=
          Finset.sum_le_sum fun y _ => deform_adj_count (cellSet L) y _
            (by split_ifs <;> positivity)
      _ = _ := by rw [Finset.mul_sum]
  have hRy : ∑ x ∈ cellSet L, ∑ y ∈ cellSet L,
      (if planeAdj x y ∧ x ∉ coreSet L ∧ y ∈ coreSet L then 16 * Cp * (L : ℝ) ^ 3 * U x ^ 2
        else 0) ≤
        4 * ∑ y ∈ cellSet L, (if y ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U y ^ 2) := by
    calc _ ≤ ∑ x ∈ cellSet L, ∑ y ∈ cellSet L, (if planeAdj y x then
          (if x ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U x ^ 2) else 0) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          have hs := deform_adj_symm x y
          split_ifs <;> first | exact le_rfl | exact mul_nonneg hρ0 (sq_nonneg _) |
            (exfalso; tauto)
      _ ≤ ∑ x ∈ cellSet L, 4 * (if x ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U x ^ 2) :=
          Finset.sum_le_sum fun x _ => deform_adj_count (cellSet L) x _
            (by split_ifs <;> positivity)
      _ = _ := by rw [Finset.mul_sum]
  have hpc := deform_poinc L hL B E α z lam hlam hφC (fun x hx =>
    (he x (deform_core_dist L x hx)).1) hpath U hU0
  have hsplit : ∑ x ∈ punctSet L, U x ^ 2 = (∑ x ∈ coreSet L, U x ^ 2) +
      ∑ x ∈ cellSet L, (if x ∈ coreSet L then 0 else U x ^ 2) := by
    rw [Finset.sum_subset hJΩ (fun x _ hxJ => by simp [hU x hxJ])]
    have h := Finset.sum_ite_mem (cellSet L) (coreSet L) (fun x => U x ^ 2)
    rw [Finset.inter_eq_right.mpr hCΩ] at h
    rw [← h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hshell : ∑ x ∈ cellSet L, (if x ∈ coreSet L then 0 else 16 * Cp * (L : ℝ) ^ 3 * U x ^ 2) =
      16 * Cp * (L : ℝ) ^ 3 * ∑ x ∈ cellSet L, (if x ∈ coreSet L then 0 else U x ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hshell6 : ∑ x ∈ cellSet L, (if x ∈ coreSet L then 0 else (L : ℝ) ^ 6 * U x ^ 2) =
      (L : ℝ) ^ 6 * ∑ x ∈ cellSet L, (if x ∈ coreSet L then 0 else U x ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hS0 : 0 ≤ ∑ x ∈ cellSet L, (if x ∈ coreSet L then 0 else U x ^ 2) :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hc1 : (1 : ℝ) ≤ (coreSet L).card := by
    have : 0 < (coreSet L).card := Finset.card_pos.mpr ⟨0, by rw [deform_mem_core]; simp⟩
    exact_mod_cast this
  have hμL : lam ^ 2 / (8 * (2 * L) ^ 2 * (coreSet L).card) ≤
      (L : ℝ) ^ 6 / 2 - 4 * (16 * Cp * (L : ℝ) ^ 3) := by
    have : lam ^ 2 / (8 * (2 * L) ^ 2 * (coreSet L).card) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (2 * L) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ (2 * L) ^ 2 * (coreSet L).card := by nlinarith
      nlinarith [sq_nonneg lam]
    have : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ hLr
    nlinarith
  rw [hsplit, hshell6]
  have h4 : lam ^ 2 / (8 * (2 * L) ^ 2 * (coreSet L).card) =
      lam ^ 2 / (4 * ((2 * L) ^ 2 * (coreSet L).card)) / 2 := by
    field_simp; ring
  rw [h4] at hμL ⊢
  rw [hshell] at hRx hRy
  have h6 : 0 ≤ (L : ℝ) ^ 6 * ∑ x ∈ cellSet L, (if x ∈ coreSet L then 0 else U x ^ 2) :=
    mul_nonneg (by positivity) hS0
  nlinarith [mul_le_mul_of_nonneg_right hμL hS0]

/-- The quadratic form of the `z`-derivative of `deform_conjCore` dominates
`μ = λ²/(8 (2L)² |C|)`, §37.4.3. -/
private theorem deform_pos_core (L : ℕ) (hL : 1 ≤ L) (B E α z lam : ℝ) (hlam : 0 < lam)
    (hφ : ∀ x ∈ coreSet L, profile B E α x ≠ 0)
    (he : ∀ x ∈ coreSet L, 1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)))
    (hpath : ∀ x ∈ coreSet L, ∀ k : ℕ,
      lam * |defProfile B E α z x| ≤ |defProfile B E α z (deform_par^[k] x)|)
    (u : (coreSet L).erase 0 → ℝ) :
    lam ^ 2 / (8 * (2 * L) ^ 2 * (coreSet L).card) * ∑ i, u i ^ 2 ≤
      u ⬝ᵥ ((Matrix.of fun x y : (coreSet L).erase 0 => deform_kerCore L B E α z x y) *ᵥ u) := by
  have hCΩ := deform_core_sub L hL
  set U := deform_ext ((coreSet L).erase 0) u with hUdef
  have hU : ∀ x, x ∉ (coreSet L).erase 0 → U x = 0 := fun x hx => deform_ext_out _ u x hx
  have hU0 : U 0 = 0 := hU 0 (by simp)
  have hUC : ∀ x, x ∉ coreSet L → U x = 0 :=
    fun x hx => hU x (fun h => hx (Finset.mem_of_mem_erase h))
  have hSΩ : (coreSet L).erase 0 ⊆ cellSet L := subset_trans (Finset.erase_subset _ _) hCΩ
  rw [deform_qf, deform_sq_ext, deform_double_sum _ (cellSet L) hSΩ U hU _
    (fun x y hxy hna => by rw [deform_kerCore_off L B E α z x y hxy, ite_eq_right hna]),
    Finset.sum_congr rfl (fun x _ => deform_row_core L hL B E α z hφ U hUC x), deform_sym2]
  simp only [deform_pt_core L B E α z hφ U hUC]
  have hpc := deform_poinc L hL B E α z lam hlam hφ he hpath U hU0
  have hsplit : ∑ x ∈ (coreSet L).erase 0, U x ^ 2 = ∑ x ∈ coreSet L, U x ^ 2 :=
    Finset.sum_erase _ (by simp [hU0])
  rw [hsplit]
  have h4 : lam ^ 2 / (8 * (2 * L) ^ 2 * (coreSet L).card) =
      lam ^ 2 / (4 * ((2 * L) ^ 2 * (coreSet L).card)) / 2 := by
    field_simp; ring
  rw [h4]
  linarith

/-! ### Sizes and the change of the potential -/

/-- `|Ω| ≤ 441 L²`. -/
private theorem deform_card_cell (L : ℕ) (hL : 1 ≤ L) :
    ((cellSet L).card : ℝ) ≤ 441 * (L : ℝ) ^ 2 := by
  have h1 : (cellSet L).card ≤ (Finset.Icc (-(10 * L : ℤ)) (10 * L) ×ˢ
      Finset.Icc (-(10 * L : ℤ)) (10 * L)).card := Finset.card_filter_le _ _
  rw [Finset.card_product, Int.card_Icc] at h1
  have h2 : (10 * (L : ℤ) + 1 - -(10 * L)).toNat = 20 * L + 1 := by omega
  rw [h2] at h1
  have h3 : ((cellSet L).card : ℝ) ≤ ((20 * L + 1) * (20 * L + 1) : ℕ) := by exact_mod_cast h1
  push_cast at h3
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

/-- `|C| = (2L + 1)²`, so `1 ≤ |C| ≤ 9 L²`. -/
private theorem deform_card_core (L : ℕ) (hL : 1 ≤ L) :
    (1 : ℝ) ≤ (coreSet L).card ∧ ((coreSet L).card : ℝ) ≤ 9 * (L : ℝ) ^ 2 := by
  have h1 : (coreSet L).card = (2 * L + 1) * (2 * L + 1) := by
    rw [coreSet, Finset.card_product, Int.card_Icc]
    have h2 : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
    rw [h2]
  rw [h1]
  push_cast
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  constructor <;> nlinarith

/-- `1024 L² ≤ L¹²` for `L ≥ 2`. -/
private theorem deform_pow12 (L : ℕ) (hL : 2 ≤ L) : 1024 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 12 := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h10 : (2 : ℝ) ^ 10 ≤ (L : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hLr 10
  have : (L : ℝ) ^ 12 = (L : ℝ) ^ 2 * (L : ℝ) ^ 10 := by ring
  rw [this]
  have : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  nlinarith

/-- For `|z| ≤ L^{-12}` and `|m| ≤ 5L`, `|z m| ≤ 1/2`. -/
private theorem deform_small (L : ℕ) (hL : 2 ≤ L) (z m : ℝ) (hz : |z| ≤ ((L : ℝ) ^ 12)⁻¹)
    (hm : |m| ≤ 5 * L) : |z * m| ≤ 1 / 2 := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h12 := deform_pow12 L hL
  have hpos : (0 : ℝ) < (L : ℝ) ^ 12 := by positivity
  rw [abs_mul]
  calc |z| * |m| ≤ ((L : ℝ) ^ 12)⁻¹ * (5 * L) :=
        mul_le_mul hz hm (abs_nonneg _) (by positivity)
    _ = 5 * L / (L : ℝ) ^ 12 := by ring
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hpos]
        nlinarith

/-- `|a + b + c + d| ≤ |a| + |b| + |c| + |d|`. -/
private theorem deform_abs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have e1 := abs_add_le (a + b + c) d
  have e2 := abs_add_le (a + b) c
  have e3 := abs_add_le a b
  linarith

/-- The change of the potential at a core point is at most `40 C L² |z|`-sized:
`(v_x(z) - v_x(0))² ≤ 1600 C² L^{-12}` for `|z| ≤ L^{-12}`. -/
private theorem deform_pot_core (L : ℕ) (hL : 2 ≤ L) (B E α z Cp : ℝ)
    (hz : |z| ≤ ((L : ℝ) ^ 12)⁻¹)
    (hφ : ∀ x : Plane, planeDist x 0 ≤ L + 1 → profile B E α x ≠ 0)
    (hratio : ∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
      |profile B E α y| ≤ Cp * L * |profile B E α x|)
    (x : Plane) (hx : x ∈ coreSet L) :
    (defPot L B E α z x - defPot L B E α 0 x) ^ 2 ≤ 1600 * Cp ^ 2 * ((L : ℝ) ^ 12)⁻¹ := by
  have hL1 : 1 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hdx := deform_core_dist L x hx
  have hφx := hφ x hdx
  have hpos : (0 : ℝ) < (L : ℝ) ^ 12 := by positivity
  have h12 := deform_pow12 L hL
  set hh := ((L : ℝ) ^ 12)⁻¹ with hhh
  have hh0 : 0 < hh := by positivity
  -- one neighbour
  have hterm : ∀ y : Plane, planeAdj x y →
      |profile B E α y / profile B E α x - profile B E α y *
        Real.exp (z * signF E α (y.1 + y.2)) /
          (profile B E α x * Real.exp (z * signF E α (x.1 + x.2)))| ≤ 10 * Cp * L ^ 2 * hh := by
    intro y hxy
    have hdy := (deform_adj_core L hL1 x y hx hxy).2
    have hrat := hratio x y hdx hdy hxy
    have hCp : 0 ≤ Cp * L := by
      have h0 : 0 < |profile B E α x| := abs_pos.mpr hφx
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc h0
      linarith [abs_nonneg (profile B E α y)]
    have hq : |profile B E α y / profile B E α x| ≤ Cp * L := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hφx)]; exact hrat
    have hw : |z * (signF E α (y.1 + y.2) - signF E α (x.1 + x.2))| ≤ (4 * L + 1) * hh := by
      have hFx := deform_signF_abs_le E α (x.1 + x.2)
      have hFy := deform_signF_abs_le E α (y.1 + y.2)
      have htx := deform_core_t L x hx
      have hty : |((y.1 + y.2 : ℤ) : ℝ)| ≤ 2 * L + 1 := by
        rw [deform_mem_core] at hx
        unfold planeAdj at hxy
        have : |y.1 + y.2| ≤ 2 * (L : ℤ) + 1 := by rw [abs_le]; omega
        exact_mod_cast this
      rw [abs_mul]
      calc |z| * |signF E α (y.1 + y.2) - signF E α (x.1 + x.2)|
          ≤ hh * (4 * L + 1) := by
            refine mul_le_mul hz ?_ (abs_nonneg _) hh0.le
            have h1 := le_trans hFx htx
            have h2 := le_trans hFy hty
            calc _ ≤ |signF E α (y.1 + y.2)| + |signF E α (x.1 + x.2)| := abs_sub _ _
              _ ≤ _ := by linarith
        _ = (4 * L + 1) * hh := by ring
    have hw1 : |z * (signF E α (y.1 + y.2) - signF E α (x.1 + x.2))| ≤ 1 := by
      refine le_trans hw ?_
      rw [hhh, ← div_eq_mul_inv, div_le_one hpos]
      nlinarith
    have hexp := Real.abs_exp_sub_one_le hw1
    have hid : profile B E α y / profile B E α x - profile B E α y *
        Real.exp (z * signF E α (y.1 + y.2)) /
          (profile B E α x * Real.exp (z * signF E α (x.1 + x.2))) =
        -(profile B E α y / profile B E α x *
          (Real.exp (z * (signF E α (y.1 + y.2) - signF E α (x.1 + x.2))) - 1)) := by
      rw [show z * (signF E α (y.1 + y.2) - signF E α (x.1 + x.2)) =
        z * signF E α (y.1 + y.2) - z * signF E α (x.1 + x.2) by ring, Real.exp_sub]
      have := (Real.exp_pos (z * signF E α (x.1 + x.2))).ne'
      field_simp
      ring
    rw [hid, abs_neg, abs_mul]
    calc |profile B E α y / profile B E α x| *
          |Real.exp (z * (signF E α (y.1 + y.2) - signF E α (x.1 + x.2))) - 1|
        ≤ Cp * L * (2 * ((4 * L + 1) * hh)) :=
          mul_le_mul hq (le_trans hexp (by linarith)) (abs_nonneg _) hCp
      _ ≤ 10 * Cp * L ^ 2 * hh := by
          have : 0 ≤ Cp * L * hh := mul_nonneg hCp hh0.le
          nlinarith
  have hD : defPot L B E α z x - defPot L B E α 0 x =
      ((profile B E α (x + (1, 0)) / profile B E α x - profile B E α (x + (1, 0)) *
        Real.exp (z * signF E α ((x + (1, 0)).1 + (x + (1, 0)).2)) /
          (profile B E α x * Real.exp (z * signF E α (x.1 + x.2)))) +
      (profile B E α (x - (1, 0)) / profile B E α x - profile B E α (x - (1, 0)) *
        Real.exp (z * signF E α ((x - (1, 0)).1 + (x - (1, 0)).2)) /
          (profile B E α x * Real.exp (z * signF E α (x.1 + x.2)))) +
      (profile B E α (x + (0, 1)) / profile B E α x - profile B E α (x + (0, 1)) *
        Real.exp (z * signF E α ((x + (0, 1)).1 + (x + (0, 1)).2)) /
          (profile B E α x * Real.exp (z * signF E α (x.1 + x.2)))) +
      (profile B E α (x - (0, 1)) / profile B E α x - profile B E α (x - (0, 1)) *
        Real.exp (z * signF E α ((x - (0, 1)).1 + (x - (0, 1)).2)) /
          (profile B E α x * Real.exp (z * signF E α (x.1 + x.2))))) := by
    simp only [defPot, hx, ite_true, nbrSum, defProfile, zero_mul, Real.exp_zero, mul_one]
    have := (Real.exp_pos (z * signF E α (x.1 + x.2))).ne'
    field_simp
    ring
  have hadj : planeAdj x (x + (1, 0)) ∧ planeAdj x (x - (1, 0)) ∧ planeAdj x (x + (0, 1)) ∧
      planeAdj x (x - (0, 1)) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [deform_adj_iff] <;> simp
  have hsum : |defPot L B E α z x - defPot L B E α 0 x| ≤ 40 * Cp * L ^ 2 * hh := by
    rw [hD]
    have t1 := hterm _ hadj.1
    have t2 := hterm _ hadj.2.1
    have t3 := hterm _ hadj.2.2.1
    have t4 := hterm _ hadj.2.2.2
    refine le_trans (deform_abs4 _ _ _ _) ?_
    linarith
  have hsq : (defPot L B E α z x - defPot L B E α 0 x) ^ 2 ≤ (40 * Cp * L ^ 2 * hh) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
  refine le_trans hsq ?_
  have hL4 : (L : ℝ) ^ 4 * hh ≤ 1 := by
    rw [hhh, ← div_eq_mul_inv, div_le_one hpos]
    have : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have : (40 * Cp * L ^ 2 * hh) ^ 2 = 1600 * Cp ^ 2 * hh * ((L : ℝ) ^ 4 * hh) := by ring
  rw [this]
  have : 0 ≤ 1600 * Cp ^ 2 * hh := by positivity
  nlinarith

/-- The total squared change of the potential over `Ω` is at most `441 (1 + 1600 C²) L^{-10}` for
`|z| ≤ L^{-12}`. -/
private theorem deform_pot_sum (L : ℕ) (hL : 2 ≤ L) (B E α z Cp : ℝ)
    (hz : |z| ≤ ((L : ℝ) ^ 12)⁻¹)
    (hφ : ∀ x : Plane, planeDist x 0 ≤ L + 1 → profile B E α x ≠ 0)
    (hratio : ∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
      |profile B E α y| ≤ Cp * L * |profile B E α x|) :
    ∑ x ∈ cellSet L, (defPot L B E α z x - defPot L B E α 0 x) ^ 2 ≤
      441 * (1 + 1600 * Cp ^ 2) * ((L : ℝ) ^ 10)⁻¹ := by
  have hL1 : 1 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < (L : ℝ) ^ 12 := by positivity
  have hsite : ∀ x ∈ cellSet L, (defPot L B E α z x - defPot L B E α 0 x) ^ 2 ≤
      (1 + 1600 * Cp ^ 2) * ((L : ℝ) ^ 12)⁻¹ := by
    intro x _
    by_cases hxC : x ∈ coreSet L
    · have := deform_pot_core L hL B E α z Cp hz hφ hratio x hxC
      have : 0 ≤ ((L : ℝ) ^ 12)⁻¹ := by positivity
      nlinarith
    · simp only [defPot, hxC, ite_false, mul_zero, neg_zero, sub_zero, neg_sq, mul_pow]
      have hz2 : z ^ 2 ≤ (((L : ℝ) ^ 12)⁻¹) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      have hLh : ((L : ℝ) ^ 6) ^ 2 * (((L : ℝ) ^ 12)⁻¹) ^ 2 = ((L : ℝ) ^ 12)⁻¹ := by
        field_simp
      have : ((L : ℝ) ^ 6) ^ 2 * z ^ 2 ≤ ((L : ℝ) ^ 6) ^ 2 * (((L : ℝ) ^ 12)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hz2 (by positivity)
      have : 0 ≤ 1600 * Cp ^ 2 * ((L : ℝ) ^ 12)⁻¹ := by positivity
      nlinarith
  calc ∑ x ∈ cellSet L, (defPot L B E α z x - defPot L B E α 0 x) ^ 2
      ≤ ∑ x ∈ cellSet L, (1 + 1600 * Cp ^ 2) * ((L : ℝ) ^ 12)⁻¹ := Finset.sum_le_sum hsite
    _ = (cellSet L).card * ((1 + 1600 * Cp ^ 2) * ((L : ℝ) ^ 12)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (441 * (L : ℝ) ^ 2) * ((1 + 1600 * Cp ^ 2) * ((L : ℝ) ^ 12)⁻¹) :=
        mul_le_mul_of_nonneg_right (deform_card_cell L hL1) (by positivity)
    _ = 441 * (1 + 1600 * Cp ^ 2) * ((L : ℝ) ^ 10)⁻¹ := by
        field_simp

/-- If two subsets of `[-h, h]` have measures at most `a` and `b` with `a + b < 2h`, some point
of `[-h, h]` lies in neither. -/
private theorem deform_pick (h a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 2 * h)
    (S T : Set ℝ) (hS : MeasureTheory.volume S ≤ ENNReal.ofReal a)
    (hT : MeasureTheory.volume T ≤ ENNReal.ofReal b) :
    ∃ z ∈ Set.Icc (-h) h, z ∉ S ∧ z ∉ T := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.Icc (-h) h ⊆ S ∪ T := by
    intro w hw
    by_cases h1 : w ∈ S
    · exact Or.inl h1
    · exact Or.inr (hcon w hw h1)
  have hv := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub).trans
    (MeasureTheory.measure_union_le (μ := MeasureTheory.volume) S T)
  rw [Real.volume_Icc] at hv
  have hv2 := hv.trans (add_le_add hS hT)
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv2
  linarith

/-- The inverse-bound arithmetic: with `μ = λ²/(8 (2L)² k)`, `λ = c₁/(32L)`, `h = L^{-12}` and
`ε = μh/(2(n₁ + n₀ + 1))`, one has `4/ε ≤ L²¹` once `L ≥ 1.1·10⁹/c₁²`. -/
private theorem deform_eps (L : ℕ) (hL : 1 ≤ L) (c₁ n₁ n₀ k : ℝ) (hc₁ : 0 < c₁)
    (hn1 : 0 ≤ n₁) (hn1' : n₁ ≤ 441 * (L : ℝ) ^ 2) (hn0 : 0 ≤ n₀) (hn0' : n₀ ≤ 9 * (L : ℝ) ^ 2)
    (hk : 1 ≤ k) (hk' : k ≤ 9 * (L : ℝ) ^ 2) (hK : 1100000000 / c₁ ^ 2 ≤ L) :
    4 / ((c₁ / (32 * L)) ^ 2 / (8 * (2 * L) ^ 2 * k) * ((L : ℝ) ^ 12)⁻¹ /
      (2 * (n₁ + n₀ + 1))) ≤ (L : ℝ) ^ 21 := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have e4 : 4 / ((c₁ / (32 * L)) ^ 2 / (8 * (2 * L) ^ 2 * k) * ((L : ℝ) ^ 12)⁻¹ /
      (2 * (n₁ + n₀ + 1))) = 262144 * ((n₁ + n₀ + 1) * k) * (L : ℝ) ^ 16 / c₁ ^ 2 := by
    field_simp
    ring
  rw [e4, div_le_iff₀ (by positivity)]
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hA : (n₁ + n₀ + 1) * k ≤ 451 * (L : ℝ) ^ 2 * (9 * (L : ℝ) ^ 2) :=
    mul_le_mul (by linarith) hk' (by linarith) (by positivity)
  have hKc : 1100000000 ≤ (L : ℝ) * c₁ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hK; linarith
  have h16 : (0 : ℝ) ≤ (L : ℝ) ^ 16 := by positivity
  calc 262144 * ((n₁ + n₀ + 1) * k) * (L : ℝ) ^ 16
      ≤ 262144 * (451 * (L : ℝ) ^ 2 * (9 * (L : ℝ) ^ 2)) * (L : ℝ) ^ 16 := by gcongr
    _ = 1064042496 * (L : ℝ) ^ 20 := by ring
    _ ≤ (L * c₁ ^ 2) * (L : ℝ) ^ 20 := by gcongr; linarith
    _ = (L : ℝ) ^ 21 * c₁ ^ 2 := by ring

/-- The path bound of (37.15) for the deformed profile: for `|z| ≤ L^{-12}`, `x ∈ C` and every
step `k` of `deform_par`, `λ |φ_x(z)| ≤ |φ_{par^k x}(z)|` with `λ = c₁/(32L)`. -/
private theorem deform_path_z (L : ℕ) (hL : 1 ≤ L) (B E α c₁ z : ℝ) (hB : 1 ≤ B) (hc₁ : 0 < c₁)
    (hs0 : carrier E α 0 ≠ 0)
    (hsj : ∀ j : ℤ, |j| ≤ 2 * (L : ℤ) + 2 → c₁ / L ≤ |carrier E α j|)
    (hez : ∀ x : Plane, planeDist x 0 ≤ L + 1 →
      1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)) ∧ Real.exp (z * signF E α (x.1 + x.2)) ≤ 2)
    (x : Plane) (hx : x ∈ coreSet L) (k : ℕ) :
    c₁ / (32 * L) * |defProfile B E α z x| ≤ |defProfile B E α z (deform_par^[k] x)| := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hy := deform_par_iter_mem L x hx k
  have hcy : c₁ / L ≤ |carrier E α ((deform_par^[k] x).1 + (deform_par^[k] x).2)| :=
    hsj _ (by rw [deform_mem_core] at hy; rw [abs_le]; omega)
  have hpp := deform_profile_path L B E α c₁ hB hc₁ hLpos hs0 x _ hcy
    (deform_par_iter_profR B E α x k)
  have hex := hez x (deform_core_dist L x hx)
  have hey := hez _ (deform_core_dist L _ hy)
  simp only [defProfile, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hφx0 := abs_nonneg (profile B E α x)
  have hl : 0 ≤ c₁ / (32 * L) := by positivity
  calc c₁ / (32 * L) * (|profile B E α x| * Real.exp (z * signF E α (x.1 + x.2)))
      ≤ c₁ / (32 * L) * (|profile B E α x| * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex.2 hφx0) hl
    _ = c₁ / (8 * L) * |profile B E α x| / 2 := by field_simp; ring
    _ ≤ |profile B E α (deform_par^[k] x)| / 2 := by linarith
    _ ≤ |profile B E α (deform_par^[k] x)| *
        Real.exp (z * signF E α ((deform_par^[k] x).1 + (deform_par^[k] x).2)) := by
        nlinarith [abs_nonneg (profile B E α (deform_par^[k] x)), hey.1]

/-! ### The choice of `z` -/

/-- (37.15) and the choice of `z`, §37.4.3: one `|z| ≤ L^{-12}` gives
polynomial inverse bounds for `A(z)` and `A₀(z)`, profile ratios within a factor two, and a
total squared change of the potential at most `C L^{-10}`. -/
theorem deform_choice (κ c₁ c₀ : ℝ) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) :
    ∃ C₃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ B E α : ℝ, 1 ≤ B →
      B ≤ (L : ℝ) ^ (3 / 4 : ℝ) → |E| ≤ 4 - κ / 2 → GoodPhase c₁ c₀ L E α →
      ∃ z : ℝ, |z| ≤ (L : ℝ) ^ (-(12 : ℝ)) ∧
        IsUnit (defMat L B E α z).det ∧ resOpLe (defMat L B E α z)⁻¹ ((L : ℝ) ^ C₃) ∧
        IsUnit (defMatCore L B E α z).det ∧
        resOpLe (defMatCore L B E α z)⁻¹ ((L : ℝ) ^ C₃) ∧
        (∀ x : Plane, planeDist x 0 ≤ L + 1 →
          |defProfile B E α z x| ≤ 2 * |profile B E α x| ∧
          |profile B E α x| ≤ 2 * |defProfile B E α z x|) ∧
        ∑ x ∈ cellSet L, (defPot L B E α z x - defPot L B E α 0 x) ^ 2 ≤
          C * (L : ℝ) ^ (-(10 : ℝ)) := by
  obtain ⟨Cp, cp, Lp, -, hprof⟩ := profile_bounds κ c₁ c₀ hκ hc₁ hc₀
  refine ⟨21, 441 * (1 + 1600 * Cp ^ 2),
    Lp + 2 + ⌈256 * Cp⌉₊ + ⌈1100000000 / c₁ ^ 2⌉₊, ?_⟩
  intro L hL B E α hB1 hBL hE hgood
  obtain ⟨-, -, hφ, hratio, -, -⟩ := hprof L (by omega) B E α hB1 hBL hE hgood
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLpos : (0 : ℝ) < L := by linarith
  have hCpL : 256 * Cp ≤ L := le_trans (Nat.le_ceil _)
    (by exact_mod_cast (by omega : ⌈256 * Cp⌉₊ ≤ L))
  have hKL : 1100000000 / c₁ ^ 2 ≤ L := le_trans (Nat.le_ceil _)
    (by exact_mod_cast (by omega : ⌈1100000000 / c₁ ^ 2⌉₊ ≤ L))
  obtain ⟨-, hsj, -, -⟩ := hgood
  have hs0 : c₁ / L ≤ |carrier E α 0| := hsj 0 (by rw [abs_zero]; omega)
  have hs0ne : carrier E α 0 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hs0
    have : 0 < c₁ / L := by positivity
    linarith
  have hc₁L : c₁ ≤ L := by
    have h1 : |carrier E α 0| ≤ 1 := Real.abs_sin_le_one _
    have h2 : c₁ / L ≤ 1 := le_trans hs0 h1
    rwa [div_le_one hLpos] at h2
  have hφC : ∀ x ∈ coreSet L, profile B E α x ≠ 0 := fun x hx => hφ x (deform_core_dist L x hx)
  have hCp : 0 ≤ Cp := by
    have hd0 : planeDist (0 : Plane) 0 ≤ L + 1 := by simp [planeDist]
    have hd1 : planeDist ((1, 0) : Plane) 0 ≤ L + 1 := by simp [planeDist]
    have h := hratio 0 (1, 0) hd0 hd1 (by simp [planeAdj])
    have h1 : 0 < |profile B E α (1, 0)| := abs_pos.mpr (hφ _ hd1)
    by_contra hc
    push Not at hc
    have : Cp * L * |profile B E α 0| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc.le hLpos.le) (abs_nonneg _)
    linarith
  have hh : (L : ℝ) ^ (-(12 : ℝ)) = ((L : ℝ) ^ 12)⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hh]
  set h : ℝ := ((L : ℝ) ^ 12)⁻¹ with hhdef
  have hh0 : 0 < h := by positivity
  have hez : ∀ z : ℝ, |z| ≤ h → ∀ x : Plane, planeDist x 0 ≤ L + 1 →
      1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)) ∧ Real.exp (z * signF E α (x.1 + x.2)) ≤ 2 := by
    intro z hz x hx
    apply deform_exp_bounds
    apply deform_small L hL2 z _ hz
    have h1 := deform_signF_abs_le E α (x.1 + x.2)
    have h2 : |((x.1 + x.2 : ℤ) : ℝ)| ≤ 2 * L + 2 := by
      rw [deform_planeDist] at hx
      have : |x.1 + x.2| ≤ 2 * (L : ℤ) + 2 := by rw [abs_le]; omega
      exact_mod_cast this
    linarith
  have hF : ∀ x ∈ coreSet L, |signF E α (x.1 + x.2)| ≤ 2 * L :=
    fun x hx => le_trans (deform_signF_abs_le E α _) (deform_core_t L x hx)
  set lam : ℝ := c₁ / (32 * L) with hlamdef
  have hlam : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlamdef, div_le_one (by positivity)]; linarith
  have hpath : ∀ z : ℝ, |z| ≤ h → ∀ x ∈ coreSet L, ∀ k : ℕ,
      lam * |defProfile B E α z x| ≤ |defProfile B E α z (deform_par^[k] x)| :=
    fun z hz => deform_path_z L hL1 B E α c₁ z hB1 hc₁ hs0ne hsj (hez z hz)
  have hbig : 64 * Cp * (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 6 / 4 := by
    have h3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h33 : 0 ≤ (L : ℝ) ^ 3 := by positivity
    have : 256 * Cp * (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 * (L : ℝ) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hCpL h33]
    nlinarith
  -- the slope count
  set μ : ℝ := lam ^ 2 / (8 * (2 * L) ^ 2 * (coreSet L).card) with hμdef
  have hcC := deform_card_core L hL1
  have hμ : 0 < μ := by
    rw [hμdef]
    have : (0 : ℝ) < (coreSet L).card := by linarith [hcC.1]
    positivity
  set n₁ : ℕ := Fintype.card (punctSet L) with hn₁
  set n₀ : ℕ := Fintype.card ((coreSet L).erase 0) with hn₀
  set ε : ℝ := μ * h / (2 * (n₁ + n₀ + 1)) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hpos1 : ∀ z ∈ Set.Icc (-h) h, ∀ u : punctSet L → ℝ, μ * ∑ i, u i ^ 2 ≤
      u ⬝ᵥ ((Matrix.of fun x y : punctSet L => deform_ker L B E α z x y) *ᵥ u) :=
    fun z hz u => deform_pos L hL1 B E α z Cp lam hlam hlam1 hCp hφ hratio
      (hez z (abs_le.mpr hz)) hF (hpath z (abs_le.mpr hz)) hbig u
  have hpos0 : ∀ z ∈ Set.Icc (-h) h, ∀ u : (coreSet L).erase 0 → ℝ, μ * ∑ i, u i ^ 2 ≤
      u ⬝ᵥ ((Matrix.of fun x y : (coreSet L).erase 0 => deform_kerCore L B E α z x y) *ᵥ u) :=
    fun z hz u => deform_pos_core L hL1 B E α z lam hlam hφC
      (fun x hx => (hez z (abs_le.mpr hz) x (deform_core_dist L x hx)).1)
      (hpath z (abs_le.mpr hz)) u
  have hm1 := slope_measure (fun z => deform_conj L B E α z)
    (fun z => Matrix.of fun x y : punctSet L => deform_ker L B E α z x y) (-h) h μ ε hμ hε
    (fun z => deform_conj_symm L B E α z)
    (fun z _ i j => deform_conj_hasDerivAt L B E α hφC z i j) hpos1
  have hm0 := slope_measure (fun z => deform_conjCore L B E α z)
    (fun z => Matrix.of fun x y : (coreSet L).erase 0 => deform_kerCore L B E α z x y)
    (-h) h μ ε hμ hε (fun z => deform_conjCore_symm L B E α z)
    (fun z _ i j => deform_conjCore_hasDerivAt L B E α hφC z i j) hpos0
  have hab : 2 * (n₁ : ℝ) * ε / μ + 2 * (n₀ : ℝ) * ε / μ < 2 * h := by
    have hsum : 2 * (n₁ : ℝ) * ε / μ + 2 * (n₀ : ℝ) * ε / μ =
        (n₁ + n₀) * h / (n₁ + n₀ + 1) := by
      rw [hεdef]; field_simp
    have hlt : ((n₁ : ℝ) + n₀) * h / (n₁ + n₀ + 1) < h := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨z, hz, hz1, hz0⟩ := deform_pick h _ _ (by positivity) (by positivity) hab _ _ hm1 hm0
  have hzh : |z| ≤ h := abs_le.mpr hz
  -- the inverse bounds
  have ht : 4 / ε ≤ (L : ℝ) ^ (21 : ℝ) := by
    have hn1 : (n₁ : ℝ) ≤ 441 * (L : ℝ) ^ 2 := by
      have : n₁ ≤ (cellSet L).card := by
        rw [hn₁, Fintype.card_coe]; exact Finset.card_erase_le
      exact le_trans (by exact_mod_cast this) (deform_card_cell L hL1)
    have hn0 : (n₀ : ℝ) ≤ 9 * (L : ℝ) ^ 2 := by
      have : n₀ ≤ (coreSet L).card := by
        rw [hn₀, Fintype.card_coe]; exact Finset.card_erase_le
      exact le_trans (by exact_mod_cast this) hcC.2
    rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hεdef, hμdef, hlamdef]
    exact deform_eps L hL1 c₁ n₁ n₀ _ hc₁ (by positivity) hn1 (by positivity) hn0 hcC.1 hcC.2 hKL
  have hgood1 : ∀ u : punctSet L → ℝ, ε ^ 2 * ∑ i, u i ^ 2 ≤
      ∑ i, (deform_conj L B E α z *ᵥ u) i ^ 2 := by
    intro u
    by_contra hc
    push Not at hc
    by_cases hu : u = 0
    · subst hu; simp at hc
    · exact hz1 ⟨hz, u, hu, hc⟩
  have hgood0 : ∀ u : (coreSet L).erase 0 → ℝ, ε ^ 2 * ∑ i, u i ^ 2 ≤
      ∑ i, (deform_conjCore L B E α z *ᵥ u) i ^ 2 := by
    intro u
    by_contra hc
    push Not at hc
    by_cases hu : u = 0
    · subst hu; simp at hc
    · exact hz0 ⟨hz, u, hu, hc⟩
  have hfac : ∀ i : Plane, 1 / 2 ≤ deform_fac L E α z i ∧ deform_fac L E α z i ≤ 2 := by
    intro i
    unfold deform_fac
    split_ifs with hi
    · exact hez z hzh i (deform_core_dist L i hi)
    · norm_num
  have hinv1 := deform_inv_bound (defMat L B E α z) (fun i => deform_fac L E α z i)
    (fun i => hfac i) ε _ hε ht hgood1
  have hinv0 := deform_inv_bound (defMatCore L B E α z) (fun i => deform_fac L E α z i)
    (fun i => hfac i) ε _ hε ht hgood0
  refine ⟨z, hzh, hinv1.1, hinv1.2, hinv0.1, hinv0.2, fun x hx => ?_, ?_⟩
  · have hex := hez z hzh x hx
    simp only [defProfile, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 := abs_nonneg (profile B E α x)
    constructor
    · have := mul_le_mul_of_nonneg_left hex.2 h0
      linarith
    · have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.exp
        (z * signF E α (x.1 + x.2)) by linarith [hex.1]) h0
      linarith
  · have h10 : (L : ℝ) ^ (-(10 : ℝ)) = ((L : ℝ) ^ 10)⁻¹ := by
      rw [Real.rpow_neg hLpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [h10]
    exact deform_pot_sum L hL2 B E α z Cp hzh hφ hratio

end Anderson2D.Transmission.Resonant
