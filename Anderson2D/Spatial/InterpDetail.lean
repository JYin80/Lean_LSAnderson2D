module

public import Anderson2D.Spatial.Interp
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The details of the nested interpolants

The square function bound `∑_{j<n} ∑_Q A_Q² ≤ C G_X(u)` of §6.2.2 for the nested bilinear
interpolants, by a finite Fourier split on parities.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Spatial

open ComplexConjugate

/-! ### Characters of `(ℤ/N)²` -/

/-- The character `e_a(x) = exp(2πi (a₁x₁ + a₂x₂)/N)` of `(ℤ/N)²` with frequency `a`. -/
def interpDetail_ch {N : ℕ} [NeZero N] (a x : Site N) : ℂ :=
  ZMod.stdAddChar (a.1 * x.1 + a.2 * x.2)

/-- The normalized Fourier coefficient `N^{-2} ∑_y u(y) \overline{e_a(y)}`. -/
def interpDetail_coef {N : ℕ} [NeZero N] (u : Site N → ℝ) (a : Site N) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ y, (u y : ℂ) * conj (interpDetail_ch a y)

private lemma interpDetail_ch_comm {N : ℕ} [NeZero N] (a x : Site N) :
    interpDetail_ch a x = interpDetail_ch x a := by
  unfold interpDetail_ch; rw [mul_comm a.1, mul_comm a.2]

private lemma interpDetail_ch_add {N : ℕ} [NeZero N] (a x y : Site N) :
    interpDetail_ch a (x + y) = interpDetail_ch a x * interpDetail_ch a y := by
  unfold interpDetail_ch
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]; ring

private lemma interpDetail_ch_mul_conj {N : ℕ} [NeZero N] (a b x : Site N) :
    interpDetail_ch a x * conj (interpDetail_ch b x) = interpDetail_ch (a - b) x := by
  unfold interpDetail_ch
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]; ring

private lemma interpDetail_sum_mulShift {N : ℕ} [NeZero N] (b : ZMod N) :
    ∑ t : ZMod N, ZMod.stdAddChar (t * b) = if b = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

private lemma interpDetail_sum_ch {N : ℕ} [NeZero N] (b : Site N) :
    ∑ x : Site N, interpDetail_ch b x = if b = 0 then (N : ℂ) ^ 2 else 0 := by
  unfold interpDetail_ch
  rw [Fintype.sum_prod_type]
  simp_rw [AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul_sum]
  simp_rw [mul_comm b.1, mul_comm b.2]
  rw [interpDetail_sum_mulShift, interpDetail_sum_mulShift]
  by_cases h1 : b.1 = 0 <;> by_cases h2 : b.2 = 0 <;> simp [h1, h2, Prod.ext_iff, sq]

private lemma interpDetail_ortho {N : ℕ} [NeZero N] (a b : Site N) :
    ∑ x : Site N, interpDetail_ch a x * conj (interpDetail_ch b x) =
      if a = b then (N : ℂ) ^ 2 else 0 := by
  simp_rw [interpDetail_ch_mul_conj, interpDetail_sum_ch, sub_eq_zero]

/-- Parseval for an orthogonal family: `∑_i |∑_{a ∈ S} c_a e_a(i)|² = K ∑_{a ∈ S} |c_a|²`. -/
private lemma interpDetail_parseval {ι κ : Type*} [Fintype ι] [DecidableEq κ] (S : Finset κ)
    (e : κ → ι → ℂ) (K : ℝ)
    (he : ∀ a ∈ S, ∀ b ∈ S, ∑ i, e a i * conj (e b i) = if a = b then (K : ℂ) else 0)
    (c : κ → ℂ) :
    ∑ i, ‖∑ a ∈ S, c a * e a i‖ ^ 2 = K * ∑ a ∈ S, ‖c a‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ a ∈ S, ∑ i, ∑ b ∈ S, c a * e a i * (conj (c b) * conj (e b i)) =
      ∑ b ∈ S, c a * conj (c b) * (if a = b then (K : ℂ) else 0) := by
    intro a ha
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← he a ha b hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl h]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq S a]
  simp only [ha, ↓reduceIte]
  ring

private lemma interpDetail_parseval_full {N : ℕ} [NeZero N] (S : Finset (Site N))
    (c : Site N → ℂ) :
    ∑ x : Site N, ‖∑ a ∈ S, c a * interpDetail_ch a x‖ ^ 2 =
      (N : ℝ) ^ 2 * ∑ a ∈ S, ‖c a‖ ^ 2 :=
  interpDetail_parseval S interpDetail_ch _
    (fun a _ b _ => by rw [interpDetail_ortho]; push_cast; rfl) c

private lemma interpDetail_inversion {N : ℕ} [NeZero N] (u : Site N → ℝ) (x : Site N) :
    (u x : ℂ) = ∑ a, interpDetail_coef u a * interpDetail_ch a x := by
  unfold interpDetail_coef
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ y, ∑ a, ((N : ℂ) ^ 2)⁻¹ * ((u y : ℂ) * conj (interpDetail_ch a y)) *
      interpDetail_ch a x = ((N : ℂ) ^ 2)⁻¹ * (u y : ℂ) * (if x = y then (N : ℂ) ^ 2 else 0) := by
    intro y
    rw [← interpDetail_ortho x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [interpDetail_ch_comm a x, interpDetail_ch_comm a y]
    ring
  rw [Finset.sum_congr rfl fun y _ => h y]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp

/-! ### Box averages of characters -/

/-- The complex centered box average `(2r+1)^{-2} ∑_{o ∈ [−r,r]²} v(x + o)` over integer offsets
with periodic evaluation. -/
def interpDetail_box {N : ℕ} (v : Site N → ℂ) (r : ℕ) (x : Site N) : ℂ :=
  (∑ o ∈ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r,
    v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))) / (2 * (r : ℂ) + 1) ^ 2

/-- The angle `2πα/N` of a residue `t`, with `α` its least absolute representative. -/
def interpDetail_ang {N : ℕ} (t : ZMod N) : ℝ := 2 * Real.pi * t.valMinAbs / N

/-- The one-dimensional box multiplier `D_r(θ) = (2r+1)^{-1} ∑_{|o| ≤ r} cos(θ o)`. -/
def interpDetail_dir (r : ℕ) (θ : ℝ) : ℝ :=
  (∑ o ∈ Finset.Icc (-(r : ℤ)) r, Real.cos (θ * o)) / (2 * r + 1)

private lemma interpDetail_box_real {N : ℕ} [NeZero N] (u : Site N → ℝ) (r : ℕ) (x : Site N) :
    ((maximalBoxAvg u r x : ℝ) : ℂ) = interpDetail_box (fun y => (u y : ℂ)) r x := by
  unfold maximalBoxAvg maximalBoxSum interpDetail_box
  push_cast
  rfl

private lemma interpDetail_ch_off {N : ℕ} [NeZero N] (a : Site N) (o : ℤ × ℤ) :
    interpDetail_ch a ((o.1 : ZMod N), (o.2 : ZMod N)) =
      Complex.exp (↑(interpDetail_ang a.1 * o.1) * Complex.I) *
        Complex.exp (↑(interpDetail_ang a.2 * o.2) * Complex.I) := by
  have e : a.1 * (o.1 : ZMod N) + a.2 * (o.2 : ZMod N) =
      ((a.1.valMinAbs * o.1 + a.2.valMinAbs * o.2 : ℤ) : ZMod N) := by
    simp
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold interpDetail_ch
  rw [e, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  unfold interpDetail_ang
  push_cast
  field_simp

private lemma interpDetail_card_Icc (r : ℕ) :
    ((Finset.Icc (-(r : ℤ)) r).card : ℝ) = 2 * r + 1 := by
  rw [Int.card_Icc]
  have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [this]; push_cast; ring

private lemma interpDetail_sum_exp (r : ℕ) (θ : ℝ) :
    ∑ o ∈ Finset.Icc (-(r : ℤ)) r, Complex.exp (↑(θ * o) * Complex.I) =
      ((∑ o ∈ Finset.Icc (-(r : ℤ)) r, Real.cos (θ * o) : ℝ) : ℂ) := by
  have hs : ∑ o ∈ Finset.Icc (-(r : ℤ)) r, Real.sin (θ * o) = 0 := by
    have h : ∑ o ∈ Finset.Icc (-(r : ℤ)) r, Real.sin (θ * o) =
        ∑ o ∈ Finset.Icc (-(r : ℤ)) r, Real.sin (θ * ((-o : ℤ) : ℝ)) :=
      Finset.sum_nbij' (fun o => -o) (fun o => -o)
        (by intro o ho; simp only [Finset.mem_Icc] at ho ⊢; omega)
        (by intro o ho; simp only [Finset.mem_Icc] at ho ⊢; omega)
        (by simp) (by simp) (by simp)
    simp only [Int.cast_neg, mul_neg, Real.sin_neg, Finset.sum_neg_distrib] at h
    linarith
  simp_rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, hs]
  simp

private lemma interpDetail_box_ch {N : ℕ} [NeZero N] (a : Site N) (r : ℕ) (x : Site N) :
    interpDetail_box (interpDetail_ch a) r x =
      interpDetail_ch a x * ((interpDetail_dir r (interpDetail_ang a.1) *
        interpDetail_dir r (interpDetail_ang a.2) : ℝ) : ℂ) := by
  have hr : (2 * (r : ℂ) + 1) ≠ 0 := by
    have : (2 * (r : ℂ) + 1) = ((2 * r + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.2 (by omega)
  unfold interpDetail_box interpDetail_dir
  simp_rw [interpDetail_ch_add, interpDetail_ch_off]
  rw [← Finset.mul_sum, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, interpDetail_sum_exp, interpDetail_sum_exp]
  push_cast
  field_simp

private lemma interpDetail_dir_abs (r : ℕ) (θ : ℝ) : |interpDetail_dir r θ| ≤ 1 := by
  unfold interpDetail_dir
  have hc := interpDetail_card_Icc r
  have hpos : (0 : ℝ) < 2 * r + 1 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ o ∈ Finset.Icc (-(r : ℤ)) r, |Real.cos (θ * o)|
      ≤ ∑ _o ∈ Finset.Icc (-(r : ℤ)) r, (1 : ℝ) :=
        Finset.sum_le_sum fun o _ => Real.abs_cos_le_one _
    _ = 2 * r + 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hc]

private lemma interpDetail_dir_sub (r : ℕ) (θ : ℝ) :
    |1 - interpDetail_dir r θ| ≤ (r : ℝ) ^ 2 * θ ^ 2 / 2 := by
  unfold interpDetail_dir
  have hc := interpDetail_card_Icc r
  have hpos : (0 : ℝ) < 2 * r + 1 := by positivity
  have e : 1 - (∑ o ∈ Finset.Icc (-(r : ℤ)) r, Real.cos (θ * o)) / (2 * r + 1) =
      (∑ o ∈ Finset.Icc (-(r : ℤ)) r, (1 - Real.cos (θ * o))) / (2 * r + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
    field_simp
  have hb : ∀ o ∈ Finset.Icc (-(r : ℤ)) r,
      0 ≤ 1 - Real.cos (θ * o) ∧ 1 - Real.cos (θ * o) ≤ (r : ℝ) ^ 2 * θ ^ 2 / 2 := by
    intro o ho
    simp only [Finset.mem_Icc] at ho
    refine ⟨by linarith [Real.cos_le_one (θ * o)], ?_⟩
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ * o)
    have h2 : (o : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
      have : |(o : ℝ)| ≤ r := by
        rw [abs_le]; constructor <;> [exact_mod_cast ho.1; exact_mod_cast ho.2]
      have := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
      simpa using this
    nlinarith [sq_nonneg θ]
  rw [e, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun o ho => (hb o ho).1) hpos.le),
    div_le_iff₀ hpos]
  calc ∑ o ∈ Finset.Icc (-(r : ℤ)) r, (1 - Real.cos (θ * o))
      ≤ ∑ _o ∈ Finset.Icc (-(r : ℤ)) r, (r : ℝ) ^ 2 * θ ^ 2 / 2 :=
        Finset.sum_le_sum fun o ho => (hb o ho).2
    _ = (r : ℝ) ^ 2 * θ ^ 2 / 2 * (2 * r + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hc]; ring

/-! ### The detail at a corner -/

/-- The parity weight `w_p(e)`: `δ_0` for even `p`, `(δ_{−1} + δ_1)/2` for odd `p`. -/
def interpDetail_w (p : ℕ) (e : ℤ) : ℝ :=
  if p % 2 = 0 then (if e = 0 then 1 else 0) else (if e = 0 then 0 else 1 / 2)

/-- The three offsets `{−1, 0, 1}`. -/
def interpDetail_E : Finset ℤ := {-1, 0, 1}

/-- The detail at the corner `x_k` of the level-`j` square `k`, for a complex field `v`:
`B_{2^j−1} v(x_k) − ∑_e w_{k₁}(e₁) w_{k₂}(e₂) B_{2^{j+1}−1} v(x_k + 2^j e)`. -/
def interpDetail_T (n j : ℕ) (v : Site (2 ^ n) → ℂ) (k : Site (2 ^ (n - j))) : ℂ :=
  interpDetail_box v (2 ^ j - 1) (interpCorner n j k) -
    ∑ e ∈ interpDetail_E ×ˢ interpDetail_E,
      ((interpDetail_w k.1.val e.1 * interpDetail_w k.2.val e.2 : ℝ) : ℂ) *
        interpDetail_box v (2 ^ (j + 1) - 1)
          (interpCorner n j k + (((2 ^ j * e.1 : ℤ) : ZMod (2 ^ n)),
            ((2 ^ j * e.2 : ℤ) : ZMod (2 ^ n))))

private lemma interpDetail_corner_cast {n i : ℕ} (hi : i ≤ n) (m : ℕ) :
    ((2 ^ i * ((m : ZMod (2 ^ (n - i)))).val : ℕ) : ZMod (2 ^ n)) =
      ((2 ^ i * m : ℕ) : ZMod (2 ^ n)) := by
  have hN : (2 : ℕ) ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast, hN, Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

private lemma interpDetail_hat1_sum {n j : ℕ} (hj : j < n) (κ : ℕ) (hκ : κ < 2 ^ (n - j))
    (f : ZMod (2 ^ n) → ℝ) :
    ∑ p : ZMod (2 ^ (n - (j + 1))), interpHat1 n (j + 1) p ((2 ^ j * κ : ℕ) : ZMod (2 ^ n)) *
        f ((2 ^ (j + 1) * p.val : ℕ) : ZMod (2 ^ n)) =
      ∑ e ∈ interpDetail_E, interpDetail_w κ e *
        f (((2 ^ j * κ : ℕ) : ZMod (2 ^ n)) + ((2 ^ j * e : ℤ) : ZMod (2 ^ n))) := by
  have hN : (2 : ℕ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj.le]
  have hlt : 2 ^ j * κ < 2 ^ n := by
    rw [hN]; exact Nat.mul_lt_mul_of_pos_left hκ (by positivity)
  have hv : ((2 ^ j * κ : ℕ) : ZMod (2 ^ n)).val = 2 ^ j * κ := ZMod.val_cast_of_lt hlt
  have hD : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  have hdiv : 2 ^ j * κ / 2 ^ (j + 1) = κ / 2 := by
    rw [hD, Nat.mul_div_mul_left _ _ (by positivity)]
  have hmod : 2 ^ j * κ % 2 ^ (j + 1) = 2 ^ j * (κ % 2) := by
    rw [hD, Nat.mul_mod_mul_left]
  have hc : ∀ m : ℕ, ((2 ^ (j + 1) * ((m : ZMod (2 ^ (n - (j + 1))))).val : ℕ) : ZMod (2 ^ n)) =
      ((2 ^ (j + 1) * m : ℕ) : ZMod (2 ^ n)) := interpDetail_corner_cast hj
  unfold interpHat1
  rw [hv, hdiv, hmod]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Nat.cast_succ, hc, hc]
  have hR : (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  have hd0 : (0 : ℝ) < 2 ^ j := by positivity
  have hE : ∀ g : ℤ → ℝ, ∑ e ∈ interpDetail_E, g e = g (-1) + g 0 + g 1 := by
    intro g; simp [interpDetail_E, add_assoc]
  rw [hE]
  rcases Nat.mod_two_eq_zero_or_one κ with hb | hb
  · obtain ⟨q, rfl⟩ : ∃ q, κ = 2 * q := ⟨κ / 2, by omega⟩
    have hq : 2 * q / 2 = q := by omega
    have hκ2 : 2 ^ (j + 1) * q = 2 ^ j * (2 * q) := by rw [hD]; ring
    rw [hb, hq, hκ2]
    simp [interpDetail_w, hb]
  · obtain ⟨q, rfl⟩ : ∃ q, κ = 2 * q + 1 := ⟨κ / 2, by omega⟩
    have hq : (2 * q + 1) / 2 = q := by omega
    have h1 : ((2 ^ (j + 1) * q : ℕ) : ZMod (2 ^ n)) =
        ((2 ^ j * (2 * q + 1) : ℕ) : ZMod (2 ^ n)) + ((2 ^ j * (-1) : ℤ) : ZMod (2 ^ n)) := by
      push_cast; ring
    have h2 : ((2 ^ (j + 1) * (q + 1) : ℕ) : ZMod (2 ^ n)) =
        ((2 ^ j * (2 * q + 1) : ℕ) : ZMod (2 ^ n)) + ((2 ^ j * 1 : ℤ) : ZMod (2 ^ n)) := by
      push_cast; ring
    rw [hq, h1, h2, hb]
    simp only [interpDetail_w, hb]
    norm_num
    rw [hR]
    field_simp
    ring

private lemma interpDetail_U_succ {n j : ℕ} (hj : j < n) (g : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) :
    ∑ P : Site (2 ^ (n - (j + 1))), g (interpCorner n (j + 1) P) *
        interpHat n (j + 1) P (interpCorner n j k) =
      ∑ e ∈ interpDetail_E ×ˢ interpDetail_E,
        interpDetail_w k.1.val e.1 * interpDetail_w k.2.val e.2 *
          g (interpCorner n j k + (((2 ^ j * e.1 : ℤ) : ZMod (2 ^ n)),
            ((2 ^ j * e.2 : ℤ) : ZMod (2 ^ n)))) := by
  have h1 := ZMod.val_lt k.1
  have h2 := ZMod.val_lt k.2
  set t1 : ZMod (2 ^ n) := ((2 ^ j * k.1.val : ℕ) : ZMod (2 ^ n)) with ht1
  set t2 : ZMod (2 ^ n) := ((2 ^ j * k.2.val : ℕ) : ZMod (2 ^ n)) with ht2
  set C : ZMod (2 ^ (n - (j + 1))) → ZMod (2 ^ n) :=
    fun p => ((2 ^ (j + 1) * p.val : ℕ) : ZMod (2 ^ n)) with hC
  have hk : interpCorner n j k = (t1, t2) := rfl
  have hP : ∀ P : Site (2 ^ (n - (j + 1))), interpCorner n (j + 1) P = (C P.1, C P.2) :=
    fun P => rfl
  rw [hk, Fintype.sum_prod_type, Finset.sum_product]
  simp only [hP, interpHat, Prod.mk_add_mk]
  calc ∑ p1 : ZMod (2 ^ (n - (j + 1))), ∑ p2 : ZMod (2 ^ (n - (j + 1))),
        g (C p1, C p2) * (interpHat1 n (j + 1) p1 t1 * interpHat1 n (j + 1) p2 t2)
      = ∑ p1 : ZMod (2 ^ (n - (j + 1))), interpHat1 n (j + 1) p1 t1 *
          ∑ e2 ∈ interpDetail_E, interpDetail_w k.2.val e2 *
            g (C p1, t2 + ((2 ^ j * e2 : ℤ) : ZMod (2 ^ n))) := by
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [← interpDetail_hat1_sum hj _ h2 (fun t => g (C p1, t)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun p2 _ => by ring
    _ = ∑ e2 ∈ interpDetail_E, interpDetail_w k.2.val e2 *
          ∑ p1 : ZMod (2 ^ (n - (j + 1))), interpHat1 n (j + 1) p1 t1 *
            g (C p1, t2 + ((2 ^ j * e2 : ℤ) : ZMod (2 ^ n))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e2 _ => Finset.sum_congr rfl fun p1 _ => by ring
    _ = ∑ e2 ∈ interpDetail_E, interpDetail_w k.2.val e2 *
          ∑ e1 ∈ interpDetail_E, interpDetail_w k.1.val e1 *
            g (t1 + ((2 ^ j * e1 : ℤ) : ZMod (2 ^ n)), t2 + ((2 ^ j * e2 : ℤ) : ZMod (2 ^ n))) := by
        refine Finset.sum_congr rfl fun e2 _ => ?_
        rw [interpDetail_hat1_sum hj _ h1
          (fun s => g (s, t2 + ((2 ^ j * e2 : ℤ) : ZMod (2 ^ n))))]
    _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => by ring

private lemma interpDetail_struct {n j : ℕ} (hj : j < n) (u : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) :
    ((interpU n u j (interpCorner n j k) - interpU n u (j + 1) (interpCorner n j k) : ℝ) : ℂ) =
      interpDetail_T n j (fun y => (u y : ℂ)) k := by
  rw [interp_node_eq n j hj.le u k]
  conv_lhs => rw [interpU]
  rw [interpDetail_U_succ hj (interpNode u (j + 1)) k]
  unfold interpDetail_T interpNode
  push_cast
  simp_rw [interpDetail_box_real]

/-! ### The multiplier of the detail -/

/-- The parity factor `c_p(θ)`: `1` for even `p`, `cos(2^j θ)` for odd `p`. -/
def interpDetail_par (j p : ℕ) (θ : ℝ) : ℝ := if p % 2 = 0 then 1 else Real.cos (2 ^ j * θ)

/-- The multiplier of the detail at a corner of parity `(p₁, p₂)` on the character with angles
`(θ₁, θ₂)`:
`D_{2^j−1}(θ₁) D_{2^j−1}(θ₂) − c_{p₁}(θ₁) c_{p₂}(θ₂) D_{2^{j+1}−1}(θ₁) D_{2^{j+1}−1}(θ₂)`. -/
def interpDetail_mult (j p₁ p₂ : ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  interpDetail_dir (2 ^ j - 1) θ₁ * interpDetail_dir (2 ^ j - 1) θ₂ -
    interpDetail_par j p₁ θ₁ * interpDetail_par j p₂ θ₂ *
      (interpDetail_dir (2 ^ (j + 1) - 1) θ₁ * interpDetail_dir (2 ^ (j + 1) - 1) θ₂)

private lemma interpDetail_box_sum {N : ℕ} [NeZero N] {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (f : κ → Site N → ℂ) (r : ℕ) (x : Site N) :
    interpDetail_box (fun y => ∑ a ∈ S, c a * f a y) r x =
      ∑ a ∈ S, c a * interpDetail_box (f a) r x := by
  unfold interpDetail_box
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma interpDetail_T_sum {n j : ℕ} {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (f : κ → Site (2 ^ n) → ℂ) (k : Site (2 ^ (n - j))) :
    interpDetail_T n j (fun y => ∑ a ∈ S, c a * f a y) k =
      ∑ a ∈ S, c a * interpDetail_T n j (f a) k := by
  unfold interpDetail_T
  simp_rw [interpDetail_box_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := interpDetail_E ×ˢ interpDetail_E), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

private lemma interpDetail_par_exp (j p : ℕ) (θ : ℝ) :
    ∑ e ∈ interpDetail_E, (interpDetail_w p e : ℂ) *
      Complex.exp (↑(θ * ((2 ^ j * e : ℤ) : ℝ)) * Complex.I) = (interpDetail_par j p θ : ℂ) := by
  have hE : ∀ g : ℤ → ℂ, ∑ e ∈ interpDetail_E, g e = g (-1) + g 0 + g 1 := by
    intro g; simp [interpDetail_E, add_assoc]
  rw [hE]
  by_cases hp : p % 2 = 0
  · simp [interpDetail_w, interpDetail_par, hp]
  · have ea : (↑(θ * ((2 ^ j * (-1) : ℤ) : ℝ)) * Complex.I : ℂ) =
        -(↑(2 ^ j * θ : ℝ)) * Complex.I := by push_cast; ring
    have eb : (↑(θ * ((2 ^ j * 1 : ℤ) : ℝ)) * Complex.I : ℂ) =
        (↑(2 ^ j * θ : ℝ)) * Complex.I := by push_cast; ring
    rw [ea, eb]
    simp only [interpDetail_w, interpDetail_par, hp, ↓reduceIte]
    rw [Complex.ofReal_cos, Complex.cos]
    norm_num
    ring

private lemma interpDetail_T_ch {n j : ℕ} (a : Site (2 ^ n)) (k : Site (2 ^ (n - j))) :
    interpDetail_T n j (interpDetail_ch a) k =
      (interpDetail_mult j k.1.val k.2.val (interpDetail_ang a.1) (interpDetail_ang a.2) : ℂ) *
        interpDetail_ch a (interpCorner n j k) := by
  unfold interpDetail_T
  simp_rw [interpDetail_box_ch, interpDetail_ch_add]
  have hoff : ∀ e : ℤ × ℤ, interpDetail_ch a (((2 ^ j * e.1 : ℤ) : ZMod (2 ^ n)),
      ((2 ^ j * e.2 : ℤ) : ZMod (2 ^ n))) =
      Complex.exp (↑(interpDetail_ang a.1 * ((2 ^ j * e.1 : ℤ) : ℝ)) * Complex.I) *
        Complex.exp (↑(interpDetail_ang a.2 * ((2 ^ j * e.2 : ℤ) : ℝ)) * Complex.I) :=
    fun e => interpDetail_ch_off a (2 ^ j * e.1, 2 ^ j * e.2)
  simp_rw [hoff]
  have hsum : ∑ e ∈ interpDetail_E ×ˢ interpDetail_E,
      ((interpDetail_w k.1.val e.1 * interpDetail_w k.2.val e.2 : ℝ) : ℂ) *
        (interpDetail_ch a (interpCorner n j k) *
          (Complex.exp (↑(interpDetail_ang a.1 * ((2 ^ j * e.1 : ℤ) : ℝ)) * Complex.I) *
            Complex.exp (↑(interpDetail_ang a.2 * ((2 ^ j * e.2 : ℤ) : ℝ)) * Complex.I)) *
          ((interpDetail_dir (2 ^ (j + 1) - 1) (interpDetail_ang a.1) *
            interpDetail_dir (2 ^ (j + 1) - 1) (interpDetail_ang a.2) : ℝ) : ℂ)) =
      interpDetail_ch a (interpCorner n j k) *
        ((interpDetail_par j k.1.val (interpDetail_ang a.1) *
          interpDetail_par j k.2.val (interpDetail_ang a.2) *
          (interpDetail_dir (2 ^ (j + 1) - 1) (interpDetail_ang a.1) *
            interpDetail_dir (2 ^ (j + 1) - 1) (interpDetail_ang a.2)) : ℝ) : ℂ) := by
    rw [Finset.sum_product]
    dsimp only
    push_cast
    rw [← interpDetail_par_exp j k.1.val, ← interpDetail_par_exp j k.2.val,
      Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    push_cast
    ring
  rw [hsum]
  unfold interpDetail_mult
  push_cast
  ring

/-- `|1 − xy| ≤ |1 − x| + |1 − y|` for `|x| ≤ 1`. -/
private lemma interpDetail_one_sub_mul {x y : ℝ} (hx : |x| ≤ 1) :
    |1 - x * y| ≤ |1 - x| + |1 - y| := by
  have e : 1 - x * y = (1 - x) + x * (1 - y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hx

private lemma interpDetail_par_abs (j p : ℕ) (θ : ℝ) : |interpDetail_par j p θ| ≤ 1 := by
  unfold interpDetail_par; split_ifs
  · simp
  · exact Real.abs_cos_le_one _

private lemma interpDetail_par_sub (j p : ℕ) (θ : ℝ) :
    |1 - interpDetail_par j p θ| ≤ ((2 : ℝ) ^ j) ^ 2 * θ ^ 2 / 2 := by
  unfold interpDetail_par; split_ifs
  · simp only [sub_self, abs_zero]; positivity
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 ^ j * θ)
    have h2 := Real.cos_le_one (2 ^ j * θ)
    rw [abs_of_nonneg (by linarith)]
    nlinarith

private lemma interpDetail_mult_le (j p₁ p₂ : ℕ) (θ₁ θ₂ : ℝ) :
    |interpDetail_mult j p₁ p₂ θ₁ θ₂| ≤ 3 * ((2 : ℝ) ^ j) ^ 2 * (θ₁ ^ 2 + θ₂ ^ 2) := by
  have hd : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have c1 : ((2 ^ j - 1 : ℕ) : ℝ) = 2 ^ j - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have c2 : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) = 2 * 2 ^ j - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have x1 := interpDetail_dir_sub (2 ^ j - 1) θ₁
  have x2 := interpDetail_dir_sub (2 ^ j - 1) θ₂
  have z1 := interpDetail_dir_sub (2 ^ (j + 1) - 1) θ₁
  have z2 := interpDetail_dir_sub (2 ^ (j + 1) - 1) θ₂
  rw [c1] at x1 x2
  rw [c2] at z1 z2
  have y1 := interpDetail_par_sub j p₁ θ₁
  have y2 := interpDetail_par_sub j p₂ θ₂
  have ax1 := interpDetail_dir_abs (2 ^ j - 1) θ₁
  have ay1 := interpDetail_par_abs j p₁ θ₁
  have ay2 := interpDetail_par_abs j p₂ θ₂
  have az1 := interpDetail_dir_abs (2 ^ (j + 1) - 1) θ₁
  have ayy : |interpDetail_par j p₁ θ₁ * interpDetail_par j p₂ θ₂| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul ay1 ay2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hX := interpDetail_one_sub_mul (y := interpDetail_dir (2 ^ j - 1) θ₂) ax1
  have hY := interpDetail_one_sub_mul (y := interpDetail_par j p₂ θ₂) ay1
  have hZ := interpDetail_one_sub_mul (y := interpDetail_dir (2 ^ (j + 1) - 1) θ₂) az1
  have hW := interpDetail_one_sub_mul
    (y := interpDetail_dir (2 ^ (j + 1) - 1) θ₁ * interpDetail_dir (2 ^ (j + 1) - 1) θ₂) ayy
  have e : interpDetail_mult j p₁ p₂ θ₁ θ₂ =
      (1 - interpDetail_par j p₁ θ₁ * interpDetail_par j p₂ θ₂ *
        (interpDetail_dir (2 ^ (j + 1) - 1) θ₁ * interpDetail_dir (2 ^ (j + 1) - 1) θ₂)) -
      (1 - interpDetail_dir (2 ^ j - 1) θ₁ * interpDetail_dir (2 ^ j - 1) θ₂) := by
    unfold interpDetail_mult; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have k1 : ((2 : ℝ) ^ j - 1) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
  have k2 : (2 * (2 : ℝ) ^ j - 1) ^ 2 ≤ 4 * ((2 : ℝ) ^ j) ^ 2 := by nlinarith
  have s1 := sq_nonneg θ₁
  have s2 := sq_nonneg θ₂
  have m1 : (2 * (2 : ℝ) ^ j - 1) ^ 2 * θ₁ ^ 2 ≤ 4 * ((2 : ℝ) ^ j) ^ 2 * θ₁ ^ 2 :=
    mul_le_mul_of_nonneg_right k2 s1
  have m2 : (2 * (2 : ℝ) ^ j - 1) ^ 2 * θ₂ ^ 2 ≤ 4 * ((2 : ℝ) ^ j) ^ 2 * θ₂ ^ 2 :=
    mul_le_mul_of_nonneg_right k2 s2
  have m3 : ((2 : ℝ) ^ j - 1) ^ 2 * θ₁ ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 * θ₁ ^ 2 :=
    mul_le_mul_of_nonneg_right k1 s1
  have m4 : ((2 : ℝ) ^ j - 1) ^ 2 * θ₂ ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 * θ₂ ^ 2 :=
    mul_le_mul_of_nonneg_right k1 s2
  linarith

/-! ### The high frequencies: overlap counting -/

private lemma interpDetail_count1 {n j : ℕ} (hj : j ≤ n) (g : ZMod (2 ^ n) → ℝ)
    (hg : ∀ t, 0 ≤ g t) (s : ℤ) (hs : |s| ≤ 2 ^ j) (r : ℕ) (hr : r + 1 ≤ 2 * 2 ^ j) :
    ∑ κ : ZMod (2 ^ (n - j)), ∑ o ∈ Finset.Icc (-(r : ℤ)) r,
        g (((2 ^ j * κ.val : ℕ) : ZMod (2 ^ n)) + ((s + o : ℤ) : ZMod (2 ^ n))) ≤
      6 * ∑ t, g t := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, 2 ^ j = d := ⟨_, rfl⟩
  have hN : (2 : ℕ) ^ n = d * 2 ^ (n - j) := by rw [← hd, ← pow_add, Nat.add_sub_cancel' hj]
  have hdz : (2 : ℤ) ^ j = d := by rw [← hd]; push_cast; ring
  rw [hdz] at hs
  rw [hd] at hr ⊢
  have hd0 : (0 : ℤ) < d := by rw [← hdz]; positivity
  set P : ℕ := 2 ^ (n - j) with hP
  set Φ : ZMod P × ℤ → ZMod (2 ^ n) :=
    fun x => ((d * x.1.val : ℕ) : ZMod (2 ^ n)) + ((s + x.2 : ℤ) : ZMod (2 ^ n)) with hΦ
  rw [← Finset.sum_product' (f := fun κ o => g (Φ (κ, o))), Finset.sum_comp]
  have hfib : ∀ t,
      ({x ∈ (Finset.univ : Finset (ZMod P)) ×ˢ Finset.Icc (-(r : ℤ)) r | Φ x = t}).card ≤ 6 := by
    intro t
    have hc : (Finset.Ico (0 : ℤ) 6).card = 6 := by simp
    rw [← hc]
    refine Finset.card_le_card_of_injOn (fun x => (s + x.2 + 3 * d) / d) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc,
        true_and, Set.mem_ofPred_eq] at hx
      have h1 := (abs_le.1 hs).1
      have h2 := (abs_le.1 hs).2
      simp only [Finset.coe_Ico, Set.mem_Ico]
      have hr' : (r : ℤ) + 1 ≤ 2 * d := by exact_mod_cast hr
      constructor
      · exact Int.ediv_nonneg (by omega) hd0.le
      · rw [Int.ediv_lt_iff_lt_mul hd0]; omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc,
        true_and, Set.mem_ofPred_eq] at hx hy
      have key : ∀ z : ZMod P × ℤ, Φ z = t →
          ((2 ^ n : ℕ) : ℤ) ∣ (t.val : ℤ) - (d * z.1.val + s + z.2) := by
        intro z hz
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        rw [← hz, hΦ]
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      have dx := key x hx.2
      have dy := key y hy.2
      have hNd : ((2 ^ n : ℕ) : ℤ) = d * P := by rw [hN]; push_cast; ring
      rw [hNd] at dx dy
      have dxy : (d : ℤ) * P ∣ d * ((x.1.val : ℤ) - y.1.val) + (x.2 - y.2) := by
        have := dvd_sub dy dx
        convert this using 1; ring
      have do2 : (d : ℤ) ∣ x.2 - y.2 := by
        have h1 : (d : ℤ) ∣ d * ((x.1.val : ℤ) - y.1.val) + (x.2 - y.2) :=
          dvd_trans (dvd_mul_right _ _) dxy
        have h2 : (d : ℤ) ∣ d * ((x.1.val : ℤ) - y.1.val) := dvd_mul_right _ _
        have := dvd_sub h1 h2
        simpa using this
      have ho : x.2 = y.2 := by
        have hX := Int.emod_add_mul_ediv (s + x.2 + 3 * d) d
        have hY := Int.emod_add_mul_ediv (s + y.2 + 3 * d) d
        have mX := Int.emod_nonneg (s + x.2 + 3 * d) hd0.ne'
        have mY := Int.emod_nonneg (s + y.2 + 3 * d) hd0.ne'
        have lX := Int.emod_lt_of_pos (s + x.2 + 3 * d) hd0
        have lY := Int.emod_lt_of_pos (s + y.2 + 3 * d) hd0
        simp only at hxy
        rw [hxy] at hX
        have e : x.2 - y.2 = (s + x.2 + 3 * d) % d - (s + y.2 + 3 * d) % d := by linarith
        have := Int.eq_zero_of_abs_lt_dvd do2 (by rw [e, abs_lt]; constructor <;> linarith)
        linarith
      have dk : (P : ℤ) ∣ (x.1.val : ℤ) - y.1.val := by
        rw [ho, sub_self, add_zero] at dxy
        exact (mul_dvd_mul_iff_left hd0.ne').1 dxy
      have hk : x.1.val = y.1.val := by
        have a1 := ZMod.val_lt x.1
        have a2 := ZMod.val_lt y.1
        have := Int.eq_zero_of_abs_lt_dvd dk (by rw [abs_lt]; constructor <;> omega)
        omega
      exact Prod.ext (ZMod.val_injective _ hk) ho
  calc ∑ b ∈ Finset.image Φ ((Finset.univ : Finset (ZMod P)) ×ˢ Finset.Icc (-(r : ℤ)) r),
        ({x ∈ (Finset.univ : Finset (ZMod P)) ×ˢ Finset.Icc (-(r : ℤ)) r | Φ x = b}).card • g b
      ≤ ∑ b ∈ Finset.image Φ ((Finset.univ : Finset (ZMod P)) ×ˢ Finset.Icc (-(r : ℤ)) r),
          6 * g b := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib b) (hg b)
    _ ≤ ∑ b, 6 * g b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun b _ _ => mul_nonneg (by norm_num) (hg b))
    _ = 6 * ∑ t, g t := by rw [Finset.mul_sum]

private lemma interpDetail_count2 {n j : ℕ} (hj : j ≤ n) (f : Site (2 ^ n) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (s : ℤ × ℤ) (hs1 : |s.1| ≤ 2 ^ j) (hs2 : |s.2| ≤ 2 ^ j) (r : ℕ)
    (hr : r + 1 ≤ 2 * 2 ^ j) :
    ∑ k : Site (2 ^ (n - j)), ∑ o ∈ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r,
        f (interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n))) +
          ((o.1 : ZMod (2 ^ n)), (o.2 : ZMod (2 ^ n)))) ≤ 36 * ∑ x, f x := by
  set I := Finset.Icc (-(r : ℤ)) r with hI
  have hpt : ∀ (k : Site (2 ^ (n - j))) (o : ℤ × ℤ),
      interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n))) +
        ((o.1 : ZMod (2 ^ n)), (o.2 : ZMod (2 ^ n))) =
      (((2 ^ j * k.1.val : ℕ) : ZMod (2 ^ n)) + ((s.1 + o.1 : ℤ) : ZMod (2 ^ n)),
        ((2 ^ j * k.2.val : ℕ) : ZMod (2 ^ n)) + ((s.2 + o.2 : ℤ) : ZMod (2 ^ n))) := by
    intro k o
    unfold interpCorner
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  simp_rw [hpt]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_product]
  calc ∑ k1 : ZMod (2 ^ (n - j)), ∑ k2 : ZMod (2 ^ (n - j)), ∑ o1 ∈ I, ∑ o2 ∈ I,
        f (((2 ^ j * k1.val : ℕ) : ZMod (2 ^ n)) + ((s.1 + o1 : ℤ) : ZMod (2 ^ n)),
          ((2 ^ j * k2.val : ℕ) : ZMod (2 ^ n)) + ((s.2 + o2 : ℤ) : ZMod (2 ^ n)))
      = ∑ k1 : ZMod (2 ^ (n - j)), ∑ o1 ∈ I, ∑ k2 : ZMod (2 ^ (n - j)), ∑ o2 ∈ I,
          f (((2 ^ j * k1.val : ℕ) : ZMod (2 ^ n)) + ((s.1 + o1 : ℤ) : ZMod (2 ^ n)),
            ((2 ^ j * k2.val : ℕ) : ZMod (2 ^ n)) + ((s.2 + o2 : ℤ) : ZMod (2 ^ n))) :=
        Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
    _ ≤ ∑ k1 : ZMod (2 ^ (n - j)), ∑ o1 ∈ I, 6 * ∑ t2 : ZMod (2 ^ n),
          f (((2 ^ j * k1.val : ℕ) : ZMod (2 ^ n)) + ((s.1 + o1 : ℤ) : ZMod (2 ^ n)), t2) :=
        Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun o1 _ =>
          interpDetail_count1 hj (fun t => f (_, t)) (fun t => hf _) s.2 hs2 r hr
    _ = 6 * ∑ t2 : ZMod (2 ^ n), ∑ k1 : ZMod (2 ^ (n - j)), ∑ o1 ∈ I,
          f (((2 ^ j * k1.val : ℕ) : ZMod (2 ^ n)) + ((s.1 + o1 : ℤ) : ZMod (2 ^ n)), t2) := by
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [eq_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun k1 _ => by rw [Finset.sum_comm]
    _ ≤ 6 * ∑ t2 : ZMod (2 ^ n), (6 : ℝ) * ∑ t1 : ZMod (2 ^ n), f (t1, t2) := by
        gcongr with t2
        exact interpDetail_count1 hj (fun t => f (t, t2)) (fun t => hf _) s.1 hs1 r hr
    _ = 36 * ∑ x, f x := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.mul_sum, ← mul_assoc]
        norm_num

private lemma interpDetail_box_sq {N : ℕ} [NeZero N] (v : Site N → ℂ) (r : ℕ) (x : Site N) :
    ‖interpDetail_box v r x‖ ^ 2 ≤
      (∑ o ∈ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r,
        ‖v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖ ^ 2) / (2 * (r : ℝ) + 1) ^ 2 := by
  set I := Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r with hI
  have hcard : ((I.card : ℕ) : ℝ) = (2 * (r : ℝ) + 1) ^ 2 := by
    rw [hI, Finset.card_product]; push_cast; rw [interpDetail_card_Icc]; ring
  have hpos : (0 : ℝ) < (2 * (r : ℝ) + 1) ^ 2 := by positivity
  have hn : ‖interpDetail_box v r x‖ =
      ‖∑ o ∈ I, v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖ / (2 * (r : ℝ) + 1) ^ 2 := by
    unfold interpDetail_box
    rw [norm_div, norm_pow]
    congr 2
    have : (2 * (r : ℂ) + 1) = ((2 * (r : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∑ o ∈ I, v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖ ≤
      ∑ o ∈ I, ‖v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := I)
    (f := fun o => ‖v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖)
  rw [hcard] at h2
  rw [hn, div_pow, div_le_div_iff₀ (by positivity) hpos]
  have h3 : ‖∑ o ∈ I, v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖ ^ 2 ≤
      (∑ o ∈ I, ‖v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖∑ o ∈ I, v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖ ^ 2 * (2 * (r : ℝ) + 1) ^ 2
      ≤ (2 * (r : ℝ) + 1) ^ 2 * (∑ o ∈ I, ‖v (x + ((o.1 : ZMod N), (o.2 : ZMod N)))‖ ^ 2) *
          (2 * (r : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (h3.trans h2) hpos.le
    _ = _ := by ring

private lemma interpDetail_box_shift_sq {n j : ℕ} (hj : j ≤ n) (v : Site (2 ^ n) → ℂ)
    (s : ℤ × ℤ) (hs1 : |s.1| ≤ 2 ^ j) (hs2 : |s.2| ≤ 2 ^ j) (r : ℕ) (hr : r + 1 ≤ 2 * 2 ^ j)
    (hr' : (2 : ℝ) ^ j ≤ 2 * r + 1) :
    ∑ k : Site (2 ^ (n - j)), ‖interpDetail_box v r
        (interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n))))‖ ^ 2 ≤
      36 / ((2 : ℝ) ^ j) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 * (r : ℝ) + 1) ^ 2 := by positivity
  have hd : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 := by positivity
  have hS : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun x _ => by positivity
  calc ∑ k : Site (2 ^ (n - j)), ‖interpDetail_box v r
        (interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n))))‖ ^ 2
      ≤ ∑ k : Site (2 ^ (n - j)),
          (∑ o ∈ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r,
            ‖v (interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n))) +
              ((o.1 : ZMod (2 ^ n)), (o.2 : ZMod (2 ^ n))))‖ ^ 2) / (2 * (r : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun k _ => interpDetail_box_sq _ _ _
    _ = (∑ k : Site (2 ^ (n - j)),
          ∑ o ∈ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r,
            ‖v (interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n))) +
              ((o.1 : ZMod (2 ^ n)), (o.2 : ZMod (2 ^ n))))‖ ^ 2) / (2 * (r : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_div]
    _ ≤ (36 * ∑ x, ‖v x‖ ^ 2) / (2 * (r : ℝ) + 1) ^ 2 := by
        gcongr
        exact interpDetail_count2 hj (fun x => ‖v x‖ ^ 2) (fun x => by positivity) s hs1 hs2 r hr
    _ ≤ (36 * ∑ x, ‖v x‖ ^ 2) / ((2 : ℝ) ^ j) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hd (by gcongr)
    _ = 36 / ((2 : ℝ) ^ j) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

private lemma interpDetail_w_nonneg (p : ℕ) (e : ℤ) : 0 ≤ interpDetail_w p e := by
  unfold interpDetail_w; split_ifs <;> norm_num

private lemma interpDetail_w_le (p : ℕ) (e : ℤ) : interpDetail_w p e ≤ 1 := by
  unfold interpDetail_w; split_ifs <;> norm_num

private lemma interpDetail_E_abs {e : ℤ} (he : e ∈ interpDetail_E) : |e| ≤ 1 := by
  simp only [interpDetail_E, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> norm_num

/-- The detail is bounded on `ℓ²`: `∑_k |T_k v|² ≤ 5904 · 4^{−j} ∑_x |v(x)|²`. -/
private lemma interpDetail_T_sq {n j : ℕ} (hj : j ≤ n) (v : Site (2 ^ n) → ℂ) :
    ∑ k : Site (2 ^ (n - j)), ‖interpDetail_T n j v k‖ ^ 2 ≤
      5904 / ((2 : ℝ) ^ j) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
  set S := ∑ x, ‖v x‖ ^ 2 with hS
  set EE := interpDetail_E ×ˢ interpDetail_E with hEE
  have hcard : ((EE.card : ℕ) : ℝ) = 9 := by rw [hEE]; rfl
  set B1 : Site (2 ^ (n - j)) → ℂ := fun k => interpDetail_box v (2 ^ j - 1) (interpCorner n j k)
    with hB1
  set B2 : Site (2 ^ (n - j)) → ℤ × ℤ → ℂ := fun k e => interpDetail_box v (2 ^ (j + 1) - 1)
    (interpCorner n j k + (((2 ^ j * e.1 : ℤ) : ZMod (2 ^ n)), ((2 ^ j * e.2 : ℤ) : ZMod (2 ^ n))))
    with hB2
  have hpt : ∀ k, ‖interpDetail_T n j v k‖ ^ 2 ≤ 2 * ‖B1 k‖ ^ 2 + 18 * ∑ e ∈ EE, ‖B2 k e‖ ^ 2 := by
    intro k
    have h1 : ‖interpDetail_T n j v k‖ ≤ ‖B1 k‖ + ∑ e ∈ EE, ‖B2 k e‖ := by
      unfold interpDetail_T
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (interpDetail_w_nonneg _ _) (interpDetail_w_nonneg _ _))]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      exact (mul_le_mul (interpDetail_w_le _ _) (interpDetail_w_le _ _)
        (interpDetail_w_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
    have h2 := sq_sum_le_card_mul_sum_sq (s := EE) (f := fun e => ‖B2 k e‖)
    rw [hcard] at h2
    have h3 : ‖interpDetail_T n j v k‖ ^ 2 ≤ (‖B1 k‖ + ∑ e ∈ EE, ‖B2 k e‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖B1 k‖ - ∑ e ∈ EE, ‖B2 k e‖)]
  have hd1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have c1 : ((2 ^ j - 1 : ℕ) : ℝ) = 2 ^ j - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have c2 : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) = 2 * 2 ^ j - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have hB1s : ∑ k, ‖B1 k‖ ^ 2 ≤ 36 / ((2 : ℝ) ^ j) ^ 2 * S := by
    have := interpDetail_box_shift_sq hj v (0, 0) (by simp) (by simp) (2 ^ j - 1)
      (by have := @Nat.one_le_two_pow j; omega) (by rw [c1]; linarith)
    simpa only [Int.cast_zero, Prod.mk_zero_zero, add_zero] using this
  have hB2s : ∀ e ∈ EE, ∑ k, ‖B2 k e‖ ^ 2 ≤ 36 / ((2 : ℝ) ^ j) ^ 2 * S := by
    intro e he
    rw [hEE, Finset.mem_product] at he
    have a1 := interpDetail_E_abs he.1
    have a2 := interpDetail_E_abs he.2
    have hd0 : (0 : ℤ) ≤ 2 ^ j := by positivity
    exact interpDetail_box_shift_sq hj v (2 ^ j * e.1, 2 ^ j * e.2)
      (by simp only [abs_mul, abs_pow, abs_two]; nlinarith [abs_nonneg e.1])
      (by simp only [abs_mul, abs_pow, abs_two]; nlinarith [abs_nonneg e.2])
      (2 ^ (j + 1) - 1) (by rw [pow_succ]; have := @Nat.one_le_two_pow j; omega)
      (by rw [c2]; linarith)
  calc ∑ k, ‖interpDetail_T n j v k‖ ^ 2
      ≤ ∑ k, (2 * ‖B1 k‖ ^ 2 + 18 * ∑ e ∈ EE, ‖B2 k e‖ ^ 2) := Finset.sum_le_sum fun k _ => hpt k
    _ = 2 * (∑ k, ‖B1 k‖ ^ 2) + 18 * ∑ e ∈ EE, ∑ k, ‖B2 k e‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * (36 / ((2 : ℝ) ^ j) ^ 2 * S) + 18 * ∑ _e ∈ EE, 36 / ((2 : ℝ) ^ j) ^ 2 * S := by
        gcongr with e he
        exact hB2s e he
    _ = 5904 / ((2 : ℝ) ^ j) ^ 2 * S := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-! ### The low frequencies: sampling on the corners -/

/-- The sup norm `max(|α₁|, |α₂|)` of the least absolute representatives of a frequency. -/
def interpDetail_A {N : ℕ} (a : Site N) : ℕ := max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs

/-- The level-`j` low frequencies, `2^{j+1} max(|α₁|, |α₂|) < 2^n`. -/
def interpDetail_low (n j : ℕ) : Finset (Site (2 ^ n)) :=
  Finset.univ.filter fun a => 2 ^ (j + 1) * interpDetail_A a < 2 ^ n

private lemma interpDetail_char_scale {n j : ℕ} (hj : j ≤ n) (z : ℤ) :
    ZMod.stdAddChar (N := 2 ^ n) (((2 ^ j * z : ℤ) : ZMod (2 ^ n))) =
      ZMod.stdAddChar (N := 2 ^ (n - j)) ((z : ℤ) : ZMod (2 ^ (n - j))) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hN : (2 : ℂ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have h1 : (2 : ℂ) ^ (n - j) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [hN]
  field_simp

private lemma interpDetail_grid_sum {n j : ℕ} (hj : j ≤ n) (b₁ b₂ : ℤ) :
    ∑ k : Site (2 ^ (n - j)), ZMod.stdAddChar (N := 2 ^ n)
        ((b₁ : ZMod (2 ^ n)) * ((2 ^ j * k.1.val : ℕ) : ZMod (2 ^ n)) +
          (b₂ : ZMod (2 ^ n)) * ((2 ^ j * k.2.val : ℕ) : ZMod (2 ^ n))) =
      if ((2 ^ (n - j) : ℕ) : ℤ) ∣ b₁ ∧ ((2 ^ (n - j) : ℕ) : ℤ) ∣ b₂
        then ((2 ^ (n - j) : ℕ) : ℂ) ^ 2 else 0 := by
  have hc : ∀ (b : ℤ) (κ : ZMod (2 ^ (n - j))),
      ZMod.stdAddChar (N := 2 ^ n) ((b : ZMod (2 ^ n)) * ((2 ^ j * κ.val : ℕ) : ZMod (2 ^ n))) =
        ZMod.stdAddChar (N := 2 ^ (n - j)) (κ * (b : ZMod (2 ^ (n - j)))) := by
    intro b κ
    have e1 : (b : ZMod (2 ^ n)) * ((2 ^ j * κ.val : ℕ) : ZMod (2 ^ n)) =
        ((2 ^ j * (b * κ.val) : ℤ) : ZMod (2 ^ n)) := by push_cast; ring
    have e2 : κ * (b : ZMod (2 ^ (n - j))) = ((b * κ.val : ℤ) : ZMod (2 ^ (n - j))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [e1, e2, interpDetail_char_scale hj]
  rw [Fintype.sum_prod_type]
  simp_rw [AddChar.map_add_eq_mul, hc]
  rw [← Finset.sum_mul_sum, interpDetail_sum_mulShift, interpDetail_sum_mulShift]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp_all [sq]

private lemma interpDetail_low_bound {n j : ℕ} (hj : j ≤ n) {a : Site (2 ^ n)}
    (ha : a ∈ interpDetail_low n j) :
    2 * a.1.valMinAbs.natAbs < 2 ^ (n - j) ∧ 2 * a.2.valMinAbs.natAbs < 2 ^ (n - j) := by
  simp only [interpDetail_low, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have hN : (2 : ℕ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have hA : 2 * interpDetail_A a < 2 ^ (n - j) := by
    have e : 2 ^ (j + 1) * interpDetail_A a = 2 ^ j * (2 * interpDetail_A a) := by ring
    have ha2 : 2 ^ j * (2 * interpDetail_A a) < 2 ^ j * 2 ^ (n - j) := by
      rw [← e, ← hN]; exact ha
    exact Nat.lt_of_mul_lt_mul_left ha2
  unfold interpDetail_A at hA
  constructor <;> omega

private lemma interpDetail_grid_ortho {n j : ℕ} (hj : j ≤ n) (a b : Site (2 ^ n))
    (ha : a ∈ interpDetail_low n j) (hb : b ∈ interpDetail_low n j) :
    ∑ k : Site (2 ^ (n - j)), interpDetail_ch a (interpCorner n j k) *
        conj (interpDetail_ch b (interpCorner n j k)) =
      if a = b then (((((2 ^ (n - j) : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) else 0 := by
  simp_rw [interpDetail_ch_mul_conj]
  have e : ∀ k : Site (2 ^ (n - j)), interpDetail_ch (a - b) (interpCorner n j k) =
      ZMod.stdAddChar (N := 2 ^ n)
        (((a.1.valMinAbs - b.1.valMinAbs : ℤ) : ZMod (2 ^ n)) *
            ((2 ^ j * k.1.val : ℕ) : ZMod (2 ^ n)) +
          ((a.2.valMinAbs - b.2.valMinAbs : ℤ) : ZMod (2 ^ n)) *
            ((2 ^ j * k.2.val : ℕ) : ZMod (2 ^ n))) := by
    intro k
    unfold interpDetail_ch interpCorner
    push_cast
    simp only [Prod.fst_sub, Prod.snd_sub]
  simp_rw [e]
  rw [interpDetail_grid_sum hj]
  obtain ⟨a1, a2⟩ := interpDetail_low_bound hj ha
  obtain ⟨b1, b2⟩ := interpDetail_low_bound hj hb
  generalize 2 ^ (n - j) = P at a1 a2 b1 b2 ⊢
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right_iff.2 (fun h => absurd h hab)]
    refine ite_eq_right_iff.2 fun ⟨d1, d2⟩ => absurd ?_ hab
    have k1 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have k2 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext (ZMod.valMinAbs_inj.1 (by omega)) (ZMod.valMinAbs_inj.1 (by omega))

/-! ### One level -/

private lemma interpDetail_par_mod (j p : ℕ) (θ : ℝ) :
    interpDetail_par j (p % 2) θ = interpDetail_par j p θ := by
  unfold interpDetail_par; rw [Nat.mod_mod]

private lemma interpDetail_mult_mod (j p₁ p₂ : ℕ) (θ₁ θ₂ : ℝ) :
    interpDetail_mult j (p₁ % 2) (p₂ % 2) θ₁ θ₂ = interpDetail_mult j p₁ p₂ θ₁ θ₂ := by
  unfold interpDetail_mult; rw [interpDetail_par_mod, interpDetail_par_mod]

private lemma interpDetail_parity_sum {ι : Type*} [Fintype ι] (G : ℕ → ℕ → ι → ℂ)
    (q : ι → ℕ × ℕ) (hq : ∀ i, (q i).1 < 2 ∧ (q i).2 < 2) (B : ℝ)
    (hB : ∀ p₁ p₂, ∑ i, ‖G p₁ p₂ i‖ ^ 2 ≤ B) :
    ∑ i, ‖G (q i).1 (q i).2 i‖ ^ 2 ≤ 4 * B := by
  have h1 : ∀ i, ‖G (q i).1 (q i).2 i‖ ^ 2 ≤
      ∑ p ∈ Finset.range 2 ×ˢ Finset.range 2, ‖G p.1 p.2 i‖ ^ 2 := by
    intro i
    refine Finset.single_le_sum (f := fun p : ℕ × ℕ => ‖G p.1 p.2 i‖ ^ 2)
      (fun p _ => by positivity) ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact hq i
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun p _ => hB p.1 p.2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_product, Finset.card_range]
  norm_num

/-- One level: `∑_k A_k² ≤ N² ∑_a |û_a|² β_j(a)` with `β_j(a) = 72 · 4^j Θ(a)²` on the low
frequencies and `11808 · 4^{−j}` on the others, `Θ(a) = θ₁² + θ₂²`. -/
private lemma interpDetail_level {n j : ℕ} (hj : j < n) (u : Site (2 ^ n) → ℝ) :
    ∑ k : Site (2 ^ (n - j)), interpA n u j k ^ 2 ≤
      ((2 : ℝ) ^ n) ^ 2 * ∑ a, ‖interpDetail_coef u a‖ ^ 2 *
        (if a ∈ interpDetail_low n j then
          72 * ((2 : ℝ) ^ j) ^ 2 * (interpDetail_ang a.1 ^ 2 + interpDetail_ang a.2 ^ 2) ^ 2
        else 11808 / ((2 : ℝ) ^ j) ^ 2) := by
  classical
  set c := interpDetail_coef u with hc
  set L := interpDetail_low n j with hL
  set Θ : Site (2 ^ n) → ℝ := fun a => interpDetail_ang a.1 ^ 2 + interpDetail_ang a.2 ^ 2
    with hΘ
  set m : ℕ → ℕ → Site (2 ^ n) → ℝ :=
    fun p₁ p₂ a => interpDetail_mult j p₁ p₂ (interpDetail_ang a.1) (interpDetail_ang a.2) with hm
  set V : Site (2 ^ n) → ℂ := fun y => ∑ a ∈ Lᶜ, c a * interpDetail_ch a y with hV
  set G : ℕ → ℕ → Site (2 ^ (n - j)) → ℂ :=
    fun p₁ p₂ k => ∑ a ∈ L, c a * (m p₁ p₂ a : ℂ) * interpDetail_ch a (interpCorner n j k) with hG
  have hd : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 := by positivity
  -- the detail as a Fourier sum, split into low and high frequencies
  have hT : ∀ k : Site (2 ^ (n - j)), interpA n u j k ^ 2 =
      ‖G (k.1.val % 2) (k.2.val % 2) k + interpDetail_T n j V k‖ ^ 2 := by
    intro k
    have e1 : interpA n u j k ^ 2 = ‖interpDetail_T n j (fun y => (u y : ℂ)) k‖ ^ 2 := by
      rw [← interpDetail_struct hj u k, Complex.norm_real, Real.norm_eq_abs, interpA]
    have e2 : (fun y => (u y : ℂ)) = fun y => ∑ a, c a * interpDetail_ch a y :=
      funext fun y => interpDetail_inversion u y
    rw [e1, e2, interpDetail_T_sum, ← Finset.sum_add_sum_compl L, hV, interpDetail_T_sum]
    simp_rw [interpDetail_T_ch]
    congr 3
    rw [hG, hm]
    dsimp only
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [interpDetail_mult_mod]
    ring
  -- the high part
  have hhi : ∑ k : Site (2 ^ (n - j)), ‖interpDetail_T n j V k‖ ^ 2 ≤
      5904 / ((2 : ℝ) ^ j) ^ 2 * (((2 : ℝ) ^ n) ^ 2 * ∑ a ∈ Lᶜ, ‖c a‖ ^ 2) := by
    refine (interpDetail_T_sq hj.le V).trans (le_of_eq ?_)
    rw [hV, interpDetail_parseval_full]
    push_cast
    ring
  -- the low part, one parity class at a time
  have hP : (((2 ^ (n - j) : ℕ) : ℝ)) ^ 2 = ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ j) ^ 2 := by
    have : (2 : ℝ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj.le]
    rw [this]; push_cast; field_simp
  have hGp : ∀ p₁ p₂, ∑ k : Site (2 ^ (n - j)), ‖G p₁ p₂ k‖ ^ 2 ≤
      ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ j) ^ 2 *
        ∑ a ∈ L, ‖c a‖ ^ 2 * (9 * (((2 : ℝ) ^ j) ^ 2) ^ 2 * Θ a ^ 2) := by
    intro p₁ p₂
    have := interpDetail_parseval L (fun a k => interpDetail_ch a (interpCorner n j k))
      ((((2 ^ (n - j) : ℕ) : ℝ)) ^ 2)
      (fun a ha b hb => interpDetail_grid_ortho hj.le a b ha hb) (fun a => c a * (m p₁ p₂ a : ℂ))
    rw [hG]
    dsimp only
    rw [this, hP]
    gcongr with a ha
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    gcongr
    have hb := interpDetail_mult_le j p₁ p₂ (interpDetail_ang a.1) (interpDetail_ang a.2)
    have h0 : 0 ≤ 3 * ((2 : ℝ) ^ j) ^ 2 * Θ a := by rw [hΘ]; positivity
    calc m p₁ p₂ a ^ 2 = |m p₁ p₂ a| ^ 2 := (sq_abs _).symm
      _ ≤ (3 * ((2 : ℝ) ^ j) ^ 2 * Θ a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = 9 * (((2 : ℝ) ^ j) ^ 2) ^ 2 * Θ a ^ 2 := by ring
  have hlo : ∑ k : Site (2 ^ (n - j)), ‖G (k.1.val % 2) (k.2.val % 2) k‖ ^ 2 ≤
      4 * (((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ j) ^ 2 *
        ∑ a ∈ L, ‖c a‖ ^ 2 * (9 * (((2 : ℝ) ^ j) ^ 2) ^ 2 * Θ a ^ 2)) := by
    exact interpDetail_parity_sum G (fun k => (k.1.val % 2, k.2.val % 2))
      (fun k => ⟨Nat.mod_lt _ two_pos, Nat.mod_lt _ two_pos⟩) _ hGp
  -- assemble
  have hsplit : ∀ k : Site (2 ^ (n - j)), interpA n u j k ^ 2 ≤
      2 * ‖G (k.1.val % 2) (k.2.val % 2) k‖ ^ 2 + 2 * ‖interpDetail_T n j V k‖ ^ 2 := by
    intro k
    rw [hT k]
    have := norm_add_le (G (k.1.val % 2) (k.2.val % 2) k) (interpDetail_T n j V k)
    have h0 := norm_nonneg (G (k.1.val % 2) (k.2.val % 2) k + interpDetail_T n j V k)
    nlinarith [sq_nonneg (‖G (k.1.val % 2) (k.2.val % 2) k‖ - ‖interpDetail_T n j V k‖),
      norm_nonneg (G (k.1.val % 2) (k.2.val % 2) k), norm_nonneg (interpDetail_T n j V k)]
  have hsum : ∑ a, ‖c a‖ ^ 2 *
      (if a ∈ L then 72 * ((2 : ℝ) ^ j) ^ 2 * Θ a ^ 2 else 11808 / ((2 : ℝ) ^ j) ^ 2) =
      (∑ a ∈ L, ‖c a‖ ^ 2 * (72 * ((2 : ℝ) ^ j) ^ 2 * Θ a ^ 2)) +
        ∑ a ∈ Lᶜ, ‖c a‖ ^ 2 * (11808 / ((2 : ℝ) ^ j) ^ 2) := by
    rw [← Finset.sum_add_sum_compl L]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by simp only [ha, ↓reduceIte]
    · exact Finset.sum_congr rfl fun a ha => by simp only [Finset.mem_compl.1 ha, ↓reduceIte]
  calc ∑ k : Site (2 ^ (n - j)), interpA n u j k ^ 2
      ≤ ∑ k : Site (2 ^ (n - j)),
          (2 * ‖G (k.1.val % 2) (k.2.val % 2) k‖ ^ 2 + 2 * ‖interpDetail_T n j V k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => hsplit k
    _ = 2 * (∑ k : Site (2 ^ (n - j)), ‖G (k.1.val % 2) (k.2.val % 2) k‖ ^ 2) +
          2 * ∑ k : Site (2 ^ (n - j)), ‖interpDetail_T n j V k‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (4 * (((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ j) ^ 2 *
          ∑ a ∈ L, ‖c a‖ ^ 2 * (9 * (((2 : ℝ) ^ j) ^ 2) ^ 2 * Θ a ^ 2))) +
        2 * (5904 / ((2 : ℝ) ^ j) ^ 2 * (((2 : ℝ) ^ n) ^ 2 * ∑ a ∈ Lᶜ, ‖c a‖ ^ 2)) := by
        gcongr
    _ = ((2 : ℝ) ^ n) ^ 2 * ((∑ a ∈ L, ‖c a‖ ^ 2 * (72 * ((2 : ℝ) ^ j) ^ 2 * Θ a ^ 2)) +
          ∑ a ∈ Lᶜ, ‖c a‖ ^ 2 * (11808 / ((2 : ℝ) ^ j) ^ 2)) := by
        simp only [Finset.mul_sum, mul_add]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          field_simp
          ring
        · refine Finset.sum_congr rfl fun a _ => ?_
          field_simp
          ring
    _ = _ := by rw [hsum]

/-! ### The energy `G_X` in Fourier variables -/

private lemma interpDetail_gx {N : ℕ} [NeZero N] (u : Site N → ℝ) :
    interpGX u = (N : ℝ) ^ 2 * ∑ a, ‖interpDetail_coef u a‖ ^ 2 *
      (‖interpDetail_ch a (1, 0) - 1‖ ^ 2 + ‖interpDetail_ch a (0, 1) - 1‖ ^ 2) := by
  have hdiff : ∀ (e : Site N), ∑ x, (u (x + e) - u x) ^ 2 =
      (N : ℝ) ^ 2 * ∑ a, ‖interpDetail_coef u a‖ ^ 2 * ‖interpDetail_ch a e - 1‖ ^ 2 := by
    intro e
    have h : ∀ x, ((u (x + e) - u x : ℝ) : ℂ) =
        ∑ a, (interpDetail_coef u a * (interpDetail_ch a e - 1)) * interpDetail_ch a x := by
      intro x
      push_cast
      rw [interpDetail_inversion u (x + e), interpDetail_inversion u x, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [interpDetail_ch_add]
      ring
    have h2 : ∀ x, (u (x + e) - u x) ^ 2 =
        ‖∑ a, (interpDetail_coef u a * (interpDetail_ch a e - 1)) * interpDetail_ch a x‖ ^ 2 := by
      intro x
      rw [← h x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [h2]
    rw [interpDetail_parseval_full]
    simp_rw [norm_mul, mul_pow]
  unfold interpGX
  rw [Finset.sum_add_distrib, hdiff, hdiff, ← mul_add, ← Finset.sum_add_distrib]
  simp_rw [mul_add]

private lemma interpDetail_norm_exp_sub_one (θ : ℝ) :
    ‖Complex.exp (↑θ * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma interpDetail_ang_abs {N : ℕ} [NeZero N] (t : ZMod N) :
    |interpDetail_ang t| ≤ Real.pi := by
  unfold interpDetail_ang
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h1 : (t.valMinAbs.natAbs : ℝ) ≤ N / 2 := by
    have := ZMod.natAbs_valMinAbs_le t
    have h2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
    exact (Nat.cast_le.2 this).trans (by exact_mod_cast h2)
  have h3 : |(t.valMinAbs : ℝ)| = (t.valMinAbs.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), h3,
    div_le_iff₀ hN]
  nlinarith [Real.pi_pos]

private lemma interpDetail_edge {N : ℕ} [NeZero N] (t : ZMod N) :
    16 * (t.valMinAbs : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ 2 - 2 * Real.cos (interpDetail_ang t) := by
  have hc := Real.cos_le_one_sub_mul_cos_sq (interpDetail_ang_abs t)
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have e : 2 / Real.pi ^ 2 * interpDetail_ang t ^ 2 = 8 * (t.valMinAbs : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    unfold interpDetail_ang
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [e] at hc
  have : 16 * (t.valMinAbs : ℝ) ^ 2 / (N : ℝ) ^ 2 =
      2 * (8 * (t.valMinAbs : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  linarith

private lemma interpDetail_omega {N : ℕ} [NeZero N] (a : Site N) :
    16 * ((a.1.valMinAbs : ℝ) ^ 2 + (a.2.valMinAbs : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
      ‖interpDetail_ch a (1, 0) - 1‖ ^ 2 + ‖interpDetail_ch a (0, 1) - 1‖ ^ 2 := by
  have e1 : interpDetail_ch a (1, 0) = Complex.exp (↑(interpDetail_ang a.1) * Complex.I) := by
    have := interpDetail_ch_off a (1, 0)
    simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero] at this
    exact this
  have e2 : interpDetail_ch a (0, 1) = Complex.exp (↑(interpDetail_ang a.2) * Complex.I) := by
    have := interpDetail_ch_off a (0, 1)
    simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul] at this
    exact this
  rw [e1, e2, interpDetail_norm_exp_sub_one, interpDetail_norm_exp_sub_one]
  have h1 := interpDetail_edge a.1
  have h2 := interpDetail_edge a.2
  have : 16 * ((a.1.valMinAbs : ℝ) ^ 2 + (a.2.valMinAbs : ℝ) ^ 2) / (N : ℝ) ^ 2 =
      16 * (a.1.valMinAbs : ℝ) ^ 2 / (N : ℝ) ^ 2 + 16 * (a.2.valMinAbs : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    ring
  linarith

/-! ### Summing the levels -/

/-- The low scales: `3 ∑_{j<m, 2^{j+1}A < 2^n} 4^j ≤ 4^m` and `3 A² ∑_{…} 4^j ≤ 4^n`. -/
private lemma interpDetail_dyadic_low (n A : ℕ) (m : ℕ) :
    3 * (∑ j ∈ Finset.range m, if 2 ^ (j + 1) * A < 2 ^ n then ((2 : ℝ) ^ j) ^ 2 else 0) ≤
        ((2 : ℝ) ^ m) ^ 2 ∧
      3 * (∑ j ∈ Finset.range m, if 2 ^ (j + 1) * A < 2 ^ n then ((2 : ℝ) ^ j) ^ 2 else 0) *
        (A : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ]
    have hA : (0 : ℝ) ≤ (A : ℝ) ^ 2 := by positivity
    split_ifs with h
    · have h' : (2 : ℝ) ^ (m + 1) * A < 2 ^ n := by exact_mod_cast h
      have h'' : ((2 : ℝ) ^ (m + 1) * A) ^ 2 < ((2 : ℝ) ^ n) ^ 2 :=
        pow_lt_pow_left₀ h' (by positivity) two_ne_zero
      have e : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * ((2 : ℝ) ^ m) ^ 2 := by ring
      constructor
      · rw [e]; linarith
      · rw [mul_pow, e] at h''
        nlinarith
    · rw [add_zero]
      refine ⟨ih1.trans ?_, ih2⟩
      gcongr
      · norm_num
      · omega

/-- The high scales: `3 ∑_{j<m, 2^{j+1}A ≥ 2^n} 4^{−j} ≤ 4 max(0, 4A²/4^n − 4^{−m})`. -/
private lemma interpDetail_dyadic_high (n A : ℕ) (m : ℕ) :
    3 * (∑ j ∈ Finset.range m, if 2 ^ (j + 1) * A < 2 ^ n then 0 else 1 / ((2 : ℝ) ^ j) ^ 2) ≤
      4 * max 0 (4 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 - 1 / ((2 : ℝ) ^ m) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
    have hm : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 2 := by positivity
    have e : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * ((2 : ℝ) ^ m) ^ 2 := by ring
    have hmono : 1 / ((2 : ℝ) ^ (m + 1)) ^ 2 ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := by
      rw [e]; gcongr; linarith
    split_ifs with h
    · rw [add_zero]
      refine ih.trans ?_
      gcongr
    · have h' : (2 : ℝ) ^ n ≤ 2 ^ (m + 1) * A := by exact_mod_cast not_lt.1 h
      have h'' : ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ (m + 1) * A) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h' 2
      have key : 1 / ((2 : ℝ) ^ m) ^ 2 ≤ 4 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
        rw [div_le_div_iff₀ hm hN]
        rw [mul_pow, e] at h''
        nlinarith
      rw [max_eq_right (by linarith)] at ih
      rw [max_eq_right (by linarith), e]
      rw [e] at hmono
      have : 1 / (4 * ((2 : ℝ) ^ m) ^ 2) = (1 / ((2 : ℝ) ^ m) ^ 2) / 4 := by
        field_simp
      rw [this]
      linarith

/-- The sum over the levels of the weights of one frequency. -/
private lemma interpDetail_levels (n : ℕ) (a : Site (2 ^ n)) :
    (∑ j ∈ Finset.range n, (if a ∈ interpDetail_low n j then
        72 * ((2 : ℝ) ^ j) ^ 2 * (interpDetail_ang a.1 ^ 2 + interpDetail_ang a.2 ^ 2) ^ 2
      else 11808 / ((2 : ℝ) ^ j) ^ 2)) ≤
      (48 * Real.pi ^ 4 + 3936) *
        (16 * ((a.1.valMinAbs : ℝ) ^ 2 + (a.2.valMinAbs : ℝ) ^ 2) / ((2 ^ n : ℕ) : ℝ) ^ 2) := by
  set A := interpDetail_A a with hA
  set S : ℝ := (a.1.valMinAbs : ℝ) ^ 2 + (a.2.valMinAbs : ℝ) ^ 2 with hS
  have hN : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hNc : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [hNc]
  have hmem : ∀ j, a ∈ interpDetail_low n j ↔ 2 ^ (j + 1) * A < 2 ^ n := by
    intro j; simp [interpDetail_low, hA]
  simp_rw [hmem]
  -- `A² ≤ S ≤ 2A²`
  have h1 : ((a.1.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 = (a.1.valMinAbs : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h2 : ((a.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 = (a.2.valMinAbs : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hAS : (A : ℝ) ^ 2 ≤ S := by
    rw [hA, interpDetail_A, hS, ← h1, ← h2]
    rcases le_total a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ((a.1.valMinAbs.natAbs : ℕ) : ℝ)]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ((a.2.valMinAbs.natAbs : ℕ) : ℝ)]
  have hSA : S ≤ 2 * (A : ℝ) ^ 2 := by
    rw [hA, interpDetail_A, hS, ← h1, ← h2]
    have k1 : ((a.1.valMinAbs.natAbs : ℕ) : ℝ) ≤
        ((max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have k2 : ((a.2.valMinAbs.natAbs : ℕ) : ℝ) ≤
        ((max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    have p1 := pow_le_pow_left₀ (Nat.cast_nonneg _) k1 2
    have p2 := pow_le_pow_left₀ (Nat.cast_nonneg _) k2 2
    linarith
  have hS0 : 0 ≤ S := by positivity
  have hΘ : interpDetail_ang a.1 ^ 2 + interpDetail_ang a.2 ^ 2 =
      4 * Real.pi ^ 2 * S / ((2 : ℝ) ^ n) ^ 2 := by
    unfold interpDetail_ang; rw [hS]; push_cast; field_simp; ring
  rw [hΘ]
  -- split into the low and the high scales
  have hsplit : ∀ j, (if 2 ^ (j + 1) * A < 2 ^ n then
      72 * ((2 : ℝ) ^ j) ^ 2 * (4 * Real.pi ^ 2 * S / ((2 : ℝ) ^ n) ^ 2) ^ 2
      else 11808 / ((2 : ℝ) ^ j) ^ 2) =
      72 * (4 * Real.pi ^ 2 * S / ((2 : ℝ) ^ n) ^ 2) ^ 2 *
          (if 2 ^ (j + 1) * A < 2 ^ n then ((2 : ℝ) ^ j) ^ 2 else 0) +
        11808 * (if 2 ^ (j + 1) * A < 2 ^ n then 0 else 1 / ((2 : ℝ) ^ j) ^ 2) := by
    intro j; split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  obtain ⟨-, lo⟩ := interpDetail_dyadic_low n A n
  have hi := interpDetail_dyadic_high n A n
  set T := ∑ j ∈ Finset.range n, if 2 ^ (j + 1) * A < 2 ^ n then ((2 : ℝ) ^ j) ^ 2 else 0
    with hT
  set H := ∑ j ∈ Finset.range n, if 2 ^ (j + 1) * A < 2 ^ n then 0 else 1 / ((2 : ℝ) ^ j) ^ 2
    with hH
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · -- `A = 0`: no frequency is high and `S = 0`
    have hS' : S = 0 := by
      have : (A : ℝ) = 0 := by exact_mod_cast h0
      nlinarith
    have hH' : H = 0 := by
      rw [hH]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : 2 ^ (j + 1) * A < 2 ^ n := by rw [h0, mul_zero]; positivity
      simp only [this, ↓reduceIte]
    rw [hS', hH']
    simp
  · have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hpos
    -- low scales
    have hlo : 72 * (4 * Real.pi ^ 2 * S / ((2 : ℝ) ^ n) ^ 2) ^ 2 * T ≤
        768 * Real.pi ^ 4 * S / ((2 : ℝ) ^ n) ^ 2 := by
      have hT' : T * (A : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 / 3 := by linarith
      have hA2 : (0 : ℝ) < (A : ℝ) ^ 2 := by positivity
      have hTb : T ≤ ((2 : ℝ) ^ n) ^ 2 / (3 * (A : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hS2 : S ^ 2 ≤ 2 * S * (A : ℝ) ^ 2 := by nlinarith
      calc 72 * (4 * Real.pi ^ 2 * S / ((2 : ℝ) ^ n) ^ 2) ^ 2 * T
          ≤ 72 * (4 * Real.pi ^ 2 * S / ((2 : ℝ) ^ n) ^ 2) ^ 2 *
              (((2 : ℝ) ^ n) ^ 2 / (3 * (A : ℝ) ^ 2)) := by gcongr
        _ = 384 * Real.pi ^ 4 * S ^ 2 / (((2 : ℝ) ^ n) ^ 2 * (A : ℝ) ^ 2) := by
            field_simp; ring
        _ ≤ 384 * Real.pi ^ 4 * (2 * S * (A : ℝ) ^ 2) / (((2 : ℝ) ^ n) ^ 2 * (A : ℝ) ^ 2) := by
            gcongr
        _ = 768 * Real.pi ^ 4 * S / ((2 : ℝ) ^ n) ^ 2 := by field_simp; ring
    -- high scales
    have hhi : 11808 * H ≤ 62976 * S / ((2 : ℝ) ^ n) ^ 2 := by
      have hmax : max 0 (4 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 - 1 / ((2 : ℝ) ^ n) ^ 2) ≤
          4 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 :=
        max_le (by positivity) (by have : 0 ≤ 1 / ((2 : ℝ) ^ n) ^ 2 := by positivity
                                   linarith)
      have hH' : 3 * H ≤ 16 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
        have := hi.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))
        linarith [show 4 * (4 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2) =
          16 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 by ring]
      have : 16 * (A : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 ≤ 16 * S / ((2 : ℝ) ^ n) ^ 2 := by gcongr
      have e : 62976 * S / ((2 : ℝ) ^ n) ^ 2 = 3936 * (16 * S / ((2 : ℝ) ^ n) ^ 2) := by ring
      rw [e]
      linarith
    have e : (48 * Real.pi ^ 4 + 3936) * (16 * S / ((2 : ℝ) ^ n) ^ 2) =
        768 * Real.pi ^ 4 * S / ((2 : ℝ) ^ n) ^ 2 + 62976 * S / ((2 : ℝ) ^ n) ^ 2 := by ring
    rw [e]
    linarith

/-! ### The square function bound -/

/-- `∑_{j<n} ∑_{Q ∈ 𝒬_j} A_Q² ≤ C G_X(u)` with an absolute constant (§6.2.2). -/
theorem interp_detail_sq : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Site (2 ^ n) → ℝ),
    (∑ j ∈ Finset.range n, ∑ k : Site (2 ^ (n - j)), interpA n u j k ^ 2) ≤ C * interpGX u := by
  refine ⟨48 * Real.pi ^ 4 + 3936, by positivity, fun n u => ?_⟩
  set c := interpDetail_coef u with hc
  have hNc : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  calc (∑ j ∈ Finset.range n, ∑ k : Site (2 ^ (n - j)), interpA n u j k ^ 2)
      ≤ ∑ j ∈ Finset.range n, ((2 : ℝ) ^ n) ^ 2 * ∑ a, ‖c a‖ ^ 2 *
          (if a ∈ interpDetail_low n j then
            72 * ((2 : ℝ) ^ j) ^ 2 * (interpDetail_ang a.1 ^ 2 + interpDetail_ang a.2 ^ 2) ^ 2
          else 11808 / ((2 : ℝ) ^ j) ^ 2) :=
        Finset.sum_le_sum fun j hj => interpDetail_level (Finset.mem_range.1 hj) u
    _ = ((2 : ℝ) ^ n) ^ 2 * ∑ a, ‖c a‖ ^ 2 * ∑ j ∈ Finset.range n,
          (if a ∈ interpDetail_low n j then
            72 * ((2 : ℝ) ^ j) ^ 2 * (interpDetail_ang a.1 ^ 2 + interpDetail_ang a.2 ^ 2) ^ 2
          else 11808 / ((2 : ℝ) ^ j) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ n) ^ 2 * ∑ a, ‖c a‖ ^ 2 * ((48 * Real.pi ^ 4 + 3936) *
          (‖interpDetail_ch a (1, 0) - 1‖ ^ 2 + ‖interpDetail_ch a (0, 1) - 1‖ ^ 2)) := by
        gcongr with a
        refine (interpDetail_levels n a).trans ?_
        gcongr
        rw [hNc] at *
        have := interpDetail_omega a
        push_cast at this
        exact this
    _ = (48 * Real.pi ^ 4 + 3936) * interpGX u := by
        rw [interpDetail_gx, hNc]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring

end Anderson2D.Spatial
