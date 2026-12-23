module

public import Anderson2D.Spatial.CellGrid
public import Anderson2D.Spatial.Maximal

/-!
# Nested bilinear interpolation on the dyadic torus

The dyadic index `x(a) ∈ (ℤ/2^n)²` of a site and the lifted level-`j` grids, the coarse field of
cell means, the forward-difference energy `G_X`, the maximal gradient `G_u`, the nodal averages,
the periodic bilinear hats and interpolants `u_j`, the details `A_Q`, the weights `α_Q`, and the
estimates of §6.2.2 with constants independent of the side `l`.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Spatial

/-! ### Objects -/

/-- The dyadic index `⌊t 2^n / l⌋ ∈ ℤ/2^n` of a coordinate (§6.2.2). -/
def interpIdx (l n : ℕ) (t : ZMod l) : ZMod (2 ^ n) := ((t.val * 2 ^ n / l : ℕ) : ZMod (2 ^ n))

/-- The index `x(a) ∈ X = (ℤ/2^n)²` of a site (§6.2.2). -/
def interpSite (l n : ℕ) (a : Site l) : Site (2 ^ n) := (interpIdx l n a.1, interpIdx l n a.2)

/-- The lift `u↑(a) = u(x(a))` of a field on `X` (§6.2.2). -/
def interpLift (l n : ℕ) (u : Site (2 ^ n) → ℝ) (a : Site l) : ℝ := u (interpSite l n a)

/-- The level-`j` interval `⌊⌊t 2^n / l⌋ / 2^j⌋` of a coordinate. -/
def interpArc (l n j : ℕ) (t : ZMod l) : Fin (2 ^ (n - j)) :=
  ⟨t.val * 2 ^ n / l / 2 ^ j % 2 ^ (n - j), Nat.mod_lt _ (by positivity)⟩

/-- The level-`j` dyadic squares lifted to the sites, as a product grid (§6.2.2). -/
def interpGrid (l n j : ℕ) : CellGrid l :=
  ⟨2 ^ (n - j), 2 ^ (n - j), interpArc l n j, interpArc l n j⟩

/-- The coarse field `u(x) = f_I`, the `c`-mean of `f` on the level-`0` cell of `x`
(§6.2.2). -/
def interpCoarse (l : ℕ) [NeZero l] (n : ℕ) (c f : Site l → ℝ) (x : Site (2 ^ n)) : ℝ :=
  (interpGrid l n 0).cellMean c f
    (⟨x.1.val % 2 ^ (n - 0), Nat.mod_lt _ (by positivity)⟩,
      ⟨x.2.val % 2 ^ (n - 0), Nat.mod_lt _ (by positivity)⟩)

/-- `G_X(u)`, the sum of squared forward differences on `(ℤ/N)²` (§6.2.2). -/
def interpGX {N : ℕ} [NeZero N] (u : Site N → ℝ) : ℝ :=
  ∑ x, ((u (x + (1, 0)) - u x) ^ 2 + (u (x + (0, 1)) - u x) ^ 2)

/-- The sum of absolute forward differences `|u(x + e₁) − u(x)| + |u(x + e₂) − u(x)|`. -/
def interpGrad {N : ℕ} (u : Site N → ℝ) (x : Site N) : ℝ :=
  |u (x + (1, 0)) - u x| + |u (x + (0, 1)) - u x|

/-- `G_u`, the centered square maximal average of the absolute forward differences
(§6.2.2). -/
def interpMax {N : ℕ} [NeZero N] (u : Site N → ℝ) (x : Site N) : ℝ :=
  maximalFn (interpGrad u) x

/-- `⟨b⟩ = 1 + |b|_∞` for an offset `b ∈ ℤ²`. -/
def interpJap (b : ℤ × ℤ) : ℝ := 1 + ((max |b.1| |b.2| : ℤ) : ℝ)

/-- The lower left corner `x_Q = 2^j k` of the level-`j` square `k`. -/
def interpCorner (n j : ℕ) (k : Site (2 ^ (n - j))) : Site (2 ^ n) :=
  (((2 ^ j * k.1.val : ℕ) : ZMod (2 ^ n)), ((2 ^ j * k.2.val : ℕ) : ZMod (2 ^ n)))

/-- The level-`j` square `Q(x) = ⌊x / 2^j⌋` containing `x`. -/
def interpSq (n j : ℕ) (x : Site (2 ^ n)) : Site (2 ^ (n - j)) :=
  (((x.1.val / 2 ^ j : ℕ) : ZMod (2 ^ (n - j))), ((x.2.val / 2 ^ j : ℕ) : ZMod (2 ^ (n - j))))

/-- The offset square `Q + b`: the level-`j` index `k + b`, periodically. -/
def interpShift (n j : ℕ) (k : Site (2 ^ (n - j))) (b : ℤ × ℤ) : Site (2 ^ (n - j)) :=
  k + ((b.1 : ZMod (2 ^ (n - j))), (b.2 : ZMod (2 ^ (n - j))))

/-- The nodal average `(2·2^j − 1)^{−2} ∑_{|y|_∞ < 2^j} u(x + y)` over integer offsets with
periodic evaluation (§6.2.2). -/
def interpNode {N : ℕ} [NeZero N] (u : Site N → ℝ) (j : ℕ) (x : Site N) : ℝ :=
  maximalBoxAvg u (2 ^ j - 1) x

/-- The coordinate weight of the level-`j` vertex `p` at `t = 2^j q + s`, `0 ≤ s < 2^j`:
`1 − s/2^j` if `p = q`, plus `s/2^j` if `p = q + 1`, periodically. -/
def interpHat1 (n j : ℕ) (p : ZMod (2 ^ (n - j))) (t : ZMod (2 ^ n)) : ℝ :=
  (if p = ((t.val / 2 ^ j : ℕ) : ZMod (2 ^ (n - j)))
    then 1 - ((t.val % 2 ^ j : ℕ) : ℝ) / 2 ^ j else 0) +
  (if p = ((t.val / 2 ^ j : ℕ) : ZMod (2 ^ (n - j))) + 1
    then ((t.val % 2 ^ j : ℕ) : ℝ) / 2 ^ j else 0)

/-- The periodic bilinear nodal hat `φ_Q` of the level-`j` square `k` (§6.2.2). -/
def interpHat (n j : ℕ) (k : Site (2 ^ (n - j))) (x : Site (2 ^ n)) : ℝ :=
  interpHat1 n j k.1 x.1 * interpHat1 n j k.2 x.2

/-- The periodic bilinear interpolant `u_j = ∑_Q u_j(x_Q) φ_Q` with the nodal averages
(§6.2.2). -/
def interpU (n : ℕ) (u : Site (2 ^ n) → ℝ) (j : ℕ) (x : Site (2 ^ n)) : ℝ :=
  ∑ k : Site (2 ^ (n - j)), interpNode u j (interpCorner n j k) * interpHat n j k x

/-- The nodal detail `A_Q = |u_j(x_Q) − u_{j+1}(x_Q)|` (§6.2.2). -/
def interpA (n : ℕ) (u : Site (2 ^ n) → ℝ) (j : ℕ) (k : Site (2 ^ (n - j))) : ℝ :=
  |interpU n u j (interpCorner n j k) - interpU n u (j + 1) (interpCorner n j k)|

/-- `α_Q = 2^j inf_{x ∈ Q} G_u(x)` (§6.2.2). -/
def interpAlpha (n : ℕ) (u : Site (2 ^ n) → ℝ) (j : ℕ) (k : Site (2 ^ (n - j))) : ℝ :=
  2 ^ j * ⨅ x : {x : Site (2 ^ n) // interpSq n j x = k}, interpMax u x.1


/-! ### Coordinate weights and hats -/
/-- The coordinate weight `interpHat1` as a function of the value `t.val ∈ ℕ`. -/
def interp_weight (n j : ℕ) (p : ZMod (2 ^ (n - j))) (a : ℕ) : ℝ :=
  (if p = ((a / 2 ^ j : ℕ) : ZMod (2 ^ (n - j)))
    then 1 - ((a % 2 ^ j : ℕ) : ℝ) / 2 ^ j else 0) +
  (if p = ((a / 2 ^ j : ℕ) : ZMod (2 ^ (n - j))) + 1
    then ((a % 2 ^ j : ℕ) : ℝ) / 2 ^ j else 0)

private lemma interp_hat1_eq (n j : ℕ) (p : ZMod (2 ^ (n - j))) (t : ZMod (2 ^ n)) :
    interpHat1 n j p t = interp_weight n j p t.val := rfl

private lemma interp_pow_split {n j : ℕ} (hj : j ≤ n) : (2 : ℕ) ^ n = 2 ^ j * 2 ^ (n - j) := by
  rw [← pow_add, Nat.add_sub_cancel' hj]

private lemma interp_frac_nonneg (j a : ℕ) : 0 ≤ ((a % 2 ^ j : ℕ) : ℝ) / 2 ^ j := by positivity

private lemma interp_frac_le_one (j a : ℕ) : ((a % 2 ^ j : ℕ) : ℝ) / 2 ^ j ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact_mod_cast (Nat.mod_lt _ (by positivity)).le

private lemma interp_weight_mod {n j : ℕ} (hj : j ≤ n) (p : ZMod (2 ^ (n - j))) (a : ℕ) :
    interp_weight n j p (a % 2 ^ n) = interp_weight n j p a := by
  have hN := interp_pow_split hj
  unfold interp_weight
  rw [hN, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ZMod.natCast_mod]

private lemma interp_hat1_nonneg (n j : ℕ) (p : ZMod (2 ^ (n - j))) (t : ZMod (2 ^ n)) :
    0 ≤ interpHat1 n j p t := by
  have h0 := interp_frac_nonneg j t.val
  have h1 := interp_frac_le_one j t.val
  unfold interpHat1
  split_ifs <;> linarith

private lemma interp_hat1_le_one (n j : ℕ) (p : ZMod (2 ^ (n - j))) (t : ZMod (2 ^ n)) :
    interpHat1 n j p t ≤ 1 := by
  have h0 := interp_frac_nonneg j t.val
  have h1 := interp_frac_le_one j t.val
  unfold interpHat1
  split_ifs <;> linarith

private lemma interp_hat1_sum (n j : ℕ) (t : ZMod (2 ^ n)) :
    ∑ p : ZMod (2 ^ (n - j)), interpHat1 n j p t = 1 := by
  unfold interpHat1
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- The corner `2^j (m mod 2^{n-j})` equals `2^j m` in `ℤ/2^n`. -/
private lemma interp_corner_cast {n j : ℕ} (hj : j ≤ n) (m : ℕ) :
    ((2 ^ j * ((m : ZMod (2 ^ (n - j)))).val : ℕ) : ZMod (2 ^ n)) =
      ((2 ^ j * m : ℕ) : ZMod (2 ^ n)) := by
  rw [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast, interp_pow_split hj,
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

private lemma interp_corner_int {n j : ℕ} (hj : j ≤ n) (z : ℤ) :
    ((2 ^ j * ((z : ZMod (2 ^ (n - j)))).val : ℕ) : ZMod (2 ^ n)) =
      (((2 ^ j : ℤ) * z : ℤ) : ZMod (2 ^ n)) := by
  have hv : (((z : ZMod (2 ^ (n - j))).val : ℕ) : ℤ) = z % (2 ^ (n - j) : ℕ) := by
    rw [ZMod.val_intCast]
  have e : ((2 ^ j * ((z : ZMod (2 ^ (n - j)))).val : ℕ) : ZMod (2 ^ n)) =
      ((((2 ^ j * ((z : ZMod (2 ^ (n - j)))).val : ℕ) : ℤ)) : ZMod (2 ^ n)) := by
    rw [Int.cast_natCast]
  rw [e, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨z / (2 ^ (n - j) : ℕ), ?_⟩
  have h2 : ((2 ^ n : ℕ) : ℤ) = 2 ^ j * ((2 ^ (n - j) : ℕ) : ℤ) := by
    rw [interp_pow_split hj]; push_cast; ring
  rw [h2, Nat.cast_mul, hv, Int.emod_def]
  push_cast
  ring

private lemma interp_hat1_support {n j : ℕ} (hj : j ≤ n) (p : ZMod (2 ^ (n - j)))
    (t : ZMod (2 ^ n)) (h : interpHat1 n j p t ≠ 0) :
    cyclicDist t ((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) < 2 ^ j := by
  have hd : 0 < 2 ^ j := by positivity
  have hdN : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨a, ha⟩ : ∃ a, t.val = a := ⟨_, rfl⟩
  have ht : t = ((2 ^ j * (a / 2 ^ j) + a % 2 ^ j : ℕ) : ZMod (2 ^ n)) := by
    rw [Nat.div_add_mod, ← ha, ZMod.natCast_zmod_val]
  have hs := Nat.mod_lt a hd
  rw [interp_hat1_eq, ha] at h
  unfold interp_weight at h
  by_cases h1 : p = ((a / 2 ^ j : ℕ) : ZMod (2 ^ (n - j)))
  · have hc : ((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) =
        ((2 ^ j * (a / 2 ^ j) : ℕ) : ZMod (2 ^ n)) := by
      rw [h1, interp_corner_cast hj]
    have e : t - ((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) = ((a % 2 ^ j : ℕ) : ZMod (2 ^ n)) := by
      rw [hc, ht]; push_cast; ring
    unfold cyclicDist
    refine (min_le_left _ _).trans_lt ?_
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (hs.trans_le hdN)]
    exact hs
  · rw [ite_eq_right h1, zero_add] at h
    by_cases h2 : p = ((a / 2 ^ j : ℕ) : ZMod (2 ^ (n - j))) + 1
    · rw [ite_eq_left h2] at h
      have hs0 : a % 2 ^ j ≠ 0 := by
        intro e; apply h; rw [e]; simp
      have hc : ((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) =
          ((2 ^ j * (a / 2 ^ j + 1) : ℕ) : ZMod (2 ^ n)) := by
        rw [h2, ← Nat.cast_succ, interp_corner_cast hj]
      have e : ((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) - t =
          ((2 ^ j - a % 2 ^ j : ℕ) : ZMod (2 ^ n)) := by
        rw [hc, ht, Nat.cast_sub hs.le]; push_cast; ring
      unfold cyclicDist
      refine (min_le_right _ _).trans_lt ?_
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) hdN)]
      omega
    · rw [ite_eq_right h2] at h; exact absurd rfl h

private lemma interp_weight_step (n j : ℕ) (p : ZMod (2 ^ (n - j))) (b : ℕ) :
    |interp_weight n j p (b + 1) - interp_weight n j p b| ≤ 1 / 2 ^ j := by
  have hd : (0 : ℝ) < 2 ^ j := by positivity
  have hd0 : 0 < 2 ^ j := by positivity
  have hq := Nat.div_add_mod b (2 ^ j)
  have hs := Nat.mod_lt b hd0
  unfold interp_weight
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs) with hlt | heq
  · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique hd0).2 (⟨by omega, hlt⟩ :
      b % 2 ^ j + 1 + 2 ^ j * (b / 2 ^ j) = b + 1 ∧ b % 2 ^ j + 1 < 2 ^ j)
    rw [e1, e2]
    push_cast
    split_ifs <;> rw [abs_le] <;> constructor <;> field_simp <;> linarith
  · have heq' : b % 2 ^ j + 1 = 2 ^ j := heq
    obtain ⟨e1, e2⟩ := (Nat.div_mod_unique hd0).2 (⟨by rw [Nat.mul_add, mul_one]; omega, hd0⟩ :
      0 + 2 ^ j * (b / 2 ^ j + 1) = b + 1 ∧ 0 < 2 ^ j)
    have hsr : ((b % 2 ^ j : ℕ) : ℝ) = 2 ^ j - 1 := by
      have : ((b % 2 ^ j + 1 : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) := by rw [heq']
      push_cast at this; linarith
    rw [e1, e2, hsr]
    push_cast
    split_ifs <;> rw [abs_le] <;> constructor <;> field_simp <;> linarith

private lemma interp_weight_walk (n j : ℕ) (p : ZMod (2 ^ (n - j))) (a m : ℕ) :
    |interp_weight n j p (a + m) - interp_weight n j p a| ≤ m / 2 ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := interp_weight_step n j p (a + m)
    rw [← add_assoc]
    calc |interp_weight n j p (a + m + 1) - interp_weight n j p a|
        ≤ |interp_weight n j p (a + m + 1) - interp_weight n j p (a + m)| +
          |interp_weight n j p (a + m) - interp_weight n j p a| := abs_sub_le _ _ _
      _ ≤ 1 / 2 ^ j + m / 2 ^ j := add_le_add h ih
      _ = ((m + 1 : ℕ) : ℝ) / 2 ^ j := by push_cast; ring

private lemma interp_hat1_lip_dir {n j : ℕ} (hj : j ≤ n) (p : ZMod (2 ^ (n - j)))
    (t t' : ZMod (2 ^ n)) :
    |interpHat1 n j p t' - interpHat1 n j p t| ≤ ((t' - t).val : ℝ) / 2 ^ j := by
  have e : t'.val = (t.val + (t' - t).val) % 2 ^ n := by
    rw [← ZMod.val_add, add_sub_cancel]
  rw [interp_hat1_eq, interp_hat1_eq, e, interp_weight_mod hj]
  exact interp_weight_walk n j p _ _

private lemma interp_hat1_lip {n j : ℕ} (hj : j ≤ n) (p : ZMod (2 ^ (n - j)))
    (t t' : ZMod (2 ^ n)) :
    |interpHat1 n j p t - interpHat1 n j p t'| ≤ (cyclicDist t t' : ℝ) / 2 ^ j := by
  unfold cyclicDist
  rcases min_choice (t - t').val (t' - t).val with h | h <;> rw [h]
  · exact interp_hat1_lip_dir hj p t' t
  · rw [abs_sub_comm]; exact interp_hat1_lip_dir hj p t t'

private lemma interp_hat1_corner {n j : ℕ} (hj : j ≤ n) (p q : ZMod (2 ^ (n - j))) :
    interpHat1 n j p ((2 ^ j * q.val : ℕ) : ZMod (2 ^ n)) = if p = q then 1 else 0 := by
  rw [interp_hat1_eq, ZMod.val_natCast, interp_weight_mod hj]
  unfold interp_weight
  have hd0 : 0 < 2 ^ j := by positivity
  rw [Nat.mul_div_cancel_left _ hd0, Nat.mul_mod_right, ZMod.natCast_zmod_val]
  simp

private lemma interp_weight_nested (n j : ℕ) (p : ZMod (2 ^ (n - (j + 1)))) (q s : ℕ)
    (hs : s < 2 ^ j) :
    interp_weight n (j + 1) p (2 ^ j * q + s) =
      interp_weight n (j + 1) p (2 ^ j * q) * (1 - (s : ℝ) / 2 ^ j) +
      interp_weight n (j + 1) p (2 ^ j * (q + 1)) * ((s : ℝ) / 2 ^ j) := by
  have hD : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hD0 : 0 < 2 ^ (j + 1) := by positivity
  have hR : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hdR : (0 : ℝ) < 2 ^ j := by positivity
  have hq : 2 ^ j * q = 2 ^ (j + 1) * (q / 2) + 2 ^ j * (q % 2) := by
    rw [hD]; nth_rewrite 1 [← Nat.div_add_mod q 2]; ring
  unfold interp_weight
  rcases Nat.mod_two_eq_zero_or_one q with he | he
  · rw [he, mul_zero, add_zero] at hq
    obtain ⟨a1, a2⟩ := (Nat.div_mod_unique hD0).2 (⟨by omega, by omega⟩ :
      s + 2 ^ (j + 1) * (q / 2) = 2 ^ j * q + s ∧ s < 2 ^ (j + 1))
    obtain ⟨b1, b2⟩ := (Nat.div_mod_unique hD0).2 (⟨by omega, by omega⟩ :
      0 + 2 ^ (j + 1) * (q / 2) = 2 ^ j * q ∧ 0 < 2 ^ (j + 1))
    obtain ⟨c1, c2⟩ := (Nat.div_mod_unique hD0).2
      (⟨by rw [Nat.mul_add, mul_one]; omega, by omega⟩ :
      2 ^ j + 2 ^ (j + 1) * (q / 2) = 2 ^ j * (q + 1) ∧ 2 ^ j < 2 ^ (j + 1))
    rw [a1, a2, b1, b2, c1, c2]
    push_cast
    rw [hR]
    split_ifs <;> field_simp <;> ring
  · rw [he, mul_one] at hq
    obtain ⟨a1, a2⟩ := (Nat.div_mod_unique hD0).2 (⟨by omega, by omega⟩ :
      (2 ^ j + s) + 2 ^ (j + 1) * (q / 2) = 2 ^ j * q + s ∧ 2 ^ j + s < 2 ^ (j + 1))
    obtain ⟨b1, b2⟩ := (Nat.div_mod_unique hD0).2 (⟨by omega, by omega⟩ :
      2 ^ j + 2 ^ (j + 1) * (q / 2) = 2 ^ j * q ∧ 2 ^ j < 2 ^ (j + 1))
    obtain ⟨c1, c2⟩ := (Nat.div_mod_unique hD0).2
      (⟨by rw [Nat.mul_add, mul_one, Nat.mul_add, mul_one]; omega, by omega⟩ :
      0 + 2 ^ (j + 1) * (q / 2 + 1) = 2 ^ j * (q + 1) ∧ 0 < 2 ^ (j + 1))
    rw [a1, a2, b1, b2, c1, c2]
    push_cast
    rw [hR]
    split_ifs <;> field_simp <;> ring

private lemma interp_nested1 {n j : ℕ} (hj : j < n) (p : ZMod (2 ^ (n - (j + 1))))
    (t : ZMod (2 ^ n)) :
    interpHat1 n (j + 1) p t = ∑ p' : ZMod (2 ^ (n - j)),
      interpHat1 n (j + 1) p ((2 ^ j * p'.val : ℕ) : ZMod (2 ^ n)) * interpHat1 n j p' t := by
  have hj' : j ≤ n := hj.le
  have hj1 : j + 1 ≤ n := hj
  have hG : ∀ m : ℕ, interpHat1 n (j + 1) p
      ((2 ^ j * ((m : ZMod (2 ^ (n - j)))).val : ℕ) : ZMod (2 ^ n)) =
        interp_weight n (j + 1) p (2 ^ j * m) := fun m => by
    rw [interp_corner_cast hj', interp_hat1_eq, ZMod.val_natCast, interp_weight_mod hj1]
  simp only [interp_hat1_eq n j, interp_weight, mul_add, Finset.sum_add_distrib, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rw [← Nat.cast_succ, hG, hG, interp_hat1_eq]
  conv_lhs => rw [← Nat.div_add_mod t.val (2 ^ j)]
  rw [interp_weight_nested n j p _ _ (Nat.mod_lt _ (by positivity))]

private lemma interp_hat_nonneg_aux (n j : ℕ) (k : Site (2 ^ (n - j))) (x : Site (2 ^ n)) :
    0 ≤ interpHat n j k x :=
  mul_nonneg (interp_hat1_nonneg _ _ _ _) (interp_hat1_nonneg _ _ _ _)

private lemma interp_hat_le_one_aux (n j : ℕ) (k : Site (2 ^ (n - j))) (x : Site (2 ^ n)) :
    interpHat n j k x ≤ 1 :=
  (mul_le_mul (interp_hat1_le_one _ _ _ _) (interp_hat1_le_one _ _ _ _)
    (interp_hat1_nonneg _ _ _ _) zero_le_one).trans_eq (one_mul 1)

private lemma interp_hat_sum_aux (n j : ℕ) (x : Site (2 ^ n)) :
    (∑ k : Site (2 ^ (n - j)), interpHat n j k x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [interpHat, ← Finset.mul_sum, ← Finset.sum_mul, interp_hat1_sum, one_mul]

private lemma interp_hat_support_aux (n j : ℕ) (hj : j ≤ n) (k : Site (2 ^ (n - j)))
    (x : Site (2 ^ n)) (hx : interpHat n j k x ≠ 0) :
    cyclicDist x.1 (interpCorner n j k).1 < 2 ^ j ∧
      cyclicDist x.2 (interpCorner n j k).2 < 2 ^ j := by
  rw [interpHat, mul_ne_zero_iff] at hx
  exact ⟨interp_hat1_support hj _ _ hx.1, interp_hat1_support hj _ _ hx.2⟩

private lemma interp_hat_lipschitz_aux (n j : ℕ) (hj : j ≤ n) (k : Site (2 ^ (n - j)))
    (x y : Site (2 ^ n)) :
    |interpHat n j k x - interpHat n j k y| ≤ 2 * (torusDist x y : ℝ) / 2 ^ j := by
  have h1 := interp_hat1_lip hj k.1 x.1 y.1
  have h2 := interp_hat1_lip hj k.2 x.2 y.2
  have d1 : (cyclicDist x.1 y.1 : ℝ) ≤ torusDist x y := by
    exact_mod_cast le_max_left _ _
  have d2 : (cyclicDist x.2 y.2 : ℝ) ≤ torusDist x y := by
    exact_mod_cast le_max_right _ _
  have hd : (0 : ℝ) < 2 ^ j := by positivity
  have a0 := interp_hat1_nonneg n j k.1 x.1
  have a1 := interp_hat1_le_one n j k.1 x.1
  have b0 := interp_hat1_nonneg n j k.2 y.2
  have b1 := interp_hat1_le_one n j k.2 y.2
  unfold interpHat
  have e : interpHat1 n j k.1 x.1 * interpHat1 n j k.2 x.2 -
      interpHat1 n j k.1 y.1 * interpHat1 n j k.2 y.2 =
      interpHat1 n j k.1 x.1 * (interpHat1 n j k.2 x.2 - interpHat1 n j k.2 y.2) +
      (interpHat1 n j k.1 x.1 - interpHat1 n j k.1 y.1) * interpHat1 n j k.2 y.2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
  have t1 : interpHat1 n j k.1 x.1 * |interpHat1 n j k.2 x.2 - interpHat1 n j k.2 y.2| ≤
      (torusDist x y : ℝ) / 2 ^ j :=
    (mul_le_of_le_one_left (abs_nonneg _) a1).trans (h2.trans (by gcongr))
  have t2 : |interpHat1 n j k.1 x.1 - interpHat1 n j k.1 y.1| * interpHat1 n j k.2 y.2 ≤
      (torusDist x y : ℝ) / 2 ^ j :=
    (mul_le_of_le_one_right (abs_nonneg _) b1).trans (h1.trans (by gcongr))
  rw [mul_div_assoc, two_mul]
  exact add_le_add t1 t2

private lemma interp_hat_corner {n j : ℕ} (hj : j ≤ n) (k k' : Site (2 ^ (n - j))) :
    interpHat n j k' (interpCorner n j k) = if k' = k then 1 else 0 := by
  unfold interpHat interpCorner
  rw [interp_hat1_corner hj, interp_hat1_corner hj]
  by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2 <;> simp [h1, h2, Prod.ext_iff]

private lemma interp_node_eq_aux (n j : ℕ) (hj : j ≤ n) (u : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) :
    interpU n u j (interpCorner n j k) = interpNode u j (interpCorner n j k) := by
  unfold interpU
  simp only [interp_hat_corner hj, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

private lemma interp_nested_aux (n j : ℕ) (hj : j < n) (u : Site (2 ^ n) → ℝ) (x : Site (2 ^ n)) :
    interpU n u (j + 1) x =
      ∑ k : Site (2 ^ (n - j)), interpU n u (j + 1) (interpCorner n j k) * interpHat n j k x := by
  have hP : ∀ P : Site (2 ^ (n - (j + 1))), interpHat n (j + 1) P x =
      ∑ k : Site (2 ^ (n - j)), interpHat n (j + 1) P (interpCorner n j k) * interpHat n j k x := by
    intro P
    rw [Fintype.sum_prod_type]
    simp only [interpHat, interpCorner]
    rw [interp_nested1 hj P.1 x.1, interp_nested1 hj P.2 x.2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  unfold interpU
  simp only [hP, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun P _ => ?_
  ring

private lemma interp_zero_aux (n : ℕ) (u : Site (2 ^ n) → ℝ) (x : Site (2 ^ n)) :
    interpU n u 0 x = u x := by
  have h1 : ∀ (p : ZMod (2 ^ (n - 0))) (t : ZMod (2 ^ n)),
      interpHat1 n 0 p t = if p = (t.val : ZMod (2 ^ (n - 0))) then 1 else 0 := by
    intro p t
    simp only [interpHat1, pow_zero, Nat.div_one, Nat.mod_one, Nat.cast_zero, zero_div, sub_zero,
      ite_self, add_zero]
  have hk : ∀ k : Site (2 ^ (n - 0)), interpHat n 0 k x =
      if k = ((x.1.val : ZMod (2 ^ (n - 0))), (x.2.val : ZMod (2 ^ (n - 0)))) then 1 else 0 := by
    intro k
    unfold interpHat
    rw [h1, h1]
    by_cases a : k.1 = (x.1.val : ZMod (2 ^ (n - 0))) <;>
      by_cases b : k.2 = (x.2.val : ZMod (2 ^ (n - 0))) <;>
      simp only [a, b, ite_true, ite_false, mul_one, mul_zero, Prod.ext_iff, and_self,
        and_false, false_and]
  unfold interpU
  simp only [hk, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hc : interpCorner n 0
      ((x.1.val : ZMod (2 ^ (n - 0))), (x.2.val : ZMod (2 ^ (n - 0)))) = x := by
    unfold interpCorner
    simp only [pow_zero, one_mul, Nat.sub_zero, ZMod.natCast_val, ZMod.cast_id', id]
  rw [hc]
  simp [interpNode, maximalBoxAvg, maximalBoxSum, Prod.mk_zero_zero]

private lemma interp_top_aux (n : ℕ) (u : Site (2 ^ n) → ℝ) (x y : Site (2 ^ n)) :
    interpU n u n x = interpU n u n y := by
  have hsub : ∀ a b : ZMod (2 ^ (n - n)), a = b := by
    have : 2 ^ (n - n) = 1 := by simp
    generalize 2 ^ (n - n) = m at *
    subst this
    exact fun a b => Subsingleton.elim a b
  have h1 : ∀ (p : ZMod (2 ^ (n - n))) (t : ZMod (2 ^ n)), interpHat1 n n p t = 1 := by
    intro p t
    unfold interpHat1
    rw [ite_eq_left (hsub _ _), ite_eq_left (hsub _ _)]
    ring
  unfold interpU
  simp only [interpHat, h1]

private lemma interp_hat_l2_aux (l : ℕ) [NeZero l] (n j : ℕ) (c : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) (β : Site (2 ^ (n - j)) → ℝ) (M : ℝ)
    (hM : ∀ k, (∑ a, if interpHat n j k (interpSite l n a) ≠ 0 then c a else 0) ≤ M) :
    (∑ a, c a * (∑ k, β k * interpHat n j k (interpSite l n a)) ^ 2) ≤ M * ∑ k, β k ^ 2 := by
  have hpt : ∀ y : Site (2 ^ n), (∑ k, β k * interpHat n j k y) ^ 2 ≤
      ∑ k, (if interpHat n j k y ≠ 0 then β k ^ 2 else 0) := by
    intro y
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => β k * Real.sqrt (interpHat n j k y)) (fun k => Real.sqrt (interpHat n j k y))
    have e1 : ∀ k, β k * Real.sqrt (interpHat n j k y) * Real.sqrt (interpHat n j k y) =
        β k * interpHat n j k y := fun k => by
      rw [mul_assoc, Real.mul_self_sqrt (interp_hat_nonneg_aux _ _ _ _)]
    have e2 : ∀ k, (β k * Real.sqrt (interpHat n j k y)) ^ 2 = β k ^ 2 * interpHat n j k y :=
      fun k => by rw [mul_pow, Real.sq_sqrt (interp_hat_nonneg_aux _ _ _ _)]
    have e3 : ∀ k, Real.sqrt (interpHat n j k y) ^ 2 = interpHat n j k y :=
      fun k => Real.sq_sqrt (interp_hat_nonneg_aux _ _ _ _)
    simp only [e1, e2, e3, interp_hat_sum_aux, mul_one] at cs
    refine cs.trans (Finset.sum_le_sum fun k _ => ?_)
    split_ifs with h
    · exact mul_le_of_le_one_right (sq_nonneg _) (interp_hat_le_one_aux _ _ _ _)
    · rw [not_not.1 h, mul_zero]
  calc (∑ a, c a * (∑ k, β k * interpHat n j k (interpSite l n a)) ^ 2)
      ≤ ∑ a, c a * ∑ k, (if interpHat n j k (interpSite l n a) ≠ 0 then β k ^ 2 else 0) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt _) (hc a)
    _ = ∑ k, β k ^ 2 * ∑ a, (if interpHat n j k (interpSite l n a) ≠ 0 then c a else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ k, β k ^ 2 * M := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hM k) (sq_nonneg _)
    _ = M * ∑ k, β k ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### Maximal gradient, walks and box sums -/

private lemma interp_grad_nonneg {N : ℕ} (u : Site N → ℝ) (y : Site N) : 0 ≤ interpGrad u y :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma interp_max_nonneg {N : ℕ} [NeZero N] (u : Site N → ℝ) (x : Site N) :
    0 ≤ interpMax u x :=
  maximal_nonneg _ (interp_grad_nonneg u) x

private lemma interp_max_l2_aux {N : ℕ} [NeZero N] (u : Site N → ℝ) :
    (∑ x, interpMax u x ^ 2) ≤ 144 * interpGX u := by
  have h := maximal_l2 (interpGrad u) (interp_grad_nonneg u)
  have h2 : ∑ x, interpGrad u x ^ 2 ≤ 2 * interpGX u := by
    unfold interpGX
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold interpGrad
    have e1 := sq_abs (u (x + (1, 0)) - u x)
    have e2 := sq_abs (u (x + (0, 1)) - u x)
    nlinarith [sq_nonneg (|u (x + (1, 0)) - u x| - |u (x + (0, 1)) - u x|)]
  unfold interpMax
  linarith

private lemma interp_walk (T : ℤ → ℝ) (K : ℝ) (a : ℤ) (m : ℕ)
    (h : ∀ i : ℤ, a ≤ i → i < a + m → |T (i + 1) - T i| ≤ K) :
    |T (a + m) - T a| ≤ m * K := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := h (a + m) (by omega) (by push_cast; omega)
    have h2 := ih (fun i hi hi' => h i hi (by push_cast; omega))
    rw [show a + ((m + 1 : ℕ) : ℤ) = a + m + 1 by push_cast; ring]
    calc |T (a + m + 1) - T a| ≤ |T (a + m + 1) - T (a + m)| + |T (a + m) - T a| :=
          abs_sub_le _ _ _
      _ ≤ K + m * K := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * K := by push_cast; ring

private lemma interp_walk' (T : ℤ → ℝ) (K : ℝ) (b : ℤ)
    (h : ∀ i : ℤ, min 0 b ≤ i → i < max 0 b → |T (i + 1) - T i| ≤ K) :
    |T b - T 0| ≤ ((|b| : ℤ) : ℝ) * K := by
  rcases le_total 0 b with hb | hb
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = m := ⟨b.toNat, (Int.toNat_of_nonneg hb).symm⟩
    have := interp_walk T K 0 m (fun i h1 h2 => h i (by simp; omega) (by simp; omega))
    simpa using this
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -b = m := ⟨(-b).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have := interp_walk T K b m (fun i h1 h2 => h i (by simp; omega) (by simp; omega))
    rw [show b + (m : ℤ) = 0 by omega, abs_sub_comm] at this
    rw [abs_of_nonpos hb, hm]
    simpa using this

private lemma interp_box_step {N : ℕ} [NeZero N] (u : Site N → ℝ) (r : ℕ) (y : Site N)
    (e : Site N) (he : ∀ z, |u (z + e) - u z| ≤ interpGrad u z) :
    |maximalBoxSum u r (y + e) - maximalBoxSum u r y| ≤ maximalBoxSum (interpGrad u) r y := by
  unfold maximalBoxSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  rw [add_right_comm]
  exact he _

/-- The torus point `(v₁ mod N, v₂ mod N)` of an integer offset `v ∈ ℤ²`. -/
abbrev interp_off {N : ℕ} (v : ℤ × ℤ) : Site N := ((v.1 : ZMod N), (v.2 : ZMod N))

private lemma interp_off_add {N : ℕ} (v w : ℤ × ℤ) :
    (interp_off (v + w) : Site N) = interp_off v + interp_off w := by
  ext <;> simp

private lemma interp_abs_between {i b : ℤ} (h1 : min 0 b ≤ i) (h2 : i < max 0 b) :
    |i| ≤ |b| := by
  rcases le_total 0 b with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    rw [abs_of_nonneg h1, abs_of_nonneg h]
    omega
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    rw [abs_of_nonpos h, abs_le]
    omega

private lemma interp_box_diff {N : ℕ} [NeZero N] (u : Site N → ℝ) (r R : ℕ) (x : Site N)
    (v w : ℤ × ℤ) (hR : max |v.1| |v.2| + max |w.1| |w.2| + r ≤ R) :
    |maximalBoxSum u r (x + interp_off (v + w)) - maximalBoxSum u r (x + interp_off v)| ≤
      ((|w.1| + |w.2| : ℤ) : ℝ) * ((2 * (R : ℝ) + 1) ^ 2 * interpMax u x) := by
  set K := (2 * (R : ℝ) + 1) ^ 2 * interpMax u x with hK
  have hstep : ∀ p : ℤ × ℤ, max |p.1| |p.2| + r ≤ R → ∀ e : ℤ × ℤ, (e = (1, 0) ∨ e = (0, 1)) →
      |maximalBoxSum u r (x + interp_off (p + e)) - maximalBoxSum u r (x + interp_off p)| ≤ K := by
    intro p hp e he
    rw [interp_off_add, ← add_assoc]
    refine (interp_box_step u r _ _ ?_).trans ?_
    · intro z
      unfold interpGrad
      rcases he with rfl | rfl
      · simp only [interp_off, Int.cast_one, Int.cast_zero]
        exact le_add_of_nonneg_right (abs_nonneg _)
      · simp only [interp_off, Int.cast_one, Int.cast_zero]
        exact le_add_of_nonneg_left (abs_nonneg _)
    · exact maximal_enclose (interpGrad u) (interp_grad_nonneg u) x p r R hp
  have h1 := interp_walk' (fun i => maximalBoxSum u r (x + interp_off (v + (i, 0)))) K w.1
    (fun i hi1 hi2 => by
      have := hstep (v + (i, 0)) (by
        simp only [Prod.fst_add, Prod.snd_add, add_zero]
        have := abs_add_le v.1 i
        have : |i| ≤ |w.1| := interp_abs_between hi1 hi2
        have := abs_nonneg w.1
        have := abs_nonneg w.2
        omega) (1, 0) (Or.inl rfl)
      simpa [add_assoc] using this)
  have h2 := interp_walk' (fun i => maximalBoxSum u r (x + interp_off (v + (w.1, i)))) K w.2
    (fun i hi1 hi2 => by
      have := hstep (v + (w.1, i)) (by
        simp only [Prod.fst_add, Prod.snd_add]
        have := abs_add_le v.1 w.1
        have := abs_add_le v.2 i
        have : |i| ≤ |w.2| := interp_abs_between hi1 hi2
        have := abs_nonneg w.1
        have := abs_nonneg w.2
        omega) (0, 1) (Or.inr rfl)
      simpa [add_assoc] using this)
  simp only [Prod.mk.eta] at h1 h2
  have e0 : v + ((0 : ℤ), (0 : ℤ)) = v := by simp
  rw [e0] at h1
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (interp_max_nonneg u x)
  calc |maximalBoxSum u r (x + interp_off (v + w)) - maximalBoxSum u r (x + interp_off v)|
      ≤ |maximalBoxSum u r (x + interp_off (v + w)) -
          maximalBoxSum u r (x + interp_off (v + (w.1, 0)))| +
        |maximalBoxSum u r (x + interp_off (v + (w.1, 0))) -
          maximalBoxSum u r (x + interp_off v)| := abs_sub_le _ _ _
    _ ≤ ((|w.2| : ℤ) : ℝ) * K + ((|w.1| : ℤ) : ℝ) * K := add_le_add h2 h1
    _ = ((|w.1| + |w.2| : ℤ) : ℝ) * K := by push_cast; ring

private lemma interp_convex_diff {ι : Type*} [Fintype ι] (lam mu a : ι → ℝ) (K : ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hm : ∀ i, 0 ≤ mu i) (hl1 : ∑ i, lam i = 1) (hm1 : ∑ i, mu i = 1)
    (h : ∀ i i', lam i ≠ 0 → mu i' ≠ 0 → |a i - a i'| ≤ K) :
    |(∑ i, a i * lam i) - ∑ i, a i * mu i| ≤ K := by
  have e : (∑ i, a i * lam i) - ∑ i, a i * mu i = ∑ i, ∑ i', lam i * mu i' * (a i - a i') := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i, ∑ i', lam i * mu i' * a i = ∑ i, a i * lam i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hm1]; ring
    have h2 : ∑ i, ∑ i', lam i * mu i' * a i' = ∑ i', a i' * mu i' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hl1]; ring
    rw [h1, h2]
  rw [e]
  calc |∑ i, ∑ i', lam i * mu i' * (a i - a i')| ≤ ∑ i, ∑ i', lam i * mu i' * K := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hl i) (hm i'))]
        by_cases h0 : lam i = 0
        · simp [h0]
        by_cases h0' : mu i' = 0
        · simp [h0']
        exact mul_le_mul_of_nonneg_left (h i i' h0 h0') (mul_nonneg (hl i) (hm i'))
    _ = K := by
        have : ∀ i, ∑ i', lam i * mu i' * K = lam i * K := fun i => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hm1, mul_one]
        rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul, hl1, one_mul]

private lemma interp_cyc_symm {N : ℕ} [NeZero N] (a b : ZMod N) :
    cyclicDist a b = cyclicDist b a := min_comm _ _

private lemma interp_cyc_rep {N : ℕ} [NeZero N] (a b : ZMod N) :
    ∃ δ : ℤ, a = b + (δ : ZMod N) ∧ |δ| = (cyclicDist a b : ℤ) := by
  unfold cyclicDist
  rcases min_choice (a - b).val (b - a).val with h | h <;> rw [h]
  · refine ⟨(a - b).val, ?_, abs_of_nonneg (by positivity)⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · refine ⟨-((b - a).val : ℤ), ?_, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

private lemma interp_sq_rep {n j : ℕ} (hj : j ≤ n) (x : Site (2 ^ n)) :
    interpCorner n j (interpSq n j x) =
      x + interp_off (-((x.1.val % 2 ^ j : ℕ) : ℤ), -((x.2.val % 2 ^ j : ℕ) : ℤ)) := by
  have h1 : ∀ t : ZMod (2 ^ n),
      ((2 ^ j * ((t.val / 2 ^ j : ℕ) : ZMod (2 ^ (n - j))).val : ℕ) : ZMod (2 ^ n)) =
        t + ((-((t.val % 2 ^ j : ℕ) : ℤ) : ℤ) : ZMod (2 ^ n)) := by
    intro t
    rw [interp_corner_cast hj]
    have ht : t = ((2 ^ j * (t.val / 2 ^ j) : ℕ) : ZMod (2 ^ n)) +
        ((t.val % 2 ^ j : ℕ) : ZMod (2 ^ n)) := by
      rw [← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
    rw [Int.cast_neg, Int.cast_natCast]
    linear_combination -ht
  exact Prod.ext (h1 x.1) (h1 x.2)

private lemma interp_shift_corner {n j : ℕ} (hj : j ≤ n) (k : Site (2 ^ (n - j))) (b : ℤ × ℤ) :
    interpCorner n j (interpShift n j k b) =
      interpCorner n j k + interp_off ((2 ^ j : ℤ) * b.1, (2 ^ j : ℤ) * b.2) := by
  have h1 : ∀ (p : ZMod (2 ^ (n - j))) (z : ℤ),
      ((2 ^ j * (p + (z : ZMod (2 ^ (n - j)))).val : ℕ) : ZMod (2 ^ n)) =
        ((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) + (((2 ^ j : ℤ) * z : ℤ) : ZMod (2 ^ n)) := by
    intro p z
    have e : p + (z : ZMod (2 ^ (n - j))) = (((p.val : ℤ) + z : ℤ) : ZMod (2 ^ (n - j))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [e, interp_corner_int hj]
    push_cast; ring
  exact Prod.ext (h1 k.1 b.1) (h1 k.2 b.2)

private lemma interp_corner_add_val {n j : ℕ} (hj : j ≤ n) (p : ZMod (2 ^ (n - j))) (s : ℕ)
    (hs : s < 2 ^ j) :
    (((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) + (s : ZMod (2 ^ n))).val = 2 ^ j * p.val + s := by
  rw [← Nat.cast_add, ZMod.val_cast_of_lt]
  have hp := ZMod.val_lt p
  rw [interp_pow_split hj]
  calc 2 ^ j * p.val + s < 2 ^ j * p.val + 2 ^ j := by omega
    _ = 2 ^ j * (p.val + 1) := by ring
    _ ≤ 2 ^ j * 2 ^ (n - j) := Nat.mul_le_mul_left _ hp

private lemma interp_sq_corner_add {n j : ℕ} (hj : j ≤ n) (k : Site (2 ^ (n - j))) (s₁ s₂ : ℕ)
    (h₁ : s₁ < 2 ^ j) (h₂ : s₂ < 2 ^ j) :
    interpSq n j (interpCorner n j k + ((s₁ : ZMod (2 ^ n)), (s₂ : ZMod (2 ^ n)))) = k := by
  have hd : 0 < 2 ^ j := by positivity
  have h1 : ∀ (p : ZMod (2 ^ (n - j))) (s : ℕ), s < 2 ^ j →
      ((((((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) + (s : ZMod (2 ^ n))).val / 2 ^ j : ℕ)) :
        ZMod (2 ^ (n - j))) = p := by
    intro p s hs
    rw [interp_corner_add_val hj p s hs, Nat.mul_add_div hd, Nat.div_eq_of_lt hs, add_zero,
      ZMod.natCast_zmod_val]
  exact Prod.ext (h1 k.1 s₁ h₁) (h1 k.2 s₂ h₂)

private lemma interp_sq_corner {n j : ℕ} (hj : j ≤ n) (k : Site (2 ^ (n - j))) :
    interpSq n j (interpCorner n j k) = k := by
  have := interp_sq_corner_add hj k 0 0 (by positivity) (by positivity)
  simpa only [Nat.cast_zero, Prod.mk_zero_zero, add_zero] using this

private lemma interp_le_alpha {n j : ℕ} (hj : j ≤ n) (u : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) (A X : ℝ) (hA : 0 < A)
    (h : ∀ x, interpSq n j x = k → X ≤ A * (2 ^ j * interpMax u x)) :
    X ≤ A * interpAlpha n u j k := by
  unfold interpAlpha
  have hne : Nonempty {x : Site (2 ^ n) // interpSq n j x = k} :=
    ⟨⟨interpCorner n j k, interp_sq_corner hj k⟩⟩
  have hd : (0 : ℝ) < 2 ^ j := by positivity
  have : X / (A * 2 ^ j) ≤ ⨅ x : {x : Site (2 ^ n) // interpSq n j x = k}, interpMax u x.val :=
    le_ciInf fun x => by
      rw [div_le_iff₀ (by positivity)]
      have := h x.val x.property
      linarith
  rw [div_le_iff₀ (by positivity)] at this
  linarith

private lemma interp_inf_nonneg {n j : ℕ} (u : Site (2 ^ n) → ℝ) (k : Site (2 ^ (n - j))) :
    0 ≤ ⨅ x : {x : Site (2 ^ n) // interpSq n j x = k}, interpMax u x.val :=
  Real.iInf_nonneg fun x => interp_max_nonneg u x.val

private lemma interp_alpha_nonneg {n j : ℕ} (u : Site (2 ^ n) → ℝ) (k : Site (2 ^ (n - j))) :
    0 ≤ interpAlpha n u j k :=
  mul_nonneg (by positivity) (interp_inf_nonneg u k)

private lemma interp_inf_le {n j : ℕ} (u : Site (2 ^ n) → ℝ) (k : Site (2 ^ (n - j)))
    (x : Site (2 ^ n)) (hx : interpSq n j x = k) :
    (⨅ x : {x : Site (2 ^ n) // interpSq n j x = k}, interpMax u x.val) ≤ interpMax u x :=
  ciInf_le (Set.finite_range
    (fun y : {x : Site (2 ^ n) // interpSq n j x = k} => interpMax u y.val)).bddBelow ⟨x, hx⟩

private lemma interp_sq_card {n j : ℕ} (hj : j ≤ n) (k : Site (2 ^ (n - j))) :
    (2 ^ j) ^ 2 ≤ (Finset.univ.filter fun x : Site (2 ^ n) => interpSq n j x = k).card := by
  have hcard : (Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j)).card = (2 ^ j) ^ 2 := by
    simp [sq]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun s => interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n)))) ?_ ?_
  · intro s hs
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact interp_sq_corner_add hj k _ _ hs.1 hs.2
  · intro s hs s' hs' e
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hs hs'
    have e1 := congrArg (fun y : Site (2 ^ n) => y.1.val) e
    have e2 := congrArg (fun y : Site (2 ^ n) => y.2.val) e
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2
    unfold interpCorner at e1 e2
    rw [interp_corner_add_val hj _ _ hs.1, interp_corner_add_val hj _ _ hs'.1] at e1
    rw [interp_corner_add_val hj _ _ hs.2, interp_corner_add_val hj _ _ hs'.2] at e2
    exact Prod.ext (by omega) (by omega)

private lemma interp_alpha_sq_aux (n j : ℕ) (hj : j ≤ n) (u : Site (2 ^ n) → ℝ) :
    (∑ k : Site (2 ^ (n - j)), interpAlpha n u j k ^ 2) ≤ ∑ x, interpMax u x ^ 2 := by
  rw [← Finset.sum_fiberwise Finset.univ (interpSq n j) (fun x => interpMax u x ^ 2)]
  refine Finset.sum_le_sum fun k _ => ?_
  set m := ⨅ x : {x : Site (2 ^ n) // interpSq n j x = k}, interpMax u x.val with hm
  have hm0 : 0 ≤ m := interp_inf_nonneg u k
  have hc := interp_sq_card hj k
  calc interpAlpha n u j k ^ 2 = ((2 ^ j) ^ 2 : ℕ) * m ^ 2 := by
        unfold interpAlpha; push_cast; ring
    _ ≤ ((Finset.univ.filter fun x : Site (2 ^ n) => interpSq n j x = k).card : ℝ) * m ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = ∑ x ∈ Finset.univ.filter (fun x : Site (2 ^ n) => interpSq n j x = k), m ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Site (2 ^ n) => interpSq n j x = k),
          interpMax u x ^ 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have := interp_inf_le u k x (Finset.mem_filter.1 hx).2
        exact pow_le_pow_left₀ hm0 this 2

private lemma interp_corner_near {n i : ℕ} (hi : i ≤ n) (P : Site (2 ^ (n - i)))
    (y : Site (2 ^ n)) (h : interpHat n i P y ≠ 0) :
    ∃ δ : ℤ × ℤ, interpCorner n i P = y + interp_off δ ∧ max |δ.1| |δ.2| < ((2 ^ i : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := interp_hat_support_aux n i hi P y h
  obtain ⟨d1, e1, a1⟩ := interp_cyc_rep (interpCorner n i P).1 y.1
  obtain ⟨d2, e2, a2⟩ := interp_cyc_rep (interpCorner n i P).2 y.2
  rw [interp_cyc_symm] at a1 a2
  refine ⟨(d1, d2), Prod.ext e1 e2, ?_⟩
  simp only
  rw [a1, a2]
  exact max_lt (by exact_mod_cast h1) (by exact_mod_cast h2)

private lemma interp_sq_near {n j : ℕ} (hj : j ≤ n) (x : Site (2 ^ n)) :
    ∃ o : ℤ × ℤ, interpCorner n j (interpSq n j x) = x + interp_off o ∧
      max |o.1| |o.2| < ((2 ^ j : ℕ) : ℤ) := by
  refine ⟨_, interp_sq_rep hj x, ?_⟩
  have h1 := Nat.mod_lt x.1.val (show 0 < 2 ^ j by positivity)
  have h2 := Nat.mod_lt x.2.val (show 0 < 2 ^ j by positivity)
  simp only [abs_neg, Nat.abs_cast]
  exact max_lt (by exact_mod_cast h1) (by exact_mod_cast h2)

private lemma interp_U_diff {n i : ℕ} (hi : i ≤ n) (u : Site (2 ^ n) → ℝ) (x : Site (2 ^ n))
    (v₀ v₁ : ℤ × ℤ) (E R : ℕ) (hE : max |(v₁ - v₀).1| |(v₁ - v₀).2| ≤ E)
    (hR : max |v₀.1| |v₀.2| + E + 4 * ((2 ^ i : ℕ) : ℤ) ≤ R) :
    |interpU n u i (x + interp_off v₁) - interpU n u i (x + interp_off v₀)| ≤
      2 * ((E : ℝ) + 2 * 2 ^ i) * (2 * (R : ℝ) + 1) ^ 2 * interpMax u x / (2 ^ i) ^ 2 := by
  unfold interpU
  apply interp_convex_diff _ _ _ _ (fun P => interp_hat_nonneg_aux _ _ _ _)
    (fun P => interp_hat_nonneg_aux _ _ _ _) (interp_hat_sum_aux _ _ _) (interp_hat_sum_aux _ _ _)
  intro P P' hP hP'
  obtain ⟨δ, eδ, bδ⟩ := interp_corner_near hi P _ hP
  obtain ⟨δ', eδ', bδ'⟩ := interp_corner_near hi P' _ hP'
  have c1 : interpCorner n i P = x + interp_off ((v₀ + δ') + (v₁ + δ - (v₀ + δ'))) := by
    rw [eδ, show (v₀ + δ') + (v₁ + δ - (v₀ + δ')) = v₁ + δ by abel, interp_off_add, add_assoc]
  have c2 : interpCorner n i P' = x + interp_off (v₀ + δ') := by
    rw [eδ', interp_off_add, add_assoc]
  rw [c1, c2]
  obtain ⟨D, hD⟩ : ∃ D, 2 ^ i = D := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ Nat.one_le_two_pow
  have hDR : (2 : ℝ) ^ i = D := by rw [← hD]; push_cast; ring
  rw [hD] at bδ bδ' hR
  rw [hDR]
  unfold interpNode maximalBoxAvg
  rw [← sub_div, abs_div, hD]
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  simp only [Prod.fst_sub, Prod.snd_sub] at hE
  have e1 := (le_max_left _ _).trans_lt bδ
  have e2 := (le_max_right _ _).trans_lt bδ
  have e3 := (le_max_left _ _).trans_lt bδ'
  have e4 := (le_max_right _ _).trans_lt bδ'
  have f1 := (le_max_left _ _).trans hE
  have f2 := (le_max_right _ _).trans hE
  have g1 : |v₀.1| + E + 4 * (D : ℤ) ≤ R := by
    have := le_max_left |v₀.1| |v₀.2|; omega
  have g2 : |v₀.2| + E + 4 * (D : ℤ) ≤ R := by
    have := le_max_right |v₀.1| |v₀.2|; omega
  have t1 : ∀ a b c : ℤ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c => by
    rw [abs_le]; constructor <;>
      linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, le_abs_self c,
        neg_abs_le c]
  have w1 : |(v₁ + δ - (v₀ + δ')).1| ≤ |v₁.1 - v₀.1| + |δ.1| + |δ'.1| := by
    simp only [Prod.fst_add, Prod.fst_sub]
    have := t1 (v₁.1 - v₀.1) δ.1 δ'.1
    rwa [show v₁.1 - v₀.1 + δ.1 - δ'.1 = v₁.1 + δ.1 - (v₀.1 + δ'.1) by ring] at this
  have w2 : |(v₁ + δ - (v₀ + δ')).2| ≤ |v₁.2 - v₀.2| + |δ.2| + |δ'.2| := by
    simp only [Prod.snd_add, Prod.snd_sub]
    have := t1 (v₁.2 - v₀.2) δ.2 δ'.2
    rwa [show v₁.2 - v₀.2 + δ.2 - δ'.2 = v₁.2 + δ.2 - (v₀.2 + δ'.2) by ring] at this
  have u1 : |(v₀ + δ').1| ≤ |v₀.1| + |δ'.1| := abs_add_le _ _
  have u2 : |(v₀ + δ').2| ≤ |v₀.2| + |δ'.2| := abs_add_le _ _
  have hbox := interp_box_diff u (D - 1) R x (v₀ + δ') (v₁ + δ - (v₀ + δ')) (by
    have : ((D - 1 : ℕ) : ℤ) = D - 1 := by omega
    rw [this]
    omega)
  have hw : ((|(v₁ + δ - (v₀ + δ')).1| + |(v₁ + δ - (v₀ + δ')).2| : ℤ) : ℝ) ≤
      2 * ((E : ℝ) + 2 * D) := by
    have : |(v₁ + δ - (v₀ + δ')).1| + |(v₁ + δ - (v₀ + δ')).2| ≤ 2 * ((E : ℤ) + 2 * D) := by
      omega
    exact_mod_cast this
  have hG := interp_max_nonneg u x
  have hden : ((D : ℝ)) ^ 2 ≤ (2 * ((D - 1 : ℕ) : ℝ) + 1) ^ 2 := by
    rw [Nat.cast_sub hD1, Nat.cast_one]
    gcongr
    linarith
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * ((D - 1 : ℕ) : ℝ) + 1) ^ 2)]
  calc |maximalBoxSum u (D - 1) (x + interp_off (v₀ + δ' + (v₁ + δ - (v₀ + δ')))) -
          maximalBoxSum u (D - 1) (x + interp_off (v₀ + δ'))| / (2 * ((D - 1 : ℕ) : ℝ) + 1) ^ 2
      ≤ 2 * ((E : ℝ) + 2 * D) * (2 * (R : ℝ) + 1) ^ 2 * interpMax u x /
          (2 * ((D - 1 : ℕ) : ℝ) + 1) ^ 2 := by
        gcongr
        refine hbox.trans ?_
        rw [← mul_assoc]
        gcongr
    _ ≤ 2 * ((E : ℝ) + 2 * D) * (2 * (R : ℝ) + 1) ^ 2 * interpMax u x / (D : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma interp_node_osc_aux : ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (u : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) (b : ℤ × ℤ), j ≤ n →
      |interpU n u j (interpCorner n j (interpShift n j k b)) -
          interpU n u j (interpCorner n j k)| ≤ C * interpJap b ^ 3 * interpAlpha n u j k ∧
      (j < n → |interpU n u (j + 1) (interpCorner n j (interpShift n j k b)) -
          interpU n u (j + 1) (interpCorner n j k)| ≤
            C * interpJap b ^ 3 * interpAlpha n u j k) := by
  refine ⟨722, by norm_num, fun n j u k b hj => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = max |b.1| |b.2| :=
    ⟨(max |b.1| |b.2|).toNat, Int.toNat_of_nonneg (le_max_of_le_left (abs_nonneg _))⟩
  have hJ : interpJap b = 1 + B := by
    unfold interpJap
    rw [← hB]
    push_cast
    ring
  have hd : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hdj : ((2 ^ (j + 1) : ℕ) : ℤ) = 2 * ((2 ^ j : ℕ) : ℤ) := by push_cast; ring
  have key : ∀ i, i ≤ n → (i = j ∨ i = j + 1) → ∀ x, interpSq n j x = k →
      |interpU n u i (interpCorner n j (interpShift n j k b)) -
        interpU n u i (interpCorner n j k)| ≤ 722 * (1 + B) ^ 3 * (2 ^ j * interpMax u x) := by
    intro i hi hij x hx
    obtain ⟨v₀, c0, hv0⟩ := interp_sq_near hj x
    rw [hx] at c0
    have c1 : interpCorner n j (interpShift n j k b) =
        x + interp_off (v₀ + ((2 ^ j : ℤ) * b.1, (2 ^ j : ℤ) * b.2)) := by
      rw [interp_shift_corner hj, c0, interp_off_add, add_assoc]
    rw [c0, c1]
    have hE : max |(v₀ + ((2 ^ j : ℤ) * b.1, (2 ^ j : ℤ) * b.2) - v₀).1|
        |(v₀ + ((2 ^ j : ℤ) * b.1, (2 ^ j : ℤ) * b.2) - v₀).2| ≤ ((2 ^ j * B : ℕ) : ℤ) := by
      simp only [add_sub_cancel_left, abs_mul, abs_pow, abs_two]
      rw [← mul_max_of_nonneg _ _ (by positivity), ← hB]
      push_cast
      rfl
    have hG := interp_max_nonneg u x
    rcases hij with hij | hij
    · rw [hij] at hi ⊢
      refine (interp_U_diff hi u x v₀ _ (2 ^ j * B) (2 ^ j * B + 5 * 2 ^ j) hE (by
        push_cast at hv0 ⊢
        omega)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have k1 : 2 * ((2 : ℝ) ^ j * B + 5 * 2 ^ j) + 1 ≤ 11 * 2 ^ j * (1 + B) := by nlinarith
      have k2 : (2 : ℝ) ^ j * B + 2 * 2 ^ j ≤ 2 * 2 ^ j * (1 + B) := by nlinarith
      calc 2 * ((2 : ℝ) ^ j * B + 2 * 2 ^ j) * (2 * (2 ^ j * B + 5 * 2 ^ j) + 1) ^ 2 *
            interpMax u x
          ≤ 2 * (2 * 2 ^ j * (1 + B)) * (11 * 2 ^ j * (1 + B)) ^ 2 * interpMax u x := by
            gcongr
        _ = 484 * (1 + B) ^ 3 * (2 ^ j * interpMax u x) * (2 ^ j) ^ 2 := by ring
        _ ≤ 722 * (1 + B) ^ 3 * (2 ^ j * interpMax u x) * (2 ^ j) ^ 2 := by
            gcongr; norm_num
    · rw [hij] at hi ⊢
      refine (interp_U_diff hi u x v₀ _ (2 ^ j * B) (2 ^ j * B + 9 * 2 ^ j) hE (by
        rw [hdj]
        push_cast at hv0 ⊢
        omega)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have k1 : 2 * ((2 : ℝ) ^ j * B + 9 * 2 ^ j) + 1 ≤ 19 * 2 ^ j * (1 + B) := by nlinarith
      have k2 : (2 : ℝ) ^ j * B + 2 * 2 ^ (j + 1) ≤ 4 * 2 ^ j * (1 + B) := by
        rw [pow_succ]; nlinarith
      calc 2 * ((2 : ℝ) ^ j * B + 2 * 2 ^ (j + 1)) * (2 * (2 ^ j * B + 9 * 2 ^ j) + 1) ^ 2 *
            interpMax u x
          ≤ 2 * (4 * 2 ^ j * (1 + B)) * (19 * 2 ^ j * (1 + B)) ^ 2 * interpMax u x := by
            gcongr
        _ = 722 * (1 + B) ^ 3 * (2 ^ j * interpMax u x) * (2 ^ (j + 1)) ^ 2 := by ring
  rw [hJ]
  have hA : (0 : ℝ) < 722 * (1 + B) ^ 3 := by positivity
  refine ⟨?_, fun hjn => ?_⟩
  · have := interp_le_alpha hj u k _ _ hA (key j hj (Or.inl rfl))
    linarith
  · have := interp_le_alpha hj u k _ _ hA (key (j + 1) hjn (Or.inr rfl))
    linarith

/-! ### Lift distance and pointwise oscillation -/

private lemma interp_idx_dir (l : ℕ) [NeZero l] (n : ℕ) (t t' : ZMod l) :
    ((interpIdx l n t' - interpIdx l n t).val : ℝ) ≤ ((t' - t).val : ℝ) * 2 ^ n / l + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, (t' - t).val = m := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, t.val = a := ⟨_, rfl⟩
  rw [hm]
  have hl : 0 < l := NeZero.pos l
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have ht' : t'.val = (a + m) % l := by rw [← ha, ← hm, ← ZMod.val_add, add_sub_cancel]
  have hidx : interpIdx l n t' = (((a + m) * 2 ^ n / l : ℕ) : ZMod (2 ^ n)) := by
    unfold interpIdx
    rw [ht']
    have e : (a + m) * 2 ^ n / l = (a + m) % l * 2 ^ n / l + (a + m) / l * 2 ^ n := by
      conv_lhs => rw [← Nat.mod_add_div (a + m) l]
      rw [add_mul, show l * ((a + m) / l) * 2 ^ n = (a + m) / l * 2 ^ n * l by ring,
        Nat.add_mul_div_right _ _ hl]
    rw [e, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have : ((2 : ZMod (2 ^ n)) ^ n) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ n)
    rw [this, mul_zero, add_zero]
  have hidx0 : interpIdx l n t = ((a * 2 ^ n / l : ℕ) : ZMod (2 ^ n)) := by
    unfold interpIdx; rw [ha]
  have hmono : a * 2 ^ n / l ≤ (a + m) * 2 ^ n / l :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  rw [hidx, hidx0, ← Nat.cast_sub hmono, ZMod.val_natCast]
  have h1 : ((((a + m) * 2 ^ n / l - a * 2 ^ n / l) % 2 ^ n : ℕ) : ℝ) ≤
      (((a + m) * 2 ^ n / l - a * 2 ^ n / l : ℕ) : ℝ) := by exact_mod_cast Nat.mod_le _ _
  refine h1.trans ?_
  rw [Nat.cast_sub hmono]
  have hX : (((a + m) * 2 ^ n / l : ℕ) : ℝ) ≤ ((a + m) * 2 ^ n : ℕ) / (l : ℝ) := Nat.cast_div_le
  have hY : (a * 2 ^ n : ℝ) / l < ((a * 2 ^ n / l : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := a * 2 ^ n) hl
    rw [div_lt_iff₀ hlR]
    have : ((a * 2 ^ n : ℕ) : ℝ) < ((a * 2 ^ n / l * l + l : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  push_cast at hX ⊢
  have e : ((a : ℝ) + m) * 2 ^ n / l = a * 2 ^ n / l + m * 2 ^ n / l := by ring
  linarith

private lemma interp_lift_dist_aux (l : ℕ) [NeZero l] (n : ℕ) (a b : Site l) :
    (torusDist (interpSite l n a) (interpSite l n b) : ℝ) ≤
      (torusDist a b : ℝ) * 2 ^ n / l + 1 := by
  have hc : ∀ t t' : ZMod l, (cyclicDist (interpIdx l n t) (interpIdx l n t') : ℝ) ≤
      (cyclicDist t t' : ℝ) * 2 ^ n / l + 1 := by
    intro t t'
    unfold cyclicDist
    rcases min_choice (t - t').val (t' - t).val with h | h <;> rw [h]
    · exact (Nat.cast_le.2 (min_le_left _ _)).trans (interp_idx_dir l n t' t)
    · exact (Nat.cast_le.2 (min_le_right _ _)).trans (interp_idx_dir l n t t')
  have hl : (0 : ℝ) ≤ 2 ^ n / l := by positivity
  unfold torusDist
  rw [Nat.cast_max, Nat.cast_max]
  have m1 : (cyclicDist a.1 b.1 : ℝ) * 2 ^ n / l ≤
      max (cyclicDist a.1 b.1 : ℝ) (cyclicDist a.2 b.2) * 2 ^ n / l := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hl
  have m2 : (cyclicDist a.2 b.2 : ℝ) * 2 ^ n / l ≤
      max (cyclicDist a.1 b.1 : ℝ) (cyclicDist a.2 b.2) * 2 ^ n / l := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hl
  exact max_le ((hc a.1 b.1).trans (by linarith)) ((hc a.2 b.2).trans (by linarith))

private lemma interp_osc_pt {n j : ℕ} (hj : j ≤ n) (u : Site (2 ^ n) → ℝ) (y z : Site (2 ^ n)) :
    |interpU n u j y - interpU n u j z| ≤
      676 * (1 + (torusDist y z : ℝ) / 2 ^ j) ^ 3 * interpAlpha n u j (interpSq n j z) := by
  have hd : (0 : ℝ) < 2 ^ j := by positivity
  have hd1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hA : (0 : ℝ) < 676 * (1 + (torusDist y z : ℝ) / 2 ^ j) ^ 3 := by positivity
  refine interp_le_alpha hj u _ _ _ hA fun x hx => ?_
  obtain ⟨ox, cx, hox⟩ := interp_sq_near hj x
  obtain ⟨oz, cz, hoz⟩ := interp_sq_near hj z
  rw [hx] at cx
  obtain ⟨η1, eη1, aη1⟩ := interp_cyc_rep y.1 z.1
  obtain ⟨η2, eη2, aη2⟩ := interp_cyc_rep y.2 z.2
  have hzx : z = x + interp_off (ox - oz) := by
    have : z + interp_off oz = x + interp_off ox := by rw [← cz, cx]
    rw [show ox - oz = ox + -oz by abel, interp_off_add, ← add_assoc, ← this]
    ext <;> simp
  have hyx : y = x + interp_off ((ox - oz) + (η1, η2)) := by
    rw [interp_off_add, ← add_assoc, ← hzx]
    exact Prod.ext eη1 eη2
  obtain ⟨D, hD⟩ : ∃ D, torusDist y z = D := ⟨_, rfl⟩
  have hD1 : cyclicDist y.1 z.1 ≤ D := hD ▸ le_max_left _ _
  have hD2 : cyclicDist y.2 z.2 ≤ D := hD ▸ le_max_right _ _
  have hE : max |((ox - oz) + (η1, η2) - (ox - oz)).1| |((ox - oz) + (η1, η2) - (ox - oz)).2|
      ≤ (D : ℤ) := by
    simp only [add_sub_cancel_left]
    rw [aη1, aη2]
    exact max_le (by exact_mod_cast hD1) (by exact_mod_cast hD2)
  have hR : max |(ox - oz).1| |(ox - oz).2| + D + 4 * ((2 ^ j : ℕ) : ℤ) ≤
      ((D + 6 * 2 ^ j : ℕ) : ℤ) := by
    have a1 := (le_max_left _ _).trans_lt hox
    have a2 := (le_max_right _ _).trans_lt hox
    have b1 := (le_max_left _ _).trans_lt hoz
    have b2 := (le_max_right _ _).trans_lt hoz
    simp only [Prod.fst_sub, Prod.snd_sub]
    have c1 := abs_sub ox.1 oz.1
    have c2 := abs_sub ox.2 oz.2
    push_cast at a1 a2 b1 b2 ⊢
    omega
  rw [hD, hyx, hzx]
  refine (interp_U_diff hj u x _ _ D (D + 6 * 2 ^ j) hE hR).trans ?_
  have hG := interp_max_nonneg u x
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have hDR : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have e : (1 + (D : ℝ) / 2 ^ j) * 2 ^ j = 2 ^ j + D := by field_simp
  have k1 : 2 * ((D : ℝ) + 6 * 2 ^ j) + 1 ≤ 13 * (2 ^ j + D) := by nlinarith
  have k2 : (D : ℝ) + 2 * 2 ^ j ≤ 2 * (2 ^ j + D) := by nlinarith
  calc 2 * ((D : ℝ) + 2 * 2 ^ j) * (2 * ((D : ℝ) + 6 * 2 ^ j) + 1) ^ 2 * interpMax u x
      ≤ 2 * (2 * (2 ^ j + D)) * (13 * (2 ^ j + D)) ^ 2 * interpMax u x := by gcongr
    _ = 676 * ((1 + (D : ℝ) / 2 ^ j) * 2 ^ j) ^ 3 * interpMax u x := by rw [e]; ring
    _ = 676 * (1 + (D : ℝ) / 2 ^ j) ^ 3 * (2 ^ j * interpMax u x) * (2 ^ j) ^ 2 := by ring

/-! ### Lifted arcs -/

private lemma interp_arc_spec (l n j : ℕ) [NeZero l] (hj : j ≤ n) (hl : 2 ^ n ≤ l)
    (i : Fin (2 ^ (n - j))) :
    ∃ a : ZMod l, ∃ len : ℕ, len ≤ l ∧ (∀ t, interpArc l n j t = i ↔ (t - a).val < len) ∧
      (l : ℝ) / 2 ^ n * 2 ^ j - 1 < len ∧ (len : ℝ) < (l : ℝ) / 2 ^ n * 2 ^ j + 1 := by
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (n - j) = M := ⟨_, rfl⟩
  have hN : 2 ^ n = 2 ^ j * M := by rw [← hM, interp_pow_split hj]
  have hlpos : 0 < l := NeZero.pos l
  have hM0 : 0 < M := hM ▸ by positivity
  have hlR : (0 : ℝ) < l := by exact_mod_cast hlpos
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hNR : (2 : ℝ) ^ n = 2 ^ j * M := by exact_mod_cast hN
  set w : ℝ := (l : ℝ) / 2 ^ n * 2 ^ j with hw
  have hwM : w * M = l := by rw [hw, hNR]; field_simp
  have hw1 : 1 ≤ w := by
    have h1 : (2 : ℝ) ^ n ≤ l := by exact_mod_cast hl
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity)).2 h1) h2
  have hi : (i.val : ℝ) + 1 ≤ M := by
    have h1 : i.val < M := hM ▸ i.isLt
    have h2 : i.val + 1 ≤ M := h1
    exact_mod_cast h2
  set A := ⌈(i.val : ℝ) * w⌉₊ with hA
  set Bc := ⌈((i.val : ℝ) + 1) * w⌉₊ with hB
  have hBl : Bc ≤ l := Nat.ceil_le.2 (by nlinarith)
  have hAl : A < l := by
    have : A ≤ l - 1 := Nat.ceil_le.2 (by rw [Nat.cast_sub (by omega)]; push_cast; nlinarith)
    omega
  have hAB : A ≤ Bc := Nat.ceil_mono (by nlinarith)
  have key1 : ∀ x : ℕ, i.val * l ≤ x * M ↔ A ≤ x := by
    intro x
    rw [Nat.ceil_le]
    constructor
    · intro h
      have h' : ((i.val * l : ℕ) : ℝ) ≤ ((x * M : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      rw [← hwM, ← mul_assoc] at h'
      exact le_of_mul_le_mul_right h' hMR
    · intro h
      have h' : (i.val : ℝ) * w * M ≤ x * M := mul_le_mul_of_nonneg_right h hMR.le
      rw [mul_assoc, hwM] at h'
      exact_mod_cast h'
  have key2 : ∀ x : ℕ, x * M < (i.val + 1) * l ↔ x < Bc := by
    intro x
    rw [Nat.lt_ceil]
    constructor
    · intro h
      have h' : ((x * M : ℕ) : ℝ) < (((i.val + 1) * l : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      rw [← hwM, ← mul_assoc] at h'
      exact lt_of_mul_lt_mul_right h' hMR.le
    · intro h
      have h' : (x : ℝ) * M < ((i.val : ℝ) + 1) * w * M := mul_lt_mul_of_pos_right h hMR
      rw [mul_assoc, hwM] at h'
      exact_mod_cast h'
  have hmem : ∀ t : ZMod l, interpArc l n j t = i ↔ A ≤ t.val ∧ t.val < Bc := by
    intro t
    have ht := ZMod.val_lt t
    have e : t.val * 2 ^ n / l / 2 ^ j % 2 ^ (n - j) = t.val * M / l := by
      rw [Nat.div_div_eq_div_mul, hN, hM,
        show t.val * (2 ^ j * M) = t.val * M * 2 ^ j by ring,
        Nat.mul_div_mul_right _ _ (by positivity)]
      apply Nat.mod_eq_of_lt
      rw [Nat.div_lt_iff_lt_mul hlpos]
      nlinarith
    rw [Fin.ext_iff]
    change t.val * 2 ^ n / l / 2 ^ j % 2 ^ (n - j) = i.val ↔ _
    rw [e, ← key1, ← key2]
    constructor
    · intro h
      rw [← h]
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      have := Nat.lt_div_mul_add (a := t.val * M) hlpos
      rw [add_mul, one_mul]
      exact this
    · rintro ⟨h1, h2⟩
      refine le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hlpos).2 h2))
        ((Nat.le_div_iff_mul_le hlpos).2 h1)
  refine ⟨(A : ZMod l), Bc - A, (Nat.sub_le _ _).trans hBl, fun t => ?_, ?_, ?_⟩
  · rw [hmem]
    have haval : ((A : ℕ) : ZMod l).val = A := ZMod.val_cast_of_lt hAl
    have ht := ZMod.val_lt t
    by_cases hle : A ≤ t.val
    · rw [ZMod.val_sub (by rw [haval]; exact hle), haval]
      omega
    · have hv := ZMod.val_lt (t - (A : ZMod l))
      have hadd : ((t - (A : ZMod l)).val + A) % l = t.val := by
        have := ZMod.val_add (t - (A : ZMod l)) (A : ZMod l)
        rw [sub_add_cancel, haval] at this
        exact this.symm
      have hge : l ≤ (t - (A : ZMod l)).val + A := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega)] at hadd
        omega
      omega
  · rw [Nat.cast_sub hAB]
    have h1 : ((i.val : ℝ) + 1) * w ≤ Bc := Nat.le_ceil _
    have h2 : (A : ℝ) < (i.val : ℝ) * w + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  · rw [Nat.cast_sub hAB]
    have h1 : (Bc : ℝ) < ((i.val : ℝ) + 1) * w + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (i.val : ℝ) * w ≤ A := Nat.le_ceil _
    nlinarith

/-- A lifted arc meets at most `⌊κ₊/κ₋⌋ + 2` arcs of a partition comparable to `ℓ`. -/
private lemma interp_arc_overlap {l : ℕ} [NeZero l] {k k' : ℕ} {cz : ZMod l → Fin k}
    {cz' : ZMod l → Fin k'}
    {κm₀ κm κp κp' ℓ : ℝ} (hκm : 0 < κm) (hℓ : 0 < ℓ) (h : ArcComparable cz κm₀ κp ℓ)
    (h' : ArcComparable cz' κm κp' ℓ) (i : Fin k) :
    (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j).card ≤ ⌊κp / κm⌋₊ + 2 := by
  obtain ⟨a, len, -, -, hmem, -, hup⟩ := h i
  choose b lb hlb0 hlbl hmem' hlow' _ using h'
  have hstart : ∀ j, cz' (b j) = j := fun j => (hmem' j _).2 (by simpa using hlb0 j)
  by_cases hfull : ∃ j₀, lb j₀ = l
  · obtain ⟨j₀, hj₀⟩ := hfull
    have hall : ∀ t, cz' t = j₀ := fun t => (hmem' j₀ t).2 (by rw [hj₀]; exact ZMod.val_lt _)
    have hsub : (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j) ⊆ {j₀} := fun j hj => by
      obtain ⟨t, -, ht⟩ := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_singleton, ← ht, hall t]
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hlow : ∀ j, κm * ℓ ≤ lb j := fun j => (hlow' j).resolve_right fun e => hfull ⟨j, e⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈κm * ℓ⌉₊ = m := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ Nat.ceil_pos.2 (mul_pos hκm hℓ)
    have hmlb : ∀ j, m ≤ lb j := fun j => hm ▸ Nat.ceil_le.2 (hlow j)
    have hmle : κm * ℓ ≤ m := hm ▸ Nat.le_ceil _
    obtain ⟨T, hT⟩ : ∃ T, (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j).filter
        (fun j => (b j - a).val < len) = T := ⟨_, rfl⟩
    -- an arc meeting the arc `i` holds its starting point or starts inside it
    have hsub : (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j) ⊆ insert (cz' a) T := by
      intro j hj
      obtain ⟨t, hti, htj⟩ := (Finset.mem_filter.1 hj).2
      have hs : (t - a).val < len := (hmem t).1 hti
      have hr : (t - b j).val < lb j := (hmem' j t).1 htj
      rw [Finset.mem_insert, ← hT]
      rcases le_or_gt (t - b j).val (t - a).val with hle | hlt
      · refine Or.inr (Finset.mem_filter.2 ⟨hj, ?_⟩)
        have e : b j - a = (t - a) - (t - b j) := by ring
        rw [e, ZMod.val_sub hle]
        omega
      · refine Or.inl (((hmem' j a).2 ?_).symm)
        have e : a - b j = (t - b j) - (t - a) := by ring
        rw [e, ZMod.val_sub hlt.le]
        omega
    have hTlen : ∀ j ∈ T, (b j - a).val < len := fun j hj => by
      rw [← hT] at hj
      exact (Finset.mem_filter.1 hj).2
    -- the starting points are at distance at least `m` from each other
    have key : ∀ j j', (b j - a).val ≤ (b j' - a).val →
        (b j - a).val / m = (b j' - a).val / m → j = j' := by
      intro j j' hle e
      have hd : (b j' - a).val - (b j - a).val < m := by
        have h1 := Nat.div_add_mod (b j - a).val m
        have h2 := Nat.div_add_mod (b j' - a).val m
        have h3 := Nat.mod_lt (b j' - a).val hm0
        rw [e] at h1
        omega
      have hv : (b j' - b j).val < lb j := by
        have e' : b j' - b j = (b j' - a) - (b j - a) := by ring
        rw [e', ZMod.val_sub hle]
        exact hd.trans_le (hmlb j)
      exact ((hmem' j _).2 hv).symm.trans (hstart j')
    have hTcard : T.card ≤ ⌊κp / κm⌋₊ + 1 := by
      have hq : len / m ≤ ⌊κp / κm⌋₊ := by
        refine Nat.le_floor ((le_div_iff₀ hκm).2 (le_of_mul_le_mul_right ?_ hℓ))
        calc ((len / m : ℕ) : ℝ) * κm * ℓ = ((len / m : ℕ) : ℝ) * (κm * ℓ) := by ring
          _ ≤ ((len / m : ℕ) : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg _)
          _ ≤ (len : ℝ) := by exact_mod_cast Nat.div_mul_le_self len m
          _ ≤ κp * ℓ := hup
      have hmaps : ∀ j ∈ T, (b j - a).val / m ∈ Finset.range (⌊κp / κm⌋₊ + 1) := fun j hj =>
        Finset.mem_range.2 (Nat.lt_succ_of_le
          ((Nat.div_le_div_right (hTlen j hj).le).trans hq))
      have hinj : Set.InjOn (fun j => (b j - a).val / m) T := fun j _ j' _ e => by
        rcases le_total (b j - a).val (b j' - a).val with hle | hle
        · exact key j j' hle e
        · exact (key j' j hle e.symm).symm
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))


private lemma interp_arc_sq {l : ℕ} [NeZero l] {n j : ℕ} (hj : j ≤ n) (b : Site l) :
    interpSq n j (interpSite l n b) =
      ((((interpArc l n j b.1).val : ℕ) : ZMod (2 ^ (n - j))),
        (((interpArc l n j b.2).val : ℕ) : ZMod (2 ^ (n - j)))) := by
  have h1 : ∀ t : ZMod l, (((interpIdx l n t).val / 2 ^ j : ℕ) : ZMod (2 ^ (n - j))) =
      (((interpArc l n j t).val : ℕ) : ZMod (2 ^ (n - j))) := by
    intro t
    unfold interpIdx interpArc
    simp only
    rw [ZMod.val_natCast, ZMod.natCast_mod, interp_pow_split hj, Nat.mod_mul_right_div_self,
      ZMod.natCast_mod]
  exact Prod.ext (h1 b.1) (h1 b.2)

private lemma interp_arc_comparable {l : ℕ} [NeZero l] {n j : ℕ} (hj : j ≤ n) (hl : 2 ^ n ≤ l)
    {θ ℓ : ℝ} (h1 : (l : ℝ) / 2 ^ n * 2 ^ j ≤ θ * ℓ) :
    ArcComparable (interpArc l n j) 0 (2 * θ) ℓ := by
  intro i
  obtain ⟨a, len, hlen, hmem, hlo, hhi⟩ := interp_arc_spec l n j hj hl i
  have hw1 : (1 : ℝ) ≤ (l : ℝ) / 2 ^ n * 2 ^ j := by
    have h1 : (2 : ℝ) ^ n ≤ l := by exact_mod_cast hl
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity)).2 h1) h2
  refine ⟨a, len, ?_, hlen, hmem, Or.inl (by simp), ?_⟩
  · have : (0 : ℝ) < len := by linarith
    exact_mod_cast this
  · linarith

private lemma interp_epoch_aux (κm κp θ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hθ : 1 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (n j : ℕ) (u : Site (2 ^ n) → ℝ) (ℓ : ℝ)
      (G : CellGrid l), 2 ^ n ≤ l → j ≤ n → 1 ≤ ℓ → G.Comparable κm κp ℓ →
      (l : ℝ) / 2 ^ n * 2 ^ j ≤ θ * ℓ → ℓ ≤ θ * ((l : ℝ) / 2 ^ n * 2 ^ j) →
      ∃ α : Fin G.k₁ × Fin G.k₂ → ℝ, (∀ I, 0 ≤ α I) ∧
        (∀ a b, |interpLift l n (interpU n u j) a - interpLift l n (interpU n u j) b| ≤
          α (G.cell b) * (1 + SpatialData.rho ℓ a b) ^ 3) ∧
        (∑ I, α I ^ 2) ≤ C * interpGX u := by
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℕ, ⌊(2 * θ) / κm⌋₊ + 2 = B1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 676 * (θ + 2) ^ 3 = K := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ by positivity
  have hB1pos : (0 : ℝ) < B1 := by rw [← hB1]; positivity
  refine ⟨K ^ 2 * (B1 : ℝ) ^ 2 * 144,
    mul_pos (mul_pos (pow_pos hK0 2) (pow_pos hB1pos 2)) (by norm_num), ?_⟩
  intro l _ n j u ℓ G hl hj hℓ hG h1 h2
  classical
  have hℓ0 : 0 < ℓ := by linarith
  set S : Fin G.k₁ × Fin G.k₂ → Site (2 ^ (n - j)) → Prop :=
    fun I k => ∃ b, G.cell b = I ∧ interpSq n j (interpSite l n b) = k with hS
  set F : Fin G.k₁ × Fin G.k₂ → Site (2 ^ (n - j)) → ℝ :=
    fun I k => if S I k then interpAlpha n u j k ^ 2 else 0 with hF
  have hF0 : ∀ I k, 0 ≤ F I k := fun I k => by
    simp only [hF]; split_ifs <;> positivity
  refine ⟨fun I => K * Real.sqrt (∑ k, F I k), fun I => by positivity, ?_, ?_⟩
  · intro a b
    have hpt := interp_osc_pt hj u (interpSite l n a) (interpSite l n b)
    have hdist := interp_lift_dist_aux l n a b
    set w : ℝ := (l : ℝ) / 2 ^ n * 2 ^ j with hw
    have hlR : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
    have hw0 : 0 < w := by positivity
    have hd : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    set ρ := SpatialData.rho ℓ a b with hρ
    have hρ0 : 0 ≤ ρ := by rw [hρ, SpatialData.rho]; positivity
    have hdab : (torusDist a b : ℝ) = ρ * ℓ := by
      rw [hρ, SpatialData.rho]; field_simp
    have hX : 1 + (torusDist (interpSite l n a) (interpSite l n b) : ℝ) / 2 ^ j ≤
        (θ + 2) * (1 + ρ) := by
      have e1 : (torusDist a b : ℝ) * 2 ^ n / l / 2 ^ j = ρ * ℓ / w := by
        rw [hdab, hw]; field_simp
      have e2 : ρ * ℓ / w ≤ θ * ρ := by
        rw [div_le_iff₀ hw0]
        have := mul_le_mul_of_nonneg_left h2 hρ0
        nlinarith
      have e3 : (torusDist (interpSite l n a) (interpSite l n b) : ℝ) / 2 ^ j ≤
          (torusDist a b : ℝ) * 2 ^ n / l / 2 ^ j + 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) * 1 ≤ 1 * 2 ^ j := by linarith
        calc (torusDist (interpSite l n a) (interpSite l n b) : ℝ)
            ≤ (torusDist a b : ℝ) * 2 ^ n / l + 1 := hdist
          _ ≤ (torusDist a b : ℝ) * 2 ^ n / l + 2 ^ j := by linarith
          _ = ((torusDist a b : ℝ) * 2 ^ n / l / 2 ^ j + 1) * 2 ^ j := by field_simp
      nlinarith
    have hQ : interpAlpha n u j (interpSq n j (interpSite l n b)) ≤
        Real.sqrt (∑ k, F (G.cell b) k) := by
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      have : F (G.cell b) (interpSq n j (interpSite l n b)) =
          interpAlpha n u j (interpSq n j (interpSite l n b)) ^ 2 := by
        simp only [hF]; rw [ite_eq_left (show S (G.cell b) _ from ⟨b, rfl, rfl⟩)]
      rw [← this]
      exact Finset.single_le_sum (fun k _ => hF0 _ k) (Finset.mem_univ _)
    have hα0 := interp_alpha_nonneg u (interpSq n j (interpSite l n b))
    have hc : (1 + (torusDist (interpSite l n a) (interpSite l n b) : ℝ) / 2 ^ j) ^ 3 ≤
        ((θ + 2) * (1 + ρ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hX 3
    unfold interpLift
    refine hpt.trans ?_
    calc 676 * (1 + (torusDist (interpSite l n a) (interpSite l n b) : ℝ) / 2 ^ j) ^ 3 *
          interpAlpha n u j (interpSq n j (interpSite l n b))
        ≤ 676 * ((θ + 2) * (1 + ρ)) ^ 3 * Real.sqrt (∑ k, F (G.cell b) k) := by
          gcongr
      _ = K * Real.sqrt (∑ k, F (G.cell b) k) * (1 + ρ) ^ 3 := by rw [← hK]; ring
  · have hcount : ∀ k : Site (2 ^ (n - j)),
        (Finset.univ.filter fun I => S I k).card ≤ B1 ^ 2 := by
      intro k
      have hk1 : k.1.val < 2 ^ (n - j) := ZMod.val_lt _
      have hk2 : k.2.val < 2 ^ (n - j) := ZMod.val_lt _
      have hsub : (Finset.univ.filter fun I => S I k) ⊆
          (Finset.univ.filter fun i => ∃ t, interpArc l n j t = ⟨k.1.val, hk1⟩ ∧ G.cx t = i) ×ˢ
            (Finset.univ.filter fun i => ∃ t, interpArc l n j t = ⟨k.2.val, hk2⟩ ∧ G.cy t = i) := by
        intro I hI
        obtain ⟨b, hb, hbk⟩ := (Finset.mem_filter.1 hI).2
        rw [interp_arc_sq hj] at hbk
        have e1 : interpArc l n j b.1 = ⟨k.1.val, hk1⟩ := by
          apply Fin.ext
          have := congrArg (fun z : Site (2 ^ (n - j)) => z.1.val) hbk
          simp only [ZMod.val_cast_of_lt (interpArc l n j b.1).isLt] at this
          exact this
        have e2 : interpArc l n j b.2 = ⟨k.2.val, hk2⟩ := by
          apply Fin.ext
          have := congrArg (fun z : Site (2 ^ (n - j)) => z.2.val) hbk
          simp only [ZMod.val_cast_of_lt (interpArc l n j b.2).isLt] at this
          exact this
        subst hb
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨b.1, e1, rfl⟩, ⟨b.2, e2, rfl⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, sq, ← hB1]
      exact Nat.mul_le_mul
        (interp_arc_overlap hκ.1 hℓ0 (interp_arc_comparable hj hl h1) hG.1 _)
        (interp_arc_overlap hκ.1 hℓ0 (interp_arc_comparable hj hl h1) hG.2 _)
    have hsq : ∀ I, (K * Real.sqrt (∑ k, F I k)) ^ 2 = K ^ 2 * ∑ k, F I k := fun I => by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun k _ => hF0 I k)]
    simp only [hsq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hk : ∀ k : Site (2 ^ (n - j)), ∑ I, F I k ≤ (B1 : ℝ) ^ 2 * interpAlpha n u j k ^ 2 := by
      intro k
      simp only [hF]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount k) (sq_nonneg _)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    rw [← Finset.mul_sum] at hsum
    have ha := interp_alpha_sq_aux n j hj u
    have hm := interp_max_l2_aux u
    calc K ^ 2 * ∑ k, ∑ I, F I k ≤ K ^ 2 * ((B1 : ℝ) ^ 2 * ∑ k, interpAlpha n u j k ^ 2) := by
          gcongr
      _ ≤ K ^ 2 * ((B1 : ℝ) ^ 2 * (144 * interpGX u)) := by
          gcongr
          exact ha.trans hm
      _ = K ^ 2 * (B1 : ℝ) ^ 2 * 144 * interpGX u := by ring

/-! ### Dyadic scales -/

private lemma interp_scale_le {l : ℕ} {ℓ : ℝ} {m n : ℕ}
    (hm : ℓ ≤ (l : ℝ) / 2 ^ m) (hn : (l : ℝ) / 2 ^ n < 2 * ℓ) : m ≤ n := by
  by_contra h
  have h' : n + 1 ≤ m := by omega
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h1 : (l : ℝ) / 2 ^ m ≤ (l : ℝ) / 2 ^ (n + 1) :=
    div_le_div_of_nonneg_left hl (by positivity) (pow_le_pow_right₀ (by norm_num) h')
  have h2 : (l : ℝ) / 2 ^ (n + 1) = (l : ℝ) / 2 ^ n / 2 := by rw [pow_succ]; ring
  linarith

private lemma interp_scale_unique_aux (l : ℕ) (ℓ : ℝ) (h1 : 1 ≤ ℓ) (hl : ℓ ≤ l) :
    ∃! n : ℕ, ℓ ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * ℓ := by
  have hℓ : 0 < ℓ := by linarith
  have hx1 : 1 ≤ (l : ℝ) / ℓ := (one_le_div hℓ).2 hl
  obtain ⟨x, hx⟩ : ∃ x, ⌊(l : ℝ) / ℓ⌋₊ = x := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by
    rw [← hx]; exact (Nat.floor_pos.2 hx1).ne'
  have hxle : (x : ℝ) ≤ (l : ℝ) / ℓ := hx ▸ Nat.floor_le (by positivity)
  have hxlt : (l : ℝ) / ℓ < x + 1 := hx ▸ Nat.lt_floor_add_one _
  set n := Nat.log 2 x with hn
  have hp1 : 2 ^ n ≤ x := Nat.pow_log_le_self 2 hx0
  have hp2 : x < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hp1R : (2 : ℝ) ^ n ≤ x := by exact_mod_cast hp1
  have hp2R : (x : ℝ) + 1 ≤ 2 ^ (n + 1) := by exact_mod_cast hp2
  have hsol : ℓ ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * ℓ := by
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ n ≤ l / ℓ := hp1R.trans hxle
      rw [le_div_iff₀ hℓ] at this
      linarith
    · rw [div_lt_iff₀ (by positivity)]
      have : (l : ℝ) / ℓ < 2 ^ (n + 1) := hxlt.trans_le hp2R
      rw [div_lt_iff₀ hℓ, pow_succ] at this
      linarith
  exact ⟨n, hsol, fun m hm => le_antisymm (interp_scale_le hm.1 hsol.2)
    (interp_scale_le hsol.1 hm.2)⟩

private lemma interp_epoch_scale_aux (𝔪 i s : ℝ) (l n m : ℕ) (h𝔪 : 0 < 𝔪)
    (hn : ellAt 𝔪 i ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * ellAt 𝔪 i)
    (hs : i + 2 * m * Real.log 2 ≤ s ∧ s < i + 2 * (m + 1) * Real.log 2)
    (hsl : ellAt 𝔪 s ≤ l) :
    m ≤ n ∧ (l : ℝ) / 2 ^ n * 2 ^ m / 2 < ellAt 𝔪 s ∧
      ellAt 𝔪 s < 2 * ((l : ℝ) / 2 ^ n * 2 ^ m) := by
  have hE : ellAt 𝔪 s = ellAt 𝔪 i * Real.exp ((s - i) / 2) := by
    unfold ellAt; rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hlo : (2 : ℝ) ^ m ≤ Real.exp ((s - i) / 2) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ m), Real.exp_le_exp, Real.log_pow]
    linarith [hs.1]
  have hhi : Real.exp ((s - i) / 2) < 2 ^ (m + 1) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (m + 1)), Real.exp_lt_exp, Real.log_pow]
    push_cast
    linarith [hs.2]
  have hi0 : 0 < ellAt 𝔪 i := by unfold ellAt; positivity
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hpn : (0 : ℝ) < 2 ^ n := by positivity
  have hr : (l : ℝ) / 2 ^ n * 2 ^ n = l := by field_simp
  rw [pow_succ] at hhi
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ellAt 𝔪 i * 2 ^ m < ellAt 𝔪 i * 2 ^ (n + 1) := by
      rw [pow_succ]
      calc ellAt 𝔪 i * 2 ^ m ≤ ellAt 𝔪 s := by rw [hE]; gcongr
        _ ≤ l := hsl
        _ = (l : ℝ) / 2 ^ n * 2 ^ n := hr.symm
        _ < 2 * ellAt 𝔪 i * 2 ^ n := by gcongr; exact hn.2
        _ = ellAt 𝔪 i * (2 ^ n * 2) := by ring
    have h2 : (2 : ℝ) ^ m < 2 ^ (n + 1) := lt_of_mul_lt_mul_left h1 hi0.le
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    omega
  · rw [hE]
    calc (l : ℝ) / 2 ^ n * 2 ^ m / 2 < 2 * ellAt 𝔪 i * 2 ^ m / 2 := by gcongr; exact hn.2
      _ = ellAt 𝔪 i * 2 ^ m := by ring
      _ ≤ ellAt 𝔪 i * Real.exp ((s - i) / 2) := by gcongr
  · rw [hE]
    calc ellAt 𝔪 i * Real.exp ((s - i) / 2) < ellAt 𝔪 i * (2 ^ m * 2) := by gcongr
      _ ≤ (l : ℝ) / 2 ^ n * (2 ^ m * 2) := by gcongr; exact hn.1
      _ = 2 * ((l : ℝ) / 2 ^ n * 2 ^ m) := by ring

private lemma interp_grid_comparable_aux (𝔪 i s : ℝ) (l n m : ℕ) [NeZero l] (h2 : 2 ≤ ellAt 𝔪 i)
    (hn : ellAt 𝔪 i ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * ellAt 𝔪 i)
    (hs : i + 2 * m * Real.log 2 ≤ s ∧ s < i + 2 * (m + 1) * Real.log 2)
    (hsl : ellAt 𝔪 s ≤ l) :
    (interpGrid l n m).Comparable (1 / 4) 4 (ellAt 𝔪 s) := by
  have h𝔪 : 0 < 𝔪 := by
    by_contra h
    have : ellAt 𝔪 i ≤ 0 := by
      unfold ellAt
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.exp_pos _).le
    linarith
  obtain ⟨hmn, hlo, hhi⟩ := interp_epoch_scale_aux 𝔪 i s l n m h𝔪 hn hs hsl
  have hl : 2 ^ n ≤ l := by
    have h1 : (1 : ℝ) ≤ (l : ℝ) / 2 ^ n := by linarith [hn.1]
    rw [one_le_div (by positivity)] at h1
    exact_mod_cast h1
  have hw2 : (2 : ℝ) ≤ (l : ℝ) / 2 ^ n * 2 ^ m := by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith [hn.1]
  have harc : ArcComparable (interpArc l n m) (1 / 4) 4 (ellAt 𝔪 s) := by
    intro k
    obtain ⟨a, len, hlen, hmem, hlo', hhi'⟩ := interp_arc_spec l n m hmn hl k
    refine ⟨a, len, ?_, hlen, hmem, Or.inl (by linarith), by linarith⟩
    have : (0 : ℝ) < len := by linarith
    exact_mod_cast this
  exact ⟨harc, harc⟩

/-! ### The level-`0` cells -/

/-- The level-`0` cell `(x₁, x₂)` of the lifted grid indexed by a point of `X`. -/
def interp_cell (l n : ℕ) (x : Site (2 ^ n)) :
    Fin (interpGrid l n 0).k₁ × Fin (interpGrid l n 0).k₂ :=
  (⟨x.1.val % 2 ^ (n - 0), Nat.mod_lt _ (by positivity)⟩,
    ⟨x.2.val % 2 ^ (n - 0), Nat.mod_lt _ (by positivity)⟩)

private lemma interp_cell_inj (l n : ℕ) : Function.Injective (interp_cell l n) := by
  intro x y h
  have h1 := congrArg (fun I => I.1.val) h
  have h2 := congrArg (fun I => I.2.val) h
  simp only [interp_cell, Nat.sub_zero, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1 h2
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

private lemma interp_cell_bij (l n : ℕ) : Function.Bijective (interp_cell l n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨interp_cell_inj l n, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  rfl

private lemma interp_cell_site (l : ℕ) [NeZero l] (n : ℕ) (a : Site l) :
    (interpGrid l n 0).cell a = interp_cell l n (interpSite l n a) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
    simp [interpGrid, CellGrid.cell, interpArc, interp_cell, interpSite, interpIdx,
      ZMod.val_natCast]

private lemma interp_idx_step (l : ℕ) [NeZero l] (n : ℕ) (hl : 2 ^ n ≤ l) (x : ZMod (2 ^ n)) :
    ∃ t : ZMod l, interpIdx l n t = x ∧ interpIdx l n (t + 1) = x + 1 := by
  have hlpos : 0 < l := NeZero.pos l
  have hN : 0 < 2 ^ n := by positivity
  have hstep : ∀ m, (m + 1) * 2 ^ n / l ≤ m * 2 ^ n / l + 1 := fun m => by
    calc (m + 1) * 2 ^ n / l = (m * 2 ^ n + 2 ^ n) / l := by ring_nf
      _ ≤ (m * 2 ^ n + l) / l := Nat.div_le_div_right (by omega)
      _ = m * 2 ^ n / l + 1 := Nat.add_div_right _ hlpos
  have htop : 2 ^ n - 1 ≤ (l - 1) * 2 ^ n / l := by
    rw [Nat.le_div_iff_mul_le hlpos, Nat.sub_mul, Nat.sub_mul, one_mul, one_mul,
      mul_comm (2 ^ n) l]
    exact Nat.sub_le_sub_left hl _
  have hlt : ∀ m, m < l → m * 2 ^ n / l < 2 ^ n := fun m hm => by
    rw [Nat.div_lt_iff_lt_mul hlpos]
    exact Nat.mul_lt_mul_of_pos_right hm hN |>.trans_le (by rw [mul_comm])
  have hidx : ∀ m, m < l → interpIdx l n (m : ZMod l) = ((m * 2 ^ n / l : ℕ) : ZMod (2 ^ n)) :=
    fun m hm => by unfold interpIdx; rw [ZMod.val_cast_of_lt hm]
  have hv := ZMod.val_lt x
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hv) with hlt' | heq
  · have hex : ∃ m, x.val + 1 ≤ m * 2 ^ n / l := ⟨l - 1, by omega⟩
    classical
    set m0 := Nat.find hex with hm0
    have hP : x.val + 1 ≤ m0 * 2 ^ n / l := Nat.find_spec hex
    have hm0l : m0 ≤ l - 1 := Nat.find_min' hex (by omega)
    have hm00 : m0 ≠ 0 := by
      intro h; rw [h] at hP; simp at hP
    have hprev : ¬ x.val + 1 ≤ (m0 - 1) * 2 ^ n / l := Nat.find_min hex (by omega)
    have hs := hstep (m0 - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    have e1 : (m0 - 1) * 2 ^ n / l = x.val := by omega
    have e2 : m0 * 2 ^ n / l = x.val + 1 := by omega
    refine ⟨((m0 - 1 : ℕ) : ZMod l), ?_, ?_⟩
    · rw [hidx _ (by omega), e1, ZMod.natCast_zmod_val]
    · rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), hidx _ (by omega),
        e2, Nat.cast_succ, ZMod.natCast_zmod_val]
  · have e1 : (l - 1) * 2 ^ n / l = x.val := by
      have := hlt (l - 1) (by omega)
      omega
    refine ⟨((l - 1 : ℕ) : ZMod l), ?_, ?_⟩
    · rw [hidx _ (by omega), e1, ZMod.natCast_zmod_val]
    · rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
      have h0 : interpIdx l n 0 = 0 := by unfold interpIdx; simp
      rw [h0]
      have : (x.val + 1 : ℕ) = 2 ^ n := heq
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_succ, Nat.succ_eq_add_one, this,
        ZMod.natCast_self]

private lemma interp_cyc_succ {l : ℕ} [NeZero l] (hl : 2 ≤ l) (t : ZMod l) :
    cyclicDist t (t + 1) = 1 := by
  have h1 : (1 : ZMod l).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hne : (-1 : ZMod l) ≠ 0 := by
    rw [neg_ne_zero]; intro h; rw [h, ZMod.val_zero] at h1; exact absurd h1 (by norm_num)
  have h2 : 1 ≤ (-1 : ZMod l).val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero _).2 hne)
  unfold cyclicDist
  rw [show t - (t + 1) = -1 by ring, show t + 1 - t = 1 by ring, h1]
  omega

private lemma interp_adj {l : ℕ} [NeZero l] {n : ℕ} (hl : 2 ^ n ≤ l) (hn : 1 ≤ n)
    (x : Site (2 ^ n)) (e : Site (2 ^ n)) (he : e = (1, 0) ∨ e = (0, 1)) :
    (interpGrid l n 0).Adj (interp_cell l n x) (interp_cell l n (x + e)) := by
  have hN : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hl2 : 2 ≤ l := hN.trans hl
  have hone : (1 : ZMod (2 ^ n)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    exact absurd this (by norm_num)
  have hne : e ≠ 0 := by
    rcases he with rfl | rfl <;> intro h <;> simp [Prod.ext_iff, hone] at h
  refine ⟨fun h => hne ?_, ?_⟩
  · have := interp_cell_inj l n h
    exact (add_eq_left.1 this.symm)
  obtain ⟨t1, ht1, ht1'⟩ := interp_idx_step l n hl x.1
  obtain ⟨t2, ht2, ht2'⟩ := interp_idx_step l n hl x.2
  rcases he with rfl | rfl
  · refine ⟨(t1, t2), (t1 + 1, t2), ?_, ?_, ?_⟩
    · rw [interp_cell_site]; congr 1; exact Prod.ext ht1 ht2
    · rw [interp_cell_site]; congr 1
      change (interpIdx l n (t1 + 1), interpIdx l n t2) = _
      rw [ht1', ht2]; ext <;> simp
    · unfold torusDist
      rw [interp_cyc_succ hl2]
      simp [cyclicDist]
  · refine ⟨(t1, t2), (t1, t2 + 1), ?_, ?_, ?_⟩
    · rw [interp_cell_site]; congr 1; exact Prod.ext ht1 ht2
    · rw [interp_cell_site]; congr 1
      change (interpIdx l n t1, interpIdx l n (t2 + 1)) = _
      rw [ht1, ht2']; ext <;> simp
    · unfold torusDist
      rw [interp_cyc_succ hl2]
      simp [cyclicDist]

private lemma interp_coarse_le_form_aux (l : ℕ) [NeZero l] (n : ℕ) (hn : 2 ^ n ≤ l)
    (c f : Site l → ℝ) :
    (∑ a, c a * (f a - interpLift l n (interpCoarse l n c f) a) ^ 2) +
      interpGX (interpCoarse l n c f) ≤ (interpGrid l n 0).form c f := by
  classical
  set G := interpGrid l n 0 with hG
  set u := interpCoarse l n c f with hu
  have hu' : ∀ x, u x = G.cellMean c f (interp_cell l n x) := fun x => rfl
  unfold CellGrid.form
  refine add_le_add (le_of_eq ?_) ?_
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [interp_cell_site]
    rfl
  have hbij := interp_cell_bij l n
  set g : Fin G.k₁ × Fin G.k₂ → Fin G.k₁ × Fin G.k₂ → ℝ :=
    fun I I' => if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0 with hg
  have hg0 : ∀ I I', 0 ≤ g I I' := fun I I' => by simp only [hg]; split_ifs <;> positivity
  change interpGX u ≤ ∑ I, ∑ I', g I I'
  rw [← hbij.sum_comp (fun I => ∑ I', g I I')]
  rw [Finset.sum_congr rfl fun x _ => (hbij.sum_comp (g (interp_cell l n x))).symm]
  unfold interpGX
  refine Finset.sum_le_sum fun x _ => ?_
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have h1 : x + (1, 0) = x := by
      have : ((1, 0) : Site (2 ^ 0)) = 0 := Subsingleton.elim (α := ZMod 1 × ZMod 1) _ _
      rw [this, add_zero]
    have h2 : x + (0, 1) = x := by
      have : ((0, 1) : Site (2 ^ 0)) = 0 := Subsingleton.elim (α := ZMod 1 × ZMod 1) _ _
      rw [this, add_zero]
    have e0 : (u (x + (1, 0)) - u x) ^ 2 + (u (x + (0, 1)) - u x) ^ 2 = 0 := by
      rw [h1, h2]; ring
    rw [e0]
    exact Finset.sum_nonneg fun y _ => hg0 _ _
  have hN : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hpos
  have hone : (1 : ZMod (2 ^ n)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    exact absurd this (by norm_num)
  have hne : x + (1, 0) ≠ x + (0, 1) := by
    intro h
    have := congrArg Prod.fst (add_left_cancel h)
    exact hone this
  have e1 : g (interp_cell l n x) (interp_cell l n (x + (1, 0))) = (u (x + (1, 0)) - u x) ^ 2 := by
    simp only [hg]
    rw [ite_eq_left (interp_adj hn hpos x _ (Or.inl rfl)), hu', hu']
    ring
  have e2 : g (interp_cell l n x) (interp_cell l n (x + (0, 1))) = (u (x + (0, 1)) - u x) ^ 2 := by
    simp only [hg]
    rw [ite_eq_left (interp_adj hn hpos x _ (Or.inr rfl)), hu', hu']
    ring
  rw [← e1, ← e2,
    ← Finset.sum_pair (f := fun y => g (interp_cell l n x) (interp_cell l n y)) hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hg0 _ _

private lemma interp_coarse_energy_aux (κm κp mlo mhi bin : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (c : Site l → ℝ) (ℓ : ℝ) (Gin : CellGrid l)
      (E : (Site l → ℝ) → ℝ), 2 ^ n ≤ l → (∀ a, 0 < c a) → 1 ≤ ℓ →
      Gin.Comparable κm κp ℓ → (interpGrid l n 0).Comparable κm κp ℓ →
      (∀ I, mlo ≤ Gin.cellMass c I ∧ Gin.cellMass c I ≤ mhi) →
      (∀ I, mlo ≤ (interpGrid l n 0).cellMass c I ∧ (interpGrid l n 0).cellMass c I ≤ mhi) →
      (∀ g, bin * Gin.form c g ≤ E g) → ∀ f : Site l → ℝ,
        (∑ a, c a * (f a - interpLift l n (interpCoarse l n c f) a) ^ 2) +
          interpGX (interpCoarse l n c f) ≤ C * E f := by
  obtain ⟨C₁, hC₁, hC⟩ := spatial_changeGrid κm κp mlo mhi hκ hm
  refine ⟨C₁ / bin, div_pos hC₁ hb, ?_⟩
  intro l _ n c ℓ Gin E hn hc hℓ hGin hG0 hmin hm0 hE f
  have h1 := interp_coarse_le_form_aux l n hn c f
  have h2 := (hC l c ℓ (interpGrid l n 0) Gin hc hℓ hG0 hGin hm0 hmin f).1
  have h3 := hE f
  have h4 : C₁ * Gin.form c f ≤ C₁ / bin * E f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  linarith

/-! ### The coarse field against the incoming energy -/

/-- First display of §6.2.2: `‖f − u↑‖²_c + G_X(u) ≤ C E(f)` when the level-`0` grid
and an incoming grid are comparable to `ℓ` with cell masses in `[mlo, mhi]` and
`b_in 𝒟_c ≤ E` on the incoming grid. -/
theorem interp_coarse_energy (κm κp mlo mhi bin : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (c : Site l → ℝ) (ℓ : ℝ) (Gin : CellGrid l)
      (E : (Site l → ℝ) → ℝ), 2 ^ n ≤ l → (∀ a, 0 < c a) → 1 ≤ ℓ →
      Gin.Comparable κm κp ℓ → (interpGrid l n 0).Comparable κm κp ℓ →
      (∀ I, mlo ≤ Gin.cellMass c I ∧ Gin.cellMass c I ≤ mhi) →
      (∀ I, mlo ≤ (interpGrid l n 0).cellMass c I ∧ (interpGrid l n 0).cellMass c I ≤ mhi) →
      (∀ g, bin * Gin.form c g ≤ E g) → ∀ f : Site l → ℝ,
        (∑ a, c a * (f a - interpLift l n (interpCoarse l n c f) a) ^ 2) +
          interpGX (interpCoarse l n c f) ≤ C * E f :=
  interp_coarse_energy_aux κm κp mlo mhi bin hκ hm hb

/-! ### Details, maximal gradient and nodal oscillation -/

/-- `∑_x G_u(x)² ≤ 144 G_X(u)` (§6.2.2, from §6.1.1). -/
theorem interp_max_l2 {N : ℕ} [NeZero N] (u : Site N → ℝ) :
    (∑ x, interpMax u x ^ 2) ≤ 144 * interpGX u :=
  interp_max_l2_aux u

/-- Nodal oscillation (§6.2.2): for `v = u_j`, and `v = u_{j+1}` when `j < n`,
`|v(x_{Q+b}) − v(x_Q)| ≤ C⟨b⟩³α_Q` on the level-`j` corners, with an absolute constant. -/
theorem interp_node_osc : ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (u : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) (b : ℤ × ℤ), j ≤ n →
      |interpU n u j (interpCorner n j (interpShift n j k b)) -
          interpU n u j (interpCorner n j k)| ≤ C * interpJap b ^ 3 * interpAlpha n u j k ∧
      (j < n → |interpU n u (j + 1) (interpCorner n j (interpShift n j k b)) -
          interpU n u (j + 1) (interpCorner n j k)| ≤ C * interpJap b ^ 3 * interpAlpha n u j k) :=
  interp_node_osc_aux

/-! ### The epoch bound on a comparable grid -/

/-- Last display of §6.2.2 on a comparable grid: if `G` is comparable to `ℓ` and
`ℓ / θ ≤ 2^j l / 2^n ≤ θ ℓ`, there are cell weights `α ≥ 0` with
`|u_j↑(a) − u_j↑(b)| ≤ α_{I(b)} (1 + ρ_ab)³` and `∑_I α_I² ≤ C G_X(u)`, `C = C(κ₋, κ₊, θ)`. -/
theorem interp_epoch (κm κp θ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hθ : 1 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (n j : ℕ) (u : Site (2 ^ n) → ℝ) (ℓ : ℝ)
      (G : CellGrid l), 2 ^ n ≤ l → j ≤ n → 1 ≤ ℓ → G.Comparable κm κp ℓ →
      (l : ℝ) / 2 ^ n * 2 ^ j ≤ θ * ℓ → ℓ ≤ θ * ((l : ℝ) / 2 ^ n * 2 ^ j) →
      ∃ α : Fin G.k₁ × Fin G.k₂ → ℝ, (∀ I, 0 ≤ α I) ∧
        (∀ a b, |interpLift l n (interpU n u j) a - interpLift l n (interpU n u j) b| ≤
          α (G.cell b) * (1 + SpatialData.rho ℓ a b) ^ 3) ∧
        (∑ I, α I ^ 2) ≤ C * interpGX u :=
  interp_epoch_aux κm κp θ hκ hθ

/-! ### Hats, interpolants and the lift -/

/-- Hats are nonnegative. -/
theorem interp_hat_nonneg (n j : ℕ) (k : Site (2 ^ (n - j))) (x : Site (2 ^ n)) :
    0 ≤ interpHat n j k x :=
  interp_hat_nonneg_aux n j k x

/-- Hats are at most one. -/
theorem interp_hat_le_one (n j : ℕ) (k : Site (2 ^ (n - j))) (x : Site (2 ^ n)) :
    interpHat n j k x ≤ 1 :=
  interp_hat_le_one_aux n j k x

/-- The level-`j` hats sum to one. -/
theorem interp_hat_sum (n j : ℕ) (x : Site (2 ^ n)) :
    (∑ k : Site (2 ^ (n - j)), interpHat n j k x) = 1 :=
  interp_hat_sum_aux n j x

/-- A hat vanishes unless both cyclic coordinate distances to its corner are below `2^j`. -/
theorem interp_hat_support (n j : ℕ) (hj : j ≤ n) (k : Site (2 ^ (n - j)))
    (x : Site (2 ^ n)) (hx : interpHat n j k x ≠ 0) :
    cyclicDist x.1 (interpCorner n j k).1 < 2 ^ j ∧ cyclicDist x.2 (interpCorner n j k).2 < 2 ^ j :=
  interp_hat_support_aux n j hj k x hx

/-- Hats are `2 / 2^j`-Lipschitz in the torus distance. -/
theorem interp_hat_lipschitz (n j : ℕ) (hj : j ≤ n) (k : Site (2 ^ (n - j)))
    (x y : Site (2 ^ n)) :
    |interpHat n j k x - interpHat n j k y| ≤ 2 * (torusDist x y : ℝ) / 2 ^ j :=
  interp_hat_lipschitz_aux n j hj k x y

/-- The interpolant takes the nodal averages at the corners: `u_j(x_Q)` is the nodal value. -/
theorem interp_node_eq (n j : ℕ) (hj : j ≤ n) (u : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) :
    interpU n u j (interpCorner n j k) = interpNode u j (interpCorner n j k) :=
  interp_node_eq_aux n j hj u k

/-- Nestedness (§6.2.2): `u_{j+1}` expands exactly on the level-`j` hats. -/
theorem interp_nested (n j : ℕ) (hj : j < n) (u : Site (2 ^ n) → ℝ) (x : Site (2 ^ n)) :
    interpU n u (j + 1) x =
      ∑ k : Site (2 ^ (n - j)), interpU n u (j + 1) (interpCorner n j k) * interpHat n j k x :=
  interp_nested_aux n j hj u x

/-- `u_0 = u` on `X`. -/
theorem interp_zero (n : ℕ) (u : Site (2 ^ n) → ℝ) (x : Site (2 ^ n)) :
    interpU n u 0 x = u x :=
  interp_zero_aux n u x

/-- `u_n` is constant. -/
theorem interp_top (n : ℕ) (u : Site (2 ^ n) → ℝ) (x y : Site (2 ^ n)) :
    interpU n u n x = interpU n u n y :=
  interp_top_aux n u x y

/-- Weighted hat expansions: `∑_a c(a) |∑_Q β_Q φ_Q(x(a))|² ≤ M ∑_Q β_Q²` when the lifted
support of every hat has `c`-mass at most `M`. -/
theorem interp_hat_l2 (l : ℕ) [NeZero l] (n j : ℕ) (c : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) (β : Site (2 ^ (n - j)) → ℝ) (M : ℝ)
    (hM : ∀ k, (∑ a, if interpHat n j k (interpSite l n a) ≠ 0 then c a else 0) ≤ M) :
    (∑ a, c a * (∑ k, β k * interpHat n j k (interpSite l n a)) ^ 2) ≤ M * ∑ k, β k ^ 2 :=
  interp_hat_l2_aux l n j c hc β M hM

/-- Lift distance: `dist_X(x(a), x(b)) ≤ 2^n dist(a, b) / l + 1`. -/
theorem interp_lift_dist (l : ℕ) [NeZero l] (n : ℕ) (a b : Site l) :
    (torusDist (interpSite l n a) (interpSite l n b) : ℝ) ≤
      (torusDist a b : ℝ) * 2 ^ n / l + 1 :=
  interp_lift_dist_aux l n a b

/-! ### Dyadic scales and epochs -/

/-- There is exactly one `n` with `ℓ ≤ l / 2^n < 2ℓ` (§6.2.2). -/
theorem interp_scale_unique (l : ℕ) (ℓ : ℝ) (h1 : 1 ≤ ℓ) (hl : ℓ ≤ l) :
    ∃! n : ℕ, ℓ ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * ℓ :=
  interp_scale_unique_aux l ℓ h1 hl

/-- Epoch `m` (§6.2.2): for `s ∈ [i + 2m log 2, i + 2(m + 1) log 2)` with
`ℓ_s ≤ l`, `m ≤ n` and `2^m l / 2^n / 2 < ℓ_s < 2 · 2^m l / 2^n`. -/
theorem interp_epoch_scale (𝔪 i s : ℝ) (l n m : ℕ) (h𝔪 : 0 < 𝔪)
    (hn : ellAt 𝔪 i ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * ellAt 𝔪 i)
    (hs : i + 2 * m * Real.log 2 ≤ s ∧ s < i + 2 * (m + 1) * Real.log 2)
    (hsl : ellAt 𝔪 s ≤ l) :
    m ≤ n ∧ (l : ℝ) / 2 ^ n * 2 ^ m / 2 < ellAt 𝔪 s ∧
      ellAt 𝔪 s < 2 * ((l : ℝ) / 2 ^ n * 2 ^ m) :=
  interp_epoch_scale_aux 𝔪 i s l n m h𝔪 hn hs hsl

/-- In epoch `m` with `ℓ_i ≥ 2` the lifted level-`m` grid is comparable to `ℓ_s` with
`κ₋ = 1/4`, `κ₊ = 4` (§6.2.2). -/
theorem interp_grid_comparable (𝔪 i s : ℝ) (l n m : ℕ) [NeZero l] (h2 : 2 ≤ ellAt 𝔪 i)
    (hn : ellAt 𝔪 i ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * ellAt 𝔪 i)
    (hs : i + 2 * m * Real.log 2 ≤ s ∧ s < i + 2 * (m + 1) * Real.log 2)
    (hsl : ellAt 𝔪 s ≤ l) :
    (interpGrid l n m).Comparable (1 / 4) 4 (ellAt 𝔪 s) :=
  interp_grid_comparable_aux 𝔪 i s l n m h2 hn hs hsl

end Anderson2D.Spatial
