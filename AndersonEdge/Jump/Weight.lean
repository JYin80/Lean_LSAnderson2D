module

public import AndersonEdge.MainDefs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The weighted maximum norm of kernels

§35.2 [sub:compress-3] and §35.3 [sub:compress-4]: the weight `w_m`, the norm `‖·‖_(m)`, the sums
`J_m`, and the product rule (35.9) [eq:I10].
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

variable {l : ℕ}

/-- The weight `w_m(x, y) = (1 + ρ(x, y))^{−m}`, `ρ` the distance in units of `ℓ`, §35.2
[sub:compress-3]. -/
def jumpW (ℓ : ℝ) (m : ℕ) (x y : Site l) : ℝ := ((1 + (torusDist x y : ℝ) / ℓ) ^ m)⁻¹

/-- `‖K‖_(m) ≤ t`, §35.2 [sub:compress-3]. -/
def WBound (ℓ : ℝ) (m : ℕ) (K : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ x y, ‖K x y‖ ≤ t * jumpW ℓ m x y

/-- `J_m(ζ) ≤ t` for a nonnegative density `ζ`, §35.3 [sub:compress-4]. -/
def WMass [NeZero l] (ℓ : ℝ) (m : ℕ) (ζ : Site l → ℝ) (t : ℝ) : Prop :=
  ∀ x, ∑ z, jumpW ℓ m x z * ζ z ≤ t

/-! ### The distance on the torus, for every side -/

/-- The periodic distance is at most the absolute value of any integer representative. -/
private theorem weight_cyclicDist_le {u v : ZMod l} {a : ℤ} (h : u - v = a) :
    cyclicDist u v ≤ a.natAbs := by
  unfold cyclicDist
  rcases le_or_gt 0 a with ha | ha
  · have h1 : u - v = (a.natAbs : ZMod l) := by
      rw [h, ← Int.cast_natCast (R := ZMod l) a.natAbs, Int.natAbs_of_nonneg ha]
    refine (min_le_left _ _).trans ?_
    rw [h1, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · have h1 : v - u = (a.natAbs : ZMod l) := by
      rw [← neg_sub, h, ← Int.cast_natCast (R := ZMod l) a.natAbs,
        Int.ofNat_natAbs_of_nonpos ha.le, Int.cast_neg]
    refine (min_le_right _ _).trans ?_
    rw [h1, ZMod.val_natCast]
    exact Nat.mod_le _ _

private theorem weight_int_natAbs (u v : ℤ) :
    (u - v).natAbs = min (u - v).natAbs (v - u).natAbs := by omega

/-- The periodic distance is attained by an integer representative. -/
private theorem weight_cyclicDist_rep (u v : ZMod l) :
    ∃ a : ℤ, u - v = a ∧ a.natAbs = cyclicDist u v := by
  obtain _ | n := l
  · exact ⟨(u - v : ℤ), (Int.cast_id).symm, weight_int_natAbs u v⟩
  · rcases min_choice (u - v).val (v - u).val with h | h
    · refine ⟨((u - v).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · unfold cyclicDist
        rw [h, Int.natAbs_natCast]
    · refine ⟨-((v - u).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub]
      · unfold cyclicDist
        rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private theorem weight_cyclicDist_comm (u v : ZMod l) : cyclicDist u v = cyclicDist v u :=
  min_comm _ _

private theorem weight_cyclicDist_triangle (u v w : ZMod l) :
    cyclicDist u w ≤ cyclicDist u v + cyclicDist v w := by
  obtain ⟨a, ha, ha'⟩ := weight_cyclicDist_rep u v
  obtain ⟨b, hb, hb'⟩ := weight_cyclicDist_rep v w
  have h : u - w = ((a + b : ℤ) : ZMod l) := by
    rw [Int.cast_add, ← ha, ← hb, sub_add_sub_cancel]
  refine (weight_cyclicDist_le h).trans ?_
  rw [← ha', ← hb']
  exact Int.natAbs_add_le a b

private theorem weight_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist
  rw [weight_cyclicDist_comm x.1, weight_cyclicDist_comm x.2]

private theorem weight_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  unfold torusDist
  refine max_le ?_ ?_
  · exact (weight_cyclicDist_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (weight_cyclicDist_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The triangle inequality in units of `ℓ`. -/
private theorem weight_rho_triangle {ℓ : ℝ} (hℓ : 0 < ℓ) (x y z : Site l) :
    (torusDist x z : ℝ) / ℓ ≤ (torusDist x y : ℝ) / ℓ + (torusDist y z : ℝ) / ℓ := by
  rw [← add_div]
  gcongr
  exact_mod_cast weight_torusDist_triangle x y z

private theorem weight_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) : 0 < jumpW ℓ m x y := by
  unfold jumpW
  positivity

private theorem weight_le_one {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) :
    jumpW ℓ m x y ≤ 1 := by
  unfold jumpW
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  have : 0 ≤ (torusDist x y : ℝ) / ℓ := by positivity
  linarith

/-! ### The product and shift rules -/

/-- The inequality behind (35.9) [eq:I10]:
`w_m(x, z)w_m(z, y) ≤ 2^m w_m(x, y)(w_m(x, z) + w_m(z, y))`. -/
theorem jumpW_mul {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y z : Site l) :
    jumpW ℓ m x z * jumpW ℓ m z y ≤
      2 ^ m * jumpW ℓ m x y * (jumpW ℓ m x z + jumpW ℓ m z y) := by
  have h := weight_rho_triangle hℓ x z y
  have ha : 0 ≤ (torusDist x z : ℝ) / ℓ := by positivity
  have hb : 0 ≤ (torusDist z y : ℝ) / ℓ := by positivity
  have hc : 0 ≤ (torusDist x y : ℝ) / ℓ := by positivity
  have h0 := weight_pos hℓ m x z
  have h1 := weight_pos hℓ m z y
  have h2 := weight_pos hℓ m x y
  have key : ∀ b : ℝ, 0 ≤ b → 1 + (torusDist x y : ℝ) / ℓ ≤ 2 * (1 + b) →
      ((1 + b) ^ m)⁻¹ ≤ 2 ^ m * jumpW ℓ m x y := by
    intro b hb0 hcb
    have h3 : (1 + (torusDist x y : ℝ) / ℓ) ^ m ≤ 2 ^ m * (1 + b) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hcb m
    unfold jumpW
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h3
  rcases le_total ((torusDist x z : ℝ) / ℓ) ((torusDist z y : ℝ) / ℓ) with hab | hab
  · have h4 : jumpW ℓ m z y ≤ 2 ^ m * jumpW ℓ m x y := key _ hb (by linarith)
    calc jumpW ℓ m x z * jumpW ℓ m z y
        ≤ jumpW ℓ m x z * (2 ^ m * jumpW ℓ m x y) := mul_le_mul_of_nonneg_left h4 h0.le
      _ = 2 ^ m * jumpW ℓ m x y * jumpW ℓ m x z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h4 : jumpW ℓ m x z ≤ 2 ^ m * jumpW ℓ m x y := key _ ha (by linarith)
    calc jumpW ℓ m x z * jumpW ℓ m z y
        ≤ 2 ^ m * jumpW ℓ m x y * jumpW ℓ m z y := mul_le_mul_of_nonneg_right h4 h1.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The weight after a shift of one site by at most `θℓ`, §35.3 [sub:compress-4]. -/
theorem jumpW_shift {ℓ θ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) {x z z' : Site l}
    (hz : (torusDist z z' : ℝ) ≤ θ * ℓ) : jumpW ℓ m x z' ≤ (1 + θ) ^ m * jumpW ℓ m x z := by
  have h1 : (torusDist z' z : ℝ) / ℓ ≤ θ := by
    rw [weight_torusDist_comm, div_le_iff₀ hℓ]
    exact hz
  have hθ : 0 ≤ θ := le_trans (by positivity) h1
  have h2 := weight_rho_triangle hℓ x z' z
  have ha : 0 ≤ (torusDist x z : ℝ) / ℓ := by positivity
  have hb : 0 ≤ (torusDist x z' : ℝ) / ℓ := by positivity
  have h3 : 1 + (torusDist x z : ℝ) / ℓ ≤ (1 + θ) * (1 + (torusDist x z' : ℝ) / ℓ) := by
    nlinarith [mul_nonneg hθ hb]
  have h4 := pow_le_pow_left₀ (by positivity) h3 m
  rw [mul_pow] at h4
  unfold jumpW
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h4

/-- (35.9) [eq:I10]: `‖X diag(a) Y‖_(m) ≤ 2^{m+1}J_m(|a|)‖X‖_(m)‖Y‖_(m)`. -/
theorem wBound_mul [NeZero l] {ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℕ} {X Y : Matrix (Site l) (Site l) ℂ}
    {a : Site l → ℂ} {s t J : ℝ} (hX : WBound ℓ m X s) (hY : WBound ℓ m Y t)
    (ha : WMass ℓ m (fun z => ‖a z‖) J) :
    WBound ℓ m (X * diagonal a * Y) (2 ^ (m + 1) * J * s * t) := by
  have w0 : ∀ x y : Site l, 0 < jumpW ℓ m x y := fun x y => weight_pos hℓ m x y
  have hsym : ∀ x y : Site l, jumpW ℓ m x y = jumpW ℓ m y x := fun x y => by
    unfold jumpW
    rw [weight_torusDist_comm]
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hX 0 0)) (w0 0 0)
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hY 0 0)) (w0 0 0)
  intro x y
  have e : (X * diagonal a * Y) x y = ∑ z, X x z * a z * Y z y := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [Matrix.mul_diagonal]
  rw [e]
  calc ‖∑ z, X x z * a z * Y z y‖ ≤ ∑ z, s * t * (2 ^ m * jumpW ℓ m x y *
        (jumpW ℓ m x z * ‖a z‖ + jumpW ℓ m y z * ‖a z‖)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul, norm_mul]
        calc ‖X x z‖ * ‖a z‖ * ‖Y z y‖ ≤
              (s * jumpW ℓ m x z) * ‖a z‖ * (t * jumpW ℓ m z y) := by
              gcongr
              · exact mul_nonneg (mul_nonneg hs (w0 _ _).le) (norm_nonneg _)
              · exact hX x z
              · exact hY z y
          _ = s * t * (jumpW ℓ m x z * jumpW ℓ m z y * ‖a z‖) := by ring
          _ ≤ s * t * (2 ^ m * jumpW ℓ m x y * (jumpW ℓ m x z + jumpW ℓ m z y) * ‖a z‖) := by
              have := jumpW_mul hℓ m x y z
              gcongr
          _ = _ := by rw [hsym z y]; ring
    _ = s * t * (2 ^ m * jumpW ℓ m x y * ((∑ z, jumpW ℓ m x z * ‖a z‖) +
          (∑ z, jumpW ℓ m y z * ‖a z‖))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ s * t * (2 ^ m * jumpW ℓ m x y * (J + J)) := by
        have := w0 x y
        gcongr
        · exact ha x
        · exact ha y
    _ = _ := by rw [pow_succ]; ring

/-! ### The sums `J_m` -/

/-- An interval of radius `K` is covered by `J` intervals of radius `k` around `x + c_j`. -/
private theorem weight_cyclic_cover {x z : ZMod l} {k J K : ℕ} (hK : cyclicDist x z ≤ K)
    (hJ : 2 * K + 1 ≤ J * (2 * k + 1)) :
    ∃ j < J,
      cyclicDist (x + ((((j * (2 * k + 1) : ℕ) : ℤ) + k - K : ℤ) : ZMod l)) z ≤ k := by
  obtain ⟨a, ha, ha'⟩ := weight_cyclicDist_rep z x
  rw [weight_cyclicDist_comm] at ha'
  have haK : a.natAbs ≤ K := ha' ▸ hK
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = a + K := ⟨(a + K).toNat, by omega⟩
  refine ⟨n / (2 * k + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega), ?_⟩
  have h1 := Nat.div_add_mod n (2 * k + 1)
  have h2 := Nat.mod_lt n (show 0 < 2 * k + 1 by omega)
  rw [mul_comm] at h1
  refine (weight_cyclicDist_le
    (a := (((n / (2 * k + 1) * (2 * k + 1) : ℕ) : ℤ) + k - K) - a) ?_).trans (by omega)
  rw [Int.cast_sub _ a, ← ha]
  ring

/-- The sites within `ℓ` of a site number at most `9ℓ²`. -/
private theorem weight_ball_card [NeZero l] {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : Site l) :
    ((Finset.univ.filter fun z : Site l => (torusDist x z : ℝ) ≤ ℓ).card : ℝ) ≤ 9 * ℓ ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊ℓ⌋₊ := ⟨_, rfl⟩
  have hkℓ : (k : ℝ) ≤ ℓ := hk ▸ Nat.floor_le (by linarith)
  have hsub : (Finset.univ.filter fun z : Site l => (torusDist x z : ℝ) ≤ ℓ) ⊆
      (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).image
        (fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l))) := by
    intro z hz
    have hz' : torusDist x z ≤ k := hk ▸ Nat.le_floor (Finset.mem_filter.1 hz).2
    unfold torusDist at hz'
    obtain ⟨a, ha, ha'⟩ := weight_cyclicDist_rep z.1 x.1
    obtain ⟨b, hb, hb'⟩ := weight_cyclicDist_rep z.2 x.2
    rw [weight_cyclicDist_comm] at ha' hb'
    have h1 : a.natAbs ≤ k := ha' ▸ le_of_max_le_left hz'
    have h2 : b.natAbs ≤ k := hb' ▸ le_of_max_le_right hz'
    refine Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 (by omega), Finset.mem_Icc.2 (by omega)⟩, Prod.ext ?_ ?_⟩
    · rw [← ha]
      exact add_sub_cancel x.1 z.1
    · rw [← hb]
      exact add_sub_cancel x.2 z.2
  have hc : (Finset.univ.filter fun z : Site l => (torusDist x z : ℝ) ≤ ℓ).card ≤
      (2 * k + 1) ^ 2 := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
    rw [Finset.card_product, Int.card_Icc, sq,
      show ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 by omega]
  calc _ ≤ (((2 * k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (2 * (k : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ (3 * ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 9 * ℓ ^ 2 := by ring

/-- The mass on the ball of radius `2^(n+1)ℓ`, from the mass on the balls of radius `ℓ`. -/
private theorem weight_dyadic_ball [NeZero l] {ℓ A : ℝ} (hℓ : 1 ≤ ℓ) {ζ : Site l → ℝ}
    (hζ : ∀ z, 0 ≤ ζ z) (hA : ∀ x, ∑ z with (torusDist x z : ℝ) ≤ ℓ, ζ z ≤ A) (x : Site l)
    (n : ℕ) : ∑ z with (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ, ζ z ≤ 16 * 4 ^ n * A := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊ℓ⌋₊ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊2 ^ (n + 1) * ℓ⌋₊ := ⟨_, rfl⟩
  have hkℓ : (k : ℝ) ≤ ℓ := hk ▸ Nat.floor_le (by linarith)
  have hℓk : ℓ < k + 1 := hk ▸ Nat.lt_floor_add_one ℓ
  have hk1 : 1 ≤ k := hk ▸ Nat.le_floor (by exact_mod_cast hℓ)
  have hKR : (K : ℝ) ≤ 2 ^ (n + 1) * ℓ := hK ▸ Nat.floor_le (by positivity)
  have hKk : K < 2 ^ (n + 2) * k := by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h2 : (K : ℝ) < 2 ^ (n + 2) * k :=
      calc (K : ℝ) ≤ 2 ^ (n + 1) * ℓ := hKR
        _ < 2 ^ (n + 1) * (2 * k) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 2 ^ (n + 2) * k := by rw [pow_succ 2 (n + 1)]; ring
    exact_mod_cast h2
  have hJ : 2 * K + 1 ≤ 2 ^ (n + 2) * (2 * k + 1) := by
    have h1 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 2) * (2 * k + 1) = 2 * (2 ^ (n + 2) * k) + 2 ^ (n + 2) := by ring
    omega
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ, c = fun j => ((j * (2 * k + 1) : ℕ) : ℤ) + k - K := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ),
      P = Finset.range (2 ^ (n + 2)) ×ˢ Finset.range (2 ^ (n + 2)) := ⟨_, rfl⟩
  have hpt : ∀ z : Site l, (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ → ζ z ≤ ∑ p ∈ P,
      if (torusDist (x.1 + (c p.1 : ZMod l), x.2 + (c p.2 : ZMod l)) z : ℝ) ≤ ℓ
      then ζ z else 0 := by
    intro z hz
    have hz' : torusDist x z ≤ K := hK ▸ Nat.le_floor hz
    unfold torusDist at hz'
    obtain ⟨i, hi, hi'⟩ := weight_cyclic_cover (le_of_max_le_left hz') hJ
    obtain ⟨j, hj, hj'⟩ := weight_cyclic_cover (le_of_max_le_right hz') hJ
    have hd : torusDist (x.1 + (c i : ZMod l), x.2 + (c j : ZMod l)) z ≤ k := by
      rw [hc]
      exact max_le hi' hj'
    have hd' : (torusDist (x.1 + (c i : ZMod l), x.2 + (c j : ZMod l)) z : ℝ) ≤ ℓ :=
      le_trans (by exact_mod_cast hd) hkℓ
    have hmem : (i, j) ∈ P := by
      rw [hP]
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩
    refine le_trans ?_ (Finset.single_le_sum (fun p _ => ?_) hmem)
    · exact (ite_eq_left hd').ge
    · split_ifs
      exacts [hζ z, le_rfl]
  have hcard : (P.card : ℝ) = 16 * 4 ^ n := by
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [hP, Finset.card_product, Finset.card_range, h4]
    push_cast
    ring
  calc ∑ z with (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ, ζ z
      ≤ ∑ z with (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ, ∑ p ∈ P,
          (if (torusDist (x.1 + (c p.1 : ZMod l), x.2 + (c p.2 : ZMod l)) z : ℝ) ≤ ℓ
          then ζ z else 0) :=
        Finset.sum_le_sum fun z hz => hpt z (Finset.mem_filter.1 hz).2
    _ ≤ ∑ z, ∑ p ∈ P,
          (if (torusDist (x.1 + (c p.1 : ZMod l), x.2 + (c p.2 : ZMod l)) z : ℝ) ≤ ℓ
          then ζ z else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ =>
          Finset.sum_nonneg fun p _ => by
            split_ifs
            exacts [hζ z, le_rfl]
    _ = ∑ p ∈ P, ∑ z with
          (torusDist (x.1 + (c p.1 : ZMod l), x.2 + (c p.2 : ZMod l)) z : ℝ) ≤ ℓ, ζ z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _p ∈ P, A := Finset.sum_le_sum fun p _ => hA _
    _ = 16 * 4 ^ n * A := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- `J_m` of a density with mass at most `A` on every ball of radius `ℓ`, by dyadic shells, §35.3
[sub:compress-4]. -/
theorem wMass_of_balls (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (ℓ A : ℝ)
    (ζ : Site l → ℝ), 1 ≤ ℓ → (∀ z, 0 ≤ ζ z) →
    (∀ x, ∑ z with (torusDist x z : ℝ) ≤ ℓ, ζ z ≤ A) → WMass ℓ m ζ (C * A) := by
  refine ⟨33, by norm_num, ?_⟩
  intro l _ ℓ A ζ hℓ hζ hA x
  have hℓ0 : 0 < ℓ := by linarith
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun z _ => hζ z).trans (hA x)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Finset.univ.sup fun z : Site l => torusDist x z := ⟨_, rfl⟩
  have hite : ∀ (p : Prop) [Decidable p] (z : Site l), (0 : ℝ) ≤ if p then ζ z else 0 := by
    intro p _ z
    split_ifs
    exacts [hζ z, le_rfl]
  have hpt : ∀ z : Site l, jumpW ℓ m x z * ζ z ≤
      (if (torusDist x z : ℝ) ≤ ℓ then ζ z else 0) +
        ∑ n ∈ Finset.range N, (2 ^ (m * n))⁻¹ *
          (if (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ then ζ z else 0) := by
    intro z
    have hsum : 0 ≤ ∑ n ∈ Finset.range N, ((2 : ℝ) ^ (m * n))⁻¹ *
        (if (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ then ζ z else 0) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (hite _ z)
    by_cases h : (torusDist x z : ℝ) ≤ ℓ
    · have h1 := mul_le_mul_of_nonneg_right (weight_le_one hℓ0 m x z) (hζ z)
      rw [ite_eq_left h]
      linarith
    · rw [ite_eq_right h, zero_add]
      have h1 : 1 ≤ (torusDist x z : ℝ) / ℓ := by
        rw [le_div_iff₀ hℓ0]
        linarith [not_le.1 h]
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (one_lt_two (α := ℝ))
      have hnN : n < N := by
        have h2 : (torusDist x z : ℝ) / ℓ ≤ (torusDist x z : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hℓ
        have h3 : 2 ^ n ≤ torusDist x z := by exact_mod_cast hn1.trans h2
        have h4 : torusDist x z ≤ N :=
          hN ▸ Finset.le_sup (f := fun z : Site l => torusDist x z) (Finset.mem_univ z)
        exact Nat.lt_two_pow_self.trans_le (h3.trans h4)
      have hR : (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ := ((div_lt_iff₀ hℓ0).1 hn2).le
      have hw : jumpW ℓ m x z ≤ (2 ^ (m * n))⁻¹ := by
        unfold jumpW
        refine inv_anti₀ (by positivity) ?_
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) m
      refine le_trans ?_ (Finset.single_le_sum
        (fun i _ => mul_nonneg (by positivity) (hite _ z)) (Finset.mem_range.2 hnN))
      rw [ite_eq_left hR]
      exact mul_le_mul_of_nonneg_right hw (hζ z)
  have hterm : ∀ n : ℕ, ((2 : ℝ) ^ (m * n))⁻¹ *
      (∑ z with (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ, ζ z) ≤ 16 * A * (1 / 2) ^ n := by
    intro n
    have h1 : ((2 : ℝ) ^ (m * n))⁻¹ * 4 ^ n ≤ (1 / 2) ^ n := by
      have h2 : (2 : ℝ) ^ (3 * n) ≤ 2 ^ (m * n) :=
        pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right n hm)
      have h3 : (4 : ℝ) ^ n * 2 ^ n = 2 ^ (3 * n) := by
        rw [← mul_pow, pow_mul]
        norm_num
      rw [one_div, inv_pow, inv_mul_eq_div, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, h3]
      exact h2
    calc ((2 : ℝ) ^ (m * n))⁻¹ * (∑ z with (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ, ζ z)
        ≤ (2 ^ (m * n))⁻¹ * (16 * 4 ^ n * A) :=
          mul_le_mul_of_nonneg_left (weight_dyadic_ball hℓ hζ hA x n) (by positivity)
      _ = 16 * A * ((2 ^ (m * n))⁻¹ * 4 ^ n) := by ring
      _ ≤ 16 * A * (1 / 2) ^ n := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ∑ z, jumpW ℓ m x z * ζ z
      ≤ ∑ z, ((if (torusDist x z : ℝ) ≤ ℓ then ζ z else 0) +
          ∑ n ∈ Finset.range N, (2 ^ (m * n))⁻¹ *
            (if (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ then ζ z else 0)) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = (∑ z with (torusDist x z : ℝ) ≤ ℓ, ζ z) +
          ∑ n ∈ Finset.range N, (2 ^ (m * n))⁻¹ *
            (∑ z with (torusDist x z : ℝ) ≤ 2 ^ (n + 1) * ℓ, ζ z) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp only [Finset.sum_filter, Finset.mul_sum]
    _ ≤ A + ∑ n ∈ Finset.range N, 16 * A * (1 / 2) ^ n :=
        add_le_add (hA x) (Finset.sum_le_sum fun n _ => hterm n)
    _ ≤ A + 16 * A * 2 := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_geometric_two_le N
    _ = 33 * A := by ring

/-- `J_m` of the density one is `O(ℓ²)`, §35.3 [sub:compress-4]; with `βℓ² = u` this is the bound
for the constant density `β`. -/
theorem wMass_one (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (ℓ : ℝ), 1 ≤ ℓ →
    WMass (l := l) ℓ m (fun _ => 1) (C * ℓ ^ 2) := by
  obtain ⟨C, hC, H⟩ := wMass_of_balls m hm
  refine ⟨C * 9, by linarith, fun l _ ℓ hℓ => ?_⟩
  rw [mul_assoc]
  refine H l ℓ (9 * ℓ ^ 2) _ hℓ (fun _ => zero_le_one) fun x => ?_
  rw [Finset.sum_const, nsmul_one]
  exact weight_ball_card hℓ x

end AndersonEdge
