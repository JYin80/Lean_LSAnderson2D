module

public import AndersonEdge.Jump.Weight
public import AndersonEdge.Response.Objects
public import Anderson2D.Flow.Entrance

/-!
# The incoming entries

(35.7) [eq:I8], §35.2 [sub:compress-3]: the weighted bound of the kernel through order `2m` from the
sources (34.2) [eq:restr] at pairs of sites and the bound of the entries, with no factor `e^{Ci}`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-- On one cyclic factor of side `l`, the cosine or the sine of the angle `2πa/l`, in units of the
radius `l/(2π)`, separates two points by at least a quarter of their periodic distance. -/
private lemma incoming_coord {l : ℕ} [NeZero l] (a b : ZMod l) :
    (cyclicDist a b : ℝ) / 4 ≤ |(l : ℝ) / (2 * Real.pi * 1) *
        Real.cos (2 * Real.pi * (a.val : ℝ) / l) - (l : ℝ) / (2 * Real.pi * 1) *
        Real.cos (2 * Real.pi * (b.val : ℝ) / l)| ∨
      (cyclicDist a b : ℝ) / 4 ≤ |(l : ℝ) / (2 * Real.pi * 1) *
        Real.sin (2 * Real.pi * (a.val : ℝ) / l) - (l : ℝ) / (2 * Real.pi * 1) *
        Real.sin (2 * Real.pi * (b.val : ℝ) / l)| := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_neZero l)
  have hπ := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (a - b).valMinAbs := ⟨_, rfl⟩
  have hk : cyclicDist a b = c.natAbs := by
    unfold cyclicDist
    rw [hc, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have hk2 : 2 * cyclicDist a b ≤ l := by
    have := ZMod.natAbs_valMinAbs_le (a - b)
    rw [hk, hc]
    omega
  obtain ⟨j, hj⟩ : (l : ℤ) ∣ (a.val : ℤ) - b.val - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hc, ZMod.coe_valMinAbs, sub_self]
  have hj' : (a.val : ℝ) - b.val = c + l * j := by
    have : (a.val : ℤ) - b.val = c + l * j := by omega
    exact_mod_cast this
  obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = (cyclicDist a b : ℝ) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hkd]; positivity
  have hkl : 2 * k ≤ l := by rw [hkd]; exact_mod_cast hk2
  have hsin : 2 * k / l ≤ Real.sin (Real.pi * k / l) := by
    have h1 : Real.pi * k / l ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hl]
      nlinarith
    have h2 := Real.mul_le_sin (x := Real.pi * k / l) (by positivity) h1
    have h3 : 2 / Real.pi * (Real.pi * k / l) = 2 * k / l := by field_simp
    rwa [h3] at h2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * Real.pi * (a.val : ℝ) / l := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.pi * (b.val : ℝ) / l := ⟨_, rfl⟩
  have hchord : (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 =
      4 * Real.sin ((s - t) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' ((s - t) / 2)
    rw [mul_div_cancel₀ (s - t) two_ne_zero, Real.cos_sub] at h1
    linear_combination Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq t - 2 * h1 -
      2 * Real.sin_sq_add_cos_sq ((s - t) / 2)
  have hhalf : Real.sin ((s - t) / 2) ^ 2 = Real.sin (Real.pi * k / l) ^ 2 := by
    have h1 : (s - t) / 2 = Real.pi * c / l + j * Real.pi := by
      have h2 : (s - t) / 2 = Real.pi * ((a.val : ℝ) - b.val) / l := by
        rw [hs, ht]; ring
      rw [h2, hj']
      field_simp
    have h3 : Real.sin (Real.pi * c / l) ^ 2 = Real.sin (Real.pi * k / l) ^ 2 := by
      have h4 : k = (c.natAbs : ℝ) := by rw [hkd, hk]
      rcases Int.natAbs_eq c with h | h
      · have h5 : (c : ℝ) = k := by
          rw [h4, ← Int.cast_natCast (R := ℝ), ← h]
        rw [h5]
      · have h5 : (c : ℝ) = -k := by
          rw [h4, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, ← h]
        rw [h5, mul_neg, neg_div, Real.sin_neg, neg_sq]
    rw [h1, Real.sin_add_int_mul_pi, mul_pow, ← h3]
    have h6 : (((-1 : ℝ) ^ j)) ^ 2 = 1 := by
      rcases Int.even_or_odd j with h | h
      · rw [h.neg_one_zpow, one_pow]
      · rw [h.neg_one_zpow, neg_one_sq]
    rw [h6, one_mul]
  have hsum : 4 * (2 * k / l) ^ 2 ≤
      (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 := by
    rw [hchord, hhalf]
    have h0 : 0 ≤ 2 * k / l := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hsin 2) (by norm_num)
  have key : ∀ p q : ℝ, (2 * k / l) ^ 2 ≤ (p - q) ^ 2 →
      k / 4 ≤ |(l : ℝ) / (2 * Real.pi * 1) * p - (l : ℝ) / (2 * Real.pi * 1) * q| := by
    intro p q h
    have h1 : 2 * k / l ≤ |p - q| := by
      have h2 := sq_le_sq.1 h
      rwa [abs_of_nonneg (show 0 ≤ 2 * k / l by positivity)] at h2
    have hr : 0 ≤ (l : ℝ) / (2 * Real.pi * 1) := by positivity
    rw [← mul_sub, abs_mul, abs_of_nonneg hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hr)
    have h3 : (l : ℝ) / (2 * Real.pi * 1) * (2 * k / l) = k / Real.pi := by field_simp
    rw [h3]
    exact div_le_div_of_nonneg_left hk0 hπ Real.pi_le_four
  rw [← hkd, ← hs, ← ht]
  rcases le_total ((2 * k / l) ^ 2) ((Real.cos s - Real.cos t) ^ 2) with h | h
  · exact Or.inl (key _ _ h)
  · refine Or.inr (key _ _ ?_)
    nlinarith [sq_nonneg (2 * k / l)]

/-- The sine inequality of §35.2 [sub:compress-3]: one of the four chords separates two sites by at
least a fixed multiple of their distance. -/
theorem chord_separates {l : ℕ} [NeZero l] (x y : Site l) :
    ∃ i : Fin 4, (torusDist x y : ℝ) / 4 ≤ |Anderson2D.Return.chord 1 i x -
      Anderson2D.Return.chord 1 i y| := by
  unfold torusDist
  rcases max_choice (cyclicDist x.1 y.1) (cyclicDist x.2 y.2) with h | h <;> rw [h]
  · rcases incoming_coord x.1 y.1 with h1 | h1
    · exact ⟨0, by simpa [Anderson2D.Return.chord] using h1⟩
    · exact ⟨1, by simpa [Anderson2D.Return.chord] using h1⟩
  · rcases incoming_coord x.2 y.2 with h1 | h1
    · exact ⟨2, by simpa [Anderson2D.Return.chord] using h1⟩
    · exact ⟨3, by simpa [Anderson2D.Return.chord] using h1⟩

/-- The entries of the commutator of order `j` with a diagonal, §35.2 [sub:compress-3]:
`(∂^jA)_{ab} = (w_a − w_b)^jA_{ab}`. -/
private lemma incoming_derIter_apply {l : ℕ} [NeZero l] (w : Site l → ℝ) (j : ℕ)
    (A : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    Anderson2D.Return.derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j generalizing a b with
  | zero => simp [Anderson2D.Return.derIter]
  | succ n ih =>
    have h : Anderson2D.Return.derIter w (n + 1) A =
        Anderson2D.Return.der w (Anderson2D.Return.derIter w n A) :=
      Function.iterate_succ_apply' _ _ _
    rw [h]
    unfold Anderson2D.Return.der Anderson2D.Return.diagR
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- The commutator of order `j` at two sites, §35.2 [sub:compress-3]: the pairing of `e_x` with
`∂^jGe_y` is `(φ(x) − φ(y))^jG(x, y)/ℓ^j`, up to a sign. -/
theorem srcPair_single {l : ℕ} [NeZero l] (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (x y : Site l) :
    ‖srcPair d φ j false (Pi.single x 1) (Pi.single y 1)‖ =
      (|φ x - φ y| / ellOf d) ^ j * ‖d.G x y‖ := by
  have h1 : srcPair d φ j false (Pi.single x 1) (Pi.single y 1) =
      Anderson2D.Return.derIter (lipW d φ) j d.G x y := by
    unfold srcPair srcDer
    rw [← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one]
    simp
  have h2 : |lipW d φ x - lipW d φ y| = |φ x - φ y| / ellOf d := by
    unfold lipW ellOf
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), div_div_eq_mul_div, div_one,
      mul_comm]
  rw [h1, incoming_derIter_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, h2]

/-- The entry at two sites through the commutator of order `j` along one chord, §35.2
[sub:compress-3]. -/
private theorem use_chord {l : ℕ} [NeZero l] (d : RespData l) (hℓ : 0 < ellOf d) (j : ℕ)
    (x y : Site l) :
    ∃ i : Fin 4, ((torusDist x y : ℝ) / 4 / ellOf d) ^ j * ‖d.G x y‖ ≤
      ‖srcPair d (Anderson2D.Return.chord 1 i) j false (Pi.single x 1) (Pi.single y 1)‖ := by
  obtain ⟨i, hi⟩ := chord_separates x y
  refine ⟨i, ?_⟩
  rw [srcPair_single]
  gcongr

/-- (35.7) [eq:I8]: with the regularizer at most one, the bound `b` of the logarithm of the entries,
and (34.2) [eq:restr] through order `m` for all pairs of sites, `‖G‖_(m) ≤ C₁e^b` and `y ≥ e^{−b}`.
The constant `C₁` depends on `m` and on the constants of the sources only. It is used at the order
`2m` of §35.3 [sub:compress-4]. -/
theorem incoming_weight (m : ℕ) (C : ℕ → ℝ) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (l : ℕ) [NeZero l]
    (d : RespData l) (κ b : ℝ), 0 < d.β → 0 < d.m → (∀ x, d.ν x = d.G x x) → (∀ x, 0 < d.y x) →
    0 ≤ κ → κ ≤ 1 → (∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b) →
    (∀ x x' : Site l, x ≠ x' → RestrAt d κ m C
      (Matrix.of fun y (i : Fin 2) => if y = ![x, x'] i then (1 : ℝ) else 0)) →
      WBound (ellOf d) m d.G (C₁ * Real.exp b) ∧ ∀ x, Real.exp (-b) ≤ d.y x := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * 4 ^ m * |C m| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hC₁ : 1 ≤ 2 ^ m * (1 + A) := one_le_mul_of_one_le_of_one_le h2m (by linarith)
  refine ⟨2 ^ m * (1 + A), hC₁, ?_⟩
  intro l _ d κ b hβ hm hν hy hκ0 hκ1 hlog hR
  have hℓ : 0 < ellOf d := by
    unfold ellOf RespData.h
    exact one_div_pos.2 (Real.sqrt_pos.2 (div_pos hβ hm))
  have hexp : ∀ x z, 2 + (‖d.G x z‖ + 1 / d.y x) ≤ Real.exp b := fun x z => by
    have := hy x
    exact (Real.log_le_iff_le_exp (by positivity)).1 (hlog x z)
  have hG : ∀ x z, ‖d.G x z‖ ≤ Real.exp b := fun x z => by
    have h1 : 0 ≤ 1 / d.y x := (one_div_pos.2 (hy x)).le
    linarith [hexp x z]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  swap
  · have h1 : 1 / d.y x ≤ Real.exp b := by linarith [hexp x x, norm_nonneg (d.G x x)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (hy x), ← one_div]
    exact h1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (torusDist x y : ℝ) / ellOf d := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (Nat.cast_nonneg _) hℓ.le
  unfold jumpW
  rw [← hρ, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have heb := Real.exp_pos b
  have hsmall : ‖d.G x y‖ ≤ 2 ^ m * (1 + A) * Real.exp b :=
    (hG x y).trans (le_mul_of_one_le_left heb.le hC₁)
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · have h1 : (1 + ρ) ^ m = 1 := by rw [hm0, pow_zero]
    rw [h1, mul_one]
    exact hsmall
  by_cases hxy : x = y
  · have h1 : ρ = 0 := by
      have h2 : torusDist x y = 0 := by
        rw [hxy]
        simp [torusDist, cyclicDist]
      rw [hρ, h2, Nat.cast_zero, zero_div]
    rw [h1, add_zero, one_pow, mul_one]
    exact hsmall
  obtain ⟨i, hi⟩ := use_chord d hℓ m x y
  have hD : ∀ z : Fin 2, toC (Matrix.of fun w (i : Fin 2) =>
      if w = ![x, y] i then (1 : ℝ) else 0) *ᵥ Pi.single z 1 = Pi.single (![x, y] z) 1 := by
    intro z
    rw [mulVec_single_one]
    funext w
    simp [toC, Matrix.col_apply, Pi.single_apply, apply_ite Complex.ofReal]
  have hB : ∀ z : Fin 2, mapForm d κ (toC (Matrix.of fun w (i : Fin 2) =>
      if w = ![x, y] i then (1 : ℝ) else 0)) (Pi.single z 1) ≤ 2 * Real.exp b := by
    intro z
    unfold mapForm
    rw [hD z]
    have h1 : (star (Pi.single (![x, y] z) (1 : ℂ)) ⬝ᵥ (d.G *ᵥ Pi.single (![x, y] z) 1)).im =
        (d.G (![x, y] z) (![x, y] z)).im := by
      rw [← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one, Matrix.col_apply]
    have h2 : ∑ i : Fin 2, ‖(Pi.single z (1 : ℂ) : Fin 2 → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single z (fun i _ hi => by simp [hi])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, norm_one, one_pow]
    have h3 : (d.G (![x, y] z) (![x, y] z)).im ≤ Real.exp b :=
      (Complex.im_le_norm _).trans (hG _ _)
    have h4 : 2 ≤ Real.exp b := by
      have h5 : 0 ≤ 1 / d.y x := (one_div_pos.2 (hy x)).le
      linarith [hexp x x, norm_nonneg (d.G x x)]
    rw [h1, h2, mul_one]
    linarith
  have hpair : ‖srcPair d (Anderson2D.Return.chord 1 i) m false (Pi.single x 1) (Pi.single y 1)‖ ≤
      |C m| * (2 * Real.exp b) := by
    have h1 := (hR x y hxy i false (Pi.single 1 1)).2 m hm0 le_rfl (Pi.single 0 1)
    have h2 := hB 0
    have h3 := hB 1
    rw [hD 0, hD 1] at h1
    refine h1.trans ?_
    have h4 : 0 ≤ 2 * Real.exp b := by positivity
    calc _ ≤ |C m| * √(2 * Real.exp b) * √(2 * Real.exp b) := by
          gcongr
          exact le_abs_self _
      _ = |C m| * (2 * Real.exp b) := by rw [mul_assoc, Real.mul_self_sqrt h4]
  have hfar : ρ ^ m * ‖d.G x y‖ ≤ A * Real.exp b := by
    have h1 : ((torusDist x y : ℝ) / 4 / ellOf d) = ρ / 4 := by rw [hρ]; ring
    rw [h1] at hi
    have h2 := hi.trans hpair
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    refine h2.trans (le_of_eq ?_)
    rw [hA]
    ring
  have hpow : (1 + ρ) ^ m ≤ 2 ^ m * (1 + ρ ^ m) := by
    have h1 : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
    rcases le_total ρ 1 with h | h
    · have h2 : (1 + ρ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      exact h2.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    · have h2 : (1 + ρ) ^ m ≤ (2 * ρ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      rw [mul_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc ‖d.G x y‖ * (1 + ρ) ^ m ≤ ‖d.G x y‖ * (2 ^ m * (1 + ρ ^ m)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ m * (‖d.G x y‖ + ρ ^ m * ‖d.G x y‖) := by ring
    _ ≤ 2 ^ m * (Real.exp b + A * Real.exp b) :=
        mul_le_mul_of_nonneg_left (add_le_add (hG x y) hfar) (by positivity)
    _ = 2 ^ m * (1 + A) * Real.exp b := by ring

end AndersonEdge
