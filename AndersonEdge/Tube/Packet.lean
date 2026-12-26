module

public import AndersonEdge.Tube.Scale

/-!
# The wave packet in the tube

The profile of the weighted shift of §73.3 [tube:level], equal to one on a thin rectangle and to
`κ = b^{-2/3}` elsewhere, and the deterministic wave packet in the rectangle.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The weights `a_x` of §73.3 [tube:level] at the position `(i, j)` in the square of side `n`, with
`b = λ n`: one on the central rectangle of length `n/4` and width `2 n b^{-4/3} ≍ n/√k`, and
`b^{-2/3}` elsewhere. They depend on `λ` and `n` only. -/
def tubeProf (lam : ℝ) (n i j : ℕ) : ℝ :=
  if |(i / n : ℝ) - 1 / 2| ≤ 1 / 8 ∧ |(j / n : ℝ) - 1 / 2| ≤ (lam * n) ^ (-(4 / 3) : ℝ) then 1
  else (lam * n) ^ (-(2 / 3) : ℝ)

/-- The weights on the square itself, §73.3 [tube:level]. -/
def tubeWeight (lam : ℝ) (n : ℕ) (y : Site n) : ℝ := tubeProf lam n y.1.val y.2.val

/-- A wave packet of §73.3 [tube:level] with constant `C`: a unit vector supported in the interior
of the rectangle, almost an eigenvector of `A_n` at `μ`, with a small tail off the low modes. -/
structure TubePacket (A : ℕ) (C lam u : ℝ) (n : ℕ) [NeZero n] (p : Site n → ℂ) : Prop where
  /-- The norm is one. -/
  unit : ∑ y, ‖p y‖ ^ 2 = 1
  /-- The support keeps one lattice step from the boundary of the rectangle. -/
  supp : ∀ y, p y ≠ 0 → |(y.1.val / n : ℝ) - 1 / 2| + 1 / n ≤ 1 / 8 ∧
    |(y.2.val / n : ℝ) - 1 / 2| + 1 / n ≤ (lam * n) ^ (-(4 / 3) : ℝ)
  /-- `‖(A_n - μ) p‖ ≤ C k`. -/
  disp : ∑ y, ‖gridLap p y - tubeMu n lam u * p y‖ ^ 2 ≤ (C * tubeFreq lam n u) ^ 2
  /-- `‖p‖_{H¹} ≤ C k`. -/
  smooth : tubeSob 1 (tubeHat p) ≤ C * tubeFreq lam n u
  /-- `‖p - P p‖_{H²} ≤ k^{-10}`. -/
  tail : tubeSob 2 (tubeHat p - tubeCut (tubeSize A (tubeFreq lam n u)) (tubeHat p)) ≤
    (tubeFreq lam n u ^ 10)⁻¹

/-! ### Scales at the side of the lower bound -/

/-- In the range of Theorem 31 [tube:thm] at the side of §73.3 [tube:level] one has `4 ≤ b`,
`b^{8/3} ≤ k ≤ u`, `u³/6 ≤ n` and `64 ≤ n b^{-4/3}`. -/
private theorem tubePkt_scales : ∃ u₀ : ℝ, 1024 ≤ u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → n = tubeSide lam u →
      4 ≤ lam * n ∧ (lam * n) ^ (8 / 3 : ℝ) ≤ tubeFreq lam n u ∧ tubeFreq lam n u ≤ u ∧
      u ^ 3 / 6 ≤ n ∧ 64 ≤ n * (lam * n) ^ (-(4 / 3) : ℝ) := by
  obtain ⟨u₀, -, hv, hside⟩ := tubeSide_range one_pos 1024
  refine ⟨u₀, hv, fun lam u n _ hR hn => ?_⟩
  have hu : 1024 ≤ u := hv.trans hR.u_ge
  have hu0 : 0 < u := by linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨-, hlo, hhi⟩ := hside lam u hR.lam_pos hR.u_ge hR.u_le
  rw [← hn] at hlo hhi
  have hb1 := hR.b_ge
  have hb0 : 0 < lam * n := by linarith
  have h8 : (8 : ℝ) ≤ u ^ (3 / 10 : ℝ) := by
    have e : (1024 : ℝ) ^ (3 / 10 : ℝ) = 8 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num),
        show ((10 : ℕ) : ℝ) * (3 / 10) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact e ▸ Real.rpow_le_rpow (by norm_num) hu (by norm_num)
  have h53 : (lam * n) ^ (5 / 3 : ℝ) ≤ Real.sqrt u := by
    calc (lam * n) ^ (5 / 3 : ℝ) ≤ (u ^ (3 / 10 : ℝ)) ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow hb0.le hhi (by norm_num)
      _ = Real.sqrt u := by
          rw [← Real.rpow_mul hu0.le, Real.sqrt_eq_rpow]
          norm_num
  have h83 : (lam * n) ^ (8 / 3 : ℝ) ≤ tubeFreq lam n u := by
    rw [show (8 / 3 : ℝ) = 1 + 5 / 3 by norm_num, Real.rpow_add hb0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left h53 hb0.le
  have hbs : lam * n ≤ Real.sqrt u := by
    rw [Real.sqrt_eq_rpow]
    exact hhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hku : tubeFreq lam n u ≤ u := by
    unfold tubeFreq
    exact (mul_le_mul_of_nonneg_right hbs (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hu0.le)
  have hnu : u ^ 3 / 6 ≤ n := by
    have hlog : u ≤ Real.log n := by
      have g1 := hR.u_le
      rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow, div_mul_eq_mul_div, one_mul,
        le_div_iff₀ (by positivity)] at g1
      push_cast at g1
      have g2 : 0 ≤ Real.log lam + Real.log n := by
        rw [← Real.log_mul hR.lam_pos.ne' hnpos.ne']
        exact Real.log_nonneg hb1
      nlinarith [Real.pi_gt_three]
    have g3 := Real.pow_div_factorial_le_exp u hu0.le 3
    have g4 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [g4] at g3
    exact g3.trans ((Real.le_log_iff_exp_le hnpos).1 hlog)
  have h43 : (lam * n) ^ (4 / 3 : ℝ) ≤ u :=
    (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)).trans (h83.trans hku)
  refine ⟨by linarith, h83, hku, hnu, ?_⟩
  rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hb0 _)]
  have g : 384 ≤ u ^ 2 := by nlinarith
  calc 64 * (lam * n) ^ (4 / 3 : ℝ) ≤ 64 * u := by linarith
    _ ≤ u ^ 3 / 6 := by nlinarith [mul_le_mul_of_nonneg_left g hu0.le]
    _ ≤ n := hnu

/-- The relative width `b^{-4/3}` of the rectangle of §73.3 [tube:level] is at most `1/4` when
`4 ≤ b`. -/
private theorem tubePkt_width {b : ℝ} (hb : 4 ≤ b) : b ^ (-(4 / 3) : ℝ) ≤ 1 / 4 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (show (-(4 / 3) : ℝ) ≤ -1 by norm_num)).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) hb

/-! ### Sites near the centre of the cycle -/

/-- At most `2 n R + 1` points of the cycle of length `n` lie within `R` of the centre,
§73.3 [tube:level]. -/
private theorem tubePkt_card_le (n : ℕ) [NeZero n] {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun i : ZMod n => |(i.val : ℝ) / n - 1 / 2| ≤ R).card : ℝ) ≤
      2 * (n * R) + 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.univ.filter fun i : ZMod n =>
      |(i.val : ℝ) / n - 1 / 2| ≤ R).image ZMod.val := ⟨_, rfl⟩
  have hc : (Finset.univ.filter fun i : ZMod n => |(i.val : ℝ) / n - 1 / 2| ≤ R).card =
      S.card := by
    rw [hS, Finset.card_image_of_injective _ (ZMod.val_injective n)]
  have hmem : ∀ j ∈ S, (n : ℝ) / 2 - n * R ≤ j ∧ (j : ℝ) ≤ n / 2 + n * R := by
    intro j hj
    rw [hS] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have h := abs_le.1 (Finset.mem_filter.1 hi).2
    have e : (i.val : ℝ) = n * ((i.val : ℝ) / n) := by field_simp
    have h1 := mul_le_mul_of_nonneg_left h.1 hn.le
    have h2 := mul_le_mul_of_nonneg_left h.2 hn.le
    constructor <;> linarith
  rw [hc]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  have h1 := hmem _ (S.min'_mem h)
  have h2 := hmem _ (S.max'_mem h)
  have h3 : S.card ≤ S.max' h + 1 - S.min' h := by
    rw [← Nat.card_Icc]
    exact Finset.card_le_card fun j hj => Finset.mem_Icc.2 ⟨S.min'_le _ hj, S.le_max' _ hj⟩
  have h4 : S.min' h ≤ S.max' h + 1 := (S.min'_le _ (S.max'_mem h)).trans (Nat.le_succ _)
  have h5 : (S.card : ℝ) ≤ S.max' h + 1 - S.min' h := by
    have := (Nat.cast_le (α := ℝ)).2 h3
    rwa [Nat.cast_sub h4, Nat.cast_add, Nat.cast_one] at this
  linarith [h1.1, h2.2]

/-- At least `n R` points of the cycle of length `n` lie within `R` of the centre,
§73.3 [tube:level]. -/
private theorem tubePkt_card_ge (n : ℕ) [NeZero n] {R : ℝ} (hR : R ≤ 1 / 4) (h1 : 1 ≤ n * R) :
    n * R ≤
      ((Finset.univ.filter fun i : ZMod n => |(i.val : ℝ) / n - 1 / 2| ≤ R).card : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnR : (n : ℝ) * R ≤ n * (1 / 4) := mul_le_mul_of_nonneg_left hR hn.le
  have hlow : 0 ≤ (n : ℝ) / 2 - n * R := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈(n : ℝ) / 2 - n * R⌉₊ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌊(n : ℝ) / 2 + n * R⌋₊ := ⟨_, rfl⟩
  have ha1 : (n : ℝ) / 2 - n * R ≤ a := ha ▸ Nat.le_ceil _
  have ha2 : (a : ℝ) < n / 2 - n * R + 1 := ha ▸ Nat.ceil_lt_add_one hlow
  have hc1 : (c : ℝ) ≤ n / 2 + n * R := hc ▸ Nat.floor_le (by linarith)
  have hc2 : (n : ℝ) / 2 + n * R < c + 1 := hc ▸ Nat.lt_floor_add_one _
  have hcn : c < n := by
    have : (c : ℝ) < n := by linarith
    exact_mod_cast this
  have hsub : (Finset.Icc a c).card ≤
      (Finset.univ.filter fun i : ZMod n => |(i.val : ℝ) / n - 1 / 2| ≤ R).card := by
    refine Finset.card_le_card_of_injOn (fun j => (j : ZMod n)) (fun j hj => ?_) ?_
    · have hj' := Finset.mem_Icc.1 hj
      have hjn : j < n := hj'.2.trans_lt hcn
      have g1 : (a : ℝ) ≤ j := by exact_mod_cast hj'.1
      have g2 : (j : ℝ) ≤ c := by exact_mod_cast hj'.2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hjn, abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hn]
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hn]
        linarith
    · intro j hj j' hj' h
      have hj1 : j < n := (Finset.mem_Icc.1 hj).2.trans_lt hcn
      have hj2 : j' < n := (Finset.mem_Icc.1 hj').2.trans_lt hcn
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hj1, ZMod.val_natCast_of_lt hj2] at this
  rw [Nat.card_Icc] at hsub
  have hac : a ≤ c + 1 := by
    have : (a : ℝ) ≤ c + 1 := by linarith
    exact_mod_cast this
  have h3 := (Nat.cast_le (α := ℝ)).2 hsub
  rw [Nat.cast_sub hac, Nat.cast_add, Nat.cast_one] at h3
  linarith

/-- A function which vanishes off `(1/4, 3/4)` is sampled across the seam of the cycle without a
jump, §73.3 [tube:level]. -/
private theorem tubePkt_sample {n : ℕ} [NeZero n] (hn : 12 < n) {F : ℝ → ℝ}
    (hF : ∀ t, F t ≠ 0 → |t - 1 / 2| < 1 / 4) (i : ZMod n) {l : ℕ} (hl : l ≤ 3) :
    F (((i + l).val : ℝ) / n) = F ((i.val : ℝ) / n + l / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn12 : (12 : ℝ) < n := by exact_mod_cast hn
  have e : (i + (l : ZMod n)).val = (i.val + l) % n := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [e, ← add_div]
  rcases lt_or_ge (i.val + l) n with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add]
  have hi := ZMod.val_lt i
  have h2 : (i.val + l) % n = i.val + l - n := by
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  have h3 : ((i.val + l - n : ℕ) : ℝ) / n < 1 / 4 := by
    rw [div_lt_iff₀ hn0]
    have : ((i.val + l - n : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : i.val + l - n ≤ 2)
    linarith
  have h4 : 1 ≤ ((i.val : ℝ) + l) / n := by
    rw [le_div_iff₀ hn0, one_mul]
    exact_mod_cast h
  have z : ∀ t : ℝ, t < 1 / 4 ∨ 3 / 4 ≤ t → F t = 0 := fun t ht => by
    by_contra hc
    have := abs_lt.1 (hF t hc)
    rcases ht with h | h <;> linarith [this.1, this.2]
  rw [h2, z _ (Or.inl h3), z _ (Or.inr (by linarith))]

/-! ### The profile of the packet -/

/-- A function with a bounded derivative has first differences of the order of the step,
§73.3 [tube:level]. -/
private theorem tubePkt_step {G G' : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (G' x) x) {C : ℝ}
    (hC : ∀ x, |G' x| ≤ C) (x : ℝ) {d : ℝ} (hd : 0 ≤ d) : |G (x + d) - G x| ≤ C * d := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := C)
    (fun y _ => (hG y).hasDerivWithinAt) (fun y _ => (Real.norm_eq_abs _).le.trans (hC y))
    convex_univ (Set.mem_univ x) (Set.mem_univ (x + d))
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hd] at h

/-- Second differences are of the order of the square of the step, §73.3 [tube:level]. -/
private theorem tubePkt_step_two {G G₁ G₂ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt G (G₁ x) x)
    (h2 : ∀ x, HasDerivAt G₁ (G₂ x) x) {C : ℝ} (hC : ∀ x, |G₂ x| ≤ C) (x : ℝ) {d : ℝ}
    (hd : 0 ≤ d) : |G (x + 2 * d) - 2 * G (x + d) + G x| ≤ C * d ^ 2 := by
  have hD : ∀ y, HasDerivAt (fun z => G (z + d) - G z) (G₁ (y + d) - G₁ y) y := fun y =>
    ((h1 (y + d)).comp_add_const y d).sub (h1 y)
  have h := tubePkt_step hD (C := C * d) (fun y => tubePkt_step h2 hC y hd) x hd
  have e : G (x + 2 * d) - 2 * G (x + d) + G x =
      (G (x + d + d) - G (x + d)) - (G (x + d) - G x) := by
    rw [show x + d + d = x + 2 * d by ring]
    ring
  rw [e, pow_two, ← mul_assoc]
  exact h

/-- Third differences are of the order of the cube of the step, §73.3 [tube:level]. -/
private theorem tubePkt_step_three {G G₁ G₂ G₃ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt G (G₁ x) x)
    (h2 : ∀ x, HasDerivAt G₁ (G₂ x) x) (h3 : ∀ x, HasDerivAt G₂ (G₃ x) x) {C : ℝ}
    (hC : ∀ x, |G₃ x| ≤ C) (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    |G (x + 3 * d) - 3 * G (x + 2 * d) + 3 * G (x + d) - G x| ≤ C * d ^ 3 := by
  have hD : ∀ y, HasDerivAt (fun z => G (z + 2 * d) - 2 * G (z + d) + G z)
      (G₁ (y + 2 * d) - 2 * G₁ (y + d) + G₁ y) y := fun y =>
    (((h1 (y + 2 * d)).comp_add_const y (2 * d)).sub
      (((h1 (y + d)).comp_add_const y d).const_mul 2)).add (h1 y)
  have h := tubePkt_step hD (C := C * d ^ 2) (fun y => tubePkt_step_two h2 h3 hC y hd) x hd
  have e : G (x + 3 * d) - 3 * G (x + 2 * d) + 3 * G (x + d) - G x =
      (G (x + d + 2 * d) - 2 * G (x + d + d) + G (x + d)) -
        (G (x + 2 * d) - 2 * G (x + d) + G x) := by
    rw [show x + d + 2 * d = x + 3 * d by ring, show x + d + d = x + 2 * d by ring]
    ring
  rw [e, pow_succ, ← mul_assoc]
  exact h

/-- The profile `tubeBump` with `a = 13/32` has differences of the orders one, two and three bounded
by the powers of the step, §73.3 [tube:level]. -/
private theorem tubePkt_bump : ∃ M : ℝ, 0 ≤ M ∧ ∀ x d : ℝ, 0 ≤ d →
    |tubeBump (13 / 32) (x + d) - tubeBump (13 / 32) x| ≤ M * d ∧
    |tubeBump (13 / 32) (x + 2 * d) - 2 * tubeBump (13 / 32) (x + d) + tubeBump (13 / 32) x| ≤
      M * d ^ 2 ∧
    |tubeBump (13 / 32) (x + 3 * d) - 3 * tubeBump (13 / 32) (x + 2 * d) +
      3 * tubeBump (13 / 32) (x + d) - tubeBump (13 / 32) x| ≤ M * d ^ 3 := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tubeBump (13 / 32)) := by
    unfold tubeBump
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hc : HasCompactSupport (tubeBump (13 / 32)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (13 / 32 : ℝ)) (b := 19 / 32))
      fun x hx => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    unfold tubeBump
    rcases hx with hx | hx
    · rw [Real.smoothTransition.zero_of_nonpos (show 16 * (x - 13 / 32) ≤ 0 by linarith),
        zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (show 16 * (1 - 13 / 32 - x) ≤ 0 by linarith),
        mul_zero]
  have key : ∀ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) ∧ HasCompactSupport (deriv f) ∧
        (∀ x, HasDerivAt f (deriv f x) x) ∧ ∃ C, ∀ x, |f x| ≤ C := by
    intro f hf hfc
    have h := contDiff_infty_iff_deriv.1 hf
    obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
    exact ⟨h.2, hfc.deriv, fun x => (h.1 x).hasDerivAt,
      C, fun x => (Real.norm_eq_abs _).symm.le.trans (hC x)⟩
  obtain ⟨s1, c1, d0, -⟩ := key _ hs hc
  obtain ⟨s2, c2, d1, C1, b1⟩ := key _ s1 c1
  obtain ⟨s3, c3, d2, C2, b2⟩ := key _ s2 c2
  obtain ⟨-, -, -, C3, b3⟩ := key _ s3 c3
  refine ⟨max C1 (max C2 C3), (abs_nonneg _).trans ((b1 0).trans (le_max_left _ _)),
    fun x d hd => ⟨?_, ?_, ?_⟩⟩
  · exact tubePkt_step d0 (fun y => (b1 y).trans (le_max_left _ _)) x hd
  · exact tubePkt_step_two d0 d1
      (fun y => (b2 y).trans ((le_max_left _ _).trans (le_max_right _ _))) x hd
  · exact tubePkt_step_three d0 d1 d2
      (fun y => (b3 y).trans ((le_max_right _ _).trans (le_max_right _ _))) x hd

/-- The profile with `a = 13/32` is supported within `3/32` of the centre, §73.3 [tube:level]. -/
private theorem tubePkt_supp {t : ℝ} (h : tubeBump (13 / 32) t ≠ 0) : |t - 1 / 2| < 3 / 32 := by
  unfold tubeBump at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have h3 : 0 < 16 * (t - 13 / 32) :=
    not_le.1 fun h => h1 (Real.smoothTransition.zero_of_nonpos h)
  have h4 : 0 < 16 * (1 - 13 / 32 - t) :=
    not_le.1 fun h => h2 (Real.smoothTransition.zero_of_nonpos h)
  rw [abs_lt]
  constructor <;> linarith

/-- The profile with `a = 13/32` is one within `1/32` of the centre, §73.3 [tube:level]. -/
private theorem tubePkt_one {t : ℝ} (h : |t - 1 / 2| ≤ 1 / 32) : tubeBump (13 / 32) t = 1 := by
  have h' := abs_le.1 h
  rw [tubeBump, Real.smoothTransition.one_of_one_le (by linarith [h'.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h'.2]), mul_one]

/-- The profile takes values in `[-1, 1]`, §73.3 [tube:level]. -/
private theorem tubePkt_abs (a t : ℝ) : |tubeBump a t| ≤ 1 := by
  unfold tubeBump
  rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _))]
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

/-! ### One coordinate of the packet -/

/-- One coordinate of the wave packet of §73.3 [tube:level]: a unit vector on the cycle of length
`n`, the samples of the profile along the line `α + β i / n` times the character of the frequency
`m`, supported within `r` of the centre, with bounds for its differences of the orders one and three
and for its one-dimensional dispersion. -/
private theorem tubePkt_line {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x d : ℝ, 0 ≤ d →
      |tubeBump (13 / 32) (x + d) - tubeBump (13 / 32) x| ≤ M * d ∧
      |tubeBump (13 / 32) (x + 2 * d) - 2 * tubeBump (13 / 32) (x + d) + tubeBump (13 / 32) x| ≤
        M * d ^ 2 ∧
      |tubeBump (13 / 32) (x + 3 * d) - 3 * tubeBump (13 / 32) (x + 2 * d) +
        3 * tubeBump (13 / 32) (x + d) - tubeBump (13 / 32) x| ≤ M * d ^ 3)
    (n : ℕ) [NeZero n] {α β r : ℝ} (m : ℕ) (hβ : 0 ≤ β) (hr : r ≤ 1 / 4) (hnr : 9 ≤ n * r)
    (hs : ∀ t, tubeBump (13 / 32) (α + β * t) ≠ 0 → |t - 1 / 2| < r)
    (h1 : ∀ t, |t - 1 / 2| ≤ r / 3 → tubeBump (13 / 32) (α + β * t) = 1) :
    ∃ F : ZMod n → ℂ, ∑ i, ‖F i‖ ^ 2 = 1 ∧ (∀ i, F i ≠ 0 → |(i.val : ℝ) / n - 1 / 2| < r) ∧
      ∑ i, ((n : ℝ) * ‖F (i + 1) - F i‖) ^ 2 ≤ 9 * ((M + 1) * (2 * Real.pi * m + β)) ^ 2 ∧
      ∑ i, ((n : ℝ) ^ 3 * ‖F (i + 3) - 3 * F (i + 2) + 3 * F (i + 1) - F i‖) ^ 2 ≤
        9 * ((M + 1) * (2 * Real.pi * m + β) ^ 3) ^ 2 ∧
      ∀ μ : ℝ, ∑ i, ‖(n : ℂ) ^ 2 * (2 * F i - F (i + 1) - F (i - 1)) - μ * F i‖ ^ 2 ≤
        9 * (|4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * m / n) ^ 2 - μ| +
          M * (β ^ 2 + 2 * (2 * Real.pi * m) * β)) ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith : 0 < (n : ℝ) * r) hn.le
  have hn12 : 12 < n := by
    have : (n : ℝ) * r ≤ n * (1 / 4) := mul_le_mul_of_nonneg_left hr hn.le
    have : (12 : ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = ZMod.stdAddChar (m : ZMod n) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ZMod n → ℂ, χ = fun i => ZMod.stdAddChar ((m : ZMod n) * i) :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ZMod n → ℂ,
      f = fun i => χ i * (tubeBump (13 / 32) (α + β * ((i.val : ℝ) / n)) : ℂ) := ⟨_, rfl⟩
  have hχ1 : ∀ i, ‖χ i‖ = 1 := fun i => by
    simp only [hχ]
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hω1 : ‖ω‖ = 1 := by rw [hω, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hθ : ω = Complex.exp (Complex.I * ((2 * Real.pi * m / n : ℝ) : ℂ)) := by
    have h := ZMod.stdAddChar_coe (N := n) (m : ℤ)
    rw [Int.cast_natCast] at h
    rw [hω, h]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  have hω2 : ‖ω - 1‖ ≤ 2 * Real.pi * m / n := by
    rw [hθ]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_of_nonneg (by positivity))
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω1
  have hω3 : ‖ω⁻¹ - 1‖ ≤ 2 * Real.pi * m / n := by
    have e : ω⁻¹ - 1 = -((ω - 1) * ω⁻¹) := by
      rw [sub_mul, mul_inv_cancel₀ hω0]
      ring
    rw [e, norm_neg, norm_mul, norm_inv, hω1, inv_one, mul_one]
    exact hω2
  have hχadd : ∀ (i : ZMod n) (l : ℕ), χ (i + l) = χ i * ω ^ l := by
    intro i l
    simp only [hχ, hω]
    have e : (m : ZMod n) * (l : ZMod n) = l • (m : ZMod n) := by rw [nsmul_eq_mul, mul_comm]
    rw [mul_add, AddChar.map_add_eq_mul, e, AddChar.map_nsmul_eq_pow]
  have hval : ∀ (i : ZMod n) (l : ℕ), l ≤ 3 → f (i + l) =
      χ i * ω ^ l * (tubeBump (13 / 32) (α + β * ((i.val : ℝ) / n) + l * (β / n)) : ℂ) := by
    intro i l hl
    have e := tubePkt_sample hn12 (F := fun t => tubeBump (13 / 32) (α + β * t))
      (fun t ht => (hs t ht).trans_le hr) i hl
    have e' : α + β * ((i.val : ℝ) / n + l / n) =
        α + β * ((i.val : ℝ) / n) + l * (β / n) := by ring
    rw [e'] at e
    simp only [hf]
    rw [hχadd, e]
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (ZMod n),
      S = Finset.univ.filter fun i : ZMod n => |(i.val : ℝ) / n - 1 / 2| ≤ 4 * r / 3 :=
    ⟨_, rfl⟩
  have hzero : ∀ i ∉ S, ∀ l : ℕ, l ≤ 3 →
      tubeBump (13 / 32) (α + β * ((i.val : ℝ) / n) + l * (β / n)) = 0 := by
    intro i hi l hl
    by_contra hc
    refine hi (hSdef ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have e : α + β * ((i.val : ℝ) / n) + l * (β / n) =
        α + β * ((i.val : ℝ) / n + l / n) := by ring
    rw [e] at hc
    have h2 := abs_lt.1 (hs _ hc)
    have h3 : (l : ℝ) / n ≤ r / 3 := by
      rw [div_le_iff₀ hn]
      have : (l : ℝ) ≤ 3 := by exact_mod_cast hl
      linarith
    have h4 : 0 ≤ (l : ℝ) / n := by positivity
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hmass : (n : ℝ) * (r / 3) ≤ ∑ i, ‖f i‖ ^ 2 := by
    refine (tubePkt_card_ge n (R := r / 3) (by linarith) (by linarith)).trans ?_
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · simp only [hf]
      rw [h1 _ hi, Complex.ofReal_one, mul_one, hχ1, one_pow]
    · positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i, ‖f i‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ lt_of_lt_of_le (by positivity) hmass
  have hcard : (S.card : ℝ) ≤ 9 * N := by
    have h := tubePkt_card_le n (R := 4 * r / 3) (by positivity)
    rw [← hSdef] at h
    linarith [hN ▸ hmass]
  have hnorm : ∀ z : ℂ, ‖z / (Real.sqrt N : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / N := fun z => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hN0.le]
  have hsum : ∀ (X : ZMod n → ℂ) (B : ℝ), (∀ i, ‖X i‖ ≤ B) → (∀ i ∉ S, X i = 0) →
      ∑ i, ‖X i / (Real.sqrt N : ℂ)‖ ^ 2 ≤ 9 * B ^ 2 := by
    intro X B hB h0
    simp only [hnorm]
    rw [← Finset.sum_div, div_le_iff₀ hN0]
    have e : ∑ i, ‖X i‖ ^ 2 = ∑ i ∈ S, ‖X i‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [h0 i hi, norm_zero, zero_pow two_ne_zero]).symm
    rw [e]
    calc ∑ i ∈ S, ‖X i‖ ^ 2 ≤ ∑ _i ∈ S, B ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hB i) 2
      _ = S.card * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * N * B ^ 2 := by gcongr
      _ = 9 * B ^ 2 * N := by ring
  have hreal : ∀ x : ℝ, |x| ≤ 1 → ‖(x : ℂ)‖ ≤ 1 := fun x hx => by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hsub : ∀ x y C : ℝ, |x - y| ≤ C → ‖(x : ℂ) - y‖ ≤ C := fun x y C h => by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- the values at a site and at its first three successors
  have hpt : ∀ i : ZMod n, ∃ H₀ H₁ H₂ H₃ : ℝ,
      f i = χ i * H₀ ∧ f (i + 1) = χ i * ω * H₁ ∧ f (i + 2) = χ i * ω ^ 2 * H₂ ∧
      f (i + 3) = χ i * ω ^ 3 * H₃ ∧ |H₁| ≤ 1 ∧ |H₃| ≤ 1 ∧
      |H₁ - H₀| ≤ M * (β / n) ∧ |H₃ - H₂| ≤ M * (β / n) ∧ |H₂ - H₁| ≤ M * (β / n) ∧
      |H₂ - 2 * H₁ + H₀| ≤ M * (β / n) ^ 2 ∧ |H₃ - 2 * H₂ + H₁| ≤ M * (β / n) ^ 2 ∧
      |H₃ - 3 * H₂ + 3 * H₁ - H₀| ≤ M * (β / n) ^ 3 ∧
      (i ∉ S → H₀ = 0 ∧ H₁ = 0 ∧ H₂ = 0 ∧ H₃ = 0) := by
    intro i
    have hδ : 0 ≤ β / (n : ℝ) := by positivity
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = α + β * ((i.val : ℝ) / n) := ⟨_, rfl⟩
    have v : ∀ l : ℕ, l ≤ 3 →
        f (i + l) = χ i * ω ^ l * (tubeBump (13 / 32) (x + l * (β / n)) : ℂ) := fun l hl =>
      hx ▸ hval i l hl
    have e21 : x + β / n + β / n = x + 2 * (β / n) := by ring
    have e31 : x + 2 * (β / n) + β / n = x + 3 * (β / n) := by ring
    have e32 : x + β / n + 2 * (β / n) = x + 3 * (β / n) := by ring
    refine ⟨tubeBump (13 / 32) x, tubeBump (13 / 32) (x + β / n),
      tubeBump (13 / 32) (x + 2 * (β / n)), tubeBump (13 / 32) (x + 3 * (β / n)),
      ?_, ?_, ?_, ?_, tubePkt_abs _ _, tubePkt_abs _ _, (hd x _ hδ).1, ?_, ?_,
      (hd x _ hδ).2.1, ?_, (hd x _ hδ).2.2, fun hi => ?_⟩
    · simpa using v 0 (by norm_num)
    · simpa using v 1 (by norm_num)
    · simpa using v 2 (by norm_num)
    · simpa using v 3 (by norm_num)
    · have := (hd (x + 2 * (β / n)) _ hδ).1
      rwa [e31] at this
    · have := (hd (x + β / n) _ hδ).1
      rwa [e21] at this
    · have := (hd (x + β / n) _ hδ).2.1
      rwa [e32, e21] at this
    · have z := hzero i hi
      rw [← hx] at z
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using z 0 (by norm_num)
      · simpa using z 1 (by norm_num)
      · simpa using z 2 (by norm_num)
      · simpa using z 3 (by norm_num)
  refine ⟨fun i => f i / (Real.sqrt N : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hnorm]
    rw [← Finset.sum_div, ← hN, div_self hN0.ne']
  · intro i hi
    refine hs _ fun h => hi ?_
    simp only [hf, h, Complex.ofReal_zero, mul_zero, zero_div]
  · have e : ∀ i : ZMod n,
        (n : ℝ) * ‖f (i + 1) / (Real.sqrt N : ℂ) - f i / (Real.sqrt N : ℂ)‖ =
          ‖(n : ℂ) * (f (i + 1) - f i) / (Real.sqrt N : ℂ)‖ := fun i => by
      rw [← sub_div, mul_div_assoc, norm_mul, Complex.norm_natCast]
    simp only [e]
    refine hsum (fun i => (n : ℂ) * (f (i + 1) - f i)) _ (fun i => ?_) (fun i hi => ?_)
    · obtain ⟨H₀, H₁, H₂, H₃, f0, f1, -, -, hH1, -, d10, -, -, -, -, -, -⟩ := hpt i
      have e : f (i + 1) - f i = χ i * ((ω - 1) * H₁ + ((H₁ : ℂ) - H₀)) := by
        rw [f1, f0]
        ring
      have b : ‖(ω - 1) * (H₁ : ℂ) + ((H₁ : ℂ) - H₀)‖ ≤
          2 * Real.pi * m / n * 1 + M * (β / n) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hsub _ _ _ d10))
        rw [norm_mul]
        exact mul_le_mul hω2 (hreal _ hH1) (norm_nonneg _) (by positivity)
      rw [norm_mul, Complex.norm_natCast, e, norm_mul, hχ1, one_mul]
      refine (mul_le_mul_of_nonneg_left b hn.le).trans ?_
      have e2 : (n : ℝ) * (2 * Real.pi * m / n * 1 + M * (β / n)) =
          2 * Real.pi * m + M * β := by field_simp
      rw [e2]
      have h0 : 0 ≤ M * (2 * Real.pi * m) := mul_nonneg hM (by positivity)
      linarith [show (M + 1) * (2 * Real.pi * m + β) =
        2 * Real.pi * m + M * β + (M * (2 * Real.pi * m) + β) by ring]
    · obtain ⟨H₀, H₁, H₂, H₃, f0, f1, -, -, -, -, -, -, -, -, -, -, z⟩ := hpt i
      obtain ⟨z0, z1, -, -⟩ := z hi
      rw [f1, f0, z0, z1]
      simp
  · have e : ∀ i : ZMod n,
        (n : ℝ) ^ 3 * ‖f (i + 3) / (Real.sqrt N : ℂ) - 3 * (f (i + 2) / (Real.sqrt N : ℂ)) +
            3 * (f (i + 1) / (Real.sqrt N : ℂ)) - f i / (Real.sqrt N : ℂ)‖ =
          ‖(n : ℂ) ^ 3 * (f (i + 3) - 3 * f (i + 2) + 3 * f (i + 1) - f i) /
            (Real.sqrt N : ℂ)‖ := fun i => by
      rw [show (n : ℝ) ^ 3 = ‖(n : ℂ) ^ 3‖ by rw [norm_pow, Complex.norm_natCast], ← norm_mul]
      exact congrArg _ (by ring)
    simp only [e]
    refine hsum (fun i => (n : ℂ) ^ 3 * (f (i + 3) - 3 * f (i + 2) + 3 * f (i + 1) - f i)) _
      (fun i => ?_) (fun i hi => ?_)
    · obtain ⟨H₀, H₁, H₂, H₃, f0, f1, f2, f3, -, hH3, -, d32, -, -, d31, d3, -⟩ := hpt i
      have e : f (i + 3) - 3 * f (i + 2) + 3 * f (i + 1) - f i =
          χ i * ((ω - 1) ^ 3 * H₃ + 3 * (ω - 1) ^ 2 * ((H₃ : ℂ) - H₂) +
            3 * (ω - 1) * (((H₃ - 2 * H₂ + H₁ : ℝ)) : ℂ) +
            ((H₃ - 3 * H₂ + 3 * H₁ - H₀ : ℝ) : ℂ)) := by
        rw [f3, f2, f1, f0]
        push_cast
        ring
      have n3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      have b : ‖(ω - 1) ^ 3 * (H₃ : ℂ) + 3 * (ω - 1) ^ 2 * ((H₃ : ℂ) - H₂) +
            3 * (ω - 1) * (((H₃ - 2 * H₂ + H₁ : ℝ)) : ℂ) +
            ((H₃ - 3 * H₂ + 3 * H₁ - H₀ : ℝ) : ℂ)‖ ≤
          (2 * Real.pi * m / n) ^ 3 * 1 + 3 * (2 * Real.pi * m / n) ^ 2 * (M * (β / n)) +
            3 * (2 * Real.pi * m / n) * (M * (β / n) ^ 2) + M * (β / n) ^ 3 := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
        · rw [norm_mul, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hω2 3) (hreal _ hH3)
            (norm_nonneg _) (by positivity)
        · rw [norm_mul, norm_mul, norm_pow, n3]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hω2 2) (by norm_num)) (hsub _ _ _ d32)
            (norm_nonneg _) (by positivity)
        · rw [norm_mul, norm_mul, n3]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hω2 (by norm_num)) ?_
            (norm_nonneg _) (by positivity)
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact d31
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact d3
      rw [norm_mul, norm_pow, Complex.norm_natCast, e, norm_mul, hχ1, one_mul]
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * Real.pi * m := ⟨_, rfl⟩
      rw [← ha]
      have ha0 : 0 ≤ a := ha ▸ by positivity
      have e2 : (n : ℝ) ^ 3 * ((a / n) ^ 3 * 1 + 3 * (a / n) ^ 2 * (M * (β / n)) +
            3 * (a / n) * (M * (β / n) ^ 2) + M * (β / n) ^ 3) =
          a ^ 3 + 3 * a ^ 2 * (M * β) + 3 * a * (M * β ^ 2) + M * β ^ 3 := by field_simp
      rw [e2]
      have h0 : 0 ≤ M * a ^ 3 + 3 * a ^ 2 * β + 3 * a * β ^ 2 + β ^ 3 := by positivity
      linarith [show (M + 1) * (a + β) ^ 3 =
        a ^ 3 + 3 * a ^ 2 * (M * β) + 3 * a * (M * β ^ 2) + M * β ^ 3 +
          (M * a ^ 3 + 3 * a ^ 2 * β + 3 * a * β ^ 2 + β ^ 3) by ring]
    · obtain ⟨H₀, H₁, H₂, H₃, f0, f1, f2, f3, -, -, -, -, -, -, -, -, z⟩ := hpt i
      obtain ⟨z0, z1, z2, z3⟩ := z hi
      rw [f3, f2, f1, f0, z0, z1, z2, z3]
      simp
  · intro μ
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * m / n) ^ 2 :=
      ⟨_, rfl⟩
    have hσ : (σ : ℂ) = (n : ℂ) ^ 2 * (2 - ω - ω⁻¹) := by
      have hc : ω + ω⁻¹ = ((2 * Real.cos (2 * Real.pi * m / n) : ℝ) : ℂ) := by
        rw [hθ, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
          Complex.two_cos]
        ring_nf
      have hs2 : 2 - 2 * Real.cos (2 * Real.pi * m / n) =
          4 * Real.sin (Real.pi * m / n) ^ 2 := by
        rw [show 2 * Real.pi * m / n = 2 * (Real.pi * m / n) by ring, Real.cos_two_mul,
          Real.cos_sq']
        ring
      have e : σ = (n : ℝ) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * m / n)) := by
        rw [hσdef, hs2]
        ring
      rw [show (2 : ℂ) - ω - ω⁻¹ = 2 - (ω + ω⁻¹) by ring, hc, e]
      push_cast
      ring
    rw [← hσdef]
    have e : ∀ i : ZMod n,
        (n : ℂ) ^ 2 * (2 * (f i / (Real.sqrt N : ℂ)) - f (i + 1) / (Real.sqrt N : ℂ) -
            f (i - 1) / (Real.sqrt N : ℂ)) - μ * (f i / (Real.sqrt N : ℂ)) =
          ((n : ℂ) ^ 2 * (2 * f i - f (i + 1) - f (i - 1)) - μ * f i) /
            (Real.sqrt N : ℂ) := fun i => by ring
    simp only [e]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n))]
    simp only [Equiv.coe_addRight]
    have e1 : ∀ j : ZMod n, j + 1 + 1 = j + 2 := fun j => by ring
    simp only [e1, add_sub_cancel_right]
    refine hsum (fun j => (n : ℂ) ^ 2 * (2 * f (j + 1) - f (j + 2) - f j) - μ * f (j + 1)) _
      (fun j => ?_) (fun j hj => ?_)
    · obtain ⟨H₀, H₁, H₂, H₃, f0, f1, f2, -, hH1, -, d10, -, d21, d2, -, -, -⟩ := hpt j
      have e : (n : ℂ) ^ 2 * (2 * f (j + 1) - f (j + 2) - f j) - μ * f (j + 1) =
          χ j * ω * (((σ - μ : ℝ) : ℂ) * H₁ - (n : ℂ) ^ 2 *
            (((H₂ - 2 * H₁ + H₀ : ℝ) : ℂ) + (ω - 1) * ((H₂ : ℂ) - H₁) +
              (ω⁻¹ - 1) * ((H₀ : ℂ) - H₁))) := by
        have hωω : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω0
        rw [f2, f1, f0]
        push_cast
        rw [hσ]
        linear_combination (χ j * (n : ℂ) ^ 2 * (H₀ : ℂ)) * hωω
      have d01 : |H₀ - H₁| ≤ M * (β / n) := by rwa [abs_sub_comm]
      have b : ‖((σ - μ : ℝ) : ℂ) * H₁ - (n : ℂ) ^ 2 *
            (((H₂ - 2 * H₁ + H₀ : ℝ) : ℂ) + (ω - 1) * ((H₂ : ℂ) - H₁) +
              (ω⁻¹ - 1) * ((H₀ : ℂ) - H₁))‖ ≤
          |σ - μ| * 1 + (n : ℝ) ^ 2 * (M * (β / n) ^ 2 +
            2 * Real.pi * m / n * (M * (β / n)) + 2 * Real.pi * m / n * (M * (β / n))) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hreal _ hH1) (abs_nonneg _)
        · rw [norm_mul, norm_pow, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) (by positivity)
          · rw [Complex.norm_real, Real.norm_eq_abs]
            exact d2
          · rw [norm_mul]
            exact mul_le_mul hω2 (hsub _ _ _ d21) (norm_nonneg _) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul hω3 (hsub _ _ _ d01) (norm_nonneg _) (by positivity)
      rw [e, norm_mul, norm_mul, hχ1, hω1, one_mul, one_mul]
      refine b.trans_eq ?_
      rw [mul_one]
      refine congrArg (fun z => |σ - μ| + z) ?_
      field_simp
      ring
    · obtain ⟨H₀, H₁, H₂, H₃, f0, f1, f2, -, -, -, -, -, -, -, -, -, z⟩ := hpt j
      obtain ⟨z0, z1, z2, -⟩ := z hj
      rw [f2, f1, f0, z0, z1, z2]
      simp

/-! ### The packet on the square -/

/-- A difference of step `v` multiplies the transform by `e_q(v) - 1`, §73.1 [tube:fourier]. -/
private theorem tubePkt_hat_diff {n : ℕ} [NeZero n] (f : Site n → ℂ) (v q : Site n) :
    tubeHat (fun x => f (x + v) - f x) q =
      (Anderson2D.Fourier.phase n q v - 1) * tubeHat f q := by
  have hadd : ∀ x y : Site n, Anderson2D.Fourier.phase n q (x + y) =
      Anderson2D.Fourier.phase n q x * Anderson2D.Fourier.phase n q y := fun x y => by
    simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]
    ring
  have hstar : ∀ x : Site n, star (Anderson2D.Fourier.phase n q x) =
      Anderson2D.Fourier.phase n q (-x) := fun x => by
    simp only [← starRingEnd_apply, Anderson2D.Fourier.phase, map_mul, Prod.fst_neg,
      Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]
  have hshift : ∑ x, star (Anderson2D.Fourier.phase n q x) * f (x + v) =
      Anderson2D.Fourier.phase n q v * ∑ x, star (Anderson2D.Fourier.phase n q x) * f x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
    have h : v + -(x + v) = -x := by abel
    rw [Equiv.coe_addRight, hstar, hstar, ← mul_assoc, ← hadd, h]
  simp only [tubeHat, gridHat, mul_sub, Finset.sum_sub_distrib, hshift]
  ring

/-- The square of the representative of a frequency is at most `n² |e(j/n) - 1|²`,
§73.1 [tube:fourier]. -/
private theorem tubePkt_freq {n : ℕ} [NeZero n] (j : ZMod n) :
    (j.valMinAbs : ℝ) ^ 2 ≤ ((n : ℝ) * ‖(ZMod.stdAddChar j : ℂ) - 1‖) ^ 2 := by
  have h := (gridSymbol_bounds ((j, 0) : Site n)).1
  have e : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * j.val / n : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  have e2 : ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * j.val / n) ^ 2 := by
    rw [e, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * j.val / n / 2 = Real.pi * j.val / n by ring, Real.norm_eq_abs, sq_abs]
    ring
  have e3 : freqSq ((j, 0) : Site n) = (j.valMinAbs : ℝ) ^ 2 := by simp [freqSq]
  have e4 : gridSymbol ((j, 0) : Site n) =
      (n : ℝ) ^ 2 * (4 * Real.sin (Real.pi * j.val / n) ^ 2) := by
    simp [gridSymbol]
    ring
  rw [e3, e4, ← e2, ← mul_pow] at h
  linarith [sq_nonneg (j.valMinAbs : ℝ)]

/-- The product of two coordinates of §73.3 [tube:level] is a wave packet: the dispersion, the `H¹`
norm and, by three differences, the `H²` norm of the tail. -/
private theorem tubePkt_square {A : ℕ} (hA : 14 ≤ A) {lam u D : ℝ} (n : ℕ) [NeZero n]
    (hD : 1 ≤ D) (hk : 9 + 18 * D ^ 2 ≤ tubeFreq lam n u) {F G : ZMod n → ℂ}
    (hF : ∑ i, ‖F i‖ ^ 2 = 1) (hG : ∑ i, ‖G i‖ ^ 2 = 1)
    (hFs : ∀ i, F i ≠ 0 → |(i.val : ℝ) / n - 1 / 2| + 1 / n ≤ 1 / 8)
    (hGs : ∀ i, G i ≠ 0 → |(i.val : ℝ) / n - 1 / 2| + 1 / n ≤ (lam * n) ^ (-(4 / 3) : ℝ))
    (hF1 : ∑ i, ((n : ℝ) * ‖F (i + 1) - F i‖) ^ 2 ≤ (D * tubeFreq lam n u) ^ 2)
    (hG1 : ∑ i, ((n : ℝ) * ‖G (i + 1) - G i‖) ^ 2 ≤ (D * tubeFreq lam n u) ^ 2)
    (hF3 : ∑ i, ((n : ℝ) ^ 3 * ‖F (i + 3) - 3 * F (i + 2) + 3 * F (i + 1) - F i‖) ^ 2 ≤
      (D * tubeFreq lam n u ^ 3) ^ 2)
    (hG3 : ∑ i, ((n : ℝ) ^ 3 * ‖G (i + 3) - 3 * G (i + 2) + 3 * G (i + 1) - G i‖) ^ 2 ≤
      (D * tubeFreq lam n u ^ 3) ^ 2)
    (hF2 : ∑ i, ‖(n : ℂ) ^ 2 * (2 * F i - F (i + 1) - F (i - 1)) - tubeMu n lam u * F i‖ ^ 2 ≤
      (D * tubeFreq lam n u) ^ 2)
    (hG2 : ∑ i, ‖(n : ℂ) ^ 2 * (2 * G i - G (i + 1) - G (i - 1))‖ ^ 2 ≤
      (D * tubeFreq lam n u) ^ 2) :
    TubePacket A (2 * D) lam u n (fun y => F y.1 * G y.2) := by
  obtain ⟨p, hp⟩ : ∃ p : Site n → ℂ, p = fun y => F y.1 * G y.2 := ⟨_, rfl⟩
  rw [← hp]
  have hpv : ∀ y : Site n, p y = F y.1 * G y.2 := fun y => by rw [hp]
  have htens : ∀ a b : ZMod n → ℂ, ∑ y : Site n, ‖a y.1 * b y.2‖ ^ 2 =
      (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
    intro a b
    rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [norm_mul, mul_pow]
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hk1 : 1 ≤ tubeFreq lam n u := by linarith
  have hk0 : 0 < tubeFreq lam n u := by linarith
  have hDk : 1 ≤ D * tubeFreq lam n u := one_le_mul_of_one_le_of_one_le hD hk1
  have hunit : ∑ y, ‖p y‖ ^ 2 = 1 := by
    simp only [hpv]
    rw [htens, hF, hG, mul_one]
  have east : ∀ y : Site n, y + (1, 0) = (y.1 + 1, y.2) := fun y => by ext <;> simp
  have west : ∀ y : Site n, y - (1, 0) = (y.1 - 1, y.2) := fun y => by ext <;> simp
  have north : ∀ y : Site n, y + (0, 1) = (y.1, y.2 + 1) := fun y => by ext <;> simp
  have south : ∀ y : Site n, y - (0, 1) = (y.1, y.2 - 1) := fun y => by ext <;> simp
  have hpar : ∑ q, ‖tubeHat p q‖ ^ 2 = 1 := (tubeHat_inv p).2.2.trans hunit
  refine ⟨hunit, fun y hy => ?_, ?_, ?_, ?_⟩
  · rw [hpv] at hy
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
    exact ⟨hFs _ h1, hGs _ h2⟩
  · obtain ⟨a, ha⟩ : ∃ a : ZMod n → ℂ, a = fun i =>
        (n : ℂ) ^ 2 * (2 * F i - F (i + 1) - F (i - 1)) - tubeMu n lam u * F i := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ZMod n → ℂ, c = fun i =>
        (n : ℂ) ^ 2 * (2 * G i - G (i + 1) - G (i - 1)) := ⟨_, rfl⟩
    have hlap : ∀ y : Site n, gridLap p y - tubeMu n lam u * p y =
        a y.1 * G y.2 + F y.1 * c y.2 := by
      intro y
      simp only [gridLap, nbrSum, east, west, north, south, Complex.real_smul, hpv, ha, hc]
      push_cast
      ring
    have h2 : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y =>
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
        (by linarith [two_mul_le_add_sq ‖x‖ ‖y‖,
          show (‖x‖ + ‖y‖) ^ 2 = ‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 by ring])
    have ha2 : ∑ i, ‖a i‖ ^ 2 ≤ (D * tubeFreq lam n u) ^ 2 := by
      rw [ha]
      exact hF2
    have hc2 : ∑ i, ‖c i‖ ^ 2 ≤ (D * tubeFreq lam n u) ^ 2 := by
      rw [hc]
      exact hG2
    calc ∑ y, ‖gridLap p y - tubeMu n lam u * p y‖ ^ 2
        ≤ ∑ y : Site n, (2 * ‖a y.1 * G y.2‖ ^ 2 + 2 * ‖F y.1 * c y.2‖ ^ 2) :=
          Finset.sum_le_sum fun y _ => (hlap y).symm ▸ h2 _ _
      _ = 2 * (∑ i, ‖a i‖ ^ 2) + 2 * (∑ i, ‖c i‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htens a G, htens F c,
            hF, hG, mul_one, one_mul]
      _ ≤ (2 * D * tubeFreq lam n u) ^ 2 := by
          linarith [show (2 * D * tubeFreq lam n u) ^ 2 = 4 * (D * tubeFreq lam n u) ^ 2 by ring]
  · rw [tubeSob]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [Real.rpow_one]
    have hkin : ∑ q, gridSymbol q * ‖tubeHat p q‖ ^ 2 = (n : ℝ) ^ 2 * gridEnergy p := by
      rw [← gridSymbol_energy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [tubeHat, norm_mul, Complex.norm_natCast]
      ring
    have hen : (n : ℝ) ^ 2 * gridEnergy p ≤ 2 * (D * tubeFreq lam n u) ^ 2 := by
      have e1 : ∀ x : Site n, p (x + (1, 0)) - p x = (F (x.1 + 1) - F x.1) * G x.2 := fun x => by
        rw [east, hpv, hpv]
        ring
      have e2 : ∀ x : Site n, p (x + (0, 1)) - p x = F x.1 * (G (x.2 + 1) - G x.2) := fun x => by
        rw [north, hpv, hpv]
        ring
      have e3 : (n : ℝ) ^ 2 * gridEnergy p =
          (∑ i, ((n : ℝ) * ‖F (i + 1) - F i‖) ^ 2) +
            (∑ i, ((n : ℝ) * ‖G (i + 1) - G i‖) ^ 2) := by
        rw [gridEnergy, Finset.sum_add_distrib]
        simp only [e1, e2]
        rw [htens (fun i => F (i + 1) - F i) G, htens F (fun i => G (i + 1) - G i), hF, hG,
          mul_one, one_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
        simp only [mul_pow]
      rw [e3]
      linarith
    have hfr : ∑ q, (1 + freqSq q) * ‖tubeHat p q‖ ^ 2 ≤
        ∑ q, (‖tubeHat p q‖ ^ 2 + gridSymbol q * ‖tubeHat p q‖ ^ 2 / 16) := by
      refine Finset.sum_le_sum fun q _ => ?_
      have h := mul_le_mul_of_nonneg_right (gridSymbol_bounds q).1
        (sq_nonneg ‖tubeHat p q‖)
      linarith [show (1 + freqSq q) * ‖tubeHat p q‖ ^ 2 =
          ‖tubeHat p q‖ ^ 2 + freqSq q * ‖tubeHat p q‖ ^ 2 by ring,
        show 16 * freqSq q * ‖tubeHat p q‖ ^ 2 = 16 * (freqSq q * ‖tubeHat p q‖ ^ 2) by ring]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hpar, hkin] at hfr
    have h1 : 1 ≤ (D * tubeFreq lam n u) ^ 2 := one_le_pow₀ hDk
    refine hfr.trans ?_
    linarith [show (2 * D * tubeFreq lam n u) ^ 2 = 4 * (D * tubeFreq lam n u) ^ 2 by ring]
  · have hthree : ∀ v q : Site n,
        tubeHat (fun x => p (x + v + v + v) - 3 * p (x + v + v) + 3 * p (x + v) - p x) q =
          (Anderson2D.Fourier.phase n q v - 1) ^ 3 * tubeHat p q := by
      intro v q
      have hone : ∀ (f g : Site n → ℂ), (∀ x, g x = f (x + v) - f x) →
          tubeHat g q = (Anderson2D.Fourier.phase n q v - 1) * tubeHat f q := fun f g h => by
        rw [funext h, tubePkt_hat_diff]
      obtain ⟨d1, h1⟩ : ∃ d1 : Site n → ℂ, ∀ x, d1 x = p (x + v) - p x := ⟨_, fun _ => rfl⟩
      obtain ⟨d2, h2⟩ : ∃ d2 : Site n → ℂ, ∀ x, d2 x = d1 (x + v) - d1 x := ⟨_, fun _ => rfl⟩
      have h3 : ∀ x, p (x + v + v + v) - 3 * p (x + v + v) + 3 * p (x + v) - p x =
          d2 (x + v) - d2 x := fun x => by
        simp only [h2, h1]
        ring
      rw [hone d2 _ h3, hone d1 d2 h2, hone p d1 h1]
      ring
    have hplan : ∀ v : Site n,
        ∑ q, ‖(Anderson2D.Fourier.phase n q v - 1) ^ 3 * tubeHat p q‖ ^ 2 =
          ∑ x, ‖p (x + v + v + v) - 3 * p (x + v + v) + 3 * p (x + v) - p x‖ ^ 2 := by
      intro v
      simp only [← hthree]
      exact (tubeHat_inv _).2.2
    have hx1 : ∀ x : Site n, p (x + (1, 0) + (1, 0) + (1, 0)) - 3 * p (x + (1, 0) + (1, 0)) +
          3 * p (x + (1, 0)) - p x =
        (F (x.1 + 3) - 3 * F (x.1 + 2) + 3 * F (x.1 + 1) - F x.1) * G x.2 := fun x => by
      have a2 : x + (1, 0) + (1, 0) = (x.1 + 2, x.2) := by
        ext <;> simp [add_assoc, one_add_one_eq_two]
      have a3 : x + (1, 0) + (1, 0) + (1, 0) = (x.1 + 3, x.2) := by
        rw [a2]
        ext <;> simp [add_assoc, two_add_one_eq_three]
      rw [a3, a2, east]
      simp only [hpv]
      ring
    have hx2 : ∀ x : Site n, p (x + (0, 1) + (0, 1) + (0, 1)) - 3 * p (x + (0, 1) + (0, 1)) +
          3 * p (x + (0, 1)) - p x =
        F x.1 * (G (x.2 + 3) - 3 * G (x.2 + 2) + 3 * G (x.2 + 1) - G x.2) := fun x => by
      have a2 : x + (0, 1) + (0, 1) = (x.1, x.2 + 2) := by
        ext <;> simp [add_assoc, one_add_one_eq_two]
      have a3 : x + (0, 1) + (0, 1) + (0, 1) = (x.1, x.2 + 3) := by
        rw [a2]
        ext <;> simp [add_assoc, two_add_one_eq_three]
      rw [a3, a2, north]
      simp only [hpv]
      ring
    have hb1 : (n : ℝ) ^ 6 * ∑ q, ‖(Anderson2D.Fourier.phase n q (1, 0) - 1) ^ 3 *
        tubeHat p q‖ ^ 2 ≤ (D * tubeFreq lam n u ^ 3) ^ 2 := by
      rw [hplan]
      simp only [hx1]
      rw [htens (fun i => F (i + 3) - 3 * F (i + 2) + 3 * F (i + 1) - F i) G, hG, mul_one,
        Finset.mul_sum]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hF3
      ring
    have hb2 : (n : ℝ) ^ 6 * ∑ q, ‖(Anderson2D.Fourier.phase n q (0, 1) - 1) ^ 3 *
        tubeHat p q‖ ^ 2 ≤ (D * tubeFreq lam n u ^ 3) ^ 2 := by
      rw [hplan]
      simp only [hx2]
      rw [htens F (fun i => G (i + 3) - 3 * G (i + 2) + 3 * G (i + 1) - G i), hF, one_mul,
        Finset.mul_sum]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hG3
      ring
    have hfr : ∀ q : Site n, 0 ≤ freqSq q := fun q => by
      unfold freqSq
      positivity
    have hterm : ∀ q : Site n, (1 + freqSq q) ^ 3 * ‖tubeHat p q‖ ^ 2 ≤
        9 * (‖tubeHat p q‖ ^ 2 +
          (n : ℝ) ^ 6 * ‖(Anderson2D.Fourier.phase n q (1, 0) - 1) ^ 3 * tubeHat p q‖ ^ 2 +
          (n : ℝ) ^ 6 * ‖(Anderson2D.Fourier.phase n q (0, 1) - 1) ^ 3 * tubeHat p q‖ ^ 2) := by
      intro q
      have p1 : Anderson2D.Fourier.phase n q (1, 0) = ZMod.stdAddChar q.1 := by
        simp [Anderson2D.Fourier.phase]
      have p2 : Anderson2D.Fourier.phase n q (0, 1) = ZMod.stdAddChar q.2 := by
        simp [Anderson2D.Fourier.phase]
      have cube : ∀ j : ZMod n, ((j.valMinAbs : ℝ) ^ 2) ^ 3 * ‖tubeHat p q‖ ^ 2 ≤
          (n : ℝ) ^ 6 * ‖((ZMod.stdAddChar j : ℂ) - 1) ^ 3 * tubeHat p q‖ ^ 2 := by
        intro j
        refine (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sq_nonneg _) (tubePkt_freq j) 3) (sq_nonneg _)).trans_eq ?_
        rw [norm_mul, norm_pow]
        ring
      have hpm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (1 + a + b) ^ 3 ≤ 9 * (1 + a ^ 3 + b ^ 3) := by
        intro a b ha hb
        have c1 : (1 + a + b) * (1 + a ^ 2 + b ^ 2) ≤ 3 * (1 + a ^ 3 + b ^ 3) := by
          nlinarith [mul_nonneg (add_nonneg zero_le_one ha) (sq_nonneg (1 - a)),
            mul_nonneg (add_nonneg zero_le_one hb) (sq_nonneg (1 - b)),
            mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]
        have c2 : (1 + a + b) ^ 2 ≤ 3 * (1 + a ^ 2 + b ^ 2) := by
          nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (a - b)]
        have c3 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 1 + a + b by positivity)
        linarith [show (1 + a + b) * (1 + a + b) ^ 2 = (1 + a + b) ^ 3 by ring,
          show (1 + a + b) * (3 * (1 + a ^ 2 + b ^ 2)) =
            3 * ((1 + a + b) * (1 + a ^ 2 + b ^ 2)) by ring]
      have h := mul_le_mul_of_nonneg_right
        (hpm _ _ (sq_nonneg (q.1.valMinAbs : ℝ)) (sq_nonneg (q.2.valMinAbs : ℝ)))
        (sq_nonneg ‖tubeHat p q‖)
      rw [p1, p2, freqSq, ← add_assoc]
      linarith [cube q.1, cube q.2,
        show 9 * (1 + ((q.1.valMinAbs : ℝ) ^ 2) ^ 3 + ((q.2.valMinAbs : ℝ) ^ 2) ^ 3) *
            ‖tubeHat p q‖ ^ 2 =
          9 * (‖tubeHat p q‖ ^ 2 + ((q.1.valMinAbs : ℝ) ^ 2) ^ 3 * ‖tubeHat p q‖ ^ 2 +
            ((q.2.valMinAbs : ℝ) ^ 2) ^ 3 * ‖tubeHat p q‖ ^ 2) by ring]
    have h3 : ∑ q, (1 + freqSq q) ^ 3 * ‖tubeHat p q‖ ^ 2 ≤
        (9 + 18 * D ^ 2) * tubeFreq lam n u ^ 6 := by
      refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hpar]
      have h6 : 1 ≤ tubeFreq lam n u ^ 6 := one_le_pow₀ hk1
      linarith [show (D * tubeFreq lam n u ^ 3) ^ 2 = D ^ 2 * tubeFreq lam n u ^ 6 by ring,
        show (9 + 18 * D ^ 2) * tubeFreq lam n u ^ 6 =
          9 * tubeFreq lam n u ^ 6 + 18 * (D ^ 2 * tubeFreq lam n u ^ 6) by ring]
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = tubeSize A (tubeFreq lam n u) := ⟨_, rfl⟩
    have hN : tubeFreq lam n u ^ A ≤ (N : ℝ) := by
      have e : (N : ℝ) = (2 : ℝ) ^ ((⌈(A : ℝ) * Real.logb 2 (tubeFreq lam n u)⌉₊ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, hNdef, tubeSize]
        push_cast
        ring
      have e' : (2 : ℝ) ^ ((A : ℝ) * Real.logb 2 (tubeFreq lam n u)) = tubeFreq lam n u ^ A := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hk0, Real.rpow_natCast]
      rw [e, ← e']
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos hk0 _) hN
    have hcut : ∀ q : Site n, (1 + freqSq q) ^ (2 : ℝ) *
          ‖(tubeHat p - tubeCut N (tubeHat p)) q‖ ^ 2 ≤
        (1 + freqSq q) ^ 3 * ‖tubeHat p q‖ ^ 2 / (N : ℝ) ^ 2 := by
      intro q
      have h0 := hfr q
      rw [Pi.sub_apply, tubeCut]
      split_ifs with h
      · rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        positivity
      rw [sub_zero]
      have hNq : (N : ℝ) ^ 2 ≤ freqSq q := by
        have h1 : (N : ℝ) ≤ (lattice_shell q : ℝ) := by exact_mod_cast not_lt.1 h
        refine (pow_le_pow_left₀ hN0.le h1 2).trans ?_
        have hsq : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
          rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        unfold lattice_shell freqSq
        rcases max_cases q.1.valMinAbs.natAbs q.2.valMinAbs.natAbs with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h, hsq]
          exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [h, hsq]
          exact le_add_of_nonneg_left (sq_nonneg _)
      rw [Real.rpow_two, le_div_iff₀ (by positivity)]
      have h2 : (N : ℝ) ^ 2 ≤ 1 + freqSq q := by linarith
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      ring
    rw [← hNdef, tubeSob]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine (Finset.sum_le_sum fun q _ => hcut q).trans ?_
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right h3 (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    calc (9 + 18 * D ^ 2) * tubeFreq lam n u ^ 6 * (tubeFreq lam n u ^ 10) ^ 2
        ≤ tubeFreq lam n u * tubeFreq lam n u ^ 6 * (tubeFreq lam n u ^ 10) ^ 2 := by gcongr
      _ = tubeFreq lam n u ^ 27 := by ring
      _ ≤ tubeFreq lam n u ^ (A * 2) := pow_le_pow_right₀ hk1 (by omega)
      _ = (tubeFreq lam n u ^ A) ^ 2 := pow_mul _ _ _
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN 2

/-! ### The statements of §73.3 -/

/-- The range of the weights and the size of the shift: `‖a‖₂ ≍ n b^{-2/3}`, so that
`θ = b n / ‖a‖₂ ≍ b^{5/3} ≍ b k^{1/4}`, §73.3 [tube:level]. -/
theorem tubeWeight_facts : ∃ c C u₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → n = tubeSide lam u →
      (∀ y : Site n, 0 < tubeWeight lam n y ∧ tubeWeight lam n y ≤ 1 ∧
        (lam * n) ^ (-(2 / 3) : ℝ) ≤ tubeWeight lam n y) ∧
      c * (n ^ 2 * (lam * n) ^ (-(4 / 3) : ℝ)) ≤ ∑ y : Site n, tubeWeight lam n y ^ 2 ∧
      ∑ y : Site n, tubeWeight lam n y ^ 2 ≤ C * (n ^ 2 * (lam * n) ^ (-(4 / 3) : ℝ)) := by
  obtain ⟨u₀, hu₀, hsc⟩ := tubePkt_scales
  refine ⟨1, 3, u₀, one_pos, by norm_num, by linarith, fun lam u n _ hR hn => ?_⟩
  obtain ⟨-, -, -, hnu, hnw⟩ := hsc lam u n hR hn
  have hb1 := hR.b_ge
  have hb0 : 0 < lam * n := by linarith
  have hu : 1024 ≤ u := hu₀.trans hR.u_ge
  have hn4 : (4 : ℝ) ≤ n := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    linarith
  have hκ1 : (lam * n) ^ (-(2 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
  have hκ0 : 0 < (lam * n) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hκ2 : ((lam * n) ^ (-(2 / 3) : ℝ)) ^ 2 = (lam * n) ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  have hpt : ∀ y : Site n, 0 < tubeWeight lam n y ∧ tubeWeight lam n y ≤ 1 ∧
      (lam * n) ^ (-(2 / 3) : ℝ) ≤ tubeWeight lam n y := by
    intro y
    rw [tubeWeight, tubeProf]
    split_ifs
    · exact ⟨one_pos, le_rfl, hκ1⟩
    · exact ⟨hκ0, hκ1, le_rfl⟩
  have hconst : ∑ _y : Site n, (lam * n) ^ (-(4 / 3) : ℝ) =
      (n : ℝ) ^ 2 * (lam * n) ^ (-(4 / 3) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  refine ⟨hpt, ?_, ?_⟩
  · rw [one_mul, ← hconst]
    exact Finset.sum_le_sum fun y _ => hκ2 ▸ pow_le_pow_left₀ hκ0.le (hpt y).2.2 2
  obtain ⟨a, ha⟩ : ∃ a : ZMod n → ℝ,
      a = fun i => if |(i.val : ℝ) / n - 1 / 2| ≤ 1 / 8 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ZMod n → ℝ, c = fun i =>
      if |(i.val : ℝ) / n - 1 / 2| ≤ (lam * n) ^ (-(4 / 3) : ℝ) then 1 else 0 := ⟨_, rfl⟩
  have hw0 : 0 < (lam * n) ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hsq : ∀ y : Site n, tubeWeight lam n y ^ 2 ≤
      a y.1 * c y.2 + (lam * n) ^ (-(4 / 3) : ℝ) := by
    intro y
    have h0 : 0 ≤ a y.1 * c y.2 := by
      simp only [ha, hc]
      split_ifs <;> norm_num
    rw [tubeWeight, tubeProf]
    split_ifs with h
    · have e : a y.1 * c y.2 = 1 := by
        simp only [ha, hc]
        rw [ite_eq_left h.1, ite_eq_left h.2, mul_one]
      rw [e, one_pow]
      linarith
    · rw [hκ2]
      exact le_add_of_nonneg_left h0
  have htens : ∑ y : Site n, a y.1 * c y.2 = (∑ i, a i) * ∑ i, c i := by
    rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
  have hA : ∑ i, a i ≤ n / 2 := by
    have h := tubePkt_card_le n (R := 1 / 8) (by norm_num)
    rw [ha, Finset.sum_boole]
    linarith
  have hC : ∑ i, c i ≤ 3 * (n * (lam * n) ^ (-(4 / 3) : ℝ)) := by
    have h := tubePkt_card_le n (R := (lam * n) ^ (-(4 / 3) : ℝ)) hw0.le
    rw [hc, Finset.sum_boole]
    linarith
  have hC0 : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => by
    simp only [hc]
    split_ifs <;> norm_num
  have hAC := mul_le_mul hA hC hC0 (by positivity)
  refine (Finset.sum_le_sum fun y _ => hsq y).trans ?_
  rw [Finset.sum_add_distrib, htens, hconst]
  have h0 : 0 ≤ (n : ℝ) ^ 2 * (lam * n) ^ (-(4 / 3) : ℝ) := by positivity
  linarith [show (n : ℝ) / 2 * (3 * (n * (lam * n) ^ (-(4 / 3) : ℝ))) =
    3 / 2 * ((n : ℝ) ^ 2 * (lam * n) ^ (-(4 / 3) : ℝ)) by ring]

/-- The wave packet of §73.3 [tube:level] exists at every scaled energy. -/
theorem tube_packet : ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → n = tubeSide lam u →
      ∃ p : Site n → ℂ, TubePacket A C lam u n p := by
  obtain ⟨M, hM, hd⟩ := tubePkt_bump
  obtain ⟨u₁, hu₁, hsc⟩ := tubePkt_scales
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1600 * (M + 1) := ⟨_, rfl⟩
  have hD : 1 ≤ D := by linarith
  refine ⟨14, fun A hA => ?_⟩
  obtain ⟨u₂, -, hsk⟩ := tube_scales A (9 + 18 * D ^ 2) one_pos
  refine ⟨2 * D, max u₁ u₂, by linarith,
    lt_of_lt_of_le (by linarith) (le_max_left _ _), fun lam u n _ hR hn => ?_⟩
  have hR1 : TubeRange 1 u₁ lam u n :=
    ⟨hR.lam_pos, (le_max_left _ _).trans hR.u_ge, hR.u_le, hR.b_ge, hR.b_le⟩
  have hR2 : TubeRange 1 u₂ lam u n :=
    ⟨hR.lam_pos, (le_max_right _ _).trans hR.u_ge, hR.u_le, hR.b_ge, hR.b_le⟩
  obtain ⟨hb4, hb83, hku, hnu, hnw⟩ := hsc lam u n hR1 hn
  obtain ⟨hkD, -, -, hμ1, hμ2, -, -⟩ := hsk lam u n hR2
  have hu : 1024 ≤ u := hu₁.trans hR1.u_ge
  have hb0 : 0 < lam * n := by linarith
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hk1 : 1 ≤ tubeFreq lam n u := by linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn2 : 32 * u ^ 2 ≤ n := by
    have := mul_le_mul_of_nonneg_left (show 192 ≤ u by linarith) (sq_nonneg u)
    linarith [show u ^ 2 * u = u ^ 3 by ring]
  have hn100 : (100 : ℝ) ≤ n := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith
  -- the carrier frequency
  have hμ0 : 0 ≤ tubeMu n lam u := le_trans (by positivity) hμ1
  have hsμ : Real.sqrt (tubeMu n lam u) ≤ 3 / 2 * tubeFreq lam n u := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [sq_nonneg (tubeFreq lam n u),
      show (3 / 2 * tubeFreq lam n u) ^ 2 = 9 / 4 * tubeFreq lam n u ^ 2 by ring]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊Real.sqrt (tubeMu n lam u) / (2 * Real.pi) + 1 / 2⌋₊ :=
    ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hm1 : (m : ℝ) ≤ Real.sqrt (tubeMu n lam u) / (2 * Real.pi) + 1 / 2 :=
    hm ▸ Nat.floor_le (by positivity)
  have hm2 : Real.sqrt (tubeMu n lam u) / (2 * Real.pi) + 1 / 2 < m + 1 :=
    hm ▸ Nat.lt_floor_add_one _
  have ht1 : 2 * Real.pi * m ≤ Real.sqrt (tubeMu n lam u) + Real.pi := by
    have h := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 2 * Real.pi by positivity)
    have e : 2 * Real.pi * (Real.sqrt (tubeMu n lam u) / (2 * Real.pi) + 1 / 2) =
        Real.sqrt (tubeMu n lam u) + Real.pi := by field_simp
    linarith
  have ht2 : Real.sqrt (tubeMu n lam u) - Real.pi ≤ 2 * Real.pi * m := by
    have h := mul_le_mul_of_nonneg_left hm2.le (show 0 ≤ 2 * Real.pi by positivity)
    have e : 2 * Real.pi * (Real.sqrt (tubeMu n lam u) / (2 * Real.pi) + 1 / 2) =
        Real.sqrt (tubeMu n lam u) + Real.pi := by field_simp
    linarith
  have hπk : Real.pi ≤ 3.15 * tubeFreq lam n u := by
    have := mul_le_mul_of_nonneg_left hk1 (show (0 : ℝ) ≤ 3.15 by norm_num)
    linarith
  have ha : 2 * Real.pi * m ≤ 7 * tubeFreq lam n u := by linarith
  have hmk : (m : ℝ) ≤ tubeFreq lam n u := by
    have h := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ 2 * Real.pi by linarith)
      (Nat.cast_nonneg (α := ℝ) m)
    have : (0 : ℝ) ≤ tubeFreq lam n u := by linarith
    linarith
  have hσ : |4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * m / n) ^ 2 - tubeMu n lam u| ≤
      21 * tubeFreq lam n u := by
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.pi * m / n := ⟨_, rfl⟩
    rw [← hx]
    have hx0 : 0 ≤ x := hx ▸ by positivity
    have hnx : (n : ℝ) * x = Real.pi * m := by
      rw [hx]
      field_simp
    have hπm : Real.pi * m ≤ 4 * u :=
      mul_le_mul (by linarith) (hmk.trans hku) (Nat.cast_nonneg _) (by norm_num)
    have hsin1 : Real.sin x ≤ x := Real.sin_le hx0
    have hsin2 : x - x ^ 3 / 6 ≤ Real.sin x := by
      rcases hx0.eq_or_lt with h | h
      · rw [← h]
        simp
      · exact (Real.sin_gt_sub_cube h).le
    have hsin3 : -x ≤ Real.sin x := by
      have h := Real.abs_sin_le_abs (x := x)
      rw [abs_of_nonneg hx0] at h
      exact (abs_le.1 h).1
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * (n * Real.sin x) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * (n * x) := ⟨_, rfl⟩
    have e4 : 4 * (n : ℝ) ^ 2 * Real.sin x ^ 2 = s ^ 2 := by
      rw [hs]
      ring
    have et : t = 2 * Real.pi * m := by
      rw [ht, hnx]
      ring
    have d1 : 0 ≤ t - s := by
      have := mul_le_mul_of_nonneg_left hsin1 hnpos.le
      linarith
    have d2 : t - s ≤ n * x ^ 3 / 3 := by
      have := mul_le_mul_of_nonneg_left hsin2 hnpos.le
      linarith [show (n : ℝ) * (x - x ^ 3 / 6) = n * x - n * x ^ 3 / 6 by ring]
    have d3 : 0 ≤ t + s := by
      have := mul_le_mul_of_nonneg_left hsin3 hnpos.le
      linarith [show (n : ℝ) * -x = -(n * x) by ring]
    have d4 : t + s ≤ 4 * (n * x) := by linarith
    have hq : (n : ℝ) ^ 2 * x ^ 4 ≤ 1 / 4 := by
      have g1 : (Real.pi * m) ^ 2 ≤ n / 2 := by
        have := pow_le_pow_left₀ (by positivity) hπm 2
        linarith [show (4 * u) ^ 2 = 16 * u ^ 2 by ring]
      have g2 : ((Real.pi * m) ^ 2) ^ 2 ≤ (n / 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) g1 2
      have g3 : (n : ℝ) ^ 2 * x ^ 4 = ((Real.pi * m) ^ 2) ^ 2 / n ^ 2 := by
        rw [← hnx]
        field_simp
      rw [g3, div_le_iff₀ (by positivity)]
      linarith [show ((n : ℝ) / 2) ^ 2 = 1 / 4 * n ^ 2 by ring]
    have d5 : (t - s) * (t + s) ≤ 1 := by
      refine (mul_le_mul d2 d4 d3 (by positivity)).trans ?_
      linarith [show (n : ℝ) * x ^ 3 / 3 * (4 * (n * x)) = 4 / 3 * (n ^ 2 * x ^ 4) by ring]
    have d6 : 0 ≤ (t - s) * (t + s) := mul_nonneg d1 d3
    have d7 : |t ^ 2 - tubeMu n lam u| ≤ 20 * tubeFreq lam n u := by
      have e : t ^ 2 - tubeMu n lam u =
          (t - Real.sqrt (tubeMu n lam u)) * (t + Real.sqrt (tubeMu n lam u)) := by
        linear_combination Real.sq_sqrt hμ0
      have g1 : |t - Real.sqrt (tubeMu n lam u)| ≤ Real.pi := by
        rw [et, abs_le]
        constructor <;> linarith
      have g2 : |t + Real.sqrt (tubeMu n lam u)| ≤ 6.15 * tubeFreq lam n u := by
        rw [abs_of_nonneg (by rw [et]; positivity), et]
        linarith
      rw [e, abs_mul]
      refine (mul_le_mul g1 g2 (abs_nonneg _) hπ.le).trans ?_
      have := mul_le_mul_of_nonneg_right hπ4.le
        (show 0 ≤ 6.15 * tubeFreq lam n u by positivity)
      linarith
    rw [e4, abs_le]
    have d8 := abs_le.1 d7
    have e9 : (t - s) * (t + s) = t ^ 2 - s ^ 2 := by ring
    constructor <;> linarith [d8.1, d8.2]
  -- the two coordinates
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (lam * n) ^ (-(4 / 3) : ℝ) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hb0 _
  have hw4 : w ≤ 1 / 4 := hw ▸ tubePkt_width hb4
  have hnw' : 64 ≤ (n : ℝ) * w := hw ▸ hnw
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (8 * w) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ by positivity
  have hb43 : w⁻¹ = (lam * n) ^ (4 / 3 : ℝ) := by
    rw [hw, Real.rpow_neg hb0.le, inv_inv]
  have hb1 : 1 ≤ lam * n := by linarith
  have hβk : β ≤ tubeFreq lam n u := by
    have h1 : w⁻¹ ≤ tubeFreq lam n u := hb43 ▸
      (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)).trans hb83
    have e : β = w⁻¹ / 8 := by
      rw [hβ]
      field_simp
    have h2 : 0 ≤ w⁻¹ := by positivity
    linarith
  have hβ2 : β ^ 2 ≤ tubeFreq lam n u := by
    have h1 : w⁻¹ ^ 2 ≤ tubeFreq lam n u := by
      rw [hb43, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      norm_num
      exact hb83
    have e : β ^ 2 = w⁻¹ ^ 2 / 64 := by
      rw [hβ]
      field_simp
      ring
    linarith [sq_nonneg w⁻¹]
  have hs1 : ∀ t : ℝ, tubeBump (13 / 32) (0 + 1 * t) ≠ 0 → |t - 1 / 2| < 3 / 32 := by
    intro t ht
    rw [zero_add, one_mul] at ht
    exact tubePkt_supp ht
  have ho1 : ∀ t : ℝ, |t - 1 / 2| ≤ 3 / 32 / 3 → tubeBump (13 / 32) (0 + 1 * t) = 1 := by
    intro t ht
    rw [zero_add, one_mul]
    exact tubePkt_one (by linarith)
  have haff : ∀ t : ℝ, 1 / 2 - 1 / (16 * w) + β * t = 1 / 2 + (t - 1 / 2) / (8 * w) := by
    intro t
    rw [hβ]
    field_simp
    ring
  have h8w : 0 < 8 * w := by positivity
  have hs2 : ∀ t : ℝ, tubeBump (13 / 32) (1 / 2 - 1 / (16 * w) + β * t) ≠ 0 →
      |t - 1 / 2| < 3 * w / 4 := by
    intro t ht
    rw [haff] at ht
    have h := tubePkt_supp ht
    rw [add_sub_cancel_left, abs_div, abs_of_pos h8w, div_lt_iff₀ h8w] at h
    linarith
  have ho2 : ∀ t : ℝ, |t - 1 / 2| ≤ 3 * w / 4 / 3 →
      tubeBump (13 / 32) (1 / 2 - 1 / (16 * w) + β * t) = 1 := by
    intro t ht
    rw [haff]
    refine tubePkt_one ?_
    rw [add_sub_cancel_left, abs_div, abs_of_pos h8w, div_le_iff₀ h8w]
    linarith
  obtain ⟨F, hF0, hFs, hF1, hF3, hF2⟩ := tubePkt_line hM hd n (α := 0) (β := 1) (r := 3 / 32) m
    zero_le_one (by norm_num) (by linarith) hs1 ho1
  obtain ⟨G, hG0, hGs, hG1, hG3, hG2⟩ := tubePkt_line hM hd n (α := 1 / 2 - 1 / (16 * w))
    (β := β) (r := 3 * w / 4) 0 hβ0 (by linarith) (by linarith) hs2 ho2
  have hFs' : ∀ i, F i ≠ 0 → |(i.val : ℝ) / n - 1 / 2| + 1 / n ≤ 1 / 8 := by
    intro i hi
    have h := hFs i hi
    have : 1 / (n : ℝ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hGs' : ∀ i, G i ≠ 0 →
      |(i.val : ℝ) / n - 1 / 2| + 1 / n ≤ (lam * n) ^ (-(4 / 3) : ℝ) := by
    intro i hi
    have h := hGs i hi
    have : 1 / (n : ℝ) ≤ w / 4 := by
      rw [div_le_iff₀ hnpos]
      linarith [show w / 4 * n = n * w / 4 by ring]
    rw [← hw]
    linarith
  -- the five norms of the two coordinates
  have hk0 : 0 ≤ tubeFreq lam n u := by linarith
  have h9 : ∀ x y : ℝ, 0 ≤ x → 3 * x ≤ y → 9 * x ^ 2 ≤ y ^ 2 := fun x y hx h => by
    have := pow_le_pow_left₀ (by positivity) h 2
    linarith [show (3 * x) ^ 2 = 9 * x ^ 2 by ring]
  have hM1 : 0 ≤ M + 1 := by linarith
  have hMk : 0 ≤ (M + 1) * tubeFreq lam n u := mul_nonneg hM1 hk0
  have haF : 2 * Real.pi * m + 1 ≤ 8 * tubeFreq lam n u := by linarith
  have haF0 : 0 ≤ 2 * Real.pi * m + 1 := by positivity
  have haG : 2 * Real.pi * ((0 : ℕ) : ℝ) + β = β := by
    rw [Nat.cast_zero, mul_zero, zero_add]
  have eD : D * tubeFreq lam n u = 1600 * ((M + 1) * tubeFreq lam n u) := by
    rw [hDdef]
    ring
  have eD3 : D * tubeFreq lam n u ^ 3 = 1600 * ((M + 1) * tubeFreq lam n u ^ 3) := by
    rw [hDdef]
    ring
  have hMk3 : 0 ≤ (M + 1) * tubeFreq lam n u ^ 3 := mul_nonneg hM1 (pow_nonneg hk0 3)
  have kF1 : ∑ i, ((n : ℝ) * ‖F (i + 1) - F i‖) ^ 2 ≤ (D * tubeFreq lam n u) ^ 2 := by
    refine hF1.trans (h9 _ _ (mul_nonneg hM1 haF0) ?_)
    have := mul_le_mul_of_nonneg_left haF hM1
    linarith
  have kG1 : ∑ i, ((n : ℝ) * ‖G (i + 1) - G i‖) ^ 2 ≤ (D * tubeFreq lam n u) ^ 2 := by
    rw [haG] at hG1
    refine hG1.trans (h9 _ _ (mul_nonneg hM1 hβ0) ?_)
    have := mul_le_mul_of_nonneg_left hβk hM1
    linarith
  have kF3 : ∑ i, ((n : ℝ) ^ 3 * ‖F (i + 3) - 3 * F (i + 2) + 3 * F (i + 1) - F i‖) ^ 2 ≤
      (D * tubeFreq lam n u ^ 3) ^ 2 := by
    refine hF3.trans (h9 _ _ (mul_nonneg hM1 (pow_nonneg haF0 3)) ?_)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ haF0 haF 3) hM1
    linarith [show (M + 1) * (8 * tubeFreq lam n u) ^ 3 =
      512 * ((M + 1) * tubeFreq lam n u ^ 3) by ring]
  have kG3 : ∑ i, ((n : ℝ) ^ 3 * ‖G (i + 3) - 3 * G (i + 2) + 3 * G (i + 1) - G i‖) ^ 2 ≤
      (D * tubeFreq lam n u ^ 3) ^ 2 := by
    rw [haG] at hG3
    refine hG3.trans (h9 _ _ (mul_nonneg hM1 (pow_nonneg hβ0 3)) ?_)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hβk 3) hM1
    linarith
  have kF2 : ∑ i, ‖(n : ℂ) ^ 2 * (2 * F i - F (i + 1) - F (i - 1)) - tubeMu n lam u * F i‖ ^ 2 ≤
      (D * tubeFreq lam n u) ^ 2 := by
    have hpos : 0 ≤ M * (1 ^ 2 + 2 * (2 * Real.pi * m) * 1) :=
      mul_nonneg hM (by positivity)
    refine (hF2 _).trans (h9 _ _ (add_nonneg (abs_nonneg _) hpos) ?_)
    have h1 : 1 ^ 2 + 2 * (2 * Real.pi * m) * 1 ≤ 15 * tubeFreq lam n u := by linarith
    have := mul_le_mul_of_nonneg_left h1 hM
    linarith [mul_nonneg hM hk0]
  have kG2 : ∑ i, ‖(n : ℂ) ^ 2 * (2 * G i - G (i + 1) - G (i - 1))‖ ^ 2 ≤
      (D * tubeFreq lam n u) ^ 2 := by
    have h := hG2 0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Nat.cast_zero, mul_zero, zero_div,
      Real.sin_zero, zero_pow two_ne_zero, abs_zero, add_zero, zero_add] at h
    refine h.trans (h9 _ _ (mul_nonneg hM (sq_nonneg _)) ?_)
    have := mul_le_mul_of_nonneg_left hβ2 hM
    linarith [mul_nonneg hM hk0]
  exact ⟨_, tubePkt_square hA n hD hkD hF0 hG0 hFs' hGs' kF1 kG1 kF3 kG3 kF2 kG2⟩

/-- A point at distance `1/n` inside a window around the centre stays in the window after one step,
§73.3 [tube:level]. -/
private theorem tubePkt_near {n : ℕ} [NeZero n] {i d : ZMod n} {r : ℝ} (hr : r ≤ 1 / 4)
    (h : |(i.val : ℝ) / n - 1 / 2| + 1 / n ≤ r) (hd : d = 0 ∨ d = 1 ∨ d = -1) :
    |((i + d).val : ℝ) / n - 1 / 2| ≤ r := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h0 : 0 < 1 / (n : ℝ) := by positivity
  have h' := abs_le.1 (show |(i.val : ℝ) / n - 1 / 2| ≤ r - 1 / n by linarith)
  rcases hd with rfl | rfl | rfl
  · rw [add_zero]
    linarith
  · have hlt : i.val + 1 < n := by
      have : ((i.val : ℝ) + 1) / n < 1 := by
        rw [add_div]
        linarith [h'.2]
      rw [div_lt_one hn] at this
      exact_mod_cast this
    have e : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast_of_lt hlt, abs_le]
    push_cast
    rw [add_div]
    constructor <;> linarith [h'.1, h'.2]
  · have h1 : 1 ≤ i.val := by
      have : 0 < (i.val : ℝ) / n := by linarith [h'.1]
      have : (0 : ℝ) < i.val := by
        have g := mul_pos this hn
        rwa [div_mul_cancel₀ _ hn.ne'] at g
      exact_mod_cast this
    have hlt : i.val - 1 < n := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt i)
    have e : i + -1 = ((i.val - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, Nat.cast_one, sub_eq_add_neg]
    rw [e, ZMod.val_natCast_of_lt hlt, abs_le, Nat.cast_sub h1, Nat.cast_one, sub_div]
    constructor <;> linarith [h'.1, h'.2]

/-- The cutoff profile with `a = 3/16` is one within `1/4` of the centre, §73.3 [tube:level]. -/
private theorem tubePkt_plateau {t : ℝ} (h : |t - 1 / 2| ≤ 1 / 4) : tubeBump (3 / 16) t = 1 := by
  have h' := abs_le.1 h
  rw [tubeBump, Real.smoothTransition.one_of_one_le (by linarith [h'.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h'.2]), mul_one]

/-- The weights are one on the support of a wave packet and on its neighbours, so that `D_w` fixes
the packet, and the cutoff `χ` is one there, §73.3 [tube:level]. -/
theorem TubePacket.weight_one : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ (A : ℕ) (C lam u : ℝ) (n : ℕ) [NeZero n]
    (p : Site n → ℂ), TubePacket A C lam u n p → TubeRange 1 u₀ lam u n → n = tubeSide lam u →
    ∀ e : Site n, (e = 0 ∨ e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1)) →
      ∀ y, p y ≠ 0 → tubeWeight lam n (y + e) = 1 ∧ tubeChi (3 / 16) (y + e) = 1 := by
  obtain ⟨u₀, hu₀, hsc⟩ := tubePkt_scales
  refine ⟨u₀, by linarith, fun A C lam u n _ p hp hR hn e he y hy => ?_⟩
  obtain ⟨hb4, -⟩ := hsc lam u n hR hn
  have hw := tubePkt_width hb4
  have he' : (e.1 = 0 ∨ e.1 = 1 ∨ e.1 = -1) ∧ (e.2 = 0 ∨ e.2 = 1 ∨ e.2 = -1) := by
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := hp.supp y hy
  have s1 := tubePkt_near (r := 1 / 8) (by norm_num) h1 he'.1
  have s2 := tubePkt_near hw h2 he'.2
  rw [← Prod.fst_add] at s1
  rw [← Prod.snd_add] at s2
  constructor
  · rw [tubeWeight, tubeProf, ite_eq_left ⟨s1, s2⟩]
  · rw [tubeChi, tubePkt_plateau (le_trans s1 (by norm_num)), tubePkt_plateau (s2.trans hw),
      mul_one]

end AndersonEdge
