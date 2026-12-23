module

public import Anderson2D.Free.Hls

/-!
# The double weight of the free kernel

The bound `‖p_x A_* p_u‖_{2→2} ≤ C` of the proof of Lemma 6, uniformly in the centres.
-/

@[expose] public section

open scoped Real
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

open Finset

/-- The weight `⟨a₁ − b₁⟩^{−s}⟨a₂ − b₂⟩^{−s}` of two pairs of residues. -/
local notation "pw[" s ", " a ", " b "]" =>
  (1 + (cyclicDist (Prod.fst a) (Prod.fst b) : ℝ)) ^ (-(s : ℝ)) *
    (1 + (cyclicDist (Prod.snd a) (Prod.snd b) : ℝ)) ^ (-(s : ℝ))

/-! ### The shorter arc of a cycle -/

section Arc

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private lemma dbl_cyc_comm (a b : ZMod L) : cyclicDist a b = cyclicDist b a := by
  unfold cyclicDist; exact min_comm _ _

omit [NeZero L] in
/-- The cyclic distance from `a` to `a + m` is at most `m`. -/
private lemma dbl_cyc_add_le (a : ZMod L) (m : ℕ) : cyclicDist a (a + (m : ZMod L)) ≤ m := by
  unfold cyclicDist
  refine (min_le_right _ _).trans ?_
  rw [add_sub_cancel_left, ZMod.val_natCast]
  exact Nat.mod_le _ _

/-- The points `I, I + 1, …, I + n` of an arc with `n < L` are at distance at most `n` from both
endpoints, so `Σ_K ⟨I − K⟩^{−3/4}⟨K − (I + n)⟩^{−3/4} ≥ ⟨n⟩^{−1/2}`. -/
private lemma dbl_arc (I : ZMod L) (n : ℕ) (hn : n < L) :
    (1 + (n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
      ∑ K : ZMod L, (1 + (cyclicDist I K : ℝ)) ^ (-(3 / 4 : ℝ)) *
        (1 + (cyclicDist K (I + (n : ZMod L)) : ℝ)) ^ (-(3 / 4 : ℝ)) := by
  classical
  set f : ℕ → ZMod L := fun s => I + (s : ZMod L) with hf
  have hinj : Set.InjOn f (range (n + 1)) := by
    intro s hs s' hs' h
    simp only [coe_range, Set.mem_Iio] at hs hs'
    have h' : (s : ZMod L) = (s' : ZMod L) := add_left_cancel h
    have h'' := (ZMod.natCast_eq_natCast_iff' _ _ L).1 h'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h''
    exact h''
  have hn0 : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hterm : ∀ s ∈ range (n + 1), (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
      (1 + (cyclicDist I (f s) : ℝ)) ^ (-(3 / 4 : ℝ)) *
        (1 + (cyclicDist (f s) (I + (n : ZMod L)) : ℝ)) ^ (-(3 / 4 : ℝ)) := by
    intro s hs
    have hsn : s ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hs)
    have h1 : cyclicDist I (f s) ≤ n := (dbl_cyc_add_le I s).trans hsn
    have h2 : cyclicDist (f s) (I + (n : ZMod L)) ≤ n := by
      have e : I + (n : ZMod L) = f s + ((n - s : ℕ) : ZMod L) := by
        rw [hf]; simp only; rw [Nat.cast_sub hsn]; ring
      rw [e]
      exact (dbl_cyc_add_le _ _).trans (Nat.sub_le _ _)
    have hb : ∀ d : ℕ, d ≤ n → (1 + (n : ℝ)) ^ (-(3 / 4 : ℝ)) ≤
        (1 + (d : ℝ)) ^ (-(3 / 4 : ℝ)) := fun d hd =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
    calc (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ))
        = (1 + (n : ℝ)) ^ (-(3 / 4 : ℝ)) * (1 + (n : ℝ)) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_add hn0]; norm_num
      _ ≤ _ := mul_le_mul (hb _ h1) (hb _ h2) (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg
          (by positivity) _)
  calc (1 + (n : ℝ)) ^ (-(1 / 2 : ℝ))
      = ∑ _s ∈ range (n + 1), (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          show (-(1 / 2 : ℝ)) = 1 + -(3 / 2 : ℝ) by norm_num, Real.rpow_add hn0, Real.rpow_one,
          add_comm (n : ℝ) 1]
    _ ≤ ∑ s ∈ range (n + 1), (1 + (cyclicDist I (f s) : ℝ)) ^ (-(3 / 4 : ℝ)) *
        (1 + (cyclicDist (f s) (I + (n : ZMod L)) : ℝ)) ^ (-(3 / 4 : ℝ)) := sum_le_sum hterm
    _ = ∑ K ∈ (range (n + 1)).image f, (1 + (cyclicDist I K : ℝ)) ^ (-(3 / 4 : ℝ)) *
        (1 + (cyclicDist K (I + (n : ZMod L)) : ℝ)) ^ (-(3 / 4 : ℝ)) := by
        rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun K _ _ =>
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)

/-- One cycle: `⟨I − J⟩^{−1/2} ≤ Σ_K ⟨I − K⟩^{−3/4}⟨K − J⟩^{−3/4}`. -/
private lemma dbl_factor_one (I J : ZMod L) :
    (1 + (cyclicDist I J : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
      ∑ K : ZMod L, (1 + (cyclicDist I K : ℝ)) ^ (-(3 / 4 : ℝ)) *
        (1 + (cyclicDist K J : ℝ)) ^ (-(3 / 4 : ℝ)) := by
  rcases min_choice (I - J).val (J - I).val with h | h
  · have hd : cyclicDist I J = (I - J).val := h
    have hI : I = J + (((I - J).val : ℕ) : ZMod L) := by
      rw [ZMod.natCast_zmod_val]; ring
    have key := dbl_arc J (I - J).val (ZMod.val_lt _)
    rw [← hI] at key
    rw [hd]
    refine key.trans (le_of_eq (sum_congr rfl fun K _ => ?_))
    rw [dbl_cyc_comm J K, dbl_cyc_comm K I, mul_comm]
  · have hd : cyclicDist I J = (J - I).val := h
    have hJ : J = I + (((J - I).val : ℕ) : ZMod L) := by
      rw [ZMod.natCast_zmod_val]; ring
    have key := dbl_arc I (J - I).val (ZMod.val_lt _)
    rw [← hJ] at key
    rw [hd]
    exact key

/-- Two cycles: `⟨a − b⟩^{−1/2} ≤ Σ_v ⟨a − v⟩^{−3/4}⟨v − b⟩^{−3/4}` for pairs `a, b`. -/
private lemma dbl_factor (a b : ZMod L × ZMod L) :
    pw[(1 / 2 : ℝ), a, b] ≤
      ∑ v : ZMod L × ZMod L, pw[(3 / 4 : ℝ), a, v] * pw[(3 / 4 : ℝ), v, b] := by
  rw [Fintype.sum_prod_type]
  have e : ∀ v₁ v₂ : ZMod L, pw[(3 / 4 : ℝ), a, (v₁, v₂)] * pw[(3 / 4 : ℝ), (v₁, v₂), b] =
      ((1 + (cyclicDist a.1 v₁ : ℝ)) ^ (-(3 / 4 : ℝ)) *
        (1 + (cyclicDist v₁ b.1 : ℝ)) ^ (-(3 / 4 : ℝ))) *
      ((1 + (cyclicDist a.2 v₂ : ℝ)) ^ (-(3 / 4 : ℝ)) *
        (1 + (cyclicDist v₂ b.2 : ℝ)) ^ (-(3 / 4 : ℝ))) := fun v₁ v₂ => by ring
  simp only [e, ← mul_sum, ← sum_mul]
  exact mul_le_mul (dbl_factor_one a.1 b.1) (dbl_factor_one a.2 b.2)
    (Real.rpow_nonneg (by positivity) _) (sum_nonneg fun K _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))

/-- A one-cycle convolution bound gives the same bound on pairs, with the constant squared. -/
private lemma dbl_pair_conv {α β γ C : ℝ} (hC0 : 0 ≤ C) (hγ : γ = α + β - 1)
    (hC : ∀ J c : ZMod L, ∑ j, (1 + (cyclicDist J j : ℝ)) ^ (-α) *
      (1 + (cyclicDist j c : ℝ)) ^ (-β) ≤ C * (1 + (cyclicDist J c : ℝ)) ^ (1 - α - β))
    (a b : ZMod L × ZMod L) :
    ∑ v : ZMod L × ZMod L, pw[α, a, v] * pw[β, v, b] ≤ C * C * pw[γ, a, b] := by
  rw [Fintype.sum_prod_type]
  have e : ∀ v₁ v₂ : ZMod L, pw[α, a, (v₁, v₂)] * pw[β, (v₁, v₂), b] =
      ((1 + (cyclicDist a.1 v₁ : ℝ)) ^ (-α) * (1 + (cyclicDist v₁ b.1 : ℝ)) ^ (-β)) *
      ((1 + (cyclicDist a.2 v₂ : ℝ)) ^ (-α) * (1 + (cyclicDist v₂ b.2 : ℝ)) ^ (-β)) :=
    fun v₁ v₂ => by ring
  simp only [e, ← mul_sum, ← sum_mul]
  have hγ' : -γ = 1 - α - β := by rw [hγ]; ring
  calc _ ≤ (C * (1 + (cyclicDist a.1 b.1 : ℝ)) ^ (1 - α - β)) *
        (C * (1 + (cyclicDist a.2 b.2 : ℝ)) ^ (1 - α - β)) :=
        mul_le_mul (hC _ _) (hC _ _) (sum_nonneg fun j _ => mul_nonneg
          (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
          (mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _))
    _ = _ := by rw [hγ']; ring

omit [NeZero L] in
/-- The weight `⟨a − b⟩^{−s}` of two pairs is symmetric. -/
private lemma dbl_pw_comm (a b : ZMod L × ZMod L) (s : ℝ) : pw[s, a, b] = pw[s, b, a] := by
  rw [dbl_cyc_comm a.1 b.1, dbl_cyc_comm a.2 b.2]

/-- The weight `⟨j(y − x)⟩⟨n(y − x)⟩` in the crossing coordinates. -/
private lemma dbl_cw_pw (y x : Site L) (s : ℝ) :
    crossWeight L y x ^ (-s) = pw[s, hls_crossPt y, hls_crossPt x] := by
  unfold crossWeight
  rw [Real.mul_rpow (by positivity) (by positivity)]

/-- The weight `⟨j(y − x)⟩⟨n(y − x)⟩` is positive. -/
private lemma dbl_cw_pos (y x : Site L) : 0 < crossWeight L y x := by
  unfold crossWeight; positivity

/-- Powers of the crossing weight add. -/
private lemma dbl_cw_mul (y x : Site L) (s t : ℝ) :
    crossWeight L y x ^ (-s) * crossWeight L y x ^ (-t) = crossWeight L y x ^ (-(s + t)) := by
  rw [← Real.rpow_add (dbl_cw_pos y x), neg_add]

/-- The sum over the sites of two crossing-weight powers of exponent `3/4`. -/
private lemma dbl_sum_sites {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ J c : ZMod L, ∑ j, (1 + (cyclicDist J j : ℝ)) ^ (-(3 / 4 : ℝ)) *
      (1 + (cyclicDist j c : ℝ)) ^ (-(3 / 4 : ℝ)) ≤
        C * (1 + (cyclicDist J c : ℝ)) ^ (1 - 3 / 4 - 3 / 4 : ℝ))
    (a b : ZMod L × ZMod L) :
    ∑ y : Site L, pw[(3 / 4 : ℝ), hls_crossPt y, a] * pw[(3 / 4 : ℝ), hls_crossPt y, b] ≤
      2 * (C * C) * pw[(1 / 2 : ℝ), a, b] := by
  have h := hls_sum_cross_le (L := L) (fun c => pw[(3 / 4 : ℝ), c, a] * pw[(3 / 4 : ℝ), c, b])
    (fun c => by positivity)
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (sum_congr rfl fun c _ => ?_)
    (dbl_pair_conv hC0 (γ := 1 / 2) (by norm_num) hC a b)) (by norm_num)
  rw [dbl_pw_comm c a]

end Arc

/-! ### The rectangular Schur test -/

/-- The rectangular Schur test for a nonnegative kernel, with positive test functions `h₁, h₂`:
`Σ_y k(x, y) h₂(y) ≤ A h₁(x)` and `Σ_x k(x, y) h₁(x) ≤ B h₂(y)` give
`Σ_x (Σ_y k(x, y) F(y))² ≤ A B Σ_y F(y)²`. -/
private lemma dbl_schur {X Y : Type*} [Fintype X] [Fintype Y] (k : X → Y → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) (h₁ : X → ℝ) (h₂ : Y → ℝ) (h₂0 : ∀ y, 0 < h₂ y) {A B : ℝ}
    (hA0 : 0 ≤ A)
    (hA : ∀ x, ∑ y, k x y * h₂ y ≤ A * h₁ x)
    (hB : ∀ y, ∑ x, k x y * h₁ x ≤ B * h₂ y) (F : Y → ℝ) :
    ∑ x, (∑ y, k x y * F y) ^ 2 ≤ A * B * ∑ y, F y ^ 2 := by
  have hq : ∀ y, 0 ≤ F y ^ 2 / h₂ y := fun y => div_nonneg (sq_nonneg _) (h₂0 y).le
  have h1 : ∀ x, (∑ y, k x y * F y) ^ 2 ≤ A * h₁ x * ∑ y, k x y * (F y ^ 2 / h₂ y) := by
    intro x
    calc (∑ y, k x y * F y) ^ 2
        ≤ (∑ y, k x y * h₂ y) * ∑ y, k x y * (F y ^ 2 / h₂ y) := by
          refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
            (fun y _ => mul_nonneg (hk x y) (h₂0 y).le)
            (fun y _ => mul_nonneg (hk x y) (hq y)) (fun y _ => le_of_eq ?_)
          have := (h₂0 y).ne'
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA x) (sum_nonneg fun y _ => mul_nonneg (hk x y) (hq y))
  calc ∑ x, (∑ y, k x y * F y) ^ 2
      ≤ ∑ x, A * h₁ x * ∑ y, k x y * (F y ^ 2 / h₂ y) := sum_le_sum fun x _ => h1 x
    _ = A * ∑ y, (F y ^ 2 / h₂ y) * ∑ x, k x y * h₁ x := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ A * ∑ y, (F y ^ 2 / h₂ y) * (B * h₂ y) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) hA0
        exact mul_le_mul_of_nonneg_left (hB y) (hq y)
    _ = A * B * ∑ y, F y ^ 2 := by
        have e : ∀ y, F y ^ 2 / h₂ y * (B * h₂ y) = B * F y ^ 2 := fun y => by
          have := (h₂0 y).ne'
          field_simp
        simp only [e, ← mul_sum]
        ring

/-! ### The double weight at a pair of centres -/

section Core

variable {L : ℕ} [NeZero L]

/-- The Schur bound of the majorant `⟨y − x⟩^{−1/4}⟨y − w⟩^{−1/2}⟨w − u⟩^{−1/4}` (crossing weights,
cyclic distances): it factors through the pairs, with one Schur test on each side. -/
private lemma dbl_core {C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (h33 : ∀ J c : ZMod L, ∑ j, (1 + (cyclicDist J j : ℝ)) ^ (-(3 / 4 : ℝ)) *
      (1 + (cyclicDist j c : ℝ)) ^ (-(3 / 4 : ℝ)) ≤
        C₃ * (1 + (cyclicDist J c : ℝ)) ^ (1 - 3 / 4 - 3 / 4 : ℝ))
    (h21 : ∀ J c : ZMod L, ∑ j, (1 + (cyclicDist J j : ℝ)) ^ (-(3 / 4 : ℝ)) *
      (1 + (cyclicDist j c : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
        C₂ * (1 + (cyclicDist J c : ℝ)) ^ (1 - 3 / 4 - 1 / 2 : ℝ))
    (x u : Site L) (F : Site L → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y : Site L, (∑ w : Site L, (crossWeight L y x ^ (-(1 / 4 : ℝ)) *
        crossWeight L y w ^ (-(1 / 2 : ℝ)) * crossWeight L w u ^ (-(1 / 4 : ℝ))) * F w) ^ 2 ≤
      (C₂ * C₂ * (2 * (C₃ * C₃))) * (2 * (C₃ * C₃) * (C₂ * C₂)) * ∑ w, F w ^ 2 := by
  classical
  have hcw := dbl_cw_pos (L := L)
  set a : Site L → Site L → ℝ := fun y v =>
    crossWeight L y x ^ (-(1 / 4 : ℝ)) * pw[(3 / 4 : ℝ), hls_crossPt y, v] with ha
  set b : Site L → Site L → ℝ := fun v w =>
    pw[(3 / 4 : ℝ), v, hls_crossPt w] * crossWeight L w u ^ (-(1 / 4 : ℝ)) with hb
  have ha0 : ∀ y v, 0 ≤ a y v := fun y v => by
    have := hcw y x; simp only [ha]; positivity
  have hb0 : ∀ v w, 0 ≤ b v w := fun v w => by
    have := hcw w u; simp only [hb]; positivity
  set G : Site L → ℝ := fun v => ∑ w, b v w * F w with hG
  have hG0 : ∀ v, 0 ≤ G v := fun v => sum_nonneg fun w _ => mul_nonneg (hb0 v w) (hF w)
  -- the majorant is dominated by a product through the pairs
  have hmaj : ∀ y w, crossWeight L y x ^ (-(1 / 4 : ℝ)) * crossWeight L y w ^ (-(1 / 2 : ℝ)) *
      crossWeight L w u ^ (-(1 / 4 : ℝ)) ≤ ∑ v, a y v * b v w := by
    intro y w
    have hf := dbl_factor (hls_crossPt y) (hls_crossPt w)
    calc _ = crossWeight L y x ^ (-(1 / 4 : ℝ)) * pw[(1 / 2 : ℝ), hls_crossPt y, hls_crossPt w] *
          crossWeight L w u ^ (-(1 / 4 : ℝ)) := by rw [dbl_cw_pw y w (1 / 2)]
      _ ≤ crossWeight L y x ^ (-(1 / 4 : ℝ)) * (∑ v : Site L, pw[(3 / 4 : ℝ), hls_crossPt y, v] *
          pw[(3 / 4 : ℝ), v, hls_crossPt w]) * crossWeight L w u ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
          (Real.rpow_nonneg (hcw y x).le _)) (Real.rpow_nonneg (hcw w u).le _)
      _ = _ := by
        simp only [ha, hb]
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun v _ => by ring
  have hstep : ∀ y, ∑ w, (crossWeight L y x ^ (-(1 / 4 : ℝ)) *
      crossWeight L y w ^ (-(1 / 2 : ℝ)) * crossWeight L w u ^ (-(1 / 4 : ℝ))) * F w ≤
        ∑ v, a y v * G v := by
    intro y
    calc _ ≤ ∑ w, (∑ v, a y v * b v w) * F w :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hmaj y w) (hF w)
      _ = _ := by
        simp only [hG, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  -- first Schur test: sites `y`, pairs `v`
  have hAa : ∀ y : Site L, ∑ v : Site L, a y v * pw[(1 / 2 : ℝ), v, hls_crossPt x] ≤
      (C₂ * C₂) * crossWeight L y x ^ (-(1 / 2 : ℝ)) := by
    intro y
    have h := dbl_pair_conv hC₂ (γ := 1 / 4) (by norm_num) h21 (hls_crossPt y) (hls_crossPt x)
    have e := dbl_cw_mul y x (1 / 4) (1 / 4)
    rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at e
    calc ∑ v : Site L, a y v * pw[(1 / 2 : ℝ), v, hls_crossPt x]
        = crossWeight L y x ^ (-(1 / 4 : ℝ)) * ∑ v : Site L, pw[(3 / 4 : ℝ), hls_crossPt y, v] *
          pw[(1 / 2 : ℝ), v, hls_crossPt x] := by
          rw [mul_sum]; exact sum_congr rfl fun v _ => by simp only [ha]; ring
      _ ≤ crossWeight L y x ^ (-(1 / 4 : ℝ)) *
          (C₂ * C₂ * pw[(1 / 4 : ℝ), hls_crossPt y, hls_crossPt x]) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (hcw y x).le _)
      _ = (C₂ * C₂) * crossWeight L y x ^ (-(1 / 2 : ℝ)) := by
        rw [← dbl_cw_pw y x (1 / 4), ← e]; ring
  have hBa : ∀ v : Site L, ∑ y : Site L, a y v * crossWeight L y x ^ (-(1 / 2 : ℝ)) ≤
      (2 * (C₃ * C₃)) * pw[(1 / 2 : ℝ), v, hls_crossPt x] := by
    intro v
    refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_)
      (dbl_sum_sites hC₃ h33 v (hls_crossPt x))
    have e := dbl_cw_mul y x (1 / 4) (1 / 2)
    rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, dbl_cw_pw y x (3 / 4)] at e
    simp only [ha]
    calc _ = pw[(3 / 4 : ℝ), hls_crossPt y, v] *
          (crossWeight L y x ^ (-(1 / 4 : ℝ)) * crossWeight L y x ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [e]
  -- second Schur test: pairs `v`, sites `w`
  have hAb : ∀ v : Site L, ∑ w : Site L, b v w * crossWeight L w u ^ (-(1 / 2 : ℝ)) ≤
      (2 * (C₃ * C₃)) * pw[(1 / 2 : ℝ), v, hls_crossPt u] := by
    intro v
    refine le_of_eq_of_le (sum_congr rfl fun w _ => ?_)
      (dbl_sum_sites hC₃ h33 v (hls_crossPt u))
    have e := dbl_cw_mul w u (1 / 4) (1 / 2)
    rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, dbl_cw_pw w u (3 / 4)] at e
    simp only [hb]
    rw [dbl_pw_comm v (hls_crossPt w)]
    calc _ = pw[(3 / 4 : ℝ), hls_crossPt w, v] *
          (crossWeight L w u ^ (-(1 / 4 : ℝ)) * crossWeight L w u ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [e]
  have hBb : ∀ w : Site L, ∑ v : Site L, b v w * pw[(1 / 2 : ℝ), v, hls_crossPt u] ≤
      (C₂ * C₂) * crossWeight L w u ^ (-(1 / 2 : ℝ)) := by
    intro w
    have h := dbl_pair_conv hC₂ (γ := 1 / 4) (by norm_num) h21 (hls_crossPt w) (hls_crossPt u)
    have e := dbl_cw_mul w u (1 / 4) (1 / 4)
    rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at e
    calc ∑ v : Site L, b v w * pw[(1 / 2 : ℝ), v, hls_crossPt u]
        = crossWeight L w u ^ (-(1 / 4 : ℝ)) * ∑ v : Site L, pw[(3 / 4 : ℝ), hls_crossPt w, v] *
          pw[(1 / 2 : ℝ), v, hls_crossPt u] := by
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          simp only [hb]
          rw [dbl_pw_comm v (hls_crossPt w)]
          ring
      _ ≤ crossWeight L w u ^ (-(1 / 4 : ℝ)) *
          (C₂ * C₂ * pw[(1 / 4 : ℝ), hls_crossPt w, hls_crossPt u]) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (hcw w u).le _)
      _ = (C₂ * C₂) * crossWeight L w u ^ (-(1 / 2 : ℝ)) := by
        rw [← dbl_cw_pw w u (1 / 4), ← e]; ring
  have hsa := dbl_schur (X := Site L) (Y := Site L) a ha0
    (fun y => crossWeight L y x ^ (-(1 / 2 : ℝ))) (fun v => pw[(1 / 2 : ℝ), v, hls_crossPt x])
    (fun v => by positivity) (A := C₂ * C₂) (B := 2 * (C₃ * C₃)) (by positivity) hAa hBa G
  have hsb := dbl_schur (X := Site L) (Y := Site L) b hb0
    (fun v => pw[(1 / 2 : ℝ), v, hls_crossPt u]) (fun w => crossWeight L w u ^ (-(1 / 2 : ℝ)))
    (fun w => Real.rpow_pos_of_pos (hcw w u) _) (A := 2 * (C₃ * C₃)) (B := C₂ * C₂)
    (by positivity) hAb hBb F
  calc _ ≤ ∑ y : Site L, (∑ v, a y v * G v) ^ 2 :=
        sum_le_sum fun y _ => pow_le_pow_left₀ (sum_nonneg fun w _ => mul_nonneg
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hcw y x).le _)
            (Real.rpow_nonneg (hcw y w).le _)) (Real.rpow_nonneg (hcw w u).le _)) (hF w))
          (hstep y) 2
    _ ≤ (C₂ * C₂) * (2 * (C₃ * C₃)) * ∑ v, G v ^ 2 := hsa
    _ ≤ (C₂ * C₂) * (2 * (C₃ * C₃)) * ((2 * (C₃ * C₃)) * (C₂ * C₂) * ∑ w, F w ^ 2) :=
        mul_le_mul_of_nonneg_left hsb (by positivity)
    _ = _ := by ring

end Core

/-! ### Lemma 6 [fr:real], (12.8) [fr:pert] -/

/-- The double weight of (12.8) [fr:pert] for the free kernel: `‖p_x A_* p_u‖_{2→2} ≤ C`
uniformly in the centres `x, u`, for every `z` with `0 < η`, `|α| + η ≤ r₀` and `η²L ≥ 1`. -/
theorem freeKernel_map_double : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ x u : Site L,
      MuBounded L z.im 2 2 C
        (weightedKernel L (colProfile L z x) (colProfile L z u) (freeKernel L z)) := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hprof⟩ := colProfile_le
  obtain ⟨C₃, hC₃, h33⟩ := hls_conv_pow (α := 3 / 4) (β := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, h21⟩ := hls_conv_pow (α := 3 / 4) (β := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  set D : ℝ := (C₂ * C₂ * (2 * (C₃ * C₃))) * (2 * (C₃ * C₃) * (C₂ * C₂)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨r₀, C₀ * D ^ (1 / 2 : ℝ) + 1, hr₀, by positivity, fun L _ z hz hr hL x u => ?_⟩
  set η : ℝ := z.im with hηdef
  have hR0 : 0 < kernelRatio z := div_pos (by positivity) hz
  -- the column profile is nonnegative and at most `(η ρ)^{−b}`
  have hp : ∀ (c y : Site L) (b : ℝ), b ∈ Set.Icc (1 / 32 : ℝ) (1 / 2) →
      0 ≤ colProfile L z c y ∧ colProfile L z c y ≤ (η * crossWeight L y c) ^ (-b) := by
    intro c y b hb
    have ht := mul_pos hz (dbl_cw_pos y c)
    have h := convProfile_bounds (kernelRatio z) hR0 (η * crossWeight L y c) ht b hb
    exact ⟨le_trans (le_min (Real.rpow_nonneg ht.le _) (inv_nonneg.2 ht.le)) h.1, h.2⟩
  set k : Site L → Site L → ℝ := fun y w => crossWeight L y x ^ (-(1 / 4 : ℝ)) *
    crossWeight L y w ^ (-(1 / 2 : ℝ)) * crossWeight L w u ^ (-(1 / 4 : ℝ)) with hk
  have hk0 : ∀ y w, 0 ≤ k y w := fun y w => by
    have := dbl_cw_pos y x; have := dbl_cw_pos y w; have := dbl_cw_pos w u
    simp only [hk]; positivity
  have hKk : ∀ y w, ‖weightedKernel L (colProfile L z x) (colProfile L z u) (freeKernel L z) y w‖ ≤
      (C₀ * η ^ (-1 : ℝ)) * k y w := by
    intro y w
    obtain ⟨px0, px⟩ := hp x y (1 / 4) ⟨by norm_num, by norm_num⟩
    obtain ⟨pu0, pu⟩ := hp u w (1 / 4) ⟨by norm_num, by norm_num⟩
    obtain ⟨-, pw⟩ := hp w y (1 / 2) ⟨by norm_num, by norm_num⟩
    have hF : ‖freeKernel L z y w‖ ≤ C₀ * (η * crossWeight L y w) ^ (-(1 / 2 : ℝ)) :=
      ((hprof L z hz hr hL w).1 y).trans (mul_le_mul_of_nonneg_left pw hC₀.le)
    have hyx := dbl_cw_pos y x
    have hyw := dbl_cw_pos y w
    have hwu := dbl_cw_pos w u
    simp only [weightedKernel, Matrix.of_apply]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg px0,
      Real.norm_of_nonneg pu0]
    calc colProfile L z x y * ‖freeKernel L z y w‖ * colProfile L z u w
        ≤ (η * crossWeight L y x) ^ (-(1 / 4 : ℝ)) *
          (C₀ * (η * crossWeight L y w) ^ (-(1 / 2 : ℝ))) *
          (η * crossWeight L w u) ^ (-(1 / 4 : ℝ)) := by gcongr
      _ = (C₀ * η ^ (-1 : ℝ)) * k y w := by
        rw [Real.mul_rpow hz.le hyx.le, Real.mul_rpow hz.le hyw.le, Real.mul_rpow hz.le hwu.le]
        have e : η ^ (-(1 / 4 : ℝ)) * η ^ (-(1 / 2 : ℝ)) * η ^ (-(1 / 4 : ℝ)) = η ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hz, ← Real.rpow_add hz]; norm_num
        simp only [hk]
        linear_combination (C₀ * (crossWeight L y x ^ (-(1 / 4 : ℝ)) *
          crossWeight L y w ^ (-(1 / 2 : ℝ)) * crossWeight L w u ^ (-(1 / 4 : ℝ)))) * e
  have hbd : ∀ F : Site L → ℝ, (∀ y, 0 ≤ F y) →
      ∑ y, (∑ w, k y w * F w) ^ (2 : ℝ) ≤ D * (∑ w, F w ^ (2 : ℝ)) ^ ((2 : ℝ) / 2) := by
    intro F hF
    have h := dbl_core hC₂ hC₃ (h33 L) (h21 L) x u F hF
    simp only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    exact h
  have h := hls_muBounded_of_count (p := 2) (q := 2) (by norm_num) (by norm_num) hz
    (c := C₀ * η ^ (-1 : ℝ)) (by positivity) hD0 _ k hk0 hKk hbd
  refine hls_muBounded_mono hz.le h ?_
  have e : η ^ (-1 : ℝ) * η ^ (1 + 1 / 2 - 1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hz]; norm_num
  have e' : C₀ * η ^ (-1 : ℝ) * η ^ (1 + 1 / 2 - 1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) =
      C₀ * D ^ (1 / 2 : ℝ) := by
    linear_combination (C₀ * D ^ (1 / 2 : ℝ)) * e
  rw [e']
  linarith

end Anderson2D.Free
