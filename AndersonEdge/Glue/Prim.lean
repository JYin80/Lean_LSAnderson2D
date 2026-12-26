module

public import Anderson2D.Host.Entrance
public import AndersonEdge.Glue.Local
public import AndersonEdge.Sets.RankCount

/-!
# One primary square at the warm endpoint

§25.3 [sub:common-path-3]: the bounds of Proposition 19 [pr:warm] at `s_w` in the units of the
comparison of host and primary squares, `K = u/Y`, `β = Y²γu^{−60}` and energy `0`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Spatial
open Anderson2D.Assign Anderson2D.Free Anderson2D.PathWarm Anderson2D.Evol

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} [NeZero l]

/-- A primary matrix `H` with its root `ν` at `s_w`, §25.3 [sub:common-path-3], with the constants
`c` of the run and the form constants `am, ap`. -/
structure PrimEnd (K β : ℝ) (w : ℂ) (𝔟 : ℝ) (c : PrimCst) (Mo : ℕ) (am ap : ℝ) {ι : Type}
    {kk : ι → ℕ} (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (H : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) : Prop where
  /-- The positive root of a real symmetric matrix. -/
  root : RealSym H ∧ IsPositiveRoot H 0 β ν
  /-- The field is close to the center. -/
  near : ∀ x, ‖ν x - w‖ ≤ 𝔟 ^ (-c.ϑ)
  /-- The gap. -/
  gap : AnalyticGap (analyticQ (Host.green H β ν) β) (𝔟 ^ (-(dExp / 10000)))
  /-- The moments and the weighted mixed norms of every order at most `M_o`. -/
  spatial : ∀ 𝔅 𝔙 : Finset ℕ, 𝔅 ⊆ Finset.range (Mo + 1) → 𝔙 ⊆ Finset.range (Mo + 1) →
    Host.SpatialBounds (Host.resp K β H ν) 𝔅 𝔙 c.Cm c.Cv
  /-- The form comparison with every partition of the diffusion length. -/
  form : ∀ G : CellGrid l, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
    Host.FormEquiv (SpatialData.ofResp (Host.resp K β H ν)) G am ap
  /-- The passive diagonal at every width. -/
  passive : PassiveDiagLine (Host.resp K β H ν) c.CP
  /-- (17.3) [eq:W3] and (20.5) [eq:L6] on all the lists. -/
  lists : ∀ i, ListOut (Host.resp K β H ν) (S₀ i) c.cw c.Cw

section Helpers

open Anderson2D.Fourier

/-! ### Characters and the free kernel -/

private theorem primAux_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem primAux_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem primAux_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem primAux_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem primAux_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

private theorem primAux_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x :=
    by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [primAux_phase_negk, dispersion_neg]

private theorem primAux_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← primAux_F_neg z (a - b)]
  simp [freeKernel]

private theorem primAux_ratio (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).β / (clData E u γ Y p ν).m = Y ^ 3 * γ / u * Real.exp (-p.2) := by
  simp only [clData, remVar]
  rw [div_div_eq_mul_div]
  ring

private theorem primAux_ratio_zero (E u γ : ℝ) (m : ℂ) :
    (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m = symScale u γ m := by
  rw [primAux_ratio]
  simp [symScale]

/-- Parseval: `∑_k |f̂_k|² = l² ∑_x f_x²`. -/
private theorem primAux_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := sum_norm_sq_fourier (L := l) (fun k => (f k : ℂ)) 0
  have e : ∀ b : Site l, ∑ k, phase l k (0 - b) * (f k : ℂ) =
      ∑ x, (f x : ℂ) * phase l (-b) x := fun b =>
    Finset.sum_congr rfl fun k _ => by rw [zero_sub, mul_comm, primAux_phase_comm]
  simp only [e, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at h
  have e2 : ∑ b : Site l, ‖∑ x, (f x : ℂ) * phase l (-b) x‖ ^ 2 =
      ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun b => by simp only [Equiv.neg_apply]
  have hn : ‖((l : ℂ) ^ 2)⁻¹‖ = ((l : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  rw [e2, hn] at h
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp at h
  linear_combination h

/-! ### Cyclic distances and translations -/

private theorem primAux_cd_eq (j : ZMod l) :
    j = ((Anderson2D.cyclicDist j 0 : ℕ) : ZMod l) ∨ j =
        -((Anderson2D.cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold Anderson2D.cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem primAux_cd_zero (j : ZMod l) (h : Anderson2D.cyclicDist j 0 = 0) : j = 0 := by
  rcases primAux_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem primAux_sum_val (F : ℕ → ℝ) : ∑ j : ZMod l, F j.val = ∑ d ∈ Finset.range l, F d :=
    by
  obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  subst hn
  exact Fin.sum_univ_eq_sum_range F (n + 1)

private theorem primAux_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (Anderson2D.cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (Anderson2D.cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : Anderson2D.cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases primAux_cd_eq j with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hd, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hd, e.symm⟩)
  rw [Finset.sum_boole]
  have hc : ((Finset.univ.filter fun j : ZMod l => (Anderson2D.cyclicDist j 0 : ℝ) ≤ R).card : ℝ) ≤
      S.card := by exact_mod_cast Finset.card_le_card hsub
  have hS2 : (S.card : ℝ) ≤ 2 * (⌊R⌋₊ + 1) := by
    have := Finset.card_union_le ((Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)))
      ((Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)))
    have h1 := Finset.card_image_le (s := Finset.range (⌊R⌋₊ + 1)) (f := fun d : ℕ => (d : ZMod l))
    have h2 := Finset.card_image_le (s := Finset.range (⌊R⌋₊ + 1))
      (f := fun d : ℕ => -(d : ZMod l))
    simp only [Finset.card_range] at h1 h2
    have : S.card ≤ 2 * (⌊R⌋₊ + 1) := by rw [hS]; omega
    exact_mod_cast this
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  linarith

omit [NeZero l] in
private theorem primAux_cd_sub (x y : ZMod l) : Anderson2D.cyclicDist x y =
    Anderson2D.cyclicDist (x - y) 0 := by
  simp only [Anderson2D.cyclicDist, sub_zero, zero_sub, neg_sub]

private theorem primAux_cd_eq_zero {x y : ZMod l} (h : Anderson2D.cyclicDist x y = 0) : x = y := by
  rw [primAux_cd_sub] at h
  exact sub_eq_zero.1 (primAux_cd_zero _ h)

omit [NeZero l] in
private theorem primAux_cd_comm (x y : ZMod l) : Anderson2D.cyclicDist x y =
    Anderson2D.cyclicDist y x := by
  simp only [Anderson2D.cyclicDist, min_comm]

omit [NeZero l] in
private theorem primAux_cd_int (z : ℤ) : Anderson2D.cyclicDist ((z : ZMod l)) 0 ≤ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp only [Int.cast_natCast, Int.natAbs_natCast, Anderson2D.cyclicDist, sub_zero]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  · simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      Anderson2D.cyclicDist,
      zero_sub, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _

private theorem primAux_cd_lift (x : ZMod l) :
    ∃ z : ℤ, (z : ZMod l) = x ∧ z.natAbs = Anderson2D.cyclicDist x 0 := by
  rcases primAux_cd_eq x with h | h
  · exact ⟨(Anderson2D.cyclicDist x 0 : ℤ), by rw [Int.cast_natCast]; exact h.symm,
      Int.natAbs_natCast _⟩
  · exact ⟨-(Anderson2D.cyclicDist x 0 : ℤ), by rw [Int.cast_neg, Int.cast_natCast]; exact h.symm,
      by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

private theorem primAux_cd_add (x y : ZMod l) :
    Anderson2D.cyclicDist (x + y) 0 ≤ Anderson2D.cyclicDist x 0 + Anderson2D.cyclicDist y 0 := by
  obtain ⟨zx, hx, hzx⟩ := primAux_cd_lift x
  obtain ⟨zy, hy, hzy⟩ := primAux_cd_lift y
  have h := primAux_cd_int (l := l) (zx + zy)
  rw [Int.cast_add, hx, hy] at h
  exact h.trans ((Int.natAbs_add_le _ _).trans (by rw [hzx, hzy]))

private theorem primAux_cd_tri (x y z : ZMod l) :
    Anderson2D.cyclicDist x z ≤ Anderson2D.cyclicDist x y + Anderson2D.cyclicDist y z := by
  rw [primAux_cd_sub x z, primAux_cd_sub x y, primAux_cd_sub y z]
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact primAux_cd_add _ _

private theorem primAux_arc_dist (a x y : ZMod l) (len : ℕ) (hx : (x - a).val < len)
    (hy : (y - a).val < len) : Anderson2D.cyclicDist x y + 1 ≤ len := by
  set u := (x - a).val with hu
  set v := (y - a).val with hv
  have hxu : x - a = (u : ZMod l) := (ZMod.natCast_zmod_val (x - a)).symm
  have hyv : y - a = (v : ZMod l) := (ZMod.natCast_zmod_val (y - a)).symm
  rcases le_total v u with h | h
  · have e : x - y = ((u - v : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← hxu, ← hyv]; ring
    have := primAux_cd_int (l := l) ((u - v : ℕ) : ℤ)
    rw [Int.cast_natCast, Int.natAbs_natCast, ← e, ← primAux_cd_sub] at this
    omega
  · have e : y - x = ((v - u : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← hxu, ← hyv]; ring
    have := primAux_cd_int (l := l) ((v - u : ℕ) : ℤ)
    rw [Int.cast_natCast, Int.natAbs_natCast, ← e, ← primAux_cd_sub, primAux_cd_comm] at this
    omega

private theorem primAux_char_int (z : ℤ) :
    ‖1 - ZMod.stdAddChar ((z : ZMod l))‖ ≤ 2 * Real.pi * z.natAbs / l := by
  rw [ZMod.stdAddChar_coe, norm_sub_rev]
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have e : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (l : ℂ)) =
      Complex.I * ((2 * Real.pi * z / l : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hl,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Nat.cast_natAbs, Int.cast_abs]

private theorem primAux_char_norm (x : ZMod l) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private theorem primAux_phase_le (k h : Site l) (R : ℝ) (h1 : (Anderson2D.cyclicDist h.1 0 : ℝ) ≤ R)
    (h2 : (Anderson2D.cyclicDist h.2 0 : ℝ) ≤ R) :
    ‖1 - phase l k h‖ ^ 2 ≤ 2 * R ^ 2 * freqNorm l k ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  obtain ⟨zk1, hk1, ek1⟩ := primAux_cd_lift k.1
  obtain ⟨zk2, hk2, ek2⟩ := primAux_cd_lift k.2
  obtain ⟨zh1, hh1, eh1⟩ := primAux_cd_lift h.1
  obtain ⟨zh2, hh2, eh2⟩ := primAux_cd_lift h.2
  set a1 : ℝ := (Anderson2D.cyclicDist k.1 0 : ℝ)
  set a2 : ℝ := (Anderson2D.cyclicDist k.2 0 : ℝ)
  set n1 : ℝ := (Anderson2D.cyclicDist h.1 0 : ℝ)
  set n2 : ℝ := (Anderson2D.cyclicDist h.2 0 : ℝ)
  have ha1 : 0 ≤ a1 := Nat.cast_nonneg _
  have ha2 : 0 ≤ a2 := Nat.cast_nonneg _
  have hn1 : 0 ≤ n1 := Nat.cast_nonneg _
  have hR : 0 ≤ R := hn1.trans h1
  have e1 : k.1 * h.1 = ((zk1 * zh1 : ℤ) : ZMod l) := by rw [Int.cast_mul, hk1, hh1]
  have e2 : k.2 * h.2 = ((zk2 * zh2 : ℤ) : ZMod l) := by rw [Int.cast_mul, hk2, hh2]
  have b1 := primAux_char_int (l := l) (zk1 * zh1)
  have b2 := primAux_char_int (l := l) (zk2 * zh2)
  rw [← e1, Int.natAbs_mul, ek1, eh1] at b1
  rw [← e2, Int.natAbs_mul, ek2, eh2] at b2
  push_cast at b1 b2
  have hsplit : ‖1 - phase l k h‖ ≤ ‖1 - ZMod.stdAddChar (k.1 * h.1)‖ +
      ‖1 - ZMod.stdAddChar (k.2 * h.2)‖ := by
    have e : (1 : ℂ) - phase l k h = (1 - ZMod.stdAddChar (k.1 * h.1)) +
        ZMod.stdAddChar (k.1 * h.1) * (1 - ZMod.stdAddChar (k.2 * h.2)) := by
      simp only [phase]; ring
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, primAux_char_norm, one_mul]
  have hb : ‖1 - phase l k h‖ ≤ 2 * Real.pi / l * (R * (a1 + a2)) := by
    have : 2 * Real.pi * (a1 * n1) / l + 2 * Real.pi * (a2 * n2) / l ≤
        2 * Real.pi / l * (R * (a1 + a2)) := by
      rw [← add_div, div_le_iff₀ hl]
      have hpi := Real.pi_pos
      have : a1 * n1 + a2 * n2 ≤ R * (a1 + a2) := by nlinarith
      field_simp
      nlinarith
    linarith
  have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l) ^ 2 * (a1 ^ 2 + a2 ^ 2) := by
    unfold freqNorm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hfn]
  have h0 : 0 ≤ ‖1 - phase l k h‖ := norm_nonneg _
  calc ‖1 - phase l k h‖ ^ 2 ≤ (2 * Real.pi / l * (R * (a1 + a2))) ^ 2 :=
        pow_le_pow_left₀ h0 hb 2
    _ ≤ 2 * R ^ 2 * ((2 * Real.pi / l) ^ 2 * (a1 ^ 2 + a2 ^ 2)) := by
        have : (a1 + a2) ^ 2 ≤ 2 * (a1 ^ 2 + a2 ^ 2) := by nlinarith [sq_nonneg (a1 - a2)]
        have hq : 0 ≤ (2 * Real.pi / l) ^ 2 * R ^ 2 := by positivity
        nlinarith

private theorem primAux_phase_two (k h : Site l) : ‖1 - phase l k h‖ ^ 2 ≤ 4 := by
  have : ‖1 - phase l k h‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, primAux_phase_norm]; norm_num
  have h0 := norm_nonneg (1 - phase l k h)
  nlinarith

private theorem primAux_shift_hat (f : Site l → ℝ) (h k : Site l) :
    ∑ a, (((f a - f (a - h) : ℝ)) : ℂ) * phase l k a =
      (1 - phase l k h) * ∑ a, (f a : ℂ) * phase l k a := by
  have e : ∑ a, (f (a - h) : ℂ) * phase l k a = phase l k h * ∑ a, (f a : ℂ) * phase l k a := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun a => ?_
    have : phase l k a = phase l k (a - h) * phase l k h := by
      rw [← primAux_phase_add, sub_add_cancel]
    simp only [Equiv.subRight_apply, this]
    ring
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, e]
  ring

private theorem primAux_shift_sq (f : Site l → ℝ) (h : Site l) :
    ∑ a, (f a - f (a - h)) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖1 - phase l k h‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hp := primAux_parseval (fun a => f a - f (a - h))
  simp only [primAux_shift_hat, norm_mul, mul_pow] at hp
  rw [hp, ← mul_assoc, inv_mul_cancel₀ (primAux_l2 (l := l)).ne', one_mul]

omit [NeZero l] in
private theorem primAux_td_sub (a b : Site l) : Anderson2D.torusDist a b =
    Anderson2D.torusDist (a - b) 0 := by
  simp only [Anderson2D.torusDist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  rw [primAux_cd_sub a.1, primAux_cd_sub a.2]

private theorem primAux_ball_count (R : ℝ) (hR : 0 ≤ R) :
    ∑ h : Site l, (if (Anderson2D.torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤
        4 * (R + 1) ^ 2 := by
  have hle : ∀ h : Site l, (if (Anderson2D.torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0) =
      (if (Anderson2D.cyclicDist h.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (Anderson2D.cyclicDist h.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := by
    intro h
    simp only [Anderson2D.torusDist, Prod.fst_zero, Prod.snd_zero, Nat.cast_max, max_le_iff]
    split_ifs <;> simp_all
  have h1 := primAux_count_cd (l := l) R hR
  have h0 : 0 ≤ ∑ j : ZMod l, (if (Anderson2D.cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  calc _ = ∑ h : Site l, (if (Anderson2D.cyclicDist h.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (Anderson2D.cyclicDist h.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun h _ => hle h
    _ = (∑ j : ZMod l, (if (Anderson2D.cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (2 * (R + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * (R + 1) ^ 2 := by ring

private theorem primAux_pair_le (R : ℝ) (hR : 0 ≤ R) (f : Site l → ℝ) :
    (∑ a, ∑ b, if (Anderson2D.torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) ≤
      4 * (R + 1) ^ 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
  set ι : Site l → ℝ := fun h => if (Anderson2D.torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0 with hι
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hF
  set S : ℝ := ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) * F k with hS
  have hre : ∀ a, (∑ b, if (Anderson2D.torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) =
      ∑ h, ι h * (f a - f (a - h)) ^ 2 := by
    intro a
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, hι, ← primAux_td_sub, ite_mul, one_mul,
        zero_mul]
  have hh : ∀ h, ι h * ∑ a, (f a - f (a - h)) ^ 2 ≤ ι h * S := by
    intro h
    simp only [hι]
    split_ifs with hd
    · rw [one_mul, one_mul, primAux_shift_sq, hS]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hd' : max (Anderson2D.cyclicDist h.1 0 : ℝ) (Anderson2D.cyclicDist h.2 0 : ℝ) ≤ R := by
        simpa [Anderson2D.torusDist] using hd
      exact le_min (primAux_phase_two k h)
        (primAux_phase_le k h R ((le_max_left _ _).trans hd') ((le_max_right _ _).trans hd'))
    · simp
  have hS0 : 0 ≤ S := by
    rw [hS]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _))
    exact le_min (by norm_num) (by positivity)
  calc (∑ a, ∑ b, if (Anderson2D.torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) =
        ∑ h, ι h * ∑ a, (f a - f (a - h)) ^ 2 := by
        simp only [hre, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ h, ι h * S := Finset.sum_le_sum fun h _ => hh h
    _ = (∑ h, ι h) * S := by rw [Finset.sum_mul]
    _ ≤ 4 * (R + 1) ^ 2 * S := mul_le_mul_of_nonneg_right (primAux_ball_count R hR) hS0

/-! ### Cells of a comparable grid -/

private theorem primAux_arc_card {k : ℕ} (cz : ZMod l → Fin k) (i : Fin k) (a : ZMod l) (len : ℕ)
    (hlen : len ≤ l) (hmem : ∀ t, cz t = i ↔ (t - a).val < len) :
    ∑ t : ZMod l, (if cz t = i then (1 : ℝ) else 0) = len := by
  have e1 : ∑ t : ZMod l, (if cz t = i then (1 : ℝ) else 0) =
      ∑ w : ZMod l, (if w.val < len then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ fun t => by simp only [Equiv.subRight_apply, hmem]
  rw [e1]
  refine (primAux_sum_val (fun d => if d < len then (1 : ℝ) else 0)).trans ?_
  rw [Finset.sum_boole]
  have : (Finset.range l).filter (fun d => d < len) = Finset.range len := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

private theorem primAux_same_arc {k : ℕ} (cz : ZMod l → Fin k) (κm κp ℓ : ℝ)
    (h : ArcComparable cz κm κp ℓ) (x y : ZMod l) (hxy : cz x = cz y) :
    (Anderson2D.cyclicDist x y : ℝ) + 1 ≤ κp * ℓ := by
  obtain ⟨a, len, -, -, hmem, -, hup⟩ := h (cz x)
  have hx := (hmem x).1 rfl
  have hy := (hmem y).1 hxy.symm
  have := primAux_arc_dist a x y len hx hy
  have : ((Anderson2D.cyclicDist x y + 1 : ℕ) : ℝ) ≤ len := by exact_mod_cast this
  push_cast at this
  linarith

private theorem primAux_cell_count (G : CellGrid l) (κm κp ℓ : ℝ) (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) : ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧
      (κm * ℓ ≤ n₁ ∨ n₁ = l) ∧ (n₁ : ℝ) ≤ κp * ℓ ∧ (κm * ℓ ≤ n₂ ∨ n₂ = l) ∧
      (n₂ : ℝ) ≤ κp * ℓ ∧ ∑ a : Site l, (if G.cell a = I then (1 : ℝ) else 0) = n₁ * n₂ := by
  obtain ⟨a₁, n₁, hn₁, hl₁, hm₁, hlo₁, hup₁⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, hn₂, hl₂, hm₂, hlo₂, hup₂⟩ := hG.2 I.2
  refine ⟨n₁, n₂, hn₁, hn₂, hlo₁, hup₁, hlo₂, hup₂, ?_⟩
  have e : ∀ a : Site l, (if G.cell a = I then (1 : ℝ) else 0) =
      (if G.cx a.1 = I.1 then (1 : ℝ) else 0) * (if G.cy a.2 = I.2 then (1 : ℝ) else 0) := by
    intro a
    simp only [CellGrid.cell, Prod.ext_iff]
    split_ifs <;> simp_all
  calc _ = ∑ a : Site l, (if G.cx a.1 = I.1 then (1 : ℝ) else 0) *
        (if G.cy a.2 = I.2 then (1 : ℝ) else 0) := Finset.sum_congr rfl fun a _ => e a
    _ = (∑ t : ZMod l, (if G.cx t = I.1 then (1 : ℝ) else 0)) *
        ∑ t : ZMod l, (if G.cy t = I.2 then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := by rw [primAux_arc_card _ _ _ _ hl₁ hm₁, primAux_arc_card _ _ _ _ hl₂ hm₂]

private theorem primAux_jensen {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) :
    ((∑ i, w i * x i) / ∑ i, w i) ^ 2 ≤ (∑ i, w i * x i ^ 2) / ∑ i, w i := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun i => w i * x i)
    (f := w) (g := fun i => w i * x i ^ 2) (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  rw [div_pow, div_le_div_iff₀ (by positivity) hW]
  nlinarith [mul_le_mul_of_nonneg_right h hW.le]

private theorem primAux_form_le (G : CellGrid l) (mass f : Site l → ℝ) (hi mlo R : ℝ)
    (hmlo : 0 < mlo) (hm0 : ∀ x, 0 ≤ mass x) (hhi : ∀ x, mass x ≤ hi)
    (hcm : ∀ I, mlo ≤ G.cellMass mass I)
    (hsame : ∀ a b, G.cell a = G.cell b → (Anderson2D.torusDist a b : ℝ) ≤ R)
    (hadj : ∀ a b, G.Adj (G.cell a) (G.cell b) → (Anderson2D.torusDist a b : ℝ) ≤ R) :
    G.form mass f ≤ (hi ^ 2 / mlo + hi ^ 2 / mlo ^ 2) *
      ∑ a, ∑ b, if (Anderson2D.torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0 := by
  classical
  set T : Site l → Site l → ℝ := fun a b =>
    if (Anderson2D.torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0 with hT
  have hT0 : ∀ a b, 0 ≤ T a b := fun a b => by simp only [hT]; split_ifs <;> positivity
  set w : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I a => if G.cell a = I then mass a else 0
    with hw
  have hw0 : ∀ I a, 0 ≤ w I a := fun I a => by simp only [hw]; split_ifs <;> simp [hm0]
  have hwhi : ∀ I a, w I a ≤ hi * (if G.cell a = I then (1 : ℝ) else 0) := fun I a => by
    simp only [hw]; split_ifs <;> simp [hhi]
  have hW : ∀ I, G.cellMass mass I = ∑ a, w I a := fun I => rfl
  have hWpos : ∀ I, 0 < ∑ a, w I a := fun I => by rw [← hW]; exact hmlo.trans_le (hcm I)
  have hmean : ∀ I, G.cellMean mass f I = (∑ a, w I a * f a) / ∑ a, w I a := fun I => by
    simp only [CellGrid.cellMean, hW, hw, ite_mul, zero_mul]
  have hhi0 : 0 ≤ hi := (hm0 0).trans (hhi 0)
  -- the cells
  have hin : ∀ a, mass a * (f a - G.cellMean mass f (G.cell a)) ^ 2 ≤
      hi ^ 2 / mlo * ∑ b, T a b := by
    intro a
    set I := G.cell a
    have e : f a - G.cellMean mass f I = (∑ b, w I b * (f a - f b)) / ∑ b, w I b := by
      rw [hmean, eq_div_iff (hWpos I).ne', sub_mul, div_mul_cancel₀ _ (hWpos I).ne']
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hj := primAux_jensen (w I) (fun b => f a - f b) (hw0 I) (hWpos I)
    rw [← e] at hj
    have hnum : ∑ b, w I b * (f a - f b) ^ 2 ≤ hi * ∑ b, T a b := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : G.cell b = I
      · have := hsame a b hb.symm
        simp only [hw, hb, ↓reduceIte, hT, this]
        exact mul_le_mul_of_nonneg_right (hhi b) (sq_nonneg _)
      · simp only [hw, hb, ↓reduceIte, zero_mul]
        exact mul_nonneg hhi0 (hT0 a b)
    have hWI := hcm I
    rw [hW] at hWI
    calc mass a * (f a - G.cellMean mass f I) ^ 2 ≤ hi * ((∑ b, w I b * (f a - f b) ^ 2) /
          ∑ b, w I b) := mul_le_mul (hhi a) hj (sq_nonneg _) hhi0
      _ ≤ hi * (hi * (∑ b, T a b) / mlo) := by
          refine mul_le_mul_of_nonneg_left (div_le_div₀ ?_ hnum hmlo hWI) hhi0
          exact mul_nonneg hhi0 (Finset.sum_nonneg fun b _ => hT0 a b)
      _ = hi ^ 2 / mlo * ∑ b, T a b := by ring
  -- neighbouring cells
  have hnb : ∀ I J, G.Adj I J → (G.cellMean mass f I - G.cellMean mass f J) ^ 2 ≤
      hi ^ 2 / mlo ^ 2 * ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
        (if G.cell b = J then (1 : ℝ) else 0) * T a b := by
    intro I J hIJ
    set v : Site l × Site l → ℝ := fun p => w I p.1 * w J p.2 with hv
    have hv0 : ∀ p, 0 ≤ v p := fun p => mul_nonneg (hw0 I p.1) (hw0 J p.2)
    have hsv : ∑ p, v p = (∑ a, w I a) * ∑ b, w J b := by
      rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    have hvpos : 0 < ∑ p, v p := by rw [hsv]; exact mul_pos (hWpos I) (hWpos J)
    have e : G.cellMean mass f I - G.cellMean mass f J =
        (∑ p, v p * (f p.1 - f p.2)) / ∑ p, v p := by
      have h1 := (hWpos I).ne'
      have h2 := (hWpos J).ne'
      have hnum : ∑ p, v p * (f p.1 - f p.2) =
          (∑ a, w I a * f a) * (∑ b, w J b) - (∑ a, w I a) * (∑ b, w J b * f b) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hv]
        ring
      rw [hmean, hmean, hsv, hnum, div_sub_div _ _ h1 h2]
    have hj := primAux_jensen v (fun p => f p.1 - f p.2) hv0 hvpos
    rw [← e] at hj
    have hnum : ∑ p, v p * (f p.1 - f p.2) ^ 2 ≤ hi ^ 2 * ∑ a, ∑ b,
        (if G.cell a = I then (1 : ℝ) else 0) * (if G.cell b = J then (1 : ℝ) else 0) * T a b := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases ha : G.cell a = I
      · by_cases hb : G.cell b = J
        · have := hadj a b (by rw [ha, hb]; exact hIJ)
          simp only [hv, hw, ha, hb, ↓reduceIte, hT, this, one_mul]
          have := mul_le_mul (hhi a) (hhi b) (hm0 b) hhi0
          nlinarith [sq_nonneg (f a - f b)]
        · simp [hv, hw, hb]
      · simp [hv, hw, ha]
    have hvl : mlo ^ 2 ≤ ∑ p, v p := by
      rw [hsv, sq]
      have h1 := hcm I
      have h2 := hcm J
      rw [hW] at h1 h2
      exact mul_le_mul h1 h2 hmlo.le (hWpos I).le
    have hS0 : 0 ≤ ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
        (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (by split_ifs <;> norm_num) (hT0 a b)
    calc _ ≤ (∑ p, v p * (f p.1 - f p.2) ^ 2) / ∑ p, v p := hj
      _ ≤ (hi ^ 2 * ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
            (if G.cell b = J then (1 : ℝ) else 0) * T a b) / mlo ^ 2 :=
          div_le_div₀ (mul_nonneg (sq_nonneg _) hS0) hnum (by positivity) hvl
      _ = _ := by ring
  -- the exchange of the cell sums
  have hex : ∑ I, ∑ J, ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
      (if G.cell b = J then (1 : ℝ) else 0) * T a b = ∑ a, ∑ b, T a b := by
    calc _ = ∑ I, ∑ a, ∑ J, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
          Finset.sum_congr rfl fun I _ => Finset.sum_comm
      _ = ∑ a, ∑ I, ∑ J, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b := Finset.sum_comm
      _ = ∑ a, ∑ I, ∑ b, ∑ J, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun I _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ I, ∑ J, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single (G.cell a) (fun I _ hI => by simp [Ne.symm hI]) (by simp),
            Finset.sum_eq_single (G.cell b) (fun J _ hJ => by simp [Ne.symm hJ]) (by simp)]
          simp
  have hP0 : 0 ≤ ∑ a, ∑ b, T a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hT0 a b
  unfold CellGrid.form
  have h1 : ∑ a, mass a * (f a - G.cellMean mass f (G.cell a)) ^ 2 ≤
      hi ^ 2 / mlo * ∑ a, ∑ b, T a b := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => hin a
  have h2 : (∑ I, ∑ I', if G.Adj I I' then
      (G.cellMean mass f I - G.cellMean mass f I') ^ 2 else 0) ≤
      hi ^ 2 / mlo ^ 2 * ∑ a, ∑ b, T a b := by
    rw [← hex, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    split_ifs with hIJ
    · exact hnb I J hIJ
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (by split_ifs <;> norm_num) (hT0 a b))
  have : (hi ^ 2 / mlo + hi ^ 2 / mlo ^ 2) * ∑ a, ∑ b, T a b =
      hi ^ 2 / mlo * (∑ a, ∑ b, T a b) + hi ^ 2 / mlo ^ 2 * ∑ a, ∑ b, T a b := by ring
  rw [this]
  linarith

private theorem primAux_min_le (K y : ℝ) (hK : 0 ≤ K) (hy : 0 ≤ y) :
    min 4 (K * y) ≤ (4 + K) * min 1 y := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by nlinarith)
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)

/-! ### The cell form below the lower bound of the heat form -/

/-- Cell masses for masses in `[h/4, 4h]` on a grid comparable to `ℓ = h^{−1/2}`. -/
private theorem primAux_cellMass (G : CellGrid l) (mass : Site l → ℝ) {h ℓ : ℝ} (hh : 0 < h)
    (hhℓ : h * ℓ ^ 2 = 1) (hℓ : 0 < ℓ) (hℓl : ℓ ≤ l)
    (hmass : ∀ x, h / 4 ≤ mass x ∧ mass x ≤ 4 * h) (hG : G.Comparable (1 / 3) 1 ℓ)
    (I : Fin G.k₁ × Fin G.k₂) :
    1 / 36 ≤ G.cellMass mass I ∧ G.cellMass mass I ≤ 4 := by
  obtain ⟨n₁, n₂, -, -, hlo₁, hup₁, hlo₂, hup₂, hcnt⟩ := primAux_cell_count G (1 / 3) 1 ℓ hG I
  have hlow : ∀ n : ℕ, (1 / 3 * ℓ ≤ n ∨ n = l) → ℓ / 3 ≤ n := by
    intro n hn
    rcases hn with h1 | h1
    · linarith
    · rw [h1]; linarith
  have h1 := hlow n₁ hlo₁
  have h2 := hlow n₂ hlo₂
  have hn : ℓ / 3 * (ℓ / 3) ≤ (n₁ : ℝ) * n₂ :=
    mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  have hn' : (n₁ : ℝ) * n₂ ≤ ℓ * ℓ := by
    rw [one_mul] at hup₁ hup₂
    exact mul_le_mul hup₁ hup₂ (Nat.cast_nonneg _) hℓ.le
  unfold CellGrid.cellMass
  constructor
  · calc (1 : ℝ) / 36 = h / 4 * (ℓ / 3 * (ℓ / 3)) := by linear_combination (-1 / 36) * hhℓ
      _ ≤ h / 4 * (n₁ * n₂) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = ∑ a : Site l, h / 4 * (if G.cell a = I then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, hcnt]
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
          split_ifs
          · rw [mul_one]; exact (hmass a).1
          · rw [mul_zero]
  · calc ∑ a : Site l, (if G.cell a = I then mass a else 0) ≤
          ∑ a : Site l, 4 * h * (if G.cell a = I then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun a _ => by
            split_ifs
            · rw [mul_one]; exact (hmass a).2
            · rw [mul_zero]
      _ = 4 * h * (n₁ * n₂) := by rw [← Finset.mul_sum, hcnt]
      _ ≤ 4 * h * (ℓ * ℓ) := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ = 4 := by linear_combination 4 * hhℓ

/-- Masses in `[h/4, 4h]`, a grid comparable to `ℓ = h^{−1/2} ≥ 1`: the grid form is at most a
multiple of `h l⁻² ∑_k min(1, |ξ_k|²/h) |f̂_k|²`. -/
private theorem primAux_lower (G : CellGrid l) (mass f : Site l → ℝ) {h ℓ : ℝ} (hh : 0 < h)
    (hhℓ : h * ℓ ^ 2 = 1) (hℓ : 1 ≤ ℓ) (hℓl : ℓ ≤ l)
    (hmass : ∀ x, h / 4 ≤ mass x ∧ mass x ≤ 4 * h) (hG : G.Comparable (1 / 3) 1 ℓ) :
    G.form mass f ≤ 9206784 * (h * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2)) := by
  have hℓ0 : 0 < ℓ := by linarith
  set R : ℝ := 2 * ℓ with hR
  have hR0 : 0 ≤ R := by positivity
  have hsame : ∀ a b, G.cell a = G.cell b → (Anderson2D.torusDist a b : ℝ) ≤ R := by
    intro a b hab
    simp only [CellGrid.cell, Prod.ext_iff] at hab
    have h1 := primAux_same_arc G.cx (1 / 3) 1 ℓ hG.1 a.1 b.1 hab.1
    have h2 := primAux_same_arc G.cy (1 / 3) 1 ℓ hG.2 a.2 b.2 hab.2
    simp only [Anderson2D.torusDist, Nat.cast_max, max_le_iff]
    constructor <;> linarith
  have hadj : ∀ a b, G.Adj (G.cell a) (G.cell b) → (Anderson2D.torusDist a b : ℝ) ≤ R := by
    intro a b ⟨_, a', b', ha', hb', hd⟩
    simp only [CellGrid.cell, Prod.ext_iff] at ha' hb'
    have hd1 : (Anderson2D.cyclicDist a'.1 b'.1 : ℝ) ≤ 1 := by
      have : Anderson2D.cyclicDist a'.1 b'.1 ≤ 1 := hd ▸ le_max_left _ _
      exact_mod_cast this
    have hd2 : (Anderson2D.cyclicDist a'.2 b'.2 : ℝ) ≤ 1 := by
      have : Anderson2D.cyclicDist a'.2 b'.2 ≤ 1 := hd ▸ le_max_right _ _
      exact_mod_cast this
    have t1 : (Anderson2D.cyclicDist a.1 b.1 : ℝ) ≤ Anderson2D.cyclicDist a.1 a'.1 +
        Anderson2D.cyclicDist a'.1 b'.1 +
        Anderson2D.cyclicDist b'.1 b.1 := by
      have u1 := primAux_cd_tri a.1 a'.1 b.1
      have u2 := primAux_cd_tri a'.1 b'.1 b.1
      exact_mod_cast (by omega : Anderson2D.cyclicDist a.1 b.1 ≤
        Anderson2D.cyclicDist a.1 a'.1 + Anderson2D.cyclicDist a'.1 b'.1 +
            Anderson2D.cyclicDist b'.1 b.1)
    have t2 : (Anderson2D.cyclicDist a.2 b.2 : ℝ) ≤ Anderson2D.cyclicDist a.2 a'.2 +
        Anderson2D.cyclicDist a'.2 b'.2 +
        Anderson2D.cyclicDist b'.2 b.2 := by
      have u1 := primAux_cd_tri a.2 a'.2 b.2
      have u2 := primAux_cd_tri a'.2 b'.2 b.2
      exact_mod_cast (by omega : Anderson2D.cyclicDist a.2 b.2 ≤
        Anderson2D.cyclicDist a.2 a'.2 + Anderson2D.cyclicDist a'.2 b'.2 +
            Anderson2D.cyclicDist b'.2 b.2)
    have s1 := primAux_same_arc G.cx (1 / 3) 1 ℓ hG.1 a.1 a'.1 ha'.1.symm
    have s2 := primAux_same_arc G.cx (1 / 3) 1 ℓ hG.1 b'.1 b.1 hb'.1
    have s3 := primAux_same_arc G.cy (1 / 3) 1 ℓ hG.2 a.2 a'.2 ha'.2.symm
    have s4 := primAux_same_arc G.cy (1 / 3) 1 ℓ hG.2 b'.2 b.2 hb'.2
    simp only [Anderson2D.torusDist, Nat.cast_max, max_le_iff]
    constructor <;> linarith
  have hcm := primAux_cellMass G mass hh hhℓ hℓ0 hℓl hmass hG
  have hform := primAux_form_le G mass f (4 * h) (1 / 36) R (by norm_num)
    (fun x => by linarith [(hmass x).1]) (fun x => (hmass x).2) (fun I => (hcm I).1) hsame hadj
  have hpair := primAux_pair_le R hR0 f
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hF
  set S : ℝ := ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) * F k with hS
  have hS0 : 0 ≤ S := by
    rw [hS]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _))
    exact le_min zero_le_one (by positivity)
  have hS4 : ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) * F k ≤ 12 * S := by
    have hpt : ∀ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) * F k ≤
        12 * (min 1 (freqNorm l k ^ 2 / h) * F k) := by
      intro k
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e : 2 * R ^ 2 * freqNorm l k ^ 2 = 8 * (freqNorm l k ^ 2 / h) := by
        rw [hR, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hhℓ]; ring
      rw [e]
      exact (primAux_min_le 8 _ (by norm_num) (by positivity)).trans (le_of_eq (by norm_num))
    calc _ ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ k, 12 * (min 1 (freqNorm l k ^ 2 / h) * F k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt k) (by positivity)
      _ = _ := by rw [hS, ← Finset.mul_sum]; ring
  have hRl : (R + 1) ^ 2 ≤ 9 * ℓ ^ 2 := by
    have h1 : R + 1 ≤ 3 * ℓ := by rw [hR]; linarith
    have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ R + 1) h1 2
    linarith
  have hP : (∑ a, ∑ b, if (Anderson2D.torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) ≤
      4 * (9 * ℓ ^ 2) * (12 * S) := by
    refine hpair.trans ?_
    gcongr
  have hco : (4 * h) ^ 2 / (1 / 36) + (4 * h) ^ 2 / (1 / 36) ^ 2 = 21312 * h ^ 2 := by ring
  rw [hco] at hform
  refine hform.trans ((mul_le_mul_of_nonneg_left hP (by positivity)).trans (le_of_eq ?_))
  linear_combination (9206784 * h * S) * hhℓ

/-! ### Translations against the grid form -/

private theorem primAux_arc_step {k : ℕ} (cz : ZMod l → Fin k) (ρ : ℕ)
    (harc : ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
      ∀ t, cz t = i ↔ (t - a).val < len) (t : ZMod l) (u : ℕ) (hu : u ≤ ρ) :
    ∃ s s' : ZMod l, cz s = cz t ∧ cz s' = cz (t + u) ∧ Anderson2D.cyclicDist s s' ≤ 1 := by
  have hl : 0 < l := NeZero.pos l
  have hself : ∀ s : ZMod l, Anderson2D.cyclicDist s s ≤
      1 := fun s => by simp [Anderson2D.cyclicDist]
  by_cases hsame : cz (t + u) = cz t
  · exact ⟨t, t, rfl, hsame.symm, hself t⟩
  obtain ⟨a, len, h0, hlen, hρ, ha⟩ := harc (cz t)
  have hp : (t - a).val < len := (ha t).1 rfl
  set p := (t - a).val with hpdef
  have hta : t - a = (p : ZMod l) := (ZMod.natCast_zmod_val _).symm
  have hmod : ∀ q : ℕ, q < l → ((q : ZMod l)).val = q := fun q hq => ZMod.val_natCast_of_lt hq
  have hpu : len ≤ p + u := by
    by_contra h
    push Not at h
    refine hsame ((ha (t + u)).2 ?_)
    have e : t + u - a = ((p + u : ℕ) : ZMod l) := by
      push_cast
      rw [← hta]
      ring
    rw [e, hmod _ (by omega)]
    exact h
  have hlt : len < l := by
    rcases Nat.lt_or_ge len l with h | h
    · exact h
    · exact absurd ((ha (t + u)).2 (lt_of_lt_of_le (ZMod.val_lt _) h)) hsame
  set s : ZMod l := a + ((len - 1 : ℕ) : ZMod l) with hs
  have hsa : cz s = cz t := by
    rw [ha s, hs, add_sub_cancel_left, hmod _ (by omega)]
    omega
  have hs1 : s + 1 = a + (len : ZMod l) := by
    rw [hs, add_assoc]
    congr 1
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  obtain ⟨b, len', h0', hlen', hρ', hb⟩ := harc (cz (s + 1))
  have hne : cz (s + 1) ≠ cz t := by
    intro h
    have := (ha (s + 1)).1 h
    rw [hs1, add_sub_cancel_left, hmod _ hlt] at this
    omega
  have hq : (s + 1 - b).val < len' := (hb (s + 1)).1 rfl
  set q := (s + 1 - b).val with hqdef
  have hsb : s + 1 - b = (q : ZMod l) := (ZMod.natCast_zmod_val _).symm
  have hql : q < l := ZMod.val_lt _
  have hq0 : q = 0 := by
    by_contra h
    apply hne
    rw [← (hb s).2 ?_, hsa]
    have e : s - b = ((q - 1 : ℕ) : ZMod l) := by
      rw [Nat.cast_sub (by omega), ← hsb]
      push_cast
      ring
    rw [e, hmod _ (by omega)]
    omega
  have hbs : s + 1 = b := by
    rw [hq0, Nat.cast_zero] at hsb
    exact sub_eq_zero.1 hsb
  refine ⟨s, s + 1, hsa, ?_, ?_⟩
  · refine ((hb (t + u)).2 ?_).symm
    have e : t + u - b = ((p + u - len : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hpu, ← hbs, hs1]
      push_cast
      rw [← hta]
      ring
    rw [e, hmod _ (by omega)]
    omega
  · unfold Anderson2D.cyclicDist
    refine (min_le_right _ _).trans ?_
    rw [add_sub_cancel_left]
    have := ZMod.val_natCast_of_lt (n := l) (a := 1) (by omega)
    rw [Nat.cast_one] at this
    exact this.le

private theorem primAux_cell_step (G : Spatial.CellGrid l) (ρ : ℕ)
    (hx : ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
      ∀ t, G.cx t = i ↔ (t - a).val < len)
    (hy : ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
      ∀ t, G.cy t = i ↔ (t - a).val < len) (x : Site l) {u v : ℕ} (hu : u ≤ ρ) (hv : v ≤ ρ) :
    G.cell (x + ((u : ZMod l), (v : ZMod l))) = G.cell x ∨
      G.Adj (G.cell x) (G.cell (x + ((u : ZMod l), (v : ZMod l)))) := by
  obtain ⟨s, s', h1, h2, h3⟩ := primAux_arc_step G.cx ρ hx x.1 u hu
  obtain ⟨r, r', h4, h5, h6⟩ := primAux_arc_step G.cy ρ hy x.2 v hv
  by_cases h : G.cell (x + ((u : ZMod l), (v : ZMod l))) = G.cell x
  · exact Or.inl h
  refine Or.inr ⟨fun e => h e.symm, (s, r), (s', r'), Prod.ext h1 h4, Prod.ext h2 h5, ?_⟩
  have hle : Anderson2D.torusDist (s, r) (s', r') ≤ 1 := max_le h3 h6
  have hne : Anderson2D.torusDist (s, r) (s', r') ≠ 0 := by
    intro h0
    apply h
    have e1 : s = s' := primAux_cd_eq_zero (Nat.le_zero.1 ((le_max_left _ _).trans h0.le))
    have e2 : r = r' := primAux_cd_eq_zero (Nat.le_zero.1 ((le_max_right _ _).trans h0.le))
    refine Prod.ext ?_ ?_
    · exact h2.symm.trans (e1 ▸ h1)
    · exact h5.symm.trans (e2 ▸ h4)
  omega

open scoped Classical in
private theorem primAux_form_terms (G : Spatial.CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    0 ≤ ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ∧
      0 ≤ ∑ I, ∑ I', (if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0) :=
  ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _),
    Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity⟩

open scoped Classical in
private theorem primAux_step_const (G : Spatial.CellGrid l) (u : Site l)
    (hu : ∀ x, G.cell (x + u) = G.cell x ∨ G.Adj (G.cell x) (G.cell (x + u)))
    (μ : Fin G.k₁ × Fin G.k₂ → ℝ) (N : ℝ)
    (hN : ∀ I, ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) ≤ N) :
    ∑ x, (μ (G.cell (x + u)) - μ (G.cell x)) ^ 2 ≤
      N * ∑ I, ∑ I', if G.Adj I I' then (μ I - μ I') ^ 2 else 0 := by
  set F : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    ∑ I', if G.Adj I I' then (μ I - μ I') ^ 2 else 0 with hF
  have hF0 : ∀ I, 0 ≤ F I := fun I => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity
  have h1 : ∀ x, (μ (G.cell (x + u)) - μ (G.cell x)) ^ 2 ≤ F (G.cell x) := by
    intro x
    rcases hu x with h | h
    · rw [h, sub_self]
      simpa using hF0 (G.cell x)
    · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun I' =>
        if G.Adj (G.cell x) I' then (μ (G.cell x) - μ I') ^ 2 else 0)
        (fun I' _ => by split_ifs <;> positivity) (Finset.mem_univ (G.cell (x + u))))
      rw [ite_eq_left h]
      ring
  calc ∑ x, (μ (G.cell (x + u)) - μ (G.cell x)) ^ 2 ≤ ∑ x, F (G.cell x) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ I, ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) * F I := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := G.cell) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ I, N * F I := Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hN I) (hF0 I)
    _ = N * ∑ I, F I := by rw [Finset.mul_sum]

private theorem primAux_step_form (G : Spatial.CellGrid l) (c f : Site l → ℝ) {h : ℝ} (hh : 0 < h)
    (hc : ∀ a, h / 4 ≤ c a) (hI : ∀ I, G.cellMass c I ≤ 4) (u : Site l)
    (hu : ∀ x, G.cell (x + u) = G.cell x ∨ G.Adj (G.cell x) (G.cell (x + u))) :
    h * ∑ x, (f (x + u) - f x) ^ 2 ≤ 51 * G.form c f := by
  classical
  have hc0 : ∀ a, 0 ≤ c a := fun a => by linarith [hc a]
  set g : Site l → ℝ := fun x => G.cellMean c f (G.cell x) with hg
  obtain ⟨hD1, hD2⟩ := primAux_form_terms G c f hc0
  have e : G.form c f = (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
    ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0 := by
    unfold Spatial.CellGrid.form
    rfl
  set D1 := ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 with hD1e
  set D2 := ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0
    with hD2e
  have hcard : ∀ I, ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) ≤ 16 / h := by
    intro I
    rw [le_div_iff₀ hh]
    have h1 : ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) * (h / 4) ≤ G.cellMass c I := by
      unfold Spatial.CellGrid.cellMass
      rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a _ => hc a
    linarith [hI I]
  have h1 : h * ∑ x, (f x - g x) ^ 2 ≤ 4 * D1 := by
    rw [hD1e, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_right (hc a) (sq_nonneg (f a - g a))
    linarith
  have h2 : h * ∑ x, (f (x + u) - g (x + u)) ^ 2 ≤ 4 * D1 := by
    rw [Fintype.sum_equiv (Equiv.addRight u) (fun x => (f (x + u) - g (x + u)) ^ 2)
      (fun x => (f x - g x) ^ 2) fun x => rfl]
    exact h1
  have h3 : h * ∑ x, (g (x + u) - g x) ^ 2 ≤ 16 * D2 := by
    have := mul_le_mul_of_nonneg_left (primAux_step_const G u hu (G.cellMean c f) (16 / h) hcard)
        hh.le
    calc _ ≤ _ := this
      _ = 16 * D2 := by
        rw [hD2e]
        field_simp
  have h4 : ∑ x, (f (x + u) - f x) ^ 2 ≤ 3 * ((∑ x, (f (x + u) - g (x + u)) ^ 2) +
      (∑ x, (g (x + u) - g x) ^ 2) + ∑ x, (f x - g x) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    nlinarith [sq_nonneg ((f (x + u) - g (x + u)) - (g (x + u) - g x)),
      sq_nonneg ((f (x + u) - g (x + u)) + (f x - g x)),
      sq_nonneg ((g (x + u) - g x) + (f x - g x))]
  have h5 := mul_le_mul_of_nonneg_left h4 hh.le
  rw [e]
  nlinarith

private theorem primAux_step_three (f : Site l → ℝ) (ρ : ℕ) (T : ℝ)
    (hT : ∀ u v : ℕ, u ≤ ρ → v ≤ ρ →
      ∑ x, (f (x + ((u : ZMod l), (v : ZMod l))) - f x) ^ 2 ≤ T) (u v : ℕ) (hu : u ≤ 3 * ρ)
    (hv : v ≤ 3 * ρ) : ∑ x, (f (x + ((u : ZMod l), (v : ZMod l))) - f x) ^ 2 ≤ 9 * T := by
  obtain ⟨u1, u2, u3, a1, a2, a3, rfl⟩ : ∃ u1 u2 u3 : ℕ, u1 ≤ ρ ∧ u2 ≤ ρ ∧ u3 ≤ ρ ∧
      u = u1 + u2 + u3 := ⟨min u ρ, min (u - ρ) ρ, u - ρ - ρ, by omega, by omega,
        by omega, by omega⟩
  obtain ⟨v1, v2, v3, b1, b2, b3, rfl⟩ : ∃ v1 v2 v3 : ℕ, v1 ≤ ρ ∧ v2 ≤ ρ ∧ v3 ≤ ρ ∧
      v = v1 + v2 + v3 := ⟨min v ρ, min (v - ρ) ρ, v - ρ - ρ, by omega, by omega,
        by omega, by omega⟩
  set w1 : Site l := ((u1 : ZMod l), (v1 : ZMod l)) with hw1
  set w2 : Site l := ((u2 : ZMod l), (v2 : ZMod l)) with hw2
  set w3 : Site l := ((u3 : ZMod l), (v3 : ZMod l)) with hw3
  have hw : (((u1 + u2 + u3 : ℕ) : ZMod l), ((v1 + v2 + v3 : ℕ) : ZMod l)) = w1 + w2 + w3 := by
    simp [hw1, hw2, hw3]
  rw [hw]
  have t1 := hT u1 v1 a1 b1
  have t2 := hT u2 v2 a2 b2
  have t3 := hT u3 v3 a3 b3
  rw [← hw1] at t1
  rw [← hw2, ← Fintype.sum_equiv (Equiv.addRight w1)
    (fun x => (f (x + w1 + w2) - f (x + w1)) ^ 2) (fun x => (f (x + w2) - f x) ^ 2)
    fun x => rfl] at t2
  rw [← hw3, ← Fintype.sum_equiv (Equiv.addRight (w1 + w2))
    (fun x => (f (x + (w1 + w2) + w3) - f (x + (w1 + w2))) ^ 2) (fun x => (f (x + w3) - f x) ^ 2)
    fun x => rfl] at t3
  have h4 : ∑ x, (f (x + (w1 + w2 + w3)) - f x) ^ 2 ≤ 3 * ((∑ x, (f (x + w1) - f x) ^ 2) +
      (∑ x, (f (x + w1 + w2) - f (x + w1)) ^ 2) +
        ∑ x, (f (x + (w1 + w2) + w3) - f (x + (w1 + w2))) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← add_assoc x (w1 + w2) w3, ← add_assoc x w1 w2]
    nlinarith [sq_nonneg ((f (x + w1) - f x) - (f (x + w1 + w2) - f (x + w1))),
      sq_nonneg ((f (x + w1) - f x) - (f (x + w1 + w2 + w3) - f (x + w1 + w2))),
      sq_nonneg ((f (x + w1 + w2) - f (x + w1)) - (f (x + w1 + w2 + w3) - f (x + w1 + w2)))]
  linarith

private theorem primAux_average (f : Site l → ℝ) (R : ℕ) (hR : 0 < R) (M : ℝ)
    (hM : ∀ a b : ℕ, a ≤ R → b ≤ R →
      ∑ x, (f (x + ((a : ZMod l), (b : ZMod l))) - f x) ^ 2 ≤ M) :
    ∃ F : Site l → ℝ, ∑ x, (f x - F x) ^ 2 ≤ M ∧
      ∑ x, (F (x + ((1 : ZMod l), (0 : ZMod l))) - F x) ^ 2 ≤ M / (R : ℝ) ^ 2 ∧
      ∑ x, (F (x + ((0 : ZMod l), (1 : ZMod l))) - F x) ^ 2 ≤ M / (R : ℝ) ^ 2 := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set S := Finset.range R with hS
  set w : ℕ → ℕ → Site l := fun a b => ((a : ZMod l), (b : ZMod l)) with hw
  set F : Site l → ℝ := fun x => ((R : ℝ) ^ 2)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, f (x + w a b) with hF
  -- Cauchy-Schwarz on `[0, R)` and `[0, R)²`
  have hcs : ∀ t : ℕ → ℝ, (∑ a ∈ S, t a) ^ 2 ≤ R * ∑ a ∈ S, t a ^ 2 := fun t => by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := t)
    rwa [hS, Finset.card_range] at this
  have hshift : ∀ (v : Site l) (φ : Site l → ℝ), ∑ x, φ (x + v) = ∑ x, φ x := fun v φ =>
    Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => rfl
  -- one direction of the difference
  have hdir : ∀ (e : Site l) (p : ℕ → Site l) (q : ℕ → Site l),
      (∀ b ∈ S, ∑ x, (f (x + p b) - f (x + q b)) ^ 2 ≤ M) →
      (∀ x, F (x + e) - F x = ((R : ℝ) ^ 2)⁻¹ * ∑ b ∈ S, (f (x + p b) - f (x + q b))) →
      ∑ x, (F (x + e) - F x) ^ 2 ≤ M / (R : ℝ) ^ 2 := by
    intro e p q h1 h2
    calc ∑ x, (F (x + e) - F x) ^ 2 ≤ ∑ x, (((R : ℝ) ^ 2)⁻¹) ^ 2 *
          (R * ∑ b ∈ S, (f (x + p b) - f (x + q b)) ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [h2, mul_pow]
          exact mul_le_mul_of_nonneg_left (hcs _) (sq_nonneg _)
      _ = (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * ∑ b ∈ S, ∑ x, (f (x + p b) - f (x + q b)) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * (R * M)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR0.le) (sq_nonneg _)
          refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
          rw [Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
      _ = M / (R : ℝ) ^ 2 := by field_simp
  refine ⟨F, ?_, ?_, ?_⟩
  · have e : ∀ x, f x - F x = -(((R : ℝ) ^ 2)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, (f (x + w a b) - f x)) := by
      intro x
      simp only [hF, Finset.sum_sub_distrib, Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    calc ∑ x, (f x - F x) ^ 2 ≤ ∑ x, (((R : ℝ) ^ 2)⁻¹) ^ 2 *
          (R * ∑ a ∈ S, (R * ∑ b ∈ S, (f (x + w a b) - f x) ^ 2)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [e, neg_sq, mul_pow]
          refine mul_le_mul_of_nonneg_left ((hcs _).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => hcs _) hR0.le)) (sq_nonneg _)
      _ = (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * (R * ∑ a ∈ S, ∑ b ∈ S,
            ∑ x, (f (x + w a b) - f x) ^ 2)) := by
          have e3 : ∑ x, ∑ a ∈ S, ∑ b ∈ S, (f (x + w a b) - f x) ^ 2 =
              ∑ a ∈ S, ∑ b ∈ S, ∑ x, (f (x + w a b) - f x) ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp only [← Finset.mul_sum]
          rw [e3]
      _ ≤ (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * (R * (R * (R * M)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ?_ hR0.le) hR0.le) (sq_nonneg _)
          refine (Finset.sum_le_sum (g := fun _ => (R : ℝ) * M) fun a ha => ?_).trans (le_of_eq ?_)
          · refine (Finset.sum_le_sum (g := fun _ => M) fun b hb => hM a b
              (Finset.mem_range.1 ha).le (Finset.mem_range.1 hb).le).trans (le_of_eq ?_)
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · rw [Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
      _ = M := by field_simp
  · refine hdir _ (fun b => w R b) (fun b => w 0 b) (fun b hb => ?_) fun x => ?_
    · have h1 := hM R 0 le_rfl (Nat.zero_le _)
      rw [← hshift (w 0 b)] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h1
      congr 3
      rw [add_assoc]
      congr 1
      simp [hw]
    · simp only [hF, ← mul_sub]
      congr 1
      rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => f (x + w a b)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun a => f (x + w a b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      rw [add_assoc]
      congr 1
      simp [hw, add_comm]
  · refine hdir _ (fun a => w a R) (fun a => w a 0) (fun a ha => ?_) fun x => ?_
    · have h1 := hM 0 R (Nat.zero_le _) le_rfl
      rw [← hshift (w a 0)] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h1
      congr 3
      rw [add_assoc]
      congr 1
      simp [hw]
    · simp only [hF, ← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun b => f (x + w a b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      rw [add_assoc]
      congr 1
      simp [hw, add_comm]

/-- Translations by `[0, 3⌈ℓ/3⌉]²` against the grid form, masses in `[h/4, 4h]`. -/
private theorem primAux_translate (G : CellGrid l) (mass f : Site l → ℝ) {h ℓ : ℝ} (hh : 0 < h)
    (hhℓ : h * ℓ ^ 2 = 1) (hℓ : 1 ≤ ℓ) (hℓl : ℓ ≤ l)
    (hmass : ∀ x, h / 4 ≤ mass x ∧ mass x ≤ 4 * h) (hG : G.Comparable (1 / 3) 1 ℓ) (a b : ℕ)
    (ha : a ≤ 3 * ⌈ℓ / 3⌉₊) (hb : b ≤ 3 * ⌈ℓ / 3⌉₊) :
    ∑ x, (f (x + ((a : ZMod l), (b : ZMod l))) - f x) ^ 2 ≤ 9 * (51 * G.form mass f / h) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hcm := primAux_cellMass G mass hh hhℓ hℓ0 hℓl hmass hG
  set ρ := ⌈ℓ / 3⌉₊ with hρ
  have harc : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz (1 / 3) 1 ℓ →
      ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
        ∀ t, cz t = i ↔ (t - a).val < len := by
    intro k cz hcz i
    obtain ⟨o, len, h0, h1, h2, h3, -⟩ := hcz i
    refine ⟨o, len, h0, h1, Nat.ceil_le.2 ?_, h2⟩
    rcases h3 with h3 | h3
    · linarith
    · rw [h3]
      linarith
  have hstep : ∀ u v : ℕ, u ≤ ρ → v ≤ ρ →
      ∑ x, (f (x + ((u : ZMod l), (v : ZMod l))) - f x) ^ 2 ≤ 51 * G.form mass f / h := by
    intro u v hu hv
    rw [le_div_iff₀ hh, mul_comm]
    exact primAux_step_form G mass f hh (fun x => (hmass x).1) (fun I => (hcm I).2) _ fun x =>
      primAux_cell_step G ρ (harc _ hG.1) (harc _ hG.2) x hu hv
  exact primAux_step_three f ρ _ hstep a b ha hb

/-! ### The reference form from above -/

/-- The free data at time zero: the Laplacian is `h₀(I − P)` with `P_ab = γ|F_ab|²`, the free
kernel `F` is symmetric and the row sums of `P` are one. -/
private theorem primAux_free {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) {m : ℂ}
    (hm : FreeRoot l E γ m) :
    (∀ a b, (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap a b =
      symScale u γ m * ((if a = b then 1 else 0) -
        γ * ‖freeKernel l (freeZ γ E m) a b‖ ^ 2)) ∧
    (∀ a b, freeKernel l (freeZ γ E m) a b = freeKernel l (freeZ γ E m) b a) ∧
    ∀ a, ∑ b, γ * ‖freeKernel l (freeZ γ E m) a b‖ ^ 2 = 1 := by
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = clData (l := l) E u γ m.im (0, 0) (fun _ => m) := ⟨_, rfl⟩
  rw [← hd0]
  set z : ℂ := freeZ γ E m with hz
  have hzim : z.im = γ * m.im := by simp [hz, freeZ]
  have hsym : ∀ a b, freeKernel l z a b = freeKernel l z b a := fun a b => by
    rw [primAux_F_apply z a b, primAux_F_apply z b a, ← primAux_F_neg z (a - b), neg_sub]
  have hrow : ∀ a, ∑ b, γ * ‖freeKernel l z a b‖ ^ 2 = 1 := fun a => by
    have hW := freeKernel_ward (L := l) z a
    have hdiag : freeGreenAvg l z = m := by
      rw [hz]
      exact hm.2.symm
    rw [freeKernel_diag, hdiag, hzim] at hW
    have e : ∑ b, ‖freeKernel l z a b‖ ^ 2 = ∑ x, ‖freeKernel l z x a‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [hsym]
    rw [← Finset.mul_sum, e]
    refine mul_right_cancel₀ hY.ne' ?_
    rw [one_mul]
    linear_combination hW
  have hpen : fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m) = Anderson2D.hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, Real.exp_neg, Real.exp_zero, inv_one, mul_one]
    ext a b
    by_cases h : a = b
    · subst h; simp [hz, freeZ]; ring
    · simp [h]
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z (by rw [hzim]; positivity))
  have hβ : d0.β = m.im ^ 2 * γ := by
    simp only [hd0, clData, remVar, Real.exp_zero, neg_zero, mul_one]
  have hdm : d0.m = u / m.im := by simp only [hd0, clData]
  have hcm : d0.β / d0.m = symScale u γ m := by rw [hd0]; exact primAux_ratio_zero E u γ m
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [hd0, clData, RespData.y]
    rw [Complex.div_ofReal_im, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((m.im⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    simp only [hd0, clData]
    rw [hinv]
    simp
  have hT : ∀ a b, d0.T0 a b = symScale u γ m * (γ * ‖freeKernel l z a b‖ ^ 2) := fun a b => by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity), symScale,
      div_div_eq_mul_div]
    field_simp
  have hmass : ∀ x, d0.mass x = symScale u γ m := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  refine ⟨fun a b => ?_, hsym, hrow⟩
  rw [RespData.Lap, Matrix.sub_apply, of_apply, hT]
  by_cases h : a = b
  · subst h; simp [hmass]; ring
  · simp [h]

/-- `⟨f, Lf⟩ = (h₀/2) ∑ P_ab (f_a − f_b)²` for `L = h₀(I − P)`, `P` symmetric with unit row
sums. -/
private theorem primAux_pair {L P : Matrix (Site l) (Site l) ℝ} {h₀ : ℝ}
    (hL : ∀ a b, L a b = h₀ * ((if a = b then 1 else 0) - P a b)) (hP : ∀ a b, P a b = P b a)
    (hrow : ∀ a, ∑ b, P a b = 1) (f : Site l → ℝ) :
    f ⬝ᵥ (L *ᵥ f) = h₀ / 2 * ∑ a, ∑ b, P a b * (f a - f b) ^ 2 := by
  have e1 : f ⬝ᵥ (L *ᵥ f) = h₀ * ((∑ a, f a ^ 2) - ∑ a, ∑ b, P a b * f a * f b) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∑ b, L a b * f b = h₀ * (f a - ∑ b, P a b * f b) := by
      have h2 : ∀ b, L a b * f b = h₀ * ((if a = b then f b else 0) - P a b * f b) := fun b => by
        rw [hL]
        split_ifs <;> ring
      simp only [h2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have h3 : ∑ b, P a b * f a * f b = f a * ∑ b, P a b * f b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h3]
    ring
  have e2 : ∑ a, ∑ b, P a b * (f a - f b) ^ 2 =
      2 * ((∑ a, f a ^ 2) - ∑ a, ∑ b, P a b * f a * f b) := by
    have h1 : ∑ a, ∑ b, P a b * f a ^ 2 = ∑ a, f a ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hrow, one_mul]
    have h2 : ∑ a, ∑ b, P a b * f b ^ 2 = ∑ a, f a ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun a _ => hP a b, hrow, one_mul]
    have h3 : ∀ a b, P a b * (f a - f b) ^ 2 =
        P a b * f a ^ 2 + P a b * f b ^ 2 - 2 * (P a b * f a * f b) := fun a b => by ring
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2]
    simp only [← Finset.mul_sum]
    ring
  rw [e1, e2]
  ring

/-- `n` equal translations cost at most `n²` times one. -/
private theorem primAux_shift_nsmul (F : Site l → ℝ) (w : Site l) (n : ℕ) :
    ∑ x, (F (x + n • w) - F x) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ x, (F (x + w) - F x) ^ 2 := by
  have e : ∀ x, F (x + n • w) - F x =
      ∑ i ∈ Finset.range n, (F (x + i • w + w) - F (x + i • w)) := by
    intro x
    have h := Finset.sum_range_sub (fun i => F (x + i • w)) n
    simp only [zero_smul, add_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [succ_nsmul, add_assoc]
  have hshift : ∀ i : ℕ, ∑ x, (F (x + i • w + w) - F (x + i • w)) ^ 2 =
      ∑ x, (F (x + w) - F x) ^ 2 := fun i =>
    Fintype.sum_equiv (Equiv.addRight (i • w)) _ _ fun x => by simp only [Equiv.coe_addRight]
  calc ∑ x, (F (x + n • w) - F x) ^ 2
      ≤ ∑ x, (n : ℝ) * ∑ i ∈ Finset.range n, (F (x + i • w + w) - F (x + i • w)) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [e x]
        have := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
          (f := fun i => F (x + i • w + w) - F (x + i • w))
        rwa [Finset.card_range] at this
    _ = (n : ℝ) ^ 2 * ∑ x, (F (x + w) - F x) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => hshift i,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- A translation by `v` costs at most `2(|v₁|² + |v₂|²)` unit translations. -/
private theorem primAux_shift_le (F : Site l → ℝ) (v : Site l) {T : ℝ}
    (h1 : ∑ x, (F (x + ((1 : ZMod l), (0 : ZMod l))) - F x) ^ 2 ≤ T)
    (h2 : ∑ x, (F (x + ((0 : ZMod l), (1 : ZMod l))) - F x) ^ 2 ≤ T) :
    ∑ x, (F (x + v) - F x) ^ 2 ≤
      2 * ((Anderson2D.cyclicDist v.1 0 : ℝ) ^ 2 + (Anderson2D.cyclicDist v.2 0 : ℝ) ^ 2) * T := by
  have hneg : ∀ w : Site l, ∑ x, (F (x + -w) - F x) ^ 2 = ∑ x, (F (x + w) - F x) ^ 2 :=
    fun w => Fintype.sum_equiv (Equiv.addRight (-w)) _ _ fun x => by
      simp only [Equiv.coe_addRight, neg_add_cancel_right]
      ring
  have key : ∀ (e w : Site l) (d : ℕ), (w = d • e ∨ w = -(d • e)) →
      ∑ x, (F (x + e) - F x) ^ 2 ≤ T → ∑ x, (F (x + w) - F x) ^ 2 ≤ (d : ℝ) ^ 2 * T := by
    intro e w d hw he
    have h3 := (primAux_shift_nsmul F e d).trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    rcases hw with rfl | rfl
    · exact h3
    · rw [hneg]; exact h3
  have c1 : ((v.1, 0) : Site l) = Anderson2D.cyclicDist v.1 0 • ((1 : ZMod l), (0 : ZMod l)) ∨
      ((v.1, 0) : Site l) = -(Anderson2D.cyclicDist v.1 0 • ((1 : ZMod l), (0 : ZMod l))) := by
    rcases primAux_cd_eq v.1 with h | h
    · exact Or.inl (Prod.ext (by simpa using h) (by simp))
    · exact Or.inr (Prod.ext (by simpa using h) (by simp))
  have c2 : ((0, v.2) : Site l) = Anderson2D.cyclicDist v.2 0 • ((0 : ZMod l), (1 : ZMod l)) ∨
      ((0, v.2) : Site l) = -(Anderson2D.cyclicDist v.2 0 • ((0 : ZMod l), (1 : ZMod l))) := by
    rcases primAux_cd_eq v.2 with h | h
    · exact Or.inl (Prod.ext (by simp) (by simpa using h))
    · exact Or.inr (Prod.ext (by simp) (by simpa using h))
  have k1 := key _ _ _ c1 h1
  have k2 := key _ _ _ c2 h2
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  have hsplit : ∑ x, (F (x + v) - F x) ^ 2 ≤ 2 * (∑ x, (F (x + (v.1, 0)) - F x) ^ 2) +
      2 * ∑ x, (F (x + (0, v.2)) - F x) ^ 2 := by
    have hre : ∑ x, (F (x + (v.1, 0) + (0, v.2)) - F (x + (v.1, 0))) ^ 2 =
        ∑ x, (F (x + (0, v.2)) - F x) ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight ((v.1, 0) : Site l)) _ _ fun x => by
        simp only [Equiv.coe_addRight]
    rw [← hre, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [show x + v = x + (v.1, 0) + (0, v.2) by rw [add_assoc, ← hv]]
    nlinarith [sq_nonneg ((F (x + (v.1, 0) + (0, v.2)) - F (x + (v.1, 0))) -
      (F (x + (v.1, 0)) - F x))]
  linarith

/-- `⟨F, 𝓛₀F⟩ ≤ C_f T` when the unit translations of `F` cost at most `T`: the second moment of a
free step, (17.4) [eq:W4]. -/
private theorem primAux_moment {E u γ Cf : ℝ} (hu : 0 < u) (hγ : 0 < γ) {m : ℂ}
    (hm : FreeRoot l E γ m) (hvar : freeStepVar l γ (freeZ γ E m) ≤ Cf / symScale u γ m)
    (F : Site l → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (h1 : ∑ x, (F (x + ((1 : ZMod l), (0 : ZMod l))) - F x) ^ 2 ≤ T)
    (h2 : ∑ x, (F (x + ((0 : ZMod l), (1 : ZMod l))) - F x) ^ 2 ≤ T) :
    F ⬝ᵥ ((clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap *ᵥ F) ≤ Cf * T := by
  obtain ⟨hL, hsym, hrow⟩ := primAux_free (l := l) hu hγ hm
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  have h₀ : 0 < symScale u γ m := by unfold symScale; positivity
  set K := freeKernel l (freeZ γ E m) with hK
  rw [primAux_pair hL (fun a b => by rw [hsym]) hrow]
  have hK0 : ∀ a v : Site l, K a (a + v) = K 0 v := fun a v => by
    rw [hK, primAux_F_apply, sub_add_cancel_left, primAux_F_neg]
  have e : ∑ a, ∑ b, γ * ‖K a b‖ ^ 2 * (F a - F b) ^ 2 =
      ∑ v, γ * ‖K 0 v‖ ^ 2 * ∑ a, (F (a + v) - F a) ^ 2 := by
    have h3 : ∀ a, ∑ b, γ * ‖K a b‖ ^ 2 * (F a - F b) ^ 2 =
        ∑ v, γ * ‖K 0 v‖ ^ 2 * (F (a + v) - F a) ^ 2 := fun a =>
      (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun v => by
        simp only [Equiv.coe_addLeft, hK0]
        ring).symm
    simp only [h3, Finset.mul_sum]
    exact Finset.sum_comm
  have hb : ∑ v, γ * ‖K 0 v‖ ^ 2 * ∑ a, (F (a + v) - F a) ^ 2 ≤
      2 * T * freeStepVar l γ (freeZ γ E m) := by
    unfold freeStepVar
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← hK]
    refine (mul_le_mul_of_nonneg_left (primAux_shift_le F v h1 h2) (by positivity)).trans
      (le_of_eq ?_)
    ring
  rw [e]
  have h4 := hb.trans (mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 2 * T))
  refine (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ symScale u γ m / 2)).trans
    (le_of_eq ?_)
  field_simp

/-- `0 ≤ 𝓛̄_s ≤ 𝓛₀` and `𝓛̄_s ≤ 2c₀e^{−s}` for `e^s ≥ 2`: inversion off constants reverses the
order. -/
private theorem primAux_ref {L : Matrix (Site l) (Site l) ℝ} (hLT : Lᵀ = L)
    (hLP : L * constProj = 0) (hR0 : LoewnerLe 0 (offConstInv L)) {c₀ s : ℝ} (hc₀ : 0 < c₀)
    (hs : 2 ≤ Real.exp s) :
    (∀ f, 0 ≤ f ⬝ᵥ (refL L c₀ s *ᵥ f)) ∧
    (∀ f, f ⬝ᵥ (refL L c₀ s *ᵥ f) ≤ f ⬝ᵥ (L *ᵥ f)) ∧
    ∀ f, f ⬝ᵥ (refL L c₀ s *ᵥ f) ≤ 2 * (c₀ * Real.exp (-s)) * (f ⬝ᵥ f) := by
  obtain ⟨hPP, hPT, hOP, hPO, hOO, -⟩ := stb_proj (l := l)
  have hLdet : IsUnit (L + constProj).det := by
    by_contra h
    have h1 := hR0 fun _ => 1
    have h2 : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
      ext a
      have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
      simp [constProj, mulVec, dotProduct]
      field_simp
    rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ h, zero_sub, neg_mulVec, h2,
      zero_mulVec, dotProduct_zero] at h1
    have h3 : (0 : ℝ) < (fun _ : Site l => (1 : ℝ)) ⬝ᵥ (fun _ => (1 : ℝ)) := by
      simp only [dotProduct, mul_one, Finset.sum_const, nsmul_eq_mul]
      exact_mod_cast Fintype.card_pos
    rw [dotProduct_neg] at h1
    linarith
  have hd := stb_offInv hLT hLP hLdet (t := (1 : ℝ)) one_ne_zero
  have hRR : offConstInv (offConstInv L) = L := hd.2.2.1
  have hRdet : IsUnit (offConstInv L + constProj).det := hd.2.2.2
  obtain ⟨hRP, -, -, hRT⟩ := stb_K hLT hLP hLdet
  set R := offConstInv L with hR
  set κ := c₀⁻¹ * (Real.exp s - 1) with hκdef
  have hκ : 0 < κ := mul_pos (inv_pos.2 hc₀) (by linarith)
  set U := R + κ • (offConst : Matrix (Site l) (Site l) ℝ) with hU
  have hUf : ∀ f : Site l → ℝ, f ⬝ᵥ (U *ᵥ f) =
      f ⬝ᵥ (R *ᵥ f) + κ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) := fun f => by
    simp only [hU, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hR0' : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (R *ᵥ f) := fun f => by
    have := hR0 f
    rwa [zero_mulVec, dotProduct_zero] at this
  have hOT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
    rw [offConst, transpose_sub, transpose_one, hPT]
  have hUT : Uᵀ = U := by rw [hU, transpose_add, transpose_smul, hRT, hOT]
  have hUP : U * constProj = 0 := by
    rw [hU, Matrix.add_mul, Matrix.smul_mul, hRP, hOP, smul_zero, add_zero]
  have hUdet : IsUnit (U + constProj).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have e : v ⬝ᵥ ((U + constProj) *ᵥ v) =
        v ⬝ᵥ (U *ᵥ v) + v ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v) := by
      rw [add_mulVec, dotProduct_add]
    rw [hmv, dotProduct_zero, hUf] at e
    have h2 := (stb_off_form v).1
    have h3 : ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v) ⬝ᵥ
        ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v) =
        v ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v) := by
      rw [dotProduct_mulVec ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v), ← mulVec_transpose,
        hPT, mulVec_mulVec, hPP, dotProduct_comm]
    have h4 : 0 ≤ v ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v) := by
      rw [← h3]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h5 := hR0' v
    have h6 : 0 ≤ κ * (v ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ v)) := mul_nonneg hκ.le h2
    have h7 : v ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v) = 0 := by linarith
    have h8 : κ * (v ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ v)) = 0 := by linarith
    have h9 : v ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ v) = 0 :=
      (mul_eq_zero.1 h8).resolve_left hκ.ne'
    rw [offConst, sub_mulVec, one_mulVec, dotProduct_sub, h7, sub_zero] at h9
    exact hv (dotProduct_self_eq_zero.1 h9)
  have hAdet : IsUnit (κ • (offConst : Matrix (Site l) (Site l) ℝ) + constProj).det := by
    refine Matrix.isUnit_det_of_right_inverse
      (B := κ⁻¹ • (offConst : Matrix (Site l) (Site l) ℝ) + constProj) ?_
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, hOO, hOP,
      hPO, hPP, smul_zero, smul_zero, add_zero, zero_add, offConst, sub_add_cancel]
  have hA0 : LoewnerLe 0 (κ • (offConst : Matrix (Site l) (Site l) ℝ)) := fun f => by
    rw [zero_mulVec, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hκ.le (stb_off_form f).1
  have hRU : LoewnerLe R U := fun f => by
    rw [hUf]
    exact le_add_of_nonneg_right (mul_nonneg hκ.le (stb_off_form f).1)
  have hAU : LoewnerLe (κ • (offConst : Matrix (Site l) (Site l) ℝ)) U := fun f => by
    rw [hUf, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact le_add_of_nonneg_left (hR0' f)
  have anti1 : LoewnerLe (offConstInv U) (offConstInv R) :=
    loewner_offConstInv_anti hRT hUT hR0 hRP hUP hRdet hRU
  have anti2 : LoewnerLe (offConstInv U)
      (offConstInv (κ • (offConst : Matrix (Site l) (Site l) ℝ))) :=
    loewner_offConstInv_anti (by rw [transpose_smul, hOT]) hUT hA0
      (by rw [Matrix.smul_mul, hOP, smul_zero]) hUP hAdet hAU
  rw [hRR] at anti1
  rw [stb_offInv_off hκ.ne'] at anti2
  have href : refL L c₀ s = offConstInv U := by simp only [refL, refU, hU, hR, hκdef]
  rw [href]
  refine ⟨fun f => ?_, anti1, fun f => ?_⟩
  · obtain ⟨hKP, -, hKU, hKT⟩ := stb_K hUT hUP hUdet
    set K := offConstInv U with hK
    have hPK : (constProj : Matrix (Site l) (Site l) ℝ) * K = 0 := stb_PX hKT hKP
    have hKUK : K * U * K = K := by
      rw [hKU, offConst, Matrix.sub_mul, Matrix.one_mul, hPK, sub_zero]
    have e : f ⬝ᵥ (K *ᵥ f) = (K *ᵥ f) ⬝ᵥ (U *ᵥ (K *ᵥ f)) := by
      conv_lhs => rw [← hKUK]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hKT]
    rw [e, hUf]
    exact add_nonneg (hR0' _) (mul_nonneg hκ.le (stb_off_form _).1)
  · refine (anti2 f).trans ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := (stb_off_form f).2
    have h2 := (stb_off_form f).1
    have h3 : κ⁻¹ ≤ 2 * (c₀ * Real.exp (-s)) := by
      have he : 0 < Real.exp s := Real.exp_pos s
      have he1 : 0 < Real.exp s - 1 := by linarith
      rw [hκdef, mul_inv, inv_inv, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_assoc',
        div_le_div_iff₀ he1 he]
      nlinarith [mul_nonneg hc₀.le (sub_nonneg.2 hs)]
    exact mul_le_mul h3 h1 h2 (by positivity)

/-- `⟨f, 𝓛̄_sf⟩ ≤ (4 + 2C_f) hM`, `h = h₀e^{−s}`, when every translation by `[0, R]²`, `hR² ≥ 1`,
changes `f` by at most `M` in square norm. -/
private theorem primAux_upper {E u γ Cf s : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℂ}
    (hm : FreeRoot l E γ m) (hCf : 0 ≤ Cf)
    (hvar : freeStepVar l γ (freeZ γ E m) ≤ Cf / symScale u γ m) (hs : 2 ≤ Real.exp s)
    (f : Site l → ℝ) (R : ℕ) (M : ℝ)
    (hR : 1 ≤ symScale u γ m * Real.exp (-s) * (R : ℝ) ^ 2)
    (hM : ∀ a b : ℕ, a ≤ R → b ≤ R →
      ∑ x, (f (x + ((a : ZMod l), (b : ZMod l))) - f x) ^ 2 ≤ M) :
    let d0 := clData (l := l) E u γ m.im (0, 0) (fun _ => m)
    f ⬝ᵥ (refL d0.Lap (d0.β / d0.m) s *ᵥ f) ≤
      (4 + 2 * Cf) * (symScale u γ m * Real.exp (-s) * M) := by
  intro d0
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  have hc₀ : d0.β / d0.m = symScale u γ m := primAux_ratio_zero E u γ m
  have h₀ : 0 < symScale u γ m := by unfold symScale; positivity
  rw [hc₀]
  have hh : 0 < symScale u γ m * Real.exp (-s) := mul_pos h₀ (Real.exp_pos _)
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with rfl | h0
    · norm_num at hR
    · exact h0
  obtain ⟨hL, hsym, hrow⟩ := primAux_free (l := l) hu hγ hm
  have hLT : d0.Lapᵀ = d0.Lap := by
    ext a b
    rw [transpose_apply, hL, hL, hsym]
    simp only [eq_comm]
  have hLP : d0.Lap * constProj = 0 := by
    ext a c
    have h1 : ∑ b, d0.Lap a b = 0 := by
      simp only [d0, hL, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, hrow, sub_self, mul_zero]
    simp only [Matrix.mul_apply, constProj, of_apply, ← Finset.sum_mul, h1, zero_mul,
      Matrix.zero_apply]
  have hR1 : LoewnerLe 0 (offConstInv d0.Lap) := (edgeDefs_lap_zero hu hγ hγ1 hm).2.2
  obtain ⟨hpsd, hle1, hle2⟩ := primAux_ref hLT hLP hR1 h₀ hs
  obtain ⟨F, h1, h2, h3⟩ := primAux_average f R hR0 M hM
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun x _ => sq_nonneg _) h1
  set h : ℝ := symScale u γ m * Real.exp (-s) with hhdef
  set K := refL d0.Lap (symScale u γ m) s with hK
  have hsplit : f ⬝ᵥ (K *ᵥ f) ≤ 2 * ((f - F) ⬝ᵥ (K *ᵥ (f - F))) + 2 * (F ⬝ᵥ (K *ᵥ F)) := by
    have h4 := hpsd (f - F - F)
    have h5 : f ⬝ᵥ (K *ᵥ f) + (f - F - F) ⬝ᵥ (K *ᵥ (f - F - F)) =
        2 * ((f - F) ⬝ᵥ (K *ᵥ (f - F))) + 2 * (F ⬝ᵥ (K *ᵥ F)) := by
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
      ring
    linarith
  have hA : (f - F) ⬝ᵥ (K *ᵥ (f - F)) ≤ 2 * h * M := by
    refine (hle2 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply, sq]
  have hB : F ⬝ᵥ (K *ᵥ F) ≤ Cf * (h * M) := by
    have hMR : M / (R : ℝ) ^ 2 ≤ h * M := by
      have hRr : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hRr]
      nlinarith [mul_le_mul_of_nonneg_right hR hM0]
    refine (hle1 F).trans ?_
    refine (primAux_moment hu hγ hm hvar F (by positivity) h2 h3).trans ?_
    exact mul_le_mul_of_nonneg_left hMR hCf
  linarith

/-! ### The pair energy, the spatial bounds and the incoming states -/

private theorem primAux_lap_pair (d : RespData l) (hM : (Spatial.SpatialData.ofResp d).IsMarkov)
    (f : Site l → ℝ) :
    f ⬝ᵥ (d.Lap *ᵥ f) = Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f := by
  obtain ⟨hc, hDs, -, hrow⟩ := hM
  simp only [Spatial.SpatialData.ofResp] at hc hDs hrow
  have hT : ∀ a b, d.T0 a b = d.mass a * d.D a b * d.mass b := by
    intro a b
    have ha := (hc a).ne'
    have hb := (hc b).ne'
    simp only [RespData.T0, RespData.D]
    field_simp
  have hDsym : ∀ a b, d.D a b = d.D b a := fun a b => by
    have := congrFun (congrFun hDs b) a
    simpa [Matrix.transpose_apply] using this
  have hrow' : ∀ a, ∑ b, d.D a b * d.mass b = 1 := fun a => by simpa using hrow a
  have hcol : ∀ b, ∑ a, d.mass a * d.D a b * d.mass b = d.mass b := fun b => by
    rw [← Finset.sum_mul]
    have : ∑ a, d.mass a * d.D a b = 1 := by
      rw [← hrow' b]
      exact Finset.sum_congr rfl fun a _ => by rw [hDsym]; ring
    rw [this, one_mul]
  have hrw : ∀ a, ∑ b, d.mass a * d.D a b * d.mass b = d.mass a := fun a => by
    have : ∑ b, d.mass a * d.D a b * d.mass b = d.mass a * ∑ b, d.D a b * d.mass b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hrow' a, mul_one]
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) = (∑ a, d.mass a * f a ^ 2) -
      ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    simp only [RespData.Lap, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal]; ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT]; ring
  have e1 : ∑ a, ∑ b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
      (∑ a, d.mass a * f a ^ 2) + (∑ b, d.mass b * f b ^ 2) -
        2 * ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    have : ∀ a b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
        d.mass a * d.D a b * d.mass b * f a ^ 2 + d.mass a * d.D a b * d.mass b * f b ^ 2 -
          2 * (d.mass a * d.D a b * d.mass b * f a * f b) := fun a b => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hrw a]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, hcol b]
  rw [hL]
  simp only [Host.pairEnergy, Spatial.SpatialData.P, Spatial.SpatialData.ofResp, of_apply]
  rw [e1]
  ring

private theorem primAux_rect (s : Site l) {a b : ℕ} (ha : a ≤ l) (hb : b ≤ l) :
    rect s a b = Host.rect s a b := by
  ext x
  simp only [rect, Host.rect, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt (h1.trans_le ha), ZMod.val_natCast_of_lt (h2.trans_le hb)]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((x.1 - s.1).val, (x.2 - s.2).val), ⟨h1, h2⟩, ?_⟩
    ext <;> simp

private theorem primAux_rhoSet (d : RespData l) (S : Finset (Site l)) (x : Site l) :
    rhoSet d x S = Host.setDist S x * Real.sqrt d.h := by
  unfold rhoSet Host.setDist
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [← Finset.inf'_eq_csInf_image S hS, ← Finset.inf'_eq_csInf_image S hS,
      Finset.apply_inf'_eq_inf'_comp hS (fun t => t * Real.sqrt d.h)
      (fun a b => min_mul_of_nonneg a b (Real.sqrt_nonneg _))]
    rfl

private theorem primAux_mix_conj {c : Site l → ℝ} {M M' : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : MixLe c M t) (hM : ∀ a b, M' a b = star (M a b)) : MixLe c M' t := by
  intro x
  have h1 := h (star x)
  have e1 : ∀ a, ‖(M' *ᵥ x) a‖ = ‖(M *ᵥ star x) a‖ := fun a => by
    rw [← norm_star ((M *ᵥ star x) a)]
    congr 1
    simp only [mulVec, dotProduct, star_sum, star_mul', Pi.star_apply, star_star, hM]
  have e2 : ∀ a, ‖(star x) a‖ = ‖x a‖ := fun a => norm_star _
  unfold wNorm at h1 ⊢
  simp only [e1, e2] at h1 ⊢
  exact h1

private theorem primAux_spatial (d : RespData l) (hC : d.Cᵀ = d.C) (hh : 0 < d.h)
    (hl : 1 / Real.sqrt d.h ≤ l) {Mo : ℕ} {Cm Cv : ℕ → ℝ} (hJ : ∀ m', m' ≤ Mo → d.J m' ≤ Cm m')
    (hT : ∀ v', v' ≤ Mo → TerminalEnd d v' (Cv v')) (𝔅 𝔙 : Finset ℕ)
    (h𝔅 : 𝔅 ⊆ Finset.range (Mo + 1)) (h𝔙 : 𝔙 ⊆ Finset.range (Mo + 1)) :
    Host.SpatialBounds d 𝔅 𝔙 Cm Cv := by
  refine ⟨fun b hb => hJ b (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h𝔅 hb))), fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hT v (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h𝔙 hv)))
  refine ⟨h1, fun s w₁ w₂ _ _ hw₁ hw₂ => ?_⟩
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  rw [← le_div_iff₀ hs] at hw₁ hw₂
  have hl' : ∀ {w : ℕ}, (w : ℝ) ≤ 1 / Real.sqrt d.h → w ≤ l := fun {w} hw => by
    exact_mod_cast hw.trans hl
  have h3 := h2 s w₁ w₂ hw₁ hw₂
  rw [primAux_rect s (hl' hw₁) (hl' hw₂)] at h3
  have h4 : MixLe d.mass (Host.weighted d v (Host.rect s w₁ w₂) d.C) (Cv v) := by
    simp only [primAux_rhoSet] at h3
    exact h3
  refine ⟨h4, primAux_mix_conj h4 fun a b => ?_⟩
  have hsym : d.C b a = d.C a b := congrFun (congrFun hC a) b
  simp only [Host.weighted, Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply, hsym]
  rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1
  split_ifs <;> simp

private theorem primAux_C_symm {d : RespData l} (hd : RootState d) : d.Cᵀ = d.C := by
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  ext a b
  simp only [transpose_apply, RespData.C, of_apply, hGsym a b]
  ring

section

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem primAux_pre_symm (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (realL (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)).IsSymm := by
  have hsum : (∑ j' ∈ Finset.range j, ℰ j' ω)ᵀ = ∑ j' ∈ Finset.range j, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hH : (stageBaseE m.im ℰ ω j)ᵀ = stageBaseE m.im ℰ ω j := by
    simp only [stageBaseE, transpose_add, hopping_transpose_eq, transpose_smul, ← transpose_map,
      hsum]
  obtain ⟨d, hd⟩ : ∃ d, d = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j := ⟨_, rfl⟩
  have hG : d.Gᵀ = d.G := by
    rw [hd]
    simp only [stagePreE, stagePreOfE, baseData, transpose_smul, transpose_nonsing_inv,
      fieldPencil, respHam', transpose_sub, transpose_add, hH, diagonal_transpose, transpose_one]
  have hC : d.Cᵀ = d.C := by
    ext a b
    have h := congrFun (congrFun hG a) b
    simp only [transpose_apply] at h
    simp only [transpose_apply, RespData.C, of_apply, h]
    ring
  have hCi : (d.C⁻¹)ᵀ = d.C⁻¹ := by
    rw [transpose_nonsing_inv, hC]
  rw [← hd]
  ext x z
  have h := congrFun (congrFun hCi x) z
  simp only [transpose_apply] at h
  simp only [transpose_apply, realL, of_apply, h]

end

/-! ### The scale at `s_w` and the two sides of the comparison -/

/-- The scale `h = Y³γu^{−61}` at `s_w`: `0 < h ≤ 1` and `1 ≤ hl²`. -/
private theorem primAux_scale {u γ Y : ℝ} (hu : 23 ≤ u) (hY : 1 / 8 ≤ Y) (hY' : Y ≤ 1 / 2)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) {L : ℝ} (hL : u ^ 63 ≤ γ * L ^ 2) :
    0 < Y ^ 3 * γ / u ^ 61 ∧ Y ^ 3 * γ / u ^ 61 ≤ 1 ∧ 1 ≤ Y ^ 3 * γ / u ^ 61 * L ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h61 : 0 < u ^ 61 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one h61]
    have h1 : Y ^ 3 ≤ 1 := pow_le_one₀ hY0.le (by linarith)
    have h2 := mul_le_mul h1 hγ1 hγ.le zero_le_one
    rw [one_mul] at h2
    exact h2.trans (one_le_pow₀ hu1)
  · rw [div_mul_eq_mul_div, one_le_div h61]
    have h1 : (1 / 8 : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY 3
    have h2 : (23 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have h3 : 1 ≤ Y ^ 3 * u ^ 2 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      norm_num at this
      linarith
    calc u ^ 61 = 1 * u ^ 61 := (one_mul _).symm
      _ ≤ Y ^ 3 * u ^ 2 * u ^ 61 := mul_le_mul_of_nonneg_right h3 h61.le
      _ = Y ^ 3 * u ^ 63 := by ring
      _ ≤ Y ^ 3 * (γ * L ^ 2) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = Y ^ 3 * γ * L ^ 2 := by ring

/-- The tolerance `𝔟^{−ϑ}` of the field is positive and at most `1/2` for `u` large. -/
private theorem primAux_small {u ϑ : ℝ} (hϑ : 0 < ϑ) (hu : (2 : ℝ) ^ ((10000 : ℝ) / ϑ) ≤ u) :
    0 < glueBase u ^ (-ϑ) ∧ glueBase u ^ (-ϑ) ≤ 1 / 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((10000 : ℝ) / ϑ) := by positivity
  have hu0 : 0 < u := h2.trans_le hu
  have e : glueBase u ^ (-ϑ) = (u ^ (ϑ / 10000))⁻¹ := by
    rw [glueBase, ← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
    congr 1
    ring
  have h3 : (2 : ℝ) ≤ u ^ (ϑ / 10000) := by
    have h4 := Real.rpow_le_rpow h2.le hu (show 0 ≤ ϑ / 10000 by positivity)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (10000 : ℝ) / ϑ * (ϑ / 10000) = 1 by field_simp, Real.rpow_one] at h4
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e, one_div]
  exact inv_anti₀ (by norm_num) h3

/-- Bounds with the factors `1 ∓ Δ`, `0 < Δ ≤ 1/2`, give the factors `1/2` and `2`. -/
private theorem primAux_half {A R : Matrix (Site l) (Site l) ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1 / 2) (h1 : LoewnerLe ((1 - Δ) • R) A) (h2 : LoewnerLe A ((1 + Δ) • R)) :
    LoewnerLe ((1 / 2 : ℝ) • R) A ∧ LoewnerLe A ((2 : ℝ) • R) := by
  have e : ∀ (t : ℝ) (f : Site l → ℝ), f ⬝ᵥ ((t • R) *ᵥ f) = t * (f ⬝ᵥ (R *ᵥ f)) :=
    fun t f => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hR : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (R *ᵥ f) := fun f => by
    have h := (h1 f).trans (h2 f)
    rw [e, e] at h
    nlinarith
  refine ⟨fun f => ?_, fun f => ?_⟩
  · refine le_trans ?_ (h1 f)
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR f)
  · refine (h2 f).trans ?_
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR f)

/-- Inversion of a nonzero multiple. -/
private theorem primAux_inv_smul {c : ℂ} (hc : c ≠ 0) (A : Matrix (Site l) (Site l) ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ h]
  · have h' : ¬IsUnit (c • A).det := by
      rw [det_smul, IsUnit.mul_iff, not_and]
      exact fun _ => h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

end Helpers

/-- The free form (17.4) [eq:W4] on cells: at `s_w` the Loewner bounds of the ordinary lines give
the comparison with every partition of the diffusion length, with constants that depend on `B`
only. -/
theorem prim_form (B : ℝ) (hB : 0 < B) : ∃ d₀ am ap : ℝ, 0 < d₀ ∧ 0 < am ∧ am ≤ ap ∧ ∃ u₀ : ℝ,
    ∀ u M T d : ℝ, u₀ ≤ u → EdgeParams (B + 1) d₀ u M T d → ∀ (l : ℕ) [NeZero l] (m : ℂ),
    BasePt 10000 (gluePow B) u (edgeVar M T) (glueBase u) l (4 - d) m →
    ∀ r : RespData l, r.m = u / m.im → r.β = m.im ^ 2 * remVar (edgeVar M T) (60 * Real.log u) →
    (∀ x, 1 / 2 ≤ r.y x ∧ r.y x ≤ 2) → RootState r →
    let d₀' := clData (l := l) (4 - d) u (edgeVar M T) m.im (0, 0) (fun _ => m)
    let L₀ := refL d₀'.Lap (d₀'.β / d₀'.m) (60 * Real.log u)
    LoewnerLe ((1 / 2 : ℝ) • L₀) r.Lap → LoewnerLe r.Lap ((2 : ℝ) • L₀) →
    ∀ G : CellGrid l, G.Comparable (1 / 3) 1 (Real.sqrt (r.m / r.β)) →
      Host.FormEquiv (SpatialData.ofResp r) G am ap := by
  obtain ⟨d₀, c, C, hd₀, hc, hC, hev⟩ := edgeFree_record (B + 1) (gluePow B) (by linarith)
    (by unfold gluePow; linarith)
  obtain ⟨c', hc', hheat⟩ := edgeHeat_low c C hc hC
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 hev
  have hap : (0 : ℝ) < 459 * (8 + 4 * C) := by positivity
  refine ⟨d₀, min (c' / 9206784) (459 * (8 + 4 * C)), 459 * (8 + 4 * C), hd₀,
    lt_min (by positivity) hap, min_le_right _ _, max u₁ 23, ?_⟩
  intro u M T d hu hE l _ m hbase r hrm hrβ hy hroot d₀' L₀ hlo hhi G hG
  have hu23 : 23 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hγ, hγu, h𝔟0, h𝔟2, hu𝔟, hEven, h63, hlB, hfr⟩ := hbase
  obtain ⟨m', hm1, hm2, -, hclean⟩ := hu₁ u ((le_max_left _ _).trans hu) M T d hE l hEven h63 hlB
  have hcl := hclean 10000 (glueBase u) h𝔟0 h𝔟2 hu𝔟
  have hmm : m' = m :=
    freeRoot_unique l (4 - d) (edgeVar M T) hγ hcl.base.2.2.2.2.2.2.2.2 hfr
  subst hmm
  have hY : 0 < m'.im := by linarith
  set γ := edgeVar M T with hγdef
  have hγ1 : γ ≤ 1 := by nlinarith
  -- the scale at `s_w`
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) * Real.log u = Real.log (u ^ 60) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  set h : ℝ := symScale u γ m' * Real.exp (-(60 * Real.log u)) with hh
  have hh_eq : h = m'.im ^ 3 * γ / u ^ 61 := by
    rw [hh, hexp, symScale]; field_simp
  obtain ⟨hh0, hh1, hhl⟩ := primAux_scale hu23 hm1 hm2 hγ hγ1 h63
  rw [← hh_eq] at hh0 hh1 hhl
  have hrh : r.h = h := by
    rw [RespData.h, hrm, hrβ, hh, symScale, remVar]; field_simp
  have hmass : ∀ x, h / 4 ≤ r.mass x ∧ r.mass x ≤ 4 * h := fun x => by
    obtain ⟨h1, h2⟩ := hy x
    have h3 : (1 / 2 : ℝ) ^ 2 ≤ r.y x ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    have h4 : r.y x ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    rw [RespData.mass, hrh]
    constructor
    · have := mul_le_mul_of_nonneg_left h3 hh0.le
      linarith
    · have := mul_le_mul_of_nonneg_left h4 hh0.le
      linarith
  have hKβ : r.m / r.β = h⁻¹ := by rw [← hrh, RespData.h, inv_div]
  set ℓ := Real.sqrt (r.m / r.β) with hℓ
  have hℓsq : ℓ ^ 2 = h⁻¹ := by rw [hℓ, hKβ, Real.sq_sqrt (inv_nonneg.2 hh0.le)]
  have hhℓ : h * ℓ ^ 2 = 1 := by rw [hℓsq, mul_inv_cancel₀ hh0.ne']
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, hKβ]
    exact Real.one_le_sqrt.2 ((one_le_inv₀ hh0).2 hh1)
  have hℓl : ℓ ≤ l := by
    rw [hℓ, hKβ]
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg l, ?_⟩
    rw [inv_le_iff_one_le_mul₀' hh0]
    exact hhl
  -- the pair energy of the positive solution
  have hM : (SpatialData.ofResp r).IsMarkov := by
    obtain ⟨hβ0, hK0, H, E, hH, hpos, hG⟩ := hroot
    have hpen : fieldPencil (H - (E : ℂ) • (1 : Matrix (Anderson2D.Site l) (Anderson2D.Site l) ℂ))
        0 r.β r.ν = fieldPencil H E r.β r.ν := by
      simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero]
    have hH' : RealSym (H - (E : ℂ) • (1 : Matrix (Anderson2D.Site l) (Anderson2D.Site l) ℂ)) := by
      refine ⟨?_, fun x z => ?_⟩
      · refine hH.1.sub ?_
        rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def,
          Complex.conj_ofReal]
      · rw [Matrix.sub_apply, Matrix.smul_apply, Complex.sub_im, hH.2, zero_sub, neg_eq_zero,
          Matrix.one_apply]
        split_ifs <;> simp
    have hpos' : IsPositiveRoot
        (H - (E : ℂ) • (1 : Matrix (Anderson2D.Site l) (Anderson2D.Site l) ℂ)) 0 r.β r.ν := by
      unfold IsPositiveRoot
      rw [hpen]
      exact hpos
    have hr : Host.resp r.m r.β
        (H - (E : ℂ) • (1 : Matrix (Anderson2D.Site l) (Anderson2D.Site l) ℂ)) r.ν = r := by
      have hG' : Host.green (H - (E : ℂ) • (1 : Matrix (Anderson2D.Site l) (Anderson2D.Site l) ℂ))
          r.β r.ν = r.G := by
        rw [Host.green, hpen, hG]
      unfold Host.resp
      rw [hG']
    have h1 := Host.resp_isMarkov hH' hK0 hβ0 hpos'
    rwa [hr] at h1
  intro f
  have hc : (SpatialData.ofResp r).c = r.mass := by simp only [SpatialData.ofResp]
  rw [hc, ← primAux_lap_pair r hM f]
  have hG0 : 0 ≤ G.form r.mass f := by
    have h1 := primAux_form_terms G r.mass f fun a => le_trans (by positivity) (hmass a).1
    exact add_nonneg h1.1 h1.2
  constructor
  · have h1 := primAux_lower G r.mass f hh0 hhℓ hℓ1 hℓl hmass hG
    have h2 := hheat 10000 (gluePow B) u γ (glueBase u) l (4 - d) m' (by linarith) hcl
      (60 * Real.log u) (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ u); positivity)
      r.Lap hlo f
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hG0).trans ?_
    refine le_trans (le_of_eq (mul_comm _ _)) ?_
    rw [← mul_div_assoc, div_le_iff₀ (by norm_num : (0 : ℝ) < 9206784)]
    refine (mul_le_mul_of_nonneg_right h1 hc'.le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (by norm_num))
    rw [hh]
    ring
  · set ρ := ⌈ℓ / 3⌉₊ with hρ
    have hs2 : 2 ≤ Real.exp (60 * Real.log u) := by
      rw [show (60 : ℝ) * Real.log u = Real.log (u ^ 60) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
      exact le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num))
    have hR : 1 ≤ h * ((3 * ρ : ℕ) : ℝ) ^ 2 := by
      have h2 : ℓ ≤ ((3 * ρ : ℕ) : ℝ) := by
        push_cast
        have := Nat.le_ceil (ℓ / 3)
        linarith
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2 2) hh0.le
      rwa [hhℓ] at h3
    have h1 := primAux_upper (l := l) (E := 4 - d) (s := 60 * Real.log u) hu0 hγ hγ1 hfr hC.le
      hcl.free.symbol.2 hs2 f (3 * ρ) (9 * (51 * G.form r.mass f / h)) hR
      fun a b ha hb => primAux_translate G r.mass f hh0 hhℓ hℓ1 hℓl hmass hG a b ha hb
    have h2 := hhi f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (le_of_eq ?_))
    rw [← hh]
    field_simp
    ring

/-- The state of a history at the node of `s_w` is the state of its matrix `Y(A + Y⁻¹∑ℰ + diag X −
E)` at energy `0`, §25.3 [sub:common-path-3]. -/
theorem prim_state {κ : Type} {u γ L₀ : ℝ} {F : Fr n} (hu : 1 < u) (hF : GlueFrame u γ L₀ F)
    (h : Hist l n κ) (hr : RootState (edgeDat u γ F h (F.k F.N))) :
    let H := refMat F.m.im F h.c () h.G
    let ν := (edgeDat u γ F h (F.k F.N)).ν
    edgeDat u γ F h (F.k F.N) = Host.resp (u / F.m.im) (F.bet F.N) H ν ∧ RealSym H ∧
      IsPositiveRoot H 0 (F.bet F.N) ν := by
  intro H ν
  have hY : 0 < F.m.im := by linarith [hF.root.1]
  have hY' : (F.m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hγ : 1 / F.𝔪 = γ := by rw [hF.var.2.2, one_div, inv_inv]
  have hk : StrictMono F.k := hF.stages.1
  have hlast : lastJoin F.k (F.k F.N) = F.N := lastJoin_self hk _
  have hlt : ¬F.k F.N < F.k 0 := not_lt.2 (hk.monotone (Nat.zero_le _))
  have hblocks : ∀ j, stageCorrE' h.lift j (ptOf h.G) = stageCorrE' h.c j () := fun j => by
    simp only [stageCorrE', Hist.lift]
  set x := gridX F.g γ (F.k F.N) (ptOf h.G) with hx
  set t := gridTime F.g (F.k F.N) with ht
  set H0 := stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) (F.N + 1) with hH0
  set ν₀ := (stageRootE F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
    (ptOf h.G) (F.k F.N)).getD 0 with hν₀
  have hdat : edgeDat u γ F h (F.k F.N) =
      AndersonEdge.baseData H0 F.E u γ F.m.im (x, t) ν₀ := by
    simp only [edgeDat, AndersonEdge.stageData', stageDataE, ite_eq_right hlt, hlast, ← hx, ← ht,
      ← hH0, ← hν₀]
  have hH : H = (F.m.im : ℂ) • (respHam' H0 x -
      (F.E : ℂ) • (1 : Matrix (Anderson2D.Site l) (Anderson2D.Site l) ℂ)) := by
    have h1 : stageBase' F.m.im h.c () (F.N + 1) = H0 := by
      simp only [hH0, stageBase', stageBaseE, hblocks]
    simp only [H, refMat, h1, hγ, ← hx]
  have hbet : F.bet F.N = F.m.im ^ 2 * remVar γ t := by rw [Fr.bet, hγ]
  have hν : ν = fun y => ν₀ y / (F.m.im : ℂ) := by
    simp only [ν, hdat, AndersonEdge.baseData]
  set P := fieldPencil (respHam' H0 x) F.E (remVar γ t) ν₀ with hP
  have hpen : fieldPencil H 0 (F.bet F.N) ν = (F.m.im : ℂ) • P := by
    rw [hP, hH, hbet, hν]
    ext a b
    simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      field_simp
    · ring
  have hgreen : Host.green H (F.bet F.N) ν = ((F.m.im⁻¹ : ℝ) : ℂ) • P⁻¹ := by
    rw [Host.green, hpen, primAux_inv_smul hY', Complex.ofReal_inv]
  have hstate : edgeDat u γ F h (F.k F.N) = Host.resp (u / F.m.im) (F.bet F.N) H ν := by
    rw [hdat]
    unfold AndersonEdge.baseData Host.resp
    rw [hgreen, hbet, hν, ← hP]
  have hsymm : ∀ a b, H b a = H a b := by
    have hsum : (∑ j ∈ Finset.range (F.N + 1), stageCorrE' h.lift j (ptOf h.G))ᵀ =
        ∑ j ∈ Finset.range (F.N + 1), stageCorrE' h.lift j (ptOf h.G) := by
      rw [transpose_sum]
      exact Finset.sum_congr rfl fun j _ => (stageCorrE'_isSymm h.lift j _).eq
    have h1 : H0ᵀ = H0 := by
      simp only [hH0, stageBaseE, transpose_add, hopping_transpose_eq, transpose_smul,
        ← transpose_map, hsum]
    have h2 : Hᵀ = H := by
      rw [hH]
      simp only [respHam', transpose_smul, transpose_sub, transpose_add, h1, diagonal_transpose,
        transpose_one]
    intro a b
    exact congrFun (congrFun h2 a) b
  have hreal : ∀ a b, (H a b).im = 0 := by
    intro a b
    have h1 : (Anderson2D.hopping l a b).im = 0 := by
      rw [host_hopping_apply]
      split_ifs <;> simp
    rw [hH]
    simp only [hH0, respHam', stageBaseE, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;>
      simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im, Complex.zero_im, Complex.one_re, Complex.zero_re,
        h1] <;> ring
  have hHs : RealSym H := by
    refine ⟨?_, hreal⟩
    ext a b
    rw [conjTranspose_apply, hsymm a b, Complex.star_def, Complex.conj_eq_iff_im.2 (hreal a b)]
  refine ⟨hstate, hHs, ?_⟩
  obtain ⟨-, -, H₁, E₁, -, hpos, hG⟩ := hr
  have hβ1 : (edgeDat u γ F h (F.k F.N)).β = F.bet F.N := by rw [hstate]; simp only [Host.resp]
  have hG1 : (edgeDat u γ F h (F.k F.N)).G = Host.green H (F.bet F.N) ν := by
    rw [hstate]; simp only [Host.resp]
  have hν1 : (edgeDat u γ F h (F.k F.N)).ν = ν := by simp only [ν]
  rw [hβ1, hν1] at hpos hG
  rw [hG1] at hG
  have hdet : IsUnit (fieldPencil H 0 (F.bet F.N) ν).det := by
    have h1 : IsUnit (Host.green H (F.bet F.N) ν).det := by
      rw [hG]
      exact Matrix.isUnit_nonsing_inv_det _ hpos.1
    exact Matrix.isUnit_nonsing_inv_det_iff.1 h1
  refine ⟨hdet, fun y => ?_, hpos.2.2⟩
  have e : (fieldPencil H 0 (F.bet F.N) ν)⁻¹ = (fieldPencil H₁ E₁ (F.bet F.N) ν)⁻¹ := by
    rw [← hG, Host.green]
  rw [e]
  exact hpos.2.1 y

/-- The bounds of the run at `s_w`, for every history on which the primary square passes, §25.3
[sub:common-path-3]; the form constants depend on `B` only and come before the orders. -/
theorem prim_end (B : ℝ) (hB : 0 < B) : ∃ d₀ am ap : ℝ, 0 < d₀ ∧ 0 < am ∧ am ≤ ap ∧
    ∀ (c : PrimCst) (Mo : ℕ) (L₀ : ℝ), c.Ok → 1 ≤ L₀ → ∃ u₀ : ℝ, ∀ u M T d : ℝ, u₀ ≤ u →
    EdgeParams (B + 1) d₀ u M T d → ∀ (l : ℕ) [NeZero l] (m : ℂ),
    BasePt 10000 (gluePow B) u (edgeVar M T) (glueBase u) l (4 - d) m →
    ∀ (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    let F := glueFr (4 - d) (edgeVar M T) (glueBase u) 19 m g N k
    GlueFrame u (edgeVar M T) L₀ F → ∀ (ι : Type) (kk : ι → ℕ)
      (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (κ : Type) (h : Hist l n κ),
    PrimLines u (edgeVar M T) F c Mo S₀ κ h N → ∃ ν : Site l → ℂ,
      PrimEnd (u / m.im) (F.bet N) (m / (m.im : ℂ)) (glueBase u) c Mo am ap S₀
        (refMat m.im F h.c () h.G) ν := by
  obtain ⟨d₀, am, ap, hd₀, ham, hamp, u₁, hform⟩ := prim_form B hB
  refine ⟨d₀, am, ap, hd₀, ham, hamp, fun c Mo L₀ hc _ => ?_⟩
  refine ⟨max u₁ (max 23 ((2 : ℝ) ^ ((10000 : ℝ) / c.ϑ))), ?_⟩
  intro u M T d hu hE l _ m hbase n g N k F hF ι kk S₀ κ h hP
  have hbase₀ := hbase
  have hFm : F.m = m := by simp only [F, glueFr]
  have hFN : F.N = N := by simp only [F, glueFr]
  have hF𝔟 : F.𝔟 = glueBase u := by simp only [F, glueFr]
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu23 : 23 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu2 : (2 : ℝ) ^ ((10000 : ℝ) / c.ϑ) ≤ u :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  obtain ⟨⟨hTw, -, -⟩, hend⟩ := hP
  obtain ⟨hroot, hterm, hlists⟩ := hend rfl
  obtain ⟨hstate, hH, hpos⟩ := prim_state (by linarith : 1 < u) hF h hroot
  set ν := (edgeDat u (edgeVar M T) F h (F.k F.N)).ν with hνdef
  set H := refMat F.m.im F h.c () h.G with hHdef
  refine ⟨ν, ?_⟩
  rw [← hFm, ← hFN, ← hF𝔟]
  have hgood := hTw.2.1 (F.k F.N) (hF.stages.1.monotone (Nat.zero_le _)) le_rfl
  have hs : gridTime F.g (F.k F.N) = 60 * Real.log u := hF.stages.2.2.2.1
  have hsdat : stageData' F.E u (edgeVar M T) F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g h.lift F.k
      (ptOf h.G) (F.k F.N) = edgeDat u (edgeVar M T) F h (F.k F.N) := by
    simp only [edgeDat]
  rw [hsdat, hs] at hgood
  obtain ⟨hord, -, -, hlate⟩ := hgood
  obtain ⟨hnear, hlo, hhi, hgap, -, -, -, -, -, hpass, -, -⟩ := hord
  obtain ⟨hΔ0, hΔ1⟩ := primAux_small hc.last.1 hu2
  have h𝔟 : F.𝔟 = glueBase u := hF.base
  rw [← h𝔟] at hΔ0 hΔ1
  have hy : ∀ x, 1 / 2 ≤ (edgeDat u (edgeVar M T) F h (F.k F.N)).y x ∧
      (edgeDat u (edgeVar M T) F h (F.k F.N)).y x ≤ 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((hnear x).trans hΔ1)
    have hY : F.m.im ≠ 0 := by
      have := hF.root.1
      positivity
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY, abs_le] at h1
    unfold RespData.y
    constructor <;> linarith [h1.1, h1.2]
  have hJ : ∀ m' ≤ Mo, (edgeDat u (edgeVar M T) F h (F.k F.N)).J m' ≤ c.Cm m' := by
    have h1 : 31 * Real.log u ≤ 60 * Real.log u := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ u)
      linarith
    exact (hlate h1).2
  obtain ⟨-, -, -, -, -, -, h63, -, -⟩ := hbase
  obtain ⟨hh0, -, hhl⟩ := primAux_scale hu23 hF.root.1 hF.root.2 hF.var.1 hF.var.2.1 h63
  have hdh : (edgeDat u (edgeVar M T) F h (F.k F.N)).h =
      F.m.im ^ 3 * edgeVar M T / u ^ 61 := by
    have h1 : 1 / F.𝔪 = edgeVar M T := by rw [hF.var.2.2, one_div, inv_inv]
    have h2 : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
      rw [Real.exp_neg, show (60 : ℝ) * Real.log u = Real.log (u ^ 60) by
        rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    have hY : F.m.im ≠ 0 := by
      have := hF.root.1
      positivity
    rw [hstate]
    simp only [RespData.h, Host.resp]
    rw [Fr.bet, h1, hs, remVar, h2]
    field_simp
  have hC := primAux_C_symm hroot
  have hdh0 : 0 < (edgeDat u (edgeVar M T) F h (F.k F.N)).h := by rw [hdh]; exact hh0
  have hdhl : 1 / Real.sqrt (edgeDat u (edgeVar M T) F h (F.k F.N)).h ≤ l := by
    have h1 : 1 / Real.sqrt (edgeDat u (edgeVar M T) F h (F.k F.N)).h =
        Real.sqrt (edgeDat u (edgeVar M T) F h (F.k F.N)).h⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    rw [h1]
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg l, ?_⟩
    rw [inv_le_iff_one_le_mul₀' hdh0, hdh]
    exact hhl
  have hsp : ∀ 𝔅 𝔙 : Finset ℕ, 𝔅 ⊆ Finset.range (Mo + 1) → 𝔙 ⊆ Finset.range (Mo + 1) →
      Host.SpatialBounds (edgeDat u (edgeVar M T) F h (F.k F.N)) 𝔅 𝔙 c.Cm c.Cv :=
    fun 𝔅 𝔙 h𝔅 h𝔙 => primAux_spatial _ hC hdh0 hdhl hJ hterm 𝔅 𝔙 h𝔅 h𝔙
  have hroot' := hroot
  rw [hstate] at hsp hy hroot' hlo hhi hpass hgap hlists
  have hFE : ∀ G : CellGrid l, G.Comparable (1 / 3) 1 (Real.sqrt ((u / F.m.im) / F.bet F.N)) →
      Host.FormEquiv (SpatialData.ofResp (Host.resp (u / F.m.im) (F.bet F.N) H ν)) G am ap := by
    intro G hG
    have h1 : 1 / F.𝔪 = edgeVar M T := by rw [hF.var.2.2, one_div, inv_inv]
    have hbet : F.bet F.N = F.m.im ^ 2 * remVar (edgeVar M T) (60 * Real.log u) := by
      rw [Fr.bet, h1, hs]
    have h2 := primAux_half hΔ0 hΔ1 hlo hhi
    have h3 := hform u M T d hu1 hE l m hbase₀ (Host.resp (u / F.m.im) (F.bet F.N) H ν)
    exact h3 (by simp only [Host.resp, hFm]) (by simp only [Host.resp]; exact hbet) hy hroot'
      h2.1 h2.2 G (by simpa only [Host.resp] using hG)
  refine ⟨⟨hH, hpos⟩, hnear, ?_, hsp, hFE, hpass, hlists⟩
  intro v
  exact hgap v

/-- The incoming states of a primary square meet the hypotheses of the residual of a cell, (17.2)
[eq:W2]: the normalized root, the passive diagonal and the restricted squares. -/
theorem prim_copies (c : PrimCst) (hc : c.Ok) (Mo : ℕ) (L₀ : ℝ) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ,
    ∀ (u γ : ℝ) (n : ℕ) (F : Fr n), u₀ ≤ u → GlueFrame u γ L₀ F → ∀ (l : ℕ) [NeZero l],
    ∀ (ι : Type) (kk : ι → ℕ) (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (κ : Type)
      (h : Hist l n κ), PrimLines u γ F c Mo S₀ κ h F.N →
    ∀ j ≤ F.N, RankCopy (edgePre u γ F h j) (u / F.m.im) (F.bet j) c.CP ∧
      TrSets (edgePre u γ F h j) u c.C₁ := by
  refine ⟨max 2 ((2 : ℝ) ^ ((10000 : ℝ) / c.ϑ)), ?_⟩
  intro u γ n F hu hF l _ ι kk S₀ κ h hP j hj
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  obtain ⟨⟨hTw, -, hSets⟩, -⟩ := hP
  refine ⟨?_, hSets j hj u (Or.inl rfl)⟩
  have hinc := (hTw.2.2 j hj).1
  have hpre : stagePre' F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g h.lift F.k (ptOf h.G) j =
      edgePre u γ F h j := by
    simp only [edgePre]
  rw [hpre] at hinc
  obtain ⟨hord, -⟩ := hinc
  obtain ⟨hnear, -, -, -, -, -, -, -, -, hpass, -, -⟩ := hord
  obtain ⟨-, hΔ1⟩ := primAux_small hc.last.1 ((le_max_right _ _).trans hu)
  have h𝔟 : F.𝔟 = glueBase u := hF.base
  rw [← h𝔟] at hΔ1
  have hY : 0 < F.m.im := by linarith [hF.root.1]
  have h𝔟1 : 1 < F.𝔟 := by
    rw [h𝔟, glueBase]
    exact Real.one_lt_rpow (by linarith) (by norm_num)
  have hy : ∀ x, 1 / 2 ≤ (edgePre u γ F h j).y x ∧ (edgePre u γ F h j).y x ≤ 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((hnear x).trans hΔ1)
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne', abs_le] at h1
    unfold RespData.y
    constructor <;> linarith [h1.1, h1.2]
  have hsE : ∀ i ω, (stageCorrE' h.lift i ω).IsSymm := fun i ω => stageCorrE'_isSymm h.lift i ω
  have hdef : edgePre u γ F h j = stagePreE F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (stageCorrE' h.lift) F.k (ptOf h.G) j := by
    simp only [edgePre, AndersonEdge.stagePre']
  have hγ : 1 / F.𝔪 = γ := by rw [hF.var.2.2, one_div, inv_inv]
  have hm : (edgePre u γ F h j).m = u / F.m.im := by
    simp only [hdef, stagePreE, stagePreOfE, AndersonEdge.baseData]
  have hβ : (edgePre u γ F h j).β = F.bet j := by
    simp only [hdef, stagePreE, stagePreOfE, AndersonEdge.baseData, Fr.bet, hγ]
  have hsym : (realL (edgePre u γ F h j)).IsSymm := by
    rw [hdef]
    exact primAux_pre_symm F.E u γ F.𝔟 _ F.m F.g F.k hsE (ptOf h.G) j
  have hinv : (edgePre u γ F h j).C⁻¹ = (realL (edgePre u γ F h j)).map Complex.ofReal -
      Complex.I • (1 : Matrix (Anderson2D.Site l) (Anderson2D.Site l) ℂ) := by
    rcases warmRun_pre_state F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g hsE hF.stages.1
      hF.var.1 (by linarith : 0 < u) hY h𝔟1 (ptOf h.G) j with ⟨-, -, h1⟩ | ⟨-, h1⟩
    · rw [hdef]
      exact h1
    · rw [← hdef] at h1
      have h2 := (hnear 0).trans hΔ1
      rw [h1, Pi.zero_apply, zero_sub, norm_neg] at h2
      have h3 := Complex.abs_im_le_norm (F.m / (F.m.im : ℂ))
      rw [Complex.div_ofReal_im, div_self hY.ne', abs_one] at h3
      linarith
  exact ⟨hm, hβ, hy, hinv, hsym, hpass⟩

end AndersonEdge
