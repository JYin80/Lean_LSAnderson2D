module

public import AndersonEdge.Mesh.Coefficients

/-!
# The fields of two meshes as step functions

(8.8) [disp:proxy:8], with one explicit random constant for a pair of meshes.
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-- `‖J_N f - J_{N'} f'‖_∞`, read on the pieces, (8.8) [disp:proxy:8]. -/
def stepGap {ι E : Type*} [NormedAddCommGroup E] {N N' : ℕ} (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
    (c' : ι → Site N') (f : Site N → E) (f' : Site N' → E) : ℝ :=
  ⨆ i : {i // (S i).Nonempty}, ‖f (c i) - f' (c' i)‖

/-- `m² n^{-1/4} + m³ / n` with `m = ⌊n^{1/16}⌋`, the second line of (8.8) [disp:proxy:8]. -/
def gapRate (n : ℕ) : ℝ :=
  (meshCut n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) + (meshCut n : ℝ) ^ 3 / n

/-- The random constant of a pair of meshes in (8.8), (8.9): the two constants of
(8.5) [disp:proxy:5] and the normalized differences of the first two lines of
(8.8) [disp:proxy:8]. -/
def meshPairP {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N'] (S : ι → Set (ℝ × ℝ))
    (c : ι → Site N) (c' : ι → Site N') (h h' : ℝ) (g : ι → ℝ) : ℝ :=
  meshP (N * h) (meshField S c g) + meshP (N' * h') (meshField S c' g) +
    (meshCut (min N N') : ℝ) ^ (3 / 4 : ℝ) *
      stepGap S c c' (massField (N * h) (meshField S c g))
        (massField (N' * h') (meshField S c' g)) +
    (gapRate (min N N'))⁻¹ *
      stepGap S c c'
        (lowPass (meshCut (min N N')) fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ))
        (lowPass (meshCut (min N N')) fun x => ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ))

/-! ### A smoothing kernel on the grid -/

/-- The weights `(j + 1)(m + 1 - j)`, normalized in `ℓ²`: their increments are of order `1/m`,
§8.4 [ss:proxy:4]. -/
private lemma lowField_weights {m : ℕ} (hm : 1 ≤ m) : ∃ β : ℕ → ℝ,
    (∀ j ∈ Finset.range (m + 1), |β j| ≤ 1) ∧ β (m + 1) = 0 ∧
      ∑ j ∈ Finset.range (m + 1), β j ^ 2 = 1 ∧
      β 0 ^ 2 + ∑ j ∈ Finset.range (m + 1), (β j - β (j + 1)) ^ 2 ≤ 30 / (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M : ℝ := (m : ℝ) + 1 with hM
  have hclosed : ∀ L : ℕ, ∑ j ∈ Finset.range L, (((j : ℝ) + 1) * (M - j)) ^ 2 =
      (M + 1) ^ 2 * (L * (L + 1) * (2 * L + 1) / 6) - 2 * (M + 1) * (L * (L + 1) / 2) ^ 2 +
        L * (L + 1) * (2 * L + 1) * (3 * (L : ℝ) ^ 2 + 3 * L - 1) / 30 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  set T : ℝ := M * (M + 1) * (M + 2) * (M ^ 2 + 2 * M + 2) / 30 with hT
  have hMpos : 0 < M := by positivity
  have hTpos : 0 < T := by positivity
  have hsum : ∑ j ∈ Finset.range (m + 1), (((j : ℝ) + 1) * (M - j)) ^ 2 = T := by
    rw [hclosed]
    push_cast
    rw [← hM, hT]
    ring
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
  have hs0 : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hone : ∑ j ∈ Finset.range (m + 1), (((j : ℝ) + 1) * (M - j) / Real.sqrt T) ^ 2 = 1 := by
    simp only [div_pow, hs]
    rw [← Finset.sum_div, hsum, div_self hTpos.ne']
  refine ⟨fun j => ((j : ℝ) + 1) * (M - j) / Real.sqrt T, fun j hj => ?_, ?_, hone, ?_⟩
  · rw [← sq_le_one_iff_abs_le_one]
    refine le_of_le_of_eq ?_ hone
    exact Finset.single_le_sum (f := fun j : ℕ => (((j : ℝ) + 1) * (M - j) / Real.sqrt T) ^ 2)
      (fun i _ => sq_nonneg _) hj
  · simp only [Nat.cast_add, Nat.cast_one, ← hM, sub_self, mul_zero, zero_div]
  · have h0 : (((0 : ℕ) : ℝ) + 1) * (M - (0 : ℕ)) / Real.sqrt T = M / Real.sqrt T := by simp
    have h1 : ∀ j ∈ Finset.range (m + 1), (((j : ℝ) + 1) * (M - j) / Real.sqrt T -
        (((j + 1 : ℕ) : ℝ) + 1) * (M - (j + 1 : ℕ)) / Real.sqrt T) ^ 2 ≤ M ^ 2 / T := by
      intro j hj
      have hj1 : (j : ℝ) + 1 ≤ M := by
        rw [hM]
        exact_mod_cast Finset.mem_range.mp hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [← sub_div, div_pow, hs]
      refine div_le_div_of_nonneg_right ?_ hTpos.le
      push_cast
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2 <;> nlinarith
    dsimp only
    rw [h0, div_pow, hs]
    refine (add_le_add le_rfl (Finset.sum_le_sum h1)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [← hM]
    have e : M ^ 2 / T + M * (M ^ 2 / T) = 30 * M / ((M + 2) * (M ^ 2 + 2 * M + 2)) := by
      rw [hT]
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (m : ℝ) ^ 2 ≤ M ^ 2 + 2 * M + 2 := by nlinarith
    have h3 : M * (m : ℝ) ^ 2 ≤ (M + 2) * (M ^ 2 + 2 * M + 2) :=
      mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    linarith

/-- The square of a trigonometric sum on one factor of the grid, §3.1 [ext:2.1]. -/
private lemma lowField_sq {N : ℕ} [NeZero N] (L : ℕ) (b : ℕ → ℂ) (t : ZMod N) :
    ((‖∑ j ∈ Finset.range L, b j * ZMod.stdAddChar ((j : ZMod N) * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range L,
        b j * (starRingEnd ℂ) (b l) * ZMod.stdAddChar (((j : ZMod N) - (l : ZMod N)) * t) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, sub_mul, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
  ring

/-- Parseval on one factor of the grid, §3.1 [ext:2.1]. -/
private lemma lowField_parseval {N L : ℕ} [NeZero N] (hL : L ≤ N) (b : ℕ → ℂ) :
    (N : ℝ)⁻¹ * ∑ t : ZMod N, ‖∑ j ∈ Finset.range L, b j * ZMod.stdAddChar ((j : ZMod N) * t)‖ ^ 2 =
      ∑ j ∈ Finset.range L, ‖b j‖ ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have horth : ∀ a : ZMod N,
      ∑ y : ZMod N, (ZMod.stdAddChar (a * y) : ℂ) = if a = 0 then (N : ℂ) else 0 := by
    intro a
    have h := AddChar.sum_mulShift (R' := ℂ) a (ZMod.isPrimitive_stdAddChar N)
    simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero] at h
    simpa only [mul_comm] using h
  have key : ((∑ t : ZMod N,
      ‖∑ j ∈ Finset.range L, b j * ZMod.stdAddChar ((j : ZMod N) * t)‖ ^ 2 : ℝ) : ℂ) =
      N * ((∑ j ∈ Finset.range L, ‖b j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun t _ => lowField_sq L b t, Finset.sum_comm,
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j hj]
    · rw [← Finset.mul_sum, horth, ite_eq_left (sub_self _), Complex.mul_conj', mul_comm]
      push_cast
      ring
    · intro l hl hlj
      rw [← Finset.mul_sum, horth, ite_eq_right, mul_zero]
      intro h
      have h1 := (ZMod.natCast_eq_natCast_iff' j l N).mp (sub_eq_zero.mp h)
      rw [Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans_le hL),
        Nat.mod_eq_of_lt ((Finset.mem_range.mp hl).trans_le hL)] at h1
      exact hlj h1.symm
  have key' : ∑ t : ZMod N,
      ‖∑ j ∈ Finset.range L, b j * ZMod.stdAddChar ((j : ZMod N) * t)‖ ^ 2 =
      N * ∑ j ∈ Finset.range L, ‖b j‖ ^ 2 := by exact_mod_cast key
  rw [key', ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

/-- The kernel of the smoothing has mass one and second moment of order `1/m²`,
§8.4 [ss:proxy:4]. -/
private lemma lowField_kernel {m : ℕ} (hm : 1 ≤ m) : ∃ β : ℕ → ℝ,
    (∀ j ∈ Finset.range (m + 1), |β j| ≤ 1) ∧ ∀ (N : ℕ) [NeZero N], m + 2 ≤ N →
      (N : ℝ)⁻¹ * ∑ t : ZMod N,
          ‖∑ j ∈ Finset.range (m + 1), (β j : ℂ) * ZMod.stdAddChar ((j : ZMod N) * t)‖ ^ 2 = 1 ∧
        (N : ℝ)⁻¹ * ∑ t : ZMod N,
          ‖∑ j ∈ Finset.range (m + 1), (β j : ℂ) * ZMod.stdAddChar ((j : ZMod N) * t)‖ ^ 2 *
            ‖(ZMod.stdAddChar t : ℂ) - 1‖ ^ 2 ≤ 30 / (m : ℝ) ^ 2 := by
  obtain ⟨β, h1, h0, hone, hD⟩ := lowField_weights hm
  refine ⟨β, h1, fun N _ hN => ⟨?_, ?_⟩⟩
  · rw [lowField_parseval (by omega)]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hone
  · obtain ⟨γ, hγ0, hγs⟩ : ∃ γ : ℕ → ℂ, γ 0 = -(β 0 : ℂ) ∧
        ∀ j, γ (j + 1) = (β j : ℂ) - β (j + 1) :=
      ⟨fun j => Nat.casesOn j (-(β 0 : ℂ)) fun i => (β i : ℂ) - β (i + 1), rfl, fun _ => rfl⟩
    have hγ : ∀ t : ZMod N,
        (∑ j ∈ Finset.range (m + 1), (β j : ℂ) * ZMod.stdAddChar ((j : ZMod N) * t)) *
          ((ZMod.stdAddChar t : ℂ) - 1) =
        ∑ j ∈ Finset.range (m + 2), γ j * ZMod.stdAddChar ((j : ZMod N) * t) := by
      intro t
      have e1 : ∑ j ∈ Finset.range (m + 1), (β j : ℂ) * ZMod.stdAddChar ((j : ZMod N) * t) =
          (β 0 : ℂ) + ∑ j ∈ Finset.range (m + 1),
            (β (j + 1) : ℂ) * ZMod.stdAddChar (((j + 1 : ℕ) : ZMod N) * t) := by
        have h2 := Finset.sum_range_succ
          (fun j : ℕ => (β j : ℂ) * ZMod.stdAddChar ((j : ZMod N) * t)) (m + 1)
        rw [h0, Complex.ofReal_zero, zero_mul, add_zero] at h2
        rw [← h2, Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
        ring
      have e2 : (∑ j ∈ Finset.range (m + 1), (β j : ℂ) * ZMod.stdAddChar ((j : ZMod N) * t)) *
          (ZMod.stdAddChar t : ℂ) = ∑ j ∈ Finset.range (m + 1),
            (β j : ℂ) * ZMod.stdAddChar (((j + 1 : ℕ) : ZMod N) * t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, AddChar.map_add_eq_mul, mul_assoc]
      rw [mul_sub, mul_one, e2, e1, Finset.sum_range_succ' _ (m + 1)]
      simp only [hγ0, hγs, sub_mul, Finset.sum_sub_distrib, Nat.cast_zero, zero_mul,
        AddChar.map_zero_eq_one, mul_one]
      ring
    simp only [← mul_pow, ← norm_mul, hγ]
    rw [lowField_parseval hN, Finset.sum_range_succ', add_comm]
    refine le_trans (le_of_eq ?_) hD
    simp only [hγ0, hγs, norm_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]

/-! ### Distances and characters -/

/-- The squared periodic distance in terms of the characters of frequency one, §3.2 [ext:2.2]. -/
private lemma lowField_dist {N : ℕ} [NeZero N] (x t : Site N) :
    gridDist (x - t) x ^ 2 ≤
      ‖(ZMod.stdAddChar t.1 : ℂ) - 1‖ ^ 2 + ‖(ZMod.stdAddChar t.2 : ℂ) - 1‖ ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h : ∀ j : ZMod N, ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
    intro j
    have h : (ZMod.stdAddChar j : ℂ) =
        Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      congr 1
      push_cast
      ring
    have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
    rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
    ring
  have hs : gridSymbol t = (N : ℝ) ^ 2 *
      (‖(ZMod.stdAddChar t.1 : ℂ) - 1‖ ^ 2 + ‖(ZMod.stdAddChar t.2 : ℂ) - 1‖ ^ 2) := by
    rw [h, h, gridSymbol]
    ring
  have hlo := (gridSymbol_bounds t).1
  have hd : ∀ a b : ZMod N, cyclicDist (a - b) a = b.valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, sub_sub_cancel_left, sub_sub_cancel, ZMod.valMinAbs_natAbs_eq_min, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · exact min_comm _ _
  have hz : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hg : gridDist (x - t) x ^ 2 ≤ freqSq t / (N : ℝ) ^ 2 := by
    rw [gridDist, torusDist, Prod.fst_sub, Prod.snd_sub, hd, hd, div_pow, freqSq, ← hz, ← hz,
      Nat.cast_max]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases le_total (t.1.valMinAbs.natAbs : ℝ) (t.2.valMinAbs.natAbs : ℝ) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  refine hg.trans ?_
  rw [div_le_iff₀ (by positivity), mul_comm, ← hs]
  have h0 : 0 ≤ freqSq t := by unfold freqSq; positivity
  linarith

/-- `s^{3/4} ≤ m^{-3/4} (1 + m² s²)`, §8.4 [ss:proxy:4]. -/
private lemma lowField_rpow {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    s ^ (3 / 4 : ℝ) ≤ m ^ (-(3 / 4) : ℝ) * (1 + m ^ 2 * s ^ 2) := by
  have h : s ^ (3 / 4 : ℝ) = m ^ (-(3 / 4) : ℝ) * (m * s) ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow hm.le hs, ← mul_assoc, ← Real.rpow_add hm]
    norm_num
  rw [h, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm.le _)
  have h0 : 0 ≤ m * s := by positivity
  rcases le_total (m * s) 1 with h1 | h1
  · exact (Real.rpow_le_one h0 h1 (by norm_num)).trans (by nlinarith [sq_nonneg (m * s)])
  · have h2 : (m * s) ^ (3 / 4 : ℝ) ≤ (m * s) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_two] at h2
    linarith

/-- Membership in the box of low frequencies, §8.4 [ss:proxy:4]. -/
private lemma lowField_mem_box {m : ℕ} {k : ℤ × ℤ} :
    k ∈ lowBox m ↔ (-(m : ℤ) ≤ k.1 ∧ k.1 ≤ m) ∧ -(m : ℤ) ≤ k.2 ∧ k.2 ≤ m := by
  simp only [lowBox, Finset.mem_product, Finset.mem_Icc]

/-- Smoothing with weights on the box of low frequencies that are common to all meshes; the error
is `C m^{-3/4}` times the Hölder seminorm of exponent `3/4`, for the first line of
(8.8) [disp:proxy:8]. -/
private lemma lowField_smooth {m : ℕ} (hm : 1 ≤ m) : ∃ W : ℤ × ℤ → ℂ,
    (∀ k, ‖W k‖ ≤ 16 * (m : ℝ) ^ 4) ∧ ∀ (N : ℕ) [NeZero N], m + 2 ≤ N →
      ∀ (f : Site N → ℝ) (x : Site N),
        ‖(f x : ℂ) - ∑ k ∈ lowBox m, W k * (gridHat (fun y => (f y : ℂ)) (lowSite N k) *
            phase N (lowSite N k) x)‖ ≤
          61 * holderSemi (3 / 4) f * (m : ℝ) ^ (-(3 / 4) : ℝ) := by
  classical
  obtain ⟨β, hβ, hker⟩ := lowField_kernel hm
  set Q := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1)) with hQ
  let κ : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ := fun q =>
    ((q.1.1 : ℤ) - q.1.2, (q.2.1 : ℤ) - q.2.2)
  let b : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun q =>
    (β q.1.1 : ℂ) * (starRingEnd ℂ) (β q.1.2) * ((β q.2.1 : ℂ) * (starRingEnd ℂ) (β q.2.2))
  have hκ : ∀ q ∈ Q, κ q ∈ lowBox m := by
    intro q hq
    simp only [hQ, Finset.mem_product, Finset.mem_range] at hq
    rw [lowField_mem_box]
    simp only [κ]
    omega
  have hb : ∀ q ∈ Q, ‖b q‖ ≤ 1 := by
    intro q hq
    simp only [hQ, Finset.mem_product] at hq
    simp only [b, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ∀ x y : ℝ, 0 ≤ y → x ≤ 1 → y ≤ 1 → x * y ≤ 1 := fun x y h0 hx hy =>
      (mul_le_mul hx hy h0 zero_le_one).trans_eq (one_mul 1)
    exact h1 _ _ (by positivity) (h1 _ _ (abs_nonneg _) (hβ _ hq.1.1) (hβ _ hq.1.2))
      (h1 _ _ (abs_nonneg _) (hβ _ hq.2.1) (hβ _ hq.2.2))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  refine ⟨fun k => ∑ q ∈ Q with κ q = k, b q, fun k => ?_, fun N _ hN f x => ?_⟩
  · refine (norm_sum_le_of_le _ fun q hq => hb q (Finset.mem_filter.mp hq).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ((Finset.filter (fun q => κ q = k) Q).card : ℝ) ≤ Q.card :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    refine h1.trans ?_
    simp only [hQ, Finset.card_product, Finset.card_range]
    push_cast
    have h2 : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc ((m : ℝ) + 1) * (m + 1) * ((m + 1) * (m + 1)) = ((m : ℝ) + 1) ^ 4 := by ring
      _ ≤ (2 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ = 16 * (m : ℝ) ^ 4 := by ring
  · obtain ⟨hone, hvar⟩ := hker N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    set K : ZMod N → ℝ := fun t =>
      ‖∑ j ∈ Finset.range (m + 1), (β j : ℂ) * ZMod.stdAddChar ((j : ZMod N) * t)‖ ^ 2 with hK
    set u : ZMod N → ℝ := fun t => ‖(ZMod.stdAddChar t : ℂ) - 1‖ ^ 2 with hu
    have hK0 : ∀ t, 0 ≤ K t := fun t => sq_nonneg _
    have hKc : ∀ t : Site N, ((K t.1 * K t.2 : ℝ) : ℂ) =
        ∑ q ∈ Q, b q * phase N (lowSite N (κ q)) t := by
      intro t
      rw [Complex.ofReal_mul, hK]
      dsimp only
      rw [lowField_sq, lowField_sq, ← Finset.sum_product', ← Finset.sum_product',
        Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [b, κ, phase, lowSite, Int.cast_sub, Int.cast_natCast]
      ring
    have hshift : ∀ κ' : Site N, ((N : ℂ) ^ 2)⁻¹ * ∑ t, phase N κ' t * (f (x - t) : ℂ) =
        gridHat (fun y => (f y : ℂ)) κ' * phase N κ' x := by
      intro κ'
      rw [gridHat, mul_assoc, Finset.sum_mul]
      congr 1
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun t => ?_
      rw [Equiv.subLeft_apply]
      have h : phase N κ' t = star (phase N κ' (x - t)) * phase N κ' x := by
        simp only [phase, star_mul', Complex.star_def, ← AddChar.map_neg_eq_conj, Prod.fst_sub,
          Prod.snd_sub]
        have e1 : κ'.1 * t.1 = -(κ'.1 * (x.1 - t.1)) + κ'.1 * x.1 := by ring
        have e2 : κ'.2 * t.2 = -(κ'.2 * (x.2 - t.2)) + κ'.2 * x.2 := by ring
        rw [e1, e2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        ring
      rw [h]
      ring
    have hS : ∑ k ∈ lowBox m, (∑ q ∈ Q with κ q = k, b q) *
        (gridHat (fun y => (f y : ℂ)) (lowSite N k) * phase N (lowSite N k) x) =
        ((N : ℂ) ^ 2)⁻¹ * ∑ t : Site N, ((K t.1 * K t.2 : ℝ) : ℂ) * (f (x - t) : ℂ) := by
      have e1 : ∀ k ∈ lowBox m, (∑ q ∈ Q with κ q = k, b q) *
          (gridHat (fun y => (f y : ℂ)) (lowSite N k) * phase N (lowSite N k) x) =
          ∑ q ∈ Q with κ q = k, b q * (gridHat (fun y => (f y : ℂ)) (lowSite N (κ q)) *
            phase N (lowSite N (κ q)) x) := by
        intro k _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
      rw [Finset.sum_congr rfl e1, Finset.sum_fiberwise_of_maps_to hκ]
      simp only [hKc, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hshift, ← mul_assoc, mul_comm (b q), mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ => by ring
    have hfac : ∀ F G : ZMod N → ℝ, ((N : ℝ) ^ 2)⁻¹ * ∑ t : Site N, F t.1 * G t.2 =
        ((N : ℝ)⁻¹ * ∑ t, F t) * ((N : ℝ)⁻¹ * ∑ t, G t) := by
      intro F G
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
      ring
    have hmass : ((N : ℝ) ^ 2)⁻¹ * ∑ t : Site N, K t.1 * K t.2 = 1 := by
      rw [hfac, hone, one_mul]
    have hmom : ((N : ℝ) ^ 2)⁻¹ * ∑ t : Site N, K t.1 * K t.2 * (u t.1 + u t.2) ≤
        60 / (m : ℝ) ^ 2 := by
      have e : ∀ t : Site N, K t.1 * K t.2 * (u t.1 + u t.2) =
          (K t.1 * u t.1) * K t.2 + K t.1 * (K t.2 * u t.2) := fun t => by ring
      rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_add_distrib, mul_add,
        hfac (fun s => K s * u s) K, hfac K fun s => K s * u s, hone, one_mul, mul_one]
      refine (add_le_add hvar hvar).trans (le_of_eq ?_)
      ring
    set H := holderSemi (3 / 4) f with hH
    have hH0 : 0 ≤ H := (holderNorm_bounds (by norm_num) f x x).2.2.1
    have hdiff : (f x : ℂ) - ((N : ℂ) ^ 2)⁻¹ *
        ∑ t : Site N, ((K t.1 * K t.2 : ℝ) : ℂ) * (f (x - t) : ℂ) =
        ((((N : ℝ) ^ 2)⁻¹ * ∑ t : Site N, K t.1 * K t.2 * (f x - f (x - t)) : ℝ) : ℂ) := by
      have e : f x = ((N : ℝ) ^ 2)⁻¹ * ∑ t : Site N, K t.1 * K t.2 * f x := by
        rw [← Finset.sum_mul, ← mul_assoc, hmass, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← e]
      push_cast
      ring
    dsimp only
    rw [hS, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hpt : ∀ t : Site N, |K t.1 * K t.2 * (f x - f (x - t))| ≤
        H * (m : ℝ) ^ (-(3 / 4) : ℝ) *
          (K t.1 * K t.2 + (m : ℝ) ^ 2 * (K t.1 * K t.2 * (u t.1 + u t.2))) := by
      intro t
      have hk : 0 ≤ K t.1 * K t.2 := mul_nonneg (hK0 _) (hK0 _)
      have h1 := (holderNorm_bounds (α := 3 / 4) (by norm_num) f (x - t) x).2.1
      have hd0 : 0 ≤ gridDist (x - t) x := by unfold gridDist; positivity
      have h2 := lowField_rpow hm0 hd0
      have h3 := lowField_dist x t
      have hmr : 0 ≤ (m : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hm0.le _
      have h4 : gridDist (x - t) x ^ (3 / 4 : ℝ) ≤
          (m : ℝ) ^ (-(3 / 4) : ℝ) * (1 + (m : ℝ) ^ 2 * (u t.1 + u t.2)) :=
        h2.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))) hmr)
      rw [abs_mul, abs_of_nonneg hk, abs_sub_comm]
      calc K t.1 * K t.2 * |f (x - t) - f x|
          ≤ K t.1 * K t.2 *
            (H * ((m : ℝ) ^ (-(3 / 4) : ℝ) * (1 + (m : ℝ) ^ 2 * (u t.1 + u t.2)))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 hH0)) hk
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ => hpt t)) (by positivity)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 : (m : ℝ) ^ 2 * (60 / (m : ℝ) ^ 2) = 60 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left hmom (sq_nonneg (m : ℝ))
    rw [h5] at h6
    have h7 : 0 ≤ H * (m : ℝ) ^ (-(3 / 4) : ℝ) :=
      mul_nonneg hH0 (Real.rpow_nonneg hm0.le _)
    calc _ = H * (m : ℝ) ^ (-(3 / 4) : ℝ) * (((N : ℝ) ^ 2)⁻¹ * (∑ t : Site N, K t.1 * K t.2) +
          (m : ℝ) ^ 2 * (((N : ℝ) ^ 2)⁻¹ *
            ∑ t : Site N, K t.1 * K t.2 * (u t.1 + u t.2))) := by ring
      _ ≤ H * (m : ℝ) ^ (-(3 / 4) : ℝ) * (1 + 60) :=
        mul_le_mul_of_nonneg_left (add_le_add hmass.le h6) h7
      _ = _ := by ring

/-! ### Low sums on two meshes -/

/-- A character at an integer frequency and an integer point, §8.4 [ss:proxy:4]. -/
private lemma lowField_phase_int {N : ℕ} [NeZero N] (k a : ℤ × ℤ) :
    phase N (lowSite N k) (lowSite N a) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k.1 * a.1 + k.2 * a.2) / N : ℝ) : ℂ)) := by
  simp only [phase, lowSite, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A site of the grid is an integer point, §8.4 [ss:proxy:4]. -/
private lemma lowField_site {N : ℕ} [NeZero N] (x : Site N) :
    lowSite N ((x.1.val : ℤ), (x.2.val : ℤ)) = x := by
  simp [lowSite]

/-- The exponential is Lipschitz on the imaginary axis, §8.4 [ss:proxy:4]. -/
private lemma lowField_exp_sub (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have e : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The length of an integer frequency, §8.4 [ss:proxy:4]. -/
private lemma lowField_len (k : ℤ × ℤ) :
    0 ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
      Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ∧
      |(k.1 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
      |(k.2 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), Real.abs_le_sqrt ?_,
    Real.abs_le_sqrt ?_⟩
  · linarith [sq_nonneg (k.2 : ℝ)]
  · linarith [sq_nonneg (k.1 : ℝ)]

/-- The characters sampled at the corners of two cells with a common piece differ by `C|k|/n`,
§8.4 [ss:proxy:4]. -/
private lemma lowField_phase_sub {N N' : ℕ} [NeZero N] [NeZero N'] {ι : Type*}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') {i : ι} (hi : (S i).Nonempty) (k : ℤ × ℤ) :
    ‖star (phase N (lowSite N k) (c i)) - star (phase N' (lowSite N' k) (c' i))‖ ≤
      26 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (min N N' : ℕ) := by
  obtain ⟨h0, -, h1, h2⟩ := lowField_len k
  set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
  obtain ⟨g1, g2⟩ := meshCell_corner_le hc hc' hi
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN' : (0 : ℝ) < N' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hn : (0 : ℝ) < (min N N' : ℕ) := by
    rw [Nat.cast_min]
    exact lt_min hN hN'
  have hs : 1 / (N : ℝ) + 1 / N' ≤ 2 / (min N N' : ℕ) := by
    have e1 : 1 / (N : ℝ) ≤ 1 / (min N N' : ℕ) :=
      one_div_le_one_div_of_le hn (by exact_mod_cast min_le_left N N')
    have e2 : 1 / (N' : ℝ) ≤ 1 / (min N N' : ℕ) :=
      one_div_le_one_div_of_le hn (by exact_mod_cast min_le_right N N')
    calc 1 / (N : ℝ) + 1 / N' ≤ 1 / (min N N' : ℕ) + 1 / (min N N' : ℕ) := add_le_add e1 e2
      _ = 2 / (min N N' : ℕ) := by ring
  rw [← star_sub, norm_star, ← lowField_site (c i), ← lowField_site (c' i),
    lowField_phase_int, lowField_phase_int]
  refine (lowField_exp_sub _ _).trans ?_
  push_cast
  set a1 := ((c i).1.val : ℝ) / N - (c' i).1.val / N' with ha1
  set a2 := ((c i).2.val : ℝ) / N - (c' i).2.val / N' with ha2
  have e : 2 * Real.pi * ((k.1 : ℝ) * (c i).1.val + k.2 * (c i).2.val) / N -
      2 * Real.pi * ((k.1 : ℝ) * (c' i).1.val + k.2 * (c' i).2.val) / N' =
      2 * Real.pi * (k.1 * a1 + k.2 * a2) := by
    rw [ha1, ha2]
    ring
  rw [e, abs_mul, abs_of_pos Real.two_pi_pos, ← Nat.cast_min]
  have h3 : |(k.1 : ℝ) * a1 + k.2 * a2| ≤ κ * (2 / (min N N' : ℕ)) + κ * (2 / (min N N' : ℕ)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul h1 (g1.trans hs) (abs_nonneg _) h0
    · rw [abs_mul]
      exact mul_le_mul h2 (g2.trans hs) (abs_nonneg _) h0
  have hπ : 2 * Real.pi ≤ 6.5 := by linarith [Real.pi_lt_d2]
  calc 2 * Real.pi * |(k.1 : ℝ) * a1 + k.2 * a2|
      ≤ 6.5 * (κ * (2 / (min N N' : ℕ)) + κ * (2 / (min N N' : ℕ))) :=
        mul_le_mul hπ h3 (abs_nonneg _) (by norm_num)
    _ = 26 * κ / (min N N' : ℕ) := by ring

/-- The length of a low frequency, §8.4 [ss:proxy:4]. -/
private lemma lowField_sq_le {m : ℕ} {k : ℤ × ℤ} (hk : k ∈ lowBox m) :
    (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by
  rw [lowField_mem_box] at hk
  have h : ∀ z : ℤ, -(m : ℤ) ≤ z → z ≤ m → (z : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := fun z h1 h2 =>
    sq_le_sq' (by exact_mod_cast h1) (by exact_mod_cast h2)
  linarith [h _ hk.1.1 hk.1.2, h _ hk.2.1 hk.2.2]

/-- The length of a low frequency is at most `2m`, §8.4 [ss:proxy:4]. -/
private lemma lowField_len_le {m : ℕ} {k : ℤ × ℤ} (hk : k ∈ lowBox m) :
    Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ 2 * m := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [lowField_sq_le hk, sq_nonneg (m : ℝ)]

/-- The number of low frequencies, §8.4 [ss:proxy:4]. -/
private lemma lowField_card {j : ℕ} (hj : 1 ≤ j) : ((lowBox j).card : ℝ) ≤ 9 * (j : ℝ) ^ 2 := by
  have h : (lowBox j).card = (2 * j + 1) * (2 * j + 1) := by
    rw [lowBox, Finset.card_product, Int.card_Icc]
    congr 1 <;> omega
  rw [h]
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  nlinarith

/-- With `2m < N` the low integer frequencies are their own least representatives,
§8.4 [ss:proxy:4]. -/
private lemma lowField_lowSite_val {N m : ℕ} [NeZero N] (hm : 2 * m < N) {k : ℤ × ℤ}
    (hk : k ∈ lowBox m) :
    (lowSite N k).1.valMinAbs = k.1 ∧ (lowSite N k).2.valMinAbs = k.2 := by
  have h : ∀ z : ℤ, -(m : ℤ) ≤ z → z ≤ m → (z : ZMod N).valMinAbs = z := by
    intro z h1 h2
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by omega, by omega⟩
  rw [lowField_mem_box] at hk
  exact ⟨h _ hk.1.1 hk.1.2, h _ hk.2.1 hk.2.2⟩

/-- The box of low frequencies is a set of distinct frequencies of the grid, §8.4 [ss:proxy:4]. -/
private lemma lowField_lowSite_injOn {N m : ℕ} [NeZero N] (hm : 2 * m < N) :
    Set.InjOn (lowSite N) (lowBox m) := by
  intro k hk l hl h
  have h1 := lowField_lowSite_val hm hk
  have h2 := lowField_lowSite_val hm hl
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

/-- The low sums of two meshes with common weights at the corners of the two cells of a piece,
before (8.8) [disp:proxy:8]. -/
private lemma lowField_sum_sub {N N' : ℕ} [NeZero N] [NeZero N'] {ι : Type*}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') {i : ι} (hi : (S i).Nonempty) (m : ℕ) {W : ℤ × ℤ → ℂ} {B : ℝ}
    (hW : ∀ k, ‖W k‖ ≤ B) (a a' : ℤ × ℤ → ℂ) :
    ‖(∑ k ∈ lowBox m, W k * (a k * phase N (lowSite N k) (c i))) -
        ∑ k ∈ lowBox m, W k * (a' k * phase N' (lowSite N' k) (c' i))‖ ≤
      B * (∑ k ∈ lowBox m, ‖a k - a' k‖) +
        B * (26 / (min N N' : ℕ)) *
          ∑ k ∈ lowBox m, Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖a' k‖ := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun k _ => ?_
  have h1 := lowField_phase_sub hc hc' hi k
  rw [← star_sub, norm_star] at h1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW k)
  have e : W k * (a k * phase N (lowSite N k) (c i)) -
      W k * (a' k * phase N' (lowSite N' k) (c' i)) =
      W k * ((a k - a' k) * phase N (lowSite N k) (c i) +
        a' k * (phase N (lowSite N k) (c i) - phase N' (lowSite N' k) (c' i))) := by ring
  have h2 : ‖phase N (lowSite N k) (c i)‖ = 1 := by
    simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  rw [e, norm_mul]
  refine (mul_le_mul (hW k) (norm_add_le _ _) (norm_nonneg _) hB).trans ?_
  rw [norm_mul, norm_mul, h2, mul_one, mul_add]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hB).trans
    (le_of_eq ?_)
  ring

/-- A bound at every nonempty piece bounds the supremum over the pieces, (8.8) [disp:proxy:8]. -/
private lemma lowField_stepGap_le {ι E : Type*} [NormedAddCommGroup E] {N N' : ℕ}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} {f : Site N → E} {f' : Site N' → E}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, (S i).Nonempty → ‖f (c i) - f' (c' i)‖ ≤ B) :
    |stepGap S c c' f f'| ≤ B := by
  have h0 : 0 ≤ stepGap S c c' f f' := Real.iSup_nonneg fun i => norm_nonneg _
  rw [abs_of_nonneg h0]
  exact Real.iSup_le (fun i => h i.val i.property) hB

/-! ### The random constants -/

/-- A field with a Fourier multiplier is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma lowField_measurable_mult {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) :
    Measurable fun V => gridMult a V x := by
  unfold gridMult gridHat
  fun_prop

/-- `Y` is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma lowField_measurable_field {N : ℕ} [NeZero N] (r : ℝ) (x : Site N) :
    Measurable fun V => massField r V x := lowField_measurable_mult _ x

/-- `Z` is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma lowField_measurable_Z {N : ℕ} [NeZero N] (r : ℝ) (x : Site N) :
    Measurable fun V => meshZ r V x := by
  have h := lowField_measurable_field (N := N) r
  unfold meshZ gridQuad nbrSum
  fun_prop

/-- The Fourier coefficients of `Z` are measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma lowField_measurable_hat {N : ℕ} [NeZero N] (r : ℝ) (k : Site N) :
    Measurable fun V => gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k := by
  have h := lowField_measurable_Z (N := N) r
  unfold gridHat
  fun_prop

/-- The field of a mesh is measurable in the Gaussians of the pieces, §8.1 [ss:proxy:1]. -/
private lemma lowField_measurable_mesh {ι : Type*} [Fintype ι] {N : ℕ} (S : ι → Set (ℝ × ℝ))
    (c : ι → Site N) : Measurable (meshField S c) := by
  unfold meshField
  fun_prop

/-- The three parts of the constant of (8.5) [disp:proxy:5], and the coefficients of `Y`. -/
private lemma lowField_P {N : ℕ} [NeZero N] (r : ℝ) (V : Site N → ℝ) :
    1 ≤ meshP r V ∧ holderSemi (3 / 4) (massField r V) ≤ meshP r V ∧
      Real.sqrt (sobSq (-(1 / 8)) fun x => ((meshZ r V x : ℝ) : ℂ)) ≤ meshP r V ∧
      ∀ k, ‖gridHat (fun x => ((massField r V x : ℝ) : ℂ)) k‖ ≤ meshP r V := by
  have h0 : 0 ≤ gridSup (massField r V) := Real.iSup_nonneg fun x => abs_nonneg _
  have h1 : gridSup (massField r V) + 1 ≤ Real.exp (gridSup (massField r V)) :=
    Real.add_one_le_exp _
  have h2 : 0 ≤ holderSemi (3 / 4) (massField r V) :=
    (holderNorm_bounds (by norm_num) (massField r V) 0 0).2.2.1
  have h3 := Real.sqrt_nonneg (sobSq (-(1 / 8)) fun x => ((meshZ r V x : ℝ) : ℂ))
  have h4 : gridSup (massField r V) ≤ meshP r V := by
    unfold meshP
    linarith
  have h5 : 1 ≤ meshP r V ∧ holderSemi (3 / 4) (massField r V) ≤ meshP r V ∧
      Real.sqrt (sobSq (-(1 / 8)) fun x => ((meshZ r V x : ℝ) : ℂ)) ≤ meshP r V := by
    unfold meshP
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨h5.1, h5.2.1, h5.2.2, fun k => le_trans ?_ h4⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [gridHat, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  have h5 : ∀ x ∈ Finset.univ, ‖star (phase N k x) * ((massField r V x : ℝ) : ℂ)‖ ≤
      gridSup (massField r V) := by
    intro x _
    have h : ‖phase N k x‖ = 1 := by
      simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    rw [norm_mul, norm_star, h, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_ciSup (Finite.bddAbove_range fun x => |massField r V x|) x
  refine (norm_sum_le_of_le _ h5).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- The first line of (8.8) [disp:proxy:8] before moments: smoothing on both meshes and the
difference of the low coefficients. -/
private lemma lowField_mass_point {N N' : ℕ} [NeZero N] [NeZero N'] (hn : 5 ≤ min N N') {ι : Type*}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') (r r' : ℝ) (V : Site N → ℝ) (V' : Site N' → ℝ) :
    |stepGap S c c' (massField r V) (massField r' V')| ≤
      61 * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) * meshP r V +
        (61 * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) +
          7488 * (meshCut (min N N') : ℝ) ^ 7 / (min N N' : ℕ)) * meshP r' V' +
        16 * (meshCut (min N N') : ℝ) ^ 4 * ∑ k ∈ lowBox (meshCut (min N N')),
          ‖gridHat (fun x => ((massField r V x : ℝ) : ℂ)) (lowSite N k) -
            gridHat (fun x => ((massField r' V' x : ℝ) : ℂ)) (lowSite N' k)‖ := by
  obtain ⟨hm, hm2, -, -⟩ := meshCut_spec hn
  set n := min N N'
  set m := meshCut n
  have hnN : n ≤ N := min_le_left _ _
  have hnN' : n ≤ N' := min_le_right _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨W, hW, hsm⟩ := lowField_smooth hm
  obtain ⟨p1, p2, -, -⟩ := lowField_P r V
  obtain ⟨q1, q2, -, q4⟩ := lowField_P r' V'
  have hρ : 0 ≤ (m : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hP : 0 ≤ meshP r V := by linarith
  have hP' : 0 ≤ meshP r' V' := by linarith
  refine lowField_stepGap_le (by positivity) fun i hi => ?_
  have h1 := hsm N (by omega) (massField r V) (c i)
  have h2 := hsm N' (by omega) (massField r' V') (c' i)
  have h3 := lowField_sum_sub hc hc' hi m hW
    (fun k => gridHat (fun x => ((massField r V x : ℝ) : ℂ)) (lowSite N k))
    (fun k => gridHat (fun x => ((massField r' V' x : ℝ) : ℂ)) (lowSite N' k))
  have h4 : ∑ k ∈ lowBox m, Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) *
      ‖gridHat (fun x => ((massField r' V' x : ℝ) : ℂ)) (lowSite N' k)‖ ≤
      9 * (m : ℝ) ^ 2 * (2 * m * meshP r' V') := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * m * meshP r' V') fun k hk =>
      mul_le_mul (lowField_len_le hk) (q4 _) (norm_nonneg _) (by positivity)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (lowField_card hm) (by positivity)
  have h5 : ‖massField r V (c i) - massField r' V' (c' i)‖ =
      ‖((massField r V (c i) : ℝ) : ℂ) - ((massField r' V' (c' i) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
  rw [h5]
  set X := ∑ k ∈ lowBox m, W k * (gridHat (fun y => ((massField r V y : ℝ) : ℂ)) (lowSite N k) *
    phase N (lowSite N k) (c i))
  set X' := ∑ k ∈ lowBox m, W k *
    (gridHat (fun y => ((massField r' V' y : ℝ) : ℂ)) (lowSite N' k) *
      phase N' (lowSite N' k) (c' i))
  have e : ((massField r V (c i) : ℝ) : ℂ) - ((massField r' V' (c' i) : ℝ) : ℂ) =
      (((massField r V (c i) : ℝ) : ℂ) - X) - (((massField r' V' (c' i) : ℝ) : ℂ) - X') +
        (X - X') := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h6 := norm_sub_le (((massField r V (c i) : ℝ) : ℂ) - X)
    (((massField r' V' (c' i) : ℝ) : ℂ) - X')
  have h7 : 61 * holderSemi (3 / 4) (massField r V) * (m : ℝ) ^ (-(3 / 4) : ℝ) ≤
      61 * (m : ℝ) ^ (-(3 / 4) : ℝ) * meshP r V := by
    nlinarith [mul_le_mul_of_nonneg_right p2 hρ]
  have h8 : 61 * holderSemi (3 / 4) (massField r' V') * (m : ℝ) ^ (-(3 / 4) : ℝ) ≤
      61 * (m : ℝ) ^ (-(3 / 4) : ℝ) * meshP r' V' := by
    nlinarith [mul_le_mul_of_nonneg_right q2 hρ]
  have h9 : 16 * (m : ℝ) ^ 4 * (26 / (n : ℝ)) * (9 * (m : ℝ) ^ 2 * (2 * m * meshP r' V')) =
      7488 * (m : ℝ) ^ 7 / n * meshP r' V' := by ring
  have h10 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 16 * (m : ℝ) ^ 4 * (26 / (n : ℝ)))
  rw [h9] at h10
  linarith

/-- The second line of (8.8) [disp:proxy:8] before moments: the sharp cutoff on both meshes. -/
private lemma lowField_Z_point {N N' : ℕ} [NeZero N] [NeZero N'] (hn : 5 ≤ min N N') {ι : Type*}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') (r r' : ℝ) (V : Site N → ℝ) (V' : Site N' → ℝ) :
    |stepGap S c c' (lowPass (meshCut (min N N')) fun x => ((meshZ r V x : ℝ) : ℂ))
        (lowPass (meshCut (min N N')) fun x => ((meshZ r' V' x : ℝ) : ℂ))| ≤
      0 * meshP r V + 208 * (meshCut (min N N') : ℝ) ^ 3 / (min N N' : ℕ) * meshP r' V' +
        1 * ∑ k ∈ lowBox (meshCut (min N N')),
          ‖gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) (lowSite N k) -
            gridHat (fun x => ((meshZ r' V' x : ℝ) : ℂ)) (lowSite N' k)‖ := by
  obtain ⟨hm, hm2, -, -⟩ := meshCut_spec hn
  set n := min N N'
  set m := meshCut n
  have hnN : n ≤ N := min_le_left _ _
  have hnN' : n ≤ N' := min_le_right _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨q1, -, q3, -⟩ := lowField_P r' V'
  have hP : 0 ≤ meshP r V := zero_le_one.trans (lowField_P r V).1
  have hP' : 0 ≤ meshP r' V' := by linarith
  refine lowField_stepGap_le (by positivity) fun i hi => ?_
  have h3 := lowField_sum_sub hc hc' hi m (W := fun _ => 1) (B := 1) (fun _ => by simp)
    (fun k => gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) (lowSite N k))
    (fun k => gridHat (fun x => ((meshZ r' V' x : ℝ) : ℂ)) (lowSite N' k))
  simp only [one_mul] at h3
  rw [lowPass_eq_lowTest (by omega), lowPass_eq_lowTest (by omega), lowTest, lowTest]
  refine h3.trans ?_
  set a : ℤ × ℤ → ℂ := fun k => gridHat (fun x => ((meshZ r' V' x : ℝ) : ℂ)) (lowSite N' k)
  have hs : ∑ k ∈ lowBox m, (1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (-(1 / 8) : ℝ) * ‖a k‖ ^ 2 ≤
      sobSq (-(1 / 8)) fun x => ((meshZ r' V' x : ℝ) : ℂ) := by
    rw [sobSq]
    have hinj := lowField_lowSite_injOn (N := N') (m := m) (by omega)
    calc _ = ∑ κ ∈ (lowBox m).image (lowSite N'), (1 + freqSq κ) ^ (-(1 / 8) : ℝ) *
          ‖gridHat (fun x => ((meshZ r' V' x : ℝ) : ℂ)) κ‖ ^ 2 := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun k hk => ?_
          have h := lowField_lowSite_val (N := N') (by omega) hk
          rw [freqSq, h.1, h.2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun κ _ _ => by
          have h0 : 0 ≤ freqSq κ := by unfold freqSq; positivity
          positivity
  have hcs : ∑ k ∈ lowBox m, Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖a k‖ ≤
      8 * (m : ℝ) ^ 3 * meshP r' V' := by
    have e : ∀ k : ℤ × ℤ, Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖a k‖ =
        Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) *
            (1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (1 / 16 : ℝ) *
          ((1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (-(1 / 16) : ℝ) * ‖a k‖) := by
      intro k
      have h0 : (0 : ℝ) < 1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by positivity
      have h1 : (1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (1 / 16 : ℝ) *
          (1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (-(1 / 16) : ℝ) = 1 := by
        rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero]
      rw [mul_assoc, ← mul_assoc ((1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (1 / 16 : ℝ)), h1,
        one_mul]
    rw [Finset.sum_congr rfl fun k _ => e k]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    refine mul_le_mul ?_ (le_trans (Real.sqrt_le_sqrt ?_) q3) (Real.sqrt_nonneg _) (by positivity)
    · rw [Real.sqrt_le_left (by positivity)]
      refine (Finset.sum_le_card_nsmul _ _ (6 * (m : ℝ) ^ 4) fun k hk => ?_).trans ?_
      · obtain ⟨-, h1, -, -⟩ := lowField_len k
        have h2 := lowField_len_le hk
        have h3 := lowField_sq_le hk
        set z := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2
        have hz : 0 ≤ z := by positivity
        have h4 : ((1 + z) ^ (1 / 16 : ℝ)) ^ 2 ≤ 1 + z := by
          rw [← Real.rpow_mul_natCast (by positivity)]
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
            (Real.rpow_one _)
        have h5 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
        rw [mul_pow, h1]
        calc z * ((1 + z) ^ (1 / 16 : ℝ)) ^ 2 ≤ (2 * (m : ℝ) ^ 2) * (3 * (m : ℝ) ^ 2) :=
              mul_le_mul h3 (h4.trans (by linarith)) (by positivity) (by positivity)
          _ = 6 * (m : ℝ) ^ 4 := by ring
      · rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (lowField_card hm) (by positivity)).trans ?_
        have h6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
        nlinarith
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hs
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
  have h10 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 26 / (n : ℝ))
  have h9 : 26 / (n : ℝ) * (8 * (m : ℝ) ^ 3 * meshP r' V') =
      208 * (m : ℝ) ^ 3 / n * meshP r' V' := by ring
  rw [h9] at h10
  linarith

/-- Minkowski for two random constants and a finite family of coefficients,
(8.8) [disp:proxy:8]. -/
private lemma lowField_norm_le {Ω α : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {p : ℝ}
    (hp : 1 ≤ p) (s : Finset α) {D : α → Ω → ℂ} (hD : ∀ k ∈ s, AEStronglyMeasurable (D k) ν)
    {X Q Q' : Ω → ℝ} (hXm : AEStronglyMeasurable X ν)
    {a b b' d q q' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : 0 ≤ b') (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hq' : 0 ≤ q') (hX : ∀ ω, |X ω| ≤ b * Q ω + b' * Q' ω + a * ∑ k ∈ s, ‖D k ω‖)
    (h1 : eLpNorm Q (ENNReal.ofReal p) ν ≤ ENNReal.ofReal q)
    (h2 : eLpNorm Q' (ENNReal.ofReal p) ν ≤ ENNReal.ofReal q')
    (h3 : ∀ k ∈ s, eLpNorm (D k) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal d) :
    eLpNorm X (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (b * q + b' * q' + a * (s.card * d)) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hsm : ∀ (e : ℝ) (F : Ω → ℝ) (z : ℝ), 0 ≤ e →
      eLpNorm F (ENNReal.ofReal p) ν ≤ ENNReal.ofReal z →
        eLpNorm (e • F) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (e * z) := by
    intro e F z he hF
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal he, ENNReal.ofReal_mul he]
    gcongr
  have hDn : ∀ k ∈ s, AEStronglyMeasurable (fun ω => ‖D k ω‖) ν := fun k hk => (hD k hk).norm
  have hsum : eLpNorm (∑ k ∈ s, fun ω => ‖D k ω‖) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (s.card * d) := by
    refine (eLpNorm_sum_le hp1).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun k hk => by
      rw [eLpNorm_norm _ (hD k hk)]
      exact h3 k hk
  have hmono : eLpNorm X (ENNReal.ofReal p) ν ≤
      eLpNorm (b • Q + b' • Q' + a • ∑ k ∈ s, fun ω => ‖D k ω‖) (ENNReal.ofReal p) ν := by
    refine eLpNorm_mono_real hXm fun ω => ?_
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Real.norm_eq_abs]
      using hX ω
  refine hmono.trans ((eLpNorm_add_le hp1).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity)]
  exact add_le_add ((eLpNorm_add_le hp1).trans
    (add_le_add (hsm _ _ _ hb h1) (hsm _ _ _ hb' h2))) (hsm _ _ _ ha hsum)

/-- The Fourier coefficients of `Y` are measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma lowField_measurable_massHat {N : ℕ} [NeZero N] (r : ℝ) (k : Site N) :
    Measurable fun V => gridHat (fun x => ((massField r V x : ℝ) : ℂ)) k := by
  have h := lowField_measurable_field (N := N) r
  unfold gridHat
  fun_prop

/-- The gap of two step functions is measurable in the sample, (8.8) [disp:proxy:8]. -/
private lemma lowField_measurable_gap {ι Ω E : Type*} [Finite ι] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N N' : ℕ} (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') {F : Ω → Site N → E}
    {F' : Ω → Site N' → E} (hF : ∀ x, Measurable fun ω => F ω x)
    (hF' : ∀ x, Measurable fun ω => F' ω x) :
    Measurable fun ω => stepGap S c c' (F ω) (F' ω) := by
  unfold stepGap
  exact Measurable.iSup fun i => ((hF _).sub (hF' _)).norm

/-- The low part of `Z` is measurable in the noise, (8.8) [disp:proxy:8]. -/
private lemma lowField_measurable_low {N : ℕ} [NeZero N] (m : ℕ) (r : ℝ) (x : Site N) :
    Measurable fun V => lowPass m (fun x => ((meshZ r V x : ℝ) : ℂ)) x := by
  have h := lowField_measurable_hat (N := N) r
  unfold lowPass
  fun_prop

/-- The cutoff is at least one on every mesh, §8.4 [ss:proxy:4]. -/
private lemma lowField_cut_pos (N N' : ℕ) [NeZero N] [NeZero N'] :
    1 ≤ meshCut (min N N') ∧ 0 < gapRate (min N N') := by
  have hn : 1 ≤ min N N' :=
    le_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N'))
  have h1 : 1 ≤ meshCut (min N N') :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  refine ⟨h1, ?_⟩
  have h2 : (0 : ℝ) < meshCut (min N N') := by exact_mod_cast h1
  have h3 : (0 : ℝ) < (min N N' : ℕ) := by exact_mod_cast hn
  unfold gapRate
  positivity

/-- Two powers of `R ≥ 1` with a common larger exponent, (8.8) [disp:proxy:8]. -/
private lemma lowField_pow_le {R a b : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (hab : a ≤ b) :
    a * R ^ a ≤ a * R ^ b :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hab) ha

/-! ### The gaps on two meshes -/

/-- The first line of (8.8) [disp:proxy:8] in every `L^p` of a tile law. -/
theorem massField_gap_le {A p : ℝ} (hA : 1 ≤ A) (hp : 2 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N') (tile : ι → θ) (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c →
    IsRefined N' S c' → IsTiling A R S tile → MeshTileLaw tile ν →
      eLpNorm (fun g => stepGap S c c' (massField (N * h) (meshField S c g))
          (massField (N' * h') (meshField S c' g))) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (C * R ^ C * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ)) := by
  obtain ⟨C₀, hC₀, H₀⟩ := meshP_moment hA hp
  obtain ⟨C₁, hC₁, H₁⟩ := meshHat_sub_tilt hA
  have hp0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  set K := 7610 * C₀ + 144 * (C₁ * Real.sqrt p) + 4 with hK
  refine ⟨K, by positivity, fun R h h' N N' _ _ hM hn ι θ _ _ S c c' tile ν hS hc hc' hT hν => ?_⟩
  obtain ⟨hm, -, hm16, -⟩ := meshCut_spec hn
  have hR1 : 1 ≤ R := by linarith [hM.fst.two_le]
  have h1 := H₀ R h N hM.fst S c tile ν hS hc hT hν
  have h2 := H₀ R h' N' hM.snd S c' tile ν hS hc' hT hν
  have h3 := fun k hk => (H₁ R h h' N N' hM S c c' tile ν hS hc hc' hT hν p hp k hk).1
  have hme := lowField_measurable_mesh S c
  have hme' := lowField_measurable_mesh S c'
  have hcard := lowField_card hm
  set n := min N N'
  set m := meshCut n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hR0 : 0 ≤ R := by linarith
  refine (lowField_norm_le (by linarith) (lowBox m) (fun k _ => ?_) ?_ (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun g => lowField_mass_point hn hc hc' (N * h) (N' * h') (meshField S c g)
      (meshField S c' g)) h1 h2 h3).trans (ENNReal.ofReal_le_ofReal ?_)
  · have e1 := lowField_measurable_massHat (N := N) (N * h) (lowSite N k)
    have e2 := lowField_measurable_massHat (N := N') (N' * h') (lowSite N' k)
    exact ((e1.comp hme).sub (e2.comp hme')).aestronglyMeasurable
  · exact (lowField_measurable_gap S c c'
      (fun x => (lowField_measurable_field (N * h) x).comp hme)
      fun x => (lowField_measurable_field (N' * h') x).comp hme').aestronglyMeasurable
  · set ρ := (m : ℝ) ^ (-(3 / 4) : ℝ) with hρ
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hm0 _
    have hρ1 : (m : ℝ) ^ 7 / n ≤ ρ := by
      rw [div_le_iff₀ hn0]
      have h4 : (m : ℝ) ^ 16 ≤ n := by exact_mod_cast hm16
      have h5 : (m : ℝ)⁻¹ ≤ ρ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have h6 : (m : ℝ) ^ 7 ≤ (m : ℝ)⁻¹ * (m : ℝ) ^ 16 := by
        have e : (m : ℝ)⁻¹ * (m : ℝ) ^ 16 = (m : ℝ) ^ 15 := by field_simp
        rw [e]
        exact pow_le_pow_right₀ hm1 (by norm_num)
      exact h6.trans (mul_le_mul h5 h4 (by positivity) hρ0.le)
    have hρ2 : (m : ℝ) ^ 6 / n ≤ ρ :=
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hm1 (by norm_num)) hn0.le).trans hρ1
    have hR4 : R ^ 4 ≤ R ^ K := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
      push_cast
      rw [hK]
      have : 0 ≤ 7610 * C₀ + 144 * (C₁ * Real.sqrt p) := by positivity
      linarith
    have hRC : R ^ C₀ ≤ R ^ K := by
      refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
      have : 0 ≤ 144 * (C₁ * Real.sqrt p) := by positivity
      rw [hK]
      linarith
    have hRK : 0 ≤ R ^ K := Real.rpow_nonneg hR0 _
    have t1 : 61 * ρ * (C₀ * R ^ C₀) ≤ 61 * ρ * (C₀ * R ^ K) := by gcongr
    have t2 : (61 * ρ + 7488 * (m : ℝ) ^ 7 / n) * (C₀ * R ^ C₀) ≤
        (61 * ρ + 7488 * ρ) * (C₀ * R ^ K) := by
      rw [mul_div_assoc]
      gcongr
    have t3 : 16 * (m : ℝ) ^ 4 * ((lowBox m).card * (C₁ * Real.sqrt p * R ^ 4 / n)) ≤
        144 * (C₁ * Real.sqrt p) * R ^ K * ρ := by
      calc 16 * (m : ℝ) ^ 4 * ((lowBox m).card * (C₁ * Real.sqrt p * R ^ 4 / n))
          ≤ 16 * (m : ℝ) ^ 4 * (9 * (m : ℝ) ^ 2 * (C₁ * Real.sqrt p * R ^ 4 / n)) := by gcongr
        _ = 144 * (C₁ * Real.sqrt p) * R ^ 4 * ((m : ℝ) ^ 6 / n) := by ring
        _ ≤ 144 * (C₁ * Real.sqrt p) * R ^ K * ρ := by gcongr
    have t4 : K * R ^ K * ρ = 61 * ρ * (C₀ * R ^ K) + (61 * ρ + 7488 * ρ) * (C₀ * R ^ K) +
        144 * (C₁ * Real.sqrt p) * R ^ K * ρ + 4 * R ^ K * ρ := by
      nth_rewrite 1 [hK]
      ring
    have t5 : 0 ≤ 4 * R ^ K * ρ := by positivity
    rw [t4]
    linarith

/-- The second line of (8.8) [disp:proxy:8] in every `L^p` of a tile law. -/
theorem meshZ_gap_le {A p : ℝ} (hA : 1 ≤ A) (hp : 2 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N') (tile : ι → θ) (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c →
    IsRefined N' S c' → IsTiling A R S tile → MeshTileLaw tile ν →
      eLpNorm (fun g => stepGap S c c'
          (lowPass (meshCut (min N N')) fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ))
          (lowPass (meshCut (min N N')) fun x =>
            ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ))) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (C * R ^ C * gapRate (min N N')) := by
  obtain ⟨C₀, hC₀, H₀⟩ := meshP_moment hA hp
  obtain ⟨C₁, hC₁, H₁⟩ := meshHat_sub_tilt hA
  have hp0 : 0 ≤ p := by linarith
  set K := 208 * C₀ + 9 * (C₁ * p) + 5 with hK
  refine ⟨K, by positivity, fun R h h' N N' _ _ hM hn ι θ _ _ S c c' tile ν hS hc hc' hT hν => ?_⟩
  obtain ⟨hm, -, -, -⟩ := meshCut_spec hn
  have hR1 : 1 ≤ R := by linarith [hM.fst.two_le]
  have h1 := H₀ R h N hM.fst S c tile ν hS hc hT hν
  have h2 := H₀ R h' N' hM.snd S c' tile ν hS hc' hT hν
  have h3 := fun k hk => (H₁ R h h' N N' hM S c c' tile ν hS hc hc' hT hν p hp k hk).2
  have hme := lowField_measurable_mesh S c
  have hme' := lowField_measurable_mesh S c'
  have hcard := lowField_card hm
  unfold gapRate
  set n := min N N'
  set m := meshCut n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR0 : 0 ≤ R := by linarith
  refine (lowField_norm_le (by linarith) (lowBox m) (fun k _ => ?_) ?_ (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun g => lowField_Z_point hn hc hc' (N * h) (N' * h') (meshField S c g)
      (meshField S c' g)) h1 h2 h3).trans (ENNReal.ofReal_le_ofReal ?_)
  · have e1 := lowField_measurable_hat (N := N) (N * h) (lowSite N k)
    have e2 := lowField_measurable_hat (N := N') (N' * h') (lowSite N' k)
    exact ((e1.comp hme).sub (e2.comp hme')).aestronglyMeasurable
  · exact (lowField_measurable_gap S c c'
      (fun x => (lowField_measurable_low m (N * h) x).comp hme)
      fun x => (lowField_measurable_low m (N' * h') x).comp hme').aestronglyMeasurable
  · set δ := (n : ℝ) ^ (-(1 / 4) : ℝ)
    have hδ : 0 < δ := Real.rpow_pos_of_pos hn0 _
    have hR5 : R ^ 5 ≤ R ^ K := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
      push_cast
      rw [hK]
      have : 0 ≤ 208 * C₀ + 9 * (C₁ * p) := by positivity
      linarith
    have hRC : R ^ C₀ ≤ R ^ K := by
      refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
      have : 0 ≤ 9 * (C₁ * p) := by positivity
      rw [hK]
      linarith
    have hRK : 0 ≤ R ^ K := Real.rpow_nonneg hR0 _
    have t2 : 208 * (m : ℝ) ^ 3 / n * (C₀ * R ^ C₀) ≤ 208 * C₀ * R ^ K * ((m : ℝ) ^ 3 / n) := by
      calc 208 * (m : ℝ) ^ 3 / n * (C₀ * R ^ C₀) ≤ 208 * (m : ℝ) ^ 3 / n * (C₀ * R ^ K) := by
            gcongr
        _ = _ := by ring
    have t3 : (lowBox m).card * (C₁ * p * R ^ 5 * δ) ≤
        9 * (C₁ * p) * R ^ K * ((m : ℝ) ^ 2 * δ) := by
      calc (lowBox m).card * (C₁ * p * R ^ 5 * δ)
          ≤ 9 * (m : ℝ) ^ 2 * (C₁ * p * R ^ K * δ) := by gcongr
        _ = _ := by ring
    have t4 : K * R ^ K * ((m : ℝ) ^ 2 * δ + (m : ℝ) ^ 3 / n) =
        208 * C₀ * R ^ K * ((m : ℝ) ^ 3 / n) + 9 * (C₁ * p) * R ^ K * ((m : ℝ) ^ 2 * δ) +
          (208 * C₀ * R ^ K * ((m : ℝ) ^ 2 * δ) + 9 * (C₁ * p) * R ^ K * ((m : ℝ) ^ 3 / n) +
            5 * R ^ K * ((m : ℝ) ^ 2 * δ + (m : ℝ) ^ 3 / n)) := by
      nth_rewrite 1 [hK]
      ring
    have t5 : 0 ≤ 208 * C₀ * R ^ K * ((m : ℝ) ^ 2 * δ) +
        9 * (C₁ * p) * R ^ K * ((m : ℝ) ^ 3 / n) +
          5 * R ^ K * ((m : ℝ) ^ 2 * δ + (m : ℝ) ^ 3 / n) := by positivity
    rw [t4, zero_mul, zero_add, one_mul]
    linarith

/-- The last line of (8.8) [disp:proxy:8], for every sample. -/
theorem meshZ_cut_le {N m : ℕ} [NeZero N] (hm : 1 ≤ m) (r : ℝ) (V : Site N → ℝ) :
    Real.sqrt (gridMass (lowPass m fun x => ((meshZ r V x : ℝ) : ℂ))) ≤
        2 * (m : ℝ) ^ (1 / 8 : ℝ) * meshP r V ∧
      Real.sqrt (sobSq (-(1 / 4)) fun x => ((meshZ r V x : ℝ) : ℂ) -
          lowPass m (fun y => ((meshZ r V y : ℝ) : ℂ)) x) ≤
        (m : ℝ) ^ (-(1 / 8) : ℝ) * meshP r V := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := (lowField_P r V).2.2.1
  obtain ⟨-, h1, h2⟩ := sobSq_lowPass hm fun x => ((meshZ r V x : ℝ) : ℂ)
  constructor
  · refine (Real.sqrt_le_sqrt (h1 (1 / 8) (by norm_num))).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul ?_ hP (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sqrt_le_left (by positivity), Real.mul_rpow (by norm_num) (by positivity), mul_pow,
      ← Real.rpow_natCast_mul hm0.le, ← Real.rpow_mul_natCast hm0.le]
    have h3 : (3 : ℝ) ^ (1 / 8 : ℝ) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 3)
    have e : ((2 : ℕ) : ℝ) * (1 / 8) = 1 / 8 * ((2 : ℕ) : ℝ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (h3.trans (by norm_num)) (by positivity)
  · refine (Real.sqrt_le_sqrt (h2 (-(1 / 4)) (-(1 / 8)) (by norm_num))).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul (le_of_eq ?_) hP (Real.sqrt_nonneg _) (by positivity)
    have e : (m : ℝ) ^ (-(2 * (-(1 / 8) - -(1 / 4))) : ℝ) = ((m : ℝ) ^ (-(1 / 8) : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hm0.le]
      norm_num
    rw [e, Real.sqrt_sq (by positivity)]

/-- The first two lines of (8.8) [disp:proxy:8] for every sample, with the explicit constant. -/
theorem meshPairP_spec {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N']
    (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (h h' : ℝ) (g : ι → ℝ) :
    1 ≤ meshP (N * h) (meshField S c g) ∧ 1 ≤ meshP (N' * h') (meshField S c' g) ∧
      meshP (N * h) (meshField S c g) + meshP (N' * h') (meshField S c' g) ≤
        meshPairP S c c' h h' g ∧
      stepGap S c c' (massField (N * h) (meshField S c g))
          (massField (N' * h') (meshField S c' g)) ≤
        meshPairP S c c' h h' g * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) ∧
      stepGap S c c'
          (lowPass (meshCut (min N N')) fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ))
          (lowPass (meshCut (min N N')) fun x =>
            ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ)) ≤
        meshPairP S c c' h h' g * gapRate (min N N') := by
  have h1 := (lowField_P (N * h) (meshField S c g)).1
  have h2 := (lowField_P (N' * h') (meshField S c' g)).1
  obtain ⟨hm, hG⟩ := lowField_cut_pos N N'
  have hm0 : (0 : ℝ) < meshCut (min N N') := by exact_mod_cast hm
  unfold meshPairP
  set P := meshP (N * h) (meshField S c g)
  set P' := meshP (N' * h') (meshField S c' g)
  set X := stepGap S c c' (massField (N * h) (meshField S c g))
    (massField (N' * h') (meshField S c' g)) with hX
  set X' := stepGap S c c'
    (lowPass (meshCut (min N N')) fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ))
    (lowPass (meshCut (min N N')) fun x =>
      ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ)) with hX'
  have hX0 : 0 ≤ X := Real.iSup_nonneg fun i => norm_nonneg _
  have hX0' : 0 ≤ X' := Real.iSup_nonneg fun i => norm_nonneg _
  set G := gapRate (min N N')
  set a := (meshCut (min N N') : ℝ) ^ (3 / 4 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hm0 _
  have ha' : (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) = a⁻¹ := Real.rpow_neg hm0.le _
  have t1 : 0 ≤ a * X := by positivity
  have t2 : 0 ≤ G⁻¹ * X' := by positivity
  refine ⟨h1, h2, by linarith, ?_, ?_⟩
  · rw [ha', ← div_eq_mul_inv, le_div_iff₀ ha0]
    linarith
  · rw [← div_le_iff₀ hG, div_eq_inv_mul]
    linarith

/-- The moments of the random constant of a pair of meshes, (8.8) [disp:proxy:8]. -/
theorem meshPairP_moment {A p : ℝ} (hA : 1 ≤ A) (hp : 2 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N') (tile : ι → θ) (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c →
    IsRefined N' S c' → IsTiling A R S tile → MeshTileLaw tile ν →
      eLpNorm (meshPairP S c c' h h') (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C * R ^ C) := by
  obtain ⟨C₀, hC₀, H₀⟩ := meshP_moment hA hp
  obtain ⟨C₁, hC₁, H₁⟩ := massField_gap_le hA hp
  obtain ⟨C₂, hC₂, H₂⟩ := meshZ_gap_le hA hp
  set K := 2 * C₀ + C₁ + C₂ with hK
  refine ⟨K, by positivity, fun R h h' N N' _ _ hM hn ι θ _ _ S c c' tile ν hS hc hc' hT hν => ?_⟩
  have hR1 : 1 ≤ R := by linarith [hM.fst.two_le]
  have hR0 : 0 ≤ R := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have h1 := H₀ R h N hM.fst S c tile ν hS hc hT hν
  have h2 := H₀ R h' N' hM.snd S c' tile ν hS hc' hT hν
  have h3 := H₁ R h h' N N' hM hn S c c' tile ν hS hc hc' hT hν
  have h4 := H₂ R h h' N N' hM hn S c c' tile ν hS hc hc' hT hν
  obtain ⟨hm, hG⟩ := lowField_cut_pos N N'
  have hm0 : (0 : ℝ) < meshCut (min N N') := by exact_mod_cast hm
  have hsm : ∀ (e : ℝ) (F : (ι → ℝ) → ℝ) (z w : ℝ), 0 < e → e * w = 1 →
      eLpNorm F (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (z * w) →
        eLpNorm (e • F) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal z := by
    intro e F z w he hw hF
    have hz : z = e * (z * w) := by rw [mul_left_comm, hw, mul_one]
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal he.le, hz, ENNReal.ofReal_mul he.le]
    gcongr
  have ha : (meshCut (min N N') : ℝ) ^ (3 / 4 : ℝ) *
      (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) = 1 := by
    rw [← Real.rpow_add hm0, add_neg_cancel, Real.rpow_zero]
  have h3' := hsm _ _ _ _ (Real.rpow_pos_of_pos hm0 _) ha h3
  have h4' := hsm _ _ _ _ (inv_pos.mpr hG) (inv_mul_cancel₀ hG.ne') h4
  have hpow := fun {a : ℝ} (h0 : 0 ≤ a) (hle : a ≤ K) => lowField_pow_le hR1 h0 hle
  have hfin : C₀ * R ^ C₀ + C₀ * R ^ C₀ + C₁ * R ^ C₁ + C₂ * R ^ C₂ ≤ K * R ^ K := by
    have e1 := hpow hC₀.le (by rw [hK]; linarith)
    have e2 := hpow hC₁.le (by rw [hK]; linarith)
    have e3 := hpow hC₂.le (by rw [hK]; linarith)
    have e4 : K * R ^ K = C₀ * R ^ K + C₀ * R ^ K + C₁ * R ^ K + C₂ * R ^ K := by
      nth_rewrite 1 [hK]
      ring
    rw [e4]
    linarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hfin)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans
    (add_le_add ((eLpNorm_add_le hp1).trans (add_le_add h1 h2)) h3')) h4')

end AndersonEdge
