module

public import AndersonEdge.Removal.TileInputs

/-!
# The iteration over the layers

The recurrence of §51.4 [sub:screen-4] in abstract form, the fourth moment of a layer profile, and
the comparisons of the gain of one layer with the loss, the number of layers and the size of the
torus.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Screen

/-- The iteration of §51.4 [sub:screen-4]: the additive error is not multiplied by `A` or by the
number of layers. -/
theorem layer_recurrence {A δ : ℝ} {F : ℕ → ℝ} {m₁ : ℕ} (hA : 1 ≤ A) (hδ : 0 ≤ δ) (h3 : F 3 ≤ 1)
    (hF : ∀ m, 3 ≤ m → m < m₁ → F m ≤ A * (F m - F (m + 1)) + δ) (m : ℕ) (hm : 3 ≤ m)
    (hm₁ : m ≤ m₁) :
    F m ≤ (1 - 1 / A) ^ (m - 3) + δ ∧ F m ≤ Real.exp (-((m - 3 : ℝ) / A)) + δ := by
  have hA0 : 0 < A := by linarith
  have hq : 0 ≤ 1 - 1 / A := by
    rw [sub_nonneg, div_le_one hA0]; exact hA
  have key : ∀ k, 3 + k ≤ m₁ → F (3 + k) ≤ (1 - 1 / A) ^ k + δ := by
    intro k
    induction k with
    | zero => intro _; simpa using h3.trans (by linarith)
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hF (3 + k) (by omega) (by omega)
      have h4 : F (3 + k + 1) ≤ (1 - 1 / A) * F (3 + k) + δ / A := by
        have : A * F (3 + k + 1) ≤ A * ((1 - 1 / A) * F (3 + k) + δ / A) := by
          have e : A * ((1 - 1 / A) * F (3 + k) + δ / A) = A * F (3 + k) - F (3 + k) + δ := by
            field_simp
          rw [e]; linarith
        exact le_of_mul_le_mul_left this hA0
      calc F (3 + (k + 1)) ≤ (1 - 1 / A) * F (3 + k) + δ / A := h4
        _ ≤ (1 - 1 / A) * ((1 - 1 / A) ^ k + δ) + δ / A := by gcongr
        _ = (1 - 1 / A) ^ (k + 1) + δ := by ring
  have h := key (m - 3) (by omega)
  rw [show 3 + (m - 3) = m by omega] at h
  refine ⟨h, h.trans ?_⟩
  have h5 : (1 - 1 / A) ≤ Real.exp (-(1 / A)) := Real.one_sub_le_exp_neg _
  have h6 : (1 - 1 / A) ^ (m - 3) ≤ Real.exp (-(1 / A)) ^ (m - 3) := pow_le_pow_left₀ hq h5 _
  have h7 : Real.exp (-(1 / A)) ^ (m - 3) = Real.exp (-((m - 3 : ℝ) / A)) := by
    rw [← Real.exp_natCast_mul, Nat.cast_sub hm]; congr 1; push_cast; ring
  rw [h7] at h6
  linarith

/-! ### The fourth moment of a layer profile -/

/-- Summation by parts for a layer profile: the weight is a sum of its increments. -/
private lemma recurrence_sum_tail (d a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (∑ k ∈ Finset.range (j + 1), d k) * a j =
      ∑ k ∈ Finset.range n, d k * ∑ j ∈ Finset.Ico k n, a j := by
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.range_eq_Ico]
  exact (Finset.sum_Ico_Ico_comm 0 n fun k j => d k * a j).symm

/-- The binomial coefficients of order two and three as real polynomials. -/
private lemma recurrence_cast_choose (i : ℕ) :
    (i.choose 2 : ℝ) = i * (i - 1) / 2 ∧ (i.choose 3 : ℝ) = i * (i - 1) * (i - 2) / 6 := by
  induction i with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, Nat.choose_one_right]
    push_cast [ih.1, ih.2]
    constructor <;> ring

/-- The geometric series weighted by a binomial coefficient. -/
private lemma recurrence_hasSum_choose {x : ℝ} (hx : ‖x‖ < 1) (k : ℕ) :
    HasSum (fun i : ℕ => (i.choose k : ℝ) * x ^ i) (x ^ k / (1 - x) ^ (k + 1)) := by
  refine (hasSum_nat_add_iff' k).1 ?_
  have h0 : ∑ i ∈ Finset.range k, (i.choose k : ℝ) * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]; simp
  rw [h0, sub_zero]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hx).mul_left (x ^ k)
  rw [mul_one_div] at h
  refine h.congr_fun fun n => ?_
  rw [pow_add]; ring

/-- The inequality for the constant `346`, with `t = 1 / A` and `D` a truncation of
`(e^t - 1) / t`. -/
private lemma recurrence_constant {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let D := 1 + t / 2 + t ^ 2 / 6 + t ^ 3 / 24 + t ^ 4 / 120 + t ^ 5 / 720
    369 * (t * D) ^ 3 + 302 * (t * D) ^ 2 + 132 * (t * D) + 24 ≤ 346 * D ^ 4 := by
  intro D
  have hk : ∀ k, 2 ≤ k → t ^ k ≤ t ^ 2 := fun k h => pow_le_pow_of_le_one ht ht1 h
  have h1 : t ^ 2 ≤ t := by nlinarith
  have h0 : t ^ 2 ≤ 1 := by nlinarith
  simp only [D]
  linarith [hk 3 (by norm_num), hk 4 (by norm_num), hk 5 (by norm_num), hk 6 (by norm_num),
    hk 7 (by norm_num), hk 8 (by norm_num), hk 9 (by norm_num), hk 10 (by norm_num),
    hk 11 (by norm_num), hk 12 (by norm_num), hk 13 (by norm_num), hk 14 (by norm_num),
    hk 15 (by norm_num), hk 16 (by norm_num), hk 17 (by norm_num), hk 18 (by norm_num),
    pow_nonneg ht 19, pow_nonneg ht 20]

/-- The tail of the fourth-power increments against a geometric factor `e^{-j / A}`. -/
private lemma recurrence_increments {A : ℝ} (hA : 1 ≤ A) (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j : ℝ) + 5) ^ 4 - ((j : ℝ) + 4) ^ 4) * Real.exp (-(1 / A)) ^ (j + 1) ≤
      346 * A ^ 4 := by
  have hA0 : 0 < A := by linarith
  set t : ℝ := 1 / A with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hA0]; exact hA
  set x := Real.exp (-t) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hx, Real.exp_lt_one_iff]; linarith
  have hxn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0.le]
  have h1x : 0 < 1 - x := by linarith
  set g : ℕ → ℝ := fun i => 175 * ((i.choose 0 : ℝ) * x ^ i) + 194 * ((i.choose 1 : ℝ) * x ^ i) +
    108 * ((i.choose 2 : ℝ) * x ^ i) + 24 * ((i.choose 3 : ℝ) * x ^ i) with hg
  have hsum : HasSum g (175 * (x ^ 0 / (1 - x) ^ (0 + 1)) + 194 * (x ^ 1 / (1 - x) ^ (1 + 1)) +
      108 * (x ^ 2 / (1 - x) ^ (2 + 1)) + 24 * (x ^ 3 / (1 - x) ^ (3 + 1))) :=
    ((((recurrence_hasSum_choose hxn 0).mul_left 175).add
      ((recurrence_hasSum_choose hxn 1).mul_left 194)).add
      ((recurrence_hasSum_choose hxn 2).mul_left 108)).add
      ((recurrence_hasSum_choose hxn 3).mul_left 24)
  have hgnn : ∀ i, 0 ≤ g i := fun i => by simp only [hg]; positivity
  have hle := hsum.summable.sum_le_tsum (Finset.range (n + 1)) fun i _ => hgnn i
  rw [hsum.tsum_eq, Finset.sum_range_succ'] at hle
  have h0 : g 0 = 175 := by simp [hg]
  have hterm : ∀ j : ℕ, (((j : ℝ) + 5) ^ 4 - ((j : ℝ) + 4) ^ 4) * x ^ (j + 1) = g (j + 1) := by
    intro j
    have h2 := recurrence_cast_choose (j + 1)
    simp only [hg, Nat.choose_zero_right, Nat.choose_one_right, h2.1, h2.2]
    push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  set z := x / (1 - x) with hz
  have hz0 : 0 ≤ z := div_nonneg hx0.le h1x.le
  have htsum : 175 * (x ^ 0 / (1 - x) ^ (0 + 1)) + 194 * (x ^ 1 / (1 - x) ^ (1 + 1)) +
      108 * (x ^ 2 / (1 - x) ^ (2 + 1)) + 24 * (x ^ 3 / (1 - x) ^ (3 + 1)) - 175 =
      369 * z + 302 * z ^ 2 + 132 * z ^ 3 + 24 * z ^ 4 := by
    have : (1 - x) ≠ 0 := h1x.ne'
    rw [hz]; field_simp; ring
  set D := 1 + t / 2 + t ^ 2 / 6 + t ^ 3 / 24 + t ^ 4 / 120 + t ^ 5 / 720 with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  have hexp : 1 + t * D ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht0.le 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [hD]; linarith
  have hw : 0 < t * D := mul_pos ht0 hD0
  have hzw : z ≤ (t * D)⁻¹ := by
    have hxe : x * Real.exp t = 1 := by rw [hx, ← Real.exp_add]; simp
    have h2 : x * (1 + t * D) ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_left hexp hx0.le
      rwa [hxe] at h3
    rw [hz, inv_eq_one_div, div_le_div_iff₀ h1x hw]; linarith
  have hc := recurrence_constant ht0.le ht1
  simp only [← hD] at hc
  have hAt : A = t⁻¹ := by rw [ht, one_div, inv_inv]
  have hmono : 369 * z + 302 * z ^ 2 + 132 * z ^ 3 + 24 * z ^ 4 ≤ 346 * A ^ 4 := by
    have hwi : 0 ≤ (t * D)⁻¹ := inv_nonneg.2 hw.le
    calc 369 * z + 302 * z ^ 2 + 132 * z ^ 3 + 24 * z ^ 4
        ≤ 369 * (t * D)⁻¹ + 302 * (t * D)⁻¹ ^ 2 + 132 * (t * D)⁻¹ ^ 3 + 24 * (t * D)⁻¹ ^ 4 := by
          gcongr
      _ = (369 * (t * D) ^ 3 + 302 * (t * D) ^ 2 + 132 * (t * D) + 24) * (t * D)⁻¹ ^ 4 := by
          have : t * D ≠ 0 := hw.ne'
          have h3 : (t * D) * (t * D)⁻¹ = 1 := mul_inv_cancel₀ this
          linear_combination (-(369 * (t * D)⁻¹ * ((t * D) ^ 2 * (t * D)⁻¹ ^ 2 +
            (t * D) * (t * D)⁻¹ + 1)) - 302 * (t * D)⁻¹ ^ 2 * ((t * D) * (t * D)⁻¹ + 1) -
            132 * (t * D)⁻¹ ^ 3) * h3
      _ ≤ 346 * D ^ 4 * (t * D)⁻¹ ^ 4 := by gcongr
      _ = 346 * A ^ 4 := by
          have : D ≠ 0 := hD0.ne'
          have : t ≠ 0 := ht0.ne'
          rw [hAt]; field_simp
  linarith

/-- The fourth moment of a layer profile `a_j`, `j < n`, for (51.1) [eq:P76]. -/
theorem layer_abel {A δ : ℝ} {n : ℕ} {a : ℕ → ℝ} (hA : 1 ≤ A) (hδ : 0 ≤ δ) (ha : ∀ j, 0 ≤ a j)
    (h1 : (∑ j ∈ Finset.range n, a j) ≤ 1)
    (hF : ∀ k, 4 ≤ k → k < n → (∑ j ∈ Finset.Ico k n, a j) ≤
      Real.exp (-((k - 3 : ℝ) / A)) + δ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 4 * a j) ≤ 256 + 346 * A ^ 4 + (n : ℝ) ^ 4 * δ := by
  set x := Real.exp (-(1 / A)) with hx
  set d : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ 4 - (k : ℝ) ^ 4 with hd
  have hdnn : ∀ k, 0 ≤ d k := fun k => by
    simp only [hd, sub_nonneg]
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) 4
  have htel : ∀ j : ℕ, ∑ k ∈ Finset.range j, d k = (j : ℝ) ^ 4 := fun j => by
    have h := Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ 4) j
    simpa [hd] using h
  have hparts : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 4 * a j =
      ∑ k ∈ Finset.range n, d k * ∑ j ∈ Finset.Ico k n, a j := by
    rw [← recurrence_sum_tail]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htel]; push_cast; ring
  set f : ℕ → ℝ := fun k => if k < 4 then d k else d k * x ^ (k - 3) with hf
  have hfnn : ∀ k, 0 ≤ f k := fun k => by
    simp only [hf]
    split_ifs
    · exact hdnn k
    · exact mul_nonneg (hdnn k) (pow_nonneg (Real.exp_nonneg _) _)
  have hterm : ∀ k ∈ Finset.range n, d k * ∑ j ∈ Finset.Ico k n, a j ≤ f k + d k * δ := by
    intro k hk
    have hkn := Finset.mem_range.1 hk
    by_cases h4 : k < 4
    · have htail : ∑ j ∈ Finset.Ico k n, a j ≤ 1 := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ha j) h1
        rw [Finset.range_eq_Ico]
        exact Finset.Ico_subset_Ico_left (Nat.zero_le k)
      have h2 := mul_le_mul_of_nonneg_left htail (hdnn k)
      have h3 := mul_nonneg (hdnn k) hδ
      simp only [hf, ite_eq_left h4]
      linarith
    · have he : x ^ (k - 3) = Real.exp (-((k - 3 : ℝ) / A)) := by
        rw [hx, ← Real.exp_natCast_mul, Nat.cast_sub (by omega : 3 ≤ k)]
        congr 1; push_cast; ring
      have h2 := mul_le_mul_of_nonneg_left (hF k (by omega) hkn) (hdnn k)
      rw [← he, mul_add] at h2
      simpa only [hf, ite_eq_right h4] using h2
  have hfsum : ∑ k ∈ Finset.range n, f k ≤ 256 + 346 * A ^ 4 := by
    have hmono : ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range (4 + n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hfnn k
    have h4 : ∑ k ∈ Finset.range 4, f k = 256 := by
      rw [Finset.sum_congr rfl fun k hk => show f k = d k from
        ite_eq_left (Finset.mem_range.1 hk), htel]
      norm_num
    have htail : ∑ j ∈ Finset.range n, f (4 + j) ≤ 346 * A ^ 4 := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (recurrence_increments hA n)
      have h5 : ¬ 4 + j < 4 := by omega
      have h6 : 4 + j - 3 = j + 1 := by omega
      simp only [hf, hd, ite_eq_right h5, h6, ← hx]
      push_cast; ring
    rw [Finset.sum_range_add, h4] at hmono
    linarith
  calc ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 4 * a j
      = ∑ k ∈ Finset.range n, d k * ∑ j ∈ Finset.Ico k n, a j := hparts
    _ ≤ ∑ k ∈ Finset.range n, (f k + d k * δ) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range n, f k) + (n : ℝ) ^ 4 * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, htel]
    _ ≤ 256 + 346 * A ^ 4 + (n : ℝ) ^ 4 * δ := by linarith

/-! ### The scales near the edge -/

/-- Elementary comparisons of `K = edgeScale M E` and `u = edgeU M E` near the edge. -/
private lemma recurrence_scale {M E : ℝ} (hM : 1 < M) (hE : 7 / 2 ≤ E) (hE4 : E ≤ 4) :
    edgeScale M E ≤ 4 * Real.pi * edgeU M E ∧ edgeU M E ≤ edgeScale M E ∧
      Real.log M ≤ edgeScale M E ∧ 0 ≤ edgeU M E := by
  have h0 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
  have h1 : 0 < Real.log M := Real.log_pos hM
  have hpi := Real.pi_gt_three
  have h2 : 0 < Real.log M / (4 * Real.pi) := by positivity
  have h3 : 4 * Real.pi * (Real.log M / (4 * Real.pi)) = Real.log M := by field_simp
  have h4 : Real.log M / (4 * Real.pi) ≤ Real.log M := div_le_self h1.le (by linarith)
  unfold edgeScale edgeU
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ E)]
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rw [mul_add, h3]
  nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * Real.pi by linarith) h0]

/-- The pitch is between `98 √M` and `102 √M`. -/
private lemma recurrence_pitch {M : ℝ} {P : ℕ} (hM : 1 < M) (hP : IsPitch M P) :
    98 * Real.sqrt M ≤ P ∧ (P : ℝ) ≤ 102 * Real.sqrt M ∧ (98 : ℝ) ≤ P := by
  have h1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM.le
  have h2 := abs_le.1 hP.2
  exact ⟨by linarith [h2.1], by linarith [h2.2], by linarith [h2.1]⟩

/-- The pitch is at most `102 e^{K / 2}`. -/
private lemma recurrence_pitch_exp {M K : ℝ} {P : ℕ} (hM : 1 < M) (hP : IsPitch M P)
    (hK : Real.log M ≤ K) : (P : ℝ) ≤ 102 * Real.exp (K / 2) := by
  have h1 : Real.sqrt M ≤ Real.exp (K / 2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    conv_lhs => rw [← Real.exp_log (show 0 < M by linarith)]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  exact (recurrence_pitch hM hP).2.1.trans (by linarith)

/-- A power `0.9` with a fixed factor is absorbed by the first power. -/
private lemma recurrence_absorb {c K : ℝ} (hc : 0 ≤ c) (hK : c ^ 10 ≤ K) :
    c * K ^ (9 / 10 : ℝ) ≤ K := by
  have hK0 : 0 ≤ K := (pow_nonneg hc 10).trans hK
  have h1 : c ≤ K ^ (1 / 10 : ℝ) := by
    have h2 := Real.rpow_le_rpow (pow_nonneg hc 10) hK
      (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast hc (by norm_num)] at h2
    simpa [one_div] using h2
  calc c * K ^ (9 / 10 : ℝ) ≤ K ^ (1 / 10 : ℝ) * K ^ (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hK0 _)
    _ = K := by
        rw [← Real.rpow_add' hK0 (by norm_num)]
        norm_num

/-- The number of layers in the distance `N^{1/20}`, for (51.2) [eq:P77]: with the loss
`e^{(2+η)P}` of one layer the exponent is at least `N^{0.04}`. -/
theorem layer_count : ∀ CN L₀ η : ℝ, 500 ≤ CN → 0 < η → ∃ K₀ : ℝ, ∀ M E : ℝ, 1 < M → 7 / 2 ≤ E →
    E ≤ 4 → K₀ ≤ edgeScale M E → ∀ P m : ℕ, IsPitch M P →
    m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ → ∀ D : ℕ,
    ((P * m : ℕ) : ℝ) ^ (1 / 20 : ℝ) ≤ D → ∃ k : ℕ, 4 ≤ k ∧ (k + 1) * P ≤ D ∧
      ((P * m : ℕ) : ℝ) ^ (0.04 : ℝ) ≤ (k - 3 : ℝ) * Real.exp (-((2 + η) * edgeP M E)) ∧
      Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η) * edgeP M E)))) ≤
        ((P * m : ℕ) : ℝ) ^ (-L₀) / 2 := by
  intro CN L₀ η hCN hη
  refine ⟨max (max ((2 + η) ^ 10) 10) (1250 * (|L₀| + 1)), ?_⟩
  intro M E hM hE hE4 hK P m hP hm D hD
  have hK1 : (2 + η) ^ 10 ≤ edgeScale M E := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2 : 10 ≤ edgeScale M E := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK3 : 1250 * (|L₀| + 1) ≤ edgeScale M E := (le_max_right _ _).trans hK
  obtain ⟨-, huK, hlog, hu0⟩ := recurrence_scale hM hE hE4
  have hP98 := (recurrence_pitch hM hP).2.2
  have hPK := recurrence_pitch_exp hM hP hlog
  have hP0 : (0 : ℝ) < P := by linarith
  set K := edgeScale M E with hKdef
  set N : ℝ := ((P * m : ℕ) : ℝ) with hN
  have hNlow : Real.exp (CN * K) ≤ N := by
    have h1 : Real.exp (CN * K) / P ≤ m := by rw [hm]; exact Nat.le_ceil _
    rw [div_le_iff₀ hP0] at h1
    rw [hN]; push_cast; linarith
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hNlow
  have hN1 : 1 ≤ N := (Real.one_le_exp (mul_nonneg (by linarith) (by linarith))).trans hNlow
  set ℓ := Real.log N with hℓ
  have hℓlow : CN * K ≤ ℓ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hNlow
    rwa [Real.log_exp] at h1
  have hℓ500 : 500 * K ≤ ℓ := (mul_le_mul_of_nonneg_right hCN (by linarith)).trans hℓlow
  set X := (2 + η) * edgeP M E with hXdef
  have hX0 : 0 ≤ X := mul_nonneg (by linarith) (Real.rpow_nonneg hu0 _)
  have hXK : X ≤ K := by
    refine le_trans ?_ (recurrence_absorb (by linarith) hK1)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0 huK (by norm_num)) (by linarith)
  have h612 : (612 : ℝ) ≤ Real.exp (7 / 2 * K) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 7 / 2 * K by linarith)
    have h2 : (35 : ℝ) ≤ 7 / 2 * K := by linarith
    nlinarith
  have hsmall : (P : ℝ) * (Real.exp X + 5) ≤ N ^ (0.01 : ℝ) := by
    have h1 : 1 ≤ Real.exp X := Real.one_le_exp hX0
    have h2 : Real.exp (5 * K) ≤ N ^ (0.01 : ℝ) := by
      rw [Real.rpow_def_of_pos hN0, ← hℓ]
      refine Real.exp_le_exp.2 ?_
      norm_num
      linarith
    refine le_trans ?_ h2
    have h3 : Real.exp X + 5 ≤ 6 * Real.exp K := by
      have := Real.exp_le_exp.2 hXK
      linarith
    calc (P : ℝ) * (Real.exp X + 5) ≤ 102 * Real.exp (K / 2) * (6 * Real.exp K) :=
          mul_le_mul hPK h3 (by positivity) (by positivity)
      _ = 612 * Real.exp (K / 2 + K) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (7 / 2 * K) * Real.exp (K / 2 + K) :=
          mul_le_mul_of_nonneg_right h612 (Real.exp_nonneg _)
      _ = Real.exp (5 * K) := by rw [← Real.exp_add]; congr 1; ring
  set Y := N ^ (0.04 : ℝ) with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hN1 (by norm_num)
  have hsplit : N ^ (1 / 20 : ℝ) = Y * N ^ (0.01 : ℝ) := by
    rw [hY, ← Real.rpow_add hN0]; norm_num
  set q := D / P with hq
  have hPn : 0 < P := by exact_mod_cast hP0
  have hqlow : Y * Real.exp X + 4 < (q : ℝ) := by
    have h1 : D < D / P * P + P := Nat.lt_div_mul_add hPn
    have h2 : (D : ℝ) < ((q : ℝ) + 1) * P := by
      have h3 : (D : ℝ) < (q : ℝ) * P + P := by rw [hq]; exact_mod_cast h1
      linarith
    have h4 : Y * (Real.exp X + 5) * P ≤ N ^ (1 / 20 : ℝ) := by
      rw [hsplit, mul_assoc, mul_comm (Real.exp X + 5)]
      exact mul_le_mul_of_nonneg_left hsmall (by linarith)
    have h5 : Y * (Real.exp X + 5) < (q : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt (h4.trans hD) h2) hP0.le
    nlinarith
  have hq4 : 4 < q := by
    have h1 : 0 < Y * Real.exp X := mul_pos (by linarith) (Real.exp_pos _)
    have h2 : (4 : ℝ) < q := by linarith
    exact_mod_cast h2
  refine ⟨q - 1, by omega, ?_, ?_⟩
  · rw [show q - 1 + 1 = q by omega, hq]
    exact Nat.div_mul_le_self D P
  · have hk3 : ((q - 1 : ℕ) : ℝ) - 3 = (q : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
    rw [hk3]
    have hgain : Y ≤ ((q : ℝ) - 4) * Real.exp (-X) := by
      have h1 : Y * Real.exp X ≤ (q : ℝ) - 4 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-X))
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    refine ⟨hgain, ?_⟩
    have hℓK : 1250 * (|L₀| + 1) ≤ ℓ := by
      have : 500 * K ≥ K := by linarith
      linarith
    have hℓ1 : 1 ≤ ℓ := by linarith [abs_nonneg L₀]
    have hbig : L₀ * ℓ + Real.log 2 ≤ Y := by
      have h1 : Y = Real.exp (ℓ / 25) := by
        rw [hY, Real.rpow_def_of_pos hN0, ← hℓ]; congr 1; norm_num; ring
      have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ℓ / 25 by linarith)
      have h3 : (|L₀| + 1) * ℓ ≤ (ℓ / 25) ^ 2 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hℓK (show 0 ≤ ℓ by linarith)]
      have h4 : L₀ * ℓ ≤ |L₀| * ℓ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h5 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      rw [h1]; linarith
    have hrhs : N ^ (-L₀) / 2 = Real.exp (-(L₀ * ℓ + Real.log 2)) := by
      rw [Real.rpow_def_of_pos hN0, ← hℓ, neg_add, Real.exp_add, Real.exp_neg (Real.log 2),
        Real.exp_log two_pos, div_eq_mul_inv]
      congr 2; ring
    rw [hrhs]
    exact Real.exp_le_exp.2 (neg_le_neg (hbig.trans hgain))

/-- The additive errors against the power `L₀` of the size and against the diameter, §51.4
[sub:screen-4]. -/
theorem layer_error : ∀ CN L₀ D : ℝ, 1 ≤ CN → 0 ≤ L₀ → 4 * Real.pi * CN * L₀ + 1 ≤ D →
    16 * Real.pi * CN + 2 ≤ D → ∃ K₀ : ℝ, ∀ M E : ℝ, 1 < M → 7 / 2 ≤ E → E ≤ 4 →
    K₀ ≤ edgeScale M E → ∀ P m : ℕ, IsPitch M P → m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ →
      4 * Real.exp (-(D * edgeU M E)) ≤ ((P * m : ℕ) : ℝ) ^ (-L₀) / 2 ∧
        ((m : ℝ) + 1) ^ 4 * Real.exp (-(D * edgeU M E)) ≤ 1 := by
  intro CN L₀ D hCN hL hD1 hD2
  refine ⟨max 20 (4 * Real.pi * (3 + L₀)), ?_⟩
  intro M E hM hE hE4 hK P m hP hm
  have hK1 : 20 ≤ edgeScale M E := (le_max_left _ _).trans hK
  have hK2 : 4 * Real.pi * (3 + L₀) ≤ edgeScale M E := (le_max_right _ _).trans hK
  obtain ⟨hKu, -, hlog, hu0⟩ := recurrence_scale hM hE hE4
  have hP98 := (recurrence_pitch hM hP).2.2
  have hPK := recurrence_pitch_exp hM hP hlog
  have hP0 : (0 : ℝ) < P := by linarith
  have hpi := Real.pi_gt_three
  set K := edgeScale M E with hKdef
  set u := edgeU M E with hudef
  have hu : 3 + L₀ ≤ u := le_of_mul_le_mul_left (hK2.trans hKu) (by positivity)
  have hCK : K ≤ CN * K := le_mul_of_one_le_left (by linarith) hCN
  have hPe : (P : ℝ) ≤ Real.exp (CN * K) := by
    have h1 := Real.pow_div_factorial_le_exp (K / 2) (by linarith) 3
    have h2 : (10 : ℝ) ^ 3 ≤ (K / 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h3 : (102 : ℝ) ≤ Real.exp (K / 2) := by
      norm_num [Nat.factorial] at h1
      norm_num at h2
      linarith
    calc (P : ℝ) ≤ 102 * Real.exp (K / 2) := hPK
      _ ≤ Real.exp (K / 2) * Real.exp (K / 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ = Real.exp K := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (CN * K) := Real.exp_le_exp.2 hCK
  have hm1 : Real.exp (CN * K) / P ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) < Real.exp (CN * K) / P + 1 := by
    rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  set N : ℝ := ((P * m : ℕ) : ℝ) with hN
  have hNcast : N = (P : ℝ) * m := by rw [hN]; push_cast; ring
  have hNlow : Real.exp (CN * K) ≤ N := by
    rw [hNcast]
    rw [div_le_iff₀ hP0] at hm1
    linarith
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hNlow
  have hNup : N ≤ 2 * Real.exp (CN * K) := by
    have h1 := mul_le_mul_of_nonneg_left hm2.le hP0.le
    rw [mul_add, mul_div_cancel₀ _ hP0.ne', mul_one, ← hNcast] at h1
    linarith
  have hlogN : Real.log N ≤ 1 + 4 * Real.pi * CN * u := by
    have h1 := Real.log_le_log hN0 hNup
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h3 := mul_le_mul_of_nonneg_left hKu (show 0 ≤ CN by linarith)
    linarith
  constructor
  · have h8 : Real.log 8 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      rw [← Real.exp_natCast_mul] at h3
      norm_num at h3
      exact h3
    have hkey : Real.log 8 + L₀ * Real.log N ≤ D * u := by
      have h1 := mul_le_mul_of_nonneg_left hlogN hL
      have h2 := mul_le_mul_of_nonneg_right hD1 hu0
      linarith
    have h1 : 8 * Real.exp (-(D * u)) ≤ N ^ (-L₀) := by
      rw [Real.rpow_def_of_pos hN0]
      conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    linarith
  · have h1 : (m : ℝ) + 1 ≤ Real.exp (CN * K) := by
      have h2 : Real.exp (CN * K) / P ≤ Real.exp (CN * K) / 98 :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) hP98
      have h3 := Real.add_one_le_exp (CN * K)
      linarith
    have h4 : ((m : ℝ) + 1) ^ 4 ≤ Real.exp (D * u) := by
      refine (pow_le_pow_left₀ (by positivity) h1 4).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 := mul_le_mul_of_nonneg_left hKu (show 0 ≤ CN by linarith)
      have h6 := mul_le_mul_of_nonneg_right hD2 hu0
      push_cast
      linarith
    calc ((m : ℝ) + 1) ^ 4 * Real.exp (-(D * u)) ≤ Real.exp (D * u) * Real.exp (-(D * u)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The loss `e^{(2+η/8)P}` of one layer in the fourth moment, for (51.1) [eq:P76] and
(44.3) [eq:A4]. -/
theorem layer_moment : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ K₀ : ℝ, ∀ M E : ℝ, 1 < M → 7 / 2 ≤ E →
    E ≤ 4 → K₀ ≤ edgeScale M E → ∀ P : ℕ, IsPitch M P →
    let A := Real.exp ((2 + η / 8) * edgeP M E)
    4 * (102 * Real.sqrt (edgeU M E)) ^ 4 * (256 + 346 * A ^ 4 + 1) ≤
        Real.exp ((8 + η) * edgeP M E) ∧
      64 * ((P : ℝ) ^ 2)⁻¹ * (edgeMesh M E ^ 4)⁻¹ * Real.exp ((8 + η) * edgeP M E) ≤
        Real.exp (2 * edgeScale M E) := by
  intro η hη hη2
  set C : ℝ := 4 * 102 ^ 4 * 603 with hC
  set w : ℝ := 48 * C / η ^ 3 with hw
  have hw1 : 1 ≤ w := by
    have h1 : η ^ 3 ≤ 1 := pow_le_one₀ hη.le (by linarith)
    have h2 : (1 : ℝ) ≤ 48 * C := by rw [hC]; norm_num
    rw [hw, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨max (4 * Real.pi * w ^ 10) (9 ^ 10), fun M E hM hE hE4 hK P hP => ?_⟩
  intro A
  have hK1 : 4 * Real.pi * w ^ 10 ≤ edgeScale M E := (le_max_left _ _).trans hK
  have hK2 : (9 : ℝ) ^ 10 ≤ edgeScale M E := (le_max_right _ _).trans hK
  obtain ⟨hKu, huK, hlog, hu0⟩ := recurrence_scale hM hE hE4
  have hpi := Real.pi_gt_three
  have hM0 : 0 < M := by linarith
  set K := edgeScale M E with hKdef
  set u := edgeU M E with hudef
  have huw : w ^ 10 ≤ u := le_of_mul_le_mul_left (hK1.trans hKu) (by positivity)
  have hu1 : 1 ≤ u := (one_le_pow₀ hw1).trans huw
  have hPe : edgeP M E = u ^ (9 / 10 : ℝ) := by rw [hudef]; rfl
  constructor
  · set v : ℝ := u ^ ((10 : ℕ) : ℝ)⁻¹ with hv
    have hv10 : v ^ 10 = u := Real.rpow_inv_natCast_pow hu0 (by norm_num)
    have hv9 : v ^ 9 = edgeP M E := by
      rw [hPe, hv, ← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
    have hvw : w ≤ v := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (by linarith : 0 ≤ w) 10) huw
        (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ)⁻¹ by positivity)
      rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h1
    have hv1 : 1 ≤ v := hw1.trans hvw
    have hA1 : 1 ≤ A :=
      Real.one_le_exp (mul_nonneg (by linarith) (by rw [← hv9]; positivity))
    have hA4 : A ^ 4 = Real.exp ((8 + η / 2) * edgeP M E) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hCu : C * u ^ 2 ≤ Real.exp (η / 2 * edgeP M E) := by
      have h1 := Real.pow_div_factorial_le_exp (η / 2 * v ^ 9) (by positivity) 3
      rw [hv9] at h1
      refine le_trans ?_ h1
      have h2 : 48 * C ≤ η ^ 3 * v ^ 7 := by
        have h3 : v ≤ v ^ 7 := le_self_pow₀ hv1 (by norm_num)
        have h4 := (div_le_iff₀ (show 0 < η ^ 3 by positivity)).1 (hvw.trans h3)
        linarith
      have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ v ^ 20 by positivity)
      rw [← hv9, ← hv10]
      norm_num [Nat.factorial]
      nlinarith
    have hsq : Real.sqrt u ^ 4 = u ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hu0]
    have hA41 : 1 ≤ A ^ 4 := one_le_pow₀ hA1
    calc 4 * (102 * Real.sqrt u) ^ 4 * (256 + 346 * A ^ 4 + 1)
        ≤ 4 * (102 * Real.sqrt u) ^ 4 * (603 * A ^ 4) := by
          gcongr; linarith
      _ = C * u ^ 2 * A ^ 4 := by rw [mul_pow, hsq, hC]; ring
      _ ≤ Real.exp (η / 2 * edgeP M E) * A ^ 4 :=
          mul_le_mul_of_nonneg_right hCu (by positivity)
      _ = Real.exp ((8 + η) * edgeP M E) := by
          rw [hA4, ← Real.exp_add]; congr 1; ring
  · have hP98 := (recurrence_pitch hM hP).1
    have hP0 : (0 : ℝ) < P := by linarith [(recurrence_pitch hM hP).2.2]
    have hP2 : 9604 * M ≤ (P : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hP98 2
      rw [mul_pow, Real.sq_sqrt hM0.le] at h1
      linarith
    have hh : edgeMesh M E ^ 4 = (u / M) ^ 2 := by
      have h1 : Real.sqrt (u / M) ^ 2 = u / M := Real.sq_sqrt (div_nonneg hu0 hM0.le)
      unfold edgeMesh
      rw [← hudef, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h1]
    have hfac : 64 * ((P : ℝ) ^ 2)⁻¹ * (edgeMesh M E ^ 4)⁻¹ ≤ M := by
      rw [hh]
      have h1 : ((P : ℝ) ^ 2)⁻¹ ≤ (9604 * M)⁻¹ := inv_anti₀ (by positivity) hP2
      have h2 : ((u / M) ^ 2)⁻¹ ≤ M ^ 2 := by
        rw [div_pow, inv_div]
        exact div_le_self (by positivity) (one_le_pow₀ hu1)
      calc 64 * ((P : ℝ) ^ 2)⁻¹ * ((u / M) ^ 2)⁻¹ ≤ 64 * (9604 * M)⁻¹ * M ^ 2 := by
            gcongr
        _ = 64 / 9604 * M := by field_simp
        _ ≤ M := by linarith
    have hX : (8 + η) * edgeP M E ≤ K := by
      have h1 : (9 : ℝ) * K ^ (9 / 10 : ℝ) ≤ K := recurrence_absorb (by norm_num) hK2
      refine le_trans ?_ h1
      rw [hPe]
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow hu0 huK (by norm_num))
        (Real.rpow_nonneg hu0 _) (by norm_num)
    have hMK : M ≤ Real.exp K := by
      conv_lhs => rw [← Real.exp_log hM0]
      exact Real.exp_le_exp.2 hlog
    calc 64 * ((P : ℝ) ^ 2)⁻¹ * (edgeMesh M E ^ 4)⁻¹ * Real.exp ((8 + η) * edgeP M E)
        ≤ Real.exp K * Real.exp K :=
          mul_le_mul (hfac.trans hMK) (Real.exp_le_exp.2 hX) (Real.exp_nonneg _)
            (Real.exp_nonneg _)
      _ = Real.exp (2 * K) := by rw [← Real.exp_add]; congr 1; ring

end AndersonEdge.Screen
