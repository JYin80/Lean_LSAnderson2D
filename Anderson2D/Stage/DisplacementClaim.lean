module

public import Anderson2D.Stage.DisplacementFree
public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Warm.Displace

/-!
# The displacement claim

§14.4 of Proposition 8 [wa:prop]: for `n₀, K₀` chosen in this order, `sup_x V₁(x) ≤ K₀` implies a
small `X_{n₀} = V_{n₀}/(n₀²K₀)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

/-! ### Paths of a transition kernel -/

section Paths

variable {ι : Type*} [Fintype ι]

/-- The expectation of `F` over the paths of `n` steps of the kernel `P` from `x`, used for the
paths of §14.4 of Proposition 8 [wa:prop]: the path `w : ℕ → ι` has `w 0 = x`, each next site is
drawn from the row of `P` at the current one, and `w` is constant after time `n`. -/
def displacementClaim_exp (P : Matrix ι ι ℝ) : ℕ → ι → ((ℕ → ι) → ℝ) → ℝ
  | 0, x, F => F fun _ => x
  | n + 1, x, F => ∑ z, P x z * displacementClaim_exp P n z fun w => F fun k =>
      match k with
      | 0 => x
      | k + 1 => w k

private theorem displacementClaim_mono {P : Matrix ι ι ℝ} (hP : ∀ u v, 0 ≤ P u v) :
    ∀ (n : ℕ) (x : ι) (F G : (ℕ → ι) → ℝ), (∀ w, w 0 = x → F w ≤ G w) →
      displacementClaim_exp P n x F ≤ displacementClaim_exp P n x G
  | 0, _, _, _, h => h _ rfl
  | n + 1, x, _, _, h => Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (displacementClaim_mono hP n z _ _ fun _ _ => h _ rfl) (hP x z)

private theorem displacementClaim_congr (P : Matrix ι ι ℝ) :
    ∀ (n : ℕ) (x : ι) (F G : (ℕ → ι) → ℝ), (∀ w, w 0 = x → F w = G w) →
      displacementClaim_exp P n x F = displacementClaim_exp P n x G
  | 0, _, _, _, h => h _ rfl
  | n + 1, _, _, _, h => Finset.sum_congr rfl fun z _ => by
      rw [displacementClaim_congr P n z _ _ fun _ _ => h _ rfl]

private theorem displacementClaim_add (P : Matrix ι ι ℝ) :
    ∀ (n : ℕ) (x : ι) (F G : (ℕ → ι) → ℝ), displacementClaim_exp P n x (fun w => F w + G w) =
      displacementClaim_exp P n x F + displacementClaim_exp P n x G
  | 0, _, _, _ => rfl
  | n + 1, x, F, G => by
      simp only [displacementClaim_exp]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by rw [displacementClaim_add P n z, mul_add]

private theorem displacementClaim_smul (P : Matrix ι ι ℝ) (c : ℝ) :
    ∀ (n : ℕ) (x : ι) (F : (ℕ → ι) → ℝ),
      displacementClaim_exp P n x (fun w => c * F w) = c * displacementClaim_exp P n x F
  | 0, _, _ => rfl
  | n + 1, x, F => by
      simp only [displacementClaim_exp]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by
        rw [displacementClaim_smul P c n z, mul_left_comm]

private theorem displacementClaim_sum (P : Matrix ι ι ℝ) (n : ℕ) (x : ι) {κ : Type*}
    (s : Finset κ) (F : κ → (ℕ → ι) → ℝ) :
    displacementClaim_exp P n x (fun w => ∑ i ∈ s, F i w) =
      ∑ i ∈ s, displacementClaim_exp P n x (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using displacementClaim_smul P 0 n x (fun _ => 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [displacementClaim_add, ih]

private theorem displacementClaim_const {P : Matrix ι ι ℝ} (hrow : ∀ u, ∑ v, P u v = 1) (c : ℝ) :
    ∀ (n : ℕ) (x : ι), displacementClaim_exp P n x (fun _ => c) = c
  | 0, _ => rfl
  | n + 1, x => by
      simp only [displacementClaim_exp, displacementClaim_const hrow c n]
      rw [← Finset.sum_mul, hrow, one_mul]

variable [DecidableEq ι]

/-- The law of the endpoint is the matrix power. -/
private theorem displacementClaim_end (P : Matrix ι ι ℝ) (h : ι → ℝ) (n : ℕ) (x : ι) :
    displacementClaim_exp P n x (fun w => h (w n)) = ((P ^ n) *ᵥ h) x := by
  induction n generalizing x with
  | zero => simp [displacementClaim_exp]
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    change ∑ z, P x z * displacementClaim_exp P n z (fun w => h (w n)) = _
    simp only [ih]
    rfl

omit [DecidableEq ι] in
private theorem displacementClaim_kerApply (P : Matrix ι ι ℝ) (g : ι → ι → ℝ) (h : ι → ℝ) (x : ι) :
    ((of fun u v => P u v * g u v) *ᵥ h) x = ∑ z, P x z * (g x z * h z) := by
  simp [mulVec, dotProduct, mul_assoc]

/-- A function of one step. -/
private theorem displacementClaim_one {P : Matrix ι ι ℝ} (hrow : ∀ u, ∑ v, P u v = 1)
    (g : ι → ι → ℝ) (i n : ℕ) (x : ι) (hi : i < n) :
    displacementClaim_exp P n x (fun w => g (w i) (w (i + 1))) =
      ((P ^ i) *ᵥ ((of fun u v => P u v * g u v) *ᵥ 1)) x := by
  induction i generalizing n x with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_zero, one_mulVec, displacementClaim_kerApply]
    change ∑ z, P x z * displacementClaim_exp P n z (fun w => g x (w 0)) = _
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [displacementClaim_congr P n z _ (fun _ => g x z) (fun w hw => by rw [hw]),
      displacementClaim_const hrow, Pi.one_apply, mul_one]
  | succ i ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', ← mulVec_mulVec]
    change ∑ z, P x z * displacementClaim_exp P n z (fun w => g (w i) (w (i + 1))) = _
    simp only [fun z => ih n z (by omega)]
    rfl

/-- A product of functions of two different steps. -/
private theorem displacementClaim_two {P : Matrix ι ι ℝ} (hrow : ∀ u, ∑ v, P u v = 1)
    (g f : ι → ι → ℝ) (i j n : ℕ) (x : ι) (hij : i < j) (hj : j < n) :
    displacementClaim_exp P n x (fun w => g (w i) (w (i + 1)) * f (w j) (w (j + 1))) =
      ((P ^ i) *ᵥ ((of fun u v => P u v * g u v) *ᵥ
        ((P ^ (j - i - 1)) *ᵥ ((of fun u v => P u v * f u v) *ᵥ 1)))) x := by
  induction i generalizing n j x with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [pow_zero, one_mulVec, displacementClaim_kerApply,
      show j + 1 - 0 - 1 = j by omega]
    change ∑ z, P x z * displacementClaim_exp P n z
      (fun w => g x (w 0) * f (w j) (w (j + 1))) = _
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [displacementClaim_congr P n z _ (fun w => g x z * f (w j) (w (j + 1)))
      (fun w hw => by rw [hw]), displacementClaim_smul,
      displacementClaim_one hrow f j n z (by omega)]
  | succ i ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ', ← mulVec_mulVec, show j + 1 - (i + 1) - 1 = j - i - 1 by omega]
    change ∑ z, P x z * displacementClaim_exp P n z
      (fun w => g (w i) (w (i + 1)) * f (w j) (w (j + 1))) = _
    simp only [fun z => ih j n z (by omega) (by omega)]
    rfl

omit [DecidableEq ι] in
private theorem displacementClaim_mulVec_le {M : Matrix ι ι ℝ} (hM : ∀ u v, 0 ≤ M u v)
    {f g : ι → ℝ} (h : ∀ v, f v ≤ g v) (u : ι) : (M *ᵥ f) u ≤ (M *ᵥ g) u :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hM u v)

private theorem displacementClaim_pow_nonneg {P : Matrix ι ι ℝ} (hP : ∀ u v, 0 ≤ P u v) (k : ℕ) :
    ∀ u v, 0 ≤ (P ^ k) u v := by
  induction k with
  | zero =>
    intro u v
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih u z) (hP z v)

private theorem displacementClaim_pow_le {P : Matrix ι ι ℝ} (hP : ∀ u v, 0 ≤ P u v)
    (hrow : ∀ u, ∑ v, P u v = 1) {f : ι → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) (k : ℕ) (u : ι) :
    ((P ^ k) *ᵥ f) u ≤ c := by
  have hc : ∀ k : ℕ, (P ^ k) *ᵥ (fun _ => c) = fun _ => c := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mulVec]
    | succ k ih =>
      have h1 : P *ᵥ (fun _ => c) = fun _ => c := by
        funext v
        simp only [mulVec, dotProduct]
        rw [← Finset.sum_mul, hrow, one_mul]
      rw [pow_succ, ← mulVec_mulVec, h1, ih]
  refine (displacementClaim_mulVec_le (displacementClaim_pow_nonneg hP k) h u).trans ?_
  rw [hc]

end Paths

/-! ### The pathwise inequality -/

/-- The case analysis of §14.4 of Proposition 8 [wa:prop] on one path of `n` steps with jumps
`a_i` in a metric `r`, the late jumps being those after the first `q`: the `m`-th power of the
displacement is at most the sum of the four contributions. `χ` marks the steps of the restricted
transition: both ends in the ball of radius `128n⁴κ` and length at least `κ/n²`. -/
private theorem displacementClaim_path {ι : Type*} (r χ : ι → ι → ℝ) (hr0 : ∀ u v, 0 ≤ r u v)
    (hrr : ∀ u, r u u = 0) (hsymm : ∀ u v, r u v = r v u)
    (htri : ∀ u v z, r u z ≤ r u v + r v z) (x : ι) (w : ℕ → ι) (hw : w 0 = x)
    (n q m : ℕ) (κ : ℝ) (hn : 1 ≤ n) (hκ : 0 < κ) (hχ0 : ∀ u v, 0 ≤ χ u v)
    (hχ1 : ∀ u v, r u x ≤ 128 * (n : ℝ) ^ 4 * κ → r v x ≤ 128 * (n : ℝ) ^ 4 * κ →
      κ / (n : ℝ) ^ 2 ≤ r u v → χ u v = 1) :
    r x (w n) ^ m ≤ ((q : ℝ) + 2) ^ m * (∑ i ∈ Finset.range n, r (w i) (w (i + 1)) ^ m) + κ ^ m +
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico q j,
        (((128 * κ) ^ m)⁻¹ * (r (w i) (w (i + 1)) ^ m * r (w j) (w (j + 1)) ^ m) +
          (128 * (n : ℝ) ^ 4 * κ) ^ m *
            (χ (w i) (w (i + 1)) * χ (w j) (w (j + 1)))) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i, r (w i) (w (i + 1)) = a i := ⟨_, fun _ => rfl⟩
  simp only [ha]
  have ha0 : ∀ i, 0 ≤ a i := fun i => ha i ▸ hr0 _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∀ k, r x (w k) ≤ ∑ i ∈ Finset.range k, a i := by
    intro k
    induction k with
    | zero => rw [hw, hrr, Finset.sum_range_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ha k]
      exact (htri _ (w k) _).trans (add_le_add ih le_rfl)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range n) a
    ⟨0, Finset.mem_range.2 hn⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = a i₀ := ⟨_, rfl⟩
  rw [← hM] at hmax
  have hM0 : 0 ≤ M := hM ▸ ha0 i₀
  have hdist : ∀ k ≤ n, r x (w k) ≤ n * M := by
    intro k hk
    have h1 : ∑ i ∈ Finset.range k, a i ≤ ∑ _i ∈ Finset.range k, M :=
      Finset.sum_le_sum fun i hi => hmax i (Finset.range_mono hk hi)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact (hsum k).trans (h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hM0))
  have hT : ∀ i j : ℕ, 0 ≤ ((128 * κ) ^ m)⁻¹ * (a i ^ m * a j ^ m) +
      (128 * (n : ℝ) ^ 4 * κ) ^ m *
        (χ (w i) (w (i + 1)) * χ (w j) (w (j + 1))) := fun i j =>
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (ha0 i) _)
      (pow_nonneg (ha0 j) _))) (mul_nonneg (by positivity) (mul_nonneg (hχ0 _ _) (hχ0 _ _)))
  have hB : 0 ≤ ∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico q j,
      (((128 * κ) ^ m)⁻¹ * (a i ^ m * a j ^ m) +
        (128 * (n : ℝ) ^ 4 * κ) ^ m * (χ (w i) (w (i + 1)) * χ (w j) (w (j + 1)))) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hT i j
  have hA : 0 ≤ ((q : ℝ) + 2) ^ m * ∑ i ∈ Finset.range n, a i ^ m :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => pow_nonneg (ha0 i) _)
  have hκm : 0 ≤ κ ^ m := pow_nonneg hκ.le _
  rcases lt_or_ge M (κ / n) with hsmall | hbig
  · -- the largest jump is small
    have h1 : r x (w n) ≤ κ := by
      refine (hdist n le_rfl).trans ?_
      rw [lt_div_iff₀ hn0] at hsmall
      linarith
    have := pow_le_pow_left₀ (hr0 _ _) h1 m
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range n).filter fun i => q ≤ i ∧ M / n < a i :=
    ⟨_, rfl⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hbig
  rcases le_or_gt S.card 1 with h1 | h1
  · -- at most one late jump exceeds `M/n`
    have hpath : r x (w n) ≤ ((q : ℝ) + 2) * M := by
      refine (hsum n).trans ?_
      have hpt : ∀ i ∈ Finset.range n,
          a i ≤ (if i < q then M else 0) + (if i ∈ S then M else 0) + M / n := by
        intro i hi
        have h2 : 0 ≤ M / n := by positivity
        have h3 : a i ≤ M := hmax i hi
        by_cases hiq : i < q
        · rw [ite_eq_left hiq]
          split_ifs <;> linarith
        by_cases hai : M / n < a i
        · have : i ∈ S := by
            rw [hS, Finset.mem_filter]
            exact ⟨hi, not_lt.1 hiq, hai⟩
          rw [ite_eq_right hiq, ite_eq_left this]
          linarith
        · rw [ite_eq_right hiq]
          split_ifs <;> linarith [not_lt.1 hai]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have e1 : ∑ i ∈ Finset.range n, (if i < q then M else 0) ≤ q * M := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hM0
        have : ((Finset.range n).filter (· < q)).card ≤ q :=
          (Finset.card_le_card fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2).trans
            (Finset.card_range q).le
        exact_mod_cast this
      have e2 : ∑ i ∈ Finset.range n, (if i ∈ S then M else 0) ≤ M := by
        have hsub : S ⊆ Finset.range n := hS ▸ Finset.filter_subset _ _
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left hM0 (by exact_mod_cast h1)
      have e3 : ∑ _i ∈ Finset.range n, M / n = M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      linarith
    have h2 : r x (w n) ^ m ≤ ((q : ℝ) + 2) ^ m * ∑ i ∈ Finset.range n, a i ^ m := by
      refine (pow_le_pow_left₀ (hr0 _ _) hpath m).trans ?_
      rw [mul_pow, hM]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => a i ^ m)
        (fun i _ => pow_nonneg (ha0 i) _) hi₀) (by positivity)
    linarith
  -- two late jumps exceed `M/n`
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S, ∃ j ∈ S, i < j := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h1
    rcases lt_or_gt_of_ne huv with h | h
    exacts [⟨u, hu, v, hv, h⟩, ⟨v, hv, u, hu, h⟩]
  rw [hS, Finset.mem_filter, Finset.mem_range] at hi hj
  obtain ⟨hin, hqi, hai⟩ := hi
  obtain ⟨hjn, -, haj⟩ := hj
  have hterm : r x (w n) ^ m ≤ ((128 * κ) ^ m)⁻¹ * (a i ^ m * a j ^ m) +
      (128 * (n : ℝ) ^ 4 * κ) ^ m * (χ (w i) (w (i + 1)) * χ (w j) (w (j + 1))) := by
    rcases le_or_gt (128 * (n : ℝ) ^ 3 * κ) M with hhigh | hmid
    · -- the largest jump is large: two large jumps
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity)
        (mul_nonneg (hχ0 _ _) (hχ0 _ _)))
      rw [← mul_pow (a i), ← inv_pow, ← mul_pow]
      refine pow_le_pow_left₀ (hr0 _ _) ?_ m
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      rw [div_lt_iff₀ hn0] at hai haj
      have h2 : r x (w n) ≤ (n : ℝ) ^ 2 * a i :=
        (hdist n le_rfl).trans (by nlinarith [mul_le_mul_of_nonneg_left hai.le hn0.le])
      have h3 : 128 * (n : ℝ) ^ 2 * κ ≤ a j := by
        refine le_of_mul_le_mul_right ?_ hn0
        have : 128 * (n : ℝ) ^ 2 * κ * n = 128 * (n : ℝ) ^ 3 * κ := by ring
        linarith
      calc r x (w n) * (128 * κ) ≤ (n : ℝ) ^ 2 * a i * (128 * κ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = a i * (128 * (n : ℝ) ^ 2 * κ) := by ring
        _ ≤ a i * a j := mul_le_mul_of_nonneg_left h3 (ha0 i)
    · -- the largest jump is in the middle range: two steps of the restricted transition
      refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg (ha0 i) _) (pow_nonneg (ha0 j) _))) ?_
      have hnM : (n : ℝ) * M ≤ 128 * (n : ℝ) ^ 4 * κ := by
        have := mul_le_mul_of_nonneg_left hmid.le hn0.le
        linarith [show (n : ℝ) * (128 * (n : ℝ) ^ 3 * κ) = 128 * (n : ℝ) ^ 4 * κ by ring]
      have hrad : ∀ k ≤ n, r (w k) x ≤ 128 * (n : ℝ) ^ 4 * κ := fun k hk => by
        rw [hsymm]
        exact (hdist k hk).trans hnM
      have hlen : ∀ k, M / n < a k → κ / (n : ℝ) ^ 2 ≤ a k := fun k hk => by
        refine le_trans ?_ hk.le
        rw [pow_two, ← div_div]
        exact div_le_div_of_nonneg_right hbig hn0.le
      rw [hχ1 (w i) (w (i + 1)) (hrad _ (by omega)) (hrad _ (by omega))
          (by rw [ha]; exact hlen i hai),
        hχ1 (w j) (w (j + 1)) (hrad _ (by omega)) (hrad _ (by omega))
          (by rw [ha]; exact hlen j haj), mul_one, mul_one]
      exact pow_le_pow_left₀ (hr0 _ _) ((hdist n le_rfl).trans hnM) m
  have h3 := hterm.trans ((Finset.single_le_sum (f := fun i =>
      ((128 * κ) ^ m)⁻¹ * (a i ^ m * a j ^ m) +
        (128 * (n : ℝ) ^ 4 * κ) ^ m * (χ (w i) (w (i + 1)) * χ (w j) (w (j + 1))))
      (fun i _ => hT i j) (Finset.mem_Ico.2 ⟨hqi, hij⟩)).trans
    (Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.Ico q j,
      (((128 * κ) ^ m)⁻¹ * (a i ^ m * a j ^ m) +
        (128 * (n : ℝ) ^ 4 * κ) ^ m * (χ (w i) (w (i + 1)) * χ (w j) (w (j + 1)))))
      (fun j _ => Finset.sum_nonneg fun i _ => hT i j) (Finset.mem_range.2 hjn)))
  linarith

/-! ### The norm bounds -/

section Norms

variable {l : ℕ} [NeZero l]

private theorem displacementClaim_norm (c f : Site l → ℝ) :
    fieldNorm 2 c f = Real.sqrt (∑ x, c x * f x ^ 2) := by
  rw [fieldNorm, Real.sqrt_eq_rpow]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs]

private theorem displacementClaim_norm_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {f g : Site l → ℝ} (h : ∀ x, |f x| ≤ |g x|) : fieldNorm 2 c f ≤ fieldNorm 2 c g := by
  rw [displacementClaim_norm, displacementClaim_norm]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (sq_le_sq.2 (h x)) (hc x))

/-- A reversible Markov kernel contracts `L²(c)`, and so do its powers. -/
private theorem displacementClaim_contract {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {P : Matrix (Site l) (Site l) ℝ} (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (hrev : ∀ x z, c x * P x z = c z * P z x) (k : ℕ) (f : Site l → ℝ) :
    fieldNorm 2 c ((P ^ k) *ᵥ f) ≤ fieldNorm 2 c f := by
  have h1 : ∀ g : Site l → ℝ, fieldNorm 2 c (P *ᵥ g) ≤ fieldNorm 2 c g := by
    intro g
    rw [displacementClaim_norm, displacementClaim_norm]
    refine Real.sqrt_le_sqrt ?_
    have hJ : ∀ x, ((P *ᵥ g) x) ^ 2 ≤ ∑ z, P x z * g z ^ 2 := by
      intro x
      have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun z => P x z * g z) (f := fun z => P x z) (g := fun z => P x z * g z ^ 2)
        (fun z _ => hP x z) (fun z _ => mul_nonneg (hP x z) (sq_nonneg _))
        (fun z _ => le_of_eq (by ring))
      rw [hrow, one_mul] at this
      exact this
    calc ∑ x, c x * ((P *ᵥ g) x) ^ 2 ≤ ∑ x, c x * ∑ z, P x z * g z ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hJ x) (hc x)
      _ = ∑ z, c z * g z ^ 2 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          have : ∀ x, c x * (P x z * g z ^ 2) = P z x * (c z * g z ^ 2) := fun x => by
            rw [← mul_assoc, hrev]
            ring
          rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul, hrow, one_mul]
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact (h1 _).trans ih

/-- A kernel below a nonnegative kernel of `L²(c)` norm `τ` has norm at most `τ`. -/
private theorem displacementClaim_dom {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {D T : Matrix (Site l) (Site l) ℝ} (hD : ∀ u v, 0 ≤ D u v) (hDT : ∀ u v, D u v ≤ T u v)
    {τ : ℝ} (hT : FieldOpLe 2 c T τ) (f : Site l → ℝ) :
    fieldNorm 2 c (D *ᵥ f) ≤ τ * fieldNorm 2 c f := by
  have h1 : fieldNorm 2 c (D *ᵥ f) ≤ fieldNorm 2 c (T *ᵥ fun v => |f v|) := by
    refine displacementClaim_norm_mono hc fun u => le_trans ?_ (le_abs_self _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (hD u v)]
    exact mul_le_mul_of_nonneg_right (hDT u v) (abs_nonneg _)
  have h2 : fieldNorm 2 c (fun v => |f v|) = fieldNorm 2 c f := by
    simp only [displacementClaim_norm, sq_abs]
  exact h1.trans (h2 ▸ hT _)

/-- The probability of two steps of the restricted transition `D` after the first `q` steps:
(14.5) [wa:power] for the first `q`, contraction in between. -/
private theorem displacementClaim_pair {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {P D T : Matrix (Site l) (Site l) ℝ} (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (hrev : ∀ x z, c x * P x z = c z * P z x) (hD : ∀ u v, 0 ≤ D u v)
    (hDT : ∀ u v, D u v ≤ T u v) {τ C₀ B : ℝ} (hτ : 0 ≤ τ) (hC₀ : 0 ≤ C₀)
    (hT : FieldOpLe 2 c T τ) {q : ℕ}
    (hq : ∀ (f : Site l → ℝ) x, |((P ^ q) *ᵥ f) x| ≤ C₀ * fieldNorm 2 c f)
    (hB : fieldNorm 2 c (D *ᵥ 1) ≤ B) (i k : ℕ) (hi : q ≤ i) (x : Site l) :
    ((P ^ i) *ᵥ (D *ᵥ ((P ^ k) *ᵥ (D *ᵥ 1)))) x ≤ C₀ * (τ * B) := by
  rw [show P ^ i = P ^ q * P ^ (i - q) by rw [← pow_add]; congr 1; omega, ← mulVec_mulVec]
  refine (le_abs_self _).trans ((hq _ x).trans (mul_le_mul_of_nonneg_left ?_ hC₀))
  refine (displacementClaim_contract hc hP hrow hrev _ _).trans ?_
  refine (displacementClaim_dom hc hD hDT hT _).trans (mul_le_mul_of_nonneg_left ?_ hτ)
  exact (displacementClaim_contract hc hP hrow hrev _ _).trans hB

end Norms

/-! ### The torus distance -/

private theorem displacementClaim_min_sub {l : ℕ} [NeZero l] (u w : ZMod l) :
    min (u - w).val (w - u).val ≤ u.val + w.val := by
  rcases le_total w.val u.val with h | h
  · rw [ZMod.val_sub h]
    exact (min_le_left _ _).trans (by omega)
  · rw [ZMod.val_sub h]
    exact (min_le_right _ _).trans (by omega)

private theorem displacementClaim_cyc_triangle {l : ℕ} [NeZero l] (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  unfold cyclicDist
  have e1 : x - z = (x - y) + (y - z) := by ring
  have e2 : z - x = (y - x) + (z - y) := by ring
  have e3 : x - z = (x - y) - (z - y) := by ring
  have e4 : z - x = (z - y) - (x - y) := by ring
  have e5 : x - z = (y - z) - (y - x) := by ring
  have e6 : z - x = (y - x) - (y - z) := by ring
  rcases min_cases (x - y).val (y - x).val with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
  rcases min_cases (y - z).val (z - y).val with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2]
  · exact (min_le_left _ _).trans (e1 ▸ ZMod.val_add_le _ _)
  · have := displacementClaim_min_sub (x - y) (z - y)
    rwa [← e3, ← e4] at this
  · have := displacementClaim_min_sub (y - x) (y - z)
    rwa [← e6, ← e5, min_comm] at this
  · exact (min_le_right _ _).trans (e2 ▸ ZMod.val_add_le _ _)

/-- The scaled distance `r = ρ/R` is a pseudometric for `R > 0`. -/
private theorem displacementClaim_rDist {l : ℕ} [NeZero l] (d : RespData l) {R : ℝ} (hR : 0 < R) :
    (∀ u v, 0 ≤ rDist d R u v) ∧ (∀ u, rDist d R u u = 0) ∧
      (∀ u v, rDist d R u v = rDist d R v u) ∧
      ∀ u v z, rDist d R u z ≤ rDist d R u v + rDist d R v z := by
  have hcomm : ∀ a b : ZMod l, cyclicDist a b = cyclicDist b a := fun a b => by
    rw [cyclicDist, cyclicDist, min_comm]
  refine ⟨fun u v => ?_, fun u => ?_, fun u v => ?_, fun u v z => ?_⟩
  · unfold rDist RespData.rho
    positivity
  · have : torusDist u u = 0 := by simp [torusDist, cyclicDist]
    simp [rDist, RespData.rho, this]
  · have : torusDist u v = torusDist v u := by
      rw [torusDist, torusDist, hcomm u.1, hcomm u.2]
    simp only [rDist, RespData.rho, this]
  · have h : torusDist u z ≤ torusDist u v + torusDist v z := by
      have h1 := displacementClaim_cyc_triangle u.1 v.1 z.1
      have h2 := displacementClaim_cyc_triangle u.2 v.2 z.2
      simp only [torusDist]
      omega
    have h' : (torusDist u z : ℝ) ≤ torusDist u v + torusDist v z := by exact_mod_cast h
    unfold rDist RespData.rho
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h' (Real.sqrt_nonneg _)) hR.le

/-! ### The claim -/

/-- The claim of §14.4 of Proposition 8 [wa:prop]: for `C_P`, `A_b`, the cutoff energy `K_e` and
the tail constant `C_t` there are `n₀`, then `K₀ ≥ 1` and `η₀ > 0`, such that a reversible Markov
kernel `𝒫` with (14.5) [wa:power] at the power `q = ⌈3.2·10¹⁵A_b⌉` and constant `2C_P + 1`, the
tail bound at `Δ = η₀`, the cutoff energies in units `ℓ_sR`, `R ≥ 1`, and
`sup_x V₁(x) ≤ K₀` satisfies `V_{n₀}(x) ≤ n₀²K₀/32`, where `V_j(x) = ∑_z (𝒫^j)_xz r_xz^{400}`. -/
theorem displacementClaim_claim (CP Ab Ke Ct : ℝ) (hCP : 0 < CP) (hAb : 1 ≤ Ab) (hKe : 0 < Ke)
    (hCt : 0 < Ct) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ K₀ η₀ : ℝ, 1 ≤ K₀ ∧ 0 < η₀ ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (R : ℝ), 0 < d.h → 1 ≤ R →
    (∀ x, 0 < d.mass x) → (∀ x z, 0 ≤ d.P x z) → (∀ x, ∑ z, d.P x z = 1) →
    (∀ x z, d.mass x * d.P x z = d.mass z * d.P z x) →
    (∀ (f : Site l → ℝ) (x : Site l), |((pKer d ^ ⌈(3.2e15 : ℝ) * Ab⌉₊) *ᵥ f) x| ≤
      (2 * CP + 1) * fieldNorm 2 d.mass f) →
    (∀ U : ℝ, 1 ≤ U →
      FieldOpLe 2 d.mass (displacementFree_tail d U) (Ct * (U ^ (-(2 : ℝ)) + η₀))) →
    (∀ (o : Site l) (b : ℝ), 1 ≤ b → pEnergy d (cutoff (R / Real.sqrt d.h) b o) ≤ Ke) →
    (∀ x, ∑ z, d.P x z * rDist d R x z ^ (400 : ℕ) ≤ K₀) →
    ∀ x, ∑ z, (pKer d ^ n₀) x z * rDist d R x z ^ (400 : ℕ) ≤ 1 / 32 * ((n₀ : ℝ) ^ 2 * K₀) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈(3.2e15 : ℝ) * Ab⌉₊ := ⟨_, rfl⟩
  rw [← hq]
  -- `n₀` depends on `q` only: `n₀ = 128 (q + 2)^400`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (q : ℝ) + 2 := ⟨_, rfl⟩
  obtain ⟨n, hn128, hnq⟩ : ∃ n : ℕ, 128 ≤ n ∧ s ^ (400 : ℕ) = n / 128 := by
    refine ⟨128 * (q + 2) ^ 400, Nat.le_mul_of_pos_right 128 (pow_pos (Nat.succ_pos _) _), ?_⟩
    rw [hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (128 : ℝ) ≠ 0)]
  have hn1 : 1 ≤ n := le_trans (by omega) hn128
  have hnR : (128 : ℝ) ≤ n := by exact_mod_cast hn128
  have hn0 : (0 : ℝ) < n := by linarith
  -- then the covering constant, and `K₀ = κ^400`, `η₀`
  obtain ⟨Cn, hCn, hlong⟩ := warm_longTransitions (8 * n ^ 3) Ke
    (Nat.mul_pos (by omega) (pow_pos (by omega) 3))
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = (128 * (n : ℝ) ^ 4) ^ (400 : ℕ) * (2 * CP + 1) * Real.sqrt Cn * Ct := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    have := Real.sqrt_pos.2 hCn
    rw [hA]
    positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = max (10 * (n : ℝ) ^ 2) (256 * A * (n : ℝ) ^ 4) := ⟨_, rfl⟩
  have hκ1 : 10 * (n : ℝ) ^ 2 ≤ κ := hκ ▸ le_max_left _ _
  have hκ2 : 256 * A * (n : ℝ) ^ 4 ≤ κ := hκ ▸ le_max_right _ _
  have hκ3 : 1 ≤ κ := by nlinarith
  have hκ0 : 0 < κ := by linarith
  refine ⟨n, hn1, κ ^ (400 : ℕ), 1 / (256 * A), one_le_pow₀ hκ3, by positivity, ?_⟩
  intro l _ d R hh hR hm hP0 hrow hrev h145 htail hen hV1 x
  have hR0 : 0 < R := by linarith
  obtain ⟨hr0, hrr, hsymm, htri⟩ := displacementClaim_rDist d hR0
  have hP : ∀ u v, 0 ≤ pKer d u v := fun u v => hP0 u v
  have hrow' : ∀ u, ∑ v, pKer d u v = 1 := hrow
  have hc : ∀ u, 0 ≤ d.mass u := fun u => (hm u).le
  have har : 0 < R / Real.sqrt d.h := div_pos hR0 (Real.sqrt_pos.2 hh)
  have hdist : ∀ u v, (torusDist u v : ℝ) / (R / Real.sqrt d.h) = rDist d R u v := fun u v => by
    rw [rDist, RespData.rho, div_div_eq_mul_div]
  -- the restricted transition `D'` in the ball at `x`
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Site l) (Site l) ℝ, D = of fun u v =>
      restrictedP d (R / Real.sqrt d.h) (8 * n * κ) (8 * n ^ 3) x u v := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Site l → Site l → ℝ, χ = fun u v =>
      if rDist d R u x ≤ 128 * (n : ℝ) ^ 4 * κ ∧ rDist d R v x ≤ 128 * (n : ℝ) ^ 4 * κ ∧
        κ / (n : ℝ) ^ 2 ≤ rDist d R u v then 1 else 0 := ⟨_, rfl⟩
  have hrad : 2 * ((8 * n ^ 3 : ℕ) : ℝ) * (8 * n * κ) = 128 * (n : ℝ) ^ 4 * κ := by
    push_cast
    ring
  have hlen : (8 * n * κ) / ((8 * n ^ 3 : ℕ) : ℝ) = κ / (n : ℝ) ^ 2 := by
    push_cast
    field_simp
  have hDχ : (of fun u v => pKer d u v * χ u v) = D := by
    ext u v
    rw [hD]
    simp only [of_apply, restrictedP, hdist, hrad, hlen, hχ, pKer, mul_ite, mul_one, mul_zero]
  have hD0 : ∀ u v, 0 ≤ D u v := fun u v => by
    rw [hD]
    simp only [of_apply, restrictedP]
    split_ifs
    exacts [hP0 u v, le_rfl]
  -- it lies below the tail restriction at `U = κ/n²`
  have hU : 1 ≤ κ / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hDT : ∀ u v, D u v ≤ displacementFree_tail d (κ / (n : ℝ) ^ 2) u v := fun u v => by
    rw [hD]
    simp only [of_apply, restrictedP, hdist, hlen, displacementFree_tail]
    split_ifs with h h'
    · exact le_rfl
    · have h1 : rDist d R u v ≤ d.rho u v := by
        refine div_le_self ?_ hR
        unfold RespData.rho
        positivity
      exact absurd (h.2.2.trans h1) h'
    exacts [hP0 u v, le_rfl]
  have hτ : (κ / (n : ℝ) ^ 2) ^ (-(2 : ℝ)) = (n : ℝ) ^ 4 / κ ^ 2 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    field_simp
  have hT := htail _ hU
  rw [hτ] at hT
  have hD1 : fieldNorm 2 d.mass (D *ᵥ 1) ≤ Real.sqrt Cn := by
    have h := (hlong l d (R / Real.sqrt d.h) (8 * n * κ) x har (by
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hκ1 (by positivity : (0 : ℝ) ≤ 8 * n)
      linarith [show 8 * (n : ℝ) * (10 * (n : ℝ) ^ 2) = 10 * (8 * (n : ℝ) ^ 3) by ring])
      hm hP0 hrow hrev hen).2
    rw [displacementClaim_norm]
    refine Real.sqrt_le_sqrt (le_of_eq_of_le (Finset.sum_congr rfl fun u _ => ?_) h)
    rw [hD]
    simp [mulVec, dotProduct]
  -- one step of each kind
  have hV : ∀ u, ((of fun a b => pKer d a b * rDist d R a b ^ (400 : ℕ)) *ᵥ 1) u ≤
      κ ^ (400 : ℕ) := fun u => by
    rw [displacementClaim_kerApply]
    simp only [Pi.one_apply, mul_one]
    exact hV1 u
  have E1 : ∀ i ∈ Finset.range n, displacementClaim_exp (pKer d) n x
      (fun w => rDist d R (w i) (w (i + 1)) ^ (400 : ℕ)) ≤ κ ^ (400 : ℕ) := fun i hi => by
    rw [displacementClaim_one hrow' (fun a b => rDist d R a b ^ (400 : ℕ)) i n x
      (Finset.mem_range.1 hi)]
    exact displacementClaim_pow_le hP hrow' hV _ _
  have E2 : ∀ j ∈ Finset.range n, ∀ i ∈ Finset.Ico q j, displacementClaim_exp (pKer d) n x
      (fun w => ((128 * κ) ^ (400 : ℕ))⁻¹ * (rDist d R (w i) (w (i + 1)) ^ (400 : ℕ) *
          rDist d R (w j) (w (j + 1)) ^ (400 : ℕ)) +
        (128 * (n : ℝ) ^ 4 * κ) ^ (400 : ℕ) * (χ (w i) (w (i + 1)) * χ (w j) (w (j + 1)))) ≤
      ((128 * κ) ^ (400 : ℕ))⁻¹ * (κ ^ (400 : ℕ) * κ ^ (400 : ℕ)) +
        (128 * (n : ℝ) ^ 4 * κ) ^ (400 : ℕ) *
          ((2 * CP + 1) * (Ct * ((n : ℝ) ^ 4 / κ ^ 2 + 1 / (256 * A)) * Real.sqrt Cn)) := by
    intro j hj i hi
    obtain ⟨hqi, hij⟩ := Finset.mem_Ico.1 hi
    have hjn := Finset.mem_range.1 hj
    rw [displacementClaim_add, displacementClaim_smul, displacementClaim_smul,
      displacementClaim_two hrow' (fun a b => rDist d R a b ^ (400 : ℕ))
        (fun a b => rDist d R a b ^ (400 : ℕ)) i j n x hij hjn,
      displacementClaim_two hrow' χ χ i j n x hij hjn, hDχ]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · refine displacementClaim_pow_le hP hrow' (fun u => ?_) _ _
      have hK : ∀ a b, 0 ≤ (of fun a b => pKer d a b * rDist d R a b ^ (400 : ℕ)) a b :=
        fun a b => mul_nonneg (hP a b) (pow_nonneg (hr0 a b) _)
      refine (displacementClaim_mulVec_le hK (g := κ ^ (400 : ℕ) • (1 : Site l → ℝ))
        (fun v => ?_) u).trans ?_
      · rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        exact displacementClaim_pow_le hP hrow' hV _ _
      · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hV u) (by positivity)
    · exact displacementClaim_pair hc hP hrow' hrev hD0 hDT (by positivity) (by positivity) hT
        (hq ▸ h145) hD1 i _ hqi x
  -- the sum of the contributions
  have hpath := fun w (hw : w 0 = x) => displacementClaim_path (rDist d R) χ hr0 hrr hsymm htri x
    w hw n q 400 κ hn1 hκ0 (fun u v => by rw [hχ]; dsimp only; split_ifs <;> norm_num)
    (fun u v h1 h2 h3 => by rw [hχ]; exact ite_eq_left ⟨h1, h2, h3⟩)
  have hend : ∑ z, (pKer d ^ n) x z * rDist d R x z ^ (400 : ℕ) =
      displacementClaim_exp (pKer d) n x (fun w => rDist d R x (w n) ^ (400 : ℕ)) :=
    (displacementClaim_end (pKer d) (fun z => rDist d R x z ^ (400 : ℕ)) n x).symm
  rw [hend]
  refine (displacementClaim_mono hP n x _ _ hpath).trans ?_
  rw [← hs]
  rw [displacementClaim_add, displacementClaim_add, displacementClaim_smul,
    displacementClaim_sum, displacementClaim_const hrow', displacementClaim_sum]
  simp only [displacementClaim_sum]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B =
      ((128 * κ) ^ (400 : ℕ))⁻¹ * (κ ^ (400 : ℕ) * κ ^ (400 : ℕ)) +
        (128 * (n : ℝ) ^ 4 * κ) ^ (400 : ℕ) *
          ((2 * CP + 1) * (Ct * ((n : ℝ) ^ 4 / κ ^ 2 + 1 / (256 * A)) * Real.sqrt Cn)) :=
    ⟨_, rfl⟩
  rw [← hB] at E2
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have S1 := Finset.sum_le_sum E1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at S1
  have S2 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range n) =>
    (Finset.sum_le_sum (E2 j hj)).trans (show ∑ _i ∈ Finset.Ico q j, B ≤ (n : ℝ) * B by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.sub_le j q).trans (Finset.mem_range.1 hj).le) hB0)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at S2
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left S1 (by positivity)) le_rfl) S2).trans
    ?_
  -- the arithmetic
  have hK0 : 0 < κ ^ (400 : ℕ) := pow_pos hκ0 _
  have h128 : ((128 : ℝ) ^ (400 : ℕ))⁻¹ ≤ 1 / 128 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  have hBle : B ≤ κ ^ (400 : ℕ) * (1 / 128 + 1 / 128) := by
    have e1 : ((128 * κ) ^ (400 : ℕ))⁻¹ * (κ ^ (400 : ℕ) * κ ^ (400 : ℕ)) =
        κ ^ (400 : ℕ) * ((128 : ℝ) ^ (400 : ℕ))⁻¹ := by
      rw [mul_pow, mul_inv, mul_assoc, inv_mul_cancel_left₀ hK0.ne', mul_comm]
    have e2 : (128 * (n : ℝ) ^ 4 * κ) ^ (400 : ℕ) *
          ((2 * CP + 1) * (Ct * ((n : ℝ) ^ 4 / κ ^ 2 + 1 / (256 * A)) * Real.sqrt Cn)) =
        κ ^ (400 : ℕ) * (A * (n : ℝ) ^ 4 / κ ^ 2 + 1 / 256) := by
      have e3 : A * ((n : ℝ) ^ 4 / κ ^ 2 + 1 / (256 * A)) =
          A * (n : ℝ) ^ 4 / κ ^ 2 + 1 / 256 := by
        rw [mul_add, ← mul_div_assoc, mul_one_div, mul_comm (256 : ℝ) A, ← div_div,
          div_self hA0.ne']
      rw [← e3, mul_pow, hA]
      generalize (128 * (n : ℝ) ^ 4) ^ (400 : ℕ) = Z
      ring
    have e4 : A * (n : ℝ) ^ 4 / κ ^ 2 ≤ 1 / 256 := by
      rw [div_le_iff₀ (by positivity)]
      have : κ ≤ κ ^ 2 := le_self_pow₀ hκ3 (by norm_num)
      linarith
    rw [hB, e1, e2, mul_add (κ ^ (400 : ℕ)) (1 / 128 : ℝ) (1 / 128)]
    refine add_le_add (mul_le_mul_of_nonneg_left h128 hK0.le)
      (mul_le_mul_of_nonneg_left ?_ hK0.le)
    linarith
  have h1 : s ^ (400 : ℕ) * ((n : ℝ) * κ ^ (400 : ℕ)) = (n : ℝ) ^ 2 * κ ^ (400 : ℕ) / 128 := by
    rw [hnq]
    ring
  have h2 : κ ^ (400 : ℕ) ≤ (n : ℝ) ^ 2 * κ ^ (400 : ℕ) / 128 := by
    have : (128 : ℝ) ≤ (n : ℝ) ^ 2 := le_trans hnR (le_self_pow₀ (by linarith) (by norm_num))
    have := mul_le_mul_of_nonneg_right this hK0.le
    linarith
  have h3 : (n : ℝ) * ((n : ℝ) * B) ≤ (n : ℝ) ^ 2 * κ ^ (400 : ℕ) / 64 := by
    have := mul_le_mul_of_nonneg_left hBle (sq_nonneg (n : ℝ))
    linarith
  linarith

end Anderson2D.Stage
