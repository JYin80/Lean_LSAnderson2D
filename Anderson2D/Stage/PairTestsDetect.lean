module

public import Anderson2D.Stage.PairTestsDrift

/-!
# Detection of a first contact in the pair tests

The detection step (14.20) [wa:detect] of §14.9. At a time where one of the two bounds of (14.18)
[wa:pair] fails, the matrix `D_sC_sD_s − C_u − ∫DC𝒱CD` in the frozen coordinates of the start `u`
of the window is large on two test vectors. On pairs of rectangles the test vectors are supported in
the pair and the constant is numerical. Globally their supports lie in two blocks of mass at most
`9A_u²/4` and their nonzero densities are at least `ε₀A_u³`. All supports belong to one polynomial
list of rectangles.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Test vectors for the mixed norm -/

section Duality

variable {c : Site l → ℝ}

/-- `‖x‖_{p,c} > 0` for `x ≠ 0`. -/
theorem pair_w_pos {p : ℝ} (hc : ∀ a, 0 < c a) {x : Site l → ℂ} (hx : x ≠ 0) :
    0 < wNorm p c x := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  refine Real.rpow_pos_of_pos (Finset.sum_pos' (fun z _ => mul_nonneg
    (Real.rpow_nonneg (hc z).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    ⟨a, Finset.mem_univ a, ?_⟩) _
  exact mul_pos (Real.rpow_pos_of_pos (hc a) _) (Real.rpow_pos_of_pos (norm_pos_iff.2 ha) _)

/-- `‖0‖_{p,c} = 0` for `p > 0`. -/
theorem pair_w_zero {p : ℝ} (hp : 0 < p) (c : Site l → ℝ) : wNorm p c (0 : Site l → ℂ) = 0 := by
  unfold wNorm
  have : ∀ a, c a ^ (1 - p / 2) * ‖(0 : Site l → ℂ) a‖ ^ p = 0 := fun a => by
    simp [Real.zero_rpow hp.ne']
  simp only [this, Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_pos.2 hp).ne'

/-- Duality for the mixed norm: if `‖Y‖_{4/3,c→4,c} ≤ t` fails, then `|yᵀYx| > t` for some `x, y`
in the unit ball of `‖·‖_{4/3,c}`. -/
theorem pair_not_mix (hc : ∀ a, 0 < c a) {Y : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ¬ MixLe c Y t) :
    ∃ x y : Site l → ℂ, wNorm (4 / 3) c x ≤ 1 ∧ wNorm (4 / 3) c y ≤ 1 ∧ t < ‖y ⬝ᵥ (Y *ᵥ x)‖ := by
  have h43 : (0 : ℝ) < 4 / 3 := by norm_num
  have unit : ∀ x : Site l → ℂ, 0 < wNorm (4 / 3) c x →
      wNorm (4 / 3) c (((wNorm (4 / 3) c x)⁻¹ : ℂ) • x) = 1 := fun x hx => by
    rw [pair_w_smul h43 hc, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hx.le), inv_mul_cancel₀ hx.ne']
  unfold MixLe at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mulVec_zero, pair_w_zero h43, pair_w_zero (p := 4) (by norm_num)] at hx
    simp at hx
  have hN := pair_w_pos (p := 4 / 3) hc hx0
  set N := wNorm (4 / 3) c x with hNdef
  set x' : Site l → ℂ := ((N⁻¹ : ℂ)) • x with hx'
  have hYx : t < wNorm 4 c (Y *ᵥ x') := by
    rw [hx', mulVec_smul, pair_w_smul (by norm_num) hc, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hN.le), inv_mul_eq_div, lt_div_iff₀ hN]
    exact hx
  have hd : ¬ ∀ y : Site l → ℂ, ‖∑ a, y a * (Y *ᵥ x') a‖ ≤ t * wNorm (4 / 3) c y :=
    fun hh => absurd (pair_dual_four hc _ ht hh) (not_le.2 hYx)
  push Not at hd
  obtain ⟨y, hy⟩ := hd
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [pair_w_zero h43] at hy
    simp at hy
  have hM := pair_w_pos (p := 4 / 3) hc hy0
  refine ⟨x', ((wNorm (4 / 3) c y)⁻¹ : ℂ) • y, (unit x hN).le, (unit y hM).le, ?_⟩
  rw [smul_dotProduct, smul_eq_mul, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hM.le), inv_mul_eq_div, lt_div_iff₀ hM]
  exact hy

/-- The restriction moves to the other side of the pairing. -/
theorem pair_restr_dot (J : Finset (Site l)) (y v : Site l → ℂ) :
    y ⬝ᵥ (restr J *ᵥ v) = (restr J *ᵥ y) ⬝ᵥ v := by
  simp only [dotProduct, pair_restr_apply]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- Duality on a pair of sets: the test vectors are supported in `I` and `J`. -/
theorem pair_not_mix_restr (hc : ∀ a, 0 < c a) {Y : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (ht : 0 ≤ t) {I J : Finset (Site l)} (h : ¬ MixLe c (restr J * Y * restr I) t) :
    ∃ x y : Site l → ℂ, (∀ z, z ∉ I → x z = 0) ∧ (∀ z, z ∉ J → y z = 0) ∧
      wNorm (4 / 3) c x ≤ 1 ∧ wNorm (4 / 3) c y ≤ 1 ∧ t < ‖y ⬝ᵥ (Y *ᵥ x)‖ := by
  obtain ⟨x, y, hx, hy, hxy⟩ := pair_not_mix hc ht h
  refine ⟨restr I *ᵥ x, restr J *ᵥ y, fun z hz => ?_, fun z hz => ?_,
    (pair_restr_le (by norm_num) hc I x).trans hx, (pair_restr_le (by norm_num) hc J y).trans hy,
    ?_⟩
  · rw [pair_restr_apply, ite_eq_right hz]
  · rw [pair_restr_apply, ite_eq_right hz]
  · rwa [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, pair_restr_dot] at hxy

/-- The pairing against the mixed norm: `|yᵀYx| ≤ t` on the unit balls when `‖Y‖_mix ≤ t`. -/
theorem pair_dot_le (hc : ∀ a, 0 < c a) (y v : Site l → ℂ) :
    ‖y ⬝ᵥ v‖ ≤ wNorm (4 / 3) c y * wNorm 4 c v := by
  refine (norm_sum_le _ _).trans ?_
  have h := pair_holder hc v y
  calc ∑ a, ‖y a * v a‖ = ∑ a, ‖v a‖ * ‖y a‖ :=
        Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_comm]
    _ ≤ _ := h.trans_eq (mul_comm _ _)

/-- Test vectors for a matrix `Y` in the mass `c`, as in (14.20) [wa:detect]: `x` is supported in
`I`, `y` in `J`, both lie in the unit ball of `‖·‖_{4/3,c}`, their nonzero densities `|x_z|/√c_z`,
`|y_z|/√c_z` are at least `λ`, and `|yᵀYx| ≥ v`. -/
def Pair_Wit (c : Site l → ℝ) (Y : Matrix (Site l) (Site l) ℂ) (I J : Finset (Site l))
    (lam v : ℝ) : Prop :=
  ∃ x y : Site l → ℂ, (∀ z, z ∉ I → x z = 0) ∧ (∀ z, z ∉ J → y z = 0) ∧
    wNorm (4 / 3) c x ≤ 1 ∧ wNorm (4 / 3) c y ≤ 1 ∧
    (∀ z, x z ≠ 0 → lam * Real.sqrt (c z) ≤ ‖x z‖) ∧
    (∀ z, y z ≠ 0 → lam * Real.sqrt (c z) ≤ ‖y z‖) ∧ v ≤ ‖y ⬝ᵥ (Y *ᵥ x)‖

/-- A perturbation of mixed norm at most `t` costs `t` in the detected value. -/
theorem Pair_Wit.pair_perturb (hc : ∀ a, 0 < c a) {Y E : Matrix (Site l) (Site l) ℂ}
    {I J : Finset (Site l)} {lam v t : ℝ} (ht : 0 ≤ t) (h : Pair_Wit c Y I J lam v)
    (hE : MixLe c E t) : Pair_Wit c (Y - E) I J lam (v - t) := by
  obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨x, y, h1, h2, h3, h4, h5, h6, ?_⟩
  have e1 : ‖y ⬝ᵥ (E *ᵥ x)‖ ≤ t := by
    refine (pair_dot_le hc y _).trans ?_
    have hx := pair_w_nonneg (4 / 3) hc x
    have hy := pair_w_nonneg (4 / 3) hc y
    have := hE x
    have h0 := pair_w_nonneg 4 hc (E *ᵥ x)
    nlinarith
  rw [sub_mulVec, dotProduct_sub]
  have := norm_sub_norm_le (y ⬝ᵥ (Y *ᵥ x)) (y ⬝ᵥ (E *ᵥ x))
  linarith

/-- The deletion of the low densities, §14.9: a vector in the unit ball of `‖·‖_{4/3,c}` is the sum
of its part with densities at least `g³` and a part of `ℓ²` norm at most `g`. -/
theorem pair_thin (hc : ∀ a, 0 < c a) {x : Site l → ℂ} (hx : wNorm (4 / 3) c x ≤ 1) {g : ℝ}
    (hg : 0 ≤ g) :
    ∃ xh xl : Site l → ℂ, x = xh + xl ∧ (∀ z, x z = 0 → xh z = 0) ∧
      (∀ z, xh z ≠ 0 → g ^ 3 * Real.sqrt (c z) ≤ ‖xh z‖) ∧ wNorm (4 / 3) c xh ≤ 1 ∧
      wNorm 2 c xl ≤ g := by
  classical
  set xh : Site l → ℂ := fun z => if g ^ 3 * Real.sqrt (c z) ≤ ‖x z‖ then x z else 0 with hxh
  set xl : Site l → ℂ := fun z => if g ^ 3 * Real.sqrt (c z) ≤ ‖x z‖ then 0 else x z with hxl
  refine ⟨xh, xl, ?_, fun z hz => ?_, fun z hz => ?_, ?_, ?_⟩
  · funext z
    simp only [hxh, hxl, Pi.add_apply]
    split_ifs <;> simp
  · simp [hxh, hz]
  · by_cases h : g ^ 3 * Real.sqrt (c z) ≤ ‖x z‖
    · simp [hxh, h]
    · simp [hxh, h] at hz
  · refine (pair_w_mono (by norm_num) hc fun z => ?_).trans hx
    simp only [hxh]
    split_ifs <;> simp
  · refine le_of_pow_le_pow_left₀ two_ne_zero hg ?_
    rw [pair_w_two_sq]
    have hS : ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) ≤ 1 := by
      have h0 : 0 ≤ ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)
      by_contra hcon
      have := Real.one_lt_rpow (not_le.1 hcon) (by norm_num : (0 : ℝ) < 1 / (4 / 3))
      exact absurd hx (not_le.2 this)
    calc ∑ a, ‖xl a‖ ^ 2 ≤ ∑ a, g ^ 2 *
          (c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hR : 0 ≤ g ^ 2 * (c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ)) :=
            mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (hc a).le _)
              (Real.rpow_nonneg (norm_nonneg _) _))
          by_cases h : g ^ 3 * Real.sqrt (c a) ≤ ‖x a‖
          · simpa [hxl, h] using hR
          · have e : xl a = x a := by simp [hxl, h]
            rw [e]
            have h1 := (not_le.1 h).le
            have hn := norm_nonneg (x a)
            have e1 : ‖x a‖ ^ 2 = ‖x a‖ ^ (2 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := by
              rw [← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), ← Real.rpow_natCast]
              norm_num
            have e2 : (g ^ 3 * Real.sqrt (c a)) ^ (2 / 3 : ℝ) =
                g ^ 2 * c a ^ (1 - (4 / 3 : ℝ) / 2) := by
              rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), ← Real.rpow_natCast,
                ← Real.rpow_mul hg, Real.sqrt_eq_rpow, ← Real.rpow_mul (hc a).le]
              norm_num
            rw [e1, ← mul_assoc, ← e2]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn h1 (by norm_num))
              (Real.rpow_nonneg hn _)
      _ = g ^ 2 * ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ g ^ 2 := mul_le_of_le_one_right (by positivity) hS

end Duality

/-! ### The mixed norm over a partition -/

section Schur

variable {c : Site l → ℝ}

/-- `‖·‖_{p,c}^p` is additive over the cells. -/
theorem pair_w_cells {κ : Type*} [DecidableEq κ] {p : ℝ} (hp : 0 < p) (hc : ∀ a, 0 < c a)
    (cell : Site l → κ) (x : Site l → ℂ) :
    wNorm p c x ^ p =
      ∑ i ∈ Finset.univ.image cell, wNorm p c (restr (pair_cell cell i) *ᵥ x) ^ p := by
  have e : ∀ z : Site l → ℂ, wNorm p c z ^ p = ∑ a, c a ^ (1 - p / 2) * ‖z a‖ ^ p := fun z => by
    unfold wNorm
    rw [← Real.rpow_mul (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)), one_div_mul_cancel hp.ne', Real.rpow_one]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ i, c a ^ (1 - p / 2) * ‖(restr (pair_cell cell i) *ᵥ x) a‖ ^ p =
      if cell a = i then c a ^ (1 - p / 2) * ‖x a‖ ^ p else 0 := fun i => by
    rw [pair_restr_apply]
    simp only [pair_mem_cell]
    split_ifs
    · rfl
    · simp [Real.zero_rpow hp.ne']
  simp only [h1]
  rw [Finset.sum_ite_eq]
  simp

/-- The Schur test for the mixed norm over a partition, §14.9: if the block from the cell `i` to the
cell `j` has mixed norm at most `n_ji`, and the rows and the columns of `n` have sums at most `S`,
then the matrix has mixed norm at most `S`. -/
theorem pair_mix_schur {κ : Type*} [DecidableEq κ] (hc : ∀ a, 0 < c a) (cell : Site l → κ)
    {X : Matrix (Site l) (Site l) ℂ} {n : κ → κ → ℝ} {S : ℝ} (hS : 0 ≤ S) (hn : ∀ j i, 0 ≤ n j i)
    (h : ∀ i ∈ Finset.univ.image cell, ∀ j ∈ Finset.univ.image cell,
      MixLe c (restr (pair_cell cell j) * X * restr (pair_cell cell i)) (n j i))
    (hr : ∀ j ∈ Finset.univ.image cell, ∑ i ∈ Finset.univ.image cell, n j i ≤ S)
    (hl : ∀ i ∈ Finset.univ.image cell, ∑ j ∈ Finset.univ.image cell, n j i ≤ S) :
    MixLe c X S := by
  intro x
  set T := Finset.univ.image cell with hT
  set a : κ → ℝ := fun i => wNorm (4 / 3) c (restr (pair_cell cell i) *ᵥ x) with ha
  set v : κ → ℝ := fun j => wNorm 4 c (restr (pair_cell cell j) *ᵥ (X *ᵥ x)) with hv
  have ha0 : ∀ i, 0 ≤ a i := fun i => pair_w_nonneg _ hc _
  have hv0 : ∀ j, 0 ≤ v j := fun j => pair_w_nonneg _ hc _
  set N := wNorm (4 / 3) c x with hN
  have hN0 : 0 ≤ N := pair_w_nonneg _ hc _
  have haN : ∀ i, a i ≤ N := fun i => pair_restr_le (by norm_num) hc _ x
  have hva : ∀ j ∈ T, v j ≤ ∑ i ∈ T, n j i * a i := by
    intro j hj
    have e : restr (pair_cell cell j) *ᵥ (X *ᵥ x) = ∑ i ∈ T,
        (restr (pair_cell cell j) * X * restr (pair_cell cell i)) *ᵥ
          (restr (pair_cell cell i) *ᵥ x) := by
      conv_lhs => rw [← pair_cell_decomp cell x]
      rw [mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, pair_restr_idem]
    simp only [hv]
    rw [e]
    exact (pair_w_sum (by norm_num) hc T _).trans (Finset.sum_le_sum fun i hi => h i hi j hj _)
  have ha2 : ∑ i ∈ T, a i ^ 2 ≤ N ^ 2 := by
    have e1 : ∑ i ∈ T, a i ^ (4 / 3 : ℝ) = N ^ (4 / 3 : ℝ) :=
      (pair_w_cells (by norm_num) hc cell x).symm
    have e2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 = t ^ (4 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := fun t ht => by
      rw [← Real.rpow_add_of_nonneg ht (by norm_num) (by norm_num), ← Real.rpow_natCast]
      norm_num
    calc ∑ i ∈ T, a i ^ 2 ≤ ∑ i ∈ T, a i ^ (4 / 3 : ℝ) * N ^ (2 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [e2 _ (ha0 i)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha0 i) (haN i) (by norm_num))
            (Real.rpow_nonneg (ha0 i) _)
      _ = N ^ 2 := by rw [← Finset.sum_mul, e1, e2 N hN0]
  have hv2 : ∑ j ∈ T, v j ^ 2 ≤ S ^ 2 * N ^ 2 := by
    calc ∑ j ∈ T, v j ^ 2 ≤ ∑ j ∈ T, S * ∑ i ∈ T, n j i * a i ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine (pow_le_pow_left₀ (hv0 j) (hva j hj) 2).trans ?_
          refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun i _ => hn j i)
            (fun i _ => mul_nonneg (hn j i) (sq_nonneg (a i)))
            (fun i _ => le_of_eq (by ring))).trans ?_
          exact mul_le_mul_of_nonneg_right (hr j hj)
            (Finset.sum_nonneg fun i _ => mul_nonneg (hn j i) (sq_nonneg _))
      _ = S * ∑ i ∈ T, (∑ j ∈ T, n j i) * a i ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ S * ∑ i ∈ T, S * a i ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hS
          exact mul_le_mul_of_nonneg_right (hl i hi) (sq_nonneg _)
      _ = S ^ 2 * ∑ i ∈ T, a i ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha2 (sq_nonneg S)
  have hv4 : wNorm 4 c (X *ᵥ x) ^ 4 = ∑ j ∈ T, v j ^ 4 := by
    have := pair_w_cells (p := 4) (by norm_num) hc cell (X *ᵥ x)
    have e : ∀ t : ℝ, t ^ (4 : ℝ) = t ^ 4 := fun t => by exact_mod_cast Real.rpow_natCast t 4
    simpa only [e] using this
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [hv4]
  have hV0 : 0 ≤ ∑ j ∈ T, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  calc ∑ j ∈ T, v j ^ 4 ≤ ∑ j ∈ T, v j ^ 2 * ∑ j ∈ T, v j ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [show v j ^ 4 = v j ^ 2 * v j ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => v j ^ 2)
          (fun _ _ => sq_nonneg _) hj) (sq_nonneg _)
    _ = (∑ j ∈ T, v j ^ 2) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ (S ^ 2 * N ^ 2) ^ 2 := pow_le_pow_left₀ hV0 hv2 2
    _ = _ := by ring

end Schur

/-! ### Rectangles: covers, blocks and the list -/

section Rect

/-- `ρ_IJ` scales with `√h`. -/
theorem pair_rhoPair_scale (d d' : RespData l) {q : ℝ} (hq : 0 ≤ q)
    (h : Real.sqrt d'.h = q * Real.sqrt d.h) (I J : Finset (Site l)) :
    rhoPair d' I J = q * rhoPair d I J := by
  have hr : ∀ x z, d'.rho x z = q * d.rho x z := fun x z => by
    unfold RespData.rho; rw [h]; ring
  by_cases hE : I = ∅ ∨ J = ∅
  · rw [pair_rhoPair_empty d' hE, pair_rhoPair_empty d hE, mul_zero]
  · push Not at hE
    obtain ⟨x, hx, z, hz, e⟩ := pair_rhoPair_attained d hE.1 hE.2
    obtain ⟨x', hx', z', hz', e'⟩ := pair_rhoPair_attained d' hE.1 hE.2
    refine le_antisymm ?_ ?_
    · rw [e, ← hr]; exact pair_rhoPair_le d' hx hz
    · rw [e', hr]; exact mul_le_mul_of_nonneg_left (pair_rhoPair_le d hx' hz') hq

/-- `Pair_Rect` at a smaller `√h`: the admissible sides grow. -/
theorem pair_rect_mono {d d' : RespData l} {t t' : ℝ} {I : Finset (Site l)}
    (h : t / Real.sqrt d.h ≤ t' / Real.sqrt d'.h) (hI : Pair_Rect d t I) : Pair_Rect d' t' I := by
  obtain ⟨x₀, a, b, h1, h2, e⟩ := hI
  exact ⟨x₀, a, b, h1.trans h, h2.trans h, e⟩

/-- §14.9: a rectangle of sides at most `tℓ`, `t ≥ 1`, is covered by `⌈2t⌉²` rectangles of sides at
most `ℓ` inside it. -/
theorem pair_rect_cover {d : RespData l} {t : ℝ} {I : Finset (Site l)} (hI : Pair_Rect d t I)
    (ht : 1 ≤ t) (hℓ : 24 ≤ 1 / Real.sqrt d.h) :
    ∃ Ip : Fin ⌈2 * t⌉₊ × Fin ⌈2 * t⌉₊ → Finset (Site l),
      (∀ p, Pair_Rect d 1 (Ip p) ∧ Ip p ⊆ I) ∧ ∀ x ∈ I, ∃ p, x ∈ Ip p := by
  obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hI
  set N := ⌈2 * t⌉₊ with hN
  set n := ⌊1 / Real.sqrt d.h⌋₊ with hn
  have hℓ0 : 0 ≤ 1 / Real.sqrt d.h := by linarith
  have hn1 : (n : ℝ) ≤ 1 / Real.sqrt d.h := Nat.floor_le hℓ0
  have hn2 : 1 / Real.sqrt d.h < n + 1 := Nat.lt_floor_add_one _
  have hNt : 2 * t ≤ N := Nat.le_ceil _
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hside : ∀ {q : ℕ}, (q : ℝ) ≤ t / Real.sqrt d.h → q ≤ N * n := by
    intro q hq
    have h3 : (q : ℝ) ≤ N * n := by
      rw [div_eq_mul_one_div] at hq
      have h4 : 1 / Real.sqrt d.h ≤ 2 * n := by linarith
      calc (q : ℝ) ≤ t * (1 / Real.sqrt d.h) := hq
        _ ≤ t * (2 * n) := by gcongr
        _ = 2 * t * n := by ring
        _ ≤ N * n := by gcongr
    exact_mod_cast h3
  have hn3 : ∀ {q : ℕ}, q ≤ n → (q : ℝ) ≤ 1 / Real.sqrt d.h := fun {q} hq =>
    (show (q : ℝ) ≤ n by exact_mod_cast hq).trans hn1
  refine ⟨fun p => rect (x₀ + (((p.1 * n : ℕ) : ZMod l), ((p.2 * n : ℕ) : ZMod l)))
      (min n (a₁ - p.1 * n)) (min n (b₁ - p.2 * n)),
    fun p => ⟨⟨_, _, _, hn3 (min_le_left _ _), hn3 (min_le_left _ _), rfl⟩, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
    have hi' := lt_min_iff.1 (Finset.mem_range.1 hi)
    have hj' := lt_min_iff.1 (Finset.mem_range.1 hj)
    refine Finset.mem_image.2 ⟨(p.1 * n + i, p.2 * n + j), Finset.mem_product.2
      ⟨Finset.mem_range.2 (by dsimp only at *; omega),
        Finset.mem_range.2 (by dsimp only at *; omega)⟩, ?_⟩
    ext <;> simp [add_assoc]
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    dsimp only at hi hj
    have key : ∀ {q i : ℕ}, (q : ℝ) ≤ t / Real.sqrt d.h → i < q → i / n < N := fun hq hi =>
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi.trans_le (hside hq))
    have hm : ∀ i : ℕ, i / n * n + i % n = i := fun i => Nat.div_add_mod' i n
    have hm1 := hm i
    have hm2 := hm j
    refine ⟨(⟨i / n, key h1 hi⟩, ⟨j / n, key h2 hj⟩), Finset.mem_image.2 ⟨(i % n, j % n),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (lt_min (Nat.mod_lt _ hn0) ?_),
        Finset.mem_range.2 (lt_min (Nat.mod_lt _ hn0) ?_)⟩, ?_⟩⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      rw [add_assoc]
      congr 1
      ext
      · change ((i / n * n : ℕ) : ZMod l) + ((i % n : ℕ) : ZMod l) = (i : ZMod l)
        rw [← Nat.cast_add, hm1]
      · change ((j / n * n : ℕ) : ZMod l) + ((j % n : ℕ) : ZMod l) = (j : ZMod l)
        rw [← Nat.cast_add, hm2]

/-- The whole torus is the rectangle with both sides `l`. -/
theorem pair_rect_univ (x₀ : Site l) : rect x₀ l l = Finset.univ := by
  refine Finset.eq_univ_of_forall fun x => Finset.mem_image.2 ⟨((x - x₀).1.val, (x - x₀).2.val),
    Finset.mem_product.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), Finset.mem_range.2 (ZMod.val_lt _)⟩,
    ?_⟩
  ext <;> simp

/-- The mass of a rectangle of sides at most `Tℓ` is at most `9T²/4` when `y ≤ 3/2`. -/
theorem pair_rect_mass_scaled {d : RespData l} (hh : 0 < d.h) (hy : ∀ x, 0 ≤ d.y x ∧ d.y x ≤ 3 / 2)
    {T : ℝ} (hT : 0 < T) {I : Finset (Site l)} (hI : Pair_Rect d T I) :
    ∑ x ∈ I, d.mass x ≤ 9 / 4 * T ^ 2 := by
  obtain ⟨x₀, a, b, h1, h2, rfl⟩ := hI
  set d' : RespData l := ⟨d.m, d.β / T ^ 2, d.G, d.ν⟩ with hd'
  have hh' : d'.h = d.h / T ^ 2 := by simp only [hd', RespData.h]; ring
  have hs : 1 / Real.sqrt d'.h = T / Real.sqrt d.h := by
    rw [hh', Real.sqrt_div hh.le, Real.sqrt_sq hT.le, one_div_div]
  have h := pair_rect_mass d' (by rw [hh']; positivity) hy x₀ (a := a) (b := b)
    (by rw [hs]; exact h1) (by rw [hs]; exact h2)
  have e : ∀ x, d.mass x = T ^ 2 * d'.mass x := fun x => by
    change d.h * d.y x ^ 2 = T ^ 2 * (d'.h * d.y x ^ 2)
    rw [hh']; field_simp
  calc ∑ x ∈ rect x₀ a b, d.mass x = T ^ 2 * ∑ x ∈ rect x₀ a b, d'.mass x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => e x
    _ ≤ T ^ 2 * (9 / 4) := by gcongr
    _ = _ := by ring

/-- The blocks of §14.9: for `T ≥ 1` and `ℓ ≥ 24` the torus has a partition into rectangles of
sides at most `Tℓ`, with `Σ_{B'}(1 + ρ_{BB'}/T)^{−4} ≤ 2592` for every block `B`. When `Tℓ > l` the
only block is the torus. -/
theorem pair_blocks (d : RespData l) (hh : 0 < d.h) (hℓ : 24 ≤ 1 / Real.sqrt d.h)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ cell : Site l → ℕ × ℕ, (∀ x, Pair_Rect d T (pair_cell cell (cell x))) ∧
      ∀ x, ∑ i ∈ Finset.univ.image cell,
        1 / (1 + rhoPair d (pair_cell cell (cell x)) (pair_cell cell i) / T) ^ 4 ≤ 2592 := by
  have hT0 : 0 < T := by linarith
  have hs := Real.sqrt_pos.2 hh
  rcases le_or_gt (T / Real.sqrt d.h) l with h | h
  · set d' : RespData l := ⟨d.m, d.β / T ^ 2, d.G, d.ν⟩ with hd'
    have hh' : d'.h = d.h / T ^ 2 := by simp only [hd', RespData.h]; ring
    have hs' : Real.sqrt d'.h = 1 / T * Real.sqrt d.h := by
      rw [hh', Real.sqrt_div hh.le, Real.sqrt_sq hT0.le]; ring
    have hs2 : 1 / Real.sqrt d'.h = T / Real.sqrt d.h := by rw [hs']; field_simp
    have hh0 : 0 < d'.h := by rw [hh']; positivity
    obtain ⟨p, hp⟩ := pair_cells_exist d' (by
      rw [hs2, div_eq_mul_one_div]; nlinarith) (by rw [hs2]; exact h)
    refine ⟨arcCell l p, fun x => ?_, fun x => ?_⟩
    · obtain ⟨x₀, a, b, h1, h2, e⟩ := hp.rect x
      rw [hs2] at h1 h2
      exact ⟨x₀, a, b, h1, h2, e⟩
    · have hdiam : ∀ u ∈ pair_cell (arcCell l p) (arcCell l p x),
          ∀ z ∈ pair_cell (arcCell l p) (arcCell l p x), d'.rho u z ≤ 1 := by
        obtain ⟨x₀, a, b, h1, h2, e⟩ := hp.rect x
        rw [e]; exact pair_rect_diam d' hh0 x₀ h1 h2
      have h3 := pair_cell_sum d' (by norm_num) hp.geom hh0 ⟨x, pair_mem_cell.2 rfl⟩ hdiam
      have e : ∀ i, rhoPair d' (pair_cell (arcCell l p) (arcCell l p x))
          (pair_cell (arcCell l p) i) =
          rhoPair d (pair_cell (arcCell l p) (arcCell l p x)) (pair_cell (arcCell l p) i) / T :=
        fun i => by rw [pair_rhoPair_scale d d' (by positivity) hs']; ring
      simp only [e] at h3
      linarith
  · refine ⟨fun _ => (0, 0), fun x => ⟨0, l, l, h.le, h.le, ?_⟩, fun x => ?_⟩
    · rw [pair_rect_univ]
      exact Finset.eq_univ_of_forall fun z => pair_mem_cell.2 rfl
    · have e : Finset.univ.image (fun _ : Site l => ((0, 0) : ℕ × ℕ)) = {(0, 0)} := by
        ext i; simp [eq_comm]
      rw [e, Finset.sum_singleton]
      have h0 : 0 ≤ rhoPair d (pair_cell (fun _ : Site l => ((0, 0) : ℕ × ℕ)) (0, 0))
          (pair_cell (fun _ : Site l => ((0, 0) : ℕ × ℕ)) (0, 0)) / T :=
        div_nonneg (pair_rhoPair_nonneg d _ _) hT0.le
      have h1 : (1 : ℝ) ≤ (1 + rhoPair d (pair_cell (fun _ : Site l => ((0, 0) : ℕ × ℕ)) (0, 0))
          (pair_cell (fun _ : Site l => ((0, 0) : ℕ × ℕ)) (0, 0)) / T) ^ 4 :=
        one_le_pow₀ (by linarith)
      exact ((div_le_one (by linarith)).2 h1).trans (by norm_num)

/-- The list of all rectangles of the torus. -/
def pair_list (l : ℕ) [NeZero l] : Finset (Finset (Site l)) :=
  ((Finset.univ : Finset (Site l)) ×ˢ (Finset.range (l + 1) ×ˢ Finset.range (l + 1))).image
    fun p => rect p.1 p.2.1 p.2.2

/-- Every rectangle belongs to the list, whatever its sides. -/
theorem pair_rect_mem_list (x₀ : Site l) (a b : ℕ) : rect x₀ a b ∈ pair_list l := by
  have hl := NeZero.pos l
  refine Finset.mem_image.2 ⟨(x₀, min a l, min b l), Finset.mem_product.2 ⟨Finset.mem_univ _,
    Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)),
      Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))⟩⟩, ?_⟩
  ext x
  simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, j, ⟨hi.trans_le (min_le_left _ _), hj.trans_le (min_le_left _ _)⟩, rfl⟩
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    refine ⟨i % l, j % l, ⟨lt_min ((Nat.mod_le _ _).trans_lt hi) (Nat.mod_lt _ hl),
      lt_min ((Nat.mod_le _ _).trans_lt hj) (Nat.mod_lt _ hl)⟩, ?_⟩
    simp

/-- The rectangles of `Pair_Rect` belong to the list. -/
theorem Pair_Rect.pair_mem_list {d : RespData l} {t : ℝ} {I : Finset (Site l)}
    (h : Pair_Rect d t I) : I ∈ pair_list l := by
  obtain ⟨x₀, a, b, -, -, rfl⟩ := h
  exact pair_rect_mem_list x₀ a b

/-- The list is polynomial: at most `l²(l + 1)²` rectangles. -/
theorem pair_list_card : (pair_list l).card ≤ l ^ 2 * (l + 1) ^ 2 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_univ,
    Fintype.card_prod, ZMod.card]
  ring

end Rect

/-! ### The frozen coordinates of a contact time -/

section Contact

variable {d₀ d : RespData l}

/-- §14.9, frozen coordinates: `‖D_sXD_s‖_{mix,c⁰} = (β₀/β)^{1/2}‖X‖_{mix,c}`. -/
theorem pair_freeze_mix (h0 : RootState d₀) (h : RootState d) (hm : d₀.m = d.m)
    (X : Matrix (Site l) (Site l) ℂ) (t : ℝ) :
    MixLe d₀.mass (ratioDiag d₀ d * X * ratioDiag d₀ d) (Real.sqrt (d₀.β / d.β) * t) ↔
      MixLe d.mass X t := by
  have hr : 0 < d₀.β / d.β := div_pos h0.1 h.1
  set q := (d₀.β / d.β) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr _
  have hqq : Real.sqrt (d₀.β / d.β) = q * q := by
    rw [hq, ← Real.rpow_add hr, Real.sqrt_eq_rpow]; norm_num
  have h4 := pair_freeze_four h0 h hm
  have h43 := pair_freeze_fourThirds h0 h hm
  have e : ∀ z, (ratioDiag d₀ d * X * ratioDiag d₀ d) *ᵥ z =
      ratioDiag d₀ d *ᵥ (X *ᵥ (ratioDiag d₀ d *ᵥ z)) := fun z => by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro H x
    set z : Site l → ℂ := fun a => ((pair_ratio d₀ d a : ℝ) : ℂ)⁻¹ * x a with hz
    have hzx : ratioDiag d₀ d *ᵥ z = x := by
      funext a
      have := (pair_ratio_four h0 h hm a).1
      have h2 : ((pair_ratio d₀ d a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 this.ne'
      rw [pair_ratio_apply, hz, mul_inv_cancel_left₀ h2]
    have h1 := H z
    rw [e, h4, hzx, hqq] at h1
    have h2 := h43 z
    rw [hzx] at h2
    rw [h2]
    have h3 : q * wNorm 4 d.mass (X *ᵥ x) ≤ q * (t * (q * wNorm (4 / 3) d₀.mass z)) := by
      rw [← hq] at h1; linarith
    exact le_of_mul_le_mul_left h3 hq0
  · intro H z
    have h1 := H (ratioDiag d₀ d *ᵥ z)
    rw [h43] at h1
    rw [e, h4, hqq]
    calc _ ≤ q * (t * (q * wNorm (4 / 3) d₀.mass z)) := mul_le_mul_of_nonneg_left h1 hq0.le
      _ = _ := by ring

/-- The restrictions commute with the frozen coordinates. -/
theorem pair_freeze_restr (d₀ d : RespData l) (X : Matrix (Site l) (Site l) ℂ)
    (I J : Finset (Site l)) :
    restr J * (ratioDiag d₀ d * X * ratioDiag d₀ d) * restr I =
      ratioDiag d₀ d * (restr J * X * restr I) * ratioDiag d₀ d := by
  ext a b
  simp only [restr, ratioDiag, mul_diagonal, diagonal_mul]
  ring

/-- The two ends of a window of §14.9: the state `d₀` at the start `u` and the state `d` at the time
`s`, positive solutions with equal `𝔪`, widths `β ≤ β₀ ≤ Rβ`, `1/2 ≤ y ≤ 3/2`, `ℓ_u ≥ 24`, and the
two bounds of (14.18) [wa:pair] with a common `A` for the weight `(δ₁r)^ke^{(δ₁ζr)^b}`. -/
structure Pair_Ends (d₀ d : RespData l) (δ ζ₀ ζ b : ℝ) (k : ℕ) (A R : ℝ) : Prop where
  /-- The state at `u` is a positive solution. -/
  root₀ : RootState d₀
  /-- The state at `s` is a positive solution. -/
  root : RootState d
  /-- The scale `𝔪` is constant. -/
  m_eq : d₀.m = d.m
  /-- The width decreases. -/
  β_le : d.β ≤ d₀.β
  /-- The window is short. -/
  β_ge : d₀.β ≤ R * d.β
  /-- `1/2 ≤ y ≤ 3/2` at `u`. -/
  y₀ : ∀ x, 1 / 2 ≤ d₀.y x ∧ d₀.y x ≤ 3 / 2
  /-- `1/2 ≤ y ≤ 3/2` at `s`. -/
  y : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2
  /-- `ℓ_u ≥ 24`. -/
  ell : 24 ≤ 1 / Real.sqrt d₀.h
  /-- The pair line at `u`. -/
  line₀ : PairLine d₀ (pair_W δ ζ₀ b k) A
  /-- The pair line at `s`. -/
  line : PairLine d (pair_W δ ζ b k) A

/-- The two ends of a `Pair_Window`. -/
theorem Pair_Window.pair_ends {ds : ℕ → RespData l} {n : ℕ} {C₀ a M δ b : ℝ} {ζ : ℕ → ℝ} {k : ℕ}
    {CM A R : ℝ} (W : Pair_Window ds n C₀ a M δ b ζ k CM A R) :
    Pair_Ends (ds 0) (ds n) δ (ζ 0) (ζ n) b k A R := by
  have S0 := W.state 0 (Nat.zero_le n)
  have S := W.state n le_rfl
  exact ⟨S0.root, S.root, W.m_eq n le_rfl, W.β_le n le_rfl, W.β_ge n le_rfl,
    fun x => ⟨S0.y_ge x, S0.y_le x⟩, fun x => ⟨S.y_ge x, S.y_le x⟩, S0.ell_ge, S0.line, S.line⟩

/-- `‖wY‖_mix ≤ t` for `0 ≤ w ≤ w'` when `‖w'Y‖_mix ≤ t`. -/
theorem pair_mix_weight {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {Y : Matrix (Site l) (Site l) ℂ}
    {w w' t : ℝ} (hw : 0 ≤ w) (hww : w ≤ w') (h : MixLe c ((w' : ℂ) • Y) t) :
    MixLe c ((w : ℂ) • Y) t := fun x => by
  have h1 := h x
  have h2 := pair_w_nonneg 4 hc (Y *ᵥ x)
  rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real,
    Real.norm_of_nonneg (hw.trans hww)] at h1
  rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_right hww h2).trans h1

/-- The zero matrix. -/
theorem pair_mix_zero {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {t : ℝ} (ht : 0 ≤ t) :
    MixLe c (0 : Matrix (Site l) (Site l) ℂ) t := fun x => by
  rw [zero_mulVec, pair_w_zero (by norm_num)]
  exact mul_nonneg ht (pair_w_nonneg _ hc x)

omit [NeZero l] in
/-- The restriction to the empty set. -/
theorem pair_restr_empty : restr (∅ : Finset (Site l)) = 0 := by
  ext a b; simp [restr, diagonal_apply]

/-! ### Detection on pairs -/

/-- The initial term of a pair test, §14.9: when the two rectangles have sides at most `3ℓ_u/2` they
split into at most four pieces each, so the bound `rU` of the pair line at `u` gives `16rEU` for a
test weight `Z ≤ E w₁(ρ_IJ)`. -/
theorem pair_init (hc : ∀ a, 0 < d.mass a) (hℓ : 24 ≤ 1 / Real.sqrt d.h) {δ ζ b : ℝ} {k : ℕ}
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) {I J : Finset (Site l)} (hI : Pair_Rect d (3 / 2) I)
    (hJ : Pair_Rect d (3 / 2) J) {Z E r U : ℝ} (hZ : 0 ≤ Z) (hE : 0 ≤ E) (hr : 0 ≤ r) (hU : 0 ≤ U)
    (hZE : Z ≤ E * pair_W δ ζ b k (rhoPair d I J))
    (h : ∀ I' J', Pair_Rect d 1 I' → Pair_Rect d 1 J' → MixLe d.mass
      (((pair_W δ ζ b k (rhoPair d I' J') : ℝ) : ℂ) • (restr J' * d.C * restr I')) (r * U)) :
    MixLe d.mass ((Z : ℂ) • (restr J * d.C * restr I)) (16 * r * E * U) := by
  obtain ⟨Ip, hIp, hIc⟩ := pair_rect_split hI le_rfl hℓ
  obtain ⟨Jp, hJp, hJc⟩ := pair_rect_split hJ le_rfl hℓ
  have key : ∀ i j, MixLe d.mass (restr (Jp j) * ((Z : ℂ) • d.C) * restr (Ip i)) (E * (r * U)) := by
    intro i j
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have ht : 0 ≤ E * (r * U) := by positivity
    rcases (Ip i).eq_empty_or_nonempty with h1 | h1
    · rw [h1, pair_restr_empty, Matrix.mul_zero, smul_zero]; exact pair_mix_zero hc ht
    rcases (Jp j).eq_empty_or_nonempty with h2 | h2
    · rw [h2, pair_restr_empty, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      exact pair_mix_zero hc ht
    refine pair_mix_weight hc hZ (w' := E * pair_W δ ζ b k (rhoPair d (Ip i) (Jp j))) ?_ ?_
    · exact hZE.trans (mul_le_mul_of_nonneg_left (pair_W_mono hδ hζ hb (pair_rhoPair_nonneg d _ _)
        (pair_rhoPair_anti d (hIp i).2 (hJp j).2 h1 h2)) hE)
    · have h3 := pair_mix_smul hc (E : ℂ) (h _ _ (hIp i).1 (hJp j).1)
      rw [Complex.norm_real, Real.norm_of_nonneg hE, smul_smul, ← Complex.ofReal_mul] at h3
      exact h3
  have h4 := pair_mix_cover hc hIc hJc key
  rw [Matrix.mul_smul, Matrix.smul_mul] at h4
  refine pair_mix_le hc h4 (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_bool]
  push_cast; ring

/-- (14.20) [wa:detect] on a pair of rectangles, with the numerical constant `1/2`. The rectangles
have sides at most `3ℓ_u/2`; the test weight `Z` is at least `w₁(ρ_IJ(s))/1.01` and at most
`E w₁(ρ_IJ(u))`; the pair bound at `u` has the ratio `r` with `16rE ≤ 1/8`; the capacity satisfies
`U ≤ (β₀/β)^{1/2}V`; and the pair bound at `s` with the capacity `V` fails. For every `Dr` with
`Z‖1_JDr1_I‖_{mix,c⁰} ≤ U/4` there are test vectors supported in `I` and `J` with
`|yᵀZ(D_sC_sD_s − C_u − Dr)x| ≥ U/2`. -/
theorem pair_detect_pair_core (h0 : RootState d₀) (h : RootState d) (hm : d₀.m = d.m)
    (hℓ : 24 ≤ 1 / Real.sqrt d₀.h) {δ ζ₀ ζ b : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hζ₀ : 0 ≤ ζ₀) (hb : 0 ≤ b)
    {I J : Finset (Site l)} (hI : Pair_Rect d₀ (3 / 2) I) (hJ : Pair_Rect d₀ (3 / 2) J)
    {Z E r U V : ℝ} (hZ : 0 ≤ Z) (hE : 0 ≤ E) (hr : 0 ≤ r) (hU : 0 < U)
    (hZE : Z ≤ E * pair_W δ ζ₀ b k (rhoPair d₀ I J))
    (hZs : pair_W δ ζ b k (rhoPair d I J) ≤ 1.01 * Z)
    (hinit : ∀ I' J', Pair_Rect d₀ 1 I' → Pair_Rect d₀ 1 J' → MixLe d₀.mass
      (((pair_W δ ζ₀ b k (rhoPair d₀ I' J') : ℝ) : ℂ) • (restr J' * d₀.C * restr I')) (r * U))
    (hrE : 16 * r * E ≤ 1 / 8) (hgrow : U ≤ Real.sqrt (d₀.β / d.β) * V)
    (hcontact : ¬ MixLe d.mass (((pair_W δ ζ b k (rhoPair d I J) : ℝ) : ℂ) •
      (restr J * d.C * restr I)) V)
    {Dr : Matrix (Site l) (Site l) ℂ}
    (hDr : MixLe d₀.mass ((Z : ℂ) • (restr J * Dr * restr I)) (U / 4)) :
    Pair_Wit d₀.mass ((Z : ℂ) • (ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C - Dr)) I J 0
      (U / 2) := by
  have hc0 := (pair_ward d₀ h0).2.1
  have hc := (pair_ward d h).2.1
  have hq : 0 < Real.sqrt (d₀.β / d.β) := Real.sqrt_pos.2 (div_pos h0.1 h.1)
  set Y := ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C - Dr with hY
  have hnot : ¬ MixLe d₀.mass (restr J * ((Z : ℂ) • Y) * restr I) (U / 2) := by
    intro H
    rw [Matrix.mul_smul, Matrix.smul_mul] at H
    have h1 := pair_init hc0 hℓ hδ hζ₀ hb hI hJ hZ hE hr hU.le hZE hinit
    have h2 := pair_mix_add hc0 (pair_mix_add hc0 H h1) hDr
    have e : (Z : ℂ) • (restr J * Y * restr I) + (Z : ℂ) • (restr J * d₀.C * restr I) +
        (Z : ℂ) • (restr J * Dr * restr I) = (Z : ℂ) •
          (ratioDiag d₀ d * (restr J * d.C * restr I) * ratioDiag d₀ d) := by
      rw [← pair_freeze_restr, ← smul_add, ← smul_add, ← Matrix.add_mul, ← Matrix.add_mul,
        ← Matrix.mul_add, ← Matrix.mul_add]
      congr 4
      rw [hY]; abel
    rw [e] at h2
    have h3 := pair_mix_smul hc0 ((1.01 : ℝ) : ℂ) h2
    rw [smul_smul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h3
    have h4 := pair_mix_weight hc0 (pair_W_nonneg hδ (pair_rhoPair_nonneg d I J)) hZs h3
    have h5 : MixLe d₀.mass (ratioDiag d₀ d * (((pair_W δ ζ b k (rhoPair d I J) : ℝ) : ℂ) •
        (restr J * d.C * restr I)) * ratioDiag d₀ d) (Real.sqrt (d₀.β / d.β) * V) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      refine pair_mix_le hc0 h4 (le_trans ?_ hgrow)
      nlinarith [mul_le_mul_of_nonneg_right hrE hU.le]
    exact hcontact ((pair_freeze_mix h0 h hm _ _).1 h5)
  obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := pair_not_mix_restr hc0 (by positivity) hnot
  exact ⟨x, y, h1, h2, h3, h4, fun z _ => by simp, fun z _ => by simp, h5.le⟩

/-! ### Detection for the global bound -/

/-- The block between two far rectangles of sides at most `ℓ_s`, §14.9: `w₁(r) ≥ (δ₁r)^k`, so the
pair line gives `‖1_{L'}C1_L‖_mix ≤ A^{2.2}/(δ₁r)^k` when `ρ_{LL'} ≥ r`. -/
theorem pair_far_block (hc : ∀ a, 0 < d.mass a) {δ ζ b A r : ℝ} {k : ℕ} (hδ : 0 < δ) (hζ : 0 ≤ ζ)
    (hr : 0 < r) (hline : PairLine d (pair_W δ ζ b k) A) {L L' : Finset (Site l)}
    (hL : Pair_Rect d 1 L) (hL' : Pair_Rect d 1 L') (hrr : r ≤ rhoPair d L L') :
    MixLe d.mass (restr L' * d.C * restr L) (A ^ (2.2 : ℝ) / (δ * r) ^ k) := by
  obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hL
  obtain ⟨y₀, a₂, b₂, h3, h4, rfl⟩ := hL'
  have hw : 0 < (δ * r) ^ k := by positivity
  have hw2 : (δ * r) ^ k ≤ pair_W δ ζ b k (rhoPair d (rect x₀ a₁ b₁) (rect y₀ a₂ b₂)) := by
    have h5 : (1 : ℝ) ≤ Real.exp ((δ * ζ * rhoPair d (rect x₀ a₁ b₁) (rect y₀ a₂ b₂)) ^ b) := by
      refine Real.one_le_exp (Real.rpow_nonneg ?_ _)
      exact mul_nonneg (by positivity) (pair_rhoPair_nonneg d _ _)
    have h6 : (δ * r) ^ k ≤ (δ * rhoPair d (rect x₀ a₁ b₁) (rect y₀ a₂ b₂)) ^ k := by gcongr
    unfold pair_W
    exact h6.trans (le_mul_of_one_le_right (hw.le.trans h6) h5)
  have h7 := pair_mix_weight hc hw.le hw2 (hline.2 x₀ y₀ a₁ b₁ a₂ b₂ h1 h2 h3 h4)
  intro x
  have h8 := h7 x
  rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg hw.le] at h8
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  linarith

/-- The scale `√h` over a window: `√h_s ≤ √h_u ≤ R√h_s`, in the form `√h_s = q√h_u` with
`1/R ≤ q ≤ 1`. -/
theorem Pair_Ends.pair_scale {δ ζ₀ ζ b A R : ℝ} {k : ℕ} (E : Pair_Ends d₀ d δ ζ₀ ζ b k A R) :
    1 ≤ R ∧ 0 < d₀.h ∧ 0 < d.h ∧ Real.sqrt (d₀.β / d.β) ≤ R ∧
      ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 / R ≤ q ∧ Real.sqrt d.h = q * Real.sqrt d₀.h := by
  have hb0 := E.root₀.1
  have hb := E.root.1
  have hm := E.root.2.1
  have hm0 := E.root₀.2.1
  have hR : 1 ≤ R := by
    by_contra hcon
    have := mul_lt_mul_of_pos_right (not_le.1 hcon) hb
    linarith [E.β_le, E.β_ge]
  have hR0 : 0 < R := by linarith
  have hh0 : 0 < d₀.h := div_pos hb0 hm0
  have hh : 0 < d.h := div_pos hb hm
  have hr1 : d₀.β / d.β ≤ R := (div_le_iff₀ hb).2 E.β_ge
  have hsR : Real.sqrt R ≤ R := by
    rw [Real.sqrt_le_left hR0.le]; nlinarith
  refine ⟨hR, hh0, hh, (Real.sqrt_le_sqrt hr1).trans hsR, Real.sqrt (d.β / d₀.β),
    Real.sqrt_pos.2 (div_pos hb hb0), ?_, ?_, ?_⟩
  · rw [Real.sqrt_le_left zero_le_one, one_pow, div_le_one hb0]; exact E.β_le
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hb0, div_pow, one_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [E.β_ge, mul_pos hR0 hb]
  · rw [← Real.sqrt_mul (div_pos hb hb0).le]
    congr 1
    rw [RespData.h, RespData.h, E.m_eq]
    field_simp

/-- The difference `N = D_sC_sD_s − C_u` of the endpoints is bounded by `3RA` from `ℓ²` to `4,c⁰`,
§14.9: the Ward identity at both times. -/
theorem Pair_Ends.pair_out {δ ζ₀ ζ b A R : ℝ} {k : ℕ} (E : Pair_Ends d₀ d δ ζ₀ ζ b k A R)
    (hA : 0 ≤ A) (x : Site l → ℂ) :
    wNorm 4 d₀.mass ((ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C) *ᵥ x) ≤
      3 * R * A * wNorm 2 d₀.mass x := by
  obtain ⟨hR, -, -, -, -⟩ := E.pair_scale
  have hR0 : 0 < R := by linarith
  have hc0 := (pair_ward d₀ E.root₀).2.1
  have hc := (pair_ward d E.root).2.1
  have hb0 := E.root₀.1
  have hb := E.root.1
  have hr0 : 0 < d₀.β / d.β := div_pos hb0 hb
  have hr1 : d₀.β / d.β ≤ R := (div_le_iff₀ hb).2 E.β_ge
  have hX := pair_w_nonneg 2 hc0 x
  have hDx : wNorm 2 d.mass (ratioDiag d₀ d *ᵥ x) ≤ Real.sqrt (3 * R) * wNorm 2 d₀.mass x := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), pair_w_two_sq, pair_w_two_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    obtain ⟨p, e, -⟩ := pair_ratio_four E.root₀ E.root E.m_eq a
    rw [pair_ratio_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le, mul_pow, e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hy := E.y a
    have hy0 := E.y₀ a
    rw [div_le_iff₀ (mul_pos hb (by linarith))]
    calc d₀.β * d₀.y a ≤ (R * d.β) * (3 / 2) :=
          mul_le_mul E.β_ge hy0.2 (by linarith) (by positivity)
      _ = 3 * R * (d.β * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact hy.1
  have h1 : wNorm 4 d₀.mass ((ratioDiag d₀ d * d.C * ratioDiag d₀ d) *ᵥ x) ≤
      2 * R * A * wNorm 2 d₀.mass x := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      pair_freeze_four E.root₀ E.root E.m_eq]
    have h2 := pair_ward_out E.root hA E.line.1 (ratioDiag d₀ d *ᵥ x)
    have h3 : (d₀.β / d.β) ^ (1 / 4 : ℝ) ≤ Real.sqrt R := by
      rw [Real.sqrt_eq_rpow]
      calc (d₀.β / d.β) ^ (1 / 4 : ℝ) ≤ R ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hr0.le hr1 (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    have h4 : Real.sqrt R * Real.sqrt (3 * R) ≤ 2 * R := by
      rw [← Real.sqrt_mul hR0.le, Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 := pair_w_nonneg 4 hc (d.C *ᵥ (ratioDiag d₀ d *ᵥ x))
    calc _ ≤ Real.sqrt R * (A * (Real.sqrt (3 * R) * wNorm 2 d₀.mass x)) := by
          refine mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left hDx hA)) h5 (by positivity)
      _ = Real.sqrt R * Real.sqrt (3 * R) * (A * wNorm 2 d₀.mass x) := by ring
      _ ≤ 2 * R * (A * wNorm 2 d₀.mass x) := by gcongr
      _ = _ := by ring
  have h6 := pair_ward_out E.root₀ hA E.line₀.1 x
  have h7 : wNorm 4 d₀.mass ((ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C) *ᵥ x) ≤
      wNorm 4 d₀.mass ((ratioDiag d₀ d * d.C * ratioDiag d₀ d) *ᵥ x) +
        wNorm 4 d₀.mass (d₀.C *ᵥ x) := by
    have h8 := pair_w_add (p := 4) (by norm_num) hc0
      ((ratioDiag d₀ d * d.C * ratioDiag d₀ d) *ᵥ x) (((-1 : ℝ) : ℂ) • (d₀.C *ᵥ x))
    rw [pair_w_smul (by norm_num) hc0, Complex.norm_real, norm_neg, norm_one, one_mul] at h8
    rw [sub_mulVec, sub_eq_add_neg]
    simpa using h8
  have h9 : A * wNorm 2 d₀.mass x ≤ R * A * wNorm 2 d₀.mass x := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hR
  linarith

/-- `N = D_sC_sD_s − C_u` is symmetric in the pairing. -/
theorem Pair_Ends.pair_symm {δ ζ₀ ζ b A R : ℝ} {k : ℕ} (E : Pair_Ends d₀ d δ ζ₀ ζ b k A R)
    (x y : Site l → ℂ) :
    y ⬝ᵥ ((ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C) *ᵥ x) =
      x ⬝ᵥ ((ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C) *ᵥ y) := by
  have h0 := (pair_ward d₀ E.root₀).2.2.1
  have h := (pair_ward d E.root).2.2.1
  have e : (ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C)ᵀ =
      ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C := by
    ext a z
    simp only [Matrix.transpose_apply, Matrix.sub_apply, ratioDiag, mul_diagonal, diagonal_mul]
    rw [h z a, h0 z a]; ring
  conv_lhs => rw [← e, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- §14.9, the distant blocks: for rectangles `B, B'` of sides at most `Tℓ_u` at distance at least
`r > 0`, the block of `N = D_sC_sD_s − C_u` has mixed norm at most
`162T⁴R^{k+1}A^{2.2}/(δ₁r)^k`, by the pair line on the pieces of sides at most `ℓ_u` at both
times. -/
theorem Pair_Ends.pair_far {δ ζ₀ ζ b A R : ℝ} {k : ℕ} (E : Pair_Ends d₀ d δ ζ₀ ζ b k A R)
    (hδ : 0 < δ) (hζ₀ : 0 ≤ ζ₀) (hζ : 0 ≤ ζ) (hA : 0 ≤ A) {T r : ℝ} (hT : 1 ≤ T) (hr : 0 < r)
    {B B' : Finset (Site l)} (hB : Pair_Rect d₀ T B) (hB' : Pair_Rect d₀ T B')
    (hrr : r ≤ rhoPair d₀ B B') :
    MixLe d₀.mass (restr B' * (ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C) * restr B)
      (162 * T ^ 4 * R ^ (k + 1) * A ^ (2.2 : ℝ) / (δ * r) ^ k) := by
  obtain ⟨hR, hh0, hh, hqR, q, hq0, hq1, hq2, hqs⟩ := E.pair_scale
  have hR0 : 0 < R := by linarith
  have hc0 := (pair_ward d₀ E.root₀).2.1
  have hc := (pair_ward d E.root).2.1
  have hs0 := Real.sqrt_pos.2 hh0
  obtain ⟨Ip, hIp, hIc⟩ := pair_rect_cover hB hT E.ell
  obtain ⟨Jp, hJp, hJc⟩ := pair_rect_cover hB' hT E.ell
  set τ := A ^ (2.2 : ℝ) / (δ * r) ^ k with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hRk : 1 ≤ R ^ (k + 1) := one_le_pow₀ hR
  have key : ∀ i j, MixLe d₀.mass (restr (Jp j) *
      (ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C) * restr (Ip i)) (2 * R ^ (k + 1) * τ) := by
    intro i j
    rcases (Ip i).eq_empty_or_nonempty with h1 | h1
    · rw [h1, pair_restr_empty, Matrix.mul_zero]; exact pair_mix_zero hc0 (by positivity)
    rcases (Jp j).eq_empty_or_nonempty with h2 | h2
    · rw [h2, pair_restr_empty, Matrix.zero_mul, Matrix.zero_mul]
      exact pair_mix_zero hc0 (by positivity)
    have h3 : r ≤ rhoPair d₀ (Ip i) (Jp j) :=
      hrr.trans (pair_rhoPair_anti d₀ (hIp i).2 (hJp j).2 h1 h2)
    have h4 := pair_far_block hc0 hδ hζ₀ hr E.line₀ (hIp i).1 (hJp j).1 h3
    have hmono : (1 : ℝ) / Real.sqrt d₀.h ≤ 1 / Real.sqrt d.h := by
      rw [hqs]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_left hs0.le hq1)
    have h5 : r / R ≤ rhoPair d (Ip i) (Jp j) := by
      rw [pair_rhoPair_scale d₀ d hq0.le hqs]
      calc r / R = 1 / R * r := by ring
        _ ≤ q * rhoPair d₀ (Ip i) (Jp j) := by gcongr
    have h6 := pair_far_block hc hδ hζ (by positivity : 0 < r / R) E.line
      (pair_rect_mono hmono (hIp i).1) (pair_rect_mono hmono (hJp j).1) h5
    have h7 := (pair_freeze_mix E.root₀ E.root E.m_eq _ _).2 h6
    rw [← pair_freeze_restr] at h7
    have h8 := pair_mix_add hc0 h7 (pair_mix_smul hc0 ((-1 : ℝ) : ℂ) h4)
    have e : restr (Jp j) * (ratioDiag d₀ d * d.C * ratioDiag d₀ d) * restr (Ip i) +
        ((-1 : ℝ) : ℂ) • (restr (Jp j) * d₀.C * restr (Ip i)) = restr (Jp j) *
          (ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C) * restr (Ip i) := by
      push_cast
      rw [neg_one_smul, Matrix.mul_sub, Matrix.sub_mul, sub_eq_add_neg]
    rw [e, Complex.norm_real, norm_neg, norm_one, one_mul] at h8
    refine pair_mix_le hc0 h8 ?_
    have e2 : A ^ (2.2 : ℝ) / (δ * (r / R)) ^ k = R ^ k * τ := by
      rw [hτ, show δ * (r / R) = δ * r / R by ring, div_pow]
      field_simp
    rw [e2, ← hτ]
    calc _ ≤ R * (R ^ k * τ) + R ^ (k + 1) * τ := by
          refine add_le_add (mul_le_mul_of_nonneg_right hqR (by positivity)) ?_
          exact le_mul_of_one_le_left hτ0 hRk
      _ = _ := by ring
  refine pair_mix_le hc0 (pair_mix_cover hc0 hIc hJc key) ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  have hN : (⌈2 * T⌉₊ : ℝ) ≤ 3 * T := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * T)).le
    linarith
  have hN0 : (0 : ℝ) ≤ (⌈2 * T⌉₊ : ℝ) := Nat.cast_nonneg _
  push_cast
  calc ((⌈2 * T⌉₊ : ℝ) * (⌈2 * T⌉₊ : ℝ)) ^ 2 * (2 * R ^ (k + 1) * τ)
      ≤ (3 * T * (3 * T)) ^ 2 * (2 * R ^ (k + 1) * τ) := by gcongr
    _ = _ := by rw [hτ]; ring

/-- (14.20) [wa:detect] for the global bound. With `U = A_u²`: the global bound at `u` has the ratio
`r`, `(r + 1/2)A_u² ≤ (β₀/β)^{1/2}A_s²`, the global bound at `s` with the capacity `A_s` fails, the
two ends satisfy (14.18) [wa:pair] with `A ≤ κA_u`, and `A_u` is above the floor
`2·10⁷R^{k+1}κ³A_u^{4.2} ≤ (δ₁A_u)^k`. For every `Dr` with `‖Dr‖_{mix,c⁰} ≤ A_u²/331776` there are
two rectangles of sides at most `A_uℓ_u` and test vectors supported in them, with nonzero densities
at least `(A_u/(2·10⁶Rκ))³`, that detect `D_sC_sD_s − C_u − Dr` at the value `A_u²/400000`. -/
theorem pair_detect_global_core {δ ζ₀ ζ b A R : ℝ} {k : ℕ} (E : Pair_Ends d₀ d δ ζ₀ ζ b k A R)
    (hδ : 0 < δ) (hζ₀ : 0 ≤ ζ₀) (hζ : 0 ≤ ζ) (hk : 4 ≤ k) {κ Au As r : ℝ} (hA : 0 ≤ A)
    (hκ : 1 ≤ κ) (hAu : 1 ≤ Au) (hAκ : A ≤ κ * Au)
    (hfloor : 2 * 10 ^ 7 * R ^ (k + 1) * κ ^ 3 * Au ^ (4.2 : ℝ) ≤ (δ * Au) ^ k)
    (hinit : MixLe d₀.mass d₀.C (r * Au ^ 2))
    (hgrow : (r + 1 / 2) * Au ^ 2 ≤ Real.sqrt (d₀.β / d.β) * As ^ 2)
    (hcontact : ¬ MixLe d.mass d.C (As ^ 2)) {Dr : Matrix (Site l) (Site l) ℂ}
    (hDr : MixLe d₀.mass Dr (Au ^ 2 / 331776)) :
    ∃ B B', Pair_Rect d₀ Au B ∧ Pair_Rect d₀ Au B' ∧
      Pair_Wit d₀.mass (ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C - Dr) B B'
        ((Au / (2 * 10 ^ 6 * R * κ)) ^ 3) (Au ^ 2 / 400000) := by
  obtain ⟨hR, hh0, hh, hqR, -⟩ := E.pair_scale
  have hR0 : 0 < R := by linarith
  have hκ0 : 0 < κ := by linarith
  have hAu0 : 0 < Au := by linarith
  have hc0 := (pair_ward d₀ E.root₀).2.1
  set N := ratioDiag d₀ d * d.C * ratioDiag d₀ d - d₀.C with hN
  set t := Au ^ 2 / 82944 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨cell, hcell, hsum⟩ := pair_blocks d₀ hh0 E.ell hAu
  -- the far blocks
  have hfar : ∀ x z, 1 < rhoPair d₀ (pair_cell cell (cell x)) (pair_cell cell (cell z)) / Au →
      MixLe d₀.mass (restr (pair_cell cell (cell z)) * N * restr (pair_cell cell (cell x)))
        (16 * t * (1 / (1 + rhoPair d₀ (pair_cell cell (cell x)) (pair_cell cell (cell z)) /
          Au) ^ 4)) := by
    intro x z hxz
    set ρ := rhoPair d₀ (pair_cell cell (cell x)) (pair_cell cell (cell z)) / Au with hρ
    have hρ0 : 0 < ρ := by linarith
    have e : Au * ρ = rhoPair d₀ (pair_cell cell (cell x)) (pair_cell cell (cell z)) := by
      rw [hρ]; field_simp
    refine pair_mix_le hc0 (E.pair_far hδ hζ₀ hζ hA hAu (by positivity : 0 < Au * ρ) (hcell x)
      (hcell z) e.le) ?_
    have h1 : (1 + ρ) ^ 4 ≤ 16 * ρ ^ k := by
      calc (1 + ρ) ^ 4 ≤ (2 * ρ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = 16 * ρ ^ 4 := by ring
        _ ≤ 16 * ρ ^ k := by gcongr; exact hxz.le
    have h2 : A ^ (2.2 : ℝ) ≤ κ ^ 3 * Au ^ (2.2 : ℝ) := by
      calc A ^ (2.2 : ℝ) ≤ (κ * Au) ^ (2.2 : ℝ) := Real.rpow_le_rpow hA hAκ (by norm_num)
        _ = κ ^ (2.2 : ℝ) * Au ^ (2.2 : ℝ) := Real.mul_rpow hκ0.le hAu0.le
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
    have h3 : Au ^ (4.2 : ℝ) = Au ^ 2 * Au ^ (2.2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hAu0]; norm_num
    have hw : 0 < (δ * Au) ^ k := by positivity
    have h4 : 162 * Au ^ 4 * R ^ (k + 1) * A ^ (2.2 : ℝ) ≤ t * (δ * Au) ^ k := by
      rw [h3] at hfloor
      calc 162 * Au ^ 4 * R ^ (k + 1) * A ^ (2.2 : ℝ)
          ≤ 162 * Au ^ 4 * R ^ (k + 1) * (κ ^ 3 * Au ^ (2.2 : ℝ)) := by gcongr
        _ = Au ^ 2 / 82944 * (13436928 * R ^ (k + 1) * κ ^ 3 * (Au ^ 2 * Au ^ (2.2 : ℝ))) := by
            ring
        _ ≤ Au ^ 2 / 82944 * (2 * 10 ^ 7 * R ^ (k + 1) * κ ^ 3 * (Au ^ 2 * Au ^ (2.2 : ℝ))) := by
            gcongr; norm_num
        _ ≤ _ := by rw [ht]; gcongr
    rw [show δ * (Au * ρ) = δ * Au * ρ by ring, mul_pow, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ t * (δ * Au) ^ k * (16 * ρ ^ k) := by gcongr
      _ = _ := by ring
  -- a block above the level `t`
  have hblock : ∃ x z, ¬ MixLe d₀.mass
      (restr (pair_cell cell (cell z)) * N * restr (pair_cell cell (cell x))) t := by
    by_contra hcon
    push Not at hcon
    set n : ℕ × ℕ → ℕ × ℕ → ℝ := fun j i =>
      16 * t * (1 / (1 + rhoPair d₀ (pair_cell cell i) (pair_cell cell j) / Au) ^ 4) with hn
    have hρ0 : ∀ i j, 0 ≤ rhoPair d₀ (pair_cell cell i) (pair_cell cell j) / Au := fun i j =>
      div_nonneg (pair_rhoPair_nonneg d₀ _ _) hAu0.le
    have hS := pair_mix_schur hc0 cell (X := N) (n := n) (S := 41472 * t) (by positivity)
      (fun j i => by have := hρ0 i j; positivity) (fun i hi j hj => ?_) (fun j hj => ?_)
      (fun i hi => ?_)
    · have h1 := pair_mix_add hc0 hS hinit
      rw [hN, sub_add_cancel] at h1
      refine hcontact ((pair_freeze_mix E.root₀ E.root E.m_eq _ _).1 (pair_mix_le hc0 h1
        (le_trans (le_of_eq ?_) hgrow)))
      rw [ht]; ring
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hj
      rcases le_or_gt (rhoPair d₀ (pair_cell cell (cell x)) (pair_cell cell (cell z)) / Au) 1 with
        h1 | h1
      · refine pair_mix_le hc0 (hcon x z) ?_
        have h2 := hρ0 (cell x) (cell z)
        have h3 : (1 + rhoPair d₀ (pair_cell cell (cell x)) (pair_cell cell (cell z)) / Au) ^ 4 ≤
            16 := (pow_le_pow_left₀ (by linarith) (by linarith : _ ≤ (2 : ℝ)) 4).trans
              (by norm_num)
        rw [hn]
        dsimp only
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
      · exact hfar x z h1
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hj
      have h1 := hsum z
      simp only [hn]
      rw [← Finset.mul_sum]
      simp only [pair_rhoPair_comm d₀ _ (pair_cell cell (cell z))]
      nlinarith
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
      have h1 := hsum x
      simp only [hn]
      rw [← Finset.mul_sum]
      nlinarith
  obtain ⟨bx, bz, hbl⟩ := hblock
  refine ⟨_, _, hcell bx, hcell bz, ?_⟩
  obtain ⟨x, y, hx, hy, hx1, hy1, hxy⟩ := pair_not_mix_restr hc0 ht0.le hbl
  -- the low densities
  set g := Au / (2 * 10 ^ 6 * R * κ) with hg
  have hg0 : 0 ≤ g := by positivity
  obtain ⟨xh, xl, ex, hxs, hxd, hxh, hxl⟩ := pair_thin hc0 hx1 hg0
  obtain ⟨yh, yl, ey, hys, hyd, hyh, hyl⟩ := pair_thin hc0 hy1 hg0
  have hlow : ∀ u v : Site l → ℂ, wNorm (4 / 3) d₀.mass u ≤ 1 → wNorm 2 d₀.mass v ≤ g →
      ‖u ⬝ᵥ (N *ᵥ v)‖ ≤ 3 / (2 * 10 ^ 6) * Au ^ 2 := by
    intro u v hu hv
    have h1 := E.pair_out hA v
    have h2 := pair_w_nonneg 4 hc0 (N *ᵥ v)
    have h3 := pair_w_nonneg 2 hc0 v
    calc ‖u ⬝ᵥ (N *ᵥ v)‖ ≤ wNorm (4 / 3) d₀.mass u * wNorm 4 d₀.mass (N *ᵥ v) :=
          pair_dot_le hc0 u _
      _ ≤ 1 * (3 * R * (κ * Au) * g) := by
          refine mul_le_mul hu (h1.trans ?_) h2 zero_le_one
          gcongr
      _ = _ := by rw [hg]; field_simp
  have hsplit : y ⬝ᵥ (N *ᵥ x) = yh ⬝ᵥ (N *ᵥ xh) + (yh ⬝ᵥ (N *ᵥ xl) + x ⬝ᵥ (N *ᵥ yl)) := by
    have h1 : x ⬝ᵥ (N *ᵥ yl) = yl ⬝ᵥ (N *ᵥ x) := (E.pair_symm x yl).symm
    have h2 : yh ⬝ᵥ (N *ᵥ x) = yh ⬝ᵥ (N *ᵥ xh) + yh ⬝ᵥ (N *ᵥ xl) := by
      rw [← dotProduct_add, ← mulVec_add, ← ex]
    rw [h1, ← add_assoc, ← h2, ← add_dotProduct, ← ey]
  have hW : Pair_Wit d₀.mass N (pair_cell cell (cell bx)) (pair_cell cell (cell bz)) (g ^ 3)
      (t - 3 / 10 ^ 6 * Au ^ 2) := by
    refine ⟨xh, yh, fun z hz => hxs z (hx z hz), fun z hz => hys z (hy z hz), hxh, hyh, hxd, hyd,
      ?_⟩
    have h1 := hlow yh xl hyh hxl
    have h2 := hlow x yl hx1 hyl
    rw [hsplit] at hxy
    have h3 := norm_add_le (yh ⬝ᵥ (N *ᵥ xh)) (yh ⬝ᵥ (N *ᵥ xl) + x ⬝ᵥ (N *ᵥ yl))
    have h4 := norm_add_le (yh ⬝ᵥ (N *ᵥ xl)) (x ⬝ᵥ (N *ᵥ yl))
    linarith
  obtain ⟨x', y', h1, h2, h3, h4, h5, h6, h7⟩ := hW.pair_perturb hc0 (by positivity) hDr
  refine ⟨x', y', h1, h2, h3, h4, h5, h6, le_trans ?_ h7⟩
  rw [ht]
  nlinarith [sq_nonneg Au]

end Contact

/-! ### The windows in time -/

section Time

/-- The times of a window of §14.9: the nodes `s_0 = u ≤ s_i ≤ f` before the mesh point `f`, with
`β_i = β_ue^{−(s_i − u)}`. -/
structure Pair_Times (ds : ℕ → RespData l) (n : ℕ) (s : ℕ → ℝ) (f : ℝ) : Prop where
  /-- The window starts at `s_0`. -/
  ge : ∀ i ≤ n, s 0 ≤ s i
  /-- The nodes lie before the mesh point. -/
  le : ∀ i ≤ n, s i ≤ f
  /-- The remaining variance. -/
  β : ∀ i ≤ n, (ds i).β = (ds 0).β * Real.exp (-(s i - s 0))

/-- The test weight `Z = w₁(ρ_IJ(f))` of §14.9 at the mesh point `f`, with
`ρ_IJ(f) = e^{−(f − u)/2}ρ_IJ(u)` and the ramp at `f`. -/
def pair_test (d₀ : RespData l) (δ b ζm s₁ : ℝ) (k : ℕ) (u f : ℝ) (I J : Finset (Site l)) : ℝ :=
  pair_W δ (zetaRamp ζm s₁ f) b k (Real.exp (-(f - u) / 2) * rhoPair d₀ I J)

variable {ds : ℕ → RespData l} {n : ℕ} {s : ℕ → ℝ} {f : ℝ}

/-- `√h_i = e^{−(s_i − u)/2}√h_u` at the nodes of a window. -/
theorem Pair_Times.pair_sqrt (T : Pair_Times ds n s f) {i : ℕ} (hi : i ≤ n)
    (hm : (ds 0).m = (ds i).m) :
    Real.sqrt (ds i).h = Real.exp (-(s i - s 0) / 2) * Real.sqrt (ds 0).h := by
  have e : (ds i).h = Real.exp (-(s i - s 0) / 2) ^ 2 * (ds 0).h := by
    rw [RespData.h, RespData.h, T.β i hi, hm, ← Real.exp_natCast_mul]
    push_cast
    rw [show 2 * (-(s i - s 0) / 2) = -(s i - s 0) by ring]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- The distance at the mesh point from the distance at a node. -/
theorem Pair_Times.pair_rho (T : Pair_Times ds n s f) {i : ℕ} (hi : i ≤ n)
    (hm : (ds 0).m = (ds i).m) (I J : Finset (Site l)) :
    Real.exp (-(f - s 0) / 2) * rhoPair (ds 0) I J =
      Real.exp (-(f - s i) / 2) * rhoPair (ds i) I J := by
  rw [pair_rhoPair_scale (ds 0) (ds i) (Real.exp_pos _).le (T.pair_sqrt hi hm), ← mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- §14.9: the test weight at `f` is at most `e^{−k(f − s_i)/2}` times the weight at the node
`s_i`. -/
theorem Pair_Times.pair_test_node (T : Pair_Times ds n s f) {δ b ζm : ℝ} (s₁ : ℝ) (k : ℕ)
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hb : 0 ≤ b) {i : ℕ} (hi : i ≤ n) (hm : (ds 0).m = (ds i).m)
    (I J : Finset (Site l)) :
    pair_test (ds 0) δ b ζm s₁ k (s 0) f I J ≤ Real.exp (-(k * (f - s i) / 2)) *
      pair_W δ (zetaRamp ζm s₁ (s i)) b k (rhoPair (ds i) I J) := by
  rw [pair_test, T.pair_rho hi hm]
  exact pair_W_decline hδ hζ hb (T.le i hi) (pair_rhoPair_nonneg _ _ _)

/-- §14.9, the cost of the next mesh point: the weight at the node `s_i` is at most `1.01` times the
test weight at `f` when `(f − s_i)(k + (δ₁ρ)^b)/2 ≤ 1/101`. -/
theorem Pair_Times.pair_test_mesh (T : Pair_Times ds n s f) {δ b ζm : ℝ} (s₁ : ℝ) (k : ℕ)
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hb : 0 ≤ b) (hb1 : b ≤ 1) {i : ℕ} (hi : i ≤ n)
    (hm : (ds 0).m = (ds i).m) {I J : Finset (Site l)}
    (hmesh : (f - s i) / 2 * (k + (δ * rhoPair (ds i) I J) ^ b) ≤ 1 / 101) :
    pair_W δ (zetaRamp ζm s₁ (s i)) b k (rhoPair (ds i) I J) ≤
      1.01 * pair_test (ds 0) δ b ζm s₁ k (s 0) f I J := by
  have hr := pair_rhoPair_nonneg (ds i) I J
  set r := rhoPair (ds i) I J with hrd
  have hfs : 0 ≤ (f - s i) / 2 := by linarith [T.le i hi]
  obtain ⟨hz1, -⟩ := pair_zeta_rate hζ s₁ (T.le i hi)
  have hz0 : 0 ≤ zetaRamp ζm s₁ (s i) :=
    le_min zero_le_one (mul_nonneg hζ (Real.exp_pos _).le)
  have hz2 : zetaRamp ζm s₁ (s i) ≤ 1 := min_le_left _ _
  rw [pair_test, T.pair_rho hi hm]
  refine (pair_W_unscale hδ hz0 hz1 hb (Real.exp_pos (-(f - s i) / 2)) hr).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pair_W_nonneg hδ (mul_nonneg (Real.exp_pos _).le hr))
  have e1 : (Real.exp (-(f - s i) / 2) ^ k)⁻¹ = Real.exp (k * ((f - s i) / 2)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (-(f - s i) / 2) ^ b = Real.exp (-((f - s i) / 2 * b)) := by
    rw [← Real.exp_mul]; congr 1; ring
  have h1 : 1 - Real.exp (-(f - s i) / 2) ^ b ≤ (f - s i) / 2 := by
    rw [e2]
    have := Real.add_one_le_exp (-((f - s i) / 2 * b))
    nlinarith
  have h2 : (δ * zetaRamp ζm s₁ (s i) * r) ^ b ≤ (δ * r) ^ b := by
    refine Real.rpow_le_rpow (by positivity) ?_ hb
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ hz2) hr
  have h3 : 0 ≤ (δ * zetaRamp ζm s₁ (s i) * r) ^ b := Real.rpow_nonneg (by positivity) _
  rw [e1, ← Real.exp_add]
  have h4 : k * ((f - s i) / 2) + (1 - Real.exp (-(f - s i) / 2) ^ b) *
      (δ * zetaRamp ζm s₁ (s i) * r) ^ b ≤ 1 / 101 := by
    refine le_trans ?_ hmesh
    have := mul_le_mul h1 h2 h3 hfs
    linarith
  refine (Real.exp_le_exp.2 h4).trans ?_
  have h5 := Real.add_one_le_exp (-(1 / 101) : ℝ)
  rw [Real.exp_neg] at h5
  have h6 := Real.exp_pos (1 / 101 : ℝ)
  have h7 : (-(1 / 101) + 1) * Real.exp (1 / 101 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h5 h6.le
    rwa [inv_mul_cancel₀ h6.ne'] at this
  linarith

/-- §14.9: a rectangle eligible at a node is eligible at the mesh point `f`, where the sides are at
most `ℓ_f = e^{(f − u)/2}ℓ_u`. -/
theorem Pair_Times.pair_eligible (T : Pair_Times ds n s f) {i : ℕ} (hi : i ≤ n)
    (hm : (ds 0).m = (ds i).m) (hh : 0 < (ds 0).h) {I : Finset (Site l)}
    (hI : Pair_Rect (ds i) 1 I) : Pair_Rect (ds 0) (Real.exp ((f - s 0) / 2)) I := by
  refine pair_rect_mono ?_ hI
  have hs := Real.sqrt_pos.2 hh
  rw [T.pair_sqrt hi hm, div_le_div_iff₀ (by positivity) hs, one_mul, ← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left hs.le (Real.one_le_exp ?_)
  linarith [T.le i hi]

/-- §14.9: in a pair window, of length at most `100/k` with `k ≥ 200`, a rectangle eligible at `f`
has sides at most `3ℓ_i/2` at every node, since `ℓ_f/ℓ_i ≤ e^{1/4}`. -/
theorem Pair_Times.pair_sides (T : Pair_Times ds n s f) {k : ℕ} (hk : 200 ≤ k)
    (hlen : k * (f - s 0) ≤ 100) {i : ℕ} (hi : i ≤ n) (hm : (ds 0).m = (ds i).m)
    (hh : 0 < (ds 0).h) {I : Finset (Site l)}
    (hI : Pair_Rect (ds 0) (Real.exp ((f - s 0) / 2)) I) : Pair_Rect (ds i) (3 / 2) I := by
  refine pair_rect_mono ?_ hI
  have hs := Real.sqrt_pos.2 hh
  have hk' : (200 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ f - s 0 := by linarith [T.ge i hi, T.le i hi]
  have h1 : (f - s i) / 2 ≤ 1 / 4 := by
    have h2 : 200 * (f - s 0) ≤ 100 := (mul_le_mul_of_nonneg_right hk' h0).trans hlen
    linarith [T.ge i hi]
  have h3 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
    have h5 := Real.add_one_le_exp (-(1 / 4) : ℝ)
    rw [Real.exp_neg] at h5
    have h6 := Real.exp_pos (1 / 4 : ℝ)
    have h7 := mul_le_mul_of_nonneg_right h5 h6.le
    rw [inv_mul_cancel₀ h6.ne'] at h7
    linarith
  rw [T.pair_sqrt hi hm, div_le_div_iff₀ hs (by positivity), ← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  refine le_trans (Real.exp_le_exp.2 ?_) h3
  linarith

/-- §14.9: the pairs eligible at `f` with the test weight at `f` are admissible at every node of the
window, as (14.19) [wa:bounds] asks. -/
theorem Pair_Times.pair_adm_test (T : Pair_Times ds n s f) {δ b ζm : ℝ} (s₁ : ℝ) {k : ℕ}
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hb : 0 ≤ b) (hk : 200 ≤ k) (hlen : k * (f - s 0) ≤ 100)
    (hm : ∀ i ≤ n, (ds 0).m = (ds i).m) (hh : 0 < (ds 0).h) {I J : Finset (Site l)}
    (hI : Pair_Rect (ds 0) (Real.exp ((f - s 0) / 2)) I)
    (hJ : Pair_Rect (ds 0) (Real.exp ((f - s 0) / 2)) J) :
    pair_adm ds n δ b (fun i => zetaRamp ζm s₁ (s i)) k I J
      (pair_test (ds 0) δ b ζm s₁ k (s 0) f I J) := by
  refine ⟨pair_W_nonneg hδ (mul_nonneg (Real.exp_pos _).le (pair_rhoPair_nonneg _ _ _)),
    fun i hi => ⟨T.pair_sides hk hlen hi (hm i hi) hh hI, T.pair_sides hk hlen hi (hm i hi) hh hJ,
      ((T.pair_test_node s₁ k hδ hζ hb hi (hm i hi) I J).trans ?_).trans pair_W_le_H⟩⟩
  refine mul_le_of_le_one_left (pair_W_nonneg hδ (pair_rhoPair_nonneg _ _ _))
    (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ (k : ℝ) * (f - s i) := mul_nonneg (Nat.cast_nonneg k) (by linarith [T.le i hi])
  linarith

/-- The growth of the frozen norm, §14.9: `(β_u/β_n)^{1/2} = e^{(s_n − u)/2}`. -/
theorem Pair_Times.pair_growth (T : Pair_Times ds n s f) (hβ : 0 < (ds 0).β) :
    Real.sqrt ((ds 0).β / (ds n).β) = Real.exp ((s n - s 0) / 2) := by
  have e : (ds 0).β / (ds n).β = Real.exp ((s n - s 0) / 2) ^ 2 := by
    rw [T.β n le_rfl, ← Real.exp_natCast_mul]
    push_cast
    rw [show 2 * ((s n - s 0) / 2) = s n - s 0 by ring, Real.exp_neg]
    have := Real.exp_pos (s n - s 0)
    field_simp
  rw [e, Real.sqrt_sq (Real.exp_pos _).le]

end Time

/-! ### (14.20) [wa:detect] over a window -/

section Window

/-- (14.20) [wa:detect] on pairs, with the constant `1/2`. The window `s_0 = u, …, s_n` has length
at most `100/k` up to the mesh point `f`, `A ≤ κA_u`, `A_u ≤ e^{.0095(s_n − u)}A_s` for the capacity
`A₀`, and `ϑ = (1 + log M)/√K` satisfies `A_u^{2.2}ϑ ≤ θ₀`. The pair bounds at `u` hold with the
ratio `r`, where `r ≤ 1/128` on a truncated window and `r ≤ 1` on a window with
`k(f − u) ≥ 10`. If the pair bound of `I, J` fails at `s_n` with the capacity `A_s`, and `f` is the
next point of a fine mesh, then for `Z = w₁(ρ_IJ(f))` the matrix
`Z(D_nC_nD_n − C_u − ΣΔ_iD_iC_i𝒱_iC_iD_i)` is at least `A_u^{2.2}/2` on test vectors supported in
`I` and `J`. -/
theorem pair_detect_pair (C₀ a δ CM R κ : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hR : 1 ≤ R)
    (hκ : 1 ≤ κ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ (l : ℕ) [NeZero l] (ds : ℕ → RespData l) (n : ℕ) (M b ζm s₁ : ℝ) (k : ℕ)
      (A : ℝ) (Δ s : ℕ → ℝ) (f Au As r : ℝ),
      Pair_Window ds n C₀ a M δ b (fun i => zetaRamp ζm s₁ (s i)) k CM A R →
      Pair_Times ds n s f → (∀ i < n, 0 ≤ Δ i) → ∑ i ∈ Finset.range n, Δ i ≤ R → 0 ≤ ζm →
      200 ≤ k → k * (f - s 0) ≤ 100 → 1 ≤ Au → 0 ≤ As → A ≤ κ * Au →
      Au ≤ Real.exp (0.0095 * (s n - s 0)) * As → 0 ≤ r →
      (r ≤ 1 / 128 ∨ r ≤ 1 ∧ 10 ≤ k * (f - s 0)) →
      Au ^ (2.2 : ℝ) * ((1 + Real.log M) / Real.sqrt (ds 0).m) ≤ θ₀ →
      (∀ I' J', Pair_Rect (ds 0) 1 I' → Pair_Rect (ds 0) 1 J' → MixLe (ds 0).mass
        (((pair_W δ (zetaRamp ζm s₁ (s 0)) b k (rhoPair (ds 0) I' J') : ℝ) : ℂ) •
          (restr J' * (ds 0).C * restr I')) (r * Au ^ (2.2 : ℝ))) →
      ∀ I J, Pair_Rect (ds n) 1 I → Pair_Rect (ds n) 1 J →
      (f - s n) / 2 * (k + (δ * rhoPair (ds n) I J) ^ b) ≤ 1 / 101 →
      ¬ MixLe (ds n).mass (((pair_W δ (zetaRamp ζm s₁ (s n)) b k (rhoPair (ds n) I J) : ℝ) : ℂ) •
        (restr J * (ds n).C * restr I)) (As ^ (2.2 : ℝ)) →
      Pair_Wit (ds 0).mass (((pair_test (ds 0) δ b ζm s₁ k (s 0) f I J : ℝ) : ℂ) •
        (ratioDiag (ds 0) (ds n) * (ds n).C * ratioDiag (ds 0) (ds n) - (ds 0).C -
          ∑ i ∈ Finset.range n, (Δ i : ℂ) • pair_dr (ds 0) (ds i))) I J 0
        (Au ^ (2.2 : ℝ) / 2) := by
  obtain ⟨C, hC, hdr⟩ := pair_window_drift C₀ a δ CM R hC₀ ha hR
  have hκ0 : 0 < κ := by linarith
  refine ⟨1 / (4 * C * κ ^ 5), by positivity, ?_⟩
  intro l _ ds n M b ζm s₁ k A Δ s f Au As r W T hΔ hΔs hζ hk hlen hAu hAs hAκ hcap hr hrr hθ hinit
    I J hI hJ hmesh hcontact
  have P := W.par 0 (Nat.zero_le n)
  have S0 := W.state 0 (Nat.zero_le n)
  have Sn := W.state n le_rfl
  have hh0 : 0 < (ds 0).h := div_pos S0.root.1 S0.root.2.1
  have hc0 := (pair_ward (ds 0) S0.root).2.1
  have hδ := P.δ_pos.le
  have hb := P.b_pos.le
  have hAu0 : 0 < Au := by linarith
  have hA0 : 0 < A := by linarith [S0.A_ge]
  have hU : 0 < Au ^ (2.2 : ℝ) := Real.rpow_pos_of_pos hAu0 _
  have hIf := T.pair_eligible le_rfl (W.m_eq n le_rfl) hh0 hI
  have hJf := T.pair_eligible le_rfl (W.m_eq n le_rfl) hh0 hJ
  have hadm := T.pair_adm_test s₁ hδ hζ hb hk hlen W.m_eq hh0 hIf hJf
  have hnode := T.pair_test_node s₁ k hδ hζ hb (Nat.zero_le n) rfl I J
  have hτ : 0 ≤ s n - s 0 := by linarith [T.ge n le_rfl]
  have hf : 0 ≤ (k : ℝ) * (f - s 0) :=
    mul_nonneg (Nat.cast_nonneg k) (by linarith [T.le n le_rfl])
  refine pair_detect_pair_core S0.root Sn.root (W.m_eq n le_rfl) S0.ell_ge hδ P.ζ_nonneg hb
    (hadm.2 0 (Nat.zero_le n)).1 (hadm.2 0 (Nat.zero_le n)).2.1 hadm.1 (Real.exp_pos _).le hr hU
    hnode (T.pair_test_mesh s₁ k hδ hζ hb P.b_lt.le le_rfl (W.m_eq n le_rfl) hmesh) hinit ?_ ?_
    hcontact ?_
  · rcases hrr with h | ⟨h, h'⟩
    · have h1 : Real.exp (-(k * (f - s 0) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith [Real.exp_pos (-(k * (f - s 0) / 2))]
    · have h1 : Real.exp (-(k * (f - s 0) / 2)) ≤ 1 / 128 := by
        refine (Real.exp_le_exp.2 (by linarith : _ ≤ (-5 : ℝ))).trans ?_
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have h2 := Real.exp_one_gt_d9
        calc (128 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith
          _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (-(k * (f - s 0) / 2))]
  · rw [T.pair_growth S0.root.1]
    calc Au ^ (2.2 : ℝ) ≤ (Real.exp (0.0095 * (s n - s 0)) * As) ^ (2.2 : ℝ) :=
          Real.rpow_le_rpow hAu0.le hcap (by norm_num)
      _ = Real.exp (0.0095 * (s n - s 0) * 2.2) * As ^ (2.2 : ℝ) := by
          rw [Real.mul_rpow (Real.exp_pos _).le hAs, ← Real.exp_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hAs _)
          linarith
  · refine pair_mix_le hc0 ((hdr l ds n M b _ k A Δ W hΔ hΔs).2.2 I J _ hadm).1 ?_
    set θ := (1 + Real.log M) / Real.sqrt (ds 0).m with hθd
    have hlog : 0 < Real.log M := Real.log_pos S0.M_gt
    have hθ0 : 0 ≤ θ := by positivity
    have h1 : A ^ (4.4 : ℝ) ≤ κ ^ 5 * (Au ^ (2.2 : ℝ) * Au ^ (2.2 : ℝ)) := by
      calc A ^ (4.4 : ℝ) ≤ (κ * Au) ^ (4.4 : ℝ) := Real.rpow_le_rpow hA0.le hAκ (by norm_num)
        _ = κ ^ (4.4 : ℝ) * Au ^ (4.4 : ℝ) := Real.mul_rpow hκ0.le hAu0.le
        _ ≤ κ ^ 5 * Au ^ (4.4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
        _ = _ := by rw [← Real.rpow_add hAu0]; norm_num
    rw [le_div_iff₀ (by positivity)] at hθ
    calc C * A ^ (4.4 : ℝ) * θ ≤ C * (κ ^ 5 * (Au ^ (2.2 : ℝ) * Au ^ (2.2 : ℝ))) * θ := by gcongr
      _ = Au ^ (2.2 : ℝ) / 4 * (Au ^ (2.2 : ℝ) * θ * (4 * C * κ ^ 5)) := by ring
      _ ≤ Au ^ (2.2 : ℝ) / 4 * 1 := by gcongr
      _ = _ := mul_one _

/-- (14.20) [wa:detect] for the global bound. There are `ε₀, θ₀ > 0` and a floor `B₀`, which depend
on the constants of the window, on `δ₁` and on `k ≥ 5`, such that for `A_u ≥ B₀`, `A ≤ κA_u`,
`A_u ≤ e^{.0095(s_n − u)}A_s` and `(1 + log M)/√K ≤ θ₀` the following holds. If the global bound
holds at `u` with the ratio `r`, where `r ≤ 1/2` on a truncated window and `r ≤ 1` on a window
with `s_n − u ≥ 2`, and fails at `s_n` with the capacity `A_s`, then there are two rectangles
`B, B'` of the list, of mass at most `9A_u²/4`, and test vectors supported in them with nonzero
densities at least `ε₀A_u³`, on which the matrix `D_nC_nD_n − C_u − ΣΔ_iD_iC_i𝒱_iC_iD_i` is at least
`A_u²/400000`. -/
theorem pair_detect_global (C₀ a δ CM R κ : ℝ) (k : ℕ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hR : 1 ≤ R)
    (hκ : 1 ≤ κ) (hδ : 0 < δ) (hk : 5 ≤ k) :
    ∃ ε₀ B₀ θ₀ : ℝ, 0 < ε₀ ∧ 1 ≤ B₀ ∧ 0 < θ₀ ∧
      ∀ (l : ℕ) [NeZero l] (ds : ℕ → RespData l) (n : ℕ) (M b : ℝ) (ζ : ℕ → ℝ)
      (A : ℝ) (Δ s : ℕ → ℝ) (f Au As r : ℝ), Pair_Window ds n C₀ a M δ b ζ k CM A R →
      Pair_Times ds n s f → (∀ i < n, 0 ≤ Δ i) → ∑ i ∈ Finset.range n, Δ i ≤ R →
      B₀ ≤ Au → 0 ≤ As → A ≤ κ * Au → Au ≤ Real.exp (0.0095 * (s n - s 0)) * As →
      (r ≤ 1 / 2 ∨ r ≤ 1 ∧ 2 ≤ s n - s 0) →
      (1 + Real.log M) / Real.sqrt (ds 0).m ≤ θ₀ →
      MixLe (ds 0).mass (ds 0).C (r * Au ^ 2) → ¬ MixLe (ds n).mass (ds n).C (As ^ 2) →
      ∃ B B', B ∈ pair_list l ∧ B' ∈ pair_list l ∧ Pair_Rect (ds 0) Au B ∧
        Pair_Rect (ds 0) Au B' ∧ ∑ x ∈ B, (ds 0).mass x ≤ 9 / 4 * Au ^ 2 ∧
        ∑ x ∈ B', (ds 0).mass x ≤ 9 / 4 * Au ^ 2 ∧
        Pair_Wit (ds 0).mass
          (ratioDiag (ds 0) (ds n) * (ds n).C * ratioDiag (ds 0) (ds n) - (ds 0).C -
            ∑ i ∈ Finset.range n, (Δ i : ℂ) • pair_dr (ds 0) (ds i)) B B' (ε₀ * Au ^ 3)
          (Au ^ 2 / 400000) := by
  obtain ⟨C, hC, hdr⟩ := pair_window_drift C₀ a δ CM R hC₀ ha hR
  have hκ0 : 0 < κ := by linarith
  have hR0 : 0 < R := by linarith
  set F := 2 * 10 ^ 7 * R ^ (k + 1) * κ ^ 3 / δ ^ k with hF
  have hF0 : 0 < F := by positivity
  refine ⟨(1 / (2 * 10 ^ 6 * R * κ)) ^ 3, 1 + F ^ 2, 1 / (331776 * C * κ ^ 2), by positivity,
    by nlinarith [sq_nonneg F], by positivity, ?_⟩
  intro l _ ds n M b ζ A Δ s f Au As r W T hΔ hΔs hB hAs hAκ hcap hrr hθ hinit hcontact
  have S0 := W.state 0 (Nat.zero_le n)
  have hh0 : 0 < (ds 0).h := div_pos S0.root.1 S0.root.2.1
  have hc0 := (pair_ward (ds 0) S0.root).2.1
  have hAu : 1 ≤ Au := by nlinarith [sq_nonneg F]
  have hAu0 : 0 < Au := by linarith
  have hA0 : 0 < A := by linarith [S0.A_ge]
  have hfloor : 2 * 10 ^ 7 * R ^ (k + 1) * κ ^ 3 * Au ^ (4.2 : ℝ) ≤ (δ * Au) ^ k := by
    have h1 : F ≤ Au ^ (0.8 : ℝ) := by
      calc F = Real.sqrt (F ^ 2) := (Real.sqrt_sq hF0.le).symm
        _ ≤ Real.sqrt Au := Real.sqrt_le_sqrt (by linarith)
        _ = Au ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Au
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hAu (by norm_num)
    have h2 : Au ^ (0.8 : ℝ) * Au ^ (4.2 : ℝ) = Au ^ 5 := by
      rw [← Real.rpow_add hAu0, ← Real.rpow_natCast]; norm_num
    have h3 : 2 * 10 ^ 7 * R ^ (k + 1) * κ ^ 3 = F * δ ^ k := by rw [hF]; field_simp
    rw [h3, mul_pow]
    calc F * δ ^ k * Au ^ (4.2 : ℝ) = δ ^ k * (F * Au ^ (4.2 : ℝ)) := by ring
      _ ≤ δ ^ k * (Au ^ (0.8 : ℝ) * Au ^ (4.2 : ℝ)) := by gcongr
      _ = δ ^ k * Au ^ 5 := by rw [h2]
      _ ≤ _ := by gcongr
  have hgrow : (r + 1 / 2) * Au ^ 2 ≤ Real.sqrt ((ds 0).β / (ds n).β) * As ^ 2 := by
    rw [T.pair_growth S0.root.1]
    have hτ : 0 ≤ s n - s 0 := by linarith [T.ge n le_rfl]
    have h1 : r + 1 / 2 ≤ Real.exp (0.481 * (s n - s 0)) := by
      have := Real.add_one_le_exp (0.481 * (s n - s 0))
      rcases hrr with h | ⟨h, h'⟩
      · linarith
      · linarith
    calc (r + 1 / 2) * Au ^ 2 ≤ Real.exp (0.481 * (s n - s 0)) *
          (Real.exp (0.0095 * (s n - s 0)) * As) ^ 2 :=
          mul_le_mul h1 (pow_le_pow_left₀ hAu0.le hcap 2) (by positivity) (by positivity)
      _ = Real.exp (0.481 * (s n - s 0)) * Real.exp (0.0095 * (s n - s 0)) ^ 2 * As ^ 2 := by ring
      _ = _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  have hD : MixLe (ds 0).mass (∑ i ∈ Finset.range n, (Δ i : ℂ) • pair_dr (ds 0) (ds i))
      (Au ^ 2 / 331776) := by
    refine pair_mix_le hc0 (hdr l ds n M b ζ k A Δ W hΔ hΔs).1 ?_
    set θ := (1 + Real.log M) / Real.sqrt (ds 0).m with hθd
    have hlog : 0 < Real.log M := Real.log_pos S0.M_gt
    have hθ0 : 0 ≤ θ := by positivity
    rw [le_div_iff₀ (by positivity)] at hθ
    calc C * A ^ 2 * θ ≤ C * (κ * Au) ^ 2 * θ := by gcongr
      _ = Au ^ 2 / 331776 * (θ * (331776 * C * κ ^ 2)) := by ring
      _ ≤ Au ^ 2 / 331776 * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨B, B', h1, h2, h3⟩ := pair_detect_global_core W.pair_ends hδ
    (W.par 0 (Nat.zero_le n)).ζ_nonneg (W.par n le_rfl).ζ_nonneg (by omega) hA0.le hκ hAu hAκ hfloor
    hinit hgrow hcontact hD
  have hy : ∀ x, 0 ≤ (ds 0).y x ∧ (ds 0).y x ≤ 3 / 2 := fun x =>
    ⟨by linarith [S0.y_ge x], S0.y_le x⟩
  refine ⟨B, B', h1.pair_mem_list, h2.pair_mem_list, h1, h2, pair_rect_mass_scaled hh0 hy hAu0 h1,
    pair_rect_mass_scaled hh0 hy hAu0 h2, ?_⟩
  rw [show (1 / (2 * 10 ^ 6 * R * κ)) ^ 3 * Au ^ 3 = (Au / (2 * 10 ^ 6 * R * κ)) ^ 3 by ring]
  exact h3

end Window

end Anderson2D.Stage
