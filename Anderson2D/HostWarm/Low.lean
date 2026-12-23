module

public import Anderson2D.Assign.Defs
public import Anderson2D.Growth.Schedule
public import Anderson2D.Host.Entrance

/-!
# The passive diagonal on the host

(27.11) [low:C:11] and (28.10) [low:M:10].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Growth (LowC11)

noncomputable section

namespace Anderson2D.Assign

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-! ### The dyadic sum (15.6) [co:dyad] at power one -/

/-- (15.6) [co:dyad] at power one, cut at `J`:
`(1 + t²)^{-1/2} ≤ 4 (Σ_{j ≤ J} 2^j/(t² + 4^j) + 2^{-J})`. -/
private theorem low_scalar (t : ℝ) (J : ℕ) :
    (1 + t ^ 2) ^ (-1 / 2 : ℝ) ≤
      4 * ((∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j / (t ^ 2 + ((2 : ℝ) ^ j) ^ 2)) +
        (1 / 2) ^ J) := by
  obtain ⟨hs, hlo, -⟩ := dyad_scalar (p := 1) one_pos (by norm_num) t
  have e1 : ∀ j : ℕ, (2 : ℝ) ^ ((2 - 1 : ℝ) * j) = 2 ^ j := fun j => by
    rw [show (2 - 1 : ℝ) * j = j by ring, Real.rpow_natCast]
  have e2 : ∀ j : ℕ, (4 : ℝ) ^ j = (2 ^ j) ^ 2 := fun j => by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [e1, e2] at hs hlo
  have e3 : (2 : ℝ) ^ (-((1 : ℝ) + 1)) = 1 / 4 := by
    rw [Real.rpow_neg two_pos.le, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [e3] at hlo
  have htail : ∑' j : ℕ, (2 : ℝ) ^ (j + (J + 1)) / (t ^ 2 + (2 ^ (j + (J + 1))) ^ 2) ≤
      (1 / 2) ^ J := by
    have hb : ∀ j : ℕ, (2 : ℝ) ^ (j + (J + 1)) / (t ^ 2 + (2 ^ (j + (J + 1))) ^ 2) ≤
        (1 / 2) ^ j * (1 / 2) ^ (J + 1) := by
      intro j
      rw [← pow_add, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith [sq_nonneg t]
    have hgeo : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * (1 / 2) ^ (J + 1))
        (2 * (1 / 2) ^ (J + 1)) := hasSum_geometric_two.mul_right _
    refine (hasSum_le hb ((summable_nat_add_iff (J + 1)).2 hs).hasSum hgeo).trans_eq ?_
    rw [pow_succ]
    ring
  rw [← hs.sum_add_tsum_nat_add (J + 1)] at hlo
  linarith

/-- For a Hermitian `A` there is a positive square root of `((A − i)⁻¹)* (A − i)⁻¹` whose
diagonal entries are at most four times the dyadic sum up to `J` of the diagonal entries of
`Im (A − 2^j i)⁻¹`, plus `2^{-J}`: (15.6) [co:dyad] at power one. -/
private theorem low_dyadic {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
      P * P = ((A - Complex.I • (1 : Matrix ι ι ℂ))⁻¹)ᴴ *
        (A - Complex.I • (1 : Matrix ι ι ℂ))⁻¹ ∧
      ∀ (x : ι) (J : ℕ) (b : ℝ), (∀ j ≤ J, ((A - (Complex.I * (((2 : ℝ) ^ j : ℝ) : ℂ)) •
          (1 : Matrix ι ι ℂ))⁻¹ x x).im ≤ b) →
        (P x x).re ≤ 4 * (((J : ℝ) + 1) * b + (1 / 2) ^ J) := by
  classical
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set lam : ι → ℝ := hA.eigenvalues with hlam
  set F : (ι → ℂ) → Matrix ι ι ℂ := fun f => U * diagonal f * Uᴴ with hF
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hmul : ∀ f g : ι → ℂ, F f * F g = F (fun i => f i * g i) := by
    intro f g
    simp only [hF]
    rw [show U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) =
        U * (diagonal f * (Uᴴ * U) * diagonal g) * Uᴴ by simp only [Matrix.mul_assoc],
      hUU, Matrix.mul_one, diagonal_mul_diagonal]
  have h1 : F (fun _ => 1) = 1 := by simp only [hF, diagonal_one, Matrix.mul_one, hUU']
  have hAF : A = F (fun i => (lam i : ℂ)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hshift : ∀ c : ℂ, A - c • 1 = F (fun i => (lam i : ℂ) - c) := by
    intro c
    have e : diagonal (fun i => (lam i : ℂ) - c) =
        diagonal (fun i => (lam i : ℂ)) - c • (1 : Matrix ι ι ℂ) := by
      ext a b
      by_cases h : a = b
      · subst h
        simp
      · simp [h]
    conv_lhs => rw [hAF]
    simp only [hF]
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU']
  have hinv : ∀ c : ℂ, (∀ i, (lam i : ℂ) - c ≠ 0) →
      (A - c • 1)⁻¹ = F (fun i => ((lam i : ℂ) - c)⁻¹) := by
    intro c hc
    refine inv_eq_right_inv ?_
    rw [hshift, hmul, ← h1]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hc i)
  have hne : ∀ μ : ℝ, μ ≠ 0 → ∀ i, (lam i : ℂ) - Complex.I * (μ : ℂ) ≠ 0 := by
    intro μ hμ i h
    exact hμ (by simpa using congrArg Complex.im h)
  have hentry : ∀ (f : ι → ℂ) (x : ι), F f x x = ∑ i, ((‖U x i‖ ^ 2 : ℝ) : ℂ) * f i := by
    intro f x
    simp only [hF, Matrix.mul_apply (M := U * diagonal f), mul_diagonal, conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
    ring
  have hw : ∀ x, ∑ i, ‖U x i‖ ^ 2 = 1 := by
    intro x
    have h := hentry (fun _ => 1) x
    rw [h1, one_apply_eq] at h
    simp only [mul_one] at h
    exact_mod_cast h.symm
  set s : ι → ℂ := fun i => (((1 + lam i ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) with hs
  refine ⟨F s, ?_, ?_, ?_⟩
  · refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
    exact Complex.zero_le_real.2 (Real.rpow_nonneg (by positivity) _)
  · have hne1 : ∀ i, (lam i : ℂ) - Complex.I ≠ 0 := fun i => by
      simpa using hne 1 one_ne_zero i
    rw [hinv Complex.I hne1]
    have hstar : (F (fun i => ((lam i : ℂ) - Complex.I)⁻¹))ᴴ =
        F (fun i => ((lam i : ℂ) + Complex.I)⁻¹) := by
      simp only [hF, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
        Matrix.mul_assoc]
      congr 3
      funext i
      simp [sub_neg_eq_add]
    rw [hstar, hmul, hmul]
    congr 1
    funext i
    simp only [hs]
    have hsq : (1 + lam i ^ 2) ^ (-1 / 2 : ℝ) * (1 + lam i ^ 2) ^ (-1 / 2 : ℝ) =
        (1 + lam i ^ 2)⁻¹ := by
      rw [← Real.rpow_add (by positivity), show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num,
        Real.rpow_neg_one]
    rw [← Complex.ofReal_mul, hsq, ← mul_inv]
    push_cast
    congr 1
    rw [show ((lam i : ℂ) + Complex.I) * ((lam i : ℂ) - Complex.I) =
      (lam i : ℂ) ^ 2 - Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  · intro x J b hb
    have hre : ∀ μ : ℝ, μ ≠ 0 → ((A - (Complex.I * (μ : ℂ)) • 1)⁻¹ x x).im =
        ∑ i, ‖U x i‖ ^ 2 * (μ / (lam i ^ 2 + μ ^ 2)) := by
      intro μ hμ
      rw [hinv _ (hne μ hμ), hentry, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.im_ofReal_mul]
      congr 1
      simp [Complex.inv_im, Complex.normSq_apply, sq]
    have hPx : (F s x x).re = ∑ i, ‖U x i‖ ^ 2 * (1 + lam i ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [hentry, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_ofReal_mul]
      simp only [hs, Complex.ofReal_re]
    rw [hPx]
    calc ∑ i, ‖U x i‖ ^ 2 * (1 + lam i ^ 2) ^ (-1 / 2 : ℝ)
        ≤ ∑ i, ‖U x i‖ ^ 2 * (4 * ((∑ j ∈ Finset.range (J + 1),
            (2 : ℝ) ^ j / (lam i ^ 2 + ((2 : ℝ) ^ j) ^ 2)) + (1 / 2) ^ J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (low_scalar _ _) (sq_nonneg _)
      _ = 4 * ((∑ j ∈ Finset.range (J + 1), ∑ i, ‖U x i‖ ^ 2 *
            ((2 : ℝ) ^ j / (lam i ^ 2 + ((2 : ℝ) ^ j) ^ 2))) +
            (1 / 2) ^ J * ∑ i, ‖U x i‖ ^ 2) := by
          rw [Finset.sum_comm, Finset.mul_sum Finset.univ, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ ≤ 4 * (((J : ℝ) + 1) * b + (1 / 2) ^ J) := by
          rw [hw, mul_one]
          gcongr
          refine (Finset.sum_le_card_nsmul _ _ b fun j hj => ?_).trans_eq (by simp)
          rw [← hre _ (by positivity)]
          exact hb j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-! ### The passive resolvent -/

/-- The passive algebra before (27.11) [low:C:11] at a field `ν` with `Im ν > 0` and a Hermitian
`H`: with `R = diag √(β Im ν)` there is a Hermitian `A` with `(A − i)⁻¹ = R G R`, and for every
`μ > 0` the diagonal of `Im (A − iμ)⁻¹` and, for `N_μ` of Proposition 7, that of `N_μ` are
`β Im ν Im G_μ`, where `G_μ = (H − β[Re ν + iμ Im ν])⁻¹`. -/
private theorem low_passive {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {ν : Site l → ℂ} (hν : ∀ x, 0 < (ν x).im)
    (K : ℝ) :
    ∃ A : Matrix (Site l) (Site l) ℂ, A.IsHermitian ∧
      (A - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ =
        Rmat (Host.resp K β H ν) * (Host.resp K β H ν).G * Rmat (Host.resp K β H ν) ∧
      ∀ μ : ℝ, 0 < μ → ∀ x,
        ((A - (Complex.I * (μ : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im =
            β * (ν x).im * (Host.green H β (fun z => ⟨(ν z).re, μ * (ν z).im⟩) x x).im ∧
          (passiveN (Host.resp K β H ν).C μ x x).re =
            β * (ν x).im * (Host.green H β (fun z => ⟨(ν z).re, μ * (ν z).im⟩) x x).im := by
  set d := Host.resp K β H ν with hd
  set r : Site l → ℝ := fun x => Real.sqrt (β * (ν x).im) with hr
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (mul_pos hβ (hν x))
  have hr2 : ∀ x, r x * r x = β * (ν x).im := fun x =>
    Real.mul_self_sqrt (mul_pos hβ (hν x)).le
  set R : Matrix (Site l) (Site l) ℂ := diagonal fun x => (r x : ℂ) with hR
  set S : Matrix (Site l) (Site l) ℂ := diagonal fun x => (((r x)⁻¹ : ℝ) : ℂ) with hS
  have hRmat : Rmat d = R := rfl
  have hSR : S * R = 1 := by
    rw [hS, hR, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hr0 x).ne', Complex.ofReal_one]
  set B : Matrix (Site l) (Site l) ℂ :=
    H - (β : ℂ) • diagonal (fun x => (((ν x).re : ℝ) : ℂ)) with hB
  set A : Matrix (Site l) (Site l) ℂ := S * B * S with hAdef
  have hSh : Sᴴ = S := by
    rw [hS, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hBh : Bᴴ = B := by
    rw [hB, conjTranspose_sub, hH.eq, conjTranspose_smul, diagonal_conjTranspose,
      Complex.star_def, Complex.conj_ofReal]
    congr 3
    funext x
    simp
  have hAh : A.IsHermitian := by
    rw [IsHermitian, hAdef, conjTranspose_mul, conjTranspose_mul, hSh, hBh, Matrix.mul_assoc]
  have hpencil : ∀ μ : ℝ, A - (Complex.I * (μ : ℂ)) • 1 =
      S * fieldPencil H 0 β (fun z => ⟨(ν z).re, μ * (ν z).im⟩) * S := by
    intro μ
    ext a b
    simp only [hAdef, hB, hS, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul,
      mul_diagonal, smul_eq_mul]
    by_cases h : a = b
    · subst h
      simp only [one_apply_eq, diagonal_apply_eq, Complex.ofReal_zero, zero_mul, sub_zero]
      have e : (⟨(ν a).re, μ * (ν a).im⟩ : ℂ) =
          ((ν a).re : ℂ) + Complex.I * ((μ : ℂ) * ((ν a).im : ℂ)) := by
        apply Complex.ext <;> simp
      have hra : (((r a)⁻¹ : ℝ) : ℂ) * ((β : ℂ) * ((ν a).im : ℂ)) * (((r a)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_one]
        congr 1
        rw [← hr2 a]
        have := (hr0 a).ne'
        field_simp
      rw [e]
      linear_combination (Complex.I * (μ : ℂ)) * hra
    · simp [h]
  have hmulinv : ∀ μ : ℝ, 0 < μ → (A - (Complex.I * (μ : ℂ)) • 1) *
      (R * Host.green H β (fun z => ⟨(ν z).re, μ * (ν z).im⟩) * R) = 1 := by
    intro μ hμ
    have hdet : IsUnit (fieldPencil H 0 β (fun z => ⟨(ν z).re, μ * (ν z).im⟩)).det :=
      isUnit_iff_ne_zero.2 (root_det_ne_zero hH hβ fun x => mul_pos hμ (hν x))
    rw [hpencil, Host.green]
    set Q := fieldPencil H 0 β (fun z => ⟨(ν z).re, μ * (ν z).im⟩) with hQ
    calc S * Q * S * (R * Q⁻¹ * R) = S * Q * (S * R) * Q⁻¹ * R := by
          simp only [Matrix.mul_assoc]
      _ = S * (Q * Q⁻¹) * R := by
          rw [hSR, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one, hSR]
  have hentry : ∀ μ : ℝ, 0 < μ → ∀ x, ((A - (Complex.I * (μ : ℂ)) • 1)⁻¹ x x).im =
      β * (ν x).im * (Host.green H β (fun z => ⟨(ν z).re, μ * (ν z).im⟩) x x).im := by
    intro μ hμ x
    rw [inv_eq_right_inv (hmulinv μ hμ), hR, mul_diagonal, diagonal_mul, mul_right_comm,
      ← Complex.ofReal_mul, Complex.im_ofReal_mul, hr2]
  have h1 : (fun z => (⟨(ν z).re, 1 * (ν z).im⟩ : ℂ)) = ν := by
    funext z
    apply Complex.ext <;> simp
  have hI : Complex.I * ((1 : ℝ) : ℂ) = Complex.I := by simp
  have hm1 : (A - Complex.I • 1) * (R * d.G * R) = 1 := by
    have h := hmulinv 1 one_pos
    rw [h1, hI] at h
    exact h
  have hA1 : (A - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ = R * d.G * R :=
    inv_eq_right_inv hm1
  have hC : d.C = R * d.G * R := by
    ext a b
    rw [hR, mul_diagonal, diagonal_mul]
    change (β : ℂ) * (Real.sqrt (ν a).im : ℂ) * d.G a b * (Real.sqrt (ν b).im : ℂ) =
      (r a : ℂ) * d.G a b * (r b : ℂ)
    simp only [hr, Real.sqrt_mul hβ.le, Complex.ofReal_mul]
    have : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    linear_combination (-((Real.sqrt (ν a).im : ℂ) * d.G a b * (Real.sqrt (ν b).im : ℂ))) * this
  have hCinv : d.C⁻¹ = A - Complex.I • 1 := by
    rw [hC]
    exact inv_eq_left_inv hm1
  refine ⟨A, hAh, hA1, fun μ hμ x => ⟨hentry μ hμ x, ?_⟩⟩
  have hpC : passiveC d.C μ = (A - (Complex.I * (μ : ℂ)) • 1)⁻¹ := by
    rw [passiveC, hCinv, sub_sub, ← add_smul]
    congr 3
    push_cast
    ring
  have hN : (passiveN d.C μ x x).re = (passiveC d.C μ x x).im := by
    rw [passiveN, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, Complex.star_def,
      Complex.sub_conj, smul_eq_mul]
    have : (2 * Complex.I)⁻¹ * (((2 * (passiveC d.C μ x x).im : ℝ) : ℂ) * Complex.I) =
        (((passiveC d.C μ x x).im : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [this, Complex.ofReal_re]
  rw [hN, hpC, hentry μ hμ x]

/-! ### The comparison of the fields and the size of `M` -/

/-- For `μ ≥ 1` the fields `Re ν + iμ Im ν` of two values differ by at most `μ` times the
difference of the values. -/
private theorem low_field_sub {μ : ℝ} (hμ : 1 ≤ μ) (a b : ℂ) :
    ‖(⟨a.re, μ * a.im⟩ : ℂ) - ⟨b.re, μ * b.im⟩‖ ≤ μ * ‖a - b‖ := by
  have hμ0 : 0 ≤ μ := by linarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hμ0 (norm_nonneg _))
    two_ne_zero).1 ?_
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  have h : 1 ≤ μ ^ 2 := one_le_pow₀ hμ
  nlinarith [mul_le_mul_of_nonneg_right h (mul_self_nonneg (a.re - b.re))]

/-- `C M^{1901} e^{−M} ≤ 1` for all large `M`. -/
private theorem low_small (C : ℝ) :
    ∀ᶠ M : ℝ in Filter.atTop, C * (M ^ 1901 * Real.exp (-M)) ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1901).const_mul C
  rw [mul_zero] at h
  filter_upwards [(tendsto_order.1 h).2 1 one_pos] with M hM
  exact hM.le

/-- (27.11) [low:C:11], (28.10) [low:M:10] on the host, with a constant that depends on the
passive constant only. -/
theorem host_lowC11 (CP : ℝ) (hCP : 0 < CP) : ∃ C27 δ₀ : ℝ, 0 < C27 ∧
    0 < δ₀ ∧ ∀ (B₀ Cν : ℝ) (Mo : ℕ)
    (Cb Cv : ℕ → ℝ) (am ap : ℝ), 4000 < B₀ → 60 ≤ Mo → 0 < am → am ≤ ap →
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ (L k np : ℕ) [NeZero L] [NeZero np],
    k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k → np = 6 * Host.tileLen L k →
    ∀ (K β δ : ℝ) (w : ℂ), ‖w‖ ≤ Cν → M ^ (9 / 10 : ℝ) ≤ K → K ≤ M ^ 2 →
    0 < β → β⁻¹ ≤ M ^ 62 → 1 ≤ K / β → K / β ≤ M ^ 100 → w.im = 1 → δ ≤ δ₀ →
    ∀ (H : Matrix (Site L) (Site L) ℂ) (Hp : Tl k → Matrix (Site np) (Site np) ℂ),
    HostWarm L k np (M ^ 100) K β w δ CP Mo Cb Cv am ap H Hp → ∀ ν : Site L → ℂ,
    IsPositiveRoot H 0 β ν → (∀ x, ‖ν x - w‖ ≤ 1 / 2) → LowC11 C27 (Host.resp K β H ν) := by
  refine ⟨600 * CP + 12, 1 / 16, by linarith, by norm_num, ?_⟩
  intro B₀ Cν Mo Cb Cv am ap hB₀ _ _ _
  obtain ⟨M₁, hM₁, hroot⟩ := Host.host_root B₀ hB₀ (1 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1 (low_small (90 * (CP + 2457)))
  refine ⟨max M₁ (max M₂ 100), lt_of_lt_of_le hM₁ (le_max_left _ _), ?_⟩
  intro M hM L k np _ _ hk hk4 hnp K β δ w _ hK _ hβ hβM _ _ hw hδ H Hp hHW ν hν hνw
  have hM100 : (100 : ℝ) ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hsmall := hM₂ M (((le_max_left _ _).trans (le_max_right _ _)).trans hM)
  obtain ⟨hHsym, hHR, hHS, hprim, hagree⟩ := hHW
  choose hp1 hp2 hp3 νp hp4 hp5 hp6 _ _ hp9 using hprim
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hp5 (⟨0, by omega⟩, ⟨0, by omega⟩) 0)
  have hclose16 : ∀ a x, ‖νp a x - w‖ ≤ 1 / 16 := fun a x => (hp5 a x).trans hδ
  have hgap16 : ∀ a, AnalyticGap (analyticQ (Host.green (Hp a) β (νp a)) β) (1 / 16) :=
    fun a v => (hp6 a v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hβZ : β⁻¹ ≤ M ^ 100 := hβM.trans (pow_le_pow_right₀ hM1 (by norm_num))
  have hmin : min ((1 / 2 : ℝ) / 4) (1 / 16) = 1 / 16 := by norm_num
  obtain ⟨νs, hνs, -, hgap, -, hcl⟩ := hroot M ((le_max_left _ _).trans hM) L k hk hk4 np hnp β
    hβ hβZ w hw H Hp νp hHsym hHR hHS (fun a => ⟨hp1 a, hp2 a, hp3 a⟩) hagree
    (fun a => by
      rw [hmin]
      exact ⟨hp4 a, hclose16 a, hgap16 a⟩)
  have hνeq : ν = νs :=
    positiveRoot_unique hHsym.1 hHsym.2 hβ (q := 1 / 2) (by norm_num) hνs hgap hν
  rw [← hνeq] at hcl
  -- the imaginary parts of the roots
  have him : ∀ u v : ℂ, |u.im - v.im| ≤ ‖u - v‖ := fun u v => by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have hy : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2 := fun x => by
    have h := abs_le.1 ((him (ν x) w).trans (hνw x))
    rw [hw] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hya : ∀ a z, 1 / 2 ≤ (νp a z).im := fun a z => by
    have h := abs_le.1 ((him (νp a z) w).trans (hclose16 a z))
    rw [hw] at h
    linarith [h.1]
  -- the tile length and the depth of the windows
  have hN₀ : 1 ≤ Host.tileTarget M B₀ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hM0 _)
  obtain ⟨hNlow, -, hkL, -⟩ := Host.tileLen_bounds hN₀ hk hk4
  set N := Host.tileLen L k with hN
  have hNM : M ^ 802 ≤ (N : ℝ) := by
    calc M ^ 802 ≤ M ^ 4000 := pow_le_pow_right₀ hM1 (by norm_num)
      _ = M ^ ((4000 : ℕ) : ℝ) := (Real.rpow_natCast M 4000).symm
      _ ≤ M ^ B₀ := Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith)
      _ ≤ (Host.tileTarget M B₀ : ℝ) := Nat.le_ceil _
      _ ≤ N := by exact_mod_cast hNlow
  set ρ := N / 3 with hρ
  have hρlow : 2 * M ^ 801 ≤ (ρ : ℝ) := by
    have h3 : (N : ℝ) ≤ 3 * ρ + 2 := by exact_mod_cast (by omega : N ≤ 3 * ρ + 2)
    have h1 : (1 : ℝ) ≤ M ^ 801 := one_le_pow₀ hM1
    have h802 : M ^ 802 = M ^ 801 * M := pow_succ M 801
    have h100 : M ^ 801 * 100 ≤ M ^ 801 * M := mul_le_mul_of_nonneg_left hM100 (by positivity)
    linarith
  -- the dyadic range
  have hlogM : 4 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    have h : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4).trans
      (le_trans (by norm_num) hM100)
  set J : ℕ := ⌈62 * Real.log M / Real.log 2⌉₊ with hJ
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl20 : 0 < Real.log 2 := by linarith
  have hJlow : 62 * Real.log M ≤ J * Real.log 2 := (div_le_iff₀ hl20).1 (Nat.le_ceil _)
  have hJup : (J : ℝ) * Real.log 2 ≤ 62 * Real.log M + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (a := 62 * Real.log M / Real.log 2)
      (div_nonneg (by linarith) hl20.le)
    rw [← hJ] at h
    have h' := mul_le_mul_of_nonneg_right h.le hl20.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hl20.ne'] at h'
  have h2J : (2 : ℝ) ^ J = Real.exp (J * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  have hM62 : M ^ 62 = Real.exp (62 * Real.log M) := by
    rw [show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hM0]
  have hJ2 : M ^ 62 ≤ 2 ^ J := by
    rw [h2J, hM62]
    exact Real.exp_le_exp.2 hJlow
  have hJ3 : (2 : ℝ) ^ J ≤ M ^ 63 := by
    have h : (2 : ℝ) ^ J ≤ M ^ 62 * 2 := by
      rw [h2J, hM62]
      refine (Real.exp_le_exp.2 hJup).trans_eq ?_
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [pow_succ M 62]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hJ4 : (J : ℝ) + 1 ≤ 90 * Real.log M := by
    have hJ1 : (1 : ℝ) ≤ J := by
      have : (0 : ℝ) < J := pos_of_mul_pos_left (by linarith : (0 : ℝ) < J * Real.log 2) hl20.le
      exact_mod_cast (Nat.cast_pos.1 this : 0 < J)
    have h : ((J : ℝ) - 1) * 0.6931471803 ≤ 62 * Real.log M :=
      (mul_le_mul_of_nonneg_left hl2.le (by linarith)).trans (by linarith)
    linarith
  have hlogK : 9 / 10 * Real.log M ≤ Real.log K := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hM0 _) hK
    rwa [Real.log_rpow hM0] at h
  have hK0 : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hM0 _) hK
  have hJK : (J : ℝ) + 1 ≤ 100 * Real.log K := by linarith
  have hlogK1 : 1 ≤ Real.log K := by linarith
  have htail : (1 / 2 : ℝ) ^ J ≤ β := by
    rw [div_pow, one_pow, one_div]
    refine inv_le_of_inv_le₀ hβ (hβM.trans hJ2)
  -- the errors of the comparison
  set E : ℝ := M ^ 1900 * Real.exp (-M) with hE
  have hE0 : 0 < E := mul_pos (pow_pos hM0 _) (Real.exp_pos _)
  have hEsmall : 90 * (CP + 2457) * (M * E) ≤ 1 := by
    have h : M ^ 1901 = M ^ 1900 * M := pow_succ M 1900
    have e : M * E = M ^ 1901 * Real.exp (-M) := by
      rw [h, hE]
      ring
    rw [e]
    exact hsmall
  have hE1 : E ≤ 1 := by
    have h1 : E ≤ M * E := le_mul_of_one_le_left hE0.le hM1
    have h2 : 1 * (M * E) ≤ 90 * (CP + 2457) * (M * E) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM0.le hE0.le)
    linarith
  set e : ℝ := (CP + 2457) * E with he
  have he0 : 0 ≤ e := mul_nonneg (by linarith) hE0.le
  have hJe : ((J : ℝ) + 1) * e ≤ 1 := by
    have h : (J : ℝ) + 1 ≤ 90 * M :=
      hJ4.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hM0.le) (by norm_num))
    calc ((J : ℝ) + 1) * e ≤ 90 * M * e := mul_le_mul_of_nonneg_right h he0
      _ = 90 * (CP + 2457) * (M * E) := by
          rw [he]
          ring
      _ ≤ 1 := hEsmall
  set η₀ : ℝ := Real.exp (-(M ^ 100) ^ 5) with hη
  have hη0 : 0 ≤ η₀ := (Real.exp_pos _).le
  have hηexp : η₀ ≤ Real.exp (-M) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [← pow_mul]
    exact le_self_pow₀ hM1 (by norm_num)
  have hηE : η₀ ≤ E :=
    hηexp.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hM1))
  have hZ3 : (3 : ℝ) ≤ M ^ 100 :=
    le_trans (by linarith) (le_self_pow₀ hM1 (by norm_num : (100 : ℕ) ≠ 0))
  have hexp : Real.exp (-((M ^ 100) ^ 8)⁻¹ * ρ / 2) ≤ Real.exp (-M) := by
    refine Real.exp_le_exp.2 ?_
    have e8 : (M ^ 100) ^ 8 = M ^ 800 := by rw [← pow_mul]
    have h : M ≤ (M ^ 800)⁻¹ * ρ / 2 := by
      rw [le_div_iff₀ two_pos, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hM0 _)]
      have h801 : M ^ 801 = M ^ 800 * M := pow_succ M 800
      linarith
    rw [e8, neg_mul, neg_div]
    exact neg_le_neg h
  -- the passive resolvents of the host and of the primary square
  obtain ⟨A, hAh, hA1, hAμ⟩ := low_passive hHsym.1 hβ (ν := ν)
    (fun x => lt_of_lt_of_le one_half_pos (hy x).1) K
  obtain ⟨P, hPsd, hPP, hPx⟩ := low_dyadic hAh
  refine ⟨P, hPsd, by rw [hPP, hA1], fun x => ?_⟩
  change (P x x).re ≤ (600 * CP + 12) * Real.log K * β * (ν x).im
  have hb : ∀ j ≤ J, ((A - (Complex.I * (((2 : ℝ) ^ j : ℝ) : ℂ)) •
      (1 : Matrix (Site L) (Site L) ℂ))⁻¹ x x).im ≤ β * (ν x).im * (3 / 2 * CP + e) := by
    intro j hj
    set μ : ℝ := 2 ^ j with hμ
    have hμ1 : 1 ≤ μ := one_le_pow₀ one_le_two
    have hμ0 : 0 < μ := by linarith
    have hμM : μ ≤ M ^ 63 := (pow_le_pow_right₀ one_le_two hj).trans hJ3
    have hμη : μ * η₀ ≤ M ^ 63 * Real.exp (-M) :=
      mul_le_mul hμM hηexp hη0 (pow_nonneg hM0.le _)
    have hμη1 : μ * η₀ ≤ 1 := by
      refine hμη.trans (le_trans ?_ hE1)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by norm_num)) (Real.exp_pos _).le
    rw [(hAμ μ hμ0 x).1]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hβ.le (by linarith [(hy x).1]))
    -- the tile of `x`, and the ball inside its window
    have hk1 : 1 ≤ k := by omega
    obtain ⟨h1, -, -⟩ := Host.tileOf_spec (L := L) hk1 x.1
    obtain ⟨h2, -, -⟩ := Host.tileOf_spec (L := L) hk1 x.2
    set a : Tl k := (⟨_, h1⟩, ⟨_, h2⟩) with ha
    have hx : Host.NearTile L k (ix a) 0 x := ⟨x, rfl, rfl, by rw [torusDist_self]⟩
    set U : Set (Site L) := {y | torusDist x y ≤ ρ} with hU
    have hUW : ∀ y ∈ U, Host.inWindow L k (ix a) y := fun y hyU =>
      Host.window_depth hk4 hx (by omega) y hyU
    have hUN : ∀ y ∈ U, Host.NearTile L k (ix a) (N / 3) y := fun y hyU =>
      ⟨x, rfl, rfl, by
        unfold torusDist cyclicDist
        rw [min_comm (y.1 - x.1).val, min_comm (y.2 - x.2).val]
        exact hyU⟩
    have hxU : x ∈ U := by
      change torusDist x x ≤ ρ
      rw [torusDist_self]
      exact Nat.zero_le _
    have hC : Host.ChartPair U id (Host.primEmb L k np (ix a)) H (Hp a) :=
      ⟨Set.injOn_id _, (Host.primEmb_injOn hk4 hkL hnp (ix a)).mono fun y hyU => hUW y hyU,
        fun _ _ _ => ⟨fun _ _ => rfl, fun v hv => ⟨v, hv, rfl⟩⟩,
        fun y r hyr => Host.primEmb_ball hk4 hkL hnp (ix a) y r fun y' h => hUW y' (hyr y' h),
        fun y hyU y' hyU' => (hagree a y y' (hUW y hyU) (hUW y' hyU')).symm⟩
    set u : Site L → ℂ := fun z => ⟨(ν z).re, μ * (ν z).im⟩ with hu
    set ua : Site np → ℂ := fun z => ⟨(νp a z).re, μ * (νp a z).im⟩ with hua
    have hdiff : ∀ y ∈ U, ‖u y - ua (Host.primEmb L k np (ix a) y)‖ ≤ μ * η₀ := fun y hyU =>
      (low_field_sub hμ1 _ _).trans
        (mul_le_mul_of_nonneg_left (hcl a y (hUN y hyU)) hμ0.le)
    have hhalf : ∀ t : ℝ, 1 / 2 ≤ t → 1 / 2 ≤ μ * t := fun t ht =>
      ht.trans (le_mul_of_one_le_left (by linarith) hμ1)
    have hcmp := Host.green_compare (H₁ := H) (H₂ := Hp a) (β := β) (Z := M ^ 100) (u₁ := u)
      (u₂ := ua) hHsym (hp1 a) hZ3 hHR hHS (hp2 a) (hp3 a) hβ hβZ
      (fun z => hhalf _ (hy z).1) (fun z => hhalf _ (hya a z)) hC (x := x) (r := ρ)
      (fun y hyb => hyb) hdiff (fun y hyU => (hdiff y hyU).trans hμη1) (z := x) hxU
    have herr : ‖Host.green H β u x x - Host.green (Hp a) β ua
        (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) x)‖ ≤ 2457 * E := by
      refine hcmp.trans ?_
      have t1 : 2200 * (M ^ 100) ^ 19 * Real.exp (-((M ^ 100) ^ 8)⁻¹ * ρ / 2) ≤ 2200 * E := by
        have e19 : (M ^ 100) ^ 19 = M ^ 1900 := by rw [← pow_mul]
        rw [e19, mul_assoc, hE]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
          (pow_nonneg hM0.le _)) (by norm_num)
      have t2 : 257 * (M ^ 100) ^ 17 * (μ * η₀) ≤ 257 * E := by
        have e17 : (M ^ 100) ^ 17 = M ^ 1700 := by rw [← pow_mul]
        rw [e17, mul_assoc, hE]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (mul_le_mul_of_nonneg_left hμη (pow_nonneg hM0.le _)).trans ?_
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by norm_num))
          (Real.exp_pos _).le
      linarith
    -- the passive bound of the primary square
    have hprimary : (Host.green (Hp a) β ua (Host.primEmb L k np (ix a) x)
        (Host.primEmb L k np (ix a) x)).im ≤ CP * (νp a (Host.primEmb L k np (ix a) x)).im := by
      set q := Host.primEmb L k np (ix a) x with hq
      obtain ⟨Aa, -, -, hAa⟩ := low_passive (hp1 a).1 hβ (ν := νp a)
        (fun z => lt_of_lt_of_le one_half_pos (hya a z)) K
      have h := hp9 a μ hμ1 q
      rw [(hAa μ hμ0 q).2] at h
      have hyq : 0 < (νp a q).im := lt_of_lt_of_le one_half_pos (hya a q)
      have hmass : K * (Host.resp K β (Hp a) (νp a)).mass q = β * (νp a q).im ^ 2 := by
        change K * (β / K * (νp a q).im ^ 2) = β * (νp a q).im ^ 2
        field_simp
      rw [hmass] at h
      exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (mul_pos hβ hyq)
    have hyq : (νp a (Host.primEmb L k np (ix a) x)).im ≤ (ν x).im + η₀ := by
      have hc : ‖ν x - νp a (Host.primEmb L k np (ix a) x)‖ ≤ η₀ := hcl a x (hUN x hxU)
      have h := abs_le.1 ((him _ _).trans hc)
      linarith [h.1]
    have hG : (Host.green H β u x x).im ≤ (Host.green (Hp a) β ua
        (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) x)).im + 2457 * E := by
      have h := abs_le.1 ((him _ _).trans herr)
      linarith [h.2]
    have hCPy : CP * (νp a (Host.primEmb L k np (ix a) x)).im ≤ CP * (3 / 2 + E) :=
      mul_le_mul_of_nonneg_left (by linarith [(hy x).2]) hCP.le
    have hee : CP * (3 / 2 + E) + 2457 * E = 3 / 2 * CP + e := by
      rw [he]
      ring
    linarith
  have hyx := (hy x).1
  have hsum := hPx x J _ hb
  refine hsum.trans ?_
  have hβy : β ≤ 2 * (β * (ν x).im) := by
    have := mul_le_mul_of_nonneg_left hyx hβ.le
    linarith
  have h1 : ((J : ℝ) + 1) * (β * (ν x).im * (3 / 2 * CP + e)) + (1 / 2) ^ J ≤
      β * (ν x).im * (3 / 2 * CP * ((J : ℝ) + 1) + 3) := by
    have h2 : β * (ν x).im * (((J : ℝ) + 1) * e) ≤ β * (ν x).im * 1 :=
      mul_le_mul_of_nonneg_left hJe (mul_nonneg hβ.le (by linarith))
    linarith
  have h3 : 6 * CP * ((J : ℝ) + 1) + 12 ≤ (600 * CP + 12) * Real.log K := by
    have h4 := mul_le_mul_of_nonneg_left hJK (by linarith : 0 ≤ 6 * CP)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hβ.le (by linarith : 0 ≤ (ν x).im))
  linarith

end Anderson2D.Assign
