module

public import Anderson2D.Flow.Root
public import AndersonEdge.Restart.Marks
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The root after a small diagonal is installed

§22.3 [sub:restart-5]: the inverse of `1 − Q` in the maximum norm from the gap and `|Q|y = y`, the
contraction for the diagonal equation with explicit constants, and the root for
`H + diag(U)` with the change of the field and of the kernel. The diagonal `U` is complex.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-! ### The inverse of `1 − Q` in the maximum norm -/

/-- The telescoping sum `f = ∑_{k<K} Q^k(f − Qf) + Q^K f`. -/
private lemma root_telescope {l : ℕ} [NeZero l] (Q : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ)
    (K : ℕ) (x : Site l) :
    f x = (∑ k ∈ Finset.range K, ((Q ^ k) *ᵥ (f - Q *ᵥ f)) x) + ((Q ^ K) *ᵥ f) x := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ((Q ^ K) *ᵥ (f - Q *ᵥ f)) x = ((Q ^ K) *ᵥ f) x - ((Q ^ (K + 1)) *ᵥ f) x := by
      rw [mulVec_sub, mulVec_mulVec, ← pow_succ, Pi.sub_apply]
    rw [Finset.sum_range_succ, h1, ih]
    ring

/-- If `|Q|y ≤ y` and `|v| ≤ cy`, then `|Q^k v| ≤ cy`. -/
private lemma root_pow_weight {l : ℕ} [NeZero l] {Q : Matrix (Site l) (Site l) ℂ} {y : Site l → ℝ}
    (hQ : ∀ x, ∑ z, ‖Q x z‖ * y z ≤ y x) {c : ℝ} (hc : 0 ≤ c) {v : Site l → ℂ}
    (hv : ∀ x, ‖v x‖ ≤ c * y x) (k : ℕ) (x : Site l) : ‖((Q ^ k) *ᵥ v) x‖ ≤ c * y x := by
  induction k generalizing x with
  | zero => simpa using hv x
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    calc ‖(Q *ᵥ ((Q ^ k) *ᵥ v)) x‖ ≤ ∑ z, ‖Q x z * ((Q ^ k) *ᵥ v) z‖ := norm_sum_le _ _
      _ ≤ ∑ z, c * (‖Q x z‖ * y z) := Finset.sum_le_sum fun z _ => by
          rw [norm_mul]
          calc ‖Q x z‖ * ‖((Q ^ k) *ᵥ v) z‖ ≤ ‖Q x z‖ * (c * y z) :=
                mul_le_mul_of_nonneg_left (ih z) (norm_nonneg _)
            _ = c * (‖Q x z‖ * y z) := by ring
      _ = c * ∑ z, ‖Q x z‖ * y z := by rw [Finset.mul_sum]
      _ ≤ c * y x := mul_le_mul_of_nonneg_left (hQ x) hc

/-- The number of sites is `l²`. -/
private lemma root_card (l : ℕ) [NeZero l] : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  have : Fintype.card (Site l) = l * l := by rw [Fintype.card_prod, ZMod.card]
  rw [this]; push_cast; ring

/-- The gap bounds the second norm of `f` by `lt/(1 − q)` when `|f − Qf| ≤ t`. -/
private lemma root_l2 {l : ℕ} [NeZero l] {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ}
    (hq : 0 ≤ q ∧ q < 1) (hg : AnalyticGap Q q) {f : Site l → ℂ} {t : ℝ}
    (hf : ∀ x, ‖f x - (Q *ᵥ f) x‖ ≤ t) :
    Real.sqrt (∑ x, ‖f x‖ ^ 2) ≤ l * t / (1 - q) := by
  have ht : 0 ≤ t := (norm_nonneg _).trans (hf 0)
  obtain ⟨N, hN⟩ : ∃ N : (Site l → ℂ) → ℝ, N = fun f => Real.sqrt (∑ x, ‖f x‖ ^ 2) := ⟨_, rfl⟩
  have hN' : ∀ f, N f = ‖WithLp.toLp 2 f‖ := fun f => by rw [hN, EuclideanSpace.norm_eq]
  have h1 : N f ≤ N (f - Q *ᵥ f) + N (Q *ᵥ f) := by
    have h := norm_add_le (WithLp.toLp 2 (f - Q *ᵥ f)) (WithLp.toLp 2 (Q *ᵥ f))
    rw [← WithLp.toLp_add, sub_add_cancel] at h
    rw [hN', hN', hN']
    exact h
  have h2 : N (Q *ᵥ f) ≤ q * N f := by
    rw [hN]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hq.1 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hg f
  have h3 : N (f - Q *ᵥ f) ≤ l * t := by
    rw [hN]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ x, ‖(f - Q *ᵥ f) x‖ ^ 2 ≤ ∑ _x : Site l, t ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      _ = (l * t) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, root_card]; ring
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have h4 : N f ≤ l * t / (1 - q) := by
    rw [le_div_iff₀ hq1]
    linarith
  rw [hN] at h4
  exact h4

/-- The inverse of `1 − Q` in the maximum norm, §22.3 [sub:restart-5]: if `|Q|y ≤ y` for a positive
`y` with ratios at most `r`, and `‖Q‖ ≤ q < 1`, then `‖f‖_∞ ≤ 3r(1 + log L)/(1 − q)·‖f − Qf‖_∞`. -/
theorem restart_supInverse {l : ℕ} [NeZero l] {Q : Matrix (Site l) (Site l) ℂ} {y : Site l → ℝ}
    {q r : ℝ} (hy : ∀ x, 0 < y x) (hr : ∀ x z, y x ≤ r * y z) (hQ : ∀ x, ∑ z, ‖Q x z‖ * y z ≤ y x)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap Q q) {f : Site l → ℂ} {t : ℝ}
    (hf : ∀ x, ‖f x - (Q *ᵥ f) x‖ ≤ t) (x : Site l) :
    ‖f x‖ ≤ 3 * r * (1 + Real.log l) / (1 - q) * t := by
  have ht : 0 ≤ t := (norm_nonneg _).trans (hf x)
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hr1 : 1 ≤ r := by
    have h1 := hr x x
    by_contra h2
    push Not at h2
    have := mul_lt_mul_of_pos_right h2 (hy x)
    linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hl0 : (0 : ℝ) < l := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log l := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Real.log_nonneg hl1
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈Λ / (1 - q)⌉₊ := ⟨_, rfl⟩
  have hK1 : Λ / (1 - q) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ Λ / (1 - q) + 1 :=
    hK ▸ (Nat.ceil_lt_add_one (div_nonneg hΛ0 hq1.le)).le
  have hterm : ∀ k, ‖((Q ^ k) *ᵥ (f - Q *ᵥ f)) x‖ ≤ r * t := fun k => by
    have h1 := root_pow_weight hQ (c := r * t / y x)
      (div_nonneg (mul_nonneg (by linarith) ht) (hy x).le) (v := f - Q *ᵥ f) (fun z => by
        refine (hf z).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ (hy x)]
        calc t * y x ≤ t * (r * y z) := mul_le_mul_of_nonneg_left (hr x z) ht
          _ = r * t * y z := by ring) k x
    rwa [div_mul_cancel₀ _ (hy x).ne'] at h1
  have hpow : (l : ℝ) * q ^ K ≤ 1 := by
    have h1 : q ≤ Real.exp (-(1 - q)) := by linarith [Real.add_one_le_exp (-(1 - q))]
    have h2 : q ^ K ≤ Real.exp (-Λ) := by
      refine (pow_le_pow_left₀ hq.1 h1 K).trans ?_
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      rw [div_le_iff₀ hq1] at hK1
      linarith
    calc (l : ℝ) * q ^ K ≤ l * Real.exp (-Λ) := mul_le_mul_of_nonneg_left h2 hl0.le
      _ = 1 := by rw [Real.exp_neg, hΛ, Real.exp_log hl0, mul_inv_cancel₀ hl0.ne']
  have hlast : ‖((Q ^ K) *ᵥ f) x‖ ≤ t / (1 - q) := by
    have h1 : ‖((Q ^ K) *ᵥ f) x‖ ≤ q ^ K * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (pow_nonneg hq.1 _) (Real.sqrt_nonneg _)) ?_
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), pow_right_comm]
      exact (Finset.single_le_sum (f := fun x => ‖((Q ^ K) *ᵥ f) x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans (root_gap_pow hgap K f)
    refine h1.trans ((mul_le_mul_of_nonneg_left (root_l2 hq hgap hf) (pow_nonneg hq.1 _)).trans ?_)
    calc q ^ K * (l * t / (1 - q)) = l * q ^ K * (t / (1 - q)) := by ring
      _ ≤ 1 * (t / (1 - q)) := mul_le_mul_of_nonneg_right hpow (div_nonneg ht hq1.le)
      _ = t / (1 - q) := one_mul _
  have hsum : ‖f x‖ ≤ K * (r * t) + t / (1 - q) := by
    calc ‖f x‖ = ‖(∑ k ∈ Finset.range K, ((Q ^ k) *ᵥ (f - Q *ᵥ f)) x) + ((Q ^ K) *ᵥ f) x‖ := by
          rw [← root_telescope]
      _ ≤ (∑ k ∈ Finset.range K, ‖((Q ^ k) *ᵥ (f - Q *ᵥ f)) x‖) + ‖((Q ^ K) *ᵥ f) x‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
      _ ≤ K * (r * t) + t / (1 - q) := by
          refine add_le_add ((Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_) hlast
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hΛ]
  refine hsum.trans ?_
  have hrt : 0 ≤ r * t := mul_nonneg (by linarith) ht
  have h5 : t ≤ r * t := le_mul_of_one_le_left ht hr1
  calc K * (r * t) + t / (1 - q) ≤ (Λ / (1 - q) + 1) * (r * t) + r * t / (1 - q) := by gcongr
    _ = (Λ + (1 - q) + 1) * (r * t) / (1 - q) := by field_simp
    _ ≤ (3 * (1 + Λ)) * (r * t) / (1 - q) := by
        gcongr
        linarith [hq.1]
    _ = 3 * r * (1 + Λ) / (1 - q) * t := by ring

/-! ### The contraction for the diagonal equation -/

/-- A nonnegative function with `u ≤ ∑_z m(·, z)(a + u(z))` and row sums of `m` at most
`s ≤ 1/4` is at most `4sa/3`. -/
private lemma root_max {l : ℕ} [NeZero l] {m : Site l → Site l → ℝ} {u : Site l → ℝ} {a s : ℝ}
    (hm : ∀ x z, 0 ≤ m x z) (hms : ∀ x, ∑ z, m x z ≤ s) (hs : s ≤ 1 / 4) (ha : 0 ≤ a)
    (hu0 : ∀ x, 0 ≤ u x) (hu : ∀ x, u x ≤ ∑ z, m x z * (a + u z)) (x : Site l) :
    u x ≤ 4 / 3 * s * a := by
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have h1 : u x₀ ≤ s * (a + u x₀) :=
    calc u x₀ ≤ ∑ z, m x₀ z * (a + u z) := hu x₀
      _ ≤ ∑ z, m x₀ z * (a + u x₀) := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (add_le_add_right (hx₀ z (Finset.mem_univ z)) a) (hm x₀ z)
      _ = (∑ z, m x₀ z) * (a + u x₀) := by rw [Finset.sum_mul]
      _ ≤ s * (a + u x₀) := mul_le_mul_of_nonneg_right (hms x₀) (add_nonneg ha (hu0 x₀))
  have h2 := mul_le_mul_of_nonneg_right hs (hu0 x₀)
  have h3 := hx₀ x (Finset.mem_univ x)
  linarith

/-- The Neumann series in the maximum norm: if the rows of `|G||D|` sum to at most `s ≤ 1/4`, then
`P + diag(D)` is invertible, `B = G − G·diag(D)·B`, and `B − G` has entries at most `4sA/3` and
row sums at most `4s/3` times those of `G`. -/
private lemma root_neumann {l : ℕ} [NeZero l] {P : Matrix (Site l) (Site l) ℂ} (hP : IsUnit P.det)
    {D : Site l → ℂ} {s A β σ : ℝ} (hβ : 0 ≤ β) (hs : s ≤ 1 / 4)
    (hD : ∀ x, ∑ z, ‖P⁻¹ x z‖ * ‖D z‖ ≤ s) (hA : ∀ x z, ‖P⁻¹ x z‖ ≤ A)
    (hσ : ∀ x, β * ∑ z, ‖P⁻¹ x z‖ ≤ σ) :
    IsUnit (P + diagonal D).det ∧
      (∀ x y, (P + diagonal D)⁻¹ x y - P⁻¹ x y =
        -∑ z, P⁻¹ x z * D z * (P + diagonal D)⁻¹ z y) ∧
      (∀ x y, ‖(P + diagonal D)⁻¹ x y - P⁻¹ x y‖ ≤ 4 / 3 * s * A) ∧
      ∀ x, β * ∑ z, ‖(P + diagonal D)⁻¹ x z - P⁻¹ x z‖ ≤ 4 / 3 * s * σ := by
  obtain ⟨G, hGd⟩ : ∃ G, G = P⁻¹ := ⟨_, rfl⟩
  rw [← hGd] at hD hA hσ ⊢
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 0)
  have hσ0 : 0 ≤ σ :=
    (mul_nonneg hβ (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (hσ 0)
  have hPG : P * G = 1 := hGd ▸ mul_nonsing_inv P hP
  have hGP : G * P = 1 := hGd ▸ nonsing_inv_mul P hP
  have hm : ∀ x z, 0 ≤ ‖G x z‖ * ‖D z‖ := fun x z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hunit : IsUnit (P + diagonal D).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h2 : v + G *ᵥ (diagonal D *ᵥ v) = 0 := by
      have := congrArg (fun w => G *ᵥ w) h1
      simp only [add_mulVec, mulVec_add, mulVec_zero] at this
      rwa [mulVec_mulVec, hGP, one_mulVec] at this
    have h3 : ∀ x, ‖v x‖ ≤ ∑ z, ‖G x z‖ * ‖D z‖ * (0 + ‖v z‖) := fun x => by
      have h4 : v x = -(G *ᵥ (diagonal D *ᵥ v)) x := eq_neg_of_add_eq_zero_left (congrFun h2 x)
      calc ‖v x‖ = ‖∑ z, G x z * (diagonal D *ᵥ v) z‖ := by
            conv_lhs => rw [h4, norm_neg]
            rfl
        _ ≤ ∑ z, ‖G x z * (diagonal D *ᵥ v) z‖ := norm_sum_le _ _
        _ = ∑ z, ‖G x z‖ * ‖D z‖ * (0 + ‖v z‖) := Finset.sum_congr rfl fun z _ => by
            rw [mulVec_diagonal, norm_mul, norm_mul, zero_add, mul_assoc]
    refine hv (funext fun x => norm_le_zero_iff.1 ?_)
    have h5 := root_max hm hD hs le_rfl (fun x => norm_nonneg (v x)) h3 x
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = (P + diagonal D)⁻¹ := ⟨_, rfl⟩
  rw [← hB]
  have hBG : B - G = -(G * diagonal D * B) := by
    have h1 : (P + diagonal D) * B = 1 := hB ▸ mul_nonsing_inv _ hunit
    have h2 := congrArg (fun N => G * N) h1
    simp only [add_mul, mul_add, mul_one, ← mul_assoc] at h2
    rw [hGP, one_mul] at h2
    have h3 : B = G - G * diagonal D * B := eq_sub_of_add_eq h2
    conv_lhs => rw [h3]
    abel
  have hE : ∀ x y, B x y - G x y = -∑ z, G x z * D z * B z y := fun x y => by
    have h1 := congrFun (congrFun hBG x) y
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at h1
    rw [h1]
    simp only [mul_diagonal]
  have hEn : ∀ x y, ‖B x y - G x y‖ ≤ ∑ z, ‖G x z‖ * ‖D z‖ * (‖G z y‖ + ‖B z y - G z y‖) :=
    fun x y => by
      rw [hE, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hm x z)
      calc ‖B z y‖ = ‖G z y + (B z y - G z y)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
  refine ⟨hunit, hE, fun x y => ?_, fun x => ?_⟩
  · refine root_max hm hD hs hA0 (u := fun x => ‖B x y - G x y‖) (fun _ => norm_nonneg _)
      (fun x => (hEn x y).trans (Finset.sum_le_sum fun z _ => ?_)) x
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hA z y) _) (hm x z)
  · refine root_max hm hD hs hσ0 (u := fun x => β * ∑ y, ‖B x y - G x y‖)
      (fun _ => mul_nonneg hβ (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (fun x => ?_) x
    calc β * ∑ y, ‖B x y - G x y‖
        ≤ β * ∑ y, ∑ z, ‖G x z‖ * ‖D z‖ * (‖G z y‖ + ‖B z y - G z y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hEn x y) hβ
      _ = ∑ z, ‖G x z‖ * ‖D z‖ * (β * (∑ y, ‖G z y‖) + β * ∑ y, ‖B z y - G z y‖) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          ring
      _ ≤ _ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (add_le_add_left (hσ z) _) (hm x z)

/-- The pencil of `H + diag(U)` at the field `ν'` is the pencil of `H` at `ν` plus the diagonal
`U − β(ν' − ν)`. -/
private lemma root_pencil_shift {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ)
    (ν ν' U : Site l → ℂ) :
    fieldPencil (H + diagonal U) E β ν' =
      fieldPencil H E β ν + diagonal fun x => U x - β * (ν' x - ν x) := by
  rw [root_pencil_eq, root_pencil_eq]
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq]
    ring
  · simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_ne _ h]
    ring

/-- The inverse pencil of a symmetric matrix is symmetric. -/
private lemma root_symm {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (E β : ℝ)
    (ν : Site l → ℂ) (hH : ∀ x y, H x y = H y x) (x y : Site l) :
    (fieldPencil H E β ν)⁻¹ x y = (fieldPencil H E β ν)⁻¹ y x := by
  have h1 : (fieldPencil H E β ν)ᵀ = fieldPencil H E β ν := by
    have h2 : Hᵀ = H := Matrix.ext fun x y => hH y x
    rw [root_pencil_eq, transpose_sub, diagonal_transpose, h2]
  have h3 : ((fieldPencil H E β ν)⁻¹)ᵀ = (fieldPencil H E β ν)⁻¹ := by
    rw [transpose_nonsing_inv, h1]
  exact congrFun (congrFun h3 y) x

/-- The contraction of §22.3 [sub:restart-5] with explicit constants, for a symmetric matrix `H`
(`H_{xy} = H_{yx}`, complex entries allowed); then `G` is symmetric and `Q_{xy} = βG_{xy}²` is the
derivative of the diagonal equation. Here `R` bounds the inverse of `1 − Q` in the maximum norm, `A`
the entries of `G`, and `σ_U`, `σ_β` the row sums of `|G||U|` and `β|G|`. If
`σ_U(1 + 4RAσ_β)² ≤ 1/4`, the diagonal equation for `H + diag(U)` has exactly one solution within
`4RAσ_U` of `ν`. -/
theorem restart_rootCore {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ}
    {ν U : Site l → ℂ} {R A σU σβ : ℝ} (hH : ∀ x y, H x y = H y x) (hβ : 0 ≤ β) (hR : 0 ≤ R)
    (hu : IsUnit (fieldPencil H E β ν).det) (hν : ∀ x, ν x = (fieldPencil H E β ν)⁻¹ x x)
    (hinv : ∀ (f : Site l → ℂ) (t : ℝ),
      (∀ x, ‖f x - (analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ f) x‖ ≤ t) → ∀ x, ‖f x‖ ≤ R * t)
    (hA : ∀ x y, ‖(fieldPencil H E β ν)⁻¹ x y‖ ≤ A)
    (hU : ∀ x, ∑ y, ‖(fieldPencil H E β ν)⁻¹ x y‖ * ‖U y‖ ≤ σU)
    (hσ : ∀ x, β * ∑ y, ‖(fieldPencil H E β ν)⁻¹ x y‖ ≤ σβ)
    (hsmall : σU * (1 + 4 * R * A * σβ) ^ 2 ≤ 1 / 4) :
    ∃! ν' : Site l → ℂ, (∀ x, ‖ν' x - ν x‖ ≤ 4 * R * A * σU) ∧
      IsUnit (fieldPencil (H + diagonal U) E β ν').det ∧
      ∀ x, ν' x = (fieldPencil (H + diagonal U) E β ν')⁻¹ x x := by
  have hsym := root_symm E β ν hH
  simp only [root_pencil_shift H E β ν _ U]
  obtain ⟨P, hPd⟩ : ∃ P, P = fieldPencil H E β ν := ⟨_, rfl⟩
  rw [← hPd] at hu hinv hA hU hσ hsym ⊢
  simp only [← hPd] at hν
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 0)
  have hσU0 : 0 ≤ σU :=
    (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hU 0)
  have hσβ0 : 0 ≤ σβ :=
    (mul_nonneg hβ (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (hσ 0)
  obtain ⟨X, hX⟩ : ∃ X, X = 4 * R * A * σβ := ⟨_, rfl⟩
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = 4 * R * A * σU := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = σU * (1 + X) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hϱ0 : 0 ≤ ϱ := by rw [hϱ]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsX : s * (1 + X) ≤ 1 / 4 := by
    rw [hs, hX]
    linarith
  have hsX0 : 0 ≤ s * X := mul_nonneg hs0 hX0
  have hs4 : s ≤ 1 / 4 := by linarith
  rw [← hϱ]
  -- the diagonal at the field `ν + b`
  obtain ⟨D, hD⟩ : ∃ D : (Site l → ℂ) → Site l → ℂ, D = fun b x => U x - β * b x := ⟨_, rfl⟩
  have hDrow : ∀ b : Site l → ℂ, (∀ x, ‖b x‖ ≤ ϱ) → ∀ x, ∑ z, ‖P⁻¹ x z‖ * ‖D b z‖ ≤ s := by
    intro b hb x
    calc ∑ z, ‖P⁻¹ x z‖ * ‖D b z‖ ≤ ∑ z, (‖P⁻¹ x z‖ * ‖U z‖ + ϱ * (β * ‖P⁻¹ x z‖)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h1 : ‖D b z‖ ≤ ‖U z‖ + β * ϱ := by
            rw [hD]
            refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
            exact mul_le_mul_of_nonneg_left (hb z) hβ
          calc ‖P⁻¹ x z‖ * ‖D b z‖ ≤ ‖P⁻¹ x z‖ * (‖U z‖ + β * ϱ) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = _ := by ring
      _ = (∑ z, ‖P⁻¹ x z‖ * ‖U z‖) + ϱ * (β * ∑ z, ‖P⁻¹ x z‖) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ σU + ϱ * σβ := add_le_add (hU x) (mul_le_mul_of_nonneg_left (hσ x) hϱ0)
      _ = s := by rw [hs, hX, hϱ]; ring
  have hN := fun (b : Site l → ℂ) (hb : ∀ x, ‖b x‖ ≤ ϱ) =>
    root_neumann hu hβ hs4 (hDrow b hb) hA hσ
  -- the kernel and the defect of the diagonal equation
  obtain ⟨B, hB⟩ : ∃ B : (Site l → ℂ) → Matrix (Site l) (Site l) ℂ,
      B = fun b => (P + diagonal (D b))⁻¹ := ⟨_, rfl⟩
  have hBe : ∀ b, (P + diagonal (D b))⁻¹ = B b := fun b => by rw [hB]
  simp only [hBe] at hN
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = analyticQ P⁻¹ β := ⟨_, rfl⟩
  rw [← hQ] at hinv
  have hQe : ∀ (f : Site l → ℂ) x, (Q *ᵥ f) x = ∑ z, β * P⁻¹ x z * f z * P⁻¹ z x := by
    intro f x
    rw [hQ]
    refine Finset.sum_congr rfl fun z _ => ?_
    change (β : ℂ) * P⁻¹ x z ^ 2 * f z = _
    rw [hsym z x]
    ring
  obtain ⟨F, hF⟩ : ∃ F : (Site l → ℂ) → Site l → ℂ, F = fun b x => B b x x - ν x - (Q *ᵥ b) x :=
    ⟨_, rfl⟩
  have hFe : ∀ b x, F b x = B b x x - ν x - (Q *ᵥ b) x := fun b x => by rw [hF]
  -- the size of the defect
  have hF1 : ∀ b, (∀ x, ‖b x‖ ≤ ϱ) → ∀ x, ‖F b x‖ ≤ 4 * A * σU := by
    intro b hb x
    obtain ⟨-, h1, h2, -⟩ := hN b hb
    have e : F b x = -(∑ z, P⁻¹ x z * U z * P⁻¹ z x) -
        ∑ z, P⁻¹ x z * D b z * (B b z x - P⁻¹ z x) := by
      rw [hFe, hν x, h1, hQe, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hD]
      ring
    have h3 : ‖∑ z, P⁻¹ x z * U z * P⁻¹ z x‖ ≤ σU * A := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ z, ‖P⁻¹ x z * U z * P⁻¹ z x‖ ≤ ∑ z, ‖P⁻¹ x z‖ * ‖U z‖ * A :=
            Finset.sum_le_sum fun z _ => by
              rw [norm_mul, norm_mul]
              exact mul_le_mul_of_nonneg_left (hA z x)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ z, ‖P⁻¹ x z‖ * ‖U z‖) * A := by rw [Finset.sum_mul]
        _ ≤ σU * A := mul_le_mul_of_nonneg_right (hU x) hA0
    have h4 : ‖∑ z, P⁻¹ x z * D b z * (B b z x - P⁻¹ z x)‖ ≤ s * (4 / 3 * s * A) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ z, ‖P⁻¹ x z * D b z * (B b z x - P⁻¹ z x)‖
          ≤ ∑ z, ‖P⁻¹ x z‖ * ‖D b z‖ * (4 / 3 * s * A) :=
            Finset.sum_le_sum fun z _ => by
              rw [norm_mul, norm_mul]
              exact mul_le_mul_of_nonneg_left (h2 z x)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ z, ‖P⁻¹ x z‖ * ‖D b z‖) * (4 / 3 * s * A) := by rw [Finset.sum_mul]
        _ ≤ s * (4 / 3 * s * A) := mul_le_mul_of_nonneg_right (hDrow b hb x) (by positivity)
    have h5 : s * s ≤ σU / 4 := by
      calc s * s = σU * (s * (1 + X)) := by rw [hs]; ring
        _ ≤ σU * (1 / 4) := mul_le_mul_of_nonneg_left hsX hσU0
        _ = σU / 4 := by ring
    have h6 := mul_le_mul_of_nonneg_right h5 hA0
    have h7 : 0 ≤ σU * A := mul_nonneg hσU0 hA0
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith
  -- the difference of two defects
  have hF2 : ∀ b b', (∀ x, ‖b x‖ ≤ ϱ) → (∀ x, ‖b' x‖ ≤ ϱ) → ∀ δ : ℝ, (∀ x, ‖b x - b' x‖ ≤ δ) →
      ∀ x, ‖F b x - F b' x‖ ≤ A * σβ * (4 * s) * δ := by
    intro b b' hb hb' δ hδ x
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
    obtain ⟨u1, -, h2, h3⟩ := hN b hb
    obtain ⟨u2, -, h2', -⟩ := hN b' hb'
    have hBB : B b - B b' = B b * (diagonal (D b') - diagonal (D b)) * B b' := by
      have e1 : B b * (P + diagonal (D b)) = 1 := by rw [← hBe]; exact nonsing_inv_mul _ u1
      have e2 : (P + diagonal (D b')) * B b' = 1 := by rw [← hBe]; exact mul_nonsing_inv _ u2
      have e3 : diagonal (D b') - diagonal (D b) =
          (P + diagonal (D b')) - (P + diagonal (D b)) := by abel
      rw [e3, mul_sub, sub_mul, e1, one_mul, mul_assoc, e2, mul_one]
    have hBBx : B b x x - B b' x x = ∑ z, β * B b x z * (b z - b' z) * B b' z x := by
      have h4 := congrFun (congrFun hBB x) x
      rw [Matrix.sub_apply, diagonal_sub, Matrix.mul_apply] at h4
      rw [h4]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_diagonal, hD]
      ring
    have e : F b x - F b' x = ∑ z, (β * (B b x z - P⁻¹ x z) * (b z - b' z) * B b' z x +
        β * P⁻¹ x z * (b z - b' z) * (B b' z x - P⁻¹ z x)) := by
      have e1 : F b x - F b' x = (B b x x - B b' x x) - ((Q *ᵥ b) x - (Q *ᵥ b') x) := by
        rw [hFe, hFe]; ring
      rw [e1, hBBx, hQe, hQe, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hB' : ∀ z, ‖B b' z x‖ ≤ 4 / 3 * A := fun z => by
      have h5 : ‖B b' z x‖ ≤ ‖P⁻¹ z x‖ + ‖B b' z x - P⁻¹ z x‖ := by
        calc ‖B b' z x‖ = ‖P⁻¹ z x + (B b' z x - P⁻¹ z x)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      have h6 := mul_le_mul_of_nonneg_right hs4 hA0
      linarith [hA z x, h2' z x]
    have hterm : ∀ z, ‖β * (B b x z - P⁻¹ x z) * (b z - b' z) * B b' z x +
        β * P⁻¹ x z * (b z - b' z) * (B b' z x - P⁻¹ z x)‖ ≤
        β * ‖B b x z - P⁻¹ x z‖ * (δ * (4 / 3 * A)) +
          β * ‖P⁻¹ x z‖ * (δ * (4 / 3 * s * A)) := fun z => by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
      refine add_le_add ?_ ?_
      · rw [mul_assoc _ ‖b z - b' z‖]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hδ z) (hB' z) (norm_nonneg _) hδ0)
          (mul_nonneg hβ (norm_nonneg _))
      · rw [mul_assoc _ ‖b z - b' z‖]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hδ z) (h2' z x) (norm_nonneg _) hδ0)
          (mul_nonneg hβ (norm_nonneg _))
    rw [e]
    calc _ ≤ ∑ z, (β * ‖B b x z - P⁻¹ x z‖ * (δ * (4 / 3 * A)) +
            β * ‖P⁻¹ x z‖ * (δ * (4 / 3 * s * A))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => hterm z)
      _ = (β * ∑ z, ‖B b x z - P⁻¹ x z‖) * (δ * (4 / 3 * A)) +
            (β * ∑ z, ‖P⁻¹ x z‖) * (δ * (4 / 3 * s * A)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
            Finset.sum_mul]
      _ ≤ 4 / 3 * s * σβ * (δ * (4 / 3 * A)) + σβ * (δ * (4 / 3 * s * A)) :=
          add_le_add (mul_le_mul_of_nonneg_right (h3 x) (by positivity))
            (mul_le_mul_of_nonneg_right (hσ x) (by positivity))
      _ = 28 / 9 * (A * σβ * s * δ) := by ring
      _ ≤ 4 * (A * σβ * s * δ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = A * σβ * (4 * s) * δ := by ring
  -- the inverse of `1 − Q`
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (funext fun x => norm_le_zero_iff.1 ?_)
    have h2 := hinv v 0 (fun x => by
      have := congrFun h1 x
      rw [sub_mulVec, one_mulVec, Pi.sub_apply] at this
      rw [this, Pi.zero_apply, norm_zero]) x
    linarith
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Site l → ℂ) → Site l → ℂ, Φ = fun b => (1 - Q)⁻¹ *ᵥ F b := ⟨_, rfl⟩
  have hΦe : ∀ b x, Φ b x - (Q *ᵥ Φ b) x = F b x := fun b x => by
    have h1 : (1 - Q) *ᵥ Φ b = F b := by
      rw [hΦ, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [← h1, sub_mulVec, one_mulVec, Pi.sub_apply]
  have hΦ1 : ∀ b, (∀ x, ‖b x‖ ≤ ϱ) → ∀ x, ‖Φ b x‖ ≤ ϱ := fun b hb x => by
    refine (hinv (Φ b) (4 * A * σU) (fun x => by rw [hΦe]; exact hF1 b hb x) x).trans_eq ?_
    rw [hϱ]; ring
  have hΦ2 : ∀ b b', (∀ x, ‖b x‖ ≤ ϱ) → (∀ x, ‖b' x‖ ≤ ϱ) → ∀ δ : ℝ, (∀ x, ‖b x - b' x‖ ≤ δ) →
      ∀ x, ‖Φ b x - Φ b' x‖ ≤ 1 / 2 * δ := by
    intro b b' hb hb' δ hδ x
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
    have h1 := hinv (Φ b - Φ b') (A * σβ * (4 * s) * δ) (fun x => by
      have e1 : (Φ b - Φ b') x - (Q *ᵥ (Φ b - Φ b')) x = F b x - F b' x := by
        rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply, ← hΦe b x, ← hΦe b' x]
        ring
      rw [e1]
      exact hF2 b b' hb hb' δ hδ x) x
    refine (le_of_eq_of_le (by rw [Pi.sub_apply]) h1).trans ?_
    calc R * (A * σβ * (4 * s) * δ) = s * X * δ := by rw [hX]; ring
      _ ≤ 1 / 2 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
  -- a fixed point is a solution
  have hfix : ∀ b, Φ b = b ↔ ∀ x, ν x + b x = B b x x := fun b => by
    constructor
    · intro h x
      have h1 := hΦe b x
      rw [h, hFe] at h1
      linear_combination h1
    · intro h
      have h1 : ∀ x, ‖(Φ b - b) x‖ ≤ R * 0 := hinv (Φ b - b) 0 fun x => by
        have e1 : (Φ b - b) x - (Q *ᵥ (Φ b - b)) x = 0 := by
          rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
          have h2 := hΦe b x
          rw [hFe] at h2
          linear_combination h2 - h x
        rw [e1, norm_zero]
      refine funext fun x => sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
      have := h1 x
      rwa [mul_zero] at this
  -- the fixed point in the ball
  have hball : ∀ b : Site l → ℂ, b ∈ Metric.closedBall (0 : Site l → ℂ) ϱ ↔ ∀ x, ‖b x‖ ≤ ϱ :=
    fun b => by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hϱ0]
  have hmaps : Set.MapsTo Φ (Metric.closedBall 0 ϱ) (Metric.closedBall 0 ϱ) := fun b hb =>
    (hball _).2 (hΦ1 b ((hball b).1 hb))
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun b b' => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, dist_pi_le_iff (by positivity)]
    intro x
    rw [dist_eq_norm]
    have h1 := hΦ2 b b' ((hball _).1 b.property) ((hball _).1 b'.property)
      (dist (b : Site l → ℂ) b') (fun x => by rw [← dist_eq_norm]; exact dist_le_pi_dist _ _ x) x
    refine h1.trans_eq ?_
    norm_num
  obtain ⟨b, hb, hbfix, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontr (Metric.mem_closedBall_self hϱ0)
    (edist_ne_top _ _)
  have hb' := (hball b).1 hb
  have hDν : ∀ ν' : Site l → ℂ, (fun x => U x - β * (ν' x - ν x)) = D (ν' - ν) := fun ν' => by
    rw [hD]
    rfl
  refine ⟨ν + b, ⟨fun x => ?_, ?_, fun x => ?_⟩, fun ν' hν' => ?_⟩
  · rw [Pi.add_apply, add_sub_cancel_left]
    exact hb' x
  · rw [hDν, add_sub_cancel_left]
    exact (hN b hb').1
  · rw [hDν, add_sub_cancel_left, hBe]
    exact (hfix b).1 hbfix x
  · obtain ⟨h1, -, h3⟩ := hν'
    rw [hDν, hBe] at h3
    have h4 : Φ (ν' - ν) = ν' - ν := (hfix _).2 fun x => by
      rw [Pi.sub_apply, add_sub_cancel]
      exact h3 x
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist (ν' - ν) b := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := hδ ▸ dist_nonneg
    have h5 : δ ≤ 1 / 2 * δ := by
      conv_lhs => rw [hδ]
      rw [dist_pi_le_iff (by positivity)]
      intro x
      rw [dist_eq_norm]
      have h6 := hΦ2 (ν' - ν) b h1 hb' δ (fun x => by
        rw [← dist_eq_norm, hδ]; exact dist_le_pi_dist _ _ x) x
      rwa [h4, show Φ b = b from hbfix] at h6
    have h7 : dist (ν' - ν) b = 0 := by linarith
    rw [← dist_eq_zero.1 h7, add_sub_cancel]

/-! ### The marked root -/

/-- The powers in the smallness conditions of §22.3 [sub:restart-5]: `X = e^b`, `μ` the mass of
the diagonal, `W` the loss, `a = 24CX⁸` the product `4RAσ_β`. -/
private lemma root_numbers {C X μ W a : ℝ} (hC : 1 ≤ C) (hX : 1 ≤ X) (hμ : 0 ≤ μ)
    (hW : 2500 * C ^ 3 * X ^ 20 ≤ W) (hμW : μ * W ≤ 1) (ha : a = 24 * C * X ^ 8) :
    C * X ^ 3 * μ * (1 + a) ^ 2 ≤ 1 / 4 ∧ a * μ ≤ μ * W ∧ a * μ * X < 1 ∧
      C * X ^ 3 * (μ + a * μ) ≤ 1 ∧ C * X ^ 4 * (μ + a * μ) ≤ μ * W ∧
      1 ≤ W * (4 * (6 * X ^ 4) * X * (1 / (4 * (1 + a) ^ 2))) := by
  have hC0 : 0 < C := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = C ^ 3 * X ^ 20 := ⟨_, rfl⟩
  have hmono : ∀ i j : ℕ, i ≤ 3 → j ≤ 20 → C ^ i * X ^ j ≤ Z := fun i j hi hj => by
    rw [hZ]
    exact mul_le_mul (pow_le_pow_right₀ hC hi) (pow_le_pow_right₀ hX hj) (by positivity)
      (by positivity)
  have hZ1 : 1 ≤ Z := by simpa using hmono 0 0 (by norm_num) (by norm_num)
  have hZW : 2500 * Z ≤ W := by rw [hZ, ← mul_assoc]; exact hW
  have hZμ : 2500 * (Z * μ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hZW hμ
    linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have h8 : 1 ≤ C * X ^ 8 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hX)
  have ha1 : 1 + a ≤ 25 * (C * X ^ 8) := by rw [ha]; linarith
  have ha2 : (1 + a) ^ 2 ≤ 625 * (C ^ 2 * X ^ 16) :=
    (pow_le_pow_left₀ (by linarith) ha1 2).trans_eq (by ring)
  have hμa : μ + a * μ ≤ 25 * (C * X ^ 8) * μ := by
    have h1 := mul_le_mul_of_nonneg_right ha1 hμ
    linarith
  have hm : ∀ i j : ℕ, i ≤ 3 → j ≤ 20 → C ^ i * X ^ j * μ ≤ Z * μ := fun i j hi hj =>
    mul_le_mul_of_nonneg_right (hmono i j hi hj) hμ
  have hμZ : 2500 * (Z * μ) ≤ μ * W := by
    have h1 := mul_le_mul_of_nonneg_left hZW hμ
    linarith
  have hZμ0 : 0 ≤ Z * μ := mul_nonneg (by linarith) hμ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc C * X ^ 3 * μ * (1 + a) ^ 2 ≤ C * X ^ 3 * μ * (625 * (C ^ 2 * X ^ 16)) :=
          mul_le_mul_of_nonneg_left ha2 (by positivity)
      _ = 625 * (C ^ 3 * X ^ 19 * μ) := by ring
      _ ≤ 1 / 4 := by linarith [hm 3 19 (by norm_num) (by norm_num)]
  · have e : a * μ = 24 * (C ^ 1 * X ^ 8 * μ) := by rw [ha]; ring
    rw [e]
    linarith [hm 1 8 (by norm_num) (by norm_num)]
  · have e : a * μ * X = 24 * (C ^ 1 * X ^ 9 * μ) := by rw [ha]; ring
    rw [e]
    linarith [hm 1 9 (by norm_num) (by norm_num)]
  · calc C * X ^ 3 * (μ + a * μ) ≤ C * X ^ 3 * (25 * (C * X ^ 8) * μ) :=
          mul_le_mul_of_nonneg_left hμa (by positivity)
      _ = 25 * (C ^ 2 * X ^ 11 * μ) := by ring
      _ ≤ 1 := by linarith [hm 2 11 (by norm_num) (by norm_num)]
  · calc C * X ^ 4 * (μ + a * μ) ≤ C * X ^ 4 * (25 * (C * X ^ 8) * μ) :=
          mul_le_mul_of_nonneg_left hμa (by positivity)
      _ = 25 * (C ^ 2 * X ^ 12 * μ) := by ring
      _ ≤ μ * W := by linarith [hm 2 12 (by norm_num) (by norm_num)]
  · have e : W * (4 * (6 * X ^ 4) * X * (1 / (4 * (1 + a) ^ 2))) =
        W * (6 * X ^ 5) / (1 + a) ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    have h5 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX
    calc (1 + a) ^ 2 ≤ 625 * (C ^ 2 * X ^ 16) := ha2
      _ ≤ 2500 * Z := by linarith [hmono 2 16 (by norm_num) (by norm_num)]
      _ ≤ W * 1 := by linarith
      _ ≤ W * (6 * X ^ 5) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The loss `e^{C₀b}` with `C₀ = 20 + log K` is at least `K(e^b)^20`. -/
private lemma root_loss {K b : ℝ} (hK : 1 ≤ K) (hb : 1 ≤ b) :
    K * Real.exp b ^ 20 ≤ Real.exp ((20 + Real.log K) * b) := by
  have h1 : Real.log K ≤ Real.log K * b := le_mul_of_one_le_right (Real.log_nonneg hK) hb
  calc K * Real.exp b ^ 20 = Real.exp (Real.log K + 20 * b) := by
        rw [Real.exp_add, Real.exp_log (by linarith), ← Real.exp_natCast_mul]
        norm_num
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- If `β ≤ h²`, a diagonal `U − βb` with `|b| ≤ ϱ` has mass at most `μ + ϱ`. -/
private lemma root_mass {l : ℕ} [NeZero l] {h β μ ϱ : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hβh : β ≤ h ^ 2) (hϱ : 0 ≤ ϱ) {U b : Site l → ℂ} (hU : UnitMass h U μ)
    (hb : ∀ x, ‖b x‖ ≤ ϱ) : UnitMass h (fun x => U x - β * b x) (μ + ϱ) := by
  intro x m hm hml hhm
  have hcard : ((Packet.latBox x m m).card : ℝ) ≤ m * m := by
    have h1 : (Packet.latBox x m m).card ≤ m * m := by
      unfold Packet.latBox
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
    exact_mod_cast h1
  calc ∑ y ∈ Packet.latBox x m m, ‖U y - β * b y‖
      ≤ ∑ y ∈ Packet.latBox x m m, (‖U y‖ + h ^ 2 * ϱ) := by
        refine Finset.sum_le_sum fun y _ => (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
        exact mul_le_mul hβh (hb y) (norm_nonneg _) (sq_nonneg _)
    _ = (∑ y ∈ Packet.latBox x m m, ‖U y‖) + (Packet.latBox x m m).card * (h ^ 2 * ϱ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ μ + (m * m) * (h ^ 2 * ϱ) := by
        have := hU x m hm hml hhm
        gcongr
    _ = μ + (h * m) ^ 2 * ϱ := by ring
    _ ≤ μ + 1 * ϱ := by
        gcongr
        exact pow_le_one₀ (by positivity) hhm
    _ = μ + ϱ := by rw [one_mul]

/-- `|Q|y = y` for `y = Im ν` at a root, from the imaginary part of the diagonal equation. -/
private lemma root_absQ {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ}
    {ν : Site l → ℂ} (hH : RealSym H) (hβ : 0 ≤ β) (hu : IsUnit (fieldPencil H E β ν).det)
    (hν : ∀ x, ν x = (fieldPencil H E β ν)⁻¹ x x) (x : Site l) :
    ∑ z, ‖analyticQ (fieldPencil H E β ν)⁻¹ β x z‖ * (ν z).im = (ν x).im := by
  have h1 : (H - diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z)) * (fieldPencil H E β ν)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hu
  have h2 := Ward.weighted_column hH.1 h1 x
  rw [← hν x] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [root_resolvent_symm hH.1 hH.2 hu x z]
  change ‖(β : ℂ) * (fieldPencil H E β ν)⁻¹ x z ^ 2‖ * _ = _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ]
  have h3 : ((E : ℂ) + (β : ℂ) * ν z).im = β * (ν z).im := by simp
  rw [h3]
  ring

/-- The marked root of §22.3 [sub:restart-5]. The parameter `b` bounds the logarithms of the
prefactor and of the inverse rate in (22.7) [eq:G40], of `1/y`, of `1/(1 − q)` and of `log L`; the
diagonal `U` has mass at most `e^{−m}` on scaled unit squares. If `C₀b ≤ m`, there is a root for
`H + diag(U)` with positive imaginary part, the field changes by at most `e^{−m+C₀b}`, the kernel by
the same factor times `exp(−e^{−2b}r)`, and the root is the only solution within `e^{−C₀b}`. -/
theorem restart_markedRoot : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (h E β b m q : ℝ)
    (H : Matrix (Site l) (Site l) ℂ) (ν U : Site l → ℂ), 0 < h → h ≤ 1 → 2 ≤ h * l →
    0 < β → β ≤ h ^ 2 → 1 ≤ b → Real.log l ≤ Real.exp b → RealSym H →
    IsGappedRoot H E β q ν → Real.exp (-b) ≤ 1 - q → (∀ x, Real.exp (-b) ≤ (ν x).im) →
    ExpKernel h b (fieldPencil H E β ν)⁻¹ → UnitMass h U (Real.exp (-m)) → C₀ * b ≤ m →
    ∃ ν' : Site l → ℂ, IsPositiveRoot (H + diagonal U) E β ν' ∧
      (∀ x, ‖ν' x - ν x‖ ≤ Real.exp (-m + C₀ * b)) ∧
      (∀ x y, ‖(fieldPencil (H + diagonal U) E β ν')⁻¹ x y - (fieldPencil H E β ν)⁻¹ x y‖ ≤
        Real.exp (-m + C₀ * b) * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y)))) ∧
      ∀ ν'' : Site l → ℂ, IsUnit (fieldPencil (H + diagonal U) E β ν'').det →
        (∀ x, ν'' x = (fieldPencil (H + diagonal U) E β ν'')⁻¹ x x) →
        (∀ x, ‖ν'' x - ν x‖ ≤ Real.exp (-(C₀ * b))) → ν'' = ν' := by
  obtain ⟨C₁, hC₁, H₁⟩ := unitMass_sum
  obtain ⟨C₂, hC₂, H₂⟩ := kernel_change
  obtain ⟨C, hCd⟩ : ∃ C, C = max C₁ C₂ := ⟨_, rfl⟩
  have hC₁C : C₁ ≤ C := hCd ▸ le_max_left _ _
  have hC₂C : C₂ ≤ C := hCd ▸ le_max_right _ _
  have hC : 1 ≤ C := hC₁.trans hC₁C
  have hK : 1 ≤ 2500 * C ^ 3 := by linarith [one_le_pow₀ (n := 3) hC]
  refine ⟨20 + Real.log (2500 * C ^ 3), by linarith [Real.log_nonneg hK], ?_⟩
  intro l _ h E β b m q H ν U hh hh1 hhl hβ hβh hb hlog hH hν hgap hlow hG hU hm
  obtain ⟨⟨hu, hνe, -⟩, hq0, hq1, hQ⟩ := hν
  have hloss := root_loss hK hb
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp ((20 + Real.log (2500 * C ^ 3)) * b) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Real.exp (-m) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 24 * C * X ^ 8 := ⟨_, rfl⟩
  have eW : Real.exp (-m + (20 + Real.log (2500 * C ^ 3)) * b) = μ * W := by
    rw [Real.exp_add, hμ, hW]
  have eW' : Real.exp (-((20 + Real.log (2500 * C ^ 3)) * b)) = W⁻¹ := by rw [Real.exp_neg, hW]
  have eX : Real.exp (-b) = X⁻¹ := by rw [Real.exp_neg, hX]
  have eX3 : Real.exp (3 * b) = X ^ 3 := by rw [hX, ← Real.exp_natCast_mul]; norm_num
  have eX4 : Real.exp (4 * b) = X ^ 4 := by rw [hX, ← Real.exp_natCast_mul]; norm_num
  have hμW : μ * W ≤ 1 := by
    rw [← eW]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hW0 : 0 < W := hW ▸ Real.exp_pos _
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  have hμ0 : 0 ≤ μ := hμ ▸ (Real.exp_pos _).le
  rw [← hX, ← hW] at hloss
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := root_numbers hC hX1 hμ0 hloss hμW ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  rw [eW, eW']
  rw [← hμ] at hU
  rw [eX] at hgap
  simp only [eX] at hlow
  rw [← hX] at hlog
  -- the entries and row sums of the kernel
  have hA : ∀ x y, ‖(fieldPencil H E β ν)⁻¹ x y‖ ≤ X := fun x y => by
    refine (hG x y).trans ?_
    rw [hX]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by
      have : 0 ≤ Real.exp (-b) * (h * torusDist x y) := by positivity
      linarith))
  have hrow : ∀ (V : Site l → ℂ) (κ : ℝ), 0 ≤ κ → UnitMass h V κ → ∀ x,
      ∑ y, ‖(fieldPencil H E β ν)⁻¹ x y‖ * ‖V y‖ ≤ C * X ^ 3 * κ := fun V κ hκ hV x => by
    have h1 := (H₁ l h b κ _ V hh hh1 hhl (by linarith) hG hV x).1
    rw [eX3] at h1
    refine (Finset.sum_le_sum fun y _ => ?_).trans (h1.trans (by gcongr))
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.one_le_exp (by positivity))
  have hσ : ∀ x, β * ∑ y, ‖(fieldPencil H E β ν)⁻¹ x y‖ ≤ C * X ^ 3 := fun x => by
    have h1 : UnitMass h (fun _ : Site l => (0 : ℂ) - β * 1) (0 + 1) :=
      root_mass hh hβ.le hβh zero_le_one (fun _ _ _ _ _ => by simp) fun _ => by simp
    have h2 := hrow _ _ (by norm_num) h1 x
    rw [zero_add, mul_one (C * X ^ 3)] at h2
    refine le_of_eq_of_le ?_ h2
    have e : ‖(0 : ℂ) - β * 1‖ = β := by
      rw [zero_sub, norm_neg, mul_one, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    rw [e, ← Finset.sum_mul, mul_comm]
  -- the inverse of `1 − Q`
  have hinv : ∀ (f : Site l → ℂ) (t : ℝ),
      (∀ x, ‖f x - (analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ f) x‖ ≤ t) →
        ∀ x, ‖f x‖ ≤ 6 * X ^ 4 * t := by
    intro f t hf x
    have ht : 0 ≤ t := (norm_nonneg _).trans (hf x)
    have hXi : 0 < X⁻¹ := inv_pos.2 hX0
    have h1 := restart_supInverse (y := fun x => (ν x).im) (r := X ^ 2)
      (fun x => hXi.trans_le (hlow x)) (fun x z => by
        calc (ν x).im ≤ ‖ν x‖ := Complex.im_le_norm _
          _ ≤ X := by rw [hνe x]; exact hA x x
          _ = X ^ 2 * X⁻¹ := by field_simp
          _ ≤ X ^ 2 * (ν z).im := mul_le_mul_of_nonneg_left (hlow z) (by positivity))
      (fun x => (root_absQ hH hβ.le hu hνe x).le) ⟨hq0, hq1⟩ hQ hf x
    have hq2 : 1 / (1 - q) ≤ X := by
      rw [one_div]
      exact inv_le_of_inv_le₀ hX0 hgap
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ ht)
    calc 3 * X ^ 2 * (1 + Real.log l) / (1 - q)
        = 3 * X ^ 2 * (1 + Real.log l) * (1 / (1 - q)) := by ring
      _ ≤ 3 * X ^ 2 * (X + X) * X := by
          have h2 : 0 ≤ 1 / (1 - q) := by
            have : 0 < 1 - q := by linarith
            positivity
          gcongr
      _ = 6 * X ^ 4 := by ring
  have hsym : ∀ x y, H x y = H y x := fun x y =>
    (congrFun (congrFun (root_transpose_eq hH.1 hH.2) x) y).symm
  have ea : 4 * (6 * X ^ 4) * X * (C * X ^ 3) = a := by rw [ha]; ring
  have hR0 : 0 ≤ 6 * X ^ 4 := by positivity
  -- existence in the small ball
  obtain ⟨ν', ⟨hb1, hb2, hb3⟩, -⟩ := restart_rootCore (R := 6 * X ^ 4) (A := X)
    (σU := C * X ^ 3 * μ) (σβ := C * X ^ 3) hsym hβ.le hR0 hu hνe hinv hA (hrow U μ hμ0 hU) hσ
    (by rw [ea]; exact n1)
  have eϱ : 4 * (6 * X ^ 4) * X * (C * X ^ 3 * μ) = a * μ := by rw [← ea]; ring
  have hball : ∀ x, ‖ν' x - ν x‖ ≤ a * μ := fun x => (hb1 x).trans_eq eϱ
  -- uniqueness in the large ball
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = 1 / (4 * (1 + a) ^ 2) := ⟨_, rfl⟩
  have hpa : 0 < (1 + a) ^ 2 := by positivity
  have hσσ : C * X ^ 3 * μ ≤ σ := by
    rw [hσd, le_div_iff₀ (by positivity)]
    linarith
  have huniq := restart_rootCore (R := 6 * X ^ 4) (A := X) (σU := σ) (σβ := C * X ^ 3)
    hsym hβ.le hR0 hu hνe hinv hA (fun x => (hrow U μ hμ0 hU x).trans hσσ) hσ
    (by rw [ea, hσd]; exact (by field_simp : 1 / (4 * (1 + a) ^ 2) * (1 + a) ^ 2 = 1 / 4).le)
  -- the change of the kernel
  have hmass := root_mass hh hβ.le hβh (mul_nonneg ha0 hμ0) hU (b := fun x => ν' x - ν x) hball
  have hμ' : 0 ≤ μ + a * μ := by positivity
  have hker := (H₂ l h b (μ + a * μ) (fieldPencil H E β ν) _ hh hh1 hhl (by linarith) hu hG hmass
    (by
      rw [eX3]
      refine le_trans ?_ n4
      gcongr)).2
  refine ⟨ν', ⟨hb2, hb3, fun x => ?_⟩, fun x => (hball x).trans n2, fun x y => ?_,
    fun ν'' h1 h2 h3 => ?_⟩
  · have h1 : |(ν' x - ν x).im| ≤ a * μ := (Complex.abs_im_le_norm _).trans (hball x)
    rw [Complex.sub_im] at h1
    have h2 : a * μ < X⁻¹ := by
      rw [← one_div, lt_div_iff₀ hX0]
      exact n3
    linarith [(abs_le.1 h1).1, hlow x]
  · rw [root_pencil_shift H E β ν ν' U]
    refine (hker x y).trans ?_
    rw [eX4]
    refine mul_le_mul (le_trans (by gcongr) n5) (Real.exp_le_exp.2 (neg_le_neg ?_))
      (Real.exp_pos _).le (by positivity)
    have hd : 0 ≤ h * (torusDist x y : ℝ) := by positivity
    have h2 : Real.exp (-(2 * b)) ≤ Real.exp (-b) / 2 := by
      have h4 : Real.exp (-(2 * b)) = Real.exp (-b) * Real.exp (-b) := by
        rw [← Real.exp_add]; ring_nf
      have h5 : Real.exp (-b) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp b])
      rw [h4]
      have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-b)).le
      linarith
    have := mul_le_mul_of_nonneg_right h2 hd
    linarith
  · refine huniq.unique ⟨fun x => (h3 x).trans ?_, h1, h2⟩ ⟨fun x => (hb1 x).trans ?_, hb2, hb3⟩
    · rw [inv_le_iff_one_le_mul₀' hW0, hσd]
      exact n6
    · exact mul_le_mul_of_nonneg_left hσσ (by positivity)

end AndersonEdge
