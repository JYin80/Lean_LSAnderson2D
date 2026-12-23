module

public import Anderson2D.Flow.Entrance

/-!
# Compactness of the kernel at the entrance and the weighted row bounds

The compactness (9.7) at the entrance from the low moments and the mass cap, the weighted
kernel bound (9.9) from the shell bounds, and the mixed term (9.10) of the row drift.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-! ### The torus distance and the scaled distance -/

/-- The cyclic distance of `a` and `b` is the smaller of the two representatives of `a - b`. -/
private theorem cpt_val_diff (p q : ZMod l) : min (p - q).val (q - p).val ≤ p.val + q.val := by
  rcases le_total q.val p.val with h | h
  · rw [ZMod.val_sub h]
    omega
  · rw [ZMod.val_sub h]
    omega

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
private theorem cpt_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  unfold cyclicDist
  exact min_comm _ _

/-- The triangle inequality for the cyclic distance. -/
private theorem cpt_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  unfold cyclicDist
  have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
    have := ZMod.val_add_le (a - b) (b - c)
    rwa [sub_add_sub_cancel] at this
  have h2 : (c - a).val ≤ (c - b).val + (b - a).val := by
    have := ZMod.val_add_le (c - b) (b - a)
    rwa [sub_add_sub_cancel] at this
  have h3 := cpt_val_diff (a - b) (c - b)
  have h4 := cpt_val_diff (b - c) (b - a)
  rw [sub_sub_sub_cancel_right] at h3
  rw [sub_sub_sub_cancel_left] at h4
  have e1 : c - b - (a - b) = c - a := by ring
  have e2 : b - a - (b - c) = c - a := by ring
  rw [e1] at h3
  rw [e2] at h4
  omega

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem cpt_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, cpt_cyclicDist_comm x.1, cpt_cyclicDist_comm x.2]

/-- The triangle inequality for the torus distance. -/
private theorem cpt_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := cpt_cyclicDist_triangle x.1 y.1 z.1
  have h2 := cpt_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The scaled distance is nonnegative. -/
private theorem cpt_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The scaled distance is symmetric. -/
private theorem cpt_rho_comm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  unfold RespData.rho
  rw [cpt_torusDist_comm]

/-- The triangle inequality for the scaled distance. -/
private theorem cpt_rho_triangle (d : RespData l) (a b c : Site l) :
    d.rho a c ≤ d.rho a b + d.rho b c := by
  unfold RespData.rho
  have h : (torusDist a c : ℝ) ≤ torusDist a b + torusDist b c := by
    exact_mod_cast cpt_torusDist_triangle a b c
  nlinarith [Real.sqrt_nonneg d.h]

/-! ### Consequences of the Markov hypotheses -/

/-- `∑_b P_ab = 1` with positive masses forces `𝔪 > 0`. -/
private theorem cpt_m_pos (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hP : ∀ a, ∑ b, d.P a b = 1) : 0 < d.m := by
  by_contra hm
  push Not at hm
  have h0 : ∑ b, d.P 0 b ≤ 0 := Finset.sum_nonpos fun b _ => by
    have hden : d.m * d.mass 0 * d.mass b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm (hc 0).le) (hc b).le
    exact mul_nonpos_of_nonneg_of_nonpos (hc b).le
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hden)
  linarith [hP 0]

/-- Positive masses force `h > 0`. -/
private theorem cpt_h_pos (d : RespData l) (hc : ∀ a, 0 < d.mass a) : 0 < d.h := by
  by_contra h
  push Not at h
  have h1 := hc 0
  have h2 : d.mass 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  linarith

/-- `D ≥ 0`. -/
private theorem cpt_D_nonneg (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hP : ∀ a, ∑ b, d.P a b = 1) (a b : Site l) : 0 ≤ d.D a b :=
  div_nonneg (sq_nonneg _) (mul_pos (mul_pos (cpt_m_pos d hc hP) (hc a)) (hc b)).le

/-- `P ≥ 0`. -/
private theorem cpt_P_nonneg (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hP : ∀ a, ∑ b, d.P a b = 1) (a b : Site l) : 0 ≤ d.P a b :=
  mul_nonneg (hc b).le (cpt_D_nonneg d hc hP a b)

/-- Reversibility `c_a P_ab = c_b P_ba` from the symmetry of `D`. -/
private theorem cpt_rev (d : RespData l) (hD : ∀ a b, d.D a b = d.D b a) (a b : Site l) :
    d.mass a * d.P a b = d.mass b * d.P b a := by
  unfold RespData.P
  rw [hD a b]
  ring

/-- `J_k ≥ 0`. -/
private theorem cpt_J_nonneg (d : RespData l) (hc : ∀ a, 0 < d.mass a) (k : ℕ) : 0 ≤ d.J k :=
  Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (pow_nonneg (cpt_rho_nonneg d a b) _)) (sq_nonneg _)

/-- Each row sum is at most `J_k`. -/
private theorem cpt_J_row (d : RespData l) (k : ℕ) (a : Site l) :
    ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 ≤ d.J k :=
  le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- Each column sum is at most `J_k` (symmetry of `ρ` and `D`). -/
private theorem cpt_J_col (d : RespData l) (hD : ∀ a b, d.D a b = d.D b a) (k : ℕ) (a : Site l) :
    ∑ x, d.mass x * d.rho x a ^ (2 * k) * d.D x a ^ 2 ≤ d.J k := by
  have : ∑ x, d.mass x * d.rho x a ^ (2 * k) * d.D x a ^ 2 =
      ∑ x, d.mass x * d.rho a x ^ (2 * k) * d.D a x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [cpt_rho_comm d x a, hD x a]
  rw [this]
  exact cpt_J_row d k a

/-! ### The operator bound on `L²(c)` -/

/-- Weighted Cauchy–Schwarz on a finite set. -/
private theorem cpt_wcs {ι : Type*} (s : Finset ι) {c x y : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i ∈ s, c i * (x i * y i)) ^ 2 ≤ (∑ i ∈ s, c i * x i ^ 2) * ∑ i ∈ s, c i * y i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => mul_nonneg (hc i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hc i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))

/-- Entrywise domination of a kernel by a nonnegative kernel with an `L²(c)` bound. -/
private theorem cpt_L2_dom {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {M : Matrix (Site l) (Site l) ℂ}
    {N : Site l → Site l → ℝ} (hMN : ∀ a b, ‖M a b‖ ≤ N a b) {t : ℝ}
    (h : L2cLe c (of fun a b => ((N a b : ℝ) : ℂ)) t) : L2cLe c M t := by
  intro f
  have h1 := h (fun b => ((‖f b‖ : ℝ) : ℂ))
  have key : ∀ a, ‖(M *ᵥ f) a‖ ≤
      ‖((of fun a b => ((N a b : ℝ) : ℂ)) *ᵥ fun b => ((‖f b‖ : ℝ) : ℂ)) a‖ := by
    intro a
    have hN : ((of fun a b => ((N a b : ℝ) : ℂ)) *ᵥ fun b => ((‖f b‖ : ℝ) : ℂ)) a =
        ((∑ b, N a b * ‖f b‖ : ℝ) : ℂ) := by
      simp [mulVec, dotProduct]
    rw [hN, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMN a b) (norm_nonneg _)
  calc ∑ a, c a * ‖(M *ᵥ f) a‖ ^ 2
      ≤ ∑ a, c a * ‖((of fun a b => ((N a b : ℝ) : ℂ)) *ᵥ fun b => ((‖f b‖ : ℝ) : ℂ)) a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (key a) 2) (hc a)
    _ ≤ t ^ 2 * ∑ a, c a * ‖((‖f a‖ : ℝ) : ℂ)‖ ^ 2 := h1
    _ = t ^ 2 * ∑ a, c a * ‖f a‖ ^ 2 := by
        simp only [Complex.norm_real, norm_norm]

/-- Monotonicity in the bound. -/
private theorem cpt_L2_mono {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {M : Matrix (Site l) (Site l) ℂ}
    {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (h : L2cLe c M t) : L2cLe c M t' := fun f =>
  (h f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)))

/-- The zero kernel has every bound. -/
private theorem cpt_L2_zero {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (t : ℝ) :
    L2cLe c (0 : Matrix (Site l) (Site l) ℂ) t := fun f => by
  simp only [zero_mulVec, Pi.zero_apply, norm_zero]
  simpa using mul_nonneg (sq_nonneg t)
    (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg ‖f a‖))

/-- Minkowski: the bounds add. -/
private theorem cpt_L2_add {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {M N : Matrix (Site l) (Site l) ℂ}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hM : L2cLe c M s) (hN : L2cLe c N t) :
    L2cLe c (M + N) (s + t) := by
  intro f
  have h1 := hM f
  have h2 := hN f
  set Φ := ∑ a, c a * ‖f a‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)
  have hcs := cpt_wcs Finset.univ (c := c) (x := fun a => ‖(M *ᵥ f) a‖)
    (y := fun a => ‖(N *ᵥ f) a‖) hc
  have hst : ∑ a, c a * (‖(M *ᵥ f) a‖ * ‖(N *ᵥ f) a‖) ≤ s * t * Φ := by
    have h3 : (∑ a, c a * (‖(M *ᵥ f) a‖ * ‖(N *ᵥ f) a‖)) ^ 2 ≤ (s * t * Φ) ^ 2 := by
      refine hcs.trans ?_
      calc (∑ a, c a * ‖(M *ᵥ f) a‖ ^ 2) * ∑ a, c a * ‖(N *ᵥ f) a‖ ^ 2
          ≤ (s ^ 2 * Φ) * (t ^ 2 * Φ) :=
            mul_le_mul h1 h2 (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) hΦ0)
        _ = (s * t * Φ) ^ 2 := by ring
    exact le_of_sq_le_sq h3 (mul_nonneg (mul_nonneg hs ht) hΦ0)
  calc ∑ a, c a * ‖((M + N) *ᵥ f) a‖ ^ 2
      ≤ ∑ a, c a * (‖(M *ᵥ f) a‖ ^ 2 + 2 * (‖(M *ᵥ f) a‖ * ‖(N *ᵥ f) a‖) +
          ‖(N *ᵥ f) a‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hc a)
        have hn : ‖((M + N) *ᵥ f) a‖ ≤ ‖(M *ᵥ f) a‖ + ‖(N *ᵥ f) a‖ := by
          rw [add_mulVec, Pi.add_apply]
          exact norm_add_le _ _
        nlinarith [norm_nonneg (((M + N) *ᵥ f) a), norm_nonneg ((M *ᵥ f) a),
          norm_nonneg ((N *ᵥ f) a)]
    _ = (∑ a, c a * ‖(M *ᵥ f) a‖ ^ 2) + 2 * (∑ a, c a * (‖(M *ᵥ f) a‖ * ‖(N *ᵥ f) a‖)) +
          ∑ a, c a * ‖(N *ᵥ f) a‖ ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun a _ => by ring)) rfl
    _ ≤ s ^ 2 * Φ + 2 * (s * t * Φ) + t ^ 2 * Φ := by linarith
    _ = (s + t) ^ 2 * Φ := by ring

/-- A nonnegative multiple of a kernel with an `L²(c)` bound. -/
private theorem cpt_L2_scale {c : Site l → ℝ} {K : Site l → Site l → ℝ}
    {t r : ℝ} (hr : 0 ≤ r) (h : L2cLe c (of fun a b => ((K a b : ℝ) : ℂ)) t) :
    L2cLe c (of fun a b => ((r * K a b : ℝ) : ℂ)) (r * t) := by
  intro f
  have h1 := h f
  have e : (of fun a b => ((r * K a b : ℝ) : ℂ)) =
      (r : ℂ) • (of fun a b => ((K a b : ℝ) : ℂ)) := by
    ext a b
    simp
  have e2 : ∀ a, ‖((of fun a b => ((r * K a b : ℝ) : ℂ)) *ᵥ f) a‖ =
      r * ‖((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ f) a‖ := by
    intro a
    rw [e, smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  calc ∑ a, c a * ‖((of fun a b => ((r * K a b : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2
      = r ^ 2 * ∑ a, c a * ‖((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [e2 a]
        ring
    _ ≤ r ^ 2 * (t ^ 2 * ∑ a, c a * ‖f a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    _ = (r * t) ^ 2 * ∑ a, c a * ‖f a‖ ^ 2 := by ring

/-- A finite sum of kernels with `L²(c)` bounds. -/
private theorem cpt_L2_sum {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {F : ℕ → Site l → Site l → ℝ}
    {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (h : ∀ n, L2cLe c (of fun a b => ((F n a b : ℝ) : ℂ)) (t n)) (N : ℕ) :
    L2cLe c (of fun a b => ((∑ n ∈ Finset.range N, F n a b : ℝ) : ℂ))
      (∑ n ∈ Finset.range N, t n) := by
  induction N with
  | zero =>
    have e : (of fun a b => ((∑ n ∈ Finset.range 0, F n a b : ℝ) : ℂ)) = 0 := by
      ext a b
      simp
    rw [e]
    exact cpt_L2_zero hc _
  | succ N ih =>
    have e : (of fun a b => ((∑ n ∈ Finset.range (N + 1), F n a b : ℝ) : ℂ)) =
        (of fun a b => ((∑ n ∈ Finset.range N, F n a b : ℝ) : ℂ)) +
          (of fun a b => ((F N a b : ℝ) : ℂ)) := by
      ext a b
      simp [Finset.sum_range_succ]
    rw [e, Finset.sum_range_succ]
    exact cpt_L2_add hc (Finset.sum_nonneg fun n _ => ht n) (ht N) ih (h N)

/-- The Schur test for a reversible nonnegative kernel with row sums at most `α`. -/
private theorem cpt_schur {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {K : Site l → Site l → ℝ}
    (hK : ∀ a b, 0 ≤ K a b) (hrev : ∀ a b, c a * K a b = c b * K b a) {α : ℝ} (hα : 0 ≤ α)
    (hrow : ∀ a, ∑ b, K a b ≤ α) : L2cLe c (of fun a b => ((K a b : ℝ) : ℂ)) α := by
  intro f
  have h1 : ∀ a, ‖((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 ≤
      α * ∑ b, K a b * ‖f b‖ ^ 2 := by
    intro a
    have e : ‖((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ f) a‖ ≤ ∑ b, K a b * ‖f b‖ := by
      simp only [mulVec, dotProduct, of_apply]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK a b)]
    have hcs := cpt_wcs Finset.univ (c := K a) (x := fun _ => (1 : ℝ)) (y := fun b => ‖f b‖)
      (hK a)
    simp only [one_mul, one_pow, mul_one] at hcs
    calc ‖((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 ≤ (∑ b, K a b * ‖f b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) e 2
      _ ≤ (∑ b, K a b) * ∑ b, K a b * ‖f b‖ ^ 2 := hcs
      _ ≤ α * ∑ b, K a b * ‖f b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow a)
            (Finset.sum_nonneg fun b _ => mul_nonneg (hK a b) (sq_nonneg _))
  calc ∑ a, c a * ‖((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2
      ≤ ∑ a, c a * (α * ∑ b, K a b * ‖f b‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hc a)
    _ = α * ∑ b, ‖f b‖ ^ 2 * ∑ a, c a * K a b := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = α * ∑ b, ‖f b‖ ^ 2 * (c b * ∑ a, K b a) := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have : ∑ a, c a * K a b = c b * ∑ a, K b a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => hrev a b
        rw [this]
    _ ≤ α * ∑ b, ‖f b‖ ^ 2 * (c b * α) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hα
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrow b) (hc b))
          (sq_nonneg _)
    _ = α ^ 2 * ∑ b, c b * ‖f b‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- A pairing of nonnegative vectors through a kernel with an `L²(c)` bound. -/
private theorem cpt_pair {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {K : Site l → Site l → ℝ}
    (hK : ∀ a b, 0 ≤ K a b) {t : ℝ} (h : L2cLe c (of fun a b => ((K a b : ℝ) : ℂ)) t)
    {g w : Site l → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (∑ a, c a * (g a * ∑ b, K a b * w b)) ^ 2 ≤
      t ^ 2 * ((∑ a, c a * g a ^ 2) * ∑ a, c a * w a ^ 2) := by
  have hcs := cpt_wcs Finset.univ (c := c) (x := g) (y := fun a => ∑ b, K a b * w b) hc
  have h1 := h (fun b => ((w b : ℝ) : ℂ))
  have e : ∀ a, ‖((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ fun b => ((w b : ℝ) : ℂ)) a‖ =
      ∑ b, K a b * w b := by
    intro a
    have : ((of fun a b => ((K a b : ℝ) : ℂ)) *ᵥ fun b => ((w b : ℝ) : ℂ)) a =
        ((∑ b, K a b * w b : ℝ) : ℂ) := by
      simp [mulVec, dotProduct]
    rw [this, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hK a b) (hw b))]
  simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  refine hcs.trans ?_
  calc (∑ a, c a * g a ^ 2) * ∑ a, c a * (∑ b, K a b * w b) ^ 2
      ≤ (∑ a, c a * g a ^ 2) * (t ^ 2 * ∑ a, c a * w a ^ 2) :=
        mul_le_mul_of_nonneg_left h1
          (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    _ = t ^ 2 * ((∑ a, c a * g a ^ 2) * ∑ a, c a * w a ^ 2) := by ring

/-- The kernel `P` has `L²(c)` norm at most one. -/
private theorem cpt_P_L2 (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hP : ∀ a, ∑ b, d.P a b = 1) (hD : ∀ a b, d.D a b = d.D b a) :
    L2cLe d.mass (of fun a b => ((d.P a b : ℝ) : ℂ)) 1 :=
  cpt_schur (fun a => (hc a).le) (cpt_P_nonneg d hc hP) (cpt_rev d hD) zero_le_one
    (fun a => (hP a).le)

/-! ### Dyadic shells -/

/-- Finitely many dyadic shells `[2ⁿR, 2ⁿ⁺¹R)` cover every value of a function on pairs. -/
private theorem cpt_exists_N (ρ : Site l → Site l → ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, ∀ a b, ρ a b < 2 ^ N * R := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun p : Site l × Site l => ρ p.1 p.2)).bddAbove
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / R) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun a b => ?_⟩
  have h1 : ρ a b ≤ M := hM ⟨(a, b), rfl⟩
  rw [div_lt_iff₀ hR] at hN
  linarith

/-- A point of `[R, 2ᴺR)` lies in a shell `[2ⁿR, 2ⁿ⁺¹R)` with `n < N`. -/
private theorem cpt_shell_index {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) {N : ℕ}
    (hN : x < 2 ^ N * R) : ∃ n, n < N ∧ 2 ^ n * R ≤ x ∧ x < 2 ^ (n + 1) * R := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := x / R) (y := (2 : ℝ))
    ((one_le_div hR).2 hx) (by norm_num)
  refine ⟨n, ?_, ?_, ?_⟩
  · have h3 : (2 : ℝ) ^ n < 2 ^ N := lt_of_le_of_lt h1 ((div_lt_iff₀ hR).2 hN)
    exact (pow_lt_pow_iff_right₀ (by norm_num)).1 h3
  · rwa [le_div_iff₀ hR] at h1
  · rwa [div_lt_iff₀ hR] at h2

/-- A geometric sum of ratio at most `1/2` is at most `2`. -/
private theorem cpt_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ Finset.range N, r ^ n ≤ 2 - 2 * r ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : 0 ≤ r ^ N := pow_nonneg hr0 N
    nlinarith

/-- The mass of the far region weighted by `ρ^{-120}` decays like `R^{-118}`. -/
private theorem cpt_tail (d : RespData l) (hc : ∀ a, 0 < d.mass a) {KV : ℝ} (hcap : MassCap d KV)
    {R : ℝ} (hR : 1 ≤ R) (a : Site l) :
    ∑ b, d.mass b * (if R ≤ d.rho a b then ((d.rho a b ^ 60)⁻¹) ^ 2 else 0) ≤
      8 * KV / R ^ 118 := by
  have hR0 : 0 < R := by linarith
  have hind : ∀ (b : Site l) (p : Prop) [Decidable p], 0 ≤ (if p then d.mass b else 0) :=
    fun b p _ => by split_ifs <;> [exact (hc b).le; exact le_rfl]
  have hKV : 0 ≤ KV := by
    have h := hcap a 1 le_rfl
    have h0 : 0 ≤ ∑ b, (if d.rho a b ≤ 1 then d.mass b else 0) :=
      Finset.sum_nonneg fun b _ => hind b _
    linarith
  obtain ⟨N, hN⟩ := cpt_exists_N (fun a b => d.rho a b) hR0
  have hterm : ∀ n : ℕ, ∀ b, 0 ≤ (if d.rho a b ≤ 2 ^ (n + 1) * R then d.mass b else 0) /
      (2 ^ n * R) ^ 120 := fun n b => div_nonneg (hind b _) (by positivity)
  have hpt : ∀ b, d.mass b * (if R ≤ d.rho a b then ((d.rho a b ^ 60)⁻¹) ^ 2 else 0) ≤
      ∑ n ∈ Finset.range N,
        (if d.rho a b ≤ 2 ^ (n + 1) * R then d.mass b else 0) / (2 ^ n * R) ^ 120 := by
    intro b
    by_cases hb : R ≤ d.rho a b
    · obtain ⟨n, hnN, h1, h2⟩ := cpt_shell_index hR0 hb (hN a b)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun n => (if d.rho a b ≤ 2 ^ (n + 1) * R then d.mass b else 0) /
          (2 ^ n * R) ^ 120) (fun n _ => hterm n b) (Finset.mem_range.2 hnN))
      have hρ : (2 ^ n * R) ^ 120 ≤ d.rho a b ^ 120 := pow_le_pow_left₀ (by positivity) h1 120
      have hpos : 0 < (2 ^ n * R) ^ 120 := by positivity
      have e : ((d.rho a b ^ 60)⁻¹) ^ 2 = (d.rho a b ^ 120)⁻¹ := by
        rw [inv_pow, ← pow_mul]
      simp only [hb, h2.le, ite_true]
      rw [e, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hρ) (hc b).le
    · simp only [hb, ite_false, mul_zero]
      exact Finset.sum_nonneg fun n _ => hterm n b
  have hn : ∀ n : ℕ, (∑ b, (if d.rho a b ≤ 2 ^ (n + 1) * R then d.mass b else 0)) /
      (2 ^ n * R) ^ 120 ≤ 4 * KV / R ^ 118 * (1 / 2) ^ n := by
    intro n
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ n := ⟨_, rfl⟩
    have hx1 : (1 : ℝ) ≤ x := hx ▸ one_le_pow₀ (by norm_num)
    have hx0 : 0 < x := by linarith
    have hcap' := hcap a (2 ^ (n + 1) * R) (by
      have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith)
    have e1 : (2 : ℝ) ^ (n + 1) = 2 * x := by rw [pow_succ, ← hx]; ring
    have e2 : (1 / 2 : ℝ) ^ n = 1 / x := by rw [_root_.one_div_pow, hx]
    rw [e1] at hcap' ⊢
    rw [← hx, e2, div_le_iff₀ (by positivity)]
    refine hcap'.trans ?_
    have key : 4 * KV / R ^ 118 * (1 / x) * (x * R) ^ 120 = 4 * KV * x ^ 119 * R ^ 2 := by
      field_simp
    rw [key]
    have e3 : KV * (2 * x * R) ^ 2 = 4 * KV * x ^ 2 * R ^ 2 := by ring
    rw [e3]
    have h4 : x ^ 2 ≤ x ^ 119 := pow_le_pow_right₀ hx1 (by norm_num)
    have h5 : 0 ≤ 4 * KV * R ^ 2 := by positivity
    nlinarith
  calc ∑ b, d.mass b * (if R ≤ d.rho a b then ((d.rho a b ^ 60)⁻¹) ^ 2 else 0)
      ≤ ∑ b, ∑ n ∈ Finset.range N,
        (if d.rho a b ≤ 2 ^ (n + 1) * R then d.mass b else 0) / (2 ^ n * R) ^ 120 :=
        Finset.sum_le_sum fun b _ => hpt b
    _ = ∑ n ∈ Finset.range N, (∑ b, (if d.rho a b ≤ 2 ^ (n + 1) * R then d.mass b else 0)) /
          (2 ^ n * R) ^ 120 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => (Finset.sum_div _ _ _).symm
    _ ≤ ∑ n ∈ Finset.range N, 4 * KV / R ^ 118 * (1 / 2) ^ n :=
        Finset.sum_le_sum fun n _ => hn n
    _ = 4 * KV / R ^ 118 * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * KV / R ^ 118 * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := cpt_geom_le (r := 1 / 2) (by norm_num) le_rfl N
        have h0 : 0 ≤ ((1 : ℝ) / 2) ^ N := by positivity
        linarith
    _ = 8 * KV / R ^ 118 := by ring

/-- The far cutoff from `J₆₀` and the mass cap: `‖1_{ρ ≥ R}P‖_{L²(c)} ≤ ω` once
`8 K₆₀ K_V ≤ ω² R`. -/
private theorem cpt_far (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hP : ∀ a, ∑ b, d.P a b = 1)
    (hD : ∀ a b, d.D a b = d.D b a) {KV K60 ω : ℝ} (hcap : MassCap d KV) (hJ : d.J 60 ≤ K60)
    {R : ℝ} (hR : 1 ≤ R) (hRK : 8 * K60 * KV ≤ ω ^ 2 * R) (hω : 0 ≤ ω) :
    L2cLe d.mass (of fun a b => ((if R ≤ d.rho a b then d.P a b else 0 : ℝ) : ℂ)) ω := by
  have hR0 : 0 < R := by linarith
  refine cpt_schur (fun a => (hc a).le) (fun a b => ?_) (fun a b => ?_) hω (fun a => ?_)
  · by_cases h : R ≤ d.rho a b
    · simp only [h, ite_true]
      exact cpt_P_nonneg d hc hP a b
    · simp only [h, ite_false, le_refl]
  · by_cases h : R ≤ d.rho a b
    · have h' : R ≤ d.rho b a := by rwa [cpt_rho_comm d b a]
      simp only [h, h', ite_true]
      exact cpt_rev d hD a b
    · have h' : ¬ R ≤ d.rho b a := by rwa [cpt_rho_comm d b a]
      simp only [h, h', ite_false, mul_zero]
  · have hK60 : 0 ≤ K60 := (cpt_J_nonneg d hc 60).trans hJ
    have e1 : ∀ b, (if R ≤ d.rho a b then d.P a b else 0) =
        d.mass b * ((d.rho a b ^ 60 * d.D a b) *
          (if R ≤ d.rho a b then (d.rho a b ^ 60)⁻¹ else 0)) := by
      intro b
      by_cases h : R ≤ d.rho a b
      · have hρ : d.rho a b ^ 60 ≠ 0 := (pow_pos (by linarith) 60).ne'
        have hρ' : d.rho a b ≠ 0 := (by linarith : 0 < d.rho a b).ne'
        simp only [h, ite_true]
        change d.mass b * d.D a b = _
        field_simp
      · simp [h]
    have hwcs : (∑ b, d.mass b * ((d.rho a b ^ 60 * d.D a b) *
          (if R ≤ d.rho a b then (d.rho a b ^ 60)⁻¹ else 0))) ^ 2 ≤
        (∑ b, d.mass b * (d.rho a b ^ 60 * d.D a b) ^ 2) *
          ∑ b, d.mass b * (if R ≤ d.rho a b then (d.rho a b ^ 60)⁻¹ else 0) ^ 2 :=
      cpt_wcs Finset.univ (fun b => (hc b).le)
    have hA : ∑ b, d.mass b * (d.rho a b ^ 60 * d.D a b) ^ 2 ≤ K60 :=
      (Finset.sum_le_sum fun b _ => le_of_eq (by ring)).trans ((cpt_J_row d 60 a).trans hJ)
    have hB : ∑ b, d.mass b * (if R ≤ d.rho a b then (d.rho a b ^ 60)⁻¹ else 0) ^ 2 ≤
        8 * KV / R ^ 118 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (cpt_tail d hc hcap hR a)
      by_cases h : R ≤ d.rho a b <;> simp [h]
    have hB0 : 0 ≤ ∑ b, d.mass b * (if R ≤ d.rho a b then (d.rho a b ^ 60)⁻¹ else 0) ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hc b).le (sq_nonneg _)
    rw [Finset.sum_congr rfl fun b _ => e1 b]
    have hR118 : R ≤ R ^ 118 := le_self_pow₀ hR (by norm_num)
    have hfin : K60 * (8 * KV / R ^ 118) ≤ ω ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc K60 * (8 * KV) = 8 * K60 * KV := by ring
        _ ≤ ω ^ 2 * R := hRK
        _ ≤ ω ^ 2 * R ^ 118 := mul_le_mul_of_nonneg_left hR118 (sq_nonneg ω)
    refine le_of_sq_le_sq (hwcs.trans ((mul_le_mul hA hB hB0 hK60).trans hfin)) hω

/-! ### Cells of the grid -/

/-- Two points of one arc of a comparable partition are at cyclic distance at most `κ₊ℓ`. -/
private theorem cpt_arc_dist {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : Spatial.ArcComparable cz κm κp ℓ) {x y : ZMod l} (hxy : cz x = cz y) :
    (cyclicDist x y : ℝ) ≤ κp * ℓ := by
  obtain ⟨a, len, -, -, hmem, -, hup⟩ := h (cz x)
  have hx : (x - a).val < len := (hmem x).1 rfl
  have hy : (y - a).val < len := (hmem y).1 hxy.symm
  have h1 : cyclicDist x y < len := by
    unfold cyclicDist
    rcases le_total (y - a).val (x - a).val with h1 | h1
    · have h2 := ZMod.val_sub h1
      rw [sub_sub_sub_cancel_right] at h2
      omega
    · have h2 := ZMod.val_sub h1
      rw [sub_sub_sub_cancel_right] at h2
      omega
  have h2 : (cyclicDist x y : ℝ) ≤ len := by exact_mod_cast h1.le
  linarith

/-- Two sites of one cell are at scaled distance at most `κ₊`. -/
private theorem cpt_cell_rho (d : RespData l) (hh : 0 < d.h) (G : Spatial.CellGrid l) {κm κp : ℝ}
    (hG : G.Comparable κm κp (ellOf d)) {a b : Site l} (hab : G.cell a = G.cell b) :
    d.rho a b ≤ κp := by
  have h1 : (cyclicDist a.1 b.1 : ℝ) ≤ κp * ellOf d := cpt_arc_dist hG.1 (congrArg Prod.fst hab)
  have h2 : (cyclicDist a.2 b.2 : ℝ) ≤ κp * ellOf d := cpt_arc_dist hG.2 (congrArg Prod.snd hab)
  have h3 : (torusDist a b : ℝ) ≤ κp * ellOf d := by
    unfold torusDist
    rw [Nat.cast_max]
    exact max_le h1 h2
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  calc d.rho a b = (torusDist a b : ℝ) * Real.sqrt d.h := rfl
    _ ≤ κp * ellOf d * Real.sqrt d.h := mul_le_mul_of_nonneg_right h3 hs.le
    _ = κp := by
        unfold ellOf
        field_simp

/-- A sum over the sites is the sum over the cells of the sums over each cell. -/
private theorem cpt_sum_cells (G : Spatial.CellGrid l) (H : Site l → ℝ) :
    ∑ a, H a = ∑ I, ∑ a ∈ cellSet G I, H a :=
  (Finset.sum_fiberwise Finset.univ G.cell H).symm

open scoped Classical in
/-- The number of cells near a given cell at scale `R` is at most `K_V(R + 2κ₊)²/m₋`. -/
private theorem cpt_near_card (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hh : 0 < d.h)
    (G : Spatial.CellGrid l)
    {κm κp mlo KV R : ℝ} (hκ : 0 < κp) (hm : 0 < mlo) (hG : G.Comparable κm κp (ellOf d))
    (hmass : ∀ I, mlo ≤ G.cellMass d.mass I) (hcap : MassCap d KV) (hR : 1 ≤ R)
    (I : Fin G.k₁ × Fin G.k₂) :
    ((Finset.univ.filter fun I' : Fin G.k₁ × Fin G.k₂ =>
        ∃ a b, G.cell a = I' ∧ G.cell b = I ∧ d.rho a b < R).card : ℝ) * mlo ≤
      KV * (R + 2 * κp) ^ 2 := by
  obtain ⟨b0, hb0⟩ : ∃ b0, G.cell b0 = I := by
    by_contra hne
    push Not at hne
    have h0 : G.cellMass d.mass I = 0 := by
      unfold Spatial.CellGrid.cellMass
      exact Finset.sum_eq_zero fun a _ => by simp [hne a]
    linarith [hmass I]
  set S := Finset.univ.filter (fun I' : Fin G.k₁ × Fin G.k₂ =>
    ∃ a b, G.cell a = I' ∧ G.cell b = I ∧ d.rho a b < R) with hS
  have hball : ∀ x, G.cell x ∈ S → d.rho b0 x ≤ R + 2 * κp := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab⟩ := (Finset.mem_filter.1 hx).2
    have h1 : d.rho b0 b ≤ κp := cpt_cell_rho d hh G hG (hb0.trans hb.symm)
    have h2 : d.rho a x ≤ κp := cpt_cell_rho d hh G hG ha
    have h3 := cpt_rho_triangle d b0 b x
    have h4 := cpt_rho_triangle d b a x
    have h5 := cpt_rho_comm d b a
    linarith
  have hsum : ∑ I' ∈ S, G.cellMass d.mass I' ≤
      ∑ x, (if d.rho b0 x ≤ R + 2 * κp then d.mass x else 0) := by
    have e : ∑ I' ∈ S, G.cellMass d.mass I' =
        ∑ x, (if G.cell x ∈ S then d.mass x else 0) := by
      unfold Spatial.CellGrid.cellMass
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_ite_eq S (G.cell x) (fun _ => d.mass x)
    rw [e]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : G.cell x ∈ S
    · simp only [hx, ite_true, hball x hx, le_refl]
    · simp only [hx, ite_false]
      split_ifs
      · exact (hc x).le
      · exact le_rfl
  have hcap' := hcap b0 (R + 2 * κp) (by linarith)
  have hcard : (S.card : ℝ) * mlo ≤ ∑ I' ∈ S, G.cellMass d.mass I' := by
    have := Finset.card_nsmul_le_sum S (fun I' => G.cellMass d.mass I') mlo
      (fun I' _ => hmass I')
    simpa [nsmul_eq_mul] using this
  linarith

/-- The pairing of the cell sums `S'` and `S` through `P`, for a nonnegative field, is at most
`(θ/2)` times the square norm on `S'` plus `K₀/(2θ)` times the square of the mass sum on `S`. -/
private theorem cpt_pair_cells (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hD : ∀ a b, d.D a b = d.D b a) {K0 : ℝ} (hJ : d.J 0 ≤ K0)
    {g : Site l → ℝ} (hg : ∀ a, 0 ≤ g a) (S' S : Finset (Site l)) {θ : ℝ} (hθ : 0 < θ) :
    ∑ a ∈ S', d.mass a * (g a * ∑ b ∈ S, d.P a b * g b) ≤
      θ / 2 * (∑ a ∈ S', d.mass a * g a ^ 2) + K0 / (2 * θ) * (∑ b ∈ S, d.mass b * g b) ^ 2 := by
  have hK0 : 0 ≤ K0 := (cpt_J_nonneg d hc 0).trans hJ
  set s := ∑ b ∈ S, d.mass b * g b with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun b _ => mul_nonneg (hc b).le (hg b)
  set α2 := ∑ a ∈ S', d.mass a * g a ^ 2 with hα2
  have hα0 : 0 ≤ α2 := Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  set Z : Site l → ℝ := fun a => ∑ b ∈ S, d.P a b * g b with hZ
  have hw : ∀ b, 0 ≤ d.mass b * g b := fun b => mul_nonneg (hc b).le (hg b)
  have hZ2 : ∀ a, Z a ^ 2 ≤ s * ∑ b ∈ S, d.mass b * g b * d.D a b ^ 2 := by
    intro a
    have h1 := cpt_wcs S (c := fun b => d.mass b * g b) (x := fun _ => (1 : ℝ))
      (y := fun b => d.D a b) hw
    simp only [one_mul, one_pow, mul_one] at h1
    have e : Z a = ∑ b ∈ S, d.mass b * g b * d.D a b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold RespData.P
      ring
    rw [e]
    exact h1
  have hcol : ∀ b, ∑ a ∈ S', d.mass a * d.D a b ^ 2 ≤ K0 := by
    intro b
    have h1 := cpt_J_col d hD 0 b
    have h2 : ∑ a ∈ S', d.mass a * d.D a b ^ 2 ≤ ∑ a, d.mass a * d.D a b ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ => mul_nonneg (hc a).le (sq_nonneg _)
    simp only [mul_zero, pow_zero, mul_one] at h1
    linarith
  have hsum : ∑ a ∈ S', d.mass a * Z a ^ 2 ≤ K0 * s ^ 2 := by
    calc ∑ a ∈ S', d.mass a * Z a ^ 2
        ≤ ∑ a ∈ S', d.mass a * (s * ∑ b ∈ S, d.mass b * g b * d.D a b ^ 2) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hZ2 a) (hc a).le
      _ = s * ∑ b ∈ S, d.mass b * g b * ∑ a ∈ S', d.mass a * d.D a b ^ 2 := by
          rw [Finset.mul_sum]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ s * ∑ b ∈ S, d.mass b * g b * K0 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hs0
          exact mul_le_mul_of_nonneg_left (hcol b) (hw b)
      _ = K0 * s ^ 2 := by
          rw [← Finset.sum_mul]
          ring
  have hcs := cpt_wcs S' (c := d.mass) (x := g) (y := Z) (fun a => (hc a).le)
  have hsq : (∑ a ∈ S', d.mass a * (g a * Z a)) ^ 2 ≤ (θ * α2) * (K0 * s ^ 2 / θ) := by
    refine hcs.trans ?_
    have : (θ * α2) * (K0 * s ^ 2 / θ) = α2 * (K0 * s ^ 2) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hsum hα0
  have hpos : 0 ≤ (θ * α2 + K0 * s ^ 2 / θ) / 2 := by positivity
  have hsq2 : (∑ a ∈ S', d.mass a * (g a * Z a)) ^ 2 ≤ ((θ * α2 + K0 * s ^ 2 / θ) / 2) ^ 2 := by
    refine hsq.trans ?_
    nlinarith [sq_nonneg (θ * α2 - K0 * s ^ 2 / θ)]
  have h := le_of_sq_le_sq hsq2 hpos
  have e : (θ * α2 + K0 * s ^ 2 / θ) / 2 = θ / 2 * α2 + K0 / (2 * θ) * s ^ 2 := by
    field_simp
  rw [e] at h
  exact h

/-- A sum over pairs restricted to a relation with at most `N` partners on each side. -/
private theorem cpt_count_sum {ι : Type*} [Fintype ι] (p : ι → ι → Prop)
    [∀ i j, Decidable (p i j)] {A B : ι → ℝ} {α β N : ℝ} (hA : ∀ i, 0 ≤ A i)
    (hB : ∀ i, 0 ≤ B i) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : ∀ i, ((Finset.univ.filter fun j => p i j).card : ℝ) ≤ N)
    (h2 : ∀ j, ((Finset.univ.filter fun i => p i j).card : ℝ) ≤ N) :
    ∑ i, ∑ j, (if p i j then α * A i + β * B j else 0) ≤
      N * (α * (∑ i, A i) + β * ∑ j, B j) := by
  have hcount : ∀ (q : ι → Prop) [DecidablePred q] (x : ℝ),
      (∑ j, if q j then x else 0) = ((Finset.univ.filter q).card : ℝ) * x := by
    intro q _ x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have e : ∀ i j, (if p i j then α * A i + β * B j else 0) =
      (if p i j then α * A i else 0) + (if p i j then β * B j else 0) := by
    intro i j
    split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib]
  have hfirst : ∑ i, ∑ j, (if p i j then α * A i else 0) ≤ N * (α * ∑ i, A i) := by
    calc ∑ i, ∑ j, (if p i j then α * A i else 0)
        = ∑ i, ((Finset.univ.filter fun j => p i j).card : ℝ) * (α * A i) :=
          Finset.sum_congr rfl fun i _ => hcount (fun j => p i j) _
      _ ≤ ∑ i, N * (α * A i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (h1 i) (mul_nonneg hα (hA i))
      _ = N * (α * ∑ i, A i) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsecond : ∑ i, ∑ j, (if p i j then β * B j else 0) ≤ N * (β * ∑ j, B j) := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, (if p i j then β * B j else 0)
        = ∑ j, ((Finset.univ.filter fun i => p i j).card : ℝ) * (β * B j) :=
          Finset.sum_congr rfl fun j _ => hcount (fun i => p i j) _
      _ ≤ ∑ j, N * (β * B j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (h2 j) (mul_nonneg hβ (hB j))
      _ = N * (β * ∑ j, B j) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Membership in a cell. -/
private theorem cpt_mem_cellSet (G : Spatial.CellGrid l) (a : Site l)
    (I : Fin G.k₁ × Fin G.k₂) : a ∈ cellSet G I ↔ G.cell a = I := by
  simp [cellSet]

open scoped Classical in
/-- The compactness form at the entrance: for a nonnegative field, the pairing `⟨g, Pg⟩_c` is at
most the far part (norm at most `ω''`) plus the near part, bounded through the cell sums. -/
private theorem cpt_quad (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hP : ∀ a, ∑ b, d.P a b = 1)
    (hD : ∀ a b, d.D a b = d.D b a) (G : Spatial.CellGrid l) {κm κp mlo KV K0 R N ω'' θ : ℝ}
    (hκ : 0 < κp) (hm : 0 < mlo) (hG : G.Comparable κm κp (ellOf d))
    (hmass : ∀ I, mlo ≤ G.cellMass d.mass I) (hcap : MassCap d KV) (hJ : d.J 0 ≤ K0)
    (hR : 1 ≤ R) (hN : KV * (R + 2 * κp) ^ 2 / mlo ≤ N) (hθ : 0 < θ) (hω'' : 0 ≤ ω'')
    (hfar : L2cLe d.mass (of fun a b => ((if R ≤ d.rho a b then d.P a b else 0 : ℝ) : ℂ)) ω'')
    (f : Site l → ℝ) :
    ∑ a, d.mass a * f a * ∑ b, d.P a b * f b ≤
      (ω'' + N * (θ / 2)) * (∑ a, d.mass a * f a ^ 2) +
        N * (K0 / (2 * θ)) *
          ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ cellSet G I, d.mass a * |f a|) ^ 2 := by
  have hh := cpt_h_pos d hc
  set g : Site l → ℝ := fun a => |f a| with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => abs_nonneg _
  have hgg : ∑ a, d.mass a * g a ^ 2 = ∑ a, d.mass a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [hg]; simp only [sq_abs]
  have h1 : ∑ a, d.mass a * f a * ∑ b, d.P a b * f b ≤
      ∑ a, d.mass a * (g a * ∑ b, d.P a b * g b) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc a).le
    calc f a * ∑ b, d.P a b * f b ≤ |f a * ∑ b, d.P a b * f b| := le_abs_self _
      _ = |f a| * |∑ b, d.P a b * f b| := abs_mul _ _
      _ ≤ |f a| * ∑ b, d.P a b * |f b| := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
          rw [abs_mul, abs_of_nonneg (cpt_P_nonneg d hc hP a b)]
  have h2 : ∀ a, ∑ b, d.P a b * g b =
      (∑ b, (if d.rho a b < R then d.P a b else 0) * g b) +
      ∑ b, (if R ≤ d.rho a b then d.P a b else 0) * g b := by
    intro a
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : d.rho a b < R
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 (by simpa using h)]
  have hsplit : ∑ a, d.mass a * (g a * ∑ b, d.P a b * g b) =
      (∑ a, d.mass a * (g a * ∑ b, (if d.rho a b < R then d.P a b else 0) * g b)) +
      ∑ a, d.mass a * (g a * ∑ b, (if R ≤ d.rho a b then d.P a b else 0) * g b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2 a]
    ring
  have hQf : ∑ a, d.mass a * (g a * ∑ b, (if R ≤ d.rho a b then d.P a b else 0) * g b) ≤
      ω'' * ∑ a, d.mass a * f a ^ 2 := by
    have hsq := cpt_pair (fun a => (hc a).le) (K := fun a b => if R ≤ d.rho a b then d.P a b else 0)
      (fun a b => by
        by_cases h : R ≤ d.rho a b
        · simp only [h, ite_true]
          exact cpt_P_nonneg d hc hP a b
        · simp only [h, ite_false, le_refl]) hfar (g := g) (w := g) hg0
    rw [hgg] at hsq
    exact le_of_sq_le_sq (hsq.trans (le_of_eq (by ring)))
      (mul_nonneg hω'' (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)))
  have hcard : ∀ I, ((Finset.univ.filter fun I' : Fin G.k₁ × Fin G.k₂ =>
      ∃ a b, G.cell a = I' ∧ G.cell b = I ∧ d.rho a b < R).card : ℝ) ≤ N := fun I => by
    have h := cpt_near_card d hc hh G hκ hm hG hmass hcap hR I
    exact ((le_div_iff₀ hm).2 h).trans hN
  have hsymm : ∀ I I' : Fin G.k₁ × Fin G.k₂, (∃ a b, G.cell a = I ∧ G.cell b = I' ∧ d.rho a b < R) ↔
      (∃ a b, G.cell a = I' ∧ G.cell b = I ∧ d.rho a b < R) := fun I I' =>
    ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, by rwa [cpt_rho_comm d b a]⟩,
      fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, by rwa [cpt_rho_comm d b a]⟩⟩
  have hdec : ∑ a, d.mass a * (g a * ∑ b, (if d.rho a b < R then d.P a b else 0) * g b) =
      ∑ I', ∑ I, ∑ a ∈ cellSet G I', d.mass a *
        (g a * ∑ b ∈ cellSet G I, (if d.rho a b < R then d.P a b else 0) * g b) := by
    rw [cpt_sum_cells G]
    refine Finset.sum_congr rfl fun I' _ => ?_
    have : ∀ a, ∑ b, (if d.rho a b < R then d.P a b else 0) * g b =
        ∑ I, ∑ b ∈ cellSet G I, (if d.rho a b < R then d.P a b else 0) * g b :=
      fun a => cpt_sum_cells G (fun b => (if d.rho a b < R then d.P a b else 0) * g b)
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hterm : ∀ I' I : Fin G.k₁ × Fin G.k₂,
      ∑ a ∈ cellSet G I', d.mass a *
        (g a * ∑ b ∈ cellSet G I, (if d.rho a b < R then d.P a b else 0) * g b) ≤
      if (∃ a b, G.cell a = I' ∧ G.cell b = I ∧ d.rho a b < R) then
        θ / 2 * (∑ a ∈ cellSet G I', d.mass a * g a ^ 2) +
          K0 / (2 * θ) * (∑ b ∈ cellSet G I, d.mass b * g b) ^ 2 else 0 := by
    intro I' I
    by_cases hnear : ∃ a b, G.cell a = I' ∧ G.cell b = I ∧ d.rho a b < R
    · simp only [hnear, ite_true]
      refine le_trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (hg0 a)) (hc a).le)
        (cpt_pair_cells d hc hD hJ hg0 _ _ hθ)
      refine mul_le_mul_of_nonneg_right ?_ (hg0 b)
      by_cases h : d.rho a b < R
      · simp only [h, ite_true, le_refl]
      · simp only [h, ite_false]
        exact cpt_P_nonneg d hc hP a b
    · simp only [hnear, ite_false]
      refine le_of_eq (Finset.sum_eq_zero fun a ha => ?_)
      have hz : ∀ b ∈ cellSet G I, (if d.rho a b < R then d.P a b else 0) * g b = 0 := by
        intro b hb
        have hnl : ¬ d.rho a b < R := fun h =>
          hnear ⟨a, b, (cpt_mem_cellSet G a I').1 ha, (cpt_mem_cellSet G b I).1 hb, h⟩
        simp [hnl]
      rw [Finset.sum_eq_zero hz]
      simp
  have hQn : ∑ a, d.mass a * (g a * ∑ b, (if d.rho a b < R then d.P a b else 0) * g b) ≤
      N * (θ / 2 * (∑ a, d.mass a * f a ^ 2) + K0 / (2 * θ) *
        ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ cellSet G I, d.mass a * |f a|) ^ 2) := by
    rw [hdec]
    have hK0 : 0 ≤ K0 := (cpt_J_nonneg d hc 0).trans hJ
    have hcs := cpt_count_sum (fun I' I : Fin G.k₁ × Fin G.k₂ =>
        ∃ a b, G.cell a = I' ∧ G.cell b = I ∧ d.rho a b < R)
      (A := fun I' => ∑ a ∈ cellSet G I', d.mass a * g a ^ 2)
      (B := fun I => (∑ b ∈ cellSet G I, d.mass b * g b) ^ 2) (α := θ / 2) (β := K0 / (2 * θ))
      (N := N) (fun I' => Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))
      (fun I => sq_nonneg _) (by positivity) (by positivity)
      (fun I' => by
        refine le_of_eq_of_le ?_ (hcard I')
        congr 2
        exact Finset.filter_congr fun I _ => hsymm I' I)
      (fun I => hcard I)
    refine (Finset.sum_le_sum fun I' _ => Finset.sum_le_sum fun I _ => hterm I' I).trans ?_
    refine hcs.trans (le_of_eq ?_)
    rw [← cpt_sum_cells G (fun a => d.mass a * g a ^ 2), hgg]
  have hfin := hsplit
  linarith

/-! ### The real estimates of the weighted kernel -/

/-- A dyadic sum of negative powers: `∑ₙ (2ⁿT)^{−p} ≤ 2T^{−p}` for `p ≥ 1`. -/
private theorem cpt_geom_rpow {T : ℝ} (hT : 0 < T) {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((2 : ℝ) ^ n * T) ^ (-p) ≤ 2 * T ^ (-p) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-p) := by positivity
  have hr : (2 : ℝ) ^ (-p) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (-p) ≤ 2 ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have e : ∀ n : ℕ, ((2 : ℝ) ^ n * T) ^ (-p) = ((2 : ℝ) ^ (-p)) ^ n * T ^ (-p) := by
    intro n
    rw [Real.mul_rpow (by positivity) hT.le]
    congr 1
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) n, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [Finset.sum_congr rfl fun n _ => e n, ← Finset.sum_mul]
  have h1 := cpt_geom_le hr0 hr N
  have h2 : 0 ≤ ((2 : ℝ) ^ (-p)) ^ N := by positivity
  have h3 : 0 ≤ T ^ (-p) := by positivity
  nlinarith

/-- The tail of the weighted kernel: the shells above the level `T'' ≥ B K^{1/(2j)}` contribute
at most `(η/3) K^{1/4}` when `B^{j/6} = 6 · 2^{j/2} C_sh / η`. -/
private theorem cpt_wk_shells {j : ℕ} (hj : 60 ≤ j) {Csh η B K T'' : ℝ} (hC : 0 < Csh)
    (hη : 0 < η) (hB : 0 < B) (hK : 0 < K)
    (hBp : B ^ ((j : ℝ) / 6) = 6 * 2 ^ ((j : ℝ) / 2) * Csh / η)
    (hT : B * K ^ ((1 : ℝ) / (2 * j)) ≤ T'') (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 * (2 ^ n * T'')) ^ ((j : ℝ) / 2) *
        (Csh * (K ^ (1 / 3 : ℝ) * (2 ^ n * T'') ^ (-(2 * j : ℝ) / 3))) ≤
      η / 3 * K ^ (1 / 4 : ℝ) := by
  have hj' : (60 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hκ0 : 0 < K ^ ((1 : ℝ) / (2 * j)) := Real.rpow_pos_of_pos hK _
  have hT0 : 0 < T'' := lt_of_lt_of_le (mul_pos hB hκ0) hT
  have hterm : ∀ n : ℕ, (2 * (2 ^ n * T'')) ^ ((j : ℝ) / 2) *
      (Csh * (K ^ (1 / 3 : ℝ) * (2 ^ n * T'') ^ (-(2 * j : ℝ) / 3))) =
      2 ^ ((j : ℝ) / 2) * Csh * K ^ (1 / 3 : ℝ) * ((2 ^ n * T'') ^ (-((j : ℝ) / 6))) := by
    intro n
    have hR : 0 < (2 : ℝ) ^ n * T'' := by positivity
    rw [Real.mul_rpow (by norm_num) hR.le]
    have : (2 ^ n * T'') ^ (-((j : ℝ) / 6)) =
        (2 ^ n * T'') ^ ((j : ℝ) / 2) * (2 ^ n * T'') ^ (-(2 * j : ℝ) / 3) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    rw [this]
    ring
  rw [Finset.sum_congr rfl fun n _ => hterm n, ← Finset.mul_sum]
  have hp1 : 1 ≤ (j : ℝ) / 6 := by linarith
  have h1 := cpt_geom_rpow hT0 hp1 N
  have h2 : T'' ^ (-((j : ℝ) / 6)) ≤ (B * K ^ ((1 : ℝ) / (2 * j))) ^ (-((j : ℝ) / 6)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hB hκ0) hT (by linarith)
  have hBneg : B ^ (-((j : ℝ) / 6)) = η / (6 * 2 ^ ((j : ℝ) / 2) * Csh) := by
    rw [Real.rpow_neg hB.le, hBp, inv_div]
  have hκneg : (K ^ ((1 : ℝ) / (2 * j))) ^ (-((j : ℝ) / 6)) * K ^ (1 / 3 : ℝ) =
      K ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul hK.le, ← Real.rpow_add hK]
    congr 1
    field_simp
    ring
  have hA : 0 < (2 : ℝ) ^ ((j : ℝ) / 2) := by positivity
  calc 2 ^ ((j : ℝ) / 2) * Csh * K ^ (1 / 3 : ℝ) *
        ∑ n ∈ Finset.range N, ((2 : ℝ) ^ n * T'') ^ (-((j : ℝ) / 6))
      ≤ 2 ^ ((j : ℝ) / 2) * Csh * K ^ (1 / 3 : ℝ) * (2 * T'' ^ (-((j : ℝ) / 6))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 2 ^ ((j : ℝ) / 2) * Csh * K ^ (1 / 3 : ℝ) *
          (2 * (B * K ^ ((1 : ℝ) / (2 * j))) ^ (-((j : ℝ) / 6))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 ^ ((j : ℝ) / 2) * Csh * 2 * B ^ (-((j : ℝ) / 6)) *
          ((K ^ ((1 : ℝ) / (2 * j))) ^ (-((j : ℝ) / 6)) * K ^ (1 / 3 : ℝ)) := by
        rw [Real.mul_rpow hB.le hκ0.le]
        ring
    _ = η / 3 * K ^ (1 / 4 : ℝ) := by
        rw [hκneg, hBneg]
        field_simp
        ring

/-! ### The mixed term -/

/-- `ρ^{j/2} = (√ρ)^j` for the nonnegative scaled distance. -/
private theorem cpt_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    x ^ ((j : ℝ) / 2) = Real.sqrt x ^ j := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- `(p² + q²)^j ≤ 2(p²)^j + 2(q²)^j + C_j (pq)^j` for `p, q ≥ 0`. -/
private theorem cpt_binom (j : ℕ) (hj : 1 ≤ j) : ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
    (p ^ 2 + q ^ 2) ^ j ≤ 2 * (p ^ 2) ^ j + 2 * (q ^ 2) ^ j + C * (p * q) ^ j := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ j = 2 := by
    refine ⟨(2 : ℝ) ^ ((j : ℝ)⁻¹) - 1, ?_, ?_⟩
    · have : (1 : ℝ) < 2 ^ ((j : ℝ)⁻¹) :=
        Real.one_lt_rpow (by norm_num) (inv_pos.2 (by positivity))
      linarith
    · rw [add_sub_cancel]
      exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ^ 2 = δ :=
    ⟨Real.sqrt δ, Real.sqrt_pos.2 hδ0, Real.sq_sqrt hδ0.le⟩
  have key : ∀ p q : ℝ, 0 ≤ q → q ≤ p →
      (p ^ 2 + q ^ 2) ^ j ≤ 2 * (p ^ 2) ^ j + 2 * (q ^ 2) ^ j + 2 ^ j / γ ^ j * (p * q) ^ j := by
    intro p q hq hqp
    have hp : 0 ≤ p := hq.trans hqp
    have h1 : 0 ≤ (p ^ 2) ^ j := by positivity
    have h2 : 0 ≤ (q ^ 2) ^ j := by positivity
    have h3 : 0 ≤ 2 ^ j / γ ^ j * (p * q) ^ j := by positivity
    by_cases h : q ≤ γ * p
    · have h4 : p ^ 2 + q ^ 2 ≤ (1 + δ) * p ^ 2 := by
        have : q ^ 2 ≤ (γ * p) ^ 2 := pow_le_pow_left₀ hq h 2
        nlinarith
      calc (p ^ 2 + q ^ 2) ^ j ≤ ((1 + δ) * p ^ 2) ^ j := pow_le_pow_left₀ (by positivity) h4 j
        _ = 2 * (p ^ 2) ^ j := by rw [mul_pow, hδ]
        _ ≤ _ := by linarith
    · push Not at h
      have h4 : p ^ 2 + q ^ 2 ≤ 2 * p ^ 2 := by nlinarith
      have h5 : γ * p ^ 2 ≤ p * q := by nlinarith
      have h6 : γ ^ j * (p ^ 2) ^ j ≤ (p * q) ^ j := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h5 j
      have h7 : (p ^ 2) ^ j ≤ (p * q) ^ j / γ ^ j := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc (p ^ 2 + q ^ 2) ^ j ≤ (2 * p ^ 2) ^ j := pow_le_pow_left₀ (by positivity) h4 j
        _ = 2 ^ j * (p ^ 2) ^ j := mul_pow _ _ _
        _ ≤ 2 ^ j * ((p * q) ^ j / γ ^ j) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = 2 ^ j / γ ^ j * (p * q) ^ j := by ring
        _ ≤ _ := by linarith
  refine ⟨2 ^ j / γ ^ j, by positivity, fun p q hp hq => ?_⟩
  rcases le_total q p with h | h
  · exact key p q hq h
  · have := key q p hp h
    rw [add_comm (q ^ 2), mul_comm q p] at this
    linarith

/-- The pure term of (9.10): `∑_{x,y} c_x u_x P_xy ρ_xy^j D_ya ≤ K` for `u_x = ρ_xa^j D_xa`. -/
private theorem cpt_mixed_pure (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hP : ∀ a, ∑ b, d.P a b = 1) (hD : ∀ a b, d.D a b = d.D b a) (j : ℕ) {K : ℝ}
    (hJ : d.J j ≤ K) (a : Site l) :
    ∑ x, ∑ y, d.mass x * ((d.rho x a ^ j * d.D x a) *
      (d.P x y * (d.rho x y ^ j * d.D y a))) ≤ K := by
  have hK0 : 0 ≤ K := (cpt_J_nonneg d hc j).trans hJ
  have hcnn : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  have hFj : ∑ x, d.mass x * (d.rho x a ^ j * d.D x a) ^ 2 ≤ K := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) ((cpt_J_col d hD j a).trans hJ)
    ring
  have hg : ∀ y, ∑ x, d.mass x * ((d.rho x a ^ j * d.D x a) * (d.D x y * d.rho x y ^ j)) ≤ K := by
    intro y
    have hcs := cpt_wcs Finset.univ (c := d.mass) (x := fun x => d.rho x a ^ j * d.D x a)
      (y := fun x => d.D x y * d.rho x y ^ j) hcnn
    have h2 : ∑ x, d.mass x * (d.D x y * d.rho x y ^ j) ^ 2 ≤ K := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        ((cpt_J_col d hD j y).trans hJ)
      ring
    have h2' : 0 ≤ ∑ x, d.mass x * (d.D x y * d.rho x y ^ j) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)
    refine le_of_sq_le_sq (hcs.trans ?_) hK0
    calc _ ≤ K * K := mul_le_mul hFj h2 h2' hK0
      _ = K ^ 2 := by ring
  have hone : ∑ y, d.mass y * d.D y a = 1 := by
    rw [← hP a]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold RespData.P
    rw [hD y a]
  have e : ∀ x y, d.mass x * ((d.rho x a ^ j * d.D x a) * (d.P x y * (d.rho x y ^ j * d.D y a))) =
      d.mass y * d.D y a * (d.mass x * ((d.rho x a ^ j * d.D x a) *
        (d.D x y * d.rho x y ^ j))) := by
    intro x y
    unfold RespData.P
    ring
  calc ∑ x, ∑ y, d.mass x * ((d.rho x a ^ j * d.D x a) * (d.P x y * (d.rho x y ^ j * d.D y a)))
      = ∑ x, ∑ y, d.mass y * d.D y a * (d.mass x * ((d.rho x a ^ j * d.D x a) *
          (d.D x y * d.rho x y ^ j))) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => e x y
    _ = ∑ y, ∑ x, d.mass y * d.D y a * (d.mass x * ((d.rho x a ^ j * d.D x a) *
          (d.D x y * d.rho x y ^ j))) := Finset.sum_comm
    _ = ∑ y, d.mass y * d.D y a * ∑ x, d.mass x * ((d.rho x a ^ j * d.D x a) *
          (d.D x y * d.rho x y ^ j)) :=
        Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ y, d.mass y * d.D y a * K :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y)
          (mul_nonneg (hc y).le (cpt_D_nonneg d hc hP y a))
    _ = K := by rw [← Finset.sum_mul, hone, one_mul]

/-! ### The three statements -/

/-- (9.7) at the entrance (§9.1.3): from `J₀`, `J₆₀`, comparable cells with
masses in `[m₋, m₊]` and the mass cap, both compactness bounds at every accuracy. -/
theorem flow_compactInit (κm κp mlo mhi K0 K60 KV : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (ε ω : ℝ) (hε : 0 < ε) (hω : 0 < ω) :
    ∃ Cε Rst : ℝ, 0 < Cε ∧ 1 ≤ Rst ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (G : Spatial.CellGrid l),
      (∀ a, 0 < d.mass a) → (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
      1 ≤ ellOf d → G.Comparable κm κp (ellOf d) →
      (∀ I, mlo ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ mhi) → MassCap d KV →
      d.J 0 ≤ K0 → d.J 60 ≤ K60 → Compact d G ε Cε ω Rst := by
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = max 1 (8 * K60 * KV / (ε / 2) ^ 2) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = max 1 (KV * (R₀ + 2 * κp) ^ 2 / mlo) := ⟨_, rfl⟩
  have hR₀1 : 1 ≤ R₀ := hR₀ ▸ le_max_left _ _
  have hN1 : 1 ≤ N := hN ▸ le_max_left _ _
  have hN0 : 0 < N := by linarith
  refine ⟨(|K0| + 1) * N ^ 2 / (2 * ε), max R₀ (max 1 (8 * K60 * KV / ω ^ 2)), by positivity,
    le_max_of_le_left hR₀1, ?_⟩
  intro l _ d G hc hP hD _ hG hmass hcap hJ0 hJ60
  have hmlo : ∀ I, mlo ≤ G.cellMass d.mass I := fun I => (hmass I).1
  refine ⟨fun f => ?_, fun R hR => ?_⟩
  · have hfar : L2cLe d.mass (of fun a b => ((if R₀ ≤ d.rho a b then d.P a b else 0 : ℝ) : ℂ))
        (ε / 2) := by
      refine cpt_far d hc hP hD hcap hJ60 hR₀1 ?_ (by positivity)
      have h : 8 * K60 * KV / (ε / 2) ^ 2 ≤ R₀ := hR₀ ▸ le_max_right _ _
      have h' := (div_le_iff₀ (by positivity)).1 h
      linarith
    have hq := cpt_quad d hc hP hD G hκp hm.1 hG hmlo hcap hJ0 hR₀1
      (hN ▸ le_max_right _ _ : KV * (R₀ + 2 * κp) ^ 2 / mlo ≤ N) (div_pos hε hN0)
      (by positivity) hfar f
    have hY : 0 ≤ ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ cellSet G I, d.mass a * |f a|) ^ 2 :=
      Finset.sum_nonneg fun I _ => sq_nonneg _
    have e1 : ε / 2 + N * (ε / N / 2) = ε := by
      field_simp
      ring
    have e2 : N * (K0 / (2 * (ε / N))) = K0 * N ^ 2 / (2 * ε) := by
      field_simp
    rw [e1, e2] at hq
    have hK : K0 * N ^ 2 / (2 * ε) ≤ (|K0| + 1) * N ^ 2 / (2 * ε) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      have := le_abs_self K0
      nlinarith [sq_nonneg N]
    nlinarith [mul_le_mul_of_nonneg_right hK hY]
  · have hR1 : 1 ≤ R := hR₀1.trans ((le_max_left _ _).trans hR)
    have h : 8 * K60 * KV / ω ^ 2 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
    have h' := (div_le_iff₀ (by positivity)).1 h
    exact cpt_far d hc hP hD hcap hJ60 hR1 (by linarith) hω.le

/-- (9.9) with the far cutoff at one accuracy: for `j ≥ 60`, `η > 0` and `C_sh > 0` there is an
accuracy `w > 0` depending on `j, η, C_sh` only, and for every `R_*` a `K_*` such that the shell
bound (6.21) at `K ≥ K_*` and the far cutoff of (9.7) at `(w, R_*)` give
`‖ρ^{j/2}P‖_{L²(c)} ≤ ηK^{1/4}`. -/
theorem flow_weightedKernel' (j : ℕ) (hj : 60 ≤ j) (η Csh : ℝ) (hη : 0 < η) (hC : 0 < Csh) :
    ∃ w : ℝ, 0 < w ∧ ∀ Rs : ℝ, ∃ Kst : ℝ, 0 < Kst ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (K : ℝ), Kst ≤ K →
      (∀ a, 0 < d.mass a) → (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
      Shell d Csh j K → FarCut d w Rs →
      L2cLe d.mass (weightP d j) (η * K ^ (1 / 4 : ℝ)) := by
  have hj' : (60 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = 2 ^ ((j : ℝ) / 2) := ⟨_, rfl⟩
  have hA2pos : 0 < A2 := hA2 ▸ Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (6 * A2 * Csh / η) ^ (1 / ((j : ℝ) / 6)) := ⟨_, rfl⟩
  have hBpos : 0 < B := hB ▸ Real.rpow_pos_of_pos (by positivity) _
  have hBp : B ^ ((j : ℝ) / 6) = 6 * 2 ^ ((j : ℝ) / 2) * Csh / η := by
    rw [hB, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one,
      hA2]
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = η / (3 * B ^ ((j : ℝ) / 2)) := ⟨_, rfl⟩
  have hωpos : 0 < ω := hω ▸ by positivity
  refine ⟨ω, hωpos, fun Rs => ?_⟩
  obtain ⟨Rt, hRt⟩ : ∃ Rt : ℝ, Rt = max 1 Rs := ⟨_, rfl⟩
  have hRt1 : 1 ≤ Rt := hRt ▸ le_max_left _ _
  have hRtR : Rs ≤ Rt := hRt ▸ le_max_right _ _
  obtain ⟨Kst, hKst⟩ : ∃ Kst : ℝ, Kst = max 1 ((3 * Rt ^ ((j : ℝ) / 2) / η) ^ 4) := ⟨_, rfl⟩
  have hKst1 : 1 ≤ Kst := hKst ▸ le_max_left _ _
  refine ⟨Kst, by linarith, ?_⟩
  intro l _ d K hK hc hP hD hSh hFar
  have hK0 : 0 < K := by linarith
  have hcnn : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K ^ ((1 : ℝ) / (2 * j)) := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκ ▸ Real.rpow_pos_of_pos hK0 _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max (B * κ) Rt := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_trans hRt1 (le_max_right _ _)
  have hTB : B * κ ≤ T := hT ▸ le_max_left _ _
  have hTR : Rt ≤ T := hT ▸ le_max_right _ _
  obtain ⟨N, hN⟩ := cpt_exists_N (fun a b => d.rho a b) (by linarith : 0 < T)
  have hs0 : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
  have hsh : ∀ n : ℕ, 1 ≤ (2 : ℝ) ^ n * T := fun n =>
    le_trans hT1 (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
  -- the dominating kernel
  obtain ⟨Nk, hNk⟩ : ∃ Nk : Site l → Site l → ℝ, Nk = fun a b =>
      Rt ^ ((j : ℝ) / 2) * d.P a b +
      (B * κ) ^ ((j : ℝ) / 2) * (if Rt ≤ d.rho a b then d.P a b else 0) +
      ∑ n ∈ Finset.range N, (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
        (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0) :=
    ⟨_, rfl⟩
  have hshell_nn : ∀ (n : ℕ) (a b : Site l), 0 ≤ (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
      (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0) := by
    intro n a b
    refine mul_nonneg (Real.rpow_nonneg (by have := hsh n; positivity) _) ?_
    split_ifs
    · exact cpt_P_nonneg d hc hP a b
    · exact le_rfl
  have hpt : ∀ a b, ‖(weightP d j) a b‖ ≤ Nk a b := by
    intro a b
    have hPnn := cpt_P_nonneg d hc hP a b
    have hρ0 := cpt_rho_nonneg d a b
    have e : ‖(weightP d j) a b‖ = d.rho a b ^ ((j : ℝ) / 2) * d.P a b := by
      simp only [weightP, of_apply, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hρ0 _) hPnn)
    rw [e]
    simp only [hNk]
    have h2 : 0 ≤ (B * κ) ^ ((j : ℝ) / 2) * (if Rt ≤ d.rho a b then d.P a b else 0) := by
      refine mul_nonneg (Real.rpow_nonneg (mul_pos hBpos hκpos).le _) ?_
      split_ifs
      · exact hPnn
      · exact le_rfl
    have h3 : 0 ≤ ∑ n ∈ Finset.range N, (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
        (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0) :=
      Finset.sum_nonneg fun n _ => hshell_nn n a b
    by_cases ha : d.rho a b < Rt
    · have h1 : d.rho a b ^ ((j : ℝ) / 2) ≤ Rt ^ ((j : ℝ) / 2) :=
        Real.rpow_le_rpow hρ0 ha.le hs0
      have := mul_le_mul_of_nonneg_right h1 hPnn
      linarith
    · by_cases hb : d.rho a b < B * κ
      · have h1 : d.rho a b ^ ((j : ℝ) / 2) ≤ (B * κ) ^ ((j : ℝ) / 2) :=
          Real.rpow_le_rpow hρ0 hb.le hs0
        have hF : (if Rt ≤ d.rho a b then d.P a b else 0) = d.P a b := by
          simp [not_lt.1 ha]
        rw [hF] at h2 ⊢
        have := mul_le_mul_of_nonneg_right h1 hPnn
        have h4 : 0 ≤ Rt ^ ((j : ℝ) / 2) * d.P a b :=
          mul_nonneg (Real.rpow_nonneg (by linarith) _) hPnn
        linarith
      · have hx1 : T ≤ d.rho a b := hT ▸ max_le (not_lt.1 hb) (not_lt.1 ha)
        obtain ⟨n, hnN, h1, h2'⟩ := cpt_shell_index (by linarith) hx1 (hN a b)
        have h2'' : d.rho a b < 2 * (2 ^ n * T) := by
          rw [pow_succ] at h2'
          linarith
        have hle : (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
            (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0) ≤
            ∑ n ∈ Finset.range N, (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
              (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0) :=
          Finset.single_le_sum (f := fun n => (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
            (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0))
            (fun n _ => hshell_nn n a b) (Finset.mem_range.2 hnN)
        simp only [h1, h2'', and_self, ite_true] at hle
        have h5 : d.rho a b ^ ((j : ℝ) / 2) ≤ (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) :=
          Real.rpow_le_rpow hρ0 h2''.le hs0
        have h6 := mul_le_mul_of_nonneg_right h5 hPnn
        have h4 : 0 ≤ Rt ^ ((j : ℝ) / 2) * d.P a b :=
          mul_nonneg (Real.rpow_nonneg (by linarith) _) hPnn
        linarith
  have hRt0 : 0 ≤ Rt := by linarith
  have hL1 : L2cLe d.mass (of fun a b => ((Rt ^ ((j : ℝ) / 2) * d.P a b : ℝ) : ℂ))
      (Rt ^ ((j : ℝ) / 2) * 1) :=
    cpt_L2_scale (K := fun a b => d.P a b) (Real.rpow_nonneg hRt0 _) (cpt_P_L2 d hc hP hD)
  have hL2 : L2cLe d.mass (of fun a b =>
      (((B * κ) ^ ((j : ℝ) / 2) * (if Rt ≤ d.rho a b then d.P a b else 0) : ℝ) : ℂ))
      ((B * κ) ^ ((j : ℝ) / 2) * ω) :=
    cpt_L2_scale (K := fun a b => if Rt ≤ d.rho a b then d.P a b else 0)
      (Real.rpow_nonneg (mul_pos hBpos hκpos).le _) (hFar Rt hRtR)
  have hshell : ∀ n : ℕ, L2cLe d.mass (of fun a b =>
      (((2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
        (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0) : ℝ) : ℂ))
      ((2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
        (Csh * (K ^ (1 / 3 : ℝ) * (2 ^ n * T) ^ (-(2 * j : ℝ) / 3)))) := by
    intro n
    have hn1 := hsh n
    refine cpt_L2_scale (K := fun a b =>
      if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0)
      (Real.rpow_nonneg (by positivity) _) ?_
    refine cpt_L2_mono hcnn ?_ ?_ (hSh (2 ^ n * T) hn1)
    · exact mul_nonneg hC.le (le_min zero_le_one (by positivity))
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
  have hL3 := cpt_L2_sum hcnn (F := fun n a b => (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
        (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0))
      (t := fun n => (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
        (Csh * (K ^ (1 / 3 : ℝ) * (2 ^ n * T) ^ (-(2 * j : ℝ) / 3))))
      (fun n => by have := hsh n; positivity) hshell N
  have ht1 : 0 ≤ Rt ^ ((j : ℝ) / 2) * 1 := by positivity
  have ht2 : 0 ≤ (B * κ) ^ ((j : ℝ) / 2) * ω := by positivity
  have hsum := cpt_L2_add hcnn (add_nonneg ht1 ht2)
    (Finset.sum_nonneg fun n _ => by have := hsh n; positivity) (cpt_L2_add hcnn ht1 ht2 hL1 hL2)
    hL3
  have e : (of fun a b => ((Nk a b : ℝ) : ℂ)) =
      ((of fun a b => ((Rt ^ ((j : ℝ) / 2) * d.P a b : ℝ) : ℂ)) +
        (of fun a b => (((B * κ) ^ ((j : ℝ) / 2) * (if Rt ≤ d.rho a b then d.P a b else 0) : ℝ) :
          ℂ))) +
      (of fun a b => ((∑ n ∈ Finset.range N, (2 * (2 ^ n * T)) ^ ((j : ℝ) / 2) *
        (if 2 ^ n * T ≤ d.rho a b ∧ d.rho a b < 2 * (2 ^ n * T) then d.P a b else 0) : ℝ) :
          ℂ)) := by
    ext a b
    simp only [hNk, of_apply, Matrix.add_apply]
    push_cast
    ring
  have hdom := cpt_L2_dom hcnn hpt (e ▸ hsum)
  have hκs : κ ^ ((j : ℝ) / 2) = K ^ (1 / 4 : ℝ) := by
    rw [hκ, ← Real.rpow_mul hK0.le]
    congr 1
    field_simp
    ring
  have hBs : 0 < B ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos hBpos _
  have h2 : (B * κ) ^ ((j : ℝ) / 2) * ω = η / 3 * K ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hBpos.le hκpos.le, hκs, hω]
    field_simp
  have h1 : Rt ^ ((j : ℝ) / 2) * 1 ≤ η / 3 * K ^ (1 / 4 : ℝ) := by
    have hx : 0 ≤ 3 * Rt ^ ((j : ℝ) / 2) / η := by positivity
    have hxK : (3 * Rt ^ ((j : ℝ) / 2) / η) ^ 4 ≤ K := hKst ▸ le_max_right _ _ |>.trans hK
    have h3 : 3 * Rt ^ ((j : ℝ) / 2) / η ≤ K ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (pow_nonneg hx 4) hxK (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ))⁻¹ by norm_num, Real.pow_rpow_inv_natCast hx
        (by norm_num)] at this
      rwa [show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ))⁻¹ by norm_num]
    rw [div_le_iff₀ hη] at h3
    linarith
  have h3 := cpt_wk_shells (T'' := T) hj hC hη hBpos hK0 hBp (by rw [← hκ]; exact hTB) N
  refine cpt_L2_mono hcnn (add_nonneg (add_nonneg ht1 ht2)
    (Finset.sum_nonneg fun n _ => by have := hsh n; positivity)) ?_ hdom
  linarith

/-- (9.9): for `j ≥ 60` and `η > 0` there is `K_*` such that, for the reversible
Markov kernel `P` (`∑_b P_ab = 1`, `D` symmetric), the shell bound (6.21) at `K ≥ K_*` and the far
cutoff of (9.7) give `‖ρ^{j/2}P‖_{L²(c)} ≤ ηK^{1/4}`. -/
theorem flow_weightedKernel (j : ℕ) (hj : 60 ≤ j) (η Csh : ℝ) (hη : 0 < η) (hC : 0 < Csh)
    (Rst : ℝ → ℝ) :
    ∃ Kst : ℝ, 0 < Kst ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (K : ℝ), Kst ≤ K →
      (∀ a, 0 < d.mass a) → (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
      Shell d Csh j K → (∀ ω, 0 < ω → FarCut d ω (Rst ω)) →
      L2cLe d.mass (weightP d j) (η * K ^ (1 / 4 : ℝ)) := by
  obtain ⟨w, hw, h⟩ := flow_weightedKernel' j hj η Csh hη hC
  obtain ⟨Kst, hKst, h'⟩ := h (Rst w)
  exact ⟨Kst, hKst, fun l _ d K hK hc hP hD hSh hFar =>
    h' l d K hK hc hP hD hSh (hFar w hw)⟩

/-- (9.10) with the far cutoff at one accuracy: for `j ≥ 60`, `C_sh > 0` and `H'` there is an
accuracy `w > 0` depending on `j, C_sh, H'` only, and for every `R_*` a level `D_j(H')` with
`⟨ρ^{2j}f, Pf⟩_c ≤ 4K + K/12` whenever `J_j ≤ K`, `J₀ ≤ H'`, `K ≥ D_j(H')`. -/
theorem flow_mixedTerm' (j : ℕ) (hj : 60 ≤ j) (Csh H' : ℝ) (hC : 0 < Csh) :
    ∃ w : ℝ, 0 < w ∧ ∀ Rs : ℝ, ∃ Dj : ℝ, 0 < Dj ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (K : ℝ)
      (a : Site l), Dj ≤ K →
      (∀ a, 0 < d.mass a) → (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
      d.J j ≤ K → d.J 0 ≤ H' → Shell d Csh j K → FarCut d w Rs →
      rowPair d j a ≤ 4 * K + K / 12 := by
  obtain ⟨Cj, hCj0, hCj⟩ := cpt_binom j (by omega)
  obtain ⟨Hh, hHh⟩ : ∃ Hh : ℝ, Hh = 1 + |H'| := ⟨_, rfl⟩
  have hHh1 : 1 ≤ Hh := by rw [hHh]; linarith [abs_nonneg H']
  have hHH : H' ≤ Hh := by rw [hHh]; linarith [le_abs_self H']
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (12 * Cj * Hh) := ⟨_, rfl⟩
  have hηpos : 0 < η := hη ▸ by positivity
  obtain ⟨w, hw, hwk⟩ := flow_weightedKernel' j hj η Csh hηpos hC
  refine ⟨w, hw, fun Rs => ?_⟩
  obtain ⟨Kst, hKst0, hKst⟩ := hwk Rs
  refine ⟨max Kst 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro l _ d K a hK hc hP hD hJj hJ0 hSh hFar
  have hKst' : Kst ≤ K := (le_max_left _ _).trans hK
  have hK1 : 1 ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hcnn : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  have hW := hKst l d K hKst' hc hP hD hSh hFar
  -- the weight in the form `(√ρ)^j P`
  have hWe : weightP d j = of fun x y => (((Real.sqrt (d.rho x y)) ^ j * d.P x y : ℝ) : ℂ) := by
    ext x y
    simp only [weightP, of_apply]
    rw [cpt_sqrt_pow (cpt_rho_nonneg d x y)]
  rw [hWe] at hW
  obtain ⟨u, hu⟩ : ∃ u : Site l → ℝ, ∀ x, u x = d.rho x a ^ j * d.D x a := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℝ, ∀ x, v x = Real.sqrt (d.rho x a) ^ j * d.D x a :=
    ⟨_, fun _ => rfl⟩
  have hu0 : ∀ x, 0 ≤ u x := fun x => by
    rw [hu]
    exact mul_nonneg (pow_nonneg (cpt_rho_nonneg d x a) _) (cpt_D_nonneg d hc hP x a)
  have hv0 : ∀ x, 0 ≤ v x := fun x => by
    rw [hv]
    exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (cpt_D_nonneg d hc hP x a)
  -- the pointwise splitting
  have hpt : ∀ x y, d.mass x * d.rho x a ^ (2 * j) * d.D x a * (d.P x y * d.D y a) ≤
      2 * (d.mass x * (u x * (d.P x y * u y))) +
      2 * (d.mass x * (u x * (d.P x y * (d.rho x y ^ j * d.D y a)))) +
      Cj * (d.mass x * (u x * ((Real.sqrt (d.rho x y) ^ j * d.P x y) * v y))) := by
    intro x y
    have hbin := hCj (Real.sqrt (d.rho x y)) (Real.sqrt (d.rho y a)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (cpt_rho_nonneg d x y), Real.sq_sqrt (cpt_rho_nonneg d y a), mul_pow] at hbin
    have htri : d.rho x a ^ j ≤ (d.rho x y + d.rho y a) ^ j :=
      pow_le_pow_left₀ (cpt_rho_nonneg d x a) (cpt_rho_triangle d x y a) j
    have hmain : d.rho x a ^ j ≤ 2 * d.rho x y ^ j + 2 * d.rho y a ^ j +
        Cj * (Real.sqrt (d.rho x y) ^ j * Real.sqrt (d.rho y a) ^ j) := by linarith
    have hfac : 0 ≤ d.mass x * u x * d.P x y * d.D y a :=
      mul_nonneg (mul_nonneg (mul_nonneg (hc x).le (hu0 x)) (cpt_P_nonneg d hc hP x y))
        (cpt_D_nonneg d hc hP y a)
    have e1 : d.mass x * d.rho x a ^ (2 * j) * d.D x a * (d.P x y * d.D y a) =
        (d.mass x * u x * d.P x y * d.D y a) * d.rho x a ^ j := by
      rw [hu]
      ring
    have e2 : 2 * (d.mass x * (u x * (d.P x y * u y))) +
        2 * (d.mass x * (u x * (d.P x y * (d.rho x y ^ j * d.D y a)))) +
        Cj * (d.mass x * (u x * ((Real.sqrt (d.rho x y) ^ j * d.P x y) * v y))) =
        (d.mass x * u x * d.P x y * d.D y a) * (2 * d.rho x y ^ j + 2 * d.rho y a ^ j +
          Cj * (Real.sqrt (d.rho x y) ^ j * Real.sqrt (d.rho y a) ^ j)) := by
      rw [hu y, hv y]
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hmain hfac
  have hrow : rowPair d j a = ∑ x, ∑ y, d.mass x * d.rho x a ^ (2 * j) * d.D x a *
      (d.P x y * d.D y a) := by
    unfold rowPair
    simp only [Finset.mul_sum]
  have hsum_le : rowPair d j a ≤ ∑ x, ∑ y,
      (2 * (d.mass x * (u x * (d.P x y * u y))) +
        2 * (d.mass x * (u x * (d.P x y * (d.rho x y ^ j * d.D y a)))) +
        Cj * (d.mass x * (u x * ((Real.sqrt (d.rho x y) ^ j * d.P x y) * v y)))) := by
    rw [hrow]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
  have hsplit : ∑ x, ∑ y, (2 * (d.mass x * (u x * (d.P x y * u y))) +
        2 * (d.mass x * (u x * (d.P x y * (d.rho x y ^ j * d.D y a)))) +
        Cj * (d.mass x * (u x * ((Real.sqrt (d.rho x y) ^ j * d.P x y) * v y)))) =
      2 * (∑ x, ∑ y, d.mass x * (u x * (d.P x y * u y))) +
      2 * (∑ x, ∑ y, d.mass x * (u x * (d.P x y * (d.rho x y ^ j * d.D y a)))) +
      Cj * (∑ x, ∑ y, d.mass x * (u x * ((Real.sqrt (d.rho x y) ^ j * d.P x y) * v y))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the norms
  have hFj : ∑ x, d.mass x * u x ^ 2 ≤ K := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) ((cpt_J_col d hD j a).trans hJj)
    rw [hu x]
    ring
  have hFj0 : 0 ≤ ∑ x, d.mass x * u x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)
  have hF0 : ∑ x, d.mass x * d.D x a ^ 2 ≤ Hh := by
    have h := cpt_J_col d hD 0 a
    simp only [mul_zero, pow_zero, mul_one] at h
    linarith
  have hF00 : 0 ≤ ∑ x, d.mass x * d.D x a ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)
  -- the pure terms
  have hS1 : ∑ x, ∑ y, d.mass x * (u x * (d.P x y * u y)) ≤ K := by
    have hsq := cpt_pair hcnn (K := fun x y => d.P x y) (cpt_P_nonneg d hc hP) (cpt_P_L2 d hc hP hD)
      (g := u) (w := u) hu0
    have e : ∑ x, ∑ y, d.mass x * (u x * (d.P x y * u y)) =
        ∑ x, d.mass x * (u x * ∑ y, d.P x y * u y) := by
      simp only [Finset.mul_sum]
    rw [e]
    refine le_trans (le_of_sq_le_sq (hsq.trans (le_of_eq (by ring))) hFj0) hFj
  have hS2 : ∑ x, ∑ y, d.mass x * (u x * (d.P x y * (d.rho x y ^ j * d.D y a))) ≤ K := by
    have h := cpt_mixed_pure d hc hP hD j hJj a
    simpa only [hu] using h
  -- the mixed term
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = K ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hqpos : 0 < q := hq ▸ Real.rpow_pos_of_pos hK0 _
  have hq4 : q ^ 4 = K := by
    rw [hq, show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ))⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hK0.le (by norm_num)
  have hV0 : 0 ≤ ∑ x, d.mass x * v x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)
  have hV : ∑ x, d.mass x * v x ^ 2 ≤ q ^ 2 * Hh := by
    have hcs := cpt_wcs Finset.univ (c := d.mass) (x := u) (y := fun x => d.D x a) hcnn
    have e : ∑ x, d.mass x * v x ^ 2 = ∑ x, d.mass x * (u x * d.D x a) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hv x, hu x, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
        Real.sq_sqrt (cpt_rho_nonneg d x a)]
      ring
    rw [e]
    have h1 : (∑ x, d.mass x * (u x * d.D x a)) ^ 2 ≤ K * Hh :=
      hcs.trans ((mul_le_mul hFj hF0 hF00 hK0.le))
    have h2 : K * Hh ≤ (q ^ 2 * Hh) ^ 2 := by
      have e2 : (q ^ 2 * Hh) ^ 2 = K * Hh ^ 2 := by
        rw [← hq4]
        ring
      rw [e2]
      nlinarith [mul_nonneg (mul_nonneg hK0.le (by linarith : 0 ≤ Hh)) (sub_nonneg.2 hHh1)]
    exact le_of_sq_le_sq (h1.trans h2) (by positivity)
  have hS3 : ∑ x, ∑ y, d.mass x * (u x * ((Real.sqrt (d.rho x y) ^ j * d.P x y) * v y)) ≤
      η * Hh * K := by
    have hsq := cpt_pair hcnn (K := fun x y => Real.sqrt (d.rho x y) ^ j * d.P x y)
      (fun x y => mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (cpt_P_nonneg d hc hP x y)) hW
      (g := u) (w := v) hv0
    have e : ∑ x, ∑ y, d.mass x * (u x * ((Real.sqrt (d.rho x y) ^ j * d.P x y) * v y)) =
        ∑ x, d.mass x * (u x * ∑ y, (Real.sqrt (d.rho x y) ^ j * d.P x y) * v y) := by
      simp only [Finset.mul_sum]
    rw [e]
    refine le_of_sq_le_sq (hsq.trans ?_) (by positivity)
    rw [← hq]
    have h1 : (∑ x, d.mass x * u x ^ 2) * (∑ x, d.mass x * v x ^ 2) ≤ q ^ 4 * (q ^ 2 * Hh) :=
      mul_le_mul (hq4 ▸ hFj) hV hV0 (by positivity)
    calc (η * q) ^ 2 * ((∑ x, d.mass x * u x ^ 2) * ∑ x, d.mass x * v x ^ 2)
        ≤ (η * q) ^ 2 * (q ^ 4 * (q ^ 2 * Hh)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ (η * Hh * K) ^ 2 := by
          rw [← hq4]
          have : (η * q) ^ 2 * (q ^ 4 * (q ^ 2 * Hh)) = η ^ 2 * q ^ 8 * Hh := by ring
          rw [this]
          have h3 : (η * Hh * q ^ 4) ^ 2 = η ^ 2 * q ^ 8 * Hh ^ 2 := by ring
          rw [h3]
          have h4 : 0 ≤ η ^ 2 * q ^ 8 := by positivity
          nlinarith
  have hfin : Cj * (η * Hh * K) = K / 12 := by
    rw [hη]
    field_simp
  calc rowPair d j a ≤ _ := hsum_le
    _ = _ := hsplit
    _ ≤ 2 * K + 2 * K + Cj * (η * Hh * K) := by
        have := mul_le_mul_of_nonneg_left hS3 hCj0.le
        linarith
    _ = 4 * K + K / 12 := by rw [hfin]; ring

/-- (9.10) with the two pure terms: for `j ≥ 60` and `H'` there is `D_j(H')`
with `⟨ρ^{2j}f, Pf⟩_c ≤ 2K + 2K + K/12` whenever `J_j ≤ K`, `J₀ ≤ H'`, `K ≥ D_j(H')`. -/
theorem flow_mixedTerm (j : ℕ) (hj : 60 ≤ j) (Csh H' : ℝ) (hC : 0 < Csh) (Rst : ℝ → ℝ) :
    ∃ Dj : ℝ, 0 < Dj ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (K : ℝ) (a : Site l), Dj ≤ K →
      (∀ a, 0 < d.mass a) → (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
      d.J j ≤ K → d.J 0 ≤ H' → Shell d Csh j K → (∀ ω, 0 < ω → FarCut d ω (Rst ω)) →
      rowPair d j a ≤ 4 * K + K / 12 := by
  obtain ⟨w, hw, h⟩ := flow_mixedTerm' j hj Csh H' hC
  obtain ⟨Dj, hDj, h'⟩ := h (Rst w)
  exact ⟨Dj, hDj, fun l _ d K a hK hc hP hD hJj hJ0 hSh hFar =>
    h' l d K a hK hc hP hD hJj hJ0 hSh (hFar w hw)⟩

end Anderson2D.Flow
