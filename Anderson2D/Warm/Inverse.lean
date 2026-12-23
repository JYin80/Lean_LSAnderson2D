module

public import Anderson2D.Flow.Response
public import Anderson2D.Flow.Root
public import Anderson2D.Flow.RootField
public import Anderson2D.Grid.Space
public import Anderson2D.Flow.LocalDrift

/-!
# Inverse bounds on a branch without gap

Branches of positive roots of the field equation without an analytic gap, their frozen data, the
size and inverse hypotheses of §8.1, and the bounds (8.1)–(8.2) on the moments, the resolvent
`𝒮 = (I − 𝒬)⁻¹` and the operators built from it.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Warm

variable {l : ℕ} [NeZero l]

/-- `‖M‖_{L²(c)→L²(c)} ≤ t` for a matrix acting on densities. -/
def L2cLe (c : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ f : Site l → ℂ, ∑ a, c a * ‖(M *ᵥ f) a‖ ^ 2 ≤ t ^ 2 * ∑ a, c a * ‖f a‖ ^ 2

/-- A `C³` branch of positive roots of (4.2) on an open set `U` of states `(Z, s)` at
`β = γe^{−s}`; no analytic gap is assumed (§8.1.1). -/
def IsBranch (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) :
    Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 ν U ∧ ∀ p ∈ U, IsPositiveRoot (respHam p.1) E (remVar γ p.2) (ν p)

/-- The frozen data of a branch at the state `p` with inverse variance parameter `N`
(§8.1.1: `h = β/N`, `c = hy²`, `C = RGR`, `R = diag(√(βy))`). -/
def branchData (N E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    RespData l :=
  ⟨N, remVar γ p.2, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹, ν p⟩

/-- Polynomial bounds in `M` on the dimension, `c`, `1/c` and `N` (§8.1.1). -/
def PolySize (d : RespData l) (M a : ℝ) : Prop :=
  (Fintype.card (Site l) : ℝ) ≤ M ^ a ∧ (∀ x, M ^ (-a) ≤ d.mass x ∧ d.mass x ≤ M ^ a) ∧
    M ^ (-a) ≤ d.m ∧ d.m ≤ M ^ a

/-- The analytic hypothesis of §8.1.1: `I − 𝒬` invertible, `‖𝒮‖_{L²(c)} ≤ C₀`. -/
def InvBound (d : RespData l) (C₀ : ℝ) : Prop := IsUnit (1 - d.Qd).det ∧ L2cLe d.mass d.S C₀

/-! ### Elementary inequalities on finite sums -/

/-- Weighted Cauchy–Schwarz: `|∑ r h|² ≤ (∑ |r|²/c)(∑ c|h|²)`. -/
private theorem inverse_cs {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ a, 0 < c a)
    (r h : ι → ℂ) :
    ‖∑ b, r b * h b‖ ^ 2 ≤ (∑ b, ‖r b‖ ^ 2 / c b) * ∑ b, c b * ‖h b‖ ^ 2 := by
  have h1 : ‖∑ b, r b * h b‖ ≤
      ∑ b, (‖r b‖ / Real.sqrt (c b)) * (Real.sqrt (c b) * ‖h b‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    have := Real.sqrt_pos.mpr (hc b)
    rw [norm_mul]
    field_simp
  calc ‖∑ b, r b * h b‖ ^ 2
      ≤ (∑ b, (‖r b‖ / Real.sqrt (c b)) * (Real.sqrt (c b) * ‖h b‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ b, (‖r b‖ / Real.sqrt (c b)) ^ 2) * ∑ b, (Real.sqrt (c b) * ‖h b‖) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_
        · rw [div_pow, Real.sq_sqrt (hc b).le]
        · rw [mul_pow, Real.sq_sqrt (hc b).le]

/-- The converse of the weighted Cauchy–Schwarz bound: a row functional bounded on `L²(c)`
has `∑ |r|²/c ≤ K`. -/
private theorem inverse_dual {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ a, 0 < c a)
    (r : ι → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : ι → ℂ, ‖∑ b, r b * g b‖ ^ 2 ≤ K * ∑ b, c b * ‖g b‖ ^ 2) :
    ∑ b, ‖r b‖ ^ 2 / c b ≤ K := by
  set R := ∑ b, ‖r b‖ ^ 2 / c b with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hc b).le
  have e1 : ∑ b, r b * (star (r b) / ((c b : ℝ) : ℂ)) = ((R : ℝ) : ℂ) := by
    rw [hRdef]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_div_assoc', Complex.star_def, Complex.mul_conj']
  have e2 : ∑ b, c b * ‖star (r b) / ((c b : ℝ) : ℂ)‖ ^ 2 = R := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hc b).ne'
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc b)]
    field_simp
  have h1 := h (fun b => star (r b) / ((c b : ℝ) : ℂ))
  rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0] at h1
  rcases hR0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hK
  · nlinarith

/-- `(∑ p)⁴ ≤ (∑ r)³ ∑ p⁴/r³` for `p ≥ 0`, `r > 0` (Hölder). -/
private theorem inverse_jensen4 {ι : Type*} (s : Finset ι) (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 < r i) :
    (∑ i ∈ s, p i) ^ 4 ≤ (∑ i ∈ s, r i) ^ 3 * ∑ i ∈ s, p i ^ 4 / r i ^ 3 := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  set R := ∑ i ∈ s, r i with hRdef
  have hR : 0 < R := Finset.sum_pos (fun i _ => hr i) hs
  have h := Real.pow_arith_mean_le_arith_mean_pow s (fun i => r i / R) (fun i => p i / r i)
    (fun i _ => (div_pos (hr i) hR).le) (by rw [← Finset.sum_div, div_self hR.ne'])
    (fun i _ => div_nonneg (hp i) (hr i).le) 4
  have e1 : ∑ i ∈ s, r i / R * (p i / r i) = (∑ i ∈ s, p i) / R := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hr i).ne'
    field_simp
  have e2 : ∑ i ∈ s, r i / R * (p i / r i) ^ 4 = (∑ i ∈ s, p i ^ 4 / r i ^ 3) / R := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hr i).ne'
    field_simp
  rw [e1, e2, div_pow] at h
  have hR4 : 0 < R ^ 4 := pow_pos hR 4
  rw [div_le_div_iff₀ hR4 hR] at h
  have e3 : R ^ 3 * (∑ i ∈ s, p i ^ 4 / r i ^ 3) * R = (∑ i ∈ s, p i ^ 4 / r i ^ 3) * R ^ 4 := by
    ring
  nlinarith

/-- `(x + y)⁴ ≤ 8(x⁴ + y⁴)`. -/
private theorem inverse_add_pow_four (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have h3 : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
  rw [h3]
  calc ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 8 * (x ^ 4 + y ^ 4) := by linarith

/-- `∫₀^R 1_{t ≤ u} tⁿ dt = u^{n+1}/(n+1)` for `0 ≤ u ≤ R`. -/
private theorem inverse_int_ind (n : ℕ) {u R : ℝ} (hu : 0 ≤ u) (huR : u ≤ R) :
    ∫ t in (0 : ℝ)..R, Set.indicator {t | t ≤ u} (fun t => t ^ n) t = u ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_indicator ⟨hu, huR⟩, integral_pow]
  simp

/-- The truncated power `1_{t ≤ u} tⁿ` is interval integrable. -/
private theorem inverse_int_ind_integrable (n : ℕ) (u R : ℝ) :
    IntervalIntegrable (Set.indicator {t : ℝ | t ≤ u} (fun t => t ^ n)) volume 0 R := by
  have h := (continuous_pow n).intervalIntegrable (μ := volume) 0 R
  exact ⟨h.1.indicator measurableSet_Iic, h.2.indicator measurableSet_Iic⟩

/-- Marcinkiewicz at `p = 4`: a matrix with `‖T‖²_{L²(c)} ≤ μ` and row sums `∑_b |T_ab| ≤ 1`
satisfies `∫|Tf|⁴dc ≤ 32μ∫|f|⁴dc` (layer cake over the level `t`). -/
private theorem inverse_weak4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (T : Matrix (Site l) (Site l) ℂ) {μ : ℝ}
    (h2 : ∀ g : Site l → ℂ, ∑ a, c a * ‖(T *ᵥ g) a‖ ^ 2 ≤ μ * ∑ a, c a * ‖g a‖ ^ 2)
    (hrow : ∀ a, ∑ b, ‖T a b‖ ≤ 1) (f : Site l → ℂ) :
    ∑ a, c a * ‖(T *ᵥ f) a‖ ^ 4 ≤ 32 * μ * ∑ a, c a * ‖f a‖ ^ 4 := by
  set s : Site l → ℝ := fun a => ‖(T *ᵥ f) a‖ with hs
  set φ : Site l → ℝ := fun b => ‖f b‖ with hφ
  set R : ℝ := (∑ a, s a) + ∑ b, 2 * φ b with hR
  have hs0 : ∀ a, 0 ≤ s a := fun a => norm_nonneg _
  have hφ0 : ∀ b, 0 ≤ φ b := fun b => norm_nonneg _
  have hsR : ∀ a, s a ≤ R := fun a => by
    have h1 : s a ≤ ∑ a, s a := Finset.single_le_sum (fun a _ => hs0 a) (Finset.mem_univ a)
    have h3 : 0 ≤ ∑ b, 2 * φ b := Finset.sum_nonneg fun b _ => by linarith [hφ0 b]
    linarith
  have hφR : ∀ b, 2 * φ b ≤ R := fun b => by
    have h1 : 2 * φ b ≤ ∑ b, 2 * φ b :=
      Finset.single_le_sum (f := fun b => 2 * φ b) (fun b _ => by linarith [hφ0 b])
        (Finset.mem_univ b)
    have h3 : 0 ≤ ∑ a, s a := Finset.sum_nonneg fun a _ => hs0 a
    linarith
  have hR0 : 0 ≤ R := (hs0 0).trans (hsR 0)
  -- the weak-type estimate at the level `t`
  have hweak : ∀ t, 0 ≤ t → ∑ a, (if t ≤ s a then c a * t ^ 2 else 0) ≤
      4 * μ * ∑ b, (if t ≤ 2 * φ b then c b * φ b ^ 2 else 0) := by
    intro t ht
    set F : Site l → ℂ := fun b => if t ≤ 2 * φ b then f b else 0 with hF
    have hdiff : ∀ b, ‖f b - F b‖ ≤ t / 2 := fun b => by
      simp only [hF]
      split_ifs with h
      · simp only [sub_self, norm_zero]
        linarith
      · simp only [sub_zero]
        push Not at h
        change φ b ≤ t / 2
        linarith
    have hkey : ∀ a, t ≤ s a → t ^ 2 ≤ 4 * ‖(T *ᵥ F) a‖ ^ 2 := fun a ha => by
      have e : (T *ᵥ f) a = (T *ᵥ F) a + (T *ᵥ (f - F)) a := by
        rw [← Pi.add_apply, ← mulVec_add, add_sub_cancel]
      have hb : ‖(T *ᵥ (f - F)) a‖ ≤ t / 2 := by
        simp only [mulVec, dotProduct]
        calc ‖∑ b, T a b * (f - F) b‖ ≤ ∑ b, ‖T a b‖ * (t / 2) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              rw [norm_mul, Pi.sub_apply]
              exact mul_le_mul_of_nonneg_left (hdiff b) (norm_nonneg _)
          _ = (∑ b, ‖T a b‖) * (t / 2) := by rw [Finset.sum_mul]
          _ ≤ 1 * (t / 2) := mul_le_mul_of_nonneg_right (hrow a) (by linarith)
          _ = t / 2 := one_mul _
      have h1 : s a ≤ ‖(T *ᵥ F) a‖ + t / 2 := by
        change ‖(T *ᵥ f) a‖ ≤ _
        rw [e]
        exact (norm_add_le _ _).trans (by linarith)
      have h3 : t / 2 ≤ ‖(T *ᵥ F) a‖ := by linarith
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ t / 2) h3 2]
    calc ∑ a, (if t ≤ s a then c a * t ^ 2 else 0)
        ≤ ∑ a, c a * (4 * ‖(T *ᵥ F) a‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left (hkey a h) (hc a)
          · exact mul_nonneg (hc a) (by positivity)
      _ = 4 * ∑ a, c a * ‖(T *ᵥ F) a‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ 4 * (μ * ∑ b, c b * ‖F b‖ ^ 2) := by linarith [h2 F]
      _ = 4 * μ * ∑ b, (if t ≤ 2 * φ b then c b * φ b ^ 2 else 0) := by
          rw [mul_assoc]
          congr 2
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [hF]
          split_ifs <;> simp [hφ]
  -- the layer cake formula on both sides
  have hL : ∑ a, c a * s a ^ 4 = ∫ t in (0 : ℝ)..R,
      ∑ a, c a * 4 * Set.indicator {t | t ≤ s a} (fun t => t ^ 3) t := by
    rw [intervalIntegral.integral_finsetSum (fun a _ =>
      ((inverse_int_ind_integrable 3 (s a) R).const_mul (c a * 4)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_const_mul, inverse_int_ind 3 (hs0 a) (hsR a)]
    norm_num
    ring
  have hRt : 32 * μ * ∑ b, c b * φ b ^ 4 = ∫ t in (0 : ℝ)..R,
      ∑ b, 16 * μ * (c b * φ b ^ 2) * Set.indicator {t | t ≤ 2 * φ b} (fun t => t ^ 1) t := by
    rw [intervalIntegral.integral_finsetSum (fun b _ =>
      ((inverse_int_ind_integrable 1 (2 * φ b) R).const_mul _)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_const_mul, inverse_int_ind 1 (by linarith [hφ0 b]) (hφR b)]
    norm_num
    ring
  change ∑ a, c a * s a ^ 4 ≤ 32 * μ * ∑ a, c a * φ a ^ 4
  rw [hL, hRt]
  refine intervalIntegral.integral_mono_on hR0 ?_ ?_ fun t ht => ?_
  · have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := R) Finset.univ
      (f := fun a t => c a * 4 * Set.indicator {t | t ≤ s a} (fun t => t ^ 3) t)
      fun a _ => (inverse_int_ind_integrable 3 (s a) R).const_mul (c a * 4)
    simpa [Finset.sum_fn] using this
  · have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := R) Finset.univ
      (f := fun b t => 16 * μ * (c b * φ b ^ 2) *
        Set.indicator {t | t ≤ 2 * φ b} (fun t => t ^ 1) t)
      fun b _ => (inverse_int_ind_integrable 1 (2 * φ b) R).const_mul _
    simpa [Finset.sum_fn] using this
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have e1 : ∑ a, c a * 4 * (if t ≤ s a then t ^ 3 else 0) =
        4 * t * ∑ a, (if t ≤ s a then c a * t ^ 2 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    have e2 : ∑ b, 16 * μ * (c b * φ b ^ 2) * (if t ≤ 2 * φ b then t ^ 1 else 0) =
        4 * t * (4 * μ * ∑ b, (if t ≤ 2 * φ b then c b * φ b ^ 2 else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (hweak t ht.1) (by linarith [ht.1])

/-- `(∑ w x)² ≤ (∑ w)(∑ w x²)` for `w ≥ 0`. -/
private theorem inverse_cs_w {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = w i * x i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * x i) ^ 2 = w i * x i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2, e3] at h
  exact h

/-! ### The Ward identities at a positive root -/

/-- At a positive root of a real symmetric `H`, with no gap: `c > 0`, `C` symmetric,
`∑_b |C_ab|² = 𝔪c_a`, `|C_ab|² = 𝔪c_a|𝒬_ab|`, and `diag(c)𝒬` symmetric ((5.11)). -/
private theorem inverse_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) ∧
      (∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * ‖d.Qd a b‖) ∧
      (∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a) := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e : (d.C * d.Cᴴ) a a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    have e2 := congrArg Complex.im (congrFun (congrFun hskew' a) a)
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, e, smul_eq_mul] at e2
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat] at e2
    rw [← hdiag a]
    linarith
  have hCQ : ∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * ‖d.Qd a b‖ := fun a b => by
    have hya := hy a
    have hyb := hy b
    simp only [RespData.C, RespData.Qd, RespData.mass, of_apply, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (div_pos hyb hya)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le, Real.sq_sqrt hyb.le, ← mul_assoc d.m,
      hmh]
    field_simp
  have hQs : ∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a := fun a b => by
    have hya : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy a).ne'
    have hyb : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy b).ne'
    simp only [RespData.Qd, RespData.mass, of_apply, hGsym a b]
    push_cast
    field_simp
  exact ⟨hmass, hsym, hrow, hCQ, hQs⟩

/-- The Markov structure of `|𝒬|` at a positive root, with no gap: row sums `1`, reversibility
in `c`, and `∑_b |𝒬_ab|²/c_b ≤ J₀` ((5.10)–(5.11)). -/
private theorem inverse_markov {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, ∑ b, ‖d.Qd a b‖ = 1) ∧ (∀ a b, d.mass a * ‖d.Qd a b‖ = d.mass b * ‖d.Qd b a‖) ∧
      (∀ a, ∑ b, ‖d.Qd a b‖ ^ 2 / d.mass b ≤ d.J 0) ∧ 0 ≤ d.J 0 := by
  obtain ⟨hmass, hsym, hrow, hCQ, -⟩ := inverse_ward hH hHr d hm hβ hν hG
  have hrow1 : ∀ a, ∑ b, ‖d.Qd a b‖ = 1 := fun a => by
    have hpos := mul_pos hm (hmass a)
    have h := hrow a
    rw [Finset.sum_congr rfl fun b _ => hCQ a b, ← Finset.mul_sum] at h
    exact mul_left_cancel₀ hpos.ne' (h.trans (mul_one _).symm)
  have hrev : ∀ a b, d.mass a * ‖d.Qd a b‖ = d.mass b * ‖d.Qd b a‖ := fun a b => by
    have h1 := hCQ a b
    have h2 := hCQ b a
    rw [hsym] at h2
    have h3 : d.m * (d.mass a * ‖d.Qd a b‖) = d.m * (d.mass b * ‖d.Qd b a‖) := by
      rw [← mul_assoc, ← mul_assoc, ← h1, ← h2]
    exact mul_left_cancel₀ hm.ne' h3
  have hterm : ∀ a b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 = ‖d.Qd a b‖ ^ 2 / d.mass b :=
    fun a b => by
      have ha := (hmass a).ne'
      have hb := (hmass b).ne'
      have hm' := hm.ne'
      rw [RespData.D, hCQ a b, mul_zero, pow_zero, mul_one]
      field_simp
  have hJ : ∀ a, ∑ b, ‖d.Qd a b‖ ^ 2 / d.mass b ≤ d.J 0 := fun a => by
    rw [← Finset.sum_congr rfl fun b _ => hterm a b]
    exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  refine ⟨hrow1, hrev, hJ, ?_⟩
  exact (Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hmass b).le).trans (hJ 0)

/-! ### The averaged operator `(I + 𝒬)/2` -/

/-- A Markov kernel `|𝒬|` reversible in `c` makes `𝒬` a contraction of `L²(c)`. -/
private theorem inverse_Q_L2 {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {Q : Matrix (Site l) (Site l) ℂ} (hrow : ∀ a, ∑ b, ‖Q a b‖ = 1)
    (hrev : ∀ a b, c a * ‖Q a b‖ = c b * ‖Q b a‖) (f : Site l → ℂ) :
    ∑ a, c a * ‖(Q *ᵥ f) a‖ ^ 2 ≤ ∑ a, c a * ‖f a‖ ^ 2 := by
  have hpt : ∀ a, ‖(Q *ᵥ f) a‖ ^ 2 ≤ ∑ b, ‖Q a b‖ * ‖f b‖ ^ 2 := fun a => by
    have h1 : ‖(Q *ᵥ f) a‖ ≤ ∑ b, ‖Q a b‖ * ‖f b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
    calc ‖(Q *ᵥ f) a‖ ^ 2 ≤ (∑ b, ‖Q a b‖ * ‖f b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ b, ‖Q a b‖) * ∑ b, ‖Q a b‖ * ‖f b‖ ^ 2 :=
          inverse_cs_w _ _ fun b => norm_nonneg _
      _ = ∑ b, ‖Q a b‖ * ‖f b‖ ^ 2 := by rw [hrow a, one_mul]
  calc ∑ a, c a * ‖(Q *ᵥ f) a‖ ^ 2 ≤ ∑ a, c a * ∑ b, ‖Q a b‖ * ‖f b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hc a).le
    _ = ∑ a, ∑ b, c b * ‖Q b a‖ * ‖f b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, hrev]
    _ = ∑ b, ∑ a, c b * ‖Q b a‖ * ‖f b‖ ^ 2 := Finset.sum_comm
    _ = ∑ b, c b * ‖f b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hrow b, mul_one]

/-- The rows of the identity matrix have sum `1`. -/
private theorem inverse_one_row (a : Site l) :
    ∑ b, ‖(1 : Matrix (Site l) (Site l) ℂ) a b‖ = 1 := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [one_apply_ne' hb, norm_zero])
    (fun h => absurd (Finset.mem_univ a) h), one_apply_eq, norm_one]

/-- `|x + y|² + |x − y|² = 2|x|² + 2|y|²`. -/
private theorem inverse_parallelogram (x y : ℂ) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  ring

/-- Under `‖(I − 𝒬)⁻¹‖_{L²(c)} ≤ C₀`, the average `A = (I + 𝒬)/2` has
`‖A‖²_{L²(c)} ≤ 1 − 1/(4C₀²)` and row sums `∑_b |A_ab| ≤ 1`. -/
private theorem inverse_avg {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {Q : Matrix (Site l) (Site l) ℂ} (hrow : ∀ a, ∑ b, ‖Q a b‖ = 1)
    (hrev : ∀ a b, c a * ‖Q a b‖ = c b * ‖Q b a‖) (hdet : IsUnit (1 - Q).det) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) (hS : L2cLe c (1 - Q)⁻¹ C₀) :
    (∀ f : Site l → ℂ, ∑ a, c a * ‖(((2⁻¹ : ℂ) • (1 + Q)) *ᵥ f) a‖ ^ 2 ≤
      (1 - 1 / (4 * C₀ ^ 2)) * ∑ a, c a * ‖f a‖ ^ 2) ∧
      ∀ a, ∑ b, ‖((2⁻¹ : ℂ) • (1 + Q)) a b‖ ≤ 1 := by
  constructor
  · intro f
    have happ : ∀ a, (((2⁻¹ : ℂ) • (1 + Q)) *ᵥ f) a = 2⁻¹ * (f a + (Q *ᵥ f) a) := fun a => by
      rw [smul_mulVec, add_mulVec, one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hpt : ∀ a, c a * ‖(((2⁻¹ : ℂ) • (1 + Q)) *ᵥ f) a‖ ^ 2 = (2 * (c a * ‖f a‖ ^ 2) +
        2 * (c a * ‖(Q *ᵥ f) a‖ ^ 2) - c a * ‖f a - (Q *ᵥ f) a‖ ^ 2) / 4 := fun a => by
      have h := inverse_parallelogram (f a) ((Q *ᵥ f) a)
      rw [happ, norm_mul, mul_pow]
      have : ‖(2⁻¹ : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
      rw [this]
      linear_combination (c a / 4) * h
    rw [Finset.sum_congr rfl fun a _ => hpt a, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    set X := ∑ a, c a * ‖f a‖ ^ 2
    have hY := inverse_Q_L2 hc hrow hrev f
    have hZ : X ≤ C₀ ^ 2 * ∑ a, c a * ‖f a - (Q *ᵥ f) a‖ ^ 2 := by
      have h := hS ((1 - Q) *ᵥ f)
      rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, sub_mulVec, one_mulVec] at h
      exact h
    have hC2 : 0 < C₀ ^ 2 := by positivity
    have hZ' : X / C₀ ^ 2 ≤ ∑ a, c a * ‖f a - (Q *ᵥ f) a‖ ^ 2 := by
      rw [div_le_iff₀ hC2]
      linarith
    have e : (1 - 1 / (4 * C₀ ^ 2)) * X = X - (X / C₀ ^ 2) / 4 := by
      field_simp
    rw [e]
    linarith
  · intro a
    have hone := inverse_one_row (l := l) a
    calc ∑ b, ‖((2⁻¹ : ℂ) • (1 + Q)) a b‖
        ≤ ∑ b, (2⁻¹ * ‖(1 : Matrix (Site l) (Site l) ℂ) a b‖ + 2⁻¹ * ‖Q a b‖) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, norm_mul]
          have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
          rw [this, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hone, hrow a]
          norm_num

/-- Row sums are submultiplicative. -/
private theorem inverse_row_mul {X Y : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (hX : ∀ a, ∑ b, ‖X a b‖ ≤ s) (hY : ∀ a, ∑ b, ‖Y a b‖ ≤ t) (ht : 0 ≤ t) (a : Site l) :
    ∑ b, ‖(X * Y) a b‖ ≤ s * t := by
  calc ∑ b, ‖(X * Y) a b‖ ≤ ∑ b, ∑ j, ‖X a j‖ * ‖Y j b‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    _ = ∑ j, ‖X a j‖ * ∑ b, ‖Y j b‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j, ‖X a j‖ * t :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY j) (norm_nonneg _)
    _ = (∑ j, ‖X a j‖) * t := (Finset.sum_mul _ _ _).symm
    _ ≤ s * t := mul_le_mul_of_nonneg_right (hX a) ht

/-- Powers of a matrix with row sums at most `1`. -/
private theorem inverse_row_pow {A : Matrix (Site l) (Site l) ℂ} (hA : ∀ a, ∑ b, ‖A a b‖ ≤ 1)
    (k : ℕ) (a : Site l) : ∑ b, ‖(A ^ k) a b‖ ≤ 1 := by
  induction k generalizing a with
  | zero => rw [pow_zero, inverse_one_row]
  | succ k ih =>
    rw [pow_succ]
    simpa using inverse_row_mul ih hA zero_le_one a

/-- Powers of a matrix with `‖A‖²_{L²(c)} ≤ θ`. -/
private theorem inverse_L2_pow {c : Site l → ℝ} {A : Matrix (Site l) (Site l) ℂ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hA : ∀ f : Site l → ℂ, ∑ a, c a * ‖(A *ᵥ f) a‖ ^ 2 ≤ θ * ∑ a, c a * ‖f a‖ ^ 2)
    (k : ℕ) (f : Site l → ℂ) :
    ∑ a, c a * ‖((A ^ k) *ᵥ f) a‖ ^ 2 ≤ θ ^ k * ∑ a, c a * ‖f a‖ ^ 2 := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    calc ∑ a, c a * ‖((A ^ (k + 1)) *ᵥ f) a‖ ^ 2 = ∑ a, c a * ‖((A ^ k) *ᵥ (A *ᵥ f)) a‖ ^ 2 := by
          rw [pow_succ, mulVec_mulVec]
      _ ≤ θ ^ k * ∑ a, c a * ‖(A *ᵥ f) a‖ ^ 2 := ih _
      _ ≤ θ ^ k * (θ * ∑ a, c a * ‖f a‖ ^ 2) := mul_le_mul_of_nonneg_left (hA f) (pow_nonneg hθ k)
      _ = θ ^ (k + 1) * ∑ a, c a * ‖f a‖ ^ 2 := by ring

/-- `𝒮 = ½∑_{k<K} A^k + A^K𝒮` for `A = (I + 𝒬)/2`. -/
private theorem inverse_telescope {Q : Matrix (Site l) (Site l) ℂ} (hdet : IsUnit (1 - Q).det)
    (K : ℕ) :
    (1 - Q)⁻¹ = (2⁻¹ : ℂ) • (∑ k ∈ Finset.range K, ((2⁻¹ : ℂ) • (1 + Q)) ^ k) +
      ((2⁻¹ : ℂ) • (1 + Q)) ^ K * (1 - Q)⁻¹ := by
  set A := (2⁻¹ : ℂ) • (1 + Q) with hA
  have hQA : 1 - Q = (2 : ℂ) • (1 - A) := by
    rw [hA, smul_sub, smul_smul, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul, two_smul]
    abel
  refine Matrix.inv_eq_left_inv ?_
  rw [add_mul, mul_assoc, nonsing_inv_mul _ hdet, mul_one, hQA, smul_mul_assoc, mul_smul_comm,
    smul_smul, show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul, geom_sum_mul_neg]
  abel

/-- From `L²(c)` to row sums: `c_x(∑_z |T_xz|)² ≤ μ∑c` when `‖T‖²_{L²(c)} ≤ μ`. -/
private theorem inverse_row_of_L2 {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (T : Matrix (Site l) (Site l) ℂ) {μ : ℝ} (hμ : 0 ≤ μ)
    (h2 : ∀ g : Site l → ℂ, ∑ a, c a * ‖(T *ᵥ g) a‖ ^ 2 ≤ μ * ∑ a, c a * ‖g a‖ ^ 2)
    (x : Site l) : c x * (∑ z, ‖T x z‖) ^ 2 ≤ μ * ∑ a, c a := by
  set g : Site l → ℂ := fun z => star (T x z) / ((‖T x z‖ : ℝ) : ℂ) with hg
  have hTg : (T *ᵥ g) x = ((∑ z, ‖T x z‖ : ℝ) : ℂ) := by
    simp only [mulVec, dotProduct, hg]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h0 : T x z = 0
    · simp [h0]
    · have hn : ((‖T x z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [mul_div_assoc', Complex.star_def, Complex.mul_conj', div_eq_iff hn]
      ring
  have hg1 : ∀ z, ‖g z‖ ^ 2 ≤ 1 := fun z => by
    have : ‖g z‖ ≤ 1 := by
      simp only [hg, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self_le_one _
    nlinarith [norm_nonneg (g z)]
  have hS0 : 0 ≤ ∑ z, ‖T x z‖ := Finset.sum_nonneg fun z _ => norm_nonneg _
  calc c x * (∑ z, ‖T x z‖) ^ 2 = c x * ‖(T *ᵥ g) x‖ ^ 2 := by
        rw [hTg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
    _ ≤ ∑ a, c a * ‖(T *ᵥ g) a‖ ^ 2 :=
        Finset.single_le_sum (f := fun a => c a * ‖(T *ᵥ g) a‖ ^ 2)
          (fun a _ => mul_nonneg (hc a).le (sq_nonneg _)) (Finset.mem_univ x)
    _ ≤ μ * ∑ a, c a * ‖g a‖ ^ 2 := h2 g
    _ ≤ μ * ∑ a, c a := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hμ
        calc c a * ‖g a‖ ^ 2 ≤ c a * 1 := mul_le_mul_of_nonneg_left (hg1 a) (hc a).le
          _ = c a := mul_one _

/-- From `L²(c)` to `L⁴(c)`: `c_min∫|Tf|⁴dc ≤ μ²(∑c)∫|f|⁴dc` when `‖T‖²_{L²(c)} ≤ μ`. -/
private theorem inverse_L4_of_L2 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {cm : ℝ}
    (hcmc : ∀ a, cm ≤ c a) (T : Matrix (Site l) (Site l) ℂ) {μ : ℝ}
    (h2 : ∀ g : Site l → ℂ, ∑ a, c a * ‖(T *ᵥ g) a‖ ^ 2 ≤ μ * ∑ a, c a * ‖g a‖ ^ 2)
    (f : Site l → ℂ) :
    cm * ∑ a, c a * ‖(T *ᵥ f) a‖ ^ 4 ≤ μ ^ 2 * ((∑ a, c a) * ∑ a, c a * ‖f a‖ ^ 4) := by
  have h1 : cm * ∑ a, c a * ‖(T *ᵥ f) a‖ ^ 4 ≤ (∑ a, c a * ‖(T *ᵥ f) a‖ ^ 2) ^ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun a _ => ?_)
      (Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))
    have := hcmc a
    have h4 : 0 ≤ c a * ‖(T *ᵥ f) a‖ ^ 4 := mul_nonneg (hc a).le (by positivity)
    calc cm * (c a * ‖(T *ᵥ f) a‖ ^ 4) ≤ c a * (c a * ‖(T *ᵥ f) a‖ ^ 4) :=
          mul_le_mul_of_nonneg_right this h4
      _ = (c a * ‖(T *ᵥ f) a‖ ^ 2) ^ 2 := by ring
  have h3 : (∑ a, c a * ‖f a‖ ^ 2) ^ 2 ≤ (∑ a, c a) * ∑ a, c a * ‖f a‖ ^ 4 := by
    have h := inverse_cs_w c (fun a => ‖f a‖ ^ 2) fun a => (hc a).le
    simp only [← pow_mul] at h
    exact h
  have h0 : 0 ≤ ∑ a, c a * ‖(T *ᵥ f) a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  calc cm * ∑ a, c a * ‖(T *ᵥ f) a‖ ^ 4 ≤ (∑ a, c a * ‖(T *ᵥ f) a‖ ^ 2) ^ 2 := h1
    _ ≤ (μ * ∑ a, c a * ‖f a‖ ^ 2) ^ 2 := pow_le_pow_left₀ h0 (h2 f) 2
    _ = μ ^ 2 * (∑ a, c a * ‖f a‖ ^ 2) ^ 2 := by ring
    _ ≤ μ ^ 2 * ((∑ a, c a) * ∑ a, c a * ‖f a‖ ^ 4) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- The number of averaging steps `K = ⌈12aC₀² log M⌉` makes `θ^K M^{3a} ≤ 1`,
`θ = 1 − 1/(4C₀²)`. -/
private theorem inverse_theta_pow {C₀ a M : ℝ} (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hM : 1 < M) :
    (1 - 1 / (4 * C₀ ^ 2)) ^ ⌈12 * a * C₀ ^ 2 * Real.log M⌉₊ * (M ^ a * M ^ a * M ^ a) ≤ 1 := by
  set x := 1 / (4 * C₀ ^ 2) with hx
  set K := ⌈12 * a * C₀ ^ 2 * Real.log M⌉₊ with hK
  have hC2 : 0 < C₀ ^ 2 := by positivity
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ 1 / 4 := by
    rw [hx]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    nlinarith
  have hlog : 0 < Real.log M := Real.log_pos hM
  have hθ : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hθK : (1 - x) ^ K ≤ Real.exp (-(K * x)) := by
    rw [neg_mul_eq_mul_neg, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) hθ K
  have hKx : 3 * a * Real.log M ≤ K * x := by
    have h1 : 12 * a * C₀ ^ 2 * Real.log M ≤ K := Nat.le_ceil _
    have e : 3 * a * Real.log M = 12 * a * C₀ ^ 2 * Real.log M * x := by
      rw [hx]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 hx0.le
  have hMa : M ^ a * M ^ a * M ^ a = Real.exp (3 * a * Real.log M) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hMa]
  calc (1 - x) ^ K * Real.exp (3 * a * Real.log M)
      ≤ Real.exp (-(K * x)) * Real.exp (3 * a * Real.log M) :=
        mul_le_mul_of_nonneg_right hθK (Real.exp_pos _).le
    _ = Real.exp (3 * a * Real.log M - K * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-! ### The supremum and `L⁴(c)` bounds on `𝒮` -/

/-- Under `‖(I − 𝒬)⁻¹‖_{L²(c)} ≤ C₀` and the polynomial size, `𝒮 = (I − 𝒬)⁻¹` has
`‖𝒮‖_{∞→∞} ≤ (C₀ + 1 + 6aC₀²)(1 + log M)` and `‖𝒮‖⁴_{4→4} ≤ 8(2(16C₀²)⁴ + C₀⁴)` on `L⁴(c)`
(§8.1.2, the bounds after (8.1) [eq-A11-11-420]). -/
private theorem inverse_S_bounds {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {Q : Matrix (Site l) (Site l) ℂ} (hrow : ∀ a, ∑ b, ‖Q a b‖ = 1)
    (hrev : ∀ a b, c a * ‖Q a b‖ = c b * ‖Q b a‖) (hdet : IsUnit (1 - Q).det) {C₀ a M : ℝ}
    (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hM : 1 < M) (hS : L2cLe c (1 - Q)⁻¹ C₀)
    (hcard : (Fintype.card (Site l) : ℝ) ≤ M ^ a) (hcM : ∀ x, M ^ (-a) ≤ c x ∧ c x ≤ M ^ a) :
    (∀ x, ∑ z, ‖(1 - Q)⁻¹ x z‖ ≤ (C₀ + 1 + 6 * a * C₀ ^ 2) * (1 + Real.log M)) ∧
      ∀ f : Site l → ℂ, ∑ x, c x * ‖((1 - Q)⁻¹ *ᵥ f) x‖ ^ 4 ≤
        8 * (2 * (16 * C₀ ^ 2) ^ 4 + C₀ ^ 4) * ∑ x, c x * ‖f x‖ ^ 4 := by
  set S := (1 - Q)⁻¹ with hSdef
  set A := (2⁻¹ : ℂ) • (1 + Q) with hA
  set θ := 1 - 1 / (4 * C₀ ^ 2) with hθ
  set K := ⌈12 * a * C₀ ^ 2 * Real.log M⌉₊ with hK
  obtain ⟨hA2, hArow⟩ := inverse_avg hc hrow hrev hdet hC₀ hS
  have hC2 : 0 < C₀ ^ 2 := by positivity
  have hθ1 : θ < 1 := by
    have : 0 < 1 / (4 * C₀ ^ 2) := by positivity
    linarith
  have hθ34 : 3 / 4 ≤ θ := by
    have : 1 / (4 * C₀ ^ 2) ≤ 1 / 4 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      nlinarith
    linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hlog : 0 < Real.log M := Real.log_pos hM
  have hMa : 0 < M ^ a := Real.rpow_pos_of_pos (by linarith) a
  have hMneg : M ^ (-a) * M ^ a = 1 := by
    rw [Real.rpow_neg (by linarith), inv_mul_cancel₀ hMa.ne']
  have hsumc : ∑ x, c x ≤ M ^ a * M ^ a := by
    calc ∑ x, c x ≤ ∑ _x : Site l, M ^ a := Finset.sum_le_sum fun x _ => (hcM x).2
      _ = (Fintype.card (Site l) : ℝ) * M ^ a := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M ^ a * M ^ a := mul_le_mul_of_nonneg_right hcard hMa.le
  have hcx : ∀ x, 1 ≤ M ^ a * c x := fun x => by
    have h := mul_le_mul_of_nonneg_left (hcM x).1 hMa.le
    rw [mul_comm (M ^ a) (M ^ (-a)), hMneg] at h
    exact h
  have hθK := inverse_theta_pow hC₀ ha hM
  rw [← hθ, ← hK] at hθK
  have hθK0 : 0 ≤ θ ^ K := pow_nonneg hθ0 K
  have hθK1 : θ ^ K ≤ 1 := pow_le_one₀ hθ0 hθ1.le
  have hT2 : ∀ f : Site l → ℂ, ∑ x, c x * ‖((A ^ K * S) *ᵥ f) x‖ ^ 2 ≤
      θ ^ K * C₀ ^ 2 * ∑ x, c x * ‖f x‖ ^ 2 := fun f => by
    rw [← mulVec_mulVec, mul_assoc]
    exact (inverse_L2_pow hθ0 hA2 K _).trans (mul_le_mul_of_nonneg_left (hS f) hθK0)
  have htel := inverse_telescope hdet K
  rw [← hSdef, ← hA] at htel
  constructor
  · intro x
    have hrowT : ∑ z, ‖(A ^ K * S) x z‖ ≤ C₀ := by
      have h := inverse_row_of_L2 hc (A ^ K * S) (by positivity) hT2 x
      have h1 : (∑ z, ‖(A ^ K * S) x z‖) ^ 2 ≤ C₀ ^ 2 := by
        calc (∑ z, ‖(A ^ K * S) x z‖) ^ 2
            ≤ M ^ a * c x * (∑ z, ‖(A ^ K * S) x z‖) ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) (hcx x)
          _ = M ^ a * (c x * (∑ z, ‖(A ^ K * S) x z‖) ^ 2) := by ring
          _ ≤ M ^ a * (θ ^ K * C₀ ^ 2 * ∑ x, c x) := mul_le_mul_of_nonneg_left h hMa.le
          _ ≤ M ^ a * (θ ^ K * C₀ ^ 2 * (M ^ a * M ^ a)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumc (by positivity))
                hMa.le
          _ = C₀ ^ 2 * (θ ^ K * (M ^ a * M ^ a * M ^ a)) := by ring
          _ ≤ C₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hθK hC2.le
          _ = C₀ ^ 2 := mul_one _
      exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h1
    have hsplit : ∑ z, ‖S x z‖ ≤ 2⁻¹ * K + C₀ := by
      calc ∑ z, ‖S x z‖ ≤ ∑ z, (2⁻¹ * (∑ k ∈ Finset.range K, ‖(A ^ k) x z‖) +
            ‖(A ^ K * S) x z‖) := by
            refine Finset.sum_le_sum fun z _ => ?_
            conv_lhs => rw [htel]
            rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
            rw [norm_mul]
            have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
            rw [this]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
        _ = 2⁻¹ * (∑ k ∈ Finset.range K, ∑ z, ‖(A ^ k) x z‖) + ∑ z, ‖(A ^ K * S) x z‖ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 2⁻¹ * (∑ _k ∈ Finset.range K, (1 : ℝ)) + C₀ := by
            refine add_le_add (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ => inverse_row_pow hArow k x) (by norm_num)) hrowT
        _ = 2⁻¹ * K + C₀ := by simp
    have hKle : (K : ℝ) < 12 * a * C₀ ^ 2 * Real.log M + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have e : (C₀ + 1 + 6 * a * C₀ ^ 2) * (1 + Real.log M) = C₀ + 1 + 6 * a * C₀ ^ 2 +
        (C₀ + 1) * Real.log M + 6 * a * C₀ ^ 2 * Real.log M := by ring
    have h1 : 0 ≤ (C₀ + 1) * Real.log M := by positivity
    have h2 : 0 ≤ 6 * a * C₀ ^ 2 := by positivity
    rw [e]
    linarith
  · intro f
    set F := ∑ x, c x * ‖f x‖ ^ 4 with hF
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (by positivity)
    -- the fourth root `η` of `θ`
    set η := Real.sqrt (Real.sqrt θ) with hη
    have hη0 : 0 < η := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hη4 : η ^ 4 = θ := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hη, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hθ0]
    have hη1 : η < 1 := by
      by_contra h
      push Not at h
      have := one_le_pow₀ h (n := 4)
      linarith
    have h1η : 1 / (16 * C₀ ^ 2) ≤ 1 - η := by
      have e1 : (1 - η) * (1 + η + η ^ 2 + η ^ 3) = 1 / (4 * C₀ ^ 2) := by
        have : (1 - η) * (1 + η + η ^ 2 + η ^ 3) = 1 - η ^ 4 := by ring
        rw [this, hη4, hθ]
        ring
      have h4 : 1 + η + η ^ 2 + η ^ 3 ≤ 4 := by
        have : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1.le
        have : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le hη1.le
        linarith
      have h5 : 1 / (4 * C₀ ^ 2) ≤ (1 - η) * 4 := by
        rw [← e1]
        exact mul_le_mul_of_nonneg_left h4 (by linarith)
      have e2 : 1 / (16 * C₀ ^ 2) = 1 / (4 * C₀ ^ 2) / 4 := by
        field_simp
        ring
      rw [e2]
      linarith
    set G := ∑ k ∈ Finset.range K, η ^ k with hG
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => pow_nonneg hη0.le k
    have hGle : G ≤ 16 * C₀ ^ 2 := by
      have h1 : G * (1 - η) ≤ 1 := by
        rw [hG, geom_sum_mul_neg]
        linarith [pow_nonneg hη0.le K]
      have h2 : G * (1 / (16 * C₀ ^ 2)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h1η hG0).trans h1
      have h16 : 0 < 16 * C₀ ^ 2 := by positivity
      rw [mul_one_div, div_le_one h16] at h2
      exact h2
    -- the `L⁴(c)` bounds of the terms
    have hk4 : ∀ k, ∑ x, c x * ‖((A ^ k) *ᵥ f) x‖ ^ 4 ≤ 32 * θ ^ k * F := fun k =>
      inverse_weak4 (fun x => (hc x).le) (A ^ k) (inverse_L2_pow hθ0 hA2 k)
        (inverse_row_pow hArow k) f
    have htail4 : ∑ x, c x * ‖((A ^ K * S) *ᵥ f) x‖ ^ 4 ≤ C₀ ^ 4 * F := by
      have h := inverse_L4_of_L2 hc (fun x => (hcM x).1) (A ^ K * S) hT2 f
      have hY0 : 0 ≤ ∑ x, c x * ‖((A ^ K * S) *ᵥ f) x‖ ^ 4 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (by positivity)
      calc ∑ x, c x * ‖((A ^ K * S) *ᵥ f) x‖ ^ 4
          = M ^ a * (M ^ (-a) * ∑ x, c x * ‖((A ^ K * S) *ᵥ f) x‖ ^ 4) := by
            rw [← mul_assoc, mul_comm (M ^ a), hMneg, one_mul]
        _ ≤ M ^ a * ((θ ^ K * C₀ ^ 2) ^ 2 * ((∑ x, c x) * F)) :=
            mul_le_mul_of_nonneg_left h hMa.le
        _ ≤ M ^ a * ((θ ^ K * C₀ ^ 2) ^ 2 * ((M ^ a * M ^ a) * F)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsumc hF0) (sq_nonneg _)) hMa.le
        _ = C₀ ^ 4 * F * θ ^ K * (θ ^ K * (M ^ a * M ^ a * M ^ a)) := by ring
        _ ≤ C₀ ^ 4 * F * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hθK1 (by positivity)) hθK
              (by positivity) (by positivity)
        _ = C₀ ^ 4 * F := by ring
    -- the pointwise splitting of `𝒮f`
    set X : Site l → ℝ := fun x => ∑ k ∈ Finset.range K, 2⁻¹ * ‖((A ^ k) *ᵥ f) x‖ with hX
    set Y : Site l → ℝ := fun x => ‖((A ^ K * S) *ᵥ f) x‖ with hY
    have hX0 : ∀ x, 0 ≤ X x := fun x => Finset.sum_nonneg fun k _ => by positivity
    have hY0 : ∀ x, 0 ≤ Y x := fun x => norm_nonneg _
    have hpt : ∀ x, ‖(S *ᵥ f) x‖ ≤ X x + Y x := fun x => by
      have e : (S *ᵥ f) x = 2⁻¹ * (∑ k ∈ Finset.range K, ((A ^ k) *ᵥ f) x) +
          ((A ^ K * S) *ᵥ f) x := by
        conv_lhs => rw [htel]
        rw [add_mulVec, smul_mulVec, sum_mulVec, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul]
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_mul]
      have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
      rw [this]
      change 2⁻¹ * ‖∑ k ∈ Finset.range K, ((A ^ k) *ᵥ f) x‖ ≤
        ∑ k ∈ Finset.range K, 2⁻¹ * ‖((A ^ k) *ᵥ f) x‖
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    have hXb : ∑ x, c x * X x ^ 4 ≤ 2 * G ^ 4 * F := by
      calc ∑ x, c x * X x ^ 4 ≤ ∑ x, c x * (G ^ 3 * ∑ k ∈ Finset.range K,
            (2⁻¹ * ‖((A ^ k) *ᵥ f) x‖) ^ 4 / (η ^ k) ^ 3) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (inverse_jensen4 _ _ _ (fun k => by positivity) fun k => pow_pos hη0 k) (hc x).le
        _ = ∑ k ∈ Finset.range K, ∑ x, G ^ 3 * (1 / (16 * (η ^ k) ^ 3)) *
            (c x * ‖((A ^ k) *ᵥ f) x‖ ^ 4) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have := pow_pos hη0 k
            rw [mul_pow, div_eq_mul_inv]
            field_simp
            ring
        _ = ∑ k ∈ Finset.range K, G ^ 3 * (1 / (16 * (η ^ k) ^ 3)) *
            ∑ x, c x * ‖((A ^ k) *ᵥ f) x‖ ^ 4 :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ k ∈ Finset.range K, G ^ 3 * (1 / (16 * (η ^ k) ^ 3)) * (32 * θ ^ k * F) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hk4 k) (mul_nonneg (pow_nonneg hG0 3)
                (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos (pow_pos hη0 k) 3))).le)
        _ = ∑ k ∈ Finset.range K, 2 * G ^ 3 * F * η ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have e : θ ^ k = (η ^ k) ^ 4 := by
              rw [← hη4, ← pow_mul, ← pow_mul, mul_comm]
            have := pow_pos hη0 k
            rw [e]
            field_simp
            ring
        _ = 2 * G ^ 4 * F := by
            rw [← Finset.mul_sum, ← hG]
            ring
    calc ∑ x, c x * ‖(S *ᵥ f) x‖ ^ 4 ≤ ∑ x, c x * (8 * (X x ^ 4 + Y x ^ 4)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hc x).le
          exact (pow_le_pow_left₀ (norm_nonneg _) (hpt x) 4).trans (inverse_add_pow_four _ _)
      _ = 8 * ((∑ x, c x * X x ^ 4) + ∑ x, c x * Y x ^ 4) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ 8 * (2 * G ^ 4 * F + C₀ ^ 4 * F) := by
          have : ∑ x, c x * Y x ^ 4 ≤ C₀ ^ 4 * F := htail4
          linarith
      _ ≤ 8 * (2 * (16 * C₀ ^ 2) ^ 4 + C₀ ^ 4) * F := by
          have : G ^ 4 ≤ (16 * C₀ ^ 2) ^ 4 := pow_le_pow_left₀ hG0 hGle 4
          nlinarith

/-! ### The Schur test on `L^p(c)` -/

/-- `c^{1−p/2}tᵖ = c(t/√c)ᵖ`. -/
private theorem inverse_rpow_conv {x t p : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    x ^ (1 - p / 2) * t ^ p = x * (t / Real.sqrt x) ^ p := by
  rw [Real.div_rpow ht (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
    Real.rpow_sub hx, Real.rpow_one]
  have : 0 < x ^ (1 / 2 * p) := Real.rpow_pos_of_pos hx _
  rw [show p / 2 = 1 / 2 * p by ring]
  field_simp

/-- The Schur test with weight `√c`: if `∑_y k_xy√c_y ≤ α√c_x` and `∑_x k_xy√c_x ≤ α√c_y`, and
`|g_x| ≤ ∑_y k_xy|f_y|`, then `‖g‖ᵖ_{p,c} ≤ αᵖ‖f‖ᵖ_{p,c}` for `1 ≤ p < ∞`. -/
private theorem inverse_schur {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {k : Site l → Site l → ℝ} (hk : ∀ x y, 0 ≤ k x y) {α : ℝ} (hα : 0 ≤ α)
    (hrow : ∀ x, ∑ y, k x y * Real.sqrt (c y) ≤ α * Real.sqrt (c x))
    (hcol : ∀ y, ∑ x, k x y * Real.sqrt (c x) ≤ α * Real.sqrt (c y))
    {p : ℝ} (hp : 1 ≤ p) (f g : Site l → ℂ) (hg : ∀ x, ‖g x‖ ≤ ∑ y, k x y * ‖f y‖) :
    ∑ x, c x ^ (1 - p / 2) * ‖g x‖ ^ p ≤ α ^ p * ∑ y, c y ^ (1 - p / 2) * ‖f y‖ ^ p := by
  have hsq : ∀ a, 0 < Real.sqrt (c a) := fun a => Real.sqrt_pos.mpr (hc a)
  set F : Site l → ℝ := fun y => ‖f y‖ / Real.sqrt (c y) with hF
  set ω : Site l → Site l → ℝ := fun x y => k x y * Real.sqrt (c y) / Real.sqrt (c x) with hω
  have hF0 : ∀ y, 0 ≤ F y := fun y => div_nonneg (norm_nonneg _) (hsq y).le
  have hω0 : ∀ x y, 0 ≤ ω x y := fun x y => div_nonneg (mul_nonneg (hk x y) (hsq y).le) (hsq x).le
  have hGx : ∀ x, ‖g x‖ / Real.sqrt (c x) ≤ ∑ y, ω x y * F y := fun x => by
    have e : ∑ y, ω x y * F y = (∑ y, k x y * ‖f y‖) / Real.sqrt (c x) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := (hsq x).ne'
      have := (hsq y).ne'
      simp only [hω, hF]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hg x) (hsq x).le
  have hωrow : ∀ x, ∑ y, ω x y ≤ α := fun x => by
    have e : ∑ y, ω x y = (∑ y, k x y * Real.sqrt (c y)) / Real.sqrt (c x) := by
      rw [Finset.sum_div]
    rw [e, div_le_iff₀ (hsq x)]
    exact hrow x
  have hp0 : 0 ≤ p := by linarith
  have hjensen : ∀ x, (∑ y, ω x y * F y) ^ p ≤ α ^ (p - 1) * ∑ y, ω x y * F y ^ p := fun x => by
    have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp (ω x) F (hω0 x) hF0
    have hS0 : 0 ≤ ∑ y, ω x y * F y := Finset.sum_nonneg fun y _ => mul_nonneg (hω0 x y) (hF0 y)
    have hW0 : 0 ≤ ∑ y, ω x y := Finset.sum_nonneg fun y _ => hω0 x y
    have hV0 : 0 ≤ ∑ y, ω x y * F y ^ p :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hω0 x y) (Real.rpow_nonneg (hF0 y) _)
    have h1 := Real.rpow_le_rpow hS0 h hp0
    rw [Real.mul_rpow (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg hV0 _), ← Real.rpow_mul hW0,
      ← Real.rpow_mul hV0, inv_mul_cancel₀ (by linarith), Real.rpow_one,
      show (1 - p⁻¹) * p = p - 1 by field_simp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hW0 (hωrow x) (by linarith)) hV0)
  have hcolω : ∀ y, ∑ x, c x * ω x y ≤ α * c y := fun y => by
    have e : ∀ x, c x * ω x y = k x y * Real.sqrt (c x) * Real.sqrt (c y) := fun x => by
      calc c x * ω x y = (c x / Real.sqrt (c x)) * (k x y * Real.sqrt (c y)) := by
            simp only [hω]
            ring
        _ = Real.sqrt (c x) * (k x y * Real.sqrt (c y)) := by rw [Real.div_sqrt]
        _ = k x y * Real.sqrt (c x) * Real.sqrt (c y) := by ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_mul]
    calc (∑ x, k x y * Real.sqrt (c x)) * Real.sqrt (c y)
        ≤ α * Real.sqrt (c y) * Real.sqrt (c y) :=
          mul_le_mul_of_nonneg_right (hcol y) (hsq y).le
      _ = α * c y := by rw [mul_assoc, Real.mul_self_sqrt (hc y).le]
  calc ∑ x, c x ^ (1 - p / 2) * ‖g x‖ ^ p
      = ∑ x, c x * (‖g x‖ / Real.sqrt (c x)) ^ p :=
        Finset.sum_congr rfl fun x _ => inverse_rpow_conv (hc x) (norm_nonneg _)
    _ ≤ ∑ x, c x * (α ^ (p - 1) * ∑ y, ω x y * F y ^ p) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hc x).le
        exact (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (hsq x).le) (hGx x) hp0).trans
          (hjensen x)
    _ = α ^ (p - 1) * ∑ y, (∑ x, c x * ω x y) * F y ^ p := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ α ^ (p - 1) * ∑ y, α * c y * F y ^ p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
          (Real.rpow_nonneg hα _)
        exact mul_le_mul_of_nonneg_right (hcolω y) (Real.rpow_nonneg (hF0 y) _)
    _ = α ^ p * ∑ y, c y ^ (1 - p / 2) * ‖f y‖ ^ p := by
        have e : α ^ p = α ^ (p - 1) * α := by
          rw [← Real.rpow_add_one' hα (by linarith), sub_add_cancel]
        rw [e, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [inverse_rpow_conv (hc y) (norm_nonneg _)]
        simp only [hF]
        ring

/-! ### The bounds (8.1)–(8.2) -/

/-- (8.1) and (8.2) at a positive root with
`‖(I − 𝒬)⁻¹‖_{L²(c)} ≤ C₀` and no gap: `E|u_x|² ≲ ε`, the directional bound `C₀/√N`,
`‖𝒮‖_{∞→∞} ≲ l`, `‖𝒮‖_{4→4} ≲ 1`, `∫|𝓗_xz|²dc_z ≲ J`, `‖W𝓑W⁻¹‖_{p,c} ≲ A√ε` and
`‖v‖_∞ ≲ l√ε`, `ε = J₀/N`, `l = 1 + log M`. -/
theorem warm_inverse (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E M : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m →
      1 < M → IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      InvBound d C₀ → PolySize d M a →
      (∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ C * (d.J 0 / d.m)) ∧
      (∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
        ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m) ∧
      (∀ x, ∑ z, ‖d.S x z‖ ≤ C * (1 + Real.log M)) ∧
      (∀ f : Site l → ℂ, ∑ x, d.mass x * ‖(d.S *ᵥ f) x‖ ^ 4 ≤ C * ∑ x, d.mass x * ‖f x‖ ^ 4) ∧
      (∀ x, ∑ z, d.mass z * ‖d.Hk x z‖ ^ 2 ≤ C * d.J 0) ∧
      (∀ x, ‖d.v x‖ ≤ C * (1 + Real.log M) * Real.sqrt (d.J 0 / d.m)) ∧
      ∀ (w : Site l → ℝ) (A p : ℝ), (∀ x, 0 < w x) → 1 ≤ A → 1 ≤ p →
        (∀ x, ∑ y, ‖(w y / w x : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
        (∀ x, ∑ y, ‖(w x / w y : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
        ∀ f : Site l → ℂ, wNorm p d.mass (fun x => (w x : ℂ) * (d.B *ᵥ fun y => f y / w y) x) ≤
          C * A * Real.sqrt (d.J 0 / d.m) * wNorm p d.mass f :=
  by
  have hC0p : 0 < C₀ := by linarith
  have hC2 : 1 ≤ C₀ ^ 2 := by nlinarith
  have h6a : 0 ≤ 6 * a * C₀ ^ 2 := by positivity
  refine ⟨C₀ ^ 2 + 8 * (2 * (16 * C₀ ^ 2) ^ 4 + C₀ ^ 4) + 4 * C₀ ^ 4 +
    2 * C₀ ^ 2 * (C₀ + 1 + 6 * a * C₀ ^ 2), by positivity, ?_⟩
  intro l _ H E M d hH hHr hβ hm hM hν hG hinv hsize
  set C3 := C₀ + 1 + 6 * a * C₀ ^ 2 with hC3
  set C4 := 8 * (2 * (16 * C₀ ^ 2) ^ 4 + C₀ ^ 4) with hC4
  set C := C₀ ^ 2 + C4 + 4 * C₀ ^ 4 + 2 * C₀ ^ 2 * C3 with hC
  have hC3p : 1 ≤ C3 := by linarith
  have hC4p : 0 ≤ C4 := by positivity
  have hC04 : 0 ≤ 4 * C₀ ^ 4 := by positivity
  have h2C3 : 2 * C₀ ^ 2 ≤ 2 * C₀ ^ 2 * C3 := by nlinarith
  have hCC3 : C3 ≤ 2 * C₀ ^ 2 * C3 := by nlinarith
  have hK1 : C₀ ^ 2 ≤ C := by linarith
  have hK3 : C3 ≤ C := by linarith
  have hK4 : C4 ≤ C := by linarith
  have hK5 : 4 * C₀ ^ 4 ≤ C := by linarith
  have hK6 : 2 * C₀ ^ 2 * C3 ≤ C := by linarith
  have hK7 : 2 * C₀ ^ 2 ≤ C := by linarith
  obtain ⟨hmass, hCsym, hCrow, -, hQsym⟩ := inverse_ward hH hHr d hm hβ hν hG
  obtain ⟨hrow1, hrev, hJ, hJ0⟩ := inverse_markov hH hHr d hm hβ hν hG
  obtain ⟨hdet, hS⟩ := hinv
  obtain ⟨hcard, hcM, -, -⟩ := hsize
  obtain ⟨hsup, hL4⟩ := inverse_S_bounds hmass hrow1 hrev hdet hC₀ ha hM hS hcard hcM
  have hε : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm.le
  have hlog : 0 < Real.log M := Real.log_pos hM
  -- algebra of `𝒮 = (I − 𝒬)⁻¹`
  have hSQ1 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hSQ2 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
  have hQS : d.Qd * d.S = d.S - 1 := by
    have h := hSQ2
    rw [sub_mul, one_mul] at h
    calc d.Qd * d.S = d.S - (d.S - d.Qd * d.S) := by abel
      _ = d.S - 1 := by rw [h]
  have hSQ : d.S * d.Qd = d.S - 1 := by
    have h := hSQ1
    rw [mul_sub, mul_one] at h
    calc d.S * d.Qd = d.S - (d.S - d.S * d.Qd) := by abel
      _ = d.S - 1 := by rw [h]
  -- `diag(c)𝒮` is symmetric
  set Dc : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.mass a : ℝ) : ℂ) with hDc
  have hT : (1 - d.Qd)ᵀ * Dc = Dc * (1 - d.Qd) := by
    ext x z
    rw [mul_diagonal, diagonal_mul, transpose_apply, Matrix.sub_apply, Matrix.sub_apply]
    by_cases h : x = z
    · subst h
      ring
    · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
      linear_combination hQsym x z
  have hDS : d.Sᵀ * Dc = Dc * d.S := by
    calc d.Sᵀ * Dc = d.Sᵀ * Dc * ((1 - d.Qd) * d.S) := by rw [hSQ2, Matrix.mul_one]
      _ = d.Sᵀ * (Dc * (1 - d.Qd)) * d.S := by simp only [Matrix.mul_assoc]
      _ = d.Sᵀ * ((1 - d.Qd)ᵀ * Dc) * d.S := by rw [hT]
      _ = ((1 - d.Qd) * d.S)ᵀ * Dc * d.S := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = Dc * d.S := by rw [hSQ2, transpose_one, Matrix.one_mul]
  have hSsym : ∀ x z, (d.mass x : ℂ) * d.S x z = (d.mass z : ℂ) * d.S z x := fun x z => by
    have h := congrFun (congrFun hDS x) z
    rw [mul_diagonal, diagonal_mul, transpose_apply] at h
    linear_combination -h
  have hS2 : Dc * (d.S * d.S) = (d.S * d.S)ᵀ * Dc := by
    calc Dc * (d.S * d.S) = (Dc * d.S) * d.S := (Matrix.mul_assoc _ _ _).symm
      _ = (d.Sᵀ * Dc) * d.S := by rw [hDS]
      _ = d.Sᵀ * (Dc * d.S) := Matrix.mul_assoc _ _ _
      _ = d.Sᵀ * (d.Sᵀ * Dc) := by rw [hDS]
      _ = (d.S * d.S)ᵀ * Dc := by rw [transpose_mul, Matrix.mul_assoc]
  have hHsym : ∀ x z, d.Hk x z = d.Hk z x := fun x z => by
    have h := congrFun (congrFun hS2 x) z
    rw [mul_diagonal, diagonal_mul, transpose_apply] at h
    have hx : ((d.mass x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass x).ne'
    have hz : ((d.mass z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass z).ne'
    simp only [RespData.Hk]
    rw [div_eq_div_iff hz hx, Matrix.sub_apply, Matrix.sub_apply]
    by_cases hxz : x = z
    · subst hxz
      rfl
    · rw [one_apply_ne hxz, one_apply_ne (Ne.symm hxz)]
      linear_combination h
  -- the row functional of `𝒬`
  have hQx : ∀ x (h : Site l → ℂ),
      ‖(d.Qd *ᵥ h) x‖ ^ 2 ≤ d.J 0 * ∑ b, d.mass b * ‖h b‖ ^ 2 := fun x h => by
    change ‖∑ b, d.Qd x b * h b‖ ^ 2 ≤ _
    exact (inverse_cs hmass (fun b => d.Qd x b) h).trans (mul_le_mul_of_nonneg_right (hJ x)
      (Finset.sum_nonneg fun b _ => mul_nonneg (hmass b).le (sq_nonneg _)))
  -- the noise directions
  set r : Site l → ℂ := fun j => ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) with hr
  have hZ : ∀ (N : Matrix (Site l) (Site l) ℂ) j x, (N *ᵥ d.Zdir j) x = N x j * r j :=
    fun N j x => by
      simp only [mulVec, dotProduct, RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hr]
  have hr2 : ∀ j, ‖r j‖ ^ 2 = 1 / (d.m * d.mass j) := fun j => by
    rw [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (mul_pos hm (hmass j)).le]
  -- (8.1): the moment bound
  have hc1 : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ C * (d.J 0 / d.m) := fun x => by
    have e : ∀ j, ‖d.u j x‖ ^ 2 = ‖(d.Qd * d.S) x j‖ ^ 2 / d.mass j / d.m := fun j => by
      have := (hmass j).ne'
      have := hm.ne'
      simp only [RespData.u, Pi.neg_apply, norm_neg]
      rw [hZ, norm_mul, mul_pow, hr2, hSQ, ← hQS]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_div]
    have h1 : ∑ j, ‖(d.Qd * d.S) x j‖ ^ 2 / d.mass j ≤ C₀ ^ 2 * d.J 0 := by
      refine inverse_dual hmass (fun j => (d.Qd * d.S) x j) (by positivity) fun g => ?_
      have e1 : ∑ j, (d.Qd * d.S) x j * g j = (d.Qd *ᵥ (d.S *ᵥ g)) x := by
        rw [mulVec_mulVec]
        rfl
      rw [e1]
      calc _ ≤ d.J 0 * ∑ b, d.mass b * ‖(d.S *ᵥ g) b‖ ^ 2 := hQx x _
        _ ≤ d.J 0 * (C₀ ^ 2 * ∑ b, d.mass b * ‖g b‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hS g) hJ0
        _ = C₀ ^ 2 * d.J 0 * ∑ b, d.mass b * ‖g b‖ ^ 2 := by ring
    calc (∑ j, ‖(d.Qd * d.S) x j‖ ^ 2 / d.mass j) / d.m ≤ C₀ ^ 2 * d.J 0 / d.m :=
          div_le_div_of_nonneg_right h1 hm.le
      _ = C₀ ^ 2 * (d.J 0 / d.m) := by ring
      _ ≤ C * (d.J 0 / d.m) := mul_le_mul_of_nonneg_right hK1 hε
  -- (8.1): the directional bound
  have hc2 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m := by
    intro θ hθ
    set F : Site l → ℂ := fun j => (θ j : ℂ) * r j with hF
    have e1 : ∀ x, ∑ j, (θ j : ℂ) * d.ξ j x = (d.S *ᵥ F) x := fun x => by
      simp only [RespData.ξ, hZ]
      simp only [mulVec, dotProduct, hF]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, d.mass j * ‖F j‖ ^ 2 = 1 / d.m := by
      have e3 : ∀ j, d.mass j * ‖F j‖ ^ 2 = θ j ^ 2 / d.m := fun j => by
        have := (hmass j).ne'
        have := hm.ne'
        simp only [hF]
        rw [norm_mul, mul_pow, hr2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        field_simp
      rw [Finset.sum_congr rfl fun j _ => e3 j, ← Finset.sum_div, hθ]
    simp only [e1]
    calc _ ≤ C₀ ^ 2 * ∑ j, d.mass j * ‖F j‖ ^ 2 := hS F
      _ = C₀ ^ 2 / d.m := by rw [e2]; ring
  -- the kernel `𝓗` (8.2)
  have hSS : d.S * d.S - 1 = d.Qd * (d.S * d.S + d.S) := by
    rw [mul_add, ← Matrix.mul_assoc, hQS, sub_mul, Matrix.one_mul]
    abel
  have hc5 : ∀ x, ∑ z, d.mass z * ‖d.Hk x z‖ ^ 2 ≤ 4 * C₀ ^ 4 * d.J 0 := fun x => by
    have e : ∀ z, d.mass z * ‖d.Hk x z‖ ^ 2 = ‖(d.S * d.S - 1) x z‖ ^ 2 / d.mass z := fun z => by
      have := (hmass z).ne'
      simp only [RespData.Hk]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hmass z)]
      field_simp
    rw [Finset.sum_congr rfl fun z _ => e z]
    refine inverse_dual hmass (fun z => (d.S * d.S - 1) x z) (by positivity) fun g => ?_
    have e1 : ∑ z, (d.S * d.S - 1) x z * g z =
        (d.Qd *ᵥ (d.S *ᵥ (d.S *ᵥ g) + d.S *ᵥ g)) x := by
      rw [show ∑ z, (d.S * d.S - 1) x z * g z = ((d.S * d.S - 1) *ᵥ g) x from rfl, hSS,
        ← mulVec_mulVec, add_mulVec, ← mulVec_mulVec]
    rw [e1]
    have hg1 : ∑ b, d.mass b * ‖(d.S *ᵥ g) b‖ ^ 2 ≤ C₀ ^ 4 * ∑ b, d.mass b * ‖g b‖ ^ 2 := by
      have hG0 : 0 ≤ ∑ b, d.mass b * ‖g b‖ ^ 2 :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hmass b).le (sq_nonneg _)
      have : C₀ ^ 2 ≤ C₀ ^ 4 := by nlinarith
      exact (hS g).trans (mul_le_mul_of_nonneg_right this hG0)
    have hg2 : ∑ b, d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g)) b‖ ^ 2 ≤
        C₀ ^ 4 * ∑ b, d.mass b * ‖g b‖ ^ 2 := by
      calc _ ≤ C₀ ^ 2 * ∑ b, d.mass b * ‖(d.S *ᵥ g) b‖ ^ 2 := hS _
        _ ≤ C₀ ^ 2 * (C₀ ^ 2 * ∑ b, d.mass b * ‖g b‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hS g) (sq_nonneg _)
        _ = C₀ ^ 4 * ∑ b, d.mass b * ‖g b‖ ^ 2 := by ring
    have hsum : ∑ b, d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g) + d.S *ᵥ g) b‖ ^ 2 ≤
        4 * C₀ ^ 4 * ∑ b, d.mass b * ‖g b‖ ^ 2 := by
      have hpt : ∀ b, d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g) + d.S *ᵥ g) b‖ ^ 2 ≤
          2 * (d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g)) b‖ ^ 2) + 2 * (d.mass b * ‖(d.S *ᵥ g) b‖ ^ 2) :=
        fun b => by
          have h1 := norm_add_le ((d.S *ᵥ (d.S *ᵥ g)) b) ((d.S *ᵥ g) b)
          rw [Pi.add_apply]
          have h2 : ‖(d.S *ᵥ (d.S *ᵥ g)) b + (d.S *ᵥ g) b‖ ^ 2 ≤
              2 * ‖(d.S *ᵥ (d.S *ᵥ g)) b‖ ^ 2 + 2 * ‖(d.S *ᵥ g) b‖ ^ 2 := by
            nlinarith [norm_nonneg ((d.S *ᵥ (d.S *ᵥ g)) b + (d.S *ᵥ g) b),
              sq_nonneg (‖(d.S *ᵥ (d.S *ᵥ g)) b‖ - ‖(d.S *ᵥ g) b‖)]
          nlinarith [(hmass b).le]
      calc _ ≤ ∑ b, (2 * (d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g)) b‖ ^ 2) +
            2 * (d.mass b * ‖(d.S *ᵥ g) b‖ ^ 2)) := Finset.sum_le_sum fun b _ => hpt b
        _ = 2 * (∑ b, d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g)) b‖ ^ 2) +
            2 * ∑ b, d.mass b * ‖(d.S *ᵥ g) b‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * C₀ ^ 4 * ∑ b, d.mass b * ‖g b‖ ^ 2 := by linarith
    calc _ ≤ d.J 0 * ∑ b, d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g) + d.S *ᵥ g) b‖ ^ 2 := hQx x _
      _ ≤ d.J 0 * (4 * C₀ ^ 4 * ∑ b, d.mass b * ‖g b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hJ0
      _ = 4 * C₀ ^ 4 * d.J 0 * ∑ b, d.mass b * ‖g b‖ ^ 2 := by ring
  -- the drift matrix `𝓑 = C ∘ 𝓗 / 𝔪`
  have hu : ∀ j, d.u j = d.Zdir j - d.ξ j := fun j => by
    simp only [RespData.u, RespData.ξ]
    rw [hSQ, sub_mulVec, one_mulVec, neg_sub]
  have hrr : ∀ j, r j * r j = ((1 / (d.m * d.mass j) : ℝ) : ℂ) := fun j => by
    simp only [hr]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (mul_pos hm (hmass j)).le]
  have hB : ∀ x z, d.B x z = d.C x z * d.Hk x z / (d.m : ℂ) := fun x z => by
    have e1 : d.B x z = d.C x z * ∑ j, (d.ξ j x * d.ξ j z - d.Zdir j x * d.Zdir j z) := by
      simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hu]
      simp only [Pi.sub_apply]
      ring
    have e2 : ∑ j, d.ξ j x * d.ξ j z = (d.S * d.S) x z * ((1 / (d.m * d.mass z) : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := hSsym z j
      have hcz : ((d.mass z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass z).ne'
      have hcj : ((d.mass j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass j).ne'
      have hmc : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      simp only [RespData.ξ, hZ]
      calc d.S x j * r j * (d.S z j * r j) = d.S x j * d.S z j * (r j * r j) := by ring
        _ = d.S x j * d.S j z * ((1 / (d.m * d.mass z) : ℝ) : ℂ) := by
            rw [hrr]
            push_cast
            field_simp
            linear_combination (d.S x j) * h1
    have e3 : ∑ j, d.Zdir j x * d.Zdir j z =
        (1 : Matrix (Site l) (Site l) ℂ) x z * ((1 / (d.m * d.mass z) : ℝ) : ℂ) := by
      by_cases hxz : x = z
      · subst hxz
        rw [one_apply_eq, one_mul, Finset.sum_eq_single x]
        · simp only [RespData.Zdir, ite_true]
          rw [← hrr]
        · intro j _ hj
          simp only [RespData.Zdir, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hj)), zero_mul]
        · intro h
          exact absurd (Finset.mem_univ x) h
      · rw [one_apply_ne hxz, zero_mul]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [RespData.Zdir]
        split_ifs with h1 h2 <;> simp_all
    rw [e1, Finset.sum_sub_distrib, e2, e3, ← sub_mul]
    have hcz : ((d.mass z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass z).ne'
    have hmc : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    simp only [RespData.Hk, Matrix.sub_apply]
    push_cast
    field_simp
  have hBn : ∀ x z, ‖d.B x z‖ = ‖d.C x z‖ * ‖d.Hk x z‖ / d.m := fun x z => by
    rw [hB, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  -- the Schur bound for the conjugated drift matrix
  have hkern : ∀ (w : Site l → ℝ) (A : ℝ), (∀ x, 0 < w x) → 0 ≤ A →
      (∀ x, ∑ y, ‖(w y / w x : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
      (∀ x, ∑ y, ‖(w x / w y : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
      ∀ p : ℝ, 1 ≤ p → ∀ f : Site l → ℂ,
        ∑ x, d.mass x ^ (1 - p / 2) * ‖(w x : ℂ) * (d.B *ᵥ fun y => f y / w y) x‖ ^ p ≤
          (2 * C₀ ^ 2 * A * Real.sqrt (d.J 0 / d.m)) ^ p *
            ∑ y, d.mass y ^ (1 - p / 2) * ‖f y‖ ^ p := by
    intro w A hw hA hw1 hw2 p hp f
    set α := 2 * C₀ ^ 2 * A * Real.sqrt (d.J 0 / d.m) with hα
    have hα0 : 0 ≤ α := by positivity
    set k : Site l → Site l → ℝ := fun x y => w x / w y * (‖d.C x y‖ * ‖d.Hk x y‖ / d.m)
      with hk
    have hk0 : ∀ x y, 0 ≤ k x y := fun x y =>
      mul_nonneg (div_nonneg (hw x).le (hw y).le)
        (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm.le)
    have hsqc : ∀ x, Real.sqrt (d.mass x) ^ 2 = d.mass x := fun x => Real.sq_sqrt (hmass x).le
    have hαsq : ∀ x, (α * Real.sqrt (d.mass x)) ^ 2 =
        4 * C₀ ^ 4 * A ^ 2 * (d.J 0 / d.m) * d.mass x := fun x => by
      rw [mul_pow, hα, mul_pow, Real.sq_sqrt hε, hsqc]
      ring
    -- one Cauchy–Schwarz estimate serves the rows and the columns
    have hcs : ∀ (x : Site l) (a b : Site l → ℝ), ∑ y, a y ^ 2 ≤ A ^ 2 * (d.m * d.mass x) →
        ∑ y, b y ^ 2 ≤ 4 * C₀ ^ 4 * d.J 0 →
        ∑ y, a y * b y / d.m ≤ α * Real.sqrt (d.mass x) := fun x a b ha hb => by
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hα0 (Real.sqrt_nonneg _)) ?_
      rw [hαsq, ← Finset.sum_div, div_pow]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      have h2 : (∑ y, a y ^ 2) * ∑ y, b y ^ 2 ≤ A ^ 2 * (d.m * d.mass x) * (4 * C₀ ^ 4 * d.J 0) :=
        mul_le_mul ha hb (Finset.sum_nonneg fun y _ => sq_nonneg _)
          (mul_nonneg (sq_nonneg A) (mul_pos hm (hmass x)).le)
      rw [div_le_iff₀ (by positivity)]
      have e : 4 * C₀ ^ 4 * A ^ 2 * (d.J 0 / d.m) * d.mass x * d.m ^ 2 =
          A ^ 2 * (d.m * d.mass x) * (4 * C₀ ^ 4 * d.J 0) := by
        field_simp
      rw [e]
      exact h1.trans h2
    have hrow : ∀ x, ∑ y, k x y * Real.sqrt (d.mass y) ≤ α * Real.sqrt (d.mass x) := fun x => by
      have h := hcs x (fun y => w x / w y * ‖d.C x y‖) (fun y => ‖d.Hk x y‖ * Real.sqrt (d.mass y))
        ?_ ?_
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) h
        simp only [hk]
        ring
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hw2 x)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos (hw x) (hw y)), hCsym]
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hc5 x)
        rw [mul_pow, hsqc]
        ring
    have hcol : ∀ y, ∑ x, k x y * Real.sqrt (d.mass x) ≤ α * Real.sqrt (d.mass y) := fun y => by
      have h := hcs y (fun x => w x / w y * ‖d.C x y‖) (fun x => ‖d.Hk y x‖ * Real.sqrt (d.mass x))
        ?_ ?_
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
        simp only [hk]
        rw [hHsym x y]
        ring
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hw1 y)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hw x) (hw y))]
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hc5 y)
        rw [mul_pow, hsqc]
        ring
    refine inverse_schur hmass hk0 hα0 hrow hcol hp f _ fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw x)]
    change w x * ‖∑ y, d.B x y * (f y / w y)‖ ≤ _
    calc w x * ‖∑ y, d.B x y * (f y / w y)‖ ≤ w x * ∑ y, ‖d.B x y‖ * (‖f y‖ / w y) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))) (hw x).le
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw y)]
      _ = ∑ y, k x y * ‖f y‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hBn]
          simp only [hk]
          ring
  -- (8.2): the bound on `v`
  have hc6 : ∀ x, ‖d.v x‖ ≤ C * (1 + Real.log M) * Real.sqrt (d.J 0 / d.m) := fun x => by
    set α := 2 * C₀ ^ 2 * Real.sqrt (d.J 0 / d.m) with hα
    have hα0 : 0 ≤ α := by positivity
    have hBl2 : ∀ f : Site l → ℂ, ∑ z, ‖(d.B *ᵥ f) z‖ ^ 2 ≤ α ^ 2 * ∑ z, ‖f z‖ ^ 2 := by
      intro f
      have hw1 : ∀ x, ∑ y, ‖((1 : ℝ) / 1 : ℝ) * d.C y x‖ ^ 2 ≤ 1 ^ 2 * (d.m * d.mass x) :=
        fun x => by
          simp only [div_one, Complex.ofReal_one, one_mul, one_pow]
          rw [← hCrow x]
          exact le_of_eq (Finset.sum_congr rfl fun y _ => by rw [hCsym])
      have h := hkern (fun _ => 1) 1 (fun _ => one_pos) zero_le_one hw1 hw1 2 (by norm_num) f
      simp only [Complex.ofReal_one, one_mul, div_one, mul_one,
        show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, Real.rpow_two] at h
      rw [hα]
      convert h using 2
    have hg : ∀ z, ‖d.gd z‖ ≤ α := fun z => by
      have hpos : 0 < d.m * d.mass z := mul_pos hm (hmass z)
      set col : Site l → ℂ := fun y => d.C y z with hcol
      have e : (d.C * d.B * d.C) z z = ∑ y, d.C z y * (d.B *ᵥ col) y := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        rfl
      have hcol2 : ∑ y, ‖col y‖ ^ 2 = d.m * d.mass z := by
        rw [← hCrow z]
        exact Finset.sum_congr rfl fun y _ => by rw [hcol, hCsym]
      have h1 : ‖(d.C * d.B * d.C) z z‖ ^ 2 ≤ (d.m * d.mass z * α) ^ 2 := by
        rw [e]
        calc ‖∑ y, d.C z y * (d.B *ᵥ col) y‖ ^ 2
            ≤ (∑ y, ‖d.C z y‖ * ‖(d.B *ᵥ col) y‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
                (le_of_eq (Finset.sum_congr rfl fun y _ => norm_mul _ _))) 2
          _ ≤ (∑ y, ‖d.C z y‖ ^ 2) * ∑ y, ‖(d.B *ᵥ col) y‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ (d.m * d.mass z) * (α ^ 2 * (d.m * d.mass z)) := by
              rw [hCrow z]
              refine mul_le_mul_of_nonneg_left ?_ hpos.le
              rw [← hcol2]
              exact hBl2 col
          _ = (d.m * d.mass z * α) ^ 2 := by ring
      have h2 : ‖(d.C * d.B * d.C) z z‖ ≤ d.m * d.mass z * α :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
      simp only [RespData.gd]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_iff₀ hpos]
      linarith
    calc ‖d.v x‖ = ‖∑ z, d.S x z * d.gd z‖ := rfl
      _ ≤ ∑ z, ‖d.S x z‖ * α := (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _))
      _ = (∑ z, ‖d.S x z‖) * α := (Finset.sum_mul _ _ _).symm
      _ ≤ (C3 * (1 + Real.log M)) * α := mul_le_mul_of_nonneg_right (hsup x) hα0
      _ = (2 * C₀ ^ 2 * C3) * (1 + Real.log M) * Real.sqrt (d.J 0 / d.m) := by
          rw [hα]
          ring
      _ ≤ C * (1 + Real.log M) * Real.sqrt (d.J 0 / d.m) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK6 (by positivity))
            (Real.sqrt_nonneg _)
  refine ⟨hc1, hc2, fun x => (hsup x).trans (mul_le_mul_of_nonneg_right hK3 (by positivity)),
    fun f => (hL4 f).trans (mul_le_mul_of_nonneg_right hK4
      (Finset.sum_nonneg fun x _ => mul_nonneg (hmass x).le (by positivity))),
    fun x => (hc5 x).trans (mul_le_mul_of_nonneg_right hK5 hJ0), hc6, ?_⟩
  -- (8.2): the weighted bound on `𝓑`
  intro w A p hw hA hp hw1 hw2 f
  have h := hkern w A hw (by linarith) hw1 hw2 p hp f
  have hX0 : 0 ≤ ∑ y, d.mass y ^ (1 - p / 2) * ‖f y‖ ^ p :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (hmass y).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hY0 : 0 ≤ ∑ x, d.mass x ^ (1 - p / 2) *
      ‖(w x : ℂ) * (d.B *ᵥ fun y => f y / w y) x‖ ^ p :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (hmass y).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hα0 : 0 ≤ 2 * C₀ ^ 2 * A * Real.sqrt (d.J 0 / d.m) := by positivity
  have hp0 : 0 < p := by linarith
  have h1 := Real.rpow_le_rpow hY0 h (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hα0 _) hX0, ← Real.rpow_mul hα0,
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  unfold wNorm
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX0 _))
  have hJA : 0 ≤ A * Real.sqrt (d.J 0 / d.m) := by positivity
  calc 2 * C₀ ^ 2 * A * Real.sqrt (d.J 0 / d.m) = 2 * C₀ ^ 2 * (A * Real.sqrt (d.J 0 / d.m)) := by
        ring
    _ ≤ C * (A * Real.sqrt (d.J 0 / d.m)) := mul_le_mul_of_nonneg_right hK7 hJA
    _ = C * A * Real.sqrt (d.J 0 / d.m) := by ring

end Anderson2D.Warm
