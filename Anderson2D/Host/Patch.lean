module

public import Anderson2D.Host.Compare
public import Anderson2D.Host.Cover
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The patched field and the host root

The patched field built from the primary roots of the tiles, its defect, the localization of
`Q̂` and the contraction near it, and the existence of the positive root on the host
(Section 17.2).
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Host

/-- The patched field `ν̂`: on each tile `a`, the primary root of `a` read through the map of
the host into the primary square of `a` (Section 17.2). -/
def patchField (L k n : ℕ) (νp : Fin k × Fin k → Site n → ℂ) (x : Site L) : ℂ :=
  if h : tileOf L k x.1 < k ∧ tileOf L k x.2 < k then
    νp (⟨tileOf L k x.1, h.1⟩, ⟨tileOf L k x.2, h.2⟩)
      (primEmb L k n (tileOf L k x.1, tileOf L k x.2) x)
  else 0

/-- The hypotheses of Section 17.2 on the host and the primary squares of side `6N_tile` at
scale `Z`, with primary positive roots within `δ ≤ 1/16` of a scalar `w`, `Im w = 1`. -/
structure PatchHyp (L k n : ℕ) [NeZero L] [NeZero n] (Z β δ : ℝ) (w : ℂ)
    (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
    (νp : Fin k × Fin k → Site n → ℂ) : Prop where
  /-- `Z ≥ 3`, `β > 0` and `β⁻¹ ≤ Z`. -/
  scale : 3 ≤ Z ∧ 0 < β ∧ β⁻¹ ≤ Z
  /-- `Im w = 1` and `0 ≤ δ ≤ 1/16`. -/
  scalar : w.im = 1 ∧ 0 ≤ δ ∧ δ ≤ 1 / 16
  /-- At least four tiles per axis, primary side `6N_tile`, and `10 Z^{40} + 11 ≤ N_tile`. -/
  cover : 4 ≤ k ∧ n = 6 * tileLen L k ∧ 10 * Z ^ 40 + 11 ≤ (tileLen L k : ℝ)
  /-- The host matrix is real symmetric with range and absolute row sums at most `Z`. -/
  host : RealSym H ∧ RangeLe H Z ∧ RowSumLe H Z
  /-- The primary matrices are real symmetric with range and absolute row sums at most `Z`. -/
  prim : ∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) Z ∧ RowSumLe (Hp a) Z
  /-- Each primary matrix agrees with the host matrix on its window. -/
  agree : ∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
    Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) = H x z
  /-- Each primary square carries a positive root within `δ` of `w` with `‖Q‖ ≤ δ`. -/
  root : ∀ a, IsPositiveRoot (Hp a) 0 β (νp a) ∧ (∀ x, ‖νp a x - w‖ ≤ δ) ∧
    AnalyticGap (analyticQ (green (Hp a) β (νp a)) β) δ

/-! ### The torus distance -/

section Dist

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma patch_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma patch_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private lemma patch_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [patch_cyclicDist_eq, patch_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private lemma patch_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [patch_cyclicDist_eq, patch_cyclicDist_eq, patch_cyclicDist_eq]
  have h := patch_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The torus distance is symmetric. -/
private lemma patch_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, patch_cyclicDist_comm x.1, patch_cyclicDist_comm x.2]

omit [NeZero l] in
/-- The torus distance of a site to itself vanishes. -/
private lemma patch_torusDist_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The triangle inequality for the torus distance. -/
private lemma patch_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := patch_cyclicDist_triangle x.1 y.1 z.1
  have h2 := patch_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

end Dist


/-! ### Sums of decaying weights -/

section Sums

variable {l : ℕ} [NeZero l]

/-- A nonnegative function of the cyclic distance to `a`, summed over the cycle, is at most twice
its sum over `0, …, l − 1`. -/
private lemma patch_sum_cyclic {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (a : ZMod l) :
    ∑ b : ZMod l, f (cyclicDist a b) ≤ 2 * ∑ n ∈ Finset.range l, f n := by
  have hval : ∑ c : ZMod l, f c.val = ∑ n ∈ Finset.range l, f n := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
    subst hm
    exact Fin.sum_univ_eq_sum_range f (m + 1)
  have h1 : ∀ b, f (cyclicDist a b) ≤ f (a - b).val + f (b - a).val := by
    intro b
    rw [cyclicDist]
    rcases min_choice (a - b).val (b - a).val with h | h <;> rw [h] <;>
      linarith [hf (a - b).val, hf (b - a).val]
  have h2 : ∑ b : ZMod l, f (a - b).val = ∑ c : ZMod l, f c.val :=
    Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)
  have h3 : ∑ b : ZMod l, f (b - a).val = ∑ c : ZMod l, f c.val :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  calc ∑ b, f (cyclicDist a b) ≤ ∑ b, (f (a - b).val + f (b - a).val) :=
        Finset.sum_le_sum fun b _ => h1 b
    _ = _ := by rw [Finset.sum_add_distrib, h2, h3, hval]; ring

/-- For `s > 0`: `s/(1 + s) ≤ 1 − e^{−s}`. -/
private lemma patch_one_sub_exp {s : ℝ} (hs : 0 < s) :
    s / (1 + s) ≤ 1 - Real.exp (-s) := by
  have h1 : Real.exp (-s) * (1 + s) ≤ 1 := by
    have h2 := Real.add_one_le_exp s
    have h3 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-s)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `∑_{k < n} e^{−sk} ≤ (1 + s)/s` for `s > 0`. -/
private lemma patch_geom0 {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (-s * k) ≤ (1 + s) / s := by
  have hr0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hr1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hk : ∀ k : ℕ, Real.exp (-s * k) = Real.exp (-s) ^ k := fun k => by
    rw [mul_comm, Real.exp_natCast_mul]
  simp_rw [hk]
  have hsum := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range n)
    (fun i _ => pow_nonneg hr0 i)
  rw [tsum_geometric_of_lt_one hr0 hr1] at hsum
  refine hsum.trans ?_
  rw [← inv_div]
  exact inv_anti₀ (by positivity) (patch_one_sub_exp hs)

/-- `∑_{k < n} k e^{−sk} ≤ ((1 + s)/s)²` for `s > 0`. -/
private lemma patch_geom1 {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * Real.exp (-s * k) ≤ ((1 + s) / s) ^ 2 := by
  set r := Real.exp (-s) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hk : ∀ k : ℕ, (k : ℝ) * Real.exp (-s * k) = (k : ℝ) ^ 1 * r ^ k := fun k => by
    rw [pow_one, mul_comm (-s), Real.exp_natCast_mul]
  simp_rw [hk]
  have hsum := (summable_pow_mul_geometric_of_norm_lt_one 1 hrn).sum_le_tsum (Finset.range n)
    (fun i _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg i) 1) (pow_nonneg hr0 i))
  have ht : ∑' k : ℕ, (k : ℝ) ^ 1 * r ^ k = r / (1 - r) ^ 2 := by
    simp_rw [pow_one]
    exact tsum_coe_mul_geometric_of_norm_lt_one hrn
  rw [ht] at hsum
  refine hsum.trans ?_
  have h1 : (1 - r)⁻¹ ≤ (1 + s) / s := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (patch_one_sub_exp hs)
  have hpos : 0 < 1 - r := sub_pos.2 hr1
  have h2 : r / (1 - r) ^ 2 ≤ ((1 - r)⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right hr1.le (by positivity)
  exact h2.trans (pow_le_pow_left₀ (by positivity) h1 2)

/-- A product of nonnegative functions of the two cyclic distances to `a`, summed over the torus,
factorizes into the two cyclic sums. -/
private lemma patch_sum_site {g₁ g₂ : ℕ → ℝ} (h₁ : ∀ n, 0 ≤ g₁ n) (h₂ : ∀ n, 0 ≤ g₂ n)
    (a : Site l) :
    ∑ b : Site l, g₁ (cyclicDist a.1 b.1) * g₂ (cyclicDist a.2 b.2) ≤
      (2 * ∑ n ∈ Finset.range l, g₁ n) * (2 * ∑ n ∈ Finset.range l, g₂ n) := by
  rw [Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul (patch_sum_cyclic h₁ a.1) (patch_sum_cyclic h₂ a.2)
    (Finset.sum_nonneg fun _ _ => h₂ _)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => h₁ _))

/-- `∑_b e^{−θ d(a, b)} ≤ (2(1 + θ/2)/(θ/2))²` for `θ > 0`. -/
private lemma patch_sum_exp {θ : ℝ} (hθ : 0 < θ) (a : Site l) :
    ∑ b : Site l, Real.exp (-θ * (torusDist a b : ℝ)) ≤
      (2 * ((1 + θ / 2) / (θ / 2))) ^ 2 := by
  have hs : 0 < θ / 2 := by positivity
  have hpt : ∀ b : Site l, Real.exp (-θ * (torusDist a b : ℝ)) ≤
      Real.exp (-(θ / 2) * (cyclicDist a.1 b.1 : ℕ)) *
        Real.exp (-(θ / 2) * (cyclicDist a.2 b.2 : ℕ)) := by
    intro b
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : (cyclicDist a.1 b.1 : ℝ) ≤ torusDist a b := by
      exact_mod_cast (le_max_left _ _ : cyclicDist a.1 b.1 ≤ torusDist a b)
    have h2 : (cyclicDist a.2 b.2 : ℝ) ≤ torusDist a b := by
      exact_mod_cast (le_max_right _ _ : cyclicDist a.2 b.2 ≤ torusDist a b)
    nlinarith [mul_le_mul_of_nonneg_left h1 hθ.le, mul_le_mul_of_nonneg_left h2 hθ.le]
  have hg := patch_geom0 hs l
  calc _ ≤ ∑ b : Site l, Real.exp (-(θ / 2) * (cyclicDist a.1 b.1 : ℕ)) *
        Real.exp (-(θ / 2) * (cyclicDist a.2 b.2 : ℕ)) := Finset.sum_le_sum fun b _ => hpt b
    _ ≤ _ := patch_sum_site (g₁ := fun n : ℕ => Real.exp (-(θ / 2) * n))
        (g₂ := fun n : ℕ => Real.exp (-(θ / 2) * n)) (fun _ => (Real.exp_pos _).le)
        (fun _ => (Real.exp_pos _).le) a
    _ ≤ _ := by
        rw [sq]
        have h0 : 0 ≤ ∑ n ∈ Finset.range l, Real.exp (-(θ / 2) * n) :=
          Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

/-- `∑_b d(a, b) e^{−θ d(a, b)} ≤ 2 · 2((1 + θ/2)/(θ/2))² · 2(1 + θ/2)/(θ/2)` for `θ > 0`. -/
private lemma patch_sum_dist_exp {θ : ℝ} (hθ : 0 < θ) (a : Site l) :
    ∑ b : Site l, (torusDist a b : ℝ) * Real.exp (-θ * (torusDist a b : ℝ)) ≤
      2 * ((2 * ((1 + θ / 2) / (θ / 2)) ^ 2) * (2 * ((1 + θ / 2) / (θ / 2)))) := by
  have hs : 0 < θ / 2 := by positivity
  set g₀ : ℕ → ℝ := fun n => Real.exp (-(θ / 2) * n) with hg₀
  set g₁ : ℕ → ℝ := fun n => (n : ℝ) * Real.exp (-(θ / 2) * n) with hg₁
  have h₀ : ∀ n, 0 ≤ g₀ n := fun _ => (Real.exp_pos _).le
  have h₁ : ∀ n, 0 ≤ g₁ n := fun n => mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le
  have hpt : ∀ b : Site l, (torusDist a b : ℝ) * Real.exp (-θ * (torusDist a b : ℝ)) ≤
      g₁ (cyclicDist a.1 b.1) * g₀ (cyclicDist a.2 b.2) +
        g₀ (cyclicDist a.1 b.1) * g₁ (cyclicDist a.2 b.2) := by
    intro b
    have h1 : (cyclicDist a.1 b.1 : ℝ) ≤ torusDist a b := by
      exact_mod_cast (le_max_left _ _ : cyclicDist a.1 b.1 ≤ torusDist a b)
    have h2 : (cyclicDist a.2 b.2 : ℝ) ≤ torusDist a b := by
      exact_mod_cast (le_max_right _ _ : cyclicDist a.2 b.2 ≤ torusDist a b)
    have h3 : (torusDist a b : ℝ) ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 := by
      have : torusDist a b ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact_mod_cast this
    set c₁ : ℝ := (cyclicDist a.1 b.1 : ℝ)
    set c₂ : ℝ := (cyclicDist a.2 b.2 : ℝ)
    have he : Real.exp (-θ * (torusDist a b : ℝ)) ≤
        Real.exp (-(θ / 2) * c₁) * Real.exp (-(θ / 2) * c₂) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left h1 hθ.le, mul_le_mul_of_nonneg_left h2 hθ.le]
    calc (torusDist a b : ℝ) * Real.exp (-θ * (torusDist a b : ℝ))
        ≤ (c₁ + c₂) * (Real.exp (-(θ / 2) * c₁) * Real.exp (-(θ / 2) * c₂)) :=
          mul_le_mul h3 he (Real.exp_pos _).le (by positivity)
      _ = _ := by simp only [hg₀, hg₁]; ring
  have hs0 := patch_geom0 hs l
  have hs1 := patch_geom1 hs l
  have hS0 : 0 ≤ ∑ n ∈ Finset.range l, g₀ n := Finset.sum_nonneg fun _ _ => h₀ _
  have hS1 : 0 ≤ ∑ n ∈ Finset.range l, g₁ n := Finset.sum_nonneg fun _ _ => h₁ _
  have hA : 0 ≤ (1 + θ / 2) / (θ / 2) := by positivity
  calc _ ≤ ∑ b : Site l, (g₁ (cyclicDist a.1 b.1) * g₀ (cyclicDist a.2 b.2) +
        g₀ (cyclicDist a.1 b.1) * g₁ (cyclicDist a.2 b.2)) := Finset.sum_le_sum fun b _ => hpt b
    _ = (∑ b : Site l, g₁ (cyclicDist a.1 b.1) * g₀ (cyclicDist a.2 b.2)) +
        ∑ b : Site l, g₀ (cyclicDist a.1 b.1) * g₁ (cyclicDist a.2 b.2) :=
          Finset.sum_add_distrib
    _ ≤ (2 * ∑ n ∈ Finset.range l, g₁ n) * (2 * ∑ n ∈ Finset.range l, g₀ n) +
        (2 * ∑ n ∈ Finset.range l, g₀ n) * (2 * ∑ n ∈ Finset.range l, g₁ n) :=
          add_le_add (patch_sum_site h₁ h₀ a) (patch_sum_site h₀ h₁ a)
    _ = 2 * ((2 * ∑ n ∈ Finset.range l, g₁ n) * (2 * ∑ n ∈ Finset.range l, g₀ n)) := by ring
    _ ≤ _ := by
        gcongr

end Sums

/-! ### Operator bounds -/

section Operators

variable {l : ℕ} [NeZero l]

/-- An analytic gap `q ≥ 0` bounds the Euclidean norm: `‖Q f‖ ≤ q ‖f‖`. -/
private lemma patch_gap_l2 {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : AnalyticGap Q q) (f : Site l → ℂ) : resolvent_l2 (Q *ᵥ f) ≤ q * resolvent_l2 f := by
  rw [resolvent_l2, resolvent_l2, ← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h f)

/-- A Euclidean bound `‖Q f‖ ≤ q ‖f‖` is an analytic gap. -/
private lemma patch_gap_of_l2 {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ}
    (h : ∀ f, resolvent_l2 (Q *ᵥ f) ≤ q * resolvent_l2 f) : AnalyticGap Q q := by
  intro f
  have e : ∀ g : Site l → ℂ, resolvent_l2 g ^ 2 = ∑ x, ‖g x‖ ^ 2 := fun g =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← e, ← e, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h f) 2

/-- Analytic gaps add: `‖A + B‖ ≤ a + b`. -/
private lemma patch_gap_add {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : AnalyticGap A a) (hB : AnalyticGap B b) : AnalyticGap (A + B) (a + b) := by
  refine patch_gap_of_l2 fun f => ?_
  rw [Matrix.add_mulVec]
  have e : ∀ g : Site l → ℂ, resolvent_l2 g =
      ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Site l))‖ := fun g => by
    rw [EuclideanSpace.norm_eq]; rfl
  have hadd : resolvent_l2 (A *ᵥ f + B *ᵥ f) ≤ resolvent_l2 (A *ᵥ f) + resolvent_l2 (B *ᵥ f) := by
    simp only [e]
    exact norm_add_le (WithLp.toLp 2 (A *ᵥ f) : EuclideanSpace ℂ (Site l))
      (WithLp.toLp 2 (B *ᵥ f))
  have h1 := patch_gap_l2 ha hA f
  have h2 := patch_gap_l2 hb hB f
  linarith

/-- A larger bound is again an analytic gap. -/
private lemma patch_gap_mono {Q : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (h : AnalyticGap Q a)
    (ha : 0 ≤ a) (hab : a ≤ b) : AnalyticGap Q b := fun f =>
  (h f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The Schur test: absolute row and column sums at most `R` give `‖E‖ ≤ R`. -/
private lemma patch_schur {E : Matrix (Site l) (Site l) ℂ} {R : ℝ}
    (hrow : ∀ x, ∑ y, ‖E x y‖ ≤ R) (hcol : ∀ y, ∑ x, ‖E x y‖ ≤ R) : AnalyticGap E R := by
  intro f
  have hR : 0 ≤ R := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hrow 0)
  have step1 : ∀ x, ‖(E *ᵥ f) x‖ ≤ ∑ y, ‖E x y‖ * ‖f y‖ := by
    intro x
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have step2 : ∀ x, ‖(E *ᵥ f) x‖ ^ 2 ≤ R * ∑ y, ‖E x y‖ * ‖f y‖ ^ 2 := by
    intro x
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Site l))
      (r := fun y => ‖E x y‖ * ‖f y‖) (f := fun y => ‖E x y‖)
      (g := fun y => ‖E x y‖ * ‖f y‖ ^ 2) (fun y _ => norm_nonneg _)
      (fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    calc ‖(E *ᵥ f) x‖ ^ 2 ≤ (∑ y, ‖E x y‖ * ‖f y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (step1 x) 2
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right (hrow x)
          (Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))
  calc ∑ x, ‖(E *ᵥ f) x‖ ^ 2 ≤ ∑ x, R * ∑ y, ‖E x y‖ * ‖f y‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => step2 x
    _ = R * ∑ y, ‖f y‖ ^ 2 * ∑ x, ‖E x y‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ R * ∑ y, ‖f y‖ ^ 2 * R := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hR
        exact mul_le_mul_of_nonneg_left (hcol y) (sq_nonneg _)
    _ = R ^ 2 * ∑ y, ‖f y‖ ^ 2 := by rw [← Finset.sum_mul]; ring

/-- The square of a sum over a finite set is at most its cardinality times the sum of the
squares. -/
private lemma patch_sq_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := a) (f := fun _ => (1 : ℝ))
    (g := fun i => a i ^ 2) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun _ _ => by simp)
  simpa using h

/-- The localization: if each `Q_b` vanishes outside `S_b × S_b`, has norm at most `q`, and every
site lies in exactly `c ≥ 1` of the sets `S_b`, then `‖c⁻¹ ∑_b Q_b‖ ≤ q`. -/
private lemma patch_local {S : Site l → Site l → Prop} [∀ b x, Decidable (S b x)]
    {Qb : Site l → Matrix (Site l) (Site l) ℂ} {c : ℕ} {q : ℝ} (hc : 0 < c)
    (hcount : ∀ x, (Finset.univ.filter (fun b => S b x)).card = c)
    (hrow : ∀ b x z, ¬ S b x → Qb b x z = 0) (hcol : ∀ b x z, ¬ S b z → Qb b x z = 0)
    (hgap : ∀ b, AnalyticGap (Qb b) q) :
    AnalyticGap ((c : ℂ)⁻¹ • ∑ b, Qb b) q := by
  intro f
  set g : Site l → Site l → ℂ := fun b z => if S b z then f z else 0 with hg
  have hQg : ∀ b, Qb b *ᵥ f = Qb b *ᵥ g b := by
    intro b
    funext x
    simp only [mulVec, dotProduct, hg]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : S b z
    · simp [h]
    · simp [h, hcol b x z h]
  have hv0 : ∀ b x, ¬ S b x → (Qb b *ᵥ f) x = 0 := by
    intro b x h
    simp [mulVec, dotProduct, hrow b x _ h]
  have key : ∀ x, ‖((∑ b, Qb b) *ᵥ f) x‖ ^ 2 ≤ c * ∑ b, ‖(Qb b *ᵥ f) x‖ ^ 2 := by
    intro x
    have e1 : ((∑ b, Qb b) *ᵥ f) x =
        ∑ b ∈ Finset.univ.filter (fun b => S b x), (Qb b *ᵥ f) x := by
      rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h
      · rfl
      · exact hv0 b x h
    rw [e1]
    calc ‖∑ b ∈ Finset.univ.filter (fun b => S b x), (Qb b *ᵥ f) x‖ ^ 2
        ≤ (∑ b ∈ Finset.univ.filter (fun b => S b x), ‖(Qb b *ᵥ f) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.univ.filter (fun b => S b x)).card : ℝ) *
            ∑ b ∈ Finset.univ.filter (fun b => S b x), ‖(Qb b *ᵥ f) x‖ ^ 2 :=
          patch_sq_sum_le _ _
      _ ≤ c * ∑ b, ‖(Qb b *ᵥ f) x‖ ^ 2 := by
          rw [hcount x]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hgsum : ∀ z, ∑ b, ‖g b z‖ ^ 2 = c * ‖f z‖ ^ 2 := by
    intro z
    have : ∀ b, ‖g b z‖ ^ 2 = if S b z then ‖f z‖ ^ 2 else 0 := fun b => by
      simp only [hg]; split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, hcount z, nsmul_eq_mul]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hsum : ∑ x, ‖((∑ b, Qb b) *ᵥ f) x‖ ^ 2 ≤ (c : ℝ) ^ 2 * (q ^ 2 * ∑ x, ‖f x‖ ^ 2) := by
    calc ∑ x, ‖((∑ b, Qb b) *ᵥ f) x‖ ^ 2 ≤ ∑ x, c * ∑ b, ‖(Qb b *ᵥ f) x‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => key x
      _ = c * ∑ b, ∑ x, ‖(Qb b *ᵥ g b) x‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [hQg]
      _ ≤ c * ∑ b, q ^ 2 * ∑ z, ‖g b z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hgap b (g b)) hc0.le
      _ = c * (q ^ 2 * ∑ z, c * ‖f z‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [hgsum]
      _ = (c : ℝ) ^ 2 * (q ^ 2 * ∑ x, ‖f x‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have e2 : ∀ x, ‖(((c : ℂ)⁻¹ • ∑ b, Qb b) *ᵥ f) x‖ ^ 2 =
      ((c : ℝ) ^ 2)⁻¹ * ‖((∑ b, Qb b) *ᵥ f) x‖ ^ 2 := by
    intro x
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv,
      Complex.norm_natCast, inv_pow]
  simp only [e2]
  rw [← Finset.mul_sum]
  calc ((c : ℝ) ^ 2)⁻¹ * ∑ x, ‖((∑ b, Qb b) *ᵥ f) x‖ ^ 2
      ≤ ((c : ℝ) ^ 2)⁻¹ * ((c : ℝ) ^ 2 * (q ^ 2 * ∑ x, ‖f x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = q ^ 2 * ∑ x, ‖f x‖ ^ 2 := by field_simp

end Operators

/-- The compression of a matrix `A` on a second torus to a set `T` on which a map `e` is
injective: `‖1_T A(e ·, e ·) 1_T‖ ≤ ‖A‖`. -/
private lemma patch_pull {l₀ l : ℕ} [NeZero l₀] [NeZero l] {A : Matrix (Site l) (Site l) ℂ}
    {q : ℝ} (hA : AnalyticGap A q) (T : Site l₀ → Prop) [DecidablePred T]
    (e : Site l₀ → Site l) (he : Set.InjOn e {x | T x}) :
    AnalyticGap (of fun x z => if T x ∧ T z then A (e x) (e z) else 0) q := by
  classical
  intro f
  set Tf := Finset.univ.filter T with hTf
  set g : Site l → ℂ := fun w => ∑ z ∈ Tf, if e z = w then f z else 0 with hg
  have heTf : Set.InjOn e Tf := fun x hx y hy h =>
    he (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2 h
  have hge : ∀ z ∈ Tf, g (e z) = f z := by
    intro z hz
    simp only [hg]
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' hz' hne
      simp only [ite_eq_right_iff]
      exact fun h => absurd (heTf hz' hz h) hne
    · intro h; exact absurd hz h
  have hg0 : ∀ w ∉ Tf.image e, g w = 0 := by
    intro w hw
    simp only [hg]
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [ite_eq_right_iff]
    exact fun h => absurd (Finset.mem_image.2 ⟨z, hz, h⟩) hw
  have hAg : ∀ x, (A *ᵥ g) (e x) = ∑ z ∈ Tf, A (e x) (e z) * f z := by
    intro x
    simp only [mulVec, dotProduct, hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp
  have hPf : ∀ x, ((of fun x z => if T x ∧ T z then A (e x) (e z) else 0) *ᵥ f) x =
      if T x then (A *ᵥ g) (e x) else 0 := by
    intro x
    rw [hAg]
    simp only [mulVec, dotProduct, of_apply, hTf, Finset.sum_filter]
    split_ifs with hx
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : T z <;> simp [hx, hz]
    · simp [hx]
  simp only [hPf]
  have h1 : ∑ x, ‖(if T x then (A *ᵥ g) (e x) else 0)‖ ^ 2 =
      ∑ x ∈ Tf, ‖(A *ᵥ g) (e x)‖ ^ 2 := by
    rw [hTf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have h2 : ∑ x ∈ Tf, ‖(A *ᵥ g) (e x)‖ ^ 2 = ∑ w ∈ Tf.image e, ‖(A *ᵥ g) w‖ ^ 2 :=
    (Finset.sum_image (f := fun w => ‖(A *ᵥ g) w‖ ^ 2) heTf).symm
  have h3 : ∑ w, ‖g w‖ ^ 2 = ∑ z ∈ Tf, ‖f z‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Tf.image e)) (fun w _ hw => by
      rw [hg0 w hw]; simp), Finset.sum_image heTf]
    exact Finset.sum_congr rfl fun z hz => by rw [hge z hz]
  rw [h1, h2]
  calc ∑ w ∈ Tf.image e, ‖(A *ᵥ g) w‖ ^ 2 ≤ ∑ w, ‖(A *ᵥ g) w‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ q ^ 2 * ∑ w, ‖g w‖ ^ 2 := hA g
    _ = q ^ 2 * ∑ z ∈ Tf, ‖f z‖ ^ 2 := by rw [h3]
    _ ≤ q ^ 2 * ∑ z, ‖f z‖ ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
        (sq_nonneg _)


/-! ### Counting the squares -/

/-- `s ≤ L` residues have value below `s`. -/
private lemma patch_card_val {L : ℕ} [NeZero L] {s : ℕ} (hs : s ≤ L) :
    (Finset.univ.filter (fun t : ZMod L => t.val < s)).card = s := by
  rw [← Finset.card_image_of_injective _ (ZMod.val_injective L)]
  have e : (Finset.univ.filter (fun t : ZMod L => t.val < s)).image ZMod.val =
      Finset.range s := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hj
      exact ⟨(j : ZMod L), by rw [ZMod.val_cast_of_lt (by omega)]; exact hj,
        ZMod.val_cast_of_lt (by omega)⟩
  rw [e, Finset.card_range]

/-- Exactly `s ≤ L` residues `t` have `(y − t).val < s`. -/
private lemma patch_card_sub {L : ℕ} [NeZero L] {s : ℕ} (hs : s ≤ L) (y : ZMod L) :
    (Finset.univ.filter (fun t : ZMod L => (y - t).val < s)).card = s := by
  refine Eq.trans ?_ (patch_card_val (L := L) hs)
  refine Finset.card_nbij' (fun t => y - t) (fun u => y - u) ?_ ?_ ?_ ?_
  · intro t ht
    simpa using ht
  · intro u hu
    simpa using hu
  · intro t _
    simp
  · intro u _
    simp

/-- Exactly `s ≤ L` residues `t` have `(t − y).val < s`. -/
private lemma patch_card_sub' {L : ℕ} [NeZero L] {s : ℕ} (hs : s ≤ L) (y : ZMod L) :
    (Finset.univ.filter (fun t : ZMod L => (t - y).val < s)).card = s := by
  refine Eq.trans ?_ (patch_card_val (L := L) hs)
  refine Finset.card_nbij' (fun t => t - y) (fun u => u + y) ?_ ?_ ?_ ?_
  · intro t ht
    simpa using ht
  · intro u hu
    simpa using hu
  · intro t _
    simp
  · intro u _
    simp

/-- Every site lies in exactly `s²` of the squares `b + [0, s)²`. -/
private lemma patch_card_sq {L : ℕ} [NeZero L] {s : ℕ} (hs : s ≤ L) (x : Site L) :
    (Finset.univ.filter (fun b : Site L => (x.1 - b.1).val < s ∧ (x.2 - b.2).val < s)).card =
      s ^ 2 := by
  have e : Finset.univ.filter (fun b : Site L => (x.1 - b.1).val < s ∧ (x.2 - b.2).val < s) =
      (Finset.univ.filter (fun t : ZMod L => (x.1 - t).val < s)) ×ˢ
        (Finset.univ.filter (fun t : ZMod L => (x.2 - t).val < s)) := by
    ext b
    simp
  rw [e, Finset.card_product, patch_card_sub hs, patch_card_sub hs, sq]

/-- Every square `b + [0, s)²` has `s²` sites. -/
private lemma patch_card_sq' {L : ℕ} [NeZero L] {s : ℕ} (hs : s ≤ L) (b : Site L) :
    (Finset.univ.filter (fun x : Site L => (x.1 - b.1).val < s ∧ (x.2 - b.2).val < s)).card =
      s ^ 2 := by
  have e : Finset.univ.filter (fun x : Site L => (x.1 - b.1).val < s ∧ (x.2 - b.2).val < s) =
      (Finset.univ.filter (fun t : ZMod L => (t - b.1).val < s)) ×ˢ
        (Finset.univ.filter (fun t : ZMod L => (t - b.2).val < s)) := by
    ext x
    simp
  rw [e, Finset.card_product, patch_card_sub' hs, patch_card_sub' hs, sq]

/-- On one axis, at least `s − d(x, z)` of the intervals `t + [0, s)` contain both `x` and `z`. -/
private lemma patch_card_pair_ge {L : ℕ} [NeZero L] {s : ℕ} (hs : s ≤ L) (x z : ZMod L) :
    s ≤ (Finset.univ.filter (fun t : ZMod L => (x - t).val < s ∧ (z - t).val < s)).card +
      cyclicDist x z := by
  have key : ∀ u v : ZMod L, s - (v - u).val ≤
      (Finset.univ.filter (fun t : ZMod L => (u - t).val < s ∧ (v - t).val < s)).card := by
    intro u v
    have h := Finset.card_le_card_of_injOn (s := Finset.range (s - (v - u).val))
      (t := Finset.univ.filter (fun t : ZMod L => (u - t).val < s ∧ (v - t).val < s))
      (fun j : ℕ => u - (j : ZMod L)) ?_ ?_
    · simpa using h
    · intro j hj
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, sub_sub_cancel]
      have hjL : j < L := by omega
      refine ⟨by rw [ZMod.val_cast_of_lt hjL]; omega, ?_⟩
      have e : v - (u - (j : ZMod L)) = (v - u) + (j : ZMod L) := by ring
      rw [e, ZMod.val_add_of_lt (by rw [ZMod.val_cast_of_lt hjL]; omega),
        ZMod.val_cast_of_lt hjL]
      omega
    · intro j hj j' hj' h
      simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
      have h' : (j : ZMod L) = (j' : ZMod L) := by simpa using h
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  rw [cyclicDist]
  rcases min_choice (x - z).val (z - x).val with h | h <;> rw [h]
  · have h1 := key z x
    have e : Finset.univ.filter (fun t : ZMod L => (z - t).val < s ∧ (x - t).val < s) =
        Finset.univ.filter (fun t : ZMod L => (x - t).val < s ∧ (z - t).val < s) :=
      Finset.filter_congr fun _ _ => And.comm
    rw [e] at h1
    omega
  · have h1 := key x z
    omega

/-- The defect of the localization: `0 ≤ 1 − c₁c₂/s² ≤ 2 max(d₁, d₂)/s` when
`s − d_i ≤ c_i ≤ s`. -/
private lemma patch_frac {s c₁ c₂ d₁ d₂ : ℝ} (hs : 0 < s) (h1 : s ≤ c₁ + d₁) (h2 : s ≤ c₂ + d₂)
    (h1' : 0 ≤ c₁) (h2' : 0 ≤ c₂) (hc1 : c₁ ≤ s) (hc2 : c₂ ≤ s) :
    |1 - c₁ * c₂ / s ^ 2| ≤ 2 * max d₁ d₂ / s := by
  set m := max d₁ d₂ with hm
  have hm1 : d₁ ≤ m := le_max_left _ _
  have hm2 : d₂ ≤ m := le_max_right _ _
  have hcc : c₁ * c₂ ≤ s ^ 2 := by nlinarith
  have hcc0 : 0 ≤ c₁ * c₂ := mul_nonneg h1' h2'
  have key : s ^ 2 - c₁ * c₂ ≤ 2 * m * s := by
    rcases le_or_gt s m with h | h
    · nlinarith
    · have e1 : s - m ≤ c₁ := by linarith
      have e2 : s - m ≤ c₂ := by linarith
      nlinarith [mul_le_mul e1 e2 (by linarith) h1']
  have e : 1 - c₁ * c₂ / s ^ 2 = (s ^ 2 - c₁ * c₂) / s ^ 2 := by field_simp
  have hs2 : 0 < s ^ 2 := by positivity
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hs2.le), div_le_div_iff₀ hs2 hs]
  nlinarith

/-! ### Elementary bounds -/

/-- `C e^{−(s + t)} ≤ e^{−s}` when `C ≤ t`. -/
private lemma patch_mul_exp_le {C s t : ℝ} (hC : C ≤ t) :
    C * Real.exp (-(s + t)) ≤ Real.exp (-s) := by
  have h1 : t * Real.exp (-t) ≤ 1 := by
    have h2 := Real.add_one_le_exp t
    have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-t)]
  have h4 : C * Real.exp (-t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans h1
  rw [neg_add, Real.exp_add]
  nlinarith [Real.exp_pos (-s)]

/-- A floor division is at least the quotient minus one. -/
private lemma patch_div_ge (N m : ℕ) (hm : 0 < m) : (N : ℝ) / m - 1 ≤ ((N / m : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod N m
  have h2 := Nat.mod_lt N hm
  have h3 : N ≤ m * (N / m) + m := by omega
  have h4 : (N : ℝ) ≤ m * ((N / m : ℕ) : ℝ) + m := by exact_mod_cast h3
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sub_le_iff_le_add, div_le_iff₀ hm']
  linarith

/-- The two terms of the comparison of resolvents at radius `r ≥ 2Z^{40}` with the field error
`2200 Z^{69} e^{−Z^6}` sum to at most `570000 Z^{86} e^{−Z^6}`. -/
private lemma patch_const_compare {Z : ℝ} (hZ : 3 ≤ Z) {r : ℝ} (hr : 2 * Z ^ 40 ≤ r) :
    2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) +
        257 * Z ^ 17 * (2200 * Z ^ 69 * Real.exp (-Z ^ 6)) ≤
      570000 * Z ^ 86 * Real.exp (-Z ^ 6) := by
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have h32 : Z ^ 32 ≤ (Z ^ 8)⁻¹ * r / 2 := by
    have e : (Z ^ 8)⁻¹ * (2 * Z ^ 40) / 2 = Z ^ 32 := by field_simp
    rw [← e]
    have := mul_le_mul_of_nonneg_left hr (inv_nonneg.2 (pow_nonneg hZ0.le 8))
    linarith
  have h6 : Z ^ 6 ≤ Z ^ 32 := pow_le_pow_right₀ hZ1 (by norm_num)
  have he : Real.exp (-(Z ^ 8)⁻¹ * r / 2) ≤ Real.exp (-Z ^ 6) := by
    apply Real.exp_le_exp.2
    have : -(Z ^ 8)⁻¹ * r / 2 = -((Z ^ 8)⁻¹ * r / 2) := by ring
    rw [this]
    linarith
  have h19 : Z ^ 19 ≤ Z ^ 86 := pow_le_pow_right₀ hZ1 (by norm_num)
  have e86 : Z ^ 17 * Z ^ 69 = Z ^ 86 := by ring
  have hE := (Real.exp_pos (-Z ^ 6)).le
  calc 2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) +
        257 * Z ^ 17 * (2200 * Z ^ 69 * Real.exp (-Z ^ 6))
      ≤ 2200 * Z ^ 86 * Real.exp (-Z ^ 6) + 565400 * (Z ^ 17 * Z ^ 69) * Real.exp (-Z ^ 6) := by
        have := mul_le_mul h19 he (Real.exp_pos _).le (pow_nonneg hZ0.le _)
        nlinarith
    _ ≤ 570000 * Z ^ 86 * Real.exp (-Z ^ 6) := by
        rw [e86]
        have := mul_nonneg (pow_nonneg hZ0.le 86) hE
        nlinarith

/-! ### The patched field -/

/-- The patched field at `x` is the primary root of the tile of `x`. -/
private lemma patch_field_eq {L k n : ℕ} [NeZero L] (hk : 1 ≤ k)
    (νp : Fin k × Fin k → Site n → ℂ) (x : Site L) :
    ∃ b : Fin k × Fin k, b.1.val = tileOf L k x.1 ∧ b.2.val = tileOf L k x.2 ∧
      patchField L k n νp x = νp b (primEmb L k n (b.1.val, b.2.val) x) := by
  have h1 := (tileOf_spec (L := L) hk x.1).1
  have h2 := (tileOf_spec (L := L) hk x.2).1
  refine ⟨(⟨tileOf L k x.1, h1⟩, ⟨tileOf L k x.2, h2⟩), rfl, rfl, ?_⟩
  simp [patchField, h1, h2]

/-- A site lies within distance `0` of its own tile. -/
private lemma patch_near_self {L k : ℕ} [NeZero L] {b : ℕ × ℕ} {x : Site L}
    (hb1 : b.1 = tileOf L k x.1) (hb2 : b.2 = tileOf L k x.2) : NearTile L k b 0 x :=
  ⟨x, hb1.symm, hb2.symm, by rw [patch_torusDist_self]⟩

/-- The neighbourhoods of a tile grow with the distance. -/
private lemma patch_near_mono {L k : ℕ} [NeZero L] {b : ℕ × ℕ} {r r' : ℕ} {x y : Site L}
    (hx : NearTile L k b r x) (hxy : torusDist y x + r ≤ r') : NearTile L k b r' y := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨z, hz1, hz2, (patch_torusDist_triangle y x z).trans (by omega)⟩

/-- The host and the primary square of the tile `a` form a chart pair on the window of `a`. -/
private lemma patch_chart_host {L k n : ℕ} [NeZero L] [NeZero n] (hk : 4 ≤ k) (hkL : k ≤ L)
    (hn : n = 6 * tileLen L k) (a : ℕ × ℕ) (H : Matrix (Site L) (Site L) ℂ)
    (Hp : Matrix (Site n) (Site n) ℂ)
    (hag : ∀ x z, inWindow L k a x → inWindow L k a z → Hp (primEmb L k n a x)
      (primEmb L k n a z) = H x z) :
    ChartPair {x | inWindow L k a x} id (primEmb L k n a) H Hp :=
  ⟨Set.injOn_id _, primEmb_injOn hk hkL hn a,
    fun _ _ _ => ⟨fun _ _ => rfl, fun w hw => ⟨w, hw, rfl⟩⟩,
    fun y ρ hy => primEmb_ball hk hkL hn a y ρ hy,
    fun y hy y' hy' => (hag y y' hy hy').symm⟩

/-- The primary squares of two tiles form a chart pair on the intersection of their windows. -/
private lemma patch_chart_prim {L k n : ℕ} [NeZero L] [NeZero n] (hk : 4 ≤ k) (hkL : k ≤ L)
    (hn : n = 6 * tileLen L k) (a b : ℕ × ℕ) (H : Matrix (Site L) (Site L) ℂ)
    (Ha Hb : Matrix (Site n) (Site n) ℂ)
    (haga : ∀ x z, inWindow L k a x → inWindow L k a z → Ha (primEmb L k n a x)
      (primEmb L k n a z) = H x z)
    (hagb : ∀ x z, inWindow L k b x → inWindow L k b z → Hb (primEmb L k n b x)
      (primEmb L k n b z) = H x z) :
    ChartPair ({x | inWindow L k a x} ∩ {x | inWindow L k b x}) (primEmb L k n a)
      (primEmb L k n b) Ha Hb :=
  ⟨(primEmb_injOn hk hkL hn a).mono Set.inter_subset_left,
    (primEmb_injOn hk hkL hn b).mono Set.inter_subset_right,
    fun y ρ hy => primEmb_ball hk hkL hn a y ρ fun y' h => (hy y' h).1,
    fun y ρ hy => primEmb_ball hk hkL hn b y ρ fun y' h => (hy y' h).2,
    fun y hy y' hy' => (haga y y' hy.1 hy'.1).trans (hagb y y' hy.2 hy'.2).symm⟩

/-- The imaginary part of a value within `δ` of `w`, `Im w = 1`, lies in `[1 − δ, 1 + δ]`. -/
private lemma patch_im {w c : ℂ} {δ : ℝ} (hw : w.im = 1) (h : ‖c - w‖ ≤ δ) :
    1 - δ ≤ c.im ∧ c.im ≤ 1 + δ := by
  have h1 := Complex.abs_im_le_norm (c - w)
  rw [Complex.sub_im, hw] at h1
  have h2 := abs_le.1 (h1.trans h)
  constructor <;> linarith [h2.1, h2.2]

/-- The basic consequences of the hypotheses of Section 17.2: `k ≤ L`, the patched field lies
within `δ` of `w`, and its imaginary part is at least `1/2`. -/
private lemma patch_basic {L k n : ℕ} [NeZero L] [NeZero n] {Z β δ : ℝ} {w : ℂ}
    {H : Matrix (Site L) (Site L) ℂ} {Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ}
    {νp : Fin k × Fin k → Site n → ℂ} (hP : PatchHyp L k n Z β δ w H Hp νp) :
    1 ≤ k ∧ k ≤ L ∧ 11 ≤ tileLen L k ∧ (∀ x, ‖patchField L k n νp x - w‖ ≤ δ) ∧
      ∀ x, 1 / 2 ≤ (patchField L k n νp x).im := by
  obtain ⟨hZ, -, -⟩ := hP.scale
  obtain ⟨hw, hδ0, hδ1⟩ := hP.scalar
  obtain ⟨hk4, -, hN⟩ := hP.cover
  have hk1 : 1 ≤ k := by omega
  have hN11 : 11 ≤ tileLen L k := by
    have : (11 : ℝ) ≤ tileLen L k := by
      have : 0 ≤ Z ^ 40 := pow_nonneg (by linarith) _
      linarith
    exact_mod_cast this
  have hkL : k ≤ L := by
    by_contra h
    push Not at h
    have : tileLen L k = 0 := Nat.div_eq_of_lt h
    omega
  have hfw : ∀ x, ‖patchField L k n νp x - w‖ ≤ δ := by
    intro x
    obtain ⟨b, -, -, hb⟩ := patch_field_eq (n := n) hk1 νp x
    rw [hb]
    exact (hP.root b).2.1 _
  refine ⟨hk1, hkL, hN11, hfw, fun x => ?_⟩
  have := (patch_im hw (hfw x)).1
  linarith

/-- On the `N_tile/3` neighbourhood of a tile `a` the patched field agrees with the primary
root of `a` up to `2200 Z^{69} e^{−Z^6}` (Section 17.2). -/
theorem patch_near {L k n : ℕ} [NeZero L] [NeZero n] {Z β δ : ℝ} {w : ℂ}
    {H : Matrix (Site L) (Site L) ℂ} {Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ}
    {νp : Fin k × Fin k → Site n → ℂ} (hP : PatchHyp L k n Z β δ w H Hp νp)
    (a : Fin k × Fin k) (x : Site L) (hx : NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x) :
    ‖patchField L k n νp x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤
      2200 * Z ^ 69 * Real.exp (-Z ^ 6) := by
  obtain ⟨hZ, hβ, hβZ⟩ := hP.scale
  obtain ⟨hw, hδ0, hδ1⟩ := hP.scalar
  obtain ⟨hk4, hn, hN⟩ := hP.cover
  obtain ⟨hk1, hkL, -, -, -⟩ := patch_basic hP
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  obtain ⟨b, hb1, hb2, hfx⟩ := patch_field_eq (n := n) hk1 νp x
  rw [hfx, norm_sub_rev]
  set N := tileLen L k with hNdef
  set r : ℕ := ⌈Z ^ 40⌉₊ with hrdef
  have hr1 : Z ^ 40 ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) < Z ^ 40 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdepth : N / 3 + 5 * r ≤ N := by
    have h3 : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := 3)
      simpa using this
    have : ((N / 3 : ℕ) : ℝ) + 5 * r ≤ N := by linarith
    exact_mod_cast this
  have hU : ∀ y, torusDist x y ≤ 5 * r → y ∈ {z | inWindow L k (a.1.val, a.2.val) z} ∩
      {z | inWindow L k (b.1.val, b.2.val) z} := fun y hy =>
    ⟨window_depth hk4 hx hdepth y hy,
      window_depth hk4 (patch_near_self hb1 hb2) (by omega) y hy⟩
  have hC := patch_chart_prim hk4 hkL hn (a.1.val, a.2.val) (b.1.val, b.2.val) H (Hp a) (Hp b)
    (hP.agree a) (hP.agree b)
  have h := root_compare (hP.prim a).1 (hP.prim b).1 hZ (hP.prim a).2.1 (hP.prim a).2.2
    (hP.prim b).2.1 (hP.prim b).2.2 hβ hβZ hw ⟨hδ0, hδ1⟩ (hP.root a).1 (hP.root b).1
    (hP.root a).2.1 (hP.root b).2.1 (hP.root a).2.2 hC hU
  refine h.trans ?_
  have hθr : Z ^ 32 ≤ (Z ^ 8)⁻¹ * r := by
    have e : (Z ^ 8)⁻¹ * Z ^ 40 = Z ^ 32 := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hr1 (by positivity)
  have hθ'r : Z ^ 6 ≤ (Z ^ 34)⁻¹ * r := by
    have e : (Z ^ 34)⁻¹ * Z ^ 40 = Z ^ 6 := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hr1 (by positivity)
  have e1 : Real.exp (-(Z ^ 8)⁻¹ * r) ≤ Real.exp (-(Z ^ 6 + (Z ^ 32 - Z ^ 6))) :=
    Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(Z ^ 34)⁻¹ * r) ≤ Real.exp (-Z ^ 6) :=
    Real.exp_le_exp.2 (by linarith)
  have hC' : 201000 / 66 * Z ^ 18 ≤ Z ^ 32 - Z ^ 6 := by
    have h14 : (3 : ℝ) ^ 14 ≤ Z ^ 14 := pow_le_pow_left₀ (by norm_num) hZ 14
    have h618 : Z ^ 6 ≤ Z ^ 18 := pow_le_pow_right₀ hZ1 (by norm_num)
    have e : Z ^ 32 = Z ^ 18 * Z ^ 14 := by ring
    have h18 : 0 ≤ Z ^ 18 := by positivity
    rw [e]
    nlinarith
  have e3 := patch_mul_exp_le (s := Z ^ 6) hC'
  have hZ69 : 0 ≤ Z ^ 69 := by positivity
  have e87 : Z ^ 87 = Z ^ 69 * Z ^ 18 := by ring
  calc 201000 * Z ^ 87 * Real.exp (-(Z ^ 8)⁻¹ * r) + 2134 * Z ^ 69 * Real.exp (-(Z ^ 34)⁻¹ * r)
      ≤ 201000 * Z ^ 87 * Real.exp (-(Z ^ 6 + (Z ^ 32 - Z ^ 6))) +
          2134 * Z ^ 69 * Real.exp (-Z ^ 6) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (by positivity))
          (mul_le_mul_of_nonneg_left e2 (by positivity))
    _ = 66 * Z ^ 69 * (201000 / 66 * Z ^ 18 * Real.exp (-(Z ^ 6 + (Z ^ 32 - Z ^ 6)))) +
          2134 * Z ^ 69 * Real.exp (-Z ^ 6) := by rw [e87]; ring
    _ ≤ 66 * Z ^ 69 * Real.exp (-Z ^ 6) + 2134 * Z ^ 69 * Real.exp (-Z ^ 6) := by
        gcongr
    _ = 2200 * Z ^ 69 * Real.exp (-Z ^ 6) := by ring

/-- The patched field nearly solves the host equation:
`‖F(ν̂) − ν̂‖_∞ ≤ 570000 Z^{86} e^{−Z^6}` (Section 17.2). -/
theorem patch_defect {L k n : ℕ} [NeZero L] [NeZero n] {Z β δ : ℝ} {w : ℂ}
    {H : Matrix (Site L) (Site L) ℂ} {Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ}
    {νp : Fin k × Fin k → Site n → ℂ} (hP : PatchHyp L k n Z β δ w H Hp νp) :
    IsUnit (fieldPencil H 0 β (patchField L k n νp)).det ∧
      ∀ x, ‖diagF H β (patchField L k n νp) x - patchField L k n νp x‖ ≤
        570000 * Z ^ 86 * Real.exp (-Z ^ 6) := by
  obtain ⟨hZ, hβ, hβZ⟩ := hP.scale
  obtain ⟨hw, hδ0, hδ1⟩ := hP.scalar
  obtain ⟨hk4, hn, hN⟩ := hP.cover
  obtain ⟨hk1, hkL, -, hfw, him⟩ := patch_basic hP
  refine ⟨(green_gap hP.host.1.1 hβ him).1, fun x => ?_⟩
  obtain ⟨b, hb1, hb2, hfx⟩ := patch_field_eq (n := n) hk1 νp x
  have himb : ∀ y, 1 / 2 ≤ (νp b y).im := fun y => by
    have := (patch_im hw ((hP.root b).2.1 y)).1
    linarith
  set N := tileLen L k with hNdef
  have hC := patch_chart_host hk4 hkL hn (b.1.val, b.2.val) H (Hp b) (hP.agree b)
  have hxU : ∀ y, torusDist x y ≤ N / 3 → y ∈ {z | inWindow L k (b.1.val, b.2.val) z} :=
    fun y hy => window_depth hk4 (patch_near_self hb1 hb2) (by omega) y hy
  have hη : ∀ y, torusDist x y ≤ N / 3 → ‖patchField L k n νp (id y) -
      νp b (primEmb L k n (b.1.val, b.2.val) y)‖ ≤ 2200 * Z ^ 69 * Real.exp (-Z ^ 6) := by
    intro y hy
    exact patch_near hP b y (patch_near_mono (patch_near_self hb1 hb2)
      (by rw [patch_torusDist_comm]; omega))
  have hΦ : ∀ y ∈ {z | inWindow L k (b.1.val, b.2.val) z}, ‖patchField L k n νp (id y) -
      νp b (primEmb L k n (b.1.val, b.2.val) y)‖ ≤ 1 := by
    intro y _
    calc ‖patchField L k n νp (id y) - νp b (primEmb L k n (b.1.val, b.2.val) y)‖
        = ‖(patchField L k n νp y - w) - (νp b (primEmb L k n (b.1.val, b.2.val) y) - w)‖ := by
          congr 1; simp
      _ ≤ ‖patchField L k n νp y - w‖ + ‖νp b (primEmb L k n (b.1.val, b.2.val) y) - w‖ :=
          norm_sub_le _ _
      _ ≤ δ + δ := add_le_add (hfw y) ((hP.root b).2.1 _)
      _ ≤ 1 := by linarith
  have hxW : x ∈ {z | inWindow L k (b.1.val, b.2.val) z} :=
    hxU x (by rw [patch_torusDist_self]; exact Nat.zero_le _)
  have h := green_compare hP.host.1 (hP.prim b).1 hZ hP.host.2.1 hP.host.2.2 (hP.prim b).2.1
    (hP.prim b).2.2 hβ hβZ him himb hC hxU hη hΦ hxW
  have hFx : diagF H β (patchField L k n νp) x =
      green H β (patchField L k n νp) (id x) (id x) := rfl
  have hνx : patchField L k n νp x = green (Hp b) β (νp b)
      (primEmb L k n (b.1.val, b.2.val) x) (primEmb L k n (b.1.val, b.2.val) x) := by
    rw [hfx]
    exact (hP.root b).1.2.1 _
  rw [hFx, hνx]
  refine h.trans (patch_const_compare hZ ?_)
  have h3 := patch_div_ge N 3 (by norm_num)
  push_cast at h3
  have : 0 ≤ Z ^ 40 := pow_nonneg (by linarith) _
  linarith

/-- The localization bound for `Q̂ = Q(ν̂, ν̂)` with `s = ⌊N_tile/10⌋`:
`‖Q̂‖ ≤ δ + 8 s² · 570000 Z^{86} e^{−Z^6} + 257 Z^{25}/s` (Section 17.2). -/
theorem patch_gap {L k n : ℕ} [NeZero L] [NeZero n] {Z β δ : ℝ} {w : ℂ}
    {H : Matrix (Site L) (Site L) ℂ} {Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ}
    {νp : Fin k × Fin k → Site n → ℂ} (hP : PatchHyp L k n Z β δ w H Hp νp) :
    AnalyticGap (qMix H β (patchField L k n νp) (patchField L k n νp))
      (δ + 8 * ((tileLen L k / 10 : ℕ) : ℝ) ^ 2 * (570000 * Z ^ 86 * Real.exp (-Z ^ 6)) +
        257 * Z ^ 25 / ((tileLen L k / 10 : ℕ) : ℝ)) := by
  obtain ⟨hZ, hβ, hβZ⟩ := hP.scale
  obtain ⟨hw, hδ0, hδ1⟩ := hP.scalar
  obtain ⟨hk4, hn, hN⟩ := hP.cover
  obtain ⟨hk1, hkL, hN11, hfw, him⟩ := patch_basic hP
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  set N := tileLen L k with hNdef
  set s := N / 10 with hsdef
  have hs1 : 1 ≤ s := Nat.div_pos (by omega) (by norm_num)
  have hsN : s ≤ N / 3 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have hNL : N ≤ L := Nat.div_le_self L k
  have hsL : s ≤ L := (Nat.div_le_self N 10).trans hNL
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  set νh := patchField L k n νp with hνh
  set Qh := qMix H β νh νh with hQh
  set D : ℝ := 570000 * Z ^ 86 * Real.exp (-Z ^ 6) with hD
  have hD0 : 0 ≤ D := by positivity
  set θ : ℝ := (Z ^ 8)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨-, hĜ⟩ := green_decay hP.host.1 hZ hP.host.2.1 hP.host.2.2 hβ hβZ him
  rw [← hθ] at hĜ
  obtain ⟨Sq, hSq⟩ : ∃ Sq : Site L → Site L → Prop,
      ∀ b x, Sq b x ↔ (x.1 - b.1).val < s ∧ (x.2 - b.2).val < s := ⟨_, fun _ _ => Iff.rfl⟩
  have : ∀ b x, Decidable (Sq b x) := fun b x => decidable_of_iff _ (hSq b x).symm
  have hcard : ∀ x, (Finset.univ.filter (fun b => Sq b x)).card = s ^ 2 := by
    intro x
    rw [← patch_card_sq hsL x]
    exact congrArg Finset.card (Finset.filter_congr fun b _ => hSq b x)
  have hcard' : ∀ b, (Finset.univ.filter (fun x => Sq b x)).card = s ^ 2 := by
    intro b
    rw [← patch_card_sq' hsL b]
    exact congrArg Finset.card (Finset.filter_congr fun x _ => hSq b x)
  set Qb : Site L → Matrix (Site L) (Site L) ℂ :=
    fun b => of fun x z => if Sq b x ∧ Sq b z then Qh x z else 0 with hQb
  -- the compressions
  have hcomp : ∀ b, AnalyticGap (Qb b) (δ + 8 * (s : ℝ) ^ 2 * D) := by
    intro b
    have ha1 := (tileOf_spec (L := L) hk1 b.1).1
    have ha2 := (tileOf_spec (L := L) hk1 b.2).1
    set a : Fin k × Fin k := (⟨tileOf L k b.1, ha1⟩, ⟨tileOf L k b.2, ha2⟩) with ha
    set e := primEmb L k n (a.1.val, a.2.val) with he
    set Qa := analyticQ (green (Hp a) β (νp a)) β with hQa
    set Pb : Matrix (Site L) (Site L) ℂ :=
      of fun x z => if Sq b x ∧ Sq b z then Qa (e x) (e z) else 0 with hPb
    have hnear : ∀ y, Sq b y → NearTile L k (a.1.val, a.2.val) (s - 1) y := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := (hSq b y).1 hy
      refine ⟨b, rfl, rfl, max_le ?_ ?_⟩
      · exact (min_le_left _ _).trans (by omega)
      · exact (min_le_left _ _).trans (by omega)
    have hwin : ∀ y, Sq b y → inWindow L k (a.1.val, a.2.val) y := fun y hy =>
      window_depth hk4 (hnear y hy) (by omega : s - 1 + 0 ≤ N) y
        (by rw [patch_torusDist_self])
    have hinj : Set.InjOn e {x | Sq b x} :=
      (primEmb_injOn hk4 hkL hn _).mono fun y hy => hwin y hy
    have hP1 : AnalyticGap Pb δ := patch_pull (hP.root a).2.2 (Sq b) e hinj
    have himb : ∀ y, 1 / 2 ≤ (νp a y).im := fun y => by
      have := (patch_im hw ((hP.root a).2.1 y)).1
      linarith
    obtain ⟨-, hGa⟩ := green_decay (hP.prim a).1 hZ (hP.prim a).2.1 (hP.prim a).2.2 hβ hβZ himb
    have hC := patch_chart_host hk4 hkL hn (a.1.val, a.2.val) H (Hp a) (hP.agree a)
    have hentry : ∀ x z, Sq b x → Sq b z → ‖Qh x z - Qa (e x) (e z)‖ ≤ 8 * D := by
      intro x z hx hz
      set r := N / 3 + 1 - s with hr
      have hxU : ∀ y, torusDist x y ≤ r → y ∈ {y | inWindow L k (a.1.val, a.2.val) y} :=
        fun y hy => window_depth hk4 (hnear x hx) (by omega) y hy
      have hη : ∀ y, torusDist x y ≤ r →
          ‖νh (id y) - νp a (e y)‖ ≤ 2200 * Z ^ 69 * Real.exp (-Z ^ 6) := fun y hy =>
        patch_near hP a y (patch_near_mono (hnear x hx) (by rw [patch_torusDist_comm]; omega))
      have hΦ : ∀ y ∈ {y | inWindow L k (a.1.val, a.2.val) y}, ‖νh (id y) - νp a (e y)‖ ≤ 1 := by
        intro y _
        calc ‖νh (id y) - νp a (e y)‖ = ‖(νh y - w) - (νp a (e y) - w)‖ := by congr 1; simp
          _ ≤ ‖νh y - w‖ + ‖νp a (e y) - w‖ := norm_sub_le _ _
          _ ≤ δ + δ := add_le_add (hfw y) ((hP.root a).2.1 _)
          _ ≤ 1 := by linarith
      have hG := green_compare hP.host.1 (hP.prim a).1 hZ hP.host.2.1 hP.host.2.2
        (hP.prim a).2.1 (hP.prim a).2.2 hβ hβZ him himb hC hxU hη hΦ (hwin z hz)
      have hr2 : 2 * Z ^ 40 ≤ (r : ℝ) := by
        have h1 : r + s = N / 3 + 1 := by omega
        have h2 : (r : ℝ) + s = ((N / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have h3 := patch_div_ge N 3 (by norm_num)
        have h4 : (s : ℝ) ≤ (N : ℝ) / 10 := by
          have := Nat.cast_div_le (α := ℝ) (m := N) (n := 10)
          simpa using this
        push_cast at h3
        have : 0 ≤ Z ^ 40 := pow_nonneg hZ0.le _
        linarith
      have hGD := hG.trans (patch_const_compare hZ hr2)
      have hb1 : ‖green H β νh x z‖ ≤ 4 / β :=
        (hĜ x z).trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) (torusDist x z)])))
      have hb2 : ‖green (Hp a) β (νp a) (e x) (e z)‖ ≤ 4 / β :=
        (hGa (e x) (e z)).trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.2 (by
            have : 0 ≤ (torusDist (e x) (e z) : ℝ) := Nat.cast_nonneg _
            have : 0 ≤ (Z ^ 8)⁻¹ := by positivity
            nlinarith)))
      have e1 : Qh x z - Qa (e x) (e z) = (β : ℂ) * (green H β νh x z -
          green (Hp a) β (νp a) (e x) (e z)) * (green H β νh x z +
          green (Hp a) β (νp a) (e x) (e z)) := by
        simp only [hQh, hQa, qMix, analyticQ, of_apply]
        ring
      rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      have hs := (norm_add_le (green H β νh x z) (green (Hp a) β (νp a) (e x) (e z))).trans
        (add_le_add hb1 hb2)
      calc β * ‖green H β νh x z - green (Hp a) β (νp a) (e x) (e z)‖ *
            ‖green H β νh x z + green (Hp a) β (νp a) (e x) (e z)‖
          ≤ β * D * (4 / β + 4 / β) := by
            gcongr
            exact hGD
        _ = 8 * D := by field_simp; ring
    have hR : AnalyticGap (Qb b - Pb) (8 * (s : ℝ) ^ 2 * D) := by
      have hent : ∀ x z, ‖(Qb b - Pb) x z‖ ≤ if Sq b x ∧ Sq b z then 8 * D else 0 := by
        intro x z
        simp only [hQb, hPb, Matrix.sub_apply, of_apply]
        split_ifs with h
        · exact hentry x z h.1 h.2
        · simp
      refine patch_schur (fun x => ?_) (fun z => ?_)
      · calc ∑ z, ‖(Qb b - Pb) x z‖ ≤ ∑ z, (if Sq b z then 8 * D else 0) :=
              Finset.sum_le_sum fun z _ => (hent x z).trans (by
                split_ifs with h1 h2 h2 <;> first | exact le_rfl | exact absurd h1.2 h2 | linarith)
          _ = (s : ℝ) ^ 2 * (8 * D) := by
              rw [← Finset.sum_filter, Finset.sum_const, hcard' b, nsmul_eq_mul]; push_cast; ring
          _ = 8 * (s : ℝ) ^ 2 * D := by ring
      · calc ∑ x, ‖(Qb b - Pb) x z‖ ≤ ∑ x, (if Sq b x then 8 * D else 0) :=
              Finset.sum_le_sum fun x _ => (hent x z).trans (by
                split_ifs with h1 h2 h2 <;> first | exact le_rfl | exact absurd h1.1 h2 | linarith)
          _ = (s : ℝ) ^ 2 * (8 * D) := by
              rw [← Finset.sum_filter, Finset.sum_const, hcard' b, nsmul_eq_mul]; push_cast; ring
          _ = 8 * (s : ℝ) ^ 2 * D := by ring
    have e2 : Qb b = Pb + (Qb b - Pb) := by abel
    rw [e2]
    exact patch_gap_add hδ0 (by positivity) hP1 hR
  have hloc : AnalyticGap (((s ^ 2 : ℕ) : ℂ)⁻¹ • ∑ b, Qb b) (δ + 8 * (s : ℝ) ^ 2 * D) :=
    patch_local (by positivity) hcard
      (fun b x z h => by simp only [hQb, of_apply, ite_eq_right_iff]; exact fun h' => absurd h'.1 h)
      (fun b x z h => by simp only [hQb, of_apply, ite_eq_right_iff]; exact fun h' => absurd h'.2 h)
      hcomp
  -- the defect of the localization
  set E := Qh - ((s ^ 2 : ℕ) : ℂ)⁻¹ • ∑ b, Qb b with hE
  have hEentry : ∀ x z, ‖E x z‖ ≤
      32 * Z / s * ((torusDist x z : ℝ) * Real.exp (-(2 * θ) * (torusDist x z : ℝ))) := by
    intro x z
    set c := (Finset.univ.filter (fun b => Sq b x ∧ Sq b z)).card with hc
    have hEx : E x z = Qh x z * (1 - ((c : ℝ) / (s : ℝ) ^ 2 : ℝ)) := by
      rw [hc]
      simp only [hE, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, hQb, of_apply,
        smul_eq_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      push_cast
      field_simp
    -- the count factorizes
    set c₁ := (Finset.univ.filter (fun t : ZMod L => (x.1 - t).val < s ∧ (z.1 - t).val < s)).card
    set c₂ := (Finset.univ.filter (fun t : ZMod L => (x.2 - t).val < s ∧ (z.2 - t).val < s)).card
    have hcc : c = c₁ * c₂ := by
      have e : Finset.univ.filter (fun b => Sq b x ∧ Sq b z) =
          (Finset.univ.filter (fun t : ZMod L => (x.1 - t).val < s ∧ (z.1 - t).val < s)) ×ˢ
            (Finset.univ.filter (fun t : ZMod L => (x.2 - t).val < s ∧ (z.2 - t).val < s)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hSq]
        tauto
      rw [hc, e, Finset.card_product]
    have hc1 := patch_card_pair_ge hsL x.1 z.1
    have hc2 := patch_card_pair_ge hsL x.2 z.2
    have hc1' : c₁ ≤ s := (Finset.card_le_card (Finset.monotone_filter_right _
      fun t _ h => h.1)).trans (patch_card_sub hsL x.1).le
    have hc2' : c₂ ≤ s := (Finset.card_le_card (Finset.monotone_filter_right _
      fun t _ h => h.1)).trans (patch_card_sub hsL x.2).le
    have hfr : |1 - (c : ℝ) / (s : ℝ) ^ 2| ≤ 2 * (torusDist x z : ℝ) / s := by
      rw [hcc]
      push_cast
      have := patch_frac (s := (s : ℝ)) (c₁ := c₁) (c₂ := c₂) (d₁ := cyclicDist x.1 z.1)
        (d₂ := cyclicDist x.2 z.2) hs0 (by exact_mod_cast hc1) (by exact_mod_cast hc2)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hc1')
        (by exact_mod_cast hc2')
      simpa [torusDist, Nat.cast_max] using this
    have hQx : ‖Qh x z‖ ≤ 16 * Z * Real.exp (-(2 * θ) * (torusDist x z : ℝ)) := by
      have e3 : Qh x z = (β : ℂ) * (green H β νh x z * green H β νh x z) := by
        simp only [hQh, qMix, of_apply]; ring
      rw [e3, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      have hg := hĜ x z
      have hg0 := norm_nonneg (green H β νh x z)
      have hexp : Real.exp (-(2 * θ) * (torusDist x z : ℝ)) =
          Real.exp (-θ * (torusDist x z : ℝ)) * Real.exp (-θ * (torusDist x z : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      have hβ1 : β⁻¹ ≤ Z := hβZ
      calc β * (‖green H β νh x z‖ * ‖green H β νh x z‖)
          ≤ β * ((4 / β * Real.exp (-θ * (torusDist x z : ℝ))) *
              (4 / β * Real.exp (-θ * (torusDist x z : ℝ)))) := by gcongr
        _ = 16 * β⁻¹ * (Real.exp (-θ * (torusDist x z : ℝ)) *
              Real.exp (-θ * (torusDist x z : ℝ))) := by field_simp; ring
        _ ≤ 16 * Z * (Real.exp (-θ * (torusDist x z : ℝ)) *
              Real.exp (-θ * (torusDist x z : ℝ))) := by gcongr
    rw [hEx, norm_mul]
    have e4 : ‖((1 - (c : ℝ) / (s : ℝ) ^ 2 : ℝ) : ℂ)‖ = |1 - (c : ℝ) / (s : ℝ) ^ 2| :=
      Complex.norm_real _
    rw [show ((1 : ℂ) - ((c : ℝ) / (s : ℝ) ^ 2 : ℝ)) = ((1 - (c : ℝ) / (s : ℝ) ^ 2 : ℝ) : ℂ) by
      push_cast; ring, e4]
    calc ‖Qh x z‖ * |1 - (c : ℝ) / (s : ℝ) ^ 2|
        ≤ (16 * Z * Real.exp (-(2 * θ) * (torusDist x z : ℝ))) *
            (2 * (torusDist x z : ℝ) / s) :=
          mul_le_mul hQx hfr (abs_nonneg _) (by positivity)
      _ = 32 * Z / s * ((torusDist x z : ℝ) * Real.exp (-(2 * θ) * (torusDist x z : ℝ))) := by
          ring
  have hsum : ∀ x : Site L, ∑ z, (torusDist x z : ℝ) * Real.exp (-(2 * θ) * (torusDist x z : ℝ))
      ≤ 8 * (Z ^ 8 + 1) ^ 3 := by
    intro x
    have h := patch_sum_dist_exp (by positivity : 0 < 2 * θ) x
    have e5 : (1 + 2 * θ / 2) / (2 * θ / 2) = Z ^ 8 + 1 := by
      rw [hθ]; field_simp
    rw [e5] at h
    linarith
  have hconst : 32 * Z / s * (8 * (Z ^ 8 + 1) ^ 3) ≤ 257 * Z ^ 25 / s := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs0]
    have ht : (3 : ℝ) ^ 8 ≤ Z ^ 8 := pow_le_pow_left₀ (by norm_num) hZ 8
    have e6 : Z ^ 25 = Z * (Z ^ 8) ^ 3 := by ring
    rw [e6]
    set t := Z ^ 8
    have h1 : 256 * (t + 1) ^ 3 ≤ 257 * t ^ 3 := by nlinarith [sq_nonneg t, mul_pos hZ0 hZ0]
    nlinarith
  have hEgap : AnalyticGap E (257 * Z ^ 25 / s) := by
    refine patch_schur (fun x => ?_) (fun z => ?_)
    · calc ∑ z, ‖E x z‖ ≤ ∑ z, 32 * Z / s *
            ((torusDist x z : ℝ) * Real.exp (-(2 * θ) * (torusDist x z : ℝ))) :=
            Finset.sum_le_sum fun z _ => hEentry x z
        _ = 32 * Z / s * ∑ z, (torusDist x z : ℝ) * Real.exp (-(2 * θ) * (torusDist x z : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 32 * Z / s * (8 * (Z ^ 8 + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left (hsum x) (by positivity)
        _ ≤ _ := hconst
    · calc ∑ x, ‖E x z‖ ≤ ∑ x, 32 * Z / s *
            ((torusDist z x : ℝ) * Real.exp (-(2 * θ) * (torusDist z x : ℝ))) :=
            Finset.sum_le_sum fun x _ => by rw [patch_torusDist_comm z x]; exact hEentry x z
        _ = 32 * Z / s * ∑ x, (torusDist z x : ℝ) * Real.exp (-(2 * θ) * (torusDist z x : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 32 * Z / s * (8 * (Z ^ 8 + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left (hsum z) (by positivity)
        _ ≤ _ := hconst
  have e7 : Qh = ((s ^ 2 : ℕ) : ℂ)⁻¹ • (∑ b, Qb b) + E := by rw [hE]; abel
  rw [e7]
  exact patch_gap_add (by positivity) (by positivity) hloc hEgap

/-! ### Resolvents at nearby fields -/

section Nearby

variable {l : ℕ} [NeZero l]

/-- The first resolvent identity `G(u) − G(v) = β G(u) diag (u − v) G(v)`. -/
private lemma patch_resolvent_sub {H : Matrix (Site l) (Site l) ℂ} (β : ℝ) {u v : Site l → ℂ}
    (hu : IsUnit (fieldPencil H 0 β u).det) (hv : IsUnit (fieldPencil H 0 β v).det) :
    green H β u - green H β v =
      (β : ℂ) • (green H β u * diagonal (u - v) * green H β v) := by
  have h1 : green H β u * fieldPencil H 0 β u = 1 := Matrix.nonsing_inv_mul _ hu
  have h2 : fieldPencil H 0 β v * green H β v = 1 := Matrix.mul_nonsing_inv _ hv
  have h3 : fieldPencil H 0 β v - fieldPencil H 0 β u = (β : ℂ) • diagonal (u - v) := by
    ext x y
    by_cases h : x = y
    · subst h
      simp [fieldPencil]
      ring
    · simp [fieldPencil, diagonal_apply_ne _ h]
  calc green H β u - green H β v
      = green H β u * (fieldPencil H 0 β v - fieldPencil H 0 β u) * green H β v := by
        rw [mul_sub, sub_mul, mul_assoc (green H β u) (fieldPencil H 0 β v), h2, mul_one,
          h1, one_mul]
    _ = _ := by rw [h3, mul_smul_comm, smul_mul_assoc]

/-- The entries of `G(u) − G(v)` for fields with `Im ≥ 1/2` differing by at most `η`:
`|(G(u) − G(v))_xz| ≤ (16/β) η ∑_y e^{−θ d(x, y)} e^{−θ d(y, z)}`, `θ = Z^{−8}`. -/
private lemma patch_green_diff {H : Matrix (Site l) (Site l) ℂ} {β Z : ℝ} (hH : RealSym H)
    (hZ : 3 ≤ Z) (hR : RangeLe H Z) (hS : RowSumLe H Z) (hβ : 0 < β) (hβZ : β⁻¹ ≤ Z)
    {u v : Site l → ℂ} (hu : ∀ x, 1 / 2 ≤ (u x).im) (hv : ∀ x, 1 / 2 ≤ (v x).im) {η : ℝ}
    (huv : ∀ y, ‖u y - v y‖ ≤ η) (x z : Site l) :
    ‖green H β u x z - green H β v x z‖ ≤ 16 / β * η *
      ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
        Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) := by
  obtain ⟨hdu, hGu⟩ := green_decay hH hZ hR hS hβ hβZ hu
  obtain ⟨hdv, hGv⟩ := green_decay hH hZ hR hS hβ hβZ hv
  have hη : 0 ≤ η := (norm_nonneg _).trans (huv x)
  have e := congrFun (congrFun (patch_resolvent_sub (H := H) β hdu hdv) x) z
  rw [Matrix.sub_apply] at e
  rw [e, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hβ.le]
  simp only [Matrix.mul_diagonal]
  calc β * ‖∑ y, green H β u x y * (u - v) y * green H β v y z‖
      ≤ β * ∑ y, (4 / β * Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ))) * η *
          (4 / β * Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun y _ => ?_)) hβ.le
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hGu x y) (huv y) (norm_nonneg _) (by positivity))
          (hGv y z) (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
        ring

/-- The entries of `Q(u, u′) − Q(v, v′)` for fields with `Im ≥ 1/2`, `‖u − v‖_∞ ≤ η`,
`‖u′ − v′‖_∞ ≤ η′`: at most `64 Z (η + η′) ∑_y e^{−θ d(x, y)} e^{−θ d(y, z)}`. -/
private lemma patch_qMix_diff {H : Matrix (Site l) (Site l) ℂ} {β Z : ℝ} (hH : RealSym H)
    (hZ : 3 ≤ Z) (hR : RangeLe H Z) (hS : RowSumLe H Z) (hβ : 0 < β) (hβZ : β⁻¹ ≤ Z)
    {u v u' v' : Site l → ℂ} (hu : ∀ x, 1 / 2 ≤ (u x).im) (hv : ∀ x, 1 / 2 ≤ (v x).im)
    (hu' : ∀ x, 1 / 2 ≤ (u' x).im) (hv' : ∀ x, 1 / 2 ≤ (v' x).im) {η η' : ℝ}
    (huv : ∀ y, ‖u y - v y‖ ≤ η) (huv' : ∀ y, ‖u' y - v' y‖ ≤ η') (x z : Site l) :
    ‖qMix H β u u' x z - qMix H β v v' x z‖ ≤ 64 * Z * (η + η') *
      ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
        Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) := by
  set K := ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
    Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  have hη : 0 ≤ η := (norm_nonneg _).trans (huv x)
  have hη' : 0 ≤ η' := (norm_nonneg _).trans (huv' x)
  have h1 := patch_green_diff hH hZ hR hS hβ hβZ hu hv huv x z
  have h2 := patch_green_diff hH hZ hR hS hβ hβZ hu' hv' huv' x z
  have hb : ∀ {w : Site l → ℂ}, (∀ x, 1 / 2 ≤ (w x).im) → ‖green H β w x z‖ ≤ 4 / β := by
    intro w hw
    obtain ⟨-, hG⟩ := green_decay hH hZ hR hS hβ hβZ hw
    refine (hG x z).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ (torusDist x z : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (Z ^ 8)⁻¹ := by positivity
    nlinarith
  have hb1 := hb hu'
  have hb2 := hb hv
  have e : qMix H β u u' x z - qMix H β v v' x z = (β : ℂ) *
      ((green H β u x z - green H β v x z) * green H β u' x z +
        green H β v x z * (green H β u' x z - green H β v' x z)) := by
    simp only [qMix, of_apply]
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hβ1 : β⁻¹ ≤ Z := hβZ
  calc β * ‖(green H β u x z - green H β v x z) * green H β u' x z +
        green H β v x z * (green H β u' x z - green H β v' x z)‖
      ≤ β * (16 / β * η * K * (4 / β) + 4 / β * (16 / β * η' * K)) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hβ.le
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h1 hb1 (norm_nonneg _) (by positivity))
          (mul_le_mul hb2 h2 (norm_nonneg _) (by positivity))
    _ = 64 * β⁻¹ * (η + η') * K := by field_simp; ring
    _ ≤ 64 * Z * (η + η') * K := by gcongr

/-- `∑_y e^{−θ d(x, y)} ≤ 36 Z^{16}` for `θ = Z^{−8}`, `Z ≥ 3`. -/
private lemma patch_sum_exp36 {Z : ℝ} (hZ : 3 ≤ Z) (x : Site l) :
    ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) ≤ 36 * Z ^ 16 := by
  have hZ0 : 0 < Z := by linarith
  have h := patch_sum_exp (by positivity : 0 < (Z ^ 8)⁻¹) x
  have e : (1 + (Z ^ 8)⁻¹ / 2) / ((Z ^ 8)⁻¹ / 2) = 2 * Z ^ 8 + 1 := by field_simp
  rw [e] at h
  have h8 : 1 ≤ Z ^ 8 := one_le_pow₀ (by linarith)
  have : (2 * (2 * Z ^ 8 + 1)) ^ 2 ≤ 36 * Z ^ 16 := by
    have e2 : Z ^ 16 = (Z ^ 8) ^ 2 := by ring
    rw [e2]
    nlinarith
  linarith

/-- The row and column sums of `∑_y e^{−θ d(x, y)} e^{−θ d(y, z)}` are at most `(36 Z^{16})²`. -/
private lemma patch_kernel_sum {Z : ℝ} (hZ : 3 ≤ Z) :
    (∀ x : Site l, ∑ z, ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
        Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) ≤ (36 * Z ^ 16) ^ 2) ∧
      ∀ z : Site l, ∑ x, ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
        Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) ≤ (36 * Z ^ 16) ^ 2 := by
  have hS := patch_sum_exp36 (l := l) hZ
  have hS0 : (0 : ℝ) ≤ 36 * Z ^ 16 := by positivity
  refine ⟨fun x => ?_, fun z => ?_⟩
  · rw [Finset.sum_comm]
    calc ∑ y, ∑ z, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
          Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ))
        = ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
            ∑ z, Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) * (36 * Z ^ 16) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hS y) (by positivity)
      _ ≤ (36 * Z ^ 16) * (36 * Z ^ 16) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hS x) hS0
      _ = _ := by ring
  · rw [Finset.sum_comm]
    calc ∑ y, ∑ x, Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y : ℝ)) *
          Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ))
        = ∑ y, (∑ x, Real.exp (-(Z ^ 8)⁻¹ * (torusDist y x : ℝ))) *
            Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) := by
          simp only [Finset.sum_mul, patch_torusDist_comm _ (_ : Site l)]
      _ ≤ ∑ y, (36 * Z ^ 16) * Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ)) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hS y) (by positivity)
      _ ≤ (36 * Z ^ 16) * (36 * Z ^ 16) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hS0
          calc ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist y z : ℝ))
              = ∑ y, Real.exp (-(Z ^ 8)⁻¹ * (torusDist z y : ℝ)) := by
                simp only [patch_torusDist_comm _ z]
            _ ≤ _ := hS z
      _ = _ := by ring

/-- A matrix with absolute row sums at most `R` maps `‖v‖_∞ ≤ C` to `‖M v‖_∞ ≤ R C`. -/
private lemma patch_mulVec_le {M : Matrix (Site l) (Site l) ℂ} {R C : ℝ}
    (hM : ∀ x, ∑ y, ‖M x y‖ ≤ R) {v : Site l → ℂ} (hC : ∀ y, ‖v y‖ ≤ C) (x : Site l) :
    ‖(M *ᵥ v) x‖ ≤ R * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
  simp only [mulVec, dotProduct]
  calc ‖∑ y, M x y * v y‖ ≤ ∑ y, ‖M x y‖ * C :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))
    _ = (∑ y, ‖M x y‖) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ R * C := mul_le_mul_of_nonneg_right (hM x) hC0

end Nearby

/-- The contraction of Section 17.2 at a deterministic scale: under the hypotheses of
Section 17.2 with `‖Q̂‖ ≤ τ ≤ 1/2`, a radius `ρ ≤ 7/16` with `91 Z^{68} ‖F(ν̂) − ν̂‖_∞ ≤ ρ/2`
and the Lipschitz constant `91 Z^{68} · 128 Z ρ (36 Z^{16})² ≤ 1/2`, there is a host positive root
within `ρ` of the patched field with `‖Q‖ ≤ τ + 128 Z ρ (36 Z^{16})²`. -/
private lemma patch_root_core {L k n : ℕ} [NeZero L] [NeZero n] {Z β δ : ℝ} {w : ℂ}
    {H : Matrix (Site L) (Site L) ℂ} {Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ}
    {νp : Fin k × Fin k → Site n → ℂ} (hP : PatchHyp L k n Z β δ w H Hp νp) {τ ρ : ℝ}
    (hτ : AnalyticGap (qMix H β (patchField L k n νp) (patchField L k n νp)) τ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / 2) (hT0 : 91 * Z ^ 68 * (570000 * Z ^ 86 * Real.exp (-Z ^ 6)) ≤ ρ / 2)
    (hρ : ρ ≤ 7 / 16) (hLip : 91 * Z ^ 68 * (128 * Z * ρ * (36 * Z ^ 16) ^ 2) ≤ 1 / 2) :
    ∃ ν : Site L → ℂ, IsPositiveRoot H 0 β ν ∧ (∀ x, ‖ν x - patchField L k n νp x‖ ≤ ρ) ∧
      AnalyticGap (analyticQ (green H β ν) β) (τ + 128 * Z * ρ * (36 * Z ^ 16) ^ 2) := by
  obtain ⟨hZ, hβ, hβZ⟩ := hP.scale
  obtain ⟨hw, hδ0, hδ1⟩ := hP.scalar
  obtain ⟨-, -, -, hfw, him⟩ := patch_basic hP
  obtain ⟨hH, hR, hS⟩ := hP.host
  have hZ0 : 0 < Z := by linarith
  set νh := patchField L k n νp with hνh
  set Qh := qMix H β νh νh with hQh
  set S : ℝ := 36 * Z ^ 16 with hSdef
  have hρ0 : 0 ≤ ρ := by
    have : 0 ≤ 91 * Z ^ 68 * (570000 * Z ^ 86 * Real.exp (-Z ^ 6)) := by positivity
    linarith
  obtain ⟨hdetA, -, hArow⟩ := inverse_decay hH hZ hR hS hβ hβZ him him
    (patch_gap_mono hτ hτ0 hτ1)
  obtain ⟨-, hdef⟩ := patch_defect hP
  set A := 1 - Qh with hA
  have him15 : ∀ x, 15 / 16 ≤ (νh x).im := fun x => by
    have := (patch_im hw (hfw x)).1
    linarith
  set B := Metric.closedBall (0 : Site L → ℂ) ρ with hB
  have hBpt : ∀ z ∈ B, ∀ x, ‖z x‖ ≤ ρ := fun z hz x =>
    (norm_le_pi_norm z x).trans (mem_closedBall_zero_iff.1 hz)
  have himz : ∀ z ∈ B, ∀ x, 1 / 2 ≤ ((νh + z) x).im := by
    intro z hz x
    have h1 := Complex.abs_im_le_norm (z x)
    have h2 := abs_le.1 (h1.trans (hBpt z hz x))
    simp only [Pi.add_apply, Complex.add_im]
    linarith [him15 x, h2.1]
  have hdetz : ∀ z ∈ B, IsUnit (fieldPencil H 0 β (νh + z)).det := fun z hz =>
    (green_gap hH.1 hβ (himz z hz)).1
  have hKs := patch_kernel_sum (l := L) hZ
  -- the rows of `Q(ν̂ + z, ν̂ + z′) − Q̂`
  have hQrow : ∀ z ∈ B, ∀ z' ∈ B, ∀ x,
      ∑ y, ‖(qMix H β (νh + z) (νh + z') - Qh) x y‖ ≤ 128 * Z * ρ * S ^ 2 := by
    intro z hz z' hz' x
    calc ∑ y, ‖(qMix H β (νh + z) (νh + z') - Qh) x y‖
        ≤ ∑ y, 64 * Z * (ρ + ρ) * ∑ y', Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y' : ℝ)) *
            Real.exp (-(Z ^ 8)⁻¹ * (torusDist y' y : ℝ)) :=
          Finset.sum_le_sum fun y _ => patch_qMix_diff hH hZ hR hS hβ hβZ (himz z hz) him
            (himz z' hz') him (fun y' => by simpa using hBpt z hz y')
            (fun y' => by simpa using hBpt z' hz' y') x y
      _ = 64 * Z * (ρ + ρ) * ∑ y, ∑ y', Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y' : ℝ)) *
            Real.exp (-(Z ^ 8)⁻¹ * (torusDist y' y : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * Z * (ρ + ρ) * S ^ 2 := mul_le_mul_of_nonneg_left (hKs.1 x) (by positivity)
      _ = 128 * Z * ρ * S ^ 2 := by ring
  -- the map
  set T : (Site L → ℂ) → (Site L → ℂ) :=
    fun z => A⁻¹ *ᵥ (diagF H β (νh + z) - νh - Qh *ᵥ z) with hT
  have hdiff : ∀ z ∈ B, ∀ z' ∈ B,
      T z - T z' = A⁻¹ *ᵥ ((qMix H β (νh + z) (νh + z') - Qh) *ᵥ (z - z')) := by
    intro z hz z' hz'
    have h := diagF_sub hP.host.1 β (hdetz z hz) (hdetz z' hz')
    have e : (νh + z) - (νh + z') = z - z' := by abel
    rw [e] at h
    simp only [hT]
    rw [← Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_sub Qh, ← h]
    congr 1
    abel
  have hLipT : ∀ z ∈ B, ∀ z' ∈ B, ‖T z - T z'‖ ≤ 1 / 2 * ‖z - z'‖ := by
    intro z hz z' hz'
    rw [hdiff z hz z' hz']
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    have h1 : ∀ y, ‖((qMix H β (νh + z) (νh + z') - Qh) *ᵥ (z - z')) y‖ ≤
        128 * Z * ρ * S ^ 2 * ‖z - z'‖ :=
      patch_mulVec_le (hQrow z hz z' hz') (fun y => norm_le_pi_norm (z - z') y)
    calc ‖(A⁻¹ *ᵥ ((qMix H β (νh + z) (νh + z') - Qh) *ᵥ (z - z'))) x‖
        ≤ 91 * Z ^ 68 * (128 * Z * ρ * S ^ 2 * ‖z - z'‖) := patch_mulVec_le hArow h1 x
      _ = 91 * Z ^ 68 * (128 * Z * ρ * S ^ 2) * ‖z - z'‖ := by ring
      _ ≤ 1 / 2 * ‖z - z'‖ := mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
  have hT0' : ‖T 0‖ ≤ ρ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun x => ?_
    have e : T 0 = A⁻¹ *ᵥ (diagF H β νh - νh) := by
      simp only [hT, add_zero, Matrix.mulVec_zero, sub_zero]
    rw [e]
    exact (patch_mulVec_le hArow hdef x).trans hT0
  have h0B : (0 : Site L → ℂ) ∈ B := Metric.mem_closedBall_self hρ0
  have hmaps : Set.MapsTo T B B := by
    intro z hz
    rw [hB, mem_closedBall_zero_iff]
    have h1 := hLipT z hz 0 h0B
    rw [sub_zero] at h1
    have h2 := mem_closedBall_zero_iff.1 hz
    calc ‖T z‖ = ‖(T z - T 0) + T 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖T z - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖z‖ + ρ / 2 := add_le_add h1 hT0'
      _ ≤ ρ := by linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T B B) := by
    refine ⟨by norm_num,
      LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm]
    have := hLipT p.val p.property q.val q.property
    simpa using this
  obtain ⟨z, hzB, hfix, -, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontr h0B (edist_ne_top _ _)
  have hTz : T z = z := hfix
  set ν := νh + z with hν
  -- the fixed point solves `F(ν) = ν`
  have hF : diagF H β ν = ν := by
    have h1 : A *ᵥ T z = diagF H β ν - νh - Qh *ᵥ z := by
      simp only [hT]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
    rw [hTz, hA, Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    have h2 : z = diagF H β ν - νh := by
      have := congrArg (· + Qh *ᵥ z) h1
      simpa using this
    have h3 : νh + z = diagF H β ν := by rw [h2]; abel
    exact h3.symm
  refine ⟨ν, ⟨hdetz z hzB, fun x => (congrFun hF x).symm,
    fun x => by linarith [himz z hzB x]⟩, fun x => ?_, ?_⟩
  · simpa [hν] using hBpt z hzB x
  · have e : analyticQ (green H β ν) β = Qh + (qMix H β ν ν - Qh) := by
      rw [add_sub_cancel]
      ext x y
      simp only [analyticQ, qMix, of_apply]
      ring
    rw [e]
    have hE : AnalyticGap (qMix H β ν ν - Qh) (128 * Z * ρ * S ^ 2) := by
      refine patch_schur (hQrow z hzB z hzB) fun y => ?_
      calc ∑ x, ‖(qMix H β ν ν - Qh) x y‖
          ≤ ∑ x, 64 * Z * (ρ + ρ) * ∑ y', Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y' : ℝ)) *
              Real.exp (-(Z ^ 8)⁻¹ * (torusDist y' y : ℝ)) :=
            Finset.sum_le_sum fun x _ => patch_qMix_diff hH hZ hR hS hβ hβZ (himz z hzB) him
              (himz z hzB) him (fun y' => by simpa [hν] using hBpt z hzB y')
              (fun y' => by simpa [hν] using hBpt z hzB y') x y
        _ = 64 * Z * (ρ + ρ) * ∑ x, ∑ y', Real.exp (-(Z ^ 8)⁻¹ * (torusDist x y' : ℝ)) *
              Real.exp (-(Z ^ 8)⁻¹ * (torusDist y' y : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ 64 * Z * (ρ + ρ) * S ^ 2 := mul_le_mul_of_nonneg_left (hKs.2 y) (by positivity)
        _ = 128 * Z * ρ * S ^ 2 := by ring
    exact patch_gap_add hτ0 (by positivity) hτ hE

/-! ### The host root -/

/-- `C M^c e^{−b M^{600}} < η` for all large `M`. -/
private lemma patch_ev_small (C c b η : ℝ) (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ M : ℝ in Filter.atTop, C * M ^ c * Real.exp (-(b * M ^ 600)) < η := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c / 600) b hb
  have h2 : Filter.Tendsto (fun M : ℝ => M ^ 600) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have h3 := (h1.comp h2).const_mul C
  rw [mul_zero] at h3
  filter_upwards [(tendsto_order.1 h3).2 η hη, Filter.eventually_gt_atTop 0] with M h hM
  have e : (M ^ 600) ^ (c / 600) = M ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    congr 1
    push_cast
    ring
  simp only [Function.comp_apply] at h
  rw [e] at h
  calc C * M ^ c * Real.exp (-(b * M ^ 600)) = C * (M ^ c * Real.exp (-b * M ^ 600)) := by
        rw [neg_mul]; ring
    _ < η := h

/-- `C Z^m e^{−b Z^6} < η` for `Z = M^{100}` and all large `M`. -/
private lemma patch_ev_smallZ (C b : ℝ) (m : ℕ) {η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ M : ℝ in Filter.atTop, C * (M ^ 100) ^ m * Real.exp (-(b * (M ^ 100) ^ 6)) < η := by
  filter_upwards [patch_ev_small C ((100 * m : ℕ) : ℝ) b η hb hη] with M h
  rw [Real.rpow_natCast] at h
  rw [← pow_mul, ← pow_mul]
  simpa using h

/-- The host root at one fixed `M ≥ 2` satisfying the finitely many inequalities of
Section 17.2 at `Z = M^{100}` that make the localization bound, the contraction and the local
errors small. -/
private lemma patch_host_fixed {B₀ ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hM2 : 2 ≤ M)
    (h1 : 21 ≤ M ^ (B₀ - 4000)) (h2 : 5140 * M ^ (2500 - B₀) < ε / 4)
    (h3 : 285000 * M ^ (2 * B₀ + 8600) * Real.exp (-(1 * M ^ 600)) < ε / 4)
    (h4 : 128 * 103740000 * 1296 * (M ^ 100) ^ 187 * Real.exp (-(1 * (M ^ 100) ^ 6)) < ε / 4)
    (h5 : 103740000 * (M ^ 100) ^ 154 * Real.exp (-(1 * (M ^ 100) ^ 6)) < ε / 2)
    (h6 : 91 * 128 * 103740000 * 1296 * (M ^ 100) ^ 255 * Real.exp (-(1 * (M ^ 100) ^ 6)) <
      1 / 2)
    (h7 : 103740000 * (M ^ 100) ^ 154 * Real.exp (-(1 / 2 * (M ^ 100) ^ 6)) < 1 / 2)
    (h8 : 2200 * (M ^ 100) ^ 69 * Real.exp (-(1 / 2 * (M ^ 100) ^ 6)) < 1 / 2)
    (L : ℕ) [NeZero L] (k : ℕ) (hk : k = tileCount L (tileTarget M B₀)) (hk4 : 4 ≤ k)
    (n : ℕ) [NeZero n] (hn : n = 6 * tileLen L k) (β : ℝ) (hβ : 0 < β) (hβZ : β⁻¹ ≤ M ^ 100)
    (w : ℂ) (hw : w.im = 1) (H : Matrix (Site L) (Site L) ℂ)
    (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ) (νp : Fin k × Fin k → Site n → ℂ)
    (hH : RealSym H) (hR : RangeLe H (M ^ 100)) (hS : RowSumLe H (M ^ 100))
    (hprim : ∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) (M ^ 100) ∧ RowSumLe (Hp a) (M ^ 100))
    (hag : ∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
        Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) =
          H x z)
    (hroot : ∀ a, IsPositiveRoot (Hp a) 0 β (νp a) ∧
      (∀ x, ‖νp a x - w‖ ≤ min (ε / 4) (1 / 16)) ∧
        AnalyticGap (analyticQ (green (Hp a) β (νp a)) β) (min (ε / 4) (1 / 16))) :
    ∃ ν : Site L → ℂ, IsPositiveRoot H 0 β ν ∧ (∀ x, ‖ν x - w‖ ≤ ε) ∧
      AnalyticGap (analyticQ (green H β ν) β) ε ∧
      (∀ x, ‖ν x - patchField L k n νp x‖ ≤ Real.exp (-(M ^ 100) ^ 5)) ∧
      ∀ (a : Fin k × Fin k) (x : Site L),
        NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
          ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  set Z := M ^ 100 with hZdef
  have hZ2 : 2 ≤ Z := by
    calc (2 : ℝ) ≤ 2 ^ 100 := by norm_num
      _ ≤ M ^ 100 := pow_le_pow_left₀ (by norm_num) hM2 100
  have hZ3 : 3 ≤ Z := by
    calc (3 : ℝ) ≤ 2 ^ 100 := by norm_num
      _ ≤ M ^ 100 := pow_le_pow_left₀ (by norm_num) hM2 100
  have hZ0 : 0 < Z := by linarith
  set δ := min (ε / 4) (1 / 16) with hδ
  have hδ0 : 0 ≤ δ := le_min (by linarith) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
  -- the tile length
  set A : ℝ := M ^ B₀ with hAdef
  have hA0 : 0 < A := Real.rpow_pos_of_pos hM0 _
  have hM4000 : 1 ≤ M ^ 4000 := one_le_pow₀ hM1
  have hAsplit : A = M ^ 4000 * M ^ (B₀ - 4000) := by
    rw [hAdef, ← Real.rpow_natCast, ← Real.rpow_add hM0]
    congr 1
    push_cast
    ring
  have hA21 : 21 * M ^ 4000 ≤ A := by
    rw [hAsplit]
    nlinarith
  have hA20 : 20 ≤ A := by linarith
  set N₀ := tileTarget M B₀ with hN₀def
  have hN₀1 : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hA0).ne'
  obtain ⟨hN₀N, -, -, hN5⟩ := tileLen_bounds hN₀1 hk hk4
  have hAN₀ : A ≤ N₀ := Nat.le_ceil A
  have hN₀A : (N₀ : ℝ) < A + 1 := Nat.ceil_lt_add_one hA0.le
  set N := tileLen L k with hNdef
  have hAN : A ≤ N := hAN₀.trans (by exact_mod_cast hN₀N)
  have hNA : (N : ℝ) < 5 * (A + 1) / 4 := by
    have : (4 * N : ℝ) < 5 * N₀ := by exact_mod_cast hN5
    linarith
  have hZ40 : Z ^ 40 = M ^ 4000 := by rw [hZdef, ← pow_mul]
  have hP : PatchHyp L k n Z β δ w H Hp νp :=
    { scale := ⟨hZ3, hβ, hβZ⟩
      scalar := ⟨hw, hδ0, hδ16⟩
      cover := ⟨hk4, hn, by rw [hZ40]; linarith⟩
      host := ⟨hH, hR, hS⟩
      prim := hprim
      agree := hag
      root := hroot }
  -- the localization bound
  set s := N / 10 with hsdef
  set D : ℝ := 570000 * Z ^ 86 * Real.exp (-Z ^ 6) with hD
  have hD0 : 0 ≤ D := by positivity
  have hs20 : A / 20 ≤ (s : ℝ) := by
    have := patch_div_ge N 10 (by norm_num)
    push_cast at this
    linarith
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs20
  have hs8 : (s : ℝ) ≤ (A + 1) / 8 := by
    have : (s : ℝ) ≤ (N : ℝ) / 10 := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := 10)
      simpa using this
    linarith
  have hZ6 : Z ^ 6 = M ^ 600 := by rw [hZdef, ← pow_mul]
  have hτa : 257 * Z ^ 25 / s ≤ ε / 4 := by
    have hZ25 : Z ^ 25 = M ^ (2500 : ℝ) := by
      rw [hZdef, ← pow_mul, ← Real.rpow_natCast]; norm_num
    have e : M ^ (2500 - B₀) = M ^ (2500 : ℝ) / A := Real.rpow_sub hM0 _ _
    rw [div_le_iff₀ hs0]
    have hpos : 0 ≤ 257 * Z ^ 25 := by positivity
    have : 257 * Z ^ 25 * 20 ≤ ε / 4 * A := by
      rw [hZ25]
      have h2' : 5140 * (M ^ (2500 : ℝ) / A) < ε / 4 := by rw [← e]; exact h2
      rw [mul_div_assoc', div_lt_iff₀ hA0] at h2'
      linarith
    nlinarith
  have hτb : 8 * (s : ℝ) ^ 2 * D ≤ ε / 4 := by
    have hs2 : (s : ℝ) ^ 2 ≤ ((A + 1) / 8) ^ 2 := pow_le_pow_left₀ hs0.le hs8 2
    have hA2 : ((A + 1) / 8) ^ 2 ≤ A ^ 2 / 16 := by nlinarith
    have eA : A ^ 2 * Z ^ 86 = M ^ (2 * B₀ + 8600) := by
      have eA2 : A ^ 2 = M ^ (2 * B₀) := by
        rw [hAdef, ← Real.rpow_natCast (M ^ B₀) 2, ← Real.rpow_mul hM0.le]
        congr 1
        push_cast
        ring
      have eZ86 : Z ^ 86 = M ^ (8600 : ℝ) := by
        rw [hZdef, ← pow_mul, ← Real.rpow_natCast]
        norm_num
      rw [eA2, eZ86, ← Real.rpow_add hM0]
    have h3' : 285000 * (A ^ 2 * Z ^ 86) * Real.exp (-Z ^ 6) < ε / 4 := by
      rw [eA, hZ6]
      simpa using h3
    calc 8 * (s : ℝ) ^ 2 * D ≤ 8 * (A ^ 2 / 16) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs2.trans hA2) (by norm_num))
            hD0
      _ = 285000 * (A ^ 2 * Z ^ 86) * Real.exp (-Z ^ 6) := by rw [hD]; ring
      _ ≤ ε / 4 := h3'.le
  set τ := δ + 8 * (s : ℝ) ^ 2 * D + 257 * Z ^ 25 / s with hτdef
  have hτ := patch_gap hP
  have hτ0 : 0 ≤ τ := by positivity
  have hτε : τ ≤ δ + ε / 2 := by rw [hτdef]; linarith
  -- the contraction radius
  set ρ := 2 * (91 * Z ^ 68 * D) with hρdef
  have hρe : ρ = 103740000 * Z ^ 154 * Real.exp (-Z ^ 6) := by rw [hρdef, hD]; ring
  have hρε : ρ ≤ ε / 2 := by
    rw [hρe]
    have := h5
    simp only [one_mul] at this
    exact this.le
  have hLip : 91 * Z ^ 68 * (128 * Z * ρ * (36 * Z ^ 16) ^ 2) ≤ 1 / 2 := by
    have e : 91 * Z ^ 68 * (128 * Z * ρ * (36 * Z ^ 16) ^ 2) =
        91 * 128 * 103740000 * 1296 * Z ^ 255 * Real.exp (-(1 * Z ^ 6)) := by
      rw [hρe, one_mul]; ring
    rw [e]
    exact h6.le
  have hE2 : 128 * Z * ρ * (36 * Z ^ 16) ^ 2 ≤ ε / 4 := by
    have e : 128 * Z * ρ * (36 * Z ^ 16) ^ 2 =
        128 * 103740000 * 1296 * Z ^ 187 * Real.exp (-(1 * Z ^ 6)) := by
      rw [hρe, one_mul]; ring
    rw [e]
    exact h4.le
  have hlocal : ρ + 2200 * Z ^ 69 * Real.exp (-Z ^ 6) ≤ Real.exp (-Z ^ 5) := by
    have eh : Real.exp (-Z ^ 6) = Real.exp (-(1 / 2 * Z ^ 6)) * Real.exp (-(1 / 2 * Z ^ 6)) := by
      rw [← Real.exp_add]; ring_nf
    have h56 : Real.exp (-(1 / 2 * Z ^ 6)) ≤ Real.exp (-Z ^ 5) := by
      apply Real.exp_le_exp.2
      have e6 : Z ^ 6 = Z * Z ^ 5 := by ring
      have : 0 ≤ Z ^ 5 := by positivity
      nlinarith
    have hE := (Real.exp_pos (-(1 / 2 * Z ^ 6))).le
    rw [hρe, eh]
    calc 103740000 * Z ^ 154 * (Real.exp (-(1 / 2 * Z ^ 6)) * Real.exp (-(1 / 2 * Z ^ 6))) +
          2200 * Z ^ 69 * (Real.exp (-(1 / 2 * Z ^ 6)) * Real.exp (-(1 / 2 * Z ^ 6)))
        = (103740000 * Z ^ 154 * Real.exp (-(1 / 2 * Z ^ 6)) +
            2200 * Z ^ 69 * Real.exp (-(1 / 2 * Z ^ 6))) * Real.exp (-(1 / 2 * Z ^ 6)) := by
          ring
      _ ≤ (1 / 2 + 1 / 2) * Real.exp (-(1 / 2 * Z ^ 6)) :=
          mul_le_mul_of_nonneg_right (add_le_add h7.le h8.le) hE
      _ ≤ Real.exp (-Z ^ 5) := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  obtain ⟨ν, hν, hclose, hgap⟩ := patch_root_core hP hτ hτ0 (by linarith) (by rw [hρdef]; linarith)
    (by linarith) hLip
  obtain ⟨-, -, -, hfw, -⟩ := patch_basic hP
  have hloc0 : Real.exp (-Z ^ 6) * (2200 * Z ^ 69) ≥ 0 := by positivity
  refine ⟨ν, hν, fun x => ?_, ?_, fun x => (hclose x).trans (by linarith), fun a x hx => ?_⟩
  · calc ‖ν x - w‖ = ‖(ν x - patchField L k n νp x) + (patchField L k n νp x - w)‖ := by
          congr 1; ring
      _ ≤ ‖ν x - patchField L k n νp x‖ + ‖patchField L k n νp x - w‖ := norm_add_le _ _
      _ ≤ ρ + δ := add_le_add (hclose x) (hfw x)
      _ ≤ ε := by linarith
  · exact patch_gap_mono hgap (by positivity) (by linarith)
  · calc ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖
        = ‖(ν x - patchField L k n νp x) +
            (patchField L k n νp x - νp a (primEmb L k n (a.1.val, a.2.val) x))‖ := by
          congr 1; ring
      _ ≤ ‖ν x - patchField L k n νp x‖ +
            ‖patchField L k n νp x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ :=
          norm_add_le _ _
      _ ≤ ρ + 2200 * Z ^ 69 * Real.exp (-Z ^ 6) := add_le_add (hclose x) (patch_near hP a x hx)
      _ ≤ Real.exp (-Z ^ 5) := hlocal


/-- The host root of Section 17.2 in the constant order of Lemma 13 [as:entrance]: for
`B₀ > 4000` and `ε ∈ (0, 1/2]` there is `M₀` such that primary positive roots within
`δ = min(ε/4, 1/16)` of `w` with `‖Q‖ ≤ δ` give a host positive root within `ε` of `w` with
`‖Q‖ ≤ ε`, within `e^{−Z^5}` (`Z = M^{100}`) of the patched field, and within `e^{−Z^5}` of the
primary root of `a` on the `N_tile/3` neighbourhood of every tile `a`. -/
theorem host_root (B₀ : ℝ) (hB₀ : 4000 < B₀) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : ℕ) [NeZero L] (k : ℕ), k = tileCount L (tileTarget M B₀) →
      4 ≤ k → ∀ (n : ℕ) [NeZero n], n = 6 * tileLen L k →
      ∀ β : ℝ, 0 < β → β⁻¹ ≤ M ^ 100 → ∀ w : ℂ, w.im = 1 →
      ∀ (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
        (νp : Fin k × Fin k → Site n → ℂ),
      RealSym H → RangeLe H (M ^ 100) → RowSumLe H (M ^ 100) →
      (∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) (M ^ 100) ∧ RowSumLe (Hp a) (M ^ 100)) →
      (∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
        Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) =
          H x z) →
      (∀ a, IsPositiveRoot (Hp a) 0 β (νp a) ∧ (∀ x, ‖νp a x - w‖ ≤ min (ε / 4) (1 / 16)) ∧
        AnalyticGap (analyticQ (green (Hp a) β (νp a)) β) (min (ε / 4) (1 / 16))) →
      ∃ ν : Site L → ℂ, IsPositiveRoot H 0 β ν ∧ (∀ x, ‖ν x - w‖ ≤ ε) ∧
        AnalyticGap (analyticQ (green H β ν) β) ε ∧
        (∀ x, ‖ν x - patchField L k n νp x‖ ≤ Real.exp (-(M ^ 100) ^ 5)) ∧
        ∀ (a : Fin k × Fin k) (x : Site L),
          NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
            ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5) := by
  obtain ⟨hε0, hε1⟩ := hε
  have hB4 : 0 < B₀ - 4000 := by linarith
  have hB25 : 0 < B₀ - 2500 := by linarith
  -- the conditions on `M`
  have ev1 : ∀ᶠ M : ℝ in Filter.atTop, (21 : ℝ) ≤ M ^ (B₀ - 4000) :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop hB4) 21
  have ev2 : ∀ᶠ M : ℝ in Filter.atTop, 5140 * M ^ (2500 - B₀) < ε / 4 := by
    have h := (tendsto_rpow_neg_atTop hB25).const_mul 5140
    rw [mul_zero] at h
    filter_upwards [(tendsto_order.1 h).2 (ε / 4) (by linarith)] with M hM
    rwa [show 2500 - B₀ = -(B₀ - 2500) by ring]
  have ev3 := patch_ev_small 285000 (2 * B₀ + 8600) 1 (ε / 4) one_pos (by linarith)
  have ev4 := patch_ev_smallZ (128 * 103740000 * 1296) 1 187 one_pos
    (by linarith : 0 < ε / 4)
  have ev5 := patch_ev_smallZ 103740000 1 154 one_pos (by linarith : 0 < ε / 2)
  have ev6 := patch_ev_smallZ (91 * 128 * 103740000 * 1296) 1 255 one_pos
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ev7 := patch_ev_smallZ 103740000 (1 / 2) 154 (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ev8 := patch_ev_smallZ 2200 (1 / 2) 69 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop (2 : ℝ)).and
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and (ev7.and ev8))))))))
  refine ⟨max M₁ 2, lt_of_lt_of_le (by norm_num) (le_max_right M₁ 2), ?_⟩
  intro M hM L _ k hk hk4 n _ hn β hβ hβZ w hw H Hp νp hH hR hS hprim hag hroot
  obtain ⟨hM2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hM₁ M ((le_max_left _ _).trans hM)
  exact patch_host_fixed hε0 hε1 hM2 h1 h2 h3 h4 h5 h6 h7 h8 L k hk hk4 n hn β hβ hβZ w hw H Hp
    νp hH hR hS hprim hag hroot

end Anderson2D.Host
