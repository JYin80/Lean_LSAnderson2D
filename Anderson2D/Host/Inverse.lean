module

public import Anderson2D.Host.Resolvent

/-!
# The inverse of `I − Q` and the perturbation step

The decay and the row sums of `(I − Q(u, v))⁻¹` under the hypotheses of the local decay (17.4)
and `‖Q(u, v)‖ ≤ 1/2` (17.5), and the change of `Q(u, ·)` near a positive root (Section 17.2).
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-! ### The torus distance -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma inverse_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma inverse_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private lemma inverse_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [inverse_cyclicDist_eq, inverse_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private lemma inverse_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [inverse_cyclicDist_eq, inverse_cyclicDist_eq, inverse_cyclicDist_eq]
  have h := inverse_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The torus distance is symmetric. -/
private lemma inverse_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, inverse_cyclicDist_comm x.1, inverse_cyclicDist_comm x.2]

/-- The triangle inequality for the torus distance. -/
private lemma inverse_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := inverse_cyclicDist_triangle x.1 y.1 z.1
  have h2 := inverse_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The distance to a fixed site changes by at most the distance between the two sites. -/
private lemma inverse_dist_lipschitz (x y z : Site l) :
    |(torusDist x z : ℝ) - torusDist y z| ≤ torusDist x y := by
  have h1 := inverse_torusDist_triangle x y z
  have h2 := inverse_torusDist_triangle y x z
  rw [inverse_torusDist_comm y x] at h2
  have h1' : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h1
  have h2' : (torusDist y z : ℝ) ≤ torusDist x y + torusDist x z := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-! ### Sums of decaying weights -/

/-- A nonnegative function of the cyclic distance to `a`, summed over the cycle, is at most twice
its sum over `0, …, l − 1`. -/
private lemma inverse_sum_cyclic {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (a : ZMod l) :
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
private lemma inverse_one_sub_exp {s : ℝ} (hs : 0 < s) :
    s / (1 + s) ≤ 1 - Real.exp (-s) := by
  have h1 : Real.exp (-s) * (1 + s) ≤ 1 := by
    have h2 := Real.add_one_le_exp s
    have h3 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-s)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `∑_{k < n} e^{−sk} ≤ (1 + s)/s` for `s > 0`. -/
private lemma inverse_geom0 {s : ℝ} (hs : 0 < s) (n : ℕ) :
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
  exact inv_anti₀ (by positivity) (inverse_one_sub_exp hs)

/-- `∑_{k < n} k e^{−sk} ≤ ((1 + s)/s)²` for `s > 0`. -/
private lemma inverse_geom1 {s : ℝ} (hs : 0 < s) (n : ℕ) :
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
    exact inv_anti₀ (by positivity) (inverse_one_sub_exp hs)
  have hpos : 0 < 1 - r := sub_pos.2 hr1
  have h2 : r / (1 - r) ^ 2 ≤ ((1 - r)⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right hr1.le (by positivity)
  exact h2.trans (pow_le_pow_left₀ (by positivity) h1 2)

/-- A product of nonnegative functions of the two cyclic distances to `a`, summed over the torus,
factorizes into the two cyclic sums. -/
private lemma inverse_sum_site {g₁ g₂ : ℕ → ℝ} (h₁ : ∀ n, 0 ≤ g₁ n) (h₂ : ∀ n, 0 ≤ g₂ n)
    (a : Site l) :
    ∑ b : Site l, g₁ (cyclicDist a.1 b.1) * g₂ (cyclicDist a.2 b.2) ≤
      (2 * ∑ n ∈ Finset.range l, g₁ n) * (2 * ∑ n ∈ Finset.range l, g₂ n) := by
  rw [Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul (inverse_sum_cyclic h₁ a.1) (inverse_sum_cyclic h₂ a.2)
    (Finset.sum_nonneg fun _ _ => h₂ _)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => h₁ _))

/-- `∑_b e^{−θ d(a, b)} ≤ (2(1 + θ/2)/(θ/2))²` for `θ > 0`. -/
private lemma inverse_sum_exp {θ : ℝ} (hθ : 0 < θ) (a : Site l) :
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
  have hg := inverse_geom0 hs l
  calc _ ≤ ∑ b : Site l, Real.exp (-(θ / 2) * (cyclicDist a.1 b.1 : ℕ)) *
        Real.exp (-(θ / 2) * (cyclicDist a.2 b.2 : ℕ)) := Finset.sum_le_sum fun b _ => hpt b
    _ ≤ _ := inverse_sum_site (g₁ := fun n : ℕ => Real.exp (-(θ / 2) * n))
        (g₂ := fun n : ℕ => Real.exp (-(θ / 2) * n)) (fun _ => (Real.exp_pos _).le)
        (fun _ => (Real.exp_pos _).le) a
    _ ≤ _ := by
        rw [sq]
        have h0 : 0 ≤ ∑ n ∈ Finset.range l, Real.exp (-(θ / 2) * n) :=
          Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

/-- `∑_b d(a, b) e^{−θ d(a, b)} ≤ 2 · 2((1 + θ/2)/(θ/2))² · 2(1 + θ/2)/(θ/2)` for `θ > 0`. -/
private lemma inverse_sum_dist_exp {θ : ℝ} (hθ : 0 < θ) (a : Site l) :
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
    have hP : 0 ≤ Real.exp (-(θ / 2) * c₁) * Real.exp (-(θ / 2) * c₂) := by positivity
    calc (torusDist a b : ℝ) * Real.exp (-θ * (torusDist a b : ℝ))
        ≤ (c₁ + c₂) * (Real.exp (-(θ / 2) * c₁) * Real.exp (-(θ / 2) * c₂)) :=
          mul_le_mul h3 he (Real.exp_pos _).le (by positivity)
      _ = _ := by simp only [hg₀, hg₁]; ring
  have hs0 := inverse_geom0 hs l
  have hs1 := inverse_geom1 hs l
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
          add_le_add (inverse_sum_site h₁ h₀ a) (inverse_sum_site h₀ h₁ a)
    _ = 2 * ((2 * ∑ n ∈ Finset.range l, g₁ n) * (2 * ∑ n ∈ Finset.range l, g₀ n)) := by ring
    _ ≤ _ := by
        gcongr

/-- `|e^t − 1| ≤ |t| e^{|t|}`. -/
private lemma inverse_abs_exp_sub_one (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · have h0 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [abs_of_nonneg ht, abs_of_nonneg h0]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le]
  · have h0 : Real.exp t - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.2 ht]
    rw [abs_of_nonpos ht, abs_of_nonpos h0]
    have h1 := Real.add_one_le_exp t
    have h2 := Real.one_le_exp (by linarith : (0 : ℝ) ≤ -t)
    nlinarith

/-! ### The Euclidean norm and the Schur test -/

/-- The Euclidean norm is nonnegative. -/
private lemma inverse_l2_nonneg (f : Site l → ℂ) : 0 ≤ resolvent_l2 f := Real.sqrt_nonneg _

/-- Each value is bounded by the Euclidean norm. -/
private lemma inverse_norm_le_l2 (f : Site l → ℂ) (x : Site l) : ‖f x‖ ≤ resolvent_l2 f := by
  refine (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2 ?_
  exact Finset.single_le_sum (f := fun y => ‖f y‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)

/-- The Euclidean norm vanishes only at `0`. -/
private lemma inverse_eq_zero_of_l2 {f : Site l → ℂ} (h : resolvent_l2 f ≤ 0) : f = 0 :=
  funext fun x => norm_le_zero_iff.1 ((inverse_norm_le_l2 f x).trans h)

/-- The triangle inequality for the Euclidean norm. -/
private lemma inverse_l2_add (f g : Site l → ℂ) :
    resolvent_l2 (f + g) ≤ resolvent_l2 f + resolvent_l2 g := by
  have e : ∀ h : Site l → ℂ, resolvent_l2 h = ‖(WithLp.toLp 2 h : EuclideanSpace ℂ (Site l))‖ :=
    fun h => by rw [EuclideanSpace.norm_eq]; rfl
  simp only [e]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 g)

/-- The Euclidean norm of the negative. -/
private lemma inverse_l2_neg (f : Site l → ℂ) : resolvent_l2 (-f) = resolvent_l2 f := by
  simp [resolvent_l2]

/-- An analytic gap `q ≥ 0` bounds the Euclidean norm: `‖Q f‖ ≤ q ‖f‖`. -/
private lemma inverse_gap_l2 {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : AnalyticGap Q q) (f : Site l → ℂ) : resolvent_l2 (Q *ᵥ f) ≤ q * resolvent_l2 f := by
  rw [resolvent_l2, resolvent_l2, ← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h f)

/-- The Schur test: absolute row and column sums at most `R` give `‖E‖ ≤ R`. -/
private lemma inverse_schur {E : Matrix (Site l) (Site l) ℂ} {R : ℝ}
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

/-- The bound for an entrywise product:
`‖(a_xz b_xz)‖² ≤ (max_x ∑_z |a_xz|²)(max_z ∑_x |b_xz|²)`. -/
private lemma inverse_hadamard {M a b : Matrix (Site l) (Site l) ℂ} {Ra Cb : ℝ}
    (hM : ∀ x z, M x z = a x z * b x z) (ha : ∀ x, ∑ z, ‖a x z‖ ^ 2 ≤ Ra)
    (hb : ∀ z, ∑ x, ‖b x z‖ ^ 2 ≤ Cb) (f : Site l → ℂ) :
    ∑ x, ‖(M *ᵥ f) x‖ ^ 2 ≤ Ra * Cb * ∑ z, ‖f z‖ ^ 2 := by
  have hRa : 0 ≤ Ra := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (ha 0)
  have step1 : ∀ x, ‖(M *ᵥ f) x‖ ≤ ∑ z, ‖a x z‖ * (‖b x z‖ * ‖f z‖) := by
    intro x
    simp only [mulVec, dotProduct, hM]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [mul_assoc]
  have step2 : ∀ x, ‖(M *ᵥ f) x‖ ^ 2 ≤ Ra * ∑ z, ‖b x z‖ ^ 2 * ‖f z‖ ^ 2 := by
    intro x
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Site l))
      (r := fun z => ‖a x z‖ * (‖b x z‖ * ‖f z‖)) (f := fun z => ‖a x z‖ ^ 2)
      (g := fun z => ‖b x z‖ ^ 2 * ‖f z‖ ^ 2) (fun z _ => sq_nonneg _)
      (fun z _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun z _ => le_of_eq (by ring))
    calc ‖(M *ᵥ f) x‖ ^ 2 ≤ (∑ z, ‖a x z‖ * (‖b x z‖ * ‖f z‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (step1 x) 2
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right (ha x)
          (Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  calc ∑ x, ‖(M *ᵥ f) x‖ ^ 2 ≤ ∑ x, Ra * ∑ z, ‖b x z‖ ^ 2 * ‖f z‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => step2 x
    _ = Ra * ∑ z, ‖f z‖ ^ 2 * ∑ x, ‖b x z‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ Ra * ∑ z, ‖f z‖ ^ 2 * Cb := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hRa
        exact mul_le_mul_of_nonneg_left (hb z) (sq_nonneg _)
    _ = Ra * Cb * ∑ z, ‖f z‖ ^ 2 := by rw [← Finset.sum_mul]; ring

/-! ### The two statements -/

/-- (17.5): under the hypotheses of (17.4) for `u` and `v` and
`‖Q(u, v)‖ ≤ 1/2`, `I − Q(u, v)` is invertible, `|(I − Q)⁻¹_xz| ≤ 4 e^{−θ' d(x, z)}` with
`θ' = Z^{−34}`, and the absolute row sums of `(I − Q)⁻¹` are at most `91 Z^{68}`. -/
theorem inverse_decay {H : Matrix (Site l) (Site l) ℂ} {β Z : ℝ} (hH : RealSym H) (hZ : 3 ≤ Z)
    (hR : RangeLe H Z) (hS : RowSumLe H Z) (hβ : 0 < β) (hβZ : β⁻¹ ≤ Z) {u v : Site l → ℂ}
    (hu : ∀ x, 1 / 2 ≤ (u x).im) (hv : ∀ x, 1 / 2 ≤ (v x).im)
    (hQ : AnalyticGap (qMix H β u v) (1 / 2)) :
    IsUnit (1 - qMix H β u v).det ∧
      (∀ x z, ‖(1 - qMix H β u v)⁻¹ x z‖ ≤ 4 * Real.exp (-(Z ^ 34)⁻¹ * (torusDist x z : ℝ))) ∧
      ∀ x, ∑ z, ‖(1 - qMix H β u v)⁻¹ x z‖ ≤ 91 * Z ^ 68 := by
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  obtain ⟨-, hGu⟩ := green_decay hH hZ hR hS hβ hβZ hu
  obtain ⟨-, hGv⟩ := green_decay hH hZ hR hS hβ hβZ hv
  set Q := qMix H β u v with hQdef
  set θ : ℝ := (Z ^ 8)⁻¹ with hθ
  set θ' : ℝ := (Z ^ 34)⁻¹ with hθ'
  have hθ0 : 0 < θ := by positivity
  have hθ'0 : 0 < θ' := by positivity
  have hθθ' : θ' ≤ θ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ1 (by norm_num))
  -- the entries of `Q`
  have hQe : ∀ a b, ‖Q a b‖ ≤ 16 * Z * Real.exp (-(2 * θ) * (torusDist a b : ℝ)) := by
    intro a b
    set d : ℝ := (torusDist a b : ℝ)
    have h1 := hGu a b
    have h2 := hGv a b
    have hn : ‖Q a b‖ = β * ‖green H β u a b‖ * ‖green H β v a b‖ := by
      simp only [hQdef, qMix, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ]
    have he : Real.exp (-θ * d) * Real.exp (-θ * d) = Real.exp (-(2 * θ) * d) := by
      rw [← Real.exp_add]
      ring_nf
    have hβ1 : 16 / β ≤ 16 * Z := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hβZ (by norm_num)
    rw [hn]
    calc β * ‖green H β u a b‖ * ‖green H β v a b‖
        ≤ β * (4 / β * Real.exp (-θ * d)) * (4 / β * Real.exp (-θ * d)) := by
          gcongr
      _ = 16 / β * (Real.exp (-θ * d) * Real.exp (-θ * d)) := by
          field_simp
          norm_num
      _ ≤ 16 * Z * Real.exp (-(2 * θ) * d) := by
          rw [he]
          exact mul_le_mul_of_nonneg_right hβ1 (Real.exp_pos _).le
  -- `‖(I − Q) f‖ ≥ ‖f‖/2` and invertibility
  have hgap : ∀ f, resolvent_l2 (Q *ᵥ f) ≤ 1 / 2 * resolvent_l2 f :=
    inverse_gap_l2 (by norm_num) hQ
  have hlow : ∀ f, resolvent_l2 f ≤ 2 * resolvent_l2 ((1 - Q) *ᵥ f) := by
    intro f
    have h1 : f = (1 - Q) *ᵥ f + Q *ᵥ f := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    have h2 := inverse_l2_add ((1 - Q) *ᵥ f) (Q *ᵥ f)
    rw [← h1] at h2
    linarith [hgap f]
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨f, hf, hAf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hlow f
    rw [hAf] at h1
    have hz : resolvent_l2 (0 : Site l → ℂ) = 0 := by simp [resolvent_l2]
    rw [hz, mul_zero] at h1
    exact hf (inverse_eq_zero_of_l2 h1)
  -- the constant of the conjugation
  set K : ℝ := 2 * ((2 * ((1 + θ / 2) / (θ / 2)) ^ 2) * (2 * ((1 + θ / 2) / (θ / 2)))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hRK : 16 * Z * θ' * K ≤ 1 / 4 := by
    have hA : (1 + θ / 2) / (θ / 2) = 2 * Z ^ 8 + 1 := by
      rw [hθ]
      field_simp
    have hZ8 : 1 ≤ Z ^ 8 := one_le_pow₀ hZ1
    have hA3 : (1 + θ / 2) / (θ / 2) ≤ 3 * Z ^ 8 := by rw [hA]; linarith
    have hA0 : 0 ≤ (1 + θ / 2) / (θ / 2) := by positivity
    have hK1 : K ≤ 216 * Z ^ 24 := by
      calc K ≤ 2 * ((2 * (3 * Z ^ 8) ^ 2) * (2 * (3 * Z ^ 8))) := by
            rw [hK]
            gcongr
        _ = 216 * Z ^ 24 := by ring
    have hZ9 : (3 : ℝ) ^ 9 ≤ Z ^ 9 := pow_le_pow_left₀ (by norm_num) hZ 9
    have he : 16 * Z * θ' * (216 * Z ^ 24) = 3456 / Z ^ 9 := by
      rw [hθ']
      field_simp
      ring
    calc 16 * Z * θ' * K ≤ 16 * Z * θ' * (216 * Z ^ 24) :=
          mul_le_mul_of_nonneg_left hK1 (by positivity)
      _ = 3456 / Z ^ 9 := he
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          norm_num at hZ9
          linarith
  -- the entries of `(I − Q)⁻¹`
  have hentry : ∀ x z, ‖(1 - Q)⁻¹ x z‖ ≤ 4 * Real.exp (-θ' * (torusDist x z : ℝ)) := by
    intro x z
    set N := 1 - Q with hN
    set φ : Site l → ℝ := fun y => (torusDist y z : ℝ) with hφ
    set vt : Site l → ℂ := fun y => ((Real.exp (θ' * φ y) : ℝ) : ℂ) * N⁻¹ y z with hvt
    set E : Matrix (Site l) (Site l) ℂ :=
      of fun a b => N a b * ((Real.exp (θ' * (φ a - φ b)) - 1 : ℝ) : ℂ) with hE
    set e : Site l → ℂ := fun y => if y = z then 1 else 0 with he
    have hNE : ∀ a b, N a b + E a b = N a b * ((Real.exp (θ' * (φ a - φ b)) : ℝ) : ℂ) := by
      intro a b
      simp only [hE, of_apply]
      push_cast
      ring
    have hNM : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have hconj : N *ᵥ vt + E *ᵥ vt = e := by
      funext a
      rw [← Matrix.add_mulVec]
      have h1 : ((N + E) *ᵥ vt) a = ((Real.exp (θ' * φ a) : ℝ) : ℂ) * (N * N⁻¹) a z := by
        simp only [mulVec, dotProduct, Matrix.add_apply, hNE, hvt, Matrix.mul_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have h2 : ((Real.exp (θ' * (φ a - φ b)) : ℝ) : ℂ) * ((Real.exp (θ' * φ b) : ℝ) : ℂ) =
            ((Real.exp (θ' * φ a) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (N a b * N⁻¹ b z) * h2
      rw [h1, hNM, Matrix.one_apply]
      by_cases haz : a = z
      · subst haz
        have h0 : torusDist a a = 0 := by simp [torusDist, cyclicDist]
        simp [he, hφ, h0]
      · simp [he, haz]
    have hEbd : ∀ a b, ‖E a b‖ ≤
        16 * Z * θ' * ((torusDist a b : ℝ) * Real.exp (-θ * (torusDist a b : ℝ))) := by
      intro a b
      set d : ℝ := (torusDist a b : ℝ) with hd
      have hd0 : 0 ≤ d := Nat.cast_nonneg _
      have hEab : ‖E a b‖ ≤ ‖Q a b‖ * |Real.exp (θ' * (φ a - φ b)) - 1| := by
        by_cases hab : a = b
        · subst hab
          simp [hE]
        · have hN' : N a b = -Q a b := by simp [hN, Matrix.one_apply_ne hab]
          simp only [hE, of_apply, norm_mul, hN', norm_neg, Complex.norm_real,
            Real.norm_eq_abs, le_refl]
      have hlip : |θ' * (φ a - φ b)| ≤ θ' * d := by
        rw [abs_mul, abs_of_pos hθ'0]
        exact mul_le_mul_of_nonneg_left (inverse_dist_lipschitz a b z) hθ'0.le
      have hexp : |Real.exp (θ' * (φ a - φ b)) - 1| ≤ θ' * d * Real.exp (θ' * d) :=
        (inverse_abs_exp_sub_one _).trans
          (mul_le_mul hlip (Real.exp_le_exp.2 hlip) (Real.exp_pos _).le (by positivity))
      have hee : Real.exp (-(2 * θ) * d) * Real.exp (θ' * d) ≤ Real.exp (-θ * d) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hθθ' hd0]
      calc ‖E a b‖ ≤ ‖Q a b‖ * |Real.exp (θ' * (φ a - φ b)) - 1| := hEab
        _ ≤ (16 * Z * Real.exp (-(2 * θ) * d)) * (θ' * d * Real.exp (θ' * d)) :=
            mul_le_mul (hQe a b) hexp (abs_nonneg _) (by positivity)
        _ = 16 * Z * θ' * (d * (Real.exp (-(2 * θ) * d) * Real.exp (θ' * d))) := by ring
        _ ≤ 16 * Z * θ' * (d * Real.exp (-θ * d)) := by
            gcongr
    have hc : 0 ≤ 16 * Z * θ' := by positivity
    have hrow : ∀ a, ∑ b, ‖E a b‖ ≤ 16 * Z * θ' * K := by
      intro a
      calc ∑ b, ‖E a b‖ ≤ ∑ b, 16 * Z * θ' *
            ((torusDist a b : ℝ) * Real.exp (-θ * (torusDist a b : ℝ))) :=
            Finset.sum_le_sum fun b _ => hEbd a b
        _ = 16 * Z * θ' * ∑ b, (torusDist a b : ℝ) * Real.exp (-θ * (torusDist a b : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ 16 * Z * θ' * K := mul_le_mul_of_nonneg_left (inverse_sum_dist_exp hθ0 a) hc
    have hcol : ∀ b, ∑ a, ‖E a b‖ ≤ 16 * Z * θ' * K := by
      intro b
      calc ∑ a, ‖E a b‖ ≤ ∑ a, 16 * Z * θ' *
            ((torusDist b a : ℝ) * Real.exp (-θ * (torusDist b a : ℝ))) :=
            Finset.sum_le_sum fun a _ => by rw [inverse_torusDist_comm b a]; exact hEbd a b
        _ = 16 * Z * θ' * ∑ a, (torusDist b a : ℝ) * Real.exp (-θ * (torusDist b a : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ 16 * Z * θ' * K := mul_le_mul_of_nonneg_left (inverse_sum_dist_exp hθ0 b) hc
    have hEn : resolvent_l2 (E *ᵥ vt) ≤ 1 / 4 * resolvent_l2 vt :=
      (inverse_gap_l2 (mul_nonneg hc hK0) (inverse_schur hrow hcol) vt).trans
        (mul_le_mul_of_nonneg_right hRK (inverse_l2_nonneg _))
    have he1 : resolvent_l2 e = 1 := by
      have : ∑ y, ‖e y‖ ^ 2 = 1 := by
        have h1 : ∀ y, ‖e y‖ ^ 2 = if y = z then (1 : ℝ) else 0 := by
          intro y
          by_cases hy : y = z <;> simp [he, hy]
        simp [h1]
      rw [resolvent_l2, this, Real.sqrt_one]
    have hvt4 : resolvent_l2 vt ≤ 4 := by
      have h1 := hlow vt
      have h2 : N *ᵥ vt = e + -(E *ᵥ vt) := by
        rw [← hconj]
        abel
      have h3 := inverse_l2_add e (-(E *ᵥ vt))
      rw [← h2, inverse_l2_neg, he1] at h3
      linarith
    have hent := (inverse_norm_le_l2 vt x).trans hvt4
    have hnorm : ‖vt x‖ = Real.exp (θ' * φ x) * ‖N⁻¹ x z‖ := by
      simp only [hvt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [hnorm] at hent
    have hexp : Real.exp (-θ' * (torusDist x z : ℝ)) = (Real.exp (θ' * φ x))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      simp [hφ]
    rw [hexp, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨hdet, hentry, fun x => ?_⟩
  have hs := inverse_sum_exp hθ'0 x
  have hA : (1 + θ' / 2) / (θ' / 2) = 2 * Z ^ 34 + 1 := by
    rw [hθ']
    field_simp
  rw [hA] at hs
  have hW : 3 ≤ Z ^ 34 := by
    calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ 34 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ Z ^ 34 := pow_le_pow_left₀ (by norm_num) hZ 34
  have h68 : Z ^ 68 = (Z ^ 34) ^ 2 := by ring
  calc ∑ z, ‖(1 - Q)⁻¹ x z‖ ≤ ∑ z, 4 * Real.exp (-θ' * (torusDist x z : ℝ)) :=
        Finset.sum_le_sum fun z _ => hentry x z
    _ = 4 * ∑ z, Real.exp (-θ' * (torusDist x z : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 4 * (2 * (2 * Z ^ 34 + 1)) ^ 2 := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ 91 * Z ^ 68 := by
        rw [h68]
        nlinarith

/-- The perturbation step of Section 17.2: at a positive root `u` with `y = Im u ∈ [y₋, y₊]`, if
`|v_x − u_x| ≤ η y_x` with `0 ≤ η < 1`, then `ℋ − β[v]` is invertible and
`‖Q(u, v) − Q(u, u)‖ ≤ (y₊/y₋) η/(1 − η)`. -/
theorem qMix_perturb {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {β : ℝ} (hβ : 0 < β)
    {u v : Site l → ℂ} (hu : IsPositiveRoot H 0 β u) {ylo yhi η : ℝ} (hylo : 0 < ylo)
    (hy : ∀ x, ylo ≤ (u x).im ∧ (u x).im ≤ yhi) (hη : 0 ≤ η ∧ η < 1)
    (hv : ∀ x, ‖v x - u x‖ ≤ η * (u x).im) :
    IsUnit (fieldPencil H 0 β v).det ∧
      AnalyticGap (qMix H β u v - qMix H β u u) (yhi / ylo * (η / (1 - η))) := by
  obtain ⟨hdu, hroot, hpos⟩ := hu
  obtain ⟨hη0, hη1⟩ := hη
  -- `Im v ≥ (1 − η) Im u > 0`, so `ℋ − β[v]` is invertible
  have hvpos : ∀ x, 0 < (v x).im := by
    intro x
    have h1 : (u x).im - (v x).im ≤ ‖v x - u x‖ := by
      have h2 := Complex.abs_im_le_norm (v x - u x)
      rw [Complex.sub_im] at h2
      linarith [neg_abs_le ((v x).im - (u x).im)]
    have h3 := hv x
    have h4 := hpos x
    nlinarith
  have hdv : IsUnit (fieldPencil H 0 β v).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hH.1 hβ hvpos)
  refine ⟨hdv, ?_⟩
  set A := fieldPencil H 0 β u with hA
  set G := green H β u with hG
  set G' := green H β v with hG'
  have hGA : A * G = 1 := Matrix.mul_nonsing_inv _ hdu
  have hGA' : fieldPencil H 0 β v * G' = 1 := Matrix.mul_nonsing_inv _ hdv
  have hylo' : ∀ x, ylo ≤ (u x).im := fun x => (hy x).1
  have hyhi' : ∀ x, (u x).im ≤ yhi := fun x => (hy x).2
  have hyhi : 0 < yhi := hylo.trans_le ((hylo' 0).trans (hyhi' 0))
  -- `β ∑ y_x |t_x|² = −Im ⟨t, (ℋ − β[u]) t⟩`
  have hW : ∀ t : Site l → ℂ,
      β * ∑ x, (u x).im * ‖t x‖ ^ 2 = -(∑ x, star (t x) * (A *ᵥ t) x).im := by
    intro t
    have hAt : ∀ x, (A *ᵥ t) x = (H *ᵥ t) x - (β : ℂ) * (u x * t x) := by
      intro x
      simp [hA, fieldPencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
    have h0 : (∑ x, star (t x) * (H *ᵥ t) x).im = 0 := by
      have := hH.1.im_star_dotProduct_mulVec_self t
      simpa [dotProduct] using this
    have h1 : ∀ x, star (t x) * (A *ᵥ t) x =
        star (t x) * (H *ᵥ t) x - ((β * ‖t x‖ ^ 2 : ℝ) : ℂ) * u x := by
      intro x
      have h2 : star (t x) * t x = ((‖t x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hAt x]
      push_cast at h2 ⊢
      linear_combination (-(β : ℂ) * u x) * h2
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Complex.sub_im, h0, zero_sub, Complex.im_sum, Finset.mul_sum,
      neg_neg]
    simp only [Complex.im_ofReal_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- the column identity `β ∑_x y_x |G_xz|² = y_z` at the root
  have hcolW : ∀ z, β * ∑ x, (u x).im * ‖G x z‖ ^ 2 = (u z).im := by
    intro z
    have h := hW (fun x => G x z)
    have hAt : A *ᵥ (fun x => G x z) = fun x => if x = z then 1 else 0 := by
      funext x
      have := congrFun (congrFun hGA x) z
      rw [Matrix.one_apply, Matrix.mul_apply] at this
      simpa [mulVec, dotProduct] using this
    rw [hAt] at h
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Complex.star_def, Complex.conj_im, neg_neg] at h
    rw [h, hroot z]
    rfl
  -- the rows of `G`: `∑_z |G_xz|² ≤ y₊/(β y₋)`
  have hrowG : ∀ x, ∑ z, ‖(β : ℂ) * G x z‖ ^ 2 ≤ β * yhi / ylo := by
    intro x
    have h1 := hcolW x
    have hsym : ∀ z, G z x = G x z := fun z => root_resolvent_symm hH.1 hH.2 hdu x z
    simp_rw [hsym] at h1
    have h2 : ylo * ∑ z, ‖G x z‖ ^ 2 ≤ ∑ z, (u z).im * ‖G x z‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hylo' z) (sq_nonneg _)
    have h3 : ∑ z, ‖(β : ℂ) * G x z‖ ^ 2 = β ^ 2 * ∑ z, ‖G x z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      ring
    rw [h3, le_div_iff₀ hylo]
    have h4 := hyhi' x
    nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le]
  -- `(ℋ − β[u]) (G(v) − G(u)) = β [v − u] G(v)`
  set D := G' - G with hD
  have hAD : A * D = (β : ℂ) • (diagonal (v - u) * G') := by
    have hsplit : A = fieldPencil H 0 β v + (β : ℂ) • diagonal (v - u) := by
      ext x z
      by_cases hxz : x = z
      · subst hxz
        simp [hA, fieldPencil]
        ring
      · simp [hA, fieldPencil, diagonal_apply_ne _ hxz]
    rw [hD, Matrix.mul_sub, hGA]
    nth_rewrite 1 [hsplit]
    rw [Matrix.add_mul, hGA', Matrix.smul_mul]
    abel
  -- the columns of `G(v) − G(u)`
  have hcolD : ∀ z, ∑ x, ‖D x z‖ ^ 2 ≤ (η / (1 - η)) ^ 2 * yhi / (β * ylo) := by
    intro z
    set t : Site l → ℂ := fun x => D x z with ht
    have hAt : ∀ x, (A *ᵥ t) x = (β : ℂ) * (v x - u x) * G' x z := by
      intro x
      have := congrFun (congrFun hAD x) z
      rw [Matrix.mul_apply] at this
      simp only [Matrix.smul_apply, Matrix.diagonal_mul, Pi.sub_apply, smul_eq_mul] at this
      simp only [mulVec, dotProduct, ht]
      rw [this]
      ring
    set X := ∑ x, β * (u x).im * ‖t x‖ ^ 2 with hX
    set T := ∑ x, β * (u x).im * ‖t x‖ * ‖G x z‖ with hT
    have hY : ∑ x, β * (u x).im * ‖G x z‖ ^ 2 = (u z).im := by
      rw [← hcolW z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg hβ.le (hpos x).le) (sq_nonneg _)
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hpos x).le) (norm_nonneg _)) (norm_nonneg _)
    -- `X ≤ η (T + X)`
    have hXT : X ≤ η * (T + X) := by
      have h2 : X = β * ∑ x, (u x).im * ‖t x‖ ^ 2 := by
        rw [hX, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have h1 : X = -(∑ x, star (t x) * (A *ᵥ t) x).im := by rw [h2]; exact hW t
      have hbound : ‖∑ x, star (t x) * (A *ᵥ t) x‖ ≤ η * (T + X) := by
        refine (norm_sum_le _ _).trans ?_
        rw [hT, hX, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have hG'x : G' x z = G x z + t x := by simp [ht, hD]
        rw [norm_mul, norm_star, hAt x, hG'x, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hβ]
        have h3 := hv x
        have h4 := norm_add_le (G x z) (t x)
        calc ‖t x‖ * (β * ‖v x - u x‖ * ‖G x z + t x‖)
            ≤ ‖t x‖ * (β * (η * (u x).im) * (‖G x z‖ + ‖t x‖)) := by
              have h5 : 0 ≤ β * (η * (u x).im) := by
                have := hpos x
                positivity
              gcongr
          _ = η * (β * (u x).im * ‖t x‖ * ‖G x z‖) + η * (β * (u x).im * ‖t x‖ ^ 2) := by
              ring
      calc X = -(∑ x, star (t x) * (A *ᵥ t) x).im := h1
        _ ≤ ‖∑ x, star (t x) * (A *ᵥ t) x‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
        _ ≤ η * (T + X) := hbound
    -- `T² ≤ X y_z`
    have hTX : T ^ 2 ≤ X * (u z).im := by
      rw [← hY]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun x _ => mul_nonneg (mul_nonneg hβ.le (hpos x).le) (sq_nonneg _))
        (fun x _ => mul_nonneg (mul_nonneg hβ.le (hpos x).le) (sq_nonneg _))
        (fun x _ => le_of_eq (by ring))
    -- `(1 − η)² X ≤ η² y_z`
    have hXb : (1 - η) ^ 2 * X ≤ η ^ 2 * (u z).im := by
      rcases hX0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact mul_nonneg (sq_nonneg _) (hpos z).le
      · have h1 : (1 - η) * X ≤ η * T := by linarith
        have h2 : ((1 - η) * X) ^ 2 ≤ (η * T) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) hX0) h1 2
        have h3 : (1 - η) ^ 2 * X * X ≤ η ^ 2 * (u z).im * X := by
          nlinarith [mul_le_mul_of_nonneg_left hTX (sq_nonneg η)]
        exact le_of_mul_le_mul_right h3 h0
    have hXlo : β * ylo * ∑ x, ‖t x‖ ^ 2 ≤ X := by
      rw [Finset.mul_sum, hX]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hylo' x) hβ.le) (sq_nonneg _)
    have h1η : 0 < 1 - η := by linarith
    have hfin : β * ylo * ∑ x, ‖t x‖ ^ 2 ≤ (η / (1 - η)) ^ 2 * yhi := by
      have h1 : X ≤ η ^ 2 * (u z).im / (1 - η) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : η ^ 2 * (u z).im / (1 - η) ^ 2 ≤ (η / (1 - η)) ^ 2 * yhi := by
        rw [div_pow, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hyhi' z) (sq_nonneg _)) (by positivity)
      linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- the entrywise product bound
  intro f
  have hM : ∀ x z, (qMix H β u v - qMix H β u u) x z = (β : ℂ) * G x z * D x z := by
    intro x z
    simp only [Matrix.sub_apply, qMix, of_apply, hD, hG, hG']
    ring
  have h := inverse_hadamard (a := fun x z => (β : ℂ) * G x z) (b := D) hM hrowG hcolD f
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp

end Anderson2D.Host
