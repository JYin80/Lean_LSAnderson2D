module

public import Anderson2D.Host.Inverse
public import Anderson2D.Model.Finite

/-!
# Two tori with a common region

Chart pairs of two tori that agree with a reference torus on a common region (17.6) [as:overlap],
the comparison of their resolvents and of their positive roots, and the resolvent tails
(Section 17.2).
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Host

/-- `e` carries every ball `B(y, ρ) ⊂ U` of the reference torus onto the ball `B(e y, ρ)`,
preserving the distance to the center (Section 17.2). -/
def BallCorr {l₀ l : ℕ} (U : Set (Site l₀)) (e : Site l₀ → Site l) : Prop :=
  ∀ (y : Site l₀) (ρ : ℕ), (∀ y', torusDist y y' ≤ ρ → y' ∈ U) →
    (∀ y', torusDist y y' ≤ ρ → torusDist (e y) (e y') = torusDist y y') ∧
      ∀ w, torusDist (e y) w ≤ ρ → ∃ y', torusDist y y' ≤ ρ ∧ e y' = w

/-- Two maps of a region `U` of a reference torus into two tori identify the two domains on `U`
(the identification `J_U` of (17.6) [as:overlap]): both are injective on `U`, carry the balls
inside `U` onto balls, and the two matrices agree on `U × U`. -/
structure ChartPair {l₀ l₁ l₂ : ℕ} (U : Set (Site l₀))
    (e₁ : Site l₀ → Site l₁) (e₂ : Site l₀ → Site l₂) (H₁ : Matrix (Site l₁) (Site l₁) ℂ)
    (H₂ : Matrix (Site l₂) (Site l₂) ℂ) : Prop where
  /-- `e₁` is injective on `U`. -/
  inj₁ : Set.InjOn e₁ U
  /-- `e₂` is injective on `U`. -/
  inj₂ : Set.InjOn e₂ U
  /-- `e₁` carries the balls inside `U` onto balls. -/
  ball₁ : BallCorr U e₁
  /-- `e₂` carries the balls inside `U` onto balls. -/
  ball₂ : BallCorr U e₂
  /-- `ℋ₁(e₁ y, e₁ y') = ℋ₂(e₂ y, e₂ y')` on `U × U`. -/
  agree : ∀ y ∈ U, ∀ y' ∈ U, H₁ (e₁ y) (e₁ y') = H₂ (e₂ y) (e₂ y')

/-! ### The torus distance -/

section Dist

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma compare_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma compare_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The triangle inequality for the cyclic distance. -/
private lemma compare_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [compare_cyclicDist_eq, compare_cyclicDist_eq, compare_cyclicDist_eq]
  have h := compare_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

omit [NeZero l] in
/-- The torus distance of a site to itself vanishes. -/
private lemma compare_torusDist_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The triangle inequality for the torus distance. -/
private lemma compare_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := compare_cyclicDist_triangle x.1 y.1 z.1
  have h2 := compare_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- At most `2ρ + 1` points of a cycle lie within cyclic distance `ρ` of a point. -/
private lemma compare_card_cyclic (a : ZMod l) (ρ : ℕ) :
    (Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ)).card ≤ 2 * ρ + 1 := by
  have hinj : Set.InjOn (fun c : ZMod l => (a - c).valMinAbs)
      (Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ) : Set (ZMod l)) := by
    intro c _ c' _ h
    have h1 := congrArg (fun k : ℤ => (k : ZMod l)) h
    simp only [ZMod.coe_valMinAbs] at h1
    simpa using h1
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ),
      (a - c).valMinAbs ∈ Finset.Icc (-(ρ : ℤ)) ρ := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [compare_cyclicDist_eq] at hc
    simp only [Finset.mem_Icc]
    omega
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at h
  omega

/-- At most `(2ρ + 1)²` sites lie within distance `ρ` of a site. -/
private lemma compare_card_ball (x : Site l) (ρ : ℕ) :
    (Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ)).card ≤ (2 * ρ + 1) ^ 2 := by
  have hsub : Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ) ⊆
      (Finset.univ.filter (fun c : ZMod l => cyclicDist x.1 c ≤ ρ)) ×ˢ
        (Finset.univ.filter (fun c : ZMod l => cyclicDist x.2 c ≤ ρ)) := by
    intro z hz
    have hz' : torusDist x z ≤ ρ := (Finset.mem_filter.1 hz).2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(le_max_left _ _).trans hz', (le_max_right _ _).trans hz'⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (compare_card_cyclic _ _) (compare_card_cyclic _ _)

end Dist

/-! ### Sums of decaying weights -/

section Sums

variable {l : ℕ} [NeZero l]

/-- A nonnegative function of the cyclic distance to `a`, summed over the cycle, is at most twice
its sum over `0, …, l − 1`. -/
private lemma compare_sum_cyclic {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (a : ZMod l) :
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
private lemma compare_one_sub_exp {s : ℝ} (hs : 0 < s) :
    s / (1 + s) ≤ 1 - Real.exp (-s) := by
  have h1 : Real.exp (-s) * (1 + s) ≤ 1 := by
    have h2 := Real.add_one_le_exp s
    have h3 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-s)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `∑_{k < n} e^{−sk} ≤ (1 + s)/s` for `s > 0`. -/
private lemma compare_geom0 {s : ℝ} (hs : 0 < s) (n : ℕ) :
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
  exact inv_anti₀ (by positivity) (compare_one_sub_exp hs)

/-- `∑_b e^{−θ d(a, b)} ≤ (4/θ + 2)²` for `θ > 0`. -/
private lemma compare_sum_exp {θ : ℝ} (hθ : 0 < θ) (a : Site l) :
    ∑ b : Site l, Real.exp (-θ * (torusDist a b : ℝ)) ≤ (4 / θ + 2) ^ 2 := by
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
  have hg := compare_geom0 hs l
  have hA : (1 + θ / 2) / (θ / 2) = 2 / θ + 1 := by field_simp
  have h0 : 0 ≤ ∑ n ∈ Finset.range l, Real.exp (-(θ / 2) * n) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hS : 2 * ∑ n ∈ Finset.range l, Real.exp (-(θ / 2) * n) ≤ 4 / θ + 2 := by
    rw [hA] at hg
    have : 4 / θ = 2 * (2 / θ) := by ring
    linarith
  calc _ ≤ ∑ b : Site l, Real.exp (-(θ / 2) * (cyclicDist a.1 b.1 : ℕ)) *
        Real.exp (-(θ / 2) * (cyclicDist a.2 b.2 : ℕ)) := Finset.sum_le_sum fun b _ => hpt b
    _ = (∑ c : ZMod l, Real.exp (-(θ / 2) * (cyclicDist a.1 c : ℕ))) *
          ∑ c : ZMod l, Real.exp (-(θ / 2) * (cyclicDist a.2 c : ℕ)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ ≤ (2 * ∑ n ∈ Finset.range l, Real.exp (-(θ / 2) * n)) *
          (2 * ∑ n ∈ Finset.range l, Real.exp (-(θ / 2) * n)) :=
        mul_le_mul (compare_sum_cyclic (f := fun n : ℕ => Real.exp (-(θ / 2) * n))
          (fun _ => (Real.exp_pos _).le) a.1)
          (compare_sum_cyclic (f := fun n : ℕ => Real.exp (-(θ / 2) * n))
            (fun _ => (Real.exp_pos _).le) a.2)
          (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    _ ≤ (4 / θ + 2) ^ 2 := by
        rw [sq]
        exact mul_le_mul hS hS (by positivity) (by positivity)

/-- The tail beyond a real level `J`:
`∑_{d(a, b) > J} e^{−θ d(a, b)} ≤ e^{−θJ/2} (8/θ + 2)²` for `θ > 0`. -/
private lemma compare_tail {θ : ℝ} (hθ : 0 < θ) (a : Site l) (J : ℝ) :
    ∑ b : Site l, (if J < (torusDist a b : ℝ) then Real.exp (-θ * (torusDist a b : ℝ)) else 0) ≤
      Real.exp (-θ * J / 2) * (8 / θ + 2) ^ 2 := by
  have hpt : ∀ b : Site l,
      (if J < (torusDist a b : ℝ) then Real.exp (-θ * (torusDist a b : ℝ)) else 0) ≤
        Real.exp (-θ * J / 2) * Real.exp (-(θ / 2) * (torusDist a b : ℝ)) := by
    intro b
    split_ifs with h
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    · positivity
  have h8 : (8 / θ + 2) = 4 / (θ / 2) + 2 := by field_simp; ring
  calc _ ≤ ∑ b : Site l, Real.exp (-θ * J / 2) * Real.exp (-(θ / 2) * (torusDist a b : ℝ)) :=
        Finset.sum_le_sum fun b _ => hpt b
    _ = Real.exp (-θ * J / 2) * ∑ b : Site l, Real.exp (-(θ / 2) * (torusDist a b : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        rw [h8]
        exact mul_le_mul_of_nonneg_left (compare_sum_exp (by positivity) a) (Real.exp_pos _).le

end Sums

/-! ### The Euclidean norm and coercivity -/

section Coercive

variable {l : ℕ} [NeZero l]

/-- The Euclidean norm is the norm of `EuclideanSpace`. -/
private lemma compare_l2_eq (f : Site l → ℂ) :
    resolvent_l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The Euclidean norm is nonnegative. -/
private lemma compare_l2_nonneg (f : Site l → ℂ) : 0 ≤ resolvent_l2 f := Real.sqrt_nonneg _

/-- The square of the Euclidean norm is the sum of squares. -/
private lemma compare_l2_sq (f : Site l → ℂ) : resolvent_l2 f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The triangle inequality for the Euclidean norm. -/
private lemma compare_l2_add (f g : Site l → ℂ) :
    resolvent_l2 (f + g) ≤ resolvent_l2 f + resolvent_l2 g := by
  simp only [compare_l2_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 g)

/-- The Cauchy–Schwarz inequality `|⟨f, g⟩| ≤ ‖f‖‖g‖`. -/
private lemma compare_cs (f g : Site l → ℂ) :
    ‖∑ x, star (f x) * g x‖ ≤ resolvent_l2 f * resolvent_l2 g := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- An analytic gap `q ≥ 0` bounds the Euclidean norm: `‖Q f‖ ≤ q ‖f‖`. -/
private lemma compare_gap_l2 {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : AnalyticGap Q q) (f : Site l → ℂ) : resolvent_l2 (Q *ᵥ f) ≤ q * resolvent_l2 f := by
  rw [resolvent_l2, resolvent_l2, ← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h f)

/-- A Euclidean bound `‖Q f‖ ≤ q ‖f‖` is an analytic gap. -/
private lemma compare_gap_of_l2 {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ}
    (h : ∀ f, resolvent_l2 (Q *ᵥ f) ≤ q * resolvent_l2 f) : AnalyticGap Q q := by
  intro f
  rw [← compare_l2_sq, ← compare_l2_sq, ← mul_pow]
  exact pow_le_pow_left₀ (compare_l2_nonneg _) (h f) 2

/-- Analytic gaps add: `‖A + B‖ ≤ a + b`. -/
private lemma compare_gap_add {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : AnalyticGap A a) (hB : AnalyticGap B b) : AnalyticGap (A + B) (a + b) := by
  refine compare_gap_of_l2 fun f => ?_
  rw [Matrix.add_mulVec]
  refine (compare_l2_add _ _).trans ?_
  have h1 := compare_gap_l2 ha hA f
  have h2 := compare_gap_l2 hb hB f
  linarith

/-- An analytic gap may be enlarged: `‖Q‖ ≤ a ≤ b` gives `‖Q‖ ≤ b`. -/
private lemma compare_gap_mono {Q : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (h : AnalyticGap Q a)
    (ha : 0 ≤ a) (hab : a ≤ b) : AnalyticGap Q b := fun f =>
  (h f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- For Hermitian `ℋ`, `β > 0` and `Im u ≥ 1/2`, the pencil `ℋ − β[u]` satisfies
`‖(ℋ − β[u]) f‖ ≥ (β/2) ‖f‖`. -/
private lemma compare_coercive {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) {u : Site l → ℂ} (hu : ∀ x, 1 / 2 ≤ (u x).im) (f : Site l → ℂ) :
    β / 2 * resolvent_l2 f ≤ resolvent_l2 (fieldPencil H 0 β u *ᵥ f) := by
  set g := fieldPencil H 0 β u *ᵥ f with hg
  have hgx : ∀ x, g x = (H *ᵥ f) x - (β : ℂ) * (u x * f x) := by
    intro x
    simp [hg, fieldPencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  have hs : (∑ x, star (f x) * g x).im = -(β * ∑ x, (u x).im * ‖f x‖ ^ 2) := by
    have h0 : (∑ x, star (f x) * (H *ᵥ f) x).im = 0 := by
      have := hH.im_star_dotProduct_mulVec_self f
      simpa [dotProduct] using this
    have h1 : ∀ x, star (f x) * g x =
        star (f x) * (H *ᵥ f) x - ((β * ‖f x‖ ^ 2 : ℝ) : ℂ) * u x := by
      intro x
      have h2 : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hgx x]
      push_cast at h2 ⊢
      linear_combination (-(β : ℂ) * u x) * h2
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Complex.sub_im, h0, zero_sub, Complex.im_sum, Finset.mul_sum]
    simp only [Complex.im_ofReal_mul, neg_inj]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hlow : β / 2 * resolvent_l2 f ^ 2 ≤ ‖∑ x, star (f x) * g x‖ := by
    have h1 : -(∑ x, star (f x) * g x).im ≤ ‖∑ x, star (f x) * g x‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    rw [hs, neg_neg, Finset.mul_sum] at h1
    refine le_trans ?_ h1
    rw [compare_l2_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := mul_nonneg hβ.le (mul_nonneg (sub_nonneg.2 (hu x)) (sq_nonneg ‖f x‖))
    linarith
  have hup := compare_cs f g
  by_cases hN : resolvent_l2 f = 0
  · rw [hN, mul_zero]
    exact compare_l2_nonneg _
  · have hpos : 0 < resolvent_l2 f := lt_of_le_of_ne (compare_l2_nonneg f) (Ne.symm hN)
    refine le_of_mul_le_mul_left ?_ hpos
    calc resolvent_l2 f * (β / 2 * resolvent_l2 f) = β / 2 * resolvent_l2 f ^ 2 := by ring
      _ ≤ _ := hlow.trans hup

end Coercive


/-! ### The identification of a chart pair -/

open Classical in
/-- The identification `J_U` of (17.6) [as:overlap] of two maps of a region `U`:
`J(a, b) = 1` when `a = e₁ y` and `b = e₂ y` for some `y ∈ U`, and `J(a, b) = 0` otherwise. -/
def compare_ident {l₀ l₁ l₂ : ℕ} (U : Set (Site l₀)) (e₁ : Site l₀ → Site l₁)
    (e₂ : Site l₀ → Site l₂) : Matrix (Site l₁) (Site l₂) ℂ :=
  of fun a b => if ∃ y ∈ U, e₁ y = a ∧ e₂ y = b then 1 else 0

section Ident

variable {l₀ l₁ l₂ : ℕ} {U : Set (Site l₀)} {e₁ : Site l₀ → Site l₁} {e₂ : Site l₀ → Site l₂}

/-- The row of `J` at `e₁ y`, `y ∈ U`, is the indicator of `e₂ y`. -/
private lemma compare_ident_row (h : Set.InjOn e₁ U) {y : Site l₀} (hy : y ∈ U) (c : Site l₂) :
    compare_ident U e₁ e₂ (e₁ y) c = if c = e₂ y then 1 else 0 := by
  have hiff : (∃ y' ∈ U, e₁ y' = e₁ y ∧ e₂ y' = c) ↔ c = e₂ y := by
    constructor
    · rintro ⟨y', hy', h1, h2⟩
      rw [← h2, h hy' hy h1]
    · rintro rfl
      exact ⟨y, hy, rfl, rfl⟩
  simp only [compare_ident, of_apply, hiff]

/-- The column of `J` at `e₂ y`, `y ∈ U`, is the indicator of `e₁ y`. -/
private lemma compare_ident_col (h : Set.InjOn e₂ U) {y : Site l₀} (hy : y ∈ U) (c : Site l₁) :
    compare_ident U e₁ e₂ c (e₂ y) = if c = e₁ y then 1 else 0 := by
  have hiff : (∃ y' ∈ U, e₁ y' = c ∧ e₂ y' = e₂ y) ↔ c = e₁ y := by
    constructor
    · rintro ⟨y', hy', h1, h2⟩
      rw [← h1, h hy' hy h2]
    · rintro rfl
      exact ⟨y, hy, rfl, rfl⟩
  simp only [compare_ident, of_apply, hiff]

/-- The rows of `J` outside `e₁(U)` vanish. -/
private lemma compare_ident_row_zero {a : Site l₁} (ha : ∀ y ∈ U, e₁ y ≠ a) (c : Site l₂) :
    compare_ident U e₁ e₂ a c = 0 := by
  simp only [compare_ident, of_apply, ite_eq_right_iff]
  rintro ⟨y, hy, h1, -⟩
  exact absurd h1 (ha y hy)

/-- The columns of `J` outside `e₂(U)` vanish. -/
private lemma compare_ident_col_zero {b : Site l₂} (hb : ∀ y ∈ U, e₂ y ≠ b) (c : Site l₁) :
    compare_ident U e₁ e₂ c b = 0 := by
  simp only [compare_ident, of_apply, ite_eq_right_iff]
  rintro ⟨y, hy, -, h2⟩
  exact absurd h2 (hb y hy)

/-- The absolute row sums of `J` are at most `1`. -/
private lemma compare_ident_rowSum [NeZero l₂] (h : Set.InjOn e₁ U) (a : Site l₁) :
    ∑ c, ‖compare_ident U e₁ e₂ a c‖ ≤ 1 := by
  by_cases ha : ∃ y ∈ U, e₁ y = a
  · obtain ⟨y, hy, rfl⟩ := ha
    simp_rw [compare_ident_row h hy]
    simp [apply_ite norm]
  · push Not at ha
    simp [compare_ident_row_zero ha]

end Ident

/-! ### Entrywise bounds for products -/

/-- `∑_b |(AB)_ab| ≤ ∑_c |A_ac| ∑_b |B_cb|`. -/
private lemma compare_rowSum_mul {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (a : m) :
    ∑ b, ‖(A * B) a b‖ ≤ ∑ c, ‖A a c‖ * ∑ b, ‖B c b‖ := by
  calc ∑ b, ‖(A * B) a b‖ ≤ ∑ b, ∑ c, ‖A a c‖ * ‖B c b‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ = ∑ c, ‖A a c‖ * ∑ b, ‖B c b‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

/-- `|(A B C)_pq| ≤ c ∑_a |A_pa| ∑_b |B_ab|` when `0 ≤ c` and `|C_bq| ≤ c` for all `b`. -/
private lemma compare_entry_triple {m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n p ℂ) (x : m) (q : p) {c : ℝ}
    (hc : 0 ≤ c) (hC : ∀ b, ‖C b q‖ ≤ c) :
    ‖(A * B * C) x q‖ ≤ (∑ a, ‖A x a‖ * ∑ b, ‖B a b‖) * c := by
  calc ‖(A * B * C) x q‖ ≤ ∑ b, ‖(A * B) x b‖ * c := by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC b) (norm_nonneg _)
    _ = (∑ b, ‖(A * B) x b‖) * c := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (compare_rowSum_mul A B x) hc

/-! ### Polynomial bounds on the constants -/

/-- `(32 · 1.001 Z³ + 16 Z)(8Z⁸ + 2)² ≤ 2200 Z¹⁹` for `Z ≥ 3`. -/
private lemma compare_const_r {Z : ℝ} (hZ : 3 ≤ Z) :
    (32 * Z ^ 3 * (1001 / 1000) + 16 * Z) * (8 * Z ^ 8 + 2) ^ 2 ≤ 2200 * Z ^ 19 := by
  have hW : (6561 : ℝ) ≤ Z ^ 8 := by
    calc (6561 : ℝ) = 3 ^ 8 := by norm_num
      _ ≤ Z ^ 8 := pow_le_pow_left₀ (by norm_num) hZ 8
  have hA : (8 * Z ^ 8 + 2) ^ 2 ≤ 65 * (Z ^ 8) ^ 2 := by nlinarith
  have hz3 : 16 * Z ≤ 16 / 9 * Z ^ 3 := by
    have h9 : 9 ≤ Z ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ Z)]
  have hc : 0 ≤ 32 * Z ^ 3 * (1001 / 1000) + 16 * Z := by positivity
  calc (32 * Z ^ 3 * (1001 / 1000) + 16 * Z) * (8 * Z ^ 8 + 2) ^ 2
      ≤ (32 * Z ^ 3 * (1001 / 1000) + 16 / 9 * Z ^ 3) * (65 * (Z ^ 8) ^ 2) :=
        mul_le_mul (by linarith) hA (by positivity) (by positivity)
    _ ≤ 2200 * Z ^ 19 := by
        have h : Z ^ 19 = Z ^ 3 * (Z ^ 8) ^ 2 := by ring
        rw [h]
        have : 0 ≤ Z ^ 3 * (Z ^ 8) ^ 2 := by positivity
        nlinarith

/-- `16 Z (4Z⁸ + 2)² ≤ 257 Z¹⁷` for `Z ≥ 3`. -/
private lemma compare_const_eta {Z : ℝ} (hZ : 3 ≤ Z) :
    16 * Z * (4 * Z ^ 8 + 2) ^ 2 ≤ 257 * Z ^ 17 := by
  have hW : (6561 : ℝ) ≤ Z ^ 8 := by
    calc (6561 : ℝ) = 3 ^ 8 := by norm_num
      _ ≤ Z ^ 8 := pow_le_pow_left₀ (by norm_num) hZ 8
  have hA : 16 * (4 * Z ^ 8 + 2) ^ 2 ≤ 257 * (Z ^ 8) ^ 2 := by nlinarith
  have h : Z ^ 17 = Z * (Z ^ 8) ^ 2 := by ring
  rw [h]
  have hZ0 : 0 ≤ Z := by linarith
  nlinarith

/-- `4 Z (8Z⁸ + 2)² ≤ 257 Z¹⁷` for `Z ≥ 3`. -/
private lemma compare_const_tail {Z : ℝ} (hZ : 3 ≤ Z) :
    4 * Z * (8 * Z ^ 8 + 2) ^ 2 ≤ 257 * Z ^ 17 := by
  have hW : (6561 : ℝ) ≤ Z ^ 8 := by
    calc (6561 : ℝ) = 3 ^ 8 := by norm_num
      _ ≤ Z ^ 8 := pow_le_pow_left₀ (by norm_num) hZ 8
  have hA : 4 * (8 * Z ^ 8 + 2) ^ 2 ≤ 257 * (Z ^ 8) ^ 2 := by nlinarith
  have h : Z ^ 17 = Z * (Z ^ 8) ^ 2 := by ring
  rw [h]
  have hZ0 : 0 ≤ Z := by linarith
  nlinarith

/-- `4 (8Z + 1/8)(8Z³⁴ + 2)² ≤ 2134 Z⁶⁹` for `Z ≥ 3`. -/
private lemma compare_const_root {Z : ℝ} (hZ : 3 ≤ Z) :
    4 * (8 * Z + 1 / 8) * (8 * Z ^ 34 + 2) ^ 2 ≤ 2134 * Z ^ 69 := by
  have hW : (3 : ℝ) ^ 34 ≤ Z ^ 34 := pow_le_pow_left₀ (by norm_num) hZ 34
  have hW' : (1000 : ℝ) ≤ Z ^ 34 := le_trans (by norm_num) hW
  have hA : (8 * Z ^ 34 + 2) ^ 2 ≤ 65 * (Z ^ 34) ^ 2 := by nlinarith
  have hB : 4 * (8 * Z + 1 / 8) ≤ 32.2 * Z := by linarith
  have h : Z ^ 69 = Z * (Z ^ 34) ^ 2 := by ring
  rw [h]
  have hZ0 : 0 ≤ Z := by linarith
  calc 4 * (8 * Z + 1 / 8) * (8 * Z ^ 34 + 2) ^ 2 ≤ (32.2 * Z) * (65 * (Z ^ 34) ^ 2) :=
        mul_le_mul hB hA (by positivity) (by positivity)
    _ ≤ 2134 * (Z * (Z ^ 34) ^ 2) := by
        have : 0 ≤ Z * (Z ^ 34) ^ 2 := by positivity
        nlinarith

/-! ### The boundary matrix of a chart pair -/

/-- The absolute row sums of the boundary matrix `B = Jℋ₂ − ℋ₁J + β(diag(u₁)J − J diag(u₂))` of
(17.6) [as:overlap] for a chart pair and a ball `B(x, r) ⊂ U`: the `ℋ`-part vanishes on the rows
at distance at most `r − ⌊Z⌋` from `e₁ x`, and the field part is at most `η` within distance `r`
and at most `1` beyond it. -/
private lemma compare_boundary_row {l₀ l₁ l₂ : ℕ} [NeZero l₀] [NeZero l₁] [NeZero l₂]
    {H₁ : Matrix (Site l₁) (Site l₁) ℂ} {H₂ : Matrix (Site l₂) (Site l₂) ℂ} {β Z : ℝ}
    (hS₁ : RowSumLe H₁ Z) (hR₂ : RangeLe H₂ Z) (hS₂ : RowSumLe H₂ Z) (hβ : 0 ≤ β)
    {u₁ : Site l₁ → ℂ} {u₂ : Site l₂ → ℂ} {U : Set (Site l₀)} {e₁ : Site l₀ → Site l₁}
    {e₂ : Site l₀ → Site l₂} (hC : ChartPair U e₁ e₂ H₁ H₂) {x : Site l₀} {r : ℕ}
    (hx : ∀ y, torusDist x y ≤ r → y ∈ U) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ y, torusDist x y ≤ r → ‖u₁ (e₁ y) - u₂ (e₂ y)‖ ≤ η)
    (hΦ : ∀ y ∈ U, ‖u₁ (e₁ y) - u₂ (e₂ y)‖ ≤ 1) (a : Site l₁) :
    ∑ b, ‖(compare_ident U e₁ e₂ * H₂ - H₁ * compare_ident U e₁ e₂ +
        (β : ℂ) • (diagonal u₁ * compare_ident U e₁ e₂ -
          compare_ident U e₁ e₂ * diagonal u₂)) a b‖ ≤
      2 * Z * (if (r : ℝ) - (⌊Z⌋₊ : ℕ) < (torusDist (e₁ x) a : ℝ) then 1 else 0) +
        β * (η + if (r : ℝ) < (torusDist (e₁ x) a : ℝ) then 1 else 0) := by
  set J := compare_ident U e₁ e₂ with hJ
  set R : ℕ := ⌊Z⌋₊ with hRdef
  have hZ0 : 0 ≤ Z := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS₁ 0)
  -- the `ℋ`-part
  have hHpart : ∑ b, ‖(J * H₂ - H₁ * J) a b‖ ≤
      2 * Z * (if (r : ℝ) - (R : ℕ) < (torusDist (e₁ x) a : ℝ) then 1 else 0) := by
    split_ifs with hbad
    · have h1 : ∑ b, ‖(J * H₂) a b‖ ≤ Z := by
        refine (compare_rowSum_mul J H₂ a).trans ?_
        calc ∑ c, ‖J a c‖ * ∑ b, ‖H₂ c b‖ ≤ ∑ c, ‖J a c‖ * Z :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hS₂ c) (norm_nonneg _)
          _ = (∑ c, ‖J a c‖) * Z := by rw [Finset.sum_mul]
          _ ≤ 1 * Z := mul_le_mul_of_nonneg_right (compare_ident_rowSum hC.inj₁ a) hZ0
          _ = Z := one_mul Z
      have h2 : ∑ b, ‖(H₁ * J) a b‖ ≤ Z := by
        refine (compare_rowSum_mul H₁ J a).trans ?_
        calc ∑ c, ‖H₁ a c‖ * ∑ b, ‖J c b‖ ≤ ∑ c, ‖H₁ a c‖ * 1 :=
              Finset.sum_le_sum fun c _ =>
                mul_le_mul_of_nonneg_left (compare_ident_rowSum hC.inj₁ c) (norm_nonneg _)
          _ ≤ Z := by simpa using hS₁ a
      calc ∑ b, ‖(J * H₂ - H₁ * J) a b‖ ≤ ∑ b, (‖(J * H₂) a b‖ + ‖(H₁ * J) a b‖) :=
            Finset.sum_le_sum fun b _ => by rw [Matrix.sub_apply]; exact norm_sub_le _ _
        _ = (∑ b, ‖(J * H₂) a b‖) + ∑ b, ‖(H₁ * J) a b‖ := Finset.sum_add_distrib
        _ ≤ 2 * Z * 1 := by linarith
    · push Not at hbad
      have hdR : torusDist (e₁ x) a + R ≤ r := by
        have : ((torusDist (e₁ x) a + R : ℕ) : ℝ) ≤ r := by push_cast; linarith
        exact_mod_cast this
      obtain ⟨hdist, hsurj⟩ := hC.ball₁ x r hx
      obtain ⟨y₀, hy₀, rfl⟩ := hsurj a (by omega)
      have hd0 : torusDist x y₀ + R ≤ r := by rw [← hdist y₀ hy₀]; exact hdR
      have hball : ∀ y', torusDist y₀ y' ≤ R → y' ∈ U := fun y' h =>
        hx y' (by have := compare_torusDist_triangle x y₀ y'; omega)
      have hy₀U : y₀ ∈ U := hball y₀ (by rw [compare_torusDist_self]; exact Nat.zero_le _)
      have hzero : ∀ b, (J * H₂ - H₁ * J) (e₁ y₀) b = 0 := by
        intro b
        have h1 : (J * H₂) (e₁ y₀) b = H₂ (e₂ y₀) b := by
          rw [Matrix.mul_apply]
          simp_rw [hJ, compare_ident_row hC.inj₁ hy₀U]
          simp
        rw [Matrix.sub_apply, h1, sub_eq_zero]
        by_cases hb : ∃ y ∈ U, e₂ y = b
        · obtain ⟨y, hy, rfl⟩ := hb
          have h2 : (H₁ * J) (e₁ y₀) (e₂ y) = H₁ (e₁ y₀) (e₁ y) := by
            rw [Matrix.mul_apply]
            simp_rw [hJ, compare_ident_col hC.inj₂ hy]
            simp
          rw [h2, hC.agree y₀ hy₀U y hy]
        · push Not at hb
          have h2 : (H₁ * J) (e₁ y₀) b = 0 := by
            rw [Matrix.mul_apply]
            simp [hJ, compare_ident_col_zero hb]
          rw [h2]
          by_contra hne
          have hdZ : (torusDist (e₂ y₀) b : ℝ) ≤ Z := by
            by_contra hlt
            exact hne (hR₂ _ _ (not_le.1 hlt))
          have hdR' : torusDist (e₂ y₀) b ≤ R := Nat.le_floor hdZ
          obtain ⟨y', hy', hb'⟩ := (hC.ball₂ y₀ R hball).2 b hdR'
          exact hb y' (hball y' hy') hb'
      simp [hzero]
  -- the field part
  have hFent : ∀ b, (diagonal u₁ * J - J * diagonal u₂) a b = J a b * (u₁ a - u₂ b) := by
    intro b
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hFpart : ∑ b, ‖(diagonal u₁ * J - J * diagonal u₂) a b‖ ≤
      η + if (r : ℝ) < (torusDist (e₁ x) a : ℝ) then 1 else 0 := by
    have hite : (0 : ℝ) ≤ if (r : ℝ) < (torusDist (e₁ x) a : ℝ) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases ha : ∃ y ∈ U, e₁ y = a
    · obtain ⟨y, hy, rfl⟩ := ha
      have hsum : ∑ b, ‖(diagonal u₁ * J - J * diagonal u₂) (e₁ y) b‖ =
          ‖u₁ (e₁ y) - u₂ (e₂ y)‖ := by
        simp_rw [hFent, hJ, compare_ident_row hC.inj₁ hy]
        rw [Finset.sum_eq_single (e₂ y) (fun b _ hb => by simp [hb]) (by simp)]
        simp
      rw [hsum]
      by_cases hxy : torusDist x y ≤ r
      · exact (hη y hxy).trans (le_add_of_nonneg_right hite)
      · have hfar : (r : ℝ) < (torusDist (e₁ x) (e₁ y) : ℝ) := by
          by_contra hle
          push Not at hle
          have hle' : torusDist (e₁ x) (e₁ y) ≤ r := by exact_mod_cast hle
          obtain ⟨y', hy', he⟩ := (hC.ball₁ x r hx).2 (e₁ y) hle'
          exact hxy (by rw [← hC.inj₁ (hx y' hy') hy he]; exact hy')
        simp only [hfar, ite_true]
        linarith [hΦ y hy]
    · push Not at ha
      have h0 : ∀ b, (diagonal u₁ * J - J * diagonal u₂) a b = 0 := fun b => by
        rw [hFent, hJ, compare_ident_row_zero ha, zero_mul]
      simp only [h0, norm_zero, Finset.sum_const_zero]
      linarith
  calc ∑ b, ‖(J * H₂ - H₁ * J + (β : ℂ) • (diagonal u₁ * J - J * diagonal u₂)) a b‖
      ≤ ∑ b, (‖(J * H₂ - H₁ * J) a b‖ + β * ‖(diagonal u₁ * J - J * diagonal u₂) a b‖) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
    _ = (∑ b, ‖(J * H₂ - H₁ * J) a b‖) +
          β * ∑ b, ‖(diagonal u₁ * J - J * diagonal u₂) a b‖ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add hHpart (mul_le_mul_of_nonneg_left hFpart hβ)

section OneTorus

variable {l : ℕ} [NeZero l]

/-- `‖G(u)‖ ≤ 2/β` for Hermitian `ℋ`, `β > 0` and `min Im u ≥ 1/2` (Section 17.2). -/
theorem green_gap {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    {u : Site l → ℂ} (hu : ∀ x, 1 / 2 ≤ (u x).im) :
    IsUnit (fieldPencil H 0 β u).det ∧ AnalyticGap (green H β u) (2 / β) := by
  have hdet : IsUnit (fieldPencil H 0 β u).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hH hβ fun x => by linarith [hu x])
  refine ⟨hdet, compare_gap_of_l2 fun v => ?_⟩
  have hAG : fieldPencil H 0 β u * green H β u = 1 := Matrix.mul_nonsing_inv _ hdet
  have h1 := compare_coercive hH hβ hu (green H β u *ᵥ v)
  rw [Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
  linarith


/-- Rows of the two resolvents agree at the center of a ball `B(x, r) ⊂ U` of a chart pair:
`|G₁(e₁x, e₁z) − G₂(e₂x, e₂z)| ≤ 2200 Z^{19} e^{−θr/2} + 257 Z^{17} η` for `z ∈ U`, `θ = Z^{−8}`,
when the fields differ by at most `η` on the ball and by at most `1` on `U`, under the
hypotheses of (17.4) [as:local] on both tori (Section 17.2, from (17.6) [as:overlap]). -/
theorem green_compare {l₀ l₁ l₂ : ℕ} [NeZero l₀] [NeZero l₁] [NeZero l₂]
    {H₁ : Matrix (Site l₁) (Site l₁) ℂ} {H₂ : Matrix (Site l₂) (Site l₂) ℂ} {β Z : ℝ}
    (hH₁ : RealSym H₁) (hH₂ : RealSym H₂) (hZ : 3 ≤ Z) (hR₁ : RangeLe H₁ Z)
    (hS₁ : RowSumLe H₁ Z) (hR₂ : RangeLe H₂ Z) (hS₂ : RowSumLe H₂ Z) (hβ : 0 < β)
    (hβZ : β⁻¹ ≤ Z) {u₁ : Site l₁ → ℂ} {u₂ : Site l₂ → ℂ} (hu₁ : ∀ x, 1 / 2 ≤ (u₁ x).im)
    (hu₂ : ∀ x, 1 / 2 ≤ (u₂ x).im) {U : Set (Site l₀)} {e₁ : Site l₀ → Site l₁}
    {e₂ : Site l₀ → Site l₂} (hC : ChartPair U e₁ e₂ H₁ H₂) {x : Site l₀} {r : ℕ}
    (hx : ∀ y, torusDist x y ≤ r → y ∈ U) {η : ℝ}
    (hη : ∀ y, torusDist x y ≤ r → ‖u₁ (e₁ y) - u₂ (e₂ y)‖ ≤ η)
    (hΦ : ∀ y ∈ U, ‖u₁ (e₁ y) - u₂ (e₂ y)‖ ≤ 1) {z : Site l₀} (hz : z ∈ U) :
    ‖green H₁ β u₁ (e₁ x) (e₁ z) - green H₂ β u₂ (e₂ x) (e₂ z)‖ ≤
      2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) + 257 * Z ^ 17 * η := by
  have hZ0 : 0 < Z := by linarith
  set θ : ℝ := (Z ^ 8)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨hU₁, hG₁⟩ := green_decay hH₁ hZ hR₁ hS₁ hβ hβZ hu₁
  obtain ⟨hU₂, hG₂⟩ := green_decay hH₂ hZ hR₂ hS₂ hβ hβZ hu₂
  rw [← hθ] at hG₁ hG₂
  have hov := green_overlap H₁ H₂ β u₁ u₂ hU₁ hU₂ (compare_ident U e₁ e₂)
  have h0x : torusDist x x ≤ r := by rw [compare_torusDist_self]; exact Nat.zero_le _
  have hxU : x ∈ U := hx x h0x
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη x h0x)
  have hlhs : (green H₁ β u₁ * compare_ident U e₁ e₂ - compare_ident U e₁ e₂ * green H₂ β u₂)
      (e₁ x) (e₂ z) = green H₁ β u₁ (e₁ x) (e₁ z) - green H₂ β u₂ (e₂ x) (e₂ z) := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [compare_ident_col hC.inj₂ hz, compare_ident_row hC.inj₁ hxU]
    simp
  rw [← hlhs, hov]
  have h4β : 0 ≤ 4 / β := by positivity
  have hexp1 : ∀ d : ℕ, Real.exp (-θ * (d : ℝ)) ≤ 1 := fun d =>
    Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  refine (compare_entry_triple _ _ _ _ _ h4β fun b =>
    (hG₂ b (e₂ z)).trans (mul_le_of_le_one_right h4β (hexp1 _))).trans ?_
  set p := e₁ x with hp
  set D : ℝ := (r : ℝ) - (⌊Z⌋₊ : ℕ) with hD
  have hmain : ∀ a, ‖green H₁ β u₁ p a‖ *
      ∑ b, ‖(compare_ident U e₁ e₂ * H₂ - H₁ * compare_ident U e₁ e₂ +
        (β : ℂ) • (diagonal u₁ * compare_ident U e₁ e₂ -
          compare_ident U e₁ e₂ * diagonal u₂)) a b‖ ≤
      2 * Z * (4 / β) * (if D < (torusDist p a : ℝ) then Real.exp (-θ * (torusDist p a : ℝ))
          else 0) + 4 * η * Real.exp (-θ * (torusDist p a : ℝ)) +
        4 * (if (r : ℝ) < (torusDist p a : ℝ) then Real.exp (-θ * (torusDist p a : ℝ)) else 0) := by
    intro a
    have h1 := hG₁ p a
    have h2 := compare_boundary_row hS₁ hR₂ hS₂ hβ.le hC hx hη0 hη hΦ a
    have hE0 : 0 ≤ 4 / β * Real.exp (-θ * (torusDist p a : ℝ)) :=
      mul_nonneg h4β (Real.exp_pos _).le
    refine (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => norm_nonneg _) hE0).trans
      (le_of_eq ?_)
    have hβ0 : β ≠ 0 := hβ.ne'
    split_ifs <;> field_simp <;> ring
  have hT1 := compare_tail hθ0 p D
  have hS := compare_sum_exp hθ0 p
  have hT2 := compare_tail hθ0 p (r : ℝ)
  set T1 := ∑ a : Site l₁, (if D < (torusDist p a : ℝ) then
    Real.exp (-θ * (torusDist p a : ℝ)) else 0) with hT1def
  set S := ∑ a : Site l₁, Real.exp (-θ * (torusDist p a : ℝ)) with hSdef
  set T2 := ∑ a : Site l₁, (if (r : ℝ) < (torusDist p a : ℝ) then
    Real.exp (-θ * (torusDist p a : ℝ)) else 0) with hT2def
  have hsum : ∑ a, ‖green H₁ β u₁ p a‖ *
      ∑ b, ‖(compare_ident U e₁ e₂ * H₂ - H₁ * compare_ident U e₁ e₂ +
        (β : ℂ) • (diagonal u₁ * compare_ident U e₁ e₂ -
          compare_ident U e₁ e₂ * diagonal u₂)) a b‖ ≤
      2 * Z * (4 / β) * T1 + 4 * η * S + 4 * T2 := by
    refine (Finset.sum_le_sum fun a _ => hmain a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  -- the constants
  have h8 : 8 / θ = 8 * Z ^ 8 := by rw [hθ, div_inv_eq_mul]
  have h4 : 4 / θ = 4 * Z ^ 8 := by rw [hθ, div_inv_eq_mul]
  rw [h8] at hT1 hT2
  rw [h4] at hS
  have hK : 4 / β ≤ 4 * Z := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hβZ (by norm_num)
  have hθZ : θ * Z ≤ 1 / 1000 := by
    rw [hθ, inv_mul_le_iff₀ (by positivity)]
    have h7 : (1000 : ℝ) ≤ Z ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hZ 7)
    have : Z ^ 8 = Z * Z ^ 7 := by ring
    rw [this]
    nlinarith
  have hRZ : ((⌊Z⌋₊ : ℕ) : ℝ) ≤ Z := Nat.floor_le hZ0.le
  have he1 : Real.exp (-θ * D / 2) ≤ 1001 / 1000 * Real.exp (-θ * r / 2) := by
    have hsplit : Real.exp (-θ * D / 2) =
        Real.exp (θ * ((⌊Z⌋₊ : ℕ) : ℝ) / 2) * Real.exp (-θ * r / 2) := by
      rw [← Real.exp_add, hD]
      congr 1
      ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hx0 : 0 ≤ θ * ((⌊Z⌋₊ : ℕ) : ℝ) / 2 := by positivity
    have hx1 : θ * ((⌊Z⌋₊ : ℕ) : ℝ) / 2 ≤ 1 / 2000 := by
      have := mul_le_mul_of_nonneg_left hRZ hθ0.le
      linarith
    have habs := Real.abs_exp_sub_one_le (x := θ * ((⌊Z⌋₊ : ℕ) : ℝ) / 2)
      (by rw [abs_of_nonneg hx0]; linarith)
    rw [abs_of_nonneg hx0] at habs
    have := (abs_le.1 habs).2
    linarith
  have hT1n : 0 ≤ T1 := Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
  have hT2n : 0 ≤ T2 := Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
  have hSn : 0 ≤ S := Finset.sum_nonneg fun a _ => (Real.exp_pos _).le
  have hE2 : 0 ≤ Real.exp (-θ * r / 2) := (Real.exp_pos _).le
  have hA0 : 0 ≤ (8 * Z ^ 8 + 2) ^ 2 := sq_nonneg _
  have hcr := compare_const_r hZ
  have hce := compare_const_eta hZ
  have hT1' : T1 ≤ 1001 / 1000 * Real.exp (-θ * r / 2) * (8 * Z ^ 8 + 2) ^ 2 :=
    hT1.trans (mul_le_mul_of_nonneg_right he1 hA0)
  calc (∑ a, ‖green H₁ β u₁ p a‖ *
        ∑ b, ‖(compare_ident U e₁ e₂ * H₂ - H₁ * compare_ident U e₁ e₂ +
          (β : ℂ) • (diagonal u₁ * compare_ident U e₁ e₂ -
            compare_ident U e₁ e₂ * diagonal u₂)) a b‖) * (4 / β)
      ≤ (2 * Z * (4 / β) * T1 + 4 * η * S + 4 * T2) * (4 / β) :=
        mul_le_mul_of_nonneg_right hsum h4β
    _ = 2 * Z * (4 / β) ^ 2 * T1 + 4 * η * (4 / β) * S + 4 * (4 / β) * T2 := by ring
    _ ≤ 2 * Z * (4 * Z) ^ 2 * (1001 / 1000 * Real.exp (-θ * r / 2) * (8 * Z ^ 8 + 2) ^ 2) +
          4 * η * (4 * Z) * (4 * Z ^ 8 + 2) ^ 2 +
          4 * (4 * Z) * (Real.exp (-θ * r / 2) * (8 * Z ^ 8 + 2) ^ 2) := by
        gcongr
    _ = Real.exp (-θ * r / 2) * ((32 * Z ^ 3 * (1001 / 1000) + 16 * Z) * (8 * Z ^ 8 + 2) ^ 2) +
          η * (16 * Z * (4 * Z ^ 8 + 2) ^ 2) := by ring
    _ ≤ Real.exp (-θ * r / 2) * (2200 * Z ^ 19) + η * (257 * Z ^ 17) :=
        add_le_add (mul_le_mul_of_nonneg_left hcr hE2) (mul_le_mul_of_nonneg_left hce hη0)
    _ = _ := by ring

/-- The comparison of rows with the polynomial weight `(1 + d(x, z))^p` summed over a smaller
common ball `B(x, ρ)`, `ρ ≤ r` (Section 17.2, from (17.6) [as:overlap]). -/
theorem green_compare_weighted {l₀ l₁ l₂ : ℕ} [NeZero l₀] [NeZero l₁] [NeZero l₂]
    {H₁ : Matrix (Site l₁) (Site l₁) ℂ} {H₂ : Matrix (Site l₂) (Site l₂) ℂ} {β Z : ℝ}
    (hH₁ : RealSym H₁) (hH₂ : RealSym H₂) (hZ : 3 ≤ Z) (hR₁ : RangeLe H₁ Z)
    (hS₁ : RowSumLe H₁ Z) (hR₂ : RangeLe H₂ Z) (hS₂ : RowSumLe H₂ Z) (hβ : 0 < β)
    (hβZ : β⁻¹ ≤ Z) {u₁ : Site l₁ → ℂ} {u₂ : Site l₂ → ℂ} (hu₁ : ∀ x, 1 / 2 ≤ (u₁ x).im)
    (hu₂ : ∀ x, 1 / 2 ≤ (u₂ x).im) {U : Set (Site l₀)} {e₁ : Site l₀ → Site l₁}
    {e₂ : Site l₀ → Site l₂} (hC : ChartPair U e₁ e₂ H₁ H₂) {x : Site l₀} {r : ℕ}
    (hx : ∀ y, torusDist x y ≤ r → y ∈ U) {η : ℝ}
    (hη : ∀ y, torusDist x y ≤ r → ‖u₁ (e₁ y) - u₂ (e₂ y)‖ ≤ η)
    (hΦ : ∀ y ∈ U, ‖u₁ (e₁ y) - u₂ (e₂ y)‖ ≤ 1) (p ρ : ℕ) (hρ : ρ ≤ r) :
    ∑ z ∈ Finset.univ.filter (fun z => torusDist x z ≤ ρ),
        (1 + (torusDist x z : ℝ)) ^ p *
          ‖green H₁ β u₁ (e₁ x) (e₁ z) - green H₂ β u₂ (e₂ x) (e₂ z)‖ ≤
      (2 * ρ + 1) ^ 2 * (1 + ρ) ^ p *
        (2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) + 257 * Z ^ 17 * η) := by
  have hZ0 : 0 ≤ Z := by linarith
  have h0x : torusDist x x ≤ r := by rw [compare_torusDist_self]; exact Nat.zero_le _
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη x h0x)
  set Bd := 2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) + 257 * Z ^ 17 * η with hBd
  have hBd0 : 0 ≤ Bd :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hZ0 _)) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hZ0 _)) hη0)
  have hterm : ∀ z ∈ Finset.univ.filter (fun z => torusDist x z ≤ ρ),
      (1 + (torusDist x z : ℝ)) ^ p *
          ‖green H₁ β u₁ (e₁ x) (e₁ z) - green H₂ β u₂ (e₂ x) (e₂ z)‖ ≤
        (1 + (ρ : ℝ)) ^ p * Bd := by
    intro z hz
    have hzρ : torusDist x z ≤ ρ := (Finset.mem_filter.1 hz).2
    have hzU : z ∈ U := hx z (hzρ.trans hρ)
    have hd : (1 + (torusDist x z : ℝ)) ≤ 1 + (ρ : ℝ) := by
      have : (torusDist x z : ℝ) ≤ ρ := by exact_mod_cast hzρ
      linarith
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hd p)
      (green_compare hH₁ hH₂ hZ hR₁ hS₁ hR₂ hS₂ hβ hβZ hu₁ hu₂ hC hx hη hΦ hzU)
      (norm_nonneg _) (by positivity)
  have hcard : ((Finset.univ.filter (fun z : Site l₀ => torusDist x z ≤ ρ)).card : ℝ) ≤
      (2 * (ρ : ℝ) + 1) ^ 2 := by
    exact_mod_cast compare_card_ball x ρ
  calc _ ≤ ∑ z ∈ Finset.univ.filter (fun z => torusDist x z ≤ ρ), (1 + (ρ : ℝ)) ^ p * Bd :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun z : Site l₀ => torusDist x z ≤ ρ)).card : ℝ) *
          ((1 + (ρ : ℝ)) ^ p * Bd) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (ρ : ℝ) + 1) ^ 2 * ((1 + (ρ : ℝ)) ^ p * Bd) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- The weighted tail of one row of `G(u)` beyond distance `ρ ≥ 4pZ^8`:
`Σ_{d(x, z) > ρ} (1 + d)^p |G(u)_xz| ≤ 257 Z^{17} (1 + ρ)^p e^{−θρ/4}` under the hypotheses of
(17.4) [as:local] (Section 17.2). -/
theorem green_tail {H : Matrix (Site l) (Site l) ℂ} {β Z : ℝ} (hH : RealSym H) (hZ : 3 ≤ Z)
    (hR : RangeLe H Z) (hS : RowSumLe H Z) (hβ : 0 < β) (hβZ : β⁻¹ ≤ Z) {u : Site l → ℂ}
    (hu : ∀ x, 1 / 2 ≤ (u x).im) (p ρ : ℕ) (hρ : 4 * p * Z ^ 8 ≤ (ρ : ℝ)) (x : Site l) :
    ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist x z),
        (1 + (torusDist x z : ℝ)) ^ p * ‖green H β u x z‖ ≤
      257 * Z ^ 17 * (1 + ρ) ^ p * Real.exp (-(Z ^ 8)⁻¹ * ρ / 4) := by
  have hZ0 : 0 < Z := by linarith
  set θ : ℝ := (Z ^ 8)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨-, hG⟩ := green_decay hH hZ hR hS hβ hβZ hu
  rw [← hθ] at hG
  have hK : 4 / β ≤ 4 * Z := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hβZ (by norm_num)
  have hρ1 : (0 : ℝ) < 1 + ρ := by positivity
  have h4p : 4 * (p : ℝ) ≤ θ * (1 + ρ) := by
    have h1 : θ * (4 * p * Z ^ 8) = 4 * p := by rw [hθ]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hρ hθ0.le]
  have hmono : ∀ d : ℕ, ρ < d → (1 + (d : ℝ)) ^ p * Real.exp (-θ * d) ≤
      (1 + ρ) ^ p * Real.exp (-θ * ρ / 4) * Real.exp (-(θ / 2) * d) := by
    intro d hd
    have hdρ : (ρ : ℝ) ≤ d := by exact_mod_cast hd.le
    set s : ℝ := ((d : ℝ) - ρ) / (1 + ρ) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hρ1.le
    have h1d : 1 + (d : ℝ) = (1 + ρ) * (1 + s) := by
      rw [hs]
      field_simp
      ring
    have hps : (p : ℝ) * s ≤ θ * ((d : ℝ) - ρ) / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ hρ1 (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right h4p (by linarith : (0 : ℝ) ≤ (d : ℝ) - ρ)]
    have hpow : (1 + s) ^ p ≤ Real.exp ((p : ℝ) * s) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) p
    calc (1 + (d : ℝ)) ^ p * Real.exp (-θ * d)
        = (1 + ρ) ^ p * ((1 + s) ^ p * Real.exp (-θ * d)) := by rw [h1d, mul_pow]; ring
      _ ≤ (1 + ρ) ^ p * (Real.exp ((p : ℝ) * s) * Real.exp (-θ * d)) := by gcongr
      _ ≤ (1 + ρ) ^ p * (Real.exp (θ * ((d : ℝ) - ρ) / 4) * Real.exp (-θ * d)) := by gcongr
      _ = (1 + ρ) ^ p * Real.exp (θ * ((d : ℝ) - ρ) / 4 + -θ * d) := by rw [Real.exp_add]
      _ ≤ (1 + ρ) ^ p * Real.exp (-θ * ρ / 4 + -(θ / 2) * d) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      _ = _ := by rw [Real.exp_add]; ring
  have hsum := compare_sum_exp (by positivity : 0 < θ / 2) x
  have h8 : 4 / (θ / 2) = 8 * Z ^ 8 := by rw [hθ]; field_simp; ring
  rw [h8] at hsum
  have hC0 : 0 ≤ 4 * Z * ((1 + (ρ : ℝ)) ^ p * Real.exp (-θ * ρ / 4)) := by positivity
  calc ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist x z),
        (1 + (torusDist x z : ℝ)) ^ p * ‖green H β u x z‖
      ≤ ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist x z),
          4 * Z * ((1 + ρ) ^ p * Real.exp (-θ * ρ / 4) *
            Real.exp (-(θ / 2) * (torusDist x z : ℝ))) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hzρ : ρ < torusDist x z := (Finset.mem_filter.1 hz).2
        calc (1 + (torusDist x z : ℝ)) ^ p * ‖green H β u x z‖
            ≤ (1 + (torusDist x z : ℝ)) ^ p * (4 * Z * Real.exp (-θ * (torusDist x z : ℝ))) := by
              gcongr
              exact (hG x z).trans
                (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
          _ = 4 * Z * ((1 + (torusDist x z : ℝ)) ^ p *
                Real.exp (-θ * (torusDist x z : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ hzρ) (by positivity)
    _ ≤ ∑ z, 4 * Z * ((1 + ρ) ^ p * Real.exp (-θ * ρ / 4) *
            Real.exp (-(θ / 2) * (torusDist x z : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = 4 * Z * ((1 + (ρ : ℝ)) ^ p * Real.exp (-θ * ρ / 4)) *
          ∑ z, Real.exp (-(θ / 2) * (torusDist x z : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * Z * ((1 + (ρ : ℝ)) ^ p * Real.exp (-θ * ρ / 4)) * (8 * Z ^ 8 + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum hC0
    _ = 4 * Z * (8 * Z ^ 8 + 2) ^ 2 * ((1 + (ρ : ℝ)) ^ p * Real.exp (-θ * ρ / 4)) := by ring
    _ ≤ 257 * Z ^ 17 * ((1 + (ρ : ℝ)) ^ p * Real.exp (-θ * ρ / 4)) :=
        mul_le_mul_of_nonneg_right (compare_const_tail hZ) (by positivity)
    _ = _ := by ring

end OneTorus

/-- Two positive roots near a common scalar `w` with `Im w = 1` agree at the center of a ball
`B(x, 5r) ⊂ U` of a chart pair:
`|ν₁(e₁x) − ν₂(e₂x)| ≤ 201000 Z^{87} e^{−θr} + 2134 Z^{69} e^{−θ'r}`, `θ = Z^{−8}`,
`θ' = Z^{−34}`, when `‖ν_i − w‖ ≤ δ ≤ 1/16` and `‖Q₁‖ ≤ δ` (Section 17.2). -/
theorem root_compare {l₀ l₁ l₂ : ℕ} [NeZero l₀] [NeZero l₁] [NeZero l₂]
    {H₁ : Matrix (Site l₁) (Site l₁) ℂ} {H₂ : Matrix (Site l₂) (Site l₂) ℂ} {β Z δ : ℝ}
    (hH₁ : RealSym H₁) (hH₂ : RealSym H₂) (hZ : 3 ≤ Z) (hR₁ : RangeLe H₁ Z)
    (hS₁ : RowSumLe H₁ Z) (hR₂ : RangeLe H₂ Z) (hS₂ : RowSumLe H₂ Z) (hβ : 0 < β)
    (hβZ : β⁻¹ ≤ Z) {w : ℂ} (hw : w.im = 1) (hδ : 0 ≤ δ ∧ δ ≤ 1 / 16)
    {ν₁ : Site l₁ → ℂ} {ν₂ : Site l₂ → ℂ} (hν₁ : IsPositiveRoot H₁ 0 β ν₁)
    (hν₂ : IsPositiveRoot H₂ 0 β ν₂) (hw₁ : ∀ x, ‖ν₁ x - w‖ ≤ δ) (hw₂ : ∀ x, ‖ν₂ x - w‖ ≤ δ)
    (hgap : AnalyticGap (analyticQ (green H₁ β ν₁) β) δ) {U : Set (Site l₀)}
    {e₁ : Site l₀ → Site l₁} {e₂ : Site l₀ → Site l₂} (hC : ChartPair U e₁ e₂ H₁ H₂)
    {x : Site l₀} {r : ℕ} (hx : ∀ y, torusDist x y ≤ 5 * r → y ∈ U) :
    ‖ν₁ (e₁ x) - ν₂ (e₂ x)‖ ≤
      201000 * Z ^ 87 * Real.exp (-(Z ^ 8)⁻¹ * r) +
        2134 * Z ^ 69 * Real.exp (-(Z ^ 34)⁻¹ * r) := by
  classical
  have hZ0 : 0 < Z := by linarith
  obtain ⟨hδ0, hδ1⟩ := hδ
  set θ : ℝ := (Z ^ 8)⁻¹ with hθ
  set θ' : ℝ := (Z ^ 34)⁻¹ with hθ'
  have hθ'0 : 0 < θ' := by positivity
  -- the imaginary parts of both roots lie in `[1 − δ, 1 + δ]`
  have him : ∀ {l' : ℕ} (ν : Site l' → ℂ), (∀ a, ‖ν a - w‖ ≤ δ) →
      ∀ a, 1 - δ ≤ (ν a).im ∧ (ν a).im ≤ 1 + δ := by
    intro l' ν h a
    have h1 := Complex.abs_im_le_norm (ν a - w)
    rw [Complex.sub_im, hw] at h1
    have h2 := abs_le.1 (h1.trans (h a))
    constructor <;> linarith [h2.1, h2.2]
  have him₁ := him ν₁ hw₁
  have him₂ := him ν₂ hw₂
  have hν₁h : ∀ a, 1 / 2 ≤ (ν₁ a).im := fun a => by linarith [(him₁ a).1]
  have hν₂h : ∀ a, 1 / 2 ≤ (ν₂ a).im := fun a => by linarith [(him₂ a).1]
  have hww : ∀ (a : Site l₁) (b : Site l₂), ‖ν₁ a - ν₂ b‖ ≤ 2 * δ := by
    intro a b
    calc ‖ν₁ a - ν₂ b‖ = ‖(ν₁ a - w) - (ν₂ b - w)‖ := by congr 1; ring
      _ ≤ ‖ν₁ a - w‖ + ‖ν₂ b - w‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith [hw₁ a, hw₂ b]
  -- the patched field: `ν₂ ∘ e₂` on `e₁(B(x, 4r))`, `ν₁` elsewhere
  have hU4 : ∀ y, torusDist x y ≤ 4 * r → y ∈ U := fun y h => hx y (by omega)
  set v : Site l₁ → ℂ := fun a =>
    if h : ∃ y, torusDist x y ≤ 4 * r ∧ e₁ y = a then ν₂ (e₂ h.choose) else ν₁ a with hv
  have hvV : ∀ y, torusDist x y ≤ 4 * r → v (e₁ y) = ν₂ (e₂ y) := by
    intro y hy
    have hex : ∃ y', torusDist x y' ≤ 4 * r ∧ e₁ y' = e₁ y := ⟨y, hy, rfl⟩
    simp only [hv, dite_eq_left hex]
    rw [hC.inj₁ (hU4 _ hex.choose_spec.1) (hU4 y hy) hex.choose_spec.2]
  have hvout : ∀ a, (¬ ∃ y, torusDist x y ≤ 4 * r ∧ e₁ y = a) → v a = ν₁ a := by
    intro a ha
    simp only [hv, dite_eq_right ha]
  have hvν : ∀ a, ‖v a - ν₁ a‖ ≤ 2 * δ := by
    intro a
    by_cases ha : ∃ y, torusDist x y ≤ 4 * r ∧ e₁ y = a
    · obtain ⟨y, hy, rfl⟩ := ha
      rw [hvV y hy, norm_sub_rev]
      exact hww _ _
    · rw [hvout a ha, sub_self, norm_zero]
      linarith
  have hvh : ∀ a, 1 / 2 ≤ (v a).im := by
    intro a
    by_cases ha : ∃ y, torusDist x y ≤ 4 * r ∧ e₁ y = a
    · obtain ⟨y, hy, rfl⟩ := ha
      rw [hvV y hy]
      exact hν₂h _
    · rw [hvout a ha]
      exact hν₁h a
  have hΦ : ∀ y ∈ U, ‖v (e₁ y) - ν₂ (e₂ y)‖ ≤ 1 := by
    intro y hy
    by_cases hyV : torusDist x y ≤ 4 * r
    · rw [hvV y hyV, sub_self, norm_zero]
      norm_num
    · have hnot : ¬ ∃ y', torusDist x y' ≤ 4 * r ∧ e₁ y' = e₁ y := by
        rintro ⟨y', h1, h2⟩
        exact hyV (by rw [← hC.inj₁ (hU4 _ h1) hy h2]; exact h1)
      rw [hvout _ hnot]
      linarith [hww (e₁ y) (e₂ y)]
  -- the gap of `Q₁(ν₁, v)` (the perturbation step of Section 17.2)
  have hylo : 0 < 1 - δ := by linarith
  have hη'7 : 2 * δ / (1 - δ) ≤ 1 / 7 := by
    rw [div_le_iff₀ hylo]
    linarith
  have hη'0 : 0 ≤ 2 * δ / (1 - δ) := by positivity
  have hvη : ∀ a, ‖v a - ν₁ a‖ ≤ 2 * δ / (1 - δ) * (ν₁ a).im := by
    intro a
    refine (hvν a).trans ?_
    calc 2 * δ = 2 * δ / (1 - δ) * (1 - δ) := by field_simp
      _ ≤ 2 * δ / (1 - δ) * (ν₁ a).im := mul_le_mul_of_nonneg_left (him₁ a).1 hη'0
  obtain ⟨hUv, hgapd⟩ := qMix_perturb hH₁ hβ hν₁ hylo him₁ ⟨hη'0, by linarith⟩ hvη
  have hc1 : (1 + δ) / (1 - δ) ≤ 2 := by
    rw [div_le_iff₀ hylo]
    linarith
  have hc2 : 2 * δ / (1 - δ) / (1 - 2 * δ / (1 - δ)) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hc0 : 0 ≤ (1 + δ) / (1 - δ) * (2 * δ / (1 - δ) / (1 - 2 * δ / (1 - δ))) := by
    have : 0 < 1 - 2 * δ / (1 - δ) := by linarith
    positivity
  have hc : (1 + δ) / (1 - δ) * (2 * δ / (1 - δ) / (1 - 2 * δ / (1 - δ))) ≤ 1 / 3 := by
    have : 0 < 1 - 2 * δ / (1 - δ) := by linarith
    calc _ ≤ 2 * (1 / 6) := mul_le_mul hc1 hc2 (by positivity) (by norm_num)
      _ = 1 / 3 := by norm_num
  have hQeq : qMix H₁ β ν₁ ν₁ = analyticQ (green H₁ β ν₁) β := by
    ext a b
    simp only [qMix, analyticQ, of_apply]
    ring
  have hQ : AnalyticGap (qMix H₁ β ν₁ v) (1 / 2) := by
    have h := compare_gap_add hc0 hδ0 hgapd (hQeq ▸ hgap)
    rw [sub_add_cancel] at h
    exact compare_gap_mono h (add_nonneg hc0 hδ0) (by linarith)
  -- (17.5) and the root defect
  obtain ⟨hUQ, hMent, hMrow⟩ := inverse_decay hH₁ hZ hR₁ hS₁ hβ hβZ hν₁h hvh hQ
  rw [← hθ'] at hMent
  have hdef := root_defect hH₁ hν₁ hUv
  have hsol : ν₁ - v = (1 - qMix H₁ β ν₁ v)⁻¹ *ᵥ (diagF H₁ β v - v) := by
    rw [← hdef, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUQ, Matrix.one_mulVec]
  set M := (1 - qMix H₁ β ν₁ v)⁻¹ with hM
  set D := diagF H₁ β v - v with hD
  have hx0 : torusDist x x ≤ 4 * r := by rw [compare_torusDist_self]; exact Nat.zero_le _
  have hlhs : ν₁ (e₁ x) - ν₂ (e₂ x) = (M *ᵥ D) (e₁ x) := by
    rw [← hsol, Pi.sub_apply, hvV x hx0]
  rw [hlhs]
  -- the defect near `e₁ x`
  have hDnear : ∀ b, torusDist (e₁ x) b ≤ 2 * r → ‖D b‖ ≤ 2200 * Z ^ 19 * Real.exp (-θ * r) := by
    intro b hb
    have hU2 : ∀ y', torusDist x y' ≤ 2 * r → y' ∈ U := fun y' h => hx y' (by omega)
    obtain ⟨y, hy, rfl⟩ := (hC.ball₁ x (2 * r) hU2).2 b hb
    have hyx : ∀ y', torusDist y y' ≤ 2 * r → torusDist x y' ≤ 4 * r := fun y' h => by
      have := compare_torusDist_triangle x y y'
      omega
    have hcmp := green_compare hH₁ hH₂ hZ hR₁ hS₁ hR₂ hS₂ hβ hβZ hvh hν₂h hC (x := y)
      (r := 2 * r) (fun y' h => hU4 y' (hyx y' h)) (η := 0)
      (fun y' h => by rw [hvV y' (hyx y' h), sub_self, norm_zero]) hΦ (hU4 y (by omega))
    have he : -θ * ((2 * r : ℕ) : ℝ) / 2 = -θ * r := by push_cast; ring
    rw [he, mul_zero, add_zero] at hcmp
    have hG2 : green H₂ β ν₂ (e₂ y) (e₂ y) = ν₂ (e₂ y) := (hν₂.2.1 (e₂ y)).symm
    have hDy : D (e₁ y) = green H₁ β v (e₁ y) (e₁ y) - green H₂ β ν₂ (e₂ y) (e₂ y) := by
      rw [hD, Pi.sub_apply, hG2, hvV y (by omega)]
      rfl
    rw [hDy]
    exact hcmp
  -- the defect everywhere
  have hDall : ∀ b, ‖D b‖ ≤ 8 * Z + 1 / 8 := by
    intro b
    obtain ⟨-, hGv⟩ := green_decay hH₁ hZ hR₁ hS₁ hβ hβZ hvh
    obtain ⟨-, hGν⟩ := green_decay hH₁ hZ hR₁ hS₁ hβ hβZ hν₁h
    have hK : 4 / β ≤ 4 * Z := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hβZ (by norm_num)
    have h1 := hGv b b
    have h2 := hGν b b
    rw [compare_torusDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1 h2
    have hroot : ν₁ b = green H₁ β ν₁ b b := hν₁.2.1 b
    have hDb : D b = (green H₁ β v b b - green H₁ β ν₁ b b) + (ν₁ b - v b) := by
      rw [hD, Pi.sub_apply, ← hroot]
      simp only [diagF]
      ring
    rw [hDb]
    have h3 := hvν b
    rw [norm_sub_rev] at h3
    calc ‖(green H₁ β v b b - green H₁ β ν₁ b b) + (ν₁ b - v b)‖
        ≤ ‖green H₁ β v b b‖ + ‖green H₁ β ν₁ b b‖ + ‖ν₁ b - v b‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 8 * Z + 1 / 8 := by linarith
  -- the sum over the row of `(I − Q)⁻¹`
  set p := e₁ x with hp
  set c₁ : ℝ := 2200 * Z ^ 19 * Real.exp (-θ * r) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hpt : ∀ b, ‖M p b‖ * ‖D b‖ ≤ ‖M p b‖ * c₁ +
      4 * (8 * Z + 1 / 8) * (if 2 * (r : ℝ) < (torusDist p b : ℝ) then
        Real.exp (-θ' * (torusDist p b : ℝ)) else 0) := by
    intro b
    by_cases hb : torusDist p b ≤ 2 * r
    · have hfar : ¬ (2 * (r : ℝ) < (torusDist p b : ℝ)) := by
        push Not
        exact_mod_cast hb
      rw [ite_eq_right hfar, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hDnear b hb) (norm_nonneg _)
    · have hfar : 2 * (r : ℝ) < (torusDist p b : ℝ) := by
        push Not at hb
        exact_mod_cast hb
      rw [ite_eq_left hfar]
      have h1 : ‖M p b‖ * ‖D b‖ ≤ 4 * Real.exp (-θ' * (torusDist p b : ℝ)) * (8 * Z + 1 / 8) :=
        mul_le_mul (hMent p b) (hDall b) (norm_nonneg _) (by positivity)
      nlinarith [mul_nonneg (norm_nonneg (M p b)) hc₁0]
  have hT := compare_tail hθ'0 p (2 * (r : ℝ))
  have h8 : 8 / θ' = 8 * Z ^ 34 := by rw [hθ', div_inv_eq_mul]
  rw [h8] at hT
  have he' : -θ' * (2 * (r : ℝ)) / 2 = -θ' * r := by ring
  rw [he'] at hT
  have hrow := hMrow p
  calc ‖(M *ᵥ D) p‖ ≤ ∑ b, ‖M p b‖ * ‖D b‖ := by
        simp only [mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ ∑ b, (‖M p b‖ * c₁ + 4 * (8 * Z + 1 / 8) * (if 2 * (r : ℝ) < (torusDist p b : ℝ) then
          Real.exp (-θ' * (torusDist p b : ℝ)) else 0)) := Finset.sum_le_sum fun b _ => hpt b
    _ = (∑ b, ‖M p b‖) * c₁ + 4 * (8 * Z + 1 / 8) * ∑ b, (if 2 * (r : ℝ) <
          (torusDist p b : ℝ) then Real.exp (-θ' * (torusDist p b : ℝ)) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ ≤ (91 * Z ^ 68) * c₁ + 4 * (8 * Z + 1 / 8) *
          (Real.exp (-θ' * r) * (8 * Z ^ 34 + 2) ^ 2) := by
        gcongr
    _ = 2200 * 91 * Z ^ 87 * Real.exp (-θ * r) +
          4 * (8 * Z + 1 / 8) * (8 * Z ^ 34 + 2) ^ 2 * Real.exp (-θ' * r) := by
        rw [hc₁]
        ring
    _ ≤ 201000 * Z ^ 87 * Real.exp (-θ * r) + 2134 * Z ^ 69 * Real.exp (-θ' * r) :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right (compare_const_root hZ) (Real.exp_pos _).le)

end Anderson2D.Host
