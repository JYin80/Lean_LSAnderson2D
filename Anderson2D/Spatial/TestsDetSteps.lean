module

public import Anderson2D.Spatial.Tests
public import Anderson2D.Spatial.ActionEpoch

/-!
# Steps of the deterministic estimate of the martingale term

Finite sums, one-step calculus on `C¹` paths, the minimal periodic offsets on the dyadic torus,
the hat expansions of the nested interpolants, and the scalar and vector sums of the test family
of §6.2.4 [sc-A16-3].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

/-! ### Finite sums -/

/-- `x ≤ εP + Q/ε` for every `ε > 0`, with `P, Q ≥ 0`, gives `x ≤ 2√P√Q`. -/
theorem testsDetSteps_amgm {x P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ε * P + Q / ε) : x ≤ 2 * Real.sqrt P * Real.sqrt Q := by
  have hR : 0 ≤ 2 * Real.sqrt P * Real.sqrt Q := by positivity
  by_contra hx
  rw [not_le] at hx
  have hx0 : 0 < x := hR.trans_lt hx
  rcases hP.eq_or_lt with hP0 | hPp
  · subst hP0
    have := h (2 * (Q + 1) / x) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  rcases hQ.eq_or_lt with hQ0 | hQp
  · subst hQ0
    have := h (x / (2 * P)) (by positivity)
    rw [zero_div, add_zero, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  have hsP := Real.sqrt_pos.2 hPp
  have hsQ := Real.sqrt_pos.2 hQp
  have := h (Real.sqrt Q / Real.sqrt P) (by positivity)
  have e1 : Real.sqrt Q / Real.sqrt P * P = Real.sqrt P * Real.sqrt Q := by
    rw [div_mul_eq_mul_div, div_eq_iff hsP.ne']
    linear_combination (-Real.sqrt Q) * Real.mul_self_sqrt hP
  have e2 : Q / (Real.sqrt Q / Real.sqrt P) = Real.sqrt P * Real.sqrt Q := by
    rw [div_div_eq_mul_div, div_eq_iff hsQ.ne']
    linear_combination (-Real.sqrt P) * Real.mul_self_sqrt hQ
  rw [e1, e2] at this
  linarith

/-- Minkowski's inequality for a weighted sum of squares, `c ≥ 0`. -/
theorem testsDetSteps_wnorm_add {ι : Type*} (s : Finset ι) (c x y : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    Real.sqrt (∑ i ∈ s, c i * (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, c i * x i ^ 2) + Real.sqrt (∑ i ∈ s, c i * y i ^ 2) := by
  have hX : 0 ≤ ∑ i ∈ s, c i * x i ^ 2 := Finset.sum_nonneg fun i _ => by have := hc i; positivity
  have hY : 0 ≤ ∑ i ∈ s, c i * y i ^ 2 := Finset.sum_nonneg fun i _ => by have := hc i; positivity
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (c i) * x i)
    (fun i => Real.sqrt (c i) * y i)
  have e1 : ∀ i, (Real.sqrt (c i) * x i) ^ 2 = c i * x i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  have e2 : ∀ i, (Real.sqrt (c i) * y i) ^ 2 = c i * y i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  have e3 : ∀ i, Real.sqrt (c i) * x i * (Real.sqrt (c i) * y i) = c i * (x i * y i) := fun i => by
    have := Real.mul_self_sqrt (hc i); linear_combination x i * y i * this
  simp only [e1, e2, e3] at hcs
  rw [Real.sqrt_le_left (by positivity)]
  have hsum : ∑ i ∈ s, c i * (x i + y i) ^ 2 =
      (∑ i ∈ s, c i * x i ^ 2) + 2 * (∑ i ∈ s, c i * (x i * y i)) + ∑ i ∈ s, c i * y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
  nlinarith

/-- The weighted Cauchy–Schwarz inequality `|∑ c x y| ≤ √(∑ c x²)√(∑ c y²)`, `c ≥ 0`. -/
theorem testsDetSteps_wcs {ι : Type*} (s : Finset ι) (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    |∑ i ∈ s, c i * x i * y i| ≤
      Real.sqrt (∑ i ∈ s, c i * x i ^ 2) * Real.sqrt (∑ i ∈ s, c i * y i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (c i) * |x i|)
    (fun i => Real.sqrt (c i) * |y i|)
  have e1 : ∀ u : ι → ℝ, ∀ i, (Real.sqrt (c i) * |u i|) ^ 2 = c i * u i ^ 2 := fun u i => by
    rw [mul_pow, Real.sq_sqrt (hc i), sq_abs]
  have e3 : ∀ i, Real.sqrt (c i) * |x i| * (Real.sqrt (c i) * |y i|) = |c i * x i * y i| :=
    fun i => by
      rw [abs_mul, abs_mul, abs_of_nonneg (hc i)]
      linear_combination |x i| * |y i| * Real.mul_self_sqrt (hc i)
  simp only [e1, e3] at h
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

/-- The Cauchy–Schwarz inequality with a positive weight and its reciprocal:
`|∑ x y| ≤ √(∑ c x²)√(∑ y²/c)`. -/
theorem testsDetSteps_dual_cs {ι : Type*} (s : Finset ι) (c x y : ι → ℝ) (hc : ∀ i, 0 < c i) :
    |∑ i ∈ s, x i * y i| ≤
      Real.sqrt (∑ i ∈ s, c i * x i ^ 2) * Real.sqrt (∑ i ∈ s, y i ^ 2 / c i) := by
  have h := testsDetSteps_wcs s c x (fun i => y i / c i) fun i => (hc i).le
  have e1 : ∀ i, c i * x i * (y i / c i) = x i * y i := fun i => by
    field_simp [(hc i).ne']
  have e2 : ∀ i, c i * (y i / c i) ^ 2 = y i ^ 2 / c i := fun i => by
    field_simp [(hc i).ne']
  simp only [e1, e2] at h
  exact h

/-! ### One step of a `C¹` path -/

section Calculus

variable {l : ℕ} [NeZero l]

/-- On `(a, b)` the derivative of a function is its derivative within `[a, b]`. -/
private theorem testsDetSteps_deriv_eq {f : ℝ → Site l → ℝ} {a b : ℝ} :
    Set.EqOn (deriv f) (derivWithin f (Set.Icc a b)) (Set.Ioo a b) :=
  fun _ hu => (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)).symm

/-- A function that agrees on `(a, b)` with a function continuous on `[a, b]` is integrable on
`[a, b]`. -/
private theorem testsDetSteps_ii_of_eqOn {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) (h : Set.EqOn f g (Set.Ioo a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun h.symm measurableSet_Ioo

/-- The coordinates of the derivative of a `C¹` step and their squares are integrable. -/
theorem testsDetSteps_ii (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (s : Site l) :
    IntervalIntegrable (fun t => deriv f t s) volume a b ∧
      IntervalIntegrable (fun t => deriv f t s ^ 2) volume a b := by
  have hd : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hsc : ContinuousOn (fun u => derivWithin f (Set.Icc a b) u s) (Set.Icc a b) :=
    (continuous_apply s).comp_continuousOn hd
  exact ⟨testsDetSteps_ii_of_eqOn hab.le hsc fun u hu => by
      simp only [testsDetSteps_deriv_eq hu],
    testsDetSteps_ii_of_eqOn hab.le (hsc.pow 2) fun u hu => by
      simp only [testsDetSteps_deriv_eq hu]; rfl⟩

/-- The Cauchy–Schwarz inequality on an interval: `(∫_a^b g)² ≤ (b − a)∫_a^b g²`. -/
private theorem testsDetSteps_int_cs {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun u => g u ^ 2) volume a b) :
    (∫ u in a..b, g u) ^ 2 ≤ (b - a) * ∫ u in a..b, g u ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hba : 0 < b - a := by linarith
  set I := ∫ u in a..b, g u with hI
  set m := I / (b - a) with hm
  have h0 : 0 ≤ ∫ u in a..b, (g u - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
  have e : (∫ u in a..b, (g u - m) ^ 2) =
      (∫ u in a..b, g u ^ 2) - 2 * m * I + m ^ 2 * (b - a) := by
    have : ∀ u, (g u - m) ^ 2 = (g u ^ 2 - 2 * m * g u) + m ^ 2 := fun u => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h0
  have hmI : m * (b - a) = I := div_mul_cancel₀ _ hba.ne'
  have : 0 ≤ (b - a) * ((∫ u in a..b, g u ^ 2) - 2 * m * I + m ^ 2 * (b - a)) :=
    mul_nonneg hba.le h0
  nlinarith

/-- One coordinate of a `C¹` step moves by at most what its speed allows: for
`a ≤ x ≤ y ≤ b`, `(f(y)_s − f(x)_s)² ≤ (b − a)∫_a^b ḟ_s²`. -/
theorem testsDetSteps_move (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    (s : Site l) :
    (f y s - f x s) ^ 2 ≤ (b - a) * ∫ t in a..b, deriv f t s ^ 2 := by
  obtain ⟨hint, hint2⟩ := testsDetSteps_ii f hab hf s
  have hpos : 0 ≤ ∫ t in a..b, |deriv f t s| :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _
  have hmove : |f y s - f x s| ≤ ∫ t in a..b, |deriv f t s| := by
    rcases hxy.eq_or_lt with h | h
    · subst h; simpa using hpos
    have hsub : Set.uIcc x y ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le h.le]
      exact Set.Icc_subset_Icc hx hy
    have hint' : IntervalIntegrable (fun t => deriv f t s) volume x y := hint.mono_set hsub
    have hftc : ∫ t in x..y, deriv f t s = f y s - f x s := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le
        ((continuous_apply s).comp_continuousOn
          (hf.continuousOn.mono (Set.Icc_subset_Icc hx hy))) (fun t ht => ?_) hint'
      have hdf : DifferentiableAt ℝ f t :=
        (hf.differentiableOn one_ne_zero t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩).differentiableAt
          (Icc_mem_nhds (hx.trans_lt ht.1) (ht.2.trans_le hy))
      exact (hasDerivAt_pi.1 hdf.hasDerivAt) s
    rw [← hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs h.le).trans ?_
    have h1 : ∫ t in x..y, |deriv f t s| ≤ ∫ t in a..y, |deriv f t s| :=
      intervalIntegral.integral_mono_interval hx h.le le_rfl
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hint.abs.mono_set (by
          rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (hx.trans h.le)]
          exact Set.Icc_subset_Icc le_rfl hy))
    exact h1.trans (intervalIntegral.integral_mono_interval le_rfl (hx.trans h.le) hy
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint.abs)
  have hcs := testsDetSteps_int_cs hab.le hint.abs (by simpa only [sq_abs] using hint2)
  simp only [sq_abs] at hcs
  calc (f y s - f x s) ^ 2 = |f y s - f x s| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ t in a..b, |deriv f t s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmove 2
    _ ≤ _ := hcs

/-- The integral of a weighted sum of squared speeds is the weighted sum of the integrals. -/
theorem testsDetSteps_int_sum (c : Site l → ℝ) (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ∫ t in a..b, ∑ s, c s * deriv f t s ^ 2 = ∑ s, c s * ∫ t in a..b, deriv f t s ^ 2 := by
  rw [intervalIntegral.integral_finsetSum fun s _ =>
    ((testsDetSteps_ii f hab hf s).2.const_mul (c s))]
  exact Finset.sum_congr rfl fun s _ => intervalIntegral.integral_const_mul _ _

omit [NeZero l] in
/-- Squared speeds have nonnegative integrals over a step. -/
theorem testsDetSteps_int_nonneg (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a ≤ b) (s : Site l) :
    0 ≤ ∫ t in a..b, deriv f t s ^ 2 :=
  intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _

end Calculus

/-! ### Minimal periodic offsets on the dyadic torus -/

/-- The minimal periodic offset `b ∈ ℤ²` of `x ∈ (ℤ/M)²` (§6.2.2): `|b_i| ≤ ⌊M/2⌋`. -/
def testsDetSteps_off {M : ℕ} (x : Site M) : ℤ × ℤ := (x.1.valMinAbs, x.2.valMinAbs)

/-- The minimal offsets of a level-`j` square lie in the box of `testOffs`. -/
theorem testsDetSteps_off_mem (nd j : ℕ) (x : Site (2 ^ (nd - j))) :
    testsDetSteps_off x ∈ testOffs nd j := by
  have hR : (((2 ^ (nd - j) / 2 : ℕ)) : ℤ) = (2 ^ (nd - j) : ℤ) / 2 := by push_cast; rfl
  have hb : ∀ y : ZMod (2 ^ (nd - j)),
      -((2 ^ (nd - j) : ℤ) / 2) ≤ y.valMinAbs ∧ y.valMinAbs ≤ (2 ^ (nd - j) : ℤ) / 2 := by
    intro y
    have h1 := ZMod.natAbs_valMinAbs_le y
    have h2 : |y.valMinAbs| ≤ (2 ^ (nd - j) : ℤ) / 2 := by
      rw [← hR, ← Int.natCast_natAbs]; exact_mod_cast h1
    exact abs_le.1 h2
  simp only [testOffs, testsDetSteps_off, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hb x.1, hb x.2⟩

/-- The square `Q + b` of the minimal offset of `x` is `Q + x`. -/
theorem testsDetSteps_shift (n j : ℕ) (k x : Site (2 ^ (n - j))) :
    interpShift n j k (testsDetSteps_off x) = k + x := by
  simp only [interpShift, testsDetSteps_off, ZMod.coe_valMinAbs]

/-- Distinct points have distinct minimal offsets. -/
theorem testsDetSteps_off_inj {M : ℕ} {x y : Site M}
    (h : testsDetSteps_off x = testsDetSteps_off y) : x = y := by
  simp only [testsDetSteps_off, Prod.mk.injEq, ZMod.valMinAbs_inj] at h
  exact Prod.ext h.1 h.2

/-- `⟨b⟩ ≥ 1 + |b_i|` for both coordinates. -/
theorem testsDetSteps_jap_ge (b : ℤ × ℤ) :
    1 + |(b.1 : ℝ)| ≤ interpJap b ∧ 1 + |(b.2 : ℝ)| ≤ interpJap b := by
  unfold interpJap
  have e : (((max |b.1| |b.2| : ℤ)) : ℝ) = max |(b.1 : ℝ)| |(b.2 : ℝ)| := by push_cast; rfl
  rw [e]
  constructor <;>
    linarith [le_max_left |(b.1 : ℝ)| |(b.2 : ℝ)|, le_max_right |(b.1 : ℝ)| |(b.2 : ℝ)|]

/-- `⟨b⟩ ≥ 1`. -/
theorem testsDetSteps_jap_one (b : ℤ × ℤ) : 1 ≤ interpJap b := by
  have := (testsDetSteps_jap_ge b).1
  linarith [abs_nonneg (b.1 : ℝ)]

/-- `∑_{|v| ≤ R} (1 + |v|)^{−2} ≤ 3 − 2/(R + 1)`. -/
private theorem testsDetSteps_icc_sum (R : ℕ) :
    ∑ v ∈ Finset.Icc (-(R : ℤ)) R, 1 / (1 + |(v : ℝ)|) ^ 2 ≤ 3 - 2 / ((R : ℝ) + 1) := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    have hI : Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert (-((R : ℤ) + 1)) (insert ((R : ℤ) + 1) (Finset.Icc (-(R : ℤ)) R)) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have hn1 : -((R : ℤ) + 1) ∉ insert ((R : ℤ) + 1) (Finset.Icc (-(R : ℤ)) R) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn2 : ((R : ℤ) + 1) ∉ Finset.Icc (-(R : ℤ)) R := by
      simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hn1, Finset.sum_insert hn2]
    have e1 : |((-((R : ℤ) + 1) : ℤ) : ℝ)| = (R : ℝ) + 1 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    have e2 : |(((R : ℤ) + 1 : ℤ) : ℝ)| = (R : ℝ) + 1 := by
      push_cast; rw [abs_of_nonneg (by positivity)]
    rw [e1, e2]
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have key : ∀ r : ℝ, 0 ≤ r →
        2 * (1 / (1 + (r + 1)) ^ 2) ≤ 2 / (r + 1) - 2 / (r + 1 + 1) := by
      intro r hr
      rw [div_sub_div _ _ (by positivity) (by positivity), ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have := key R hR
    push_cast
    linarith

/-- `∑_{y ∈ ℤ/M} (1 + |y|)^{−2} ≤ 3` with `|y|` the minimal absolute value. -/
private theorem testsDetSteps_zsum (M : ℕ) [NeZero M] :
    ∑ y : ZMod M, 1 / (1 + |((y.valMinAbs : ℤ) : ℝ)|) ^ 2 ≤ 3 := by
  have hinj : Set.InjOn (fun y : ZMod M => y.valMinAbs) (Finset.univ : Finset (ZMod M)) :=
    fun a _ b _ h => (ZMod.valMinAbs_inj).1 h
  rw [← Finset.sum_image (f := fun v : ℤ => 1 / (1 + |(v : ℝ)|) ^ 2) hinj]
  have hsub : Finset.univ.image (fun y : ZMod M => y.valMinAbs) ⊆ Finset.Icc (-(M : ℤ)) M := by
    intro v hv
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv
    have h1 := ZMod.natAbs_valMinAbs_le y
    have h2 : M / 2 ≤ M := Nat.div_le_self _ _
    simp only [Finset.mem_Icc]
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have := testsDetSteps_icc_sum M
  have : 0 ≤ 2 / ((M : ℝ) + 1) := by positivity
  linarith

/-- `∑_{x ∈ (ℤ/M)²} ⟨b_x⟩^{−9} ≤ 9` over the minimal offsets. -/
theorem testsDetSteps_wsum (M : ℕ) [NeZero M] :
    ∑ x : Site M, 1 / interpJap (testsDetSteps_off x) ^ 9 ≤ 9 := by
  have hle : ∀ x : Site M, 1 / interpJap (testsDetSteps_off x) ^ 9 ≤
      1 / (1 + |((x.1.valMinAbs : ℤ) : ℝ)|) ^ 2 * (1 / (1 + |((x.2.valMinAbs : ℤ) : ℝ)|) ^ 2) := by
    intro x
    obtain ⟨h1, h2⟩ := testsDetSteps_jap_ge (testsDetSteps_off x)
    have hJ := testsDetSteps_jap_one (testsDetSteps_off x)
    simp only [testsDetSteps_off] at h1 h2 hJ ⊢
    set J := interpJap (x.1.valMinAbs, x.2.valMinAbs)
    have ha : 0 < 1 + |((x.1.valMinAbs : ℤ) : ℝ)| := by positivity
    have hb : 0 < 1 + |((x.2.valMinAbs : ℤ) : ℝ)| := by positivity
    rw [div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) (by positivity)]
    calc (1 + |((x.1.valMinAbs : ℤ) : ℝ)|) ^ 2 * (1 + |((x.2.valMinAbs : ℤ) : ℝ)|) ^ 2
        ≤ J ^ 2 * J ^ 2 := by gcongr
      _ = J ^ 4 * 1 := by ring
      _ ≤ J ^ 4 * J ^ 5 := by gcongr; exact one_le_pow₀ hJ
      _ = J ^ 9 := by ring
  refine (Finset.sum_le_sum fun x _ => hle x).trans ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have h := testsDetSteps_zsum M
  have h0 : 0 ≤ ∑ y : ZMod M, 1 / (1 + |((y.valMinAbs : ℤ) : ℝ)|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

/-! ### Squares, weights and hats -/

section Dyadic

private theorem testsDetSteps_pow_split {n j : ℕ} (hj : j ≤ n) :
    (2 : ℕ) ^ n = 2 ^ j * 2 ^ (n - j) := by
  rw [← pow_add, Nat.add_sub_cancel' hj]

private theorem testsDetSteps_corner_add_val {n j : ℕ} (hj : j ≤ n) (p : ZMod (2 ^ (n - j))) (s : ℕ)
    (hs : s < 2 ^ j) :
    (((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) + (s : ZMod (2 ^ n))).val = 2 ^ j * p.val + s := by
  rw [← Nat.cast_add, ZMod.val_cast_of_lt]
  have hp := ZMod.val_lt p
  rw [testsDetSteps_pow_split hj]
  calc 2 ^ j * p.val + s < 2 ^ j * p.val + 2 ^ j := by omega
    _ = 2 ^ j * (p.val + 1) := by ring
    _ ≤ 2 ^ j * 2 ^ (n - j) := Nat.mul_le_mul_left _ hp

private theorem testsDetSteps_sq_corner_add {n j : ℕ} (hj : j ≤ n) (k : Site (2 ^ (n - j)))
    (s₁ s₂ : ℕ) (h₁ : s₁ < 2 ^ j) (h₂ : s₂ < 2 ^ j) :
    interpSq n j (interpCorner n j k + ((s₁ : ZMod (2 ^ n)), (s₂ : ZMod (2 ^ n)))) = k := by
  have hd : 0 < 2 ^ j := by positivity
  have h1 : ∀ (p : ZMod (2 ^ (n - j))) (s : ℕ), s < 2 ^ j →
      ((((((2 ^ j * p.val : ℕ) : ZMod (2 ^ n)) + (s : ZMod (2 ^ n))).val / 2 ^ j : ℕ)) :
        ZMod (2 ^ (n - j))) = p := by
    intro p s hs
    rw [testsDetSteps_corner_add_val hj p s hs, Nat.mul_add_div hd, Nat.div_eq_of_lt hs, add_zero,
      ZMod.natCast_zmod_val]
  exact Prod.ext (h1 k.1 s₁ h₁) (h1 k.2 s₂ h₂)

private theorem testsDetSteps_sq_card {n j : ℕ} (hj : j ≤ n) (k : Site (2 ^ (n - j))) :
    (2 ^ j) ^ 2 ≤ (Finset.univ.filter fun x : Site (2 ^ n) => interpSq n j x = k).card := by
  have hcard : (Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j)).card = (2 ^ j) ^ 2 := by
    simp [sq]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun s => interpCorner n j k + ((s.1 : ZMod (2 ^ n)), (s.2 : ZMod (2 ^ n)))) ?_ ?_
  · intro s hs
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact testsDetSteps_sq_corner_add hj k _ _ hs.1 hs.2
  · intro s hs s' hs' e
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hs hs'
    have e1 := congrArg (fun y : Site (2 ^ n) => y.1.val) e
    have e2 := congrArg (fun y : Site (2 ^ n) => y.2.val) e
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2
    unfold interpCorner at e1 e2
    rw [testsDetSteps_corner_add_val hj _ _ hs.1, testsDetSteps_corner_add_val hj _ _ hs'.1] at e1
    rw [testsDetSteps_corner_add_val hj _ _ hs.2, testsDetSteps_corner_add_val hj _ _ hs'.2] at e2
    exact Prod.ext (by omega) (by omega)

/-- `G_u ≥ 0`. -/
theorem testsDetSteps_max_nonneg {N : ℕ} [NeZero N] (u : Site N → ℝ) (x : Site N) :
    0 ≤ interpMax u x :=
  maximal_nonneg _ (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) x

/-- `α_Q ≥ 0`. -/
theorem testsDetSteps_alpha_nonneg {n j : ℕ} (u : Site (2 ^ n) → ℝ) (k : Site (2 ^ (n - j))) :
    0 ≤ interpAlpha n u j k :=
  mul_nonneg (by positivity) (Real.iInf_nonneg fun x => testsDetSteps_max_nonneg u x.val)

/-- `α_Q² ≤ ∑_{x ∈ Q} G_u(x)²` (§6.2.2): `α_Q = 2^j inf_Q G_u` and `Q` has `4^j` points. -/
theorem testsDetSteps_alpha_sq (n j : ℕ) (hj : j ≤ n) (u : Site (2 ^ n) → ℝ)
    (k : Site (2 ^ (n - j))) :
    interpAlpha n u j k ^ 2 ≤
      ∑ x ∈ Finset.univ.filter (fun x : Site (2 ^ n) => interpSq n j x = k), interpMax u x ^ 2 := by
  set m := ⨅ x : {x : Site (2 ^ n) // interpSq n j x = k}, interpMax u x.val with hm
  have hm0 : 0 ≤ m := Real.iInf_nonneg fun x => testsDetSteps_max_nonneg u x.val
  have hc := testsDetSteps_sq_card hj k
  calc interpAlpha n u j k ^ 2 = ((2 ^ j) ^ 2 : ℕ) * m ^ 2 := by
        unfold interpAlpha; push_cast; ring
    _ ≤ ((Finset.univ.filter fun x : Site (2 ^ n) => interpSq n j x = k).card : ℝ) * m ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = ∑ x ∈ Finset.univ.filter (fun x : Site (2 ^ n) => interpSq n j x = k), m ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => ?_
        have : m ≤ interpMax u x := ciInf_le (Set.finite_range
          (fun y : {x : Site (2 ^ n) // interpSq n j x = k} => interpMax u y.val)).bddBelow
            ⟨x, (Finset.mem_filter.1 hx).2⟩
        exact pow_le_pow_left₀ hm0 this 2

/-- A sum over the pieces of a function of their levels, with at most `N_mul` pieces at each
level: `∑_J f(m_J) ≤ N_mul ∑_{e < B} f(e)` for `f ≥ 0` vanishing from `B` on. -/
theorem testsDetSteps_fiber (Ne B Nmul : ℕ) (ep : ℕ → ℕ) (f : ℕ → ℝ) (hf : ∀ e, 0 ≤ f e)
    (hB : ∀ e, B ≤ e → f e = 0)
    (hN : ∀ e, ((Finset.range Ne).filter (fun J => ep J = e)).card ≤ Nmul) :
    ∑ J ∈ Finset.range Ne, f (ep J) ≤ Nmul * ∑ e ∈ Finset.range B, f e := by
  classical
  have h1 : ∑ J ∈ Finset.range Ne, f (ep J) =
      ∑ J ∈ (Finset.range Ne).filter (fun J => ep J < B), f (ep J) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with h
    · rfl
    · exact hB _ (not_lt.1 h)
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := ep) (t := Finset.range B)
    (fun J hJ => Finset.mem_range.2 (Finset.mem_filter.1 hJ).2), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hc : ∀ J ∈ ((Finset.range Ne).filter (fun J => ep J < B)).filter (fun J => ep J = e),
      f (ep J) = f e := fun J hJ => by rw [(Finset.mem_filter.1 hJ).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf e)
  have hsub : ((Finset.range Ne).filter (fun J => ep J < B)).filter (fun J => ep J = e) ⊆
      (Finset.range Ne).filter (fun J => ep J = e) := by
    intro J hJ
    simp only [Finset.mem_filter] at hJ ⊢
    exact ⟨hJ.1.1, hJ.2⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (hN e)

/-- `∑_{e ≤ j} 2^{e−j} ≤ 2`. -/
theorem testsDetSteps_geom (j : ℕ) : ∑ e ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - e) ≤ 2 := by
  have h := Finset.sum_range_reflect (fun i => (1 / 2 : ℝ) ^ i) (j + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  exact sum_geometric_two_le (j + 1)

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The lifted interpolant `u_j↑ = ∑_Q u_j(x_Q)φ_Q↑` (§6.2.2). -/
theorem testsDetSteps_lift_U (n j : ℕ) (u : Site (2 ^ n) → ℝ) :
    interpLift l n (interpU n u j) =
      ∑ k : Site (2 ^ (n - j)), interpNode u j (interpCorner n j k) • testHat l n j k := by
  funext a
  simp only [interpLift, interpU, testHat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [NeZero l] in
/-- Nestedness lifted: `u_{j+1}↑ = ∑_Q u_{j+1}(x_Q)φ_Q↑` on the level-`j` hats. -/
theorem testsDetSteps_lift_U1 (n j : ℕ) (hj : j < n) (u : Site (2 ^ n) → ℝ) :
    interpLift l n (interpU n u (j + 1)) =
      ∑ k : Site (2 ^ (n - j)), interpU n u (j + 1) (interpCorner n j k) • testHat l n j k := by
  funext a
  simp only [interpLift, testHat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact interp_nested n j hj u _

omit [NeZero l] in
/-- The detail `h_j↑ = u_j↑ − u_{j+1}↑` on the level-`j` hats (§6.2.2). -/
theorem testsDetSteps_lift_detail (n j : ℕ) (hj : j < n) (u : Site (2 ^ n) → ℝ) :
    interpLift l n (interpU n u j) - interpLift l n (interpU n u (j + 1)) =
      ∑ k : Site (2 ^ (n - j)), (interpU n u j (interpCorner n j k) -
        interpU n u (j + 1) (interpCorner n j k)) • testHat l n j k := by
  rw [testsDetSteps_lift_U, testsDetSteps_lift_U1 n j hj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [interp_node_eq n j hj.le u k, sub_smul]

omit [NeZero l] in
/-- The level-`j` hats lifted to the sites sum to one. -/
theorem testsDetSteps_hat_sum (n j : ℕ) :
    ∑ k : Site (2 ^ (n - j)), testHat l n j k = fun _ => 1 := by
  funext a
  simp only [testHat, Finset.sum_apply]
  exact interp_hat_sum n j _

omit [NeZero l] in
/-- The top interpolant is constant. -/
theorem testsDetSteps_lift_top (n : ℕ) (u : Site (2 ^ n) → ℝ) :
    interpLift l n (interpU n u n) = fun _ => interpU n u n 0 := by
  funext a
  exact interp_top n u _ 0

end Dyadic

/-! ### Bilinear forms of a symmetric matrix with zero row sums -/

section Bilinear

variable {l : ℕ} [NeZero l]

/-- `wᵀNz` as a double sum. -/
theorem testsDetSteps_bil (N : Matrix (Site l) (Site l) ℝ) (x y : Site l → ℝ) :
    x ⬝ᵥ (N *ᵥ y) = ∑ a, ∑ b, x a * N a b * y b := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- A matrix with zero row sums kills constants on the right. -/
theorem testsDetSteps_mulVec_const (N : Matrix (Site l) (Site l) ℝ) (hN : ∀ a, ∑ b, N a b = 0)
    (κ : ℝ) : N *ᵥ (fun _ => κ) = 0 := by
  funext a
  simp only [mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul, hN a, zero_mul]

/-- A symmetric matrix gives a symmetric form. -/
theorem testsDetSteps_bil_symm (N : Matrix (Site l) (Site l) ℝ) (hNs : Nᵀ = N)
    (x y : Site l → ℝ) : x ⬝ᵥ (N *ᵥ y) = y ⬝ᵥ (N *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hNs, dotProduct_comm]

/-- A symmetric matrix with zero row sums kills constants on the left. -/
theorem testsDetSteps_bil_const (N : Matrix (Site l) (Site l) ℝ) (hNs : Nᵀ = N)
    (hN : ∀ a, ∑ b, N a b = 0) (κ : ℝ) (y : Site l → ℝ) : (fun _ => κ) ⬝ᵥ (N *ᵥ y) = 0 := by
  rw [testsDetSteps_bil_symm N hNs, testsDetSteps_mulVec_const N hN, dotProduct_zero]

/-- The expansion of a form on two hat expansions of the same level, after subtracting the
second field's nodal value at the first node:
`fᵀNg = ∑_Q β_Q ∑_x (γ_{Q+x} − γ_Q) φ_QᵀNφ_{Q+x}` for `f = ∑β_Qφ_Q`, `g = ∑γ_Qφ_Q`. -/
theorem testsDetSteps_expand (N : Matrix (Site l) (Site l) ℝ) (hN : ∀ a, ∑ b, N a b = 0)
    (n j : ℕ) (β γ : Site (2 ^ (n - j)) → ℝ) :
    (∑ k, β k • testHat l n j k) ⬝ᵥ (N *ᵥ ∑ k, γ k • testHat l n j k) =
      ∑ k, β k * ∑ x, (γ (k + x) - γ k) *
        (testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j (k + x))) := by
  have h0 : ∀ k, ∑ k', testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j k') = 0 := by
    intro k
    rw [← dotProduct_sum, ← mulVec_sum, testsDetSteps_hat_sum, testsDetSteps_mulVec_const N hN,
      dotProduct_zero]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_dotProduct, mulVec_sum, dotProduct_sum, smul_eq_mul]
  congr 1
  have e0 : ∀ k', testHat l n j k ⬝ᵥ (N *ᵥ (γ k' • testHat l n j k')) =
      γ k' * (testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j k')) := fun k' => by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [e0]
  have e1 : ∑ x, (γ (k + x) - γ k) * (testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j (k + x))) =
      ∑ k', (γ k' - γ k) * (testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j k')) :=
    Fintype.sum_equiv (Equiv.addLeft k) _ _ (fun _ => rfl)
  rw [e1]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0 k, mul_zero, sub_zero]

/-- The expansion of `fᵀNg` for `g = ∑γ_Qφ_Q` on the level-`m` hats, by output squares:
`fᵀNg = ∑_Q ∑_x (γ_{Q+x} − γ_Q) ∑_{a ∈ Q} f_a(Nφ_{Q+x})_a`. -/
theorem testsDetSteps_expand_vec (N : Matrix (Site l) (Site l) ℝ) (hN : ∀ a, ∑ b, N a b = 0)
    (n m : ℕ) (γ : Site (2 ^ (n - m)) → ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ (N *ᵥ ∑ k, γ k • testHat l n m k) =
      ∑ k, ∑ x, (γ (k + x) - γ k) *
        ∑ a ∈ Finset.univ.filter (fun a => interpSq n m (interpSite l n a) = k),
          f a * (N *ᵥ testHat l n m (k + x)) a := by
  have h0 : ∀ a, ∑ k', (N *ᵥ testHat l n m k') a = 0 := by
    intro a
    rw [← Finset.sum_apply, ← mulVec_sum, testsDetSteps_hat_sum, testsDetSteps_mulVec_const N hN]
    rfl
  have hrow : ∀ a, (N *ᵥ ∑ k, γ k • testHat l n m k) a =
      ∑ x, (γ (interpSq n m (interpSite l n a) + x) - γ (interpSq n m (interpSite l n a))) *
        (N *ᵥ testHat l n m (interpSq n m (interpSite l n a) + x)) a := by
    intro a
    set Q := interpSq n m (interpSite l n a)
    rw [mulVec_sum, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have e1 : ∑ x, (γ (Q + x) - γ Q) * (N *ᵥ testHat l n m (Q + x)) a =
        ∑ k', (γ k' - γ Q) * (N *ᵥ testHat l n m k') a :=
      Fintype.sum_equiv (Equiv.addLeft Q) _ _ (fun _ => rfl)
    rw [e1]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0 a, mul_zero, sub_zero]
  rw [dotProduct]
  simp only [hrow]
  rw [← Finset.sum_fiberwise Finset.univ (fun a => interpSq n m (interpSite l n a))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : ∀ a ∈ Finset.univ.filter (fun a => interpSq n m (interpSite l n a) = k),
      f a * ∑ x, (γ (interpSq n m (interpSite l n a) + x) - γ (interpSq n m (interpSite l n a))) *
        (N *ᵥ testHat l n m (interpSq n m (interpSite l n a) + x)) a =
      ∑ x, (γ (k + x) - γ k) * (f a * (N *ᵥ testHat l n m (k + x)) a) := by
    intro a ha
    rw [(Finset.mem_filter.1 ha).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl e2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

end Bilinear

/-! ### The scalar and vector sums -/

section Sums

variable {l : ℕ} [NeZero l]

/-- `|∑_k β_k ∑_x δ_kx H_kx| ≤ ∑_k ∑_x |β_k||δ_kx||H_kx|`. -/
private theorem testsDetSteps_abs2 {ι κ : Type*} (s : Finset ι) (t : Finset κ) (β : ι → ℝ)
    (δ H : ι → κ → ℝ) :
    |∑ k ∈ s, β k * ∑ x ∈ t, δ k x * H k x| ≤ ∑ k ∈ s, ∑ x ∈ t, |β k| * |δ k x| * |H k x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by rw [abs_mul, mul_assoc]

/-- The nodal oscillation bounds of §6.2.2 with the constant `C`. -/
def testsDetSteps_OscBound (C : ℝ) : Prop :=
  ∀ (n j : ℕ) (u : Site (2 ^ n) → ℝ) (k : Site (2 ^ (n - j))) (b : ℤ × ℤ), j ≤ n →
    |interpU n u j (interpCorner n j (interpShift n j k b)) -
        interpU n u j (interpCorner n j k)| ≤ C * interpJap b ^ 3 * interpAlpha n u j k ∧
    (j < n → |interpU n u (j + 1) (interpCorner n j (interpShift n j k b)) -
        interpU n u (j + 1) (interpCorner n j k)| ≤ C * interpJap b ^ 3 * interpAlpha n u j k)

/-- The scalar sum of §6.2.4: telescoping `(u_m↑, v_m↑)` into the pairs `(h_j(u), v_j)` and
`(u_{j+1}, h_j(v))`, `m ≤ j < n`, and expanding on the level-`j` hats,
`|u_m↑ᵀNv_m↑| ≤ ∑_j ∑_Q ∑_b C⟨b⟩³(A_Q(u)α_Q(v) + A_Q(v)α_Q(u))|φ_QᵀNφ_{Q+b}|`. -/
theorem testsDetSteps_scalar (C : ℝ) (hosc : testsDetSteps_OscBound C)
    (N : Matrix (Site l) (Site l) ℝ) (hNs : Nᵀ = N) (hN : ∀ a, ∑ b, N a b = 0) (n m : ℕ)
    (hm : m ≤ n) (u v : Site (2 ^ n) → ℝ) :
    |interpLift l n (interpU n u m) ⬝ᵥ (N *ᵥ interpLift l n (interpU n v m))| ≤
      ∑ j ∈ Finset.Ico m n, ∑ k : Site (2 ^ (n - j)), ∑ x : Site (2 ^ (n - j)),
        C * interpJap (testsDetSteps_off x) ^ 3 *
          (interpA n u j k * interpAlpha n v j k + interpA n v j k * interpAlpha n u j k) *
            |testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j (k + x))| := by
  set L : ℕ → Site l → ℝ := fun j => interpLift l n (interpU n u j) with hL
  set L' : ℕ → Site l → ℝ := fun j => interpLift l n (interpU n v j) with hL'
  set F : ℕ → ℝ := fun j => L j ⬝ᵥ (N *ᵥ L' j) with hF
  have htel : ∀ d, F m - F (m + d) = ∑ j ∈ Finset.Ico m (m + d), (F j - F (j + 1)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ← ih]
      ring
  have htop : F n = 0 := by
    simp only [hF, hL, hL', testsDetSteps_lift_top]
    exact testsDetSteps_bil_const N hNs hN _ _
  have hFm : F m = ∑ j ∈ Finset.Ico m n, (F j - F (j + 1)) := by
    have := htel (n - m)
    rw [Nat.add_sub_cancel' hm, htop, sub_zero] at this
    exact this
  have hstep : ∀ j ∈ Finset.Ico m n, |F j - F (j + 1)| ≤
      ∑ k : Site (2 ^ (n - j)), ∑ x : Site (2 ^ (n - j)),
        C * interpJap (testsDetSteps_off x) ^ 3 *
          (interpA n u j k * interpAlpha n v j k + interpA n v j k * interpAlpha n u j k) *
            |testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j (k + x))| := by
    intro j hj
    have hjn : j < n := (Finset.mem_Ico.1 hj).2
    have e : F j - F (j + 1) = (L j - L (j + 1)) ⬝ᵥ (N *ᵥ L' j) +
        (L' j - L' (j + 1)) ⬝ᵥ (N *ᵥ L (j + 1)) := by
      rw [testsDetSteps_bil_symm N hNs (L' j - L' (j + 1))]
      simp only [hF, sub_dotProduct, mulVec_sub, dotProduct_sub]
      ring
    have e1 : (L j - L (j + 1)) ⬝ᵥ (N *ᵥ L' j) = ∑ k, (interpU n u j (interpCorner n j k) -
        interpU n u (j + 1) (interpCorner n j k)) * ∑ x,
          (interpNode v j (interpCorner n j (k + x)) - interpNode v j (interpCorner n j k)) *
            (testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j (k + x))) := by
      simp only [hL, hL']
      rw [testsDetSteps_lift_detail n j hjn, testsDetSteps_lift_U]
      exact testsDetSteps_expand N hN n j _ _
    have e2 : (L' j - L' (j + 1)) ⬝ᵥ (N *ᵥ L (j + 1)) = ∑ k, (interpU n v j (interpCorner n j k) -
        interpU n v (j + 1) (interpCorner n j k)) * ∑ x,
          (interpU n u (j + 1) (interpCorner n j (k + x)) -
            interpU n u (j + 1) (interpCorner n j k)) *
            (testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j (k + x))) := by
      simp only [hL, hL']
      rw [testsDetSteps_lift_detail n j hjn, testsDetSteps_lift_U1 n j hjn]
      exact testsDetSteps_expand N hN n j _ _
    rw [e, e1, e2]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (testsDetSteps_abs2 _ _ _ _ _) (testsDetSteps_abs2 _ _ _ _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hb := testsDetSteps_shift n j k x
    have h1 := (hosc n j v k (testsDetSteps_off x) hjn.le).1
    have h2 := (hosc n j u k (testsDetSteps_off x) hjn.le).2 hjn
    rw [hb, interp_node_eq n j hjn.le v k, interp_node_eq n j hjn.le v (k + x)] at h1
    rw [hb] at h2
    have hA1 : |interpU n u j (interpCorner n j k) - interpU n u (j + 1) (interpCorner n j k)| =
        interpA n u j k := rfl
    have hA2 : |interpU n v j (interpCorner n j k) - interpU n v (j + 1) (interpCorner n j k)| =
        interpA n v j k := rfl
    rw [hA1, hA2]
    have hH := abs_nonneg (testHat l n j k ⬝ᵥ (N *ᵥ testHat l n j (k + x)))
    have hAu : 0 ≤ interpA n u j k := abs_nonneg _
    have hAv : 0 ≤ interpA n v j k := abs_nonneg _
    have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hAu) hH
    have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hAv) hH
    nlinarith
  show |F m| ≤ _
  rw [hFm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep)

/-- The vector sum of §6.2.4: subtracting `v_m(x_Q)` for each output square `Q` of level `m`,
`|fᵀNv_m↑| ≤ ∑_Q ∑_b C⟨b⟩³α_Q(v)|∑_{a ∈ Q} f_a(Nφ_{Q+b})_a|`. -/
theorem testsDetSteps_vector (C : ℝ) (hosc : testsDetSteps_OscBound C)
    (N : Matrix (Site l) (Site l) ℝ) (hN : ∀ a, ∑ b, N a b = 0) (n m : ℕ) (hm : m ≤ n)
    (v : Site (2 ^ n) → ℝ) (f : Site l → ℝ) :
    |f ⬝ᵥ (N *ᵥ interpLift l n (interpU n v m))| ≤
      ∑ k : Site (2 ^ (n - m)), ∑ x : Site (2 ^ (n - m)),
        C * interpJap (testsDetSteps_off x) ^ 3 * interpAlpha n v m k *
          |∑ a ∈ Finset.univ.filter (fun a => interpSq n m (interpSite l n a) = k),
            f a * (N *ᵥ testHat l n m (k + x)) a| := by
  rw [testsDetSteps_lift_U, testsDetSteps_expand_vec N hN n m _ f]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := (hosc n m v k (testsDetSteps_off x) hm).1
  rw [testsDetSteps_shift, interp_node_eq n m hm v k, interp_node_eq n m hm v (k + x)] at h1
  exact h1

/-- The lifted support of a level-`j` hat lies in at most four cells of the level-`(j + e)`
grid: its mass is at most four times a bound on the cell masses. -/
theorem testsDetSteps_hat_mass (n j e : ℕ) (hje : j + e ≤ n) (c : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) (M : ℝ) (hM : ∀ I, (interpGrid l n (j + e)).cellMass c I ≤ M)
    (k : Site (2 ^ (n - j))) :
    (∑ a, if interpHat n j k (interpSite l n a) ≠ 0 then c a else 0) ≤ 4 * M := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  -- the coordinate index and its level-`j` and level-`(j + e)` intervals
  have hT : ∀ t : ZMod l, t.val * 2 ^ n / l < 2 ^ n := by
    intro t
    rw [Nat.div_lt_iff_lt_mul hl]
    have := ZMod.val_lt t
    have h2 : 0 < 2 ^ n := by positivity
    nlinarith
  have hval : ∀ t : ZMod l, (interpIdx l n t).val = t.val * 2 ^ n / l := fun t =>
    ZMod.val_cast_of_lt (hT t)
  have hsplit : (2 : ℕ) ^ n = 2 ^ j * 2 ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hqlt : ∀ t : ZMod l, t.val * 2 ^ n / l / 2 ^ j < 2 ^ (n - j) := by
    intro t
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm (2 ^ (n - j)) (2 ^ j), ← hsplit]
    exact hT t
  -- candidate cells
  have hcand : ∀ (p : ZMod (2 ^ (n - j))) (d : Fin 2),
      (p - ((d : ℕ) : ZMod (2 ^ (n - j)))).val / 2 ^ e < 2 ^ (n - (j + e)) := by
    intro p d
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show n - (j + e) + e = n - j by omega]
    exact ZMod.val_lt _
  set cand : ZMod (2 ^ (n - j)) → Fin 2 → Fin (interpGrid l n (j + e)).k₁ := fun p d =>
    ⟨(p - ((d : ℕ) : ZMod (2 ^ (n - j)))).val / 2 ^ e, hcand p d⟩ with hcand_def
  set cand2 : ZMod (2 ^ (n - j)) → Fin 2 → Fin (interpGrid l n (j + e)).k₂ := fun p d =>
    ⟨(p - ((d : ℕ) : ZMod (2 ^ (n - j)))).val / 2 ^ e, hcand p d⟩ with hcand2_def
  -- a nonzero coordinate weight puts the coordinate in a candidate interval
  have hcoord : ∀ (p : ZMod (2 ^ (n - j))) (t : ZMod l),
      interpHat1 n j p (interpIdx l n t) ≠ 0 → ∃ d : Fin 2,
        (interpArc l n (j + e) t).val = (p - ((d : ℕ) : ZMod (2 ^ (n - j)))).val / 2 ^ e := by
    intro p t h
    set q := t.val * 2 ^ n / l / 2 ^ j with hq
    have hq' : (interpIdx l n t).val / 2 ^ j = q := by rw [hval]
    have harc : (interpArc l n (j + e) t).val = q / 2 ^ e := by
      set x := t.val * 2 ^ n / l with hx
      have hlt : x / 2 ^ (j + e) < 2 ^ (n - (j + e)) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
          show n - (j + e) + (j + e) = n by omega]
        exact hT t
      have hdd : ∀ y : ℕ, y / 2 ^ (j + e) = y / 2 ^ j / 2 ^ e := fun y => by
        rw [Nat.div_div_eq_div_mul, pow_add]
      show x / 2 ^ (j + e) % 2 ^ (n - (j + e)) = q / 2 ^ e
      rw [Nat.mod_eq_of_lt hlt, hq, hdd]
    unfold interpHat1 at h
    rw [hq'] at h
    by_cases h0 : p = (q : ZMod (2 ^ (n - j)))
    · refine ⟨0, ?_⟩
      rw [harc]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
      rw [h0, ZMod.val_cast_of_lt (hqlt t)]
    · have h1 : p = (q : ZMod (2 ^ (n - j))) + 1 := by
        by_contra h1
        simp only [h0, h1, ite_false, add_zero] at h
        exact h rfl
      refine ⟨1, ?_⟩
      rw [harc]
      simp only [Fin.val_one, Nat.cast_one]
      rw [h1, add_sub_cancel_right, ZMod.val_cast_of_lt (hqlt t)]
  -- the sum
  have hpt : ∀ a, (if interpHat n j k (interpSite l n a) ≠ 0 then c a else 0) ≤
      ∑ d : Fin 2 × Fin 2,
        (if (interpGrid l n (j + e)).cell a = (cand k.1 d.1, cand2 k.2 d.2) then c a else 0) := by
    intro a
    split_ifs with h
    · have h' := h
      unfold interpHat at h'
      obtain ⟨d1, hd1⟩ := hcoord k.1 a.1 (left_ne_zero_of_mul h')
      obtain ⟨d2, hd2⟩ := hcoord k.2 a.2 (right_ne_zero_of_mul h')
      have hcell : (interpGrid l n (j + e)).cell a = (cand k.1 d1, cand2 k.2 d2) :=
        Prod.ext (Fin.ext hd1) (Fin.ext hd2)
      refine le_trans ?_ (Finset.single_le_sum (f := fun d : Fin 2 × Fin 2 =>
        if (interpGrid l n (j + e)).cell a = (cand k.1 d.1, cand2 k.2 d.2) then c a else 0)
        (fun d _ => by split_ifs <;> [exact hc a; exact le_rfl]) (Finset.mem_univ (d1, d2)))
      show c a ≤ if (interpGrid l n (j + e)).cell a = (cand k.1 d1, cand2 k.2 d2) then c a else 0
      simp [hcell]
    · exact Finset.sum_nonneg fun d _ => by split_ifs <;> [exact hc a; exact le_rfl]
  refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
  rw [Finset.sum_comm]
  calc ∑ d : Fin 2 × Fin 2, ∑ a,
        (if (interpGrid l n (j + e)).cell a = (cand k.1 d.1, cand2 k.2 d.2) then c a else 0)
      = ∑ d : Fin 2 × Fin 2, (interpGrid l n (j + e)).cellMass c (cand k.1 d.1, cand2 k.2 d.2) :=
        Finset.sum_congr rfl fun d _ => rfl
    _ ≤ ∑ _d : Fin 2 × Fin 2, M := Finset.sum_le_sum fun d _ => hM _
    _ = 4 * M := by simp [Finset.sum_const, Finset.card_univ]

end Sums

/-! ### One piece: summation by parts -/

section Piece

variable {l : ℕ} [NeZero l]

/-- Summation by parts on a piece `[p, q]` with `𝒩(p) = 0`:
`∑_j X_{j+1}ᵀ(𝒩_{j+1} − 𝒩_j)Y_{j+1} = X_qᵀ𝒩_qY_q − ∑_j ((X_{j+1} − X_j)ᵀ𝒩_jY_{j+1} +
X_jᵀ𝒩_j(Y_{j+1} − Y_j))`. -/
theorem testsDetSteps_abel (N : ℕ → Matrix (Site l) (Site l) ℝ) (X Y : ℕ → Site l → ℝ)
    (p q : ℕ) (hpq : p ≤ q) (hN0 : N p = 0) :
    ∑ j ∈ Finset.Ico p q, X (j + 1) ⬝ᵥ ((N (j + 1) - N j) *ᵥ Y (j + 1)) =
      X q ⬝ᵥ (N q *ᵥ Y q) - ∑ j ∈ Finset.Ico p q,
        ((X (j + 1) - X j) ⬝ᵥ (N j *ᵥ Y (j + 1)) + X j ⬝ᵥ (N j *ᵥ (Y (j + 1) - Y j))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero => simp [hN0]
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      ih (by omega)]
    simp only [sub_mulVec, dotProduct_sub, mulVec_sub, sub_dotProduct]
    ring

/-- One piece of the martingale term, after summation by parts and the split
`X = (X − U) + U`, `Y = (Y − U') + U'` into residuals and smooth fields: the residual pairs
cost the matrix tests, the mixed pairs the vector tests on output squares, and the smooth pair
the final scalar term. `Λ` bounds the residual norms at the nodes and the total variation. -/
theorem testsDetSteps_piece {ι : Type*} [Fintype ι] (μ : Site l → ℝ)
    (N : ℕ → Matrix (Site l) (Site l) ℝ) (X Y : ℕ → Site l → ℝ) (U U' : Site l → ℝ)
    (p q : ℕ) (hpq : p ≤ q) (hN0 : N p = 0) (hsym : ∀ k, p ≤ k → k ≤ q → (N k)ᵀ = N k) (Z : ℝ)
    (hZ : 0 ≤ Z)
    (hMT : ∀ k, p ≤ k → k ≤ q → ∀ f h : Site l → ℝ, |f ⬝ᵥ (N k *ᵥ h)| ≤
      Z * Real.sqrt (∑ a, μ a * f a ^ 2) * Real.sqrt (∑ a, μ a * h a ^ 2))
    (Qs : ι → Finset (Site l)) (ω ω' : ι → ℝ)
    (hV : ∀ k, p ≤ k → k ≤ q → ∀ f : Site l → ℝ, |f ⬝ᵥ (N k *ᵥ U')| ≤
      ∑ i, ω i * Real.sqrt (∑ a ∈ Qs i, μ a * f a ^ 2))
    (hV' : ∀ k, p ≤ k → k ≤ q → ∀ f : Site l → ℝ, |f ⬝ᵥ (N k *ᵥ U)| ≤
      ∑ i, ω' i * Real.sqrt (∑ a ∈ Qs i, μ a * f a ^ 2))
    (Λ Λ' : ℝ)
    (hΛ : ∀ i, p ≤ i → i ≤ q → Real.sqrt (∑ a, μ a * (X i - U) a ^ 2) ≤ Λ)
    (hΛ' : ∀ i, p ≤ i → i ≤ q → Real.sqrt (∑ a, μ a * (Y i - U') a ^ 2) ≤ Λ')
    (hL : ∑ j ∈ Finset.Ico p q, Real.sqrt (∑ a, μ a * (X (j + 1) - X j) a ^ 2) ≤ Λ)
    (hL' : ∑ j ∈ Finset.Ico p q, Real.sqrt (∑ a, μ a * (Y (j + 1) - Y j) a ^ 2) ≤ Λ') :
    |∑ j ∈ Finset.Ico p q, X (j + 1) ⬝ᵥ ((N (j + 1) - N j) *ᵥ Y (j + 1))| ≤
      3 * Z * Λ * Λ' +
        (∑ i, ω i * (Real.sqrt (∑ a ∈ Qs i, μ a * (X q - U) a ^ 2) +
          ∑ j ∈ Finset.Ico p q, Real.sqrt (∑ a ∈ Qs i, μ a * (X (j + 1) - X j) a ^ 2))) +
        (∑ i, ω' i * (Real.sqrt (∑ a ∈ Qs i, μ a * (Y q - U') a ^ 2) +
          ∑ j ∈ Finset.Ico p q, Real.sqrt (∑ a ∈ Qs i, μ a * (Y (j + 1) - Y j) a ^ 2))) +
        |U ⬝ᵥ (N q *ᵥ U')| := by
  rw [testsDetSteps_abel N X Y p q hpq hN0]
  set nQ : ι → (Site l → ℝ) → ℝ := fun i f => Real.sqrt (∑ a ∈ Qs i, μ a * f a ^ 2) with hnQ
  set nX : (Site l → ℝ) → ℝ := fun f => Real.sqrt (∑ a, μ a * f a ^ 2) with hnX
  have e0 : X q ⬝ᵥ (N q *ᵥ Y q) = (X q - U) ⬝ᵥ (N q *ᵥ (Y q - U')) +
      (X q - U) ⬝ᵥ (N q *ᵥ U') + (Y q - U') ⬝ᵥ (N q *ᵥ U) + U ⬝ᵥ (N q *ᵥ U') := by
    rw [testsDetSteps_bil_symm (N q) (hsym q hpq le_rfl) (Y q - U') U]
    simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  have ej : ∀ j ∈ Finset.Ico p q,
      (X (j + 1) - X j) ⬝ᵥ (N j *ᵥ Y (j + 1)) + X j ⬝ᵥ (N j *ᵥ (Y (j + 1) - Y j)) =
      (X (j + 1) - X j) ⬝ᵥ (N j *ᵥ (Y (j + 1) - U')) + (X (j + 1) - X j) ⬝ᵥ (N j *ᵥ U') +
        (X j - U) ⬝ᵥ (N j *ᵥ (Y (j + 1) - Y j)) + (Y (j + 1) - Y j) ⬝ᵥ (N j *ᵥ U) := by
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    rw [testsDetSteps_bil_symm (N j) (hsym j hj'.1 hj'.2.le) (Y (j + 1) - Y j) U]
    simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  rw [e0, Finset.sum_congr rfl ej]
  have hIco : ∀ j ∈ Finset.Ico p q, p ≤ j ∧ j ≤ q ∧ p ≤ j + 1 ∧ j + 1 ≤ q := fun j hj => by
    have := Finset.mem_Ico.1 hj; omega
  -- the four kinds of terms
  have k1 : |(X q - U) ⬝ᵥ (N q *ᵥ (Y q - U'))| ≤ Z * Λ * Λ' := by
    refine (hMT q hpq le_rfl _ _).trans ?_
    have hx := hΛ q hpq le_rfl
    have hy := hΛ' q hpq le_rfl
    have h0 := Real.sqrt_nonneg (∑ a, μ a * (X q - U) a ^ 2)
    have h0' := Real.sqrt_nonneg (∑ a, μ a * (Y q - U') a ^ 2)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx hZ) hy h0' (mul_nonneg hZ (h0.trans hx))
  have k2 : ∑ j ∈ Finset.Ico p q, |(X (j + 1) - X j) ⬝ᵥ (N j *ᵥ (Y (j + 1) - U'))| ≤
      Z * Λ * Λ' := by
    have hΛ'0 : 0 ≤ Λ' := (Real.sqrt_nonneg _).trans (hΛ' q hpq le_rfl)
    calc _ ≤ ∑ j ∈ Finset.Ico p q, Z * nX (X (j + 1) - X j) * Λ' := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨h1, h2, h3, h4⟩ := hIco j hj
          refine (hMT j h1 h2 _ _).trans ?_
          have := hΛ' (j + 1) h3 h4
          have := Real.sqrt_nonneg (∑ a, μ a * (X (j + 1) - X j) a ^ 2)
          simp only [hnX]
          gcongr
      _ = Z * Λ' * ∑ j ∈ Finset.Ico p q, nX (X (j + 1) - X j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ Z * Λ' * Λ := by gcongr
      _ = Z * Λ * Λ' := by ring
  have k3 : ∑ j ∈ Finset.Ico p q, |(X j - U) ⬝ᵥ (N j *ᵥ (Y (j + 1) - Y j))| ≤ Z * Λ * Λ' := by
    have hΛ0 : 0 ≤ Λ := (Real.sqrt_nonneg _).trans (hΛ q hpq le_rfl)
    calc _ ≤ ∑ j ∈ Finset.Ico p q, Z * Λ * nX (Y (j + 1) - Y j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨h1, h2, h3, h4⟩ := hIco j hj
          refine (hMT j h1 h2 _ _).trans ?_
          have := hΛ j h1 h2
          have := Real.sqrt_nonneg (∑ a, μ a * (Y (j + 1) - Y j) a ^ 2)
          simp only [hnX]
          gcongr
      _ = Z * Λ * ∑ j ∈ Finset.Ico p q, nX (Y (j + 1) - Y j) := by rw [Finset.mul_sum]
      _ ≤ Z * Λ * Λ' := by gcongr
  have k4 : |(X q - U) ⬝ᵥ (N q *ᵥ U')| +
      ∑ j ∈ Finset.Ico p q, |(X (j + 1) - X j) ⬝ᵥ (N j *ᵥ U')| ≤
      ∑ i, ω i * (nQ i (X q - U) + ∑ j ∈ Finset.Ico p q, nQ i (X (j + 1) - X j)) := by
    have h1 := hV q hpq le_rfl (X q - U)
    have h2 : ∑ j ∈ Finset.Ico p q, |(X (j + 1) - X j) ⬝ᵥ (N j *ᵥ U')| ≤
        ∑ j ∈ Finset.Ico p q, ∑ i, ω i * nQ i (X (j + 1) - X j) :=
      Finset.sum_le_sum fun j hj => hV j (hIco j hj).1 (hIco j hj).2.1 _
    rw [Finset.sum_comm] at h2
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [← Finset.mul_sum] at h2 ⊢
    linarith
  have k5 : |(Y q - U') ⬝ᵥ (N q *ᵥ U)| +
      ∑ j ∈ Finset.Ico p q, |(Y (j + 1) - Y j) ⬝ᵥ (N j *ᵥ U)| ≤
      ∑ i, ω' i * (nQ i (Y q - U') + ∑ j ∈ Finset.Ico p q, nQ i (Y (j + 1) - Y j)) := by
    have h1 := hV' q hpq le_rfl (Y q - U')
    have h2 : ∑ j ∈ Finset.Ico p q, |(Y (j + 1) - Y j) ⬝ᵥ (N j *ᵥ U)| ≤
        ∑ j ∈ Finset.Ico p q, ∑ i, ω' i * nQ i (Y (j + 1) - Y j) :=
      Finset.sum_le_sum fun j hj => hV' j (hIco j hj).1 (hIco j hj).2.1 _
    rw [Finset.sum_comm] at h2
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [← Finset.mul_sum] at h2 ⊢
    linarith
  -- the triangle inequality
  have habs4 : ∀ x y z w : ℝ, |x + y + z + w| ≤ |x| + |y| + |z| + |w| := by
    intro x y z w
    refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [le_abs_self x, le_abs_self y, le_abs_self z, le_abs_self w, neg_abs_le x,
      neg_abs_le y, neg_abs_le z, neg_abs_le w]
  have habs : ∀ x y z w v : ℝ, |x + y + z + w - v| ≤ |x| + |y| + |z| + |w| + |v| := by
    intro x y z w v
    refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [le_abs_self x, le_abs_self y, le_abs_self z, le_abs_self w, neg_abs_le x,
      neg_abs_le y, neg_abs_le z, neg_abs_le w, le_abs_self v, neg_abs_le v]
  have hS := (Finset.abs_sum_le_sum_abs (fun j =>
      (X (j + 1) - X j) ⬝ᵥ (N j *ᵥ (Y (j + 1) - U')) + (X (j + 1) - X j) ⬝ᵥ (N j *ᵥ U') +
        (X j - U) ⬝ᵥ (N j *ᵥ (Y (j + 1) - Y j)) + (Y (j + 1) - Y j) ⬝ᵥ (N j *ᵥ U))
      (Finset.Ico p q)).trans (Finset.sum_le_sum fun j _ => habs4 _ _ _ _)
  simp only [Finset.sum_add_distrib] at hS
  refine (habs _ _ _ _ _).trans ?_
  simp only [Finset.sum_add_distrib]
  linarith

end Piece

/-! ### One step of the data: drift, quadratic drift and error -/

section Data

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The torus distance is symmetric. -/
theorem testsDetSteps_dist_comm (a b : Site l) : torusDist a b = torusDist b a := by
  simp only [torusDist, cyclicDist, min_comm]

omit [NeZero l] in
/-- `ρ_ab = ρ_ba`. -/
theorem testsDetSteps_rho_comm (ℓ : ℝ) (a b : Site l) :
    SpatialData.rho ℓ a b = SpatialData.rho ℓ b a := by
  simp only [SpatialData.rho, testsDetSteps_dist_comm a b]

omit [NeZero l] in
/-- `ρ_ab ≥ 0` for `ℓ ≥ 0`. -/
theorem testsDetSteps_rho_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a b : Site l) :
    0 ≤ SpatialData.rho ℓ a b :=
  div_nonneg (Nat.cast_nonneg _) hℓ

/-- `(1 + ρ)³ ≤ (1 + ρ)^6` and `(1 + ρ)^6 ≤ (1 + ρ)^40` for `ρ ≥ 0`. -/
theorem testsDetSteps_pow_mono {ρ : ℝ} (hρ : 0 ≤ ρ) {i j : ℕ} (hij : i ≤ j) :
    (1 + ρ) ^ i ≤ (1 + ρ) ^ j :=
  pow_le_pow_right₀ (by linarith) hij

/-- Cell sums: `∑_a c_a g(I(a)) = ∑_I c(I) g(I)`, hence `≤ m₊∑_I g(I)` for `g ≥ 0` and cell
masses at most `m₊`. -/
theorem testsDetSteps_cell_sum (G : CellGrid l) (c : Site l → ℝ) (g : Fin G.k₁ × Fin G.k₂ → ℝ)
    (hg : ∀ I, 0 ≤ g I) (mhi : ℝ) (hM : ∀ I, G.cellMass c I ≤ mhi) :
    ∑ a, c a * g (G.cell a) ≤ mhi * ∑ I, g I := by
  have e : ∑ a, c a * g (G.cell a) = ∑ I, G.cellMass c I * g I := by
    simp only [CellGrid.cellMass, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (G.cell a)]
    · simp
    · intro I _ hI; simp [Ne.symm hI]
    · simp
  rw [e, Finset.mul_sum]
  exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hM I) (hg I)

/-- From `x ≤ εP + Q/ε` for all `ε > 0` with `P = KS/2`, `Q = KS'/2`: `x ≤ K√S√S'`. -/
theorem testsDetSteps_amgm2 {x K S S' : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ε * (K / 2 * S) + K / 2 * S' / ε) :
    x ≤ K * Real.sqrt S * Real.sqrt S' := by
  have h1 := testsDetSteps_amgm (by positivity) (by positivity) h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
  have h2 := Real.mul_self_sqrt (show 0 ≤ K / 2 by positivity)
  calc x ≤ _ := h1
    _ = 2 * (Real.sqrt (K / 2) * Real.sqrt (K / 2)) * Real.sqrt S * Real.sqrt S' := by ring
    _ = K * Real.sqrt S * Real.sqrt S' := by rw [h2]; ring

/-- The residual pair of the drift: `|rᵀℛr'| ≤ r_row‖r‖‖r'‖` for symmetric `ℛ` with the row
bound `∑_b (1 + ρ_ab)^6|ℛ_ab| ≤ r_row c_a`. -/
theorem testsDetSteps_drift_rr (c : Site l → ℝ) {ℓ rrow : ℝ} (hℓ : 0 ≤ ℓ) (hrr : 0 ≤ rrow)
    (R : Matrix (Site l) (Site l) ℝ) (hRs : Rᵀ = R)
    (hrow : ∀ a, ∑ b, (1 + SpatialData.rho ℓ a b) ^ 6 * |R a b| ≤ rrow * c a)
    (r r' : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    |r ⬝ᵥ (R *ᵥ r')| ≤
      rrow * Real.sqrt (∑ a, c a * r a ^ 2) * Real.sqrt (∑ a, c a * r' a ^ 2) := by
  have hrow' : ∀ a, ∑ b, |R a b| ≤ rrow * c a := fun a => by
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hrow a)
    have h1 : 1 ≤ (1 + SpatialData.rho ℓ a b) ^ 6 :=
      one_le_pow₀ (by linarith [testsDetSteps_rho_nonneg hℓ a b])
    nlinarith [abs_nonneg (R a b)]
  have hsym : ∀ a b, R b a = R a b := fun a b => by
    rw [← Matrix.transpose_apply R a b, hRs]
  have hX : |r ⬝ᵥ (R *ᵥ r')| ≤ ∑ a, ∑ b, |R a b| * |r a| * |r' b| := by
    rw [testsDetSteps_bil]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]; ring_nf; exact le_rfl
  refine hX.trans (testsDetSteps_amgm2 hrr (Finset.sum_nonneg fun a _ => by
    have := hc a; positivity) (Finset.sum_nonneg fun a _ => by have := hc a; positivity)
    fun ε hε => ?_)
  have hpt : ∀ a b, |R a b| * |r a| * |r' b| ≤
      ε / 2 * (|R a b| * r a ^ 2) + 1 / (2 * ε) * (|R a b| * r' b ^ 2) := by
    intro a b
    have hR := abs_nonneg (R a b)
    have key : |r a| * |r' b| ≤ ε / 2 * r a ^ 2 + 1 / (2 * ε) * r' b ^ 2 := by
      have h0 : 0 ≤ (ε * |r a| - |r' b|) ^ 2 := sq_nonneg _
      rw [show ε / 2 * r a ^ 2 + 1 / (2 * ε) * r' b ^ 2 =
        (ε ^ 2 * r a ^ 2 + r' b ^ 2) / (2 * ε) by field_simp,
        le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (r a), sq_abs (r' b)]
    nlinarith
  have h1 : ∑ a, ∑ b, |R a b| * r a ^ 2 ≤ rrow * ∑ a, c a * r a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_mul]
    nlinarith [hrow' a, sq_nonneg (r a)]
  have h2 : ∑ a, ∑ b, |R a b| * r' b ^ 2 ≤ rrow * ∑ a, c a * r' a ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_mul]
    have : ∑ a, |R a b| ≤ rrow * c b := by
      rw [Finset.sum_congr rfl fun a _ => by rw [hsym b a]]; exact hrow' b
    nlinarith [sq_nonneg (r' b)]
  calc ∑ a, ∑ b, |R a b| * |r a| * |r' b|
      ≤ ∑ a, ∑ b, (ε / 2 * (|R a b| * r a ^ 2) + 1 / (2 * ε) * (|R a b| * r' b ^ 2)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
    _ = ε / 2 * (∑ a, ∑ b, |R a b| * r a ^ 2) + 1 / (2 * ε) * ∑ a, ∑ b, |R a b| * r' b ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ε / 2 * (rrow * ∑ a, c a * r a ^ 2) + 1 / (2 * ε) * (rrow * ∑ a, c a * r' a ^ 2) := by
        gcongr
    _ = ε * (rrow / 2 * ∑ a, c a * r a ^ 2) + rrow / 2 * (∑ a, c a * r' a ^ 2) / ε := by
        ring

/-- The mixed pair of the drift: with `|f_a − f_b| ≤ β_{I(b)}(1 + ρ_ab)³`,
`|rᵀℛf| ≤ r_row‖r‖(∑_a c_a β_{I(a)}²)^{1/2}`. -/
theorem testsDetSteps_drift_rU (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) {ℓ rrow : ℝ} (hℓ : 0 ≤ ℓ)
    (hrr : 0 ≤ rrow) (R : Matrix (Site l) (Site l) ℝ) (hR0 : ∀ a, ∑ b, R a b = 0)
    (hrow : ∀ a, ∑ b, (1 + SpatialData.rho ℓ a b) ^ 6 * |R a b| ≤ rrow * c a)
    (G : CellGrid l) (β : Fin G.k₁ × Fin G.k₂ → ℝ) (f : Site l → ℝ)
    (hf : ∀ a b, |f a - f b| ≤ β (G.cell b) * (1 + SpatialData.rho ℓ a b) ^ 3)
    (r : Site l → ℝ) :
    |r ⬝ᵥ (R *ᵥ f)| ≤
      rrow * Real.sqrt (∑ a, c a * r a ^ 2) * Real.sqrt (∑ a, c a * β (G.cell a) ^ 2) := by
  have e : r ⬝ᵥ (R *ᵥ f) = ∑ a, r a * ∑ b, R a b * (f b - f a) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hR0 a, zero_mul, sub_zero]
  have hβ : ∀ a, 0 ≤ β (G.cell a) := fun a => by
    have := hf a a
    simpa [SpatialData.rho, torusDist, cyclicDist] using this
  have hpt : ∀ a, |r a * ∑ b, R a b * (f b - f a)| ≤ rrow * (c a * |r a| * β (G.cell a)) := by
    intro a
    rw [abs_mul]
    have h1 : |∑ b, R a b * (f b - f a)| ≤ β (G.cell a) * (rrow * c a) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ b, |R a b * (f b - f a)|
          ≤ ∑ b, β (G.cell a) * ((1 + SpatialData.rho ℓ a b) ^ 6 * |R a b|) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            have h2 := hf b a
            rw [testsDetSteps_rho_comm ℓ b a] at h2
            have h3 := testsDetSteps_pow_mono (testsDetSteps_rho_nonneg hℓ a b)
              (show 3 ≤ 6 by norm_num)
            have h4 := abs_nonneg (R a b)
            have h5 := hβ a
            calc |R a b| * |f b - f a| ≤ |R a b| * (β (G.cell a) *
                  (1 + SpatialData.rho ℓ a b) ^ 3) := mul_le_mul_of_nonneg_left h2 h4
              _ ≤ |R a b| * (β (G.cell a) * (1 + SpatialData.rho ℓ a b) ^ 6) := by gcongr
              _ = _ := by ring
        _ = β (G.cell a) * ∑ b, (1 + SpatialData.rho ℓ a b) ^ 6 * |R a b| := by
            rw [Finset.mul_sum]
        _ ≤ β (G.cell a) * (rrow * c a) := mul_le_mul_of_nonneg_left (hrow a) (hβ a)
    calc |r a| * |∑ b, R a b * (f b - f a)| ≤ |r a| * (β (G.cell a) * (rrow * c a)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hpt a).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hrr
  have h := testsDetSteps_wcs Finset.univ c (fun a => |r a|) (fun a => β (G.cell a)) hc
  simp only [sq_abs] at h
  exact (le_abs_self _).trans h


/-- Jensen for probability weights: `(∑_b p_b x_b)² ≤ ∑_b p_b x_b²`. -/
theorem testsDetSteps_jensen {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i ∈ s, p i = 1) : (∑ i ∈ s, p i * x i) ^ 2 ≤ ∑ i ∈ s, p i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i) * x i)
  have e1 : ∀ i, Real.sqrt (p i) * (Real.sqrt (p i) * x i) = p i * x i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
  have e2 : ∀ i, Real.sqrt (p i) ^ 2 = p i := fun i => Real.sq_sqrt (hp i)
  have e3 : ∀ i, (Real.sqrt (p i) * x i) ^ 2 = p i * x i ^ 2 := fun i => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3, h1, one_mul] at h
  exact h

/-- `(𝓛f)_a = c_a∑_b P_ab(f_a − f_b)` for Markov data. -/
theorem testsDetSteps_lap_apply (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ)
    (a : Site l) : (d.Lap *ᵥ f) a = d.c a * ∑ b, d.P a b * (f a - f b) := by
  simp only [SpatialData.Lap, sub_mulVec, Pi.sub_apply, mulVec_diagonal, SpatialData.P]
  simp only [mulVec, dotProduct, of_apply]
  have e : d.c a * ∑ b, d.D a b * d.c b * (f a - f b) =
      d.c a * f a * (∑ b, d.D a b * d.c b) - ∑ b, d.c a * d.D a b * d.c b * f b := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, hd.2.2.2 a, mul_one]

/-- `𝓛` is symmetric. -/
theorem testsDetSteps_lap_symm (d : SpatialData l) (hd : d.IsMarkov) : d.Lapᵀ = d.Lap := by
  ext a b
  show d.Lap b a = d.Lap a b
  simp only [SpatialData.Lap, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  have : d.D b a = d.D a b := by rw [← Matrix.transpose_apply d.D a b, hd.2.1]
  rw [this]
  by_cases h : a = b
  · subst h; ring
  · simp only [show b ≠ a from Ne.symm h, show a ≠ b from h, ite_false]; ring

/-- `𝓛` has zero row sums. -/
theorem testsDetSteps_lap_rows (d : SpatialData l) (hd : d.IsMarkov) (a : Site l) :
    ∑ b, d.Lap a b = 0 := by
  have := testsDetSteps_lap_apply d hd (fun _ => 1) a
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at this
  simpa [mulVec, dotProduct] using this

/-- `fᵀ𝓛Γ⁻¹𝓛g = ∑_a (𝓛f)_a(𝓛g)_a/c_a`. -/
theorem testsDetSteps_B_bil (d : SpatialData l) (hd : d.IsMarkov) (f g : Site l → ℝ) :
    f ⬝ᵥ ((d.Lap * d.Ginv * d.Lap) *ᵥ g) =
      ∑ a, 1 / d.c a * (d.Lap *ᵥ f) a * (d.Lap *ᵥ g) a := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    testsDetSteps_lap_symm d hd]
  simp only [SpatialData.Ginv, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `|fᵀ𝓛Γ⁻¹𝓛g| ≤ ‖𝓛f‖_{1/c}‖𝓛g‖_{1/c}`. -/
theorem testsDetSteps_B_le (d : SpatialData l) (hd : d.IsMarkov) (f g : Site l → ℝ) :
    |f ⬝ᵥ ((d.Lap * d.Ginv * d.Lap) *ᵥ g)| ≤
      Real.sqrt (∑ a, 1 / d.c a * (d.Lap *ᵥ f) a ^ 2) *
        Real.sqrt (∑ a, 1 / d.c a * (d.Lap *ᵥ g) a ^ 2) := by
  rw [testsDetSteps_B_bil d hd]
  exact testsDetSteps_wcs _ _ _ _ fun a => (one_div_pos.2 (hd.1 a)).le

/-- `‖𝓛f‖²_{1/c} = ∑_a c_a(∑_b P_ab(f_a − f_b))²`. -/
theorem testsDetSteps_lap_sq (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    ∑ a, 1 / d.c a * (d.Lap *ᵥ f) a ^ 2 = ∑ a, d.c a * (∑ b, d.P a b * (f a - f b)) ^ 2 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [testsDetSteps_lap_apply d hd]
  have := (hd.1 a).ne'
  field_simp

/-- `P` is a probability kernel. -/
theorem testsDetSteps_P (d : SpatialData l) (hd : d.IsMarkov) :
    (∀ a b, 0 ≤ d.P a b) ∧ ∀ a, ∑ b, d.P a b = 1 :=
  ⟨fun a b => mul_nonneg (hd.2.2.1 a b) (hd.1 b).le, hd.2.2.2⟩

/-- `‖𝓛f‖²_{1/c} ≤ 4‖f‖²_c`. -/
theorem testsDetSteps_lap_norm (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    ∑ a, 1 / d.c a * (d.Lap *ᵥ f) a ^ 2 ≤ 4 * ∑ a, d.c a * f a ^ 2 := by
  rw [testsDetSteps_lap_sq d hd]
  obtain ⟨hP0, hP1⟩ := testsDetSteps_P d hd
  have hc : ∀ a, 0 ≤ d.c a := fun a => (hd.1 a).le
  have h1 : ∀ a, d.c a * (∑ b, d.P a b * (f a - f b)) ^ 2 ≤
      2 * (d.c a * f a ^ 2) + 2 * ∑ b, d.c a * d.P a b * f b ^ 2 := by
    intro a
    have hj := testsDetSteps_jensen Finset.univ (d.P a) (fun b => f a - f b) (hP0 a) (hP1 a)
    have hs : ∑ b, d.P a b * (f a - f b) ^ 2 ≤ 2 * f a ^ 2 + 2 * ∑ b, d.P a b * f b ^ 2 := by
      calc ∑ b, d.P a b * (f a - f b) ^ 2
          ≤ ∑ b, (2 * f a ^ 2 * d.P a b + 2 * (d.P a b * f b ^ 2)) :=
            Finset.sum_le_sum fun b _ => by
              nlinarith [hP0 a b, sq_nonneg (f a + f b)]
        _ = 2 * f a ^ 2 + 2 * ∑ b, d.P a b * f b ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1 a, mul_one]
    have := mul_le_mul_of_nonneg_left (hj.trans hs) (hc a)
    refine this.trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, d.c a * d.P a b * f b ^ 2 = ∑ b, d.c b * f b ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ a, d.c a * d.P a b * f b ^ 2 = d.c b * f b ^ 2 * (d.D b a * d.c a) := fun a => by
      have : d.D a b = d.D b a := by rw [← Matrix.transpose_apply d.D a b, hd.2.1]
      simp only [SpatialData.P, this]; ring
    simp only [e]
    rw [← Finset.mul_sum, hd.2.2.2 b, mul_one]
  calc ∑ a, d.c a * (∑ b, d.P a b * (f a - f b)) ^ 2
      ≤ ∑ a, (2 * (d.c a * f a ^ 2) + 2 * ∑ b, d.c a * d.P a b * f b ^ 2) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = 4 * ∑ a, d.c a * f a ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2]; ring

/-- `‖𝓛f‖²_{1/c} ≤ C_disp∑_a c_a β_{I(a)}²` when `|f_a − f_b| ≤ β_{I(b)}(1 + ρ_ab)³` and
`∑_b P_ab(1 + ρ_ab)^{40} ≤ C_disp`. -/
theorem testsDetSteps_lap_smooth (d : SpatialData l) (hd : d.IsMarkov) {ℓ Cdisp : ℝ}
    (hℓ : 0 ≤ ℓ) (hdisp : ∀ a, ∑ b, d.P a b * (1 + SpatialData.rho ℓ a b) ^ 40 ≤ Cdisp)
    (G : CellGrid l) (β : Fin G.k₁ × Fin G.k₂ → ℝ) (f : Site l → ℝ)
    (hf : ∀ a b, |f a - f b| ≤ β (G.cell b) * (1 + SpatialData.rho ℓ a b) ^ 3) :
    ∑ a, 1 / d.c a * (d.Lap *ᵥ f) a ^ 2 ≤ Cdisp * ∑ a, d.c a * β (G.cell a) ^ 2 := by
  rw [testsDetSteps_lap_sq d hd, Finset.mul_sum]
  obtain ⟨hP0, hP1⟩ := testsDetSteps_P d hd
  refine Finset.sum_le_sum fun a _ => ?_
  have hβ : 0 ≤ β (G.cell a) := by
    have := hf a a
    simpa [SpatialData.rho, torusDist, cyclicDist] using this
  have hj := testsDetSteps_jensen Finset.univ (d.P a) (fun b => f a - f b) (hP0 a) (hP1 a)
  have hpt : ∀ b, d.P a b * (f a - f b) ^ 2 ≤
      β (G.cell a) ^ 2 * (d.P a b * (1 + SpatialData.rho ℓ a b) ^ 40) := by
    intro b
    have h1 := hf b a
    rw [testsDetSteps_rho_comm ℓ b a, abs_sub_comm] at h1
    have hr := testsDetSteps_rho_nonneg hℓ a b
    have h2 : (f a - f b) ^ 2 ≤ (β (G.cell a) * (1 + SpatialData.rho ℓ a b) ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : ((1 + SpatialData.rho ℓ a b) ^ 3) ^ 2 ≤ (1 + SpatialData.rho ℓ a b) ^ 40 := by
      rw [← pow_mul]; exact testsDetSteps_pow_mono hr (by norm_num)
    have h4 := hP0 a b
    calc d.P a b * (f a - f b) ^ 2
        ≤ d.P a b * (β (G.cell a) * (1 + SpatialData.rho ℓ a b) ^ 3) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = β (G.cell a) ^ 2 * (d.P a b * ((1 + SpatialData.rho ℓ a b) ^ 3) ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hs : ∑ b, d.P a b * (f a - f b) ^ 2 ≤ β (G.cell a) ^ 2 * Cdisp := by
    refine (Finset.sum_le_sum fun b _ => hpt b).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hdisp a) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left (hj.trans hs) (hd.1 a).le
  calc d.c a * (∑ b, d.P a b * (f a - f b)) ^ 2 ≤ d.c a * (β (G.cell a) ^ 2 * Cdisp) := this
    _ = Cdisp * (d.c a * β (G.cell a) ^ 2) := by ring

/-- The error pairing: for `e` symmetric with zero row sums,
`|xᵀey| ≤ ∑|e_ab| O_x O_y` when `|x_a − x_{a₀}| ≤ O_x` and `|y_b − y_{b₀}| ≤ O_y`. -/
theorem testsDetSteps_err (e : Matrix (Site l) (Site l) ℝ) (hes : eᵀ = e)
    (he : ∀ a, ∑ b, e a b = 0) (x y : Site l → ℝ) (a₀ b₀ : Site l) {Ox Oy : ℝ}
    (hx : ∀ a, |x a - x a₀| ≤ Ox) (hy : ∀ b, |y b - y b₀| ≤ Oy) :
    |x ⬝ᵥ (e *ᵥ y)| ≤ (∑ a, ∑ b, |e a b|) * Ox * Oy := by
  have e1 : x ⬝ᵥ (e *ᵥ y) = (x - fun _ => x a₀) ⬝ᵥ (e *ᵥ (y - fun _ => y b₀)) := by
    rw [mulVec_sub, testsDetSteps_mulVec_const e he, sub_zero, sub_dotProduct,
      testsDetSteps_bil_const e hes he, sub_zero]
  rw [e1, testsDetSteps_bil]
  have hOx : 0 ≤ Ox := (abs_nonneg _).trans (hx a₀)
  have hOy : 0 ≤ Oy := (abs_nonneg _).trans (hy b₀)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [Pi.sub_apply]
  rw [abs_mul, abs_mul]
  have h1 := hx a
  have h2 := hy b
  have h3 := abs_nonneg (e a b)
  calc |x a - x a₀| * |e a b| * |y b - y b₀| ≤ Ox * |e a b| * Oy := by gcongr
    _ = |e a b| * Ox * Oy := by ring

end Data

/-! ### Node tracks: times, epochs, masses and pieces -/

section TrackFacts

variable {l : ℕ} [NeZero l]

/-- `log 2 ≥ 1/2`. -/
theorem testsDetSteps_log2 : 1 / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at this ⊢; linarith

/-- Strictly increasing node times are monotone on `0 … k`. -/
theorem testsDetSteps_mono (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1)) :
    ∀ i j, i ≤ j → j ≤ k → T.s i ≤ T.s j := by
  intro i j hij hjk
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge j i with h | h
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl
    · exact (ih h (by omega)).trans (hs j (by omega)).le

/-- The epoch of node `j` (§6.2.2): `s_0 + 2m log 2 ≤ s_j < s_0 + 2(m + 1) log 2`. -/
theorem testsDetSteps_epoch_spec (T : Track l) (j : ℕ) (h : T.s 0 ≤ T.s j) :
    T.s 0 + 2 * (T.epoch j : ℝ) * Real.log 2 ≤ T.s j ∧
      T.s j < T.s 0 + 2 * ((T.epoch j : ℝ) + 1) * Real.log 2 := by
  have hl : 0 < 2 * Real.log 2 := by have := testsDetSteps_log2; linarith
  have hx : 0 ≤ (T.s j - T.s 0) / (2 * Real.log 2) := div_nonneg (by linarith) hl.le
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((T.s j - T.s 0) / (2 * Real.log 2))
  have e : T.epoch j = ⌊(T.s j - T.s 0) / (2 * Real.log 2)⌋₊ := rfl
  rw [← e, le_div_iff₀ hl] at h1
  rw [← e, div_lt_iff₀ hl] at h2
  constructor <;> nlinarith

omit [NeZero l] in
/-- A grid comparable at `(1/4, 4)` is comparable at `(κ₋, κ₊)` for `κ₋ ≤ 1/4`, `4 ≤ κ₊`. -/
theorem testsDetSteps_comparable_mono (G : CellGrid l) {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm ≤ 1 / 4) (h2 : 4 ≤ κp) (hG : G.Comparable (1 / 4) 4 ℓ) :
    G.Comparable κm κp ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz (1 / 4) 4 ℓ →
      ArcComparable cz κm κp ℓ := fun cz h i => by
    obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
    refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
    · rcases hlo with h | h
      · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right h1 hℓ) h)
      · exact Or.inr h
    · exact hhi.trans (mul_le_mul_of_nonneg_right h2 hℓ)
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- The scales at a node `j ≤ k` under the basic data and `ℓ_{s_0} ≤ l/2^n < 2ℓ_{s_0}`:
`2^n ≤ l`, `2 ≤ ℓ_{s_j}`, `s_0 ≤ s_j`, the epoch bounds of §6.2.2 and the lifted grid of the
epoch comparable to `ℓ_{s_j}`. -/
theorem testsDetSteps_setup (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ} {k n : ℕ}
    (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k)
    (hn1 : ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n) (hn2 : (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0))
    {j : ℕ} (hj : j ≤ k) :
    2 ^ n ≤ l ∧ 2 ≤ ellAt m (T.s j) ∧ T.s 0 ≤ T.s j ∧ T.epoch j ≤ n ∧
      (l : ℝ) / 2 ^ n * 2 ^ T.epoch j / 2 < ellAt m (T.s j) ∧
      ellAt m (T.s j) < 2 * ((l : ℝ) / 2 ^ n * 2 ^ T.epoch j) ∧
      (interpGrid l n (T.epoch j)).Comparable κm κp (ellAt m (T.s j)) ∧ 0 < m := by
  obtain ⟨-, -, h2, hkl, -⟩ := hB
  have hm : 0 < m := by
    by_contra h
    have : m * Real.exp (T.s 0 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.exp_pos _).le
    unfold ellAt at h2
    linarith
  have hmono := testsDetSteps_mono T hs
  have h0j : T.s 0 ≤ T.s j := hmono 0 j (Nat.zero_le _) hj
  have hjk : T.s j ≤ T.s k := hmono j k hj le_rfl
  have hell : ∀ a b, a ≤ b → ellAt m a ≤ ellAt m b := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm.le
  have h2j : 2 ≤ ellAt m (T.s j) := h2.trans (hell _ _ h0j)
  have hjl : ellAt m (T.s j) ≤ l := (hell _ _ hjk).trans hkl
  have hl : 2 ^ n ≤ l := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have : (2 : ℝ) * 2 ^ n ≤ l := by
      have := h2.trans hn1
      rwa [le_div_iff₀ hp] at this
    have : ((2 ^ n : ℕ) : ℝ) ≤ l := by push_cast; linarith
    exact_mod_cast this
  have hspec := testsDetSteps_epoch_spec T j h0j
  obtain ⟨h1, h3, h4⟩ := interp_epoch_scale m (T.s 0) (T.s j) l n (T.epoch j) hm ⟨hn1, hn2⟩
    hspec hjl
  have hG := interp_grid_comparable m (T.s 0) (T.s j) l n (T.epoch j) h2 ⟨hn1, hn2⟩ hspec hjl
  exact ⟨hl, h2j, h0j, h1, h3, h4,
    testsDetSteps_comparable_mono _ (by linarith) hκ.1 hκ.2 hG, hm⟩

/-- Two times with `ℓ_x ≤ 4ℓ_y` are at most `4 log 2` apart. -/
theorem testsDetSteps_time_of_ell {m x y : ℝ} (hm : 0 < m) (h : ellAt m x ≤ 4 * ellAt m y) :
    x - y ≤ 4 * Real.log 2 := by
  unfold ellAt at h
  have h1 : Real.exp (x / 2) ≤ Real.exp (2 * Real.log 2) * Real.exp (y / 2) := by
    rw [show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    nlinarith
  rw [← Real.exp_add, Real.exp_le_exp] at h1
  linarith

/-- The mass comparison (6.1) between nodes `v ≤ w ≤ k` with no return in `(v, w]` and
`s_w − s_v ≤ 4 log 2`, for `η ≤ 1/4`: `c_w ≤ 2c_v` and `c_v ≤ 64c_w`. -/
theorem testsDetSteps_mass (T : Track l) (hcons : T.Consistent) {k : ℕ} {η : ℝ}
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hη4 : η ≤ 1 / 4) {v w : ℕ} (hvw : v ≤ w) (hwk : w ≤ k)
    (hret : ∀ i ∈ T.ret, ¬ (v < i ∧ i ≤ w)) (hst : T.s v ≤ T.s w)
    (hS : T.s w - T.s v ≤ 4 * Real.log 2) (a : Site l) :
    (T.dat w).c a ≤ 2 * (T.dat v).c a ∧ (T.dat v).c a ≤ 64 * (T.dat w).c a := by
  have hcv := (hM v (by omega)).1.1 a
  have hcw := (hM w hwk).1.1 a
  rcases hvw.eq_or_lt with rfl | hlt
  · constructor <;> linarith
  have hw : w ∉ T.ret := fun h => hret w h ⟨hlt, le_rfl⟩
  have h := hmd v w hlt hwk (fun i hi h' => hret i hi ⟨h'.1, h'.2.le⟩) a
  rw [hcons w hw] at h
  have hq := div_pos hcw hcv
  have hl2 := testsDetSteps_log2
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have hlog : Real.log ((T.dat w).c a / (T.dat v).c a) ≤ Real.log 2 := by nlinarith
    rw [Real.log_le_log_iff hq (by norm_num), div_le_iff₀ hcv] at hlog
    exact hlog
  · have hlog : Real.log (1 / 64) ≤ Real.log ((T.dat w).c a / (T.dat v).c a) := by
      rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      push_cast
      nlinarith
    rw [Real.log_le_log_iff (by norm_num) hq, le_div_iff₀ hcv] at hlog
    linarith

/-- Membership in the piece starts. -/
theorem testsDetSteps_mem_starts (T : Track l) {k p : ℕ} :
    p ∈ T.pieceStarts k ↔ p < k ∧ T.PieceStart p := by
  simp only [Track.pieceStarts, Finset.mem_filter, Finset.mem_range]

/-- Membership in the steps of a piece. -/
theorem testsDetSteps_mem_steps (T : Track l) {k p j : ℕ} :
    j ∈ T.pieceSteps k p ↔ j < k ∧ p ≤ j ∧ ∀ i ∈ Finset.Ioc p j, ¬ T.PieceStart i := by
  simp only [Track.pieceSteps, Finset.mem_filter, Finset.mem_range]

/-- The piece start of a node `j < k` is a piece start `≤ j` and `j` is a step of its piece. -/
theorem testsDetSteps_start_spec (T : Track l) {k j : ℕ} (hj : j < k) :
    actionEpoch_start T k j ∈ T.pieceStarts k ∧ actionEpoch_start T k j ≤ j ∧
      j ∈ T.pieceSteps k (actionEpoch_start T k j) := by
  have h0 : 0 ∈ (T.pieceStarts k).filter (· ≤ j) :=
    Finset.mem_filter.2 ⟨(testsDetSteps_mem_starts T).2 ⟨by omega, Or.inl rfl⟩, Nat.zero_le _⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
  have hle : ∀ i ∈ T.pieceStarts k, i ≤ j → i ≤ actionEpoch_start T k j := fun i hi hij =>
    Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hi, hij⟩)
  have he' : actionEpoch_start T k j = i := he
  rw [Finset.mem_filter] at hi
  refine ⟨he' ▸ hi.1, he' ▸ hi.2,
    (testsDetSteps_mem_steps T).2 ⟨hj, he' ▸ hi.2, fun i' hi' hps => ?_⟩⟩
  rw [Finset.mem_Ioc] at hi'
  have := hle i' ((testsDetSteps_mem_starts T).2 ⟨by omega, hps⟩) hi'.2
  omega

/-- Along a piece the epoch is constant and no node after its start is a return. -/
theorem testsDetSteps_piece_epoch (T : Track l) {k p j : ℕ} (h : j ∈ T.pieceSteps k p) :
    T.epoch j = T.epoch p ∧ ∀ i, p < i → i ≤ j → i ∉ T.ret := by
  obtain ⟨-, hpj, hnot⟩ := (testsDetSteps_mem_steps T).1 h
  have hn : ∀ i, p < i → i ≤ j → T.epoch (i - 1) = T.epoch i ∧ i ∉ T.ret := fun i h1 h2 => by
    have := hnot i (Finset.mem_Ioc.2 ⟨h1, h2⟩)
    simp only [Track.PieceStart, not_or, not_not] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨?_, fun i h1 h2 => (hn i h1 h2).2⟩
  have key : ∀ i, p ≤ i → i ≤ j → T.epoch i = T.epoch p := by
    intro i hpi hij
    induction i with
    | zero =>
      obtain rfl : p = 0 := by omega
      rfl
    | succ i ih =>
      rcases Nat.lt_or_ge i p with h | h
      · obtain rfl : p = i + 1 := by omega
        rfl
      · rw [← ih h (by omega)]
        have := (hn (i + 1) (by omega) hij).1
        rw [Nat.add_sub_cancel] at this
        exact this.symm
  exact key j hpj le_rfl

/-- The pointwise bound by `H_J(z)²` of §6.2.3: for a step `j` of the piece starting at `p`
and `u ∈ [s_j, s_{j+1}]`, `‖z_j(u) − u_m↑‖²_{c_p} ≤ H_J(z)²`. -/
theorem testsDetSteps_hsq_pt (T : Track l) {k n p j : ℕ} (z : ℕ → ℝ → Site l → ℝ)
    (hz : T.Admissible k z) (hc : ∀ a, 0 ≤ (T.dat p).c a) (hj : j ∈ T.pieceSteps k p) {u : ℝ}
    (hu : u ∈ Set.Icc (T.s j) (T.s (j + 1))) :
    ∑ a, (T.dat p).c a * (z j u a - T.epochField n (T.epoch p) (z 0 (T.s 0)) a) ^ 2 ≤
      T.pieceHsq k n p z := by
  set F := T.epochField n (T.epoch p) (z 0 (T.s 0)) with hF
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hc a)
  set S := {x | ∃ j ∈ T.pieceSteps k p, ∃ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
    x = |z j u a - F a|} with hS
  have hb : ∀ i < k, ∃ B, ∀ u ∈ Set.Icc (T.s i) (T.s (i + 1)), |z i u a - F a| ≤ B := by
    intro i hi
    have hcont : ContinuousOn (fun u => |z i u a - F a|) (Set.Icc (T.s i) (T.s (i + 1))) :=
      (((continuous_apply a).comp_continuousOn (hz.1 i hi).continuousOn).sub
        continuousOn_const).abs
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
    exact ⟨B, fun u hu => hB ⟨u, hu, rfl⟩⟩
  classical
  let B : ℕ → ℝ := fun i => if h : i < k then Classical.choose (hb i h) else 0
  have hbdd : BddAbove S := by
    refine ⟨∑ i ∈ T.pieceSteps k p, |B i|, fun x hx => ?_⟩
    obtain ⟨i, hi, u, hu, rfl⟩ := hx
    have hik := ((testsDetSteps_mem_steps T).1 hi).1
    have h1 : |z i u a - F a| ≤ B i := by
      simp only [B, hik, ↓reduceDIte]
      exact Classical.choose_spec (hb i hik) u hu
    exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |B i|) (fun _ _ => abs_nonneg _) hi))
  have hmem : |z j u a - F a| ∈ S := ⟨j, hj, u, hu, rfl⟩
  have h := le_csSup hbdd hmem
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end TrackFacts

/-! ### Summing the tests over pieces -/

section TestSums

/-- Young: `xy ≤ (εx² + y²/ε)/2`. -/
theorem testsDetSteps_young (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    x * y ≤ (ε * x ^ 2 + y ^ 2 / ε) / 2 := by
  have h0 : 0 ≤ (ε * x - y) ^ 2 := sq_nonneg _
  rw [show ε * x ^ 2 + y ^ 2 / ε = (ε ^ 2 * x ^ 2 + y ^ 2) / ε by
    field_simp, div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Sums over the minimal offsets: `∑_x f(b_x) ≤ ∑_{b ∈ testOffs} f(b)` for `f ≥ 0`. -/
theorem testsDetSteps_off_sum (nd j : ℕ) (f : ℤ × ℤ → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ x : Site (2 ^ (nd - j)), f (testsDetSteps_off x) ≤ ∑ b ∈ testOffs nd j, f b := by
  classical
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := testsDetSteps_off)
    (fun x _ y _ h => testsDetSteps_off_inj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun b _ _ => hf b)
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
  exact testsDetSteps_off_mem nd j x

/-- `0 < ⟨b⟩`. -/
theorem testsDetSteps_jap_pos (b : ℤ × ℤ) : 0 < interpJap b := by
  have := testsDetSteps_jap_one b; linarith

/-- The vector tests summed over the pieces (§6.2.4):
`∑_J ∑_Q ∑_b α_Q|Z_{J,Q,b}|⟨b⟩^{−9}B_{J,Q} ≤ 3(K∑_x G_u(x)²)^{1/2}(∑_{J,Q} B_{J,Q}²)^{1/2}`. -/
theorem testsDetSteps_vecSum (nd Ne : ℕ) (ep : ℕ → ℕ)
    (Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ)
    (Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : TestK nd ep Ne Zsc Zve K) (hep : ∀ J < Ne, ep J ≤ nd) (u : Site (2 ^ nd) → ℝ)
    (B : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℝ) :
    ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
      interpAlpha nd u (ep J) q * |Zve J q (testsDetSteps_off x)| /
        interpJap (testsDetSteps_off x) ^ 9 * B J q ≤
      Real.sqrt (K * ∑ y, interpMax u y ^ 2) *
        Real.sqrt (9 * ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), B J q ^ 2) := by
  have hG0 : 0 ≤ ∑ y, interpMax u y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), B J q ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := testsDetSteps_amgm2 (K := 1) (x := ∑ J ∈ Finset.range Ne,
    ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
      interpAlpha nd u (ep J) q * |Zve J q (testsDetSteps_off x)| /
        interpJap (testsDetSteps_off x) ^ 9 * B J q) (S := K * ∑ y, interpMax u y ^ 2)
    (S' := 9 * ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), B J q ^ 2) zero_le_one
    (by positivity) (by positivity) fun ε hε => ?_
  · simpa using h
  -- the two sums
  set W : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℝ := fun J q => ∑ x : Site (2 ^ (nd - ep J)),
    Zve J q (testsDetSteps_off x) ^ 2 / interpJap (testsDetSteps_off x) ^ 9 with hW
  have hW0 : ∀ J q, 0 ≤ W J q := fun J q => Finset.sum_nonneg fun x _ => by
    have := testsDetSteps_jap_pos (testsDetSteps_off x); positivity
  have hS1 : ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)),
      interpAlpha nd u (ep J) q ^ 2 * W J q ≤ K * ∑ y, interpMax u y ^ 2 := by
    calc _ ≤ ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)),
          (∑ y ∈ Finset.univ.filter (fun y : Site (2 ^ nd) => interpSq nd (ep J) y = q),
            interpMax u y ^ 2) * W J q := by
          refine Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun q _ =>
            mul_le_mul_of_nonneg_right ?_ (hW0 J q)
          exact testsDetSteps_alpha_sq nd (ep J) (hep J (Finset.mem_range.1 hJ)) u q
      _ = ∑ J ∈ Finset.range Ne, ∑ y, interpMax u y ^ 2 * W J (interpSq nd (ep J) y) := by
          refine Finset.sum_congr rfl fun J _ => ?_
          simp only [Finset.sum_mul]
          rw [← Finset.sum_fiberwise Finset.univ (fun y => interpSq nd (ep J) y)
            (fun y => interpMax u y ^ 2 * W J (interpSq nd (ep J) y))]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.1 hy).2]
      _ = ∑ y, interpMax u y ^ 2 * ∑ J ∈ Finset.range Ne, W J (interpSq nd (ep J) y) := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ y, interpMax u y ^ 2 * K := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine le_trans (Finset.sum_le_sum fun J _ => ?_) (hK y)
          refine (testsDetSteps_off_sum nd (ep J)
            (fun b => Zve J (interpSq nd (ep J) y) b ^ 2 / interpJap b ^ 9) fun b => ?_).trans ?_
          · have := testsDetSteps_jap_pos b; positivity
          · refine le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
              Finset.sum_nonneg fun b _ => ?_)
            have := testsDetSteps_jap_pos b; positivity
      _ = K * ∑ y, interpMax u y ^ 2 := by rw [← Finset.sum_mul]; ring
  have hS2 : ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
      B J q ^ 2 / interpJap (testsDetSteps_off x) ^ 9 ≤
      9 * ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), B J q ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have := testsDetSteps_wsum (2 ^ (nd - ep J))
    simp only [div_eq_mul_one_div (B J q ^ 2)]
    rw [← Finset.mul_sum]
    nlinarith [sq_nonneg (B J q)]
  have hpt : ∀ J q (x : Site (2 ^ (nd - ep J))),
      interpAlpha nd u (ep J) q * |Zve J q (testsDetSteps_off x)| /
        interpJap (testsDetSteps_off x) ^ 9 * B J q ≤
      ε / 2 * (interpAlpha nd u (ep J) q ^ 2 *
        (Zve J q (testsDetSteps_off x) ^ 2 / interpJap (testsDetSteps_off x) ^ 9)) +
      1 / (2 * ε) * (B J q ^ 2 / interpJap (testsDetSteps_off x) ^ 9) := by
    intro J q x
    have hj := testsDetSteps_jap_pos (testsDetSteps_off x)
    have hy := testsDetSteps_young (interpAlpha nd u (ep J) q *
      |Zve J q (testsDetSteps_off x)|) (B J q) hε
    have hj9 : 0 < interpJap (testsDetSteps_off x) ^ 9 := by positivity
    rw [mul_pow, sq_abs] at hy
    have e : interpAlpha nd u (ep J) q * |Zve J q (testsDetSteps_off x)| /
        interpJap (testsDetSteps_off x) ^ 9 * B J q =
        (interpAlpha nd u (ep J) q * |Zve J q (testsDetSteps_off x)| * B J q) /
          interpJap (testsDetSteps_off x) ^ 9 := by ring
    rw [e, div_le_iff₀ hj9]
    have e2 : (ε / 2 * (interpAlpha nd u (ep J) q ^ 2 *
        (Zve J q (testsDetSteps_off x) ^ 2 / interpJap (testsDetSteps_off x) ^ 9)) +
        1 / (2 * ε) * (B J q ^ 2 / interpJap (testsDetSteps_off x) ^ 9)) *
          interpJap (testsDetSteps_off x) ^ 9 =
        (ε * (interpAlpha nd u (ep J) q ^ 2 * Zve J q (testsDetSteps_off x) ^ 2) +
          B J q ^ 2 / ε) / 2 := by
      field_simp
    rw [e2]; exact hy
  calc _ ≤ ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
        (ε / 2 * (interpAlpha nd u (ep J) q ^ 2 *
          (Zve J q (testsDetSteps_off x) ^ 2 / interpJap (testsDetSteps_off x) ^ 9)) +
        1 / (2 * ε) * (B J q ^ 2 / interpJap (testsDetSteps_off x) ^ 9)) :=
        Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun x _ =>
          hpt J q x
    _ = ε / 2 * (∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)),
          interpAlpha nd u (ep J) q ^ 2 * W J q) +
        1 / (2 * ε) * ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)),
          ∑ x : Site (2 ^ (nd - ep J)), B J q ^ 2 / interpJap (testsDetSteps_off x) ^ 9 := by
        simp only [hW, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ε / 2 * (K * ∑ y, interpMax u y ^ 2) + 1 / (2 * ε) *
          (9 * ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), B J q ^ 2) := by
        gcongr
    _ = _ := by ring


/-- `∑_{j ∈ [a, n)} f(j) = ∑_{j < n} [a ≤ j] f(j)`. -/
theorem testsDetSteps_Ico_ite (a n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico a n, f j = ∑ j ∈ Finset.range n, if a ≤ j then f j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp [Finset.mem_Ico, and_comm]

/-- The level weights summed over the pieces: `∑_J ∑_{ep_J ≤ j < n} 2^{ep_J − j}S_j ≤
2N_mul∑_{j < n} S_j` for `S ≥ 0`. -/
theorem testsDetSteps_levelSum (nd Ne Nmul : ℕ) (ep : ℕ → ℕ)
    (hN : ∀ e : ℕ, ((Finset.range Ne).filter (fun J => ep J = e)).card ≤ Nmul) (S : ℕ → ℝ)
    (hS : ∀ j, 0 ≤ S j) :
    ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, (1 / 2 : ℝ) ^ (j - ep J) * S j ≤
      2 * Nmul * ∑ j ∈ Finset.range nd, S j := by
  simp only [testsDetSteps_Ico_ite]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := testsDetSteps_fiber Ne (j + 1) Nmul ep
    (fun e => if e ≤ j then (1 / 2 : ℝ) ^ (j - e) else 0)
    (fun e => by split_ifs <;> positivity) (fun e he => by
      rw [if_neg (by omega)]) hN
  have hg : ∑ e ∈ Finset.range (j + 1), (if e ≤ j then (1 / 2 : ℝ) ^ (j - e) else 0) ≤ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_)) (testsDetSteps_geom j)
    rw [if_pos (by have := Finset.mem_range.1 he; omega)]
  have e1 : ∑ J ∈ Finset.range Ne, (if ep J ≤ j then (1 / 2 : ℝ) ^ (j - ep J) * S j else 0) =
      (∑ J ∈ Finset.range Ne, if ep J ≤ j then (1 / 2 : ℝ) ^ (j - ep J) else 0) * S j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by split_ifs <;> simp
  rw [e1]
  have hN0 : (0 : ℝ) ≤ Nmul := Nat.cast_nonneg _
  calc _ ≤ (Nmul * 2) * S j := mul_le_mul_of_nonneg_right (h.trans
        (mul_le_mul_of_nonneg_left hg hN0)) (hS j)
    _ = 2 * Nmul * S j := by ring

/-- The scalar tests summed over the pieces (§6.2.4): with `a = 2^{ep_J − j}⟨b⟩^{−9}`,
`∑ a|Z|A_Q(u)α_Q(v) ≤ (K∑_x G_v(x)²)^{1/2}(18N_mul∑_{j<n}∑_Q A_Q(u)²)^{1/2}`. -/
theorem testsDetSteps_scSum (nd Ne Nmul : ℕ) (ep : ℕ → ℕ)
    (Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ)
    (Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : TestK nd ep Ne Zsc Zve K)
    (hN : ∀ e : ℕ, ((Finset.range Ne).filter (fun J => ep J = e)).card ≤ Nmul)
    (u v : Site (2 ^ nd) → ℝ) :
    ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
      ∑ x : Site (2 ^ (nd - j)), (1 / 2 : ℝ) ^ (j - ep J) / interpJap (testsDetSteps_off x) ^ 9 *
        |Zsc J j q (testsDetSteps_off x)| * (interpA nd u j q * interpAlpha nd v j q) ≤
      Real.sqrt (K * ∑ y, interpMax v y ^ 2) *
        Real.sqrt (18 * Nmul * ∑ j ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - j)),
          interpA nd u j q ^ 2) := by
  have hG0 : 0 ≤ ∑ y, interpMax v y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ ∑ j ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := testsDetSteps_amgm2 (K := 1) (S := K * ∑ y, interpMax v y ^ 2)
    (S' := 18 * Nmul * ∑ j ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2)
    zero_le_one (by positivity) (by positivity) (x := ∑ J ∈ Finset.range Ne,
      ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
      ∑ x : Site (2 ^ (nd - j)), (1 / 2 : ℝ) ^ (j - ep J) / interpJap (testsDetSteps_off x) ^ 9 *
        |Zsc J j q (testsDetSteps_off x)| * (interpA nd u j q * interpAlpha nd v j q))
    fun ε hε => ?_
  · simpa using h
  set a : ℕ → ℕ → ℤ × ℤ → ℝ := fun J j b => (1 / 2 : ℝ) ^ (j - ep J) / interpJap b ^ 9 with ha
  have ha0 : ∀ J j b, 0 ≤ a J j b := fun J j b => by
    have := testsDetSteps_jap_pos b; simp only [ha]; positivity
  have hpt : ∀ J j (q x : Site (2 ^ (nd - j))),
      (1 / 2 : ℝ) ^ (j - ep J) / interpJap (testsDetSteps_off x) ^ 9 *
        |Zsc J j q (testsDetSteps_off x)| * (interpA nd u j q * interpAlpha nd v j q) ≤
      ε / 2 * (a J j (testsDetSteps_off x) * Zsc J j q (testsDetSteps_off x) ^ 2 *
        interpAlpha nd v j q ^ 2) +
      1 / (2 * ε) * (a J j (testsDetSteps_off x) * interpA nd u j q ^ 2) := by
    intro J j q x
    have hy := testsDetSteps_young (|Zsc J j q (testsDetSteps_off x)| * interpAlpha nd v j q)
      (interpA nd u j q) hε
    rw [mul_pow, sq_abs] at hy
    have := mul_le_mul_of_nonneg_left hy (ha0 J j (testsDetSteps_off x))
    have e1 : (1 / 2 : ℝ) ^ (j - ep J) / interpJap (testsDetSteps_off x) ^ 9 *
        |Zsc J j q (testsDetSteps_off x)| * (interpA nd u j q * interpAlpha nd v j q) =
        a J j (testsDetSteps_off x) * (|Zsc J j q (testsDetSteps_off x)| *
          interpAlpha nd v j q * interpA nd u j q) := by simp only [ha]; ring
    rw [e1]
    refine this.trans (le_of_eq ?_)
    field_simp
  have hS1 : ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
      ∑ x : Site (2 ^ (nd - j)), a J j (testsDetSteps_off x) * Zsc J j q (testsDetSteps_off x) ^ 2 *
        interpAlpha nd v j q ^ 2 ≤ K * ∑ y, interpMax v y ^ 2 := by
    set W : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℝ := fun J j q => ∑ x : Site (2 ^ (nd - j)),
      a J j (testsDetSteps_off x) * Zsc J j q (testsDetSteps_off x) ^ 2 with hW
    have hW0 : ∀ J j q, 0 ≤ W J j q := fun J j q => Finset.sum_nonneg fun x _ =>
      mul_nonneg (ha0 _ _ _) (sq_nonneg _)
    calc _ = ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
          interpAlpha nd v j q ^ 2 * W J j q := by
          simp only [hW, Finset.mul_sum]
          exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, ∑ y,
          interpMax v y ^ 2 * W J j (interpSq nd j y) := by
          refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun j hj => ?_
          have hjn : j ≤ nd := (Finset.mem_Ico.1 hj).2.le
          calc _ ≤ ∑ q : Site (2 ^ (nd - j)),
                (∑ y ∈ Finset.univ.filter (fun y : Site (2 ^ nd) => interpSq nd j y = q),
                  interpMax v y ^ 2) * W J j q :=
                Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right
                  (testsDetSteps_alpha_sq nd j hjn v q) (hW0 J j q)
            _ = _ := by
                simp only [Finset.sum_mul]
                rw [← Finset.sum_fiberwise Finset.univ (fun y => interpSq nd j y)
                  (fun y => interpMax v y ^ 2 * W J j (interpSq nd j y))]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y hy => ?_
                rw [(Finset.mem_filter.1 hy).2]
      _ = ∑ y, interpMax v y ^ 2 * ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd,
          W J j (interpSq nd j y) := by
          simp only [Finset.mul_sum]
          rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun J _ => Finset.sum_comm
      _ ≤ ∑ y, interpMax v y ^ 2 * K := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine le_trans (Finset.sum_le_sum fun J _ => ?_) (hK y)
          refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_)
            (Finset.sum_nonneg fun b _ => by have := testsDetSteps_jap_pos b; positivity)
          exact testsDetSteps_off_sum nd j
            (fun b => (1 / 2 : ℝ) ^ (j - ep J) / interpJap b ^ 9 *
              Zsc J j (interpSq nd j y) b ^ 2) fun b => by
                have := testsDetSteps_jap_pos b; positivity
      _ = K * ∑ y, interpMax v y ^ 2 := by rw [← Finset.sum_mul]; ring
  have hS2 : ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
      ∑ x : Site (2 ^ (nd - j)), a J j (testsDetSteps_off x) * interpA nd u j q ^ 2 ≤
      18 * Nmul * ∑ j ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2 := by
    have hlev := testsDetSteps_levelSum nd Ne Nmul ep hN
      (fun j => ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2)
      (fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc _ ≤ ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd,
          9 * ((1 / 2 : ℝ) ^ (j - ep J) * ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2) := by
          refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_comm]
          have hw := testsDetSteps_wsum (2 ^ (nd - j))
          have e : ∀ x : Site (2 ^ (nd - j)), ∑ q : Site (2 ^ (nd - j)),
              a J j (testsDetSteps_off x) * interpA nd u j q ^ 2 =
              1 / interpJap (testsDetSteps_off x) ^ 9 * ((1 / 2 : ℝ) ^ (j - ep J) *
                ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2) := fun x => by
            rw [← Finset.mul_sum]; simp only [ha]; ring
          simp only [e]
          rw [← Finset.sum_mul]
          have h0 : 0 ≤ (1 / 2 : ℝ) ^ (j - ep J) *
              ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hw h0
      _ = 9 * ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd,
          (1 / 2 : ℝ) ^ (j - ep J) * ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2 := by
          simp only [Finset.mul_sum]
      _ ≤ 9 * (2 * Nmul * ∑ j ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - j)),
          interpA nd u j q ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
        ∑ x : Site (2 ^ (nd - j)),
        (ε / 2 * (a J j (testsDetSteps_off x) * Zsc J j q (testsDetSteps_off x) ^ 2 *
          interpAlpha nd v j q ^ 2) +
        1 / (2 * ε) * (a J j (testsDetSteps_off x) * interpA nd u j q ^ 2)) :=
        Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ =>
          Finset.sum_le_sum fun x _ => hpt J j q x
    _ = ε / 2 * (∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
          ∑ x : Site (2 ^ (nd - j)), a J j (testsDetSteps_off x) *
            Zsc J j q (testsDetSteps_off x) ^ 2 * interpAlpha nd v j q ^ 2) +
        1 / (2 * ε) * (∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (ep J) nd,
          ∑ q : Site (2 ^ (nd - j)), ∑ x : Site (2 ^ (nd - j)),
            a J j (testsDetSteps_off x) * interpA nd u j q ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ε / 2 * (K * ∑ y, interpMax v y ^ 2) + 1 / (2 * ε) * (18 * Nmul *
          ∑ j ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - j)), interpA nd u j q ^ 2) := by
        gcongr
    _ = _ := by ring

end TestSums

/-! ### The tests of one piece -/

section PieceTests

variable {l : ℕ} [NeZero l]

/-- The primitive of symmetric increments with zero row sums is symmetric with zero row sums. -/
theorem testsDetSteps_prim (M : ℕ → Matrix (Site l) (Site l) ℝ) {k : ℕ}
    (hM : ∀ j < k, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0) (u k' : ℕ) (hk : k' ≤ k) :
    (testPrim M u k')ᵀ = testPrim M u k' ∧ ∀ a, ∑ b, testPrim M u k' a b = 0 := by
  constructor
  · simp only [testPrim, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j hj => (hM j (by
      have := (Finset.mem_Ico.1 hj).2; omega)).1
  · intro a
    simp only [testPrim, Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j hj => (hM j (by
      have := (Finset.mem_Ico.1 hj).2; omega)).2 a

/-- `√(v/⟨b⟩^{24}) = √v/⟨b⟩^{12}` and `√(v4^{−d}/⟨b⟩^{24}) = √v 2^{−d}/⟨b⟩^{12}`. -/
theorem testsDetSteps_sqrt_jap (v : ℝ) (d : ℕ) (b : ℤ × ℤ) :
    Real.sqrt (v * (1 / 4) ^ d / interpJap b ^ 24) =
      Real.sqrt v * (1 / 2) ^ d / interpJap b ^ 12 := by
  have hj := testsDetSteps_jap_pos b
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ (by positivity),
    show interpJap b ^ 24 = (interpJap b ^ 12) ^ 2 by ring,
    show ((1 : ℝ) / 4) ^ d = ((1 / 2) ^ d) ^ 2 by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num,
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]

/-- The matrix test in weighted form: `|fᵀ𝒩h| ≤ Z_op√v‖f‖_μ‖h‖_μ`. -/
theorem testsDetSteps_mt (T : Track l) (M : ℕ → Matrix (Site l) (Site l) ℝ) {nd Ne : ℕ}
    {u ep : ℕ → ℕ} {v Zop : ℝ} {Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ}
    {Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ}
    (hTB : TestBounds T M nd u ep Ne v Zop Zsc Zve) {J : ℕ} (hJ : J < Ne) {k : ℕ}
    (hk1 : u J ≤ k) (hk2 : k ≤ u (J + 1)) (hμ : ∀ a, 0 < (T.dat (u J)).c a)
    (f h : Site l → ℝ) :
    |f ⬝ᵥ (testPrim M (u J) k *ᵥ h)| ≤
      Zop * Real.sqrt v * Real.sqrt (∑ a, (T.dat (u J)).c a * f a ^ 2) *
        Real.sqrt (∑ a, (T.dat (u J)).c a * h a ^ 2) := by
  set μ := (T.dat (u J)).c with hμdef
  have h1 := hTB.1 J hJ k hk1 hk2 (fun a => f a * Real.sqrt (μ a))
    (fun a => h a * Real.sqrt (μ a))
  have hs : ∀ a, Real.sqrt (μ a) ≠ 0 := fun a => (Real.sqrt_pos.2 (hμ a)).ne'
  have e1 : ∑ a, ∑ b, f a * Real.sqrt (μ a) / Real.sqrt (μ a) * testPrim M (u J) k a b *
      (h b * Real.sqrt (μ b) / Real.sqrt (μ b)) = f ⬝ᵥ (testPrim M (u J) k *ᵥ h) := by
    rw [testsDetSteps_bil]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_div_cancel_right₀ _ (hs a), mul_div_cancel_right₀ _ (hs b)]
  have e2 : ∀ g : Site l → ℝ, ∑ a, (g a * Real.sqrt (μ a)) ^ 2 = ∑ a, μ a * g a ^ 2 :=
    fun g => Finset.sum_congr rfl fun a _ => by
      rw [mul_pow, Real.sq_sqrt (hμ a).le]; ring
  rw [e1, e2, e2] at h1
  exact h1

/-- The vector tests in weighted form: for `f` and `u_m↑`, `m = ep_J`,
`|fᵀ𝒩u_m↑| ≤ ∑_Q ∑_b C√v α_Q|Z_{J,Q,b}|⟨b⟩^{−9}‖1_Qf‖_μ`. -/
theorem testsDetSteps_vt (T : Track l) (M : ℕ → Matrix (Site l) (Site l) ℝ) {nd Ne kk : ℕ}
    {u ep : ℕ → ℕ} {v Zop : ℝ} {Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ}
    {Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ}
    (hTB : TestBounds T M nd u ep Ne v Zop Zsc Zve)
    (hM : ∀ j < kk, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0) {C : ℝ}
    (hosc : testsDetSteps_OscBound C) (hC : 0 ≤ C) {J : ℕ} (hJ : J < Ne)
    (hep : ep J ≤ nd) {k : ℕ} (hk1 : u J ≤ k) (hk2 : k ≤ u (J + 1)) (hkk : k ≤ kk)
    (hμ : ∀ a, 0 < (T.dat (u J)).c a) (w : Site (2 ^ nd) → ℝ) (f : Site l → ℝ) :
    |f ⬝ᵥ (testPrim M (u J) k *ᵥ interpLift l nd (interpU nd w (ep J)))| ≤
      ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
        C * Real.sqrt v * (interpAlpha nd w (ep J) q * |Zve J q (testsDetSteps_off x)| /
          interpJap (testsDetSteps_off x) ^ 9) *
        Real.sqrt (∑ a ∈ Finset.univ.filter
          (fun a => interpSq nd (ep J) (interpSite l nd a) = q), (T.dat (u J)).c a * f a ^ 2) := by
  set μ := (T.dat (u J)).c with hμdef
  set N := testPrim M (u J) k with hN
  have hN0 := (testsDetSteps_prim M hM (u J) k hkk).2
  refine (testsDetSteps_vector C hosc N hN0 nd (ep J) hep w f).trans
    (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun x _ => ?_)
  set Q := Finset.univ.filter (fun a => interpSq nd (ep J) (interpSite l nd a) = q) with hQ
  have hj := testsDetSteps_jap_pos (testsDetSteps_off x)
  have hα : 0 ≤ interpAlpha nd w (ep J) q := testsDetSteps_alpha_nonneg _ _
  have hcs := testsDetSteps_dual_cs Q μ f (fun a => (N *ᵥ testHat l nd (ep J) (q + x)) a) hμ
  have htb := hTB.2.2 J hJ q (testsDetSteps_off x) (testsDetSteps_off_mem nd (ep J) x) k hk1 hk2
  rw [testsDetSteps_shift] at htb
  have e : ∑ a ∈ Q, (N *ᵥ testHat l nd (ep J) (q + x)) a ^ 2 / μ a =
      ∑ a, if interpSq nd (ep J) (interpSite l nd a) = q then
        (∑ a', testPrim M (u J) k a a' * testHat l nd (ep J) (q + x) a') ^ 2 / μ a else 0 := by
    rw [hQ, Finset.sum_filter]; rfl
  rw [e] at hcs
  have hsj := testsDetSteps_sqrt_jap v 0 (testsDetSteps_off x)
  simp only [pow_zero, mul_one, one_mul] at hsj
  rw [hsj] at htb
  have hZ : Zve J q (testsDetSteps_off x) * (Real.sqrt v / interpJap (testsDetSteps_off x) ^ 12)
      ≤ |Zve J q (testsDetSteps_off x)| *
        (Real.sqrt v / interpJap (testsDetSteps_off x) ^ 12) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hfin : |∑ a ∈ Q, f a * (N *ᵥ testHat l nd (ep J) (q + x)) a| ≤
      Real.sqrt (∑ a ∈ Q, μ a * f a ^ 2) * (|Zve J q (testsDetSteps_off x)| *
        (Real.sqrt v / interpJap (testsDetSteps_off x) ^ 12)) :=
    hcs.trans (mul_le_mul_of_nonneg_left (htb.trans hZ) (Real.sqrt_nonneg _))
  have hJ3 : 0 ≤ C * interpJap (testsDetSteps_off x) ^ 3 * interpAlpha nd w (ep J) q := by
    positivity
  calc C * interpJap (testsDetSteps_off x) ^ 3 * interpAlpha nd w (ep J) q *
        |∑ a ∈ Q, f a * (N *ᵥ testHat l nd (ep J) (q + x)) a|
      ≤ C * interpJap (testsDetSteps_off x) ^ 3 * interpAlpha nd w (ep J) q *
        (Real.sqrt (∑ a ∈ Q, μ a * f a ^ 2) * (|Zve J q (testsDetSteps_off x)| *
          (Real.sqrt v / interpJap (testsDetSteps_off x) ^ 12))) :=
        mul_le_mul_of_nonneg_left hfin hJ3
    _ = _ := by field_simp

/-- The scalar tests in weighted form: for `u_m↑, v_m↑`, `m = ep_J`,
`|u_m↑ᵀ𝒩v_m↑| ≤ C√v∑_{m ≤ j < n}∑_Q∑_b 2^{m−j}⟨b⟩^{−9}|Z_{J,j,Q,b}|
(A_Q(u)α_Q(v) + A_Q(v)α_Q(u))`. -/
theorem testsDetSteps_st (T : Track l) (M : ℕ → Matrix (Site l) (Site l) ℝ) {nd Ne kk : ℕ}
    {u ep : ℕ → ℕ} {v Zop : ℝ} {Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ}
    {Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ}
    (hTB : TestBounds T M nd u ep Ne v Zop Zsc Zve)
    (hM : ∀ j < kk, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0) {C : ℝ}
    (hosc : testsDetSteps_OscBound C) (hC : 0 ≤ C) {J : ℕ} (hJ : J < Ne)
    (hep : ep J ≤ nd) {k : ℕ} (hk1 : u J ≤ k) (hk2 : k ≤ u (J + 1)) (hkk : k ≤ kk)
    (w z : Site (2 ^ nd) → ℝ) :
    |interpLift l nd (interpU nd w (ep J)) ⬝ᵥ
        (testPrim M (u J) k *ᵥ interpLift l nd (interpU nd z (ep J)))| ≤
      C * Real.sqrt v * ((∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
        ∑ x : Site (2 ^ (nd - j)), (1 / 2 : ℝ) ^ (j - ep J) / interpJap (testsDetSteps_off x) ^ 9 *
          |Zsc J j q (testsDetSteps_off x)| * (interpA nd w j q * interpAlpha nd z j q)) +
        ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
        ∑ x : Site (2 ^ (nd - j)), (1 / 2 : ℝ) ^ (j - ep J) / interpJap (testsDetSteps_off x) ^ 9 *
          |Zsc J j q (testsDetSteps_off x)| * (interpA nd z j q * interpAlpha nd w j q)) := by
  set N := testPrim M (u J) k with hN
  obtain ⟨hNs, hN0⟩ := testsDetSteps_prim M hM (u J) k hkk
  refine (testsDetSteps_scalar C hosc N hNs hN0 nd (ep J) hep w z).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hej, hjn⟩ := Finset.mem_Ico.1 hj
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hjp := testsDetSteps_jap_pos (testsDetSteps_off x)
  have htb := hTB.2.1 J hJ j hej hjn q (testsDetSteps_off x) (testsDetSteps_off_mem nd j x)
    k hk1 hk2
  rw [testsDetSteps_shift, testsDetSteps_sqrt_jap] at htb
  have e1 : ∑ a, ∑ a', testHat l nd j q a * testPrim M (u J) k a a' * testHat l nd j (q + x) a' =
      testHat l nd j q ⬝ᵥ (N *ᵥ testHat l nd j (q + x)) := (testsDetSteps_bil _ _ _).symm
  rw [e1] at htb
  have hb : |testHat l nd j q ⬝ᵥ (N *ᵥ testHat l nd j (q + x))| ≤
      |Zsc J j q (testsDetSteps_off x)| * (Real.sqrt v * (1 / 2) ^ (j - ep J) /
        interpJap (testsDetSteps_off x) ^ 12) :=
    htb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hA : 0 ≤ interpA nd w j q * interpAlpha nd z j q + interpA nd z j q * interpAlpha nd w j q :=
    add_nonneg (mul_nonneg (abs_nonneg _) (testsDetSteps_alpha_nonneg _ _))
      (mul_nonneg (abs_nonneg _) (testsDetSteps_alpha_nonneg _ _))
  have h0 : 0 ≤ C * interpJap (testsDetSteps_off x) ^ 3 *
      (interpA nd w j q * interpAlpha nd z j q + interpA nd z j q * interpAlpha nd w j q) := by
    positivity
  calc C * interpJap (testsDetSteps_off x) ^ 3 *
        (interpA nd w j q * interpAlpha nd z j q + interpA nd z j q * interpAlpha nd w j q) *
        |testHat l nd j q ⬝ᵥ (N *ᵥ testHat l nd j (q + x))|
      ≤ C * interpJap (testsDetSteps_off x) ^ 3 *
        (interpA nd w j q * interpAlpha nd z j q + interpA nd z j q * interpAlpha nd w j q) *
        (|Zsc J j q (testsDetSteps_off x)| * (Real.sqrt v * (1 / 2) ^ (j - ep J) /
          interpJap (testsDetSteps_off x) ^ 12)) := mul_le_mul_of_nonneg_left hb h0
    _ = _ := by field_simp

end PieceTests

/-! ### One admissible path -/

section Path

variable {l : ℕ} [NeZero l]

/-- Telescoping node times: `∑_{p ≤ j < q}(s_{j+1} − s_j) = s_q − s_p`. -/
theorem testsDetSteps_tele (s : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ j ∈ Finset.Ico p q, (s (j + 1) - s j) = s q - s p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    ring

/-- `E_{s_0}(z(s_0)) ≤ A_t(z)` and `∫_{step j} ‖ż‖² ≥ 0`,
`∑_j ∫_{step j}‖ż‖² ≤ A_t(z) − E_{s_0}`. -/
theorem testsDetSteps_action (T : Track l) {t : ℕ} (hs : ∀ j < t, T.s j < T.s (j + 1))
    (hM : ∀ j < t, ∀ a, 0 < (T.dat j).c a) (z : ℕ → ℝ → Site l → ℝ) :
    (∀ j < t, 0 ≤ ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u)) ∧
      (T.dat 0).energy (z 0 (T.s 0)) +
        ∑ j ∈ Finset.range t, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) =
        T.action t z := by
  refine ⟨fun j hj => intervalIntegral.integral_nonneg (hs j hj).le fun u _ =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hM j hj a).le (sq_nonneg _), rfl⟩

/-- The bounds for one admissible path of §6.2.4, from the action bound (6.12) with constant
`C_A`: `A_t ≥ 0`; `‖z_j(u) − u_{m_j}↑‖²_{c_j} ≤ 2C_AA_t` on every step; the time-weighted sum
`∑_j Δ_j‖z_j(s_{j+1}) − u_{m_j}↑‖²_{c_j} ≤ 6C_AA_t`; the cell weights `α` of the epoch field on
the lifted epoch grid with `∑α² ≤ CA_t`; `∑_{i<n}∑_Q A_Q² ≤ CA_t` and `∑_x G(x)² ≤ CA_t`. -/
theorem testsDetSteps_path (κm κp mlo mhi bin : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : Track l) (m Bin J0 J60 η CA : ℝ) (t nd : ℕ)
      (z : ℕ → ℝ → Site l → ℝ), T.Consistent → 0 < t → (∀ j < t, T.s j < T.s (j + 1)) →
      (∀ j < t, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t → η ≤ 1 / 4 → T.MassDrift η t →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ nd → (l : ℝ) / 2 ^ nd < 2 * ellAt m (T.s 0) →
      T.Admissible t z → 0 ≤ CA →
      (∑ p ∈ T.pieceStarts t, (T.pieceHsq t nd p z + T.pieceQsq t p z)) ≤ CA * T.action t z →
      0 ≤ T.action t z ∧
      (∀ j < t, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
        ∑ a, (T.dat j).c a * (z j u a - T.epochField nd (T.epoch j) (z 0 (T.s 0)) a) ^ 2 ≤
          2 * CA * T.action t z) ∧
      (∑ j ∈ Finset.range t, (T.s (j + 1) - T.s j) * ∑ a, (T.dat j).c a *
          (z j (T.s (j + 1)) a - T.epochField nd (T.epoch j) (z 0 (T.s 0)) a) ^ 2 ≤
        6 * CA * T.action t z) ∧
      (∀ j < t, ∃ α : Fin (interpGrid l nd (T.epoch j)).k₁ × Fin (interpGrid l nd (T.epoch j)).k₂ →
          ℝ, (∀ I, 0 ≤ α I) ∧
        (∀ a b, |T.epochField nd (T.epoch j) (z 0 (T.s 0)) a -
            T.epochField nd (T.epoch j) (z 0 (T.s 0)) b| ≤
          α ((interpGrid l nd (T.epoch j)).cell b) *
            (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3) ∧
        (∑ I, α I ^ 2) ≤ C * T.action t z) ∧
      (∑ i ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - i)),
          interpA nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) i q ^ 2) ≤ C * T.action t z ∧
      (∑ y, interpMax (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) y ^ 2) ≤ C * T.action t z := by
  obtain ⟨Cce, hCce, hce⟩ := interp_coarse_energy κm κp mlo mhi bin ⟨hκ.1, by linarith⟩ hm hb
  obtain ⟨Cep, hCep, hep⟩ := interp_epoch κm κp 2 ⟨hκ.1, by linarith⟩ (by norm_num)
  obtain ⟨Cdet, hCdet, hdet⟩ := interp_detail_sq
  refine ⟨Cep * Cce + Cdet * Cce + 144 * Cce, by positivity, ?_⟩
  intro l _ T m Bin J0 J60 η CA t nd z hcons ht hs hmesh hB hη hmd hn1 hn2 hz hCA hAB
  have hM := hB.1
  have hc : ∀ j ≤ t, ∀ a, 0 < (T.dat j).c a := fun j hj a => (hM j hj).1.1 a
  obtain ⟨hI0, hact⟩ := testsDetSteps_action T hs (fun j hj => hc j hj.le) z
  set A := T.action t z with hA
  set f := z 0 (T.s 0) with hf
  set uz := interpCoarse l nd (T.dat 0).c f with huz
  -- the coarse field against the incoming energy
  obtain ⟨hl, h2, -, -, -, -, hG0, hm0⟩ :=
    testsDetSteps_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 (Nat.zero_le t)
  have hep0 : T.epoch 0 = 0 := by simp [Track.epoch]
  rw [hep0] at hG0
  have hcoarse : (∑ a, (T.dat 0).c a * (f a - interpLift l nd uz a) ^ 2) + interpGX uz ≤
      Cce * (T.dat 0).energy f := by
    obtain ⟨-, hmass, -, -, ⟨Gin, hGin, hform⟩, -⟩ := hB
    exact hce l nd (T.dat 0).c (ellAt m (T.s 0)) Gin (T.dat 0).energy hl
      (fun a => hc 0 (Nat.zero_le _) a) (by linarith) hGin hG0
      (fun I => ⟨(hmass 0 (Nat.zero_le _) Gin hGin I).1,
        (hmass 0 (Nat.zero_le _) Gin hGin I).2.1⟩)
      (fun I => ⟨(hmass 0 (Nat.zero_le _) _ hG0 I).1, (hmass 0 (Nat.zero_le _) _ hG0 I).2.1⟩)
      (fun g => (hform g).1) f
  have hGX0 : 0 ≤ interpGX uz := Finset.sum_nonneg fun _ _ => by positivity
  have hL0 : 0 ≤ ∑ a, (T.dat 0).c a * (f a - interpLift l nd uz a) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc 0 (Nat.zero_le _) a).le (sq_nonneg _)
  have hE0 : 0 ≤ (T.dat 0).energy f := by
    by_contra h; rw [not_le] at h; nlinarith
  have hIs : 0 ≤ ∑ j ∈ Finset.range t,
      ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) :=
    Finset.sum_nonneg fun j hj => hI0 j (Finset.mem_range.1 hj)
  have hEA : (T.dat 0).energy f ≤ A := by rw [← hact]; linarith
  have hA0 : 0 ≤ A := hE0.trans hEA
  have hGX : interpGX uz ≤ Cce * A := by nlinarith
  -- pointwise bounds on the steps
  have hH0 : ∀ p ∈ T.pieceStarts t, 0 ≤ T.pieceHsq t nd p z := fun p hp =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hc p (((testsDetSteps_mem_starts T).1 hp).1.le) a).le
      (sq_nonneg _)
  have hQ0 : ∀ p ∈ T.pieceStarts t, 0 ≤ T.pieceQsq t p z := fun p hp =>
    Finset.sum_nonneg fun i hi => by
      obtain ⟨hit, -, -⟩ := (testsDetSteps_mem_steps T).1 hi
      exact intervalIntegral.integral_nonneg (hs i hit).le fun u _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg
          (hc p (((testsDetSteps_mem_starts T).1 hp).1.le) a).le (sq_nonneg _)
  have hHle : ∀ p ∈ T.pieceStarts t, T.pieceHsq t nd p z ≤ CA * A := fun p hp => by
    have h1 : T.pieceHsq t nd p z + T.pieceQsq t p z ≤
        ∑ p ∈ T.pieceStarts t, (T.pieceHsq t nd p z + T.pieceQsq t p z) :=
      Finset.single_le_sum (f := fun p => T.pieceHsq t nd p z + T.pieceQsq t p z)
        (fun p hp => add_nonneg (hH0 p hp) (hQ0 p hp)) hp
    linarith [hQ0 p hp]
  have hpt : ∀ j < t, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
      ∑ a, (T.dat j).c a * (z j u a - T.epochField nd (T.epoch j) f a) ^ 2 ≤
        2 * T.pieceHsq t nd (actionEpoch_start T t j) z := by
    intro j hj u hu
    obtain ⟨hp, hpj, hjp⟩ := testsDetSteps_start_spec T hj
    set p := actionEpoch_start T t j with hpdef
    obtain ⟨hep', hnr⟩ := testsDetSteps_piece_epoch T hjp
    have hpt' : p < t := ((testsDetSteps_mem_starts T).1 hp).1
    have h1 := testsDetSteps_hsq_pt T (n := nd) z hz (fun a => (hc p hpt'.le a).le) hjp hu
    rw [← hep'] at h1
    -- the mass comparison on the piece
    have hmono := testsDetSteps_mono T hs
    have hspj : T.s p ≤ T.s j := hmono p j hpj hj.le
    have hsp := testsDetSteps_epoch_spec T p (hmono 0 p (Nat.zero_le _) hpt'.le)
    have hsj := testsDetSteps_epoch_spec T j (hmono 0 j (Nat.zero_le _) hj.le)
    rw [hep'] at hsj
    have hl2 := testsDetSteps_log2
    have hmass := fun a => testsDetSteps_mass T hcons (fun i hi => hM i hi) hmd hη hpj hj.le
      (fun i hi h => hnr i h.1 h.2 hi) hspj (by nlinarith) a
    calc ∑ a, (T.dat j).c a * (z j u a - T.epochField nd (T.epoch j) f a) ^ 2
        ≤ ∑ a, 2 * ((T.dat p).c a * (z j u a - T.epochField nd (T.epoch j) f a) ^ 2) :=
          Finset.sum_le_sum fun a _ => by
            have := (hmass a).1
            nlinarith [sq_nonneg (z j u a - T.epochField nd (T.epoch j) f a)]
      _ = 2 * ∑ a, (T.dat p).c a * (z j u a - T.epochField nd (T.epoch j) f a) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * T.pieceHsq t nd p z := by linarith
  refine ⟨hA0, fun j hj u hu => ?_, ?_, fun j hj => ?_, ?_, ?_⟩
  · have := hpt j hj u hu
    have := hHle _ (testsDetSteps_start_spec T hj).1
    linarith
  · -- the time-weighted sum, grouped by pieces
    have hΔ0 : ∀ j < t, 0 ≤ T.s (j + 1) - T.s j := fun j hj => by linarith [hs j hj]
    set st : ℕ → ℕ := fun j => actionEpoch_start T t j with hst
    have hmaps : ∀ j ∈ Finset.range t, st j ∈ T.pieceStarts t := fun j hj =>
      (testsDetSteps_start_spec T (Finset.mem_range.1 hj)).1
    have hfib : ∀ p ∈ T.pieceStarts t,
        ∑ j ∈ (Finset.range t).filter (fun j => st j = p), (T.s (j + 1) - T.s j) ≤ 3 := by
      intro p hp
      set S := (Finset.range t).filter (fun j => st j = p) with hS
      rcases S.eq_empty_or_nonempty with hSe | hSn
      · rw [hSe, Finset.sum_empty]; norm_num
      set jm := S.max' hSn with hjm
      have hjmS : jm ∈ S := S.max'_mem hSn
      obtain ⟨hjmt, hjmp⟩ := Finset.mem_filter.1 hjmS
      rw [Finset.mem_range] at hjmt
      obtain ⟨-, hpjm, hjmp'⟩ := testsDetSteps_start_spec T hjmt
      rw [show actionEpoch_start T t jm = p from hjmp] at hpjm hjmp'
      have hsub : S ⊆ Finset.Ico p (jm + 1) := fun j hj => by
        obtain ⟨hjt, hjp⟩ := Finset.mem_filter.1 hj
        have := (testsDetSteps_start_spec T (Finset.mem_range.1 hjt)).2.1
        rw [show actionEpoch_start T t j = p from hjp] at this
        exact Finset.mem_Ico.2 ⟨this, Nat.lt_succ_of_le (S.le_max' j hj)⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hΔ0 j (by
        have := (Finset.mem_Ico.1 hj).2; omega))
      rw [testsDetSteps_tele T.s (by omega)] at h1
      have hmono := testsDetSteps_mono T hs
      have hpt' : p < t := ((testsDetSteps_mem_starts T).1 hp).1
      have hsp := testsDetSteps_epoch_spec T p (hmono 0 p (Nat.zero_le _) hpt'.le)
      have hsj := testsDetSteps_epoch_spec T jm (hmono 0 jm (Nat.zero_le _) hjmt.le)
      rw [(testsDetSteps_piece_epoch T hjmp').1] at hsj
      have := hmesh jm hjmt
      have hl3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      nlinarith
    calc ∑ j ∈ Finset.range t, (T.s (j + 1) - T.s j) * ∑ a, (T.dat j).c a *
          (z j (T.s (j + 1)) a - T.epochField nd (T.epoch j) f a) ^ 2
        ≤ ∑ j ∈ Finset.range t, (T.s (j + 1) - T.s j) * (2 * T.pieceHsq t nd (st j) z) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (hpt j (Finset.mem_range.1 hj) _ ⟨(hs j (Finset.mem_range.1 hj)).le, le_rfl⟩)
            (hΔ0 j (Finset.mem_range.1 hj))
      _ = ∑ p ∈ T.pieceStarts t, ∑ j ∈ (Finset.range t).filter (fun j => st j = p),
            (T.s (j + 1) - T.s j) * (2 * T.pieceHsq t nd (st j) z) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ p ∈ T.pieceStarts t, 2 * T.pieceHsq t nd p z *
            ∑ j ∈ (Finset.range t).filter (fun j => st j = p), (T.s (j + 1) - T.s j) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.1 hj).2]; ring
      _ ≤ ∑ p ∈ T.pieceStarts t, 2 * T.pieceHsq t nd p z * 3 :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hfib p hp)
            (by have := hH0 p hp; positivity)
      _ = 6 * ∑ p ∈ T.pieceStarts t, T.pieceHsq t nd p z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 6 * (CA * A) := by
          have : ∑ p ∈ T.pieceStarts t, T.pieceHsq t nd p z ≤
              ∑ p ∈ T.pieceStarts t, (T.pieceHsq t nd p z + T.pieceQsq t p z) :=
            Finset.sum_le_sum fun p hp => le_add_of_nonneg_right (hQ0 p hp)
          linarith
      _ = 6 * CA * A := by ring
  · -- the cell weights of the epoch field
    obtain ⟨hl', h2j, -, hej, hw1, hw2, hGj, -⟩ :=
      testsDetSteps_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 hj.le
    obtain ⟨α, hα0, hα, hαs⟩ := hep l nd (T.epoch j) uz (ellAt m (T.s j)) _ hl' hej
      (by linarith) hGj (by linarith) (by linarith)
    refine ⟨α, hα0, hα, hαs.trans ?_⟩
    have : Cep * interpGX uz ≤ Cep * (Cce * A) := mul_le_mul_of_nonneg_left hGX hCep.le
    nlinarith [mul_nonneg hCdet.le (mul_nonneg hCce.le hA0)]
  · have h1 := hdet nd uz
    have : Cdet * interpGX uz ≤ Cdet * (Cce * A) := mul_le_mul_of_nonneg_left hGX hCdet.le
    nlinarith [mul_nonneg hCep.le (mul_nonneg hCce.le hA0)]
  · have h1 := interp_max_l2 uz
    nlinarith [mul_nonneg hCep.le (mul_nonneg hCce.le hA0),
      mul_nonneg hCdet.le (mul_nonneg hCce.le hA0)]


/-- The lifted detail `h_i↑ = u_i↑ − u_{i+1}↑` in `L²(c)`: `‖h_i↑‖² ≤ 4M∑_Q A_Q²` when the cells
of the level-`(i + e)` grid have `c`-mass at most `M`. -/
theorem testsDetSteps_detail (n i e : ℕ) (hie : i + e ≤ n) (hi : i < n) (c : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) (M : ℝ) (hM : ∀ I, (interpGrid l n (i + e)).cellMass c I ≤ M)
    (u : Site (2 ^ n) → ℝ) :
    ∑ a, c a * (interpLift l n (interpU n u i) a - interpLift l n (interpU n u (i + 1)) a) ^ 2 ≤
      4 * M * ∑ k : Site (2 ^ (n - i)), interpA n u i k ^ 2 := by
  have e1 : ∀ a, interpLift l n (interpU n u i) a - interpLift l n (interpU n u (i + 1)) a =
      ∑ k : Site (2 ^ (n - i)), (interpU n u i (interpCorner n i k) -
        interpU n u (i + 1) (interpCorner n i k)) * interpHat n i k (interpSite l n a) := by
    intro a
    have := congrFun (testsDetSteps_lift_detail (l := l) n i hi u) a
    rw [Pi.sub_apply] at this
    rw [this, Finset.sum_apply]
    rfl
  simp only [e1]
  refine (interp_hat_l2 l n i c hc _ (4 * M) fun k =>
    testsDetSteps_hat_mass n i e hie c hc M hM k).trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [interpA, sq_abs]

/-- Two adjacent epoch fields: for `|e − e'| ≤ 1`, `‖u_e↑ − u_{e'}↑‖²_c ≤ 4M(S_{e'−1} + S_{e'})`,
`S_i = ∑_Q A_Q²` for `i < n` and `0` otherwise, when the level-`e` cells have mass at most `M`. -/
theorem testsDetSteps_detail2 (n e e' : ℕ) (he : e ≤ e' + 1) (he' : e' ≤ e + 1) (hen : e ≤ n)
    (he'n : e' ≤ n) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ I, (interpGrid l n e).cellMass c I ≤ M) (u : Site (2 ^ n) → ℝ) :
    ∑ a, c a * (interpLift l n (interpU n u e) a - interpLift l n (interpU n u e') a) ^ 2 ≤
      4 * M * ((if e' - 1 < n then ∑ k : Site (2 ^ (n - (e' - 1))),
          interpA n u (e' - 1) k ^ 2 else 0) +
        (if e' < n then ∑ k : Site (2 ^ (n - e')), interpA n u e' k ^ 2 else 0)) := by
  have hS : ∀ i, 0 ≤ (if i < n then ∑ k : Site (2 ^ (n - i)), interpA n u i k ^ 2 else 0) :=
    fun i => by split_ifs <;> [exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl]
  have h1 := hS (e' - 1)
  have h2 := hS e'
  rcases (show e = e' ∨ e = e' + 1 ∨ e + 1 = e' by omega) with h | h | h
  · subst h
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero]
    positivity
  · subst h
    have hd := testsDetSteps_detail n e' 1 hen (by omega) c hc M hM u
    rw [if_pos (show e' < n by omega)]
    have e2 : ∀ a, c a * (interpLift l n (interpU n u (e' + 1)) a -
        interpLift l n (interpU n u e') a) ^ 2 = c a * (interpLift l n (interpU n u e') a -
          interpLift l n (interpU n u (e' + 1)) a) ^ 2 := fun a => by ring
    simp only [e2]
    have : 0 ≤ 4 * M * (if e' - 1 < n then ∑ k : Site (2 ^ (n - (e' - 1))),
        interpA n u (e' - 1) k ^ 2 else 0) := by positivity
    nlinarith
  · subst h
    have hd := testsDetSteps_detail n e 0 (by omega) (by omega) c hc M (by simpa using hM) u
    rw [show e + 1 - 1 = e by omega, if_pos (show e < n by omega)]
    have : 0 ≤ 4 * M * (if e + 1 < n then ∑ k : Site (2 ^ (n - (e + 1))),
        interpA n u (e + 1) k ^ 2 else 0) := by positivity
    nlinarith

/-- An epoch and a piece window at the same node differ by at most one:
`r2^e/2 < ℓ < 2r2^e` and `r2^{e'} ≤ 2ℓ`, `ℓ ≤ 2r2^{e'}` give `|e − e'| ≤ 1`. -/
theorem testsDetSteps_ep_close {r ℓ : ℝ} {e e' : ℕ} (hr : 0 < r) (h1 : r * 2 ^ e / 2 < ℓ)
    (h2 : ℓ < 2 * (r * 2 ^ e)) (h3 : r * 2 ^ e' ≤ 2 * ℓ) (h4 : ℓ ≤ 2 * (r * 2 ^ e')) :
    e ≤ e' + 1 ∧ e' ≤ e + 1 := by
  have a1 : r * (2 : ℝ) ^ e' < r * 2 ^ (e + 2) := by rw [pow_add]; nlinarith
  have a2 : r * (2 : ℝ) ^ e < r * 2 ^ (e' + 2) := by rw [pow_add]; nlinarith
  have b1 := lt_of_mul_lt_mul_left a1 hr.le
  have b2 := lt_of_mul_lt_mul_left a2 hr.le
  rw [pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at b1 b2
  omega

end Path

/-! ### One piece of the martingale term on a node track -/

section TrackPiece

variable {l : ℕ} [NeZero l]

/-- The node values of a path on a piece `[p, q]` (§6.2.4): `X_p = z_p(s_p)` and
`X_i = z_{i−1}(s_i)` for `i > p`. On a piece without interior returns and of time length at
most `4 log 2`, with `‖z_j(u) − U‖²_{c_p} ≤ D` on its steps: `X_{j+1} = z_j(s_{j+1})`,
`‖X_i − U‖_{c_p} ≤ Λ`, `∑_j‖X_{j+1} − X_j‖_{c_p} ≤ Λ` and `∑_i B_i² ≤ 2Λ²` for the block norms
`B_i = ‖1_{Q_i}(X_q − U)‖ + ∑_j‖1_{Q_i}(X_{j+1} − X_j)‖` of a partition, where
`Λ = √D + (256 log 2 ∑_j ∫_{step j}‖ż‖²)^{1/2}`. -/
theorem testsDetSteps_pieceX (T : Track l) (hcons : T.Consistent) {t : ℕ} {η : ℝ}
    (hM : ∀ j ≤ t, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η t)
    (hη : η ≤ 1 / 4) (hs : ∀ j < t, T.s j < T.s (j + 1)) (z : ℕ → ℝ → Site l → ℝ)
    (hz : T.Admissible t z) {p q : ℕ} (hpq : p < q) (hqt : q ≤ t)
    (hnr : ∀ i ∈ T.ret, ¬ (p < i ∧ i < q))
    (htime : ∀ i, p ≤ i → i ≤ q → T.s i - T.s p ≤ 4 * Real.log 2) (U : Site l → ℝ) (D : ℝ)
    (hD : ∀ j ∈ Finset.Ico p q, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
      ∑ a, (T.dat p).c a * (z j u a - U a) ^ 2 ≤ D)
    {ι : Type*} [Fintype ι] (Qs : ι → Finset (Site l))
    (hQs : ∀ g : Site l → ℝ, ∑ i, ∑ a ∈ Qs i, g a = ∑ a, g a)
    (X : ℕ → Site l → ℝ) (hX : X = fun i => if i = p then z p (T.s p) else z (i - 1) (T.s i)) :
    (∀ j ∈ Finset.Ico p q, X (j + 1) = z j (T.s (j + 1))) ∧
    (∀ i, p ≤ i → i ≤ q → Real.sqrt (∑ a, (T.dat p).c a * (X i - U) a ^ 2) ≤
      Real.sqrt D + Real.sqrt (256 * Real.log 2 * ∑ j ∈ Finset.Ico p q,
        ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u))) ∧
    (∑ j ∈ Finset.Ico p q, Real.sqrt (∑ a, (T.dat p).c a * (X (j + 1) - X j) a ^ 2) ≤
      Real.sqrt D + Real.sqrt (256 * Real.log 2 * ∑ j ∈ Finset.Ico p q,
        ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u))) ∧
    (∑ i, (Real.sqrt (∑ a ∈ Qs i, (T.dat p).c a * (X q - U) a ^ 2) +
        ∑ j ∈ Finset.Ico p q, Real.sqrt (∑ a ∈ Qs i, (T.dat p).c a * (X (j + 1) - X j) a ^ 2)) ^ 2 ≤
      2 * (Real.sqrt D + Real.sqrt (256 * Real.log 2 * ∑ j ∈ Finset.Ico p q,
        ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u))) ^ 2) := by
  set μ := (T.dat p).c with hμ
  set I : ℕ → ℝ := fun j => ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) with hI
  set SI := ∑ j ∈ Finset.Ico p q, I j with hSI
  set Λ := Real.sqrt D + Real.sqrt (256 * Real.log 2 * SI) with hΛ
  have hc : ∀ j ≤ t, ∀ a, 0 < (T.dat j).c a := fun j hj a => (hM j hj).1.1 a
  have hμ0 : ∀ a, 0 ≤ μ a := fun a => (hc p (by omega) a).le
  have hmono := testsDetSteps_mono T hs
  have hI0 : ∀ j ∈ Finset.Ico p q, 0 ≤ I j := fun j hj => by
    have := (Finset.mem_Ico.1 hj).2
    exact intervalIntegral.integral_nonneg (hs j (by omega)).le fun u _ =>
      Finset.sum_nonneg fun a _ => mul_nonneg (hc j (by omega) a).le (sq_nonneg _)
  have hSI0 : 0 ≤ SI := Finset.sum_nonneg hI0
  have hl2 := testsDetSteps_log2
  have hD0 : 0 ≤ D := by
    refine le_trans (Finset.sum_nonneg fun a _ => mul_nonneg (hμ0 a) (sq_nonneg _))
      (hD p (Finset.mem_Ico.2 ⟨le_rfl, hpq⟩) (T.s p) ⟨le_rfl, (hs p (by omega)).le⟩)
  -- the node values
  have hX1 : ∀ j ∈ Finset.Ico p q, X (j + 1) = z j (T.s (j + 1)) := fun j hj => by
    have := (Finset.mem_Ico.1 hj).1
    rw [hX]; simp only [show j + 1 ≠ p by omega, ite_false, Nat.add_sub_cancel]
  have hX0 : ∀ j ∈ Finset.Ico p q, X j = z j (T.s j) := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    rw [hX]
    rcases h1.eq_or_lt with rfl | hlt
    · simp
    · simp only [show j ≠ p by omega, ite_false]
      have hc' := hz.2 j (by omega) (by omega)
      have hjr : j ∉ T.ret := fun h => hnr j h ⟨hlt, h2⟩
      rw [if_neg hjr] at hc'
      exact hc'
  -- the increments
  have hinc : ∀ j ∈ Finset.Ico p q,
      ∑ a, μ a * (X (j + 1) - X j) a ^ 2 ≤ 64 * ((T.s (j + 1) - T.s j) * I j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    have hjt : j < t := by omega
    rw [hX1 j hj, hX0 j hj]
    have hmass := fun a => testsDetSteps_mass T hcons hM hmd hη h1 (by omega)
      (fun i hi h => hnr i hi ⟨h.1, by omega⟩) (hmono p j h1 (by omega)) (htime j h1 h2.le) a
    have hmv := fun a => testsDetSteps_move (z j) (hs j hjt) (hz.1 j hjt)
      (le_refl (T.s j)) (hs j hjt).le le_rfl a
    have e : I j = ∑ a, (T.dat j).c a * ∫ u in T.s j..T.s (j + 1), deriv (z j) u a ^ 2 := by
      simp only [hI, SpatialData.sqNorm]
      exact testsDetSteps_int_sum _ _ (hs j hjt) (hz.1 j hjt)
    rw [e, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Pi.sub_apply]
    have h3 := (hmass a).2
    have h4 := hmv a
    have h5 := testsDetSteps_int_nonneg (z j) (hs j hjt).le a
    have h6 := hc j hjt.le a
    have h7 := hμ0 a
    calc μ a * (z j (T.s (j + 1)) a - z j (T.s j) a) ^ 2
        ≤ μ a * ((T.s (j + 1) - T.s j) * ∫ u in T.s j..T.s (j + 1), deriv (z j) u a ^ 2) :=
          mul_le_mul_of_nonneg_left h4 h7
      _ ≤ (64 * (T.dat j).c a) * ((T.s (j + 1) - T.s j) *
            ∫ u in T.s j..T.s (j + 1), deriv (z j) u a ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (by linarith [hs j hjt]) h5)
      _ = _ := by ring
  have hΔ : ∑ j ∈ Finset.Ico p q, (T.s (j + 1) - T.s j) ≤ 4 * Real.log 2 := by
    rw [testsDetSteps_tele T.s hpq.le]; exact htime q hpq.le le_rfl
  have hΔ0 : ∀ j ∈ Finset.Ico p q, 0 < T.s (j + 1) - T.s j := fun j hj => by
    have := (Finset.mem_Ico.1 hj).2; linarith [hs j (by omega)]
  have hsq : Real.sqrt (4 * Real.log 2) * Real.sqrt (64 * SI) =
      Real.sqrt (256 * Real.log 2 * SI) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hL : ∑ j ∈ Finset.Ico p q, Real.sqrt (∑ a, μ a * (X (j + 1) - X j) a ^ 2) ≤
      Real.sqrt (256 * Real.log 2 * SI) := by
    calc _ ≤ ∑ j ∈ Finset.Ico p q, Real.sqrt (T.s (j + 1) - T.s j) * Real.sqrt (64 * I j) :=
          Finset.sum_le_sum fun j hj => by
            rw [← Real.sqrt_mul (hΔ0 j hj).le]
            exact Real.sqrt_le_sqrt ((hinc j hj).trans (le_of_eq (by ring)))
      _ ≤ Real.sqrt (∑ j ∈ Finset.Ico p q, Real.sqrt (T.s (j + 1) - T.s j) ^ 2) *
          Real.sqrt (∑ j ∈ Finset.Ico p q, Real.sqrt (64 * I j) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ j ∈ Finset.Ico p q, (T.s (j + 1) - T.s j)) * Real.sqrt (64 * SI) := by
          congr 1
          · congr 1; exact Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hΔ0 j hj).le
          · congr 1; rw [hSI, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j hj => Real.sq_sqrt (by
              have := hI0 j hj; positivity)
      _ ≤ Real.sqrt (4 * Real.log 2) * Real.sqrt (64 * SI) := by gcongr
      _ = _ := hsq
  have hnode : ∀ i, p ≤ i → i ≤ q → ∑ a, μ a * (X i - U) a ^ 2 ≤ D := by
    intro i h1 h2
    rcases h1.eq_or_lt with rfl | hlt
    · have : X p = z p (T.s p) := by rw [hX]; simp
      rw [this]
      exact hD p (Finset.mem_Ico.2 ⟨le_rfl, hpq⟩) _ ⟨le_rfl, (hs p (by omega)).le⟩
    · have hi : i - 1 ∈ Finset.Ico p q := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have := hX1 (i - 1) hi
      rw [show i - 1 + 1 = i by omega] at this
      rw [this]
      have h3 := hs (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h3
      exact hD (i - 1) hi _ ⟨h3.le, by rw [show i - 1 + 1 = i by omega]⟩
  have hΛ0 : Real.sqrt D ≤ Λ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨hX1, fun i h1 h2 => (Real.sqrt_le_sqrt (hnode i h1 h2)).trans hΛ0,
    hL.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)), ?_⟩
  -- the block norms
  set R : ι → ℝ := fun i => Real.sqrt (∑ a ∈ Qs i, μ a * (X q - U) a ^ 2) with hR
  set V : ι → ℕ → ℝ := fun i j => Real.sqrt (∑ a ∈ Qs i, μ a * (X (j + 1) - X j) a ^ 2) with hV
  have hR2 : ∑ i, R i ^ 2 ≤ D := by
    have : ∑ i, R i ^ 2 = ∑ a, μ a * (X q - U) a ^ 2 := by
      rw [← hQs]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun a _ =>
        mul_nonneg (hμ0 a) (sq_nonneg _))
    rw [this]; exact hnode q hpq.le le_rfl
  have hV2 : ∀ i, (∑ j ∈ Finset.Ico p q, V i j) ^ 2 ≤
      4 * Real.log 2 * ∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j) := by
    intro i
    have e : ∑ j ∈ Finset.Ico p q, V i j = ∑ j ∈ Finset.Ico p q,
        Real.sqrt (T.s (j + 1) - T.s j) * (V i j / Real.sqrt (T.s (j + 1) - T.s j)) :=
      Finset.sum_congr rfl fun j hj => by
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 (hΔ0 j hj)).ne']
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico p q)
      (fun j => Real.sqrt (T.s (j + 1) - T.s j)) (fun j => V i j / Real.sqrt (T.s (j + 1) - T.s j))
    have e1 : ∑ j ∈ Finset.Ico p q, Real.sqrt (T.s (j + 1) - T.s j) ^ 2 =
        ∑ j ∈ Finset.Ico p q, (T.s (j + 1) - T.s j) :=
      Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hΔ0 j hj).le
    have e2 : ∑ j ∈ Finset.Ico p q, (V i j / Real.sqrt (T.s (j + 1) - T.s j)) ^ 2 =
        ∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j) :=
      Finset.sum_congr rfl fun j hj => by rw [div_pow, Real.sq_sqrt (hΔ0 j hj).le]
    rw [e1, e2, ← e] at h
    have hV0 : 0 ≤ ∑ j ∈ Finset.Ico p q, V i j := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hW0 : 0 ≤ ∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j) :=
      Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (hΔ0 j hj).le
    have hT0 : 0 ≤ ∑ j ∈ Finset.Ico p q, (T.s (j + 1) - T.s j) :=
      Finset.sum_nonneg fun j hj => (hΔ0 j hj).le
    calc (∑ j ∈ Finset.Ico p q, V i j) ^ 2
        ≤ (Real.sqrt (∑ j ∈ Finset.Ico p q, (T.s (j + 1) - T.s j)) *
            Real.sqrt (∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j))) ^ 2 :=
          pow_le_pow_left₀ hV0 h 2
      _ = (∑ j ∈ Finset.Ico p q, (T.s (j + 1) - T.s j)) *
            ∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j) := by
          rw [mul_pow, Real.sq_sqrt hT0, Real.sq_sqrt hW0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hΔ hW0
  have hVV : ∑ i, ∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j) ≤ 64 * SI := by
    rw [Finset.sum_comm, hSI, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have e : ∑ i, V i j ^ 2 / (T.s (j + 1) - T.s j) =
        (∑ a, μ a * (X (j + 1) - X j) a ^ 2) / (T.s (j + 1) - T.s j) := by
      rw [← Finset.sum_div, ← hQs]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun a _ =>
        mul_nonneg (hμ0 a) (sq_nonneg _))
    rw [e, div_le_iff₀ (hΔ0 j hj)]
    have := hinc j hj
    linarith
  have hsum : ∑ i, (R i + ∑ j ∈ Finset.Ico p q, V i j) ^ 2 ≤ 2 * D + 512 * Real.log 2 * SI := by
    calc _ ≤ ∑ i, (2 * R i ^ 2 + 2 * (4 * Real.log 2 *
          ∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j))) :=
          Finset.sum_le_sum fun i _ => by
            nlinarith [sq_nonneg (R i - ∑ j ∈ Finset.Ico p q, V i j), hV2 i]
      _ = 2 * (∑ i, R i ^ 2) + 8 * Real.log 2 *
          ∑ i, ∑ j ∈ Finset.Ico p q, V i j ^ 2 / (T.s (j + 1) - T.s j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 * D + 8 * Real.log 2 * (64 * SI) := by
          have : 0 ≤ 8 * Real.log 2 := by positivity
          gcongr
      _ = _ := by ring
  have hΛ2 : D + 256 * Real.log 2 * SI ≤ Λ ^ 2 := by
    rw [hΛ, add_sq, Real.sq_sqrt hD0, Real.sq_sqrt (by positivity)]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg D))
      (Real.sqrt_nonneg (256 * Real.log 2 * SI))
    linarith
  calc _ = ∑ i, (R i + ∑ j ∈ Finset.Ico p q, V i j) ^ 2 := rfl
    _ ≤ 2 * D + 512 * Real.log 2 * SI := hsum
    _ ≤ 2 * Λ ^ 2 := by linarith


/-- One piece `[p, q]` of the martingale term (§6.2.4): with the matrix test at rate `Z`, the
vector tests `ω, ω'` on a partition and the residual bounds `D_w, D_z` on the steps,
`|∑_{p ≤ j < q} w_j(s_{j+1})ᵀM_jz_j(s_{j+1})| ≤ 3ZΛ_wΛ_z + ∑_iω_iB_{w,i} + ∑_iω'_iB_{z,i} +
|Uᵀ𝒩(q)U'|` with `∑_iB_i² ≤ 2Λ²`, `Λ` as in `testsDetSteps_pieceX`. -/
theorem testsDetSteps_pieceJ (T : Track l) (hcons : T.Consistent) {t : ℕ} {η : ℝ}
    (hM : ∀ j ≤ t, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η t)
    (hη : η ≤ 1 / 4) (hs : ∀ j < t, T.s j < T.s (j + 1)) (w z : ℕ → ℝ → Site l → ℝ)
    (hw : T.Admissible t w) (hz : T.Admissible t z) (M : ℕ → Matrix (Site l) (Site l) ℝ)
    {p q : ℕ} (hpq : p < q) (hqt : q ≤ t) (hnr : ∀ i ∈ T.ret, ¬ (p < i ∧ i < q))
    (htime : ∀ i, p ≤ i → i ≤ q → T.s i - T.s p ≤ 4 * Real.log 2) (U U' : Site l → ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z)
    (hsym : ∀ k, p ≤ k → k ≤ q → (testPrim M p k)ᵀ = testPrim M p k)
    (hMT : ∀ k, p ≤ k → k ≤ q → ∀ f h : Site l → ℝ, |f ⬝ᵥ (testPrim M p k *ᵥ h)| ≤
      Z * Real.sqrt (∑ a, (T.dat p).c a * f a ^ 2) * Real.sqrt (∑ a, (T.dat p).c a * h a ^ 2))
    {ι : Type*} [Fintype ι] (Qs : ι → Finset (Site l))
    (hQs : ∀ g : Site l → ℝ, ∑ i, ∑ a ∈ Qs i, g a = ∑ a, g a) (ω ω' : ι → ℝ)
    (hV : ∀ k, p ≤ k → k ≤ q → ∀ f : Site l → ℝ, |f ⬝ᵥ (testPrim M p k *ᵥ U')| ≤
      ∑ i, ω i * Real.sqrt (∑ a ∈ Qs i, (T.dat p).c a * f a ^ 2))
    (hV' : ∀ k, p ≤ k → k ≤ q → ∀ f : Site l → ℝ, |f ⬝ᵥ (testPrim M p k *ᵥ U)| ≤
      ∑ i, ω' i * Real.sqrt (∑ a ∈ Qs i, (T.dat p).c a * f a ^ 2))
    (Dw Dz : ℝ)
    (hDw : ∀ j ∈ Finset.Ico p q, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
      ∑ a, (T.dat p).c a * (w j u a - U a) ^ 2 ≤ Dw)
    (hDz : ∀ j ∈ Finset.Ico p q, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
      ∑ a, (T.dat p).c a * (z j u a - U' a) ^ 2 ≤ Dz) :
    ∃ Bw Bz : ι → ℝ,
      (∑ i, Bw i ^ 2 ≤ 2 * (Real.sqrt Dw + Real.sqrt (256 * Real.log 2 *
        ∑ j ∈ Finset.Ico p q, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (w j) u))) ^ 2) ∧
      (∑ i, Bz i ^ 2 ≤ 2 * (Real.sqrt Dz + Real.sqrt (256 * Real.log 2 *
        ∑ j ∈ Finset.Ico p q, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u))) ^ 2) ∧
      |∑ j ∈ Finset.Ico p q, w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))| ≤
        3 * Z * (Real.sqrt Dw + Real.sqrt (256 * Real.log 2 *
          ∑ j ∈ Finset.Ico p q, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (w j) u))) *
        (Real.sqrt Dz + Real.sqrt (256 * Real.log 2 *
          ∑ j ∈ Finset.Ico p q, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u))) +
        (∑ i, ω i * Bw i) + (∑ i, ω' i * Bz i) + |U ⬝ᵥ (testPrim M p q *ᵥ U')| := by
  set X : ℕ → Site l → ℝ := fun i => if i = p then w p (T.s p) else w (i - 1) (T.s i) with hX
  set Y : ℕ → Site l → ℝ := fun i => if i = p then z p (T.s p) else z (i - 1) (T.s i) with hY
  obtain ⟨hX1, hXΛ, hXL, hXB⟩ := testsDetSteps_pieceX T hcons hM hmd hη hs w hw hpq hqt hnr
    htime U Dw hDw Qs hQs X hX
  obtain ⟨hY1, hYΛ, hYL, hYB⟩ := testsDetSteps_pieceX T hcons hM hmd hη hs z hz hpq hqt hnr
    htime U' Dz hDz Qs hQs Y hY
  have hN0 : testPrim M p p = 0 := by simp [testPrim]
  have hpiece := testsDetSteps_piece (T.dat p).c (testPrim M p) X Y U U' p q hpq.le hN0 hsym Z
    hZ hMT Qs ω ω' hV hV' _ _ hXΛ hYΛ hXL hYL
  refine ⟨_, _, hXB, hYB, ?_⟩
  have e : ∑ j ∈ Finset.Ico p q, X (j + 1) ⬝ᵥ ((testPrim M p (j + 1) - testPrim M p j) *ᵥ
      Y (j + 1)) = ∑ j ∈ Finset.Ico p q, w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hX1 j hj, hY1 j hj]
    congr 2
    simp only [testPrim]
    rw [Finset.sum_Ico_succ_top (Finset.mem_Ico.1 hj).1]
    abel
  rw [e] at hpiece
  exact hpiece

end TrackPiece

/-! ### One step: drift, error and quadratic drift -/

section Step

variable {l : ℕ} [NeZero l]

/-- `dist(a, b) ≤ L`. -/
theorem testsDetSteps_dist_le (a b : Site l) : (torusDist a b : ℝ) ≤ l := by
  have h : ∀ x y : ZMod l, cyclicDist x y ≤ l := fun x y =>
    (min_le_left _ _).trans (ZMod.val_lt (x - y)).le
  exact_mod_cast max_le (h _ _) (h _ _)

/-- `(1 + ρ_ab)³ ≤ 8N_g⁴` for `ℓ ≥ 2` and `L² ≤ N_g`. -/
theorem testsDetSteps_rho_cube {ℓ Ng : ℝ} (hℓ : 2 ≤ ℓ) (hNg : (l : ℝ) ^ 2 ≤ Ng) (a b : Site l) :
    (1 + SpatialData.rho ℓ a b) ^ 3 ≤ 8 * Ng ^ 4 := by
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hρ : SpatialData.rho ℓ a b ≤ l := by
    unfold SpatialData.rho
    rw [div_le_iff₀ (by linarith)]
    nlinarith [testsDetSteps_dist_le a b]
  have h0 := testsDetSteps_rho_nonneg (by linarith : (0 : ℝ) ≤ ℓ) a b
  have h1 : (1 + SpatialData.rho ℓ a b) ^ 3 ≤ (2 * (l : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h2 : (l : ℝ) ^ 3 ≤ ((l : ℝ) ^ 2) ^ 4 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hl (by norm_num)
  have h3 : ((l : ℝ) ^ 2) ^ 4 ≤ Ng ^ 4 := pow_le_pow_left₀ (by positivity) hNg 4
  nlinarith

/-- The oscillation of `x = r + U` (§6.2.4): `|x_a − x_{a₀}| ≤ 2N_g⁴‖r‖_c + 8N_g⁴(∑α²)^{1/2}`
for masses `c ≥ N_g^{−8}`, `L² ≤ N_g`, `ℓ ≥ 2` and `|U_a − U_b| ≤ α_{I(b)}(1 + ρ_ab)³`. -/
theorem testsDetSteps_osc (c : Site l → ℝ) {ℓ Ng : ℝ} (hℓ : 2 ≤ ℓ) (hNg : (l : ℝ) ^ 2 ≤ Ng)
    (hc : ∀ a, Ng ^ (-8 : ℝ) ≤ c a) (G : CellGrid l) (α : Fin G.k₁ × Fin G.k₂ → ℝ)
    (hα0 : ∀ I, 0 ≤ α I) (U r : Site l → ℝ)
    (hα : ∀ a b, |U a - U b| ≤ α (G.cell b) * (1 + SpatialData.rho ℓ a b) ^ 3) (a a₀ : Site l) :
    |(r + U) a - (r + U) a₀| ≤
      2 * Ng ^ 4 * Real.sqrt (∑ a, c a * r a ^ 2) + 8 * Ng ^ 4 * Real.sqrt (∑ I, α I ^ 2) := by
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hNg1 : 1 ≤ Ng := by nlinarith
  have hNg0 : 0 < Ng := by linarith
  have hc' : ∀ b, 1 ≤ Ng ^ 8 * c b := fun b => by
    have h := hc b
    have e : Ng ^ (-8 : ℝ) = 1 / Ng ^ 8 := by
      rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNg0.le,
        Real.rpow_natCast, one_div]
    rw [e, div_le_iff₀ (by positivity)] at h
    linarith
  have hcpos : ∀ b, 0 ≤ c b := fun b => by
    have := hc' b; by_contra h; rw [not_le] at h; nlinarith [pow_pos hNg0 8]
  have hS0 : 0 ≤ ∑ b, c b * r b ^ 2 := Finset.sum_nonneg fun b _ =>
    mul_nonneg (hcpos b) (sq_nonneg _)
  have hr : ∀ b, |r b| ≤ Ng ^ 4 * Real.sqrt (∑ b, c b * r b ^ 2) := fun b => by
    have h1 : c b * r b ^ 2 ≤ ∑ b, c b * r b ^ 2 :=
      Finset.single_le_sum (f := fun b => c b * r b ^ 2)
        (fun b _ => mul_nonneg (hcpos b) (sq_nonneg _)) (Finset.mem_univ b)
    have h2 : r b ^ 2 ≤ (Ng ^ 4 * Real.sqrt (∑ b, c b * r b ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS0, ← pow_mul]
      have h4 : r b ^ 2 ≤ Ng ^ 8 * (c b * r b ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right (hc' b) (sq_nonneg (r b))]
      have h5 : Ng ^ 8 * (c b * r b ^ 2) ≤ Ng ^ 8 * ∑ b, c b * r b ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      norm_num
      linarith
    have h3 : 0 ≤ Ng ^ 4 * Real.sqrt (∑ b, c b * r b ^ 2) := by positivity
    calc |r b| = Real.sqrt (r b ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((Ng ^ 4 * Real.sqrt (∑ b, c b * r b ^ 2)) ^ 2) := Real.sqrt_le_sqrt h2
      _ = _ := Real.sqrt_sq h3
  have hαI : α (G.cell a₀) ≤ Real.sqrt (∑ I, α I ^ 2) := by
    rw [← Real.sqrt_sq (hα0 _)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun I => α I ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  have hU := hα a a₀
  have hρ := testsDetSteps_rho_cube hℓ hNg a a₀
  have hρ0 := testsDetSteps_rho_nonneg (show (0 : ℝ) ≤ ℓ by linarith) a a₀
  have h3 : α (G.cell a₀) * (1 + SpatialData.rho ℓ a a₀) ^ 3 ≤
      Real.sqrt (∑ I, α I ^ 2) * (8 * Ng ^ 4) :=
    mul_le_mul hαI hρ (pow_nonneg (by linarith) 3) (Real.sqrt_nonneg _)
  have e : (r + U) a - (r + U) a₀ = r a - r a₀ + (U a - U a₀) := by
    simp only [Pi.add_apply]; ring
  rw [e]
  have := abs_add_le (r a - r a₀) (U a - U a₀)
  have := abs_sub (r a) (r a₀)
  have := hr a
  have := hr a₀
  linarith


/-- `‖𝓛f‖_{1/c} ≤ 2‖f‖_c`. -/
theorem testsDetSteps_nL_le (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    Real.sqrt (∑ a, 1 / d.c a * (d.Lap *ᵥ f) a ^ 2) ≤ 2 * Real.sqrt (∑ a, d.c a * f a ^ 2) := by
  have h := Real.sqrt_le_sqrt (testsDetSteps_lap_norm d hd f)
  rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

/-- `‖𝓛(f + g)‖_{1/c} ≤ ‖𝓛f‖_{1/c} + ‖𝓛g‖_{1/c}`. -/
theorem testsDetSteps_nL_add (d : SpatialData l) (hd : d.IsMarkov) (f g : Site l → ℝ) :
    Real.sqrt (∑ a, 1 / d.c a * (d.Lap *ᵥ (f + g)) a ^ 2) ≤
      Real.sqrt (∑ a, 1 / d.c a * (d.Lap *ᵥ f) a ^ 2) +
        Real.sqrt (∑ a, 1 / d.c a * (d.Lap *ᵥ g) a ^ 2) := by
  rw [mulVec_add]
  exact testsDetSteps_wnorm_add _ _ _ _ fun a => (one_div_pos.2 (hd.1 a)).le

/-- On one step `[a, b]`: `‖z(u) − z(v)‖²_c ≤ (b − a)∫_a^b‖ż‖²_c` for `a ≤ v ≤ u ≤ b`. -/
theorem testsDetSteps_move_norm (d : SpatialData l) (hd : d.IsMarkov) {a b : ℝ} (hab : a < b)
    (W : ℝ → Site l → ℝ) (hW : ContDiffOn ℝ 1 W (Set.Icc a b)) {u v : ℝ} (hv : a ≤ v)
    (hvu : v ≤ u) (hu : u ≤ b) :
    ∑ s, d.c s * (W u s - W v s) ^ 2 ≤ (b - a) * ∫ t in a..b, d.sqNorm (deriv W t) := by
  have e : ∫ t in a..b, d.sqNorm (deriv W t) =
      ∑ s, d.c s * ∫ t in a..b, deriv W t s ^ 2 := by
    simp only [SpatialData.sqNorm]
    exact testsDetSteps_int_sum _ _ hab hW
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := testsDetSteps_move W hab hW hv hvu hu s
  have hc := (hd.1 s).le
  calc d.c s * (W u s - W v s) ^ 2 ≤ d.c s * ((b - a) * ∫ t in a..b, deriv W t s ^ 2) :=
        mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

/-- The quadratic drift on one step (§6.2.4):
`|∫_a^b wᵀ𝓛Γ⁻¹𝓛z − (b − a)w(b)ᵀ𝓛Γ⁻¹𝓛z(b)| ≤ (b − a)(2(ΔI_w)^{1/2}(N_y + 2(ΔI_z)^{1/2}) +
2N_x(ΔI_z)^{1/2})` with `‖𝓛w(b)‖_{1/c} ≤ N_x`, `‖𝓛z(b)‖_{1/c} ≤ N_y`. -/
theorem testsDetSteps_mesh (d : SpatialData l) (hd : d.IsMarkov) {a b : ℝ} (hab : a < b)
    (W Zf : ℝ → Site l → ℝ) (hW : ContDiffOn ℝ 1 W (Set.Icc a b))
    (hZ : ContDiffOn ℝ 1 Zf (Set.Icc a b)) {Nx Ny : ℝ}
    (hNx : Real.sqrt (∑ s, 1 / d.c s * (d.Lap *ᵥ W b) s ^ 2) ≤ Nx)
    (hNy : Real.sqrt (∑ s, 1 / d.c s * (d.Lap *ᵥ Zf b) s ^ 2) ≤ Ny) :
    |(∫ u in a..b, W u ⬝ᵥ ((d.Lap * d.Ginv * d.Lap) *ᵥ Zf u)) -
        (b - a) * (W b ⬝ᵥ ((d.Lap * d.Ginv * d.Lap) *ᵥ Zf b))| ≤
      (b - a) * (2 * Real.sqrt ((b - a) * ∫ t in a..b, d.sqNorm (deriv W t)) *
        (Ny + 2 * Real.sqrt ((b - a) * ∫ t in a..b, d.sqNorm (deriv Zf t))) +
        2 * Nx * Real.sqrt ((b - a) * ∫ t in a..b, d.sqNorm (deriv Zf t))) := by
  set B := d.Lap * d.Ginv * d.Lap with hB
  set Iw := (b - a) * ∫ t in a..b, d.sqNorm (deriv W t) with hIw
  set Iz := (b - a) * ∫ t in a..b, d.sqNorm (deriv Zf t) with hIz
  -- continuity and integrability
  have hWc := continuousOn_iff_continuous_restrict.1 hW.continuousOn
  have hZc := continuousOn_iff_continuous_restrict.1 hZ.continuousOn
  have hgc : ContinuousOn (fun u => W u ⬝ᵥ (B *ᵥ Zf u)) (Set.Icc a b) :=
    continuousOn_iff_continuous_restrict.2 (hWc.dotProduct (continuous_const.matrix_mulVec hZc))
  have hint : IntervalIntegrable (fun u => W u ⬝ᵥ (B *ᵥ Zf u)) volume a b :=
    hgc.intervalIntegrable_of_Icc hab.le
  have e : (∫ u in a..b, W u ⬝ᵥ (B *ᵥ Zf u)) - (b - a) * (W b ⬝ᵥ (B *ᵥ Zf b)) =
      ∫ u in a..b, (W u ⬝ᵥ (B *ᵥ Zf u) - W b ⬝ᵥ (B *ᵥ Zf b)) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [e]
  have hK : ∀ u ∈ Set.uIoc a b, ‖W u ⬝ᵥ (B *ᵥ Zf u) - W b ⬝ᵥ (B *ᵥ Zf b)‖ ≤
      2 * Real.sqrt Iw * (Ny + 2 * Real.sqrt Iz) + 2 * Nx * Real.sqrt Iz := by
    intro u hu
    rw [Set.uIoc_of_le hab.le] at hu
    have hu' : a ≤ u ∧ u ≤ b := ⟨hu.1.le, hu.2⟩
    have hmw := testsDetSteps_move_norm d hd hab W hW hu'.1 hu'.2 le_rfl
    have hmz := testsDetSteps_move_norm d hd hab Zf hZ hu'.1 hu'.2 le_rfl
    have hdw : Real.sqrt (∑ s, 1 / d.c s * (d.Lap *ᵥ (W u - W b)) s ^ 2) ≤ 2 * Real.sqrt Iw := by
      refine (testsDetSteps_nL_le d hd _).trans ?_
      gcongr
      refine le_of_eq_of_le ?_ hmw
      exact Finset.sum_congr rfl fun s _ => by simp only [Pi.sub_apply]; ring
    have hdz : Real.sqrt (∑ s, 1 / d.c s * (d.Lap *ᵥ (Zf u - Zf b)) s ^ 2) ≤
        2 * Real.sqrt Iz := by
      refine (testsDetSteps_nL_le d hd _).trans ?_
      gcongr
      refine le_of_eq_of_le ?_ hmz
      exact Finset.sum_congr rfl fun s _ => by simp only [Pi.sub_apply]; ring
    have hzu : Real.sqrt (∑ s, 1 / d.c s * (d.Lap *ᵥ Zf u) s ^ 2) ≤ Ny + 2 * Real.sqrt Iz := by
      have := testsDetSteps_nL_add d hd (Zf b) (Zf u - Zf b)
      rw [add_sub_cancel] at this
      linarith
    have e2 : W u ⬝ᵥ (B *ᵥ Zf u) - W b ⬝ᵥ (B *ᵥ Zf b) =
        (W u - W b) ⬝ᵥ (B *ᵥ Zf u) + W b ⬝ᵥ (B *ᵥ (Zf u - Zf b)) := by
      simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
    rw [Real.norm_eq_abs, e2]
    have h1 := testsDetSteps_B_le d hd (W u - W b) (Zf u)
    have h2 := testsDetSteps_B_le d hd (W b) (Zf u - Zf b)
    have hn1 := Real.sqrt_nonneg (∑ s, 1 / d.c s * (d.Lap *ᵥ (W u - W b)) s ^ 2)
    have hn2 := Real.sqrt_nonneg (∑ s, 1 / d.c s * (d.Lap *ᵥ Zf u) s ^ 2)
    have hn3 := Real.sqrt_nonneg (∑ s, 1 / d.c s * (d.Lap *ᵥ W b) s ^ 2)
    have hn4 := Real.sqrt_nonneg (∑ s, 1 / d.c s * (d.Lap *ᵥ (Zf u - Zf b)) s ^ 2)
    have k1 := mul_le_mul hdw hzu hn2 (by positivity)
    have k2 := mul_le_mul hNx hdz hn4 (hn3.trans hNx)
    calc |(W u - W b) ⬝ᵥ (B *ᵥ Zf u) + W b ⬝ᵥ (B *ᵥ (Zf u - Zf b))|
        ≤ |(W u - W b) ⬝ᵥ (B *ᵥ Zf u)| + |W b ⬝ᵥ (B *ᵥ (Zf u - Zf b))| := abs_add_le _ _
      _ ≤ _ := by linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const hK
  rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < b - a)] at this
  linarith

end Step

/-! ### The pieces of a schedule -/

section Schedule

variable {l : ℕ} [NeZero l]

/-- The pieces partition the steps: `∑_{j<t} f_j = ∑_{J<N_e}∑_{j ∈ [u_J ∧ t, u_{J+1} ∧ t)} f_j`
for `u_0 = 0`, `u` monotone and `t ≤ u_{N_e}`. -/
theorem testsDetSteps_partition (u : ℕ → ℕ) (Ne t : ℕ) (hu0 : u 0 = 0) (hu : Monotone u)
    (ht : t ≤ u Ne) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range t, f j =
      ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), f j := by
  have key : ∀ N, ∑ J ∈ Finset.range N, ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), f j =
      ∑ j ∈ Finset.Ico 0 (min (u N) t), f j := by
    intro N
    induction N with
    | zero => simp [hu0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _ (Nat.zero_le _)
        (min_le_min_right t (hu (Nat.le_succ N)))]
  rw [key Ne, min_eq_right ht, Finset.range_eq_Ico]

/-- At most `3N_mul` pieces have their epoch within one of a given `e`. -/
theorem testsDetSteps_count (Ne Nmul : ℕ) (ep : ℕ → ℕ)
    (hN : ∀ e : ℕ, ((Finset.range Ne).filter (fun J => ep J = e)).card ≤ Nmul) (e : ℕ)
    (S : Finset ℕ) (hS : S ⊆ Finset.range Ne) (hSe : ∀ J ∈ S, e ≤ ep J + 1 ∧ ep J ≤ e + 1) :
    S.card ≤ 3 * Nmul := by
  classical
  set A := (Finset.range Ne).filter (fun J => ep J = e - 1) with hA
  set B := (Finset.range Ne).filter (fun J => ep J = e) with hB
  set C := (Finset.range Ne).filter (fun J => ep J = e + 1) with hC
  have hsub : S ⊆ A ∪ B ∪ C := fun J hJ => by
    have h1 := Finset.mem_range.1 (hS hJ)
    have h2 := hSe J hJ
    simp only [hA, hB, hC, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  have h4 : A.card ≤ Nmul := hN (e - 1)
  have h5 : B.card ≤ Nmul := hN e
  have h6 : C.card ≤ Nmul := hN (e + 1)
  omega

/-- Sums over the pieces of the track pieces met: `∑_J∑_{p ∈ P_J} H_p ≤ 3N_mul∑_p H_p` when each
`p` lies in `P_J` for at most `3N_mul` pieces `J`. -/
theorem testsDetSteps_sumImage (Ne Nmul : ℕ) (P : ℕ → Finset ℕ) (PS : Finset ℕ)
    (hP : ∀ J ∈ Finset.range Ne, P J ⊆ PS) (H : ℕ → ℝ) (hH : ∀ p ∈ PS, 0 ≤ H p)
    (hc : ∀ p ∈ PS, ((Finset.range Ne).filter (fun J => p ∈ P J)).card ≤ 3 * Nmul) :
    ∑ J ∈ Finset.range Ne, ∑ p ∈ P J, H p ≤ 3 * Nmul * ∑ p ∈ PS, H p := by
  classical
  have e1 : ∀ J ∈ Finset.range Ne, ∑ p ∈ P J, H p = ∑ p ∈ PS, if p ∈ P J then H p else 0 :=
    fun J hJ => by
      rw [← Finset.sum_filter]
      congr 1
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hP J hJ h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h := hc p hp
  have : (((Finset.range Ne).filter (fun J => p ∈ P J)).card : ℝ) ≤ 3 * Nmul := by
    exact_mod_cast h
  nlinarith [hH p hp]


/-- A piece `J` with `u_J < t` of a schedule up to `k ≥ t`: no return strictly inside, time
length at most `4 log 2`, and every epoch within one of `ep_J`. -/
theorem testsDetSteps_sched (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ} {k t nd Ne : ℕ}
    {u ep : ℕ → ℕ} (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (hs : ∀ j < t, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t)
    (hn1 : ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ nd) (hn2 : (l : ℝ) / 2 ^ nd < 2 * ellAt m (T.s 0))
    (hPS : PieceSched T m nd u ep Ne k) (htk : t ≤ k) {J : ℕ} (hJ : J < Ne) :
    (∀ i ∈ T.ret, ¬ (u J < i ∧ i < min (u (J + 1)) t)) ∧
    (∀ i, u J ≤ i → i ≤ min (u (J + 1)) t → T.s i - T.s (u J) ≤ 4 * Real.log 2 ∧
      T.s (u J) ≤ T.s i ∧ T.epoch i ≤ ep J + 1 ∧ ep J ≤ T.epoch i + 1) := by
  obtain ⟨-, -, hmon, -, -, hwin, hret⟩ := hPS
  refine ⟨fun i hi h => ?_, fun i h1 h2 => ?_⟩
  · obtain ⟨J', -, hJ'⟩ := hret i hi (by omega)
    rcases le_or_gt J' J with h3 | h3
    · have := hmon h3; omega
    · have := hmon (show J + 1 ≤ J' by omega); omega
  · have hit : i ≤ t := h2.trans (min_le_right _ _)
    have hiu : i ≤ u (J + 1) := h2.trans (min_le_left _ _)
    obtain ⟨-, -, -, -, hi1, hi2, -, hm⟩ := testsDetSteps_setup T hκ hs hB hn1 hn2 hit
    obtain ⟨w1, w2⟩ := (hwin J hJ).2 i h1 hiu
    obtain ⟨v1, v2⟩ := (hwin J hJ).2 (u J) le_rfl (hmon (Nat.le_succ J))
    have hmono := testsDetSteps_mono T hs
    have hsi : T.s (u J) ≤ T.s i := hmono _ _ h1 hit
    have hr : 0 < (l : ℝ) / 2 ^ nd := by
      have := (NeZero.pos l); positivity
    obtain ⟨c1, c2⟩ := testsDetSteps_ep_close hr hi1 hi2 w1 w2
    refine ⟨testsDetSteps_time_of_ell hm (by linarith), hsi, c1, c2⟩

end Schedule

/-! ### The martingale term on one piece of the schedule -/

section Mart

variable {l : ℕ} [NeZero l]

/-- `∑_Q A_Q²` over the squares `Q` of level `i < n`, and `0` for `i ≥ n`. -/
def testsDetSteps_S (n : ℕ) (u : Site (2 ^ n) → ℝ) (i : ℕ) : ℝ :=
  if i < n then ∑ k : Site (2 ^ (n - i)), interpA n u i k ^ 2 else 0

/-- The piece starts before node `t` whose epoch is within one of `e`. -/
def testsDetSteps_Pset (T : Track l) (t e : ℕ) : Finset ℕ :=
  (T.pieceStarts t).filter (fun p => T.epoch p ≤ e + 1 ∧ e ≤ T.epoch p + 1)

/-- The square distance bound of a path to the epoch-`e` field on a piece of epoch `e`:
`128∑_{p ∈ P}H_p(z)² + 512m₊(S_{e−1} + S_e)` with the details `S` of the coarse values. -/
def testsDetSteps_D (T : Track l) (t nd : ℕ) (mhi : ℝ) (e : ℕ) (z : ℕ → ℝ → Site l → ℝ) : ℝ :=
  128 * (∑ p ∈ testsDetSteps_Pset T t e, T.pieceHsq t nd p z) +
    512 * mhi * (testsDetSteps_S nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) (e - 1) +
      testsDetSteps_S nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) e)

/-- The energy `∫_{s_j}^{s_{j+1}}‖ż_j‖²_{c_j}` of a path on step `j`. -/
def testsDetSteps_I (T : Track l) (j : ℕ) (z : ℕ → ℝ → Site l → ℝ) : ℝ :=
  ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u)

/-- `S ≥ 0`. -/
theorem testsDetSteps_S_nonneg (n : ℕ) (u : Site (2 ^ n) → ℝ) (i : ℕ) :
    0 ≤ testsDetSteps_S n u i := by
  unfold testsDetSteps_S
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- `H_p(z)² ≥ 0` for nonnegative masses at `p`. -/
theorem testsDetSteps_hsq_nonneg (T : Track l) {k n p : ℕ} (z : ℕ → ℝ → Site l → ℝ)
    (hc : ∀ a, 0 ≤ (T.dat p).c a) : 0 ≤ T.pieceHsq k n p z :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)

/-- `D ≥ 0`. -/
theorem testsDetSteps_D_nonneg (T : Track l) {t nd : ℕ} {mhi : ℝ} (hmhi : 0 ≤ mhi) (e : ℕ)
    (z : ℕ → ℝ → Site l → ℝ) (hc : ∀ j < t, ∀ a, 0 ≤ (T.dat j).c a) :
    0 ≤ testsDetSteps_D T t nd mhi e z := by
  unfold testsDetSteps_D
  have h1 : 0 ≤ ∑ p ∈ testsDetSteps_Pset T t e, T.pieceHsq t nd p z :=
    Finset.sum_nonneg fun p hp => testsDetSteps_hsq_nonneg T z (hc p (by
      have := (Finset.mem_filter.1 hp).1
      exact ((testsDetSteps_mem_starts T).1 this).1))
  have := testsDetSteps_S_nonneg nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) (e - 1)
  have := testsDetSteps_S_nonneg nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) e
  positivity

/-- The distance of a path to the epoch field of a piece `J` of the schedule (§6.2.4): for every
step `j` of `[u_J, u_{J+1} ∧ t)` and `u ∈ [s_j, s_{j+1}]`,
`‖z_j(u) − u_{ep_J}↑‖²_{c_{u_J}} ≤ D_J(z)`. -/
theorem testsDetSteps_Dbound (T : Track l) (hcons : T.Consistent)
    {m κm κp mlo mhi bin Bin J0 J60 η : ℝ} {k t nd Ne : ℕ} {u ep : ℕ → ℕ}
    (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (hs : ∀ j < t, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t) (hmd : T.MassDrift η t) (hη : η ≤ 1 / 4)
    (hn1 : ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ nd) (hn2 : (l : ℝ) / 2 ^ nd < 2 * ellAt m (T.s 0))
    (hPS : PieceSched T m nd u ep Ne k) (htk : t ≤ k) {J : ℕ} (hJ : J < Ne) (hut : u J < t)
    (hmhi : 0 ≤ mhi) (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible t z) {j : ℕ}
    (hj : j ∈ Finset.Ico (u J) (min (u (J + 1)) t)) {x : ℝ}
    (hx : x ∈ Set.Icc (T.s j) (T.s (j + 1))) :
    ∑ a, (T.dat (u J)).c a * (z j x a - T.epochField nd (ep J) (z 0 (T.s 0)) a) ^ 2 ≤
      testsDetSteps_D T t nd mhi (ep J) z := by
  obtain ⟨hnr, hsch⟩ := testsDetSteps_sched T hκ hs hB hn1 hn2 hPS htk hJ
  have hj1 := (Finset.mem_Ico.1 hj).1
  have hj2 := (Finset.mem_Ico.1 hj).2
  have hjt : j < t := lt_of_lt_of_le hj2 (min_le_right _ _)
  have hMk := hB.1
  have hmass := hB.2.1
  have hc : ∀ i ≤ t, ∀ a, 0 ≤ (T.dat i).c a := fun i hi a => ((hMk i hi).1.1 a).le
  set p := u J with hp
  set p' := actionEpoch_start T t j with hp'
  obtain ⟨hp'S, hp'j, hjP⟩ := testsDetSteps_start_spec T hjt
  obtain ⟨hep', hnr'⟩ := testsDetSteps_piece_epoch T hjP
  obtain ⟨hsj1, hsj2, hej1, hej2⟩ := hsch j hj1 hj2.le
  have hmono := testsDetSteps_mono T hs
  -- the mass at `p` against `p'` and `j`
  have hpp' : ∀ a, (T.dat p).c a ≤ 64 * (T.dat p').c a := fun a => by
    rcases le_or_gt p p' with h | h
    · have h1 : p' ≤ min (u (J + 1)) t := (hp'j.trans hj2.le)
      obtain ⟨hst1, -, -, -⟩ := hsch p' h h1
      exact (testsDetSteps_mass T hcons hMk hmd hη h (by omega)
        (fun i hi hi' => hnr i hi ⟨hi'.1, by omega⟩) (hmono _ _ h (by omega)) hst1 a).2
    · have hs0 : T.s 0 ≤ T.s p' := hmono 0 p' (Nat.zero_le _) (by omega)
      have hs0j : T.s 0 ≤ T.s j := hmono 0 j (Nat.zero_le _) hjt.le
      have e1 := testsDetSteps_epoch_spec T p' hs0
      have e2 := testsDetSteps_epoch_spec T j hs0j
      rw [hep'] at e2
      have hpj : T.s p ≤ T.s j := hmono _ _ hj1 hjt.le
      have hlog := testsDetSteps_log2
      have hm := (testsDetSteps_mass T hcons hMk hmd hη h.le (by omega)
        (fun i hi hi' => hnr' i (by omega) (by omega) hi) (hmono _ _ h.le (by omega))
        (by nlinarith) a).1
      linarith [hc p' (by omega) a]
  have hpj : ∀ a, (T.dat p).c a ≤ 64 * (T.dat j).c a := fun a =>
    (testsDetSteps_mass T hcons hMk hmd hη hj1 hjt.le
      (fun i hi hi' => hnr i hi ⟨hi'.1, lt_of_le_of_lt hi'.2 hj2⟩) hsj2 hsj1 a).2
  -- the two parts
  set F := T.epochField nd (T.epoch j) (z 0 (T.s 0)) with hF
  set F0 := T.epochField nd (ep J) (z 0 (T.s 0)) with hF0
  have hH : ∑ a, (T.dat p').c a * (z j x a - F a) ^ 2 ≤ T.pieceHsq t nd p' z := by
    have := testsDetSteps_hsq_pt (n := nd) T z hz (hc p' (by omega)) hjP hx
    rwa [← hep'] at this
  have hH' : T.pieceHsq t nd p' z ≤ ∑ q ∈ testsDetSteps_Pset T t (ep J), T.pieceHsq t nd q z := by
    refine Finset.single_le_sum (f := fun q => T.pieceHsq t nd q z) (fun q hq =>
      testsDetSteps_hsq_nonneg T z (hc q ((testsDetSteps_mem_starts T).1
        (Finset.mem_filter.1 hq).1).1.le)) ?_
    refine Finset.mem_filter.2 ⟨hp'S, ?_⟩
    rw [← hep']; exact ⟨hej1, hej2⟩
  obtain ⟨-, -, -, hejn, -, -, hcmp, -⟩ := testsDetSteps_setup (n := nd) T hκ hs hB hn1 hn2 hjt.le
  have hepn : ep J ≤ nd := ((hPS.2.2.2.2.2.1) J hJ).1
  have hdet := testsDetSteps_detail2 nd (T.epoch j) (ep J) hej1 hej2 hejn hepn (T.dat j).c
    (hc j hjt.le) mhi hmhi
    (fun I => (hmass j hjt.le _ hcmp I).2.1) (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0)))
  have hdet' : ∑ a, (T.dat j).c a * (F a - F0 a) ^ 2 ≤
      4 * mhi * (testsDetSteps_S nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) (ep J - 1) +
        testsDetSteps_S nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) (ep J)) := hdet
  have key : ∀ a, (T.dat p).c a * (z j x a - F0 a) ^ 2 ≤
      128 * ((T.dat p').c a * (z j x a - F a) ^ 2) +
        128 * ((T.dat j).c a * (F a - F0 a) ^ 2) := fun a => by
    have h1 : (z j x a - F0 a) ^ 2 ≤ 2 * (z j x a - F a) ^ 2 + 2 * (F a - F0 a) ^ 2 := by
      nlinarith [sq_nonneg (z j x a - F a - (F a - F0 a))]
    have hcp := hc p (by omega) a
    have h2 := mul_le_mul_of_nonneg_left h1 hcp
    have h3 := mul_le_mul_of_nonneg_right (hpp' a) (sq_nonneg (z j x a - F a))
    have h4 := mul_le_mul_of_nonneg_right (hpj a) (sq_nonneg (F a - F0 a))
    nlinarith
  calc ∑ a, (T.dat p).c a * (z j x a - F0 a) ^ 2
      ≤ ∑ a, (128 * ((T.dat p').c a * (z j x a - F a) ^ 2) +
          128 * ((T.dat j).c a * (F a - F0 a) ^ 2)) := Finset.sum_le_sum fun a _ => key a
    _ = 128 * (∑ a, (T.dat p').c a * (z j x a - F a) ^ 2) +
          128 * ∑ a, (T.dat j).c a * (F a - F0 a) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by unfold testsDetSteps_D; nlinarith


/-- The scalar test sum of piece `J` (§6.2.4):
`∑_{ep_J ≤ j < nd}∑_Q∑_b 2^{−(j−ep_J)}⟨b⟩^{−9}|Z_ι(J, j, Q, b)|A_Q(a)α_Q(b')`. -/
def testsDetSteps_sc (nd : ℕ) (ep : ℕ → ℕ) (Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ)
    (J : ℕ) (a b : Site (2 ^ nd) → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (ep J) nd, ∑ q : Site (2 ^ (nd - j)),
    ∑ x : Site (2 ^ (nd - j)), (1 / 2 : ℝ) ^ (j - ep J) / interpJap (testsDetSteps_off x) ^ 9 *
      |Zsc J j q (testsDetSteps_off x)| * (interpA nd a j q * interpAlpha nd b j q)

/-- The vector test sum of piece `J` against weights `B` (§6.2.4):
`∑_Q∑_b α_Q(a)|Z_ι(J, Q, b)|⟨b⟩^{−9}B_Q`. -/
def testsDetSteps_ve (nd : ℕ) (ep : ℕ → ℕ) (Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ)
    (J : ℕ) (a : Site (2 ^ nd) → ℝ) (B : Site (2 ^ (nd - ep J)) → ℝ) : ℝ :=
  ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
    interpAlpha nd a (ep J) q * |Zve J q (testsDetSteps_off x)| /
      interpJap (testsDetSteps_off x) ^ 9 * B q

/-- The scalar test sum is nonnegative. -/
theorem testsDetSteps_sc_nonneg (nd : ℕ) (ep : ℕ → ℕ)
    (Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ) (J : ℕ) (a b : Site (2 ^ nd) → ℝ) :
    0 ≤ testsDetSteps_sc nd ep Zsc J a b :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (pow_nonneg (testsDetSteps_jap_pos _).le _)) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (testsDetSteps_alpha_nonneg _ _))

/-- The martingale term on piece `J` of the schedule up to node `t` (§6.2.4): with
`Λ² ≤ 2D_J + 512 log 2∑_j I_j` and `∑B² ≤ 2Λ²` for both paths,
`|∑_j wᵀM_jz| ≤ 3Z_op√vΛ_wΛ_z + C√v(V_J(z; B_w) + V_J(w; B_z) + S_J(w, z) + S_J(z, w))`. -/
theorem testsDetSteps_martJ (T : Track l) (hcons : T.Consistent)
    {m κm κp mlo mhi bin Bin J0 J60 η : ℝ} {k t nd Ne : ℕ} {u ep : ℕ → ℕ} {v Zop : ℝ}
    {Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ}
    {Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ} (M : ℕ → Matrix (Site l) (Site l) ℝ)
    (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (hs : ∀ j < t, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t) (hmd : T.MassDrift η t) (hη : η ≤ 1 / 4)
    (hn1 : ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ nd) (hn2 : (l : ℝ) / 2 ^ nd < 2 * ellAt m (T.s 0))
    (hPS : PieceSched T m nd u ep Ne k) (htk : t ≤ k) (hmhi : 0 ≤ mhi)
    (hTB : TestBounds T M nd u ep Ne v Zop Zsc Zve)
    (hMk : ∀ j < k, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0) {C : ℝ}
    (hosc : testsDetSteps_OscBound C) (hC : 0 ≤ C) (hZop : 0 ≤ Zop)
    (w z : ℕ → ℝ → Site l → ℝ) (hw : T.Admissible t w) (hz : T.Admissible t z) {J : ℕ}
    (hJ : J < Ne) :
    ∃ Λw Λz : ℝ, ∃ Bw Bz : Site (2 ^ (nd - ep J)) → ℝ, 0 ≤ Λw ∧ 0 ≤ Λz ∧
      Λw ^ 2 ≤ 2 * testsDetSteps_D T t nd mhi (ep J) w + 512 * Real.log 2 *
        ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), testsDetSteps_I T j w ∧
      Λz ^ 2 ≤ 2 * testsDetSteps_D T t nd mhi (ep J) z + 512 * Real.log 2 *
        ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), testsDetSteps_I T j z ∧
      ∑ q, Bw q ^ 2 ≤ 2 * Λw ^ 2 ∧ ∑ q, Bz q ^ 2 ≤ 2 * Λz ^ 2 ∧
      |∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t),
          w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))| ≤
        3 * (Zop * Real.sqrt v) * Λw * Λz +
        C * Real.sqrt v * (testsDetSteps_ve nd ep Zve J
            (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) Bw +
          testsDetSteps_ve nd ep Zve J (interpCoarse l nd (T.dat 0).c (w 0 (T.s 0))) Bz +
          testsDetSteps_sc nd ep Zsc J (interpCoarse l nd (T.dat 0).c (w 0 (T.s 0)))
            (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) +
          testsDetSteps_sc nd ep Zsc J (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0)))
            (interpCoarse l nd (T.dat 0).c (w 0 (T.s 0)))) := by
  classical
  set uw := interpCoarse l nd (T.dat 0).c (w 0 (T.s 0)) with huw
  set uz := interpCoarse l nd (T.dat 0).c (z 0 (T.s 0)) with huz
  have hMt := hB.1
  have hc : ∀ j < t, ∀ a, 0 ≤ (T.dat j).c a := fun j hj a => ((hMt j hj.le).1.1 a).le
  have hDw0 := testsDetSteps_D_nonneg (nd := nd) T hmhi (ep J) w hc
  have hDz0 := testsDetSteps_D_nonneg (nd := nd) T hmhi (ep J) z hc
  have hsc1 := testsDetSteps_sc_nonneg nd ep Zsc J uw uz
  have hsc2 := testsDetSteps_sc_nonneg nd ep Zsc J uz uw
  have hlog := testsDetSteps_log2
  by_cases hpq : min (u J) t < min (u (J + 1)) t
  swap
  · rw [Finset.Ico_eq_empty (fun h => hpq h)]
    simp only [Finset.sum_empty]
    refine ⟨0, 0, fun _ => 0, fun _ => 0, le_rfl, le_rfl, by nlinarith, by nlinarith,
      by simp, by simp, ?_⟩
    simp only [testsDetSteps_ve, mul_zero, Finset.sum_const_zero, zero_add, abs_zero]
    nlinarith [mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg v)) (add_nonneg hsc1 hsc2)]
  have hut : u J < t := by
    by_contra h
    rw [min_eq_right (not_lt.1 h)] at hpq
    exact absurd (lt_of_lt_of_le hpq (min_le_right _ _)) (lt_irrefl _)
  rw [min_eq_left hut.le] at hpq ⊢
  set q := min (u (J + 1)) t with hq
  obtain ⟨hnr, hsch⟩ := testsDetSteps_sched T hκ hs hB hn1 hn2 hPS htk hJ
  have hqt : q ≤ t := min_le_right _ _
  have hqu : q ≤ u (J + 1) := min_le_left _ _
  have hqk : q ≤ k := hqt.trans htk
  have hμ : ∀ a, 0 < (T.dat (u J)).c a := (hMt (u J) hut.le).1.1
  have hepn : ep J ≤ nd := ((hPS.2.2.2.2.2.1) J hJ).1
  set Qs : Site (2 ^ (nd - ep J)) → Finset (Site l) := fun q =>
    Finset.univ.filter (fun a => interpSq nd (ep J) (interpSite l nd a) = q) with hQsd
  have hQs : ∀ g : Site l → ℝ, ∑ i, ∑ a ∈ Qs i, g a = ∑ a, g a := fun g =>
    Finset.sum_fiberwise Finset.univ (fun a => interpSq nd (ep J) (interpSite l nd a)) g
  set ω : Site (2 ^ (nd - ep J)) → ℝ := fun q => ∑ x : Site (2 ^ (nd - ep J)),
    C * Real.sqrt v * (interpAlpha nd uz (ep J) q * |Zve J q (testsDetSteps_off x)| /
      interpJap (testsDetSteps_off x) ^ 9) with hω
  set ω' : Site (2 ^ (nd - ep J)) → ℝ := fun q => ∑ x : Site (2 ^ (nd - ep J)),
    C * Real.sqrt v * (interpAlpha nd uw (ep J) q * |Zve J q (testsDetSteps_off x)| /
      interpJap (testsDetSteps_off x) ^ 9) with hω'
  have hV : ∀ k', u J ≤ k' → k' ≤ q → ∀ f : Site l → ℝ,
      |f ⬝ᵥ (testPrim M (u J) k' *ᵥ T.epochField nd (ep J) (z 0 (T.s 0)))| ≤
        ∑ i, ω i * Real.sqrt (∑ a ∈ Qs i, (T.dat (u J)).c a * f a ^ 2) := fun k' h1 h2 f => by
    refine (testsDetSteps_vt T M hTB hMk hosc hC hJ hepn h1 (h2.trans hqu) (h2.trans hqk) hμ
      uz f).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hV' : ∀ k', u J ≤ k' → k' ≤ q → ∀ f : Site l → ℝ,
      |f ⬝ᵥ (testPrim M (u J) k' *ᵥ T.epochField nd (ep J) (w 0 (T.s 0)))| ≤
        ∑ i, ω' i * Real.sqrt (∑ a ∈ Qs i, (T.dat (u J)).c a * f a ^ 2) := fun k' h1 h2 f => by
    refine (testsDetSteps_vt T M hTB hMk hosc hC hJ hepn h1 (h2.trans hqu) (h2.trans hqk) hμ
      uw f).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hsym : ∀ k', u J ≤ k' → k' ≤ q → (testPrim M (u J) k')ᵀ = testPrim M (u J) k' :=
    fun k' _ h2 => (testsDetSteps_prim M hMk (u J) k' (h2.trans hqk)).1
  have hMT : ∀ k', u J ≤ k' → k' ≤ q → ∀ f h : Site l → ℝ,
      |f ⬝ᵥ (testPrim M (u J) k' *ᵥ h)| ≤ Zop * Real.sqrt v *
        Real.sqrt (∑ a, (T.dat (u J)).c a * f a ^ 2) *
          Real.sqrt (∑ a, (T.dat (u J)).c a * h a ^ 2) := fun k' h1 h2 f h =>
    testsDetSteps_mt T M hTB hJ h1 (h2.trans hqu) hμ f h
  have hDw : ∀ j ∈ Finset.Ico (u J) q, ∀ x ∈ Set.Icc (T.s j) (T.s (j + 1)),
      ∑ a, (T.dat (u J)).c a * (w j x a - T.epochField nd (ep J) (w 0 (T.s 0)) a) ^ 2 ≤
        testsDetSteps_D T t nd mhi (ep J) w := fun j hj x hx =>
    testsDetSteps_Dbound T hcons hκ hs hB hmd hη hn1 hn2 hPS htk hJ hut hmhi w hw hj hx
  have hDz : ∀ j ∈ Finset.Ico (u J) q, ∀ x ∈ Set.Icc (T.s j) (T.s (j + 1)),
      ∑ a, (T.dat (u J)).c a * (z j x a - T.epochField nd (ep J) (z 0 (T.s 0)) a) ^ 2 ≤
        testsDetSteps_D T t nd mhi (ep J) z := fun j hj x hx =>
    testsDetSteps_Dbound T hcons hκ hs hB hmd hη hn1 hn2 hPS htk hJ hut hmhi z hz hj hx
  obtain ⟨Bw, Bz, hBw, hBz, hmain⟩ := testsDetSteps_pieceJ T hcons hMt hmd hη hs w z hw hz M
    hpq hqt hnr (fun i h1 h2 => (hsch i h1 h2).1) (T.epochField nd (ep J) (w 0 (T.s 0)))
    (T.epochField nd (ep J) (z 0 (T.s 0))) (Z := Zop * Real.sqrt v) (by positivity) hsym hMT
    Qs hQs ω ω' hV hV' _ _ hDw hDz
  have hIw : 0 ≤ ∑ j ∈ Finset.Ico (u J) q, testsDetSteps_I T j w :=
    Finset.sum_nonneg fun j hj => intervalIntegral.integral_nonneg
      (hs j (by have := (Finset.mem_Ico.1 hj).2; omega)).le fun x _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg (hc j (by
          have := (Finset.mem_Ico.1 hj).2; omega) a) (sq_nonneg _)
  have hIz : 0 ≤ ∑ j ∈ Finset.Ico (u J) q, testsDetSteps_I T j z :=
    Finset.sum_nonneg fun j hj => intervalIntegral.integral_nonneg
      (hs j (by have := (Finset.mem_Ico.1 hj).2; omega)).le fun x _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg (hc j (by
          have := (Finset.mem_Ico.1 hj).2; omega) a) (sq_nonneg _)
  have hsq : ∀ {D I : ℝ}, 0 ≤ D → 0 ≤ I →
      (Real.sqrt D + Real.sqrt (256 * Real.log 2 * I)) ^ 2 ≤
        2 * D + 512 * Real.log 2 * I := fun {D I} hD hI => by
    have h1 := Real.sq_sqrt hD
    have h2 := Real.sq_sqrt (show 0 ≤ 256 * Real.log 2 * I by positivity)
    nlinarith [sq_nonneg (Real.sqrt D - Real.sqrt (256 * Real.log 2 * I))]
  refine ⟨_, _, Bw, Bz, by positivity, by positivity, hsq hDw0 hIw, hsq hDz0 hIz, hBw, hBz,
    hmain.trans ?_⟩
  have hst := testsDetSteps_st T M hTB hMk hosc hC hJ hepn hpq.le hqu hqk uw uz
  have e1 : ∑ i, ω i * Bw i = C * Real.sqrt v * testsDetSteps_ve nd ep Zve J uz Bw := by
    simp only [hω, testsDetSteps_ve, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ i, ω' i * Bz i = C * Real.sqrt v * testsDetSteps_ve nd ep Zve J uw Bz := by
    simp only [hω', testsDetSteps_ve, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hst' : |T.epochField nd (ep J) (w 0 (T.s 0)) ⬝ᵥ
      (testPrim M (u J) q *ᵥ T.epochField nd (ep J) (z 0 (T.s 0)))| ≤
      C * Real.sqrt v * (testsDetSteps_sc nd ep Zsc J uw uz +
        testsDetSteps_sc nd ep Zsc J uz uw) := hst
  rw [e1, e2]
  have : 3 * (Zop * Real.sqrt v) * (Real.sqrt (testsDetSteps_D T t nd mhi (ep J) w) +
      Real.sqrt (256 * Real.log 2 * ∑ j ∈ Finset.Ico (u J) q, testsDetSteps_I T j w)) *
      (Real.sqrt (testsDetSteps_D T t nd mhi (ep J) z) +
      Real.sqrt (256 * Real.log 2 * ∑ j ∈ Finset.Ico (u J) q, testsDetSteps_I T j z)) =
      3 * (Zop * Real.sqrt v) * (Real.sqrt (testsDetSteps_D T t nd mhi (ep J) w) +
      Real.sqrt (256 * Real.log 2 * ∑ j ∈ Finset.Ico (u J) q, ∫ x in T.s j..T.s (j + 1),
        (T.dat j).sqNorm (deriv (w j) x))) *
      (Real.sqrt (testsDetSteps_D T t nd mhi (ep J) z) +
      Real.sqrt (256 * Real.log 2 * ∑ j ∈ Finset.Ico (u J) q, ∫ x in T.s j..T.s (j + 1),
        (T.dat j).sqNorm (deriv (z j) x))) := rfl
  rw [this]
  linarith


/-- `∑_{e ≤ n}(S_{e−1} + S_e) ≤ 3∑_{i<n}∑_Q A_Q²`. -/
theorem testsDetSteps_Ssum (n : ℕ) (u : Site (2 ^ n) → ℝ) :
    ∑ e ∈ Finset.range (n + 1), (testsDetSteps_S n u (e - 1) + testsDetSteps_S n u e) ≤
      3 * ∑ i ∈ Finset.range n, ∑ k : Site (2 ^ (n - i)), interpA n u i k ^ 2 := by
  have e0 : ∑ i ∈ Finset.range n, testsDetSteps_S n u i =
      ∑ i ∈ Finset.range n, ∑ k : Site (2 ^ (n - i)), interpA n u i k ^ 2 :=
    Finset.sum_congr rfl fun i hi => by
      unfold testsDetSteps_S; rw [if_pos (Finset.mem_range.1 hi)]
  have hn : testsDetSteps_S n u n = 0 := by unfold testsDetSteps_S; simp
  have h0 : testsDetSteps_S n u 0 ≤ ∑ i ∈ Finset.range n, testsDetSteps_S n u i := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; unfold testsDetSteps_S; simp
    · exact Finset.single_le_sum (f := fun i => testsDetSteps_S n u i)
        (fun i _ => testsDetSteps_S_nonneg n u i) (Finset.mem_range.2 h)
  rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ, hn]
  simp only [Nat.add_sub_cancel, Nat.zero_sub]
  rw [← e0]
  linarith

/-- `√(ab) ≤ √a√b`-type bound: `x ≤ √(a·A)√(b·B)` gives `x ≤ √a√b√A√B` for `a, b, A, B ≥ 0`. -/
theorem testsDetSteps_sqrt4 {x a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ Real.sqrt (a * A) * Real.sqrt (b * B)) :
    x ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt A * Real.sqrt B) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb] at h
  linarith

/-- The martingale term summed over the pieces of the schedule (§6.2.4): with the path bounds
`∑_pH_p² ≤ C_AA`, `∑_{i<nd}∑A² ≤ C_PA`, `∑G² ≤ C_PA` and `∑_jI_j ≤ A` for both paths,
`|∑_{j<t}wᵀM_jz| ≤ √v(3Z_opc₄ + 2C√K(√(18c₄C_P) + √(18N_mul)C_P))√A_w√A_z`,
`c₄ = 768N_mulC_A + 3072m₊N_mulC_P + 512 log 2`. -/
theorem testsDetSteps_martSum (T : Track l) (hcons : T.Consistent)
    {m κm κp mlo mhi bin Bin J0 J60 η : ℝ} {k t nd Ne Nmul : ℕ} {u ep : ℕ → ℕ} {v Zop K : ℝ}
    {Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ}
    {Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ} (M : ℕ → Matrix (Site l) (Site l) ℝ)
    (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (hs : ∀ j < t, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t) (hmd : T.MassDrift η t) (hη : η ≤ 1 / 4)
    (hn1 : ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ nd) (hn2 : (l : ℝ) / 2 ^ nd < 2 * ellAt m (T.s 0))
    (hPS : PieceSched T m nd u ep Ne k) (htk : t ≤ k) (hmhi : 0 ≤ mhi)
    (hTB : TestBounds T M nd u ep Ne v Zop Zsc Zve) (hK0 : 0 ≤ K)
    (hK : TestK nd ep Ne Zsc Zve K)
    (hN : ∀ e : ℕ, ((Finset.range Ne).filter (fun J => ep J = e)).card ≤ Nmul)
    (hMk : ∀ j < k, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0) {C : ℝ}
    (hosc : testsDetSteps_OscBound C) (hC : 0 ≤ C) (hZop : 0 ≤ Zop)
    {CA CP Aw Az : ℝ} (hCA : 0 ≤ CA) (hCP : 0 ≤ CP) (hAw : 0 ≤ Aw) (hAz : 0 ≤ Az)
    (w z : ℕ → ℝ → Site l → ℝ) (hw : T.Admissible t w) (hz : T.Admissible t z)
    (hHw : ∑ p ∈ T.pieceStarts t, T.pieceHsq t nd p w ≤ CA * Aw)
    (hHz : ∑ p ∈ T.pieceStarts t, T.pieceHsq t nd p z ≤ CA * Az)
    (hSw : ∑ i ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - i)),
      interpA nd (interpCoarse l nd (T.dat 0).c (w 0 (T.s 0))) i q ^ 2 ≤ CP * Aw)
    (hSz : ∑ i ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - i)),
      interpA nd (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) i q ^ 2 ≤ CP * Az)
    (hGw : ∑ y, interpMax (interpCoarse l nd (T.dat 0).c (w 0 (T.s 0))) y ^ 2 ≤ CP * Aw)
    (hGz : ∑ y, interpMax (interpCoarse l nd (T.dat 0).c (z 0 (T.s 0))) y ^ 2 ≤ CP * Az)
    (hIw : ∑ j ∈ Finset.range t, testsDetSteps_I T j w ≤ Aw)
    (hIz : ∑ j ∈ Finset.range t, testsDetSteps_I T j z ≤ Az) :
    |∑ j ∈ Finset.range t, w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))| ≤
      Real.sqrt v * (3 * Zop * (768 * Nmul * CA + 3072 * mhi * Nmul * CP + 512 * Real.log 2) +
        2 * C * Real.sqrt K * (Real.sqrt (18 * (768 * Nmul * CA + 3072 * mhi * Nmul * CP +
          512 * Real.log 2) * CP) + Real.sqrt (18 * Nmul) * CP)) *
        (Real.sqrt Aw * Real.sqrt Az) := by
  classical
  set c4 := 768 * (Nmul : ℝ) * CA + 3072 * mhi * Nmul * CP + 512 * Real.log 2 with hc4
  have hlog := testsDetSteps_log2
  have hc40 : 0 ≤ c4 := by positivity
  set uw := interpCoarse l nd (T.dat 0).c (w 0 (T.s 0)) with huw
  set uz := interpCoarse l nd (T.dat 0).c (z 0 (T.s 0)) with huz
  have hMt := hB.1
  have hc : ∀ j < t, ∀ a, 0 ≤ (T.dat j).c a := fun j hj a => ((hMt j hj.le).1.1 a).le
  have hep : ∀ J < Ne, ep J ≤ nd := fun J hJ => ((hPS.2.2.2.2.2.1) J hJ).1
  -- the pieces
  have hex : ∀ J, ∃ Λw Λz : ℝ, ∃ Bw Bz : Site (2 ^ (nd - ep J)) → ℝ, J < Ne →
      0 ≤ Λw ∧ 0 ≤ Λz ∧
      Λw ^ 2 ≤ 2 * testsDetSteps_D T t nd mhi (ep J) w + 512 * Real.log 2 *
        ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), testsDetSteps_I T j w ∧
      Λz ^ 2 ≤ 2 * testsDetSteps_D T t nd mhi (ep J) z + 512 * Real.log 2 *
        ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), testsDetSteps_I T j z ∧
      ∑ q, Bw q ^ 2 ≤ 2 * Λw ^ 2 ∧ ∑ q, Bz q ^ 2 ≤ 2 * Λz ^ 2 ∧
      |∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t),
          w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))| ≤
        3 * (Zop * Real.sqrt v) * Λw * Λz +
        C * Real.sqrt v * (testsDetSteps_ve nd ep Zve J uz Bw +
          testsDetSteps_ve nd ep Zve J uw Bz + testsDetSteps_sc nd ep Zsc J uw uz +
          testsDetSteps_sc nd ep Zsc J uz uw) := fun J => by
    by_cases hJ : J < Ne
    · obtain ⟨Λw, Λz, Bw, Bz, h⟩ := testsDetSteps_martJ T hcons M hκ hs hB hmd hη hn1 hn2 hPS
        htk hmhi hTB hMk hosc hC hZop w z hw hz hJ
      exact ⟨Λw, Λz, Bw, Bz, fun _ => h⟩
    · exact ⟨0, 0, fun _ => 0, fun _ => 0, fun h => absurd h hJ⟩
  choose Λw Λz Bw Bz hP using hex
  -- the partition
  have hpart := testsDetSteps_partition u Ne t hPS.2.1 hPS.2.2.1 (htk.trans hPS.2.2.2.1)
    (fun j => w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1))))
  have hpartI : ∀ y : ℕ → ℝ → Site l → ℝ, ∑ j ∈ Finset.range t, testsDetSteps_I T j y =
      ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t),
        testsDetSteps_I T j y := fun y =>
    testsDetSteps_partition u Ne t hPS.2.1 hPS.2.2.1 (htk.trans hPS.2.2.2.1) _
  -- the sum of the `D`
  have hDsum : ∀ y : ℕ → ℝ → Site l → ℝ, ∀ Ay : ℝ,
      ∑ p ∈ T.pieceStarts t, T.pieceHsq t nd p y ≤ CA * Ay →
      ∑ i ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - i)),
        interpA nd (interpCoarse l nd (T.dat 0).c (y 0 (T.s 0))) i q ^ 2 ≤ CP * Ay →
      ∑ J ∈ Finset.range Ne, testsDetSteps_D T t nd mhi (ep J) y ≤
        (384 * Nmul * CA + 1536 * mhi * Nmul * CP) * Ay := fun y Ay hH hS => by
    have hH0 : ∀ p ∈ T.pieceStarts t, 0 ≤ T.pieceHsq t nd p y := fun p hp =>
      testsDetSteps_hsq_nonneg T y (hc p ((testsDetSteps_mem_starts T).1 hp).1)
    have h1 := testsDetSteps_sumImage Ne Nmul (fun J => testsDetSteps_Pset T t (ep J))
      (T.pieceStarts t) (fun J _ => Finset.filter_subset _ _)
      (fun p => T.pieceHsq t nd p y) hH0 (fun p _ => testsDetSteps_count Ne Nmul ep hN
        (T.epoch p) _ (Finset.filter_subset _ _) fun J hJ => by
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 hJ).2).2)
    have h2 := testsDetSteps_fiber Ne (nd + 1) Nmul ep
      (fun e => testsDetSteps_S nd (interpCoarse l nd (T.dat 0).c (y 0 (T.s 0))) (e - 1) +
        testsDetSteps_S nd (interpCoarse l nd (T.dat 0).c (y 0 (T.s 0))) e)
      (fun e => add_nonneg (testsDetSteps_S_nonneg _ _ _) (testsDetSteps_S_nonneg _ _ _))
      (fun e he => by
        unfold testsDetSteps_S
        simp only [show ¬ (e - 1 < nd) by omega, show ¬ (e < nd) by omega, if_false,
          add_zero]) hN
    have h3 := testsDetSteps_Ssum nd (interpCoarse l nd (T.dat 0).c (y 0 (T.s 0)))
    unfold testsDetSteps_D
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hN0 : (0 : ℝ) ≤ Nmul := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hN0))
      (show 0 ≤ 512 * mhi by positivity)
    beta_reduce at h4
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hH
      (by positivity : (0 : ℝ) ≤ 3 * Nmul))) (by norm_num : (0 : ℝ) ≤ 128)
    have h6 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 512 * mhi * (Nmul * 3))
    nlinarith
  have hLw : ∑ J ∈ Finset.range Ne, Λw J ^ 2 ≤ c4 * Aw := by
    have h := hDsum w Aw hHw hSw
    calc ∑ J ∈ Finset.range Ne, Λw J ^ 2
        ≤ ∑ J ∈ Finset.range Ne, (2 * testsDetSteps_D T t nd mhi (ep J) w + 512 * Real.log 2 *
          ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), testsDetSteps_I T j w) :=
          Finset.sum_le_sum fun J hJ => (hP J (Finset.mem_range.1 hJ)).2.2.1
      _ = 2 * (∑ J ∈ Finset.range Ne, testsDetSteps_D T t nd mhi (ep J) w) +
          512 * Real.log 2 * ∑ j ∈ Finset.range t, testsDetSteps_I T j w := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpartI]
      _ ≤ c4 * Aw := by rw [hc4]; nlinarith
  have hLz : ∑ J ∈ Finset.range Ne, Λz J ^ 2 ≤ c4 * Az := by
    have h := hDsum z Az hHz hSz
    calc ∑ J ∈ Finset.range Ne, Λz J ^ 2
        ≤ ∑ J ∈ Finset.range Ne, (2 * testsDetSteps_D T t nd mhi (ep J) z + 512 * Real.log 2 *
          ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t), testsDetSteps_I T j z) :=
          Finset.sum_le_sum fun J hJ => (hP J (Finset.mem_range.1 hJ)).2.2.2.1
      _ = 2 * (∑ J ∈ Finset.range Ne, testsDetSteps_D T t nd mhi (ep J) z) +
          512 * Real.log 2 * ∑ j ∈ Finset.range t, testsDetSteps_I T j z := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpartI]
      _ ≤ c4 * Az := by rw [hc4]; nlinarith
  -- the matrix part
  have hmat : ∑ J ∈ Finset.range Ne, Λw J * Λz J ≤ c4 * (Real.sqrt Aw * Real.sqrt Az) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range Ne) Λw Λz
    have h2 := mul_le_mul (Real.sqrt_le_sqrt hLw) (Real.sqrt_le_sqrt hLz) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul hc40, Real.sqrt_mul hc40] at h2
    have h3 : Real.sqrt c4 * Real.sqrt Aw * (Real.sqrt c4 * Real.sqrt Az) =
        c4 * (Real.sqrt Aw * Real.sqrt Az) := by
      rw [show Real.sqrt c4 * Real.sqrt Aw * (Real.sqrt c4 * Real.sqrt Az) =
        (Real.sqrt c4 * Real.sqrt c4) * (Real.sqrt Aw * Real.sqrt Az) by ring,
        Real.mul_self_sqrt hc40]
    linarith
  -- the vector parts
  have hve1 : ∑ J ∈ Finset.range Ne, testsDetSteps_ve nd ep Zve J uz (Bw J) ≤
      Real.sqrt K * Real.sqrt (18 * c4 * CP) * (Real.sqrt Aw * Real.sqrt Az) := by
    have h := testsDetSteps_vecSum nd Ne ep Zsc Zve hK0 hK hep uz Bw
    have hB2 : ∑ J ∈ Finset.range Ne, ∑ q, Bw J q ^ 2 ≤ 2 * (c4 * Aw) :=
      (Finset.sum_le_sum fun J hJ => (hP J (Finset.mem_range.1 hJ)).2.2.2.2.1).trans
        (by rw [← Finset.mul_sum]; linarith)
    have h1 : Real.sqrt (K * ∑ y, interpMax uz y ^ 2) ≤ Real.sqrt (K * CP * Az) :=
      Real.sqrt_le_sqrt (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGz hK0)
    have h2 : Real.sqrt (9 * ∑ J ∈ Finset.range Ne, ∑ q, Bw J q ^ 2) ≤
        Real.sqrt (18 * c4 * Aw) := Real.sqrt_le_sqrt (by linarith)
    have h3 := (h.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have h4 := testsDetSteps_sqrt4 (mul_nonneg hK0 hCP) (by positivity : 0 ≤ 18 * c4) h3
    rw [Real.sqrt_mul hK0] at h4
    have e : ∑ J ∈ Finset.range Ne, testsDetSteps_ve nd ep Zve J uz (Bw J) =
      ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
        interpAlpha nd uz (ep J) q * |Zve J q (testsDetSteps_off x)| /
          interpJap (testsDetSteps_off x) ^ 9 * Bw J q := rfl
    rw [e]
    calc _ ≤ _ := h4
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 18 * c4)]; ring
  have hve2 : ∑ J ∈ Finset.range Ne, testsDetSteps_ve nd ep Zve J uw (Bz J) ≤
      Real.sqrt K * Real.sqrt (18 * c4 * CP) * (Real.sqrt Aw * Real.sqrt Az) := by
    have h := testsDetSteps_vecSum nd Ne ep Zsc Zve hK0 hK hep uw Bz
    have hB2 : ∑ J ∈ Finset.range Ne, ∑ q, Bz J q ^ 2 ≤ 2 * (c4 * Az) :=
      (Finset.sum_le_sum fun J hJ => (hP J (Finset.mem_range.1 hJ)).2.2.2.2.2.1).trans
        (by rw [← Finset.mul_sum]; linarith)
    have h1 : Real.sqrt (K * ∑ y, interpMax uw y ^ 2) ≤ Real.sqrt (K * CP * Aw) :=
      Real.sqrt_le_sqrt (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGw hK0)
    have h2 : Real.sqrt (9 * ∑ J ∈ Finset.range Ne, ∑ q, Bz J q ^ 2) ≤
        Real.sqrt (18 * c4 * Az) := Real.sqrt_le_sqrt (by linarith)
    have h3 := (h.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have h4 := testsDetSteps_sqrt4 (mul_nonneg hK0 hCP) (by positivity : 0 ≤ 18 * c4) h3
    rw [Real.sqrt_mul hK0] at h4
    have e : ∑ J ∈ Finset.range Ne, testsDetSteps_ve nd ep Zve J uw (Bz J) =
      ∑ J ∈ Finset.range Ne, ∑ q : Site (2 ^ (nd - ep J)), ∑ x : Site (2 ^ (nd - ep J)),
        interpAlpha nd uw (ep J) q * |Zve J q (testsDetSteps_off x)| /
          interpJap (testsDetSteps_off x) ^ 9 * Bz J q := rfl
    rw [e]
    calc _ ≤ _ := h4
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 18 * c4)]; ring
  -- the scalar parts
  have hsc : ∀ (a b : Site (2 ^ nd) → ℝ) (Aa Ab : ℝ), 0 ≤ Aa → 0 ≤ Ab →
      ∑ i ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - i)), interpA nd a i q ^ 2 ≤ CP * Aa →
      ∑ y, interpMax b y ^ 2 ≤ CP * Ab →
      ∑ J ∈ Finset.range Ne, testsDetSteps_sc nd ep Zsc J a b ≤
        Real.sqrt K * (Real.sqrt (18 * Nmul) * CP) * (Real.sqrt Ab * Real.sqrt Aa) :=
    fun a b Aa Ab hAa hAb hSa hGb => by
    have h := testsDetSteps_scSum nd Ne Nmul ep Zsc Zve hK0 hK hN a b
    have h1 : Real.sqrt (K * ∑ y, interpMax b y ^ 2) ≤ Real.sqrt (K * CP * Ab) :=
      Real.sqrt_le_sqrt (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGb hK0)
    have h2 : Real.sqrt (18 * Nmul * ∑ i ∈ Finset.range nd, ∑ q : Site (2 ^ (nd - i)),
        interpA nd a i q ^ 2) ≤ Real.sqrt (18 * Nmul * CP * Aa) :=
      Real.sqrt_le_sqrt (by rw [mul_assoc (18 * (Nmul : ℝ))]
                            exact mul_le_mul_of_nonneg_left hSa (by positivity))
    have h3 := (h.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have h4 := testsDetSteps_sqrt4 (mul_nonneg hK0 hCP)
      (by positivity : 0 ≤ 18 * (Nmul : ℝ) * CP) h3
    rw [Real.sqrt_mul hK0, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 18 * Nmul)] at h4
    calc _ ≤ _ := h4
      _ = _ := by
        have := Real.mul_self_sqrt hCP
        have e : Real.sqrt K * Real.sqrt CP * (Real.sqrt (18 * Nmul) * Real.sqrt CP) *
            (Real.sqrt Ab * Real.sqrt Aa) = Real.sqrt K * (Real.sqrt (18 * Nmul) *
              (Real.sqrt CP * Real.sqrt CP)) * (Real.sqrt Ab * Real.sqrt Aa) := by ring
        rw [e, this]
  have hsc1 := hsc uw uz Aw Az hAw hAz hSw hGz
  have hsc2 := hsc uz uw Az Aw hAz hAw hSz hGw
  -- assembly
  rw [hpart]
  have hsum : ∑ J ∈ Finset.range Ne, |∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t),
      w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))| ≤
      ∑ J ∈ Finset.range Ne, (3 * (Zop * Real.sqrt v) * (Λw J * Λz J) +
        C * Real.sqrt v * (testsDetSteps_ve nd ep Zve J uz (Bw J) +
          testsDetSteps_ve nd ep Zve J uw (Bz J) + testsDetSteps_sc nd ep Zsc J uw uz +
          testsDetSteps_sc nd ep Zsc J uz uw)) :=
    Finset.sum_le_sum fun J hJ => by
      have := (hP J (Finset.mem_range.1 hJ)).2.2.2.2.2.2
      rw [← mul_assoc]; exact this
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsv := Real.sqrt_nonneg v
  have hsK := Real.sqrt_nonneg K
  have hAA := mul_nonneg (Real.sqrt_nonneg Aw) (Real.sqrt_nonneg Az)
  have k1 := mul_le_mul_of_nonneg_left hmat (by positivity : 0 ≤ 3 * (Zop * Real.sqrt v))
  have k2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hve1 hve2) hsc1)
    hsc2) (by positivity : 0 ≤ C * Real.sqrt v)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  have e : Real.sqrt Az * Real.sqrt Aw = Real.sqrt Aw * Real.sqrt Az := mul_comm _ _
  rw [e] at k2
  nlinarith

end Mart

/-! ### The drift, error and quadratic drift of one step -/

section OneStep

variable {l : ℕ} [NeZero l]

/-- `𝓛Γ⁻¹𝓛` is symmetric with zero row sums. -/
theorem testsDetSteps_B_props (d : SpatialData l) (hd : d.IsMarkov) :
    (d.Lap * d.Ginv * d.Lap)ᵀ = d.Lap * d.Ginv * d.Lap ∧
      ∀ a, ∑ b, (d.Lap * d.Ginv * d.Lap) a b = 0 := by
  have hL := testsDetSteps_lap_symm d hd
  refine ⟨?_, fun a => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hL, Matrix.mul_assoc]
    congr 1
    simp [SpatialData.Ginv, Matrix.diagonal_transpose]
  · have h1 : d.Lap *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      funext b
      have := testsDetSteps_lap_rows d hd b
      simpa [mulVec, dotProduct] using this
    have h2 : (d.Lap * d.Ginv * d.Lap) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    have := congrFun h2 a
    simpa [mulVec, dotProduct] using this

/-- The remainder `e = 𝓛⁻ − 𝓛 + Δ𝓛Γ⁻¹𝓛 − Δℛ − M` is symmetric with zero row sums. -/
theorem testsDetSteps_e_props (d d' : SpatialData l) (hd : d.IsMarkov) (hd' : d'.IsMarkov)
    (Δ : ℝ) (R M e : Matrix (Site l) (Site l) ℝ) (hRs : Rᵀ = R) (hR0 : ∀ a, ∑ b, R a b = 0)
    (hMs : Mᵀ = M) (hM0 : ∀ a, ∑ b, M a b = 0)
    (hdec : d'.Lap - d.Lap + Δ • (d.Lap * d.Ginv * d.Lap) = Δ • R + M + e) :
    eᵀ = e ∧ ∀ a, ∑ b, e a b = 0 := by
  have he : e = d'.Lap - d.Lap + Δ • (d.Lap * d.Ginv * d.Lap) - Δ • R - M := by
    rw [hdec]; abel
  obtain ⟨hBs, hB0⟩ := testsDetSteps_B_props d hd
  refine ⟨?_, fun a => ?_⟩
  · rw [he]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, hBs, hRs, hMs,
      testsDetSteps_lap_symm d hd, testsDetSteps_lap_symm d' hd']
  · rw [he]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hB0, hR0, hM0,
      testsDetSteps_lap_rows d hd, testsDetSteps_lap_rows d' hd']
    ring


/-- `(∑_a c_aβ_{I(a)}²)^{1/2} ≤ √m₊(∑_Iβ_I²)^{1/2}` for cell masses at most `m₊`. -/
theorem testsDetSteps_cell_sqrt (G : CellGrid l) (c : Site l → ℝ) (β : Fin G.k₁ × Fin G.k₂ → ℝ)
    {mhi : ℝ} (hmhi : 0 ≤ mhi) (hM : ∀ I, G.cellMass c I ≤ mhi) :
    Real.sqrt (∑ a, c a * β (G.cell a) ^ 2) ≤ Real.sqrt mhi * Real.sqrt (∑ I, β I ^ 2) := by
  rw [← Real.sqrt_mul hmhi]
  exact Real.sqrt_le_sqrt (testsDetSteps_cell_sum G c (fun I => β I ^ 2)
    (fun I => sq_nonneg _) mhi hM)

/-- The drift on one step (§6.2.4): for `x = r + U`, `y = r' + U'` with cell weights `α, β` of
`U, U'` on a comparable grid with masses at most `m₊`,
`|xᵀℛy| ≤ r_row(‖r‖‖r'‖ + √m₊(‖r‖‖β‖ + ‖α‖‖r'‖)) + r_sm‖α‖‖β‖`. -/
theorem testsDetSteps_driftStep (T : Track l) {m κm κp rrow rsm Cdisp mhi : ℝ} {j : ℕ}
    (hd : (T.dat j).IsMarkov) (R : Matrix (Site l) (Site l) ℝ)
    (hDB : DriftBounds T m κm κp rrow rsm Cdisp R j) (hrr : 0 ≤ rrow) (hmhi : 0 ≤ mhi)
    (G : CellGrid l) (hG : G.Comparable κm κp (ellAt m (T.s j)))
    (hmass : ∀ I, G.cellMass (T.dat j).c I ≤ mhi) (hℓ : 0 ≤ ellAt m (T.s j))
    (U U' r r' : Site l → ℝ) (α β : Fin G.k₁ × Fin G.k₂ → ℝ) (hα0 : ∀ I, 0 ≤ α I)
    (hβ0 : ∀ I, 0 ≤ β I)
    (hα : ∀ a b, |U a - U b| ≤ α (G.cell b) * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3)
    (hβ : ∀ a b, |U' a - U' b| ≤ β (G.cell b) * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3) :
    |(r + U) ⬝ᵥ (R *ᵥ (r' + U'))| ≤
      rrow * (Real.sqrt (∑ a, (T.dat j).c a * r a ^ 2) *
          Real.sqrt (∑ a, (T.dat j).c a * r' a ^ 2) +
        Real.sqrt mhi * (Real.sqrt (∑ a, (T.dat j).c a * r a ^ 2) *
            Real.sqrt (∑ I, β I ^ 2) +
          Real.sqrt (∑ I, α I ^ 2) * Real.sqrt (∑ a, (T.dat j).c a * r' a ^ 2))) +
      rsm * Real.sqrt (∑ I, α I ^ 2) * Real.sqrt (∑ I, β I ^ 2) := by
  obtain ⟨hRs, hR0, hrow, hsm, -⟩ := hDB
  have hc : ∀ a, 0 ≤ (T.dat j).c a := fun a => (hd.1 a).le
  have e : (r + U) ⬝ᵥ (R *ᵥ (r' + U')) = r ⬝ᵥ (R *ᵥ r') + r ⬝ᵥ (R *ᵥ U') +
      r' ⬝ᵥ (R *ᵥ U) + U ⬝ᵥ (R *ᵥ U') := by
    have e3 : U ⬝ᵥ (R *ᵥ r') = r' ⬝ᵥ (R *ᵥ U) := testsDetSteps_bil_symm R hRs U r'
    simp only [add_dotProduct, mulVec_add, dotProduct_add]; rw [e3]; ring
  rw [e]
  have h1 := testsDetSteps_drift_rr (T.dat j).c hℓ hrr R hRs hrow r r' hc
  have h2 := testsDetSteps_drift_rU (T.dat j).c hc hℓ hrr R hR0 hrow G β U' hβ r
  have h3 := testsDetSteps_drift_rU (T.dat j).c hc hℓ hrr R hR0 hrow G α U hα r'
  have h4 := hsm G hG U U' α β hα0 hβ0 hα hβ
  have k2 := testsDetSteps_cell_sqrt G (T.dat j).c β hmhi hmass
  have k3 := testsDetSteps_cell_sqrt G (T.dat j).c α hmhi hmass
  have n1 := Real.sqrt_nonneg (∑ a, (T.dat j).c a * r a ^ 2)
  have n2 := Real.sqrt_nonneg (∑ a, (T.dat j).c a * r' a ^ 2)
  have m2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hrr n1)
  have m3 := mul_le_mul_of_nonneg_left k3 (mul_nonneg hrr n2)
  have := abs_add_le (r ⬝ᵥ (R *ᵥ r') + r ⬝ᵥ (R *ᵥ U') + r' ⬝ᵥ (R *ᵥ U)) (U ⬝ᵥ (R *ᵥ U'))
  have := abs_add_le (r ⬝ᵥ (R *ᵥ r') + r ⬝ᵥ (R *ᵥ U')) (r' ⬝ᵥ (R *ᵥ U))
  have := abs_add_le (r ⬝ᵥ (R *ᵥ r')) (r ⬝ᵥ (R *ᵥ U'))
  nlinarith

/-- One step of the node pairing (§6.2.4, (6.3)): with the decomposition
`𝓛⁻_{j+1} − 𝓛_j + Δ𝓛Γ⁻¹𝓛 = Δℛ + M + e`, `x = r + U` and `y = r' + U'` at `s_{j+1}`,
the step term minus `xᵀMy` is at most the drift, the error `∑|e|O_xO_y` and the quadratic
drift, with `‖r‖ = a`, `‖α‖ = b`, `‖r'‖ = a'`, `‖β‖ = b'`. -/
theorem testsDetSteps_step (T : Track l) {m κm κp rrow rsm Cdisp mhi Ng : ℝ} {j : ℕ}
    (hd : (T.dat j).IsMarkov) (hd' : (T.pre (j + 1)).IsMarkov) (hsj : T.s j < T.s (j + 1))
    (R M e : Matrix (Site l) (Site l) ℝ)
    (hdec : (T.pre (j + 1)).Lap - (T.dat j).Lap +
        (T.s (j + 1) - T.s j) • ((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) =
      (T.s (j + 1) - T.s j) • R + M + e)
    (hDB : DriftBounds T m κm κp rrow rsm Cdisp R j) (hrr : 0 ≤ rrow) (hCd : 0 ≤ Cdisp)
    (hMs : Mᵀ = M) (hM0 : ∀ a, ∑ b, M a b = 0) (hmhi : 0 ≤ mhi)
    (G : CellGrid l) (hG : G.Comparable κm κp (ellAt m (T.s j)))
    (hmass : ∀ I, G.cellMass (T.dat j).c I ≤ mhi) (hℓ : 2 ≤ ellAt m (T.s j))
    (hNg : (l : ℝ) ^ 2 ≤ Ng) (hcN : ∀ a, Ng ^ (-8 : ℝ) ≤ (T.dat j).c a)
    (W Zf : ℝ → Site l → ℝ) (hW : ContDiffOn ℝ 1 W (Set.Icc (T.s j) (T.s (j + 1))))
    (hZ : ContDiffOn ℝ 1 Zf (Set.Icc (T.s j) (T.s (j + 1)))) (U U' : Site l → ℝ)
    (α β : Fin G.k₁ × Fin G.k₂ → ℝ) (hα0 : ∀ I, 0 ≤ α I) (hβ0 : ∀ I, 0 ≤ β I)
    (hα : ∀ a b, |U a - U b| ≤ α (G.cell b) * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3)
    (hβ : ∀ a b, |U' a - U' b| ≤ β (G.cell b) * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3)
    {a a' b b' : ℝ} (ha : a = Real.sqrt (∑ s, (T.dat j).c s * (W (T.s (j + 1)) s - U s) ^ 2))
    (ha' : a' = Real.sqrt (∑ s, (T.dat j).c s * (Zf (T.s (j + 1)) s - U' s) ^ 2))
    (hb : b = Real.sqrt (∑ I, α I ^ 2)) (hb' : b' = Real.sqrt (∑ I, β I ^ 2)) :
    |W (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ Zf (T.s (j + 1))) +
        (∫ u in T.s j..T.s (j + 1),
          W u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ Zf u)) -
        W (T.s (j + 1)) ⬝ᵥ (M *ᵥ Zf (T.s (j + 1)))| ≤
      (T.s (j + 1) - T.s j) * (rrow * (a * a' + Real.sqrt mhi * (a * b' + b * a')) +
        rsm * b * b') +
      (∑ s, ∑ s', |e s s'|) * ((2 * Ng ^ 4 * a + 8 * Ng ^ 4 * b) *
        (2 * Ng ^ 4 * a' + 8 * Ng ^ 4 * b')) +
      (T.s (j + 1) - T.s j) * (2 * Real.sqrt ((T.s (j + 1) - T.s j) *
          ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv W u)) *
        ((2 * a' + Real.sqrt (Cdisp * mhi) * b') + 2 * Real.sqrt ((T.s (j + 1) - T.s j) *
          ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv Zf u))) +
        2 * (2 * a + Real.sqrt (Cdisp * mhi) * b) * Real.sqrt ((T.s (j + 1) - T.s j) *
          ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv Zf u))) := by
  set Δ := T.s (j + 1) - T.s j with hΔ
  set B := (T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap with hB
  set x := W (T.s (j + 1)) with hx
  set y := Zf (T.s (j + 1)) with hy
  set r := x - U with hr
  set r' := y - U' with hr'
  have hxr : x = r + U := by rw [hr, sub_add_cancel]
  have hyr : y = r' + U' := by rw [hr', sub_add_cancel]
  have hℓ0 : 0 ≤ ellAt m (T.s j) := by linarith
  have ea : Real.sqrt (∑ s, (T.dat j).c s * r s ^ 2) = a := ha.symm
  have ea' : Real.sqrt (∑ s, (T.dat j).c s * r' s ^ 2) = a' := ha'.symm
  -- the expansion
  have hdec' : (T.pre (j + 1)).Lap - (T.dat j).Lap = Δ • R + M + e - Δ • B := by
    rw [← hdec]; abel
  have hexp : x ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ y) + (∫ u in T.s j..T.s (j + 1),
        W u ⬝ᵥ (B *ᵥ Zf u)) - x ⬝ᵥ (M *ᵥ y) =
      Δ * (x ⬝ᵥ (R *ᵥ y)) + x ⬝ᵥ (e *ᵥ y) +
        ((∫ u in T.s j..T.s (j + 1), W u ⬝ᵥ (B *ᵥ Zf u)) - Δ * (x ⬝ᵥ (B *ᵥ y))) := by
    rw [hdec']
    simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [hexp]
  -- the drift
  have hdr := testsDetSteps_driftStep T hd R hDB hrr hmhi G hG hmass hℓ0 U U' r r' α β hα0 hβ0
    hα hβ
  rw [← hxr, ← hyr, ea, ea', ← hb, ← hb'] at hdr
  -- the error
  have hes := testsDetSteps_e_props (T.dat j) (T.pre (j + 1)) hd hd' Δ R M e hDB.1 hDB.2.1 hMs
    hM0 hdec
  have hox : ∀ s, |x s - x 0| ≤ 2 * Ng ^ 4 * a + 8 * Ng ^ 4 * b := fun s => by
    have := testsDetSteps_osc (T.dat j).c hℓ hNg hcN G α hα0 U r hα s 0
    rw [← hxr, ea, ← hb] at this; exact this
  have hoy : ∀ s, |y s - y 0| ≤ 2 * Ng ^ 4 * a' + 8 * Ng ^ 4 * b' := fun s => by
    have := testsDetSteps_osc (T.dat j).c hℓ hNg hcN G β hβ0 U' r' hβ s 0
    rw [← hyr, ea', ← hb'] at this; exact this
  have herr := testsDetSteps_err e hes.1 hes.2 x y 0 0 hox hoy
  -- the quadratic drift
  have hN : ∀ (f g : Site l → ℝ) (γ : Fin G.k₁ × Fin G.k₂ → ℝ),
      (∀ a b, |g a - g b| ≤ γ (G.cell b) * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3) →
      Real.sqrt (∑ s, 1 / (T.dat j).c s * ((T.dat j).Lap *ᵥ (f + g)) s ^ 2) ≤
        2 * Real.sqrt (∑ s, (T.dat j).c s * f s ^ 2) +
          Real.sqrt (Cdisp * mhi) * Real.sqrt (∑ I, γ I ^ 2) := fun f g γ hγ => by
    refine (testsDetSteps_nL_add (T.dat j) hd f g).trans (add_le_add
      (testsDetSteps_nL_le (T.dat j) hd f) ?_)
    have h1 := testsDetSteps_lap_smooth (T.dat j) hd hℓ0 hDB.2.2.2.2 G γ g hγ
    have h2 := testsDetSteps_cell_sum G (T.dat j).c (fun I => γ I ^ 2) (fun I => sq_nonneg _)
      mhi hmass
    have h3 : ∑ s, 1 / (T.dat j).c s * ((T.dat j).Lap *ᵥ g) s ^ 2 ≤
        Cdisp * mhi * ∑ I, γ I ^ 2 := by
      rw [mul_assoc]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd)
    rw [← Real.sqrt_mul (mul_nonneg hCd hmhi)]
    exact Real.sqrt_le_sqrt h3
  have hNx := hN r U α hα
  rw [← hxr, ea, ← hb] at hNx
  have hNy := hN r' U' β hβ
  rw [← hyr, ea', ← hb'] at hNy
  have hmesh := testsDetSteps_mesh (T.dat j) hd hsj W Zf hW hZ hNx hNy
  -- assembly
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
  have k1 : |Δ * (x ⬝ᵥ (R *ᵥ y))| ≤
      Δ * (rrow * (a * a' + Real.sqrt mhi * (a * b' + b * a')) + rsm * b * b') := by
    rw [abs_mul, abs_of_nonneg hΔ0]
    exact mul_le_mul_of_nonneg_left (by linarith) hΔ0
  have k2 : |x ⬝ᵥ (e *ᵥ y)| ≤ (∑ s, ∑ s', |e s s'|) * ((2 * Ng ^ 4 * a + 8 * Ng ^ 4 * b) *
      (2 * Ng ^ 4 * a' + 8 * Ng ^ 4 * b')) := by rw [← mul_assoc]; exact herr
  have := abs_add_le (Δ * (x ⬝ᵥ (R *ᵥ y)) + x ⬝ᵥ (e *ᵥ y))
    ((∫ u in T.s j..T.s (j + 1), W u ⬝ᵥ (B *ᵥ Zf u)) - Δ * (x ⬝ᵥ (B *ᵥ y)))
  have := abs_add_le (Δ * (x ⬝ᵥ (R *ᵥ y))) (x ⬝ᵥ (e *ᵥ y))
  linarith

end OneStep

/-! ### The sum over the steps -/

section StepSum

/-- Cauchy–Schwarz with the step weights: `∑Δ_jx_jy_j ≤ (∑Δ_jx_j²)^{1/2}(∑Δ_jy_j²)^{1/2}`. -/
theorem testsDetSteps_csΔ (t : ℕ) (Δ x y : ℕ → ℝ) (hΔ : ∀ j < t, 0 ≤ Δ j) :
    ∑ j ∈ Finset.range t, Δ j * x j * y j ≤
      Real.sqrt (∑ j ∈ Finset.range t, Δ j * x j ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range t, Δ j * y j ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range t) (fun j => Real.sqrt (Δ j) * x j)
    (fun j => Real.sqrt (Δ j) * y j)
  have e1 : ∀ j ∈ Finset.range t, Real.sqrt (Δ j) * x j * (Real.sqrt (Δ j) * y j) =
      Δ j * x j * y j := fun j hj => by
    rw [show Real.sqrt (Δ j) * x j * (Real.sqrt (Δ j) * y j) =
      (Real.sqrt (Δ j) * Real.sqrt (Δ j)) * x j * y j by ring,
      Real.mul_self_sqrt (hΔ j (Finset.mem_range.1 hj))]
  have e2 : ∀ (z : ℕ → ℝ), ∀ j ∈ Finset.range t, (Real.sqrt (Δ j) * z j) ^ 2 = Δ j * z j ^ 2 :=
    fun z j hj => by rw [mul_pow, Real.sq_sqrt (hΔ j (Finset.mem_range.1 hj))]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl (e2 x), Finset.sum_congr rfl (e2 y)] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The drift, error and quadratic drift summed over the steps `j < t` (§6.2.4): with
`‖r_j‖ ≤ (2C_AA)^{1/2}`, `∑Δ_j‖r_j‖² ≤ 6C_AA`, `‖α_j‖ ≤ (C_PA)^{1/2}`, `∑I_j ≤ A`,
`Δ_j ≤ δ`, `Δ_j ≤ 1`, `∑Δ_j = S ≤ 4N`, `N ≥ 1`, the sum is at most
`(K₁r_row√N + 4C_Pr_smN + K₃√δS + K₄N_g⁸∑E)√A_w√A_z`. -/
theorem testsDetSteps_stepSum (t : ℕ) (Δ a a' b b' E I I' : ℕ → ℝ)
    {rrow rsm mhi Ng Cdisp CA CP Aw Az δ S N : ℝ} (hrr : 0 ≤ rrow) (hrs : 0 ≤ rsm)
    (hCA : 0 ≤ CA) (hCP : 0 ≤ CP) (hAw : 0 ≤ Aw) (hAz : 0 ≤ Az)
    (hΔ0 : ∀ j < t, 0 ≤ Δ j) (hΔδ : ∀ j < t, Δ j ≤ δ) (hΔ1 : ∀ j < t, Δ j ≤ 1)
    (hsum : ∑ j ∈ Finset.range t, Δ j = S) (hS : S ≤ 4 * N) (hN : 1 ≤ N)
    (ha0 : ∀ j < t, 0 ≤ a j) (ha'0 : ∀ j < t, 0 ≤ a' j)
    (hb0 : ∀ j < t, 0 ≤ b j) (hb'0 : ∀ j < t, 0 ≤ b' j)
    (ha : ∀ j < t, a j ≤ Real.sqrt (2 * CA) * Real.sqrt Aw)
    (ha' : ∀ j < t, a' j ≤ Real.sqrt (2 * CA) * Real.sqrt Az)
    (hb : ∀ j < t, b j ≤ Real.sqrt CP * Real.sqrt Aw)
    (hb' : ∀ j < t, b' j ≤ Real.sqrt CP * Real.sqrt Az)
    (hΔa : ∑ j ∈ Finset.range t, Δ j * a j ^ 2 ≤ 6 * CA * Aw)
    (hΔa' : ∑ j ∈ Finset.range t, Δ j * a' j ^ 2 ≤ 6 * CA * Az)
    (hI0 : ∀ j < t, 0 ≤ I j) (hI'0 : ∀ j < t, 0 ≤ I' j)
    (hI : ∑ j ∈ Finset.range t, I j ≤ Aw) (hI' : ∑ j ∈ Finset.range t, I' j ≤ Az)
    (hE0 : ∀ j < t, 0 ≤ E j) :
    ∑ j ∈ Finset.range t,
      (Δ j * (rrow * (a j * a' j + Real.sqrt mhi * (a j * b' j + b j * a' j)) +
        rsm * b j * b' j) +
      E j * ((2 * Ng ^ 4 * a j + 8 * Ng ^ 4 * b j) * (2 * Ng ^ 4 * a' j + 8 * Ng ^ 4 * b' j)) +
      Δ j * (2 * Real.sqrt (Δ j * I j) *
        ((2 * a' j + Real.sqrt (Cdisp * mhi) * b' j) + 2 * Real.sqrt (Δ j * I' j)) +
        2 * (2 * a j + Real.sqrt (Cdisp * mhi) * b j) * Real.sqrt (Δ j * I' j))) ≤
      (rrow * (6 * CA + 4 * Real.sqrt mhi * Real.sqrt CP * Real.sqrt (6 * CA)) * Real.sqrt N +
        rsm * (4 * CP) * N +
        Real.sqrt δ * S * (4 * (2 * Real.sqrt (2 * CA) + Real.sqrt (Cdisp * mhi) * Real.sqrt CP)
          + 4) +
        Ng ^ 8 * (∑ j ∈ Finset.range t, E j) *
          (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) ^ 2) *
      (Real.sqrt Aw * Real.sqrt Az) := by
  set sw := Real.sqrt Aw with hsw
  set sz := Real.sqrt Az with hsz
  set P := sw * sz with hP
  set c3 := 2 * Real.sqrt (2 * CA) + Real.sqrt (Cdisp * mhi) * Real.sqrt CP with hc3
  set K4 := (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) ^ 2 with hK4
  have hsw0 : 0 ≤ sw := Real.sqrt_nonneg _
  have hsz0 : 0 ≤ sz := Real.sqrt_nonneg _
  have hP0 : 0 ≤ P := mul_nonneg hsw0 hsz0
  have hsδ := Real.sqrt_nonneg δ
  have hsm := Real.sqrt_nonneg mhi
  have hsCP := Real.sqrt_nonneg CP
  have hsCA := Real.sqrt_nonneg (2 * CA)
  have hsCd := Real.sqrt_nonneg (Cdisp * mhi)
  have hc30 : 0 ≤ c3 := by positivity
  have hS0 : 0 ≤ S := hsum ▸ Finset.sum_nonneg fun j hj => hΔ0 j (Finset.mem_range.1 hj)
  have hΔS : ∀ j < t, Δ j ≤ S := fun j hj => hsum ▸ Finset.single_le_sum
    (f := Δ) (fun i hi => hΔ0 i (Finset.mem_range.1 hi)) (Finset.mem_range.2 hj)
  -- the per-step bound
  have hstep : ∀ j ∈ Finset.range t,
      Δ j * (rrow * (a j * a' j + Real.sqrt mhi * (a j * b' j + b j * a' j)) +
        rsm * b j * b' j) +
      E j * ((2 * Ng ^ 4 * a j + 8 * Ng ^ 4 * b j) * (2 * Ng ^ 4 * a' j + 8 * Ng ^ 4 * b' j)) +
      Δ j * (2 * Real.sqrt (Δ j * I j) *
        ((2 * a' j + Real.sqrt (Cdisp * mhi) * b' j) + 2 * Real.sqrt (Δ j * I' j)) +
        2 * (2 * a j + Real.sqrt (Cdisp * mhi) * b j) * Real.sqrt (Δ j * I' j)) ≤
      rrow * (Δ j * a j * a' j) + (rrow * Real.sqrt mhi * Real.sqrt CP * sz) * (Δ j * a j) +
        (rrow * Real.sqrt mhi * Real.sqrt CP * sw) * (Δ j * a' j) + (rsm * CP * P) * Δ j +
        (Ng ^ 8 * K4 * P) * E j + (2 * Real.sqrt δ * c3 * sz) * (Δ j * Real.sqrt (I j)) +
        (4 * Real.sqrt δ) * (Δ j * (Real.sqrt (I j) * Real.sqrt (I' j))) +
        (2 * Real.sqrt δ * c3 * sw) * (Δ j * Real.sqrt (I' j)) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    have hΔ := hΔ0 j hj'
    have hsΔ := Real.sqrt_nonneg (Δ j)
    have hsΔδ : Real.sqrt (Δ j) ≤ Real.sqrt δ := Real.sqrt_le_sqrt (hΔδ j hj')
    have hsΔ1 : Real.sqrt (Δ j) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hΔ1 j hj')
    have hsI := Real.sqrt_nonneg (I j)
    have hsI' := Real.sqrt_nonneg (I' j)
    have haj := ha0 j hj'
    have ha'j := ha'0 j hj'
    have hbj := hb0 j hj'
    have hb'j := hb'0 j hj'
    rw [Real.sqrt_mul hΔ, Real.sqrt_mul hΔ]
    -- drift
    have d1 : a j * b' j ≤ a j * (Real.sqrt CP * sz) := mul_le_mul_of_nonneg_left (hb' j hj') haj
    have d2 : b j * a' j ≤ (Real.sqrt CP * sw) * a' j := mul_le_mul_of_nonneg_right (hb j hj') ha'j
    have d3 : b j * b' j ≤ (Real.sqrt CP * sw) * (Real.sqrt CP * sz) :=
      mul_le_mul (hb j hj') (hb' j hj') hb'j (by positivity)
    have d3' : (Real.sqrt CP * sw) * (Real.sqrt CP * sz) = CP * P := by
      rw [hP]; have := Real.mul_self_sqrt hCP; nlinarith
    have hdrift : Δ j * (rrow * (a j * a' j + Real.sqrt mhi * (a j * b' j + b j * a' j)) +
        rsm * b j * b' j) ≤ rrow * (Δ j * a j * a' j) +
          (rrow * Real.sqrt mhi * Real.sqrt CP * sz) * (Δ j * a j) +
          (rrow * Real.sqrt mhi * Real.sqrt CP * sw) * (Δ j * a' j) + (rsm * CP * P) * Δ j := by
      have k1 := mul_le_mul_of_nonneg_left (add_le_add d1 d2) (mul_nonneg hΔ (mul_nonneg hrr hsm))
      have k2 := mul_le_mul_of_nonneg_left (d3.trans d3'.le) (mul_nonneg hΔ hrs)
      nlinarith
    -- error
    have h4 : 0 ≤ Ng ^ 4 := by positivity
    have o1 : 2 * Ng ^ 4 * a j + 8 * Ng ^ 4 * b j ≤
        Ng ^ 4 * (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) * sw := by
      have k1 := mul_le_mul_of_nonneg_left (ha j hj') (show 0 ≤ 2 * Ng ^ 4 by positivity)
      have k2 := mul_le_mul_of_nonneg_left (hb j hj') (show 0 ≤ 8 * Ng ^ 4 by positivity)
      have e : Ng ^ 4 * (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) * sw =
        2 * Ng ^ 4 * (Real.sqrt (2 * CA) * sw) + 8 * Ng ^ 4 * (Real.sqrt CP * sw) := by ring
      rw [e]; linarith
    have o2 : 2 * Ng ^ 4 * a' j + 8 * Ng ^ 4 * b' j ≤
        Ng ^ 4 * (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) * sz := by
      have k1 := mul_le_mul_of_nonneg_left (ha' j hj') (show 0 ≤ 2 * Ng ^ 4 by positivity)
      have k2 := mul_le_mul_of_nonneg_left (hb' j hj') (show 0 ≤ 8 * Ng ^ 4 by positivity)
      have e : Ng ^ 4 * (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) * sz =
        2 * Ng ^ 4 * (Real.sqrt (2 * CA) * sz) + 8 * Ng ^ 4 * (Real.sqrt CP * sz) := by ring
      rw [e]; linarith
    have herr : E j * ((2 * Ng ^ 4 * a j + 8 * Ng ^ 4 * b j) *
        (2 * Ng ^ 4 * a' j + 8 * Ng ^ 4 * b' j)) ≤ (Ng ^ 8 * K4 * P) * E j := by
      have hp := mul_le_mul o1 o2 (by positivity) (by positivity)
      have e : Ng ^ 4 * (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) * sw *
          (Ng ^ 4 * (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) * sz) = Ng ^ 8 * K4 * P := by
        rw [hK4, hP]; ring
      rw [e] at hp
      have := mul_le_mul_of_nonneg_left hp (hE0 j hj')
      linarith
    -- quadratic drift
    have n1 : 2 * a' j + Real.sqrt (Cdisp * mhi) * b' j ≤ c3 * sz := by
      have := ha' j hj'
      have := mul_le_mul_of_nonneg_left (hb' j hj') hsCd
      have e : c3 * sz = 2 * (Real.sqrt (2 * CA) * sz) +
        Real.sqrt (Cdisp * mhi) * (Real.sqrt CP * sz) := by rw [hc3]; ring
      rw [e]; linarith
    have n2 : 2 * a j + Real.sqrt (Cdisp * mhi) * b j ≤ c3 * sw := by
      have := ha j hj'
      have := mul_le_mul_of_nonneg_left (hb j hj') hsCd
      have e : c3 * sw = 2 * (Real.sqrt (2 * CA) * sw) +
        Real.sqrt (Cdisp * mhi) * (Real.sqrt CP * sw) := by rw [hc3]; ring
      rw [e]; linarith
    have q1 : Δ j * Real.sqrt (Δ j) ≤ Real.sqrt δ * Δ j := by
      have := mul_le_mul_of_nonneg_left hsΔδ hΔ; linarith
    have q2 : Δ j * (Real.sqrt (Δ j) * Real.sqrt (Δ j)) ≤ Real.sqrt δ * Δ j := by
      have := mul_le_mul hsΔδ hsΔ1 hsΔ hsδ
      have := mul_le_mul_of_nonneg_left this hΔ
      linarith
    have hmesh : Δ j * (2 * (Real.sqrt (Δ j) * Real.sqrt (I j)) *
        ((2 * a' j + Real.sqrt (Cdisp * mhi) * b' j) + 2 * (Real.sqrt (Δ j) * Real.sqrt (I' j))) +
        2 * (2 * a j + Real.sqrt (Cdisp * mhi) * b j) * (Real.sqrt (Δ j) * Real.sqrt (I' j))) ≤
        (2 * Real.sqrt δ * c3 * sz) * (Δ j * Real.sqrt (I j)) +
        (4 * Real.sqrt δ) * (Δ j * (Real.sqrt (I j) * Real.sqrt (I' j))) +
        (2 * Real.sqrt δ * c3 * sw) * (Δ j * Real.sqrt (I' j)) := by
      have m1 := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 2 * (Δ j * Real.sqrt (Δ j)) *
        Real.sqrt (I j) by positivity)
      have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 2 * (Δ j * Real.sqrt (Δ j)) *
        Real.sqrt (I' j) by positivity)
      have m3 := mul_le_mul_of_nonneg_right q1 (show 0 ≤ 2 * c3 * sz * Real.sqrt (I j) by
        positivity)
      have m4 := mul_le_mul_of_nonneg_right q1 (show 0 ≤ 2 * c3 * sw * Real.sqrt (I' j) by
        positivity)
      have m5 := mul_le_mul_of_nonneg_right q2 (show 0 ≤ 4 * Real.sqrt (I j) *
        Real.sqrt (I' j) by positivity)
      have eL : Δ j * (2 * (Real.sqrt (Δ j) * Real.sqrt (I j)) *
          ((2 * a' j + Real.sqrt (Cdisp * mhi) * b' j) +
            2 * (Real.sqrt (Δ j) * Real.sqrt (I' j))) +
          2 * (2 * a j + Real.sqrt (Cdisp * mhi) * b j) * (Real.sqrt (Δ j) * Real.sqrt (I' j))) =
          2 * (Δ j * Real.sqrt (Δ j)) * Real.sqrt (I j) *
              (2 * a' j + Real.sqrt (Cdisp * mhi) * b' j) +
            Δ j * (Real.sqrt (Δ j) * Real.sqrt (Δ j)) * (4 * Real.sqrt (I j) * Real.sqrt (I' j)) +
            2 * (Δ j * Real.sqrt (Δ j)) * Real.sqrt (I' j) *
              (2 * a j + Real.sqrt (Cdisp * mhi) * b j) := by ring
      have eR : (2 * Real.sqrt δ * c3 * sz) * (Δ j * Real.sqrt (I j)) +
          (4 * Real.sqrt δ) * (Δ j * (Real.sqrt (I j) * Real.sqrt (I' j))) +
          (2 * Real.sqrt δ * c3 * sw) * (Δ j * Real.sqrt (I' j)) =
          Real.sqrt δ * Δ j * (2 * c3 * sz * Real.sqrt (I j)) +
            Real.sqrt δ * Δ j * (4 * Real.sqrt (I j) * Real.sqrt (I' j)) +
            Real.sqrt δ * Δ j * (2 * c3 * sw * Real.sqrt (I' j)) := by ring
      have e1 : 2 * (Δ j * Real.sqrt (Δ j)) * Real.sqrt (I j) * (c3 * sz) =
          Δ j * Real.sqrt (Δ j) * (2 * c3 * sz * Real.sqrt (I j)) := by ring
      have e2 : 2 * (Δ j * Real.sqrt (Δ j)) * Real.sqrt (I' j) * (c3 * sw) =
          Δ j * Real.sqrt (Δ j) * (2 * c3 * sw * Real.sqrt (I' j)) := by ring
      rw [eL, eR]
      rw [e1] at m1
      rw [e2] at m2
      linarith
    linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the sums
  have s1 : ∑ j ∈ Finset.range t, Δ j * a j * a' j ≤ 6 * CA * P := by
    refine (testsDetSteps_csΔ t Δ a a' hΔ0).trans ?_
    have := mul_le_mul (Real.sqrt_le_sqrt hΔa) (Real.sqrt_le_sqrt hΔa') (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    refine this.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 6 * CA by positivity) Aw,
      Real.sqrt_mul (show (0 : ℝ) ≤ 6 * CA by positivity) Az,
      show Real.sqrt (6 * CA) * Real.sqrt Aw * (Real.sqrt (6 * CA) * Real.sqrt Az) =
        (Real.sqrt (6 * CA) * Real.sqrt (6 * CA)) * (Real.sqrt Aw * Real.sqrt Az) by ring,
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 6 * CA by positivity)]
  have hsS : Real.sqrt S ≤ 2 * Real.sqrt N := by
    calc Real.sqrt S ≤ Real.sqrt (4 * N) := Real.sqrt_le_sqrt hS
      _ = 2 * Real.sqrt N := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have s2 : ∀ (x : ℕ → ℝ) (A : ℝ), 0 ≤ A → ∑ j ∈ Finset.range t, Δ j * x j ^ 2 ≤ 6 * CA * A →
      ∑ j ∈ Finset.range t, Δ j * x j ≤ 2 * Real.sqrt N * Real.sqrt (6 * CA) * Real.sqrt A :=
    fun x A hA hx => by
    have h := testsDetSteps_csΔ t Δ (fun _ => 1) x hΔ0
    simp only [one_pow, mul_one] at h
    rw [hsum] at h
    have h2 := mul_le_mul hsS (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sqrt_mul (by positivity)] at h2
    have e : ∑ j ∈ Finset.range t, Δ j * x j = ∑ j ∈ Finset.range t, Δ j * 1 * x j := by
      simp
    rw [e]; nlinarith
  have s2w := s2 a Aw hAw hΔa
  have s2z := s2 a' Az hAz hΔa'
  have s4 : ∀ (x : ℕ → ℝ) (A : ℝ), (∀ j < t, 0 ≤ x j) → ∑ j ∈ Finset.range t, x j ≤ A →
      ∑ j ∈ Finset.range t, Δ j * Real.sqrt (x j) ≤ S * Real.sqrt A := fun x A hx0 hx => by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range t) Δ (fun j => Real.sqrt (x j))
    have e : ∀ j ∈ Finset.range t, Real.sqrt (x j) ^ 2 = x j := fun j hj =>
      Real.sq_sqrt (hx0 j (Finset.mem_range.1 hj))
    rw [Finset.sum_congr rfl e] at h
    have hΔ2 : ∑ j ∈ Finset.range t, Δ j ^ 2 ≤ S ^ 2 := by
      calc ∑ j ∈ Finset.range t, Δ j ^ 2 ≤ ∑ j ∈ Finset.range t, S * Δ j :=
            Finset.sum_le_sum fun j hj => by
              have := hΔS j (Finset.mem_range.1 hj); have := hΔ0 j (Finset.mem_range.1 hj)
              nlinarith
        _ = S ^ 2 := by rw [← Finset.mul_sum, hsum]; ring
    have h1 : Real.sqrt (∑ j ∈ Finset.range t, Δ j ^ 2) ≤ S := by
      rw [← Real.sqrt_sq hS0]; exact Real.sqrt_le_sqrt hΔ2
    have h2 := mul_le_mul h1 (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _) hS0
    linarith
  have s4w := s4 I Aw hI0 hI
  have s4z := s4 I' Az hI'0 hI'
  have s5 : ∑ j ∈ Finset.range t, Δ j * (Real.sqrt (I j) * Real.sqrt (I' j)) ≤ S * P := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range t) (fun j => Real.sqrt (I j))
      (fun j => Real.sqrt (I' j))
    have e : ∀ (x : ℕ → ℝ), (∀ j < t, 0 ≤ x j) →
        ∀ j ∈ Finset.range t, Real.sqrt (x j) ^ 2 = x j := fun x hx j hj =>
      Real.sq_sqrt (hx j (Finset.mem_range.1 hj))
    rw [Finset.sum_congr rfl (e I hI0), Finset.sum_congr rfl (e I' hI'0)] at h
    have h2 := mul_le_mul (Real.sqrt_le_sqrt hI) (Real.sqrt_le_sqrt hI') (Real.sqrt_nonneg _)
      hsw0
    calc ∑ j ∈ Finset.range t, Δ j * (Real.sqrt (I j) * Real.sqrt (I' j))
        ≤ ∑ j ∈ Finset.range t, S * (Real.sqrt (I j) * Real.sqrt (I' j)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hΔS j
            (Finset.mem_range.1 hj)) (by positivity)
      _ = S * ∑ j ∈ Finset.range t, Real.sqrt (I j) * Real.sqrt (I' j) := by
          rw [Finset.mul_sum]
      _ ≤ S * P := mul_le_mul_of_nonneg_left (h.trans h2) hS0
  -- assembly
  have hsN : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
  have hN0 : 0 ≤ N := by linarith
  have hs6 := Real.sqrt_nonneg (6 * CA)
  have A1 := mul_le_mul_of_nonneg_left s1 hrr
  have A2 := mul_le_mul_of_nonneg_left s2w (show 0 ≤ rrow * Real.sqrt mhi * Real.sqrt CP * sz by
    positivity)
  have A3 := mul_le_mul_of_nonneg_left s2z (show 0 ≤ rrow * Real.sqrt mhi * Real.sqrt CP * sw by
    positivity)
  have A4 := mul_le_mul_of_nonneg_left hS
    (show 0 ≤ rsm * CP * P by positivity)
  have A6 := mul_le_mul_of_nonneg_left s4w (show 0 ≤ 2 * Real.sqrt δ * c3 * sz by positivity)
  have A7 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ 4 * Real.sqrt δ by positivity)
  have A8 := mul_le_mul_of_nonneg_left s4z (show 0 ≤ 2 * Real.sqrt δ * c3 * sw by positivity)
  have B1 : rrow * (6 * CA * P) ≤ rrow * (6 * CA * P) * Real.sqrt N := by
    have : 0 ≤ rrow * (6 * CA * P) := by positivity
    nlinarith
  rw [hsum]
  have eA2 : rrow * Real.sqrt mhi * Real.sqrt CP * sz *
      (2 * Real.sqrt N * Real.sqrt (6 * CA) * sw) =
      2 * rrow * Real.sqrt mhi * Real.sqrt CP * Real.sqrt (6 * CA) * Real.sqrt N * P := by
    rw [hP]; ring
  have eA3 : rrow * Real.sqrt mhi * Real.sqrt CP * sw *
      (2 * Real.sqrt N * Real.sqrt (6 * CA) * sz) =
      2 * rrow * Real.sqrt mhi * Real.sqrt CP * Real.sqrt (6 * CA) * Real.sqrt N * P := by
    rw [hP]; ring
  rw [eA2] at A2
  rw [eA3] at A3
  have eA6 : 2 * Real.sqrt δ * c3 * sz * (S * sw) = 2 * Real.sqrt δ * c3 * S * P := by
    rw [hP]; ring
  have eA8 : 2 * Real.sqrt δ * c3 * sw * (S * sz) = 2 * Real.sqrt δ * c3 * S * P := by
    rw [hP]; ring
  rw [eA6] at A6
  rw [eA8] at A8
  have hgoal : rrow * (6 * CA * P) * Real.sqrt N +
      2 * (2 * rrow * Real.sqrt mhi * Real.sqrt CP * Real.sqrt (6 * CA) * Real.sqrt N * P) +
      rsm * CP * P * (4 * N) + Ng ^ 8 * K4 * P * (∑ j ∈ Finset.range t, E j) +
      2 * (2 * Real.sqrt δ * c3 * S * P) + 4 * Real.sqrt δ * (S * P) =
      (rrow * (6 * CA + 4 * Real.sqrt mhi * Real.sqrt CP * Real.sqrt (6 * CA)) * Real.sqrt N +
        rsm * (4 * CP) * N + Real.sqrt δ * S * (4 * c3 + 4) +
        Ng ^ 8 * (∑ j ∈ Finset.range t, E j) * K4) * P := by ring
  rw [← hgoal]
  linarith

end StepSum

/-! ### Restriction of the track hypotheses to an earlier node -/

section Restrict

variable {l : ℕ} [NeZero l]

/-- The basic data up to `k` give the basic data up to `t ≤ k`. -/
theorem testsDetSteps_basic_le (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ} {k t : ℕ}
    (hs : ∀ j < k, T.s j < T.s (j + 1)) (htk : t ≤ k)
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) :
    T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t := by
  obtain ⟨hM, hmass, hℓ0, hℓk, hG, hJ0, hJ60⟩ := hB
  refine ⟨fun j hj => hM j (hj.trans htk), fun j hj => hmass j (hj.trans htk), hℓ0, ?_, hG,
    hJ0, hJ60⟩
  have hm : 0 < m := by
    by_contra h
    have : ellAt m (T.s 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.exp_pos _).le
    linarith
  have hst := testsDetSteps_mono T hs t k htk le_rfl
  refine le_trans ?_ hℓk
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm.le

/-- The returns reached by node `k` give those reached by node `t ≤ k`. -/
theorem testsDetSteps_returns_le (T : Track l) {m κm κp d₀ Λ : ℝ} {lam : ℕ → ℝ} {k t : ℕ}
    (htk : t ≤ k) (hR : T.Returns m κm κp d₀ Λ lam k) : T.Returns m κm κp d₀ Λ lam t := by
  classical
  obtain ⟨h1, h2, h3⟩ := hR
  refine ⟨fun j hj h0 hjt => h1 j hj h0 (hjt.trans htk), h2, le_trans ?_ h3⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j hj _ => ?_)
  · simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1, hj.2.2.trans htk⟩
  · simp only [Finset.mem_filter] at hj
    have hr := (h1 j hj.1 hj.2.1 hj.2.2).2.1 ((T.grid j).cell 0)
    exact (Real.sqrt_nonneg _).trans hr

/-- The energy of the incoming data is nonnegative under the basic data. -/
theorem testsDetSteps_energy_nonneg (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ} {k : ℕ}
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) (hb : 0 < bin) (f : Site l → ℝ) :
    0 ≤ (T.dat 0).energy f := by
  obtain ⟨G, -, hG⟩ := hB.2.2.2.2.1
  have hc := ((hB.1 0 (Nat.zero_le _)).1.1)
  have hform : 0 ≤ G.form (T.dat 0).c f := by
    unfold CellGrid.form
    refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))
      (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  exact (mul_nonneg hb.le hform).trans (hG f).1

end Restrict

end Anderson2D.Spatial
