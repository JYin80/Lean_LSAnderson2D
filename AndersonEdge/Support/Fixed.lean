module

public import AndersonEdge.Strip.Main
public import AndersonEdge.Volume.Limit

/-!
# Accuracy at a fixed energy

(71.2) [disp:support:2]: at a fixed energy the kernels of the tori converge to the kernel of the
plane with the error `e^{-√s}`, from the comparison of two tori with the error parameter `e^{√R}`
and the summation over doubled sides, §71.1 [ss:support:1].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- `R ≤ e^{√R}`: the error parameter of §71.1 [ss:support:1] is at least the comparison size. -/
private theorem fixed_le_exp_sqrt {R : ℝ} (hR : 0 ≤ R) : R ≤ Real.exp (Real.sqrt R) := by
  set x := Real.sqrt R with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have h1 : x ≤ Real.exp (x / 2) := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x / 2))
    nlinarith [sq_nonneg (x - 2)]
  calc R = x * x := (Real.mul_self_sqrt hR).symm
    _ ≤ Real.exp (x / 2) * Real.exp (x / 2) := mul_le_mul h1 h1 hx0 (Real.exp_pos _).le
    _ = Real.exp x := by rw [← Real.exp_add, add_halves]

/-- The comparison of two tori of comparable sides with error `e^{-4 √R}`, §71.1 [ss:support:1]. -/
theorem fixed_pair (hL : LastTest) (hG : GrowTest) (v : ℝ) : ∃ C h₀ R₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
    1 ≤ R₀ ∧ ∀ h R : ℝ, 0 < h → h ≤ h₀ → R₀ ≤ R → ∀ (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂],
      R / 2 ≤ l₁ * h → l₁ * h ≤ 4 * R → R / 2 ≤ l₂ * h → l₂ * h ≤ 4 * R →
      ∀ sg₁ sg₂, IsEdgeSign sg₁ → IsEdgeSign sg₂ → ∀ G : Curve → ℝ, IsBLTest G →
        |∫ F, G F ∂curveKernel sg₁ h l₁ v - ∫ F, G F ∂curveKernel sg₂ h l₂ v| ≤
          C * Real.exp (-(4 * Real.sqrt R)) := by
  obtain ⟨R₀, -, H1⟩ := volume_deriv
  obtain ⟨D', H1⟩ := H1 0 4
  obtain ⟨A, h₁, R₁, hA, hh₁, H2⟩ := strip_support hL hG v (1 / 200) D' (by norm_num)
  obtain ⟨C, hC, H1⟩ := H1 A hA
  refine ⟨C, min h₁ (1 / 20), max (max R₀ R₁) (max (2 * (|v| + 1)) 400), hC, by positivity,
    le_trans (by norm_num : (1 : ℝ) ≤ 400) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro h R hh hhh hR l₁ l₂ _ _ g1 g2 g3 g4 sg₁ sg₂ hsg₁ hsg₂ G hGt
  have b1 : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have b2 : R₁ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have b3 : 2 * (|v| + 1) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR400 : 400 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hh20 : h ≤ 1 / 20 := hhh.trans (min_le_right _ _)
  have hP := fixed_le_exp_sqrt (by linarith : (0 : ℝ) ≤ R)
  have far : ∀ {l : ℕ} [NeZero l] {sg : ℝ}, R / 2 ≤ l * h → IsEdgeSign sg →
      StripTail sg h R (Real.exp (Real.sqrt R)) v A D' l := by
    intro l _ sg hl hsg x y
    have hside : (Space.torus l (NeZero.pos l)).SideGE (R / (2 * h)) := by
      simp only [Space.SideGE]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have := H2 h R hh (hhh.trans (min_le_left _ _)) b2 sg hsg
      (Set.Icc (v - 1) (v + 1)) measurableSet_Icc
      (Set.Icc_subset_Icc (by linarith) (by linarith)) (Space.torus l (NeZero.pos l)) hside x y
    refine this.trans ?_
    gcongr ?_ * _
    beta_reduce
    by_cases hd : R / 200 ≤ h * torusDist x y
    · have hd' : 1 / 200 * R ≤ h * torusDist x y := by linarith
      simp only [hd, hd', ite_true, le_refl]
    · simp only [hd, ite_false, le_top]
  have key := H1 h R _ v l₁ l₂ ⟨hh, by linarith, by linarith, hP, g1, g2⟩
    ⟨hh, by linarith, by linarith, hP, g3, g4⟩ hh20 b1 (by linarith) sg₁ sg₂ hsg₁ hsg₂
    (far g1 hsg₁) (far g3 hsg₂) G hGt
  simp only [iteratedDeriv_zero] at key
  refine key.trans (le_of_eq ?_)
  rw [← Real.exp_mul]
  congr 2
  ring

/-- The `j`-th term of the sum over doubled sides, §71.1 [ss:support:1], is at most `2^{-j}` times
the target error. -/
private theorem fixed_exp_doubling {s : ℝ} (hs : 1 ≤ s) (j : ℕ) :
    Real.exp (-(4 * Real.sqrt (2 ^ j * s))) ≤ (1 / 2) ^ j * Real.exp (-Real.sqrt s) := by
  set y := Real.sqrt (2 ^ j * s) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have h1 : Real.sqrt s ≤ y := Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by norm_num)))
  have h2 : (2 : ℝ) ^ j ≤ y ^ 2 := by
    rw [hy, Real.sq_sqrt (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hs
  have h3 : y ^ 2 ≤ Real.exp (3 * y) := by
    have := Real.add_one_le_exp y
    calc y ^ 2 ≤ Real.exp y ^ 2 := by gcongr; linarith
      _ = Real.exp (2 * y) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-(3 * y)) ≤ (1 / 2) ^ j := by
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (h2.trans h3)
  calc _ = Real.exp (-(3 * y)) * Real.exp (-y) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul h4 (Real.exp_le_exp.2 (neg_le_neg h1)) (Real.exp_pos _).le (by positivity)

/-- The sum over doubled sides, §71.1 [ss:support:1]; the constant does not depend on the number of
doublings. -/
theorem fixed_double (hL : LastTest) (hG : GrowTest) (v : ℝ) : ∃ C h₀ s₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
    1 ≤ s₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ (l k : ℕ) [NeZero l] [NeZero (2 ^ k * l)], s₀ ≤ l * h →
      ∀ sg, IsEdgeSign sg → ∀ G : Curve → ℝ, IsBLTest G →
        |∫ F, G F ∂curveKernel sg h l v - ∫ F, G F ∂curveKernel sg h (2 ^ k * l) v| ≤
          C * Real.exp (-Real.sqrt (l * h)) := by
  obtain ⟨C, h₀, R₀, hC, hh₀, hR₀, H⟩ := fixed_pair hL hG v
  refine ⟨2 * C, h₀, R₀, by positivity, hh₀, hR₀, ?_⟩
  intro h hh hhh l k _ _ hs sg hsg G hG'
  have hs1 : 1 ≤ l * h := hR₀.trans hs
  suffices ∀ k : ℕ, ∀ _ : NeZero (2 ^ k * l),
      |∫ F, G F ∂curveKernel sg h l v - ∫ F, G F ∂curveKernel sg h (2 ^ k * l) v| ≤
        C * (2 - 2 * (1 / 2) ^ k) * Real.exp (-Real.sqrt (l * h)) by
    refine (this k inferInstance).trans ?_
    have : 0 ≤ C * (2 * (1 / 2) ^ k) * Real.exp (-Real.sqrt (l * h)) := by positivity
    linarith
  intro k
  induction k with
  | zero =>
    intro inst
    have e : 2 ^ 0 * l = l := by simp
    have : ∀ (n : ℕ) (_ : NeZero n), n = l → |∫ F, G F ∂curveKernel sg h l v -
        ∫ F, G F ∂curveKernel sg h n v| = 0 := by
      rintro n _ rfl
      simp
    rw [this _ inst e]
    simp
  | succ k ih =>
    intro inst
    have i1 : NeZero (2 ^ k * l) := ⟨by have := NeZero.ne l; positivity⟩
    have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have e1 : ((2 ^ k * l : ℕ) : ℝ) * h = 2 ^ k * (l * h) := by
      push_cast
      ring
    have e2 : ((2 ^ (k + 1) * l : ℕ) : ℝ) * h = 2 * (2 ^ k * (l * h)) := by
      push_cast
      ring
    have h0 : 0 ≤ (2 : ℝ) ^ k * (l * h) := by positivity
    have a := H h (2 ^ k * (l * h)) hh hhh (hs.trans (le_mul_of_one_le_left (by linarith) hp))
      (2 ^ k * l) (2 ^ (k + 1) * l) (by rw [e1]; linarith) (by rw [e1]; linarith)
      (by rw [e2]; linarith) (by rw [e2]; linarith) sg sg hsg hsg G hG'
    refine (abs_sub_le _ (∫ F, G F ∂curveKernel sg h (2 ^ k * l) v) _).trans
      ((add_le_add (ih i1) (a.trans (mul_le_mul_of_nonneg_left (fixed_exp_doubling hs1 k)
        hC.le))).trans (le_of_eq ?_))
    rw [pow_succ]
    ring

end AndersonEdge
