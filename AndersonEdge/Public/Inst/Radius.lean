module

public import AndersonEdge.Public.Radius

/-!
# Nondegenerate instances of the conditional law of the radius

Instances for (2.9) [eq:C] of Theorem 2 [th:law] with the conditional sample mean,
§70.4 [ss:conditional:4]: the lower edge, a torus of odd side, the window `[-1/2, 1/2]` with two
different energies at its ends, `β = 1/160`, and the test `max (min x 1) (-1)`, which is not
constant. The two internal premises of the statements stay premises.
-/

@[expose] public section

-- the file has examples only
set_option linter.privateModule false

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge.Inst

/-! ### The test and the window -/

/-- The test `max (min x 1) (-1)` is bounded by one. -/
private theorem radius_inst_clamp_le (x : ℝ) : |max (min x 1) (-1)| ≤ 1 :=
  abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

/-- The test `max (min x 1) (-1)` has Lipschitz constant one. -/
private theorem radius_inst_clamp_lip : LipschitzWith 1 fun x : ℝ => max (min x 1) (-1) :=
  (LipschitzWith.id.min_const 1).max_const (-1)

/-- The test is not constant. -/
example : max (min (1 / 2 : ℝ) 1) (-1) = 1 / 2 ∧ max (min (3 : ℝ) 1) (-1) = 1 := by
  constructor <;> norm_num

/-- The window `[-1/2, 1/2]` has positive length at most two. -/
private theorem radius_inst_window : 0 < volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ∧
    volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ≠ ∞ ∧
    volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ≤ 2 := by
  rw [Real.volume_Icc]; norm_num

/-! ### The record point -/

/-- For every strip `b₀ log L` and every threshold `L₀` there are a mesh and an odd side with
`L ≥ L₀` such that the strip contains `[-1/2, 1/2]`. -/
private theorem radius_inst_point {b₀ : ℝ} (hb : 0 < b₀) (L₀ : ℝ) :
    ∃ (lam : ℝ) (l : ℕ) (_ : NeZero l), 0 < lam ∧ Odd l ∧ L₀ ≤ min lam⁻¹ (l * lam) ∧
      1 < min lam⁻¹ (l * lam) ∧ 1 / 2 ≤ b₀ * Real.log (min lam⁻¹ (l * lam)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ (Real.exp (1 / (2 * b₀))) := ⟨_, rfl⟩
  have L0 : 1 < L := by rw [hL]; exact lt_max_of_lt_right (Real.one_lt_exp_iff.2 (by positivity))
  have hm : L ≤ min (L⁻¹)⁻¹ ((2 * ⌈L ^ 2⌉₊ + 1 : ℕ) * L⁻¹) := by
    refine le_min (by rw [inv_inv]) ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    have := Nat.le_ceil (L ^ 2)
    push_cast
    nlinarith [sq_nonneg L]
  refine ⟨L⁻¹, 2 * ⌈L ^ 2⌉₊ + 1, ⟨by omega⟩, by positivity, ⟨_, rfl⟩,
    ((le_max_left _ _).trans hL.ge).trans hm, L0.trans_le hm, ?_⟩
  have h1 : 1 / (2 * b₀) ≤ Real.log (min (L⁻¹)⁻¹ ((2 * ⌈L ^ 2⌉₊ + 1 : ℕ) * L⁻¹)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact ((le_max_right _ _).trans hL.ge).trans hm
  calc (1 / 2 : ℝ) = b₀ * (1 / (2 * b₀)) := by field_simp
    _ ≤ _ := by gcongr

/-- All hypotheses of `condCurve_dist` and `condMean_near` at one point: one mesh, one odd side,
the window `[-1/2, 1/2]`, the bounds of §70 [conditional] and the range of `R = L^α`. -/
private theorem radius_inst_record (hL : LastTest) (hG : GrowTest) {C₃ A : ℝ} (hC₃ : 0 < C₃)
    (hA : 1 ≤ A) : ∃ (C R lam : ℝ) (l : ℕ) (_ : NeZero l), 0 < lam ∧ Odd l ∧ lam ≤ R ^ (-A) ∧
      R ≤ l * lam ∧ (∀ v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), Real.exp (C₃ * (1 + |v|)) ≤ R) ∧
      CondBounds C (1 / 160 / 100) (-1) lam (Set.Icc (-(1 / 2)) (1 / 2)) l := by
  obtain ⟨b, hb, HS⟩ := sample_strip hL hG
  obtain ⟨D₀, HB⟩ := sample_bounds
  obtain ⟨s₀, C, -, hC, HB⟩ := HB (1 / 160) D₀ (by norm_num) (by norm_num) le_rfl
  obtain ⟨b₁, L₁, hb₁, -, HW⟩ := window_log hb HS (β := 1 / 160) (D := D₀) (by norm_num)
    (by norm_num)
  obtain ⟨α, η, b₂, L₂, -, -, -, hb₂, -, HR⟩ := radius_rows (H := 1) (C₀ := 1) (C := C)
    (d := 1 / 160 / 100) hC₃ hA le_rfl one_pos (by linarith) (by norm_num)
  obtain ⟨lam, l, nz, h1, h2, h3, h4, h5⟩ :=
    radius_inst_point (lt_min hb₁ hb₂) (max (max L₁ L₂) s₀)
  set L := min lam⁻¹ (l * lam) with hLdef
  have log0 : 0 < Real.log L := Real.log_pos h4
  have p1 : 1 / 2 ≤ b₁ * Real.log L := h5.trans (by gcongr; exact min_le_left _ _)
  have p2 : 1 / 2 ≤ b₂ * Real.log L := h5.trans (by gcongr; exact min_le_right _ _)
  simp only [max_le_iff] at h3
  obtain ⟨u, w, W⟩ := HW lam h1 (-1) (.inr rfl) l h3.1.1 (Set.Icc (-(1 / 2)) (1 / 2))
    Set.ordConnected_Icc radius_inst_window.1 radius_inst_window.2.2
    (Set.Icc_subset_Icc (neg_le_neg p1) p1)
  obtain ⟨r1, r2, r3, -⟩ := HR L lam (l * lam) h3.1.2 h1
    (by rw [← inv_inv lam]; exact inv_anti₀ (by linarith) (min_le_left _ _)) (min_le_right _ _)
  exact ⟨C, L ^ α, lam, l, nz, h1, h2, r1, r2, fun v hv => r3 v ((abs_le.2 hv).trans p2),
    HB _ _ _ _ _ l W (h3.2.trans (min_le_right _ _))⟩

/-! ### The four statements -/

/-- `condCurve_dist` at the record point, with the constant of the bounds of §70 [conditional]. -/
example (hL : LastTest) (hG : GrowTest) : ∃ (C lam : ℝ) (l : ℕ) (_ : NeZero l) (Λ : Measure Curve),
    0 < lam ∧ Odd l ∧ CondBounds C (1 / 160 / 100) (-1) lam (Set.Icc (-(1 / 2)) (1 / 2)) l ∧
    IsProbabilityMeasure Λ ∧
    IsProbabilityMeasure (mixLaw (curveKernel (-1) lam l) (Set.Icc (-(1 / 2)) (1 / 2))) ∧
    blDist Λ (mixLaw (curveKernel (-1) lam l) (Set.Icc (-(1 / 2)) (1 / 2))) ≤
      C * (l * lam) ^ (-(1 / 160 / 100 / 2) : ℝ) := by
  obtain ⟨C, R, lam, l, nz, h1, h2, -, -, -, B⟩ := radius_inst_record hL hG one_pos le_rfl
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  obtain ⟨Λ, h⟩ := exists_condMark (l := l) hM
    ((measurableSet_branchSet_iff (.inr rfl) h1 (Set.Icc (-(1 / 2)) (1 / 2))).2 measurableSet_Icc)
    (by
      rw [volume_branchSet (.inr rfl) h1]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' radius_inst_window.1.ne')
    (measurable_torusCurve h1) fun ψ c hc => torusCurve_congr _ fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  exact ⟨C, lam, l, nz, Λ, h1, h2, B, h.1,
    condCurve_dist (.inr rfl) h1 measurableSet_Icc radius_inst_window.1 B h⟩

/-- `condMean_near` at the record point, with the constant of the bounds of §70 [conditional]. -/
example (hL : LastTest) (hG : GrowTest) : ∃ (C R H C₀ lam : ℝ) (l : ℕ) (_ : NeZero l),
    0 < lam ∧ Odd l ∧ CondBounds C (1 / 160 / 100) (-1) lam (Set.Icc (-(1 / 2)) (1 / 2)) l ∧
    |condMean l (invDisorder lam) (branchSet (-1) lam (Set.Icc (-(1 / 2)) (1 / 2)))
        (fun r => max (min (lam * r) 1) (-1)) -
        ∫ F, max (min F.hit 1) (-1) ∂mixLaw limitLaw (Set.Icc (-(1 / 2)) (1 / 2))| ≤
      2 * lam + C₀ * (R⁻¹ + R ^ (1 + H) * (C * (l * lam) ^ (-(1 / 160 / 100 / 2) : ℝ))) := by
  obtain ⟨C₃, A, H, C₀, h3, hA, -, -, K⟩ := condMean_near hL hG
  obtain ⟨C, R, lam, l, nz, h1, h2, r1, r2, r3, B⟩ :=
    radius_inst_record hL hG (show 0 < C₃ by linarith) hA
  exact ⟨C, R, H, C₀, lam, l, nz, h1, h2, B, K C _ (-1) lam R _ l (.inr rfl) h1 r1 r2
    measurableSet_Icc radius_inst_window.1 radius_inst_window.2.1 r3 B
    (fun x => max (min x 1) (-1)) radius_inst_clamp_le radius_inst_clamp_lip⟩

/-- `radius_rows` at `C₃ = 3`, `A = 2`, `H = 1`, `C₀ = 4`, `C = 5`, `d = 1/2`, where `α = 1/400`:
the scale and the error for some `L > 1`, at the mesh `L⁻¹` and the side `2 L`. -/
example : ∃ η L : ℝ, 0 < η ∧ 1 < L ∧ L⁻¹ ≤ (L ^ (1 / 400 : ℝ)) ^ (-2 : ℝ) ∧
    L ^ (1 / 400 : ℝ) ≤ 2 * L ∧ Real.exp (3 * (1 + |(0 : ℝ)|)) ≤ L ^ (1 / 400 : ℝ) ∧
    2 * L⁻¹ + 4 * ((L ^ (1 / 400 : ℝ))⁻¹ +
      (L ^ (1 / 400 : ℝ)) ^ (1 + 1 : ℝ) * (5 * (2 * L) ^ (-(1 / 2 / 2) : ℝ))) ≤ L ^ (-η) := by
  obtain ⟨α, η, b, L, h, -, h1, h2, h3, K⟩ := radius_rows (C₃ := 3) (A := 2) (H := 1) (C₀ := 4)
    (C := 5) (d := 1 / 2) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  have ha : α = 1 / 400 := by rw [h]; norm_num
  subst ha
  obtain ⟨k1, k2, k3, k4⟩ := K L L⁻¹ (2 * L) le_rfl (by positivity) le_rfl (by linarith)
  have hlog := Real.log_pos h3
  exact ⟨η, L, h1, h3, k1, k2, k3 0 (by rw [abs_zero]; positivity), k4⟩

/-- `condLaw_of` for the density of Theorem 3 [th:density], at the lower edge on a torus of odd
side with `L` above the threshold of the statement. -/
example (hL : LastTest) (hG : GrowTest) :
    ∃ (ρ : ℝ → ℝ) (η lam : ℝ) (l : ℕ) (_ : NeZero l), IsEdgeDensity ρ ∧ 0 < η ∧ 0 < lam ∧ Odd l ∧
    1 < min lam⁻¹ (l * lam) ∧
    |condMean l (invDisorder lam) (branchSet (-1) lam (Set.Icc (-(1 / 2)) (1 / 2)))
        (fun r => max (min (lam * r) 1) (-1)) -
        (∫ v in Set.Icc (-(1 / 2) : ℝ) (1 / 2), ρ v *
          ∫ x, max (min (x : ℝ) 1) (-1) ∂(radiusLaw v : Measure (Set.Ioi (0 : ℝ)))) /
          ∫ v in Set.Icc (-(1 / 2) : ℝ) (1 / 2), ρ v| ≤ (min lam⁻¹ (l * lam)) ^ (-η) := by
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  obtain ⟨b₀, η, L₀, hb, hη, -, K⟩ := condLaw_of hL hG hρ
  obtain ⟨lam, l, nz, h1, h2, h3, h4, h5⟩ := radius_inst_point hb L₀
  exact ⟨ρ, η, lam, l, nz, hρ, hη, h1, h2, h4, K lam h1 (-1) (.inr rfl) l h3 _
    Set.ordConnected_Icc radius_inst_window.1 radius_inst_window.2.2
    (Set.Icc_subset_Icc (neg_le_neg h5) h5) (fun x => max (min x 1) (-1)) radius_inst_clamp_le
    radius_inst_clamp_lip⟩

end AndersonEdge.Inst
