module

public import AndersonEdge.Assembly.ProbeGreen
public import AndersonEdge.Assembly.Upper
public import Anderson2D.Transmission.TwoCut

/-!
# Every side and both edges

§59.3 [sub:gaussian-3]: the two cuts and the interpolation from the reference side to every periodic
side, and (P) [eq:upper] from the marked decay.
-/

@[expose] public section

open MeasureTheory
open Anderson2D.Transmission Anderson2D.Sampling

noncomputable section

namespace AndersonEdge

/-- The two cuts and the interpolation of §59.3 [sub:gaussian-3]: the bound (59.7) [eq:C39] on the
reference side `N` gives the moment of order `1/2` on every side `l`, with the powers
`(2/5)(1/16) + (3/5)(3/8) = 1/4` of `M`. There is no hypothesis on the energy. -/
theorem last_step : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ M E C₁ : ℝ, 0 < M → 0 ≤ C₁ →
    ∀ (N : ℕ) [NeZero N], 48 ≤ N →
    (∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j →
      greenMoment M E (1 / 8) i j ≤ ENNReal.ofReal (C₁ * (N : ℝ) ^ (-(25 : ℝ)))) →
    A * C₁ * M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) ≤ 1 / 2 →
    ∀ (l : ℕ) [NeZero l] (x y : Site l), greenMoment M E (1 / 2) x y ≤ ENNReal.ofReal
      ((A * M ^ (1 / 16 : ℝ) *
        Real.exp (-(2 * Real.log 2) * (torusDist x y : ℝ) / N)) ^ (2 / 5 : ℝ) *
          (C * M ^ (3 / 8 : ℝ)) ^ (3 / 5 : ℝ)) := by
  obtain ⟨A, hA, h⟩ := twoCut_decay
  obtain ⟨C, hC, hu⟩ := greenMoment_le_uniform (v := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨A, C, hA, hC, fun M E C₁ hM hC₁ N _ hN href hs l _ x y => ?_⟩
  refine greenMoment_interpolate (by positivity) (by positivity)
    (h M E C₁ hM hC₁ N hN href hs l x y) ?_
  convert hu M hM E l x y using 4
  norm_num

/-- A bound on the lower integral of order `1/2` gives the three parts of (P) [eq:upper]: almost
sure invertibility, integrability and the bound. -/
theorem upperBound_of_moment {l : ℕ} [NeZero l] {M v c₀ C₀ : ℝ} (hM : 0 < M) (hC : 0 ≤ C₀)
    {x y : Site l} (h : greenMoment M v (1 / 2) x y ≤ ENNReal.ofReal (C₀ * M ^ (1 / 4 : ℝ) *
      Real.exp (-(c₀ * torusDist x y * Real.exp (-(C₀ * edgeU M v)))))) :
    UpperBound M v c₀ C₀ x y := by
  have h4 : √(√M) = M ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le]
    norm_num
  have he : -(c₀ * Real.exp (-(C₀ * edgeU M v))) * (torusDist x y : ℝ) /
      Real.exp (0 * Anderson2D.scale M v) =
        -(c₀ * torusDist x y * Real.exp (-(C₀ * edgeU M v))) := by
    rw [zero_mul, Real.exp_zero, div_one]
    ring
  have hb := greenBound_of_greenMoment (c := c₀ * Real.exp (-(C₀ * edgeU M v))) (C := C₀)
    (C₀ := 0) (x := x) (y := y) hM hC (by
      refine h.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [h4]
      exact congrArg (fun r => C₀ * M ^ (1 / 4 : ℝ) * Real.exp r) he.symm)
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨h1, h2, h3.trans_eq ?_⟩
  rw [h4]
  exact congrArg (fun r => C₀ * M ^ (1 / 4 : ℝ) * Real.exp r) he

/-- `K ≤ 4πu` and `log M ≤ K` for the two scales at a distance `4 − |E| ≥ 0` to the edge. -/
theorem edgeU_scales {M E : ℝ} (hM : 1 ≤ M) (hE : |E| ≤ 4) :
    Real.log M ≤ edgeScale M E ∧ 0 ≤ edgeU M E ∧ edgeU M E ≤ edgeScale M E ∧
      edgeScale M E ≤ 4 * Real.pi * edgeU M E := by
  have hπ := Real.pi_gt_three
  have h0 : 0 ≤ M * (4 - |E|) := mul_nonneg (by linarith) (by linarith)
  have hl : 0 ≤ Real.log M := Real.log_nonneg hM
  have h1 : Real.log M / (4 * Real.pi) ≤ Real.log M := div_le_self hl (by linarith)
  have h2 : 0 ≤ Real.log M / (4 * Real.pi) := by positivity
  have h3 : 4 * Real.pi * edgeU M E = 4 * Real.pi * (M * (4 - |E|)) + Real.log M := by
    unfold edgeU
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold edgeScale; linarith
  · unfold edgeU; linarith
  · unfold edgeU edgeScale; linarith
  · rw [h3]; unfold edgeScale; nlinarith

/-- **§59.3 [sub:gaussian-3]**: (P) [eq:upper] at both edges and on every side from the marked decay
on one even side for each `M` and `d`. -/
theorem upper_step : UpperStep := by
  intro h
  obtain ⟨C, CN, d₀, M₀, hC, hCN, hd₀, hM₀, h⟩ := h 100 (by norm_num)
  obtain ⟨Cg, hCg, hgreen⟩ := green_of_probe
  obtain ⟨A, Cu, hA, hCu, hlast⟩ := last_step
  have hπ := Real.pi_gt_three
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₁ : ℝ := Cg * C ^ (1 / 4 : ℝ) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set pre : ℝ := A ^ (2 / 5 : ℝ) * Cu ^ (3 / 5 : ℝ) with hpre
  set C₀ : ℝ := max (4 * Real.pi * CN) (max pre 1) with hC₀
  have hC₀1 : 4 * Real.pi * CN ≤ C₀ := le_max_left _ _
  have hC₀2 : pre ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀3 : 1 ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨d₀, 2 / 5 * Real.log 2, C₀, max M₀ (max 48 (2 * A * C₁)), hd₀, by positivity,
    by linarith, hM₀.trans (le_max_left _ _), fun M v hM hv0 hv1 l _ x y => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨hMa, hMb, hMc⟩ := hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨N, _, hNe, hN1, hN2, hdec⟩ := h M (4 - |v|) hMa hv0 hv1
  have hE : 4 - (4 - |v|) = |v| := by ring
  rw [hE] at hN1 hN2 hdec
  have hK : edgeScale M |v| = edgeScale M v := by unfold edgeScale; rw [abs_abs]
  rw [hK] at hN1 hN2
  obtain ⟨hs1, hs2, -, hs4⟩ := edgeU_scales hM1 (E := v) (by linarith)
  have hK0 : 0 ≤ edgeScale M v := (Real.log_nonneg hM1).trans hs1
  have hMN : M ≤ N := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hM0).symm
      _ ≤ Real.exp (CN * edgeScale M v) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ N := hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have h48 : 48 ≤ N := by exact_mod_cast hMb.trans hMN
  -- the reference bound at the upper edge, then at the edge of the sign of `v`
  have hne : ∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j → i ≠ j := by
    rintro i j hij rfl
    have h0 : torusDist i i = 0 := by simp [torusDist, cyclicDist]
    rw [h0, Nat.cast_zero] at hij
    linarith
  have hcomm : ∀ i j : Site N, torusDist i j = torusDist j i := fun i j => by
    simp only [torusDist, cyclicDist, min_comm]
  have href : ∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j →
      greenMoment M v (1 / 8) i j ≤ ENNReal.ofReal (C₁ * (N : ℝ) ^ (-(25 : ℝ))) := by
    intro i j hij
    rw [hcomm] at hij
    have h1 := hgreen M |v| C hM0 hC.le N hMN j i (hne j i hij) (hdec j i hij)
    rcases abs_choice v with hv | hv
    · rwa [hv] at h1
    · rwa [hv, greenMoment_neg hNe hM0] at h1
  have hsmall : A * C₁ * M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) ≤ 1 / 2 := by
    have h1 : M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) ≤ M⁻¹ := by
      calc M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ))
          ≤ M ^ (1 / 16 : ℝ) * M ^ (-(23 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_nonpos hM0 hMN (by norm_num)
        _ = M ^ (-(367 / 16) : ℝ) := by rw [← Real.rpow_add hM0]; norm_num
        _ ≤ M ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = M⁻¹ := Real.rpow_neg_one M
    calc A * C₁ * M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ))
        = A * C₁ * (M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ))) := by ring
      _ ≤ A * C₁ * M⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hM0]
        linarith
  refine upperBound_of_moment hM0 (by linarith) ((hlast M v C₁ hM0 hC₁0.le N h48 href hsmall l x
    y).trans (ENNReal.ofReal_le_ofReal ?_))
  set r : ℝ := (torusDist x y : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hpow : (A * M ^ (1 / 16 : ℝ) * Real.exp (-(2 * Real.log 2) * r / N)) ^ (2 / 5 : ℝ) *
      (Cu * M ^ (3 / 8 : ℝ)) ^ (3 / 5 : ℝ) =
        pre * M ^ (1 / 4 : ℝ) * Real.exp (-(4 / 5 * Real.log 2) * r / N) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow hA.le (by positivity),
      Real.mul_rpow hCu.le (by positivity), ← Real.rpow_mul hM0.le, ← Real.rpow_mul hM0.le,
      ← Real.exp_mul]
    have h1 : M ^ (1 / 4 : ℝ) = M ^ (1 / 16 * (2 / 5) : ℝ) * M ^ (3 / 8 * (3 / 5) : ℝ) := by
      rw [← Real.rpow_add hM0]; norm_num
    have h2 : -(2 * Real.log 2) * r / N * (2 / 5) = -(4 / 5 * Real.log 2) * r / N := by ring
    rw [h1, h2, hpre]
    ring
  rw [hpow]
  have hexp : Real.exp (-(4 / 5 * Real.log 2) * r / N) ≤
      Real.exp (-(2 / 5 * Real.log 2 * r * Real.exp (-(C₀ * edgeU M v)))) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (N : ℝ) ≤ 2 * Real.exp (C₀ * edgeU M v) := by
      refine hN2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
      calc CN * edgeScale M v ≤ CN * (4 * Real.pi * edgeU M v) := by gcongr
        _ = 4 * Real.pi * CN * edgeU M v := by ring
        _ ≤ C₀ * edgeU M v := by gcongr
    have h2 : Real.exp (-(C₀ * edgeU M v)) ≤ 2 / N := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hN0]
      linarith
    have h3 : 2 / 5 * Real.log 2 * r * Real.exp (-(C₀ * edgeU M v)) ≤
        2 / 5 * Real.log 2 * r * (2 / N) := by gcongr
    have h4 : -(4 / 5 * Real.log 2) * r / N = -(2 / 5 * Real.log 2 * r * (2 / N)) := by ring
    rw [h4]
    exact neg_le_neg h3
  gcongr

end AndersonEdge
