module

public import Anderson2D.Evol.PassiveReduce

/-!
# The trials of §13.10 and the passive bounds at the last node

The free gap data at every size between `𝔪^{1/3}` and `𝔪`, the trial grids and the sizes and
final times of the trials of §13.10, the field clause each trial uses, and the passive bounds
(13.6) at the last node of the grid.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The free gap data of Lemma 3 at every size `𝔪'` with `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪`, for every
free root at that size, with the constants `c_g`, `C_g`. -/
def FreeGapRange (L : ℕ) [NeZero L] (𝔪 E cg Cg : ℝ) : Prop :=
  ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 →
    ∀ m' : ℂ, FreeRoot L E (1 / 𝔪') m' → FreeGapHyp L 𝔪' E m' cg Cg

/-- The trial grid of §13.10: for `0 < γ ≤ γ'` there is a grid `g'` with
`γ'(1 − e^{−s'_k}) = γ(1 − e^{−s_k})` at every node; its step variances at `γ'` are those of `g`
at `γ`, and its mesh is at most that of `g`. -/
theorem trialGrid_exists {n : ℕ} (g : GridNodes n) (γ γ' : ℝ) (hγ : 0 < γ) (hγγ' : γ ≤ γ') :
    ∃ g' : GridNodes n,
      (∀ k : Fin (n + 1),
        γ' * (1 - Real.exp (-g'.time k)) = γ * (1 - Real.exp (-g.time k))) ∧
      (∀ j : Fin n, g'.stepVar γ' j = g.stepVar γ j) ∧ g'.mesh ≤ g.mesh := by
  -- `D_k = γ' − γ + γe^{−s_k}` is the remaining variance of the trial at node `k`
  set D : Fin (n + 1) → ℝ := fun k => γ' - γ + γ * Real.exp (-g.time k) with hD
  have hDpos : ∀ k, 0 < D k := fun k => by
    have := Real.exp_pos (-g.time k)
    simp only [hD]
    nlinarith
  have hγ' : 0 < γ' := lt_of_lt_of_le hγ hγγ'
  have hDanti : StrictAnti D := fun a b hab => by
    have h1 : Real.exp (-g.time b) < Real.exp (-g.time a) :=
      Real.exp_lt_exp.mpr (neg_lt_neg (g.strictMono hab))
    simp only [hD]
    nlinarith
  have hexp : ∀ k, Real.exp (-Real.log (γ' / D k)) = D k / γ' := fun k => by
    rw [Real.exp_neg, Real.exp_log (div_pos hγ' (hDpos k)), inv_div]
  let g' : GridNodes n :=
    { time := fun k => Real.log (γ' / D k)
      time_zero := by
        have h0 : D 0 = γ' := by simp [hD, g.time_zero]
        change Real.log (γ' / D 0) = 0
        rw [h0, div_self hγ'.ne', Real.log_one]
      strictMono := fun a b hab => by
        refine Real.log_lt_log (div_pos hγ' (hDpos a)) ?_
        exact div_lt_div_of_pos_left hγ' (hDpos b) (hDanti hab) }
  have hg'time : ∀ k, g'.time k = Real.log (γ' / D k) := fun _ => rfl
  refine ⟨g', fun k => ?_, fun j => ?_, ?_⟩
  · rw [hg'time, hexp]
    simp only [hD]
    field_simp
    ring
  · simp only [GridNodes.stepVar, remVar, hg'time, hexp]
    simp only [hD]
    field_simp
    ring
  · -- each trial step is at most the corresponding step of `g`
    have hstep : ∀ k : Fin n, g'.time k.succ - g'.time k.castSucc ≤
        g.time k.succ - g.time k.castSucc := fun k => by
      set x := γ * Real.exp (-g.time k.castSucc) with hx
      set y := γ * Real.exp (-g.time k.succ) with hy
      have hy0 : 0 < y := by positivity
      have hxy : y < x := by
        have := Real.exp_lt_exp.mpr
          (neg_lt_neg (g.strictMono (Fin.castSucc_lt_succ : k.castSucc < k.succ)))
        simp only [hx, hy]
        nlinarith
      have ha : 0 ≤ γ' - γ := by linarith
      have hDk : D k.castSucc = γ' - γ + x := rfl
      have hDk1 : D k.succ = γ' - γ + y := rfl
      rw [hg'time, hg'time, ← Real.log_div (div_pos hγ' (hDpos _)).ne'
        (div_pos hγ' (hDpos _)).ne']
      have e1 : γ' / D k.succ / (γ' / D k.castSucc) = (γ' - γ + x) / (γ' - γ + y) := by
        rw [hDk, hDk1]
        field_simp
      have e2 : g.time k.succ - g.time k.castSucc = Real.log (x / y) := by
        rw [hx, hy, mul_div_mul_left _ _ hγ.ne', ← Real.exp_sub, Real.log_exp]
        ring
      rw [e1, e2]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by linarith) hy0]
      nlinarith
    have hmesh0 : 0 ≤ g.mesh := Real.iSup_nonneg fun k =>
      sub_nonneg.mpr (g.strictMono (Fin.castSucc_lt_succ : k.castSucc < k.succ)).le
    exact Real.iSup_le (fun k => (hstep k).trans
      (le_ciSup (Finite.bddAbove_range (fun k : Fin n => g.time k.succ - g.time k.castSucc)) k))
      hmesh0

/-- The sizes and final times of the trials of §13.10, `d₀ = 10⁻¹⁰`: for large `𝔪`, a base
`0 < 𝔟 ≤ 2𝔪`, a final time `0 ≤ s ≤ d₀ log 𝔟` with `ρ = e^{−s}/𝔪`, and a trial width `ρ'` with
`2ρ ≤ ρ' ≤ 𝔪^{−.35}`, the trial variance `γ' = 1/𝔪 − ρ + ρ'` has size `𝔪^{1/3} ≤ 1/γ' ≤ 𝔪`, and
the trial final time `log(γ'/ρ')` is below `d₀ log(1/γ')`. -/
theorem trial_scales : ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 s ρ' : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 0 ≤ s →
    s ≤ (1e-10 : ℝ) * Real.log 𝔟 → 2 * remVar (1 / 𝔪) s ≤ ρ' → ρ' ≤ 𝔪 ^ (-(0.35 : ℝ)) →
    let γ' := 1 / 𝔪 - remVar (1 / 𝔪) s + ρ'
    𝔪 ^ (1 / 3 : ℝ) ≤ 1 / γ' ∧ 1 / γ' ≤ 𝔪 ∧
      Real.log (γ' / ρ') < (1e-10 : ℝ) * Real.log (1 / γ') := by
  refine ⟨Real.exp (3 * 10 ^ 10), ?_⟩
  intro 𝔪 𝔟 s ρ' h𝔪 h𝔟 h𝔟2 hs0 hs hρ1 hρ2 γ'
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪
  have hlog : 3 * 10 ^ 10 ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (3 * 10 ^ 10)]
    exact Real.log_le_log (Real.exp_pos _) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by
    have := Real.add_one_le_exp (3 * 10 ^ 10)
    linarith
  set ρ := remVar (1 / 𝔪) s with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; unfold remVar; positivity
  have hρle : ρ ≤ 1 / 𝔪 := by
    rw [hρdef]
    unfold remVar
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have : 0 < 1 / 𝔪 := by positivity
    nlinarith
  have hρ'pos : 0 < ρ' := by linarith
  have hγ'def : γ' = 1 / 𝔪 - ρ + ρ' := rfl
  have hγ'ge : 1 / 𝔪 < γ' := by rw [hγ'def]; linarith
  have hγ'pos : 0 < γ' := lt_trans (by positivity) hγ'ge
  -- `𝔪^{−1} ≤ 𝔪^{−.35}` and `2𝔪^{−.35} ≤ 𝔪^{−1/3}`
  have hinv : 1 / 𝔪 ≤ 𝔪 ^ (-(0.35 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  have h2 : 2 * 𝔪 ^ (-(0.35 : ℝ)) ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
    have e : 𝔪 ^ (-(1 / 3 : ℝ)) = 𝔪 ^ (-(0.35 : ℝ)) * 𝔪 ^ (1 / 60 : ℝ) := by
      rw [← Real.rpow_add h𝔪pos]
      norm_num
    have h60 : (2 : ℝ) ≤ 𝔪 ^ (1 / 60 : ℝ) := by
      rw [Real.rpow_def_of_pos h𝔪pos]
      have h := Real.add_one_le_exp (Real.log 𝔪 * (1 / 60))
      nlinarith
    rw [e]
    have := Real.rpow_pos_of_pos h𝔪pos (-(0.35 : ℝ))
    nlinarith
  have hγ'le : γ' ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
    rw [hγ'def]
    linarith
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 1 / γ' := by
    rw [le_div_iff₀ hγ'pos]
    calc 𝔪 ^ (1 / 3 : ℝ) * γ' ≤ 𝔪 ^ (1 / 3 : ℝ) * 𝔪 ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hγ'le (by positivity)
      _ = 1 := by rw [← Real.rpow_add h𝔪pos]; norm_num
  have hle : 1 / γ' ≤ 𝔪 := by
    rw [div_le_iff₀ hγ'pos]
    have := (div_lt_iff₀ h𝔪pos).mp hγ'ge
    nlinarith
  refine ⟨h13, hle, ?_⟩
  -- the trial final time
  have hlogγ : (1 / 3) * Real.log 𝔪 ≤ Real.log (1 / γ') := by
    have h := Real.log_le_log (by positivity) h13
    rwa [Real.log_rpow h𝔪pos] at h
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs' : s ≤ (1e-10 : ℝ) * (Real.log 𝔪 + Real.log 2) := by
    have h := Real.log_le_log h𝔟 h𝔟2
    rw [Real.log_mul two_ne_zero h𝔪pos.ne'] at h
    nlinarith
  by_cases hA : 1 / 𝔪 - ρ ≤ ρ'
  · -- case (A): `γ' ≤ 2ρ'`, so the final time is at most `log 2`
    have hq : γ' / ρ' ≤ 2 := by
      rw [div_le_iff₀ hρ'pos, hγ'def]
      linarith
    have h1 : Real.log (γ' / ρ') ≤ Real.log 2 := Real.log_le_log (div_pos hγ'pos hρ'pos) hq
    nlinarith
  · -- case (B): `1/γ' > 𝔪/2` and `γ'/ρ' ≤ (1 + e^s)/2`
    push Not at hA
    have hγ'2 : γ' < 2 / 𝔪 := by
      rw [hγ'def]
      have : 1 / 𝔪 - ρ + ρ' < 2 * (1 / 𝔪) := by linarith
      linarith [show 2 * (1 / 𝔪) = 2 / 𝔪 by ring]
    have hlogB : Real.log 𝔪 - Real.log 2 < Real.log (1 / γ') := by
      rw [← Real.log_div h𝔪pos.ne' two_ne_zero]
      refine Real.log_lt_log (by positivity) ?_
      rw [lt_div_iff₀ hγ'pos]
      have := (lt_div_iff₀ h𝔪pos).mp hγ'2
      linarith
    have hes : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have hρe : ρ = 1 / 𝔪 * Real.exp (-s) := rfl
    have hq : γ' / ρ' ≤ (1 + Real.exp s) / 2 := by
      rw [div_le_iff₀ hρ'pos, hγ'def]
      -- `1/𝔪 − ρ = ρ(e^s − 1) ≤ (ρ'/2)(e^s − 1)`
      have h1 : 1 / 𝔪 - ρ = ρ * (Real.exp s - 1) := by
        rw [hρe]
        have : 1 / 𝔪 * Real.exp (-s) * Real.exp s = 1 / 𝔪 := by rw [mul_assoc, hes, mul_one]
        linarith
      have h2 : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
      rw [h1]
      nlinarith
    have hpos : 0 < γ' / ρ' := div_pos hγ'pos hρ'pos
    by_cases hsl : Real.log 2 ≤ s
    · -- `(1 + e^s)/2 ≤ (3/4)e^s`
      have he2 : 2 ≤ Real.exp s := by
        rw [← Real.exp_log two_pos]
        exact Real.exp_le_exp.mpr hsl
      have hq' : γ' / ρ' ≤ 3 / 4 * Real.exp s := by linarith
      have h1 : Real.log (γ' / ρ') ≤ Real.log (3 / 4) + s := by
        have := Real.log_le_log hpos hq'
        rwa [Real.log_mul (by norm_num) (Real.exp_pos s).ne', Real.log_exp] at this
      have h34 : Real.log (3 / 4) ≤ -(1 / 4) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
        linarith
      nlinarith
    · -- `(1 + e^s)/2 < 3/2`
      push Not at hsl
      have he2 : Real.exp s < 2 := by
        rw [← Real.exp_log two_pos]
        exact Real.exp_lt_exp.mpr hsl
      have h1 : Real.log (γ' / ρ') ≤ γ' / ρ' - 1 := Real.log_le_sub_one_of_pos hpos
      nlinarith

/-! ### Deterministic steps of §13.10 -/

/-- The time of node `n` of a grid with `n` steps is its final time. -/
private theorem pa_gridTime {n : ℕ} (g : GridNodes n) : gridTime g n = g.time (Fin.last n) := by
  unfold gridTime
  congr 1
  ext
  simp

/-- A value of the positive solution along the grid path at node `k` is a positive root of (4.2)
at the state of node `k`. -/
private theorem pa_rootPath_spec {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    {E γ ρ : ℝ} {m : ℂ} {g : GridNodes n} {ω : GridSpace (Site l) n Ωs} {ν : Site l → ℂ} :
    ∀ k : ℕ, rootPath E γ ρ m g ω k = some ν →
      IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) ν
  | 0, h => (contStep_spec h).1
  | k + 1, h => by
    rw [rootPath] at h
    obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.mp h
    exact (contStep_spec ha).1

omit [NeZero l] in
/-- The pencil of (4.2) as a Hermitian matrix minus a diagonal shift. -/
private theorem pa_pencil (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil H E β ν = H - diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z) := by
  ext a b
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, diagonal_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- `H = A + diag Z` is Hermitian. -/
private theorem pa_respHam_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  hopping_isHermitian.add (Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    funext x
    simp [Complex.conj_ofReal]))

/-- The Ward bound: for a Hermitian `H` and a diagonal `D` with `Im D_z ≥ c > 0`,
`Im (H − D)⁻¹_{xx} ≤ 1/c`. -/
private theorem pa_ward (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian) (D : Site l → ℂ)
    (c : ℝ) (hc : 0 < c) (hD : ∀ z, c ≤ (D z).im) (hdet : IsUnit (H - diagonal D).det)
    (x : Site l) : ((H - diagonal D)⁻¹ x x).im ≤ 1 / c := by
  set G := (H - diagonal D)⁻¹ with hGdef
  have hG : (H - diagonal D) * G = 1 := Matrix.mul_nonsing_inv _ hdet
  have hw := Anderson2D.Ward.weighted_column hH hG x
  have h1 : c * ‖G x x‖ ^ 2 ≤ (G x x).im := by
    rw [hw]
    calc c * ‖G x x‖ ^ 2 ≤ (D x).im * ‖G x x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hD x) (sq_nonneg _)
      _ ≤ ∑ z, (D z).im * ‖G z x‖ ^ 2 :=
          Finset.single_le_sum (f := fun z => (D z).im * ‖G z x‖ ^ 2)
            (fun z _ => mul_nonneg (hc.le.trans (hD z)) (sq_nonneg _)) (Finset.mem_univ x)
  have h2 : (G x x).im ≤ ‖G x x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rcases le_or_gt (G x x).im 0 with h | h
  · exact h.trans (by positivity)
  · rw [le_div_iff₀ hc]
    have h3 : (G x x).im * (G x x).im ≤ ‖G x x‖ * ‖G x x‖ := mul_le_mul h2 h2 h.le (norm_nonneg _)
    nlinarith

/-- The real part of the logarithmic root of Lemma 2 is at most `1/2` in absolute value. -/
private theorem pa_logRoot_re (z : ℂ) : |(logRoot z).re| ≤ 1 / 2 := by
  unfold logRoot
  set w := Complex.log (16 / (-Complex.I * z))
  have e : Complex.I / (2 * (Real.pi : ℂ)) * w =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (Complex.I * w) := by
    push_cast
    ring
  have hpi := Real.pi_pos
  rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.log_im, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have := Complex.abs_arg_le_pi (16 / (-Complex.I * z))
  calc 1 / (2 * Real.pi) * |(16 / (-Complex.I * z)).arg| ≤ 1 / (2 * Real.pi) * Real.pi :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 / 2 := by field_simp

/-- The size of the logarithmic root of Lemma 2: `‖m_log(z)‖ ≤ (|log(16/|z|)| + π)/(2π)`. -/
private theorem pa_logRoot_norm (z : ℂ) :
    ‖logRoot z‖ ≤ (|Real.log (16 / ‖z‖)| + Real.pi) / (2 * Real.pi) := by
  unfold logRoot
  have hpi := Real.pi_pos
  have hn : ‖Complex.I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpi]
  have hw : ‖(16 : ℂ) / (-Complex.I * z)‖ = 16 / ‖z‖ := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
  rw [norm_mul, hn]
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (16 / (-Complex.I * z)))
  rw [Complex.log_re, Complex.log_im, hw] at h1
  have h2 := Complex.abs_arg_le_pi (16 / (-Complex.I * z))
  calc 1 / (2 * Real.pi) * ‖Complex.log (16 / (-Complex.I * z))‖ ≤
        1 / (2 * Real.pi) * (|Real.log (16 / ‖z‖)| + Real.pi) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
    _ = _ := by ring

/-- The two-sided Gaussian tail: a centered Gaussian of variance `v ≤ V` exceeds `t ≥ 0` in
absolute value with probability at most `2e^{−t²/(2V)}`. -/
private theorem pa_gauss_tail (v : NNReal) (V t : ℝ) (hv : (v : ℝ) ≤ V)
    (ht : 0 ≤ t) :
    gaussianReal 0 v {y | t < |y|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * V)))) := by
  rcases eq_or_ne v 0 with h0 | h0
  · subst h0
    rw [gaussianReal_zero_var, Measure.dirac_apply,
      Set.indicator_of_notMem (by simpa using ht)]
    simp
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm (by exact_mod_cast h0))
  set μ := gaussianReal 0 v with hμ
  have hmgf : ∀ a, mgf id μ a = Real.exp (v * a ^ 2 / 2) := by
    intro a
    rw [hμ, mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]
  have ha : 0 ≤ t / v := div_nonneg ht hvpos.le
  have hexp : Real.exp (-(t / v) * t) * Real.exp (v * (t / v) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hexp' : Real.exp (- -(t / v) * -t) * Real.exp (v * (-(t / v)) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hup : μ.real {y | t ≤ id y} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) (μ := μ) t ha
      (integrable_exp_mul_gaussianReal (t / v))).trans_eq ?_
    rw [hmgf, hexp]
  have hlo : μ.real {y | id y ≤ -t} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (μ := μ) (t := -(t / v)) (-t)
      (neg_nonpos.2 ha) (integrable_exp_mul_gaussianReal (-(t / v)))).trans_eq ?_
    rw [hmgf, hexp']
  have hsub : {y : ℝ | t < |y|} ⊆ {y | t ≤ id y} ∪ {y | id y ≤ -t} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, id, Set.mem_union] at hy ⊢
    rcases le_or_gt 0 y with h | h
    · left
      rw [abs_of_nonneg h] at hy
      linarith
    · right
      rw [abs_of_neg h] at hy
      linarith
  have hmono : Real.exp (-(t ^ 2 / (2 * v))) ≤ Real.exp (-(t ^ 2 / (2 * V))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  have he : 0 ≤ Real.exp (-(t ^ 2 / (2 * v))) := (Real.exp_pos _).le
  calc μ {y | t < |y|} ≤ μ ({y | t ≤ id y} ∪ {y | id y ≤ -t}) := measure_mono hsub
    _ ≤ μ {y | t ≤ id y} + μ {y | id y ≤ -t} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {y | t ≤ id y}) + ENNReal.ofReal (μ.real {y | id y ≤ -t}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) +
          ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hup) (ENNReal.ofReal_le_ofReal hlo)
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
        rw [← ENNReal.ofReal_add he he]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)


/-- The constant of the bound `Im G^{(ω)}_{xx} ≤ B Y` of §13.10: the sum of the four cases (the
original proposal, a trial, the free range, and widths with `u ≥ r₀/2`), for the height ratio
`c_Y` and the free radius `r₀`. -/
def passive_diagBound (cY r₀ : ℝ) : ℝ :=
  5 / 2 / (3 / 4) * (1 + 5 / 4 / (3 / 4)) ^ 2 * (5 / 4) +
    (5 / (4 * cY) + 5 / 2) / (cY / 4) * (1 + (7 / 2 + 7 / (4 * cY)) / (cY / 4)) ^ 2 *
      (5 / (4 * cY)) +
    5 / 4 / (3 / 4) * (1 + 1 / (3 / 4)) ^ 2 * (1 / cY) + 8 / (3 * r₀)

/-- The diagonal estimate of §13.10 at every width `ω ≥ 1`, deterministically: at a positive
root `ν` of `H = A + diag X` with `Im ν ∈ [3Y/4, 5Y/4]`, `|Re ν| ≤ Y/2`, given the trial roots at
the dyadic widths `ρ_j = 2^jρ ≤ T` (`j ≥ 1`) with heights `Y_j ∈ [c_YY/3, Y/c_Y]`, a diagonal
`|X| ≤ t ≤ T/4` and the free bound `Y/c_Y` for `TY < u < r₀/2`, the passive inverse
`G^{(ω)} = (H − E − ρ[Re ν + iω Im ν])⁻¹` has `Im G^{(ω)}_{xx} ≤ BY`. -/
private theorem pa_core (E ρv Y T t r₀ cY : ℝ) (X : Site l → ℝ) (ν : Site l → ℂ)
    (hρv : 0 < ρv) (hY : 4 ≤ Y) (hT : 0 < T) (ht : 4 * t ≤ T) (hr₀ : 0 < r₀) (hcY : 0 < cY)
    (hcY1 : cY ≤ 1) (hroot : IsPositiveRoot (respHam X) E ρv ν)
    (hν : ∀ z, 3 / 4 * Y ≤ (ν z).im ∧ (ν z).im ≤ 5 / 4 * Y ∧ |(ν z).re| ≤ Y / 2)
    (htrial : ∀ j : ℕ, 1 ≤ j → 2 ^ j * ρv ≤ T → ∃ (ν' : Site l → ℂ) (Y' : ℝ),
      cY / 3 * Y ≤ Y' ∧ Y' ≤ Y / cY ∧ IsPositiveRoot (respHam X) E (2 ^ j * ρv) ν' ∧
      ∀ z, 3 / 4 * Y' ≤ (ν' z).im ∧ (ν' z).im ≤ 5 / 4 * Y' ∧ |(ν' z).re| ≤ Y' / 2)
    (hX : ∀ z, |X z| ≤ t)
    (hfree : ∀ u : ℝ, T * Y < u → u < r₀ / 2 → ∀ x,
      ((hopping l - ((E : ℂ) + Complex.I * (u : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im ≤ Y / cY)
    (w : ℝ) (hw : 1 ≤ w)
    (hdet : IsUnit (fieldPencil (respHam X) E ρv
      (fun x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ))).det) (x : Site l) :
    ((fieldPencil (respHam X) E ρv
      (fun x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ)))⁻¹ x x).im ≤
      passive_diagBound cY r₀ * Y := by
  set νw : Site l → ℂ := fun x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ)
    with hνw
  have hH : (respHam X).IsHermitian := pa_respHam_herm X
  have hY0 : 0 < Y := by linarith
  have hw0 : 0 < w := by linarith
  set Da : Site l → ℂ := fun z => (E : ℂ) + (ρv : ℂ) * νw z with hDa
  have hDa_im : ∀ z, (Da z).im = w * ρv * (ν z).im := fun z => by
    simp only [hDa, hνw, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul, mul_zero, add_zero]
    ring
  have hνw_norm : ∀ z, ‖νw z‖ ≤ w * (7 / 4 * Y) := fun z => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : (νw z).re = (ν z).re := by simp [hνw]
    have him : (νw z).im = w * (ν z).im := by simp [hνw]
    obtain ⟨h1, h2, h3⟩ := hν z
    rw [hre, him, abs_mul, abs_of_pos hw0, abs_of_pos (show 0 < (ν z).im by linarith)]
    have e1 := mul_le_mul_of_nonneg_left h2 hw0.le
    have e2 : Y / 2 ≤ w * (Y / 2) := le_mul_of_one_le_left (by linarith) hw
    nlinarith
  have hpen := pa_pencil (respHam X) E ρv νw
  rw [hpen] at hdet ⊢
  -- the four constants are nonnegative
  have hK0 : 0 ≤ 5 / 2 / (3 / 4) * (1 + 5 / 4 / (3 / 4)) ^ 2 * (5 / 4 : ℝ) := by norm_num
  have hK1 : 0 ≤ (5 / (4 * cY) + 5 / 2) / (cY / 4) * (1 + (7 / 2 + 7 / (4 * cY)) / (cY / 4)) ^ 2 *
      (5 / (4 * cY)) := by positivity
  have hK2 : 0 ≤ 5 / 4 / (3 / 4) * (1 + 1 / (3 / 4)) ^ 2 * (1 / cY) := by positivity
  have hK3 : 0 ≤ 8 / (3 * r₀) := by positivity
  have hbd : passive_diagBound cY r₀ = 5 / 2 / (3 / 4) * (1 + 5 / 4 / (3 / 4)) ^ 2 * (5 / 4) +
    (5 / (4 * cY) + 5 / 2) / (cY / 4) * (1 + (7 / 2 + 7 / (4 * cY)) / (cY / 4)) ^ 2 *
      (5 / (4 * cY)) +
    5 / 4 / (3 / 4) * (1 + 1 / (3 / 4)) ^ 2 * (1 / cY) + 8 / (3 * r₀) := rfl
  by_cases hbig : r₀ / 2 ≤ w * ρv * Y
  · -- widths with `u ≥ r₀/2`: the Ward bound
    have hc : 0 < 3 / 4 * (w * ρv * Y) := by positivity
    have hle := pa_ward (respHam X) hH Da (3 / 4 * (w * ρv * Y)) hc (fun z => by
      rw [hDa_im]
      have := (hν z).1
      have hwρ : 0 < w * ρv := by positivity
      nlinarith) hdet x
    have h1 : 1 / (3 / 4 * (w * ρv * Y)) ≤ 8 / (3 * r₀) := by
      rw [div_le_div_iff₀ hc (by positivity)]
      linarith
    have h2 : 8 / (3 * r₀) ≤ 8 / (3 * r₀) * Y := le_mul_of_one_le_right hK3 (by linarith)
    calc _ ≤ 8 / (3 * r₀) * Y := hle.trans (h1.trans h2)
      _ ≤ passive_diagBound cY r₀ * Y := by
        refine mul_le_mul_of_nonneg_right ?_ hY0.le
        rw [hbd]
        linarith
  push Not at hbig
  by_cases hdy : w * ρv ≤ T
  · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hw (one_lt_two : (1 : ℝ) < 2)
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · -- `j = 0`: compare with the main pencil `ρ[ν]`
      subst hj0
      simp only [pow_zero, zero_add, pow_one] at hj1 hj2
      set u := ρv * Y with hu
      have hu0 : 0 < u := by positivity
      set Db : Site l → ℂ := fun z => (E : ℂ) + (ρv : ℂ) * ν z with hDb
      have ha : ∀ z, 3 / 4 * u ≤ (Da z).im ∧ (Da z).im ≤ 5 / 2 * u := fun z => by
        rw [hDa_im, hu]
        obtain ⟨h1, h2, -⟩ := hν z
        constructor
        · calc 3 / 4 * (ρv * Y) = ρv * (3 / 4 * Y) := by ring
            _ ≤ ρv * (ν z).im := mul_le_mul_of_nonneg_left h1 hρv.le
            _ ≤ w * ρv * (ν z).im := by
                rw [mul_assoc]
                exact le_mul_of_one_le_left (mul_nonneg hρv.le (by linarith)) hw
        · calc w * ρv * (ν z).im ≤ 2 * ρv * (5 / 4 * Y) := by
                have : 0 < (ν z).im := by linarith
                apply mul_le_mul (mul_le_mul_of_nonneg_right hj2.le hρv.le) h2 this.le
                positivity
            _ = 5 / 2 * (ρv * Y) := by ring
      have hb : ∀ z, 3 / 4 * u ≤ (Db z).im ∧ (Db z).im ≤ 5 / 2 * u := fun z => by
        have e : (Db z).im = ρv * (ν z).im := by simp [hDb]
        rw [e, hu]
        obtain ⟨h1, h2, -⟩ := hν z
        constructor
        · calc 3 / 4 * (ρv * Y) = ρv * (3 / 4 * Y) := by ring
            _ ≤ ρv * (ν z).im := mul_le_mul_of_nonneg_left h1 hρv.le
        · calc ρv * (ν z).im ≤ ρv * (5 / 4 * Y) := mul_le_mul_of_nonneg_left h2 hρv.le
            _ ≤ 5 / 2 * (ρv * Y) := by nlinarith
      have hd : ∀ z, ‖Da z - Db z‖ ≤ 5 / 4 * u := fun z => by
        have e : Da z - Db z = (((w - 1) * ρv * (ν z).im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [hDa, hDb, hνw]
          · simp [hDa, hDb, hνw]
            ring
        rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hu]
        obtain ⟨h1, h2, -⟩ := hν z
        have h0 : 0 ≤ (w - 1) * ρv * (ν z).im :=
          mul_nonneg (mul_nonneg (by linarith) hρv.le) (by linarith)
        rw [abs_of_nonneg h0]
        calc (w - 1) * ρv * (ν z).im ≤ 1 * ρv * (5 / 4 * Y) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hρv.le) h2 (by linarith)
                (by positivity)
          _ = 5 / 4 * (ρv * Y) := by ring
      obtain ⟨-, -, hcol⟩ := passive_column (respHam X) hH Da Db u (3 / 4) (5 / 2) (5 / 4) hu0
        (by norm_num) ha hb hd x
      have hGb : ((respHam X - diagonal Db)⁻¹ x x).im = (ν x).im := by
        rw [hDb, ← pa_pencil, ← hroot.2.1 x]
      rw [hGb] at hcol
      calc _ ≤ 5 / 2 / (3 / 4) * (1 + 5 / 4 / (3 / 4)) ^ 2 * (ν x).im := hcol
        _ ≤ 5 / 2 / (3 / 4) * (1 + 5 / 4 / (3 / 4)) ^ 2 * (5 / 4 * Y) :=
            mul_le_mul_of_nonneg_left (hν x).2.1 (by norm_num)
        _ ≤ passive_diagBound cY r₀ * Y := by
            rw [hbd]
            nlinarith
    · -- a trial `j ≥ 1`: compare with the trial pencil `ρ_j[ν^{(j)}]`
      have hjρ : 2 ^ j * ρv ≤ T := le_trans (mul_le_mul_of_nonneg_right hj1 hρv.le) hdy
      obtain ⟨ν', Y', hY'1, hY'2, hroot', hν'⟩ := htrial j hjpos hjρ
      set a : ℝ := 2 ^ j with ha_def
      have ha0 : 0 < a := by positivity
      have hw2 : w < 2 * a := by rw [ha_def, ← pow_succ']; exact hj2
      have hY'0 : 0 < Y' := lt_of_lt_of_le (by positivity) hY'1
      set u := a * ρv * Y with hu
      have hu0 : 0 < u := by positivity
      set Db : Site l → ℂ := fun z => (E : ℂ) + ((a * ρv : ℝ) : ℂ) * ν' z with hDb
      set κm := cY / 4 with hκm
      set κp := 5 / (4 * cY) + 5 / 2 with hκp
      set δ := 7 / 2 + 7 / (4 * cY) with hδ
      have hκm0 : 0 < κm := by positivity
      have hκm34 : κm ≤ 3 / 4 := by rw [hκm]; linarith
      have hYY : Y' * cY ≤ Y := by rwa [le_div_iff₀ hcY] at hY'2
      have ha' : ∀ z, κm * u ≤ (Da z).im ∧ (Da z).im ≤ κp * u := fun z => by
        rw [hDa_im, hu]
        obtain ⟨h1, h2, -⟩ := hν z
        have hy0 : 0 < (ν z).im := by linarith
        constructor
        · calc κm * (a * ρv * Y) ≤ 3 / 4 * (a * ρv * Y) :=
                mul_le_mul_of_nonneg_right hκm34 (by positivity)
            _ = a * ρv * (3 / 4 * Y) := by ring
            _ ≤ w * ρv * (ν z).im :=
                mul_le_mul (mul_le_mul_of_nonneg_right hj1 hρv.le) h1 (by positivity)
                  (by positivity)
        · calc w * ρv * (ν z).im ≤ 2 * a * ρv * (5 / 4 * Y) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hw2.le hρv.le) h2 hy0.le (by positivity)
            _ = 5 / 2 * (a * ρv * Y) := by ring
            _ ≤ κp * (a * ρv * Y) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [hκp]
                have : 0 ≤ 5 / (4 * cY) := by positivity
                linarith
      have hb' : ∀ z, κm * u ≤ (Db z).im ∧ (Db z).im ≤ κp * u := fun z => by
        have e : (Db z).im = a * ρv * (ν' z).im := by simp [hDb]
        rw [e, hu]
        obtain ⟨h1, h2, -⟩ := hν' z
        have haρ : 0 < a * ρv := by positivity
        constructor
        · calc κm * (a * ρv * Y) = a * ρv * (3 / 4 * (cY / 3 * Y)) := by rw [hκm]; ring
            _ ≤ a * ρv * (3 / 4 * Y') := by
                refine mul_le_mul_of_nonneg_left ?_ haρ.le
                linarith
            _ ≤ a * ρv * (ν' z).im := mul_le_mul_of_nonneg_left h1 haρ.le
        · calc a * ρv * (ν' z).im ≤ a * ρv * (5 / 4 * Y') := mul_le_mul_of_nonneg_left h2 haρ.le
            _ ≤ a * ρv * (5 / (4 * cY) * Y) := by
                refine mul_le_mul_of_nonneg_left ?_ haρ.le
                calc 5 / 4 * Y' = 5 / (4 * cY) * (Y' * cY) := by field_simp
                  _ ≤ 5 / (4 * cY) * Y := mul_le_mul_of_nonneg_left hYY (by positivity)
            _ ≤ κp * (a * ρv * Y) := by
                rw [hκp]
                nlinarith
      have hd' : ∀ z, ‖Da z - Db z‖ ≤ δ * u := fun z => by
        have e : Da z - Db z = (ρv : ℂ) * νw z - ((a * ρv : ℝ) : ℂ) * ν' z := by
          simp only [hDa, hDb]
          ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hρv, abs_of_pos (by positivity : 0 < a * ρv)]
        have h1 := hνw_norm z
        have h2 : ‖ν' z‖ ≤ 7 / 4 * Y' := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          obtain ⟨h1, h2, h3⟩ := hν' z
          rw [abs_of_pos (by linarith : 0 < (ν' z).im)]
          linarith
        have h3 : ρv * ‖νw z‖ ≤ 7 / 2 * u := by
          calc ρv * ‖νw z‖ ≤ ρv * (w * (7 / 4 * Y)) := mul_le_mul_of_nonneg_left h1 hρv.le
            _ ≤ ρv * (2 * a * (7 / 4 * Y)) := by
                refine mul_le_mul_of_nonneg_left ?_ hρv.le
                exact mul_le_mul_of_nonneg_right hw2.le (by positivity)
            _ = 7 / 2 * u := by rw [hu]; ring
        have h4 : a * ρv * ‖ν' z‖ ≤ 7 / (4 * cY) * u := by
          calc a * ρv * ‖ν' z‖ ≤ a * ρv * (7 / 4 * Y') :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ a * ρv * (7 / (4 * cY) * Y) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc 7 / 4 * Y' = 7 / (4 * cY) * (Y' * cY) := by field_simp
                  _ ≤ 7 / (4 * cY) * Y := mul_le_mul_of_nonneg_left hYY (by positivity)
            _ = 7 / (4 * cY) * u := by rw [hu]; ring
        rw [hδ]
        linarith
      obtain ⟨-, -, hcol⟩ := passive_column (respHam X) hH Da Db u κm κp δ hu0 hκm0 ha' hb' hd' x
      have hGb : ((respHam X - diagonal Db)⁻¹ x x).im = (ν' x).im := by
        rw [hDb, ← pa_pencil, ← hroot'.2.1 x]
      rw [hGb] at hcol
      have hν'x : (ν' x).im ≤ 5 / (4 * cY) * Y := by
        calc (ν' x).im ≤ 5 / 4 * Y' := (hν' x).2.1
          _ = 5 / (4 * cY) * (Y' * cY) := by field_simp
          _ ≤ 5 / (4 * cY) * Y := mul_le_mul_of_nonneg_left hYY (by positivity)
      have hF : 0 ≤ κp / κm * (1 + δ / κm) ^ 2 := by positivity
      calc _ ≤ κp / κm * (1 + δ / κm) ^ 2 * (ν' x).im := hcol
        _ ≤ κp / κm * (1 + δ / κm) ^ 2 * (5 / (4 * cY) * Y) := mul_le_mul_of_nonneg_left hν'x hF
        _ = κp / κm * (1 + δ / κm) ^ 2 * (5 / (4 * cY)) * Y := by ring
        _ ≤ passive_diagBound cY r₀ * Y := by
            refine mul_le_mul_of_nonneg_right ?_ hY0.le
            rw [hbd]
            linarith
  · -- the free range `ωρ > T`: compare with `(A − E − iu)⁻¹`
    push Not at hdy
    set u := w * ρv * Y with hu
    have hu0 : 0 < u := by positivity
    have huT : T * Y < u := by rw [hu]; exact mul_lt_mul_of_pos_right hdy hY0
    set Da' : Site l → ℂ := fun z => Da z - (X z : ℂ) with hDa'
    set Db : Site l → ℂ := fun _ => (E : ℂ) + Complex.I * (u : ℂ) with hDb
    have hrw : respHam X - diagonal Da = hopping l - diagonal Da' := by
      ext a b
      simp only [respHam, hDa', Matrix.sub_apply, Matrix.add_apply, diagonal_apply]
      split_ifs <;> ring
    have hrw2 : hopping l - ((E : ℂ) + Complex.I * (u : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        hopping l - diagonal Db := by
      ext a b
      simp only [hDb, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, diagonal_apply,
        smul_eq_mul]
      split_ifs <;> ring
    have hDa'_im : ∀ z, (Da' z).im = w * ρv * (ν z).im := fun z => by
      simp only [hDa', Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hDa_im z
    have ha' : ∀ z, 3 / 4 * u ≤ (Da' z).im ∧ (Da' z).im ≤ 5 / 4 * u := fun z => by
      rw [hDa'_im, hu]
      obtain ⟨h1, h2, -⟩ := hν z
      have hwρ : 0 < w * ρv := by positivity
      constructor
      · calc 3 / 4 * (w * ρv * Y) = w * ρv * (3 / 4 * Y) := by ring
          _ ≤ w * ρv * (ν z).im := mul_le_mul_of_nonneg_left h1 hwρ.le
      · calc w * ρv * (ν z).im ≤ w * ρv * (5 / 4 * Y) := mul_le_mul_of_nonneg_left h2 hwρ.le
          _ = 5 / 4 * (w * ρv * Y) := by ring
    have hb' : ∀ z, 3 / 4 * u ≤ (Db z).im ∧ (Db z).im ≤ 5 / 4 * u := fun z => by
      have e : (Db z).im = u := by simp [hDb]
      rw [e]
      constructor <;> linarith
    have hd' : ∀ z, ‖Da' z - Db z‖ ≤ 1 * u := fun z => by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hre : (Da' z - Db z).re = ρv * (ν z).re - X z := by
        change ((E : ℂ) + (ρv : ℂ) * νw z - (X z : ℂ) - ((E : ℂ) + Complex.I * (u : ℂ))).re = _
        simp only [hνw, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have him : (Da' z - Db z).im = w * ρv * ((ν z).im - Y) := by
        rw [Complex.sub_im, hDa'_im]
        simp only [hDb, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, hu]
        ring
      rw [hre, him]
      obtain ⟨h1, h2, h3⟩ := hν z
      have hwρ : 0 < w * ρv := by positivity
      have e1 : |ρv * (ν z).re - X z| ≤ ρv * (Y / 2) + t := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hX z))
        rw [abs_mul, abs_of_pos hρv]
        exact mul_le_mul_of_nonneg_left h3 hρv.le
      have e2 : |w * ρv * ((ν z).im - Y)| ≤ w * ρv * (Y / 4) := by
        rw [abs_mul, abs_of_pos hwρ]
        refine mul_le_mul_of_nonneg_left ?_ hwρ.le
        rw [abs_le]
        constructor <;> linarith
      have e3 : ρv * (Y / 2) ≤ u / 2 := by
        rw [hu]
        nlinarith
      have e4 : t ≤ u / 4 := by
        have : T ≤ T * Y := le_mul_of_one_le_right hT.le (by linarith)
        linarith
      have e5 : w * ρv * (Y / 4) = u / 4 := by rw [hu]; ring
      linarith
    obtain ⟨-, -, hcol⟩ := passive_column (hopping l) hopping_isHermitian Da' Db u (3 / 4) (5 / 4) 1
      hu0 (by norm_num) ha' hb' hd' x
    have hfr := hfree u huT (not_le.mp (not_le.mpr hbig)) x
    rw [hrw2] at hfr
    rw [hrw]
    calc _ ≤ 5 / 4 / (3 / 4) * (1 + 1 / (3 / 4)) ^ 2 * ((hopping l - diagonal Db)⁻¹ x x).im :=
          hcol
      _ ≤ 5 / 4 / (3 / 4) * (1 + 1 / (3 / 4)) ^ 2 * (Y / cY) :=
          mul_le_mul_of_nonneg_left hfr (by norm_num)
      _ = 5 / 4 / (3 / 4) * (1 + 1 / (3 / 4)) ^ 2 * (1 / cY) * Y := by ring
      _ ≤ passive_diagBound cY r₀ * Y := by
          refine mul_le_mul_of_nonneg_right ?_ hY0.le
          rw [hbd]
          linarith

/-- The field clause of (13.3) that each trial of §13.10 uses, at size `𝔪` with
base `𝔪`: for the window exponent and the free gap constants, under the statement of §13.8 in
the low ratio, for every `C_L ≥ 4`, `D_* > 0`, `a_ρ ≥ 19` there are `C_*`, `A_g`, `𝔪₀` such that
on every grid with final time at most `d₀ log 𝔪` and mesh `≤ V^{−A_g}`, outside probability
`𝔪^{−D_*}` the positive solution continues to the last node and there
`‖ν/Y − m/Y‖_∞ ≤ C_*Y^{−.15}`. -/
theorem late_fieldClause (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (hlo : LowRatioOut aE cg Cg) :
    ∀ CL DS aρ : ℝ, 4 ≤ CL → 0 < DS → 19 ≤ aρ →
    ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs |
      (rootPath E (1 / 𝔪) ρ m g ω n).isSome ∧
      supNorm (fun x => (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) n ω, gridTime g n)
        ((rootPath E (1 / 𝔪) ρ m g ω n).getD 0)).ν x - m / (m.im : ℂ)) ≤
        Cs * m.im ^ (-(0.15 : ℝ))}ᶜ ≤ 𝔪 ^ (-DS) := by
  obtain ⟨Ca, Bs, -, -, h⟩ := cl_late aE cg Cg haE hcg hCg hlo
  intro CL DS aρ hCL hDS haρ
  obtain ⟨Cs, Ag, 𝔪₀, hCs, h'⟩ := h CL DS 1 aρ hCL hDS le_rfl haρ
  refine ⟨Cs, Ag, max 𝔪₀ 1, hCs, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh ρ
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hprob := h' 𝔪 𝔪 (le_trans (le_max_left _ _) h𝔪) (by linarith) (by linarith)
    (by rw [Real.rpow_one]) l hl hlC E hE m hm hgap n Ωs P g hT hmesh
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr fun ω hω => ?_)
    (measure_ne_top _ _)) hprob
  obtain ⟨hnode, -, -⟩ := hω
  obtain ⟨hsome, hcmp, -⟩ := hnode n le_rfl
  refine ⟨hsome, le_trans ?_ hcmp⟩
  have h0 : ∀ M : Matrix (Site l) (Site l) ℂ, 0 ≤ opNorm M := fun M =>
    Real.sInf_nonneg fun _ ht => ht.1
  exact le_add_of_nonneg_right (h0 _)

/-- A field within `Y/4` of the free root in the sup norm of §13 units: if
`‖ν/Y − m/Y‖_∞ ≤ 1/4` with `Y = Im m ≥ 4` and `|Re m| ≤ 1`, then `Im ν ∈ [3Y/4, 5Y/4]` and
`|Re ν| ≤ Y/2` at every site. -/
private theorem pa_field (ν : Site l → ℂ) (m : ℂ) (hY : 4 ≤ m.im) (hre : |m.re| ≤ 1)
    (h : supNorm (fun x => ν x / (m.im : ℂ) - m / (m.im : ℂ)) ≤ 1 / 4) (z : Site l) :
    3 / 4 * m.im ≤ (ν z).im ∧ (ν z).im ≤ 5 / 4 * m.im ∧ |(ν z).re| ≤ m.im / 2 := by
  have hY0 : 0 < m.im := by linarith
  have hz : ‖ν z / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 4 :=
    (le_ciSup (Finite.bddAbove_range (fun x => ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖)) z).trans h
  have e : ν z / (m.im : ℂ) - m / (m.im : ℂ) = (ν z - m) / (m.im : ℂ) := by ring
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0,
    div_le_iff₀ hY0] at hz
  have him : |(ν z).im - m.im| ≤ 1 / 4 * m.im := by
    have := Complex.abs_im_le_norm (ν z - m)
    rw [Complex.sub_im] at this
    linarith
  have hr : |(ν z).re - m.re| ≤ 1 / 4 * m.im := by
    have := Complex.abs_re_le_norm (ν z - m)
    rw [Complex.sub_re] at this
    linarith
  rw [abs_le] at him hr
  obtain ⟨h1, h2⟩ := abs_le.mp hre
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A point within `1/2` of the logarithmic root of Lemma 2 at the center has `|Re m| ≤ 1`. -/
private theorem pa_re_le {𝔪 E : ℝ} {m : ℂ}
    (h : ‖m - logRoot (freeCenter E (1 / 𝔪))‖ ≤ 1 / 2) : |m.re| ≤ 1 := by
  have h1 := pa_logRoot_re (freeCenter E (1 / 𝔪))
  have h2 := (Complex.abs_re_le_norm (m - logRoot (freeCenter E (1 / 𝔪)))).trans h
  rw [Complex.sub_re] at h2
  have := abs_sub_abs_le_abs_sub m.re (logRoot (freeCenter E (1 / 𝔪))).re
  linarith

/-- The Gaussian event of §13.10: with `γ = 1/𝔪`, `𝔪 ≥ 1`, side `l ≤ 𝔪^{C_L}` and
`(𝔪^{.2})^{5(2C_L + D_*)}e^{−𝔪^{.2}/2} ≤ 1/4`, the native diagonal at the last node exceeds
`𝔪^{−.4}` at some site with probability at most `𝔪^{−D_*}/2`. -/
private theorem pa_gauss {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {𝔪 CL DS : ℝ}
    (h𝔪1 : 1 ≤ 𝔪) (hlC : (l : ℝ) ≤ 𝔪 ^ CL)
    (hexpb : (𝔪 ^ (0.2 : ℝ)) ^ (5 * (2 * CL + DS)) * Real.exp (-(1 / 2) * 𝔪 ^ (0.2 : ℝ)) ≤
      1 / 4) :
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs |
      ∃ x, 𝔪 ^ (-(0.4 : ℝ)) < |gridX g (1 / 𝔪) n ω x|} ≤ 𝔪 ^ (-DS) / 2 := by
  have h𝔪pos : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hP1 : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set t : ℝ := 𝔪 ^ (-(0.4 : ℝ)) with htdef
  have ht0 : 0 < t := by positivity
  set Gb : Set (GridSpace (Site l) n Ωs) := {ω | ∃ x, t < |gridX g (1 / 𝔪) n ω x|} with hGbdef
  have hmeas : Measurable (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) n ω) := by
    rw [measurable_pi_iff]
    intro x
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.mul ((measurable_pi_apply x).comp
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
    · exact measurable_const
  have hset : MeasurableSet {v : Site l → ℝ | ∃ x, t < |v x|} := by
    have e : {v : Site l → ℝ | ∃ x, t < |v x|} = ⋃ x, {v | t < |v x|} := by
      ext v
      simp
    rw [e]
    exact MeasurableSet.iUnion fun x =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply x))
  set v : NNReal := (1 / 𝔪 - remVar (1 / 𝔪) (g.time (Fin.last n))).toNNReal with hvdef
  have hlaw : (gridMeasure P).map (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) n ω) =
      Measure.pi fun _ : Site l => gaussianReal 0 v := gridX_law P g hγ (Fin.last n)
  have h1 : gridMeasure P Gb = (Measure.pi fun _ : Site l => gaussianReal 0 v)
      {v : Site l → ℝ | ∃ x, t < |v x|} := by
    rw [← hlaw, Measure.map_apply hmeas hset]
    rfl
  have hv : (v : ℝ) ≤ 1 / 𝔪 := by
    rw [hvdef, Real.coe_toNNReal']
    refine max_le ?_ hγ.le
    have : 0 ≤ remVar (1 / 𝔪) (g.time (Fin.last n)) := by unfold remVar; positivity
    linarith
  have h2 : (Measure.pi fun _ : Site l => gaussianReal 0 v) {v : Site l → ℝ | ∃ x, t < |v x|} ≤
      ∑ _x : Site l, ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * (1 / 𝔪))))) := by
    have e : {v : Site l → ℝ | ∃ x, t < |v x|} =
        ⋃ x, (Function.eval x) ⁻¹' {y : ℝ | t < |y|} := by
      ext v
      simp
    rw [e]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [(measurePreserving_eval (fun _ : Site l => gaussianReal 0 v) x).measure_preimage
      (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet]
    exact pa_gauss_tail v (1 / 𝔪) t hv ht0.le
  have hcard : Fintype.card (Site l) = l ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h2
  have hexp_eq : t ^ 2 / (2 * (1 / 𝔪)) = 1 / 2 * 𝔪 ^ (0.2 : ℝ) := by
    have e1 : t ^ 2 = 𝔪 ^ (-(0.8 : ℝ)) := by
      rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪pos.le]
      norm_num
    have e2 : 𝔪 ^ (-(0.8 : ℝ)) * 𝔪 = 𝔪 ^ (0.2 : ℝ) := by
      rw [← Real.rpow_add_one h𝔪pos.ne']
      norm_num
    rw [e1]
    field_simp
    linarith [e2]
  rw [hexp_eq] at h2
  have hl2 : ((l : ℝ) ^ 2) ≤ 𝔪 ^ (2 * CL) := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    calc (l : ℝ) ^ 2 ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ hl0 hlC 2
      _ = 𝔪 ^ (2 * CL) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪pos.le]
          norm_num
          ring_nf
  have hpow : (𝔪 ^ (0.2 : ℝ)) ^ (5 * (2 * CL + DS)) = 𝔪 ^ (2 * CL) * 𝔪 ^ DS := by
    rw [← Real.rpow_mul h𝔪pos.le, ← Real.rpow_add h𝔪pos]
    congr 1
    ring
  rw [hpow] at hexpb
  have hDSpos : 0 < 𝔪 ^ DS := by positivity
  have hneg : 𝔪 ^ (-DS) * 𝔪 ^ DS = 1 := by
    rw [← Real.rpow_add h𝔪pos]
    simp
  have hE0 : 0 < Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ))) := Real.exp_pos _
  have key : 𝔪 ^ (2 * CL) * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ))) ≤ 𝔪 ^ (-DS) / 4 := by
    have e : -(1 / 2) * 𝔪 ^ (0.2 : ℝ) = -(1 / 2 * 𝔪 ^ (0.2 : ℝ)) := by ring
    rw [e] at hexpb
    have h3 : 𝔪 ^ (2 * CL) * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ))) =
        𝔪 ^ (-DS) * (𝔪 ^ (2 * CL) * 𝔪 ^ DS * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) := by
      rw [← mul_assoc, ← mul_assoc, mul_comm (𝔪 ^ (-DS)) (𝔪 ^ (2 * CL)), mul_assoc _ (𝔪 ^ (-DS)),
        hneg, mul_one]
    rw [h3]
    have := mul_le_mul_of_nonneg_left hexpb (by positivity : (0 : ℝ) ≤ 𝔪 ^ (-DS))
    linarith
  have hfin : ((l : ℝ) ^ 2) * (2 * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) ≤ 𝔪 ^ (-DS) / 2 := by
    have h4 := mul_le_mul_of_nonneg_right hl2 hE0.le
    calc (l : ℝ) ^ 2 * (2 * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) =
          2 * ((l : ℝ) ^ 2 * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) := by ring
      _ ≤ 2 * (𝔪 ^ (-DS) / 4) := by linarith
      _ = 𝔪 ^ (-DS) / 2 := by ring
  rw [Nat.cast_pow] at h2
  have h3 := h1 ▸ h2
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h3.trans ?_)
  rw [show ((l : ENNReal)) ^ 2 = ENNReal.ofReal ((l : ℝ) ^ 2) by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

/-- The free bound of §13.10 for widths `𝔪^{−.35}Y < u < r₀/2`: with the constants `r₀`, `C₀` of
the free density bound, `|E| ≤ r₀/2`, `l ≥ 𝔪⁴`, `c_Y log 𝔪 ≤ Y` and `log 𝔪` above an absolute
threshold, `Im (A − E − iu)⁻¹_{xx} ≤ Y/c_Y`. -/
private theorem pa_free {r₀ C₀ 𝔪 E Y cY : ℝ} (hC₀ : 0 < C₀)
    (hfd : ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → ‖z‖ ≤ r₀ →
      IsUnit (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)).det ∧
      ∀ x, ((hopping L - z • (1 : Matrix (Site L) (Site L) ℂ))⁻¹ x x).im ≤
        ‖logRoot z‖ + C₀ * ‖z‖ + 8 * Real.pi / (L * z.im ^ 2))
    (h𝔪1 : 1 ≤ 𝔪) (hl : 𝔪 ^ 4 ≤ (l : ℝ)) (hE : |E| ≤ r₀ / 2) (hY1 : 1 ≤ Y) (hcY : 0 < cY)
    (hYlo : cY * Real.log 𝔪 ≤ Y)
    (hKk : 2 * ((Real.log 16 + |Real.log r₀| + Real.pi) / (2 * Real.pi) + C₀ * r₀ +
      8 * Real.pi) ≤ Real.log 𝔪)
    (u : ℝ) (hu : 𝔪 ^ (-(0.35 : ℝ)) * Y < u) (hur : u < r₀ / 2) (x : Site l) :
    ((hopping l - ((E : ℂ) + Complex.I * (u : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im ≤ Y / cY := by
  have h𝔪pos : 0 < 𝔪 := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hpi := Real.pi_gt_three
  set T : ℝ := 𝔪 ^ (-(0.35 : ℝ)) with hTdef
  have hT0 : 0 < T := by positivity
  have hTu : T < u := lt_of_le_of_lt (le_mul_of_one_le_right hT0.le (by linarith)) hu
  have hu0 : 0 < u := hT0.trans hTu
  set z : ℂ := (E : ℂ) + Complex.I * (u : ℂ) with hz
  have hzim : z.im = u := by simp [hz]
  have hzn : ‖z‖ ≤ r₀ := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    linarith [hE]
  have hzu : u ≤ ‖z‖ := by
    rw [← hzim]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have hz0 : 0 < ‖z‖ := hu0.trans_le hzu
  obtain ⟨-, hb⟩ := hfd l z (by rw [hzim]; exact hu0) hzn
  refine (hb x).trans ?_
  rw [hzim]
  -- `|log(16/|z|)| ≤ log 16 + .35 log 𝔪 + |log r₀|`
  have hlz1 : Real.log ‖z‖ ≤ |Real.log r₀| :=
    (Real.log_le_log hz0 hzn).trans (le_abs_self _)
  have hlz2 : -(0.35 * Real.log 𝔪) ≤ Real.log ‖z‖ := by
    have h := Real.log_le_log (by positivity) (hTu.le.trans hzu)
    rw [hTdef, Real.log_rpow h𝔪pos] at h
    linarith
  have hl16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlog16 : |Real.log (16 / ‖z‖)| ≤ Real.log 16 + 0.35 * Real.log 𝔪 + |Real.log r₀| := by
    rw [Real.log_div (by norm_num) hz0.ne', abs_le]
    have := abs_nonneg (Real.log r₀)
    constructor <;> linarith
  have hlr := (pa_logRoot_norm z).trans
    (div_le_div_of_nonneg_right (by linarith : |Real.log (16 / ‖z‖)| + Real.pi ≤
      Real.log 16 + 0.35 * Real.log 𝔪 + |Real.log r₀| + Real.pi) (by positivity))
  -- the grid term
  have hgrid : 8 * Real.pi / (l * u ^ 2) ≤ 8 * Real.pi := by
    have hlu : 1 ≤ (l : ℝ) * u ^ 2 := by
      have hT2 : 𝔪 ^ (-(0.7 : ℝ)) ≤ u ^ 2 := by
        have e : 𝔪 ^ (-(0.7 : ℝ)) = T ^ 2 := by
          rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪pos.le]
          norm_num
        rw [e]
        exact pow_le_pow_left₀ hT0.le hTu.le 2
      have h4 : 𝔪 ^ (4 : ℝ) * 𝔪 ^ (-(0.7 : ℝ)) = 𝔪 ^ (3.3 : ℝ) := by
        rw [← Real.rpow_add h𝔪pos]
        norm_num
      have h33 : 1 ≤ 𝔪 ^ (3.3 : ℝ) := Real.one_le_rpow h𝔪1 (by norm_num)
      have hl4' : 𝔪 ^ (4 : ℝ) ≤ (l : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hl
      have := mul_le_mul hl4' hT2 (by positivity) (Nat.cast_nonneg _)
      linarith
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hlu (by positivity : (0 : ℝ) ≤ 8 * Real.pi)
    linarith
  have hCz : C₀ * ‖z‖ ≤ C₀ * r₀ := mul_le_mul_of_nonneg_left hzn hC₀.le
  have hpi2 : 0.35 / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsplit : (Real.log 16 + 0.35 * Real.log 𝔪 + |Real.log r₀| + Real.pi) / (2 * Real.pi) =
      0.35 / (2 * Real.pi) * Real.log 𝔪 +
        (Real.log 16 + |Real.log r₀| + Real.pi) / (2 * Real.pi) := by ring
  have hlogY : Real.log 𝔪 ≤ Y / cY := by
    rw [le_div_iff₀ hcY, mul_comm]
    exact hYlo
  have h35 := mul_le_mul_of_nonneg_right hpi2 hlog0
  linarith

/-- The count of the union bound of §13.10: `N ≤ 3𝔪²` trials of failure `𝔪^{−(D_*+4)}` each and
a Gaussian event of probability `𝔪^{−D_*}/2` add up to at most `𝔪^{−D_*}` for `𝔪 ≥ 3`. -/
private theorem pa_count {𝔪 DS : ℝ} {N : ℕ} (h𝔪3 : 3 ≤ 𝔪) (hNle : (N : ℝ) ≤ 3 * 𝔪 ^ 2) :
    N * 𝔪 ^ (-(DS + 4)) + 𝔪 ^ (-DS) / 2 ≤ 𝔪 ^ (-DS) := by
  have h𝔪pos : 0 < 𝔪 := by linarith
  have e : 𝔪 ^ (-(DS + 4)) = 𝔪 ^ (-DS) * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹ := by
    rw [show -(DS + 4) = -DS + -2 + -2 by ring, Real.rpow_add h𝔪pos, Real.rpow_add h𝔪pos,
      Real.rpow_neg h𝔪pos.le (2 : ℝ), Real.rpow_two]
  have hp : 0 < 𝔪 ^ (-DS) := by positivity
  have h9 : 9 ≤ 𝔪 ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h𝔪3 2
    norm_num at this
    linarith
  have hq : 3 * 𝔪 ^ 2 * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_cancel_right₀ (by positivity : (𝔪 ^ 2) ≠ 0), ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  rw [e]
  have h0 : 0 ≤ (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹ := by positivity
  have h5 := mul_le_mul_of_nonneg_right hNle (mul_nonneg hp.le h0)
  have e3 := mul_le_mul_of_nonneg_left hq hp.le
  calc (N : ℝ) * (𝔪 ^ (-DS) * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹) + 𝔪 ^ (-DS) / 2 =
        N * (𝔪 ^ (-DS) * ((𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹)) + 𝔪 ^ (-DS) / 2 := by ring
    _ ≤ 3 * 𝔪 ^ 2 * (𝔪 ^ (-DS) * ((𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹)) + 𝔪 ^ (-DS) / 2 := by
        linarith
    _ = 𝔪 ^ (-DS) * (3 * 𝔪 ^ 2 * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹) + 𝔪 ^ (-DS) / 2 := by ring
    _ ≤ 𝔪 ^ (-DS) * (1 / 2) + 𝔪 ^ (-DS) / 2 := by linarith
    _ = 𝔪 ^ (-DS) := by ring

/-- (13.6) at the last node of the grid, through the trials of §13.10. For the
window exponent and the free gap constants, under the statement of §13.8 in the low ratio, there
is `C_p > 0`; for every `C_* > 0`, `B_* > 0`, `C_L ≥ 4`, `D_* > 0`, `a_ρ ≥ 19` there are `A_g`,
`𝔪₀` such that, in the window with a base `0 < 𝔟 ≤ 2𝔪`, the free gap data at every size in
`𝔪^{1/3} ≤ 𝔪' ≤ 𝔪`, on every grid with final time at most `d₀ log 𝔟` and mesh `≤ V^{−A_g}`, and for
every stopping index `τ` from node `0`, the bounds (13.6) with constant `C_p` fail at the last
node `n < τ` before the first failure of the node conditions of §13.9 at `Δ = C_*Y^{−.15}` with
probability at most `𝔪^{−D_*}`. -/
theorem cl_passive (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (hlo : LowRatioOut aE cg Cg) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ Cs Bs CL DS aρ : ℝ, 0 < Cs → 0 < Bs → 4 ≤ CL → 0 < DS → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω |
      n < min (τ ω) (lateNodeStop E 𝔪 ρ (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g ω) ∧
      ¬ PassiveBound (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) n ω, gridTime g n)
          ((rootPath E (1 / 𝔪) ρ m g ω n).getD 0)) Cp} ≤ 𝔪 ^ (-DS) := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hfd⟩ := passive_freeDiag
  have hpi := Real.pi_gt_three
  set cY : ℝ := min aE 1 / (4 * Real.pi) with hcYdef
  have hmin0 : 0 < min aE 1 := lt_min haE one_pos
  have hcY : 0 < cY := by positivity
  have hcY1 : cY ≤ 1 := by
    rw [hcYdef, div_le_one (by positivity)]
    linarith [min_le_right aE 1]
  have hbd0 : 0 < passive_diagBound cY r₀ := by
    unfold passive_diagBound
    have : 0 < 8 / (3 * r₀) := by positivity
    have : 0 ≤ (5 / (4 * cY) + 5 / 2) / (cY / 4) * (1 + (7 / 2 + 7 / (4 * cY)) / (cY / 4)) ^ 2 *
      (5 / (4 * cY)) := by positivity
    have : 0 ≤ 5 / 4 / (3 / 4) * (1 + 1 / (3 / 4)) ^ 2 * (1 / cY) := by positivity
    have : (0 : ℝ) ≤ 5 / 2 / (3 / 4) * (1 + 5 / 4 / (3 / 4)) ^ 2 * (5 / 4) := by norm_num
    linarith
  set A : ℝ := 4 / 3 * passive_diagBound cY r₀ with hAdef
  have hA0 : 0 < A := by positivity
  refine ⟨max (Real.sqrt A) (371 * A), lt_max_of_lt_right (by positivity), ?_⟩
  intro Cs Bs CL DS aρ hCs hBs hCL hDS haρ
  obtain ⟨Cs', Ag, 𝔪f, hCs', hF⟩ := late_fieldClause aE cg Cg haE hcg hCg hlo (3 * CL + 1)
    (3 * (DS + 4)) aρ (by linarith) (by positivity) haρ
  obtain ⟨𝔪t, hTs⟩ := trial_scales
  obtain ⟨𝔪s, hsc⟩ := late_scales aE haE
  obtain ⟨𝔪c, hcen⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  set Kk : ℝ := 2 * ((Real.log 16 + |Real.log r₀| + Real.pi) / (2 * Real.pi) + C₀ * r₀ +
    8 * Real.pi) with hKk
  -- every threshold on `𝔪` holds for large `𝔪`
  have hev : ∀ᶠ 𝔪 : ℝ in Filter.atTop, (3 ≤ 𝔪 ∧ 𝔪s ≤ 𝔪 ∧ 𝔪c ≤ 𝔪 ∧ 𝔪t ≤ 𝔪) ∧
      max 𝔪s (max 𝔪c (max 𝔪f 1)) ≤ 𝔪 ^ (1 / 3 : ℝ) ∧ 12 / cY ≤ Real.log 𝔪 ∧
      Cs * (cY * Real.log 𝔪) ^ (-(0.15 : ℝ)) ≤ 1 / 4 ∧
      Cs' * (cY / 3 * Real.log 𝔪) ^ (-(0.15 : ℝ)) ≤ 1 / 4 ∧ 4 ≤ 𝔪 ^ (0.05 : ℝ) ∧
      𝔪 ^ (-aE) ≤ r₀ / 2 ∧ Kk ≤ Real.log 𝔪 ∧
      (𝔪 ^ (0.2 : ℝ)) ^ (5 * (2 * CL + DS)) * Real.exp (-(1 / 2) * 𝔪 ^ (0.2 : ℝ)) ≤ 1 / 4 := by
    have hlogc : ∀ c : ℝ, 0 < c → Filter.Tendsto (fun 𝔪 : ℝ => (c * Real.log 𝔪) ^ (-(0.15 : ℝ)))
        Filter.atTop (nhds 0) := fun c hc =>
      (tendsto_rpow_neg_atTop (by norm_num)).comp (Real.tendsto_log_atTop.const_mul_atTop hc)
    have e1 := ((hlogc cY hcY).const_mul Cs).eventually_le_const
      (show Cs * 0 < 1 / 4 by norm_num)
    have e2 := ((hlogc (cY / 3) (by positivity)).const_mul Cs').eventually_le_const
      (show Cs' * 0 < 1 / 4 by norm_num)
    have e3 := (tendsto_rpow_neg_atTop haE).eventually_le_const (half_pos hr₀)
    have e4 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 * (2 * CL + DS)) (1 / 2)
      (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.2))).eventually_le_const
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [Filter.eventually_ge_atTop 3, Filter.eventually_ge_atTop 𝔪s,
      Filter.eventually_ge_atTop 𝔪c, Filter.eventually_ge_atTop 𝔪t,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop
        (max 𝔪s (max 𝔪c (max 𝔪f 1))),
      Real.tendsto_log_atTop.eventually_ge_atTop (12 / cY), e1, e2,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).eventually_ge_atTop 4, e3,
      Real.tendsto_log_atTop.eventually_ge_atTop Kk, e4] with 𝔪 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      a11 a12
    exact ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8, a9, a10, a11, a12⟩
  obtain ⟨𝔪₀, h𝔪₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Ag, 𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 l _ hl hlC E hE m hm hgapR n Ωs _ P _ g hT hmesh ρ τ hτ
  obtain ⟨⟨h𝔪3, h𝔪s, h𝔪c, h𝔪t⟩, h13max, hlog12, hCsY, hCs'Y, h005, haEr, hKk', hexpb⟩ :=
    h𝔪₀ 𝔪 h𝔪
  have h𝔪pos : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hlog0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hcube : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 :=
    (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans
      (Real.rpow_one 𝔪).le
  have h13s : 𝔪s ≤ 𝔪 ^ (1 / 3 : ℝ) := (le_max_left _ _).trans h13max
  have h13c : 𝔪c ≤ 𝔪 ^ (1 / 3 : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans h13max
  have h13f : max 𝔪f 1 ≤ 𝔪 ^ (1 / 3 : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans h13max
  -- the final time, the remaining variance `ρ_v` and the height `Y`
  have hsT : gridTime g n = g.time (Fin.last n) := pa_gridTime g
  have hs0 : 0 ≤ gridTime g n := by
    rw [hsT, ← g.time_zero]
    exact g.strictMono.monotone (Fin.zero_le _)
  set ρv : ℝ := remVar (1 / 𝔪) (gridTime g n) with hρvdef
  have hρv : 0 < ρv := by rw [hρvdef]; unfold remVar; positivity
  obtain ⟨hYlo, hYhi⟩ := hsc 𝔪 h𝔪s l hl E hE m hm
  set Y : ℝ := m.im with hYdef
  have hY12 : 12 ≤ cY * Real.log 𝔪 := by rwa [div_le_iff₀ hcY, mul_comm] at hlog12
  have hY4 : 4 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hmre : |m.re| ≤ 1 := pa_re_le ((hcen 𝔪 h𝔪c l hl E hE).2 m hm).1
  have hP1 : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set T : ℝ := 𝔪 ^ (-(0.35 : ℝ)) with hTdef
  have hT0 : 0 < T := by positivity
  -- the trials `j ≥ 1` with `2^jρ_v ≤ 𝔪^{−.35}` and their failure events
  have htrial : ∀ j : ℕ, ∃ S : Set (GridSpace (Site l) n Ωs),
      (gridMeasure P).real S ≤ 𝔪 ^ (-(DS + 4)) ∧ (1 ≤ j → 2 ^ j * ρv ≤ T → ∀ ω ∉ S,
        ∃ (ν' : Site l → ℂ) (Y' : ℝ), cY / 3 * Y ≤ Y' ∧ Y' ≤ Y / cY ∧
          IsPositiveRoot (respHam (gridX g (1 / 𝔪) n ω)) E (2 ^ j * ρv) ν' ∧
          ∀ z, 3 / 4 * Y' ≤ (ν' z).im ∧ (ν' z).im ≤ 5 / 4 * Y' ∧ |(ν' z).re| ≤ Y' / 2) := by
    intro j
    by_cases hj : 1 ≤ j ∧ 2 ^ j * ρv ≤ T
    swap
    · exact ⟨∅, by rw [measureReal_empty]; positivity, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    obtain ⟨hj1, hjT⟩ := hj
    set ρ' : ℝ := 2 ^ j * ρv with hρ'def
    have h2j : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj1
    have hρ'1 : 2 * remVar (1 / 𝔪) (gridTime g n) ≤ ρ' :=
      mul_le_mul_of_nonneg_right h2j hρv.le
    obtain ⟨h13, hle, hlog⟩ := hTs 𝔪 𝔟 (gridTime g n) ρ' h𝔪t h𝔟 h𝔟2 hs0 (hsT ▸ hT) hρ'1 hjT
    set γ' : ℝ := 1 / 𝔪 - remVar (1 / 𝔪) (gridTime g n) + ρ' with hγ'def
    set 𝔪' : ℝ := 1 / γ' with h𝔪'def
    have hρ'pos : 0 < ρ' := by positivity
    have h𝔪'pos : 0 < 𝔪' := lt_of_lt_of_le (by positivity) h13
    have hγ'pos : 0 < γ' := by
      have := h𝔪'pos
      rw [h𝔪'def] at this
      exact one_div_pos.mp this
    have hγ'inv : 1 / 𝔪' = γ' := by rw [h𝔪'def, one_div_one_div]
    have h𝔪'1 : 1 ≤ 𝔪' := le_trans (le_max_right _ _) (h13f.trans h13)
    -- the free root, the height and the window at the trial size
    have hl4 : 𝔪' ^ 4 ≤ (l : ℝ) := le_trans (pow_le_pow_left₀ h𝔪'pos.le hle 4) hl
    have hE' : |E| ≤ 𝔪' ^ (-aE) := by
      refine hE.trans ?_
      rw [Real.rpow_neg h𝔪pos.le, Real.rpow_neg h𝔪'pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h𝔪'pos _) (Real.rpow_le_rpow h𝔪'pos.le hle haE.le)
    obtain ⟨⟨m', hm', -⟩, hcen'⟩ := hcen 𝔪' (h13c.trans h13) l hl4 E hE'
    have hm're : |m'.re| ≤ 1 := pa_re_le (hcen' m' hm').1
    obtain ⟨hY'lo, hY'hi⟩ := hsc 𝔪' (h13s.trans h13) l hl4 E hE' m' hm'
    have hlog'lo : 1 / 3 * Real.log 𝔪 ≤ Real.log 𝔪' := by
      have h := Real.log_le_log (by positivity) h13
      rwa [Real.log_rpow h𝔪pos] at h
    have hlog'hi : Real.log 𝔪' ≤ Real.log 𝔪 := Real.log_le_log h𝔪'pos hle
    have hY'3 : cY / 3 * Real.log 𝔪 ≤ m'.im := by
      have := mul_le_mul_of_nonneg_left hlog'lo hcY.le
      linarith
    have hY'4 : 4 ≤ m'.im := by linarith
    have hY'0 : 0 < m'.im := by linarith
    -- the trial grid
    have hγγ' : 1 / 𝔪 ≤ 1 / 𝔪' := by
      rw [div_le_div_iff₀ h𝔪pos h𝔪'pos]
      linarith
    obtain ⟨g', hid, hstep, hmesh'⟩ := trialGrid_exists g (1 / 𝔪) (1 / 𝔪') hγ hγγ'
    have hgX : ∀ (k : ℕ) (ω : GridSpace (Site l) n Ωs),
        gridX g' (1 / 𝔪') k ω = gridX g (1 / 𝔪) k ω := fun k ω => by
      funext x
      simp only [gridX, hstep]
    have hsT' : gridTime g' n = g'.time (Fin.last n) := pa_gridTime g'
    have hρ'eq : remVar (1 / 𝔪') (gridTime g' n) = ρ' := by
      have h1 := hid (Fin.last n)
      rw [← hsT', ← hsT] at h1
      unfold remVar
      rw [hγ'inv] at h1 ⊢
      have : remVar (1 / 𝔪) (gridTime g n) = 1 / 𝔪 * Real.exp (-gridTime g n) := rfl
      rw [hγ'def] at h1 ⊢
      linarith
    have hfin : g'.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔪' := by
      have hexp : Real.exp (-g'.time (Fin.last n)) = ρ' / γ' := by
        rw [eq_div_iff hγ'pos.ne', ← hρ'eq, hsT', mul_comm]
        unfold remVar
        rw [hγ'inv]
      have hlg : g'.time (Fin.last n) = Real.log (γ' / ρ') := by
        rw [← inv_div, Real.log_inv, ← hexp, Real.log_exp, neg_neg]
      rw [hlg]
      exact hlog.le
    have hmesh'' : g'.MeshCond ((l : ℝ) ^ 2) Ag := le_trans hmesh' hmesh
    have hlC' : (l : ℝ) ≤ 𝔪' ^ (3 * CL + 1) := by
      have h𝔪le : 𝔪 ≤ 𝔪' ^ 3 := by
        have h := pow_le_pow_left₀ (Real.rpow_nonneg h𝔪pos.le (1 / 3 : ℝ)) h13 3
        have e : (𝔪 ^ (1 / 3 : ℝ)) ^ 3 = 𝔪 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪pos.le]
          norm_num
        rwa [e] at h
      refine hlC.trans ?_
      calc 𝔪 ^ CL ≤ (𝔪' ^ 3) ^ CL := Real.rpow_le_rpow h𝔪pos.le h𝔪le (by linarith)
        _ = 𝔪' ^ (3 * CL) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪'pos.le]
            norm_num
        _ ≤ 𝔪' ^ (3 * CL + 1) := Real.rpow_le_rpow_of_exponent_le h𝔪'1 (by linarith)
    have hprob := hF 𝔪' ((le_max_left _ _).trans (h13f.trans h13)) l hl4 hlC' E hE' m' hm'
      (hgapR 𝔪' h13 hle m' hm') n Ωs P g' hfin hmesh''
    refine ⟨_, hprob.trans ?_, fun _ _ ω hω => ?_⟩
    · -- `𝔪'^{−3(D_*+4)} ≤ 𝔪^{−(D_*+4)}`
      calc 𝔪' ^ (-(3 * (DS + 4))) ≤ (𝔪 ^ (1 / 3 : ℝ)) ^ (-(3 * (DS + 4))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h13 (by linarith)
        _ = 𝔪 ^ (-(DS + 4)) := by
            rw [← Real.rpow_mul h𝔪pos.le]
            congr 1
            ring
    · -- the trial root on the good event
      rw [Set.notMem_compl_iff] at hω
      obtain ⟨hsome, hsup⟩ := hω
      obtain ⟨ν', hν'⟩ := Option.isSome_iff_exists.mp hsome
      have hroot' := pa_rootPath_spec n hν'
      rw [hgX, hρ'eq] at hroot'
      have hsup' : supNorm (fun x => ν' x / (m'.im : ℂ) - m' / (m'.im : ℂ)) ≤ 1 / 4 := by
        have e : (rootPath E (1 / 𝔪') (((l : ℝ) ^ 2) ^ (-aρ)) m' g' ω n).getD 0 = ν' := by
          rw [hν']
          rfl
        rw [e] at hsup
        refine hsup.trans (le_trans ?_ hCs'Y)
        refine mul_le_mul_of_nonneg_left ?_ hCs'.le
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hY'3 (by norm_num)
      refine ⟨ν', m'.im, ?_, ?_, hroot', pa_field ν' m' hY'4 hm're hsup'⟩
      · have := mul_le_mul_of_nonneg_left hYhi (by positivity : (0 : ℝ) ≤ cY / 3)
        linarith
      · rw [le_div_iff₀ hcY]
        have := mul_le_mul_of_nonneg_right (hY'hi.trans hlog'hi) hcY.le
        linarith
  choose S hS hSok using htrial
  -- the Gaussian event `max_x |X_x| > 𝔪^{−.4}`
  set t : ℝ := 𝔪 ^ (-(0.4 : ℝ)) with htdef
  have ht0 : 0 < t := by positivity
  set Gb : Set (GridSpace (Site l) n Ωs) := {ω | ∃ x, t < |gridX g (1 / 𝔪) n ω x|} with hGbdef
  have hGb : (gridMeasure P).real Gb ≤ 𝔪 ^ (-DS) / 2 := pa_gauss P g h𝔪1 hlC hexpb
  -- the number of trials: `2^jρ_v ≤ 𝔪^{−.35}` forces `j < N = ⌈2𝔪²⌉`
  set N : ℕ := ⌈2 * 𝔪 ^ 2⌉₊ with hNdef
  have hNle : (N : ℝ) ≤ 3 * 𝔪 ^ 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * 𝔪 ^ 2 by positivity)
    have : (1 : ℝ) ≤ 𝔪 ^ 2 := one_le_pow₀ h𝔪1
    linarith
  have hjN : ∀ j : ℕ, 2 ^ j * ρv ≤ T → j < N := by
    intro j hj
    have hes : Real.exp (gridTime g n) ≤ 2 * 𝔪 := by
      have h1 : gridTime g n ≤ Real.log (2 * 𝔪) := by
        have h2 := Real.log_le_log h𝔟 h𝔟2
        have h3 : 0 ≤ Real.log (2 * 𝔪) := Real.log_nonneg (by linarith)
        rw [hsT]
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1e-10)
        linarith
      calc Real.exp (gridTime g n) ≤ Real.exp (Real.log (2 * 𝔪)) := Real.exp_le_exp.mpr h1
        _ = 2 * 𝔪 := Real.exp_log (by positivity)
    have hρlo : 1 ≤ 2 * 𝔪 ^ 2 * ρv := by
      rw [hρvdef]
      unfold remVar
      rw [Real.exp_neg]
      have he := Real.exp_pos (gridTime g n)
      rw [show 2 * 𝔪 ^ 2 * (1 / 𝔪 * (Real.exp (gridTime g n))⁻¹) =
        2 * 𝔪 / Real.exp (gridTime g n) by field_simp, le_div_iff₀ he]
      linarith
    have hT1 : T ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num)
    have h2j : (2 : ℝ) ^ j ≤ 2 * 𝔪 ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (hj.trans hT1) (by positivity : (0 : ℝ) ≤ 2 * 𝔪 ^ 2)
      calc (2 : ℝ) ^ j = 2 ^ j * 1 := (mul_one _).symm
        _ ≤ 2 ^ j * (2 * 𝔪 ^ 2 * ρv) := mul_le_mul_of_nonneg_left hρlo (by positivity)
        _ = 2 * 𝔪 ^ 2 * (2 ^ j * ρv) := by ring
        _ ≤ 2 * 𝔪 ^ 2 * 1 := h
        _ = 2 * 𝔪 ^ 2 := mul_one _
    have hjlt : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
    have : (j : ℝ) < N := lt_of_lt_of_le (hjlt.trans_le h2j) (Nat.le_ceil _)
    exact_mod_cast this
  -- the event is inside the union of the trial failures and the Gaussian event
  have hsub : {ω : GridSpace (Site l) n Ωs |
      n < min (τ ω) (lateNodeStop E 𝔪 ρ (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g ω) ∧
      ¬ PassiveBound (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) n ω, gridTime g n)
          ((rootPath E (1 / 𝔪) ρ m g ω n).getD 0)) (max (Real.sqrt A) (371 * A))} ⊆
      (⋃ j ∈ Finset.range N, S j) ∪ Gb := by
    intro ω ⟨hlt, hnp⟩
    by_contra hout
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, not_or, not_exists] at hout
    obtain ⟨hS', hG'⟩ := hout
    apply hnp
    have hX : ∀ z, |gridX g (1 / 𝔪) n ω z| ≤ t := fun z => by
      by_contra hz
      exact hG' ⟨z, not_le.mp hz⟩
    have hnode : LateNode E 𝔪 ρ (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g ω n :=
      ((lateNodeStop_isStopIdx (Ωs := Ωs) E 𝔪 ρ _ Bs m g).2 ω).1 n
        (lt_of_lt_of_le hlt (min_le_right _ _))
    obtain ⟨hsome, hcmp, -, -, -⟩ := hnode
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hsome
    have hgetD : (rootPath E (1 / 𝔪) ρ m g ω n).getD 0 = ν := by
      rw [hν]
      rfl
    have hroot := pa_rootPath_spec n hν
    have hsup : supNorm (fun x => ν x / (m.im : ℂ) - m / (m.im : ℂ)) ≤ 1 / 4 := by
      have h0 : ∀ M : Matrix (Site l) (Site l) ℂ, 0 ≤ opNorm M := fun M =>
        Real.sInf_nonneg fun _ ht => ht.1
      have hc := hcmp
      simp only [hgetD] at hc
      refine le_trans (le_of_add_le_of_nonneg_left hc (h0 _)) (le_trans ?_ hCsY)
      refine mul_le_mul_of_nonneg_left ?_ hCs.le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hYlo (by norm_num)
    have hνb := pa_field ν m hY4 hmre hsup
    -- the trials, the free bound and the diagonal
    have htr : ∀ j : ℕ, 1 ≤ j → 2 ^ j * ρv ≤ T → ∃ (ν' : Site l → ℂ) (Y' : ℝ),
        cY / 3 * Y ≤ Y' ∧ Y' ≤ Y / cY ∧
        IsPositiveRoot (respHam (gridX g (1 / 𝔪) n ω)) E (2 ^ j * ρv) ν' ∧
        ∀ z, 3 / 4 * Y' ≤ (ν' z).im ∧ (ν' z).im ≤ 5 / 4 * Y' ∧ |(ν' z).re| ≤ Y' / 2 :=
      fun j hj1 hjT => hSok j hj1 hjT ω (hS' j (hjN j hjT))
    have ht4 : 4 * t ≤ T := by
      have e : T = t * 𝔪 ^ (0.05 : ℝ) := by
        rw [hTdef, htdef, ← Real.rpow_add h𝔪pos]
        norm_num
      rw [e]
      have := mul_le_mul_of_nonneg_left h005 ht0.le
      linarith
    have hfree := pa_free (l := l) (E := E) hC₀ hfd h𝔪1 hl (hE.trans haEr) (by linarith) hcY
      hYlo hKk'
    obtain ⟨hm0, hmass, ⟨R, hR, hC⟩, hw⟩ := passive_entry E (1 / 𝔪) m.im (gridTime g n)
      (gridX g (1 / 𝔪) n ω) ν hγ hY0 hroot
    rw [hgetD]
    refine passive_reduce _ R hR hC hm0 (fun x => (hmass x).1) A hA0.le (fun w hw1 x => ?_)
    obtain ⟨hdet, hN⟩ := hw w hw1
    have hcore := pa_core E ρv Y T t r₀ cY (gridX g (1 / 𝔪) n ω) ν hρv hY4 hT0 ht4 hr₀ hcY hcY1
      hroot hνb htr hX hfree w hw1 hdet x
    rw [hN x, (hmass x).2]
    obtain ⟨h1, -, -⟩ := hνb x
    have hy0 : 0 < (ν x).im := by linarith
    have hρy : 0 ≤ ρv * (ν x).im := by positivity
    calc remVar (1 / 𝔪) (gridTime g n) * (ν x).im * _ ≤
        ρv * (ν x).im * (passive_diagBound cY r₀ * Y) :=
          mul_le_mul_of_nonneg_left hcore hρy
      _ ≤ ρv * (ν x).im * (passive_diagBound cY r₀ * (4 / 3 * (ν x).im)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hbd0.le) hρy
          linarith
      _ = A * (ρv * (ν x).im ^ 2) := by rw [hAdef]; ring
  -- the union bound
  calc (gridMeasure P).real _ ≤ (gridMeasure P).real ((⋃ j ∈ Finset.range N, S j) ∪ Gb) :=
        measureReal_mono hsub
    _ ≤ (gridMeasure P).real (⋃ j ∈ Finset.range N, S j) + (gridMeasure P).real Gb :=
        measureReal_union_le _ _
    _ ≤ (∑ j ∈ Finset.range N, (gridMeasure P).real (S j)) + 𝔪 ^ (-DS) / 2 :=
        add_le_add (measureReal_biUnion_finset_le _ _) hGb
    _ ≤ N * 𝔪 ^ (-(DS + 4)) + 𝔪 ^ (-DS) / 2 := by
        refine add_le_add_left ?_ _
        calc ∑ j ∈ Finset.range N, (gridMeasure P).real (S j) ≤
              ∑ _j ∈ Finset.range N, 𝔪 ^ (-(DS + 4)) := Finset.sum_le_sum fun j _ => hS j
          _ = N * 𝔪 ^ (-(DS + 4)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 𝔪 ^ (-DS) := pa_count h𝔪3 hNle


end Anderson2D.Evol
