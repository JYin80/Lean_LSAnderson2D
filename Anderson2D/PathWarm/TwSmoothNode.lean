module

public import Anderson2D.PathWarm.TwLines
public import Anderson2D.PathWarm.TsSmoothHeat
public import Anderson2D.Stage.SmoothWindow

/-!
# The nodes of the stages at the transition

§20 [tw:sec], the last estimate of (20.2) [tw:bounds]. At a node of a stage of the `ℰ`-process
where the scalar part of (14.2) [wa:ordinary] holds against the frozen reference at `𝔪`: the
positive root, the inverse bound, the field cap, the gap of the Laplacian, the sizes, the
continuation on the step ball, the path up to the node and the step of `Q` and `𝒫^♮`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.Fourier

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The frozen reference -/

/-- Parseval on the torus: `Σ_k |f̂_k|² = l² Σ_x f_x²`. -/
private theorem TwSmoothNode_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have h := sum_norm_sq_fourier (L := l) (fun k => ∑ x, (f x : ℂ) * phase l k x) 0
  have hinv : ∀ b : Site l, ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, phase l k (0 - b) *
      (∑ x, (f x : ℂ) * phase l k x) = f b := by
    intro b
    have hmul : ∀ k x : Site l, phase l k (0 - b) * phase l k x = phase l (x - b) k := by
      intro k x
      unfold phase
      have e1 : (x - b).1 * k.1 = k.1 * (0 - b).1 + k.1 * x.1 := by
        simp only [Prod.fst_sub, Prod.fst_zero]
        ring
      have e2 : (x - b).2 * k.2 = k.2 * (0 - b).2 + k.2 * x.2 := by
        simp only [Prod.snd_sub, Prod.snd_zero]
        ring
      rw [e1, e2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    have hsum : ∑ k : Site l, phase l k (0 - b) * (∑ x, (f x : ℂ) * phase l k x) =
        ∑ x, (f x : ℂ) * ∑ k, phase l (x - b) k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← hmul k x]
      ring
    rw [hsum]
    simp only [phase_sum, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    field_simp
  simp only [hinv, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [h]
  field_simp

omit [NeZero l] in
/-- A vanishing cyclic distance to `0` is the zero residue. -/
private theorem TwSmoothNode_cyclicDist_eq_zero (j : ZMod l) (h : cyclicDist j 0 = 0) :
    j = 0 := by
  unfold cyclicDist at h
  rw [sub_zero, zero_sub] at h
  rcases min_eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (ZMod.val_eq_zero j).mp h1
  · exact neg_eq_zero.mp ((ZMod.val_eq_zero (-j)).mp h1)

/-- The lowest nonzero frequency: `|ξ_k| ≥ 2π/l` for `k ≠ 0`. -/
private theorem TwSmoothNode_freqNorm_ge (k : Site l) (hk : k ≠ 0) :
    2 * Real.pi / l ≤ freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 1 ≤ a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have hb0 : 0 ≤ b := Nat.cast_nonneg _
    have h1 : cyclicDist k.1 0 = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ (cyclicDist k.1 0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith
    have h2 : cyclicDist k.2 0 = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ (cyclicDist k.2 0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith
    exact hk (Prod.ext (TwSmoothNode_cyclicDist_eq_zero _ h1)
      (TwSmoothNode_cyclicDist_eq_zero _ h2))
  have h1 : 1 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have h2 : 0 ≤ 2 * Real.pi / l := by positivity
  calc 2 * Real.pi / l = 2 * Real.pi / l * 1 := (mul_one _).symm
    _ ≤ 2 * Real.pi / l * Real.sqrt (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left h1 h2

/-- `f·Π₀f = Σ_x f_x² − (Σ_x f_x)²/l²`. -/
private theorem TwSmoothNode_off (f : Site l → ℝ) :
    f ⬝ᵥ (offConst *ᵥ f) = (∑ x, f x ^ 2) - ((l : ℝ) ^ 2)⁻¹ * (∑ x, f x) ^ 2 := by
  have hP : ∀ x, (constProj *ᵥ f) x = ((l : ℝ) ^ 2)⁻¹ * ∑ y, f y := by
    intro x
    simp only [constProj, mulVec, dotProduct, of_apply, stb_card, ← Finset.mul_sum]
  rw [offConst, sub_mulVec, one_mulVec, dotProduct_sub]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => (sq _).symm
  · simp only [dotProduct, hP, ← Finset.sum_mul]
    ring

/-- The constant `K_c = 4/min(1, c) + 1` of the cap `V = K_c l²` at the transition. -/
def TwSmoothNode_K (c : ℝ) : ℝ := 4 / min 1 c + 1

/-- `K_c ≥ 1` for `c > 0`. -/
theorem TwSmoothNode_one_le_K {c : ℝ} (hc : 0 < c) : 1 ≤ TwSmoothNode_K c := by
  unfold TwSmoothNode_K
  have : 0 ≤ 4 / min 1 c := div_nonneg (by norm_num) (lt_min one_pos hc).le
  linarith

/-- The gap of the Laplacian from the lower form line, under (19.3) [ts:freq]: if
`(1/2)𝓛̄_s ≼ 𝓛`, `0 ≤ s`, `Y ≤ e^s` and `l² c₀ e^{−s} ≥ 1`, then `(K_c l²)⁻¹ Π₀ ≼ 𝓛`. -/
theorem TwSmoothNode_gap {c C E 𝔪 : ℝ} {m : ℂ} (hc : 0 < c) (h𝔪 : 0 < 𝔪)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : TsGapOrig l 𝔪 E m c C) (s : ℝ) (hs : 0 ≤ s)
    (hYs : m.im ≤ Real.exp s)
    (hlow : 1 ≤ (l : ℝ) ^ 2 * ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s)))
    (Lap : Matrix (Site l) (Site l) ℝ)
    (hLoew : LoewnerLe ((1 / 2 : ℝ) • refL (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
      ((1 / 𝔪) ^ 2 * m.im ^ 3) s) Lap) (f : Site l → ℝ) :
    (TwSmoothNode_K c * (l : ℝ) ^ 2)⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (Lap *ᵥ f) := by
  have hmain := tsSmoothHeat_low hc h𝔪 hm hgap s hs hYs Lap hLoew f
  set cs : ℝ := (1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s) with hcs
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hF
  have hmain' : min 1 c / 4 * cs * (((l : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm l k ^ 2 / cs) * F k) ≤ f ⬝ᵥ (Lap *ᵥ f) := hmain
  refine le_trans ?_ hmain'
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hL : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos hl 2
  have hcs0 : 0 < cs := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hL.le h]
  have hF0 : ∀ k, 0 ≤ F k := fun k => sq_nonneg _
  have h0 : F 0 = (∑ x, f x) ^ 2 := by
    have : ∑ x, (f x : ℂ) * phase l 0 x = ((∑ x, f x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [phase]
    simp only [hF, this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set S : ℝ := ∑ k ∈ Finset.univ.erase 0, F k with hS
  have hSsum : S = (l : ℝ) ^ 2 * (∑ x, f x ^ 2) - (∑ x, f x) ^ 2 := by
    have h1 := Finset.sum_erase_add Finset.univ F (Finset.mem_univ (0 : Site l))
    have h2 := TwSmoothNode_parseval f
    have h3 : ∑ k, F k = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := h2
    linarith
  have hoff : f ⬝ᵥ (offConst *ᵥ f) = ((l : ℝ) ^ 2)⁻¹ * S := by
    rw [TwSmoothNode_off, hSsum]
    field_simp
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hF0 k
  set μ : ℝ := min cs ((2 * Real.pi / l) ^ 2) with hμ
  have hμ0 : 0 ≤ μ := le_min hcs0.le (sq_nonneg _)
  have hμS : μ * S ≤ cs * ∑ k, min 1 (freqNorm l k ^ 2 / cs) * F k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
      (fun k _ _ => mul_nonneg hcs0.le (mul_nonneg
        (le_min zero_le_one (div_nonneg (sq_nonneg _) hcs0.le)) (hF0 k))))
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    have h1 := TwSmoothNode_freqNorm_ge k hk0
    have h2 : (2 * Real.pi / l) ^ 2 ≤ freqNorm l k ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : μ ≤ cs * min 1 (freqNorm l k ^ 2 / cs) := by
      rw [mul_min_of_nonneg _ _ hcs0.le, mul_one, mul_div_cancel₀ _ hcs0.ne']
      exact min_le_min_left _ h2
    calc μ * F k ≤ cs * min 1 (freqNorm l k ^ 2 / cs) * F k :=
          mul_le_mul_of_nonneg_right h3 (hF0 k)
      _ = cs * (min 1 (freqNorm l k ^ 2 / cs) * F k) := mul_assoc _ _ _
  have hLμ : 1 ≤ (l : ℝ) ^ 2 * μ := by
    rw [hμ, mul_min_of_nonneg _ _ hL.le]
    refine le_min hlow ?_
    have : (l : ℝ) ^ 2 * (2 * Real.pi / l) ^ 2 = 4 * Real.pi ^ 2 := by
      field_simp
      ring
    rw [this]
    nlinarith [Real.two_le_pi]
  have hmc : 0 < min 1 c := lt_min one_pos hc
  have hK : 1 ≤ min 1 c / 4 * TwSmoothNode_K c := by
    have : min 1 c / 4 * TwSmoothNode_K c = 1 + min 1 c / 4 := by
      unfold TwSmoothNode_K
      field_simp
    linarith
  have hKL : 0 < TwSmoothNode_K c * (l : ℝ) ^ 2 :=
    mul_pos (lt_of_lt_of_le one_pos (TwSmoothNode_one_le_K hc)) hL
  have h1 : (TwSmoothNode_K c * (l : ℝ) ^ 2)⁻¹ ≤ min 1 c / 4 * μ := by
    rw [inv_le_iff_one_le_mul₀ hKL]
    have h2 : 1 * 1 ≤ (min 1 c / 4 * TwSmoothNode_K c) * ((l : ℝ) ^ 2 * μ) :=
      mul_le_mul hK hLμ zero_le_one (le_trans zero_le_one hK)
    linarith [show (min 1 c / 4 * TwSmoothNode_K c) * ((l : ℝ) ^ 2 * μ) =
      min 1 c / 4 * μ * (TwSmoothNode_K c * (l : ℝ) ^ 2) by ring]
  have h3 : (TwSmoothNode_K c * (l : ℝ) ^ 2)⁻¹ * S ≤
      min 1 c / 4 * (cs * ∑ k, min 1 (freqNorm l k ^ 2 / cs) * F k) := by
    refine le_trans (mul_le_mul_of_nonneg_right h1 hS0) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hμS (by positivity)
  rw [hoff]
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hL.le)
  calc (TwSmoothNode_K c * (l : ℝ) ^ 2)⁻¹ * (((l : ℝ) ^ 2)⁻¹ * S)
      = ((l : ℝ) ^ 2)⁻¹ * ((TwSmoothNode_K c * (l : ℝ) ^ 2)⁻¹ * S) := by ring
    _ ≤ ((l : ℝ) ^ 2)⁻¹ *
        (min 1 c / 4 * (cs * ∑ k, min 1 (freqNorm l k ^ 2 / cs) * F k)) := h4
    _ = min 1 c / 4 * cs * (((l : ℝ) ^ 2)⁻¹ *
        ∑ k, min 1 (freqNorm l k ^ 2 / cs) * F k) := by ring

/-! ### The facts of the frame -/

/-- The numerical facts of the transition frame at the nodes: the free root `m` with (19.2)
[ts:root] and (19.3) [ts:freq] at `𝔪`, the sizes of `𝔟` against `𝔪`, the error `Δ` and the side
`l`. -/
structure TwSmoothNode_Env (l : ℕ) [NeZero l] (E 𝔪 𝔟 c C Δ Ab B₀ : ℝ) (m : ℂ) : Prop where
  /-- `𝔪 ≥ 2`. -/
  h𝔪 : 2 ≤ 𝔪
  /-- The constant `c` is positive. -/
  hc : 0 < c
  /-- `c ≤ Y`. -/
  hcY : c ≤ m.im
  /-- `𝔟 > 1`. -/
  h𝔟 : 1 < 𝔟
  /-- `𝔪 ≤ 𝔟^{A_b}`. -/
  h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab
  /-- The free root at `γ = 1/𝔪`. -/
  hm : FreeRoot l E (1 / 𝔪) m
  /-- The first two bounds of (19.3) [ts:freq]. -/
  hgap : TsGapOrig l 𝔪 E m c C
  /-- `𝔟^{−d/10⁴} ≤ 1/4`. -/
  hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4
  /-- `Δ > 0`. -/
  hΔ0 : 0 < Δ
  /-- `Δ ≤ 1/4`. -/
  hΔ : Δ ≤ 1 / 4
  /-- `Y ≤ e^{d log 𝔟}`. -/
  hYs : m.im ≤ Real.exp (dExp * Real.log 𝔟)
  /-- `‖m‖ + Y + 2/Y ≤ 𝔪`. -/
  hnorm : ‖m‖ + m.im + 2 / m.im ≤ 𝔪
  /-- `2Y^{−3} ≤ 𝔪`. -/
  hY2 : 2 * (1 / m.im) ^ 3 ≤ 𝔪
  /-- `2Y³ ≤ 𝔪`. -/
  hY3 : 2 * m.im ^ 3 ≤ 𝔪
  /-- `c³𝔪² ≥ 1`. -/
  hc𝔪 : 1 ≤ c ^ 3 * 𝔪 ^ 2
  /-- `B₀ ≥ 0`. -/
  hB₀ : 0 ≤ B₀
  /-- `l ≤ 𝔪^{B₀+1}`. -/
  hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)
  /-- `𝔪^{32} ≤ l`. -/
  hl : 𝔪 ^ 32 ≤ (l : ℝ)

/-- A multiple of `2 + log x` is below every positive power of `x` for large `x`. -/
private theorem TwSmoothNode_logPow {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (2 + Real.log x) ≤ x ^ r := by
  have h1 := (isLittleO_log_rpow_atTop hr).def (c := 1 / (2 * (|C| + 1))) (by positivity)
  have h2 := (tendsto_rpow_atTop hr).eventually_ge_atTop (4 * (|C| + 1))
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with x hx hx2 hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxr : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hxr] at hx
  have h3 : |C| * Real.log x ≤ x ^ r / 2 := by
    refine (mul_le_mul_of_nonneg_left hx (abs_nonneg C)).trans ?_
    have h4 : |C| * (1 / (2 * (|C| + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith [abs_nonneg C]
    have h5 := mul_le_mul_of_nonneg_right h4 hxr
    linarith [show |C| * (1 / (2 * (|C| + 1)) * x ^ r) =
      |C| * (1 / (2 * (|C| + 1))) * x ^ r by ring]
  have h6 : 2 * |C| ≤ x ^ r / 2 := by linarith [abs_nonneg C]
  calc C * (2 + Real.log x) ≤ |C| * (2 + Real.log x) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ = 2 * |C| + |C| * Real.log x := by ring
    _ ≤ x ^ r := by linarith

/-- The facts of the nodes hold in every transition frame with `𝔪` large, with `Δ = 𝔟^{−ϑ}`. -/
theorem TwSmoothNode_env (κ c C Ab ϑ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hϑ : 0 < ϑ) : ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 →
      TwFrame κ c C Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
      TwSmoothNode_Env l E 𝔪 𝔟 c C (𝔟 ^ (-ϑ)) Ab B₀ m := by
  have hAb0 : 0 < Ab := by linarith
  have hd0 : (0 : ℝ) < dExp := by norm_num [dExp]
  have ev : ∀ᶠ 𝔪 : ℝ in atTop, 16 ≤ 𝔪 ∧ C * (2 + Real.log 𝔪) ≤ 𝔪 ^ (dExp / Ab) ∧
      4 ≤ 𝔪 ^ (dExp / 10000 / Ab) ∧ 4 ≤ 𝔪 ^ (ϑ / Ab) ∧
      C * (2 + Real.log 𝔪) ≤ 𝔪 ^ (1 / 4 : ℝ) ∧
      (3 * C + 2 / c) * (2 + Real.log 𝔪) ≤ 𝔪 ∧ 2 * (1 / c) ^ 3 ≤ 𝔪 ∧ 1 / c ^ 3 ≤ 𝔪 := by
    have h1 := TwSmoothNode_logPow (div_pos hd0 hAb0) C
    have h2 := (tendsto_rpow_atTop (show 0 < dExp / 10000 / Ab from
      div_pos (div_pos hd0 (by norm_num)) hAb0)).eventually_ge_atTop 4
    have h3 := (tendsto_rpow_atTop (div_pos hϑ hAb0)).eventually_ge_atTop 4
    have h4 := TwSmoothNode_logPow (show (0 : ℝ) < 1 / 4 by norm_num) C
    have h5 := TwSmoothNode_logPow one_pos (3 * C + 2 / c)
    filter_upwards [eventually_ge_atTop (16 : ℝ), h1, h2, h3, h4, h5,
      eventually_ge_atTop (2 * (1 / c) ^ 3), eventually_ge_atTop (1 / c ^ 3)]
      with 𝔪 a1 a2 a3 a4 a5 a6 a7 a8
    rw [Real.rpow_one] at a6
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨𝔪₁, hev⟩ := eventually_atTop.1 ev
  refine ⟨𝔪₁, fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hf => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hev 𝔪 h𝔪
  obtain ⟨h𝔟0, -, h𝔪𝔟, -, hl32, hlB, -, hm, hfree, -, -⟩ := hf
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 < 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    push Not at h
    have := Real.rpow_le_one h𝔟0.le h hAb0.le
    linarith
  have hroot𝔟 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
    have h1 := Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (show 0 ≤ 1 / Ab by positivity)
    rwa [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel hAb0.ne', Real.rpow_one] at h1
  have hpow : ∀ t : ℝ, 0 ≤ t → 𝔪 ^ (t / Ab) ≤ 𝔟 ^ t := fun t ht => by
    have e : 𝔪 ^ (t / Ab) = (𝔪 ^ (1 / Ab)) ^ t := by
      rw [← Real.rpow_mul h𝔪0.le, one_div_mul_eq_div]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hroot𝔟 ht
  have hinv4 : ∀ t : ℝ, 4 ≤ 𝔟 ^ t → 𝔟 ^ (-t) ≤ 1 / 4 := fun t ht => by
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) ht
  obtain ⟨⟨hre, hlo, hup, -⟩, -, -⟩ := hfree.2 𝔪 (TwUnitFrame_cube_root_le h𝔪1.le) le_rfl m hm
  have hh1 := Defs_one_le_heightFn 𝔪 E
  have hh2 := TwUnitFrame_heightFn_le E h𝔪1.le
  have hcY : c ≤ m.im := le_trans (le_mul_of_one_le_right hc.le hh1) hlo
  have hYup : m.im ≤ C * (2 + Real.log 𝔪) := hup.trans (mul_le_mul_of_nonneg_left hh2 hC.le)
  have hY : 0 < m.im := hc.trans_le hcY
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1.le
  refine
    { h𝔪 := by linarith
      hc := hc
      hcY := hcY
      h𝔟 := h𝔟1
      h𝔪𝔟 := h𝔪𝔟
      hm := hm
      hgap := hfree.1
      hQ := hinv4 _ (le_trans a3 (hpow _ (div_nonneg hd0.le (by norm_num))))
      hΔ0 := Real.rpow_pos_of_pos h𝔟0 _
      hΔ := hinv4 _ (le_trans a4 (hpow _ hϑ.le))
      hYs := ?_
      hnorm := ?_
      hY2 := ?_
      hY3 := ?_
      hc𝔪 := ?_
      hB₀ := ?_
      hlB := hlB
      hl := hl32 }
  · refine (hYup.trans (a2.trans (hpow _ hd0.le))).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos h𝔟0, mul_comm]
  · have h1 : ‖m‖ ≤ C + m.im := by
      refine (Complex.norm_le_abs_re_add_abs_im m).trans ?_
      rw [abs_of_pos hY]
      linarith
    have h2 : 2 / m.im ≤ 2 / c := div_le_div_of_nonneg_left (by norm_num) hc hcY
    have h3 : C + 2 * (C * (2 + Real.log 𝔪)) + 2 / c ≤ (3 * C + 2 / c) * (2 + Real.log 𝔪) := by
      have h4 : (0 : ℝ) ≤ 2 / c := by positivity
      have h5 : (C + 2 / c) * 1 ≤ (C + 2 / c) * (2 + Real.log 𝔪) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [show (3 * C + 2 / c) * (2 + Real.log 𝔪) =
        2 * (C * (2 + Real.log 𝔪)) + (C + 2 / c) * (2 + Real.log 𝔪) by ring]
    linarith
  · have h1 : (1 / m.im) ^ 3 ≤ (1 / c) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hc hcY) 3
    linarith
  · have h1 : m.im ^ 3 ≤ (𝔪 ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ hY.le (hYup.trans a5) 3
    have h2 : (2 : ℝ) ≤ 𝔪 ^ (1 / 4 : ℝ) := by
      have h3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) a1
        (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      have h4 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [h4] at h3
    have h3 : 2 * (𝔪 ^ (1 / 4 : ℝ)) ^ 3 ≤ 𝔪 ^ (1 / 4 : ℝ) * (𝔪 ^ (1 / 4 : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : 𝔪 ^ (1 / 4 : ℝ) * (𝔪 ^ (1 / 4 : ℝ)) ^ 3 = 𝔪 := by
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      norm_num
    linarith
  · have h1 : 𝔪 ≤ 𝔪 ^ 2 := le_self_pow₀ h𝔪1.le two_ne_zero
    have h2 := a8.trans h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  · by_contra h
    push Not at h
    have h1 : 𝔪 ^ (B₀ + 1) < 𝔪 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h𝔪1 (by linarith)
    rw [Real.rpow_one] at h1
    have h2 : 𝔪 ≤ 𝔪 ^ 32 := le_self_pow₀ h𝔪1.le (by norm_num)
    linarith

/-! ### The step radius and the caps -/

/-- For `a_ρ ≥ 19` and `l² > (8000/3)K_c^{18}` the radius `ρ = l^{−2a_ρ}` is positive and below
the cap of the continuation at `V = K_c l²`. -/
theorem TwSmoothNode_rho {c aρ : ℝ} (hc : 0 < c) (haρ : 19 ≤ aρ)
    (h1 : 8000 / 3 * TwSmoothNode_K c ^ 18 < (l : ℝ) ^ 2) :
    0 < ((l : ℝ) ^ 2) ^ (-aρ) ∧
      ((l : ℝ) ^ 2) ^ (-aρ) ≤
        1 / (1000 * (4 / 3)) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  have hL0 : 0 < L := by linarith
  have hK : 0 < TwSmoothNode_K c := lt_of_lt_of_le one_pos (TwSmoothNode_one_le_K hc)
  have hK18 : 0 < TwSmoothNode_K c ^ 18 := pow_pos hK _
  refine ⟨Real.rpow_pos_of_pos hL0 _, ?_⟩
  have h2 : L⁻¹ ≤ 3 / 4000 * (TwSmoothNode_K c ^ 18)⁻¹ := by
    have h3 : 4000 / 3 * TwSmoothNode_K c ^ 18 ≤ L := by linarith
    have h4 := inv_anti₀ (mul_pos (by norm_num : (0 : ℝ) < 4000 / 3) hK18) h3
    rw [mul_inv] at h4
    norm_num at h4 ⊢
    linarith
  have h5 : L ^ (-aρ) ≤ L ^ (-(18 : ℝ)) * L⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h6 : (TwSmoothNode_K c * L) ^ (-18 : ℝ) =
      (TwSmoothNode_K c ^ 18)⁻¹ * L ^ (-(18 : ℝ)) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
    norm_num
  rw [h6]
  refine h5.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hL0.le _)).trans
    (le_of_eq ?_))
  ring

/-! ### The node condition -/

/-- The scalar part of (14.2) [wa:ordinary] at a state `d` of time `s`, against the frozen
reference at `𝔪`, with the allowance `B(s)`, the constants `C_P`, `C` and the error `Δ`. -/
def TwSmoothNode_Ord (E 𝔪 𝔟 CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (d : RespData l) (s : ℝ) : Prop :=
  OrdScalar d (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
    ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m)
    s m 𝔟 (Real.log 𝔪) (B s) CP Cv Δ

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The node condition of the stages at the transition: the root at the grid node exists and
`TwSmoothNode_Ord` holds there. -/
def TwSmoothNode_OK (E 𝔪 𝔟 ρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).isSome ∧
    TwSmoothNode_Ord E 𝔪 𝔟 CP Cv Δ B m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)

end Run

/-! ### Consequences of a positive solution -/

/-- A positive solution at the scaled state `baseData H₀ E γ Y p ν` with `Y > 0` comes from a
positive root `ν` of (4.2) for `H₀ + diag Z`. -/
private theorem TwSmoothNode_unscale {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (h : RootState (baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, H, E', -, hν, hG⟩ := h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  have hGd : (baseData H0 E γ Y p ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hunit : IsUnit P.det := by
    by_contra hn
    have hz : (baseData H0 E γ Y p ν).G = 0 := by
      rw [hGd, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
    have hGu : IsUnit (baseData H0 E γ Y p ν).G.det := by
      rw [hG]
      exact Matrix.isUnit_nonsing_inv_det _ hν.1
    rw [hz] at hGu
    simp at hGu
  refine ⟨hunit, fun x => ?_, fun x => ?_⟩
  · have h1 := hν.2.1 x
    rw [← hG, hGd] at h1
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x at h1
    rw [Matrix.smul_apply, smul_eq_mul, div_eq_iff hY0] at h1
    rw [h1]
    push_cast
    field_simp
    rfl
  · have h1 := hν.2.2 x
    change 0 < (ν x / (Y : ℂ)).im at h1
    rw [Complex.div_ofReal_im] at h1
    exact (div_pos_iff_of_pos_right hY).mp h1

omit [NeZero l] in
/-- The analytic matrix is invariant under the scaling `(G, β) ↦ (Y⁻¹G, Y²β)` of the state. -/
private theorem TwSmoothNode_analyticQ_scale {Y : ℝ} (hY : Y ≠ 0)
    (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) :
    analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The mass scale of a node is `𝔪/Y` and its masses are `Y³e^{−s}𝔪^{−2}y²`. -/
private theorem TwSmoothNode_mass (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {𝔪 Y : ℝ}
    (h𝔪 : 0 < 𝔪) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) :
    (baseData H0 E (1 / 𝔪) Y p ν₀).m = 𝔪 / Y ∧
      ∀ x, (baseData H0 E (1 / 𝔪) Y p ν₀).mass x =
        Y ^ 3 * Real.exp (-p.2) / 𝔪 ^ 2 * (baseData H0 E (1 / 𝔪) Y p ν₀).y x ^ 2 := by
  have h1 : (baseData H0 E (1 / 𝔪) Y p ν₀).m = 𝔪 / Y := by
    change 1 / (1 / 𝔪 * Y) = 𝔪 / Y
    field_simp
  have h2 : (baseData H0 E (1 / 𝔪) Y p ν₀).β = Y ^ 2 * (1 / 𝔪 * Real.exp (-p.2)) := rfl
  refine ⟨h1, fun x => ?_⟩
  unfold RespData.mass RespData.h
  rw [h1, h2]
  field_simp

/-- The polynomial size of the data of a node with `y ∈ [3/4, 5/4]`, `M = 𝔟` (§8.1.1). -/
private theorem TwSmoothNode_size {𝔪 𝔟 Y Ab B₀ s : ℝ} (d : RespData l) (h𝔪 : 2 ≤ 𝔪) (hY : 0 < Y)
    (h𝔟 : 0 < 𝔟) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hB₀ : 0 ≤ B₀)
    (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hY1 : Y ≤ 𝔪) (hY2 : 2 * (1 / Y) ^ 3 ≤ 𝔪)
    (hY3 : 2 * Y ^ 3 ≤ 𝔪) (hY4 : 1 / Y ≤ 𝔪) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪)
    (hm : d.m = 𝔪 / Y) (hmass : ∀ x, d.mass x = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 * d.y x ^ 2)
    (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) : PolySize d 𝔟 (Ab * (2 * B₀ + 64)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set a := Ab * (2 * B₀ + 64) with ha
  have hpow : 𝔪 ^ (2 * B₀ + 64) ≤ 𝔟 ^ a := by
    rw [ha, Real.rpow_mul h𝔟.le]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith)
  have hpow64 : 𝔪 ^ (64 : ℕ) ≤ 𝔟 ^ a := by
    refine le_trans ?_ hpow
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  have h𝔟a : 0 < 𝔟 ^ a := Real.rpow_pos_of_pos h𝔟 _
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔟a1 : 1 ≤ 𝔟 ^ a := (one_le_pow₀ h𝔪1).trans hpow64
  have hexp : Real.exp s ≤ 𝔪 ^ 60 := by
    refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by rw [stb_card]
    rw [hc]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_trans ?_ hpow)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  · have hy1 : d.y x ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (by linarith [(hy x).1]) (hy x).2 2
      exact this.trans (by norm_num)
    have hy2 : 1 / 2 ≤ d.y x ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (hy x).1 2
      exact le_trans (by norm_num) this
    have hy0 : 0 < d.y x ^ 2 := by linarith
    have hmpos : 0 < d.mass x := by
      rw [hmass x]
      positivity
    constructor
    · rw [Real.rpow_neg h𝔟.le]
      refine inv_le_of_inv_le₀ hmpos (le_trans ?_ hpow64)
      have e : (d.mass x)⁻¹ = (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2) := by
        rw [hmass x, Real.exp_neg]
        have := (Real.exp_pos s).ne'
        have := hy0.ne'
        have : d.y x ≠ 0 := fun h => by simp [h] at hy0
        field_simp
      have h2 : 1 / d.y x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ hy0]
        linarith
      rw [e]
      calc (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2)
          ≤ (1 / Y) ^ 3 * 𝔪 ^ 60 * 𝔪 ^ 2 * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
              (by positivity)) (by positivity)) h2 (by positivity) (by positivity)
        _ = 2 * (1 / Y) ^ 3 * 𝔪 ^ 62 := by ring
        _ ≤ 𝔪 * 𝔪 ^ 62 := mul_le_mul_of_nonneg_right hY2 (by positivity)
        _ = 𝔪 ^ 63 := by ring
        _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    · refine le_trans ?_ (h𝔪64.trans hpow64)
      have h1 : Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 ≤ Y ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : Real.exp (-s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have h3 : (1 : ℝ) ≤ 𝔪 ^ 2 := one_le_pow₀ h𝔪1
        exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      rw [hmass x]
      refine (mul_le_mul h1 hy1 (sq_nonneg _) (by positivity)).trans ?_
      linarith
  · rw [Real.rpow_neg h𝔟.le, hm]
    refine le_trans (inv_le_one_of_one_le₀ h𝔟a1) ?_
    rw [one_le_div hY]
    exact hY1
  · rw [hm, show 𝔪 / Y = 𝔪 * (1 / Y) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left hY4 h𝔪0.le) (le_trans ?_ hpow64)
    rw [← sq]
    exact pow_le_pow_right₀ h𝔪1 (by norm_num)

/-- For real symmetric corrections, the base Hamiltonian of the `ℰ`-process is real symmetric. -/
private theorem TwSmoothNode_realSym {Ω : Type*} (Y : ℝ)
    (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ) (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : Ω) (r : ℕ) :
    RealSym (stageBaseE Y ℰ ω r) := by
  have hS : ((∑ j' ∈ Finset.range r, ℰ j' ω)ᵀ) = ∑ j' ∈ Finset.range r, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBaseE, hh.2]

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The data of a node of the run of stage `r` at which the node condition holds, for
`d log 𝔟 ≤ s ≤ 60Λ` and `V = K_c l²`: the step ball of the continuation, the node premises of
the step expansion, the positive solution, `‖Q‖ ≤ 1/4`, `|y − 1| ≤ Δ`, `J₀/𝔪 ≤ 𝔟^{−d/12}`, the
polynomial size, the masses and `(1/2)𝓛̄_s ≼ 𝓛`. -/
theorem TwSmoothNode_node {E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {m : ℂ}
    (h : TwSmoothNode_Env l E 𝔪 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1))
    (hslo : dExp * Real.log 𝔟 ≤ gridTime g i) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hord : TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i) :
    let γ := 1 / 𝔪
    let V := TwSmoothNode_K c * (l : ℝ) ^ 2
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i)
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    (∀ q ∈ stepTestBound_U V ρ p,
      baseStep H0 E γ ρ q ν₀ = some (stepTestBound_nu H0 E γ ρ ν₀ q) ∧
        ∀ x, ‖stepTestBound_nu H0 E γ ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2) ∧
      (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧ (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ ∧
      InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) ∧
      FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData H0 E γ m.im p ν₀).Lap *ᵥ f)) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, |d.y x - 1| ≤ Δ) ∧
      d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧ 0 ≤ d.J 0 / d.m ∧
      PolySize d 𝔟 (Ab * (2 * B₀ + 64)) ∧
      (∀ x, d.mass x = m.im ^ 3 * Real.exp (-gridTime g i) / 𝔪 ^ 2 * d.y x ^ 2) ∧
      LoewnerLe ((1 / 2 : ℝ) • refL (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
        ((1 / 𝔪) ^ 2 * m.im ^ 3) (gridTime g i)) d.Lap := by
  intro γ V H0 ν₀ p d
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ : 0 < γ := one_div_pos.2 h𝔪0
  have hs0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have hK1 := TwSmoothNode_one_le_K h.hc
  have hL : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (pow_nonneg h𝔪0.le 32) h.hl 2
    rwa [← pow_mul] at this
  have hlV : (l : ℝ) ^ 2 ≤ V := le_mul_of_one_le_left (sq_nonneg _) hK1
  have h𝔪V : 𝔪 ≤ V := ((le_self_pow₀ h𝔪1 (by norm_num : 64 ≠ 0)).trans hL).trans hlV
  have hV0 : 0 < V := lt_of_lt_of_le h𝔪0 h𝔪V
  have hβV : (remVar γ (gridTime g i))⁻¹ ≤ V := by
    have e : (remVar γ (gridTime g i))⁻¹ = 𝔪 * Real.exp (gridTime g i) := by
      change (1 / 𝔪 * Real.exp (-gridTime g i))⁻¹ = _
      rw [Real.exp_neg, mul_inv, one_div, inv_inv, inv_inv]
    have hexp : Real.exp (gridTime g i) ≤ 𝔪 ^ 60 := by
      refine (Real.exp_le_exp.2 ht).trans (le_of_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
    rw [e]
    refine (mul_le_mul_of_nonneg_left hexp h𝔪0.le).trans ?_
    refine le_trans ?_ (hL.trans hlV)
    rw [← pow_succ']
    exact pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hR := stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome := by rw [hR]; exact hord.1
  have hdE : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hO : TwSmoothNode_Ord E 𝔪 𝔟 CP Cv Δ B m d (gridTime g i) := by rw [hdE]; exact hord.2
  obtain ⟨hfield, hlow, hup, hQx, -, hJB, hBm, -, -⟩ := hO
  have hRS : RootState d :=
    smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h.h𝔟 r i hji hij.le hsome
  have hdb : d = baseData H0 E γ m.im p ν₀ := rfl
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ := by
    rw [hdb] at hRS
    exact TwSmoothNode_unscale hY hRS
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    stb_op_mono (Real.rpow_nonneg (by linarith [h.h𝔟]) _) h.hQ hQx
  -- the inverse bound `4/3`
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀ with hP
  have hQ' : OpNormLe (analyticQ P⁻¹ (remVar γ p.2)) (1 / 4) := by
    have h1 : d.G = ((m.im⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
    have h2 : d.β = m.im ^ 2 * remVar γ p.2 := rfl
    have h3 := hQ4
    rw [h1, h2, TwSmoothNode_analyticQ_scale hY.ne'] at h3
    exact h3
  obtain ⟨hdet, hop⟩ := stp_invCap hQ'
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) := by
    refine (invBound_iff_opNormLe _ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h, branchData', remVar]
      have := h𝔪0
      positivity
    · intro x
      exact hroot.2.2 x
  -- the field cap
  have hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V := by
    intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V
    have h1 : ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ Δ := hfield x
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h2 : ‖ν₀ x - m‖ ≤ m.im / 4 := by
      have := mul_le_mul_of_nonneg_right h.hΔ hY.le
      linarith
    have h3 : ‖ν₀ x‖ ≤ ‖m‖ + m.im / 4 := by
      have := norm_le_norm_add_norm_sub' (ν₀ x) m
      linarith
    have h4 : 3 * m.im / 4 ≤ (ν₀ x).im := by
      have h5 : |(ν₀ x - m).im| ≤ ‖ν₀ x - m‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im] at h5
      have := (abs_le.1 (h5.trans h2)).1
      linarith
    have h6 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    have h7 := h.hnorm
    linarith
  -- the form lines
  have hr : LoewnerLe ((1 / 2 : ℝ) • refL (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
      ((1 / 𝔪) ^ 2 * m.im ^ 3) (gridTime g i)) d.Lap := by
    have hc0 : (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m = (1 / 𝔪) ^ 2 * m.im ^ 3 := by
      rw [show ((0, 0) : (Site l → ℝ) × ℝ) = ((0 : Site l → ℝ), 0) from rfl,
        smoothWindow_c0 h𝔪0 hY]
      field_simp
    rw [hc0] at hlow hup
    intro f
    have h1 := hlow f
    have h2 := hup f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
    set r := f ⬝ᵥ (refL (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
      ((1 / 𝔪) ^ 2 * m.im ^ 3) (gridTime g i) *ᵥ f) with hr
    have hr0 : 0 ≤ r := by
      have h3 : 0 ≤ (2 * Δ) * r := by
        linarith [show (2 * Δ) * r = (1 + Δ) * r - (1 - Δ) * r by ring]
      exact nonneg_of_mul_nonneg_right h3 (by linarith [h.hΔ0])
    have h4 : 1 / 2 * r ≤ (1 - Δ) * r :=
      mul_le_mul_of_nonneg_right (by linarith [h.hΔ]) hr0
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← hr]
    linarith
  have hYs : m.im ≤ Real.exp (gridTime g i) := h.hYs.trans (Real.exp_le_exp.2 hslo)
  have hcs : 1 ≤ (l : ℝ) ^ 2 * ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-gridTime g i)) := by
    have hexp : Real.exp (gridTime g i) ≤ 𝔪 ^ 60 := by
      refine (Real.exp_le_exp.2 ht).trans (le_of_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
    have h1 : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-gridTime g i) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hexp
    have h2 : c ^ 3 ≤ m.im ^ 3 := pow_le_pow_left₀ h.hc.le h.hcY 3
    have h3 : 𝔪 ^ 64 * ((1 / 𝔪) ^ 2 * c ^ 3 * (𝔪 ^ 60)⁻¹) = c ^ 3 * 𝔪 ^ 2 := by
      have := h𝔪0.ne'
      field_simp
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg h.hc.le 3
    calc (1 : ℝ) ≤ c ^ 3 * 𝔪 ^ 2 := h.hc𝔪
      _ = 𝔪 ^ 64 * ((1 / 𝔪) ^ 2 * c ^ 3 * (𝔪 ^ 60)⁻¹) := h3.symm
      _ ≤ (l : ℝ) ^ 2 * ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-gridTime g i)) := by
        refine mul_le_mul hL ?_ (by positivity) (sq_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) h1 (by positivity)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hY.le 3))
  have hlap : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
      f ⬝ᵥ ((baseData H0 E γ m.im p ν₀).Lap *ᵥ f) := fun f =>
    TwSmoothNode_gap h.hc h𝔪0 h.hm h.hgap (gridTime g i) hs0 hYs hcs d.Lap hr f
  have hball : ∀ q ∈ stepTestBound_U V ρ p,
      baseStep H0 E γ ρ q ν₀ = some (stepTestBound_nu H0 E γ ρ ν₀ q) ∧
        ∀ x, ‖stepTestBound_nu H0 E γ ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2 := by
    obtain ⟨Cd, A, -, -, hbr⟩ := stb_branch_ex
    exact (hbr l H0 E γ V ρ p ν₀ (TwSmoothNode_realSym m.im ℰ hs ω (r + 1)) hγ hlV hβV hroot
      hinv hcap hρ hρV).2.2.2.1
  have hy : ∀ x, |d.y x - 1| ≤ Δ := fun x => smoothWindow_y hY hfield x
  have hy34 : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := fun x => by
    have h1 := abs_le.1 ((hy x).trans h.hΔ)
    constructor <;> linarith [h1.1, h1.2]
  have hm0 : 0 < d.m := hRS.2.1
  have hJ0 : 0 ≤ d.J 0 := by
    have hmass := (field_markov d hRS).2.2.2.2.1
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm0]
    have := hJB.trans hBm
    linarith
  obtain ⟨hdm, hmass⟩ := TwSmoothNode_mass H0 E h𝔪0 hY p ν₀
  have hY1 : m.im ≤ 𝔪 := by
    have h1 : 0 ≤ 2 / m.im := by positivity
    linarith [h.hnorm, norm_nonneg m]
  have hY4 : 1 / m.im ≤ 𝔪 := by
    have h1 : 1 / m.im ≤ 2 / m.im := div_le_div_of_nonneg_right (by norm_num) hY.le
    linarith [h.hnorm, norm_nonneg m]
  have hPS : PolySize d 𝔟 (Ab * (2 * B₀ + 64)) :=
    TwSmoothNode_size d h.h𝔪 hY (by linarith [h.h𝔟]) h.h𝔪𝔟 h.hB₀ h.hlB hY1 h.hY2 h.hY3 hY4 hs0 ht
      hdm hmass hy34
  exact ⟨hball, hsome, hβV, hroot, hinv, hcap, hlap, hRS, hQ4, hy, hε, div_nonneg hJ0 hm0.le,
    hPS, hmass, hr⟩

/-! ### The path of the `ℰ`-process up to a node -/

/-- The stopping index of a stage is at least `m` if the node condition holds at the first `m`
nodes of the stage. -/
private theorem TwSmoothNode_leStop {OK : ℕ → Prop} {k : ℕ → ℕ} {j m : ℕ}
    (hm : m ≤ k (j + 1) - k j) (h : ∀ r < m, OK (k j + r)) : m ≤ stageStop OK k j := by
  classical
  unfold stageStop
  split_ifs with h'
  · rw [Nat.le_find_iff]
    exact fun r hr hc => hc.2 (h r hr)
  · exact hm

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root just after a successful jump is `Y` times the field of the continued state of
Proposition 9 [co:jump]. -/
private theorem TwSmoothNode_post (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome)
    (hjump : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) :
    stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) = some (fun x => (m.im : ℂ) *
      (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hroot
  have e : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r = stagePreOfE E 𝔪 m g ℰ k ω r (some ν) := by
    rw [stagePreE, hν]
  rw [e] at hjump ⊢
  rw [stageRunE, Nat.sub_self, baseRun, hν, stagePostE, Option.bind_some, ite_eq_left hjump]

/-- On the draw bounds of the stages and the joins, with the ordinary condition at the nodes
before `i'`: every run of a stage up to the stage of `i'` succeeds up to `i'`, the node condition
holds before `i'` and the stopping index of each of these stages lies beyond `i'`. -/
theorem TwSmoothNode_path {E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {m : ℂ}
    (h : TwSmoothNode_Env l E 𝔪 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (N j s i' : ℕ) (hjN : j < N) (hkN : k N ≤ n)
    (hs0 : gridTime g (k 0) = dExp * Real.log 𝔟)
    (hsw : gridTime g (k N) = 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hstart : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome)
    (hdraw : ∀ r ≤ j, ∀ i, k r ≤ i →
      i < k r + stageStop (TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r → i < n →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟))
    (hstep : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ)
    (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1)) (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwSmoothNode_Ord E 𝔪 𝔟 CP Cv Δ B m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hi'j : i' ≤ k (j + 1) := by
    rcases hsj.lt_or_eq with h' | h'
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h', h']
  have hi'N : i' ≤ k N := hi'j.trans (hk.monotone (by omega))
  have htime : ∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    hsw ▸ stb_time_mono g (hi.trans hi'N)
  refine ⟨hi'N.trans hkN, htime, ?_⟩
  -- one stage from the success at its first node
  have hstage : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome →
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by
    intro r hr h0
    have hkr : k r ≤ i' := (hk.monotone hr).trans hlo
    have hkr1 : k r < k (r + 1) := hk (Nat.lt_add_one r)
    have hOK : ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome →
        TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i := by
      intro i hi hlt hsome
      refine ⟨?_, hOrd i ((hk.monotone (Nat.zero_le r)).trans hi) (by omega)⟩
      rwa [← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi (by omega)]
    have key : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        ∀ i₁, k r ≤ i₁ → i₁ ≤ i → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).isSome := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ i₁ h1 h2
        rw [le_antisymm h2 h1]
        exact h0
      | succ i hi ih =>
        intro hle i₁ h1 h2
        have ih' := ih (by omega)
        rcases h2.lt_or_eq with h2 | h2
        · exact ih' i₁ h1 (by omega)
        subst h2
        have hir : i < k (r + 1) := by omega
        have hii : i < i' := by omega
        have hrj : r ≤ j := by
          by_contra hrj
          have hrs : r = s := by omega
          have := hlast (by omega)
          rw [← hrs] at this
          omega
        have hord : ∀ i₂, k r ≤ i₂ → i₂ ≤ i →
            TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i₂ :=
          fun i₂ h3 h4 => hOK i₂ h3 (by omega) (ih' i₂ h3 h4)
        have hstop : i + 1 - k r ≤
            stageStop (TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r :=
          TwSmoothNode_leStop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hslo : dExp * Real.log 𝔟 ≤ gridTime g i :=
          hs0 ▸ stb_time_mono g ((hk.monotone (Nat.zero_le r)).trans hi)
        have hbs := (TwSmoothNode_node h g ℰ k ω hs hk r i hi hir hslo (htime i hii.le)
          hρ hρV (hord i hi le_rfl)).1
        have hmem : (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ∈
            stepTestBound_U (TwSmoothNode_K c * (l : ℝ) ^ 2) ρ
              (gridX g (1 / 𝔪) i ω, gridTime g i) := by
          change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            |gridTime g (i + 1) - gridTime g i| < _
          rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
          exact hstep i hin hd
        have h5 := (hbs _ hmem).1
        obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 (ih' i hi le_rfl)
        rw [hν₀, Option.getD_some] at h5
        rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hi, hν₀, Option.bind_some, h5]
        rfl
    have hsome : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome :=
      fun i hi hle => key i hi hle i hi le_rfl
    refine ⟨hsome, fun i hi hlt => hOK i hi hlt (hsome i hi hlt.le), ?_⟩
    refine TwSmoothNode_leStop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [TwSmoothNode_post E 𝔪 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [TwSmoothNode_post E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

/-- At a node of stage `j`, the martingale part is the primitive and the second-order summand of
the observable along the run. -/
private theorem TwSmoothNode_smStepN_eq (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) (O : RespData l → Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    let γ := 1 / 𝔪
    let F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun i Z =>
      baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E γ m.im ρ O
        ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0) (Z, gridTime g i)
    let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
    smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i a b =
      gridPrimitive g γ F ω i (i + 1) a b +
        ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
            (stageHess (F i) (gridX g γ i ω) a b).trace) := by
  intro γ F w
  have hF : stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j (fun _ d' => O d') i = F i :=
    funext fun Z => stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω j i h₁ h₂ O Z
  simp only [smStepN, gridPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, hF,
    Matrix.add_apply, of_apply]
  rfl

end Run

/-! ### The step of `Q` and `𝒫^♮` -/

open scoped Matrix.Norms.L2Operator

/-- The drift of `Q` or `𝒫^♮` along the base branch at a positive solution with `‖Q‖ ≤ 1/4`,
`|y − 1| ≤ Δ ≤ 1/2` and `J₀/𝔪 ≤ 1` is `−X + X²` up to `C(1 + log l)√(J₀/𝔪)`, from (13.12)
[cl:analytic] and the bound on `‖v‖_∞` of (14.2) [wa:ordinary]. -/
private theorem TwSmoothNode_drift (a : ℝ) (ha : 0 < a) : ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y ρ V 𝔟 Δ : ℝ)
      (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (O : RespData l → Matrix (Site l) (Site l) ℂ),
    RealSym H0 → 0 < γ → 0 < Y → 1 < 𝔟 → (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    let d := baseData H0 E γ Y p ν₀
    RootState d → OpNormLe (analyticQ d.G d.β) (1 / 4) → Δ ≤ 1 / 2 → (∀ x, |d.y x - 1| ≤ Δ) →
    d.J 0 / d.m ≤ 1 → 0 ≤ d.J 0 / d.m → PolySize d 𝔟 a →
    (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
    ‖genM γ (baseObsFn H0 E γ Y ρ O ν₀) p - (-O d + O d * O d)‖ ≤
      C₂ * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  obtain ⟨Can, hCan0, hCan⟩ := cl_analytic' (4 / 3) a (by norm_num) ha
  obtain ⟨Cb, hCb0, hCb⟩ := ord_basic
  refine ⟨Can * (Cb + 2), by positivity, ?_⟩
  intro l _ H0 E γ Y ρ V 𝔟 Δ p ν₀ O hH hγ hY h𝔟 hlV hβV hroot hinv hcap hρ hρle d hRS hQd hΔ
    hy hε1 hε0 hPS hO
  obtain ⟨hbranch, hpU, hνp, -⟩ := hbr l H0 E γ V ρ p ν₀ hH hγ hlV hβV hroot hinv hcap hρ hρle
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hm0 : 0 < d.m := hRS.2.1
  have hh : 0 < d.h := div_pos hRS.1 hm0
  have hyb : ∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ := fun x => by
    have h1 := abs_le.1 (hy x)
    constructor <;> linarith [h1.1, h1.2]
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [(hyb x).1]
  have hinvd : InvBound d (4 / 3) :=
    (invBound_iff_opNormLe d (4 / 3) hh hy0).mpr (stp_invCap hQd)
  have hbd : baseBranch H0 E γ Y ν p = d := by
    change baseData H0 E γ Y p (ν p) = baseData H0 E γ Y p ν₀
    rw [hνp]
  have hst : BranchState' H0 E γ Y a (4 / 3) 𝔟 ν
      {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ} p := by
    refine ⟨hH, hγ, hY, h𝔟, hbranch, hpU, ?_, ?_⟩
    · rw [hbd]
      exact hinvd
    · rw [hbd]
      exact hPS
  have hXq : (fun q => O (baseBranch H0 E γ Y ν q)) =
        (fun p' => analyticQ (baseBranch H0 E γ Y ν p').G (baseBranch H0 E γ Y ν p').β) ∨
      (fun q => O (baseBranch H0 E γ Y ν q)) = fun p' => pNat (baseBranch H0 E γ Y ν p') := by
    rcases hO with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have hAn := (hCan l H0 E γ Y 𝔟 ν _ p hst _ hXq).1
  rw [hbd] at hAn
  have hs0 : 0 ≤ Real.sqrt (d.J 0 / d.m) := Real.sqrt_nonneg _
  have hεs : d.J 0 / d.m ≤ Real.sqrt (d.J 0 / d.m) :=
    (Real.le_sqrt hε0 hε0).2 (by nlinarith)
  have hL0 : 0 ≤ Real.log l :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hv := (hCb l d hRS hQd Δ hΔ hyb).1
  have hsup : supNorm d.v ≤ Cb * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) :=
    Real.iSup_le hv (by positivity)
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hn := lateSmoothSteps_norm_le
    (mul_nonneg hCan0.le (add_nonneg (add_nonneg hsv hs0) hε0)) hAn
  refine hn.trans ?_
  have hk0 : 0 ≤ Can * (Real.log l * Real.sqrt (d.J 0 / d.m)) :=
    mul_nonneg hCan0.le (mul_nonneg hL0 hs0)
  have h1 : Can * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) ≤
      Can * (Cb * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) + Real.sqrt (d.J 0 / d.m) +
        Real.sqrt (d.J 0 / d.m)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCan0.le
  refine h1.trans ?_
  nlinarith [hk0]

/-- One step of `X ∈ {Q, 𝒫^♮}` over a node of stage `j` where the draws are good and the node
condition holds, for `ρ = l^{−2a_ρ}` and a mesh below `L^{−4(A₁+a_ρ+40)}`, `L = l²`: the step is
`Δs(−X + X²)` plus the martingale part, up to `Δs(L^{−2} + C₂(1 + log l)√(𝔟^{−d/12}))`. -/
theorem TwSmoothNode_stageStep : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ Ab B₀ : ℝ, 0 < Ab →
    0 ≤ B₀ → ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 c C Δ CP Cv aρ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ),
    TwSmoothNode_Env l E 𝔪 𝔟 c C Δ Ab B₀ m → 19 ≤ aρ →
    8000 / 3 * TwSmoothNode_K c ^ 18 < (l : ℝ) ^ 2 →
    2 * C₁ * TwSmoothNode_K c ^ A₁ < (l : ℝ) ^ 2 →
    g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) →
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → k j ≤ i → i < k (j + 1) → i < n →
    dExp * Real.log 𝔟 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log 𝔪 →
    (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
    TwSmoothNode_OK E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Cv Δ B m g ℰ k ω i →
    (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let X : ℕ → Matrix (Site l) (Site l) ℂ := fun i' =>
      O (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i')
    ‖X (i + 1) - X i - ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • (-X i + X i * X i) -
        smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i‖ ≤
      (gridTime g (i + 1) - gridTime g i) *
        (((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₂ * (1 + Real.log l) * Real.sqrt (𝔟 ^ (-(dExp / 12)))) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := stageRun_tele (4 / 3) (by norm_num) 0
  refine ⟨C₁, A₁, hC₁, hA₁, fun Ab B₀ hAb hB₀ => ?_⟩
  obtain ⟨C₂, hC₂, hdr⟩ := TwSmoothNode_drift (Ab * (2 * B₀ + 64)) (by positivity)
  refine ⟨C₂, hC₂, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 c C Δ CP Cv aρ B m g ℰ k ω j i O h haρ hK1 hK2 hmesh hs hk hji hij hin
    hslo ht hdraw hord hO ρ X
  set L : ℝ := (l : ℝ) ^ 2 with hL
  set V : ℝ := TwSmoothNode_K c * L with hV
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hK := TwSmoothNode_one_le_K h.hc
  have hK0 : 0 < TwSmoothNode_K c := lt_of_lt_of_le one_pos hK
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  obtain ⟨hρ0, hρV⟩ := TwSmoothNode_rho (l := l) h.hc haρ hK1
  have hstep := smoothWindow_steps g ω h𝔪1 hL1 hK0 (by linarith) hA₁ haρ hK1 hK2 hmesh i hin hdraw
  obtain ⟨-, hsome, hβV, hroot, hinv, hcap, hlap, hRS, hQ4, hy, hε, hε0, hPS, -, -⟩ :=
    TwSmoothNode_node h g ℰ k ω hs hk j i hji hij hslo ht hρ0 hρV hord
  have hL64 : 𝔪 ^ 64 ≤ L := by
    have := pow_le_pow_left₀ (pow_nonneg h𝔪0.le 32) h.hl 2
    rwa [← pow_mul] at this
  have hlV : L ≤ V := le_mul_of_one_le_left (sq_nonneg _) hK
  have h𝔪V : 𝔪 ≤ V := ((le_self_pow₀ h𝔪1 (by norm_num : 64 ≠ 0)).trans hL64).trans hlV
  have hV0 : 0 < V := lt_of_lt_of_le h𝔪0 h𝔪V
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hVinv : V⁻¹ ≤ 1 / 𝔪 := by
    rw [one_div]
    exact inv_anti₀ h𝔪0 h𝔪V
  have h𝔪inv : 1 / 𝔪 ≤ V := by
    rw [one_div]
    exact (inv_le_one_of_one_le₀ h𝔪1).trans hV1
  have hVY : V⁻¹ ≤ m.im := by
    have h1 : 1 / m.im ≤ 𝔪 := by
      have h2 : 1 / m.im ≤ 2 / m.im := div_le_div_of_nonneg_right (by norm_num) hY.le
      linarith [h.hnorm, norm_nonneg m]
    have h3 : 1 / m.im ≤ V := h1.trans h𝔪V
    rw [div_le_iff₀ hY] at h3
    rw [inv_le_iff_one_le_mul₀ hV0]
    linarith
  have hYV : m.im ≤ V := by
    have h1 : 0 ≤ 2 / m.im := by positivity
    linarith [h.hnorm, norm_nonneg m]
  have hsi : gridTime g i ≤ gridTime g (i + 1) := stb_time_mono g (Nat.le_succ i)
  have hΔ0 : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 hsi
  -- the telescoping over the single node
  have hOb : O ∈ baseObs (l := l) 0 := by
    rcases hO with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hnode : ∀ i' ∈ Finset.Ico i (i + 1),
      (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i').isSome ∧
      (remVar (1 / 𝔪) (gridTime g i'))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' (stageBaseE m.im ℰ ω (j + 1)) (gridX g (1 / 𝔪) i' ω)) E
        (remVar (1 / 𝔪) (gridTime g i')) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i').getD 0) ∧
      InvBound (branchData' (stageBaseE m.im ℰ ω (j + 1)) (1 / (1 / 𝔪)) E (1 / 𝔪)
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i').getD 0)
        (gridX g (1 / 𝔪) i' ω, gridTime g i')) (4 / 3) ∧
      FieldCap (branchData' (stageBaseE m.im ℰ ω (j + 1)) (1 / (1 / 𝔪)) E (1 / 𝔪)
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i').getD 0)
        (gridX g (1 / 𝔪) i' ω, gridTime g i')) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) i' ω, gridTime g i')
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i').getD 0)).Lap *ᵥ f)) ∧
      gridTime g i' ≤ gridTime g (i' + 1) ∧
      ‖gridX g (1 / 𝔪) (i' + 1) ω - gridX g (1 / 𝔪) i' ω‖ +
        (gridTime g (i' + 1) - gridTime g i') < 1 / C₁ * V ^ (-A₁) * ρ := by
    intro i' hi'
    obtain rfl : i' = i := by
      have := Finset.mem_Ico.1 hi'
      omega
    exact ⟨hsome, hβV, hroot, hinv, hcap, hlap, hsi, hstep.2.1⟩
  have htel := htele l E 𝔪 𝔟 ρ V m g ℰ k ω j i (i + 1) hs hji (Nat.le_succ _) (by omega)
    h𝔪0 hY hVinv h𝔪inv hVY hYV hlV hρ0 hρV hnode O hOb
  -- the drift
  have hD := hdr l (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ V 𝔟 Δ
    (gridX g (1 / 𝔪) i ω, gridTime g i) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0) O
    (TwSmoothNode_realSym m.im ℰ hs ω (j + 1)) hγ hY h.h𝔟 hlV hβV hroot hinv hcap hρ0 hρV hRS
    hQ4 (by linarith [h.hΔ]) hy (by
      refine hε.trans (Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le ?_)
      have : 0 ≤ dExp / 12 := by norm_num [dExp]
      linarith) hε0 hPS hO
  -- the change of the observable without drift and martingale part
  let Tm : Matrix (Site l) (Site l) ℂ := X (i + 1) - X i -
    ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
      genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ O
        ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) -
    smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i
  let Dm : Matrix (Site l) (Site l) ℂ :=
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ O
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) -
      (-X i + X i * X i)
  have hM : X (i + 1) - X i - ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • (-X i + X i * X i) -
      smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i =
      Tm + ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • Dm := by
    simp only [Tm, Dm]
    module
  have hTa : ∀ a b, ‖Tm a b‖ ≤ C₁ * V ^ A₁ *
      (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) := by
    intro a b
    have h1 := htel a b
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
    have h2 := TwSmoothNode_smStepN_eq E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij O a b
    convert h1 using 2
    simp only [Tm, X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h2]
    ring
  have hE0 : 0 ≤ C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
      (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _))
      (add_nonneg (by positivity) (Real.rpow_nonneg hΔ0 _))
  have hTm := lateSmoothSteps_norm_le_entries hE0 hTa
  rw [hM]
  refine (norm_add_le _ _).trans ?_
  have hcard : (Fintype.card (Site l) : ℝ) = L := typicalImproveSteps_card
  have h3 := hstep.2.2
  have hLL : L * (L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) =
      (gridTime g (i + 1) - gridTime g i) * L ^ (-(2 : ℝ)) := by
    have hL0 : 0 < L := by linarith
    rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    ring
  have h4 : ‖Tm‖ ≤ (gridTime g (i + 1) - gridTime g i) * L ^ (-(2 : ℝ)) := by
    refine hTm.trans ?_
    rw [hcard, ← hLL]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : ‖((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • Dm‖ ≤
      (gridTime g (i + 1) - gridTime g i) * (C₂ * (1 + Real.log l) *
        Real.sqrt (𝔟 ^ (-(dExp / 12)))) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΔ0]
    refine mul_le_mul_of_nonneg_left (hD.trans ?_) hΔ0
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε) ?_
    have : 0 ≤ Real.log l := Real.log_nonneg hl1
    positivity
  linarith

end Anderson2D.PathWarm
