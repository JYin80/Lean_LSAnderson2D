module

public import AndersonEdge.Stage.PassDiagTest
public import AndersonEdge.Stage.StageStart
public import AndersonEdge.Stage.StartEvent
public import Anderson2D.Stage.ConjActive

/-!
# The active conjugation along the warm stage at the edge (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- A state with the constants `K = 𝔪/Y` and `β = Y²γe^{−s}` of the process at the time `s`. The
weights of §18.2 [inw:12.2] depend on the state only through these constants. -/
def conjActiveProb_ref (l : ℕ) [NeZero l] (𝔪 γ Y s : ℝ) : RespData l :=
  ⟨𝔪 / Y, Y ^ 2 * remVar γ s, 0, 0⟩

/-- The exponent `σaζ^b(F/(ℓR))^b` of the weight `W` of §18.2 [inw:12.2] at time `s` of a stage
that starts at `s₁`, with the ramp value `ζ(s)` and the length factor `R` of `capLen`. -/
def conjActiveProb_phi (𝔪 γ 𝔟 Y ζm a b s₁ s σ : ℝ) (F : Site l → ℝ) : Site l → ℝ :=
  conjActiveCol_phi (conjActiveProb_ref l 𝔪 γ Y s) a (zetaRamp ζm s₁ s) b
    (capLen 𝔟 (dExp * Real.log 𝔟) s) σ F

end

/-! ### States with the same matrix `G`, the same `β` and the same field

The two processes at one node differ only in the mass: `𝔪/Y` here, `1/(γY)` at the grid
variance `γ`. -/

section Mass

variable {l : ℕ} [NeZero l]

private theorem ca_baseData_m (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) : (baseData H0 E 𝔪 γ Y p ν).m = 𝔪 / Y := by
  simp only [baseData]

private theorem ca_baseData_Gdef (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) : (baseData H0 E 𝔪 γ Y p ν).G =
      ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ := by
  simp only [baseData]

/-- The base data of mass `𝔪/Y` and of mass `1/(γY)` have the same `β`, `G` and field. -/
private theorem ca_baseData_lib (H0 : Matrix (Site l) (Site l) ℂ) {E 𝔪 γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    0 < (Anderson2D.Stage.baseData H0 E γ Y p ν).m ∧
      (Anderson2D.Stage.baseData H0 E γ Y p ν).β = (baseData H0 E 𝔪 γ Y p ν).β ∧
      (Anderson2D.Stage.baseData H0 E γ Y p ν).G = (baseData H0 E 𝔪 γ Y p ν).G ∧
      (Anderson2D.Stage.baseData H0 E γ Y p ν).ν = (baseData H0 E 𝔪 γ Y p ν).ν := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Anderson2D.Stage.baseData]
    positivity
  · simp only [baseData, Anderson2D.Stage.baseData]
  · simp only [baseData, Anderson2D.Stage.baseData]
  · simp only [baseData, Anderson2D.Stage.baseData]

private theorem cp_rootState_mass {d d' : RespData l} (h : RootState d) (hm : 0 < d'.m)
    (hβ : d'.β = d.β) (hG : d'.G = d.G) (hν : d'.ν = d.ν) : RootState d' := by
  obtain ⟨h1, -, H, E, h3, h4, h5⟩ := h
  refine ⟨?_, hm, H, E, h3, ?_, ?_⟩
  · rw [hβ]
    exact h1
  · rw [hβ, hν]
    exact h4
  · rw [hG, hβ, hν]
    exact h5

private theorem cp_M_G {d d' : RespData l} (h : d.G = d'.G) (φ r : Site l → ℝ) :
    conjActiveDil_M d φ r = conjActiveDil_M d' φ r := by
  simp only [conjActiveDil_M, h]

/-- The conditions of the trace estimate do not depend on the mass of the state. -/
private theorem cp_gate_mass {d d' : RespData l} {φ r w : Site l → ℝ} {κ σ V₀ ε : ℝ}
    (h : ConjActiveDil_Gate d φ r w κ σ V₀ ε) (hm : 0 < d.m) (hm' : 0 < d'.m) (hβ : d'.β = d.β)
    (hG : d'.G = d.G) (hν : d'.ν = d.ν) : ConjActiveDil_Gate d' φ r w κ σ V₀ ε := by
  have hy : d'.y = d.y := by
    funext x
    simp only [RespData.y, hν]
  have hmm : ∀ x, d'.m * d'.mass x = d.m * d.mass x := fun x => by
    rw [RespData.mass, RespData.mass, RespData.h, RespData.h, hy, hβ]
    field_simp [hm.ne', hm'.ne']
  have hC : d'.C = d.C := by
    simp only [RespData.C, hβ, hG, hy]
  have hT : ∀ ψ, conjActiveCol_T d' ψ = conjActiveCol_T d ψ := fun ψ => by
    simp only [conjActiveCol_T, hC]
  have hQ : d'.Qd = d.Qd := by
    simp only [RespData.Qd, hβ, hG, hy]
  have hS : d'.S = d.S := by
    simp only [RespData.S, hQ]
  have hZ : d'.Zdir = d.Zdir := by
    funext j a
    simp only [RespData.Zdir, hmm]
  have hu : d'.u = d.u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hB : d'.B = d.B := by
    simp only [RespData.B, hu, hC, hZ]
  have hgd : d'.gd = d.gd := by
    funext a
    simp only [RespData.gd, hC, hB, hmm]
  have hv : d'.v = d.v := by
    simp only [RespData.v, hS, hgd]
  have hVc : d'.Vc = d.Vc := by
    simp only [RespData.Vc, hv, hB]
  have hmass : ∀ b, d'.mass b = d.m * d.mass b / d'.m := fun b => by
    rw [← hmm b]
    field_simp [hm'.ne']
  have hD : ∀ a b, d'.D a b = d'.m / d.m * d.D a b := fun a b => by
    rw [RespData.D, RespData.D, hC, hmm a, hmass b]
    field_simp [hm.ne', hm'.ne']
  have hh : d'.h = d.m / d'.m * d.h := by
    rw [RespData.h, RespData.h, hβ]
    field_simp [hm.ne', hm'.ne']
  have hJ : d'.J 0 = d'.m / d.m * d.J 0 := by
    unfold RespData.J
    rw [Real.mul_iSup_of_nonneg (div_nonneg hm'.le hm.le)]
    refine iSup_congr fun a => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hmass b, hD a b, RespData.mass]
    simp only [mul_zero, pow_zero, mul_one]
    field_simp [hm.ne', hm'.ne']
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hβ, hy]
    exact h.scale x
  · rw [hmm x]
    exact h.mass x
  · rw [funext hmm, hT]
    exact h.pos
  · rw [funext hmm, hT]
    exact h.neg
  · rw [hG, hβ]
    exact h.gap
  · rw [hVc]
    exact h.drift
  · rw [hJ]
    refine (mul_le_mul_of_nonneg_left h.energy (div_nonneg hm'.le hm.le)).trans (le_of_eq ?_)
    field_simp [hm.ne']

end Mass

/-! ### The frame bounds of the side and of the variance -/

section Side

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
private theorem cp_side {𝔪 γ : ℝ} (h𝔪 : 0 < 𝔪) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hlow : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) : 𝔪 ^ 32 ≤ (l : ℝ) := by
  have h1 : (𝔪 ^ 32) ^ 2 ≤ (l : ℝ) ^ 2 := by
    calc (𝔪 ^ 32) ^ 2 = 𝔪 ^ 63 * 𝔪 := by ring
      _ ≤ γ * (l : ℝ) ^ 2 * 𝔪 := mul_le_mul_of_nonneg_right hlow h𝔪.le
      _ = γ * 𝔪 * (l : ℝ) ^ 2 := by ring
      _ ≤ 1 * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ𝔪 (sq_nonneg _)
      _ = _ := one_mul _
  exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) two_ne_zero).1 h1

omit [NeZero l] in
private theorem cp_B₀ {𝔪 γ B₀ : ℝ} (h𝔪 : 1 < 𝔪) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hlow : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) : 31 ≤ B₀ := by
  have h1 := (cp_side (by linarith) hγ𝔪 hlow).trans hl
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff h𝔪] at h1
  push_cast at h1
  linarith

omit [NeZero l] in
/-- The remaining variance at the times up to `60 log 𝔪` is at least `𝔪^{1−2B₀}`. -/
private theorem cp_rem {𝔪 γ B₀ s : ℝ} (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ)
    (hlow : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (hs : s ≤ 60 * Real.log 𝔪) : 𝔪 ^ (1 - 2 * B₀) ≤ remVar γ s := by
  have h0 : 0 < 𝔪 := by linarith
  have h1 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    congr 1
    push_cast
    ring
  have h2 : 𝔪 ^ (61 - 2 * B₀) ≤ γ := by
    have h3 : 𝔪 ^ (61 - 2 * B₀) * 𝔪 ^ (2 * B₀ + 2) = 𝔪 ^ 63 := by
      rw [← Real.rpow_add h0, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos h0 (2 * B₀ + 2))
    rw [h3]
    exact hlow.trans (mul_le_mul_of_nonneg_left h1 hγ.le)
  have h6 : Real.exp (-(60 * Real.log 𝔪)) = 𝔪 ^ (-(60 : ℝ)) := by
    rw [Real.rpow_def_of_pos h0]
    congr 1
    ring
  have h7 : 𝔪 ^ (1 - 2 * B₀) = 𝔪 ^ (61 - 2 * B₀) * 𝔪 ^ (-(60 : ℝ)) := by
    rw [← Real.rpow_add h0]
    congr 1
    ring
  rw [h7, remVar, ← h6]
  exact mul_le_mul h2 (Real.exp_le_exp.2 (neg_le_neg hs)) (Real.exp_pos _).le hγ.le

end Side

/-! ### The trace estimate on one stage -/

section

variable {l : ℕ} [NeZero l]

/-- The operator bound is monotone in the bound. -/
private theorem cp_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s)
    (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### The oscillation of the native path between two coarse nodes -/

section Osc

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the native path at every index. -/
private theorem cp_gridX_succ (g : GridNodes n) (γ : ℝ) (k : ℕ) (ω : GridSpace (Site l) n Ωs)
    (y : Site l) : gridX g γ (k + 1) ω y =
      gridX g γ k ω y + Real.sqrt (g.stepVarN γ k) * drawAt ω k y := by
  by_cases hk : k < n
  · have h := congrFun (gridX_succ_sub g γ k hk ω) y
    simp only [Pi.sub_apply] at h
    linarith
  · have e : gridX g γ (k + 1) ω y = gridX g γ k ω y := by
      unfold gridX
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      rw [ite_eq_left (show (j : ℕ) < k + 1 by omega), ite_eq_left (show (j : ℕ) < k by omega)]
    rw [e]
    simp [drawAt, hk]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of the native path as a sum over the steps. -/
private theorem cp_gridX_sum (g : GridNodes n) (γ : ℝ) (a : ℕ) (ω : GridSpace (Site l) n Ωs)
    (y : Site l) (i : ℕ) (hai : a ≤ i) : gridX g γ i ω y - gridX g γ a ω y =
      ∑ j ∈ Finset.range i, if a ≤ j then Real.sqrt (g.stepVarN γ j) * drawAt ω j y else 0 := by
  induction i, hai using Nat.le_induction with
  | base =>
    rw [sub_self, Finset.sum_eq_zero]
    intro j hj
    exact ite_eq_right (not_le.2 (Finset.mem_range.1 hj))
  | succ i hi ih =>
    rw [Finset.sum_range_succ, ← ih, ite_eq_left hi, cp_gridX_succ]
    ring

/-- Over a time interval of length `H` after a node `a`, one coordinate of the native path moves by
`ρ` with probability at most `2e^{−ρ²/(2γH)}`, for any number of steps. -/
private theorem cp_osc_one (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ H ρ : ℝ} (hγ : 0 < γ) (hH : 0 < H) (hρ : 0 ≤ ρ) (a : ℕ) (y : Site l) :
    gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ i ≤ n, a ≤ i ∧ gridTime g i - gridTime g a ≤ H ∧
        ρ ≤ |gridX g γ i ω y - gridX g γ a ω y|} ≤
      ENNReal.ofReal (2 * Real.exp (-ρ ^ 2 / (2 * (γ * H)))) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let b : ℕ → Site l → GridSpace (Site l) n Ωs → EuclideanSpace ℝ (Fin 1) := fun j c _ =>
    if (a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H) ∧ c = y then e0 else 0
  have hσ : 0 < Real.sqrt (γ * H) := Real.sqrt_pos.2 (mul_pos hγ hH)
  have hσ2 : Real.sqrt (γ * H) ^ 2 = γ * H := Real.sq_sqrt (mul_pos hγ hH).le
  have hbn : ∀ j ω, ∑ c, ‖b j c ω‖ ^ 2 =
      if a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H then 1 else 0 := by
    intro j ω
    rw [Finset.sum_eq_single y (fun c _ hc => by simp [b, hc]) (by simp)]
    by_cases h : a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H
    · simp only [b, h, and_self, ↓reduceIte, he0]
      norm_num
    · simp only [b, h, false_and, ↓reduceIte, norm_zero]
      norm_num
  let f : ℕ → ℝ := fun j => max 0 (min (gridTime g j - gridTime g a) H)
  have hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ c, ‖b j c ω‖ ^ 2 ≤
      Real.sqrt (γ * H) ^ 2 := by
    intro ω
    rw [hσ2]
    have h1 : ∀ j ∈ Finset.range n, g.stepVarN γ j * ∑ c, ‖b j c ω‖ ^ 2 ≤
        γ * (f (j + 1) - f j) := by
      intro j _
      rw [hbn j ω]
      have hm := stb_time_mono g (Nat.le_succ j)
      split_ifs with h
      · have h2 := (stb_stepVar g hγ.le j).2
        have h3 : remVar γ (gridTime g j) ≤ γ := by
          have := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g j))
          rw [remVar]
          nlinarith
        have h4 := stb_time_mono g h.1
        have e1 : f (j + 1) = gridTime g (j + 1) - gridTime g a := by
          simp only [f]
          rw [min_eq_left h.2, max_eq_right (by linarith)]
        have e2 : f j = gridTime g j - gridTime g a := by
          simp only [f]
          rw [min_eq_left (by linarith [h.2]), max_eq_right (by linarith)]
        rw [mul_one, e1, e2]
        refine h2.trans ?_
        have := mul_le_mul_of_nonneg_right h3
          (show 0 ≤ gridTime g (j + 1) - gridTime g j by linarith)
        linarith
      · rw [mul_zero]
        refine mul_nonneg hγ.le (sub_nonneg.2 ?_)
        exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub]
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    have h2 : f n ≤ H := max_le hH.le (min_le_right _ _)
    have h3 : 0 ≤ f 0 := le_max_left _ _
    linarith
  have h := grid_cosh_maximal (ι := Site l) P g hγ b (fun j c => measurable_const)
    (fun _ _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl) (fun _ _ _ => rfl)
    hσ hρ hcap
  rw [hσ2] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨i, hin, hai, hiH, hρi⟩
  refine ⟨i, hin, hρi.trans (le_of_eq ?_)⟩
  have e : ∑ j ∈ Finset.range i, ((1 : ℝ) * Real.sqrt (g.stepVarN γ j)) •
      ∑ c, drawAt ω j c • b j c ω = (gridX g γ i ω y - gridX g γ a ω y) • e0 := by
    rw [cp_gridX_sum g γ a ω y i hai, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : gridTime g (j + 1) ≤ gridTime g i := stb_time_mono g (Finset.mem_range.1 hj)
    rw [Finset.sum_eq_single y (fun c _ hc => by simp [b, hc]) (by simp), one_mul, smul_smul]
    by_cases haj : a ≤ j
    · have h1 : a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H := ⟨haj, by linarith⟩
      simp only [b, h1, and_self, ↓reduceIte]
    · simp [b, haj]
  rw [e, norm_smul, he0, mul_one, Real.norm_eq_abs]

end Osc

/-! ### The trace estimate on a grid with polynomially many nodes -/

section OnGrid

private theorem cp_grid (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∃ AF : ℝ, 0 ≤ AF ∧ ∃ C : ℝ, 0 < C ∧
    ∀ χ L1 Cdim D : ℝ, 0 < χ → 0 < L1 → 0 < D →
    ∃ M0 : ℝ, ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng : ℝ) (k₀ : ℕ) (z : Site l → ℝ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (φ r w : Site l → ℝ) (σ V₀ ε : ℝ),
      M0 ≤ M → 1 ≤ M → M ≤ Ng → M ^ χ ≤ Ng → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim →
      (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) →
      1 ≤ truncCap (Fintype.card (Site l)) n Ng (max (AF + 4) D) →
      truncCap (Fintype.card (Site l)) n Ng (max (AF + 4) D) ^ 2 ≤ Ng →
      gridTime g n - gridTime g k₀ ≤ 2 → (remVar γ (gridTime g n))⁻¹ ≤ Ng →
      RealSym H0 → (∀ y, 0 < r y ∧ Ng⁻¹ ≤ r y ^ 2) → (∀ y, 0 < w y ∧ Ng⁻¹ ≤ w y) →
      0 ≤ σ → σ ≤ M ^ (-χ) → 0 ≤ V₀ →
      κ * (V₀ + C * Real.sqrt ε) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) →
      4 * L1 * Real.exp (2 * Hs) ≤ Ng → k₀ ≤ n → 0 < n →
      let Mf : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p =>
        conjActiveDil_M (stateData' H0 E γ p) φ r
      let X : GridSpace (Site l) n Ωs → ℕ → Site l → ℝ := fun ω t =>
        z + fun y => gridX g γ (k₀ + t) ω y - gridX g γ k₀ ω y
      OpNormLe (Mf (z, gridTime g k₀)) L1 →
      gridMeasure P {ω | ∃ t, k₀ + t ≤ n ∧
        (∀ t' < t, ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (X ω t', gridTime g (k₀ + t'))) ∧
        ¬ OpNormLe (Mf (X ω t, gridTime g (k₀ + t)))
          (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t) - gridTime g k₀)))} ≤
        ENNReal.ofReal (2 * M ^ (-D)) := by
  classical
  obtain ⟨Hs, hHs, AF, hAF, C, hC, hbar⟩ := conjActiveDil_barrier κ hκ
  refine ⟨Hs, hHs, AF, hAF, C, hC, fun χ L1 Cdim D hχ hL1 hD => ?_⟩
  obtain ⟨M0, hM0⟩ := hbar χ L1 Cdim D hχ hL1 hD
  refine ⟨M0, ?_⟩
  intro M l _ γ n Ωs _ P _ g Ng k₀ z H0 E φ r w σ V₀ ε hM hM1 hMN hMχ hγ hγ1 hdim hlN hmesh hx1 hx2
    ht2 hrv hH hr hw hσ hσM hV₀ hκ' hLN hk₀ hn Mf X hstart
  set x := truncCap (Fintype.card (Site l)) n Ng (max (AF + 4) D) with hx
  have hNg1 : 1 ≤ Ng := hM1.trans hMN
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  -- the bound at the start, and the size of the bound
  have hB : ∀ i, k₀ ≤ i → i ≤ n → L1 ≤ 4 * L1 * Real.exp (Hs * (gridTime g i - gridTime g k₀)) ∧
      4 * L1 * Real.exp (Hs * (gridTime g i - gridTime g k₀)) ≤ Ng := by
    intro i hi hin
    have h1 : 0 ≤ gridTime g i - gridTime g k₀ := sub_nonneg.2 (hmono hi)
    have h2 : gridTime g i - gridTime g k₀ ≤ 2 := by linarith [hmono hin]
    have h3 : 1 ≤ Real.exp (Hs * (gridTime g i - gridTime g k₀)) :=
      Real.one_le_exp (mul_nonneg hHs.le h1)
    constructor
    · nlinarith
    · refine le_trans ?_ hLN
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith
  by_cases hz : ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (z, gridTime g k₀)
  swap
  · have : {ω : GridSpace (Site l) n Ωs | ∃ t, k₀ + t ≤ n ∧
        (∀ t' < t, ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (X ω t', gridTime g (k₀ + t'))) ∧
        ¬ OpNormLe (Mf (X ω t, gridTime g (k₀ + t)))
          (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t) - gridTime g k₀)))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro ω ⟨t, htn, hnode, hbad⟩
      have hX0 : X ω 0 = z := by
        funext y
        simp [X]
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [hX0, Nat.add_zero] at hbad
        exact hbad (cp_op_mono (hB k₀ le_rfl hk₀).1 hL1.le hstart)
      · have := hnode 0 ht
        rw [hX0, Nat.add_zero] at this
        exact hz this
    rw [this, measure_empty]
    exact zero_le
  set guard := conjActiveDil_guard H0 E γ φ r Ng g with hguard
  set z₀ : GridSpace (Site l) n Ωs → Site l → ℝ := fun _ => z with hz₀
  have hgm : ∀ k, MeasurableSet (guard k) := fun k =>
    conjActiveDil_guard_meas hH hγ E φ r Ng g k
  have hz₀m : Measurable[gridPast k₀] z₀ := measurable_const
  -- the stop
  let OK : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω i => k₀ ≤ i →
    frozenActive g γ guard x k₀ z₀ (i - k₀) ω ∧
      ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng
        ((frozenSeq g γ guard x k₀ z₀ ω (i - k₀)).2, gridTime g i)
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := by
    intro i
    by_cases hi : k₀ ≤ i
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨h1, h2⟩ := frozenSeq_adapted (Ωs := Ωs) g γ guard hgm x k₀ z₀ hz₀m m
      have h3 := conjActiveProb_node_meas (l := l) (E := E) hγ φ r w κ σ V₀ ε Ng
        (gridTime g (k₀ + m))
      have h4 : Measurable[gridPast (k₀ + m)] fun ω : GridSpace (Site l) n Ωs =>
          ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
            (frozenSeq g γ guard x k₀ z₀ ω m).2) := measurable_const.prodMk h1
      have e : {ω | OK ω (k₀ + m)} = {ω | frozenActive g γ guard x k₀ z₀ m ω} ∩
          (fun ω : GridSpace (Site l) n Ωs =>
            ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
              (frozenSeq g γ guard x k₀ z₀ ω m).2)) ⁻¹' {q | ConjActiveProb_Node q.1.val E γ φ r w κ
                σ V₀ ε Ng (q.2, gridTime g (k₀ + m))} := by
        ext ω
        simp [OK]
      rw [e]
      exact h2.inter (h4 h3)
    · have e : {ω | OK ω i} = Set.univ := by
        ext ω
        simp [OK, hi]
      rw [e]
      exact @MeasurableSet.univ _ (gridPast i)
  let kk : ℕ → ℕ := fun j => if j = 0 then k₀ else n
  let τ : GridSpace (Site l) n Ωs → ℕ := fun ω => stageStop (OK ω) kk 0
  have hτ := stb_stop_isStopIdx OK kk 0 hOK
  have hτn : ∀ ω, k₀ + τ ω ≤ n := fun ω => by
    have h : τ ω ≤ n - k₀ := stepTestProb_stop_le (OK ω) kk 0
    omega
  have hmain := hM0 M l γ n Ωs P g Ng x k₀ z₀ H0 E φ r w σ V₀ ε τ Set.univ hM hMN hMχ hγ hγ1 hdim
    hlN hmesh hx1 (by
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_right (le_max_left (AF + 4) D) (Real.log_nonneg hNg1)
      nlinarith) hx2 ht2 hrv hH hr hw hσ hσM hV₀ hκ' hz₀m hτ hτn
          (@MeasurableSet.univ _ (gridPast k₀))
    (fun ω _ => ⟨⟨hz.dom, hz.gate.gap, hz.cap, by
      exact cp_op_mono ((hB k₀ le_rfl hk₀).1.trans (hB k₀ le_rfl hk₀).2) hL1.le hstart⟩, hstart⟩)
    (fun ω _ j hj => by
      have h := stepTestProb_stop_ok (OK ω) kk 0 hj
      have h' := h (Nat.le_add_right k₀ j)
      rw [show kk 0 + j = k₀ + j from rfl, Nat.add_sub_cancel_left] at h'
      exact ⟨h'.1, h'.2.gate⟩)
  rw [measure_univ, mul_one, Set.univ_inter] at hmain
  have htr := truncEvent_compl_le (ι := Site l) P hn hNg1 (D := max (AF + 4) D)
    ((show (0 : ℝ) ≤ AF + 4 by linarith).trans (le_max_left _ _))
  rw [← hx] at htr
  have htr' : ENNReal.ofReal (Ng ^ (-(max (AF + 4) D + 2))) ≤ ENNReal.ofReal (M ^ (-D)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow_of_exponent_le hNg1
      (show -(max (AF + 4) D + 2) ≤ -D by linarith [le_max_right (AF + 4) D])).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hMN (by linarith)
  have hsum : ENNReal.ofReal (2 * M ^ (-D)) = ENNReal.ofReal (M ^ (-D)) +
      ENNReal.ofReal (M ^ (-D)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add hmain (htr.trans htr')))
  rintro ω ⟨t, htn, hnode, hbad⟩
  by_cases hω : ω ∈ truncEvent x
  swap
  · exact Or.inr hω
  left
  -- the first node where the bound fails
  let p : ℕ → Prop := fun t => ¬ OpNormLe (Mf (X ω t, gridTime g (k₀ + t)))
    (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t) - gridTime g k₀)))
  have hex : ∃ t, p t := ⟨t, hbad⟩
  set t₀ := Nat.find hex with ht₀
  have ht₀t : t₀ ≤ t := Nat.find_min' hex hbad
  have hgood : ∀ t' < t₀, X ω t' ∈ guard (k₀ + t') := fun t' ht' => by
    have h1 := hnode t' (ht'.trans_le ht₀t)
    have h2 : OpNormLe (Mf (X ω t', gridTime g (k₀ + t')))
        (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t') - gridTime g k₀))) :=
      not_not.1 (Nat.find_min hex ht')
    exact ⟨h1.dom, h1.gate.gap, h1.cap, cp_op_mono (hB _ (Nat.le_add_right _ _) (by omega)).2
      (by positivity) h2⟩
  have hnat : ∀ t' ≤ t₀, (frozenSeq g γ guard x k₀ z₀ ω t').2 = X ω t' := by
    intro t'
    induction t' using Nat.strong_induction_on with
    | _ t' ih =>
      intro ht'
      refine frozenSeq_eq_native g γ guard (zero_le_one.trans hx1) k₀ z₀ ω hω t' fun j hj => ?_
      rw [ih j hj (hj.le.trans ht')]
      exact hgood j (hj.trans_le ht')
  have halive : ∀ t' < t₀, frozenActive g γ guard x k₀ z₀ t' ω := by
    intro t' ht'
    refine ⟨?_, by rw [hnat t' ht'.le]; exact hgood t' ht'⟩
    clear hz hmain
    induction t' with
    | zero => rfl
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 : (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) := by
        rw [hnat m (by omega)]; exact hgood m (by omega)
      have h3 : ∀ y, |drawAt ω (k₀ + m) y| ≤ x := fun y => by
        unfold drawAt
        split_ifs
        · exact hω _ y
        · rw [Pi.zero_apply, abs_zero]
          exact zero_le_one.trans hx1
      simp only [frozenSeq]
      rw [ite_eq_left ⟨h1, h2, h3⟩]
  refine ⟨t₀, ?_, ?_⟩
  · by_contra hlt
    have hlt : τ ω < t₀ := not_le.1 hlt
    have h1 : stageStop (OK ω) kk 0 < kk (0 + 1) - kk 0 := by
      change τ ω < n - k₀
      omega
    refine stepTestProb_stop_fail (OK ω) kk 0 h1 fun _ => ?_
    change frozenActive g γ guard x k₀ z₀ (k₀ + τ ω - k₀) ω ∧ ConjActiveProb_Node H0 E γ φ r w κ
      σ V₀ ε Ng ((frozenSeq g γ guard x k₀ z₀ ω (k₀ + τ ω - k₀)).2, gridTime g (k₀ + τ ω))
    rw [Nat.add_sub_cancel_left, hnat _ hlt.le]
    exact ⟨halive _ hlt, hnode _ (hlt.trans_le ht₀t)⟩
  · rw [hnat t₀ le_rfl]
    exact Nat.find_spec hex

end OnGrid

/-! ### The trace estimate on the fine grid -/

section Fine

private theorem cp_num (a c L : ℝ) : ∃ N1 : ℝ, 2 ≤ N1 ∧ ∀ N : ℝ, N1 ≤ N →
    4 * N ^ a * Real.exp (-N) ≤ 1 ∧ c * Real.log N ≤ N ∧ L ≤ N := by
  have h1 := Filter.Tendsto.const_mul (4 : ℝ) (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1
      one_pos)
  rw [mul_zero] at h1
  have h2 : ∀ᶠ N : ℝ in Filter.atTop, 4 * (N ^ a * Real.exp (-1 * N)) < 1 :=
    h1.eventually_lt_const one_pos
  have h3 : ∀ᶠ N : ℝ in Filter.atTop, ‖Real.log N‖ ≤ (|c| + 1)⁻¹ * ‖N‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (h2.and h3)
  refine ⟨max (max N1 2) L, (le_max_right _ _).trans (le_max_left _ _), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  obtain ⟨h4, h5⟩ := hN1 N (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
  refine ⟨by rw [mul_assoc]; simpa only [neg_mul, one_mul] using h4.le, ?_,
    (le_max_right _ _).trans hN⟩
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by linarith)] at h5
  have h6 : (|c| + 1) * Real.log N ≤ N := by
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ |c| + 1 by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  nlinarith [le_abs_self c]

/-- The widths of the coarse grid for the scale `N`. -/
private theorem cp_widths {N AF : ℝ} (hN : 3 ≤ N) (hAF : 0 ≤ AF) :
    3 * N ^ (-(2 * AF + 80)) ≤ N ^ (-(2 * AF + 10)) ∧
      2 * N ^ (-(2 * AF + 80)) ≤ N ^ (-37 : ℝ) / 2 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        N ≤ (N ^ (-37 : ℝ) / 2) ^ 2 / (2 * (γ * (2 * N ^ (-(2 * AF + 80))))) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set h := N ^ (-(2 * AF + 80)) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hN0 _
  have h70 : ∀ c : ℝ, 1 ≤ c → N ≤ N ^ c := fun c hc => by
    have := Real.rpow_le_rpow_of_exponent_le hN1 hc
    rwa [Real.rpow_one] at this
  refine ⟨?_, ?_, fun γ hγ hγ1 => ?_⟩
  · have h1 : N ^ (-(2 * AF + 10)) = h * N ^ (70 : ℝ) := by
      rw [hh, ← Real.rpow_add hN0]; ring_nf
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left (hN.trans (h70 70 (by norm_num))) hh0.le
  · have h4 : h ≤ N ^ (-39 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h5 : N ^ (-37 : ℝ) = N ^ (-39 : ℝ) * N ^ 2 := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN0]; norm_num
    have h8 : 0 < N ^ (-39 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have h9 : 9 ≤ N ^ 2 := by nlinarith
    have h10 := mul_le_mul_of_nonneg_left h9 h8.le
    rw [h5]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have h2 : (N ^ (-37 : ℝ) / 2) ^ 2 = N ^ (-74 : ℝ) / 4 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    have h3 : N ^ (-74 : ℝ) = N ^ (-80 : ℝ) * (N ^ 5 * N) := by
      rw [show N ^ 5 * N = N ^ 6 by ring, ← Real.rpow_natCast N 6, ← Real.rpow_add hN0]
      norm_num
    have h4 : h ≤ N ^ (-80 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h6 : (3 : ℝ) ^ 5 ≤ N ^ 5 := pow_le_pow_left₀ (by norm_num) hN 5
    have h7 : 0 < N ^ (-80 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have h8 : γ * h ≤ N ^ (-80 : ℝ) := by nlinarith
    have h9 : N * (2 * (γ * (2 * h))) ≤ N * (4 * N ^ (-80 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    refine h9.trans ?_
    have h10 : 0 < N ^ (-80 : ℝ) * N := by positivity
    have h11 := mul_le_mul_of_nonneg_left h6 h10.le
    rw [h2, h3]
    linarith

/-- The truncation cap and the union bound of a coarse grid with polynomially many nodes. -/
private theorem cp_counts {N AF D D' c nc : ℝ} (d n : ℕ) (hn : nc = n) (hN : 3 ≤ N) (hD' : 0 ≤ D')
    (hc : c = d) (hc1 : 1 ≤ c) (hcN : c ≤ N) (hnc : 1 ≤ nc)
    (hncN : nc + 1 ≤ N ^ (2 * AF + 83))
    (h1 : 4 * N ^ (2 * AF + 85 + D) * Real.exp (-N) ≤ 1)
    (h2 : (2 * (2 * AF + 85) + 2 * (D' + 2)) * Real.log N ≤ N) :
    1 ≤ truncCap d n N D' ∧ truncCap d n N D' ^ 2 ≤ N ∧
      (nc + 1) * c * (2 * Real.exp (-N)) ≤ N ^ (-D) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hprod : 1 ≤ nc * c := one_le_mul_of_one_le_of_one_le hnc hc1
  have hP0 : 0 < N ^ (2 * AF + 83) := Real.rpow_pos_of_pos hN0 _
  have h85 : N ^ (2 * AF + 85) = N ^ (2 * AF + 83) * N * N := by
    rw [mul_assoc, show N * N = N ^ 2 by ring, ← Real.rpow_natCast N 2, ← Real.rpow_add hN0]
    norm_num
    ring_nf
  have hlog : 2 * Real.log 2 ≤ 2 * Real.log (2 * nc * c) + 2 * (D' + 2) * Real.log N := by
    have h3 : Real.log 2 ≤ Real.log (2 * nc * c) := Real.log_le_log two_pos (by linarith)
    have h4 : 0 ≤ 2 * (D' + 2) * Real.log N := by positivity
    linarith
  have hl2 := Real.log_two_gt_d9
  refine ⟨?_, ?_, ?_⟩
  · rw [truncCap, ← hn, ← hc]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [truncCap, ← hn, ← hc, Real.sq_sqrt (by linarith)]
    have h3 : Real.log (2 * nc * c) ≤ (2 * AF + 85) * Real.log N := by
      rw [← Real.log_rpow hN0]
      refine Real.log_le_log (by linarith) ?_
      rw [h85]
      have h4 : nc * c ≤ N ^ (2 * AF + 83) * N :=
        mul_le_mul (by linarith) hcN (by linarith) hP0.le
      have h5 : 0 ≤ N ^ (2 * AF + 83) * N := by positivity
      have h6 := mul_le_mul_of_nonneg_left (show 2 ≤ N by linarith) h5
      linarith
    linarith
  · have hND : 0 < N ^ D := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le, ← one_div, le_div_iff₀ hND]
    refine le_trans ?_ h1
    rw [Real.rpow_add hN0, h85]
    have h5 : 0 < Real.exp (-N) := Real.exp_pos _
    have h3 : (nc + 1) * c ≤ N ^ (2 * AF + 83) * N :=
      mul_le_mul hncN hcN (by linarith) hP0.le
    calc (nc + 1) * c * (2 * Real.exp (-N)) * N ^ D
        ≤ N ^ (2 * AF + 83) * N * (2 * Real.exp (-N)) * N ^ D := by gcongr
      _ ≤ N ^ (2 * AF + 83) * N * (4 * N * Real.exp (-N)) * N ^ D := by
          gcongr
          linarith
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- the proof has many hypotheses in context
private theorem cp_fine (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∃ C : ℝ, 0 < C ∧
    ∀ χ L1 Cdim D K : ℝ, 0 < χ → χ ≤ 1 → 0 < L1 → 0 < D → 1 ≤ K → Cdim ≤ K →
    ∃ Ag M0 : ℝ, 0 ≤ Ag ∧ 1 ≤ M0 ∧
      ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (a b : ℕ) (z : Site l → ℝ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (φ r w : Site l → ℝ) (σ V₀ ε : ℝ),
      M0 ≤ M → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim → g.mesh ≤ M ^ (-Ag) →
      a ≤ b → b ≤ n → gridTime g b - gridTime g a ≤ 2 → gridTime g b ≤ M →
      (remVar γ (gridTime g b))⁻¹ ≤ M ^ K →
      RealSym H0 → (∀ y, 0 < r y ∧ (M ^ K)⁻¹ ≤ r y ^ 2) → (∀ y, 0 < w y ∧ (M ^ K)⁻¹ ≤ w y) →
      0 ≤ σ → σ ≤ M ^ (-χ) → 0 ≤ V₀ →
      κ * (V₀ + C * Real.sqrt ε) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) →
      let Mf : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p =>
        conjActiveDil_M (stateData' H0 E γ p) φ r
      let X : GridSpace (Site l) n Ωs → ℕ → Site l → ℝ := fun ω i =>
        z + fun y => gridX g γ i ω y - gridX g γ a ω y
      OpNormLe (Mf (z, gridTime g a)) L1 →
      gridMeasure P {ω | ∃ i, a ≤ i ∧ i ≤ b ∧
        (∀ i', a ≤ i' → i' < i →
          ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε (M ^ K) (X ω i', gridTime g i')) ∧
        ¬ OpNormLe (Mf (X ω i, gridTime g i))
          (5 * L1 * Real.exp (Hs * (gridTime g i - gridTime g a)))} ≤
        ENNReal.ofReal (3 * M ^ (-D)) := by
  classical
  obtain ⟨Hs, hHs, AF, hAF, C, hC, hgrid⟩ := cp_grid κ hκ
  obtain ⟨Vn, hVn1, hnear⟩ := conjActiveProb_near
  refine ⟨Hs, hHs, C, hC, fun χ L1 Cdim D K hχ hχ1 hL1 hD hK hCK => ?_⟩
  obtain ⟨M0, hM0⟩ := hgrid χ L1 Cdim D hχ hL1 hD
  set D' := max (AF + 4) D with hD'
  have hD'0 : 0 ≤ D' := (show (0 : ℝ) ≤ AF + 4 by linarith).trans (le_max_left _ _)
  obtain ⟨N1, hN12, hN1⟩ := cp_num (2 * AF + 85 + D) (2 * (2 * AF + 85) + 2 * (D' + 2))
    (4 * L1 * Real.exp (2 * Hs))
  refine ⟨K * (2 * AF + 80), max (max M0 N1) (max Vn 3), by positivity,
    (by norm_num : (1 : ℝ) ≤ 3).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro M l _ γ n Ωs _ P _ g a b z H0 E φ r w σ V₀ ε hM hγ hγ1 hdim hmesh hab hbn hs2 hsM hrv hH hr
    hw hσ hσM hV₀ hκ' Mf X hstart
  have hMM0 : M0 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hMN1 : N1 ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hMV : Vn ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : 3 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : 1 ≤ M := by linarith
  have hM0' : 0 < M := by linarith
  set Ng := M ^ K with hNg
  have hMNg : M ≤ Ng := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 hK
    rwa [Real.rpow_one] at this
  have hNg1 : 1 ≤ Ng := hM1.trans hMNg
  have hNg3 : 3 ≤ Ng := hM3.trans hMNg
  have hNg0 : 0 < Ng := by linarith
  obtain ⟨hn1, hn2, hn3⟩ := hN1 Ng (hMN1.trans hMNg)
  have hlN : (l : ℝ) ^ 2 ≤ Ng := by
    have h1 : M ^ Cdim ≤ Ng := Real.rpow_le_rpow_of_exponent_le hM1 hCK
    nlinarith [sq_nonneg (l : ℝ)]
  set h : ℝ := Ng ^ (-(2 * AF + 80)) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hNg0 _
  obtain ⟨hw1, hw2, hw3⟩ := cp_widths hNg3 hAF
  rw [← hh] at hw1 hw2
  have hmesh' : g.mesh ≤ h := by
    refine hmesh.trans (le_of_eq ?_)
    rw [hh, hNg, ← Real.rpow_mul hM0'.le]
    congr 1
    ring
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  have hexp1 : ∀ i, a ≤ i → 1 ≤ Real.exp (Hs * (gridTime g i - gridTime g a)) := fun i hi =>
    Real.one_le_exp (mul_nonneg hHs.le (sub_nonneg.2 (hmono hi)))
  have hXa : ∀ ω, X ω a = z := fun ω => by
    funext y
    simp [X]
  rcases hab.eq_or_lt with hab' | hab'
  · -- a window with one node
    have : {ω : GridSpace (Site l) n Ωs | ∃ i, a ≤ i ∧ i ≤ b ∧
        (∀ i', a ≤ i' → i' < i →
          ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (X ω i', gridTime g i')) ∧
        ¬ OpNormLe (Mf (X ω i, gridTime g i))
          (5 * L1 * Real.exp (Hs * (gridTime g i - gridTime g a)))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro ω ⟨i, h1, h2, -, h3⟩
      obtain rfl : i = a := by omega
      rw [hXa] at h3
      refine h3 (cp_op_mono ?_ hL1.le hstart)
      nlinarith [hexp1 i le_rfl]
    rw [this, measure_empty]
    exact zero_le
  -- the coarse grid
  obtain ⟨nc, gc, e, k₀, hemb, hek₀, hel, hcm, hnc, hcov⟩ :=
    conjActiveProb_coarse g hab hbn hh0 hmesh'
  have htc : ∀ t : Fin (nc + 1), gridTime gc t = gridTime g (e t) := fun t => by
    have h1 := hemb.time_eq t
    simp only [gridTime]
    have e1 : (⟨min (t : ℕ) nc, Nat.lt_succ_of_le (min_le_right _ nc)⟩ : Fin (nc + 1)) = t :=
      Fin.ext (min_eq_left (Nat.lt_succ_iff.1 t.isLt))
    have e2 : (⟨min ((e t : Fin (n + 1)) : ℕ) n, Nat.lt_succ_of_le (min_le_right _ n)⟩ :
        Fin (n + 1)) = e t := Fin.ext (min_eq_left (Nat.lt_succ_iff.1 (e t).isLt))
    rw [e1, e2, h1]
  have hk₀l : k₀ < Fin.last nc := by
    refine lt_of_le_of_ne (Fin.le_last _) fun h => ?_
    rw [h, hel] at hek₀
    omega
  have hncpos : 0 < nc := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hk₀l)
  have hlast : gridTime gc nc = gridTime g b := by
    have := htc (Fin.last nc)
    rwa [hel] at this
  have hk₀t : gridTime gc k₀ = gridTime g a := by rw [htc, hek₀]
  -- the number of coarse nodes
  have hncN : (nc : ℝ) + 1 ≤ Ng ^ (2 * AF + 83) := by
    have h1 : gridTime g b / h ≤ Ng ^ (2 * AF + 81) := by
      rw [div_le_iff₀ hh0, hh, ← Real.rpow_add hNg0]
      rw [show 2 * AF + 81 + -(2 * AF + 80) = 1 by ring, Real.rpow_one]
      exact hsM.trans hMNg
    have h2 : Ng ^ (2 * AF + 83) = Ng ^ (2 * AF + 81) * Ng ^ (2 : ℝ) := by
      rw [← Real.rpow_add hNg0]; ring_nf
    have h3 : (1 : ℝ) ≤ Ng ^ (2 * AF + 81) := Real.one_le_rpow hNg1 (by linarith)
    have h4 : (9 : ℝ) ≤ Ng ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    rw [h2]
    have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans h3)
    linarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card]
    ring
  have hcard1 : (1 : ℝ) ≤ Fintype.card (Site l) := by
    exact_mod_cast Fintype.card_pos (α := Site l)
  have hnc1 : (1 : ℝ) ≤ nc := by exact_mod_cast hncpos
  obtain ⟨hcap1, hcap2, hcount⟩ := cp_counts (c := (l : ℝ) ^ 2) (Fintype.card (Site l)) nc rfl hNg3
    hD'0 hcard.symm (by rwa [hcard] at hcard1) hlN hnc1 hncN hn1 hn2
  -- the coarse process
  let Pc : ∀ _ : Fin (nc + 1), Measure Unit := fun _ => Measure.dirac ()
  let XC : GridSpace (Site l) nc (fun _ => Unit) → ℕ → Site l → ℝ := fun ω t =>
    z + fun y => gridX gc γ (k₀ + t) ω y - gridX gc γ k₀ ω y
  have hcoarse := hM0 M l γ nc (fun _ => Unit) Pc gc Ng k₀ z H0 E φ r w σ V₀ ε hMM0 hM1 hMNg
    ((Real.rpow_le_rpow_of_exponent_le hM1 (hχ1.trans hK))) hγ hγ1 hdim hlN (hcm.trans hw1) hcap1
        hcap2 (by rw [hlast, hk₀t]; exact hs2) (by rw [hlast]; exact hrv) hH hr hw hσ
    hσM hV₀ hκ' hn3 (Nat.lt_succ_iff.1 k₀.isLt) hncpos (by
      change OpNormLe (Mf (z, gridTime gc k₀)) L1
      rw [hk₀t]; exact hstart)
  -- the coarse event as a set of paths
  let ix : ℕ → Fin (nc + 1) := fun j => ⟨min j nc, Nat.lt_succ_of_le (min_le_right _ nc)⟩
  have hix : ∀ j, j ≤ nc → ((ix j : Fin (nc + 1)) : ℕ) = j := fun j hj => min_eq_left hj
  have hixk : ix k₀ = k₀ := Fin.ext (hix _ (Nat.lt_succ_iff.1 k₀.isLt))
  let ZY : (Fin (nc + 1) → Site l → ℝ) → ℕ → Site l → ℝ := fun Y t =>
    z + fun y => Y (ix (k₀ + t)) y - Y k₀ y
  let S : Set (Fin (nc + 1) → Site l → ℝ) := {Y | ∃ t, (k₀ : ℕ) + t ≤ nc ∧
    (∀ t' < t, ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (ZY Y t', gridTime gc (k₀ + t'))) ∧
    ¬ OpNormLe (Mf (ZY Y t, gridTime gc (k₀ + t)))
      (4 * L1 * Real.exp (Hs * (gridTime gc (k₀ + t) - gridTime gc k₀)))}
  have hev : ∀ (s : Fin (nc + 1)) (y : Site l),
      Measurable fun Y : Fin (nc + 1) → Site l → ℝ => Y s y := fun s y =>
    (measurable_pi_apply y).comp (measurable_pi_apply s)
  have hZYm : ∀ t, Measurable fun Y : Fin (nc + 1) → Site l → ℝ =>
      ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ZY Y t) := fun t => by
    refine measurable_const.prodMk (measurable_const.add (measurable_pi_iff.2 fun y => ?_))
    exact (hev _ y).sub (hev _ y)
  have hSm : MeasurableSet S := by
    have e1 : S = ⋃ t : ℕ, ⋃ _ : (k₀ : ℕ) + t ≤ nc, (⋂ t' : ℕ, ⋂ _ : t' < t,
        {Y | ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (ZY Y t', gridTime gc (k₀ + t'))}) ∩
        {Y | OpNormLe (Mf (ZY Y t, gridTime gc (k₀ + t)))
          (4 * L1 * Real.exp (Hs * (gridTime gc (k₀ + t) - gridTime gc k₀)))}ᶜ := by
      ext Y
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, exists_prop]
    rw [e1]
    refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
      (MeasurableSet.iInter fun t' => MeasurableSet.iInter fun _ => ?_).inter ?_
    · exact hZYm t' (conjActiveProb_node_meas (l := l) (E := E) hγ φ r w κ σ V₀ ε Ng _)
    · exact (hZYm t (conjActiveProb_M_meas (l := l) (E := E) hγ φ r _ _)).compl
  have hXm : ∀ (n' : ℕ) (Ω' : Fin (n' + 1) → Type) [∀ k, MeasurableSpace (Ω' k)] (g' : GridNodes n')
      (j : ℕ), Measurable fun (ω : GridSpace (Site l) n' Ω') (x : Site l) => gridX g' γ j ω x :=
    fun n' Ω' _ g' j => (stp_gridX_measurable g' γ (le_refl j)).mono (gridPast_le j) le_rfl
  have hFm : Measurable fun (ω : GridSpace (Site l) n Ωs) (k : Fin (nc + 1)) x =>
      gridX g γ (e k) ω x := measurable_pi_iff.2 fun k => hXm n Ωs g (e k)
  have hCm : Measurable fun (ω : GridSpace (Site l) nc (fun _ => Unit)) (k : Fin (nc + 1)) x =>
      gridX gc γ k ω x := measurable_pi_iff.2 fun k => hXm nc _ gc k
  have hlaw := gridX_refine (ι := Site l) Pc P gc g e hemb hγ
  have hSf : gridMeasure P {ω : GridSpace (Site l) n Ωs |
      (fun (k : Fin (nc + 1)) x => gridX g γ (e k) ω x) ∈ S} ≤ ENNReal.ofReal (2 * M ^ (-D)) := by
    have h1 : gridMeasure P {ω : GridSpace (Site l) n Ωs |
        (fun (k : Fin (nc + 1)) x => gridX g γ (e k) ω x) ∈ S} =
        (gridMeasure P).map (fun (ω : GridSpace (Site l) n Ωs) (k : Fin (nc + 1)) x =>
          gridX g γ (e k) ω x) S := (Measure.map_apply hFm hSm).symm
    rw [h1, hlaw, Measure.map_apply hCm hSm]
    refine le_trans (measure_mono ?_) hcoarse
    rintro ω ⟨t, ht, hnode, hbad⟩
    have hZ : ∀ t', (k₀ : ℕ) + t' ≤ nc →
        ZY (fun (k : Fin (nc + 1)) x => gridX gc γ k ω x) t' = XC ω t' := fun t' ht' => by
      simp only [ZY, XC, hix _ ht']
    refine ⟨t, ht, fun t' ht' => ?_, ?_⟩
    · have := hnode t' ht'
      rwa [hZ t' (by omega)] at this
    · rwa [hZ t ht] at hbad
  -- the oscillation between two coarse nodes
  set ρ : ℝ := Ng ^ (-37 : ℝ) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  let O : Set (GridSpace (Site l) n Ωs) := ⋃ q : Fin (nc + 1) × Site l,
    {ω | ∃ i ≤ n, ((e q.1 : Fin (n + 1)) : ℕ) ≤ i ∧ gridTime g i - gridTime g (e q.1) ≤ 2 * h ∧
      ρ ≤ |gridX g γ i ω q.2 - gridX g γ (e q.1) ω q.2|}
  have hO : gridMeasure P O ≤ ENNReal.ofReal (M ^ (-D)) := by
    have h1 : ∀ q : Fin (nc + 1) × Site l, gridMeasure P
        {ω : GridSpace (Site l) n Ωs | ∃ i ≤ n, ((e q.1 : Fin (n + 1)) : ℕ) ≤ i ∧
          gridTime g i - gridTime g (e q.1) ≤ 2 * h ∧
          ρ ≤ |gridX g γ i ω q.2 - gridX g γ (e q.1) ω q.2|} ≤
        ENNReal.ofReal (2 * Real.exp (-Ng)) := fun q => by
      refine (cp_osc_one P g hγ (show 0 < 2 * h by positivity) hρ0.le (e q.1) q.2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
      rw [neg_div]
      exact neg_le_neg (hw3 γ hγ hγ1)
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun q _ => h1 q).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : M ^ (-D) ≥ Ng ^ (-D) := Real.rpow_le_rpow_of_nonpos hM0' hMNg (by linarith)
    refine le_trans ?_ h2
    push_cast
    rw [hcard]
    exact hcount
  have hsum : ENNReal.ofReal (3 * M ^ (-D)) = ENNReal.ofReal (2 * M ^ (-D)) +
      ENNReal.ofReal (M ^ (-D)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add hSf hO))
  rintro ω ⟨i, hai, hib, hnode, hbad⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hnS, hnO⟩ := hcon
  obtain ⟨t, hkt, hti, hst⟩ := hcov i hai hib
  have hae : ∀ s : Fin (nc + 1), k₀ ≤ s → a ≤ ((e s : Fin (n + 1)) : ℕ) := fun s hs => by
    rw [← hek₀]; exact Fin.le_def.1 (hemb.mono.monotone hs)
  have hkt' : (k₀ : ℕ) + ((t : ℕ) - k₀) = t := by have := Fin.le_def.1 hkt; omega
  have htn : (t : ℕ) ≤ nc := Nat.lt_succ_iff.1 t.isLt
  have hZe : ∀ s : ℕ, (k₀ : ℕ) + s ≤ nc →
      ZY (fun (k : Fin (nc + 1)) x => gridX g γ (e k) ω x) s = X ω (e (ix (k₀ + s))) := fun s _ =>
          by
    simp only [ZY, X, hek₀]
  have htgc : ∀ s : ℕ, (k₀ : ℕ) + s ≤ nc →
      gridTime gc (k₀ + s) = gridTime g (e (ix (k₀ + s))) := fun s hs => by
    rw [← htc, hix _ hs]
  have hixt : ix (k₀ + ((t : ℕ) - k₀)) = t := Fin.ext (by rw [hkt', hix _ htn])
  -- the bound at the coarse node
  have hbd : OpNormLe (Mf (X ω (e t), gridTime g (e t)))
      (4 * L1 * Real.exp (Hs * (gridTime g (e t) - gridTime g a))) := by
    by_contra hn
    refine hnS ⟨(t : ℕ) - k₀, by omega, fun t' ht' => ?_, ?_⟩
    · have h1 : (k₀ : ℕ) + t' ≤ nc := by omega
      rw [hZe t' h1, htgc t' h1]
      have h2 : ix (k₀ + t') < t := Fin.lt_def.2 (by rw [hix _ h1]; omega)
      refine hnode _ (hae _ (Fin.le_def.2 (by rw [hix _ h1]; omega))) ?_
      exact lt_of_lt_of_le (Fin.lt_def.1 (hemb.mono h2)) hti
    · rw [hZe _ (by omega), htgc _ (by omega), hixt, hk₀t]
      exact hn
  have hEt := hexp1 _ (hae t hkt)
  have hEi : Real.exp (Hs * (gridTime g (e t) - gridTime g a)) ≤
      Real.exp (Hs * (gridTime g i - gridTime g a)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hHs.le)
    linarith [hmono hti]
  have hE0 := Real.exp_pos (Hs * (gridTime g (e t) - gridTime g a))
  rcases hti.eq_or_lt with h1 | h1
  · rw [h1] at hbd
    refine hbad (cp_op_mono ?_ (by positivity) hbd)
    have := Real.exp_pos (Hs * (gridTime g i - gridTime g a))
    nlinarith
  · have hN := hnode _ (hae t hkt) h1
    have hosc : ∀ y, |gridX g γ i ω y - gridX g γ (e t) ω y| < ρ := fun y => by
      by_contra hlt
      exact hnO (Set.mem_iUnion.2 ⟨(t, y), i, hib.trans hbn, hti, hst, not_lt.1 hlt⟩)
    have hLt : 4 * L1 * Real.exp (Hs * (gridTime g (e t) - gridTime g a)) ≤ Ng := by
      refine le_trans ?_ hn3
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h2 : gridTime g (e t) ≤ gridTime g b := hmono (hti.trans hib)
      nlinarith
    obtain ⟨-, -, hM'⟩ := hnear l H0 E γ Ng (X ω (e t), gridTime g (e t)) (X ω i, gridTime g i) hH
        hγ
      hγ1 (hMV.trans hMNg) hlN (stb_time_nonneg g _) (stb_time_nonneg g _) (by
        refine le_trans (inv_anti₀ (mul_pos hγ (Real.exp_pos _)) ?_) hrv
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (neg_le_neg (hmono (hti.trans hib)))) hγ.le) hN.dom hN.gate.gap hN.cap (by
        have h2 : ‖X ω i - X ω (e t)‖ ≤ ρ := by
          refine (pi_norm_le_iff_of_nonneg hρ0.le).2 fun y => ?_
          have e2 : (X ω i - X ω (e t)) y = gridX g γ i ω y - gridX g γ (e t) ω y := by
            simp only [X, Pi.sub_apply, Pi.add_apply]
            ring
          rw [e2, Real.norm_eq_abs]
          exact (hosc y).le
        have h3 : |gridTime g i - gridTime g (e t)| ≤ ρ := by
          rw [abs_of_nonneg (sub_nonneg.2 (hmono hti))]
          exact hst.trans hw2
        change ‖X ω i - X ω (e t)‖ + |gridTime g i - gridTime g (e t)| ≤ _
        have h4 : ρ + ρ = Ng ^ (-37 : ℝ) := by rw [hρ]; ring
        linarith)
    refine hbad (cp_op_mono ?_ (by positivity) (hM' φ r _ (fun y => (hr y).1) (fun y => (hr y).2)
      (by positivity) hLt hbd))
    nlinarith

end Fine

private theorem cp_random (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∃ C : ℝ, 0 < C ∧
    ∀ χ L1 Cdim D K : ℝ, 0 < χ → χ ≤ 1 → 0 < L1 → 0 < D → 1 ≤ K → Cdim ≤ K →
    ∃ Ag M0 : ℝ, 0 ≤ Ag ∧ 1 ≤ M0 ∧
      ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (a b : ℕ)
      (H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H})
      (E : ℝ) (φ r w : Site l → ℝ) (σ V₀ ε : ℝ),
      M0 ≤ M → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim → g.mesh ≤ M ^ (-Ag) →
      a ≤ b → b ≤ n → gridTime g b ≤ M → (remVar γ (gridTime g b))⁻¹ ≤ M ^ K →
      Measurable[gridPast a] H →
      (∀ y, 0 < r y ∧ (M ^ K)⁻¹ ≤ r y ^ 2) → (∀ y, 0 < w y ∧ (M ^ K)⁻¹ ≤ w y) →
      0 ≤ σ → σ ≤ M ^ (-χ) → 0 ≤ V₀ →
      κ * (V₀ + C * Real.sqrt ε) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) →
      Return.JointFailureBound (gridMeasure P) (gridPast a)
        {ω | ConjActiveProb_Win (H ω).val E γ g (fun i => gridX g γ i ω) a b φ r w κ σ V₀ ε (M ^ K)
          L1 Hs}ᶜ (3 * M ^ (-D)) := by
  classical
  obtain ⟨Hs, hHs, C, hC, hfine⟩ := cp_fine κ hκ
  refine ⟨Hs, hHs, C, hC, fun χ L1 Cdim D K hχ hχ1 hL1 hD hK hCK => ?_⟩
  obtain ⟨Ag, M0, hAg, hM01, hF⟩ := hfine χ L1 Cdim D K hχ hχ1 hL1 hD hK hCK
  refine ⟨Ag, M0, hAg, hM01, ?_⟩
  intro M l _ γ n Ωs _ P _ g a b H E φ r w σ V₀ ε hM hγ hγ1 hdim hmesh hab hbn hsM hrv hHm hr hw
    hσ hσM hV₀ hκ' A hA
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  -- the path as a function of the start and the draws after it
  let pth : ℕ → ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ)) ×
      (Fin (b - a) → Site l → ℝ) → Site l → ℝ := fun i q =>
    q.1.2 + fun y => ∑ j : Fin (b - a), if a + (j : ℕ) < i then
      Real.sqrt (g.stepVarN γ (a + j)) * q.2 j y else 0
  let S : Set (({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ)) ×
      (Fin (b - a) → Site l → ℝ)) :=
    {q | ConjActiveProb_Win q.1.1.val E γ g (fun i => pth i q) a b φ r w κ σ V₀ ε (M ^ K) L1 Hs}ᶜ
  have hpm : ∀ i, Measurable (pth i) := fun i => by
    refine (measurable_snd.comp measurable_fst).add (measurable_pi_iff.2 fun y => ?_)
    refine Finset.measurable_sum _ fun j _ => ?_
    have h1 : Measurable fun W : Fin (b - a) → Site l → ℝ => W j y :=
      (measurable_pi_apply y).comp (measurable_pi_apply j)
    split_ifs
    · exact (h1.comp measurable_snd).const_mul _
    · exact measurable_const
  have hSm : MeasurableSet S :=
    (conjActiveProb_win_meas hγ g hab (measurable_fst.comp measurable_fst) (fun i _ => hpm i)
      φ r w κ σ V₀ ε (M ^ K) L1 Hs).compl
  have hpath : ∀ (h : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (z : Site l → ℝ)
      (ω : GridSpace (Site l) n Ωs), ∀ i, a ≤ i → i ≤ b →
      pth i ((h, z), fun j : Fin (b - a) => drawAt ω (a + j)) =
        z + fun y => gridX g γ i ω y - gridX g γ a ω y := by
    intro h z ω i hai hib
    simp only [pth]
    congr 1
    funext y
    rw [cp_gridX_sum g γ a ω y i hai, Fin.sum_univ_eq_sum_range (fun j => if a + j < i then
      Real.sqrt (g.stepVarN γ (a + j)) * drawAt ω (a + j) y else 0)]
    have e1 : Finset.range i = Finset.range a ∪ Finset.Ico a i := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdj : Disjoint (Finset.range a) (Finset.Ico a i) := by
      refine Finset.disjoint_left.2 fun j h1 h2 => ?_
      have := Finset.mem_range.1 h1
      have := (Finset.mem_Ico.1 h2).1
      omega
    rw [e1, Finset.sum_union hdj, Finset.sum_eq_zero (fun j hj => ite_eq_right
      (not_le.2 (Finset.mem_range.1 hj))), zero_add, Finset.sum_Ico_eq_sum_range]
    have h2 : i - a ≤ b - a := by omega
    rw [← Finset.sum_subset (Finset.range_mono h2)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · intro j _ hj
      exact ite_eq_right fun h => hj (Finset.mem_range.2 (by omega))
  -- the path of the process
  have hproc : ∀ (h : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (z : Site l → ℝ)
      (ω : GridSpace (Site l) n Ωs), ((h, z), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S ↔
      ¬ ConjActiveProb_Win h.val E γ g (fun i => z + fun y => gridX g γ i ω y - gridX g γ a ω y) a b
        φ r w κ σ V₀ ε (M ^ K) L1 Hs := by
    intro h z ω
    have key : ConjActiveProb_Win h.val E γ g
        (fun i => pth i ((h, z), fun j : Fin (b - a) => drawAt ω (a + j))) a b
        φ r w κ σ V₀ ε (M ^ K) L1 Hs ↔ ConjActiveProb_Win h.val E γ g
        (fun i => z + fun y => gridX g γ i ω y - gridX g γ a ω y) a b
        φ r w κ σ V₀ ε (M ^ K) L1 Hs := by
      simp only [ConjActiveProb_Win]
      rw [hpath h z ω a le_rfl hab]
      refine imp_congr_right fun _ => forall_congr' fun i => forall_congr' fun hai =>
        forall_congr' fun hib => imp_congr_right fun _ => ?_
      rw [hpath h z ω i hai hib]
      refine imp_congr_left (forall_congr' fun i' => forall_congr' fun h1 =>
        forall_congr' fun h2 => ?_)
      rw [hpath h z ω i' h1 (by omega)]
    exact not_congr key
  have hXa : Measurable[gridPast a] fun ω : GridSpace (Site l) n Ωs => gridX g γ a ω :=
    stp_gridX_measurable g γ le_rfl
  have hYm : Measurable[gridPast a] fun ω : GridSpace (Site l) n Ωs => (H ω, gridX g γ a ω) :=
    hHm.prodMk hXa
  have hset : {ω : GridSpace (Site l) n Ωs | ConjActiveProb_Win (H ω).val E γ g
      (fun i => gridX g γ i ω) a b φ r w κ σ V₀ ε (M ^ K) L1 Hs}ᶜ =
      {ω | ((H ω, gridX g γ a ω), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S} := by
    ext ω
    change _ ↔ ((H ω, gridX g γ a ω), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S
    rw [hproc]
    have e : (fun i => gridX g γ a ω + fun y => gridX g γ i ω y - gridX g γ a ω y) =
        fun i => gridX g γ i ω := by
      funext i y
      simp
    rw [e]
    rfl
  rw [hset, param_condEvent P a (b - a) (by omega) _ hYm S hSm A hA]
  -- the bound for fixed data
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  have hsec : ∀ y : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ),
      (Measure.pi fun _ : Fin (b - a) => stdGauss (Site l)) {w | (y, w) ∈ S} ≤
        ENNReal.ofReal (3 * M ^ (-D)) := by
    rintro ⟨h, z⟩
    have h1 := param_condEvent P a (b - a) (by omega) (fun _ => (h, z)) measurable_const S hSm
      Set.univ (@MeasurableSet.univ _ (gridPast a))
    rw [Set.univ_inter, setLIntegral_univ, lintegral_const, measure_univ, mul_one] at h1
    rw [← h1]
    by_cases hst : OpNormLe (conjActiveDil_M (stateData' h.val E γ (z, gridTime g a)) φ r) L1
    swap
    · have e : {ω : GridSpace (Site l) n Ωs |
          ((h, z), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
        refine (hproc h z ω).1 hω fun h0 => absurd ?_ hst
        have e2 : (z + fun y => gridX g γ a ω y - gridX g γ a ω y) = z := by
          funext y
          simp
        simp only [e2] at h0
        exact h0
      rw [e, measure_empty]
      exact zero_le
    set b' := Nat.findGreatest (fun i => gridTime g i - gridTime g a ≤ 2) b with hb'
    have hab' : a ≤ b' := Nat.le_findGreatest hab (by rw [sub_self]; norm_num)
    have hb'b : b' ≤ b := Nat.findGreatest_le b
    have hb'2 : gridTime g b' - gridTime g a ≤ 2 :=
      Nat.findGreatest_spec (P := fun i => gridTime g i - gridTime g a ≤ 2) hab
        (by rw [sub_self]; norm_num)
    have h2 := hF M l γ n Ωs P g a b' z h.val E φ r w σ V₀ ε hM hγ hγ1 hdim hmesh hab'
        (hb'b.trans hbn)
      hb'2 ((hmono hb'b).trans hsM) (by
        refine le_trans (inv_anti₀ (mul_pos hγ (Real.exp_pos _)) ?_) hrv
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hmono hb'b))) hγ.le)
            h.property hr hw
      hσ hσM hV₀ hκ' hst
    refine le_trans (measure_mono ?_) h2
    intro ω hω
    have h3 := (hproc h z ω).1 hω
    simp only [ConjActiveProb_Win] at h3
    push Not at h3
    obtain ⟨-, i, hai, hib, hi2, hnode, hbad⟩ := h3
    exact ⟨i, hai, Nat.le_findGreatest hib hi2, hnode, hbad⟩
  refine (lintegral_mono fun ω => hsec (H ω, gridX g γ a ω)).trans (le_of_eq ?_)
  rw [setLIntegral_const]

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The tests of the trace estimate for `ActiveConjLine` in stage `j` (§18.2 [inw:12.2]): on each
of the first `N_w` windows of the stage, for every distance function `F` of the family and both
signs, the bound `‖M‖ ≤ 5Le^{H_*(s − i)}` holds as long as the node conditions do, for the
exponent, the scale `√(Yβ)` and the masses `Y²β` frozen at the start `i` of the window. The
parameters of the node conditions are `κ = 40`, `𝔟^{−d/1000}`, `C(1 + log 𝔪)𝔟^{−d/24}` and
`𝔟^{−d/12}`. -/
def conjActiveProb_test (E 𝔪 γ 𝔟 B₀ ζm a b C L Hs : ℝ) (Nw : ℕ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ))
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ e < Nw, ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let q := conjActiveProb_start g (k j) (k (j + 1)) e
    ConjActiveProb_Win (stageBaseE m.im ℰ ω (j + 1)) E γ g (fun i => gridX g γ i ω) q
      (k (j + 1)) (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm a b (gridTime g (k j)) (gridTime g q) σ F)
      (fun _ => Real.sqrt (m.im * remVar γ (gridTime g q)))
      (fun _ => m.im ^ 2 * remVar γ (gridTime g q)) 40 (𝔟 ^ (-(dExp / 1000)))
      (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62)) L Hs}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base matrix of a stage is measurable for the past at the start of the stage. -/
private theorem cp_base_meas [∀ k, MeasurableSpace (Ωs k)] (Y : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (hk : Monotone k)
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (j : ℕ) :
    Measurable[gridPast (k j)] fun ω => stageBaseE Y ℰ ω (j + 1) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  refine stp_meas_matrix.2 fun x z => ?_
  have e : (fun ω => stageBaseE Y ℰ ω (j + 1) x z) = fun ω => hopping l x z +
      ((Y⁻¹ : ℝ) : ℂ) * ((∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z : ℝ) : ℂ) := by
    funext ω
    simp only [stageBaseE, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply,
      smul_eq_mul]
  rw [e]
  refine measurable_const.add ((Complex.measurable_ofReal.comp ?_).const_mul _)
  refine Finset.measurable_sum _ fun j' hj' => ?_
  have h1 : Measurable (ℰ j') := (hℰ j').mono
    (gridPast_mono (hk (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')))) le_rfl
  exact (measurable_pi_apply z).comp ((measurable_pi_apply x).comp h1)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The tests of stage `j` read the corrections of the joins up to `j` only. -/
private theorem conjActiveProb_causal (E 𝔪 γ 𝔟 B₀ ζm a b C L Hs : ℝ) (Nw : ℕ) (m : ℂ) (g :
    GridNodes n)
    (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ)) :
    TestCausalE (Ω := GridSpace (Site l) n Ωs)
      (conjActiveProb_test E 𝔪 γ 𝔟 B₀ ζm a b C L Hs Nw m g k Fam) := by
  intro ℰ ℰ' j ω h
  have e : stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) := by
    simp only [stageBaseE]
    rw [Finset.sum_congr rfl fun j' hj' => h j' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj'))]
  simp only [conjActiveProb_test, Set.mem_ofPred_eq, e]

set_option maxHeartbeats 1000000 in
-- the proof has many hypotheses in context
/-- The tests of the trace estimate for `ActiveConjLine` form a test family (§18.2 [inw:12.2]):
they are causal in the corrections, measurable for the past at the end of the stage, and fail with
conditional probability at most `𝔪^{−D_*}/64` given the past at its start, for `L` and the number
of windows fixed, `𝔪` large and a fine grid, uniformly in the number of nodes. `H_*` is an absolute
constant. -/
theorem conjActiveProb_prob :
    ∃ Hs : ℝ, 0 < Hs ∧ ∀ (c₀ Ab B₀ DS CF L₀ C L : ℝ) (Nw : ℕ), 0 < c₀ → 1 ≤ Ab → 0 ≤ B₀ →
      0 ≤ DS → 0 ≤ C → 0 < L →
    ∃ Ag₀ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (E ρ Cc Ag ζm a b : ℝ) (N : ℕ) (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ)),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
      StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc)
        (conjActiveProb_test E 𝔪 γ 𝔟 B₀ ζm a b C L Hs Nw m g k Fam) := by
  classical
  obtain ⟨Hs, hHs, C', hC', hrand⟩ := cp_random 40 (by norm_num)
  refine ⟨Hs, hHs, fun c₀ Ab B₀ DS CF L₀ C L Nw hc₀ hAb hB₀ hDS hC hL => ?_⟩
  set χ : ℝ := dExp / (1000 * Ab) with hχ
  have hd0 : (0 : ℝ) < dExp := by norm_num [dExp]
  have hd1 : (dExp : ℝ) ≤ 1 := by norm_num [dExp]
  have hχ0 : 0 < χ := by positivity
  have hχ1 : χ ≤ 1 := by
    rw [hχ, div_le_one (by positivity)]
    linarith
  set D : ℝ := DS + (B₀ + 1) * |CF| + 3 with hD
  have hBF : 0 ≤ (B₀ + 1) * |CF| := by positivity
  have hD0 : 0 < D := by positivity
  obtain ⟨Ag, M0, hAg0, hM01, hR⟩ := hrand χ L (2 * B₀ + 3) D (2 * B₀ + 62) hχ0 hχ1 hL hD0
    (by linarith) (by linarith)
  obtain ⟨𝔪₁, -, hscal⟩ := conjActiveDil_scalar Ab 40 C C' L Hs hAb (by norm_num) hC hC'.le hL
  obtain ⟨N1, -, hN1⟩ := cp_num 0 60 0
  refine ⟨Ag, max (max (max M0 𝔪₁) (max N1 384)) (max (max (1 / c₀) (1 / c₀ ^ 2)) Nw),
    hM01.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 hγ hγ𝔪 h𝔟0 h𝔪𝔟 l _ hlow hlB m hY n Ωs _ P _ g E ρ Cc Ag' ζm a b N k Fam hAg'
      hmesh hdiv
    hFam
  have h1 : M0 ≤ 𝔪 := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h2 : 𝔪₁ ≤ 𝔪 := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
      h𝔪
  have h3 : N1 ≤ 𝔪 := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
      h𝔪
  have h384 : 384 ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h𝔪
  have hc1 : 1 / c₀ ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have hc2 : 1 / c₀ ^ 2 ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have hNw : (Nw : ℝ) ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hl32 : 𝔪 ^ 32 ≤ (l : ℝ) := cp_side h𝔪0 hγ𝔪 hlow
  have hY0 : 0 < m.im := hc₀.trans_le hY
  obtain ⟨hs1, hs2, -⟩ := hscal 𝔪 𝔟 h2 h𝔟0 h𝔪𝔟
  have hk : StrictMono k := hdiv.1
  have hl0 : (1 : ℝ) ≤ l := (one_le_pow₀ h𝔪1).trans hl32
  have hdim : 2 * (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 3) := by
    have e1 : 𝔪 ^ (2 * B₀ + 3) = 𝔪 * (𝔪 ^ (B₀ + 1)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      nth_rewrite 2 [← Real.rpow_one 𝔪]
      rw [← Real.rpow_add h𝔪0]
      norm_num
      ring_nf
    rw [e1]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hlB 2) (by positivity) h𝔪0.le
  have hmesh' : g.mesh ≤ 𝔪 ^ (-Ag) := by
    have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 :=
      ((le_self_pow₀ h𝔪1 (by norm_num)).trans hl32).trans (le_self_pow₀ hl0 (by norm_num))
    refine hmesh.trans ?_
    calc ((l : ℝ) ^ 2) ^ (-Ag') ≤ ((l : ℝ) ^ 2) ^ (-Ag) :=
          Real.rpow_le_rpow_of_exponent_le (h𝔪1.trans hl2) (by linarith)
      _ ≤ 𝔪 ^ (-Ag) := Real.rpow_le_rpow_of_nonpos h𝔪0 hl2 (by linarith)
  -- the remaining variance at the nodes of the stages
  have hrem : ∀ q, q ≤ k N → 𝔪 ^ (1 - 2 * B₀) ≤ remVar γ (gridTime g q) := fun q hq =>
    cp_rem h𝔪1 hγ hlow hlB ((stb_time_mono g hq).trans hdiv.2.2.2.1.le)
  have h61 : 0 < 𝔪 ^ (1 - 2 * B₀) := Real.rpow_pos_of_pos h𝔪0 _
  have hK : (𝔪 ^ (2 * B₀ + 62))⁻¹ ≤ 𝔪⁻¹ * 𝔪 ^ (1 - 2 * B₀) := by
    rw [← Real.rpow_neg h𝔪0.le, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have hrw : ∀ q, q ≤ k N →
      (0 < Real.sqrt (m.im * remVar γ (gridTime g q)) ∧
        (𝔪 ^ (2 * B₀ + 62))⁻¹ ≤ Real.sqrt (m.im * remVar γ (gridTime g q)) ^ 2) ∧
      (0 < m.im ^ 2 * remVar γ (gridTime g q) ∧
        (𝔪 ^ (2 * B₀ + 62))⁻¹ ≤ m.im ^ 2 * remVar γ (gridTime g q)) := by
    intro q hq
    have h5 := hrem q hq
    have h6 : 0 < remVar γ (gridTime g q) := h61.trans_le h5
    have h7 : 𝔪⁻¹ ≤ m.im := by
      rw [← one_div]
      exact ((one_div_le hc₀ h𝔪0).1 hc1).trans hY
    have h8 : 𝔪⁻¹ ≤ m.im ^ 2 := by
      rw [← one_div]
      exact ((one_div_le (by positivity) h𝔪0).1 hc2).trans (pow_le_pow_left₀ hc₀.le hY 2)
    refine ⟨⟨Real.sqrt_pos.2 (by positivity), ?_⟩, by positivity, ?_⟩
    · rw [Real.sq_sqrt (by positivity)]
      exact hK.trans (mul_le_mul h7 h5 h61.le hY0.le)
    · exact hK.trans (mul_le_mul h8 h5 h61.le (by positivity))
  have hs3 : 60 * Real.log 𝔪 ≤ 𝔪 := (hN1 𝔪 h3).2.1
  refine ⟨conjActiveProb_causal E 𝔪 γ 𝔟 B₀ ζm a b C L Hs Nw m g k Fam, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  let H : ℕ → GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} :=
    fun j ω => ⟨stageBaseE m.im ℰ ω (j + 1), passDiagTests_base_realSym m.im ℰ hadapt.1 ω (j + 1)⟩
  have hHm : ∀ j, Measurable[gridPast (k j)] (H j) := fun j => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
    exact (cp_base_meas m.im ℰ k hk.monotone hadapt.2 j).subtype_mk
  let W : ℕ → ℕ → (Site l → ℝ) → ℝ → Set (GridSpace (Site l) n Ωs) := fun j e F σ =>
    {ω | ConjActiveProb_Win (H j ω).val E γ g (fun i => gridX g γ i ω)
      (conjActiveProb_start g (k j) (k (j + 1)) e) (k (j + 1))
      (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm a b (gridTime g (k j))
        (gridTime g (conjActiveProb_start g (k j) (k (j + 1)) e)) σ F)
      (fun _ => Real.sqrt (m.im * remVar γ
        (gridTime g (conjActiveProb_start g (k j) (k (j + 1)) e))))
      (fun _ => m.im ^ 2 * remVar γ
        (gridTime g (conjActiveProb_start g (k j) (k (j + 1)) e))) 40 (𝔟 ^ (-(dExp / 1000)))
      (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62)) L Hs}
  have hT : ∀ j, conjActiveProb_test E 𝔪 γ 𝔟 B₀ ζm a b C L Hs Nw m g k Fam ℰ j =
      ⋂ p : Fin Nw × {F // F ∈ Fam} × Bool, W j p.1 p.2.1.val (if p.2.2 then 1 else -1) := by
    intro j
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · rintro h ⟨e, F, t⟩
      exact h e e.isLt F.val F.property _ (by cases t <;> simp)
    · intro h e he F hF σ hσ
      rcases hσ with rfl | rfl
      · exact h (⟨e, he⟩, ⟨F, hF⟩, true)
      · exact h (⟨e, he⟩, ⟨F, hF⟩, false)
  have hstart : ∀ j e, k j ≤ conjActiveProb_start g (k j) (k (j + 1)) e ∧
      conjActiveProb_start g (k j) (k (j + 1)) e ≤ k (j + 1) := fun j e =>
    ⟨(conjActiveProb_start_spec g (hk (Nat.lt_succ_self j)).le e).1,
      (conjActiveProb_start_spec g (hk (Nat.lt_succ_self j)).le e).2.1⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hT j]
    refine @MeasurableSet.iInter _ _ (gridPast (k (j + 1))) _ _ fun p => ?_
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    refine conjActiveProb_win_meas hγ g (hstart j p.1).2 ?_ (fun i hi => ?_) _ _ _ _ _ _ _ _ _ _
    · exact (hHm j).mono (gridPast_mono (hk (Nat.lt_succ_self j)).le) le_rfl
    · exact stp_gridX_measurable g γ hi
  · have hjN : k (j + 1) ≤ k N := hk.monotone hj
    have hone : ∀ p : Fin Nw × {F // F ∈ Fam} × Bool,
        Return.JointFailureBound (gridMeasure P) (gridPast (k j))
          (W j p.1 p.2.1.val (if p.2.2 then 1 else -1))ᶜ (3 * 𝔪 ^ (-D)) := by
      intro p A hA
      obtain ⟨hq1, hq2⟩ := hstart j p.1
      have hq := hrw _ (hq2.trans hjN)
      have hb1 : gridTime g (k (j + 1)) ≤ 60 * Real.log 𝔪 :=
        (stb_time_mono g hjN).trans hdiv.2.2.2.1.le
      refine hR 𝔪 l γ n Ωs P g _ (k (j + 1)) (H j) E _ _ _ _ _ _ h1 hγ hγ1 hdim hmesh' hq2
        (hjN.trans hdiv.2.1) (hb1.trans hs3) ?_ ((hHm j).mono (gridPast_mono hq1) le_rfl)
        (fun _ => hq.1) (fun _ => hq.2) (Real.rpow_nonneg h𝔟0.le _) hs2 ?_ hs1 A
        (gridPast_mono hq1 _ hA)
      · refine (inv_anti₀ h61 (hrem _ hjN)).trans ?_
        rw [← Real.rpow_neg h𝔪0.le]
        exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
      · have := Real.log_nonneg h𝔪1
        have := Real.rpow_nonneg h𝔟0.le (-(dExp / 24))
        positivity
    have hun := stb_jfb_iUnion (P := gridMeasure P) (a := k j) (fun _ => by positivity) hone
    rw [hT j, Set.compl_iInter]
    refine stb_jfb_le ?_ hun
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul]
    push_cast
    have hF : (Fam.card : ℝ) ≤ 𝔪 ^ ((B₀ + 1) * |CF|) := by
      refine hFam.trans ((Real.rpow_le_rpow_of_exponent_le hl0 (le_abs_self CF)).trans ?_)
      rw [Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow (by linarith) hlB (abs_nonneg _)
    have hF0 : 0 < 𝔪 ^ ((B₀ + 1) * |CF|) := Real.rpow_pos_of_pos h𝔪0 _
    have hDS0 : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
    have e1 : 𝔪 ^ (-DS) = 𝔪 * 𝔪 ^ ((B₀ + 1) * |CF|) * 𝔪 ^ (-D) * 𝔪 ^ 2 := by
      nth_rewrite 2 [← Real.rpow_one 𝔪]
      rw [← Real.rpow_natCast 𝔪 2, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
      congr 1
      rw [hD]
      push_cast
      ring
    have hDD : 0 < 𝔪 ^ (-D) := Real.rpow_pos_of_pos h𝔪0 _
    have h9 : (Nw : ℝ) * Fam.card ≤ 𝔪 * 𝔪 ^ ((B₀ + 1) * |CF|) :=
      mul_le_mul hNw hF (Nat.cast_nonneg _) h𝔪0.le
    set Q := 𝔪 * 𝔪 ^ ((B₀ + 1) * |CF|) with hQ
    have hQ0 : 0 < Q := by positivity
    rw [e1, le_div_iff₀ (by norm_num)]
    have h10 : 384 ≤ 𝔪 ^ 2 := h384.trans (le_self_pow₀ h𝔪1 (by norm_num))
    calc (Nw : ℝ) * (Fam.card * 2) * (3 * 𝔪 ^ (-D)) * 64
        = (Nw * Fam.card) * (𝔪 ^ (-D) * 384) := by ring
      _ ≤ Q * (𝔪 ^ (-D) * 𝔪 ^ 2) := by gcongr
      _ = _ := by ring

end

/-! ### The caps along a stage -/

section

variable {l : ℕ} [NeZero l]

/-- The field of a state with `‖ν − m/Y‖ ≤ Δ` and `Δ ≤ 1/2` is between `1/2` and `3/2`. -/
private theorem cp_field {d : RespData l} {m : ℂ} (hY : 0 < m.im) {Δ : ℝ} (hΔ : Δ ≤ 1 / 2)
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := by
  have h1 := (Complex.abs_im_le_norm _).trans (h x)
  have h2 : (d.ν x - m / (m.im : ℂ)).im = d.y x - 1 := by
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
    rfl
  rw [h2, abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- The conjugated matrix `M` from `T` at the scale of the node itself: `βy ≥ r²/κ` gives
`‖M‖ ≤ κ‖T‖`. -/
private theorem cp_M_of_T (d : RespData l) (hd : RootState d) {φ r : Site l → ℝ} {κ L : ℝ}
    (hr : ∀ x, 0 < r x) (hκ : 0 ≤ κ) (hs : ∀ x, r x ^ 2 ≤ κ * (d.β * d.y x))
    (hT : OpNormLe (conjActiveCol_T d φ) L) : OpNormLe (conjActiveDil_M d φ r) (κ * L) := by
  obtain ⟨hβ, -, H, E, -, hν, -⟩ := id hd
  have hy : ∀ x, 0 < d.y x := hν.2.2
  have hby : ∀ x, 0 < d.β * d.y x := fun x => mul_pos hβ (hy x)
  have hD0 : ∀ x, 0 < conjActiveDil_D d r x := fun x => div_pos (Real.sqrt_pos.2 (hby x)) (hr x)
  have hD : ∀ x, ‖(((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)‖ ≤ Real.sqrt κ := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hD0 x)).le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [conjActiveDil_D, inv_div, div_pow, Real.sq_sqrt (hby x).le, div_le_iff₀ (hby x)]
    exact hs x
  have e : conjActiveDil_M d φ r = diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) *
      conjActiveCol_T d φ * diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) := by
    ext a b
    rw [mul_diagonal, diagonal_mul, conjActiveDil_M_apply d hβ hy φ r hr]
  rw [e]
  intro v
  have hstep : ∀ u : Site l → ℂ,
      ∑ x, ‖(((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ) * u x‖ ^ 2 ≤ κ * ∑ x, ‖u x‖ ^ 2 := fun u => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := pow_le_pow_left₀ (norm_nonneg _) (hD x) 2
    rwa [Real.sq_sqrt hκ] at this
  have e1 : ∀ x, ((diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) *
      conjActiveCol_T d φ * diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ))) *ᵥ v) x =
      (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ) * (conjActiveCol_T d φ *ᵥ
        fun z => (((conjActiveDil_D d r z)⁻¹ : ℝ) : ℂ) * v z) x := fun x => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    congr 2
    funext z
    rw [Matrix.mulVec_diagonal]
  simp only [e1]
  refine (hstep _).trans ?_
  have h1 := hT fun z => (((conjActiveDil_D d r z)⁻¹ : ℝ) : ℂ) * v z
  have h2 := hstep v
  calc κ * ∑ x, ‖(conjActiveCol_T d φ *ᵥ fun z => (((conjActiveDil_D d r z)⁻¹ : ℝ) : ℂ) * v z) x‖ ^
      2
      ≤ κ * (L ^ 2 * (κ * ∑ x, ‖v x‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hκ
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (κ * L) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

private theorem cp_M_smul (d : RespData l) (φ r : Site l → ℝ) (c : ℝ) :
    conjActiveDil_M d φ (fun x => c * r x) = ((c ^ 2 : ℝ) : ℂ) • conjActiveDil_M d φ r := by
  ext a b
  simp only [conjActiveDil_M, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem cp_exp_two : (1 : ℝ) / 8 ≤ Real.exp (-2) := by
  have h : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- The node conditions of the trace estimate at a node at time `s'` of the window that starts at
time `s ≤ s' ≤ s + 2` (§18.2 [inw:12.2]): they follow from `Ordinary` and the row test at the node,
for the weights, scales and masses frozen at `s`, with `κ = 40`. The matrix `G` of the node is that
of the state of mass `1/γ` scaled by `Y`. -/
private theorem conjActiveProb_node (c₀ C₀ Ab B₀ τ b δ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB31 : 31 ≤ B₀) (hτ : 0 < τ) (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E C ζm s₁ s s' σ : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ)
      (F : Site l → ℝ), RealSym H0 → 0 ≤ C → 0 < ζm → LipOne F → (σ = 1 ∨ σ = -1) →
      s ≤ s' → s' ≤ s + 2 → s' ≤ 60 * Real.log 𝔪 →
      ConjActiveProb_Hyp (baseData H0 E 𝔪 γ m.im (Z, s') ν) 𝔪 𝔟 C ζm b δ τ s₁ s' m →
      ν = rootField' H0 E γ (Z, s') ∧
      (baseData H0 E 𝔪 γ m.im (Z, s') ν).G =
        (conjActiveDil_scale (stateData' H0 E γ (Z, s')) m.im).G ∧
      ConjActiveProb_Node H0 E γ
        (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
          s₁ s σ F)
        (fun _ => Real.sqrt (m.im * remVar γ s)) (fun _ => m.im ^ 2 * remVar γ s) 40
        (𝔟 ^ (-(dExp / 1000))) (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12)))
        (𝔪 ^ (2 * B₀ + 62)) (Z, s') := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (B₀ + 1) / 32 := ⟨_, rfl⟩
  have hθ1 : 1 ≤ θ := by
    rw [hθ, le_div_iff₀ (by norm_num)]
    linarith
  have hθ0 : 0 < θ := by linarith
  have hAbθ : 1 ≤ Ab * θ := one_le_mul_of_one_le_of_one_le hAb hθ1
  have h31 : (0 : ℝ) ≤ 31 := by norm_num
  have hB₀ : 0 ≤ B₀ := by linarith
  rw [← hθ]
  obtain ⟨M1, hM1, henv⟩ := conjActiveCol_env c₀ C₀ hc₀ hC₀
  obtain ⟨M2, -, hwt⟩ := conjActiveCol_weight (Ab * θ) 31 τ b δ hAbθ h31 hτ hb hb1 hδ
  obtain ⟨M3, -, hscal⟩ := conjActiveDil_scalar Ab 1 1 1 1 1 hAb zero_le_one zero_le_one
    zero_le_one one_pos
  obtain ⟨M4, -, hnum⟩ := cp_num 0 (5 * C₀) (10 * C₀ + 4 / c₀)
  refine ⟨max (max M1 M2) (max M3 M4), hM1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 hγ hγ𝔪 h𝔟 h𝔪𝔟 l _ hlow hl m hY hYC hre H0 E C ζm s₁ s s' σ Z ν F hH hC hζm hF
    hσ hss hs2 hs60 hyp
  have h1 : M1 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h2 : M2 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
  have h3 : M3 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
  have h4 : M4 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := hM1.trans h1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hY
  have h𝔪θ : 𝔪 ≤ 𝔪 ^ θ := by simpa using Real.rpow_le_rpow_of_exponent_le h𝔪1 hθ1
  have h𝔪𝔟θ : 𝔪 ^ θ ≤ 𝔟 ^ (Ab * θ) := by
    rw [Real.rpow_mul h𝔟.le]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 hθ0.le
  obtain ⟨-, -, hQ4⟩ := hscal 𝔪 𝔟 h3 h𝔟 h𝔪𝔟
  obtain ⟨-, hn1, hn2⟩ := hnum 𝔪 h4
  obtain ⟨hroot, ⟨d₀, cr, s'', A, B, CP, Δ, hΔ, hO⟩, hrow⟩ := hyp
  obtain ⟨d, hd⟩ : ∃ d, d = baseData H0 E 𝔪 γ m.im (Z, s') ν := ⟨_, rfl⟩
  rw [← hd] at hroot hO hrow ⊢
  have hdm : d.m = 𝔪 / m.im := by simp only [hd, baseData]
  have hdβ : d.β = m.im ^ 2 * remVar γ s' := by simp only [hd, baseData]
  have hdy : ∀ x, d.y x = (ν x).im / m.im := fun x => by
    simp only [RespData.y, hd, baseData, Complex.div_ofReal_im]
  have hdν : ∀ x, d.ν x = ν x / (m.im : ℂ) := fun x => by simp only [hd, baseData]
  obtain ⟨dL, hdL⟩ : ∃ dL, dL = Anderson2D.Stage.baseData H0 E γ m.im (Z, s') ν := ⟨_, rfl⟩
  obtain ⟨hLm, hLβ, hLG, hLν⟩ := ca_baseData_lib H0 (E := E) (𝔪 := 𝔪) (γ := γ) hγ hY0 (Z, s') ν
  rw [← hd, ← hdL] at hLβ hLG hLν
  rw [← hdL] at hLm
  have hrootL : RootState dL := cp_rootState_mass hroot hLm hLβ hLG hLν
  have hQ : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    cp_op_mono hQ4 (Real.rpow_nonneg h𝔟.le _) hO.2.2.2.1
  obtain ⟨hdom, hν, hsc, -⟩ := conjActiveDil_baseData (H0 := H0) (E := E) (γ := γ) (Y := m.im) hH
    hγ hY0 (p := (Z, s')) (ν := ν) (by rwa [← hdL]) (by rw [← hdL, hLG, hLβ]; exact hQ)
  rw [← hdL] at hsc
  refine ⟨hν, by rw [← hLG, hsc], hdom, ?_, ?_⟩
  · -- the field cap
    intro x
    have hy := cp_field hY0 hΔ hO.1 x
    have e1 : (stateData' H0 E γ (Z, s')).ν x = ν x := by
      simp only [stateData']
      rw [← hν]
    have h5 : m.im / 2 ≤ (ν x).im := by
      rw [hdy x, le_div_iff₀ hY0] at hy
      linarith [hy.1]
    have h6 : ‖ν x - m‖ ≤ m.im / 2 := by
      have h7 := (hO.1 x).trans hΔ
      have e3 : d.ν x - m / (m.im : ℂ) = (ν x - m) / (m.im : ℂ) := by
        rw [sub_div, hdν]
      rw [e3, norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le, div_le_iff₀ hY0] at h7
      linarith
    have h7 : ‖ν x‖ ≤ 5 / 2 * (C₀ * (2 + Real.log 𝔪)) := by
      have h8 : ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
      rw [abs_of_pos hY0] at h8
      have h9 : ‖ν x‖ ≤ ‖ν x - m‖ + ‖m‖ := by simpa using norm_add_le (ν x - m) m
      linarith
    have h8 : 1 / (ν x).im ≤ 2 / c₀ := by
      rw [div_le_div_iff₀ (by linarith) hc₀]
      linarith
    have h9 : 𝔪 ≤ 𝔪 ^ (2 * B₀ + 62) := by
      have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 : ℝ) ≤ 2 * B₀ + 62 by linarith)
      rwa [Real.rpow_one] at this
    rw [RespData.y, e1]
    have h10 : 2 / c₀ = 4 / c₀ / 2 := by ring
    linarith
  · -- the gate
    have hs0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
    have hst := henv 𝔪 γ 𝔟 B₀ s' m h1 hγ hγ𝔪 hB₀ hY hYC hs60 l d d₀ cr s'' (Real.log 𝔪) A B CP C Δ
      hlow hl hroot hdm hdβ hO hΔ
    rw [← hθ] at hst
    have hrefm : (conjActiveProb_ref l 𝔪 γ m.im s).m = 𝔪 / m.im := by
      simp only [conjActiveProb_ref]
    have hrefβ : (conjActiveProb_ref l 𝔪 γ m.im s).β = m.im ^ 2 * remVar γ s := by
      simp only [conjActiveProb_ref]
    have hcmp : zetaRamp ζm s₁ s * Real.sqrt (conjActiveProb_ref l 𝔪 γ m.im s).h /
        capLen 𝔟 (dExp * Real.log 𝔟) s ≤ Real.exp 1 * (zetaRamp ζm s₁ s' * Real.sqrt d.h /
          capLen 𝔟 (dExp * Real.log 𝔟) s') :=
      conjActiveCol_frozen (conjActiveProb_ref l 𝔪 γ m.im s) d hζm h𝔟 hss hs2
        (conjActiveCol_h hrefm hdm hrefβ hdβ)
    obtain ⟨hz, -, -, hR, -⟩ := conjActiveCol_ramp (s₀ := dExp * Real.log 𝔟) (s₁ := s₁) hζm h𝔟
      (le_refl s)
    obtain ⟨hz', -, -, hR', -⟩ := conjActiveCol_ramp (s₀ := dExp * Real.log 𝔟) (s₁ := s₁) hζm h𝔟
      (le_refl s')
    have hB : ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 → ConjActiveCol_Bound d.mass d.m 2
        (1 / 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)))) (conjActiveCol_T d
          (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm (conjActiveCol_aac (Ab * θ) 31 τ b δ) b s₁ s σ' F)) :=
      fun σ' hσ' => hwt (𝔪 ^ θ) 𝔟 (h2.trans h𝔪θ) h𝔟 h𝔪𝔟θ l (conjActiveProb_ref l 𝔪 γ m.im s) d
        _ _ _ _ hst hz (by linarith) hz' (by linarith) hcmp hrow _
        (conjActiveCol_aac_pos (b := b) hAbθ h31 hτ hδ).1.le le_rfl F hF σ' hσ'
    have hneg : (fun x => -conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm (conjActiveCol_aac (Ab * θ) 31 τ b δ)
        b s₁ s σ F x) =
        conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm (conjActiveCol_aac (Ab * θ) 31 τ b δ) b s₁ s (-σ) F := by
      funext x
      simp only [conjActiveProb_phi, conjActiveCol_phi]
      ring
    have hrat : 1 / 8 * remVar γ s ≤ remVar γ s' ∧ remVar γ s' ≤ remVar γ s := by
      have e1 : remVar γ s' = Real.exp (-(s' - s)) * remVar γ s := by
        rw [remVar, remVar, mul_left_comm, ← Real.exp_add]
        ring_nf
      rw [e1]
      refine ⟨mul_le_mul_of_nonneg_right (cp_exp_two.trans (Real.exp_le_exp.2 (by linarith)))
          hs0.le, ?_⟩
      exact mul_le_of_le_one_left hs0.le (Real.exp_le_one_iff.2 (by linarith))
    have hY2 : 0 < m.im ^ 2 := by positivity
    have hr1 := mul_le_mul_of_nonneg_left hrat.1 hY2.le
    have hr2 := mul_le_mul_of_nonneg_left hrat.2 hY2.le
    have hw0 : 0 < m.im ^ 2 * remVar γ s := by positivity
    rw [← hdβ] at hr1 hr2
    have hβ0 : 0 < d.β := hroot.1
    have hRR : ∀ _ : Site l, (Real.sqrt m.im * Real.sqrt (m.im * remVar γ s)) ^ 2 =
        m.im ^ 2 * remVar γ s := fun _ => by
      rw [mul_pow, Real.sq_sqrt hY0.le, Real.sq_sqrt (by positivity)]
      ring
    have hgate : ConjActiveDil_Gate d
        (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm (conjActiveCol_aac (Ab * θ) 31 τ b δ) b s₁ s σ F)
        (fun _ => Real.sqrt m.im * Real.sqrt (m.im * remVar γ s))
        (fun _ => m.im ^ 2 * remVar γ s) 40 (𝔟 ^ (-(dExp / 1000)))
        (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) := by
      refine conjActiveDil_gate_of d d₀ _ _ _ hroot h𝔟 hC (Real.log_nonneg h𝔪1) hQ4 hO
        (fun x => ?_) (fun x => ?_) (hB σ hσ) (by
        rw [hneg]
        exact hB (-σ) (by rcases hσ with rfl | rfl <;> simp))
      · have hy := cp_field hY0 hΔ hO.1 x
        rw [hRR x]
        have h7 := mul_le_mul_of_nonneg_left hy.1 hβ0.le
        have h8 := mul_le_mul_of_nonneg_left hy.2 hβ0.le
        constructor <;> linarith
      · have hy := cp_field hY0 hΔ hO.1 x
        have hm : d.m * d.mass x = d.β * d.y x ^ 2 := by
          rw [RespData.mass, RespData.h]
          field_simp [hroot.2.1.ne']
        have hy1 : 1 / 4 ≤ d.y x ^ 2 := by nlinarith
        have hy2 : d.y x ^ 2 ≤ 9 / 4 := by nlinarith
        rw [hm]
        have h7 := mul_le_mul_of_nonneg_left hy1 hβ0.le
        have h8 := mul_le_mul_of_nonneg_left hy2 hβ0.le
        constructor <;> linarith
    refine (conjActiveDil_gate_scale _ hY0 _ _ _ _ _ _ _).1 ?_
    rw [← hsc]
    exact cp_gate_mass hgate hroot.2.1 hLm hLβ hLG hLν

/-- The Hilbert caps of `ActiveConjLine` along a stage `[k_a, k_b]` (§18.2 [inw:12.2]). Let the
tests of the trace estimate hold on the windows of the stage with `L = 2L_s`, where
`L₁ = 16L_se^{2H_*}` and `L₁^{e^{−3b/16}} ≤ L_s/2`, and let the cap at the start of the stage be
`L_s`. If `Ordinary` and the row test hold at the nodes before `i`, the steps are small, and the
state at `i` is a root state with field at most `3/2`, then the cap at `i` is `L₁`, and it is
`L_s/2` from time `19/8` after the start on. -/
theorem conjActiveProb_path (c₀ C₀ Ab B₀ τ b δ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hτ : 0 < τ) (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E C ζm L₀ Hs L₁ Ls : ℝ) (n Nw : ℕ) (g : GridNodes n)
      (X : ℕ → Site l → ℝ) (ν : ℕ → Site l → ℂ) (ka kb : ℕ) (Fam : Finset (Site l → ℝ)),
      RealSym H0 → 0 ≤ C → 0 < ζm → (∀ F ∈ Fam, LipOne F) → 0 ≤ Hs → 16 ≤ Ls →
      16 * Ls * Real.exp (2 * Hs) = L₁ → L₁ ^ Real.exp (-(3 * b / 16)) ≤ Ls / 2 →
      ka ≤ kb → g.mesh ≤ 1 / 8 → gridTime g kb ≤ 60 * Real.log 𝔪 →
      gridTime g kb - gridTime g ka ≤ 2 * L₀ → 16 / 5 * L₀ < Nw →
      (∀ e < Nw, ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let q := conjActiveProb_start g ka kb e
        ConjActiveProb_Win H0 E γ g X q kb
          (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
              (gridTime g ka)
            (gridTime g q) σ F)
          (fun _ => Real.sqrt (m.im * remVar γ (gridTime g q)))
          (fun _ => m.im ^ 2 * remVar γ (gridTime g q)) 40 (𝔟 ^ (-(dExp / 1000)))
          (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62))
          (2 * Ls) Hs) →
      let d : ℕ → RespData l := fun i => baseData H0 E 𝔪 γ m.im (X i, gridTime g i) (ν i)
      ConjActiveProb_Cap (d ka) Fam 𝔟 ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
          (gridTime g ka)
        (gridTime g ka) Ls →
      ∀ i, ka ≤ i → i ≤ kb →
        (∀ i', ka ≤ i' → i' < i →
          ConjActiveProb_Hyp (d i') 𝔪 𝔟 C ζm b δ τ (gridTime g ka) (gridTime g i') m ∧
          ‖X (i' + 1) - X i'‖ + |gridTime g (i' + 1) - gridTime g i'| ≤
            (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ)) →
        RootState (d i) → (∀ x, (d i).y x ≤ 3 / 2) →
        ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
            (gridTime g ka)
          (gridTime g i) L₁ ∧
        (gridTime g ka + 19 / 8 ≤ gridTime g i →
          ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
              (gridTime g ka)
            (gridTime g i) (Ls / 2)) := by
  rcases lt_or_ge B₀ 31 with hB | hB31
  · refine ⟨2, one_le_two, fun 𝔪 γ 𝔟 h𝔪 _ hγ𝔪 _ _ l _ hlow hl => ?_⟩
    exact absurd (cp_B₀ (by linarith) hγ𝔪 hlow hl) (not_le.2 hB)
  obtain ⟨M1, hM1, hnode⟩ := conjActiveProb_node c₀ C₀ Ab B₀ τ b δ hc₀ hC₀ hAb hB31 hτ hb hb1 hδ
  obtain ⟨Vn, -, hnext⟩ := conjActiveProb_next
  refine ⟨max M1 Vn, hM1.trans (le_max_left _ _), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 hγ hγ𝔪 h𝔟 h𝔪𝔟 l _ hlow hl m hY hYC hre H0 E C ζm L₀ Hs L₁ Ls n Nw g X ν ka kb Fam
      hH hC hζm hFam
    hHs hLs hL hL2 hab hmesh hs60 hlen hNw htest d hcap0
  have h1 : M1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := hM1.trans h1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hdm : ∀ i, (d i).m = 𝔪 / m.im := fun i => ca_baseData_m _ _ _ _ _ _ _
  have hdβ : ∀ i, (d i).β = m.im ^ 2 * remVar γ (gridTime g i) := fun i => by
    simp only [d, baseData]
  have hY0 : 0 < m.im := hc₀.trans_le hY
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  set V := 𝔪 ^ (2 * B₀ + 62) with hV
  have hVm : 𝔪 ≤ V := by
    have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 : ℝ) ≤ 2 * B₀ + 62 by linarith)
    rwa [Real.rpow_one] at this
  have hlV : (l : ℝ) ^ 2 ≤ V := by
    have h2 : (𝔪 ^ (B₀ + 1)) ^ 2 = 𝔪 ^ (2 * B₀ + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      push_cast
      ring_nf
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans ?_
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have hβV : ∀ i ≤ kb, (remVar γ (gridTime g i))⁻¹ ≤ V := fun i hi => by
    have h2 := cp_rem h𝔪1 hγ hlow hl ((hmono hi).trans hs60)
    refine (inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _) h2).trans ?_
    rw [← Real.rpow_neg h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have hLsL : Ls ≤ L₁ := by
    have h2 : 1 ≤ Real.exp (2 * Hs) := Real.one_le_exp (by positivity)
    rw [← hL]
    nlinarith
  have hLs0 : 0 ≤ Ls := by linarith
  -- one window
  have hwin : ∀ e < Nw, ∀ i, conjActiveProb_start g ka kb e ≤ i → i ≤ kb →
      gridTime g i - gridTime g (conjActiveProb_start g ka kb e) ≤ 2 →
      (∀ i', ka ≤ i' → i' < i →
        ConjActiveProb_Hyp (d i') 𝔪 𝔟 C ζm b δ τ (gridTime g ka) (gridTime g i') m ∧
        ‖X (i' + 1) - X i'‖ + |gridTime g (i' + 1) - gridTime g i'| ≤ V ^ (-37 : ℝ)) →
      RootState (d i) → (∀ x, (d i).y x ≤ 3 / 2) →
      ConjActiveProb_Cap (d (conjActiveProb_start g ka kb e)) Fam 𝔟 ζm
        (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b (gridTime g ka)
        (gridTime g (conjActiveProb_start g ka kb e)) Ls →
      ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
          (gridTime g ka)
        (gridTime g i) L₁ ∧
      (gridTime g (conjActiveProb_start g ka kb e) + 1 ≤ gridTime g i →
        ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
            (gridTime g ka)
          (gridTime g i) (Ls / 2)) := by
    intro e he i hqi hib hs2 hhyp hroot hy hcap
    have hq1 := (conjActiveProb_start_spec g hab e).1
    have ht := htest e he
    set q := conjActiveProb_start g ka kb e with hq
    rcases hqi.eq_or_lt with h2 | h2
    · rw [← h2]
      exact ⟨fun F hF σ hσ => cp_op_mono hLsL hLs0 (hcap F hF σ hσ), fun h => by linarith⟩
    have hgate : ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ i', q ≤ i' → i' < i → _ :=
      fun F hF σ hσ i' h3 h4 => hnode 𝔪 γ 𝔟 h1 hγ hγ𝔪 h𝔟 h𝔪𝔟 l hlow hl m hY hYC hre H0 E C ζm
          (gridTime g ka)
        (gridTime g q) (gridTime g i') σ (X i') (ν i') F hH hC hζm (hFam F hF) hσ (hmono h3)
        (by linarith [hmono h4.le]) ((hmono (h4.le.trans hib)).trans hs60)
        (hhyp i' (hq1.trans h3) h4).1
    have hs0 : 0 < remVar γ (gridTime g q) := mul_pos hγ (Real.exp_pos _)
    set r0 : Site l → ℝ := fun _ => Real.sqrt (m.im * remVar γ (gridTime g q)) with hr0
    have hr0p : ∀ x, 0 < r0 x := fun _ => Real.sqrt_pos.2 (by positivity)
    have hRR : ∀ x, (Real.sqrt m.im * r0 x) ^ 2 = m.im ^ 2 * remVar γ (gridTime g q) :=
      fun _ => by
        rw [mul_pow, Real.sq_sqrt hY0.le, Real.sq_sqrt (by positivity)]
        ring
    have key : ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → _ := fun F hF σ hσ => by
      have hq0 := hgate F hF σ hσ q le_rfl h2
      have hlast := hgate F hF σ hσ (i - 1) (by omega) (by omega)
      have hstep := (hhyp (i - 1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at hstep
      -- the start
      have hMq : OpNormLe (conjActiveDil_M (stateData' H0 E γ (X q, gridTime g q))
          (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b
              (gridTime g ka)
            (gridTime g q) σ F) r0) (2 * Ls) := by
        rw [← conjActiveDil_scale_M _ hY0, ← cp_M_G hq0.2.1]
        have hhq := (hhyp q hq1 h2).1
        obtain ⟨d₀, cr, s'', A, B, CP, Δ, hΔ, hO⟩ := hhq.ord
        refine cp_M_of_T (d q) hhq.root (fun x => mul_pos (Real.sqrt_pos.2 hY0) (hr0p x)) two_pos.le
          (fun x => ?_) (hcap F hF σ hσ)
        have h3 := (cp_field hY0 hΔ hO.1 x).1
        have h4 : 0 < m.im ^ 2 * remVar γ (gridTime g q) := by positivity
        rw [hRR x]
        rw [hdβ q]
        have h5 := mul_le_mul_of_nonneg_left h3 h4.le
        linarith
      have hMi := ht F hF σ hσ hMq i h2.le hib hs2 fun i' h3 h4 => (hgate F hF σ hσ i' h3 h4).2.2
      -- the state at the node
      obtain ⟨hLm, hLβ, hLG, hLν⟩ := ca_baseData_lib H0 (E := E) (𝔪 := 𝔪) (γ := γ) hγ hY0
        (X i, gridTime g i) (ν i)
      have hrootL : RootState (Anderson2D.Stage.baseData H0 E γ m.im (X i, gridTime g i) (ν i)) :=
        cp_rootState_mass hroot hLm hLβ hLG hLν
      obtain ⟨-, -, hbase⟩ := hnext l H0 E γ m.im V (X (i - 1), gridTime g (i - 1))
        (X i, gridTime g i) (ν i) hH hγ hγ1 hY0 (((le_max_right _ _).trans h𝔪).trans hVm) hlV
        (stb_time_nonneg g _) (stb_time_nonneg g _) (hβV _ (by omega)) hlast.2.2.dom
            hlast.2.2.gate.gap
        hlast.2.2.cap hstep hrootL
      have hGi : (d i).G = (Anderson2D.Stage.baseData H0 E γ m.im (X i, gridTime g i) (ν i)).G :=
        hLG.symm
      rw [← conjActiveDil_scale_M _ hY0, ← hbase, ← cp_M_G hGi] at hMi
      have hc2 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
      have hMr : OpNormLe (conjActiveDil_M (d i) (conjActiveCol_phi (d q)
          (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) (zetaRamp ζm (gridTime g ka)
              (gridTime g q)) b
          (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g q)) σ F)
          (fun x => Real.sqrt (2 / 5) * (Real.sqrt m.im * r0 x)))
          (4 * Ls * Real.exp (Hs * (gridTime g i - gridTime g q))) := by
        rw [cp_M_smul, hc2]
        intro v
        have h3 := hMi v
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
          ← Finset.mul_sum]
        have e1 : ‖(((2 / 5 : ℝ)) : ℂ)‖ = 2 / 5 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        rw [e1]
        refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (le_of_eq ?_)
        ring
      have hrat : remVar γ (gridTime g i) ≤ remVar γ (gridTime g q) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hmono h2.le))) hγ.le
      exact conjActiveStart_window (d q) (d i) hroot
        (div_pos (by rw [hdβ q]; positivity)
          (by rw [hdm q]; exact div_pos h𝔪0 hY0)) (hFam F hF) hζm h𝔟 hb
        (hmono h2.le) (by linarith) (conjActiveCol_h (hdm q) (hdm i) (hdβ q) (hdβ i))
        (fun x => mul_pos (Real.sqrt_pos.2 (by norm_num)) (mul_pos (Real.sqrt_pos.2 hY0) (hr0p x)))
        (show (1 : ℝ) ≤ 4 by norm_num) hHs (fun x => by
          rw [mul_pow, hc2, hRR x]
          have h3 : 0 < m.im ^ 2 * remVar γ (gridTime g q) := by positivity
          have h4 : (d i).β ≤ m.im ^ 2 * remVar γ (gridTime g q) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
          have h5 : (d i).β * (d i).y x ≤ (d i).β * (3 / 2) :=
            mul_le_mul_of_nonneg_left (hy x) hroot.1.le
          linarith) hLs (by rw [← hL]; ring) hL2 hMr
    exact ⟨fun F hF σ hσ => (key F hF σ hσ).2.1, fun h F hF σ hσ => (key F hF σ hσ).2.2 h⟩
  -- the starts with cap `L_s`
  intro i hai hib hhyp hroot hy
  have hstate : ∀ i', ka ≤ i' → i' ≤ i → RootState (d i') ∧ ∀ x, (d i').y x ≤ 3 / 2 := by
    intro i' h2 h3
    rcases h3.eq_or_lt with rfl | h3
    · exact ⟨hroot, hy⟩
    · obtain ⟨h4, ⟨d₀, cr, s'', A, B, CP, Δ, hΔ, hO⟩, -⟩ := (hhyp i' h2 h3).1
      exact ⟨h4, fun x => (cp_field hY0 hΔ hO.1 x).2⟩
  have hti : gridTime g i - gridTime g ka ≤ 2 * L₀ := by linarith [hmono hib]
  have hstart0 : conjActiveProb_start g ka kb 0 = ka :=
    le_antisymm ((conjActiveProb_start_spec g hab 0).2.2.1 ka le_rfl (by simp))
      (conjActiveProb_start_spec g hab 0).1
  have heN : ∀ e : ℕ, gridTime g ka + 5 / 8 * e ≤ gridTime g i → e < Nw := fun e he => by
    have : (e : ℝ) < Nw := by linarith
    exact_mod_cast this
  have hgood : ∀ e : ℕ, e ≠ 1 → gridTime g ka + 5 / 8 * e ≤ gridTime g i →
      gridTime g ka + 5 / 8 * e ≤ gridTime g (conjActiveProb_start g ka kb e) →
      ConjActiveProb_Cap (d (conjActiveProb_start g ka kb e)) Fam 𝔟 ζm
        (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b (gridTime g ka)
        (gridTime g (conjActiveProb_start g ka kb e)) Ls := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
    intro he1 hei hes
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · rw [hstart0]
      exact hcap0
    obtain ⟨e', he'1, he'e, hd1, hd2⟩ : ∃ e' : ℕ, e' ≠ 1 ∧ e' < e ∧ (e : ℝ) - e' ≤ 3 ∧
        2 ≤ (e : ℝ) - e' := by
      by_cases h3 : e = 3
      · exact ⟨0, by omega, by omega, by rw [h3]; norm_num, by rw [h3]; norm_num⟩
      · refine ⟨e - 2, by omega, by omega, ?_, ?_⟩ <;>
          rw [Nat.cast_sub (by omega)] <;> push_cast <;> linarith
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := conjActiveProb_start_spec g hab e'
    obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := conjActiveProb_start_spec g hab e
    set q := conjActiveProb_start g ka kb e with hq
    have hpq : conjActiveProb_start g ka kb e' ≤ q := hp3 q hq1 (by linarith)
    have hqi : q ≤ i := hq3 i hai hei
    have hpt : gridTime g ka + 5 / 8 * e' ≤ gridTime g (conjActiveProb_start g ka kb e') := by
      rcases hp2.eq_or_lt with h3 | h3
      · have h4 : q = kb := le_antisymm hq2 (h3 ▸ hpq)
        rw [h3, ← h4]
        linarith
      · exact hp4 h3
    have hc := ih e' he'e he'1 (by linarith) hpt
    obtain ⟨hr1, hr2⟩ := hstate q hq1 hqi
    have hw := (hwin e' (heN e' (by linarith)) q hpq hq2 (by linarith)
      (fun i' h3 h4 => hhyp i' h3 (by omega)) hr1 hr2 hc).2 (by linarith)
    exact fun F hF σ hσ => cp_op_mono (by linarith) (by linarith) (hw F hF σ hσ)
  -- the choice of the window of a node
  have hpick : ∀ e : ℕ, e ≠ 1 → gridTime g ka + 5 / 8 * e ≤ gridTime g i →
      conjActiveProb_start g ka kb e ≤ i ∧
      gridTime g ka + 5 / 8 * e ≤ gridTime g (conjActiveProb_start g ka kb e) ∧
      gridTime g (conjActiveProb_start g ka kb e) ≤ gridTime g ka + 5 / 8 * e + 1 / 8 ∧
      ConjActiveProb_Cap (d (conjActiveProb_start g ka kb e)) Fam 𝔟 ζm
        (conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ) b (gridTime g ka)
        (gridTime g (conjActiveProb_start g ka kb e)) Ls := by
    intro e he1 hei
    obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := conjActiveProb_start_spec g hab e
    have h3 := hq3 i hai hei
    have h4 : gridTime g ka + 5 / 8 * e ≤ gridTime g (conjActiveProb_start g ka kb e) := by
      rcases hq2.eq_or_lt with h4 | h4
      · have h5 : i = kb := le_antisymm hib (h4 ▸ h3)
        rw [h4, ← h5]
        exact hei
      · exact hq4 h4
    exact ⟨h3, h4, by linarith, hgood e he1 hei h4⟩
  constructor
  · by_cases h2 : gridTime g i - gridTime g ka ≤ 2
    · have h3 := hpick 0 (by omega) (by simpa using hmono hai)
      have h4 := hwin 0 (heN 0 (by simpa using hmono hai)) i h3.1 hib (by rw [hstart0]; exact h2)
        hhyp hroot hy h3.2.2.2
      exact h4.1
    · set t := gridTime g i - gridTime g ka with ht
      have h3 := Nat.floor_le (show 0 ≤ (t - 1 / 8) * (8 / 5) by linarith)
      have h4 := Nat.lt_floor_add_one ((t - 1 / 8) * (8 / 5))
      set e := ⌊(t - 1 / 8) * (8 / 5)⌋₊ with he
      have h5 : e ≠ 1 := fun h => by
        rw [h] at h4
        norm_num at h4
        linarith
      have h6 := hpick e h5 (by linarith)
      exact (hwin e (heN e (by linarith)) i h6.1 hib (by linarith) hhyp hroot hy h6.2.2.2).1
  · intro h2
    set t := gridTime g i - gridTime g ka with ht
    have h3 := Nat.floor_le (show 0 ≤ (t - 9 / 8) * (8 / 5) by linarith)
    have h4 := Nat.lt_floor_add_one ((t - 9 / 8) * (8 / 5))
    set e := ⌊(t - 9 / 8) * (8 / 5)⌋₊ with he
    have h5 : e ≠ 1 := fun h => by
      rw [h] at h4
      norm_num at h4
      linarith
    have h6 := hpick e h5 (by linarith)
    exact (hwin e (heN e (by linarith)) i h6.1 hib (by linarith) hhyp hroot hy h6.2.2.2).2
      (by linarith)
/-- A point of the tests of stage `j` satisfies the window statements for the base matrix and the
path of the process (§18.2 [inw:12.2]), as in the hypothesis of `conjActiveProb_path`. -/
private theorem conjActiveProb_test_win {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {E 𝔪 γ 𝔟 B₀ ζm a b C L Hs : ℝ} {Nw : ℕ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ}
    {Fam : Finset (Site l → ℝ)} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (h : ω ∈ conjActiveProb_test E 𝔪 γ 𝔟 B₀ ζm a b C L Hs Nw m g k Fam ℰ j) :
    ∀ e < Nw, ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let q := conjActiveProb_start g (k j) (k (j + 1)) e
      ConjActiveProb_Win (stageBaseE m.im ℰ ω (j + 1)) E γ g
        (fun i => gridX g γ i ω) q (k (j + 1))
        (conjActiveProb_phi 𝔪 γ 𝔟 m.im ζm a b (gridTime g (k j)) (gridTime g q) σ F)
        (fun _ => Real.sqrt (m.im * remVar γ (gridTime g q)))
        (fun _ => m.im ^ 2 * remVar γ (gridTime g q)) 40 (𝔟 ^ (-(dExp / 1000)))
        (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62)) L Hs :=
  h

end

/-! ### One step of the grid -/

section

variable {l : ℕ} [NeZero l]

/-- `𝔟^{−s} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem ca_small (Ab s ε : ℝ) (hAb : 0 < Ab) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-s) ≤ ε := by
  filter_upwards [eventually_ge_atTop ((ε⁻¹ ^ (1 / s)) ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h0 : 0 ≤ ε⁻¹ ^ (1 / s) := Real.rpow_nonneg (inv_nonneg.2 hε.le) _
  have h1 : ε⁻¹ ^ (1 / s) ≤ 𝔟 := (Real.rpow_le_rpow_iff h0 h𝔟.le hAb).1 (h𝔪.trans h𝔪𝔟)
  have h2 := Real.rpow_le_rpow h0 h1 hs.le
  rw [← Real.rpow_mul (inv_nonneg.2 hε.le), one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le]
  exact (inv_anti₀ (inv_pos.2 hε) h2).trans_eq (inv_inv ε)

/-- Two consecutive states of one stage are close (§18.2 [inw:12.2]): if the potential, the
    variance and the
field change by a small fraction `ε`, the states are `η`-close. -/
private theorem ca_near {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 γ Y ε η Nν : ℝ}
    {p q : (Site l → ℝ) × ℝ} {ν ν' : Site l → ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < Y)
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (hr' : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) ν')
    (hε : 0 ≤ ε) (hη : η ≤ 1) (h1 : ε * (2 + Nν) ≤ η / 2) (h2 : 10 * ε ≤ η)
    (hy : ∀ x, 1 / 2 ≤ (baseData H0 E 𝔪 γ Y p ν).y x)
    (hβ : remVar γ q.2 ≤ remVar γ p.2) (hβ' : (1 - ε) * remVar γ p.2 ≤ remVar γ q.2)
    (hν : ∀ x, ‖ν' x - ν x‖ ≤ ε * Y) (hνN : ∀ x, ‖ν x‖ ≤ Nν * Y)
    (hZ : ∀ x, |q.1 x - p.1 x| ≤ ε * (Y * remVar γ p.2)) :
    ConjActiveCol_Near (baseData H0 E 𝔪 γ Y p ν) (baseData H0 E 𝔪 γ Y q ν') η := by
  set β := remVar γ p.2 with hβd
  set β' := remVar γ q.2 with hβd'
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hβ0' : 0 < β' := mul_pos hγ (Real.exp_pos _)
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hinv : ∀ P : Matrix (Site l) (Site l) ℂ, IsUnit P.det →
      (((Y⁻¹ : ℝ) : ℂ) • P⁻¹)⁻¹ = (Y : ℂ) • P := fun P hP => by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hP]
    push_cast
    rw [inv_mul_cancel₀ hYc, one_smul]
  refine ⟨by rw [ca_baseData_m, ca_baseData_m], fun x => (Y : ℂ) * (((q.1 x - p.1 x : ℝ) : ℂ) -
      ((β' : ℂ) * ν' x - (β : ℂ) * ν x)),
    ?_, fun x => ?_⟩
  · rw [ca_baseData_Gdef, ca_baseData_Gdef, ← hβd, ← hβd', hinv _ hr.1, hinv _ hr'.1]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [fieldPencil, respHam', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      ring
    · simp [fieldPencil, respHam', diagonal_apply_ne _ hab]
  -- the field
  have hyx := hy x
  have ey : (baseData H0 E 𝔪 γ Y p ν).y x = (ν x).im / Y := Complex.div_ofReal_im _ _
  have ey' : (baseData H0 E 𝔪 γ Y q ν').y x = (ν' x).im / Y := Complex.div_ofReal_im _ _
  set y := (baseData H0 E 𝔪 γ Y p ν).y x with hyd
  set y' := (baseData H0 E 𝔪 γ Y q ν').y x with hyd'
  have hyy : |y' - y| ≤ ε := by
    rw [ey, ey', ← sub_div, abs_div, abs_of_pos hY, div_le_iff₀ hY, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hν x)
  obtain ⟨hyy1, hyy2⟩ := abs_le.1 hyy
  have hε1 : ε ≤ 1 / 10 := by linarith
  have hy1 : (1 - 2 * ε) * y ≤ y' := by nlinarith
  have hy2 : y' ≤ (1 + 2 * ε) * y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hy0' : 0 < y' := lt_of_lt_of_le (mul_pos (by linarith) hy0) hy1
  have eβ : (baseData H0 E 𝔪 γ Y p ν).β = Y ^ 2 * β := rfl
  have eβ' : (baseData H0 E 𝔪 γ Y q ν').β = Y ^ 2 * β' := rfl
  rw [eβ, eβ']
  have hY2 : 0 < Y ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h3 : ‖(β' : ℂ) * ν' x - (β : ℂ) * ν x‖ ≤ β * (ε * Y) + ε * β * (Nν * Y) := by
      have e : (β' : ℂ) * ν' x - (β : ℂ) * ν x =
          (β' : ℂ) * (ν' x - ν x) - ((β - β' : ℝ) : ℂ) * ν x := by
        push_cast
        ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0'.le]
        exact mul_le_mul hβ (hν x) (norm_nonneg _) hβ0.le
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul (by linarith) (hνN x) (norm_nonneg _) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
    have h4 : ‖((q.1 x - p.1 x : ℝ) : ℂ) - ((β' : ℂ) * ν' x - (β : ℂ) * ν x)‖ ≤
        ε * (Y * β) + (β * (ε * Y) + ε * β * (Nν * Y)) :=
      (norm_sub_le _ _).trans (add_le_add (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hZ x) h3)
    refine (mul_le_mul_of_nonneg_left h4 hY.le).trans ?_
    have h5 : Y * (ε * (Y * β) + (β * (ε * Y) + ε * β * (Nν * Y))) =
        Y ^ 2 * β * (ε * (2 + Nν)) := by ring
    rw [h5]
    have h6 : η / 2 ≤ η * y := by nlinarith
    calc Y ^ 2 * β * (ε * (2 + Nν)) ≤ Y ^ 2 * β * (η * y) :=
          mul_le_mul_of_nonneg_left (h1.trans h6) (by positivity)
      _ = _ := by ring
  · rw [← Real.sqrt_div (by positivity)]
    set t := Y ^ 2 * β' * y' / (Y ^ 2 * β * y) with ht
    have hD : 0 < Y ^ 2 * β * y := by positivity
    have h3 : (1 - ε) * (1 - 2 * ε) ≤ t := by
      rw [ht, le_div_iff₀ hD]
      calc (1 - ε) * (1 - 2 * ε) * (Y ^ 2 * β * y)
          = Y ^ 2 * (((1 - ε) * β) * ((1 - 2 * ε) * y)) := by ring
        _ ≤ Y ^ 2 * (β' * y') := mul_le_mul_of_nonneg_left (mul_le_mul hβ' hy1
            (mul_nonneg (by linarith) hy0.le) hβ0'.le) hY2.le
        _ = _ := by ring
    have h4 : t ≤ 1 + 2 * ε := by
      rw [ht, div_le_iff₀ hD]
      calc Y ^ 2 * β' * y' = Y ^ 2 * (β' * y') := by ring
        _ ≤ Y ^ 2 * (β * ((1 + 2 * ε) * y)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hβ hy2 hy0'.le hβ0.le) hY2.le
        _ = _ := by ring
    have ht0 : 0 ≤ t := by positivity
    have h5 : |Real.sqrt t - 1| ≤ |t - 1| := by
      have e : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by
        linear_combination -(Real.mul_self_sqrt ht0)
      rw [e, abs_mul]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.sqrt_nonneg t]
    refine h5.trans (abs_le.2 ⟨?_, by linarith⟩)
    nlinarith
  · rw [RespData.mass, RespData.mass, RespData.h, RespData.h, ca_baseData_m, ca_baseData_m, eβ,
      eβ', ← hyd, ← hyd']
    have h3 : ((1 - 2 * ε) * y) ^ 2 ≤ y' ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hy0.le) hy1 2
    have h4 : (1 - ε) * β * ((1 - 2 * ε) * y) ^ 2 ≤ β' * y' ^ 2 :=
      mul_le_mul hβ' h3 (sq_nonneg _) hβ0'.le
    have h5 : 1 ≤ (1 + η) * ((1 - ε) * (1 - 2 * ε) ^ 2) := by
      have h6 : 1 - 5 * ε ≤ (1 - ε) * (1 - 2 * ε) ^ 2 := by
        have : (1 - ε) * (1 - 2 * ε) ^ 2 - (1 - 5 * ε) = 4 * ε ^ 2 * (2 - ε) := by ring
        have h7 : 0 ≤ 4 * ε ^ 2 * (2 - ε) := mul_nonneg (by positivity) (by linarith)
        linarith
      have hη0 : 0 ≤ η := by linarith
      calc (1 : ℝ) ≤ (1 + η) * (1 - η / 2) := by nlinarith
        _ ≤ (1 + η) * (1 - 5 * ε) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by linarith)
    have h7 : β * y ^ 2 ≤ (1 + η) * (β' * y' ^ 2) := by
      have hη0 : 0 ≤ η := by linarith
      calc β * y ^ 2 ≤ (1 + η) * ((1 - ε) * (1 - 2 * ε) ^ 2) * (β * y ^ 2) :=
            le_mul_of_one_le_left (by positivity) h5
        _ = (1 + η) * ((1 - ε) * β * ((1 - 2 * ε) * y) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
    calc Y ^ 2 * β / (𝔪 / Y) * y ^ 2 = Y ^ 2 / (𝔪 / Y) * (β * y ^ 2) := by ring
      _ ≤ Y ^ 2 / (𝔪 / Y) * ((1 + η) * (β' * y' ^ 2)) :=
          mul_le_mul_of_nonneg_left h7 (div_nonneg hY2.le (div_pos h𝔪 hY).le)
      _ = _ := by ring

/-- The conjugated matrix does not change when a constant is added to the exponent. -/
private theorem ca_T_shift (d : RespData l) (φ : Site l → ℝ) (c : ℝ) :
    conjActiveCol_T d (fun x => φ x - c) = conjActiveCol_T d φ := by
  ext a b
  simp only [conjActiveCol_T, mul_diagonal, diagonal_mul]
  have e : ∀ u : ℂ, ((Real.exp (φ a - c) : ℝ) : ℂ) * u * ((Real.exp (-(φ b - c)) : ℝ) : ℂ) =
      ((Real.exp (φ a - c) * Real.exp (-(φ b - c)) : ℝ) : ℂ) * u := fun u => by
    push_cast
    ring
  have e' : ∀ u : ℂ, ((Real.exp (φ a) : ℝ) : ℂ) * u * ((Real.exp (-φ b) : ℝ) : ℂ) =
      ((Real.exp (φ a) * Real.exp (-φ b) : ℝ) : ℂ) * u := fun u => by
    push_cast
    ring
  rw [e, e', ← Real.exp_add, ← Real.exp_add]
  congr 3
  ring

private theorem ca_cyc_le {L : ℕ} [NeZero L] (a b : ZMod L) : cyclicDist a b ≤ L := by
  unfold cyclicDist
  exact (min_le_left _ _).trans (ZMod.val_lt _).le

private theorem ca_dist_le (x z : Site l) : (torusDist x z : ℝ) ≤ l := by
  exact_mod_cast max_le (ca_cyc_le _ _) (ca_cyc_le _ _)

/-- The exponent moves little over a short step, up to a constant (§18.2 [inw:12.2]): with
`h_s = h_ie^{−(s−i)}`, the exponents at `i` and at `s` differ by a constant and at most
`(s − i)e a(1 + l√h_i)`. -/
private theorem ca_phi (di ds : RespData l) {ζm 𝔟 s₀ s₁ i s a b σ : ℝ} {F : Site l → ℝ}
    (hF : LipOne F) (hhi : 0 < di.h) (hζm : 0 < ζm) (h𝔟 : 0 < 𝔟) (hb : 0 < b) (hb1 : b ≤ 1)
    (ha : 0 ≤ a) (hσ : σ = 1 ∨ σ = -1) (his : i ≤ s) (hh : ds.h = di.h * Real.exp (-(s - i))) :
    ∃ c : ℝ, ∀ x, |conjActiveCol_phi ds a (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s) σ F x - c -
        conjActiveCol_phi di a (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F x| ≤
      (s - i) * (Real.exp 1 * a * (1 + l * Real.sqrt di.h)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := conjActiveCol_ramp (s₀ := s₀) (s₁ := s₁) hζm h𝔟 his
  have hζ1 : zetaRamp ζm s₁ i ≤ 1 := min_le_left _ _
  set ζi := zetaRamp ζm s₁ i
  set ζs := zetaRamp ζm s₁ s
  set Ri := capLen 𝔟 s₀ i
  set Rs := capLen 𝔟 s₀ s
  have hζs : 0 < ζs := h1.trans_le h2
  have hRs : 0 < Rs := by linarith
  have hRi : 0 < Ri := by linarith
  have hq := Real.sqrt_pos.2 hhi
  have hqs : Real.sqrt ds.h = Real.sqrt di.h * Real.exp (-((s - i) / 2)) := by
    rw [hh, Real.sqrt_mul hhi.le, ← Real.exp_half]
    congr 2
    ring
  set u : ℝ := ζs / ζi * (Ri / Rs) * Real.exp (-((s - i) / 2)) with hu
  have hu0 : 0 < u := by positivity
  have hsi : 0 ≤ s - i := sub_nonneg.2 his
  have hu1 : u ≤ 1 := by
    have h8 : ζs / ζi ≤ Real.exp ((s - i) / 16) := (div_le_iff₀ h1).2 h3
    have h9 : Ri / Rs ≤ Real.exp ((s - i) / 4) := (div_le_iff₀ hRs).2 h6
    calc u ≤ Real.exp ((s - i) / 16) * Real.exp ((s - i) / 4) * Real.exp (-((s - i) / 2)) := by
          rw [hu]; gcongr
      _ = Real.exp (-(3 * (s - i) / 16)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hu2 : 1 - (s - i) ≤ u := by
    have h8 : 1 ≤ ζs / ζi := (one_le_div h1).2 h2
    have h9 : 1 ≤ Ri / Rs := (one_le_div hRs).2 h5
    have h10 := Real.add_one_le_exp (-((s - i) / 2))
    have h11 : Real.exp (-((s - i) / 2)) ≤ u :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le h8 h9)
    linarith
  have hub1 : u ^ b ≤ 1 := Real.rpow_le_one hu0.le hu1 hb.le
  have hub2 : 1 - (s - i) ≤ u ^ b := by
    have h7 := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hb1
    rw [Real.rpow_one] at h7
    linarith
  have hphi : ∀ x, conjActiveCol_phi ds a ζs b Rs σ F x =
      u ^ b * conjActiveCol_phi di a ζi b Ri σ F x := fun x => by
    have hFx := hF.1 x
    unfold conjActiveCol_phi
    have e1 : ∀ {ζ R q : ℝ}, 0 < ζ → 0 < R → 0 ≤ q →
        ζ ^ b * (F x * q / R) ^ b = (ζ * (F x * q / R)) ^ b := fun hζ hR hq =>
      (Real.mul_rpow hζ.le (by positivity)).symm
    calc σ * (a * ζs ^ b) * (F x * Real.sqrt ds.h / Rs) ^ b
        = σ * a * (ζs ^ b * (F x * Real.sqrt ds.h / Rs) ^ b) := by ring
      _ = σ * a * (u * (ζi * (F x * Real.sqrt di.h / Ri))) ^ b := by
          rw [e1 hζs hRs (Real.sqrt_nonneg _), hqs]
          congr 2
          rw [hu]
          field_simp
      _ = u ^ b * (σ * (a * ζi ^ b) * (F x * Real.sqrt di.h / Ri) ^ b) := by
          rw [Real.mul_rpow hu0.le (by positivity), ← e1 h1 hRi hq.le]
          ring
  refine ⟨(u ^ b - 1) * conjActiveCol_phi di a ζi b Ri σ F 0, fun x => ?_⟩
  rw [hphi x]
  have e : u ^ b * conjActiveCol_phi di a ζi b Ri σ F x -
      (u ^ b - 1) * conjActiveCol_phi di a ζi b Ri σ F 0 - conjActiveCol_phi di a ζi b Ri σ F x =
      -((1 - u ^ b) * (conjActiveCol_phi di a ζi b Ri σ F x -
        conjActiveCol_phi di a ζi b Ri σ F 0)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
  have h7 := conjActiveCol_phi_lip di di hF ha le_rfl h1 h1 hRi hRi hb hb1 hσ
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)) x 0
  have h8 : (ζi * rDist di Ri x 0) ^ b ≤ 1 + l * Real.sqrt di.h := by
    have h9 : rDist di Ri x 0 ≤ l * Real.sqrt di.h := by
      unfold rDist RespData.rho
      refine (div_le_self (by positivity) (h4.trans h5)).trans ?_
      exact mul_le_mul_of_nonneg_right (ca_dist_le x 0) hq.le
    have h10 : 0 ≤ rDist di Ri x 0 := by
      unfold rDist RespData.rho
      positivity
    have h11 : ζi * rDist di Ri x 0 ≤ l * Real.sqrt di.h :=
      (mul_le_of_le_one_left h10 hζ1).trans h9
    have h12 : 0 ≤ ζi * rDist di Ri x 0 := mul_nonneg h1.le h10
    calc (ζi * rDist di Ri x 0) ^ b ≤ (1 + l * Real.sqrt di.h) ^ b :=
          Real.rpow_le_rpow h12 (by linarith) hb.le
      _ ≤ (1 + l * Real.sqrt di.h) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hb1
      _ = _ := Real.rpow_one _
  exact mul_le_mul (by linarith) (h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
    (abs_nonneg _) hsi

/-- The unit line `ActiveConjLine` at the state after a short step (§18.2 [inw:12.2]): from the
    state facts,
the row test and the Hilbert cap at the state `d` before the step, the
closeness of the two states and the Hilbert cap `L₁` after the step. -/
private theorem ca_nextLine (Ab B₀ τ b δ : ℝ) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hτ : 0 < τ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (ζm s₀ s₁ i s η Ccol L₁ : ℝ)
      (Fam : Set (Site l → ℝ)), ConjActiveCol_State d 𝔪 𝔟 B₀ → RootState d' → 0 < ζm →
    (∀ x, ∑ z, rowWt δ (zetaRamp ζm s₁ i) b τ (rDist d (capLen 𝔟 s₀ i) x z) ^ 2 * d.P x z ≤ 1) →
    (∀ F ∈ Fam, LipOne F) → i ≤ s → d'.h = d.h * Real.exp (-(s - i)) →
    0 ≤ η → η ≤ 1 / 100 → 1 ≤ L₁ → L₁ * η ≤ 1 / 10 → 2 ≤ Ccol → ConjActiveCol_Near d d' η →
    (s - i) * (Real.exp 1 * (1 / 2) * (1 + l * Real.sqrt d.h)) ≤ η →
    (∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpNormLe (conjActiveCol_T d
      (conjActiveCol_phi d (conjActiveCol_aac Ab B₀ τ b δ) (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i)
        σ F)) L₁) →
    (∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpNormLe (conjActiveCol_T d'
      (conjActiveCol_phi d' (conjActiveCol_aac Ab B₀ τ b δ) (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s)
        σ F)) L₁) →
    ActiveConjLine d' Fam 𝔟 (conjActiveCol_aac Ab B₀ τ b δ) (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s)
      Ccol L₁ := by
  obtain ⟨𝔪₀, -, h⟩ := conjActiveCol_weight Ab B₀ τ b δ hAb hB₀ hτ hb hb1 hδ
  obtain ⟨ha0, ha2⟩ := conjActiveCol_aac_pos (b := b) hAb hB₀ hτ hδ
  filter_upwards [eventually_ge_atTop 𝔪₀, ca_small Ab (49 * dExp / 50000) (1 / 2) (by linarith)
    (by norm_num [dExp]) (by norm_num)] with 𝔪 h𝔪 hsm
  intro 𝔟 h𝔟 h𝔪𝔟 l _ d d' ζm s₀ s₁ i s η Ccol L₁ Fam hS hd' hζm hrow hFam his hh hη hη1 hL hLη hC
    hN hst hop hop'
  set a := conjActiveCol_aac Ab B₀ τ b δ with ha
  have hd := hS.1
  have hh0 : 0 < d.h := div_pos hd.1 hd.2.1
  obtain ⟨hζ, -, -, hR, -⟩ := conjActiveCol_ramp (s₀ := s₀) (s₁ := s₁) hζm h𝔟 (le_refl i)
  have h𝔟2 : 2 ≤ 𝔟 ^ (49 * dExp / 50000) := by
    have h1 := hsm 𝔟 h𝔟 h𝔪𝔟
    rw [Real.rpow_neg h𝔟.le, inv_le_comm₀ (Real.rpow_pos_of_pos h𝔟 _) (by norm_num)] at h1
    linarith
  refine conjActiveCol_line d' hd' Fam h𝔟 h𝔟2 ha0 hC hL (fun a' ha' haa F hF σ hσ => ?_) hop'
  have hr0 : 0 ≤ a' / a := div_nonneg ha' ha0.le
  have hr1 : a' / a ≤ 1 := (div_le_one ha0).2 haa
  have hopa : OpNormLe (conjActiveCol_T d
      (conjActiveCol_phi d a' (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F)) L₁ := by
    have h5 := conjActiveStart_frac d hd hr0 hr1 (by linarith) (hop F hF σ hσ)
    rw [conjActiveCol_phi_rate d ha0]
    have h6 : L₁ ^ (a' / a) ≤ L₁ := by
      calc L₁ ^ (a' / a) ≤ L₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hr1
        _ = L₁ := Real.rpow_one _
    intro v
    refine (h5 v).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) h6 2
  obtain ⟨c, hc⟩ := ca_phi d d' (s₀ := s₀) (s₁ := s₁) (hFam F hF) hh0 hζm h𝔟 hb hb1 ha' hσ his hh
  have hφ : ∀ x, |conjActiveCol_phi d' a' (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s) σ F x - c -
      conjActiveCol_phi d a' (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F x| ≤ η := fun x => by
    refine (hc x).trans (le_trans ?_ hst)
    have : a' ≤ 1 / 2 := haa.trans ha2
    have hsi : 0 ≤ s - i := sub_nonneg.2 his
    gcongr
  have hB := h 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l d d _ _ _ _ hS hζ (by linarith) hζ (by linarith)
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)) hrow
    a' ha' haa F (hFam F hF) σ hσ
  have hK : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)) :=
    mul_nonneg (Real.rpow_nonneg hd.2.1.le _) (Real.rpow_nonneg h𝔟.le _)
  have hres := conjActiveCol_next d d' hd hd' hη hη1 (by linarith) hLη (by positivity) hN _ _
    hφ hopa hB
  rw [ca_T_shift] at hres
  rwa [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← hN.1] at hres

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit n Ωs in
/-- A positive root of the run found by a base step is within `ρ` of the root before the step. -/
private theorem ca_baseStep {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by
  unfold baseStep at h
  split_ifs at h with hex
  exact (Option.some.inj h) ▸ hex.exists.choose_spec

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- The powers of `𝔪` in the size of one step. -/
private theorem ca_pow {𝔪 B₀ S L h : ℝ} (h𝔪 : 4 ≤ 𝔪) (hB₀ : 0 ≤ B₀)
    (hS : S ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ)) (hL0 : 0 ≤ L) (hL : L ≤ 𝔪 ^ (B₀ + 1))
    (hh : h ≤ 𝔪 ^ 4) :
    S ≤ 𝔪 ^ (-(2 * B₀ + 70)) ∧ S ≤ 1 / 𝔪 ∧
      S * (Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h)) ≤ 1 / 𝔪 := by
  have h0 : 0 < 𝔪 := by linarith
  have h1 : 1 ≤ 𝔪 := by linarith
  have hinv : 1 / 𝔪 = 𝔪 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hS2 : S ≤ 𝔪 ^ (-(B₀ + 70)) := by
    refine hS.trans ?_
    rw [← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine hS.trans ?_
    rw [← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  · rw [hinv]
    exact hS2.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  · have h2 : Real.sqrt h ≤ 𝔪 ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      refine hh.trans (le_of_eq ?_)
      ring
    have h3 : L * Real.sqrt h ≤ 𝔪 ^ (B₀ + 3) := by
      calc L * Real.sqrt h ≤ 𝔪 ^ (B₀ + 1) * 𝔪 ^ 2 :=
            mul_le_mul hL h2 (Real.sqrt_nonneg _) (by positivity)
        _ = 𝔪 ^ (B₀ + 3) := by
            rw [← Real.rpow_natCast 𝔪 2, ← Real.rpow_add h0]
            congr 1
            push_cast
            ring
    have h4 : 1 ≤ 𝔪 ^ (B₀ + 3) := Real.one_le_rpow h1 (by linarith)
    have h5 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h6 : Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h) ≤ 4 * 𝔪 ^ (B₀ + 3) := by
      calc Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h) ≤ 4 * (1 / 2) * (2 * 𝔪 ^ (B₀ + 3)) := by
            gcongr
            linarith
        _ = _ := by ring
    calc S * (Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h))
        ≤ 𝔪 ^ (-(B₀ + 70)) * (4 * 𝔪 ^ (B₀ + 3)) := by gcongr
      _ ≤ 𝔪 ^ (-(B₀ + 70)) * (𝔪 ^ (1 : ℝ) * 𝔪 ^ (B₀ + 3)) := by
          rw [Real.rpow_one]
          gcongr
      _ = 𝔪 ^ (-(66 : ℝ)) := by
          rw [← Real.rpow_add h0, ← Real.rpow_add h0]
          congr 1
          ring
      _ ≤ 1 / 𝔪 := by
          rw [hinv]
          exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

omit [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- One step of the grid from a node `i` of stage `J` under the stop, with bounded draws (§18.2
[inw:12.2]): the states at `i` and after the step are positive solutions, the field after the step
is at most `3/2`, the step is short, and the two states and the exponents are `η`-close. -/
private theorem ca_step (c₀ C₀ Ab B₀ Cp aρ η : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
      𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), k J ≤ i → i < k (J + 1) → i < n →
      gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      let d : ℕ → RespData l := stageRunDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
      RootState (d i) ∧ RootState (d (i + 1)) ∧ (∀ x, (d (i + 1)).y x ≤ 3 / 2) ∧
        ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
          |gridTime g (i + 1) - gridTime g i| ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) ∧
        ConjActiveCol_Near (d i) (d (i + 1)) η ∧
        (gridTime g (i + 1) - gridTime g i) *
          (Real.exp 1 * (1 / 2) * (1 + l * Real.sqrt (d i).h)) ≤ η := by
  obtain ⟨_, _, _, Ag₁, -, -, -, -, hstepF⟩ :=
    passDiagPath_step c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb hB₀ hCp haρ
  obtain ⟨Ag₂, -, hsize⟩ := conjActiveProb_step B₀ hB₀
  refine ⟨max Ag₁ Ag₂, ?_⟩
  have hκ : 0 < η * min 1 c₀ := mul_pos hη (lt_min one_pos hc₀)
  have hlog : ∀ᶠ 𝔪 : ℝ in atTop, C₀ * (2 + Real.log 𝔪) ≤ 𝔪 := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * C₀) by positivity))
    filter_upwards [h1, eventually_ge_atTop (4 * C₀), eventually_ge_atTop 1] with 𝔪 h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 hC₀.le
    have h5 : C₀ * (1 / (2 * C₀) * 𝔪) = 𝔪 / 2 := by field_simp
    linarith
  have hfine : ∀ᶠ 𝔪 : ℝ in atTop,
      10 ≤ η * min 1 c₀ * 𝔪 ∧ 2 * (4 + C₀ * (2 + Real.log 𝔪) / c₀) ≤ η * min 1 c₀ * 𝔪 := by
    have h1 := Real.isLittleO_log_id_atTop.bound
      (show (0 : ℝ) < η * min 1 c₀ * c₀ / (4 * C₀) by positivity)
    filter_upwards [h1, eventually_ge_atTop ((16 + 8 * C₀ / c₀) / (η * min 1 c₀)),
      eventually_ge_atTop 1] with 𝔪 h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
    rw [div_le_iff₀ hκ] at h2
    have h4 := mul_le_mul_of_nonneg_left h1 hC₀.le
    have h5 : C₀ * (η * min 1 c₀ * c₀ / (4 * C₀) * 𝔪) = η * min 1 c₀ * 𝔪 / 4 * c₀ := by
      field_simp
    have h6 : C₀ * (2 + Real.log 𝔪) / c₀ ≤ 2 * C₀ / c₀ + η * min 1 c₀ * 𝔪 / 4 := by
      rw [div_le_iff₀ hc₀]
      have e : (2 * C₀ / c₀ + η * min 1 c₀ * 𝔪 / 4) * c₀ =
          2 * C₀ + η * min 1 c₀ * 𝔪 / 4 * c₀ := by
        field_simp
      linarith
    have h7 : 8 * C₀ / c₀ = 4 * (2 * C₀ / c₀) := by ring
    have h8 : 0 ≤ 8 * C₀ / c₀ := by positivity
    have h9 : 𝔪 * (η * min 1 c₀) = η * min 1 c₀ * 𝔪 := by ring
    exact ⟨by linarith, by linarith⟩
  filter_upwards [hstepF, passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, hlog, hfine,
    eventually_ge_atTop (4 : ℝ)] with 𝔪 hstep hnode hYm hfine h𝔪4
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hlow hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag ℰ k hk hs hΔ
    hAg hmesh ω J i hJi hiJ hin ht2 hstop hdraw d
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hl32 := cp_side h𝔪0 hγ𝔪 hlow
  obtain ⟨Nν, hNν⟩ : ∃ Nν : ℝ, Nν = C₀ * (2 + Real.log 𝔪) / c₀ + 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ Nν := by
    have := Real.log_nonneg h𝔪1
    rw [hNν]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (η / 10) (η / (2 * (2 + Nν))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by positivity) (div_pos hη (by linarith))
  have hε1 : 10 * ε ≤ η := by
    have := min_le_left (η / 10) (η / (2 * (2 + Nν)))
    linarith
  have hε2 : ε * (2 + Nν) ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (2 + Nν)) := hε ▸ min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hmm : 1 / 𝔪 ≤ ε * min 1 c₀ := by
    have h1 := hfine.1
    have h2 : 2 * (2 + Nν) ≤ η * min 1 c₀ * 𝔪 := by
      refine le_trans (le_of_eq ?_) hfine.2
      rw [hNν]
      ring
    rw [hε, min_mul_of_nonneg _ _ (lt_min one_pos hc₀).le]
    refine le_min ?_ ?_
    · rw [div_le_iff₀ h𝔪0]
      linarith
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ h𝔪0 (by linarith)]
      linarith
  have ht0 := stb_time_nonneg g i
  have hmono := stb_time_mono g (Nat.le_succ i)
  have ht1 : gridTime g i ≤ 60 * Real.log 𝔪 := hmono.trans ht2
  have hme : 1 / 𝔪 ≤ ε := hmm.trans (mul_le_of_le_one_right hε0.le (min_le_left _ _))
  have hmc : 1 / 𝔪 ≤ ε * c₀ := hmm.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hε0.le)
  have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
    exact h1.trans (le_self_pow₀ (h𝔪1.trans h1) two_ne_zero)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hl2
  obtain ⟨ν, ν', hν, hstep', hRS', -, -⟩ := hstep γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hlB m hYlo hYhi
    hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ ((le_max_left _ _).trans hAg) hmesh ω J i hJi hiJ hin ht0
    ht1 ht2 hstop hdraw
  obtain ⟨ν₀, hν₀, hP, hD⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hlB m hYlo hYhi hre n Ωs g E aρ
    CP C Δ Cp ℰ k hk hs haρ hΔ hCp ω J i hJi hiJ ht0 ht1 hstop
  obtain rfl : ν₀ = ν := Option.some.inj (hν₀.symm.trans hν)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) := ⟨_, rfl⟩
  obtain ⟨hroot', hclose⟩ := ca_baseStep hstep'
  have hroot : IsPositiveRoot (respHam' (stageBaseE m.im ℰ ω (J + 1)) (gridX g γ i ω)) E
      (remVar γ (gridTime g i)) ν₀ := by
    rw [(remVar_shift h𝔪0 hγ hγ𝔪 (gridTime g i)).2]
    exact hP.root
  have ed : d i = baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
      (gridX g γ i ω, gridTime g i) ν₀ :=
    (stageRunDataE_eq_data E 𝔪 γ 𝔟 _ m g ℰ k hk ω J i hJi hiJ).trans hD
  have ed' : d (i + 1) = baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
      (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν' := by
    obtain ⟨h1, h2⟩ := passDiagPath_next E 𝔪 γ 𝔟 _ m g ℰ k hk ω hJi hiJ hν hstep'
    rcases Nat.lt_or_ge (i + 1) (k (J + 1)) with h | h
    · exact (stageRunDataE_eq_data E 𝔪 γ 𝔟 _ m g ℰ k hk ω J (i + 1) (by omega) h).trans (h1 h)
    · have e : i + 1 = k (J + 1) := by omega
      rw [← h2 e, ← stageRunDataE_eq_pre, ← e]
  rw [← hρ] at hclose
  have hS := hsize 𝔪 γ (by linarith) hγ hγ𝔪 l hl2 n Ωs g Ag ((le_max_right _ _).trans hAg) hmesh ω
    i hdraw
  have hΔt : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 hmono
  -- the field at the node
  have hdν : ∀ x, (d i).ν x = ν₀ x / (m.im : ℂ) := fun x => by simp only [ed, baseData]
  have hνm : ∀ x, ‖ν₀ x - m‖ ≤ 1 / 4 * m.im := fun x => by
    obtain ⟨-, ⟨h1, -⟩, -⟩ := hstop
    have h2 := (h1 x).trans hΔ
    have ex : (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i).ν x =
        ν₀ x / (m.im : ℂ) := by
      rw [hD]
      simp only [baseData]
    have e3 : ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) := (sub_div _ _ _).symm
    rw [ex, e3, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h2
    exact h2
  have him : ∀ x, 3 / 4 * m.im ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 5 / 4 * m.im := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans (hνm x)
    rw [Complex.sub_im, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hρε : ρ ≤ ε * m.im := by
    have h1 : ρ ≤ ((l : ℝ) ^ 2)⁻¹ := by
      rw [hρ, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : ((l : ℝ) ^ 2)⁻¹ ≤ 1 / 𝔪 := by
      rw [one_div]
      exact inv_anti₀ h𝔪0 hl2
    exact h1.trans (h2.trans (hmc.trans (mul_le_mul_of_nonneg_left hYlo hε0.le)))
  have hεs : ε ≤ 1 / 10 := by linarith
  have hrem1 : remVar γ (gridTime g i) ≤ 1 := by
    unfold remVar
    exact (mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))).trans hγ1
  have hrem0 : 0 < remVar γ (gridTime g i) := mul_pos hγ (Real.exp_pos _)
  have hh : (d i).h ≤ 𝔪 ^ 4 := by
    have hdβ : (d i).β = m.im ^ 2 * remVar γ (gridTime g i) := by simp only [ed, baseData]
    have hdm : (d i).m = 𝔪 / m.im := by simp only [ed, baseData]
    have h2 : m.im ≤ 𝔪 := hYhi.trans hYm
    rw [RespData.h, hdβ, hdm, div_div_eq_mul_div, div_le_iff₀ h𝔪0]
    calc m.im ^ 2 * remVar γ (gridTime g i) * m.im ≤ 𝔪 ^ 2 * 1 * 𝔪 := by gcongr
      _ = 𝔪 ^ 3 := by ring
      _ ≤ 𝔪 ^ 4 * 𝔪 := by
          have h3 : 𝔪 ^ 3 ≤ 𝔪 ^ 4 := pow_le_pow_right₀ h𝔪1 (by norm_num)
          exact h3.trans (le_mul_of_one_le_right (by positivity) h𝔪1)
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
      |gridTime g (i + 1) - gridTime g i| := ⟨_, rfl⟩
  rw [← hSd] at hS
  have hS0 : 0 ≤ S := by
    rw [hSd]
    positivity
  have hS1 : gridTime g (i + 1) - gridTime g i ≤ S := by
    rw [hSd]
    exact (le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨hp1, hp2, hp3⟩ := ca_pow h𝔪4 hB₀ hS (Nat.cast_nonneg l) hlB hh
  have hrem : 𝔪 ^ (1 - 2 * B₀) ≤ remVar γ (gridTime g i) := cp_rem h𝔪1 hγ hlow hlB ht1
  refine ⟨?_, ?_, fun x => ?_, hSd ▸ hS, ?_, ?_⟩
  · rw [ed, baseData_shift h𝔪0 hγ]
    exact passDiagNode_baseRoot hP.realSym (one_div_pos.2 h𝔪0) hY _ _ hP.root
  · rw [ed']
    exact hRS'
  · have h1 := (Complex.abs_im_le_norm (ν' x - ν₀ x)).trans (hclose x)
    rw [Complex.sub_im, abs_le] at h1
    have e2 : (d (i + 1)).y x = (ν' x).im / m.im := by
      simp only [RespData.y, ed', baseData, Complex.div_ofReal_im]
    rw [e2, div_le_iff₀ hY]
    have h2 : ε * m.im ≤ 1 / 10 * m.im := mul_le_mul_of_nonneg_right hεs hY.le
    linarith [h1.2, (him x).2]
  · rw [ed, ed']
    refine ca_near (ε := ε) (Nν := Nν) h𝔪0 hγ hY hroot hroot' hε0.le hη1 hε2 hε1 (fun x => ?_) ?_
      ?_ (fun x => (hclose x).trans hρε) (fun x => ?_) fun x => ?_
    · have e2 : (baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
          (gridX g γ i ω, gridTime g i) ν₀).y x = (ν₀ x).im / m.im := by
        simp only [RespData.y, baseData, Complex.div_ofReal_im]
      rw [e2, le_div_iff₀ hY]
      linarith [(him x).1]
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hmono)) hγ.le
    · have e1 : remVar γ (gridTime g (i + 1)) =
          Real.exp (-(gridTime g (i + 1) - gridTime g i)) * remVar γ (gridTime g i) := by
        rw [remVar, remVar, mul_left_comm, ← Real.exp_add]
        ring_nf
      change (1 - ε) * remVar γ (gridTime g i) ≤ remVar γ (gridTime g (i + 1))
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ hrem0.le
      have h1 := Real.add_one_le_exp (-(gridTime g (i + 1) - gridTime g i))
      linarith [hS1.trans (hp2.trans hme)]
    · have h1 : ‖ν₀ x‖ ≤ ‖ν₀ x - m‖ + ‖m‖ := by simpa using norm_add_le (ν₀ x - m) m
      have h2 : ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
      rw [abs_of_pos hY] at h2
      have h3 : C₀ * (2 + Real.log 𝔪) ≤ C₀ * (2 + Real.log 𝔪) / c₀ * m.im := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
        have := Real.log_nonneg h𝔪1
        exact mul_le_mul_of_nonneg_left hYlo (by positivity)
      have h4 := hνm x
      rw [hNν]
      linarith
    · have h1 : |gridX g γ (i + 1) ω x - gridX g γ i ω x| ≤ S := by
        have h2 := norm_le_pi_norm (gridX g γ (i + 1) ω - gridX g γ i ω) x
        rw [Pi.sub_apply, Real.norm_eq_abs] at h2
        rw [hSd]
        exact h2.trans (le_add_of_nonneg_right (abs_nonneg _))
      refine h1.trans (hp1.trans ?_)
      have h3 : 𝔪 ^ (-(2 * B₀ + 70)) ≤ 1 / 𝔪 * 𝔪 ^ (1 - 2 * B₀) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
        exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
      calc 𝔪 ^ (-(2 * B₀ + 70)) ≤ 1 / 𝔪 * 𝔪 ^ (1 - 2 * B₀) := h3
        _ ≤ ε * m.im * remVar γ (gridTime g i) :=
            mul_le_mul (hmc.trans (mul_le_mul_of_nonneg_left hYlo hε0.le)) hrem
              (Real.rpow_nonneg h𝔪0.le _) (by positivity)
        _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_right hS1 (by positivity)).trans (hp3.trans (hme.trans ?_))
    linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stopped bundle at a node `i ≥ k₀` gives the node condition of the tests with bounded
draws: a failed root search has `ν = 0`, against the bound
`‖ν − m/Y‖ ≤ Δ < 1` of `Ordinary`. -/
private theorem ca_stop (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    {d₀ : RespData l} {cr Λ A B CP C Δ Cp : ℝ} (hΔ : Δ ≤ 1 / 4) (hd₀ : d₀ = clData E 𝔪 γ m.im
      (0, 0) (fun _ => m)) (hcr : cr = d₀.β / d₀.m) (hΛ : Λ = Real.log 𝔪)
    (hord : Ordinary (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) d₀ cr (gridTime g i) m 𝔟 Λ A B CP C Δ)
    (hP : PassiveDiagLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) Cp) :
    passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
  subst hd₀ hcr hΛ
  have hm : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im := by
    unfold stageDataE
    split_ifs <;> simp only [clData, baseData]
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => hP w (by exact_mod_cast hw) x⟩
  cases hr : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i with
  | some ν => rfl
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-- Two test families with failure exponent `D_* + 1` give their intersection with exponent
`D_*`. -/
private theorem ca_inter {𝔪 DS : ℝ} (h𝔪 : 2 ≤ 𝔪) (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] {k : ℕ → ℕ} {N : ℕ}
    {Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop}
    {T T' : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (h : StepTestsE 𝔪 (DS + 1) P k N Hyp T)
    (h' : StepTestsE 𝔪 (DS + 1) P k N Hyp T') :
    StepTestsE 𝔪 DS P k N Hyp (fun ℰ j => T ℰ j ∩ T' ℰ j) := by
  refine ⟨fun ℰ ℰ' j ω hj => and_congr (h.1 ℰ ℰ' j ω hj) (h'.1 ℰ ℰ' j ω hj), fun ℰ hℰ => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 ℰ hℰ
  obtain ⟨h1', h2'⟩ := h'.2 ℰ hℰ
  refine ⟨fun j hj => (h1 j hj).inter (h1' j hj), fun j hj S hS => ?_⟩
  have h0 : 0 < 𝔪 := by linarith
  have hr : 𝔪 ^ (-(DS + 1)) / 64 + 𝔪 ^ (-(DS + 1)) / 64 ≤ 𝔪 ^ (-DS) / 64 := by
    have e : 𝔪 ^ (-DS) = 𝔪 ^ (-(DS + 1)) * 𝔪 := by
      rw [show -DS = -(DS + 1) + 1 by ring, Real.rpow_add h0, Real.rpow_one]
    have h3 : 0 < 𝔪 ^ (-(DS + 1)) := Real.rpow_pos_of_pos h0 _
    rw [e]
    nlinarith
  have hp : 0 ≤ 𝔪 ^ (-(DS + 1)) / 64 := by positivity
  rw [Set.compl_inter, Set.inter_union_distrib_left]
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (h2 j hj S hS) (h2' j hj S hS)
    _ = ENNReal.ofReal (𝔪 ^ (-(DS + 1)) / 64 + 𝔪 ^ (-(DS + 1)) / 64) * gridMeasure P S := by
        rw [ENNReal.ofReal_add hp hp, add_mul]
    _ ≤ _ := by gcongr

omit n Ωs in
/-- A larger bound of the Hilbert norm. -/
private theorem ca_op_mono {M : Matrix (Site l) (Site l) ℂ} {a c : ℝ} (hac : a ≤ c) (ha : 0 ≤ a)
    (h : OpNormLe M a) : OpNormLe M c := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hac 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The active conjugation bounds along one stage `J` (§18.2
[inw:12.2]): on the tests of the stage, with the
Hilbert cap `L_s` at its start, if `Ordinary`, the passive diagonals and the row test hold
at the nodes before `i`, then the state of the stage at `i` (the node state, or the state before the
next join) has the Hilbert cap `L₁`, the cap `L_s/2` from time `19/8` after the start on, and, for
`i` after the start, the bounds `ActiveConjLine`. -/
private theorem ca_stage (c₀ C₀ Ab B₀ Cp aρ τ b δ L₀ Hs L₁ Ls : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB31 : 31 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (hτ : 0 < τ) (hb : 0 < b)
    (hb1 : b ≤ 1) (hδ : 0 < δ) (hHs : 0 ≤ Hs) (hLs : 16 ≤ Ls) (hLL : Ls ≤ L₁)
    (hL : 16 * Ls * Real.exp (2 * Hs) = L₁) (hL2 : L₁ ^ Real.exp (-(3 * b / 16)) ≤ Ls / 2) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
      𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag ζm : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (k : ℕ → ℕ) (N Nw : ℕ) (Fam : Finset (Site l → ℝ))
      (obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ),
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → (∀ j ω, (ℰ j ω).IsSymm) →
      Δ ≤ 1 / 4 → Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag → 2 ≤ C → 0 < ζm →
      (∀ F ∈ Fam, LipOne F) → 16 / 5 * L₀ < Nw →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k
    let a := conjActiveCol_aac (Ab * ((B₀ + 1) / 32)) 31 τ b δ
    ∀ (ω : GridSpace (Site l) n Ωs) (J : ℕ), J < N →
      ω ∈ conjActiveProb_test E 𝔪 γ 𝔟 B₀ ζm a b C (2 * Ls) Hs Nw m g k Fam ℰ J →
      StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k) obs obs tol
          tolχ
        ω J →
      ConjActiveProb_Cap (D ω (k J)) Fam 𝔟 ζm a b (gridTime g (k J)) (gridTime g (k J)) Ls →
    ∀ i, k J ≤ i → i ≤ k (J + 1) →
      (∀ i', k J ≤ i' → i' < i → passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i' ∧
        (∃ (d₀ : RespData l) (cr A B : ℝ),
          Ordinary (D ω i') d₀ cr (gridTime g i') m 𝔟 (Real.log 𝔪) A B CP C Δ) ∧
        ∀ x, ∑ z, rowWt δ (zetaRamp ζm (gridTime g (k J)) (gridTime g i')) b τ
          (rDist (D ω i') (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i')) x z) ^ 2 *
            (D ω i').P x z ≤ 1) →
      ConjActiveProb_Cap (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J i) Fam 𝔟 ζm a b (gridTime g (k J))
          (gridTime g i) L₁ ∧
        (gridTime g (k J) + 19 / 8 ≤ gridTime g i →
          ConjActiveProb_Cap (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J i) Fam 𝔟 ζm a b
            (gridTime g (k J)) (gridTime g i) (Ls / 2)) ∧
        (k J < i → ActiveConjLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J i) ↑Fam 𝔟 a
          (zetaRamp ζm (gridTime g (k J)) (gridTime g i)) b
          (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) C L₁) := by
  let θ : ℝ := (B₀ + 1) / 32
  have hθ : θ = (B₀ + 1) / 32 := rfl
  have hθ1 : 1 ≤ θ := by
    rw [hθ, le_div_iff₀ (by norm_num)]
    linarith
  have hθ0 : 0 < θ := by linarith
  have hAbθ : 1 ≤ Ab * θ := one_le_mul_of_one_le_of_one_le hAb hθ1
  have h31 : (0 : ℝ) ≤ 31 := by norm_num
  have hB₀ : 0 ≤ B₀ := by linarith
  have hL16 : 16 ≤ L₁ := hLs.trans hLL
  have hL0 : 0 < L₁ := by linarith
  set η : ℝ := 1 / (100 * L₁) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hηL : L₁ * η ≤ 1 / 10 := by
    have : L₁ * η = 1 / 100 := by
      rw [hη]
      field_simp
    rw [this]
    norm_num
  obtain ⟨Ag₁, hstepF⟩ := ca_step c₀ C₀ Ab B₀ Cp aρ η hc₀ hC₀ hAb hB₀ hCp haρ hη0
    (hη1.trans (by norm_num))
  obtain ⟨𝔪p, -, hpathF⟩ := conjActiveProb_path c₀ C₀ Ab B₀ τ b δ hc₀ hC₀ hAb hB₀ hτ hb hb1 hδ
  obtain ⟨𝔪e, -, henvF⟩ := conjActiveCol_env c₀ C₀ hc₀ hC₀
  refine ⟨max 1 Ag₁, ?_⟩
  filter_upwards [hstepF, eventually_ge_atTop 𝔪p, eventually_ge_atTop 𝔪e,
    (tendsto_rpow_atTop hθ0).eventually
      (ca_nextLine (Ab * θ) 31 τ b δ hAbθ h31 hτ hb hb1 hδ), eventually_ge_atTop (8 : ℝ)]
    with 𝔪 hstep h𝔪p h𝔪e hline h𝔪8
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hlow hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag ζm ℰ k N Nw Fam
      obs tol tolχ
    hdiv hs hΔ hAg hmesh hC hζm hFam hNw ρ D a ω J hJN htest hdr hcap i hJi hiJ hyp
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl32 := cp_side h𝔪0 hγ𝔪 hlow
  have h𝔪𝔟θ : 𝔪 ^ θ ≤ 𝔟 ^ (Ab * θ) := by
    rw [Real.rpow_mul h𝔟0.le]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 hθ0.le
  have hrm : ∀ q, (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q).m = 𝔪 / m.im := fun q => by
    simp only [stageRunDataE, baseData]
  have hrβ : ∀ q, (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q).β =
      m.im ^ 2 * remVar γ (gridTime g q) := fun q => by
    simp only [stageRunDataE, baseData]
  have hk : StrictMono k := hdiv.1
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hJ1 : k (J + 1) ≤ k N := hk.monotone hJN
  have hkN : k N ≤ n := hdiv.2.1
  have hJJ : k J ≤ k (J + 1) := (hk (Nat.lt_succ_self J)).le
  have htJ : gridTime g (k (J + 1)) ≤ 60 * Real.log 𝔪 := by
    rw [← hdiv.2.2.2.1]
    exact stb_time_mono g hJ1
  have hrun : ∀ q, k J ≤ q → q < k (J + 1) → stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q = D ω q :=
    fun q h1 h2 => stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J q h1 h2
  rcases hJi.eq_or_lt with h0 | h0
  · subst h0
    rw [hrun _ le_rfl (hk (Nat.lt_succ_self J))]
    exact ⟨fun F hF σ hσ => ca_op_mono hLL (by linarith) (hcap F hF σ hσ),
      fun h => by linarith, fun h => absurd h (lt_irrefl _)⟩
  have hmesh8 : g.mesh ≤ 1 / 8 := by
    have h1 : 8 ≤ (l : ℝ) ^ 2 := by
      have h2 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
      exact (h𝔪8.trans h2).trans (le_self_pow₀ (h𝔪1.trans h2) two_ne_zero)
    calc g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
      _ ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (neg_le_neg ((le_max_left _ _).trans hAg))
      _ ≤ 1 / 8 := by
          rw [Real.rpow_neg_one, one_div]
          exact inv_anti₀ (by norm_num) h1
  have hsteps : ∀ q, k J ≤ q → q < i → _ := fun q h1 h2 =>
    hstep γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hlB m hYlo hYhi hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ
      ((le_max_right _ _).trans hAg) hmesh ω J q h1 (by omega) (by omega)
      ((stb_time_mono g (by omega : q + 1 ≤ k (J + 1))).trans htJ) (hyp q h1 h2).1 (by
        have h3 := (stepTestProb_lt_stop_iff (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω) k J
          (r := q - k J) (by omega)).2 fun r' hr' => (hyp (k J + r') (Nat.le_add_right _ _)
            (by omega)).1
        exact hdr.1 q h1 (by omega) (by omega))
  obtain ⟨-, hr', hy', -, -, -⟩ := hsteps (i - 1) (by omega) (by omega)
  obtain ⟨hr0, -, -, -, hnear, hshort⟩ := hsteps (i - 1) (by omega) (by omega)
  have hi1 : i - 1 + 1 = i := by omega
  rw [hi1] at hr' hy' hnear hshort
  have hpath := hpathF 𝔪 γ 𝔟 h𝔪p hγ hγ𝔪 h𝔟0 h𝔪𝔟 l hlow hlB m hYlo hYhi hre (stageBaseE m.im ℰ ω (J
      + 1)) E C ζm
    L₀ Hs L₁ Ls n Nw g (fun q => gridX g γ q ω)
    (fun q => (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q).getD 0) (k J) (k (J + 1)) Fam
    (passDiagTests_base_realSym _ _ hs _ _) (by linarith) hζm hFam hHs hLs hL hL2 hJJ hmesh8 htJ
    (hdiv.2.2.2.2 J hJN).2 hNw (conjActiveProb_test_win htest) (by
      have h1 := hcap
      rw [← hrun _ le_rfl (hk (Nat.lt_succ_self J))] at h1
      exact h1)
  have hhyp : ∀ q, k J ≤ q → q < i → ConjActiveProb_Hyp (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q) 𝔪
      𝔟 C
      ζm b δ τ (gridTime g (k J)) (gridTime g q) m := fun q h1 h2 => by
    obtain ⟨-, ⟨d₀, cr, A, B, hO⟩, hrow⟩ := hyp q h1 h2
    refine ⟨(hsteps q h1 h2).1, ⟨d₀, cr, gridTime g q, A, B, CP, Δ, by linarith, ?_⟩, ?_⟩
    · rw [hrun q h1 (by omega)]
      exact hO
    · rw [hrun q h1 (by omega)]
      exact hrow
  have hcapAt : ∀ q, k J < q → q ≤ i → _ := fun q h1 h2 =>
    hpath q h1.le (h2.trans hiJ) (fun q' h3 h4 => ⟨hhyp q' h3 (by omega),
      (hsteps q' h3 (by omega)).2.2.2.1⟩)
      (by
        have h3 := (hsteps (q - 1) (by omega) (by omega)).2.1
        rw [show q - 1 + 1 = q by omega] at h3
        exact h3)
      (by
        have h3 := (hsteps (q - 1) (by omega) (by omega)).2.2.1
        rw [show q - 1 + 1 = q by omega] at h3
        exact h3)
  refine ⟨(hcapAt i h0 le_rfl).1, (hcapAt i h0 le_rfl).2, fun _ => ?_⟩
  obtain ⟨-, ⟨d₀, cr, A, B, hO⟩, hrow⟩ := hyp (i - 1) (by omega) (by omega)
  have hprev : ConjActiveProb_Cap (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (i - 1)) Fam 𝔟 ζm a b
      (gridTime g (k J)) (gridTime g (i - 1)) L₁ := by
    rcases Nat.eq_or_lt_of_le (show k J ≤ i - 1 by omega) with h1 | h1
    · rw [← h1, hrun _ le_rfl (hk (Nat.lt_succ_self J))]
      exact fun F hF σ hσ => ca_op_mono hLL (by linarith) (hcap F hF σ hσ)
    · exact (hcapAt (i - 1) h1 (by omega)).1
  rw [← hrun (i - 1) (by omega) (by omega)] at hO hrow
  exact hline 𝔟 h𝔟0 h𝔪𝔟θ l _ _ ζm (dExp * Real.log 𝔟) (gridTime g (k J)) (gridTime g (i - 1))
    (gridTime g i) η C L₁ ↑Fam
    (henvF 𝔪 γ 𝔟 B₀ (gridTime g (i - 1)) m h𝔪e hγ hγ𝔪 hB₀ hYlo hYhi
      ((stb_time_mono g (by omega : i - 1 ≤ k (J + 1))).trans htJ) l _ d₀ cr _ _ A B CP C Δ hlow
      hlB hr0 (hrm _) (hrβ _) hO (by linarith))
    hr' hζm hrow (fun F hF => hFam F hF) (stb_time_mono g (by omega))
    (conjActiveCol_h (hrm _) (hrm _) (hrβ _) (hrβ _)) hη0.le hη1 (by linarith) hηL hC hnear hshort
        hprev
    (hcapAt i h0 le_rfl).1

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- The last join of a node of stage `J` is `J`. -/
private theorem ca_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (hi : k J ≤ i)
    (hi' : i < k (J + 1)) : lastJoin k i = J := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- Before the first join the last join is `0` by convention. -/
private theorem ca_lastJoin_zero {k : ℕ → ℕ} (hk : StrictMono k) : lastJoin k (k 0 - 1) = 0 := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_zero_iff]
  intro j hj hj' h
  have := hk hj
  omega

end Process

/-! ### The step unit -/

/-- The cap `L_s` at the start of a stage and the cap `L₁` along it (§18.2 [inw:12.2]):
`L₁ = 16L_se^{2H_*}` with `L₁^{e^{−3b/16}} ≤ L_s/2`, and `L_s` at least twice the bound `C_sp e` of
the conjugated passive matrix at the start of the first stage. -/
private theorem ca_caps (Csp Hs b : ℝ) (hHs : 0 ≤ Hs) (hb : 0 < b) :
    ∃ Ls L₁ : ℝ, 16 ≤ Ls ∧ 2 * (Csp * Real.exp 1) ≤ Ls ∧ Ls ≤ L₁ ∧
      16 * Ls * Real.exp (2 * Hs) = L₁ ∧ L₁ ^ Real.exp (-(3 * b / 16)) ≤ Ls / 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (-(3 * b / 16)) := ⟨_, rfl⟩
  have hε1 : ε < 1 := by
    rw [hε]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hε0 : 0 < ε := hε ▸ Real.exp_pos _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 16 * Real.exp (2 * Hs) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  have hA1 : 1 ≤ A := by
    have := Real.one_le_exp (show 0 ≤ 2 * Hs by positivity)
    linarith
  obtain ⟨Ls, hLsd⟩ : ∃ Ls : ℝ,
      Ls = max 16 (max ((2 * A ^ ε) ^ ((1 - ε)⁻¹)) (2 * (Csp * Real.exp 1))) := ⟨_, rfl⟩
  have h16 : 16 ≤ Ls := hLsd ▸ le_max_left _ _
  have hLs0 : 0 < Ls := by linarith
  have hpow : 2 * A ^ ε ≤ Ls ^ (1 - ε) := by
    have h1 : (2 * A ^ ε) ^ ((1 - ε)⁻¹) ≤ Ls :=
      hLsd ▸ (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ 1 - ε)
    rwa [Real.rpow_inv_rpow (by positivity) (by linarith : 1 - ε ≠ 0)] at h2
  refine ⟨Ls, A * Ls, h16, hLsd ▸ (le_max_right _ _).trans (le_max_right _ _),
    le_mul_of_one_le_left hLs0.le hA1, by rw [hA]; ring, ?_⟩
  rw [← hε, Real.mul_rpow hA0.le hLs0.le]
  have h3 : Ls ^ ε * Ls ^ (1 - ε) = Ls := by
    rw [← Real.rpow_add hLs0, add_sub_cancel, Real.rpow_one]
  have h4 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hLs0.le ε)
  rw [h3] at h4
  linarith

/-- The warm stage, §18.2 [inw:12.2], first part: over every frame with the record `UnitFrame.OK`,
the active conjugation bounds hold along a stage. -/
theorem conjActive_holds : FrameGen L3c1Unit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -, hSlope⟩ := hU
  intro t2 ht2 Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 τ b δ hτ hb hb1 hδ
  obtain ⟨hB31, hDS, haρ, -, -⟩ := h5
  have hB₀ : 0 ≤ B₀ := by linarith
  let θ : ℝ := (B₀ + 1) / 32
  have hθ : θ = (B₀ + 1) / 32 := rfl
  have hθ1 : 1 ≤ θ := by
    rw [hθ, le_div_iff₀ (by norm_num)]
    linarith
  have hθ0 : 0 < θ := by linarith
  have hAbθ : 1 ≤ Ab * θ := one_le_mul_of_one_le_of_one_le hAb hθ1
  have h31 : (0 : ℝ) ≤ 31 := by norm_num
  obtain ⟨Hs, hHs, hprobF⟩ := conjActiveProb_prob
  obtain ⟨Ls, L₁, hLs, hLsC, hLL, hL', hL2⟩ := ca_caps Csp Hs b hHs.le hb
  obtain ⟨ha0, ha2⟩ := conjActiveCol_aac_pos (b := b) hAbθ h31 hτ hδ
  refine ⟨conjActiveCol_aac (Ab * θ) 31 τ b δ, L₁, ha0, by linarith, ?_⟩
  rintro t6 ht6 rfl rfl rfl haac rfl - hP2
  obtain ⟨a, ha⟩ : ∃ a, a = conjActiveCol_aac (Ab * θ) 31 t6.τ t6.bS t6.δR := ⟨_, rfl⟩
  rw [← ha] at haac ha0 ha2
  rw [haac] at hP2
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨2, 1, two_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC : 2 ≤ C := h8.2.2.1
  have hC' : 0 < t8.C := show 0 < C by linarith
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hζm : 0 < t6.ζm := ht6.2.2.2.2.2.2.2.1
  have hζm1 : t6.ζm ≤ 1 := ht6.2.2.2.2.2.2.2.2.1
  have hL₀pos : 0 < L₀ := ht6.2.2.2.2.1.trans_le hL₀
  have hL₀3 : 3 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith
  obtain ⟨Cp, hCpd⟩ : ∃ Cp : ℝ, Cp = max 1 t2.Cpass := ⟨_, rfl⟩
  have hCp1 : 1 ≤ Cp := hCpd ▸ le_max_left _ _
  obtain ⟨Nw, hNwd⟩ : ∃ Nw : ℕ, Nw = ⌊16 / 5 * L₀⌋₊ + 1 := ⟨_, rfl⟩
  have hNw : 16 / 5 * L₀ < Nw := by
    rw [hNwd]
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC' (1 / 4) (by norm_num) Ab
  obtain ⟨𝔪P, hSlopeF⟩ := hSlope Ab
  obtain ⟨Ag₁, 𝔪T, -, hprob⟩ := hprobF c₀ Ab B₀ (DS + 1) CF L₀ C (2 * Ls) Nw hc₀ hAb hB₀
    (by linarith) (by linarith) (by linarith)
  obtain ⟨Ag₂, hprob'⟩ := passDiagProb_prob c₀ C₀ Ab B₀ (DS + 1) Cp L₀ hc₀ hC₀ hAb hB₀
    (by linarith) hCp1 hL₀pos
  obtain ⟨Ag₃, hstageF⟩ := ca_stage c₀ C₀ Ab B₀ Cp aρ t6.τ t6.bS t6.δR L₀ Hs t6.L₁ Ls hc₀ hC₀ hAb
    hB31 hCp1 haρ hτ hb hb1.le hδ hHs.le hLs hLL hL' hL2
  obtain ⟨𝔪J, -, hjoinF⟩ := conjActiveStart_join (Ab * θ) 31 t6.τ t6.bS t6.δR hAbθ h31 hτ hb
    hb1.le hδ
  obtain ⟨𝔪E, -, henvF⟩ := conjActiveCol_env c₀ C₀ hc₀ hC₀
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hprob'.and (hstageF.and ((eventually_ge_atTop 𝔪B).and
    ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and ((eventually_ge_atTop 𝔪T).and
      ((eventually_ge_atTop 𝔪J).and ((eventually_ge_atTop 𝔪E).and ((eventually_ge_atTop 𝔪P).and
        (eventually_ge_atTop (2 : ℝ)))))))))))
  refine ⟨max Ag₁ (max Ag₂ Ag₃), 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hprob𝔪, hstage, h1, h2, h3, h4, h5, h6, h7, h𝔪2⟩ := h𝔪₀ 𝔪 h𝔪
  have hAg1 := le_max_left Ag₁ (max Ag₂ Ag₃)
  have hAg2 := (le_max_left Ag₂ Ag₃).trans (le_max_right Ag₁ (max Ag₂ Ag₃))
  have hAg3 := (le_max_right Ag₂ Ag₃).trans (le_max_right Ag₁ (max Ag₂ Ag₃))
  obtain ⟨Ag, hAgd⟩ : ∃ Ag, Ag = max Ag₁ (max Ag₂ Ag₃) := ⟨_, rfl⟩
  rw [← hAgd] at hfr hAg1 hAg2 hAg3
  obtain ⟨hpt, hmesh, hdiv⟩ := hB B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h1 hfr
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hlow, hlB, -⟩ := hpt
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h) (by linarith : 0 ≤ Ab)
    linarith
  have h𝔪θ : 𝔪 ≤ 𝔪 ^ θ := by simpa using Real.rpow_le_rpow_of_exponent_le h𝔪1 hθ1
  have h𝔪𝔟θ : 𝔪 ^ θ ≤ 𝔟 ^ (Ab * θ) := by
    rw [Real.rpow_mul h𝔟0.le]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 hθ0.le
  have hk : StrictMono k := hdiv.1
  refine ⟨fun ℰ j => conjActiveProb_test E 𝔪 γ 𝔟 B₀ t6.ζm a t6.bS C (2 * Ls) Hs Nw m g k Fam ℰ j ∩
    {ω | StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k
      (passDiagTests_stop E 𝔪 γ 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im) Cp m g ℰ k)
      (passDiagTests_list l (passDiagTests_low B₀ 𝔪))
      (passDiagTests_list l (passDiagTests_low B₀ 𝔪))
      (𝔟 ^ (-(dExp / 1000))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}, ?_, ?_⟩
  · exact ca_inter h𝔪2 P
      (hprob 𝔪 γ 𝔟 h4 hγ hγ𝔪 h𝔟0 h𝔪𝔟 l hlow hlB m hYlo n Ωs P g E ρ Cc Ag t6.ζm a t6.bS N k Fam
        hAg1 hmesh hdiv hFam.2.2)
      (hprob𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hlB m hYlo hYhi hre n Ωs P g E aρ t2.CP t8.C
        (U.delta t8 𝔟 m.im) Cc Ag N k hAg2 hmesh hdiv haρ hΔ)
  intro ℰ hℰ A B hAB c d₀ c₀' ω j hj hω hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  obtain ⟨Δ, hΔd⟩ : ∃ Δ, Δ = U.delta t8 𝔟 m.im := ⟨_, rfl⟩
  rw [← hΔd] at hΔ hT ⊢
  have hrr : ∀ s, zetaRamp t6.ζm s s = t6.ζm := fun s => by
    rw [zetaRamp, sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right hζm1]
  have hts : gridTime g (k 0) = s₀ := hdiv.2.2.1
  have hmono : ∀ {p q : ℕ}, p ≤ q → gridTime g p ≤ gridTime g q := fun h => stb_time_mono g h
  have htop : ∀ J ≤ j + 1, gridTime g (k J) ≤ 60 * Real.log 𝔪 := fun J hJ => by
    rw [← hdiv.2.2.2.1]
    exact hmono (hk.monotone (by omega))
  -- what the bundle gives at a node of a stage
  have hnode : ∀ J q, k J ≤ q → q < k (J + 1) →
      ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k q))) (gridTime g (k (lastJoin k q)))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (gridTime g q) →
      passDiagTests_stop E 𝔪 γ 𝔟 ρ t2.CP C Δ Cp m g ℰ k ω q ∧
        (∃ (d₀ : RespData l) (cr A B : ℝ), Ordinary (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) d₀ cr
          (gridTime g q) m 𝔟 (Real.log 𝔪) A B t2.CP C Δ) ∧
        ∀ x, ∑ z, rowWt t6.δR (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g q)) t6.bS t6.τ
          (rDist (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g q))
            x z) ^ 2 * (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q).P x z ≤ 1 := by
    intro J q h1 h2 hb
    rw [ca_lastJoin hk h1 h2] at hb
    obtain ⟨hord, -, -, hpass, -, -, hrow, -⟩ := hb
    refine ⟨ca_stop E 𝔪 γ 𝔟 ρ m g ℰ k ω ((hk.monotone (Nat.zero_le J)).trans h1) hY hΔ rfl rfl rfl
      hord fun w hw x => (hpass w hw x).trans (hCpd ▸ le_max_right _ _), ⟨_, _, _, _, hord⟩,
      hrow.2.1⟩
  -- the passage through a join
  have hjoin : ∀ J ≤ j + 1, ∀ sF, sF ≤ gridTime g (k J) → ∀ dF,
      ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) →
      ConjActiveProb_Cap (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) Fam 𝔟 t6.ζm a t6.bS sF
        (gridTime g (k J)) (Ls / 2) →
      ConjActiveProb_Cap (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) Fam 𝔟 t6.ζm a t6.bS
        (gridTime g (k J)) (gridTime g (k J)) Ls ∧
      ActiveConjLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (↑Fam) 𝔟 a t6.ζm t6.bS
        (capLen 𝔟 s₀ (gridTime g (k J))) C t6.L₁ := by
    intro J hJ sF hsF dF hb hcap
    obtain ⟨hord, -, -, -, -, -, hrow, -⟩ := hb
    have hJ' := hJn J hJ
    obtain ⟨hroot, hy, hst⟩ := conjActiveStart_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY h𝔟1 J
      fun x => (hord.1 x).trans (hΔ.trans (by norm_num))
    obtain ⟨hroot', -, hm', hβ'⟩ := hst hJ'.1
    obtain ⟨hmP, hβP⟩ := conjActiveStart_pre_data E 𝔪 γ 𝔟 ρ m g ℰ k ω J
    have hS := henvF 𝔪 γ 𝔟 B₀ (gridTime g (k J)) m h6 hγ hγ𝔪 hB₀ hYlo hYhi (htop J hJ) l _ d₀ c₀'
      _ _ _ _ _ _ Δ hlow hlB hroot hmP hβP hord (hΔ.trans (by norm_num))
    rw [← hθ] at hS
    have hrate : a * t6.ζm ^ t6.bS ≤ t6.aEnd * θ * kwExp / (6400 * (Ab * θ)) := by
      have e : t6.aEnd * θ * kwExp / (6400 * (Ab * θ)) = t6.aEnd * kwExp / (6400 * Ab) := by
        rw [show t6.aEnd * θ * kwExp = t6.aEnd * kwExp * θ by ring, ← mul_assoc,
          mul_div_mul_right _ _ hθ0.ne']
      have h9 : a ≤ max (t6.δR ^ t6.bS) (max a t6.ap) := (le_max_left _ _).trans (le_max_right _ _)
      rw [e, mul_comm]
      exact (mul_le_mul_of_nonneg_left h9 (Real.rpow_nonneg hζm.le _)).trans hP2.le
    have hz : t6.ζm ≤ zetaRamp t6.ζm sF (gridTime g (k J)) := by
      have := (conjActiveCol_ramp (s₀ := s₀) (s₁ := sF) hζm h𝔟0 hsF).2.1
      rwa [hrr] at this
    have hjF := hjoinF (𝔪 ^ θ) 𝔟 (h5.trans h𝔪θ) h𝔟0 h𝔪𝔟θ l (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (ℰ J ω) A B
      (zetaRamp t6.ζm sF (gridTime g (k J))) t6.ζm s₀ (gridTime g (k J)) Λ _ _ _ (t6.aEnd * θ) C Ls
      (↑Fam) hS hroot' hm' hβ' hy hζm hz (by rw [hmP]; exact hAB)
      (by rw [← hts]; exact hmono (hk.monotone (Nat.zero_le J)))
      ((joinOK_scale hθ0 _ _ _ _).2 hJ')
    rw [← ha] at hjF
    have hres := hjF hrate hrow.2.1 (fun F hF => hFam.1 F hF) hC (by linarith) hcap
    refine ⟨fun F hF σ hσ => ?_, hres.2 t6.L₁ hLL⟩
    have h9 := hres.1 F hF σ hσ
    rw [hrr]
    exact h9
  have hlen : ∀ J ≤ j, gridTime g (k J) + 19 / 8 ≤ gridTime g (k (J + 1)) := fun J hJ => by
    have := (hdiv.2.2.2.2 J (by omega)).1
    linarith
  -- the caps at the stage starts
  have hstart : ∀ J ≤ j + 1,
      (∀ i', k 0 ≤ i' → i' < k J → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      (∀ j' ≤ J, ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k j' - 1))))
        (gridTime g (k (lastJoin k (k j' - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j')
        (gridTime g (k j'))) →
      ConjActiveProb_Cap (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) Fam 𝔟 t6.ζm a t6.bS
        (gridTime g (k J)) (gridTime g (k J)) Ls ∧
      ActiveConjLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (↑Fam) 𝔟 a t6.ζm t6.bS
        (capLen 𝔟 s₀ (gridTime g (k J))) C t6.L₁ := by
    intro J
    induction J with
    | zero =>
      intro hJ _ hpre
      have hbd := hpre 0 le_rfl
      rw [ca_lastJoin_zero hk] at hbd
      refine hjoin 0 hJ _ le_rfl _ hbd fun F hF σ hσ => ?_
      obtain ⟨hroot0, -, -⟩ := conjActiveStart_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY h𝔟1 0
        fun x => (hbd.1.1 x).trans (hΔ.trans (by norm_num))
      have hsl := hSlopeF B₀ DS aρ CF t2 t6 t8 L₀ Ag 𝔪 γ 𝔟 l E m n Ωs g N k (↑Fam) ht2 h7 hfr
        ω hω ℰ
      have h9 := conjActiveStart_slope (s₀ := s₀) hroot0 h𝔟1 hCsp hsl (a := a) (ζ := t6.ζm)
        (b := t6.bS) (σ := σ) (F := F) ha0.le ha2 hζm hζm1 hb hb1.le (hFam.1 F hF) hσ
      rw [hrr, hts]
      refine ca_op_mono ?_ (by positivity) h9
      have he : Real.exp (2 * a) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      have h10 := mul_le_mul_of_nonneg_left he hCsp.le
      linarith
    | succ J ih =>
      intro hJ hpr hpre
      have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
      obtain ⟨hc, -⟩ := ih (by omega) (fun i' h9 h10 => hpr i' h9 (by omega))
        fun j' hj' => hpre j' (by omega)
      have hst := hstage γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hlB m hYlo hYhi hre n Ωs g E t2.CP C Δ Ag
        t6.ζm ℰ k N Nw Fam _ _ _ hdiv hs hΔ hAg3 hmesh hC hζm hFam.1 hNw ω J (by omega)
        (by rw [← ha]; exact (hT J (by omega)).1) (hT J (by omega)).2
      rw [← ha] at hst
      have hst := hst hc (k (J + 1)) hJJ.le le_rfl fun i' h9 h10 =>
        hnode J i' h9 h10 (hpr i' ((hk.monotone (Nat.zero_le J)).trans h9) h10)
      have hb := hpre (J + 1) le_rfl
      rw [ca_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)] at hb
      have h9 := hst.2.1 (hlen J (by omega))
      rw [stageRunDataE_eq_pre] at h9
      exact hjoin (J + 1) hJ _ (hmono hJJ.le) _ hb h9
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · change ActiveConjLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (↑Fam) 𝔟 t6.aac
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k i))) (gridTime g i)) t6.bS
      (capLen 𝔟 s₀ (gridTime g i)) C t6.L₁
    rw [haac]
    obtain ⟨J, hJi, hiJ⟩ := passDiagCompare_stageIdx k hk hi0
    have hJj : J ≤ j + 1 := hk.le_iff_le.1 (hJi.trans hij)
    rw [ca_lastJoin hk hJi hiJ]
    obtain ⟨hc, hl⟩ := hstart J hJj (fun i' h9 h10 => hprov i' h9 (by omega))
      fun j' hj' => hpre j' ((hk.monotone hj').trans hJi)
    rcases hJi.eq_or_lt with h9 | h9
    · subst h9
      rw [hrr]
      exact hl
    · have hJj' : J ≤ j := by
        by_contra h
        have : J = j + 1 := by omega
        subst this
        omega
      have hst := hstage γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hlB m hYlo hYhi hre n Ωs g E t2.CP C Δ Ag
        t6.ζm ℰ k N Nw Fam _ _ _ hdiv hs hΔ hAg3 hmesh hC hζm hFam.1 hNw ω J (by omega)
        (by rw [← ha]; exact (hT J hJj').1) (hT J hJj').2
      rw [← ha] at hst
      have hst := hst hc i hJi hiJ.le fun i' h10 h11 =>
        hnode J i' h10 (by omega) (hprov i' ((hk.monotone (Nat.zero_le J)).trans h10) h11)
      have h10 := hst.2.2 h9
      rwa [stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J i hJi hiJ] at h10
  · change ActiveConjLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j') (↑Fam) 𝔟 t6.aac
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k (k j' - 1)))) (gridTime g (k j'))) t6.bS
      (capLen 𝔟 s₀ (gridTime g (k j'))) C t6.L₁
    rw [haac]
    obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    rw [ca_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)]
    obtain ⟨hc, -⟩ := hstart J (by omega) (fun i' h9 h10 => hprov i' h9 (by omega))
      fun j'' hj'' => hpre j'' (by omega)
    have hst := hstage γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hlB m hYlo hYhi hre n Ωs g E t2.CP C Δ Ag
      t6.ζm ℰ k N Nw Fam _ _ _ hdiv hs hΔ hAg3 hmesh hC hζm hFam.1 hNw ω J (by omega)
      (by rw [← ha]; exact (hT J (by omega)).1) (hT J (by omega)).2
    rw [← ha] at hst
    have hst := hst hc (k (J + 1)) hJJ.le le_rfl fun i' h9 h10 =>
      hnode J i' h9 h10 (hprov i' ((hk.monotone (Nat.zero_le J)).trans h9) h10)
    have h10 := hst.2.2 hJJ
    rwa [stageRunDataE_eq_pre] at h10

end

end AndersonEdge
