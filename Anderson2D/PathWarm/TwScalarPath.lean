module

public import Anderson2D.PathWarm.TwScalarTests

/-!
# The path of the scalar lines at the transition

The run of the `ℰ`-process through the stages of the transition frame of §20 on the scalar tests and
the joins: the success of the roots up to a node, the telescoping of the tracked observables along a
stage, and the field line of (14.2) [wa:ordinary].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.Warm

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Forms, entries and numbers -/

/-- A vector is the sum of its parts in the ranges of `Π` and `Π₀`. -/
private theorem twsp_split (f : Site l → ℝ) : constProj *ᵥ f + offConst *ᵥ f = f := by
  rw [← add_mulVec, offConst, add_sub_cancel, one_mulVec]

/-- The square of a real vector is nonnegative. -/
private theorem twsp_sq_nonneg (w : Site l → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The form of a symmetric idempotent is the square of its range. -/
theorem tw_scalar_proj_form {P : Matrix (Site l) (Site l) ℝ} (hT : Pᵀ = P) (hI : P * P = P)
    (f : Site l → ℝ) : f ⬝ᵥ (P *ᵥ f) = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by
  calc f ⬝ᵥ (P *ᵥ f) = f ⬝ᵥ (P *ᵥ (P *ᵥ f)) := by rw [mulVec_mulVec, hI]
    _ = (f ᵥ* P) ⬝ᵥ (P *ᵥ f) := dotProduct_mulVec _ _ _
    _ = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by rw [← mulVec_transpose, hT]

/-- A gap `cΠ₀ ≼ L` with `c > 0` makes `L + Π` invertible. -/
theorem tw_scalar_gap_unit {L : Matrix (Site l) (Site l) ℝ} {c : ℝ} (hc : 0 < c)
    (h : LoewnerLe (c • offConst) L) : IsUnit (L + constProj).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨hPP, hPT, -, -, hOO, hOT⟩ := stb_proj (l := l)
  have h1 : v ⬝ᵥ (L *ᵥ v) + v ⬝ᵥ (constProj *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hv, dotProduct_zero]
  have h2 := h v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  rw [tw_scalar_proj_form hPT hPP] at h1
  rw [tw_scalar_proj_form hOT hOO] at h2
  have h3 := twsp_sq_nonneg (constProj *ᵥ v)
  have h4 := twsp_sq_nonneg (offConst *ᵥ v)
  have h5 : c * ((offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v)) ≤ 0 := by linarith
  have h6 : (offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h5 hc) h4
  have h7 : (constProj *ᵥ v) ⬝ᵥ (constProj *ᵥ v) = 0 := by
    have := mul_nonneg hc.le h4
    linarith
  rw [dotProduct_self_eq_zero] at h6 h7
  exact hv0 (by rw [← twsp_split v, h6, h7, add_zero])

/-- An entry is bounded by the operator norm. -/
theorem tw_scalar_entry_le_opNorm (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    ‖M a b‖ ≤ opNorm M := by
  have h0 : 0 ≤ opNorm M := Real.sInf_nonneg fun t ht => ht.1
  have h := opNormLe_opNorm M (Pi.single b 1)
  have e1 : ∀ x, (M *ᵥ Pi.single b 1) x = M x b := fun x => by
    rw [mulVec_single_one]
    rfl
  have e2 : ∑ x, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx
      simp [hx]
    · exact fun hb => absurd (Finset.mem_univ b) hb
  simp only [e1, e2, mul_one] at h
  have h1 : ‖M a b‖ ^ 2 ≤ (opNorm M) ^ 2 :=
    (Finset.single_le_sum (f := fun x => ‖M x b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 h1

/-- The stopping index of a stage is at least `m` when the node condition holds at the first `m`
nodes of the stage. -/
theorem tw_scalar_le_stop {OK : ℕ → Prop} {k : ℕ → ℕ} {j m : ℕ} (hm : m ≤ k (j + 1) - k j)
    (h : ∀ r < m, OK (k j + r)) : m ≤ stageStop OK k j := by
  classical
  unfold stageStop
  split_ifs with h'
  · rw [Nat.le_find_iff]
    exact fun r hr hc => hc.2 (h r hr)
  · exact hm

/-- Under the field line with `Δ ≤ 1/2`, `|y − 1| ≤ Δ`. -/
theorem tw_scalar_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {Δ : ℝ}
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : |d.y x - 1| ≤ Δ := by
  have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
  rw [Complex.sub_im, h2] at h3
  exact h3.trans (h x)

/-- `K(1 + log 𝔟)²𝔟^{−d/100} ≤ 𝔟^{−d/200}` for large `𝔟`. -/
theorem tw_scalar_small (K : ℝ) (hK : 0 ≤ K) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x →
    K * (1 + Real.log x) ^ 2 * x ^ (-(dExp / 100)) ≤ x ^ (-(dExp / 200)) := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 1) (K1 := 1) (K2 := max 1 (Real.sqrt K))
    (e := dExp / 400) zero_le_one zero_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))
    (by norm_num [dExp])
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hM1.trans hx
  have hx0 : 0 < x := by linarith
  have h1 := hM x hx
  rw [one_mul] at h1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  set c : ℝ := max 1 (Real.sqrt K) with hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKc : K ≤ c ^ 2 := by
    calc K = Real.sqrt K ^ 2 := (Real.sq_sqrt hK).symm
      _ ≤ c ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have h2 : c * (1 + Real.log x) ≤ x ^ (dExp / 400) := by
    rw [le_div_iff₀ hc0] at h1
    linarith
  have h3 : K * (1 + Real.log x) ^ 2 ≤ x ^ (dExp / 200) := by
    have h4 : (c * (1 + Real.log x)) ^ 2 ≤ (x ^ (dExp / 400)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le (by linarith)) h2 2
    have h5 : (x ^ (dExp / 400)) ^ 2 = x ^ (dExp / 200) := by
      rw [sq, ← Real.rpow_add hx0]
      ring_nf
    rw [h5, mul_pow] at h4
    exact (mul_le_mul_of_nonneg_right hKc (sq_nonneg _)).trans h4
  refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le _)).trans_eq ?_
  rw [← Real.rpow_add hx0]
  congr 1
  ring

/-- The mesh bounds of a step with a good draw: `‖ΔZ‖ + Δs ≤ 2μ^{5/12}` and
`‖ΔZ‖³ + Δs^{3/2} ≤ 2μ^{1/4}Δs` for a mesh `≤ μ ≤ 1`. -/
private theorem twsp_mesh {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hi : i < n) (hd : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) {μ : ℝ}
    (hμ : g.mesh ≤ μ) (hμ1 : μ ≤ 1) :
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) ≤
        2 * μ ^ (5 / 12 : ℝ) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) ≤
        2 * μ ^ (1 / 4 : ℝ) * (gridTime g (i + 1) - gridTime g i) := by
  set τ := gridTime g (i + 1) - gridTime g i with hτ
  set v := g.stepVarN γ i with hv
  have hv0 : 0 < v := stb_stepVar_pos g hγ hi
  have hτ0 : 0 ≤ τ := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hvτ : v ≤ τ := by
    have h1 := (stb_stepVar g hγ.le i).2
    have h2 : remVar γ (gridTime g i) ≤ 1 := by
      unfold remVar
      have h3 : Real.exp (-gridTime g i) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i))
      calc γ * Real.exp (-gridTime g i) ≤ 1 * 1 :=
            mul_le_mul hγ1 h3 (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
    calc v ≤ remVar γ (gridTime g i) * τ := h1
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right h2 hτ0
      _ = τ := one_mul _
  have hτpos : 0 < τ := lt_of_lt_of_le hv0 hvτ
  have hτμ : τ ≤ μ := (stb_step_le_mesh g i).trans hμ
  have hτ1 : τ ≤ 1 := hτμ.trans hμ1
  have hZ : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ τ ^ (5 / 12 : ℝ) := by
    have h1 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ v ^ (5 / 12 : ℝ) := by
      rw [gridX_succ_sub g γ i hi ω]
      refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2 fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hd y) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← hv, ← Real.rpow_add hv0]
      norm_num
    exact h1.trans (Real.rpow_le_rpow hv0.le hvτ (by norm_num))
  have hZ0 := norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)
  have h5 : τ ≤ τ ^ (5 / 12 : ℝ) := Real.self_le_rpow_of_le_one hτ0 hτ1 (by norm_num)
  have hμ5 : τ ^ (5 / 12 : ℝ) ≤ μ ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hτ0 hτμ (by norm_num)
  refine ⟨by linarith, ?_⟩
  have h54 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ hZ0 hZ 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0]
    norm_num
  have h32 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hτpos hτ1 (by norm_num)
  have h6 : τ ^ (5 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) * τ := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hτpos, Real.rpow_one]
  have h7 : τ ^ (1 / 4 : ℝ) * τ ≤ μ ^ (1 / 4 : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ0 hτμ (by norm_num)) hτ0
  linarith

/-- The three requirements on the mesh: with `P = L^{−(A₁+a_ρ+40)}` and `V = KL`, the step `2P`
lies in both correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
private theorem twsp_powers {L K C₁ A₁ aρ : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁)
    (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ) (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L) :
    2 * L ^ (-(A₁ + aρ + 40)) <
        1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
      2 * L ^ (-(A₁ + aρ + 40)) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
      C₁ * (K * L) ^ A₁ * (2 * L ^ (-(A₁ + aρ + 40))) ≤ L ^ (-(3 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (-(A₁ + aρ + 40)) = L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    ring_nf
  have hle1 : ∀ e : ℝ, e ≤ -1 → L ^ e ≤ L⁻¹ := fun e he => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL he
  have hKA : 0 < K ^ A₁ := Real.rpow_pos_of_pos hK _
  have hA : 0 < L ^ (-A₁) := Real.rpow_pos_of_pos hL0 _
  have hR : 0 < L ^ (-aρ) := Real.rpow_pos_of_pos hL0 _
  have h18 : 0 < L ^ (-(18 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hCK : 2 * C₁ * K ^ A₁ * L⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hL0]
    exact h2
  have hKm : (K * L) ^ (-18 : ℝ) = (K ^ 18)⁻¹ * L ^ (-(18 : ℝ)) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
    norm_num
  have hKm' : (K * L) ^ (-A₁) = (K ^ A₁)⁻¹ * L ^ (-A₁) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
  refine ⟨?_, ?_, ?_⟩
  · have h3 : 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) < 3 / 4000 * (K ^ 18)⁻¹ := by
      have h4 : L ^ (-A₁) * L ^ (-(22 : ℝ)) ≤ L⁻¹ := by
        rw [← Real.rpow_add hL0]
        exact hle1 _ (by linarith)
      have h5 : 2 * L⁻¹ < 3 / 4000 * (K ^ 18)⁻¹ := by
        have h6 := inv_strictAnti₀ (by positivity) h1
        rw [mul_inv] at h6
        norm_num at h6 ⊢
        linarith
      linarith
    have h40 : L ^ (-(40 : ℝ)) = L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ)) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos h18 hR)
    rw [hsplit, h40, hKm]
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * (L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ))))
        = 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := by ring
      _ < 3 / 4000 * (K ^ 18)⁻¹ * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := h7
      _ = 1 / (1000 * (4 / 3)) * ((K ^ 18)⁻¹ * L ^ (-(18 : ℝ))) * L ^ (-aρ) := by ring
  · have h3 : 2 * L ^ (-(40 : ℝ)) < 1 / C₁ * (K ^ A₁)⁻¹ := by
      have h4 : L ^ (-(40 : ℝ)) ≤ L⁻¹ := hle1 _ (by norm_num)
      have h5 : 2 * L⁻¹ < 1 / C₁ * (K ^ A₁)⁻¹ := by
        rw [one_div, ← mul_inv, ← one_div (C₁ * K ^ A₁), lt_div_iff₀ (mul_pos hC₁ hKA)]
        have e : 2 * L⁻¹ * (C₁ * K ^ A₁) = 2 * C₁ * K ^ A₁ * L⁻¹ := by ring
        rw [e]
        exact hCK
      linarith
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos hA hR)
    rw [hsplit, hKm']
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)))
        = 2 * L ^ (-(40 : ℝ)) * (L ^ (-A₁) * L ^ (-aρ)) := by ring
      _ < 1 / C₁ * (K ^ A₁)⁻¹ * (L ^ (-A₁) * L ^ (-aρ)) := h7
      _ = 1 / C₁ * ((K ^ A₁)⁻¹ * L ^ (-A₁)) * L ^ (-aρ) := by ring
  · have e1 : (K * L) ^ A₁ * L ^ (-A₁) = K ^ A₁ := by
      rw [Real.mul_rpow hK.le hL0.le, mul_assoc, ← Real.rpow_add hL0, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have e2 : L ^ (-aρ) * L ^ (-(40 : ℝ)) = L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h3 : L ^ (-aρ - 37) ≤ L⁻¹ := hle1 _ (by linarith)
    have h4 : 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hCK.le
    have h5 : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL0.le _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    rw [one_mul] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [hsplit]
    calc C₁ * (K * L) ^ A₁ * (2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ))))
        = 2 * C₁ * ((K * L) ^ A₁ * L ^ (-A₁)) * (L ^ (-aρ) * L ^ (-(40 : ℝ))) := by ring
      _ = 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by rw [e1, e2]; ring

/-- The steps of a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`: the step lies in both
correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
theorem tw_scalar_steps {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {𝔪 L K C₁ A₁ aρ : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁) (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ)
    (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L)
    (hmesh : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40)))) :
    ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
          1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
        C₁ * (K * L) ^ A₁ *
            (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
  intro i hi hd
  have hL0 : 0 < L := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hp1, hp2, hp3⟩ := twsp_powers hL hK hC₁ hA₁ haρ h1 h2
  set μ : ℝ := L ^ (-(4 * (A₁ + aρ + 40))) with hμ
  have hμ1 : μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hμ5 : μ ^ (5 / 12 : ℝ) ≤ L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hμ4 : μ ^ (1 / 4 : ℝ) = L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪
  obtain ⟨h3, h4⟩ := twsp_mesh g (1 / 𝔪) hγ hγ1 ω i hi hd hmesh hμ1
  rw [hμ4] at h4
  have h5 : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) ≤ 2 * L ^ (-(A₁ + aρ + 40)) :=
    h3.trans (by linarith)
  refine ⟨lt_of_le_of_lt h5 hp1, lt_of_le_of_lt h5 hp2, ?_⟩
  have hC0 : 0 ≤ C₁ * (K * L) ^ A₁ :=
    mul_nonneg hC₁.le (Real.rpow_nonneg (mul_nonneg hK.le hL0.le) _)
  refine (mul_le_mul_of_nonneg_left h4 hC0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp3 (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))

/-- With stage lengths at least `1` there are at most `t_{k_j} − t_{k_0}` stages before stage
`j`. -/
theorem tw_scalar_stages {n N : ℕ} (g : GridNodes n) (k : ℕ → ℕ) {L₀ : ℝ} (hL₀ : 1 ≤ L₀)
    (h : ∀ j < N, L₀ ≤ gridTime g (k (j + 1)) - gridTime g (k j) ∧
      gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀) :
    ∀ j ≤ N, (j : ℝ) ≤ gridTime g (k j) - gridTime g (k 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := (h j (by omega)).1
    have h2 := ih (by omega)
    push_cast
    linarith

/-! ### The context of the path -/

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The scalar part of (14.2) [wa:ordinary] at the state `d` and the time `s`, with the cap
`𝔪𝔟^{−d/12}` of `J₀`, and `p_{k,x} ≤ C_p` at the integer widths. -/
abbrev Tw_ScalarOK (E 𝔪 𝔟 CP C Δ Cp : ℝ) (m : ℂ) (d : RespData l) (s : ℝ) : Prop :=
  passDiagData_OK (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m)
    ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) s m 𝔟 (Real.log 𝔪)
    (1 / (1 / 𝔪 * m.im) * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp d

/-- The premises of the scalar path of §20 up to the join `j + 1` at one point: the stages, the root
of the start, the scalar tests of the stages `≤ j`, the joins `≤ j + 1` of Proposition 9 [co:jump],
and the bounds of a grid step with a good draw. -/
structure Tw_ScalarRun (E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (N j : ℕ) : Prop where
  hCp : 1 ≤ Cp
  hs : ∀ j ω, (ℰ j ω).IsSymm
  hk : StrictMono k
  hj : j < N
  hkN : k N ≤ n
  hsw : gridTime g (k N) = 60 * Real.log 𝔪
  hL₀ : 1 ≤ L₀
  hlen : ∀ r < N, L₀ ≤ gridTime g (k (r + 1)) - gridTime g (k r) ∧
    gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀
  hroot0 : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome
  htests : ∀ r ≤ j, ω ∈ twScalarTests_family E 𝔪 𝔟 ρ CP C Δ Cp L₀ m g k ℰ r
  hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)
  hact : ∀ r ≤ j + 1, JumpActive' (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
    (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (𝔟 ^ (-bjExp))
  hstep : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ∧
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
          (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
      C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)

/-- The node `i'` of stage `s ≤ j + 1` (the first node for `s = j + 1`), with the scalar part of
(14.2) [wa:ordinary] and the passive bound at the nodes before `i'` and at the incoming states of
the joins `≤ s`. -/
structure Tw_ScalarAt (E 𝔪 𝔟 ρ Δ CP C Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j s i' : ℕ) : Prop where
  hsj : s ≤ j + 1
  hlo : k s ≤ i'
  hhi : i' ≤ k (s + 1)
  hlast : s = j + 1 → i' = k s
  hOrd : ∀ i, k 0 ≤ i → i < i' →
    Tw_ScalarOK E 𝔪 𝔟 CP C Δ Cp m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)
  hOrdP : ∀ r ≤ s, Tw_ScalarOK E 𝔪 𝔟 CP C Δ Cp m (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
    (gridTime g (k r))

/-- The part `[k_r, e]` of stage `r ≤ j` lies in the window and before the stopping index. -/
structure Tw_ScalarSeg (E 𝔪 𝔟 ρ Δ CP C Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j r e : ℕ) : Prop where
  hrj : r ≤ j
  hre : k r ≤ e
  her : e ≤ k (r + 1)
  hen : e ≤ n
  htime : ∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪
  hord : ∀ i, k r ≤ i → i < e → passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i
  hstop : e - k r ≤ stageStop (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A shorter part of a stage. -/
theorem Tw_ScalarSeg.cut {E 𝔪 𝔟 ρ Δ CP C Cp : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {j r e e' : ℕ}
    (S : Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e) (h1 : k r ≤ e') (h2 : e' ≤ e) :
    Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e' :=
  ⟨S.hrj, h1, h2.trans S.her, h2.trans S.hen, fun i hi => S.htime i (hi.trans h2),
    fun i hi hie => S.hord i hi (by omega), (Nat.sub_le_sub_right h2 _).trans S.hstop⟩

/-- The state of the run of stage `r` is a positive solution at every successful node of the
stage, the incoming state of the next join included. -/
theorem tw_scalar_rootState (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r i : ℕ) (hji : k r ≤ i)
    (hij : i ≤ k (r + 1)) (hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) :
    RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω
  rcases hij.lt_or_eq with hlt | heq
  · rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at hsome
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i =
        stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by rw [stageRoot_eq_E, hE]
    have h1 := hrs.2 i ((hk.monotone (Nat.zero_le r)).trans hji) (by rw [hR]; exact hsome)
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i,
      ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at h1
  · subst heq
    rw [stageRunE_eq_pre] at hsome
    have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω (r + 1) =
        stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) := by rw [stagePreRoot_eq_E, hE]
    have h1 := hrs.1 (r + 1) (by rw [hP]; exact hsome)
    rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω (r + 1),
      ← stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω r] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root just after a successful jump is `Y` times the field of the continued state of
Proposition 9 [co:jump]. -/
theorem tw_scalar_post (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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

/-- The jump changes the field by `yu` with `‖u‖_∞ ≤ t`. -/
theorem tw_scalar_jump_nu (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) {t : ℝ}
    (h : JumpOk d ℰ t) (x : Site l) : ‖(jumpState d ℰ t).ν x - d.ν x‖ ≤ |d.y x| * t := by
  unfold jumpState
  rw [dite_eq_left h]
  change ‖d.ν x + (d.y x : ℂ) * h.exists.choose x - d.ν x‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.exists.choose_spec.1 x) (abs_nonneg _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The data of a node of stage `r` under the stop, on the step ball of radius given by `l²`: the
continuation branch, its caps, the positive solution and the sizes of `Q`, `y`, `J₀/𝔪`, the gap of
the Laplacian, and `U_s/2 ≼ 𝒦 ≼ 2U_s`. -/
theorem tw_scalar_bundle {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ}
    (h : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m) (hCp : 1 ≤ Cp) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i) :
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i)
    let ν := stepTestBound_nu H0 E γ ρ ν₀
    let U := stepTestBound_U ((l : ℝ) ^ 2) ρ p
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    let Kd := offConstInv d.Lap
    BranchState' H0 E γ m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      baseBranch H0 E γ m.im ν p = d ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧
      (∃ T, BaseExpand_Prim H0 E γ ν U ((l : ℝ) ^ 2) T) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) ∧ d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧
      0 ≤ d.J 0 / d.m ∧ IsUnit (d.Lap + constProj).det ∧
      (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
      InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) ∧
      FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) ((l : ℝ) ^ 2) ∧
      IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (d.Lap *ᵥ f)) ∧
      LoewnerLe 0 Kd ∧ LoewnerLe ((1 / 2 : ℝ) • stepTestBound_Uref E 𝔪 m (gridTime g i)) Kd ∧
      LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 m (gridTime g i)) := by
  intro γ H0 ν₀ p ν U d Kd
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, h15, h16, h17⟩ :=
    tw_scalar_node hCd hA hbr h hCp g ℰ k ω hs hk r i hji hij ht hord
  exact ⟨h3, h4, h5, ⟨_, h6⟩, h7, h8, fun x => ⟨by linarith [(h9 x).1], by linarith [(h9 x).2]⟩,
    h10, h11, h13, h1, h2.inv, h2.cap, h2.root, h12, h15, h16, h17⟩

/-- On the scalar path every run of a stage up to the stage of the node `i'` succeeds up to `i'`,
and the stopping index of each of these stages lies beyond `i'`. -/
theorem tw_scalar_path {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ C₁ A₁ : ℝ} {m : ℂ}
    (h : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m) {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j s i' : ℕ}
    (R : Tw_ScalarRun E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
    (P : Tw_ScalarAt E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i') :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (r ≤ j → Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r (min (k (r + 1)) i')) := by
  obtain ⟨hCp, hs, hk, hjN, hkN, hsw, -, -, hstart, hts, hjump, -, hstep⟩ := R
  obtain ⟨hsj, hlo, hhi, hlast, hOrd, -⟩ := P
  have hdraw := fun r hr => (hts r hr).1.1
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hi'j : i' ≤ k (j + 1) := by
    rcases hsj.lt_or_eq with h' | h'
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h', h']
  have hi'N : i' ≤ k N := hi'j.trans (hk.monotone (by omega))
  have htime : ∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    hsw ▸ stb_time_mono g (hi.trans hi'N)
  suffices H : ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r from
    ⟨hi'N.trans hkN, htime, fun r hr => ⟨(H r hr).1, fun hrj => ⟨hrj,
      le_min (hk.monotone (Nat.le_succ r)) ((hk.monotone hr).trans hlo), min_le_left _ _,
      (min_le_right _ _).trans (hi'N.trans hkN), fun i hi => htime i (hi.trans (min_le_right _ _)),
      (H r hr).2.1, (H r hr).2.2⟩⟩⟩
  -- one stage from the success at its first node
  have hstage : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome →
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r :=
        by
    intro r hr h0
    have hkr : k r ≤ i' := (hk.monotone hr).trans hlo
    have hkr1 : k r < k (r + 1) := hk (Nat.lt_add_one r)
    have hOK : ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome →
        passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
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
        have hord : ∀ i₂, k r ≤ i₂ → i₂ ≤ i → passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i₂ :=
          fun i₂ h3 h4 => hOK i₂ h3 (by omega) (ih' i₂ h3 h4)
        have hstop : i + 1 - k r ≤
            stageStop (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r :=
          tw_scalar_le_stop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hb := tw_scalar_bundle h hCp g ℰ k ω hs hk r i hi hir (htime i hii.le)
            (hord i hi le_rfl)
        obtain ⟨-, -, hbs, -⟩ := hb
        have hmem : (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ∈
            stepTestBound_U ((l : ℝ) ^ 2) ρ (gridX g (1 / 𝔪) i ω, gridTime g i) := by
          change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            |gridTime g (i + 1) - gridTime g i| < _
          rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
          refine (hstep i hin hd).1.trans_le ?_
          have hl1 : (0 : ℝ) < (l : ℝ) ^ 2 := by
            have : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
            positivity
          have := h.hρ
          have := Real.rpow_le_rpow_of_nonpos hl1 h.hlV (show (-18 : ℝ) ≤ 0 by norm_num)
          gcongr
        have h5 := hbs _ hmem
        obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 (ih' i hi le_rfl)
        rw [hν₀, Option.getD_some] at h5
        rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hi, hν₀, Option.bind_some, h5]
        rfl
    have hsome : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome :=
      fun i hi hle => key i hi hle i hi le_rfl
    refine ⟨hsome, fun i hi hlt => hOK i hi hlt (hsome i hi hlt.le), ?_⟩
    refine tw_scalar_le_stop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [tw_scalar_post E 𝔪 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [tw_scalar_post E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The draws before the stopping index obey the bound of the tests. -/
theorem tw_scalar_draw {E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
    (R : Tw_ScalarRun E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
    (S : Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e) (i : ℕ) (hi : k r ≤ i) (hie : i < e) :
    ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
  (R.htests r S.hrj).1.1 i hi (by have := S.hstop; omega) (by have := S.hen; omega)

end Run

/-- Telescoping along the run of stage `r` from its first node: the change of a tracked observable
is the drift plus the primitive plus the second-order sum of the stage, up to `l^{−6}` times the
elapsed time. -/
def Tw_ScalarTele (C₁ A₁ : ℝ) : Prop :=
  ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m)
    {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
    (_ : Tw_ScalarRun E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
    (_ : Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e),
    ∀ X ∈ baseObs (l := l) 0, ∀ a b : Site l,
      ‖X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e) a b -
          X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) a b -
          scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b -
          gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω (k r) e
            a b -
          scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b‖ ≤
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g e - gridTime g (k r))

/-- The telescoping holds for some constants `C₁ ≥ 1`, `A₁ ≥ 0` of the step bounds. -/
theorem tw_scalar_tele : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ Tw_ScalarTele C₁ A₁ := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := stageRun_tele (4 / 3) (by norm_num) 0
  refine ⟨C₁, A₁, hC₁, hA₁, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ m h g ℰ k ω N j r e R S X hX a b
  have hdr := tw_scalar_draw R S
  obtain ⟨-, hre, her, hen, htime, hord, -⟩ := S
  have hs := R.hs
  have hk := R.hk
  have hstep := fun i hi hie => (R.hstep i (by omega) (hdr i hi hie)).2.1
  have hrem := fun i hi hie => (R.hstep i (by omega) (hdr i hi hie)).2.2
  set γ := 1 / 𝔪 with hγdef
  set F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) with hFdef
  set w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hwdef
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hY0
  have hnode : ∀ i ∈ Finset.Ico (k r) e, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
      (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' (stageBaseE m.im ℰ ω (r + 1)) (gridX g γ i ω)) E
        (remVar γ (gridTime g i)) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) ∧
      InvBound (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)
        (gridX g γ i ω, gridTime g i)) (4 / 3) ∧
      FieldCap (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)
        (gridX g γ i ω, gridTime g i)) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData (stageBaseE m.im ℰ ω (r + 1)) E γ m.im (gridX g γ i ω, gridTime g i)
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)).Lap *ᵥ f)) ∧
      gridTime g i ≤ gridTime g (i + 1) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / C₁ * V ^ (-A₁) * ρ := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have ht := htime i hi2.le
    have hβV := (h.hgap _ (stb_time_nonneg g i) ht).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsome, hinv, hcap, hroot, hlap, -⟩ :=
      tw_scalar_bundle h R.hCp g ℰ k ω hs hk r i hi1 (by omega) ht (hord i hi1 hi2)
    exact ⟨hsome, hβV, hroot, hinv, fun x => (hcap x).trans h.hlV, hlap, stb_time_mono g
        (Nat.le_succ i), hstep i hi1 hi2⟩
  have H := htele l E 𝔪 𝔟 ρ V m g ℰ k ω r (k r) e hs le_rfl hre hen h𝔪0 hY h.hVγ h.hγV h.hVY
    h.hYV h.hlV h.hρ h.hρV hnode X hX a b
  have hfun : ∀ i ∈ Finset.Ico (k r) e, ∀ Z, baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ
      m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i) = F i Z := by
    intro i hi Z
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    exact (stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi1 (by omega) X Z).symm
  have hfun' : ∀ i ∈ Finset.Ico (k r) e, (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E
      γ m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) = F i :=
    fun i hi => funext (hfun i hi)
  have hprim : gridPrimitive g γ (fun i Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E
        γ m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) ω (k r) e =
      gridPrimitive g γ F ω (k r) e := by
    unfold gridPrimitive
    exact Finset.sum_congr rfl fun i hi => by simp only [hfun i hi]
  have hchaos : (∑ i ∈ Finset.Ico (k r) e, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        (w i ⬝ᵥ (stageHess (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) (gridX g γ i ω) a b
            *ᵥ w i) -
          (stageHess (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
            ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) (gridX g γ i ω)
              a b).trace)) = scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b :=
    Finset.sum_congr rfl fun i hi => by rw [hfun' i hi]
  have hdrift : (∑ i ∈ Finset.Ico (k r) e, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM γ (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g γ i ω, gridTime g i) a b) =
      scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b := rfl
  dsimp only at H
  rw [hdrift, hprim, hchaos] at H
  refine H.trans ?_
  have hsum : ∑ i ∈ Finset.Ico (k r) e, (gridTime g (i + 1) - gridTime g i) =
      gridTime g e - gridTime g (k r) := stb_tele (fun i => gridTime g i) hre
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    hrem i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2

/-- The powers of `𝔟` and of `l²` that bound the single errors are at most `𝔟^{−d/100}`. -/
theorem tw_scalar_beta {𝔟 L : ℝ} (h𝔟 : 1 < 𝔟) (h𝔟L : 𝔟 ≤ L) :
    𝔟 ^ (-(dExp / 24)) ≤ 𝔟 ^ (-(dExp / 100)) ∧ tStar 𝔟 ≤ 𝔟 ^ (-(dExp / 100)) ∧
      0 ≤ tStar 𝔟 ∧ ∀ e : ℝ, e ≤ -1 → L ^ e ≤ 𝔟 ^ (-(dExp / 100)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hL1 : 1 ≤ L := h𝔟.le.trans h𝔟L
  refine ⟨Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [dExp]), ?_, ?_, fun e he => ?_⟩
  · unfold tStar
    exact Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [bcExp, kwExp, dExp])
  · unfold tStar
    exact Real.rpow_nonneg h𝔟0.le _
  · have h1 : L ^ e ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 he
    rw [Real.rpow_neg_one] at h1
    have h2 : L⁻¹ ≤ 𝔟⁻¹ := inv_anti₀ h𝔟0 h𝔟L
    have h3 : 𝔟⁻¹ ≤ 𝔟 ^ (-(dExp / 100)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [dExp])
    exact h1.trans (h2.trans h3)

/-! ### The field line -/

/-- The drift of a diagonal entry of `ν` at a node of a stage is at most
`(3/2)C(1 + log l)𝔟^{−d/24}`. -/
private theorem twsp_node_field : ∃ Cord : ℝ, 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ}
      (_ : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m) (_ : 1 ≤ Cp) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r i : ℕ, k r ≤ i → i < k (r + 1) → gridTime g i ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i → ∀ x : Site l,
      ‖genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal d.ν) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g (1 / 𝔪) i ω, gridTime g i) x x‖ ≤
        3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) := by
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  refine ⟨Cord, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp m h hCp g ℰ k ω hs hk r i hji hij ht hord x
  have hY0 : 0 < m.im := h.hY0
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨hst, hbd, -, -, hRSd, hQ, hy, hε, -⟩ :=
    tw_scalar_bundle h hCp g ℰ k ω hs hk r i hji hij ht hord
  have hv := (Hord l _ hRSd hQ (1 / 2) le_rfl (fun x => by
    constructor <;> linarith [(hy x).1, (hy x).2])).1 x
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
  have hfun : (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀ q x x) =
      fun q => ν q x / (m.im : ℂ) := by
    funext q
    simp only [baseObsFn, baseData, diagonal_apply_eq, hν, stepTestBound_nu]
  obtain ⟨-, -, -, -, hbr, hpU, -, -⟩ := hst
  have h2 : ContDiffAt ℝ 2 (fun Z => ν (Z, p.2) x) p.1 := by
    have h3 : ContDiffAt ℝ 3 ν p := hbr.2.1.contDiffAt (hbr.1.mem_nhds hpU)
    have h4 : ContDiffAt ℝ 3 (fun Z => ν (Z, p.2)) p.1 :=
      h3.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    exact (contDiffAt_pi.1 h4 x).of_le (by norm_num)
  have hgen : gen (1 / 𝔪) (fun q => ν q x / (m.im : ℂ)) p =
      gen (1 / 𝔪) (fun q => ν q x) p / (m.im : ℂ) := by
    have h5 : (fun Z => ν (Z, p.2) x / (m.im : ℂ)) =
        fun Z => ((m.im : ℂ))⁻¹ • ν (Z, p.2) x := by
      funext Z
      rw [smul_eq_mul, div_eq_inv_mul]
    have h6 : iteratedFDeriv ℝ 2 (fun Z => ((m.im : ℂ))⁻¹ • ν (Z, p.2) x) p.1 =
        ((m.im : ℂ))⁻¹ • iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 :=
      iteratedFDeriv_const_smul_apply' h2
    unfold gen
    rw [deriv_div_const, h5, h6]
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hst' := (tw_scalar_bundle h hCp g ℰ k ω hs hk r i hji hij ht hord).1
  have hco := (baseBranch_coeff hst' x x).2
  rw [← hH0, ← hν₀, ← hν, ← hp, hbd] at hco
  have hyx : d.y x = (ν p x).im / m.im := by
    change (d.ν x).im = _
    have h6 : d.ν x = ν p x / (m.im : ℂ) := by
      rw [← hbd]
      rfl
    rw [h6, Complex.div_ofReal_im]
  have hval : genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀) p x x =
      (d.y x : ℂ) * d.v x := by
    change gen (1 / 𝔪) (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀ q x x) p
      = _
    rw [hfun, hgen, hco, hyx]
    push_cast
    ring
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hyb : |d.y x| ≤ 3 / 2 := by
    have := hy x
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩
  have hsq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
    refine (Real.sqrt_le_sqrt hε).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
    ring_nf
  have hlog : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  exact mul_le_mul hyb (hv.trans (mul_le_mul_of_nonneg_left hsq
    (mul_nonneg hCord.le (by linarith)))) (norm_nonneg _) (by norm_num)

/-- The telescoping of a diagonal entry of `ν` along a stage:
`‖Δν_x‖ ≤ ((3/2)C(1 + log l)𝔟^{−d/24} + l^{−6})(t_e − t_{k_r}) + 𝔟^{−d/100} + l^{−8}`. -/
private theorem twsp_field_stage {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) :
    ∃ Cord : ℝ, 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
      (_ : Tw_ScalarRun E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
      (_ : Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e) (x : Site l),
      ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).ν x -
          (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x‖ ≤
        (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) *
            (gridTime g e - gridTime g (k r)) +
          (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) := by
  obtain ⟨Cord, hCord, hnode⟩ := twsp_node_field
  refine ⟨Cord, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ m h g ℰ k ω N j r e R S x
  have htest := (R.htests r S.hrj).1
  have htele' := htele l h R S
  obtain ⟨-, hre, her, hen, htime, hord, hstop⟩ := S
  have hXmem : (fun d : RespData l => diagonal d.ν) ∈ baseObs (l := l) 0 := Or.inl rfl
  have htel := htele' _ hXmem x x
  have hprim := htest.2.1 (fun _ d => diagonal d.ν)
    (by simp [twScalarTests_obs]) (k r) e le_rfl hre (by omega)
  have hchaos : ‖scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x‖ ≤
      ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) :=
    htest.2.2 (fun _ d => diagonal d.ν)
      (by simp [twScalarTests_obs]) (k r) e le_rfl hre (by omega) x x
  have hprim' : ‖gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal d.ν)) ω (k r) e x x‖ ≤ 𝔟 ^ (-(dExp / 100)) :=
    (tw_scalar_entry_le_opNorm _ x x).trans hprim
  have hdrift : ‖scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x‖ ≤
      3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) *
        (gridTime g e - gridTime g (k r)) := by
    unfold scalarField_drift
    refine (norm_sum_le _ _).trans ?_
    rw [← stb_tele (fun i => gridTime g i) hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have h0i : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0i,
      mul_comm (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))))]
    refine mul_le_mul_of_nonneg_left ?_ h0i
    exact hnode l h R.hCp g ℰ k ω R.hs R.hk r i hi1 (by omega) (htime i (by omega))
        (hord i hi1 hi2) x
  simp only [diagonal_apply_eq] at htel
  have htri : ∀ z a b c : ℂ, ‖z‖ ≤ ‖z - a - b - c‖ + ‖a‖ + ‖b‖ + ‖c‖ := by
    intro z a b c
    have e : z = (z - a - b - c) + a + b + c := by ring
    calc ‖z‖ = ‖(z - a - b - c) + a + b + c‖ := by rw [← e]
      _ ≤ _ := norm_add₄_le
  refine (htri _ (scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x)
    (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal d.ν)) ω (k r) e x x)
    (scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x)).trans ?_
  rw [add_mul]
  linarith

/-- Induction over the stages of the prefix: the start bound, then a jump and a stage step for
every stage. -/
private theorem twsp_induct (s : ℕ) (A B P : ℕ → ℂ) (τ σ : ℕ → ℝ) (c : ℂ) {δ₀ J a b : ℝ}
    (hP0 : ‖P 0 - c‖ ≤ δ₀) (hP : ∀ r < s, P (r + 1) = B r ∧ σ r = τ (r + 1))
    (hj : ∀ r ≤ s, ‖A r - P r‖ ≤ J) (hst : ∀ r ≤ s, ‖B r - A r‖ ≤ a * (σ r - τ r) + b) :
    ∀ r ≤ s, ‖B r - c‖ ≤ δ₀ + a * (σ r - τ 0) + (J + b) * (r + 1) := by
  have htri : ∀ z u v w : ℂ, ‖z - w‖ ≤ ‖z - u‖ + ‖u - v‖ + ‖v - w‖ := by
    intro z u v w
    have e : z - w = (z - u) + (u - v) + (v - w) := by ring
    rw [e]
    exact norm_add₃_le
  intro r
  induction r with
  | zero =>
    intro hr
    have h1 := hj 0 hr
    have h2 := hst 0 hr
    have h4 := htri (B 0) (A 0) (P 0) c
    push_cast
    linarith
  | succ r ih =>
    intro hr
    have h0 := ih (by omega)
    obtain ⟨e1, e2⟩ := hP r (by omega)
    have h1 := hj (r + 1) hr
    have h2 := hst (r + 1) hr
    have h4 := htri (B (r + 1)) (A (r + 1)) (P (r + 1)) c
    have h5 : ‖P (r + 1) - c‖ ≤ δ₀ + a * (τ (r + 1) - τ 0) + (J + b) * (r + 1) := by
      rw [e1, ← e2]
      exact h0
    push_cast
    nlinarith

/-- The field line along the path: `‖ν − m/Y‖_∞ ≤ δ₀ + ε` at the state of stage `s` at the node
`i'`, where `δ₀` bounds the start and `ε` the drift over the window and the jumps and tests of its
stages. -/
theorem tw_scalar_field_path {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) :
    ∃ Cord : ℝ, 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ δ₀ ε : ℝ} {m : ℂ}
      (_ : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j s i' : ℕ}
      (_ : Tw_ScalarRun E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
      (_ : Tw_ScalarAt E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i'),
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ δ₀) →
      𝔟 ≤ (l : ℝ) ^ 2 →
      (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) *
          (60 * Real.log 𝔪) +
        (3 / 2 * tStar 𝔟 + (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))) *
          (60 * Real.log 𝔪 + 1) ≤ ε →
      ∀ x, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').ν x - m / (m.im : ℂ)‖ ≤ δ₀ + ε := by
  obtain ⟨Cord, hCord, hstage⟩ := twsp_field_stage htele
  refine ⟨Cord, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ δ₀ ε m h g ℰ k ω N j s i' R P hfield0 h𝔟L
    hsmall x
  obtain ⟨hi'n, htime, hpath⟩ := tw_scalar_path h R P
  have hNT := tw_scalar_stages g k R.hL₀ R.hlen N le_rfl
  rw [R.hsw] at hNT
  have hNT' : (N : ℝ) ≤ 60 * Real.log 𝔪 := by linarith [stb_time_nonneg g (k 0)]
  have hs := R.hs
  have hk := R.hk
  have hj := R.hj
  have hjump := R.hjump
  obtain ⟨hsj, hlo, hhi, hlast, -, hOrdP⟩ := P
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have hY0 : 0 < m.im := h.hY0
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := lt_trans (by linarith) (lt_of_lt_of_le h𝔟1 h𝔟L)
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβ
  obtain ⟨-, -, htS0, -⟩ := tw_scalar_beta h𝔟1 h𝔟L
  have hβ0 : 0 ≤ β := Real.rpow_nonneg (by linarith) _
  set aF : ℝ := 3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ)) with haF
  set bF : ℝ := β + L ^ (-(4 : ℝ)) with hbF
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have haF0 : 0 ≤ aF := by
    have h1 : 0 ≤ 𝔟 ^ (-(dExp / 24)) := Real.rpow_nonneg (by linarith) _
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hCord.le (by linarith)) h1)) (Real.rpow_nonneg hL0.le _)
  have hbF0 : 0 ≤ 3 / 2 * tStar 𝔟 + bF :=
    add_nonneg (mul_nonneg (by norm_num) htS0) (add_nonneg hβ0 (Real.rpow_nonneg hL0.le _))
  have hker : ∀ r ≤ s, k r ≤ min (k (r + 1)) i' := fun r hr =>
    le_min (hk.monotone (Nat.le_succ r)) ((hk.monotone hr).trans hlo)
  have hjumpb : ∀ r ≤ s, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x -
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).ν x‖ ≤ 3 / 2 * tStar 𝔟 := by
    intro r hr
    have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome := by
      cases r with
      | zero => exact R.hroot0
      | succ r =>
        rw [← stageRunE_eq_pre]
        exact (hpath r (by omega)).1 _ (hk.monotone (Nat.le_succ r))
          (le_min le_rfl ((hk.monotone hr).trans hlo))
    have hp := tw_scalar_post E 𝔪 𝔟 ρ m g ℰ k ω r hroot (hjump r (by omega))
    have e1 : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x =
        (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := by
      simp only [stageRunDataE, hp, Option.getD_some, baseData]
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hY0.ne')]
    rw [e1]
    refine (tw_scalar_jump_nu _ _ (hjump r (by omega)) x).trans ?_
    have hy := abs_le.1 ((tw_scalar_y hY0 (hOrdP r hr).1.1 x).trans h.hΔ)
    have hyb : |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x| ≤ 3 / 2 :=
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mul_le_mul_of_nonneg_right hyb htS0
  have hst' : ∀ r ≤ s,
      ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')).ν x -
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x‖ ≤
      aF * (gridTime g (min (k (r + 1)) i') - gridTime g (k r)) + bF := by
    intro r hr
    rcases (hker r hr).eq_or_lt with h0 | h0
    · rw [← h0, sub_self, norm_zero, sub_self, mul_zero, zero_add]
      exact add_nonneg hβ0 (Real.rpow_nonneg hL0.le _)
    have hrj : r ≤ j := by
      by_contra hc
      have hrs : r = s := by omega
      have h1 := hlast (by omega)
      rw [← hrs] at h1
      have h2 := min_le_right (k (r + 1)) i'
      omega
    exact hstage l h R ((hpath r hr).2 hrj) x
  have hind := twsp_induct s
    (fun r => (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x)
    (fun r => (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')).ν x)
    (fun r => (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).ν x)
    (fun r => gridTime g (k r)) (fun r => gridTime g (min (k (r + 1)) i'))
    (m / (m.im : ℂ)) (hfield0 x)
    (fun r hr => by
      have e : min (k (r + 1)) i' = k (r + 1) :=
        min_eq_left ((hk.monotone hr).trans hlo)
      rw [e]
      exact ⟨by rw [stageRunDataE_eq_pre], rfl⟩)
    hjumpb hst' s le_rfl
  have hes : min (k (s + 1)) i' = i' := min_eq_right hhi
  rw [hes] at hind
  have hsN : (s : ℝ) + 1 ≤ 60 * Real.log 𝔪 + 1 := by
    have : (s : ℝ) ≤ N := by exact_mod_cast le_trans hsj hj
    linarith
  have h1 : aF * (gridTime g i' - gridTime g (k 0)) ≤ aF * (60 * Real.log 𝔪) :=
    mul_le_mul_of_nonneg_left (by
      linarith [htime i' le_rfl, stb_time_nonneg g (k 0)]) haF0
  have h2 := mul_le_mul_of_nonneg_left hsN hbF0
  linarith

end Anderson2D.PathWarm
