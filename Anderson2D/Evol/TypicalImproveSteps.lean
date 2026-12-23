module

public import Anderson2D.Evol.TypicalStop
public import Anderson2D.Evol.HighStep
public import Anderson2D.Evol.HighBarrier
public import Anderson2D.Evol.BranchStep
public import Anderson2D.Grid.Scalar

/-!
# Steps of the improvement of the non-column tests of §13.6

Tools for the improvement after (13.24) of §13.6: the scales of Lemma 2 in the window, the Ward
identities at a positive root and the row sums of `𝒫^♮`, left Riemann sums of `e^{−ps}` along the
nodes, a discrete Grönwall bound, union bounds for families of grid martingales and chaoses, and
the one-step expansion of `Z'_i` of §13.5 along the continuation step with its predictable
coefficients.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The scales of Lemma 2 in the window -/

/-- Lemma 2 [fr:root] in the window: for large `𝔪`, `c_Y log 𝔪 ≤ Y ≤ log 𝔪` with
`c_Y = min(a_E, 1)/(4π)`, and `|Re m| ≤ 1/2`. -/
theorem typicalImproveSteps_window (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧
    ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    min aE 1 / (4 * Real.pi) * Real.log 𝔪 ≤ m.im ∧ m.im ≤ Real.log 𝔪 ∧ |m.re| ≤ 1 / 2 := by
  obtain ⟨𝔪c, hcen⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  set a' := min aE 1 with ha'
  have ha'0 : 0 < a' := lt_min haE one_pos
  have ha'E : a' ≤ aE := min_le_left _ _
  have ha'1 : a' ≤ 1 := min_le_right _ _
  refine ⟨max (max 𝔪c (Real.exp (5 + 2 * Real.pi / a'))) 1, le_max_right _ _, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm
  have hpi := Real.pi_gt_three
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪e : Real.exp (5 + 2 * Real.pi / a') ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪e
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hΛ : 5 + 2 * Real.pi / a' ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (5 + 2 * Real.pi / a')]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  obtain ⟨-, hY2, hre, -⟩ := (hcen 𝔪 h𝔪c l hl E hE).2 m hm
  set Λ := Real.log 𝔪 with hΛdef
  set h := freeHeight E (1 / 𝔪) with hh
  have hEγ : 0 < |E| + 1 / 𝔪 := by positivity
  have hh_up : h ≤ Real.log 16 + Λ := by
    have h2 : 16 / (|E| + 1 / 𝔪) ≤ 16 * 𝔪 := by
      rw [div_le_iff₀ hEγ]
      have : 1 ≤ 𝔪 * (|E| + 1 / 𝔪) := by
        rw [mul_add, mul_one_div_cancel h𝔪pos.ne']
        nlinarith [abs_nonneg E]
      nlinarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) h𝔪pos.ne'] at h3
    exact h3
  have hh_low : a' * Λ ≤ h := by
    have h1 : |E| ≤ 𝔪 ^ (-a') :=
      hE.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith))
    have h2 : 1 / 𝔪 ≤ 𝔪 ^ (-a') := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    have hp1 : 𝔪 ^ a' * 𝔪 ^ (-a') = 1 := by
      rw [← Real.rpow_add h𝔪pos]
      simp
    have hp2 : 0 < 𝔪 ^ a' := Real.rpow_pos_of_pos h𝔪pos a'
    have h3 : 𝔪 ^ a' ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hEγ]
      nlinarith
    have h4 := Real.log_le_log hp2 h3
    rw [Real.log_rpow h𝔪pos] at h4
    exact h4
  have h16 : Real.log 16 ≤ 15 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
    linarith
  obtain ⟨hYl, hYu⟩ := abs_le.mp hY2
  have hYlow : a' / (4 * Real.pi) * Λ ≤ m.im := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hpa : 0 < 2 * Real.pi / a' := by positivity
  have hYup : m.im ≤ Λ := by nlinarith
  refine ⟨hYlow, hYup, ?_⟩
  have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re - E = 1 / 𝔪 * m.re := by simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 𝔪)] at hre
  have h0 : (0 : ℝ) < 1 / 𝔪 := by positivity
  have : 1 / 𝔪 * |m.re| ≤ 1 / 𝔪 * (1 / 2) := by linarith
  exact le_of_mul_le_mul_left this h0

/-! ### The Ward identities at a positive root and the row sums of `𝒫^♮` -/

/-- The Ward identities (5.11) at a positive root of a real symmetric `H` with no gap: `c > 0`,
`C` symmetric and `∑_b|C_ab|² = 𝔪c_a`. -/
theorem typicalImproveSteps_wardC {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e := congrFun (congrFun hskew' a) a
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul,
      Matrix.mul_apply] at e
    have e2 : ∑ b, d.C a b * d.Cᴴ b a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    rw [e2] at e
    generalize (∑ b, ‖d.C a b‖ ^ 2) = r at e ⊢
    have e3 := congrArg Complex.im e
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im] at e3
    simp [Complex.mul_im] at e3
    rw [← hdiag a]
    linarith
  exact ⟨hmass, hsym, hrow⟩

/-- The Ward identity at a positive root `ν` of (4.2) for `H = H₀ + diag Z` at width `β > 0`, with
`G = (H − E − β diag ν)⁻¹`: `G` is symmetric and `Im ν_a = β∑_b|G_ab|² Im ν_b`. -/
theorem typicalImproveSteps_ward {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ} (hβ : 0 < β)
    (hν : IsPositiveRoot (respHam Z) E β ν) :
    (∀ a b, (fieldPencil (respHam Z) E β ν)⁻¹ b a = (fieldPencil (respHam Z) E β ν)⁻¹ a b) ∧
      ∀ a, (ν a).im = β * ∑ b, ‖(fieldPencil (respHam Z) E β ν)⁻¹ a b‖ ^ 2 * (ν b).im := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hGdef
  let d : RespData l := ⟨1, β, G, ν⟩
  have hd : d.G = (fieldPencil (respHam Z) E d.β d.ν)⁻¹ := rfl
  obtain ⟨-, -, hrow⟩ := typicalImproveSteps_wardC (gen_herm Z) (gen_real Z) d one_pos hβ hν hd
  have hy : ∀ a, 0 < (ν a).im := hν.2.2
  refine ⟨fun a b => root_resolvent_symm (gen_herm Z) (gen_real Z) hν.1 a b, fun a => ?_⟩
  have hC : ∀ b, ‖d.C a b‖ ^ 2 = β ^ 2 * (ν a).im * (‖G a b‖ ^ 2 * (ν b).im) := fun b => by
    simp only [d, RespData.C, RespData.y, of_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
    ring
  have h := hrow a
  simp only [hC] at h
  rw [← Finset.mul_sum] at h
  have hm : d.m * d.mass a = β * (ν a).im ^ 2 := by
    simp only [d, RespData.mass, RespData.h, RespData.y]
    ring
  rw [hm] at h
  have hpos : 0 < β * (ν a).im := mul_pos hβ (hy a)
  have : β * (ν a).im * (β * ∑ b, ‖G a b‖ ^ 2 * (ν b).im) = β * (ν a).im * (ν a).im := by
    linear_combination h
  exact (mul_left_cancel₀ hpos.ne' this).symm

/-- The row sums of `𝒫^♮ = β|G|^{∘2}` at a positive root with `Im ν ∈ [Y(1 − x), Y(1 + x)]`,
`0 ≤ x ≤ 1/3`: `β∑_j|G_ij|² ≤ (1 + x)/(1 − x) ≤ 1 + 3x` (Ward). -/
theorem typicalImproveSteps_rowSum {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ} (hβ : 0 < β)
    (hν : IsPositiveRoot (respHam Z) E β ν) {Y x : ℝ} (hY : 0 < Y) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 3) (hν' : ∀ j, Y * (1 - x) ≤ (ν j).im ∧ (ν j).im ≤ Y * (1 + x)) (i : Site l) :
    β * ∑ j, ‖(fieldPencil (respHam Z) E β ν)⁻¹ i j‖ ^ 2 ≤ 1 + 3 * x := by
  obtain ⟨-, hw⟩ := typicalImproveSteps_ward hβ hν
  set S := β * ∑ j, ‖(fieldPencil (respHam Z) E β ν)⁻¹ i j‖ ^ 2 with hS
  have hS0 : 0 ≤ S := mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlow : S * (Y * (1 - x)) ≤ (ν i).im := by
    rw [hw i, hS, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hβ.le
    exact mul_le_mul_of_nonneg_left (hν' j).1 (sq_nonneg _)
  have h1 : S * (Y * (1 - x)) ≤ Y * (1 + x) := hlow.trans (hν' i).2
  have h2 : S * (1 - x) ≤ 1 + x := by
    have : Y * (S * (1 - x)) ≤ Y * (1 + x) := by linarith
    exact le_of_mul_le_mul_left this hY
  nlinarith

/-! ### Node times and Riemann sums -/

/-- The node times along `ℕ`: `0 ≤ s_j ≤ s_n`, `0 ≤ s_{j+1} − s_j ≤ δ_g`, and the steps vanish
from `j = n` on. -/
theorem typicalImproveSteps_time {n : ℕ} (g : GridNodes n) (j : ℕ) :
    0 ≤ gridTime g j ∧ gridTime g j ≤ g.time (Fin.last n) ∧
      0 ≤ gridTime g (j + 1) - gridTime g j ∧ gridTime g (j + 1) - gridTime g j ≤ g.mesh ∧
      (n ≤ j → gridTime g (j + 1) = gridTime g j) := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → gridTime g a ≤ gridTime g b := fun {a b} hab => by
    simp only [gridTime]
    refine g.strictMono.monotone ?_
    rw [Fin.mk_le_mk]
    exact min_le_min_right n hab
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  have hmesh0 : 0 ≤ g.mesh := Real.iSup_nonneg fun k =>
    sub_nonneg.mpr (g.strictMono.monotone (Fin.castSucc_le_succ k))
  have hlast : gridTime g j ≤ g.time (Fin.last n) := by
    simp only [gridTime]
    exact g.strictMono.monotone (Fin.le_last _)
  have hstop : n ≤ j → gridTime g (j + 1) = gridTime g j := fun hj => by
    simp only [gridTime]
    congr 2
    omega
  refine ⟨h0 ▸ hmono (Nat.zero_le j), hlast, sub_nonneg.mpr (hmono (Nat.le_succ j)), ?_, hstop⟩
  by_cases hj : j < n
  · have e := gridTime_succ_sub g ⟨j, hj⟩
    simp only at e
    rw [e]
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove ⟨j, hj⟩
  · rw [hstop (not_lt.mp hj), sub_self]
    exact hmesh0

/-- A left Riemann sum of `e^{−ps}` along the nodes, `p > 0`:
`∑_{j<k}(s_{j+1} − s_j)e^{−ps_j} ≤ e^{pδ_g}/p`. -/
theorem typicalImproveSteps_riemann {n : ℕ} (g : GridNodes n) {p : ℝ} (hp : 0 < p) (k : ℕ) :
    ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
      Real.exp (-(p * gridTime g j)) ≤ Real.exp (p * g.mesh) / p := by
  have hstep : ∀ j, (gridTime g (j + 1) - gridTime g j) * Real.exp (-(p * gridTime g j)) ≤
      Real.exp (p * g.mesh) / p *
        (Real.exp (-(p * gridTime g j)) - Real.exp (-(p * gridTime g (j + 1)))) := by
    intro j
    obtain ⟨-, -, hΔ0, hΔm, -⟩ := typicalImproveSteps_time g j
    set Δ := gridTime g (j + 1) - gridTime g j with hΔ
    set e := Real.exp (-(p * gridTime g j)) with he
    have he0 : 0 < e := Real.exp_pos _
    have hnext : Real.exp (-(p * gridTime g (j + 1))) = e * Real.exp (-(p * Δ)) := by
      rw [he, ← Real.exp_add]
      congr 1
      rw [hΔ]
      ring
    rw [hnext]
    have hu : p * Δ * Real.exp (-(p * Δ)) ≤ 1 - Real.exp (-(p * Δ)) := by
      have h1 := Real.add_one_le_exp (p * Δ)
      have h2 : Real.exp (p * Δ) * Real.exp (-(p * Δ)) = 1 := by
        rw [← Real.exp_add]
        simp
      have h3 := Real.exp_pos (-(p * Δ))
      nlinarith
    have hm : Real.exp (-(p * g.mesh)) ≤ Real.exp (-(p * Δ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hm2 : Real.exp (p * g.mesh) * Real.exp (-(p * g.mesh)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hpos := Real.exp_pos (p * g.mesh)
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    have key : Δ * p ≤ Real.exp (p * g.mesh) * (1 - Real.exp (-(p * Δ))) := by
      have h4 : Δ * p * Real.exp (-(p * g.mesh)) ≤ 1 - Real.exp (-(p * Δ)) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ p * Δ)
        nlinarith
      calc Δ * p = Δ * p * (Real.exp (p * g.mesh) * Real.exp (-(p * g.mesh))) := by
            rw [hm2, mul_one]
        _ = Real.exp (p * g.mesh) * (Δ * p * Real.exp (-(p * g.mesh))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hpos.le
    have := mul_le_mul_of_nonneg_left key he0.le
    nlinarith
  calc _ ≤ ∑ j ∈ Finset.range k, Real.exp (p * g.mesh) / p *
        (Real.exp (-(p * gridTime g j)) - Real.exp (-(p * gridTime g (j + 1)))) :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = Real.exp (p * g.mesh) / p *
        (Real.exp (-(p * gridTime g 0)) - Real.exp (-(p * gridTime g k))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => Real.exp (-(p * gridTime g j)))]
    _ ≤ Real.exp (p * g.mesh) / p := by
        have h0 : gridTime g 0 = 0 := by
          simp only [gridTime, Nat.zero_min]
          exact g.time_zero
        rw [h0, mul_zero, neg_zero, Real.exp_zero]
        have := Real.exp_pos (-(p * gridTime g k))
        have hc : 0 ≤ Real.exp (p * g.mesh) / p := by positivity
        nlinarith

/-! ### A discrete Grönwall bound -/

/-- The recursion `F_{j+1} ≤ (1 + xΔ_j)F_j + e_j` for `j < K`, with `x, Δ_j, e_j, F_0 ≥ 0`,
gives `F_K ≤ (F_0 + ∑_{j<K}e_j)exp(x∑_{j<K}Δ_j)`. -/
theorem typicalImproveSteps_gronwall (F Δ e : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hΔ : ∀ j, 0 ≤ Δ j) (he : ∀ j, 0 ≤ e j) (hF0 : 0 ≤ F 0) (K : ℕ)
    (hstep : ∀ j < K, F (j + 1) ≤ (1 + x * Δ j) * F j + e j) :
    F K ≤ (F 0 + ∑ j ∈ Finset.range K, e j) *
      Real.exp (x * ∑ j ∈ Finset.range K, Δ j) := by
  have hP1 : ∀ k, 1 ≤ ∏ j ∈ Finset.range k, (1 + x * Δ j) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (by nlinarith [hΔ k])
  have hind : ∀ k ≤ K, F k ≤ (F 0 + ∑ j ∈ Finset.range k, e j) *
      ∏ j ∈ Finset.range k, (1 + x * Δ j) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      have hxΔ : 0 ≤ 1 + x * Δ k := by nlinarith [hΔ k]
      have hDb : 0 ≤ e k := he k
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have h3 : e k ≤ e k * ((∏ j ∈ Finset.range k, (1 + x * Δ j)) * (1 + x * Δ k)) :=
        le_mul_of_one_le_right hDb (one_le_mul_of_one_le_of_one_le (hP1 k) (by nlinarith [hΔ k]))
      calc F (k + 1) ≤ (1 + x * Δ k) * F k + e k := h2
        _ ≤ (1 + x * Δ k) * ((F 0 + ∑ j ∈ Finset.range k, e j) *
            ∏ j ∈ Finset.range k, (1 + x * Δ j)) + e k :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hxΔ) le_rfl
        _ ≤ _ := by nlinarith
  have hprod : ∏ j ∈ Finset.range K, (1 + x * Δ j) ≤ Real.exp (x * ∑ j ∈ Finset.range K, Δ j) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => by nlinarith [hΔ j]) fun j _ => by
      have := Real.add_one_le_exp (x * Δ j)
      linarith
  have hA : 0 ≤ F 0 + ∑ j ∈ Finset.range K, e j :=
    add_nonneg hF0 (Finset.sum_nonneg fun j _ => he j)
  exact (hind K le_rfl).trans (mul_le_mul_of_nonneg_left hprod hA)

/-! ### Union bounds for families of grid martingales and chaoses -/

section Families

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Two-sided maximal inequality for a finite family of predictable Gaussian sums with a common
deterministic bracket cap `σ²`: some member reaches `|M_k| ≥ r` at some node `k ≤ n` with
probability at most `2|κ|e^{−r²/(2σ²)}`. -/
theorem typicalImproveSteps_mart (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {κ : Type} [Fintype κ]
    (a : κ → ℕ → GridSpace (Site l) n Ωs → Site l → ℝ)
    (ha : ∀ c j, Measurable[gridPast j] (a c j)) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ c ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a c j ω y ^ 2 ≤ σ ^ 2) :
    (gridMeasure P).real {ω | ∃ c, ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k,
        Real.sqrt (g.stepVarN γ j) * ∑ y, a c j ω y * drawAt ω j y|} ≤
      2 * Fintype.card κ * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set e := Real.exp (-r ^ 2 / (2 * σ ^ 2)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hone : ∀ (b : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ),
      (∀ j, Measurable[gridPast j] (b j)) →
      (∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, b j ω y ^ 2 ≤ σ ^ 2) →
      (gridMeasure P).real {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        Real.sqrt (g.stepVarN γ j) * ∑ y, b j ω y * drawAt ω j y} ≤ e := by
    intro b hb hcb
    have h := grid_scalar_maximal P g hγ b hb (fun _ _ _ => (1 : ℝ))
      (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl) (fun _ _ _ => rfl) hσ hr hcb
    simp only [one_mul] at h
    exact ENNReal.toReal_le_of_le_ofReal he0 h
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ c, ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k,
      Real.sqrt (g.stepVarN γ j) * ∑ y, a c j ω y * drawAt ω j y|} ⊆
      ⋃ c, ({ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        Real.sqrt (g.stepVarN γ j) * ∑ y, a c j ω y * drawAt ω j y} ∪
        {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
          Real.sqrt (g.stepVarN γ j) * ∑ y, (-a c j ω y) * drawAt ω j y}) := by
    intro ω hω
    obtain ⟨c, k, hk, hle⟩ := hω
    refine Set.mem_iUnion.2 ⟨c, ?_⟩
    rcases le_abs'.mp hle with h | h
    · right
      refine ⟨k, hk, ?_⟩
      have e1 : ∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN γ j) *
          ∑ y, (-a c j ω y) * drawAt ω j y = -∑ j ∈ Finset.range k,
            Real.sqrt (g.stepVarN γ j) * ∑ y, a c j ω y * drawAt ω j y := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e1]
      linarith
    · left
      exact ⟨k, hk, h⟩
  calc _ ≤ (gridMeasure P).real (⋃ c, ({ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        Real.sqrt (g.stepVarN γ j) * ∑ y, a c j ω y * drawAt ω j y} ∪
        {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
          Real.sqrt (g.stepVarN γ j) * ∑ y, (-a c j ω y) * drawAt ω j y})) :=
        measureReal_mono hsub
    _ ≤ ∑ c, (gridMeasure P).real ({ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        Real.sqrt (g.stepVarN γ j) * ∑ y, a c j ω y * drawAt ω j y} ∪
        {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
          Real.sqrt (g.stepVarN γ j) * ∑ y, (-a c j ω y) * drawAt ω j y}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _c : κ, (e + e) := by
        refine Finset.sum_le_sum fun c _ => (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
        · exact hone (a c) (ha c) (hcap c)
        · refine hone (fun j ω y => -a c j ω y) (fun j => (ha c j).neg) fun ω => ?_
          simpa only [neg_sq] using hcap c ω
    _ = 2 * Fintype.card κ * e := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Union bound for a finite family of predictable Gaussian chaoses with entries at most `h`:
some member reaches `|∑_{j<k}v_j(g_jᵀH_jg_j − tr H_j)| ≥ r` at some node `k ≤ n` with probability
at most `|κ|·12V⁴h²(∑_jv_j²)/r²`, `V = l²`. -/
theorem typicalImproveSteps_chaos (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ h r : ℝ} (hr : 0 < r) {κ : Type} [Fintype κ]
    (H : κ → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hHm : ∀ c j, Measurable[gridPast j] (H c j)) (hcap : ∀ c j ω a b, |H c j ω a b| ≤ h) :
    (gridMeasure P).real {ω | ∃ c, ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H c j ω *ᵥ drawAt ω j) - Matrix.trace (H c j ω))|} ≤
      Fintype.card κ * (12 * (Fintype.card (Site l) : ℝ) ^ 4 * h ^ 2 *
        (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r ^ 2) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ c, ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k,
      g.stepVarN γ j * (drawAt ω j ⬝ᵥ (H c j ω *ᵥ drawAt ω j) - Matrix.trace (H c j ω))|} ⊆
      ⋃ c, {ω | ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H c j ω *ᵥ drawAt ω j) - Matrix.trace (H c j ω))|} := by
    intro ω hω
    obtain ⟨c, hc⟩ := hω
    exact Set.mem_iUnion.2 ⟨c, hc⟩
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _c : κ, 12 * (Fintype.card (Site l) : ℝ) ^ 4 * h ^ 2 *
        (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r ^ 2 :=
        Finset.sum_le_sum fun c _ => grid_quadChaos P g hr (H c) (hHm c) (hcap c)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Families

/-! ### Elementary facts for `Z'_i` -/

/-- The number of sites is `V = l²`. -/
theorem typicalImproveSteps_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The entries of the projection `Π` of §13.5 have modulus at most `1`. -/
theorem typicalImproveSteps_projEntry (z : ℂ) (Y : ℝ) (a b : Site l) :
    ‖highProj l z Y a b‖ ≤ 1 := by
  classical
  have hn : ∀ k x : Site l, ‖phase l k x‖ = 1 := fun k x => by
    simp [phase, ZMod.stdAddChar_apply]
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  unfold highProj
  rw [of_apply, norm_mul]
  have hs : ‖∑ ξ ∈ Finset.univ.filter (fun ξ : Site l => Real.sqrt Y < ‖vHat l z ξ‖),
      phase l ξ a * star (phase l ξ b)‖ ≤ (l : ℝ) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ ξ ∈ Finset.univ.filter (fun ξ : Site l => Real.sqrt Y < ‖vHat l z ξ‖),
        ‖phase l ξ a * star (phase l ξ b)‖ = 1 := fun ξ _ => by
      rw [norm_mul, norm_star, hn, hn, one_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ((Finset.univ.filter (fun ξ : Site l => Real.sqrt Y < ‖vHat l z ξ‖)).card : ℝ)
        ≤ (Finset.univ : Finset (Site l)).card := by
          exact_mod_cast Finset.card_filter_le _ _
      _ = (l : ℝ) ^ 2 := by rw [Finset.card_univ, typicalImproveSteps_card]
  have hi : ‖((l : ℂ) ^ 2)⁻¹‖ = ((l : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  rw [hi]
  calc ((l : ℝ) ^ 2)⁻¹ * _ ≤ ((l : ℝ) ^ 2)⁻¹ * (l : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := inv_mul_cancel₀ hl.ne'

/-- `q ↦ ce^{s}i` is `C³` with derivatives of order `j ≤ 3` at most `ce^{s}`, `c ≥ 0`. -/
theorem typicalImproveSteps_expCaps {c : ℝ} (hc : 0 ≤ c) :
    ContDiff ℝ 3 (fun q : (Site l → ℝ) × ℝ => ((c * Real.exp q.2 : ℝ) : ℂ) * Complex.I) ∧
      ∀ (q : (Site l → ℝ) × ℝ) (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j
        (fun q : (Site l → ℝ) × ℝ => ((c * Real.exp q.2 : ℝ) : ℂ) * Complex.I) q‖ ≤
          c * Real.exp q.2 := by
  set φ : ℝ → ℂ := fun t => ((c * Real.exp t : ℝ) : ℂ) * Complex.I with hφ
  have hφd : ∀ t, HasDerivAt φ (φ t) t := fun t => by
    have h := (((Real.hasDerivAt_exp t).const_mul c).ofReal_comp).mul_const Complex.I
    simpa [hφ] using h
  have hderiv : deriv φ = φ := funext fun t => (hφd t).deriv
  have hiter : ∀ j, iteratedDeriv j φ = φ := fun j => by
    induction j with
    | zero => exact iteratedDeriv_zero
    | succ j ih => rw [iteratedDeriv_succ, ih, hderiv]
  have hφc : ContDiff ℝ 3 φ := by
    have h1 : ContDiff ℝ 3 (fun t : ℝ => c * Real.exp t) := contDiff_const.mul Real.contDiff_exp
    exact (Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const
  have e : (fun q : (Site l → ℝ) × ℝ => ((c * Real.exp q.2 : ℝ) : ℂ) * Complex.I) =
      φ ∘ (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) := rfl
  refine ⟨by rw [e]; exact hφc.comp (ContinuousLinearMap.contDiff _), fun q j hj => ?_⟩
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hφc q (by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin j, ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_snd_le ..
  calc _ ≤ ‖iteratedFDeriv ℝ j φ ((ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) q)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = c * Real.exp q.2 := by
        rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter]
        simp only [hφ, ContinuousLinearMap.coe_snd', norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs]
        rw [abs_of_nonneg hc, abs_of_pos (Real.exp_pos _)]

/-- A finite combination `∑_jc_jf_j` with `|c_j| ≤ 1` of `C³` functions on an open set with
derivatives of order `1` to `3` at most `K` is `C³` with derivatives at most `VK`, `V = l²`. -/
theorem typicalImproveSteps_sumCaps {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    (c : Site l → ℂ) (f : Site l → (Site l → ℝ) × ℝ → ℂ) (hf : ∀ j, ContDiffOn ℝ 3 (f j) W)
    {K : ℝ} (hc : ∀ j, ‖c j‖ ≤ 1)
    (hK : ∀ j, ∀ q ∈ W, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (f j) q‖ ≤ K) :
    ContDiffOn ℝ 3 (fun q => ∑ j, c j * f j q) W ∧ ∀ q ∈ W, ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (fun q => ∑ j, c j * f j q) q‖ ≤ (l : ℝ) ^ 2 * K := by
  refine ⟨ContDiffOn.sum fun j _ => contDiffOn_const.mul (hf j), fun q hq i hi => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.mp hi).2
  have hU : UniqueDiffOn ℝ W := hW.uniqueDiffOn
  set L : Site l → (ℂ →L[ℝ] ℂ) := fun j => ContinuousLinearMap.mul ℝ ℂ (c j) with hLdef
  have hL : ∀ j z, L j z = c j * z := fun j z => rfl
  have e : (fun q => ∑ j, c j * f j q) = ∑ j, fun q => L j (f j q) := by
    funext q
    simp [Finset.sum_apply, hL]
  have hsum := iteratedFDerivWithin_sum_apply (𝕜 := ℝ) (f := fun j q => L j (f j q))
    (u := Finset.univ) (i := i) hU hq fun j _ =>
      (((L j).contDiff.comp_contDiffOn (hf j)).contDiffWithinAt hq).of_le hi3
  rw [← iteratedFDerivWithin_of_isOpen i hW hq, e, hsum]
  have hterm : ∀ j, iteratedFDerivWithin ℝ i (fun q => L j (f j q)) W q =
      (L j).compContinuousMultilinearMap (iteratedFDerivWithin ℝ i (f j) W q) := fun j =>
    (L j).iteratedFDerivWithin_comp_left ((hf j).contDiffWithinAt hq) hU hq hi3
  simp only [hterm]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ j, ‖(L j).compContinuousMultilinearMap (iteratedFDerivWithin ℝ i (f j) W q)‖ ≤ K :=
    fun j => by
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      rw [iteratedFDerivWithin_of_isOpen i hW hq]
      calc ‖L j‖ * ‖iteratedFDeriv ℝ i (f j) q‖ ≤ 1 * K :=
            mul_le_mul ((ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans (hc j))
              (hK j q hq i hi) (norm_nonneg _) zero_le_one
        _ = K := one_mul K
  calc _ ≤ ∑ _j : Site l, K := Finset.sum_le_sum fun j _ => hb j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, typicalImproveSteps_card]

/-- The inverse cap transfers from the data of §13 along a branch to the frozen branch data:
`𝒬` and `𝒮` agree and `c` scales by `Y > 0`. -/
theorem typicalImproveSteps_invBound {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) {C : ℝ}
    (h : InvBound (branchCl E γ Y ν p) C) :
    InvBound (branchData (1 / γ) E γ (fun _ => ν p) p) C := by
  obtain ⟨-, hQ, -, -, hmass⟩ := branchCl_scale (E := E) hγ hY ν p
  have hQ' : (branchData (1 / γ) E γ (fun _ => ν p) p).Qd = (branchCl E γ Y ν p).Qd := hQ.symm
  have hm' : ∀ a, (branchCl E γ Y ν p).mass a =
      Y * (branchData (1 / γ) E γ (fun _ => ν p) p).mass a := hmass
  refine ⟨by rw [hQ']; exact h.1, fun f => ?_⟩
  have h2 := h.2 f
  simp only [RespData.S, hm'] at h2
  rw [RespData.S, hQ']
  have e1 : ∀ (u : Site l → ℝ), ∑ a, Y * (branchData (1 / γ) E γ (fun _ => ν p) p).mass a * u a =
      Y * ∑ a, (branchData (1 / γ) E γ (fun _ => ν p) p).mass a * u a := fun u => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1 (fun a => ‖((1 - (branchCl E γ Y ν p).Qd)⁻¹ *ᵥ f) a‖ ^ 2),
    e1 (fun a => ‖f a‖ ^ 2)] at h2
  have h3 : Y * ∑ a, (branchData (1 / γ) E γ (fun _ => ν p) p).mass a *
      ‖((1 - (branchCl E γ Y ν p).Qd)⁻¹ *ᵥ f) a‖ ^ 2 ≤ Y * (C ^ 2 *
        ∑ a, (branchData (1 / γ) E γ (fun _ => ν p) p).mass a * ‖f a‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h3 hY

section Smooth

open scoped Matrix.Norms.L2Operator

attribute [local instance 2000] rootBranch_matModule

/-- The entries of `(H − E − β[ν])⁻¹` as functions of the state are `C³` at a state where `ν` is
`C³` and the pencil is invertible. -/
theorem typicalImproveSteps_GcontDiff {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {q : (Site l → ℝ) × ℝ} (hν : ContDiffAt ℝ 3 ν q)
    (hr : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)).det) (a b : Site l) :
    ContDiffAt ℝ 3 (fun q' => (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))⁻¹ a b) q := by
  have hU : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr
  have hb : ContDiff ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have e : (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) = fun q' =>
      (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        rootBranch_dg ((rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q' -
          remVar γ q'.2 • ν q') := by
    have hdg : ∀ v : Site l → ℂ, rootBranch_dg (l := l) v = diagonal v := fun _ => rfl
    have hincl : ∀ (k : Site l → ℝ) (z : Site l), rootBranch_incl (l := l) k z = (k z : ℂ) :=
      fun _ _ => rfl
    funext q'
    rw [hdg]
    ext i k
    simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply]
    split_ifs with hik
    · subst hik
      simp [hincl, Complex.real_smul]
      ring
    · simp
  have hP : ContDiffAt ℝ 3 (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) q := by
    rw [e]
    have h1 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ =>
        (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q') q :=
      (ContinuousLinearMap.contDiff _).contDiffAt
    have h2 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2 • ν q') q :=
      hb.contDiffAt.smul hν
    have h3 := ((rootBranch_dg (l := l)).contDiff (n := 3)).contDiffAt.comp q (h1.sub h2)
    exact contDiffAt_const.add h3
  have hinv : ContDiffAt ℝ 3 (fun q' => Ring.inverse
      (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))) q := by
    have h4 := contDiffAt_ringInverse ℝ (n := 3) hU.unit
    rw [IsUnit.unit_spec] at h4
    exact h4.comp q hP
  refine ((rootBranch_entry a b).contDiff.contDiffAt.comp q hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' => ?_)
  exact congrArg (fun M : Matrix (Site l) (Site l) ℂ => M a b)
    (Matrix.nonsing_inv_eq_ringInverse (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')))

end Smooth

/-! ### `Z'_i` along the continuation step -/

/-- `Z'_i = ‖Πa'_i‖²_{2,#}`, `a'_i = √β̃G̃e_i`, of §13.5 along the continuation step from `ν₀`, as
a function of the state `(Z, s)`. -/
def typicalImproveSteps_zFn (E 𝔪 ρ : ℝ) (m : ℂ) (ν₀ : Site l → ℂ) (i : Site l)
    (q : (Site l → ℝ) × ℝ) : ℝ :=
  projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) q.2)
    (branchData 𝔪 E (1 / 𝔪) (fun q' => (contStep E (1 / 𝔪) ρ q' ν₀).getD 0) q).G i

/-- `Z'_i = β̃∑_k|∑_jΠ_kjG̃_ji|²` for `β̃ ≥ 0`. -/
theorem typicalImproveSteps_projMass_eq (z : ℂ) (Y : ℝ) {βt : ℝ} (hβ : 0 ≤ βt)
    (Gt : Matrix (Site l) (Site l) ℂ) (i : Site l) :
    projMass l z Y βt Gt i = βt * ∑ k, ‖∑ j, highProj l z Y k j * Gt j i‖ ^ 2 := by
  have hrow : ∀ k, (highProj l z Y *ᵥ fun j => ((Real.sqrt βt : ℝ) : ℂ) * Gt j i) k =
      ((Real.sqrt βt : ℝ) : ℂ) * ∑ j, highProj l z Y k j * Gt j i := fun k => by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold projMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hrow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hβ]

/-- `Z'_i` in the normalized form of `fourthX_caps`: `Z'_i = e^s∑_k|w_k|²/(Im y)²` with
`w_k = ∑_jΠ_kjG̃_ji` and `y = √𝔪e^si`, `𝔪 > 0`. -/
theorem typicalImproveSteps_zFn_eq {E 𝔪 ρ : ℝ} (h𝔪 : 0 < 𝔪) (m : ℂ) (ν₀ : Site l → ℂ)
    (i : Site l) (q : (Site l → ℝ) × ℝ) :
    typicalImproveSteps_zFn E 𝔪 ρ m ν₀ i q =
      Real.exp q.2 * (∑ k, ‖∑ j, highProj l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im k j *
        (branchData 𝔪 E (1 / 𝔪) (fun q' => (contStep E (1 / 𝔪) ρ q' ν₀).getD 0) q).G j i‖ ^ 2) /
        (1 * ((((Real.sqrt 𝔪 * Real.exp q.2 : ℝ) : ℂ) * Complex.I).im) ^ 2) := by
  have hβ : 0 ≤ remVar (1 / 𝔪) q.2 := mul_nonneg (by positivity) (Real.exp_pos _).le
  rw [typicalImproveSteps_zFn, typicalImproveSteps_projMass_eq _ _ hβ]
  have him : ((((Real.sqrt 𝔪 * Real.exp q.2 : ℝ) : ℂ) * Complex.I).im) =
      Real.sqrt 𝔪 * Real.exp q.2 := by rw [Complex.mul_I_im, Complex.ofReal_re]
  rw [him, one_mul, mul_pow, Real.sq_sqrt h𝔪.le, remVar]
  have he : Real.exp (-q.2) = (Real.exp q.2)⁻¹ := Real.exp_neg _
  have hpos := Real.exp_pos q.2
  rw [he]
  field_simp

set_option maxHeartbeats 1000000 in
/-- The derivative caps of `Z'_i` on a step ball: at a state of the prefix
`0 ≤ s ≤ C_T log 𝔪` where the node conditions hold, the continuation step from `ν₀` returns `ν₀`
at the state, and along it `Z'_i` is `C³` on the ball `‖Z' − Z‖_∞ + |s' − s| < V^{−A₁}/C₁`,
`V = l²`, with derivatives of order `1` to `3` at most `C₁V^{A₁}`. -/
theorem typicalImproveSteps_zCaps (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    (contStep E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ ∧
      ∀ i, ContDiffOn ℝ 3 (fun q => ((typicalImproveSteps_zFn E 𝔪 ρ m ν₀ i q : ℝ) : ℂ)) W ∧
        ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j
          (fun q' => ((typicalImproveSteps_zFn E 𝔪 ρ m ν₀ i q' : ℝ) : ℂ)) q‖ ≤ C₁ * V ^ A₁ := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪w, -, hwin⟩ := typicalImproveSteps_window aE haE
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  set Ca := 4 / min 1 cg with hCadef
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch Ca hCa
  obtain ⟨Cf, hCf, hXc⟩ := fourthX_caps
  set cY := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  set C₁ := max (1000 * Ca) (9 * Cf * (Cd + 36) ^ 6) with hC₁
  set A₁ := max (6 * A + 14) (18 + aρ) with hA₁
  refine ⟨C₁, A₁, max (max 𝔪b 𝔪w) (max (1000 * Ca) (max 64 (Real.exp (2 / cY)))),
    le_trans (by linarith) (le_max_left _ _), le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg V ρ W
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪w : 𝔪w ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪r := le_trans (le_max_right _ _) h𝔪
  have h𝔪Ca : 1000 * Ca ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪r
  have h𝔪64 : 64 ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪r
  have h𝔪e : Real.exp (2 / cY) ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪r
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hYlo, hYhi, hre⟩ := hwin 𝔪 h𝔪w l hl E hE m hm
  have hlog2 : 2 / cY ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (2 / cY)]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  have hY2 : 2 ≤ m.im := by
    have := mul_le_mul_of_nonneg_left hlog2 hcY0.le
    rw [mul_div_cancel₀ _ hcY0.ne'] at this
    linarith
  have hY0 : 0 < m.im := by linarith
  have hlog𝔪 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have h𝔪8 : 𝔪 ^ 8 ≤ V := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  have h𝔪78 : 𝔪 ^ 7 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have h𝔪2 : 𝔪 ^ 2 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) h𝔪8
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hes : Real.exp p.2 ≤ 𝔪 ^ 7 := by
    calc Real.exp p.2 ≤ Real.exp (CT * Real.log 𝔪) := Real.exp_le_exp.mpr hsT
      _ = 𝔪 ^ CT := by rw [Real.rpow_def_of_pos h𝔪0, mul_comm]
      _ ≤ 𝔪 ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 hCT
      _ = 𝔪 ^ 7 := by norm_cast
  have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hS3 : Real.exp (p.2 + 1) ≤ 3 * 𝔪 ^ 7 := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos p.2, Real.exp_pos 1]
  -- the branch at the node
  obtain ⟨hst, hνp, -, hy, -, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  clear hbranch hwin
  refine ⟨hνp, fun i => ?_⟩
  set ν' : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0
    with hν'
  have hinv0 : InvBound (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) Ca := by
    have h := typicalImproveSteps_invBound hγ hY0 ν' p hst.2.2.2.2.2.1
    rwa [show ν' p = ν₀ from hνp] at h
  have hyν : ∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 2 * m.im := fun x => by
    obtain ⟨h1, h2⟩ := hy x
    have e : (clData E (1 / 𝔪) m.im p ν₀).y x = (ν₀ x).im / m.im := by
      simp only [RespData.y, clData, Complex.div_ofReal_im]
    rw [e, le_div_iff₀ hY0] at h1
    rw [e, div_le_iff₀ hY0] at h2
    constructor <;> linarith
  have hfield : FieldCap (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V := by
    intro a
    have h1 : ‖ν₀ a / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
      (le_ciSup (f := fun x => ‖(clData E (1 / 𝔪) m.im p ν₀).ν x - m / (m.im : ℂ)‖)
        (Set.finite_range _).bddAbove a).trans hmarg.2.1
    have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0.ne'
    have h2 : ‖ν₀ a - m‖ ≤ m.im / 8 := by
      have e : ν₀ a - m = (m.im : ℂ) * (ν₀ a / (m.im : ℂ) - m / (m.im : ℂ)) := by
        field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
      nlinarith
    have hmn : ‖m‖ ≤ 1 / 2 + m.im := (Complex.norm_le_abs_re_add_abs_im m).trans
      (by rw [abs_of_pos hY0]; linarith)
    have hna : ‖ν₀ a‖ ≤ 1 / 2 + m.im + m.im / 8 := by
      have := norm_le_norm_add_norm_sub' (ν₀ a) m
      linarith
    have hia : 1 / (ν₀ a).im ≤ 1 := by
      rw [div_le_one (by linarith [(hyν a).1])]
      linarith [(hyν a).1]
    change ‖ν₀ a‖ + 1 / (ν₀ a).im ≤ V
    nlinarith
  have hβV : (remVar (1 / 𝔪) p.2)⁻¹ ≤ V := by
    have e : (remVar (1 / 𝔪) p.2)⁻¹ = 𝔪 * Real.exp p.2 := by
      rw [remVar, Real.exp_neg]
      field_simp
    rw [e]
    calc 𝔪 * Real.exp p.2 ≤ 𝔪 * 𝔪 ^ 7 := mul_le_mul_of_nonneg_left hes h𝔪0.le
      _ = 𝔪 ^ 8 := by ring
      _ ≤ V := h𝔪8
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hρle : ρ ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) := by
    have h1 : ρ ≤ V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := by
      rw [← Real.rpow_add hV0]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : V ^ (-1 : ℝ) ≤ 1 / (1000 * Ca) := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hV0 _).le)
  obtain ⟨hbrU, -, -, hstepU, -, hcapsU⟩ :=
    hbr l E (1 / 𝔪) V ρ p ν₀ hγ le_rfl hβV hmarg.1 hinv0 hfield hρ0 hρle
  clear hbr
  set U' : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ} with hU'
  -- the ball `W` lies in the branch ball
  have hrW : 1 / C₁ * V ^ (-A₁) ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ := by
    have h1 : 1 / C₁ ≤ 1 / (1000 * Ca) := one_div_le_one_div_of_le (by positivity) (le_max_left _ _)
    have h2 : V ^ (-A₁) ≤ V ^ (-18 : ℝ) * ρ := by
      rw [← Real.rpow_add hV0]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [le_max_right (6 * A + 14) (18 + aρ)])
    rw [mul_assoc]
    exact mul_le_mul h1 h2 (Real.rpow_pos_of_pos hV0 _).le (by positivity)
  have hWU : ∀ q ∈ W, q ∈ U' := fun q hq => lt_of_lt_of_le hq hrW
  have hr1 : 1 / C₁ * V ^ (-A₁) ≤ 1 := by
    have h1 : 1 / C₁ ≤ 1 := by
      rw [div_le_one (by linarith [le_max_left (1000 * Ca) (9 * Cf * (Cd + 36) ^ 6)])]
      linarith [le_max_left (1000 * Ca) (9 * Cf * (Cd + 36) ^ 6)]
    have h2 : V ^ (-A₁) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith [le_max_left (6 * A + 14) (18 + aρ)])
    calc 1 / C₁ * V ^ (-A₁) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_pos_of_pos hV0 _).le zero_le_one
      _ = 1 := one_mul 1
  have hWs : ∀ q ∈ W, p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1 := fun q hq => by
    have h := lt_of_lt_of_le hq hr1
    have h0 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h1 := abs_lt.mp (show |q.2 - p.2| < 1 by linarith)
    constructor <;> linarith
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  -- the entries of `G` along the branch
  have hroot : ∀ q ∈ U', IsPositiveRoot (respHam q.1) E (remVar (1 / 𝔪) q.2) (ν' q) :=
    hbrU.2.2
  have hGcd : ∀ a b, ContDiffOn ℝ 3
      (fun q => (branchData 𝔪 E (1 / 𝔪) ν' q).G a b) W := fun a b q hq =>
    (typicalImproveSteps_GcontDiff (hbrU.2.1.contDiffAt (hbrU.1.mem_nhds (hWU q hq)))
      (hroot q (hWU q hq)).1 a b).contDiffWithinAt
  have hGval : ∀ q ∈ W, ∀ a b, ‖(branchData 𝔪 E (1 / 𝔪) ν' q).G a b‖ ≤ 6 * V := by
    intro q hq a b
    have hqU := hWU q hq
    have hβq : 0 < remVar (1 / 𝔪) q.2 := mul_pos hγ (Real.exp_pos _)
    obtain ⟨-, hw⟩ := typicalImproveSteps_ward hβq (hroot q hqU)
    have hband : ∀ x, m.im / 4 ≤ (ν' q x).im ∧ (ν' q x).im ≤ 3 * m.im := fun x => by
      have hd := (hstepU q hqU).2 x
      have him := (Complex.abs_im_le_norm (ν' q x - ν₀ x)).trans hd
      rw [Complex.sub_im] at him
      have := abs_le.mp him
      constructor <;> linarith [(hyν x).1, (hyν x).2]
    set G := (branchData 𝔪 E (1 / 𝔪) ν' q).G with hG
    have hGe : G = (fieldPencil (respHam q.1) E (remVar (1 / 𝔪) q.2) (ν' q))⁻¹ := rfl
    have hsingle : remVar (1 / 𝔪) q.2 * (‖G a b‖ ^ 2 * (ν' q b).im) ≤ (ν' q a).im := by
      rw [hw a, ← hGe]
      refine mul_le_mul_of_nonneg_left ?_ hβq.le
      exact Finset.single_le_sum (f := fun b => ‖G a b‖ ^ 2 * (ν' q b).im)
        (fun b _ => mul_nonneg (sq_nonneg _) (by linarith [(hband b).1])) (Finset.mem_univ b)
    have hβlo : 1 / (3 * V ^ 2) ≤ remVar (1 / 𝔪) q.2 := by
      have hS := (hWs q hq).2
      have h1 : Real.exp (-q.2) ≥ Real.exp (-(p.2 + 1)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(p.2 + 1)) = (Real.exp (p.2 + 1))⁻¹ := Real.exp_neg _
      have h3 : Real.exp (p.2 + 1) ≤ 3 * V := by linarith
      have h4 : 𝔪 * Real.exp (p.2 + 1) ≤ 3 * V ^ 2 := by
        calc 𝔪 * Real.exp (p.2 + 1) ≤ V * (3 * V) :=
              mul_le_mul h𝔪V h3 (Real.exp_pos _).le hV0.le
          _ = 3 * V ^ 2 := by ring
      have h5 : 1 / (3 * V ^ 2) ≤ 1 / (𝔪 * Real.exp (p.2 + 1)) :=
        one_div_le_one_div_of_le (mul_pos h𝔪0 (Real.exp_pos _)) h4
      have h6 : 1 / 𝔪 * (Real.exp (p.2 + 1))⁻¹ = 1 / (𝔪 * Real.exp (p.2 + 1)) := by
        rw [one_div, one_div, mul_inv]
      rw [remVar]
      calc 1 / (3 * V ^ 2) ≤ 1 / 𝔪 * (Real.exp (p.2 + 1))⁻¹ := by rw [h6]; exact h5
        _ ≤ _ := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hγ.le
    have hG2 : ‖G a b‖ ^ 2 ≤ 36 * V ^ 2 := by
      have h1 : remVar (1 / 𝔪) q.2 * (‖G a b‖ ^ 2 * (m.im / 4)) ≤ 3 * m.im := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hband b).1 (sq_nonneg ‖G a b‖))
          hβq.le
        linarith [(hband a).2]
      have h2 : 1 / (3 * V ^ 2) * (‖G a b‖ ^ 2 * (m.im / 4)) ≤ 3 * m.im :=
        le_trans (mul_le_mul_of_nonneg_right hβlo (by positivity)) h1
      have h3 : ‖G a b‖ ^ 2 * m.im ≤ 36 * V ^ 2 * m.im := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h2
        linarith
      exact le_of_mul_le_mul_right h3 hY0
    have h7 : ‖G a b‖ ^ 2 ≤ (6 * V) ^ 2 := by rw [mul_pow]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h7
  -- the normalized form
  set z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m with hz
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun q k =>
    ∑ j, highProj l z m.im k j * (branchData 𝔪 E (1 / 𝔪) ν' q).G j i with hw
  set y : (Site l → ℝ) × ℝ → ℂ := fun q => ((Real.sqrt 𝔪 * Real.exp q.2 : ℝ) : ℂ) * Complex.I
    with hy'
  set T : ℝ := (Cd + 36) * V ^ (A + 2) with hT
  have hVA : 1 ≤ V ^ A := Real.one_le_rpow hV1 hA
  have hVA2 : V ^ (A + 2) = V ^ A * V ^ 2 := by
    rw [Real.rpow_add hV0]
    norm_cast
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  have hVV2 : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
  have hCA : 36 ≤ (Cd + 36) * V ^ A := by
    calc (36 : ℝ) ≤ (Cd + 36) * 1 := by linarith
      _ ≤ (Cd + 36) * V ^ A := mul_le_mul_of_nonneg_left hVA (by linarith)
  have hTV : 36 * V ^ 2 ≤ T := by
    rw [hT, hVA2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCA (by positivity)
  have hT1 : 1 ≤ T := by
    have : (36 : ℝ) ≤ 36 * V ^ 2 := by linarith
    linarith
  have hTd : Cd * V ^ A * V ≤ T := by
    rw [hT, hVA2, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hVV2 hV0.le
      (by positivity)
  have hsq𝔪 : Real.sqrt 𝔪 ≤ 𝔪 := by
    have h := Real.sqrt_le_sqrt (le_self_pow₀ h𝔪1 two_ne_zero : 𝔪 ≤ 𝔪 ^ 2)
    rwa [Real.sqrt_sq h𝔪0.le] at h
  have hsq8 : 8 ≤ Real.sqrt 𝔪 := by
    have h := Real.sqrt_le_sqrt h𝔪64
    rwa [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  obtain ⟨hyc, hyd⟩ := typicalImproveSteps_expCaps (l := l) (Real.sqrt_nonneg 𝔪)
  have hwcaps := fun k => typicalImproveSteps_sumCaps hWo (fun j => highProj l z m.im k j)
    (fun j q => (branchData 𝔪 E (1 / 𝔪) ν' q).G j i) (fun j => hGcd j i)
    (K := Cd * V ^ A) (fun j => typicalImproveSteps_projEntry z m.im k j)
    (fun j q hq jj hjj => (hcapsU q (hWU q hq) jj hjj).2 j i)
  have hBd : ∀ s : ℝ, ∀ j ∈ Finset.Icc 1 3,
      |iteratedDeriv j (fun _ : ℝ => (1 : ℝ)) s| ≤ 0 * (fun _ : ℝ => (1 : ℝ)) s := by
    intro s j hj
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    simp [iteratedDeriv_const, hj0]
  have hq : ∀ q ∈ W, 1 / 2 ≤ (y q).im ∧ ‖y q‖ ≤ T ∧ q.2 ≤ p.2 + 1 ∧ (∀ k, ‖w q k‖ ≤ T) ∧
      ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j y q‖ ≤ T ∧
        ∀ k, ‖iteratedFDeriv ℝ j (fun q' => w q' k) q‖ ≤ T := by
    intro q hqW
    obtain ⟨hs1, hs2⟩ := hWs q hqW
    have hyim : (y q).im = Real.sqrt 𝔪 * Real.exp q.2 := by
      change (((Real.sqrt 𝔪 * Real.exp q.2 : ℝ) : ℂ) * Complex.I).im = _
      rw [Complex.mul_I_im, Complex.ofReal_re]
    have hexp : Real.exp q.2 ≤ 3 * V := by
      have := Real.exp_le_exp.mpr hs2
      linarith
    have hexpl : 1 / 3 ≤ Real.exp q.2 := by
      have h1 := Real.exp_le_exp.mpr (show -1 ≤ q.2 by linarith)
      have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have h3 : 1 / 3 ≤ (Real.exp 1)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (Real.exp_pos 1) he1
      linarith
    have hyn : ‖y q‖ = Real.sqrt 𝔪 * Real.exp q.2 := by
      change ‖((Real.sqrt 𝔪 * Real.exp q.2 : ℝ) : ℂ) * Complex.I‖ = _
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    have hyT : Real.sqrt 𝔪 * Real.exp q.2 ≤ T := by
      have h1 : Real.sqrt 𝔪 * Real.exp q.2 ≤ 𝔪 * (3 * V) :=
        mul_le_mul hsq𝔪 hexp (Real.exp_pos _).le h𝔪0.le
      have h2 : 𝔪 * (3 * V) ≤ V * (3 * V) := mul_le_mul_of_nonneg_right h𝔪V (by linarith)
      have h3 : V * (3 * V) = 3 * V ^ 2 := by ring
      linarith
    have hy12 : 1 / 2 ≤ Real.sqrt 𝔪 * Real.exp q.2 := by
      have := mul_le_mul hsq8 hexpl (by norm_num) (Real.sqrt_nonneg _)
      linarith
    refine ⟨by rw [hyim]; exact hy12, by rw [hyn]; exact hyT, hs2, fun k => ?_, fun j hj => ?_⟩
    · calc ‖w q k‖ ≤ ∑ j, ‖highProj l z m.im k j * (branchData 𝔪 E (1 / 𝔪) ν' q).G j i‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Site l, 6 * V := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            calc _ ≤ 1 * (6 * V) := mul_le_mul (typicalImproveSteps_projEntry z m.im k j)
                  (hGval q hqW j i) (norm_nonneg _) zero_le_one
              _ = 6 * V := one_mul _
        _ = V * (6 * V) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            typicalImproveSteps_card]
        _ ≤ T := by
            have e : V * (6 * V) = 6 * V ^ 2 := by ring
            rw [e]
            linarith [sq_nonneg V]
    · refine ⟨(hyd q j (Finset.mem_Icc.mp hj).2).trans hyT, fun k => ?_⟩
      calc _ ≤ (l : ℝ) ^ 2 * (Cd * V ^ A) := (hwcaps k).2 q hqW j hj
        _ = Cd * V ^ A * V := by ring
        _ ≤ T := hTd
  have hX := hXc l W w y (fun _ => 1) T (p.2 + 1) 1 0 hWo hT1 one_pos le_rfl contDiff_const
    (fun _ => le_rfl) hBd hyc.contDiffOn (fun k => (hwcaps k).1) hq
  have hXeq : (fun q => ((typicalImproveSteps_zFn E 𝔪 ρ m ν₀ i q : ℝ) : ℂ)) =
      fun q => ((Real.exp q.2 * (∑ k, ‖w q k‖ ^ 2) / ((fun _ : ℝ => (1 : ℝ)) q.2 * (y q).im ^ 2) :
        ℝ) : ℂ) := by
    funext q
    rw [typicalImproveSteps_zFn_eq h𝔪0]
  rw [hXeq]
  refine ⟨hX.1, fun q hqW j hj => (hX.2 q hqW j hj).trans ?_⟩
  -- the cap
  have hcard : (Fintype.card (Site l) : ℝ) = V := typicalImproveSteps_card
  rw [hcard]
  have hT6 : T ^ 6 = (Cd + 36) ^ 6 * V ^ (6 * A + 12) := by
    rw [hT, mul_pow, ← Real.rpow_natCast (V ^ (A + 2)), ← Real.rpow_mul hV0.le]
    congr 2
    push_cast
    ring
  have hVsplit : V ^ (6 * A + 14) = V ^ (6 * A + 12) * V * V := by
    rw [show 6 * A + 14 = (6 * A + 12) + 1 + 1 by ring, Real.rpow_add hV0, Real.rpow_add hV0,
      Real.rpow_one]
  have hmono : V ^ (6 * A + 14) ≤ V ^ A₁ :=
    Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)
  have hC : 9 * Cf * (Cd + 36) ^ 6 ≤ C₁ := le_max_right _ _
  have hS : Real.exp (p.2 + 1) ≤ 3 * V := by nlinarith
  have hpos6 : 0 ≤ V ^ (6 * A + 12) := (Real.rpow_pos_of_pos hV0 _).le
  have hCd6 : 0 ≤ (Cd + 36) ^ 6 := by positivity
  calc Cf * (1 + 0) ^ 3 * Real.exp (p.2 + 1) / 1 * V * T ^ 6
      = Cf * Real.exp (p.2 + 1) * V * ((Cd + 36) ^ 6 * V ^ (6 * A + 12)) := by rw [hT6]; ring
    _ ≤ Cf * (3 * V) * V * ((Cd + 36) ^ 6 * V ^ (6 * A + 12)) := by
        gcongr
    _ = 3 * Cf * (Cd + 36) ^ 6 * V ^ (6 * A + 14) := by rw [hVsplit]; ring
    _ ≤ C₁ * V ^ A₁ := by
        have h0 := mul_nonneg hCf.le hCd6
        have h1 : 3 * Cf * (Cd + 36) ^ 6 ≤ C₁ := le_trans (by linarith) hC
        exact mul_le_mul h1 hmono (Real.rpow_pos_of_pos hV0 _).le (le_trans (by linarith) h1)

/-! ### The predictable coefficients of `Z'_i` along the grid -/

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken on a measurable set and `0` elsewhere, is measurable when
every translate along the direction is. -/
private theorem tis_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u : E')
    (hf : ∀ t : ℝ, Measurable fun ω => f ω (x ω + t • u))
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (f ω) (x ω)) :
    Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) u) := by
  have h0 : Measurable fun ω => f ω (x ω) := by simpa using hf 0
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => S.indicator fun ω =>
    ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω))) (fun N => ?_) ?_
  · exact (((hf _).sub h0).const_smul ((N : ℝ) + 1)).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact ((hd ω hω).hasFDerivAt.lim_real u).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

/-- A second directional derivative, taken on a measurable set and `0` elsewhere, is measurable
when every translate along the two directions is. -/
private theorem tis_meas_fderiv2 {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u v : E') {r : ℝ} (hr : 0 < r)
    (hf : ∀ t t' : ℝ, Measurable fun ω => f ω (x ω + t • u + t' • v))
    (hd : ∀ ω ∈ S, ∀ z, ‖z - x ω‖ < r → DifferentiableAt ℝ (f ω) z)
    (hd2 : ∀ ω ∈ S, DifferentiableAt ℝ (fderiv ℝ (f ω)) (x ω)) :
    Measurable (S.indicator fun ω => iteratedFDeriv ℝ 2 (f ω) (x ω) ![u, v]) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖u‖ / r)
  have hc : ∀ N : ℕ, ‖((N : ℝ) + N₀ + 1)⁻¹ • u‖ < r := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + N₀ + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at hN₀
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmeas : ∀ c : ℝ, ‖c • u‖ < r →
      Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω + c • u) v) := fun c hcu =>
    tis_meas_fderiv hS v (fun t => hf c t) fun ω hω => hd ω hω _ (by simpa using hcu)
  have h0 : Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) v) := by
    simpa using hmeas 0 (by simpa using hr)
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => fun ω =>
    ((N : ℝ) + N₀ + 1) • (S.indicator (fun ω => fderiv ℝ (f ω)
      (x ω + ((N : ℝ) + N₀ + 1)⁻¹ • u) v) ω - S.indicator (fun ω => fderiv ℝ (f ω) (x ω) v) ω))
    (fun N => ((hmeas _ (hc N)).sub h0).const_smul ((N : ℝ) + N₀ + 1)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω]
    rw [iteratedFDeriv_two_apply]
    have hlim := ((hd2 ω hω).hasFDerivAt.lim_real u).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ)
        (tendsto_atTop_add_const_right _ (N₀ : ℝ) tendsto_natCast_atTop_atTop))
    have happ := ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp hlim
    refine happ.congr fun N => ?_
    simp [Function.comp_def]
  · simp only [Set.indicator_of_notMem hω, sub_zero, smul_zero]
    exact tendsto_const_nhds

end Limits

/-- Complex matrix inversion is Borel. -/
private theorem tis_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

/-- The step ball `{‖Z' − Z‖_∞ + |s' − s| < r}` is open and convex. -/
private theorem tis_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
    simp only [Prod.fst_add, Prod.smul_fst]; module
  have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
    rw [e2]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases le_total (‖x.1 - p.1‖ + |x.2 - p.2|) (‖y.1 - p.1‖ + |y.2 - p.2|) with h | h
  · nlinarith
  · nlinarith

/-- A function of the state that is `C³` on a step ball is `C³` in `Z` at fixed `s` inside it. -/
private theorem tis_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} {r : ℝ}
    (hF : ContDiffOn ℝ 3 F {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}) {Z : Site l → ℝ}
    (hZ : ‖Z - p.1‖ < r) : ContDiffAt ℝ 3 (fun Z' => F (Z', p.2)) Z := by
  have hW := (tis_W p r).1
  have hmem : (Z, p.2) ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
    simpa using hZ
  exact (hF.contDiffAt (hW.mem_nhds hmem)).comp Z (contDiffAt_id.prodMk contDiffAt_const)

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem tis_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- `Z'_i` along the continuation step from `ν₀`, as a complex function of the state (§13.5). -/
def typicalImproveSteps_zC (E 𝔪 ρ : ℝ) (m : ℂ) (ν₀ : Site l → ℂ) (i : Site l)
    (q : (Site l → ℝ) × ℝ) : ℂ :=
  ((typicalImproveSteps_zFn E 𝔪 ρ m ν₀ i q : ℝ) : ℂ)

/-- `Z'_i` along the continuation step is a Borel function of the state and the previous root. -/
theorem typicalImproveSteps_zC_measurable (E 𝔪 ρ : ℝ) (m : ℂ) (i : Site l) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      typicalImproveSteps_zC E 𝔪 ρ m q.2 i q.1 := by
  have hV := (contStep_measurable (l := l) E (1 / 𝔪) ρ).2
  have hP : Continuous fun y : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam y.1.1) E (remVar (1 / 𝔪) y.1.2) y.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (fieldPencil (respHam q.1.1) E (remVar (1 / 𝔪) q.1.2)
        ((contStep E (1 / 𝔪) ρ q.1 q.2).getD 0))⁻¹ :=
    tis_meas_inv (hP.measurable.comp (measurable_fst.prodMk hV))
  have hβ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((Real.sqrt (remVar (1 / 𝔪) q.1.2) : ℝ) : ℂ) := by
    simp only [remVar]
    fun_prop
  refine Complex.measurable_ofReal.comp ?_
  simp only [typicalImproveSteps_zFn, projMass, branchData, mulVec, dotProduct]
  refine Finset.measurable_sum _ fun x _ => ?_
  refine (Finset.measurable_sum _ fun j _ => ?_).norm.pow_const 2
  exact measurable_const.mul (hβ.mul (hG.eval_matrix (i := j) (j := i)))

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem tis_gridX_measurable {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The stopped first-order coefficient `∂_{Z_y}Z'_i` at node `j` (§13.5, the martingale part of
`dZ'_i`): along the continuation step from the root at node `j`, at `(X_j, s_j)`, on a good node,
and `0` otherwise. -/
def typicalImproveSteps_zLin (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (i : Site l) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) (y : Site l) : ℝ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    (fderiv ℝ (fun Z => typicalImproveSteps_zC E 𝔪 ρ m ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) i
      (Z, gridTime g j)) (gridX g (1 / 𝔪) j ω) (Pi.single y 1)).re
  else 0

/-- The stopped second-order coefficient `(∂²_{Z_yZ_{y′}}Z'_i)` at node `j` (§13.5), on a good
node, and `0` otherwise. -/
def typicalImproveSteps_zQuad (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (i : Site l) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℝ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    of fun y y' => (iteratedFDeriv ℝ 2 (fun Z => typicalImproveSteps_zC E 𝔪 ρ m
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) i (Z, gridTime g j)) (gridX g (1 / 𝔪) j ω)
      ![Pi.single y 1, Pi.single y' 1]).re
  else 0

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The continued positive solution is a positive root of (4.2) at every node where it
succeeds. -/
theorem typicalImproveSteps_rootPath_root (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) {ν : Site l → ℂ}
    (h : rootPath E γ ρ m g ω k = some ν) :
    IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) ν := by
  cases k with
  | zero =>
    rw [rootPath] at h
    exact (contStep_spec h).1
  | succ k =>
    rw [rootPath] at h
    cases hk : rootPath E γ ρ m g ω k with
    | none => rw [hk] at h; simp at h
    | some ν' =>
      rw [hk, Option.bind_some] at h
      exact (contStep_spec h).1

end Process

set_option maxHeartbeats 1000000 in
/-- The predictable coefficients of `Z'_i` are measurable for the past of their node. -/
theorem typicalImproveSteps_zMeas (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ (i : Site l) (j : ℕ),
      (∀ y, Measurable[gridPast j] fun ω : GridSpace (Site l) n Ωs =>
        typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y) ∧
      ∀ y y', Measurable[gridPast j] fun ω : GridSpace (Site l) n Ωs =>
        typicalImproveSteps_zQuad E 𝔪 cg ρ m g i j ω y y' := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ :=
    typicalImproveSteps_zCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hmeas⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨max 𝔪c 𝔪s, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT ρ i j
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    tis_gridX_measurable g _ le_rfl
  obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
  have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
  have hS : MeasurableSet[gridPast j] S := (hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT j).1
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  have hcs : ∀ ω ∈ S, ContDiffOn ℝ 3 (typicalImproveSteps_zC E 𝔪 ρ m
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) i)
      {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
        |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁)} :=
    fun ω hω => ((hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (typicalImproveSteps_time g j).1
      ((typicalImproveSteps_time g j).2.1.trans hT) hω.2).2 i).1
  have hfm : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => typicalImproveSteps_zC E 𝔪 ρ m
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) i (z ω, gridTime g j)) :=
    fun z hz => by
      have h1 := (typicalImproveSteps_zC_measurable (l := l) E 𝔪 ρ m i).comp (hpν z hz)
      exact h1
  refine ⟨fun y => ?_, fun y y' => ?_⟩
  · have e : (fun ω => typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y) =
        fun ω => (S.indicator (fun ω => fderiv ℝ (fun Z => typicalImproveSteps_zC E 𝔪 ρ m
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) i (Z, gridTime g j))
          (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) ω).re := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [typicalImproveSteps_zLin, h, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [typicalImproveSteps_zLin, h, ↓reduceIte, Complex.zero_re]
    rw [e]
    refine Complex.measurable_re.comp (tis_meas_fderiv hS _
      (fun t => hfm _ (hZ.add measurable_const)) fun ω hω => ?_)
    exact (tis_slice (hcs ω hω) (by simpa using hr0)).differentiableAt (by norm_num)
  · have e : (fun ω => typicalImproveSteps_zQuad E 𝔪 cg ρ m g i j ω y y') =
        fun ω => (S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => typicalImproveSteps_zC E 𝔪 ρ m
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) i (Z, gridTime g j))
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) ω).re := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [typicalImproveSteps_zQuad, h, ↓reduceIte, of_apply]
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [typicalImproveSteps_zQuad, h, ↓reduceIte, Complex.zero_re, Matrix.zero_apply]
    rw [e]
    refine Complex.measurable_re.comp (tis_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (tis_slice (hcs ω hω) hz).differentiableAt (by norm_num))
      fun ω hω => ?_)
    exact ((tis_slice (hcs ω hω) (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)

/-- The step variance at node `k`: `0 ≤ v_k ≤ β_kΔs_k` and `β_kΔs_k − v_k ≤ β_kΔs_k²/2`, with
`β_k = γe^{−s_k}`, `Δs_k = s_{k+1} − s_k`. -/
theorem typicalImproveSteps_stepVar {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ∧
      remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) - g.stepVarN γ k ≤
        remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ^ 2 / 2 := by
  by_cases hk : k < n
  · have hv : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := by simp [GridNodes.stepVarN, hk]
    have hd := gridTime_succ_sub g ⟨k, hk⟩
    have he : gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left hk.le]
    simp only at hd
    obtain ⟨h1, h2⟩ := stepVar_sub_le g hγ ⟨k, hk⟩
    rw [hv, hd, he]
    have hmono : g.time (⟨k, hk⟩ : Fin n).castSucc ≤ g.time (⟨k, hk⟩ : Fin n).succ :=
      g.strictMono.monotone (Fin.castSucc_le_succ _)
    refine ⟨?_, by linarith, h2⟩
    simp only [GridNodes.stepVar, remVar]
    have := Real.exp_le_exp.mpr (neg_le_neg hmono)
    nlinarith
  · have hv : g.stepVarN γ k = 0 := by simp [GridNodes.stepVarN, hk]
    have hs : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime]
      congr 2
      omega
    rw [hv, hs]
    simp

set_option maxHeartbeats 1000000 in
/-- One grid step of `Z'_i` from a good node `k < n` whose step lies in the ball of radius
`V^{−A₁}/C₁`, `V = l²` (§13.5): `Z'_i` moves by `Δs·Re 𝓛Z'_i + ∑_y ΔZ_y∂_yZ'_i +
(v/2)(wᵀHw − tr H)` plus a remainder at most `C₁V^{A₁}(‖ΔZ‖_∞³ + Δs^{3/2})`, `H = (∂²_{yy'}Z'_i)`,
`ΔZ = √v w`. -/
theorem typicalImproveSteps_zExpand (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    ∀ (ω : GridSpace (Site l) n Ωs) (k : ℕ), k < n → comparisonStep_good E 𝔪 cg ρ m g ω k →
    let ν₀ := (rootPath E γ ρ m g ω k).getD 0
    let p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k)
    let ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω
    let Δs := gridTime g (k + 1) - gridTime g k
    let w : Site l → ℝ := fun y => drawAt ω k y
    rootPath E γ ρ m g ω (k + 1) =
        some ((contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν₀).getD 0) →
    ‖ΔZ‖ + Δs < 1 / C₁ * V ^ (-A₁) →
    ∀ i, |projMass l z m.im (remVar γ (gridTime g (k + 1))) (typData E 𝔪 ρ m g ω (k + 1)).G i -
        projMass l z m.im (remVar γ (gridTime g k)) (typData E 𝔪 ρ m g ω k).G i -
        Δs * (gen γ (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p).re -
        (∑ y, ΔZ y * typicalImproveSteps_zLin E 𝔪 cg ρ m g i k ω y) -
        g.stepVarN γ k / 2 * (w ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg ρ m g i k ω *ᵥ w) -
          (typicalImproveSteps_zQuad E 𝔪 cg ρ m g i k ω).trace)| ≤
      C₁ * V ^ A₁ * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ :=
    typicalImproveSteps_zCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨3 * C₁, A₁ + 1, max 𝔪c 1, by linarith, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT γ V ρ z ω k hk hgood ν₀ p ΔZ Δs w hsucc
    hball i
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have hγ0 : 0 ≤ γ := by positivity
  obtain ⟨hs0, hsle, hΔs0, -, -⟩ := typicalImproveSteps_time g k
  have hsT : p.2 ≤ CT * Real.log 𝔪 := hsle.trans hT
  obtain ⟨hνp, hc⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap p ν₀ hs0 hsT hgood.2
  obtain ⟨hFd, hFb⟩ := hc i
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hC0 : 0 < C₁ := by linarith
  set r := 1 / C₁ * V ^ (-A₁) with hr
  have hr0 : 0 < r := by positivity
  have hrad : 1 / (3 * C₁) * V ^ (-(A₁ + 1)) ≤ r := by
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)) (by positivity)
      (by positivity)
    rw [div_le_div_iff₀ (by positivity) hC0]
    linarith
  set q : (Site l → ℝ) × ℝ := (gridX g γ (k + 1) ω, gridTime g (k + 1)) with hq
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  obtain ⟨hWo, hWc⟩ := tis_W p r
  obtain ⟨hv0, hvle, hvsub⟩ := typicalImproveSteps_stepVar g hγ0 k
  have hball' : ‖ΔZ‖ + Δs < 1 / (3 * C₁) * V ^ (-(A₁ + 1)) := hball
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqW : q ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |q.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact lt_of_lt_of_le hball' hrad
  have hrad1 : 1 / (3 * C₁) * V ^ (-(A₁ + 1)) ≤ 1 := by
    have h1 : 1 / (3 * C₁) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : V ^ (-(A₁ + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    have := norm_nonneg ΔZ
    change Δs ≤ 1
    linarith
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤
      remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub
  set F := typicalImproveSteps_zC E 𝔪 ρ m ν₀ i with hF
  have ht := branch_step_taylor (X := F) (W := W) (p := p) (q := q) (γ := γ)
    (K := C₁ * V ^ A₁) (v := g.stepVarN γ k) hWo hWc hFd hpW hqW
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hγ0 hΔs0 hΔs1 hv
  have hsucc' : (rootPath E (1 / 𝔪) ρ m g ω (k + 1)).getD 0 =
      (contStep E (1 / 𝔪) ρ q ν₀).getD 0 := by
    rw [show rootPath E (1 / 𝔪) ρ m g ω (k + 1) = _ from hsucc]
    rfl
  have e1 : F q = ((projMass l z m.im (remVar γ (gridTime g (k + 1)))
      (typData E 𝔪 ρ m g ω (k + 1)).G i : ℝ) : ℂ) := by
    simp only [hF, typicalImproveSteps_zC, typicalImproveSteps_zFn, typData, branchData, hsucc']
    rfl
  have e2 : F p = ((projMass l z m.im (remVar γ (gridTime g k))
      (typData E 𝔪 ρ m g ω k).G i : ℝ) : ℂ) := by
    simp only [hF, typicalImproveSteps_zC, typicalImproveSteps_zFn, typData]
    change ((projMass l z m.im (remVar γ p.2) (fieldPencil (respHam p.1) E (remVar γ p.2)
      ((contStep E (1 / 𝔪) ρ p ν₀).getD 0))⁻¹ i : ℝ) : ℂ) = _
    rw [hνp]
    rfl
  have e4 : fderiv ℝ (fun Z => F (Z, p.2)) p.1 (q.1 - p.1) =
      ∑ y, (ΔZ y : ℂ) * fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1) := by
    change fderiv ℝ (fun Z => F (Z, p.2)) p.1 ΔZ = _
    conv_lhs => rw [← Finset.univ_sum_single ΔZ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (ΔZ y) = ΔZ y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y :=
    gridX_succ_sub g γ k hk ω
  set D2 : Site l → Site l → ℂ := fun y y' =>
    iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 ![Pi.single y 1, Pi.single y' 1] with hD2
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => q.1 - p.1) =
      (g.stepVarN γ k : ℂ) * ∑ y, ∑ y', (w y : ℂ) * (w y' : ℂ) * D2 y y' := by
    change iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => ΔZ) = _
    rw [iteratedFDeriv_two_apply, tis_bilin, hZ]
    simp only [Finset.mul_sum, hD2, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, w]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have hs : ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * (Real.sqrt (g.stepVarN γ k) : ℝ) =
        (g.stepVarN γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    push_cast
    linear_combination (↑(drawAt ω k y) * ↑(drawAt ω k y') *
      (fderiv ℝ (fderiv ℝ fun Z => F (Z, p.2)) p.1 (Pi.single y 1)) (Pi.single y' 1)) * hs
  have e6 : ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single y 1) =
      ∑ y, D2 y y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hD2]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [e1, e2, e4, e5, e6] at ht
  have hlin : ∀ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i k ω y =
      (fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1)).re := fun y => by
    simp only [typicalImproveSteps_zLin, hgood, ↓reduceIte]
    rfl
  have hquad : ∀ y y', typicalImproveSteps_zQuad E 𝔪 cg ρ m g i k ω y y' = (D2 y y').re :=
    fun y y' => by
      simp only [typicalImproveSteps_zQuad, hgood, ↓reduceIte, of_apply]
      rfl
  -- the real part of the expansion
  set Aexp : ℂ := ((projMass l z m.im (remVar γ (gridTime g (k + 1)))
      (typData E 𝔪 ρ m g ω (k + 1)).G i : ℝ) : ℂ) -
      ((projMass l z m.im (remVar γ (gridTime g k)) (typData E 𝔪 ρ m g ω k).G i : ℝ) : ℂ) -
      ((q.2 - p.2 : ℝ) : ℂ) * gen γ F p -
      (∑ y, (ΔZ y : ℂ) * fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1)) -
      (1 / 2 : ℂ) * ((g.stepVarN γ k : ℂ) * (∑ y, (∑ y', (w y : ℂ) * (w y' : ℂ) * D2 y y')) -
        (g.stepVarN γ k : ℂ) * ∑ y, D2 y y) with hAexp
  have hre : Aexp.re = projMass l z m.im (remVar γ (gridTime g (k + 1)))
        (typData E 𝔪 ρ m g ω (k + 1)).G i -
      projMass l z m.im (remVar γ (gridTime g k)) (typData E 𝔪 ρ m g ω k).G i -
      Δs * (gen γ F p).re -
      (∑ y, ΔZ y * typicalImproveSteps_zLin E 𝔪 cg ρ m g i k ω y) -
      g.stepVarN γ k / 2 * (w ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg ρ m g i k ω *ᵥ w) -
        (typicalImproveSteps_zQuad E 𝔪 cg ρ m g i k ω).trace) := by
    have hq1 : ((1 / 2 : ℂ) * ((g.stepVarN γ k : ℂ) * (∑ y, (∑ y', (w y : ℂ) * (w y' : ℂ) * D2 y y')) -
        (g.stepVarN γ k : ℂ) * ∑ y, D2 y y)).re = g.stepVarN γ k / 2 *
          ((∑ y, (∑ y', w y * w y' * (D2 y y').re)) - ∑ y, (D2 y y).re) := by
      have e : ∀ y y', (w y : ℂ) * (w y' : ℂ) * D2 y y' = ((w y * w y' : ℝ) : ℂ) * D2 y y' :=
        fun y y' => by push_cast; ring
      simp only [e]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← mul_sub, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_sum,
        Complex.re_sum]
      simp only [Complex.re_sum, Complex.re_ofReal_mul]
      ring
    have hq2 : w ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg ρ m g i k ω *ᵥ w) -
        (typicalImproveSteps_zQuad E 𝔪 cg ρ m g i k ω).trace =
          (∑ y, (∑ y', w y * w y' * (D2 y y').re)) - ∑ y, (D2 y y).re := by
      simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, hquad, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
    have hl1 : (∑ y, (ΔZ y : ℂ) * fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1)).re =
        ∑ y, ΔZ y * typicalImproveSteps_zLin E 𝔪 cg ρ m g i k ω y := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul, hlin]
    have hg : (((q.2 - p.2 : ℝ) : ℂ) * gen γ F p).re = Δs * (gen γ F p).re :=
      Complex.re_ofReal_mul _ _
    simp only [hAexp, Complex.sub_re, Complex.ofReal_re]
    rw [hg, hl1, hq1, hq2]
  have hcard : (Fintype.card (Site l) : ℝ) = V := typicalImproveSteps_card
  have hβ1 : remVar γ p.2 ≤ 1 := by
    simp only [remVar]
    have h1 : γ ≤ 1 := by
      change 1 / 𝔪 ≤ 1
      rw [div_le_one (by linarith)]
      exact h𝔪1
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-p.2)]
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0 (Real.exp_pos _).le
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) := by positivity
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (C₁ * V ^ A₁) ≤
      3 * C₁ * V ^ (A₁ + 1) := by
    rw [hcard, Real.rpow_add_one (by positivity)]
    have hVA : 0 ≤ C₁ * V ^ A₁ := by positivity
    have : (2 + V * remVar γ p.2) ≤ 3 * V := by nlinarith
    nlinarith
  have hA : ‖Aexp‖ ≤ (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (C₁ * V ^ A₁) *
      (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)) := by
    refine le_of_eq_of_le ?_ ht
    congr 1
  rw [← hre]
  exact (Complex.abs_re_le_norm Aexp).trans (hA.trans (mul_le_mul_of_nonneg_right hK hR))

/-! ### The first node, good nodes and crude caps -/

/-- At the origin with the free root `m`, `H − E − β diag m = H − z` with `z = E + γm`: the
pencil is invertible with inverse the free resolvent `F`, and `m` is a positive root of (4.2). -/
theorem typicalImproveSteps_freePencil (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
        freeKernel l (E + γ * m) ∧
      IsPositiveRoot (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) := by
  obtain ⟨hz, hroot⟩ := hm
  set z : ℂ := E + γ * m with hzdef
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hzdef]
      ring
    · simp [h]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z hz.ne'
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv hK
  refine ⟨hinv, ?_, fun x => ?_, fun x => ?_⟩
  · rw [hpen]
    exact Matrix.isUnit_det_of_right_inverse hK
  · rw [hinv, freeKernel_diag]
    exact hroot
  · have h1 : z.im = γ * m.im := by simp [hzdef]
    rw [h1] at hz
    exact pos_of_mul_pos_right hz hγ.le

/-- At node `0`, once the continuation from `m` succeeds, it returns `m`, and
`Z'_i ≤ C_h/Y` at every site (`G̃ = F` at the origin, §13.5). -/
theorem typicalImproveSteps_node0 (aE : ℝ) (haE : 0 < aE) : ∃ Ch 𝔪₁ : ℝ, 0 < Ch ∧
    ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → ∀ ρ : ℝ, 0 ≤ ρ →
    ∀ {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ω : GridSpace (Site l) n Ωs),
    (rootPath E (1 / 𝔪) ρ m g ω 0).isSome →
    rootPath E (1 / 𝔪) ρ m g ω 0 = some (fun _ => m) ∧
      ∀ i, projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g 0))
        (typData E 𝔪 ρ m g ω 0).G i ≤ Ch / m.im := by
  obtain ⟨C, 𝔪₀, hC, hfacts⟩ := highProj_facts aE haE
  refine ⟨C, max 𝔪₀ 1, hC, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm ρ hρ n Ωs _ g ω hsome
  have h𝔪₀ : 𝔪₀ ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hx0 : gridX g (1 / 𝔪) 0 ω = 0 := by
    funext x
    simp [gridX]
  have hs0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  obtain ⟨hinv, hroot0⟩ := typicalImproveSteps_freePencil (l := l) E (1 / 𝔪) hγ m hm
  have h0 : rootPath E (1 / 𝔪) ρ m g ω 0 = contStep E (1 / 𝔪) ρ ((0 : Site l → ℝ), 0)
      (fun _ => m) := by
    rw [rootPath, hx0, hs0]
  have hfix : rootPath E (1 / 𝔪) ρ m g ω 0 = some (fun _ => m) := by
    rw [h0] at hsome ⊢
    unfold contStep at hsome ⊢
    split_ifs with hex
    · congr 1
      exact hex.unique hex.exists.choose_spec ⟨hroot0, fun x => by simpa using hρ⟩
    · rw [dif_neg hex] at hsome
      simp at hsome
  refine ⟨hfix, fun i => ?_⟩
  have hG : (typData E 𝔪 ρ m g ω 0).G = freeKernel l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) := by
    simp only [typData, branchData, hfix, Option.getD_some, hx0, hs0]
    exact hinv
  rw [hG, hs0]
  exact (hfacts 𝔪 h𝔪₀ l hl E hE m hm).2.2.2.2.2.2.1 i

/-- A node is good once the continued positive solution succeeds there and (13.3) holds with
error `t ≤ min(1, c_g)/8`: field and `Q` errors at most `t` and
`(1 − t)𝓛̄_s ≼ 𝓛 ≼ (1 + t)𝓛̄_s`. -/
theorem typicalImproveSteps_good {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ min 1 cg / 8) (hsome : (rootPath E (1 / 𝔪) ρ m g ω k).isSome)
    (hsup : supNorm (fun x => (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).ν x - m / (m.im : ℂ)) +
      opNorm (analyticQ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
          ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).G
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
            ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).β -
        refQ (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) (gridTime g k)) ≤ t)
    (hL1 : LoewnerLe ((1 - t) • refL (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
        ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) (gridTime g k))
      (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).Lap)
    (hL2 : LoewnerLe (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).Lap
      ((1 + t) • refL (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
        ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) (gridTime g k))) :
    comparisonStep_good E 𝔪 cg ρ m g ω k := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hsome
  have hroot := typicalImproveSteps_rootPath_root E (1 / 𝔪) ρ m g ω k hν
  have hνd : (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 = ν := by rw [hν]; rfl
  set d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
    ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) with hd
  set d0 := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m) with hd0
  set R := refL d0.Lap (d0.β / d0.m) (gridTime g k) with hR
  have hop0 : 0 ≤ opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) (gridTime g k)) :=
    Real.sInf_nonneg fun _ hs => hs.1
  have hsup0 : 0 ≤ supNorm (fun x => d.ν x - m / (m.im : ℂ)) :=
    le_trans (norm_nonneg _) (le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖)
      (Set.finite_range _).bddAbove (Classical.arbitrary _))
  have hc8 : min 1 cg / 8 ≤ 1 / 8 := by
    have := min_le_left 1 cg
    linarith
  have hform : ∀ (c : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ),
      f ⬝ᵥ ((c • A) *ᵥ f) = c * (f ⬝ᵥ (A *ᵥ f)) := fun c A f => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hR0 : ∀ f, 0 ≤ f ⬝ᵥ (R *ᵥ f) := fun f => by
    have h1 := hL1 f
    have h2 := hL2 f
    rw [hform] at h1 h2
    nlinarith
  refine ⟨hsome, ?_, ?_, ?_, fun f => ?_, fun f => ?_⟩
  · change IsPositiveRoot (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    rw [hνd]
    exact hroot
  · change supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 1 / 8
    linarith
  · have h1 : opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) (gridTime g k)) ≤
        min 1 cg / 8 := by linarith
    have h2 := opNormLe_opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) (gridTime g k))
    intro x
    refine (h2 x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _))
    exact pow_le_pow_left₀ hop0 h1 2
  · change f ⬝ᵥ (((7 / 8 : ℝ) • R) *ᵥ f) ≤ f ⬝ᵥ (d.Lap *ᵥ f)
    have h1 := hL1 f
    rw [hform] at h1 ⊢
    have := hR0 f
    nlinarith
  · change f ⬝ᵥ (d.Lap *ᵥ f) ≤ f ⬝ᵥ (((9 / 8 : ℝ) • R) *ᵥ f)
    have h2 := hL2 f
    rw [hform] at h2 ⊢
    have := hR0 f
    nlinarith

/-- Crude caps at a node where the node conditions hold: both summands of (13.7) are
polynomial in `𝔪`, `√ε + ‖v‖_∞ ≤ C𝔪^A` and `ε^{2/3} + ε ≤ C𝔪^A`, `ε = J₀/K`; and `ε ≥ 0`. -/
theorem typicalImproveSteps_crude (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C A 𝔪₁ : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    Real.sqrt ((clData E (1 / 𝔪) m.im p ν₀).J 0 / (clData E (1 / 𝔪) m.im p ν₀).m) +
        supNorm (clData E (1 / 𝔪) m.im p ν₀).v ≤ C * 𝔪 ^ A ∧
      ((clData E (1 / 𝔪) m.im p ν₀).J 0 / (clData E (1 / 𝔪) m.im p ν₀).m) ^ (2 / 3 : ℝ) +
        (clData E (1 / 𝔪) m.im p ν₀).J 0 / (clData E (1 / 𝔪) m.im p ν₀).m ≤ C * 𝔪 ^ A ∧
      0 ≤ (clData E (1 / 𝔪) m.im p ν₀).J 0 / (clData E (1 / 𝔪) m.im p ν₀).m := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪b, h𝔪b0, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  have ha : (0 : ℝ) < 2 * CL + 10 := by linarith
  obtain ⟨Cb, hCb, hbq⟩ := bQty_le (4 / min 1 cg) (2 * CL + 10) hCa ha
  set a := 2 * CL + 10 with hadef
  refine ⟨2 * Cb + 3, 3 * a + 1, max 𝔪b 2, by positivity, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hst, hνp, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q =>
    (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) q ν₀).getD 0 with hνdef
  have hbq' := hbq l E (1 / 𝔪) m.im 𝔪 ν _ p hst
  have hY : 0 < m.im := hst.2.1
  have hcl : branchCl E (1 / 𝔪) m.im ν p = clData E (1 / 𝔪) m.im p ν₀ := by
    simp only [branchCl]
    rw [hνp]
  rw [hcl] at hbq'
  have hsize := hst.2.2.2.2.2.2
  rw [hcl] at hsize
  obtain ⟨hcard, hmass, hm1, -⟩ := hsize
  set d := clData E (1 / 𝔪) m.im p ν₀ with hd
  -- Ward for the data of §13
  obtain ⟨hCeq, -, hmm, -, -⟩ := branchCl_scale (E := E) hγ hY ν p
  rw [hcl] at hCeq hmm
  set db := branchData (1 / (1 / 𝔪)) E (1 / 𝔪) ν p with hdb
  have hdbm : 0 < db.m := by
    change 0 < 1 / (1 / 𝔪)
    positivity
  have hdbβ : 0 < db.β := mul_pos hγ (Real.exp_pos _)
  have hdbroot : IsPositiveRoot (respHam p.1) E db.β db.ν := by
    change IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) (ν p)
    rw [hνp]
    exact hmarg.1
  obtain ⟨-, -, hrow⟩ := typicalImproveSteps_wardC (gen_herm p.1) (gen_real p.1) db hdbm hdbβ
    hdbroot rfl
  have hwd : ∀ a', ∑ b, ‖d.C a' b‖ ^ 2 = d.m * d.mass a' := fun a' => by
    rw [hCeq, hrow a', hmm a']
  have hmpos : ∀ b, 0 < d.mass b := fun b =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) (hmass b).1
  have hm0 : 0 < d.m := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) hm1
  have hD : ∀ a' b, d.D a' b ≤ 1 / d.mass b := fun a' b => by
    have h1 : ‖d.C a' b‖ ^ 2 ≤ d.m * d.mass a' := by
      rw [← hwd a']
      exact Finset.single_le_sum (f := fun b => ‖d.C a' b‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ b)
    simp only [RespData.D]
    rw [div_le_div_iff₀ (mul_pos (mul_pos hm0 (hmpos a')) (hmpos b)) (hmpos b)]
    nlinarith [hmpos b, sq_nonneg ‖d.C a' b‖]
  have hD0 : ∀ a' b, 0 ≤ d.D a' b := fun a' b => by
    simp only [RespData.D]
    exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm0 (hmpos a')) (hmpos b)).le
  have hterm : ∀ a' b, d.mass b * d.rho a' b ^ (2 * 0) * d.D a' b ^ 2 ≤ 𝔪 ^ a := fun a' b => by
    rw [Nat.mul_zero, pow_zero, mul_one]
    have h1 : d.mass b * d.D a' b ^ 2 ≤ 1 / d.mass b := by
      have := hD a' b
      have hm' := hmpos b
      calc d.mass b * d.D a' b ^ 2 ≤ d.mass b * (1 / d.mass b) ^ 2 := by
            gcongr
            exact hD0 a' b
        _ = 1 / d.mass b := by field_simp
    have h2 : 1 / d.mass b ≤ 𝔪 ^ a := by
      rw [div_le_iff₀ (hmpos b)]
      have h3 := (hmass b).1
      have h4 : 𝔪 ^ a * 𝔪 ^ (-a) = 1 := by
        rw [← Real.rpow_add h𝔪0]
        simp
      nlinarith [Real.rpow_pos_of_pos h𝔪0 a]
    linarith
  have hJ : d.J 0 ≤ 𝔪 ^ a * 𝔪 ^ a := by
    refine ciSup_le fun a' => ?_
    calc ∑ b, d.mass b * d.rho a' b ^ (2 * 0) * d.D a' b ^ 2 ≤ ∑ _b : Site l, 𝔪 ^ a :=
          Finset.sum_le_sum fun b _ => hterm a' b
      _ = (Fintype.card (Site l) : ℝ) * 𝔪 ^ a := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 𝔪 ^ a * 𝔪 ^ a := mul_le_mul_of_nonneg_right hcard (Real.rpow_pos_of_pos h𝔪0 _).le
  have hJ0 : 0 ≤ d.J 0 := by
    refine le_trans ?_ (le_ciSup (f := fun a' => ∑ b, d.mass b * d.rho a' b ^ (2 * 0) *
      d.D a' b ^ 2) (Set.finite_range _).bddAbove (Classical.arbitrary _))
    exact Finset.sum_nonneg fun b _ => by
      rw [Nat.mul_zero, pow_zero, mul_one]
      exact mul_nonneg (hmpos b).le (sq_nonneg _)
  set ε := d.J 0 / d.m with hε
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm0.le
  have hε : ε ≤ 𝔪 ^ (3 * a) := by
    have h1 : 1 / d.m ≤ 𝔪 ^ a := by
      rw [div_le_iff₀ hm0]
      have h4 : 𝔪 ^ a * 𝔪 ^ (-a) = 1 := by
        rw [← Real.rpow_add h𝔪0]
        simp
      nlinarith [Real.rpow_pos_of_pos h𝔪0 a]
    have e : 𝔪 ^ (3 * a) = 𝔪 ^ a * 𝔪 ^ a * 𝔪 ^ a := by
      rw [show 3 * a = a + a + a by ring, Real.rpow_add h𝔪0, Real.rpow_add h𝔪0]
    rw [e, hε, div_eq_mul_one_div]
    exact mul_le_mul hJ h1 (by positivity) (by positivity)
  have hP1 : 1 ≤ 𝔪 ^ (3 * a) := Real.one_le_rpow h𝔪1 (by linarith)
  have hsq : Real.sqrt ε ≤ 1 + ε := by
    nlinarith [Real.sq_sqrt hε0, Real.sqrt_nonneg ε]
  have hop : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ hs => hs.1
  have hbq2 : Real.sqrt ε + supNorm d.v ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ε := by
    have : bQty d = Real.sqrt ε + opNorm d.Vc + supNorm d.v := rfl
    linarith
  have hlog : 1 + Real.log 𝔪 ≤ 𝔪 := by
    have := Real.log_le_sub_one_of_pos h𝔪0
    linarith
  have hA : 𝔪 ^ (3 * a + 1) = 𝔪 ^ (3 * a) * 𝔪 := by
    rw [Real.rpow_add h𝔪0, Real.rpow_one]
  have hsq0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  refine ⟨?_, ?_, hε0⟩
  · calc Real.sqrt ε + supNorm d.v ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ε := hbq2
      _ ≤ Cb * 𝔪 * (2 * 𝔪 ^ (3 * a)) := by
          have h1 : Real.sqrt ε ≤ 2 * 𝔪 ^ (3 * a) := by linarith
          have h2 : 0 ≤ 1 + Real.log 𝔪 := by linarith [Real.log_nonneg h𝔪1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hCb.le) h1 hsq0 (by positivity)
      _ ≤ (2 * Cb + 3) * 𝔪 ^ (3 * a + 1) := by
          rw [hA]
          have e : (2 * Cb + 3) * (𝔪 ^ (3 * a) * 𝔪) =
              Cb * 𝔪 * (2 * 𝔪 ^ (3 * a)) + 3 * (𝔪 ^ (3 * a) * 𝔪) := by ring
          rw [e]
          have := mul_nonneg (Real.rpow_pos_of_pos h𝔪0 (3 * a)).le h𝔪0.le
          linarith
  · have h23 : ε ^ (2 / 3 : ℝ) ≤ 1 + ε := by
      rcases le_total ε 1 with h | h
      · have := Real.rpow_le_one hε0 h (by norm_num : (0 : ℝ) ≤ 2 / 3)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2 / 3 : ℝ) ≤ 1)
        rw [Real.rpow_one] at this
        linarith
    have h3 : (3 : ℝ) ≤ (2 * Cb + 3) * 𝔪 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos h𝔪0 (3 * a)).le
    calc ε ^ (2 / 3 : ℝ) + ε ≤ 3 * 𝔪 ^ (3 * a) := by linarith
      _ ≤ (2 * Cb + 3) * 𝔪 ^ (3 * a + 1) := by
          rw [hA]
          linarith

/-! ### The node bounds before the common stop -/

set_option maxHeartbeats 1000000 in
/-- The bounds at a node where the state tests of (13.24) hold at levels
`L_b = H_b = U_b = T₀`, `ν_b = Y^{.7}`, `Z_b = Y^{−.44}`, with `1 ≤ T₀`, `T₀⁴ ≤ Y`: (13.20)
`ε ≤ Ce^{−s}/Y²`; (13.22) for `‖v‖_∞`; the drift (13.23) of `Z'_i` with the counting matrix
`β̃|G̃|^{∘2}`; and the bracket of `Z'_i` over the step, `v∑_y(∂_yZ'_i)² ≤ Δs·CY^{−.44}Y^{−3/2}T₀e^{−2s/3}`
(through (13.19) and (13.23)). -/
theorem typicalImproveSteps_testNode (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C 𝔪₁ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ^ 4 ≤ m.im →
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ),
    typTests E 𝔪 cg ρ m g T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) ω j →
    let s := gridTime g j
    let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) j ω, s)
    let ν₀ := (rootPath E (1 / 𝔪) ρ m g ω j).getD 0
    let d := clData E (1 / 𝔪) m.im p ν₀
    let Zn : Site l → ℝ := fun i =>
      projMass l z m.im (remVar (1 / 𝔪) s) (typData E 𝔪 ρ m g ω j).G i
    d.J 0 / d.m ≤ C * Real.exp (-s) / m.im ^ 2 ∧
      supNorm d.v ≤ C * (Real.exp (-s) * m.im ^ (-0.44 : ℝ) + m.im ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-s) * (1 + T₀) + Real.sqrt (Real.exp (-s)) * (1 + T₀ ^ 2))) ∧
      (∀ i, (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p).re ≤
        -Zn i + (∑ k, remVar (1 / 𝔪) s * ‖(typData E 𝔪 ρ m g ω j).G i k‖ ^ 2 * Zn k) +
          C * (Real.sqrt (m.im ^ (-0.44 : ℝ)) * (supNorm d.v + Real.sqrt (Real.exp (-s)) / m.im) +
            Real.exp (-s) / m.im ^ 2)) ∧
      ∀ i, g.stepVarN (1 / 𝔪) j * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        (gridTime g (j + 1) - s) * (C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀ *
          Real.exp (-(2 / 3 * s)))) := by
  intro haE hcg hCL hCT haρ
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  have ha : (0 : ℝ) < 2 * CL + 10 := by linarith
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cf, 𝔪f, hCf, hSF⟩ := cl_smallFourth aE haE
  obtain ⟨Cb, 𝔪d, hCb, hFB⟩ := cl_feedback aE (4 / min 1 cg) (2 * CL + 10) haE hCa ha
  obtain ⟨Cp, 𝔪p, hCp, hPJ⟩ := cl_projection aE (4 / min 1 cg) (2 * CL + 10) haE hCa ha
  obtain ⟨Cl, 𝔪l, hCl, hLG⟩ := cl_legs aE haE
  refine ⟨Cf + Cb + Cp + Cp * Cl ^ 2, max (max 𝔪b 𝔪f) (max 𝔪d (max 𝔪p (max 𝔪l 1))),
    by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ g hT ρ T₀ hT1 hT4 ω j htest s p ν₀ d Zn
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪f : 𝔪f ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪r := le_trans (le_max_right _ _) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪r
  have h𝔪p : 𝔪p ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪r
  have h𝔪l : 𝔪l ≤ 𝔪 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h𝔪r
  have h𝔪1 : 1 ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h𝔪r
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨⟨hgood, hcol⟩, -, hZt⟩ := htest
  obtain ⟨hs0, hsle, hΔs0, -, -⟩ := typicalImproveSteps_time g j
  have hsT : p.2 ≤ CT * Real.log 𝔪 := hsle.trans hT
  have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
  obtain ⟨hst, hνp, -, hy, -, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  clear hbranch
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q =>
    (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) q ν₀).getD 0 with hνdef
  have hY : 0 < m.im := hst.2.1
  have hroot : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ := hmarg.1
  have hyν : ∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 2 * m.im := fun x => by
    obtain ⟨h1, h2⟩ := hy x
    have e : (clData E (1 / 𝔪) m.im p ν₀).y x = (ν₀ x).im / m.im := by
      simp only [RespData.y, clData, Complex.div_ofReal_im]
    rw [e, le_div_iff₀ hY] at h1
    rw [e, div_le_iff₀ hY] at h2
    constructor <;> linarith
  have hcl : branchCl E (1 / 𝔪) m.im ν p = d := by
    simp only [branchCl]
    rw [hνp]
  have hinv : InvBound d (4 / min 1 cg) := by
    have h := hst.2.2.2.2.2.1
    rwa [hcl] at h
  have hsize : PolySize d 𝔪 (2 * CL + 10) := by
    have h := hst.2.2.2.2.2.2
    rwa [hcl] at h
  have hGt : (branchData 𝔪 E (1 / 𝔪) ν p).G = (typData E 𝔪 ρ m g ω j).G := by
    change (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) (ν p))⁻¹ =
      (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹
    rw [hνp]
  have hGt' : (typData E 𝔪 ρ m g ω j).G = (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹ :=
    rfl
  have hCf' : Cf ≤ Cf + Cb + Cp + Cp * Cl ^ 2 := by
    have := mul_nonneg hCp.le (sq_nonneg Cl)
    linarith
  have hCb' : Cb ≤ Cf + Cb + Cp + Cp * Cl ^ 2 := by
    have := mul_nonneg hCp.le (sq_nonneg Cl)
    linarith
  have hCp' : Cp ≤ Cf + Cb + Cp + Cp * Cl ^ 2 := by
    have := mul_nonneg hCp.le (sq_nonneg Cl)
    linarith
  have hCl' : Cp * Cl ^ 2 ≤ Cf + Cb + Cp + Cp * Cl ^ 2 := by linarith
  set C := Cf + Cb + Cp + Cp * Cl ^ 2 with hC
  -- (13.20)
  have hL : ∀ x, muNorm l z.im 4 (wCol l z (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2)
      ν₀)⁻¹ x) ≤ T₀ := hcol.1
  have hε := (hSF 𝔪 h𝔪f l hl E hE m hm p.1 p.2 ν₀ T₀ (fun x => (hyν x).1) hT4 hL).2
  have hε0 : 0 ≤ Real.exp (-s) / m.im ^ 2 := by positivity
  refine ⟨hε.trans (by rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hCf' hε0),
    ?_, ?_, ?_⟩
  -- (13.22)
  · have hv := hFB 𝔪 h𝔪d l hl E hE m hm hlow p.1 p.2 ν₀ (m.im ^ (-0.44 : ℝ)) T₀ T₀ hs0 hroot hyν
      hinv hsize hZt hL hcol.2.1
    refine hv.trans (mul_le_mul_of_nonneg_right hCb' ?_)
    positivity
  -- the drift (13.23)
  · intro i
    have hMu := (hLG 𝔪 h𝔪l l hl E hE m hm hlow p.1 p.2 ν₀ T₀ T₀ T₀ hs0 hroot hyν hT1 hT1 hT1
      hcol).2.1
    have hyν' : ∀ x, m.im / 2 ≤ (ν (p.1, p.2) x).im ∧ (ν (p.1, p.2) x).im ≤ 2 * m.im := by
      intro x
      change m.im / 2 ≤ (ν p x).im ∧ (ν p x).im ≤ 2 * m.im
      rw [hνp]
      exact hyν x
    have hL' : ∀ x, muNorm l z.im 4 (wCol l z (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G x) ≤ T₀ := by
      intro x
      change muNorm l z.im 4 (wCol l z (branchData 𝔪 E (1 / 𝔪) ν p).G x) ≤ T₀
      rw [hGt]
      exact hcol.1 x
    have hMu' : MuBounded l z.im 2 4 (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
        T₀ ^ (2 / 3 : ℝ)))) (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G := by
      change MuBounded l z.im 2 4 _ (branchData 𝔪 E (1 / 𝔪) ν p).G
      rw [hGt]
      exact hMu
    have hZ' : ∀ i, projMass l z m.im (remVar (1 / 𝔪) (p.1, p.2).2)
        (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G i ≤ m.im ^ (-0.44 : ℝ) := by
      intro i
      change projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i ≤ _
      rw [hGt]
      exact hZt i
    have hpj := (hPJ 𝔪 h𝔪p l hl E hE m hm ν _ p.1 p.2 (m.im ^ (-0.44 : ℝ)) T₀ _ hst hs0 hyν'
      hT4 hL' hMu' hZ' i).1
    have hpN : ((pNat (branchData 𝔪 E (1 / 𝔪) ν p) *ᵥ fun k =>
        ((projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G k : ℝ) : ℂ)) i).re =
        ∑ k, remVar (1 / 𝔪) s * ‖(typData E 𝔪 ρ m g ω j).G i k‖ ^ 2 * Zn k := by
      simp only [mulVec, dotProduct, pNat, of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      change remVar (1 / 𝔪) p.2 * ‖(branchData 𝔪 E (1 / 𝔪) ν p).G i k‖ ^ 2 *
        projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G k = _
      rw [hGt]
    have hZp : projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i = Zn i := by
      rw [hGt]
    have hvcl : supNorm (branchCl E (1 / 𝔪) m.im ν p).v = supNorm d.v := by
      rw [hcl]
    have hpj2 : (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p).re ≤
        -projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i +
          ((pNat (branchData 𝔪 E (1 / 𝔪) ν p) *ᵥ fun k =>
            ((projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G k : ℝ) :
              ℂ)) i).re +
          Cp * Real.sqrt (m.im ^ (-0.44 : ℝ)) * (supNorm (branchCl E (1 / 𝔪) m.im ν p).v +
            Real.sqrt (Real.exp (-p.2)) / m.im) + Cp * Real.exp (-p.2) / m.im ^ 2 := hpj
    rw [hpN, hZp, hvcl] at hpj2
    refine hpj2.trans ?_
    have hA : 0 ≤ Real.sqrt (m.im ^ (-0.44 : ℝ)) * (supNorm d.v +
        Real.sqrt (Real.exp (-p.2)) / m.im) := by
      have : 0 ≤ supNorm d.v := le_trans (norm_nonneg _)
        (le_ciSup (f := fun x => ‖d.v x‖) (Set.finite_range _).bddAbove (Classical.arbitrary _))
      positivity
    have hB : 0 ≤ Real.exp (-p.2) / m.im ^ 2 := by positivity
    have e1 : Cp * Real.sqrt (m.im ^ (-0.44 : ℝ)) * (supNorm d.v +
        Real.sqrt (Real.exp (-p.2)) / m.im) = Cp * (Real.sqrt (m.im ^ (-0.44 : ℝ)) * (supNorm d.v +
        Real.sqrt (Real.exp (-p.2)) / m.im)) := by ring
    have e2 : Cp * Real.exp (-p.2) / m.im ^ 2 = Cp * (Real.exp (-p.2) / m.im ^ 2) := by ring
    change _ ≤ -Zn i + _ + C * (Real.sqrt (m.im ^ (-0.44 : ℝ)) *
      (supNorm d.v + Real.sqrt (Real.exp (-p.2)) / m.im) + Real.exp (-p.2) / m.im ^ 2)
    rw [e1, e2]
    nlinarith
  -- the bracket
  · intro i
    have hMu := (hLG 𝔪 h𝔪l l hl E hE m hm hlow p.1 p.2 ν₀ T₀ T₀ T₀ hs0 hroot hyν hT1 hT1 hT1
      hcol).2.1
    have hyν' : ∀ x, m.im / 2 ≤ (ν (p.1, p.2) x).im ∧ (ν (p.1, p.2) x).im ≤ 2 * m.im := by
      intro x
      change m.im / 2 ≤ (ν p x).im ∧ (ν p x).im ≤ 2 * m.im
      rw [hνp]
      exact hyν x
    have hL' : ∀ x, muNorm l z.im 4 (wCol l z (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G x) ≤ T₀ := by
      intro x
      change muNorm l z.im 4 (wCol l z (branchData 𝔪 E (1 / 𝔪) ν p).G x) ≤ T₀
      rw [hGt]
      exact hcol.1 x
    have hMu' : MuBounded l z.im 2 4 (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
        T₀ ^ (2 / 3 : ℝ)))) (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G := by
      change MuBounded l z.im 2 4 _ (branchData 𝔪 E (1 / 𝔪) ν p).G
      rw [hGt]
      exact hMu
    have hZ' : ∀ i, projMass l z m.im (remVar (1 / 𝔪) (p.1, p.2).2)
        (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G i ≤ m.im ^ (-0.44 : ℝ) := by
      intro i
      change projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i ≤ _
      rw [hGt]
      exact hZt i
    have hnz := (hPJ 𝔪 h𝔪p l hl E hE m hm ν _ p.1 p.2 (m.im ^ (-0.44 : ℝ)) T₀ _ hst hs0 hyν'
      hT4 hL' hMu' hZ' i).2
    have hZp : projMass l z m.im (remVar (1 / 𝔪) (p.1, p.2).2)
        (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G i ≤ m.im ^ (-0.44 : ℝ) := hZ' i
    set β := remVar (1 / 𝔪) s with hβ
    have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
    obtain ⟨hv0, hvle, -⟩ := typicalImproveSteps_stepVar g hγ.le j
    -- the coefficients against the noise coefficients
    have hnz2 : ∑ y, ‖noiseCoef (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p y‖ ^ 2 ≤
        Cp * projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i *
          m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
          (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ))))) ^ 2 :=
      hnz
    have hZp2 : projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i ≤
        m.im ^ (-0.44 : ℝ) := hZp
    have hlin : ∀ y, β * typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        ‖noiseCoef (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p y‖ ^ 2 := by
      intro y
      set fd := fderiv ℝ (fun Z => typicalImproveSteps_zC E 𝔪 ρ m ν₀ i (Z, p.2)) p.1
        (Pi.single y 1) with hfd
      have hn : ‖noiseCoef (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p y‖ ^ 2 =
          β * ‖fd‖ ^ 2 := by
        change ‖((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) * fd‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hβ0.le]
      have hz : typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y = fd.re := by
        simp only [typicalImproveSteps_zLin, hgood, ↓reduceIte]
        rfl
      rw [hn, hz]
      have h1 := Complex.abs_re_le_norm fd
      have h2 : fd.re ^ 2 ≤ ‖fd‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_left h2 hβ0.le
    have hsum : β * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        Cp * m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
          (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ))))) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y _ => hlin y).trans (hnz2.trans ?_)
      have h0 : 0 ≤ m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
          (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ))))) ^ 2 := by
        positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZp2 hCp.le) h0
      calc _ = Cp * projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i *
            (m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) * (Cl * Real.sqrt (Real.exp p.2 *
              (Real.exp p.2 ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ))))) ^ 2) := by ring
        _ ≤ Cp * m.im ^ (-0.44 : ℝ) * (m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
            (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
              T₀ ^ (2 / 3 : ℝ))))) ^ 2) := this
        _ = _ := by ring
    -- the scale of `A₂₄`
    have hA24 : (Real.exp (-p.2) * (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
        T₀ ^ (2 / 3 : ℝ))))) ^ 2 ≤ Cl ^ 2 * (T₀ * Real.exp (-(2 / 3 * p.2))) := by
      have hT23 : T₀ ^ (2 / 3 : ℝ) ≤ T₀ := by
        have := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      have he3 : Real.exp p.2 ^ (1 / 3 : ℝ) = Real.exp (p.2 / 3) := by
        rw [← Real.exp_mul]
        ring_nf
      have hin : 0 ≤ Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ)) := by positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt hin, he3]
      have e0 : Real.exp (-p.2) ^ 2 * (Real.exp p.2 * Real.exp (p.2 / 3)) =
          Real.exp (-(2 / 3 * p.2)) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have e : Real.exp (-p.2) ^ 2 * (Real.exp p.2 * (Real.exp (p.2 / 3) * T₀ ^ (2 / 3 : ℝ))) =
          Real.exp (-(2 / 3 * p.2)) * T₀ ^ (2 / 3 : ℝ) := by
        rw [← e0]
        ring
      calc Real.exp (-p.2) ^ 2 * (Cl ^ 2 * (Real.exp p.2 * (Real.exp (p.2 / 3) * T₀ ^ (2 / 3 : ℝ))))
          = Cl ^ 2 * (Real.exp (-(2 / 3 * p.2)) * T₀ ^ (2 / 3 : ℝ)) := by rw [← e]; ring
        _ ≤ Cl ^ 2 * (T₀ * Real.exp (-(2 / 3 * p.2))) := by
            rw [mul_comm (Real.exp _) (T₀ ^ _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT23 (Real.exp_pos _).le)
              (sq_nonneg _)
    have hS0 : 0 ≤ ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvb : g.stepVarN (1 / 𝔪) j * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        (gridTime g (j + 1) - s) * (β * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2) := by
      have := mul_le_mul_of_nonneg_right hvle hS0
      change _ ≤ (gridTime g (j + 1) - gridTime g j) * (remVar (1 / 𝔪) (gridTime g j) * _)
      nlinarith
    refine hvb.trans (mul_le_mul_of_nonneg_left (hsum.trans ?_) hΔs0)
    have hP : 0 ≤ Cp * m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) := by positivity
    calc Cp * m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
          (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ))))) ^ 2
        ≤ Cp * m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * (Cl ^ 2 * (T₀ *
          Real.exp (-(2 / 3 * p.2)))) := mul_le_mul_of_nonneg_left hA24 hP
      _ = Cp * Cl ^ 2 * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀ *
          Real.exp (-(2 / 3 * p.2))) := by ring
      _ ≤ C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀ * Real.exp (-(2 / 3 * p.2))) := by
          refine mul_le_mul_of_nonneg_right hCl' ?_
          have : 0 ≤ T₀ := by linarith
          positivity

/-! ### Elementary bounds for the closing of the exponents -/

/-- Powers separate: for `a < b`, `CY^a ≤ Y^b` for all large `Y`. -/
theorem typicalImproveSteps_eventually {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → C * Y ^ a ≤ Y ^ b := by
  refine ⟨max 1 (max C 1 ^ (1 / (b - a))), le_max_left _ _, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 < Y := by linarith
  have hba : 0 < b - a := by linarith
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have h1 : max C 1 ≤ Y ^ (b - a) := by
    have h2 : max C 1 ^ (1 / (b - a)) ≤ Y := le_trans (le_max_right _ _) hY
    have h3 := Real.rpow_le_rpow (by positivity) h2 hba.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hba.ne', Real.rpow_one] at h3
  have e : Y ^ b = Y ^ (b - a) * Y ^ a := by
    rw [← Real.rpow_add hY0]
    ring_nf
  rw [e]
  have hYa : 0 < Y ^ a := Real.rpow_pos_of_pos hY0 a
  have := le_max_left C 1
  nlinarith

/-- Powers beat a logarithm: for `a < b`, `CY^a log Y ≤ Y^b` for all large `Y`. -/
theorem typicalImproveSteps_eventuallyLog {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → C * Y ^ a * Real.log Y ≤ Y ^ b := by
  set ε := (b - a) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨Y₀, hY₀, h⟩ := typicalImproveSteps_eventually (show a + ε < b by rw [hε]; linarith)
    (max C 0 / ε)
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hlog : Real.log Y ≤ Y ^ ε / ε := Real.log_le_rpow_div hY0.le hε0
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hC : C * Y ^ a * Real.log Y ≤ max C 0 * Y ^ a * (Y ^ ε / ε) := by
    have hYa : 0 < Y ^ a := Real.rpow_pos_of_pos hY0 a
    have h1 : C * Y ^ a * Real.log Y ≤ max C 0 * Y ^ a * Real.log Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hYa.le) hlog0
    exact h1.trans (mul_le_mul_of_nonneg_left hlog (mul_nonneg (le_max_right _ _) hYa.le))
  refine hC.trans (le_of_eq_of_le ?_ (h Y hY))
  rw [Real.rpow_add hY0]
  ring

/-- Left Riemann sums of `e^{−s/2}`, `e^{−s}`, `e^{−2s/3}` along the nodes, for mesh at most
`1`: `∑_{j<K}Δs_j f_j ≤ 6c₁ + 3c₂ + 5c₃` when `f_j ≤ c₁e^{−s_j/2} + c₂e^{−s_j} + c₃e^{−2s_j/3}`. -/
theorem typicalImproveSteps_expSum {n : ℕ} (g : GridNodes n) (hmesh : g.mesh ≤ 1) (K : ℕ)
    (f : ℕ → ℝ) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hf : ∀ j < K, f j ≤ c₁ * Real.sqrt (Real.exp (-gridTime g j)) +
      c₂ * Real.exp (-gridTime g j) + c₃ * Real.exp (-(2 / 3 * gridTime g j))) :
    ∑ j ∈ Finset.range K, (gridTime g (j + 1) - gridTime g j) * f j ≤
      6 * c₁ + 3 * c₂ + 5 * c₃ := by
  have hm0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  have he : ∀ q : ℝ, 0 < q → q ≤ 1 → Real.exp (q * g.mesh) ≤ 3 := fun q hq hq1 => by
    have h1 : Real.exp (q * g.mesh) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by nlinarith)
    have := Real.exp_one_lt_d9
    linarith
  have r1 := typicalImproveSteps_riemann g (show (0 : ℝ) < 1 / 2 by norm_num) K
  have r2 := typicalImproveSteps_riemann g (show (0 : ℝ) < 1 by norm_num) K
  have r3 := typicalImproveSteps_riemann g (show (0 : ℝ) < 2 / 3 by norm_num) K
  have e1 := he (1 / 2) (by norm_num) (by norm_num)
  have e2 := he 1 (by norm_num) le_rfl
  have e3 := he (2 / 3) (by norm_num) (by norm_num)
  have hsq : ∀ j, Real.sqrt (Real.exp (-gridTime g j)) = Real.exp (-(1 / 2 * gridTime g j)) :=
    fun j => by rw [← Real.exp_half]; ring_nf
  have hstep : ∀ j ∈ Finset.range K, (gridTime g (j + 1) - gridTime g j) * f j ≤
      c₁ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(1 / 2 * gridTime g j))) +
      c₂ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(1 * gridTime g j))) +
      c₃ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(2 / 3 * gridTime g j))) := by
    intro j hj
    have hΔ := (typicalImproveSteps_time g j).2.2.1
    have := mul_le_mul_of_nonneg_left (hf j (Finset.mem_range.mp hj)) hΔ
    rw [hsq, one_mul] at *
    nlinarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have b1 : ∑ j ∈ Finset.range K, (gridTime g (j + 1) - gridTime g j) *
      Real.exp (-(1 / 2 * gridTime g j)) ≤ 6 := by
    refine r1.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have b2 : ∑ j ∈ Finset.range K, (gridTime g (j + 1) - gridTime g j) *
      Real.exp (-(1 * gridTime g j)) ≤ 3 := by
    refine r2.trans ?_
    rw [div_one]
    exact e2
  have b3 : ∑ j ∈ Finset.range K, (gridTime g (j + 1) - gridTime g j) *
      Real.exp (-(2 / 3 * gridTime g j)) ≤ 5 := by
    refine r3.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have := mul_le_mul_of_nonneg_left b1 hc₁
  have := mul_le_mul_of_nonneg_left b2 hc₂
  have := mul_le_mul_of_nonneg_left b3 hc₃
  linarith

/-- The node increments telescope: `∑_{j<k}Δs_j = s_k`. -/
theorem typicalImproveSteps_timeSum {n : ℕ} (g : GridNodes n) (k : ℕ) :
    ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) = gridTime g k := by
  rw [Finset.sum_range_sub (fun j => gridTime g j)]
  have hs0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  rw [hs0, sub_zero]

/-- `∑_{j<k}Δs_j^{3/2} ≤ √δ_g s_k`. -/
theorem typicalImproveSteps_powSum {n : ℕ} (g : GridNodes n) (k : ℕ) :
    ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
      Real.sqrt g.mesh * gridTime g k := by
  rw [← typicalImproveSteps_timeSum g k, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨-, -, hΔ0, hΔm, -⟩ := typicalImproveSteps_time g j
  set Δ := gridTime g (j + 1) - gridTime g j
  have e : Δ ^ (3 / 2 : ℝ) = Δ * Real.sqrt Δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hΔ0 (by norm_num)]
    norm_num
  rw [e, mul_comm (Real.sqrt g.mesh)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔm) hΔ0

/-- The nodes up to `k_{T₀}` have `s_k ≤ log T₀`, for `T₀ ≥ 1`. -/
theorem typicalImproveSteps_nodeT0 {n : ℕ} (g : GridNodes n) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {k : ℕ}
    (hk : k ≤ nodeT0 g T₀) : gridTime g k ≤ Real.log T₀ := by
  classical
  set S := (Finset.range (n + 1)).filter fun k => gridTime g k ≤ Real.log T₀ with hS
  have hs0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  have h0 : 0 ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨by simp, by rw [hs0]; exact Real.log_nonneg hT₀⟩
  obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have hN : nodeT0 g T₀ = k₁ := by
    unfold nodeT0
    exact he
  rw [hN] at hk
  have hmono : gridTime g k ≤ gridTime g k₁ := by
    simp only [gridTime]
    refine g.strictMono.monotone ?_
    rw [Fin.mk_le_mk]
    exact min_le_min_right n hk
  exact hmono.trans (Finset.mem_filter.mp hk₁).2

/-- The diagonal entries of a bracket `v∑_y B_yᴴB_y` with operator bound `t`:
`v∑_y|B_y(x, x)|² ≤ t`. -/
theorem typicalImproveSteps_diagBracket {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t)
    (B : Site l → Matrix (Site l) (Site l) ℂ)
    (h : OpNormLe ((v : ℂ) • ∑ y, (B y)ᴴ * B y) t) (x : Site l) :
    v * ∑ y, ‖B y x x‖ ^ 2 ≤ t := by
  set M := (v : ℂ) • ∑ y, (B y)ᴴ * B y with hM
  have hent : ‖M x x‖ ≤ t := by
    have h1 := h (Pi.single x 1)
    have e1 : ∑ c, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) c‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x (fun c _ hc => by simp [hc]) (by simp)]
      simp
    have e2 : ‖(M *ᵥ Pi.single x (1 : ℂ)) x‖ ^ 2 ≤ ∑ c, ‖(M *ᵥ Pi.single x (1 : ℂ)) c‖ ^ 2 :=
      Finset.single_le_sum (f := fun c => ‖(M *ᵥ Pi.single x (1 : ℂ)) c‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    rw [e1, mul_one] at h1
    have e3 : (M *ᵥ Pi.single x (1 : ℂ)) x = M x x := by simp [mulVec_single]
    rw [e3] at e2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by norm_num)).mp (e2.trans h1)
  have hMx : M x x = ((v * ∑ y, ∑ z, ‖B y z x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hM, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      smul_eq_mul]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [hMx, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hent
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hv) hent
  exact Finset.single_le_sum (f := fun z => ‖B y z x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)

section Affine

variable {F' G' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem tis_iFD_affine (L : F' →L[ℝ] G') (c : G') {X : G' → H'} {W : Set G'}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F'} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

end Affine

/-- A second-order coefficient in `Z` is at most the norm of the full second derivative. -/
theorem typicalImproveSteps_quad_le {F : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 3 F W) {p : (Site l → ℝ) × ℝ} (hp : p ∈ W)
    (y y' : Site l) :
    ‖iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 ![Pi.single y 1, Pi.single y' 1]‖ ≤
      ‖iteratedFDeriv ℝ 2 F p‖ := by
  have e : (fun Z => F (Z, p.2)) =
      fun Z => F (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z + ((0 : Site l → ℝ), p.2)) := by
    funext Z
    simp
  have hx : ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ p.1 + ((0 : Site l → ℝ), p.2) = p := by
    simp
  rw [e, tis_iFD_affine _ _ hW hF (by rw [hx]; exact hp) (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  have hn : ∀ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    intro i
    fin_cases i <;> simp [Prod.norm_def, Pi.norm_single]
  have hp1 : ∏ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    simp only [hn, Finset.prod_const_one]
  rw [hp1, mul_one]

/-! ### Pathwise closing: telescoping and the Grönwall bound of `Z'` -/

/-- Telescoping a one-step expansion: if `|a_{j+1} − a_j − d_j − e_j| ≤ r_j` for `j < k`, then
`|a_k − a_0| ≤ ∑|d_j| + |∑e_j| + ∑r_j`. -/
theorem typicalImproveSteps_telescope (a d e r : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, |a (j + 1) - a j - d j - e j| ≤ r j) :
    |a k - a 0| ≤ (∑ j ∈ Finset.range k, |d j|) + |∑ j ∈ Finset.range k, e j| +
      ∑ j ∈ Finset.range k, r j := by
  have hsum : a k - a 0 = (∑ j ∈ Finset.range k, (a (j + 1) - a j - d j - e j)) +
      (∑ j ∈ Finset.range k, d j) + ∑ j ∈ Finset.range k, e j := by
    rw [← Finset.sum_range_sub a k, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have h1 : |∑ j ∈ Finset.range k, (a (j + 1) - a j - d j - e j)| ≤ ∑ j ∈ Finset.range k, r j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
      h j (Finset.mem_range.mp hj))
  have h2 : |∑ j ∈ Finset.range k, d j| ≤ ∑ j ∈ Finset.range k, |d j| :=
    Finset.abs_sum_le_sum_abs _ _
  have h3 := abs_add_le ((∑ j ∈ Finset.range k, (a (j + 1) - a j - d j - e j)) +
    ∑ j ∈ Finset.range k, d j) (∑ j ∈ Finset.range k, e j)
  have h4 := abs_add_le (∑ j ∈ Finset.range k, (a (j + 1) - a j - d j - e j))
    (∑ j ∈ Finset.range k, d j)
  linarith

/-- The real or imaginary part, as a real-linear map. -/
def typicalImproveSteps_part (b : Bool) : ℂ →L[ℝ] ℝ :=
  if b then Complex.reCLM else Complex.imCLM

/-- The real and imaginary parts are at most the modulus, and commute with real factors. -/
theorem typicalImproveSteps_part_facts (b : Bool) :
    (∀ z : ℂ, |typicalImproveSteps_part b z| ≤ ‖z‖) ∧
      ∀ (r : ℝ) (z : ℂ), typicalImproveSteps_part b ((r : ℂ) * z) =
        r * typicalImproveSteps_part b z := by
  cases b
  · refine ⟨fun z => ?_, fun r z => ?_⟩
    · simp only [typicalImproveSteps_part, Bool.false_eq_true, ↓reduceIte, Complex.imCLM_apply]
      exact Complex.abs_im_le_norm z
    · simp only [typicalImproveSteps_part, Bool.false_eq_true, ↓reduceIte, Complex.imCLM_apply,
        Complex.im_ofReal_mul]
  · refine ⟨fun z => ?_, fun r z => ?_⟩
    · simp only [typicalImproveSteps_part, ↓reduceIte, Complex.reCLM_apply]
      exact Complex.abs_re_le_norm z
    · simp only [typicalImproveSteps_part, ↓reduceIte, Complex.reCLM_apply,
        Complex.re_ofReal_mul]

/-- The real or imaginary part of a one-step expansion with `ΔZ = √v w`, `w` real:
`|A − B − Δs·G − ∑_yΔZ_yL_y − (v/2)(wᵀHw − tr H)| ≤ R` gives the same bound for the part,
with `∑_yΔZ_yL_y` and `H` replaced by their parts. -/
theorem typicalImproveSteps_partExpand (b : Bool) {A B G : ℂ} (L : Site l → ℂ)
    (H : Matrix (Site l) (Site l) ℂ) {Δs v R : ℝ} (w : Site l → ℝ)
    (h : ‖A - B - (Δs : ℂ) * G - (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * L y) -
      ((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace)‖ ≤ R) :
    |typicalImproveSteps_part b A - typicalImproveSteps_part b B -
      Δs * typicalImproveSteps_part b G -
      Real.sqrt v * (∑ y, w y * typicalImproveSteps_part b (L y)) -
      v / 2 * (w ⬝ᵥ (H.map (typicalImproveSteps_part b) *ᵥ w) -
        (H.map (typicalImproveSteps_part b)).trace)| ≤ R := by
  obtain ⟨hn, hm⟩ := typicalImproveSteps_part_facts b
  set f := typicalImproveSteps_part b
  refine le_trans (le_of_eq ?_) ((hn _).trans h)
  congr 1
  have hq : (fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) =
      ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) * H y y' := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by push_cast; ring
  rw [hq]
  simp only [map_sub, hm, map_sum, Matrix.trace, Matrix.diag, dotProduct, mulVec, Matrix.map_apply,
    Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  · congr 2
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- The Grönwall step for the maximum of `Z'` (§13.6, the row sums of `𝒫^♮` and (13.23)): if
`Z_i(j+1) − Z_i(j) − (M_i(j+1) − M_i(j)) ≤ Δ_j(−Z_i(j) + ∑_l P_{il}(j)Z_l(j) + D_j) + R_j` with
`P ≥ 0`, row sums at most `1 + 3x`, `0 ≤ x ≤ 1/3`, `0 ≤ Δ_j ≤ 1`, `D_j, R_j ≥ 0`, `M_i(0) = 0` and
`|M_i(j)| ≤ N`, then `Z_i(k) ≤ N + (max(0, max_l Z_l(0)) + ∑_{j<k}(Δ_j(3N + D_j) + R_j))
exp(3x∑_{j<k}Δ_j)`. -/
theorem typicalImproveSteps_zGronwall (Zs M : ℕ → Site l → ℝ) (P : ℕ → Site l → Site l → ℝ)
    (Δ D R : ℕ → ℝ) {x N : ℝ} (k : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) (hN : 0 ≤ N)
    (hΔ0 : ∀ j, 0 ≤ Δ j) (hΔ1 : ∀ j, Δ j ≤ 1) (hD : ∀ j, 0 ≤ D j) (hR : ∀ j, 0 ≤ R j)
    (hP0 : ∀ j i l, 0 ≤ P j i l) (hPs : ∀ j < k, ∀ i, ∑ l, P j i l ≤ 1 + 3 * x)
    (hM0 : ∀ i, M 0 i = 0) (hMN : ∀ j ≤ k, ∀ i, |M j i| ≤ N)
    (hstep : ∀ j < k, ∀ i, Zs (j + 1) i - Zs j i - (M (j + 1) i - M j i) ≤
      Δ j * (-Zs j i + (∑ l, P j i l * Zs j l) + D j) + R j) (i : Site l) :
    Zs k i ≤ N + (max 0 (Finset.univ.sup' Finset.univ_nonempty (Zs 0)) +
      ∑ j ∈ Finset.range k, (Δ j * (3 * N + D j) + R j)) *
        Real.exp (3 * x * ∑ j ∈ Finset.range k, Δ j) := by
  set U : ℕ → Site l → ℝ := fun j i => Zs j i - M j i with hU
  set F : ℕ → ℝ := fun j => max 0 (Finset.univ.sup' Finset.univ_nonempty (U j)) with hF
  have hUF : ∀ j i, U j i ≤ F j := fun j i =>
    le_trans (Finset.le_sup' (U j) (Finset.mem_univ i)) (le_max_right _ _)
  have hF0 : ∀ j, 0 ≤ F j := fun j => le_max_left _ _
  have hstepF : ∀ j < k, F (j + 1) ≤ (1 + 3 * x * Δ j) * F j + (Δ j * (3 * N + D j) + R j) := by
    intro j hj
    have hrhs : 0 ≤ (1 + 3 * x * Δ j) * F j + (Δ j * (3 * N + D j) + R j) := by
      have := hΔ0 j
      have := hD j
      have := hR j
      have := hF0 j
      positivity
    refine max_le hrhs (Finset.sup'_le _ _ fun i _ => ?_)
    have hs := hstep j hj i
    have hMj := abs_le.mp (hMN j hj.le i)
    have hPU : ∑ l, P j i l * Zs j l ≤ (1 + 3 * x) * (F j + N) := by
      calc ∑ l, P j i l * Zs j l ≤ ∑ l, P j i l * (F j + N) := Finset.sum_le_sum fun l _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hP0 j i l)
            have h1 := hUF j l
            have h2 := (abs_le.mp (hMN j hj.le l)).2
            simp only [hU] at h1
            linarith
        _ = (∑ l, P j i l) * (F j + N) := by rw [Finset.sum_mul]
        _ ≤ (1 + 3 * x) * (F j + N) :=
            mul_le_mul_of_nonneg_right (hPs j hj i) (by linarith [hF0 j])
    have hUi := hUF j i
    simp only [hU] at hUi ⊢
    have hΔ := hΔ0 j
    have hΔ1' := hΔ1 j
    have h1 : Δ j * (-Zs j i + (∑ l, P j i l * Zs j l) + D j) ≤
        Δ j * (-(Zs j i - M j i) + (1 + 3 * x) * F j + (2 + 3 * x) * N + D j) := by
      refine mul_le_mul_of_nonneg_left ?_ hΔ
      nlinarith
    have h2 : (1 - Δ j) * (Zs j i - M j i) ≤ (1 - Δ j) * F j :=
      mul_le_mul_of_nonneg_left hUi (by linarith)
    have h3 : Δ j * ((2 + 3 * x) * N) ≤ Δ j * (3 * N) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hΔ
    nlinarith
  have hG := typicalImproveSteps_gronwall F Δ (fun j => Δ j * (3 * N + D j) + R j) (x := 3 * x)
    (by linarith) hΔ0 (fun j => by have := hΔ0 j; have := hD j; have := hR j; positivity)
    (hF0 0) k hstepF
  have hF0' : F 0 = max 0 (Finset.univ.sup' Finset.univ_nonempty (Zs 0)) := by
    simp only [hF, hU, hM0, sub_zero]
  have hk := hUF k i
  have hMk := (abs_le.mp (hMN k le_rfl i)).2
  simp only [hU] at hk
  rw [hF0'] at hG
  linarith

/-- In the window `Y = Im m` is large: for any `Y₀`, for large `𝔪`, `Y₀ ≤ Y`, `1 ≤ Y ≤ log 𝔪`,
`log 𝔪 ≤ Y/c_Y` with `c_Y = min(a_E, 1)/(4π)`, and `|Re m| ≤ 1/2` (Lemma 2 [fr:root]). -/
theorem typicalImproveSteps_largeY (aE : ℝ) (haE : 0 < aE) (Y₀ : ℝ) : ∃ 𝔪₀ : ℝ, 2 ≤ 𝔪₀ ∧
    ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    Y₀ ≤ m.im ∧ 1 ≤ m.im ∧ m.im ≤ Real.log 𝔪 ∧
      Real.log 𝔪 ≤ m.im / (min aE 1 / (4 * Real.pi)) ∧ |m.re| ≤ 1 / 2 := by
  obtain ⟨𝔪w, h𝔪w1, hwin⟩ := typicalImproveSteps_window aE haE
  set cY := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  refine ⟨max (max 𝔪w 2) (Real.exp ((|Y₀| + 1) / cY)), le_trans (le_max_right _ _)
    (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm
  have h𝔪w : 𝔪w ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪e : Real.exp ((|Y₀| + 1) / cY) ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  obtain ⟨hlo, hhi, hre⟩ := hwin 𝔪 h𝔪w l hl E hE m hm
  have hlog : (|Y₀| + 1) / cY ≤ Real.log 𝔪 := by
    rw [← Real.log_exp ((|Y₀| + 1) / cY)]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  have h1 : |Y₀| + 1 ≤ cY * Real.log 𝔪 := by
    have := mul_le_mul_of_nonneg_left hlog hcY0.le
    rwa [mul_div_cancel₀ _ hcY0.ne'] at this
  have hY : |Y₀| + 1 ≤ m.im := h1.trans hlo
  refine ⟨le_trans (le_abs_self Y₀) (by linarith), by linarith [abs_nonneg Y₀], hhi, ?_, hre⟩
  rw [le_div_iff₀ hcY0, mul_comm]
  exact hlo

section Stopped

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The first-order coefficients of the field `ν/Y` at the site `x` of §13.6, real
(`b = true`) or imaginary (`b = false`) part, stopped at `τ`. -/
def typicalImproveSteps_nuLin (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (τ : GridSpace (Site l) n Ωs → ℕ) (c : Site l × Bool) (j : ℕ) (ω : GridSpace (Site l) n Ωs)
    (y : Site l) : ℝ := by
  classical
  exact if j < τ ω then typicalImproveSteps_part c.2
    (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω c.1 c.1) else 0

/-- The second-order coefficients of the field `ν/Y` at the site `x`, real or imaginary part,
stopped at `τ`. -/
def typicalImproveSteps_nuQuad (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (τ : GridSpace (Site l) n Ωs → ℕ) (c : Site l × Bool) (j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Matrix (Site l) (Site l) ℝ := by
  classical
  exact if j < τ ω then (comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j c.1 c.1
    ω).map (typicalImproveSteps_part c.2) else 0

/-- The first-order coefficients of `Z'_i`, stopped at `τ`. -/
def typicalImproveSteps_zLinS (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (τ : GridSpace (Site l) n Ωs → ℕ) (i : Site l) (j : ℕ) (ω : GridSpace (Site l) n Ωs)
    (y : Site l) : ℝ := by
  classical
  exact if j < τ ω then typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y else 0

/-- The second-order coefficients of `Z'_i`, stopped at `τ`. -/
def typicalImproveSteps_zQuadS (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (τ : GridSpace (Site l) n Ωs → ℕ) (i : Site l) (j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Matrix (Site l) (Site l) ℝ := by
  classical
  exact if j < τ ω then typicalImproveSteps_zQuad E 𝔪 cg ρ m g i j ω else 0

end Stopped

set_option maxHeartbeats 1000000 in
/-- The field improves pathwise (§13.6): before the common stop, on steps inside the ball,
with small cubes of the steps and small martingale and chaos sums of the field,
`‖ν̃ − m‖_∞ ≤ Y^{.7}/2` (drift at most `2‖v‖_∞`, summed through (13.7)). -/
theorem typicalImproveSteps_nuPath (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cb Ab 𝔪₁ : ℝ, 1 ≤ Cb ∧ 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ T₀ : ℝ, ∀ (τ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ),
    k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n →
    rootPath E γ ρ m g ω 0 = some (fun _ => m) →
    (∀ j : Fin n, ‖gridX g γ ((j : ℕ) + 1) ω - gridX g γ j ω‖ + (g.time j.succ - g.time j.castSucc) <
      1 / Cb * V ^ (-Ab)) →
    ∑ j ∈ Finset.range n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 < V ^ (-Ab - 1) / Cb →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN γ j) *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω y * drawAt ω j y| <
      m.im ^ (-0.3 : ℝ) / 16) →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, g.stepVarN γ j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω).trace)| <
      m.im ^ (-0.3 : ℝ) / 16) →
    supNorm (fun x => (rootPath E γ ρ m g ω k).getD 0 x - m) ≤ m.im ^ (0.7 : ℝ) / 2 := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪e, hC1, hA1, hexp⟩ :=
    comparisonStep_expand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C₂, 𝔪d, hC₂, hdrift⟩ := comparisonNode_drift aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Y₀, hY₀1, hY₀⟩ := typicalImproveSteps_eventually (show (-0.4 : ℝ) < -0.3 by norm_num) 32
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE Y₀
  refine ⟨C₁, A₁, max (max 𝔪e 𝔪d) (max 𝔪y (7 * C₁)), hC1, hA1, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT hmesh γ V ρ T₀ τ ω k hk h0 hball hcube hmart
    hchaos
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 7 * C₁ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY₀, hY1, hYlog, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hstep := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT
  clear hexp
  have hkτ : k ≤ earlyStop E 𝔪 cg ρ m g T₀ ω := le_trans hk (le_trans (min_le_left _ _) (min_le_right _ _))
  have hkn : k ≤ n := le_trans hk (min_le_right _ _)
  obtain ⟨-, htests, hints⟩ := typStop_prefix (Ωs := Ωs) E 𝔪 cg ρ m g T₀ T₀ T₀ T₀
    (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω
  have hint := (hints (by positivity) (by positivity) k (le_min hkτ hkn)).1
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : 0 < V := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h𝔪8 : 𝔪 ^ 8 ≤ V := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  -- the node expansions, real and imaginary parts, at each site
  set u : ℕ → Site l → ℂ := fun j x => (clData E γ m.im (gridX g γ j ω, gridTime g j)
    ((rootPath E γ ρ m g ω j).getD 0)).ν x with hu
  set R : ℕ → ℝ := fun j => C₁ * V ^ A₁ * (‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 +
    (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) with hR
  have hpart : ∀ (x : Site l) (b : Bool) (j : ℕ), j < k →
      |typicalImproveSteps_part b (u (j + 1) x) - typicalImproveSteps_part b (u j x) -
        (gridTime g (j + 1) - gridTime g j) * typicalImproveSteps_part b
          (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
            ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x) -
        (Real.sqrt (g.stepVarN γ j) * (∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω y * drawAt ω j y) +
          g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω).trace))| ≤ R j := by
    intro x b j hj
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hjτ : j < min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω) := lt_of_lt_of_le hj (le_trans hk (min_le_left _ _))
    have hgood : comparisonStep_good E 𝔪 cg ρ m g ω j := (htests j (lt_of_lt_of_le hj hkτ)).1.1
    have hb := hball ⟨j, hjn⟩
    have hd := gridTime_succ_sub g ⟨j, hjn⟩
    simp only at hd
    rw [← hd] at hb
    obtain ⟨-, hX⟩ := hstep ω j hjn hgood hb
    have h1 := hX (fun d => diagonal d.ν) (by simp [comparisonNode_obs]) x x
    have hZ : gridX g γ (j + 1) ω - gridX g γ j ω =
        fun y => Real.sqrt (g.stepVarN γ j) * drawAt ω j y := gridX_succ_sub g γ j hjn ω
    have hlin : ∀ y, comparisonStep_lin (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y x x =
        comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x := fun y => by
      simp only [comparisonStep_linProc, hgood, ↓reduceIte]
      rfl
    have hquad : comparisonStep_quad (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x =
        comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j x x ω := by
      simp only [comparisonStep_quadProc, hgood, ↓reduceIte]
      rfl
    have hZy : ∀ y, (gridX g γ (j + 1) ω - gridX g γ j ω) y =
        Real.sqrt (g.stepVarN γ j) * drawAt ω j y := fun y => congrFun hZ y
    have h1' : ‖diagonal (clData E γ m.im (gridX g γ (j + 1) ω, gridTime g (j + 1))
            ((rootPath E γ ρ m g ω (j + 1)).getD 0)).ν x x -
          diagonal (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).ν x x -
          ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) * genM γ (comparisonNode_fn E γ m.im ρ
            (fun d => diagonal d.ν) ((rootPath E γ ρ m g ω j).getD 0))
              (gridX g γ j ω, gridTime g j) x x -
          (∑ y, (((gridX g γ (j + 1) ω - gridX g γ j ω) y : ℝ) : ℂ) *
            comparisonStep_lin (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
              ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y x x) -
          ((g.stepVarN γ j / 2 : ℝ) : ℂ) * ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ
            (comparisonStep_quad (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
              ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x *ᵥ
              fun y => (drawAt ω j y : ℂ)) -
            (comparisonStep_quad (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
              ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x).trace)‖ ≤
          R j := h1
    simp only [hlin, hquad, Matrix.diagonal_apply_eq, hZy] at h1'
    have h2 := typicalImproveSteps_partExpand b
      (fun y => comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x)
      (comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j x x ω)
      (fun y => drawAt ω j y) (A := u (j + 1) x) (B := u j x)
      (G := genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x)
      (Δs := gridTime g (j + 1) - gridTime g j) (v := g.stepVarN γ j) (R := R j) h1'
    have hlinS : ∀ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω y =
        typicalImproveSteps_part b
          (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x) := fun y => by
      simp only [typicalImproveSteps_nuLin, hjτ, ↓reduceIte]
    have hquadS : typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω =
        (comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j x x ω).map
          (typicalImproveSteps_part b) := by
      simp only [typicalImproveSteps_nuQuad, hjτ, ↓reduceIte]
    simp only [hlinS, hquadS]
    have hc : ∑ y, typicalImproveSteps_part b
        (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x) * drawAt ω j y =
        ∑ y, drawAt ω j y * typicalImproveSteps_part b
        (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x) :=
      Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hc]
    refine le_of_eq_of_le ?_ h2
    congr 1
    ring
  -- the drift through (13.7)
  have hdr : ∀ (x : Site l) (b : Bool), ∑ j ∈ Finset.range k,
      |(gridTime g (j + 1) - gridTime g j) * typicalImproveSteps_part b
        (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
          ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x)| ≤
      2 * m.im ^ (-0.4 : ℝ) := by
    intro x b
    have h1 : ∀ j ∈ Finset.range k, |(gridTime g (j + 1) - gridTime g j) *
        typicalImproveSteps_part b (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
          ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x)| ≤
        2 * ((gridTime g (j + 1) - gridTime g j) *
          (Real.sqrt ((clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).J 0 / (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).m) +
          supNorm (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).v)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hgood : comparisonStep_good E 𝔪 cg ρ m g ω j :=
        (htests j (lt_of_lt_of_le hj' hkτ)).1.1
      obtain ⟨hs0, hsle, hΔ0, -, -⟩ := typicalImproveSteps_time g j
      have hg := (hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0) hs0 (hsle.trans hT) hgood.2).1 x
      rw [abs_mul, abs_of_nonneg hΔ0]
      have hp := (typicalImproveSteps_part_facts b).1 (genM γ (comparisonNode_fn E γ m.im ρ
        (fun d => diagonal d.ν) ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω,
          gridTime g j) x x)
      have hsq := Real.sqrt_nonneg ((clData E γ m.im (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0)).J 0 / (clData E γ m.im (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0)).m)
      have := mul_le_mul_of_nonneg_left (hp.trans hg) hΔ0
      nlinarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have : (comparisonInts E (1 / 𝔪) ρ m g ω k).1 = ∑ j ∈ Finset.range k,
        (gridTime g (j + 1) - gridTime g j) * (Real.sqrt ((clData E γ m.im
          (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)).J 0 /
          (clData E γ m.im (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)).m) +
          supNorm (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).v) := rfl
    rw [← this]
    linarith
  -- the remainders
  have hRsum : ∑ j ∈ Finset.range k, R j ≤ 2 * V⁻¹ := by
    have hc : ∑ j ∈ Finset.range k, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 ≤
        V ^ (-A₁ - 1) / C₁ := by
      refine le_trans ?_ hcube.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
        fun _ _ _ => by positivity
    have hp := typicalImproveSteps_powSum g k
    have hsk : gridTime g k ≤ 7 * 𝔪 := by
      have h1 := ((typicalImproveSteps_time g k).2.1).trans hT
      have h2 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
      have h3 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
      nlinarith
    have hsk0 : 0 ≤ gridTime g k := (typicalImproveSteps_time g k).1
    have hsm : Real.sqrt g.mesh ≤ V ^ (-(A₁ + 3)) := by
      rw [show V ^ (-(A₁ + 3)) = Real.sqrt (V ^ (-(2 * A₁ + 6))) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf]
      exact Real.sqrt_le_sqrt hmesh
    have hsum : ∑ j ∈ Finset.range k, R j = C₁ * V ^ A₁ *
        ((∑ j ∈ Finset.range k, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3) +
          ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    have hCV : 0 ≤ C₁ * V ^ A₁ := by positivity
    have e1 : C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁) = V⁻¹ := by
      have h6 : V ^ A₁ * V ^ (-A₁ - 1) = V⁻¹ := by
        rw [← Real.rpow_add hV0, show A₁ + (-A₁ - 1) = -1 by ring, Real.rpow_neg_one]
      calc C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁) = (C₁ / C₁) * (V ^ A₁ * V ^ (-A₁ - 1)) := by ring
        _ = V⁻¹ := by rw [div_self (by linarith), h6, one_mul]
    have e2 : C₁ * V ^ A₁ * (V ^ (-(A₁ + 3)) * (7 * 𝔪)) = 7 * C₁ * 𝔪 / V ^ 3 := by
      have : V ^ A₁ * V ^ (-(A₁ + 3)) = (V ^ 3)⁻¹ := by
        rw [← Real.rpow_add hV0, show A₁ + -(A₁ + 3) = -(3 : ℝ) by ring, Real.rpow_neg hV0.le]
        norm_cast
      rw [div_eq_mul_inv, ← this]
      ring
    have h3 : 7 * C₁ * 𝔪 / V ^ 3 ≤ V⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) hV0]
      have h4 : 7 * C₁ * 𝔪 ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right h𝔪C h𝔪0.le
      have h5 : 𝔪 * 𝔪 ≤ V ^ 2 := by
        have ha : 𝔪 ^ 2 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hb : V ≤ V ^ 2 := by nlinarith
        nlinarith
      have h6 := mul_le_mul_of_nonneg_right (h4.trans h5) hV0.le
      rw [one_mul, show V ^ 3 = V ^ 2 * V by ring]
      exact h6
    have hp' : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
        V ^ (-(A₁ + 3)) * (7 * 𝔪) :=
      hp.trans (mul_le_mul hsm hsk hsk0 (by positivity))
    calc C₁ * V ^ A₁ * ((∑ j ∈ Finset.range k, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3) +
          ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))
        ≤ C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁ + V ^ (-(A₁ + 3)) * (7 * 𝔪)) :=
          mul_le_mul_of_nonneg_left (add_le_add hc hp') hCV
      _ = V⁻¹ + 7 * C₁ * 𝔪 / V ^ 3 := by rw [mul_add, e1, e2]
      _ ≤ 2 * V⁻¹ := by linarith
  -- each part at each site
  have hsite : ∀ (x : Site l) (b : Bool), |typicalImproveSteps_part b (u k x) -
      typicalImproveSteps_part b (u 0 x)| ≤
      2 * m.im ^ (-0.4 : ℝ) + 3 / 2 * (m.im ^ (-0.3 : ℝ) / 16) + 2 * V⁻¹ := by
    intro x b
    have ht := typicalImproveSteps_telescope (fun j => typicalImproveSteps_part b (u j x))
      (fun j => (gridTime g (j + 1) - gridTime g j) * typicalImproveSteps_part b
        (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
          ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x))
      (fun j => Real.sqrt (g.stepVarN γ j) * (∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω y * drawAt ω j y) +
          g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω).trace))
      R k (fun j hj => hpart x b j hj)
    have he : |∑ j ∈ Finset.range k, (Real.sqrt (g.stepVarN γ j) *
        (∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω y * drawAt ω j y) +
          g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω).trace))| ≤
        3 / 2 * (m.im ^ (-0.3 : ℝ) / 16) := by
      rw [Finset.sum_add_distrib]
      have e : ∑ j ∈ Finset.range k, g.stepVarN γ j / 2 *
          (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω).trace) =
          1 / 2 * ∑ j ∈ Finset.range k, g.stepVarN γ j *
          (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω).trace) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      have h1 := (hmart (x, b)).le
      have h2 := (hchaos (x, b)).le
      have h3 := abs_add_le (∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN γ j) *
        ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω y * drawAt ω j y)
        (1 / 2 * ∑ j ∈ Finset.range k, g.stepVarN γ j *
          (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) (x, b) j ω).trace))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
      linarith
    have := hdr x b
    linarith
  -- assembling
  have hu0 : ∀ x, u 0 x = m / (m.im : ℂ) := fun x => by
    simp only [hu, clData, h0, Option.getD_some]
  have hYsc : 32 * m.im ^ (-0.4 : ℝ) ≤ m.im ^ (-0.3 : ℝ) := by
    have := hY₀ m.im hYY₀
    linarith
  have hVsc : 4 * V⁻¹ ≤ m.im ^ (-0.3 : ℝ) / 8 := by
    rw [← div_eq_mul_inv]
    have h1 : m.im ≤ 𝔪 := hYlog.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
    have h2 : m.im ^ (0.3 : ℝ) ≤ 𝔪 := by
      calc m.im ^ (0.3 : ℝ) ≤ m.im ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = m.im := Real.rpow_one _
        _ ≤ 𝔪 := h1
    have h3 : m.im ^ (-0.3 : ℝ) = (m.im ^ (0.3 : ℝ))⁻¹ := Real.rpow_neg hY0.le _
    rw [h3, div_le_div_iff₀ hV0 (by norm_num)]
    have h4 : 32 * 𝔪 ≤ V := by
      have : 32 * 𝔪 ≤ 𝔪 ^ 8 := by
        have h5 : (32 : ℝ) ≤ 𝔪 ^ 7 := by
          calc (32 : ℝ) ≤ 2 ^ 7 := by norm_num
            _ ≤ 𝔪 ^ 7 := pow_le_pow_left₀ (by norm_num) h𝔪2 7
        nlinarith [pow_succ 𝔪 7]
      linarith
    have h5 : 0 < m.im ^ (0.3 : ℝ) := Real.rpow_pos_of_pos hY0 _
    have h6 : (m.im ^ (0.3 : ℝ))⁻¹ * m.im ^ (0.3 : ℝ) = 1 := inv_mul_cancel₀ h5.ne'
    nlinarith
  have hnorm : ∀ x, ‖u k x - m / (m.im : ℂ)‖ ≤ m.im ^ (-0.3 : ℝ) / 2 := by
    intro x
    have hre := hsite x true
    have him := hsite x false
    have hc0 := Real.rpow_nonneg hY0.le (-0.3 : ℝ)
    rw [hu0] at hre him
    simp only [typicalImproveSteps_part, ↓reduceIte, Complex.reCLM_apply, Bool.false_eq_true,
      Complex.imCLM_apply] at hre him
    calc ‖u k x - m / (m.im : ℂ)‖ ≤ |(u k x - m / (m.im : ℂ)).re| + |(u k x - m / (m.im : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(u k x).re - (m / (m.im : ℂ)).re| + |(u k x).im - (m / (m.im : ℂ)).im| := by
          rw [Complex.sub_re, Complex.sub_im]
      _ ≤ _ := by linarith
  refine ciSup_le fun x => ?_
  show ‖(rootPath E γ ρ m g ω k).getD 0 x - m‖ ≤ _
  have e : (rootPath E γ ρ m g ω k).getD 0 x - m = (m.im : ℂ) * (u k x - m / (m.im : ℂ)) := by
    have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0.ne'
    simp only [hu, clData]
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  have h7 : m.im * (m.im ^ (-0.3 : ℝ) / 2) = m.im ^ (0.7 : ℝ) / 2 := by
    rw [mul_div_assoc', ← Real.rpow_one_add' hY0.le (by norm_num)]
    norm_num
  calc m.im * ‖u k x - m / (m.im : ℂ)‖ ≤ m.im * (m.im ^ (-0.3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (hnorm x) hY0.le
    _ = _ := h7

/-! ### Pathwise closing of `Z'` -/

/-- A step ball of radius `V^{−A'}/C'` lies in the ball of radius `V^{−A}/C` for `C ≤ C'`,
`A ≤ A'`, `V ≥ 1`. -/
theorem typicalImproveSteps_ballMono {V C C' A A' x : ℝ} (hV : 1 ≤ V) (hC : 0 < C) (hCC : C ≤ C')
    (hAA : A ≤ A') (h : x < 1 / C' * V ^ (-A')) : x < 1 / C * V ^ (-A) := by
  have h1 : V ^ (-A') ≤ V ^ (-A) := Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have h2 : 1 / C' ≤ 1 / C := one_div_le_one_div_of_le hC hCC
  have h3 : 0 ≤ V ^ (-A') := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ 1 / C := by positivity
  calc x < 1 / C' * V ^ (-A') := h
    _ ≤ 1 / C * V ^ (-A) := mul_le_mul h2 h1 h3 h4

/-- The same monotonicity for the threshold `V^{−A−1}/C` of the cubes of the steps. -/
theorem typicalImproveSteps_cubeMono {V C C' A A' x : ℝ} (hV : 1 ≤ V) (hC : 0 < C) (hCC : C ≤ C')
    (hAA : A ≤ A') (h : x < V ^ (-A' - 1) / C') : x < V ^ (-A - 1) / C := by
  have h1 : V ^ (-A' - 1) ≤ V ^ (-A - 1) := Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have h3 : 0 ≤ V ^ (-A' - 1) := Real.rpow_nonneg (by linarith) _
  calc x < V ^ (-A' - 1) / C' := h
    _ ≤ V ^ (-A' - 1) / C := div_le_div_of_nonneg_left h3 hC hCC
    _ ≤ V ^ (-A - 1) / C := div_le_div_of_nonneg_right h1 hC.le

/-- The same monotonicity for the mesh condition `δ_g ≤ V^{−(2A+6)}`. -/
theorem typicalImproveSteps_meshMono {V A A' x : ℝ} (hV : 1 ≤ V) (hAA : A ≤ A')
    (h : x ≤ V ^ (-(2 * A' + 6))) : x ≤ V ^ (-(2 * A + 6)) :=
  h.trans (Real.rpow_le_rpow_of_exponent_le hV (by linarith))

/-- The Taylor remainders of the steps sum to at most `2V^{−1}` (row K-G4): if the cubes of the
steps sum to less than `V^{−A₁−1}/C₁`, `δ_g ≤ V^{−(2A₁+6)}`, the horizon is at most `7 log 𝔪`,
`𝔪 ≥ max(2, 7C₁)` and `𝔪⁸ ≤ V`. -/
theorem typicalImproveSteps_remSum {n : ℕ} (g : GridNodes n) {C₁ A₁ 𝔪 V : ℝ} (hC1 : 1 ≤ C₁)
    (h𝔪C : 7 * C₁ ≤ 𝔪) (h𝔪8 : 𝔪 ^ 8 ≤ V)
    (hT : g.time (Fin.last n) ≤ 7 * Real.log 𝔪) (hmesh : g.mesh ≤ V ^ (-(2 * A₁ + 6)))
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hcube : ∑ j ∈ Finset.range n, a j ^ 3 < V ^ (-A₁ - 1) / C₁)
    {k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range k, C₁ * V ^ A₁ * (a j ^ 3 + (gridTime g (j + 1) - gridTime g j) ^
      (3 / 2 : ℝ)) ≤ 2 * V⁻¹ := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ 𝔪 ^ 8 := one_le_pow₀ (by linarith)
    linarith
  have hV0 : 0 < V := by linarith
  have hc : ∑ j ∈ Finset.range k, a j ^ 3 ≤ V ^ (-A₁ - 1) / C₁ := by
    refine le_trans ?_ hcube.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun j _ _ => pow_nonneg (ha j) 3
  have hp := typicalImproveSteps_powSum g k
  have hsk : gridTime g k ≤ 7 * 𝔪 := by
    have h1 := ((typicalImproveSteps_time g k).2.1).trans hT
    have h2 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
    linarith
  have hsk0 : 0 ≤ gridTime g k := (typicalImproveSteps_time g k).1
  have hsm : Real.sqrt g.mesh ≤ V ^ (-(A₁ + 3)) := by
    rw [show V ^ (-(A₁ + 3)) = Real.sqrt (V ^ (-(2 * A₁ + 6))) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf]
    exact Real.sqrt_le_sqrt hmesh
  have hsum : ∑ j ∈ Finset.range k, C₁ * V ^ A₁ * (a j ^ 3 +
      (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) = C₁ * V ^ A₁ *
      ((∑ j ∈ Finset.range k, a j ^ 3) +
        ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  have hCV : 0 ≤ C₁ * V ^ A₁ := by positivity
  have e1 : C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁) = V⁻¹ := by
    have h6 : V ^ A₁ * V ^ (-A₁ - 1) = V⁻¹ := by
      rw [← Real.rpow_add hV0, show A₁ + (-A₁ - 1) = -1 by ring, Real.rpow_neg_one]
    calc C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁) = (C₁ / C₁) * (V ^ A₁ * V ^ (-A₁ - 1)) := by ring
      _ = V⁻¹ := by rw [div_self (by linarith), h6, one_mul]
  have e2 : C₁ * V ^ A₁ * (V ^ (-(A₁ + 3)) * (7 * 𝔪)) = 7 * C₁ * 𝔪 / V ^ 3 := by
    have : V ^ A₁ * V ^ (-(A₁ + 3)) = (V ^ 3)⁻¹ := by
      rw [← Real.rpow_add hV0, show A₁ + -(A₁ + 3) = -(3 : ℝ) by ring, Real.rpow_neg hV0.le]
      norm_cast
    rw [div_eq_mul_inv, ← this]
    ring
  have h3 : 7 * C₁ * 𝔪 / V ^ 3 ≤ V⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) hV0]
    have h4 : 7 * C₁ * 𝔪 ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right h𝔪C h𝔪0.le
    have h5 : 𝔪 * 𝔪 ≤ V ^ 2 := by
      have ha : 𝔪 ^ 2 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hb : V ≤ V ^ 2 := by nlinarith
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right (h4.trans h5) hV0.le
    rw [one_mul, show V ^ 3 = V ^ 2 * V by ring]
    exact h6
  have hp' : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
      V ^ (-(A₁ + 3)) * (7 * 𝔪) :=
    hp.trans (mul_le_mul hsm hsk hsk0 (by positivity))
  calc C₁ * V ^ A₁ * ((∑ j ∈ Finset.range k, a j ^ 3) +
        ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))
      ≤ C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁ + V ^ (-(A₁ + 3)) * (7 * 𝔪)) :=
        mul_le_mul_of_nonneg_left (add_le_add hc hp') hCV
    _ = V⁻¹ + 7 * C₁ * 𝔪 / V ^ 3 := by rw [mul_add, e1, e2]
    _ ≤ 2 * V⁻¹ := by linarith

/-- An entry of a field is at most its sup norm. -/
theorem typicalImproveSteps_supEntry (v : Site l → ℂ) (x : Site l) : ‖v x‖ ≤ supNorm v := by
  unfold supNorm
  exact le_ciSup (f := fun x => ‖v x‖) (Set.finite_range _).bddAbove x

/-- A successful option is `some` of its value. -/
theorem typicalImproveSteps_some_getD {α : Type*} {o : Option α} (d : α) (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o with
  | none => simp at h
  | some a => rfl

/-- `e^{1/2} ≤ 2`. -/
theorem typicalImproveSteps_expHalf {t : ℝ} (ht : t ≤ 1 / 2) : Real.exp t ≤ 2 := by
  have h1 : Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr ht
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos (1 / 2)
  nlinarith

/-- The exponent bookkeeping of row P9-Z: with `a = √(Y^{−.44})`, `1 ≤ T₀`, `T₀² ≤ Y^{.02}`,
`Y ≥ 1`, the two coefficients of the extra drift are at most `(2C² + C)Y^{−.66}` and
`(3C² + C)Y^{−.66}`. -/
theorem typicalImproveSteps_zCoeffs {Y T₀ C : ℝ} (hY : 1 ≤ Y) (hT1 : 1 ≤ T₀)
    (hT2 : T₀ ^ 2 ≤ Y ^ (0.02 : ℝ)) (hC : 0 < C) :
    C ^ 2 * Real.sqrt (Y ^ (-0.44 : ℝ)) * Y ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2) +
        C * Real.sqrt (Y ^ (-0.44 : ℝ)) / Y ≤ (2 * C ^ 2 + C) * Y ^ (-0.66 : ℝ) ∧
      C ^ 2 * Real.sqrt (Y ^ (-0.44 : ℝ)) * (Y ^ (-0.44 : ℝ) + Y ^ (-(1 / 2 : ℝ)) * (1 + T₀)) +
        C / Y ^ 2 ≤ (3 * C ^ 2 + C) * Y ^ (-0.66 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hs : Real.sqrt (Y ^ (-0.44 : ℝ)) = Y ^ (-0.22 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]; norm_num
  have hu1 : 1 ≤ Y ^ (0.02 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hTT : T₀ ≤ T₀ ^ 2 := by nlinarith
  have hA : 1 + T₀ ^ 2 ≤ 2 * Y ^ (0.02 : ℝ) := by linarith
  have hB : 1 + T₀ ≤ 2 * Y ^ (0.02 : ℝ) := by linarith
  have e1 : Y ^ (-0.22 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * Y ^ (0.02 : ℝ) = Y ^ (-0.7 : ℝ) := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; norm_num
  have e2 : Y ^ (-0.22 : ℝ) / Y = Y ^ (-1.22 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hY0]; norm_num
  have e3 : Y ^ (-0.22 : ℝ) * Y ^ (-0.44 : ℝ) = Y ^ (-0.66 : ℝ) := by
    rw [← Real.rpow_add hY0]; norm_num
  have e4 : 1 / Y ^ 2 = Y ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hY0.le, one_div]; norm_cast
  have m1 : Y ^ (-0.7 : ℝ) ≤ Y ^ (-0.66 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have m2 : Y ^ (-1.22 : ℝ) ≤ Y ^ (-0.66 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have m3 : Y ^ (-2 : ℝ) ≤ Y ^ (-0.66 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have p1 : 0 ≤ Y ^ (-0.22 : ℝ) * Y ^ (-(1 / 2 : ℝ)) := by positivity
  rw [hs]
  constructor
  · have h1 : Y ^ (-0.22 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2) ≤ 2 * Y ^ (-0.7 : ℝ) := by
      rw [← e1]
      nlinarith
    have h2 : C * Y ^ (-0.22 : ℝ) / Y = C * Y ^ (-1.22 : ℝ) := by
      rw [mul_div_assoc, e2]
    have h3 : C ^ 2 * Y ^ (-0.22 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2) =
        C ^ 2 * (Y ^ (-0.22 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2)) := by ring
    rw [h2, h3]
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    have := mul_le_mul_of_nonneg_left h1 hC2
    have := mul_le_mul_of_nonneg_left m1 hC2
    have := mul_le_mul_of_nonneg_left m2 hC.le
    nlinarith
  · have h1 : Y ^ (-0.22 : ℝ) * (Y ^ (-(1 / 2 : ℝ)) * (1 + T₀)) ≤ 2 * Y ^ (-0.7 : ℝ) := by
      rw [← e1]
      nlinarith
    have h2 : C / Y ^ 2 = C * Y ^ (-2 : ℝ) := by
      rw [← e4]; ring
    have h3 : C ^ 2 * Y ^ (-0.22 : ℝ) * (Y ^ (-0.44 : ℝ) + Y ^ (-(1 / 2 : ℝ)) * (1 + T₀)) =
        C ^ 2 * (Y ^ (-0.22 : ℝ) * Y ^ (-0.44 : ℝ)) +
          C ^ 2 * (Y ^ (-0.22 : ℝ) * (Y ^ (-(1 / 2 : ℝ)) * (1 + T₀))) := by ring
    rw [h2, h3, e3]
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    have := mul_le_mul_of_nonneg_left h1 hC2
    have := mul_le_mul_of_nonneg_left m1 hC2
    have := mul_le_mul_of_nonneg_left m3 hC.le
    nlinarith

set_option maxHeartbeats 1000000 in
/-- `Z'` improves pathwise (§13.6, (13.23) and the row sums of `𝒫^♮` by Ward): before the
common stop, on steps inside the ball, with small cubes of the steps and martingale and chaos
sums of `Z'` below `Y^{−.45}/8` at every site and node, `Z'_i ≤ Y^{−.44}/2` at every site. -/
theorem typicalImproveSteps_zPath (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cb Ab 𝔪₁ : ℝ, 1 ≤ Cb ∧ 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    |E| / (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ^ 4 ≤ m.im → T₀ ^ 2 ≤ m.im ^ (0.02 : ℝ) →
    Real.log T₀ ≤ Real.log m.im / 100 →
    ∀ (τ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ),
    k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n →
    rootPath E (1 / 𝔪) ρ m g ω 0 = some (fun _ => m) →
    (∀ j : Fin n, ‖gridX g (1 / 𝔪) ((j : ℕ) + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (g.time j.succ - g.time j.castSucc) < 1 / Cb * ((l : ℝ) ^ 2) ^ (-Ab)) →
    ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 <
      ((l : ℝ) ^ 2) ^ (-Ab - 1) / Cb →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_zLinS E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω y * drawAt ω j y| <
      m.im ^ (-0.45 : ℝ) / 8) →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω).trace)| <
      m.im ^ (-0.45 : ℝ) / 8) →
    ∀ i, projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g k))
      (typData E 𝔪 ρ m g ω k).G i ≤ m.im ^ (-0.44 : ℝ) / 2 := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪e, hC1, hA1, hexp⟩ :=
    comparisonStep_expand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cz, Az, 𝔪z, hCz, hAz, hzexp⟩ :=
    typicalImproveSteps_zExpand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C, 𝔪t, hC, htest⟩ := typicalImproveSteps_testNode aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Ch, 𝔪h, hCh, hnode0⟩ := typicalImproveSteps_node0 aE haE
  obtain ⟨Y₁, -, hY₁⟩ := typicalImproveSteps_eventually (show (-1 : ℝ) < -0.44 by norm_num)
    (80 * Ch)
  obtain ⟨Y₂, -, hY₂⟩ := typicalImproveSteps_eventuallyLog (show (-0.45 : ℝ) < -0.44 by norm_num) 1
  obtain ⟨Y₃, -, hY₃⟩ := typicalImproveSteps_eventually (show (-0.66 : ℝ) < -0.44 by norm_num)
    (80 * (6 * (2 * C ^ 2 + C) + 3 * (3 * C ^ 2 + C)))
  obtain ⟨Y₄, -, hY₄⟩ := typicalImproveSteps_eventuallyLog (show (-0.3 : ℝ) < 0 by norm_num) 1
  obtain ⟨Y₅, -, hY₅⟩ := typicalImproveSteps_eventually (show (-0.3 : ℝ) < 0 by norm_num) 3
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE
    (max (max Y₁ Y₂) (max (max Y₃ Y₄) Y₅))
  refine ⟨max C₁ Cz, max A₁ Az, max (max (max 𝔪e 𝔪z) (max 𝔪t 𝔪h)) (max 𝔪y (max (7 * Cz) 3)),
    le_trans hC1 (le_max_left _ _), le_trans hA1 (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hlow n Ωs _ g hT hmesh ρ hρ T₀ hT1 hT4 hT2 hTlog τ ω k
    hk h0 hball hcube hmart hchaos i
  subst hρ
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪z : 𝔪z ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪t : 𝔪t ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪h : 𝔪h ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 7 * Cz ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪3 : 3 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, hYlog, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hYY₁ : Y₁ ≤ m.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYY
  have hYY₂ : Y₂ ≤ m.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYY
  have hYY₃ : Y₃ ≤ m.im := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hYY
  have hYY₄ : Y₄ ≤ m.im := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hYY
  have hYY₅ : Y₅ ≤ m.im := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hYY)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have h𝔪8 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hT7 : g.time (Fin.last n) ≤ 7 * Real.log 𝔪 :=
    hT.trans (mul_le_mul_of_nonneg_right hCT hlog0)
  have hstep := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT
  have hzstep := hzexp 𝔪 h𝔪z l hl hlC E hE m hm hgap n Ωs g hT
  have htst := htest 𝔪 h𝔪t l hl hlC E hE m hm hgap hlow n Ωs g hT T₀ hT1 hT4
  clear hexp hzexp htest
  obtain ⟨hτN, htests, -⟩ := typStop_prefix (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ T₀
    T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω
  have hkτ : k ≤ earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω :=
    le_trans hk (le_trans (min_le_left _ _) (min_le_right _ _))
  have hkn : k ≤ n := le_trans hk (min_le_right _ _)
  have hkτ' : k ≤ min (τ ω) (earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω) :=
    le_trans hk (min_le_left _ _)
  -- the objects of the Grönwall step
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → Site l → ℝ, ∀ j i, Zs j i =
      projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g j))
        (typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).G i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℕ → Site l → ℝ, ∀ j i, Mt j i =
      ∑ j' ∈ Finset.range j, (Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        (∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω y * drawAt ω j' y) +
        g.stepVarN (1 / 𝔪) j' / 2 * (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg
          (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω *ᵥ drawAt ω j') -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω).trace)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Site l → Site l → ℝ, ∀ j i l', P j i l' =
      remVar (1 / 𝔪) (gridTime g j) *
        ‖(typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).G i l'‖ ^ 2 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ → ℝ, ∀ j, Δ j = gridTime g (j + 1) - gridTime g j :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j, D j = C * (Real.sqrt (m.im ^ (-0.44 : ℝ)) *
      (supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v +
        Real.sqrt (Real.exp (-gridTime g j)) / m.im) + Real.exp (-gridTime g j) / m.im ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, ∀ j, R j = Cz * ((l : ℝ) ^ 2) ^ Az *
      (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
        (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := ⟨_, fun _ => rfl⟩
  set x : ℝ := m.im ^ (-0.3 : ℝ) with hx
  set N : ℝ := m.im ^ (-0.45 : ℝ) / 4 with hN
  have hx0 : 0 ≤ x := Real.rpow_nonneg hY0.le _
  have hx3 : x ≤ 1 / 3 := by
    have := hY₅ m.im hYY₅
    rw [Real.rpow_zero] at this
    linarith
  have hN0 : 0 ≤ N := by positivity
  have hΔ0 : ∀ j, 0 ≤ Δ j := fun j => by rw [hΔ]; exact (typicalImproveSteps_time g j).2.2.1
  have hm1 : g.mesh ≤ 1 := hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by
    have : 0 ≤ max A₁ Az := le_trans hA1 (le_max_left _ _)
    linarith))
  have hΔ1 : ∀ j, Δ j ≤ 1 := fun j => by
    rw [hΔ]; exact ((typicalImproveSteps_time g j).2.2.2.1).trans hm1
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    rw [hD]
    have : 0 ≤ supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v :=
      le_trans (norm_nonneg _) (typicalImproveSteps_supEntry _ i)
    positivity
  have hR0 : ∀ j, 0 ≤ R j := fun j => by
    rw [hR]
    have := (typicalImproveSteps_time g j).2.2.1
    have : 0 ≤ (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) := Real.rpow_nonneg this _
    have : 0 ≤ Cz := by linarith
    positivity
  have hP0 : ∀ j i l', 0 ≤ P j i l' := fun j i l' => by
    rw [hP]; unfold remVar; positivity
  -- the nodes before the stop
  have hgoodj : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j :=
    fun j hj => (htests j (lt_of_lt_of_le hj hkτ)).1.1
  have hballs : ∀ j < k, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < 1 / (max C₁ Cz) * ((l : ℝ) ^ 2) ^ (-(max A₁ Az)) := by
    intro j hj
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hb := hball ⟨j, hjn⟩
    have hd := gridTime_succ_sub g ⟨j, hjn⟩
    simp only at hd
    rw [← hd] at hb
    exact hb
  have hPs : ∀ j < k, ∀ i, ∑ l', P j i l' ≤ 1 + 3 * x := by
    intro j hj i
    have hgood := hgoodj j hj
    have hsome := typicalImproveSteps_some_getD (0 : Site l → ℂ) hgood.1
    have hroot := typicalImproveSteps_rootPath_root E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j hsome
    have hβ : 0 < remVar (1 / 𝔪) (gridTime g j) := by unfold remVar; positivity
    have hν := (htests j (lt_of_lt_of_le hj hkτ)).2.1
    have hν' : ∀ j', m.im * (1 - x) ≤ ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD
        0 j').im ∧ ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0 j').im ≤
          m.im * (1 + x) := by
      intro j'
      have h1 := (typicalImproveSteps_supEntry _ j').trans hν
      have h2 := Complex.abs_im_le_norm ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω
        j).getD 0 j' - m)
      rw [Complex.sub_im] at h2
      have h3 : m.im * x = m.im ^ (0.7 : ℝ) := by
        rw [hx, ← Real.rpow_one_add' hY0.le (by norm_num)]; norm_num
      have h4 := abs_le.mp (h2.trans h1)
      constructor <;> nlinarith
    have hrs := typicalImproveSteps_rowSum hβ hroot hY0 hx0 hx3 hν' i
    simp only [hP]
    rw [← Finset.mul_sum]
    exact hrs
  have hMN : ∀ j ≤ k, ∀ i, |Mt j i| ≤ N := by
    intro j hj i
    have hlinS : ∑ j' ∈ Finset.range j, Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        ∑ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω)) i j' ω y *
            drawAt ω j' y =
        ∑ j' ∈ Finset.range j, Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        ∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω y *
            drawAt ω j' y := by
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hlt : j' < min (τ ω) (earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω) :=
        lt_of_lt_of_le (Finset.mem_range.mp hj') (hj.trans hkτ')
      simp only [typicalImproveSteps_zLinS, hlt, ↓reduceIte]
    have hquadS : ∑ j' ∈ Finset.range j, g.stepVarN (1 / 𝔪) j' *
        (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω)) i j' ω *ᵥ
            drawAt ω j') -
          (typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
            (fun ω => min (τ ω) (earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω)) i j'
              ω).trace) =
        ∑ j' ∈ Finset.range j, g.stepVarN (1 / 𝔪) j' *
        (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω *ᵥ
            drawAt ω j') -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω).trace) := by
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hlt : j' < min (τ ω) (earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω) :=
        lt_of_lt_of_le (Finset.mem_range.mp hj') (hj.trans hkτ')
      simp only [typicalImproveSteps_zQuadS, hlt, ↓reduceIte]
    have h1 := hmart i j hj
    have h2 := hchaos i j hj
    rw [hlinS] at h1
    rw [hquadS] at h2
    have e : Mt j i = (∑ j' ∈ Finset.range j, Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        (∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω y *
            drawAt ω j' y)) + 1 / 2 * ∑ j' ∈ Finset.range j, g.stepVarN (1 / 𝔪) j' *
        (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω *ᵥ
            drawAt ω j') -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω).trace) := by
      rw [hMt, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j' _ => by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hN]
    linarith
  have hstepZ : ∀ j < k, ∀ i, Zs (j + 1) i - Zs j i - (Mt (j + 1) i - Mt j i) ≤
      Δ j * (-Zs j i + (∑ l', P j i l' * Zs j l') + D j) + R j := by
    intro j hj i
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hgood := hgoodj j hj
    have hb := hballs j hj
    have hb1 : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) :=
      typicalImproveSteps_ballMono hV1 (by linarith) (le_max_left _ _) (le_max_left _ _) hb
    have hb2 : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < 1 / Cz * ((l : ℝ) ^ 2) ^ (-Az) :=
      typicalImproveSteps_ballMono hV1 (by linarith) (le_max_right _ _) (le_max_right _ _) hb
    have hsucc := (hstep ω j hjn hgood hb1).1
    have hz : |projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g (j + 1)))
          (typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (j + 1)).G i -
        projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g j))
          (typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).G i -
        (gridTime g (j + 1) - gridTime g j) * (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪
          (((l : ℝ) ^ 2) ^ (-aρ)) m ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0) i)
          (gridX g (1 / 𝔪) j ω, gridTime g j)).re -
        (∑ y, (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y *
          typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y) -
        g.stepVarN (1 / 𝔪) j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg
          (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω).trace)| ≤ R j := by
      rw [hR]
      exact hzstep ω j hjn hgood hsucc hb2 i
    have hgen : (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0) i)
        (gridX g (1 / 𝔪) j ω, gridTime g j)).re ≤ -Zs j i + (∑ l', P j i l' * Zs j l') + D j := by
      simp only [hZs, hP, hD]
      exact (htst ω j (htests j (lt_of_lt_of_le hj hkτ))).2.2.1 i
    have hZy : ∑ y, (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y *
        typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y =
        Real.sqrt (g.stepVarN (1 / 𝔪) j) *
          ∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y *
            drawAt ω j y := by
      rw [gridX_succ_sub g (1 / 𝔪) j hjn ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hZy] at hz
    have hMd : Mt (j + 1) i - Mt j i = Real.sqrt (g.stepVarN (1 / 𝔪) j) *
        (∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y * drawAt ω j y) +
        g.stepVarN (1 / 𝔪) j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg
          (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω).trace) := by
      rw [hMt, hMt, Finset.sum_range_succ]
      ring
    rw [← hZs, ← hZs] at hz
    rw [hMd, hΔ]
    have hΔj := (typicalImproveSteps_time g j).2.2.1
    have hmul := mul_le_mul_of_nonneg_left hgen hΔj
    have habs := (abs_le.mp hz).2
    linarith
  have hG := typicalImproveSteps_zGronwall Zs Mt P Δ D R k hx0 hx3 hN0 hΔ0 hΔ1 hD0 hR0 hP0 hPs
    (fun i => by rw [hMt]; simp) hMN hstepZ i
  -- the initial value
  have hsome0 : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0).isSome := by rw [h0]; rfl
  have hn0 := (hnode0 𝔪 h𝔪h l hl E hE m hm (((l : ℝ) ^ 2) ^ (-aρ)) (by positivity) g ω hsome0).2
  have hZ0 : max 0 (Finset.univ.sup' Finset.univ_nonempty (Zs 0)) ≤ Ch / m.im :=
    max_le (by positivity) (Finset.sup'_le _ _ fun i _ => by rw [hZs]; exact hn0 i)
  -- the elapsed time
  have hsk : ∑ j ∈ Finset.range k, Δ j ≤ Real.log m.im / 100 := by
    simp only [hΔ]
    rw [typicalImproveSteps_timeSum]
    exact (typicalImproveSteps_nodeT0 g hT1 (hkτ.trans hτN)).trans hTlog
  have hsk0 : 0 ≤ ∑ j ∈ Finset.range k, Δ j := Finset.sum_nonneg fun j _ => hΔ0 j
  have hexp2 : Real.exp (3 * x * ∑ j ∈ Finset.range k, Δ j) ≤ 2 := by
    refine typicalImproveSteps_expHalf ?_
    have h1 := hY₄ m.im hYY₄
    rw [Real.rpow_zero, one_mul, ← hx] at h1
    have h2 : 3 * x * ∑ j ∈ Finset.range k, Δ j ≤ 3 * x * (Real.log m.im / 100) :=
      mul_le_mul_of_nonneg_left hsk (by positivity)
    have h3 : 3 * x * (Real.log m.im / 100) = 3 / 100 * (x * Real.log m.im) := by ring
    rw [h3] at h2
    linarith
  -- the extra drift
  obtain ⟨hc1, hc2⟩ := typicalImproveSteps_zCoeffs hY1 hT1 hT2 hC
  have hDsum : ∑ j ∈ Finset.range k, Δ j * D j ≤
      6 * (C ^ 2 * Real.sqrt (m.im ^ (-0.44 : ℝ)) * m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2) +
        C * Real.sqrt (m.im ^ (-0.44 : ℝ)) / m.im) +
      3 * (C ^ 2 * Real.sqrt (m.im ^ (-0.44 : ℝ)) * (m.im ^ (-0.44 : ℝ) + m.im ^ (-(1 / 2 : ℝ)) *
        (1 + T₀)) + C / m.im ^ 2) + 5 * 0 := by
    simp only [hΔ]
    refine typicalImproveSteps_expSum g hm1 k D (by positivity) (by positivity) le_rfl ?_
    intro j hj
    have hv := (htst ω j (htests j (lt_of_lt_of_le hj hkτ))).2.1
    rw [hD]
    have ha : 0 ≤ C * Real.sqrt (m.im ^ (-0.44 : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_left hv ha
    have hes : Real.sqrt (Real.exp (-gridTime g j)) * Real.sqrt (Real.exp (-gridTime g j)) =
        Real.exp (-gridTime g j) := Real.mul_self_sqrt (Real.exp_pos _).le
    linear_combination this
  have hRsum : ∑ j ∈ Finset.range k, R j ≤ 2 * ((l : ℝ) ^ 2)⁻¹ := by
    simp only [hR]
    refine typicalImproveSteps_remSum g hCz h𝔪C h𝔪8 hT7
      (typicalImproveSteps_meshMono hV1 (le_max_right _ _) hmesh)
      (fun j => ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖) (fun j => norm_nonneg _)
      (typicalImproveSteps_cubeMono hV1 (by linarith) (le_max_right _ _) (le_max_right _ _)
        hcube) hkn
  -- assembling
  have hsplit : ∑ j ∈ Finset.range k, (Δ j * (3 * N + D j) + R j) =
      3 * N * (∑ j ∈ Finset.range k, Δ j) + (∑ j ∈ Finset.range k, Δ j * D j) +
        ∑ j ∈ Finset.range k, R j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hb1 : 80 * Ch * m.im ^ (-1 : ℝ) ≤ m.im ^ (-0.44 : ℝ) := hY₁ m.im hYY₁
  have hb2 : 1 * m.im ^ (-0.45 : ℝ) * Real.log m.im ≤ m.im ^ (-0.44 : ℝ) := hY₂ m.im hYY₂
  have hb3 := hY₃ m.im hYY₃
  have hChY : Ch / m.im = Ch * m.im ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hlogY : 0 ≤ Real.log m.im := Real.log_nonneg hY1
  have hNY : m.im ^ (-0.45 : ℝ) ≤ m.im ^ (-0.44 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hVY : ((l : ℝ) ^ 2)⁻¹ ≤ m.im ^ (-0.44 : ℝ) / 160 := by
    have h1 : m.im ^ (0.44 : ℝ) ≤ 𝔪 := by
      calc m.im ^ (0.44 : ℝ) ≤ m.im ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = m.im := Real.rpow_one _
        _ ≤ 𝔪 := hYlog.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
    have h2 : 160 * 𝔪 ≤ (l : ℝ) ^ 2 := by
      have h3 : (160 : ℝ) ≤ 𝔪 ^ 7 := by
        calc (160 : ℝ) ≤ 3 ^ 7 := by norm_num
          _ ≤ 𝔪 ^ 7 := pow_le_pow_left₀ (by norm_num) h𝔪3 7
      nlinarith [pow_succ 𝔪 7]
    have h4 : m.im ^ (-0.44 : ℝ) = (m.im ^ (0.44 : ℝ))⁻¹ := Real.rpow_neg hY0.le _
    have h5 : 0 < m.im ^ (0.44 : ℝ) := Real.rpow_pos_of_pos hY0 _
    rw [h4, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (by linarith)
  have hS : max 0 (Finset.univ.sup' Finset.univ_nonempty (Zs 0)) +
      ∑ j ∈ Finset.range k, (Δ j * (3 * N + D j) + R j) ≤ m.im ^ (-0.44 : ℝ) / 8 := by
    rw [hsplit]
    have h3N : 3 * N * ∑ j ∈ Finset.range k, Δ j ≤ 3 * N * (Real.log m.im / 100) :=
      mul_le_mul_of_nonneg_left hsk (by positivity)
    have e3 : 3 * N * (Real.log m.im / 100) = 3 / 400 * (m.im ^ (-0.45 : ℝ) * Real.log m.im) := by
      rw [hN]; ring
    have hY66 : 0 ≤ m.im ^ (-0.66 : ℝ) := Real.rpow_nonneg hY0.le _
    have hd : 6 * (C ^ 2 * Real.sqrt (m.im ^ (-0.44 : ℝ)) * m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2) +
        C * Real.sqrt (m.im ^ (-0.44 : ℝ)) / m.im) +
      3 * (C ^ 2 * Real.sqrt (m.im ^ (-0.44 : ℝ)) * (m.im ^ (-0.44 : ℝ) + m.im ^ (-(1 / 2 : ℝ)) *
        (1 + T₀)) + C / m.im ^ 2) + 5 * 0 ≤
        (6 * (2 * C ^ 2 + C) + 3 * (3 * C ^ 2 + C)) * m.im ^ (-0.66 : ℝ) := by
      nlinarith
    rw [hChY] at hZ0
    nlinarith
  have hfin : Zs k i ≤ N + m.im ^ (-0.44 : ℝ) / 8 * 2 := by
    have hpos : 0 ≤ max 0 (Finset.univ.sup' Finset.univ_nonempty (Zs 0)) +
        ∑ j ∈ Finset.range k, (Δ j * (3 * N + D j) + R j) :=
      add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun j _ =>
        add_nonneg (mul_nonneg (hΔ0 j) (by linarith [hD0 j])) (hR0 j))
    have h1 := mul_le_mul hS hexp2 (Real.exp_pos _).le (by positivity)
    linarith
  rw [← hZs]
  rw [hN] at hfin
  linarith

/-! ### Pathwise closing of the two sums of (13.7) -/

/-- The mesh term of rows P9-d, P9-b: if `δ_g ≤ V^{−(2A+6)}`, `𝔪⁸ ≤ V`, `𝔪 ≥ max(3, 4C)`,
`A ≥ 0` and `1 ≤ Y ≤ 𝔪`, then `δ_g·C𝔪^A ≤ Y^{−1.3}/4`. -/
theorem typicalImproveSteps_meshTerm {𝔪 V A C Y δg : ℝ} (h𝔪3 : 3 ≤ 𝔪) (h𝔪C : 4 * C ≤ 𝔪)
    (hC : 0 < C) (hA : 0 ≤ A) (h𝔪8 : 𝔪 ^ 8 ≤ V) (hY1 : 1 ≤ Y) (hY𝔪 : Y ≤ 𝔪)
    (hδ : δg ≤ V ^ (-(2 * A + 6))) : δg * (C * 𝔪 ^ A) ≤ Y ^ (-1.3 : ℝ) / 4 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h1 : V ^ (-(2 * A + 6)) ≤ (𝔪 ^ 8) ^ (-(2 * A + 6)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h𝔪8 (by linarith)
  have h2 : ((𝔪 ^ 8 : ℝ)) ^ (-(2 * A + 6)) * 𝔪 ^ A = 𝔪 ^ (-(15 * A + 48)) := by
    rw [show (𝔪 ^ 8 : ℝ) = 𝔪 ^ (8 : ℝ) by norm_cast, ← Real.rpow_mul h𝔪0.le,
      ← Real.rpow_add h𝔪0]
    ring_nf
  have h3 : 𝔪 ^ (-(15 * A + 48)) ≤ 𝔪 ^ (-(48 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have h4 : 𝔪 ^ (-(48 : ℝ)) = (𝔪 ^ 48)⁻¹ := by
    rw [Real.rpow_neg h𝔪0.le]; norm_cast
  have h5 : δg * 𝔪 ^ A ≤ (𝔪 ^ 48)⁻¹ := by
    have hA0 : 0 ≤ 𝔪 ^ A := Real.rpow_nonneg h𝔪0.le A
    calc δg * 𝔪 ^ A ≤ (𝔪 ^ 8) ^ (-(2 * A + 6)) * 𝔪 ^ A :=
          mul_le_mul_of_nonneg_right (hδ.trans h1) hA0
      _ = 𝔪 ^ (-(15 * A + 48)) := h2
      _ ≤ _ := h3.trans h4.le
  have h6 : (𝔪 ^ 2)⁻¹ ≤ Y ^ (-1.3 : ℝ) := by
    have h7 : Y ^ (1.3 : ℝ) ≤ 𝔪 ^ 2 := by
      calc Y ^ (1.3 : ℝ) ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = Y ^ 2 := by norm_cast
        _ ≤ 𝔪 ^ 2 := pow_le_pow_left₀ (by linarith) hY𝔪 2
    rw [Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h7
  have h8 : 4 * C * (𝔪 ^ 48)⁻¹ ≤ (𝔪 ^ 2)⁻¹ := by
    have h9 : 4 * C * (𝔪 ^ 48)⁻¹ ≤ 𝔪 * (𝔪 ^ 48)⁻¹ :=
      mul_le_mul_of_nonneg_right h𝔪C (by positivity)
    have h10 : 𝔪 * (𝔪 ^ 48)⁻¹ = (𝔪 ^ 47)⁻¹ := by
      field_simp
    have h11 : (𝔪 ^ 47)⁻¹ ≤ (𝔪 ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h𝔪1 (by norm_num))
    linarith
  have := mul_le_mul_of_nonneg_left h5 hC.le
  nlinarith

/-- The square root of the bound (13.20): `√(Ce/Y²) = √C√e/Y`. -/
theorem typicalImproveSteps_sqrtBound {C e Y : ℝ} (hC : 0 ≤ C) (hY : 0 < Y) :
    Real.sqrt (C * e / Y ^ 2) = Real.sqrt C * Real.sqrt e / Y := by
  rw [Real.sqrt_div' _ (sq_nonneg Y), Real.sqrt_mul hC, Real.sqrt_sq hY.le]

/-- The `2/3` power of the bound (13.20): `(Ce^{−s}/Y²)^{2/3} = (C/Y²)^{2/3}e^{−2s/3}`. -/
theorem typicalImproveSteps_powBound {C s Y : ℝ} (hC : 0 ≤ C) :
    (C * Real.exp (-s) / Y ^ 2) ^ (2 / 3 : ℝ) =
      (C / Y ^ 2) ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * s)) := by
  rw [show C * Real.exp (-s) / Y ^ 2 = C / Y ^ 2 * Real.exp (-s) by ring,
    Real.mul_rpow (div_nonneg hC (sq_nonneg Y)) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
/-- The two sums of (13.7) improve pathwise (rows P9-d, P9-b): at a good node `k ≤ τ₁`, the sums
over the nodes `j ≤ k` are at most `Y^{−.4}/2` and `Y^{−1.3}/2`. The nodes `j < k` use the
bounds (13.20), (13.22) and left Riemann sums; the node `k` uses the crude caps and the mesh. -/
theorem typicalImproveSteps_intsPath (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ Ab 𝔪₁ : ℝ, 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    |E| / (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ^ 4 ≤ m.im → T₀ ^ 2 ≤ m.im ^ (0.02 : ℝ) →
    ∀ (ω : GridSpace (Site l) n Ωs) (k : ℕ), k ≤ earlyStop E 𝔪 cg ρ m g T₀ ω →
    comparisonStep_good E 𝔪 cg ρ m g ω k →
    (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).1 ≤ m.im ^ (-0.4 : ℝ) / 2 ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).2 ≤ m.im ^ (-1.3 : ℝ) / 2 := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C, 𝔪t, hC, htest⟩ := typicalImproveSteps_testNode aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cc, Ac, 𝔪c, hCc, hAc, hcrude⟩ :=
    typicalImproveSteps_crude aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Y₁, -, hY₁⟩ := typicalImproveSteps_eventually (show (-0.44 : ℝ) < -0.4 by norm_num)
    (4 * (6 * Real.sqrt C + 21 * C))
  obtain ⟨Y₂, -, hY₂⟩ := typicalImproveSteps_eventually (show (-(4 / 3) : ℝ) < -1.3 by norm_num)
    (4 * (5 * C ^ (2 / 3 : ℝ) + 3 * C))
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE (max Y₁ Y₂)
  refine ⟨Ac, max (max 𝔪t 𝔪c) (max 𝔪y (max (4 * Cc) 3)), hAc, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hlow n Ωs _ g hT hmesh ρ hρ T₀ hT1 hT4 hT2 ω k hk hgoodk
  subst hρ
  have h𝔪t : 𝔪t ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 4 * Cc ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪3 : 3 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, hYlog, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hYY₁ : Y₁ ≤ m.im := le_trans (le_max_left _ _) hYY
  have hYY₂ : Y₂ ≤ m.im := le_trans (le_max_right _ _) hYY
  have hY𝔪 : m.im ≤ 𝔪 := hYlog.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
  have h𝔪8 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hm1 : g.mesh ≤ 1 := hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have htst := htest 𝔪 h𝔪t l hl hlC E hE m hm hgap hlow n Ωs g hT T₀ hT1 hT4
  clear htest
  obtain ⟨-, htests, -⟩ := typStop_prefix (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ T₀
    T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω
  have hcr : ∀ j, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j →
      Real.sqrt ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) +
        supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v ≤ Cc * 𝔪 ^ Ac ∧
      ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m ≤ Cc * 𝔪 ^ Ac ∧
      0 ≤ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m :=
    fun j hg => hcrude 𝔪 h𝔪c l hl hlC E hE m hm hgap _ _ (typicalImproveSteps_time g j).1
      ((typicalImproveSteps_time g j).2.1.trans hT) hg.2
  have hmt := typicalImproveSteps_meshTerm h𝔪3 h𝔪C hCc hAc h𝔪8 hY1 hY𝔪 hmesh
  obtain ⟨hk1, hk2, -⟩ := hcr k hgoodk
  have hΔk := typicalImproveSteps_time g k
  have hkterm : ∀ {u : ℝ}, u ≤ Cc * 𝔪 ^ Ac →
      (gridTime g (k + 1) - gridTime g k) * u ≤ m.im ^ (-1.3 : ℝ) / 4 := fun {u} hu => by
    have h0 : 0 ≤ Cc * 𝔪 ^ Ac := by positivity
    calc (gridTime g (k + 1) - gridTime g k) * u ≤ (gridTime g (k + 1) - gridTime g k) *
          (Cc * 𝔪 ^ Ac) := mul_le_mul_of_nonneg_left hu hΔk.2.2.1
      _ ≤ g.mesh * (Cc * 𝔪 ^ Ac) := mul_le_mul_of_nonneg_right hΔk.2.2.2.1 h0
      _ ≤ _ := hmt
  have hu1 : 1 ≤ m.im ^ (0.02 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hTT : T₀ ≤ T₀ ^ 2 := by nlinarith
  have e48 : m.im ^ (-(1 / 2 : ℝ)) * m.im ^ (0.02 : ℝ) = m.im ^ (-0.48 : ℝ) := by
    rw [← Real.rpow_add hY0]; norm_num
  have m48 : m.im ^ (-0.48 : ℝ) ≤ m.im ^ (-0.44 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have m1 : m.im ^ (-1 : ℝ) ≤ m.im ^ (-0.44 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have m13 : m.im ^ (-1.3 : ℝ) ≤ m.im ^ (-0.4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hinvY : 1 / m.im = m.im ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hY12 : 0 ≤ m.im ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hY0.le _
  constructor
  · show ∑ j ∈ Finset.range (k + 1), (gridTime g (j + 1) - gridTime g j) *
        (Real.sqrt ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) +
        supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v) ≤ _
    rw [Finset.sum_range_succ]
    have hsum := typicalImproveSteps_expSum g hm1 k (fun j => Real.sqrt ((clData E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) +
        supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v)
      (c₁ := Real.sqrt C / m.im + C * m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2))
      (c₂ := C * (m.im ^ (-0.44 : ℝ) + m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀))) (c₃ := 0)
      (by positivity) (by positivity) le_rfl (by
        intro j hj
        have ht := htst ω j (htests j (lt_of_lt_of_le hj hk))
        have hε := Real.sqrt_le_sqrt ht.1
        rw [typicalImproveSteps_sqrtBound hC.le hY0] at hε
        have hv := ht.2.1
        have hs := Real.sqrt_nonneg (Real.exp (-gridTime g j))
        have hes : Real.sqrt (Real.exp (-gridTime g j)) * Real.sqrt (Real.exp (-gridTime g j)) =
            Real.exp (-gridTime g j) := Real.mul_self_sqrt (Real.exp_pos _).le
        have e : Real.sqrt C * Real.sqrt (Real.exp (-gridTime g j)) / m.im =
            Real.sqrt C / m.im * Real.sqrt (Real.exp (-gridTime g j)) := by ring
        rw [e] at hε
        linear_combination hε + hv)
    have hb := hY₁ m.im hYY₁
    have hc : 6 * (Real.sqrt C / m.im + C * m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2)) +
        3 * (C * (m.im ^ (-0.44 : ℝ) + m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀))) + 5 * 0 ≤
        (6 * Real.sqrt C + 21 * C) * m.im ^ (-0.44 : ℝ) := by
      have h1 : m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀ ^ 2) ≤ 2 * m.im ^ (-0.44 : ℝ) := by
        nlinarith
      have h2 : m.im ^ (-(1 / 2 : ℝ)) * (1 + T₀) ≤ 2 * m.im ^ (-0.44 : ℝ) := by
        nlinarith
      have h3 : Real.sqrt C / m.im ≤ Real.sqrt C * m.im ^ (-0.44 : ℝ) := by
        rw [div_eq_mul_one_div, hinvY]
        exact mul_le_mul_of_nonneg_left m1 (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_left h1 hC.le
      have := mul_le_mul_of_nonneg_left h2 hC.le
      nlinarith
    have hkt := hkterm hk1
    linarith
  · show ∑ j ∈ Finset.range (k + 1), (gridTime g (j + 1) - gridTime g j) *
        (((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ≤ _
    rw [Finset.sum_range_succ]
    have hsum := typicalImproveSteps_expSum g hm1 k (fun j => ((clData E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m)
      (c₁ := 0) (c₂ := C / m.im ^ 2) (c₃ := (C / m.im ^ 2) ^ (2 / 3 : ℝ))
      le_rfl (by positivity) (by positivity) (by
        intro j hj
        have ht := htst ω j (htests j (lt_of_lt_of_le hj hk))
        have hg : comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j :=
          (htests j (lt_of_lt_of_le hj hk)).1.1
        have hε0 := (hcr j hg).2.2
        have hε := ht.1
        have h23 := Real.rpow_le_rpow hε0 hε (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [typicalImproveSteps_powBound hC.le] at h23
        have e : C * Real.exp (-gridTime g j) / m.im ^ 2 =
            C / m.im ^ 2 * Real.exp (-gridTime g j) := by ring
        rw [e] at hε
        linarith)
    have hb := hY₂ m.im hYY₂
    have hc : 6 * 0 + 3 * (C / m.im ^ 2) + 5 * (C / m.im ^ 2) ^ (2 / 3 : ℝ) ≤
        (5 * C ^ (2 / 3 : ℝ) + 3 * C) * m.im ^ (-(4 / 3) : ℝ) := by
      have e1 : (C / m.im ^ 2) ^ (2 / 3 : ℝ) = C ^ (2 / 3 : ℝ) * m.im ^ (-(4 / 3) : ℝ) := by
        rw [Real.div_rpow hC.le (sq_nonneg _), show (m.im ^ 2 : ℝ) = m.im ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hY0.le, Real.rpow_neg hY0.le, div_eq_mul_inv]
        norm_num
      have e2 : C / m.im ^ 2 = C * m.im ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hY0.le, div_eq_mul_inv]; norm_cast
      have m2 : m.im ^ (-2 : ℝ) ≤ m.im ^ (-(4 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left m2 hC.le
      nlinarith
    have hkt := hkterm hk2
    linarith

/-! ### The pathwise improvement -/

set_option maxHeartbeats 1000000 in
/-- Pathwise improvement of the non-column tests (§13.6, after (13.24)): at a node
`k ≤ min(τ, τ₁, n)` where nodes `0` and `k` are good, with the steps inside the ball, small
cubes of the steps, and martingale and chaos sums of `ν̃/Y` and `Z'` below `Y^{−.3}/16` and
`Y^{−.45}/8`, the node satisfies `typImproved`. -/
theorem typicalImproveSteps_pathwise (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cb Ab 𝔪₁ : ℝ, 1 ≤ Cb ∧ 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    |E| / (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ^ 4 ≤ m.im → T₀ ^ 2 ≤ m.im ^ (0.02 : ℝ) →
    Real.log T₀ ≤ Real.log m.im / 100 →
    ∀ (τ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ),
    k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n →
    comparisonStep_good E 𝔪 cg ρ m g ω 0 → comparisonStep_good E 𝔪 cg ρ m g ω k →
    (∀ j : Fin n, ‖gridX g (1 / 𝔪) ((j : ℕ) + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (g.time j.succ - g.time j.castSucc) < 1 / Cb * ((l : ℝ) ^ 2) ^ (-Ab)) →
    ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 <
      ((l : ℝ) ^ 2) ^ (-Ab - 1) / Cb →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω y * drawAt ω j y| <
      m.im ^ (-0.3 : ℝ) / 16) →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω).trace)| <
      m.im ^ (-0.3 : ℝ) / 16) →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_zLinS E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω y * drawAt ω j y| <
      m.im ^ (-0.45 : ℝ) / 8) →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω).trace)| <
      m.im ^ (-0.45 : ℝ) / 8) →
    typImproved E 𝔪 cg ρ m g ω k := by
  intro haE hcg hCL hCT haρ
  obtain ⟨Cn, An, 𝔪n, hCn, hAn, hnu⟩ :=
    typicalImproveSteps_nuPath aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cz, Az, 𝔪z, hCz, hAz, hzp⟩ :=
    typicalImproveSteps_zPath aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Ai, 𝔪i, hAi, hints⟩ := typicalImproveSteps_intsPath aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Ch, 𝔪h, -, hnode0⟩ := typicalImproveSteps_node0 aE haE
  refine ⟨max Cn Cz, max (max An Az) Ai, max (max 𝔪n 𝔪z) (max 𝔪i 𝔪h),
    le_trans hCn (le_max_left _ _), le_trans hAn (le_trans (le_max_left _ _) (le_max_left _ _)),
    ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hlow n Ωs _ g hT hmesh ρ hρ T₀ hT1 hT4 hT2 hTlog τ ω k hk
    hgood0 hgoodk hball hcube hnm hnc hzm hzc
  subst hρ
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪z : 𝔪z ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪i : 𝔪i ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪h : 𝔪h ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hCb0 : ∀ {C : ℝ}, 1 ≤ C → (0 : ℝ) < C := fun h => by linarith
  have hAn' : An ≤ max (max An Az) Ai := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAz' : Az ≤ max (max An Az) Ai := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAi' : Ai ≤ max (max An Az) Ai := le_max_right _ _
  have h0 := (hnode0 𝔪 h𝔪h l hl E hE m hm (((l : ℝ) ^ 2) ^ (-aρ)) (by positivity) g ω
    hgood0.1).1
  have hkτ : k ≤ earlyStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g T₀ ω :=
    le_trans hk (le_trans (min_le_left _ _) (min_le_right _ _))
  refine ⟨hgoodk, ?_, ?_, ?_⟩
  · exact hnu 𝔪 h𝔪n l hl hlC E hE m hm hgap n Ωs g hT
      (typicalImproveSteps_meshMono hV1 hAn' hmesh) T₀ τ ω k hk h0
      (fun j => typicalImproveSteps_ballMono hV1 (hCb0 hCn) (le_max_left _ _) hAn' (hball j))
      (typicalImproveSteps_cubeMono hV1 (hCb0 hCn) (le_max_left _ _) hAn' hcube) hnm hnc
  · exact hzp 𝔪 h𝔪z l hl hlC E hE m hm hgap hlow n Ωs g hT
      (typicalImproveSteps_meshMono hV1 hAz' hmesh) _ rfl T₀ hT1 hT4 hT2 hTlog τ ω k hk h0
      (fun j => typicalImproveSteps_ballMono hV1 (hCb0 hCz) (le_max_right _ _) hAz' (hball j))
      (typicalImproveSteps_cubeMono hV1 (hCb0 hCz) (le_max_right _ _) hAz' hcube) hzm hzc
  · exact hints 𝔪 h𝔪i l hl hlC E hE m hm hgap hlow n Ωs g hT
      (typicalImproveSteps_meshMono hV1 hAi' hmesh) _ rfl T₀ hT1 hT4 hT2 ω k hkτ hgoodk

/-! ### Tail bounds of the bad events -/

/-- A polynomial tail: `KV^aV^{−b} ≤ 𝔪^{−D}` for `1 ≤ 𝔪 ≤ V`, `0 ≤ K ≤ V`, `D ≥ 0`,
`b ≥ a + D + 1`. -/
theorem typicalImproveSteps_vtail {V K a b D 𝔪 : ℝ} (h𝔪 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V)
    (hK : K ≤ V) (hD : 0 ≤ D) (hb : a + D + 1 ≤ b) : K * V ^ a * V ^ (-b) ≤ 𝔪 ^ (-D) := by
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  have ha0 := Real.rpow_nonneg hV0.le a
  have hb0 := Real.rpow_nonneg hV0.le (-b)
  have h1 : K * V ^ a * V ^ (-b) ≤ V * V ^ a * V ^ (-b) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK ha0) hb0
  have h2 : V * V ^ a * V ^ (-b) = V ^ (1 + a + -b) := by
    rw [Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_one]
  have h3 : V ^ (1 + a + -b) ≤ V ^ (-D) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have h4 : V ^ (-D) ≤ 𝔪 ^ (-D) := Real.rpow_le_rpow_of_nonpos (by linarith) hV (by linarith)
  linarith

/-- A Gaussian tail beats the polynomial factors: for `p > 1`, `Be^{−Y^p/K}𝔪^A ≤ 𝔪^{−D}` once
`Y` is large and `log 𝔪 ≤ Y/c`. -/
theorem typicalImproveSteps_expTail {p K B A D c : ℝ} (hp : 1 < p) (hK : 0 < K) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → Real.log 𝔪 ≤ Y / c →
      B * 𝔪 ^ A * Real.exp (-(Y ^ p / K)) ≤ 𝔪 ^ (-D) := by
  obtain ⟨Y₀, hY₀1, hY₀⟩ := typicalImproveSteps_eventually (show (0 : ℝ) < p - 1 by linarith)
    (K * ((A + D) / c + B + 1))
  refine ⟨Y₀, hY₀1, fun Y hY 𝔪 h𝔪 hlog => ?_⟩
  have hY1 : 1 ≤ Y := hY₀1.trans hY
  have hY0 : 0 < Y := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h1 := hY₀ Y hY
  rw [Real.rpow_zero, mul_one] at h1
  have h2 : Y ^ p = Y * Y ^ (p - 1) := by
    rw [← Real.rpow_one_add' hY0.le (by linarith)]
    ring_nf
  have hpos : 0 ≤ (A + D) / c + B + 1 := by positivity
  have h3 : Y * ((A + D) / c + B + 1) ≤ Y ^ p / K := by
    rw [le_div_iff₀ hK, h2]
    have := mul_le_mul_of_nonneg_left h1 hY0.le
    nlinarith
  have e : Y * ((A + D) / c + B + 1) = (B + 1) * Y + A * (Y / c) + D * (Y / c) := by
    field_simp
    ring
  rw [Real.rpow_def_of_pos h𝔪0, Real.rpow_def_of_pos h𝔪0]
  have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪
  have hlA : Real.log 𝔪 * A ≤ A * (Y / c) := by nlinarith
  have hlD : -(D * (Y / c)) ≤ Real.log 𝔪 * -D := by nlinarith
  have hBe : B ≤ Real.exp ((B + 1) * Y) := by
    have h5 := Real.add_one_le_exp B
    have h6 : Real.exp B ≤ Real.exp ((B + 1) * Y) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  calc B * Real.exp (Real.log 𝔪 * A) * Real.exp (-(Y ^ p / K))
      ≤ Real.exp ((B + 1) * Y) * Real.exp (A * (Y / c)) * Real.exp (-(Y ^ p / K)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hBe (Real.exp_le_exp.mpr hlA)
          (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((B + 1) * Y + A * (Y / c) + -(Y ^ p / K)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(D * (Y / c))) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (Real.log 𝔪 * -D) := Real.exp_le_exp.mpr hlD

omit [NeZero l] in
/-- `V = l² ≤ 𝔪^{2C_L}` in the window. -/
theorem typicalImproveSteps_Vle {𝔪 CL : ℝ} (h𝔪 : 0 ≤ 𝔪) (hlC : (l : ℝ) ≤ 𝔪 ^ CL) :
    (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * CL) := by
  rw [show 2 * CL = CL * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast h𝔪]
  exact pow_le_pow_left₀ (Nat.cast_nonneg l) hlC 2

/-- A coefficient stopped at a stopping index is measurable for the past at its node. -/
theorem typicalImproveSteps_stopMeas {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] {β : Type*} [MeasurableSpace β] [Zero β]
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : IsStopIdx 0 τ) (j : ℕ)
    {f : GridSpace (Site l) n Ωs → β} (hf : Measurable[gridPast j] f) :
    Measurable[gridPast j] (fun ω => if j < τ ω then f ω else 0) := by
  have hs : MeasurableSet[gridPast j] {ω | j < τ ω} := by
    have h := hτ j
    rw [zero_add] at h
    have e : {ω : GridSpace (Site l) n Ωs | j < τ ω} = {ω | τ ω ≤ j}ᶜ := by
      ext ω
      simp [not_le]
    rw [e]
    exact h.compl
  exact Measurable.ite hs hf measurable_const

/-- The number of members of the field family: `|Site × Bool| = 2l²`. -/
theorem typicalImproveSteps_cardFam :
    (Fintype.card (Site l × Bool) : ℝ) = 2 * (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, ZMod.card]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- The site maxima of the martingale parts of `ν̃/Y` (row P9-ν): stopped at a stopping index
before which the state tests of (13.24) hold, some site and part reaches `Y^{−.3}/16` with
probability at most `𝔪^{−D_*−1}` (bracket `≤ C₂ε ≤ C₂C_fe^{−s}/Y²`). -/
theorem typicalImproveSteps_nuMartProb (aE cg Cg CL CT aρ DS : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < DS →
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    |E| / (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ 1 →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) → ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ^ 4 ≤ m.im →
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (∀ ω j, j < τ ω →
      typTests E 𝔪 cg ρ m g T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) ω j) →
    (gridMeasure P).real {ω | ∃ c : Site l × Bool, ∃ k ≤ n, m.im ^ (-0.3 : ℝ) / 16 ≤
      |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
        ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g τ c j ω y * drawAt ω j y|} ≤
      𝔪 ^ (-(DS + 1)) := by
  intro haE hcg hCL hCT haρ hDS
  obtain ⟨C, 𝔪t, hC, htest⟩ := typicalImproveSteps_testNode aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cq, Aq, C₂, 𝔪q, -, -, hC₂, hcaps⟩ :=
    comparisonStep_procCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cc, Ac, 𝔪c, -, -, hcrude⟩ := typicalImproveSteps_crude aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hmeas⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hcY0 : 0 < min aE 1 / (4 * Real.pi) := by
    have := lt_min haE one_pos
    positivity
  obtain ⟨Y₀, -, htail⟩ := typicalImproveSteps_expTail (p := 1.4) (K := 1536 * (C₂ * C)) (B := 4)
    (A := 2 * CL) (D := DS + 1) (by norm_num) (by positivity) (by norm_num) (by linarith)
    (by linarith) hcY0
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE Y₀
  refine ⟨max (max 𝔪t 𝔪q) (max 𝔪c (max 𝔪s 𝔪y)), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hlow n Ωs _ P _ g hT hm1 ρ hρ T₀ hT1 hT4 τ hτ htests
  subst hρ
  have h𝔪t : 𝔪t ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪q : 𝔪q ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, -, hlogY, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have htst := htest 𝔪 h𝔪t l hl hlC E hE m hm hgap hlow n Ωs g hT T₀ hT1 hT4
  clear htest
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  set σ : ℝ := Real.sqrt (3 * (C₂ * C)) / m.im with hσdef
  have hσ : 0 < σ := by positivity
  have hσ2 : σ ^ 2 = 3 * (C₂ * C) / m.im ^ 2 := by
    rw [hσdef, div_pow, Real.sq_sqrt (by positivity)]
  have ha : ∀ (c : Site l × Bool) j, Measurable[gridPast j]
      (typicalImproveSteps_nuLin (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j) := by
    intro c j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hB := ((hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT j).2 (fun d => diagonal d.ν)
      (by simp [comparisonNode_obs])).1
    refine measurable_pi_iff.mpr fun y => ?_
    have h1 : Measurable[gridPast j] fun ω => typicalImproveSteps_part c.2
        (comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun d => diagonal d.ν) j y ω
          c.1 c.1) :=
      (typicalImproveSteps_part c.2).continuous.measurable.comp
        ((measurable_pi_apply c.1).comp ((measurable_pi_apply c.1).comp (hB y)))
    exact typicalImproveSteps_stopMeas hτ j h1
  have hcap : ∀ (c : Site l × Bool) ω, ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y ^ 2 ≤ σ ^ 2 := by
    intro c ω
    have hterm : ∀ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
        ∑ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y ^ 2 ≤
        (gridTime g (j + 1) - gridTime g j) * (C₂ * C / m.im ^ 2 * Real.exp (-gridTime g j)) := by
      intro j _
      have hΔ0 := (typicalImproveSteps_time g j).2.2.1
      have hv0 := (typicalImproveSteps_stepVar g hγ.le j).1
      by_cases hjτ : j < τ ω
      · have ht := htests ω j hjτ
        have hgood := ht.1.1
        have hcapj := (hcaps 𝔪 h𝔪q l hl hlC E hE m hm hgap n Ωs g hT ω j).2.1
        have hε0 := (hcrude 𝔪 h𝔪c l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)
          (typicalImproveSteps_time g j).1 ((typicalImproveSteps_time g j).2.1.trans hT)
          hgood.2).2.2
        have hdb := typicalImproveSteps_diagBracket hv0 (mul_nonneg (mul_nonneg hC₂.le hΔ0) hε0)
          (fun y => comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
            (fun d => diagonal d.ν) j y ω) hcapj c.1
        have hle : ∑ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y ^ 2
            ≤ ∑ y, ‖comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
              (fun d => diagonal d.ν) j y ω c.1 c.1‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          simp only [typicalImproveSteps_nuLin, hjτ, ↓reduceIte]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((typicalImproveSteps_part_facts c.2).1 _) 2
        have hεb := (htst ω j ht).1
        have h1 := mul_le_mul_of_nonneg_left hle hv0
        have h2 := mul_le_mul_of_nonneg_left hεb (mul_nonneg hC₂.le hΔ0)
        have e : C₂ * (gridTime g (j + 1) - gridTime g j) * (C * Real.exp (-gridTime g j) /
            m.im ^ 2) = (gridTime g (j + 1) - gridTime g j) *
            (C₂ * C / m.im ^ 2 * Real.exp (-gridTime g j)) := by ring
        linarith
      · have h0 : ∀ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y = 0 :=
          fun y => by simp only [typicalImproveSteps_nuLin, hjτ, ↓reduceIte]
        simp only [h0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          mul_zero]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    have hs := typicalImproveSteps_expSum g hm1 n
      (fun j => C₂ * C / m.im ^ 2 * Real.exp (-gridTime g j)) (c₁ := 0)
      (c₂ := C₂ * C / m.im ^ 2) (c₃ := 0) le_rfl (by positivity) le_rfl
      (fun j _ => by simp)
    rw [hσ2]
    have e : 6 * 0 + 3 * (C₂ * C / m.im ^ 2) + 5 * 0 = 3 * (C₂ * C) / m.im ^ 2 := by ring
    linarith
  have hmart := typicalImproveSteps_mart P g hγ
    (fun c j ω y => typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y)
    ha hσ (r := m.im ^ (-0.3 : ℝ) / 16) (by positivity) hcap
  refine hmart.trans ?_
  rw [typicalImproveSteps_cardFam]
  have hr : -(m.im ^ (-0.3 : ℝ) / 16) ^ 2 / (2 * σ ^ 2) = -(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * C))) := by
    have e1 : (m.im ^ (-0.3 : ℝ)) ^ 2 * m.im ^ 2 = m.im ^ (1.4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
      norm_num
    rw [hσ2, ← e1]
    field_simp
    ring
  rw [hr]
  have hV := typicalImproveSteps_Vle h𝔪0.le hlC
  have ht := htail m.im hYY 𝔪 (by linarith) hlogY
  have hexp0 := Real.exp_pos (-(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * C))))
  calc 2 * (2 * (l : ℝ) ^ 2) * Real.exp (-(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * C))))
      ≤ 4 * 𝔪 ^ (2 * CL) * Real.exp (-(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * C)))) := by
        nlinarith
    _ ≤ _ := ht

set_option maxHeartbeats 1000000 in
/-- The chaos parts of `ν̃/Y` (row P9-ν): stopped at a stopping index, some site and part reaches
`Y^{−.3}/16` with probability at most `𝔪^{−D_*−1}` once `δ_g ≤ V^{−A}`. -/
theorem typicalImproveSteps_nuChaosProb (aE cg Cg CL CT aρ DS : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < DS →
    ∃ Ac 𝔪₁ : ℝ, 0 ≤ Ac ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ac) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) → ∀ T₀ : ℝ,
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω | ∃ c : Site l × Bool, ∃ k ≤ n, m.im ^ (-0.3 : ℝ) / 16 ≤
      |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
        (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g τ c j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g τ c j ω).trace)|} ≤ 𝔪 ^ (-(DS + 1)) := by
  intro haE hcg hCL hCT haρ hDS
  obtain ⟨Cq, Aq, C₂, 𝔪q, hCq, hAq, -, hcaps⟩ :=
    comparisonStep_procCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hmeas⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE 1
  refine ⟨6 + 2 * Aq + (DS + 1) + 1, max (max 𝔪q 𝔪s) (max 𝔪y (6144 * Cq ^ 2)), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh ρ hρ T₀ τ hτ
  subst hρ
  have h𝔪q : 𝔪q ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪K : 6144 * Cq ^ 2 ≤ 𝔪 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h𝔪)
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨-, hY1, hYlog, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ 𝔪 ^ 4 := by
      have : (1 : ℝ) ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [pow_succ 𝔪 3]
    have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    linarith
  have hHm : ∀ (c : Site l × Bool) j, Measurable[gridPast j]
      (typicalImproveSteps_nuQuad (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j) := by
    intro c j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hB := ((hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT j).2 (fun d => diagonal d.ν)
      (by simp [comparisonNode_obs])).2 c.1 c.1
    have h1 : Measurable[gridPast j] fun ω => (comparisonStep_quadProc E 𝔪 cg
        (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun d => diagonal d.ν) j c.1 c.1 ω).map
          (typicalImproveSteps_part c.2) :=
      measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun y' =>
        (typicalImproveSteps_part c.2).continuous.measurable.comp
          ((measurable_pi_apply y').comp ((measurable_pi_apply y).comp hB))
    exact typicalImproveSteps_stopMeas hτ j h1
  have hcapH : ∀ (c : Site l × Bool) j ω a b,
      |typicalImproveSteps_nuQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω a b| ≤
        Cq * ((l : ℝ) ^ 2) ^ Aq := by
    intro c j ω a b
    by_cases hjτ : j < τ ω
    · simp only [typicalImproveSteps_nuQuad, hjτ, ↓reduceIte, Matrix.map_apply]
      exact ((typicalImproveSteps_part_facts c.2).1 _).trans
        ((hcaps 𝔪 h𝔪q l hl hlC E hE m hm hgap n Ωs g hT ω j).1 (fun d => diagonal d.ν)
          (by simp [comparisonNode_obs]) c.1 c.1 a b)
    · simp only [typicalImproveSteps_nuQuad, hjτ, ↓reduceIte, Matrix.zero_apply, abs_zero]
      have : 0 < Cq := by linarith
      positivity
  have hch := typicalImproveSteps_chaos P g (γ := 1 / 𝔪) (r := m.im ^ (-0.3 : ℝ) / 16)
    (by positivity) (fun c j ω => typicalImproveSteps_nuQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
      τ c j ω) hHm hcapH
  refine hch.trans ?_
  rw [typicalImproveSteps_cardFam, Fintype.card_prod, ZMod.card]
  have hsv := (stepVar_sum_pow_le g hγ).1
  have hγ1 : (1 / 𝔪) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
  have hm0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  have hsv' : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ ((l : ℝ) ^ 2) ^
      (-(6 + 2 * Aq + (DS + 1) + 1)) := by
    refine hsv.trans ?_
    calc (1 / 𝔪) ^ 2 * g.mesh ≤ 1 * g.mesh := mul_le_mul_of_nonneg_right hγ1 hm0
      _ = g.mesh := one_mul _
      _ ≤ _ := hmesh
  have hr2 : 1 / (m.im ^ (-0.3 : ℝ) / 16) ^ 2 ≤ 256 * (l : ℝ) ^ 2 := by
    have e0 : (m.im ^ (-0.3 : ℝ) / 16) ^ 2 = m.im ^ (-0.6 : ℝ) / 256 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have e : 1 / (m.im ^ (-0.3 : ℝ) / 16) ^ 2 = 256 * m.im ^ (0.6 : ℝ) := by
      rw [e0, one_div_div, Real.rpow_neg hY0.le, div_inv_eq_mul]
    rw [e]
    have h1 : m.im ^ (0.6 : ℝ) ≤ m.im := by
      calc m.im ^ (0.6 : ℝ) ≤ m.im ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = m.im := Real.rpow_one _
    have h2 : m.im ≤ 𝔪 := hYlog.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
    linarith
  have hvt := typicalImproveSteps_vtail (K := 6144 * Cq ^ 2) (a := 6 + 2 * Aq)
    (b := 6 + 2 * Aq + (DS + 1) + 1) (D := DS + 1) (by linarith) h𝔪V
    (h𝔪K.trans h𝔪V) (by linarith) le_rfl
  have hpowV : ((l : ℝ) ^ 2) ^ (6 + 2 * Aq) =
      ((l : ℝ) ^ 2) ^ 6 * (((l : ℝ) ^ 2) ^ Aq) ^ 2 := by
    rw [Real.rpow_add hV0, show 2 * Aq = Aq * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hV0.le]
    norm_cast
  have hh0 : 0 ≤ (Cq * ((l : ℝ) ^ 2) ^ Aq) ^ 2 := sq_nonneg _
  have hS0 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hX : (↑((l : ℕ) * l) : ℝ) = (l : ℝ) ^ 2 := by push_cast; ring
  rw [hX]
  set W : ℝ := (l : ℝ) ^ 2 with hW
  set S : ℝ := ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 with hS
  set R : ℝ := (m.im ^ (-0.3 : ℝ) / 16) ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hstep : 2 * W * (12 * W ^ 4 * (Cq * W ^ Aq) ^ 2 * S / R) ≤
      6144 * Cq ^ 2 * W ^ (6 + 2 * Aq) * W ^ (-(6 + 2 * Aq + (DS + 1) + 1)) := by
    rw [hpowV]
    have e1 : 2 * W * (12 * W ^ 4 * (Cq * W ^ Aq) ^ 2 * S / R) =
        24 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * S * (1 / R) := by ring
    rw [e1]
    have hW5 : 0 ≤ 24 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 := by positivity
    calc 24 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * S * (1 / R)
        ≤ 24 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * W ^ (-(6 + 2 * Aq + (DS + 1) + 1)) *
            (256 * W) := mul_le_mul (mul_le_mul_of_nonneg_left hsv' hW5) hr2
              (by positivity) (by positivity)
      _ = _ := by ring
  linarith

/-- The number of sites: `|Site| = l²`. -/
theorem typicalImproveSteps_cardSite : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- The site maxima of the martingale parts `M_i` of `Z'` (row P9-Z): stopped at a stopping
index before which the state tests of (13.24) hold, some site reaches `Y^{−.45}/8` with
probability at most `𝔪^{−D_*−1}` (bracket `≤ CY^{−.44}Y^{−3/2}T₀e^{−2s/3}` per unit time). -/
theorem typicalImproveSteps_zMartProb (aE cg Cg CL CT aρ DS : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < DS →
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    |E| / (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ 1 →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) → ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ^ 4 ≤ m.im →
    T₀ ^ 2 ≤ m.im ^ (0.02 : ℝ) →
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (∀ ω j, j < τ ω →
      typTests E 𝔪 cg ρ m g T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) ω j) →
    (gridMeasure P).real {ω | ∃ i : Site l, ∃ k ≤ n, m.im ^ (-0.45 : ℝ) / 8 ≤
      |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
        ∑ y, typicalImproveSteps_zLinS E 𝔪 cg ρ m g τ i j ω y * drawAt ω j y|} ≤
      𝔪 ^ (-(DS + 1)) := by
  intro haE hcg hCL hCT haρ hDS
  obtain ⟨C, 𝔪t, hC, htest⟩ := typicalImproveSteps_testNode aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hzmeas⟩ := typicalImproveSteps_zMeas aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hcY0 : 0 < min aE 1 / (4 * Real.pi) := by
    have := lt_min haE one_pos
    positivity
  obtain ⟨Y₀, -, htail⟩ := typicalImproveSteps_expTail (p := 1.02) (K := 640 * C) (B := 2)
    (A := 2 * CL) (D := DS + 1) (by norm_num) (by positivity) (by norm_num) (by linarith)
    (by linarith) hcY0
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE Y₀
  refine ⟨max (max 𝔪t 𝔪s) 𝔪y, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hlow n Ωs _ P _ g hT hm1 ρ hρ T₀ hT1 hT4 hT2 τ hτ htests
  subst hρ
  have h𝔪t : 𝔪t ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, -, hlogY, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have htst := htest 𝔪 h𝔪t l hl hlC E hE m hm hgap hlow n Ωs g hT T₀ hT1 hT4
  clear htest
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  set q : ℝ := m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * m.im ^ (0.02 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  set σ : ℝ := Real.sqrt (5 * C * q) with hσdef
  have hσ : 0 < σ := by positivity
  have hσ2 : σ ^ 2 = 5 * C * q := by rw [hσdef, Real.sq_sqrt (by positivity)]
  have ha : ∀ (i : Site l) j, Measurable[gridPast j]
      (typicalImproveSteps_zLinS (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j) := by
    intro i j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hB := (hzmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT i j).1
    refine measurable_pi_iff.mpr fun y => ?_
    exact typicalImproveSteps_stopMeas hτ j (hB y)
  have hTq : T₀ ≤ m.im ^ (0.02 : ℝ) := le_trans (by nlinarith) hT2
  have hcap : ∀ (i : Site l) ω, ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y ^ 2 ≤ σ ^ 2 := by
    intro i ω
    have hc3 : 0 ≤ C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀) := by positivity
    have hterm : ∀ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
        ∑ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y ^ 2 ≤
        (gridTime g (j + 1) - gridTime g j) *
          (C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀) *
            Real.exp (-(2 / 3 * gridTime g j))) := by
      intro j _
      have hΔ0 := (typicalImproveSteps_time g j).2.2.1
      by_cases hjτ : j < τ ω
      · have ht := htests ω j hjτ
        have hd := (htst ω j ht).2.2.2 i
        have e : ∀ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y =
            typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y := fun y => by
          simp only [typicalImproveSteps_zLinS, hjτ, ↓reduceIte]
        simp only [e]
        refine hd.trans (le_of_eq ?_)
        ring
      · have h0 : ∀ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y = 0 :=
          fun y => by simp only [typicalImproveSteps_zLinS, hjτ, ↓reduceIte]
        simp only [h0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          mul_zero]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    have hs := typicalImproveSteps_expSum g hm1 n
      (fun j => C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀) *
        Real.exp (-(2 / 3 * gridTime g j))) (c₁ := 0) (c₂ := 0)
      (c₃ := C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀)) le_rfl le_rfl hc3
      (fun j _ => by simp)
    rw [hσ2, hq]
    have h1 : C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * T₀) ≤
        C * (m.im ^ (-0.44 : ℝ) * m.im ^ (-(3 / 2 : ℝ)) * m.im ^ (0.02 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTq (by positivity)) hC.le
    nlinarith
  have hmart := typicalImproveSteps_mart P g hγ
    (fun i j ω y => typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y)
    ha hσ (r := m.im ^ (-0.45 : ℝ) / 8) (by positivity) hcap
  refine hmart.trans ?_
  rw [typicalImproveSteps_cardSite]
  have hr : -(m.im ^ (-0.45 : ℝ) / 8) ^ 2 / (2 * σ ^ 2) = -(m.im ^ (1.02 : ℝ) / (640 * C)) := by
    have e1 : (m.im ^ (-0.45 : ℝ)) ^ 2 = m.im ^ (1.02 : ℝ) * q := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0,
        ← Real.rpow_add hY0, ← Real.rpow_add hY0]
      norm_num
    rw [hσ2, div_pow, e1]
    field_simp
    ring
  rw [hr]
  have hV := typicalImproveSteps_Vle h𝔪0.le hlC
  have ht := htail m.im hYY 𝔪 (by linarith) hlogY
  have hexp0 := Real.exp_pos (-(m.im ^ (1.02 : ℝ) / (640 * C)))
  calc 2 * (l : ℝ) ^ 2 * Real.exp (-(m.im ^ (1.02 : ℝ) / (640 * C)))
      ≤ 2 * 𝔪 ^ (2 * CL) * Real.exp (-(m.im ^ (1.02 : ℝ) / (640 * C))) := by
        nlinarith
    _ ≤ _ := ht

set_option maxHeartbeats 1000000 in
/-- The chaos parts of `Z'` (row P9-Z): stopped at a stopping index, some site reaches
`Y^{−.45}/8` with probability at most `𝔪^{−D_*−1}` once `δ_g ≤ V^{−A}`. -/
theorem typicalImproveSteps_zChaosProb (aE cg Cg CL CT aρ DS : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < DS →
    ∃ Ac 𝔪₁ : ℝ, 0 ≤ Ac ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ac) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) → ∀ T₀ : ℝ,
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω | ∃ i : Site l, ∃ k ≤ n, m.im ^ (-0.45 : ℝ) / 8 ≤
      |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
        (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g τ i j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g τ i j ω).trace)|} ≤ 𝔪 ^ (-(DS + 1)) := by
  intro haE hcg hCL hCT haρ hDS
  obtain ⟨Cq, Aq, 𝔪q, hCq, hAq, hzcaps⟩ :=
    typicalImproveSteps_zCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hzmeas⟩ := typicalImproveSteps_zMeas aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE 1
  refine ⟨6 + 2 * Aq + (DS + 1) + 1, max (max 𝔪q 𝔪s) (max 𝔪y (768 * Cq ^ 2)), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh ρ hρ T₀ τ hτ
  subst hρ
  have h𝔪q : 𝔪q ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪K : 768 * Cq ^ 2 ≤ 𝔪 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h𝔪)
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨-, hY1, hYlog, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ 𝔪 ^ 4 := by
      have : (1 : ℝ) ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [pow_succ 𝔪 3]
    have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    linarith
  have hHm : ∀ (i : Site l) j, Measurable[gridPast j]
      (typicalImproveSteps_zQuadS (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j) := by
    intro i j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hB := (hzmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT i j).2
    have h1 : Measurable[gridPast j] fun ω => typicalImproveSteps_zQuad E 𝔪 cg
        (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω :=
      measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun y' => hB y y'
    exact typicalImproveSteps_stopMeas hτ j h1
  have hcapH : ∀ (i : Site l) j ω a b,
      |typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω a b| ≤
        Cq * ((l : ℝ) ^ 2) ^ Aq := by
    intro i j ω a b
    have hC0 : 0 ≤ Cq * ((l : ℝ) ^ 2) ^ Aq := by
      have : 0 < Cq := by linarith
      positivity
    by_cases hjτ : j < τ ω
    · by_cases hg : comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j
      · simp only [typicalImproveSteps_zQuadS, hjτ, ↓reduceIte, typicalImproveSteps_zQuad, hg,
          Matrix.of_apply]
        have hc := hzcaps 𝔪 h𝔪q l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)
          (typicalImproveSteps_time g j).1 ((typicalImproveSteps_time g j).2.1.trans hT) hg.2
        obtain ⟨-, hc⟩ := hc
        obtain ⟨hcd, hcb⟩ := hc i
        have hr0 : 0 < 1 / Cq * ((l : ℝ) ^ 2) ^ (-Aq) := by
          have : 0 < Cq := by linarith
          positivity
        have hmem : (gridX g (1 / 𝔪) j ω, gridTime g j) ∈ {q : (Site l → ℝ) × ℝ |
            ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
              |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| <
              1 / Cq * ((l : ℝ) ^ 2) ^ (-Aq)} := by
          simp only [Set.mem_setOf_eq, sub_self, norm_zero, abs_zero, add_zero]
          exact hr0
        have hql := typicalImproveSteps_quad_le (tis_W _ _).1 hcd hmem a b
        have hb2 := hcb _ hmem 2 (by simp)
        exact (Complex.abs_re_le_norm _).trans (hql.trans hb2)
      · simp only [typicalImproveSteps_zQuadS, hjτ, ↓reduceIte, typicalImproveSteps_zQuad, hg,
          Matrix.zero_apply, abs_zero]
        exact hC0
    · simp only [typicalImproveSteps_zQuadS, hjτ, ↓reduceIte, Matrix.zero_apply, abs_zero]
      exact hC0
  have hch := typicalImproveSteps_chaos P g (γ := 1 / 𝔪) (r := m.im ^ (-0.45 : ℝ) / 8)
    (by positivity) (fun i j ω => typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
      τ i j ω) hHm hcapH
  refine hch.trans ?_
  rw [typicalImproveSteps_cardSite]
  have hsv := (stepVar_sum_pow_le g hγ).1
  have hγ1 : (1 / 𝔪) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
  have hm0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  have hsv' : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ ((l : ℝ) ^ 2) ^
      (-(6 + 2 * Aq + (DS + 1) + 1)) := by
    refine hsv.trans ?_
    calc (1 / 𝔪) ^ 2 * g.mesh ≤ 1 * g.mesh := mul_le_mul_of_nonneg_right hγ1 hm0
      _ = g.mesh := one_mul _
      _ ≤ _ := hmesh
  have hr2 : 1 / (m.im ^ (-0.45 : ℝ) / 8) ^ 2 ≤ 64 * (l : ℝ) ^ 2 := by
    have e0 : (m.im ^ (-0.45 : ℝ) / 8) ^ 2 = m.im ^ (-0.9 : ℝ) / 64 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have e : 1 / (m.im ^ (-0.45 : ℝ) / 8) ^ 2 = 64 * m.im ^ (0.9 : ℝ) := by
      rw [e0, one_div_div, Real.rpow_neg hY0.le, div_inv_eq_mul]
    rw [e]
    have h1 : m.im ^ (0.9 : ℝ) ≤ m.im := by
      calc m.im ^ (0.9 : ℝ) ≤ m.im ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = m.im := Real.rpow_one _
    have h2 : m.im ≤ 𝔪 := hYlog.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
    linarith
  have hvt := typicalImproveSteps_vtail (K := 768 * Cq ^ 2) (a := 6 + 2 * Aq)
    (b := 6 + 2 * Aq + (DS + 1) + 1) (D := DS + 1) (by linarith) h𝔪V
    (h𝔪K.trans h𝔪V) (by linarith) le_rfl
  have hpowV : ((l : ℝ) ^ 2) ^ (6 + 2 * Aq) =
      ((l : ℝ) ^ 2) ^ 6 * (((l : ℝ) ^ 2) ^ Aq) ^ 2 := by
    rw [Real.rpow_add hV0, show 2 * Aq = Aq * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hV0.le]
    norm_cast
  set W : ℝ := (l : ℝ) ^ 2 with hW
  set S : ℝ := ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 with hS
  set R : ℝ := (m.im ^ (-0.45 : ℝ) / 8) ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hstep : W * (12 * W ^ 4 * (Cq * W ^ Aq) ^ 2 * S / R) ≤
      768 * Cq ^ 2 * W ^ (6 + 2 * Aq) * W ^ (-(6 + 2 * Aq + (DS + 1) + 1)) := by
    rw [hpowV]
    have e1 : W * (12 * W ^ 4 * (Cq * W ^ Aq) ^ 2 * S / R) =
        12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * S * (1 / R) := by ring
    rw [e1]
    have hW5 : 0 ≤ 12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 := by positivity
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc 12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * S * (1 / R)
        ≤ 12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * W ^ (-(6 + 2 * Aq + (DS + 1) + 1)) *
            (64 * W) := mul_le_mul (mul_le_mul_of_nonneg_left hsv' hW5) hr2
              (by positivity) (by positivity)
      _ = _ := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- The steps stay in the ball and their cubes are small (rows K-G4, K-G9): with probability at
least `1 − 2𝔪^{−D_*−1}` every step has `‖ΔZ‖ + Δs < V^{−A_b}/C_b` and `∑‖ΔZ‖³ < V^{−A_b−1}/C_b`,
once `δ_g ≤ V^{−A}`. -/
theorem typicalImproveSteps_ballProb (Cb Ab DS : ℝ) (hCb : 1 ≤ Cb) (hAb : 0 ≤ Ab) (hDS : 0 < DS) :
    ∃ Ag 𝔪₁ : ℝ, 0 ≤ Ag ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs | ∃ k : Fin n,
        1 / Cb * ((l : ℝ) ^ 2) ^ (-Ab) ≤
          ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
            (g.time k.succ - g.time k.castSucc)} ≤ 𝔪 ^ (-(DS + 1)) ∧
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs | ((l : ℝ) ^ 2) ^ (-Ab - 1) / Cb ≤
        ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3} ≤
      𝔪 ^ (-(DS + 1)) := by
  refine ⟨4 * Ab + 2 * DS + 10, max 2 (256 * Cb ^ 4), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl n Ωs _ P _ g hmesh
  have h𝔪2 : 2 ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪K : 256 * Cb ^ 4 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hCb0 : 0 < Cb := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ 𝔪 ^ 4 := by
      have : (1 : ℝ) ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [pow_succ 𝔪 3]
    have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    linarith
  have hCb4 : 1 ≤ Cb ^ 4 := one_le_pow₀ hCb
  have hCbC : Cb ≤ Cb ^ 4 := by
    calc Cb = Cb ^ 1 := (pow_one Cb).symm
      _ ≤ Cb ^ 4 := pow_le_pow_right₀ hCb (by norm_num)
  have h2Cb : 2 * Cb ≤ 𝔪 := by linarith
  have hm0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  set W : ℝ := (l : ℝ) ^ 2 with hW
  have hsv := stepVar_sum_pow_le g hγ
  constructor
  · set r : ℝ := 1 / Cb * W ^ (-Ab) with hr
    have hr0 : 0 < r := by positivity
    have hmr : g.mesh ≤ r / 2 := by
      have h1 : W ^ (-(4 * Ab + 2 * DS + 10)) ≤ W ^ (-Ab) * W ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hV0]
        exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      have h2 : W ^ (-(1 : ℝ)) ≤ 1 / (2 * Cb) := by
        rw [Real.rpow_neg_one, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (h2Cb.trans h𝔪V)
      have h3 : W ^ (-Ab) * W ^ (-(1 : ℝ)) ≤ W ^ (-Ab) * (1 / (2 * Cb)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have e : W ^ (-Ab) * (1 / (2 * Cb)) = r / 2 := by rw [hr]; ring
      linarith
    refine (grid_stepBall P g (1 / 𝔪) hr0 hmr).trans ?_
    rw [typicalImproveSteps_cardSite]
    have hS : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ W ^ (-(4 * Ab + 2 * DS + 10)) := by
      refine hsv.1.trans ?_
      have hγ1 : (1 / 𝔪) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
      calc (1 / 𝔪) ^ 2 * g.mesh ≤ 1 * g.mesh := mul_le_mul_of_nonneg_right hγ1 hm0
        _ = g.mesh := one_mul _
        _ ≤ _ := hmesh
    have hr4 : 1 / r ^ 4 = Cb ^ 4 * W ^ (4 * Ab) := by
      rw [hr, mul_pow, show (4 : ℕ) = ((4 : ℕ) : ℕ) from rfl, ← Real.rpow_natCast (W ^ (-Ab)) 4,
        ← Real.rpow_mul hV0.le]
      rw [show -Ab * ((4 : ℕ) : ℝ) = -(4 * Ab) by push_cast; ring, Real.rpow_neg hV0.le]
      field_simp
    have hvt := typicalImproveSteps_vtail (K := 256 * Cb ^ 4) (a := 1 + 4 * Ab)
      (b := 4 * Ab + 2 * DS + 10) (D := DS + 1) (by linarith) h𝔪V
      (h𝔪K.trans h𝔪V) (by linarith) (by linarith)
    have e1 : W ^ (1 + 4 * Ab) = W * W ^ (4 * Ab) := by
      rw [Real.rpow_add hV0, Real.rpow_one]
    have hS0 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    calc 256 * W * (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) / r ^ 4
        = 256 * W * (1 / r ^ 4) * ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 := by ring
      _ = 256 * W * (Cb ^ 4 * W ^ (4 * Ab)) * ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 := by
          rw [hr4]
      _ ≤ 256 * W * (Cb ^ 4 * W ^ (4 * Ab)) * W ^ (-(4 * Ab + 2 * DS + 10)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 256 * Cb ^ 4 * W ^ (1 + 4 * Ab) * W ^ (-(4 * Ab + 2 * DS + 10)) := by rw [e1]; ring
      _ ≤ _ := hvt
  · set t : ℝ := W ^ (-Ab - 1) / Cb with ht
    have ht0 : 0 < t := by positivity
    refine (grid_cubeSum P g (1 / 𝔪) ht0).trans ?_
    rw [typicalImproveSteps_cardSite]
    have hpi : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_one Real.pi_pos]
      linarith [Real.two_le_pi]
    have hS : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) ≤
        W ^ (-(2 * Ab + DS + 5)) := by
      refine hsv.2.trans ?_
      have hγ1 : (1 / 𝔪) ^ (3 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one hγ.le (by rw [div_le_one h𝔪0]; linarith) (by norm_num)
      have hsm : Real.sqrt g.mesh ≤ W ^ (-(2 * Ab + DS + 5)) := by
        rw [show W ^ (-(2 * Ab + DS + 5)) = Real.sqrt (W ^ (-(4 * Ab + 2 * DS + 10))) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf]
        exact Real.sqrt_le_sqrt hmesh
      calc (1 / 𝔪) ^ (3 / 2 : ℝ) * Real.sqrt g.mesh ≤ 1 * Real.sqrt g.mesh :=
            mul_le_mul_of_nonneg_right hγ1 (Real.sqrt_nonneg _)
        _ = Real.sqrt g.mesh := one_mul _
        _ ≤ _ := hsm
    have hvt := typicalImproveSteps_vtail (K := 2 * Cb) (a := Ab + 2) (b := 2 * Ab + DS + 5)
      (D := DS + 1) (by linarith) h𝔪V (h2Cb.trans h𝔪V) (by linarith)
      (by linarith)
    have e1 : 1 / t = Cb * W ^ (Ab + 1) := by
      rw [ht, one_div_div, show -Ab - 1 = -(Ab + 1) by ring, Real.rpow_neg hV0.le, div_inv_eq_mul]
    have e2 : W * W ^ (Ab + 1) = W ^ (Ab + 2) := by
      rw [show Ab + 2 = 1 + (Ab + 1) by ring, Real.rpow_add hV0 1 (Ab + 1), Real.rpow_one]
    have hS0 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (typicalImproveSteps_stepVar g hγ.le j).1 _
    calc 2 * Real.sqrt (2 / Real.pi) * W *
          (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ)) / t
        = 2 * Real.sqrt (2 / Real.pi) * W * (1 / t) *
          ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) := by ring
      _ ≤ 2 * 1 * W * (1 / t) * W ^ (-(2 * Ab + DS + 5)) := by
          have h1 : 0 ≤ 1 / t := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpi (by norm_num)) hV0.le) h1) hS hS0 (by positivity)
      _ = 2 * Cb * W ^ (Ab + 2) * W ^ (-(2 * Ab + DS + 5)) := by rw [e1, ← e2]; ring
      _ ≤ _ := hvt

end Anderson2D.Evol
