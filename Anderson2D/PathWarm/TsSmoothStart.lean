module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The start tests on the transition window

The start tests of (14.6) [wa:triangular] on `[s₀/2, s₀]` before the stop of the trials of
Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The grid clock -/

/-- The steps of the grid sum to its final time. -/
private theorem tss_time_sum {n : ℕ} (g : GridNodes n) :
    ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) = g.time (Fin.last n) := by
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime]
    rw [← g.time_zero]
    congr 1
  rw [Finset.sum_range_sub (fun j => gridTime g j), h0, sub_zero]
  simp only [gridTime]
  congr 1
  ext
  simp

/-- A sum over the nodes before `min(t, n)` of terms at most `K Δs_j` is at most `K T` when the
final time is at most `T`. -/
private theorem tss_cap_sum {n : ℕ} (g : GridNodes n) (f : ℕ → ℝ) (t : ℕ) {K T : ℝ} (hK : 0 ≤ K)
    (hT : g.time (Fin.last n) ≤ T)
    (hf : ∀ j, j < min t n → f j ≤ K * (gridTime g (j + 1) - gridTime g j)) :
    ∑ j ∈ Finset.range (min t n), f j ≤ K * T := by
  calc ∑ j ∈ Finset.range (min t n), f j ≤
        ∑ j ∈ Finset.range (min t n), K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)
    _ ≤ ∑ j ∈ Finset.range n, K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (min_le_right _ _)) fun j _ _ =>
          mul_nonneg hK (sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j)))
    _ = K * g.time (Fin.last n) := by rw [← Finset.mul_sum, tss_time_sum]
    _ ≤ K * T := mul_le_mul_of_nonneg_left hT hK

/-! ### The norm of `Q` at a node of the window -/

/-- `x ↦ e^{ip_k·x}` is additive in `x`. -/
private theorem tss_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- `∑_a|e^{ip_k·a}|² = V > 0`. -/
private theorem tss_phase_sq (k : Site l) : 0 < ∑ a, ‖phase l k a‖ ^ 2 := by
  have h : ∀ a, ‖phase l k a‖ = 1 := fun a => by simp [phase, ZMod.stdAddChar_apply]
  simp only [h, one_pow]
  exact Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty

/-- `Q₀` of the free data acts on the character `k` by `q̂₀(k)`. -/
private theorem tss_Q0_eigen (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (hY : 0 < m.im) (ξ : Site l) :
    analyticQ (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
        (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β *ᵥ phase l ξ =
      freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ • phase l ξ := by
  set d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m) with hd0
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m with hz
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E γ (fun _ => m))⁻¹ = freeKernel l z := by
    have h := (typicalImproveSteps_freePencil E γ hγ m hm).1
    rwa [show remVar γ 0 = γ by simp [remVar]] at h
  have hQ : analyticQ d0.G d0.β = of fun x y => (γ : ℂ) * freeKernel l z x y ^ 2 := by
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    ext x y
    simp only [d0, clData, analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul, hinv, remVar,
      neg_zero, Real.exp_zero, mul_one]
    push_cast
    field_simp
  rw [hQ]
  funext a
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, freeQhat, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun y => ?_
  have hF : freeKernel l z a y = freeKernel l z 0 (y - a) := by
    simp only [freeKernel, of_apply, zero_sub, neg_sub]
  rw [Equiv.subRight_apply, hF, show phase l ξ y = phase l ξ (y - a) * phase l ξ a by
    rw [← tss_phase_add, sub_add_cancel]]
  ring

/-- `‖Q̄_s‖ ≤ e^{−s}/min(1, c)` for `Q̄_s` of (13.1) [cl:reference] when `‖Q₀‖ ≤ 1` and
`1 − Re q̂₀ ≥ c` at every frequency. -/
private theorem tss_refQ {E γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) {m : ℂ} (hm : FreeRoot l E γ m)
    (hY : 0 < m.im)
    (hQ1 : OpNormLe (analyticQ (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
      (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) 1)
    (hgap : ∀ ξ : Site l, c ≤ 1 - (freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ).re)
    {s : ℝ} (hs : 0 ≤ s) :
    OpNormLe (refQ (analyticQ (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
      (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) s) (Real.exp (-s) / min 1 c) := by
  set Q0 := analyticQ (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
    (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β with hQ0
  set q : Site l → ℂ := fun ξ => freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ with hq
  have hQe : ∀ ξ, Q0 *ᵥ phase l ξ = q ξ • phase l ξ := fun ξ => tss_Q0_eigen E γ hγ m hm hY ξ
  have hq1 : ∀ ξ, ‖q ξ‖ ≤ 1 := fun ξ => by
    have h := hQ1 (phase l ξ)
    rw [hQe] at h
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, one_pow] at h
    have h2 := le_of_mul_le_mul_right h (tss_phase_sq ξ)
    nlinarith [norm_nonneg (q ξ)]
  set e : ℂ := ((Real.exp (-s) : ℝ) : ℂ) with he
  set t : ℂ := ((1 - Real.exp (-s) : ℝ) : ℂ) with ht
  have hsc := fun ξ => refQ_scalar (min 1 c) (lt_min one_pos hc) (min_le_left _ _) (q ξ) (hq1 ξ)
    ((min_le_right _ _).trans (hgap ξ)) s hs
  have he0 : 0 < Real.exp (-s) := Real.exp_pos _
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- `I − (1 − e^{−s})Q₀` is injective
  have hinj : Function.Injective (1 - t • Q0).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at hx
    have h := hQ1 x
    have hsum : ∑ a, ‖x a‖ ^ 2 = (1 - Real.exp (-s)) ^ 2 * ∑ a, ‖(Q0 *ᵥ x) a‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => rw [hx]
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ht, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have h0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hz : ∑ a, ‖x a‖ ^ 2 = 0 := by
      have h3 : (1 - Real.exp (-s)) ^ 2 * ∑ a, ‖(Q0 *ᵥ x) a‖ ^ 2 ≤
          (1 - Real.exp (-s)) ^ 2 * ∑ a, ‖x a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h4 : (1 - Real.exp (-s)) ^ 2 ≤ 1 - Real.exp (-s) := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 h0
      by_contra hne
      have hpos : 0 < ∑ a, ‖x a‖ ^ 2 := lt_of_le_of_ne h0 (Ne.symm hne)
      nlinarith
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖x a‖).1 hz a
      (Finset.mem_univ a)
    simpa using this
  have hdet : IsUnit (1 - t • Q0).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hA : ∀ ξ, (1 - t • Q0) *ᵥ phase l ξ = (1 - t * q ξ) • phase l ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, smul_mulVec, hQe, smul_smul, sub_smul, one_smul]
  have hAi : ∀ ξ, (1 - t • Q0)⁻¹ *ᵥ phase l ξ = (1 - t * q ξ)⁻¹ • phase l ξ := fun ξ => by
    have h : (1 - t • Q0) *ᵥ ((1 - t * q ξ)⁻¹ • phase l ξ) = phase l ξ := by
      rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ (hsc ξ).1, one_smul]
    conv_lhs => rw [← h]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hR : ∀ ξ, refQ Q0 s *ᵥ phase l ξ = (e * q ξ / (1 - t * q ξ)) • phase l ξ := fun ξ => by
    rw [refQ, ← mulVec_mulVec, hAi ξ, mulVec_smul, smul_mulVec, hQe, smul_smul, smul_smul]
    congr 1
    rw [he, div_eq_mul_inv]
    ring
  exact opNormLe_of_phase_eigen _ _ _ hR fun ξ => (hsc ξ).2.2.1

/-- `‖Q‖ ≤ 3/4` when `‖Q − Q̄‖ ≤ 1/8` and `‖Q̄‖ ≤ 3/8`. -/
private theorem tss_gate {Q R : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb : b ≤ 3 / 8) (h1 : OpNormLe (Q - R) a)
    (h2 : OpNormLe R b) : opNorm Q < 1 := by
  have h : OpNormLe Q (3 / 4) := fun x => by
    have hx : 0 ≤ ∑ p, ‖x p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp : ∀ p, ‖(Q *ᵥ x) p‖ ^ 2 ≤ 2 * ‖((Q - R) *ᵥ x) p‖ ^ 2 + 2 * ‖(R *ᵥ x) p‖ ^ 2 :=
      fun p => by
        have e : (Q *ᵥ x) p = ((Q - R) *ᵥ x) p + (R *ᵥ x) p := by
          rw [sub_mulVec, Pi.sub_apply, sub_add_cancel]
        have := norm_add_le (((Q - R) *ᵥ x) p) ((R *ᵥ x) p)
        rw [← e] at this
        nlinarith [norm_nonneg ((Q *ᵥ x) p), sq_nonneg (‖((Q - R) *ᵥ x) p‖ - ‖(R *ᵥ x) p‖)]
    have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hp p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have ha2 : a ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ ha0 ha 2
    have hb2 : b ^ 2 ≤ (3 / 8) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    have h3 := mul_le_mul_of_nonneg_right ha2 hx
    have h4 := mul_le_mul_of_nonneg_right hb2 hx
    have := h1 x
    have := h2 x
    nlinarith
  exact lt_of_le_of_lt ((tsEvent_opNorm_le_iff Q (by norm_num)).2 h) (by norm_num)

/-! ### Thresholds -/

/-- `ε^{2/3} + ε + 𝔪^{−1/2} ≤ 4𝔟^{−1/2}` before the stop of §19.2: `ε = J₀Y/𝔪` with
`J₀ ≤ 𝔟^{.0032}e^{7s}`, `s ≤ d log 𝔟`, `d = 10⁻¹⁰`, and `Y ≤ C(1 + log 𝔪)`. -/
private theorem tss_rate {ε J Y 𝔪 𝔟 C Ab s : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟1 : 1 ≤ 𝔟) (h𝔟𝔪 : 𝔟 ≤ 2 * 𝔪)
    (hC : 0 < C) (hAb : 1 ≤ Ab) (hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟) (hY0 : 0 ≤ Y)
    (hY : Y ≤ C * (1 + Real.log 𝔪)) (hε0 : 0 ≤ ε) (hε : ε = J / (1 / (1 / 𝔪 * Y)))
    (hJ : J ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s)) (hs : s ≤ (1e-10 : ℝ) * Real.log 𝔟)
    (h1 : 2 * C * Ab * (1 + Real.log 𝔟) ^ 2 ≤ 𝔟 ^ (0.005 : ℝ)) :
    ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 4 * 𝔟 ^ (-(1 / 2 : ℝ)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hu : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hJ' : J ≤ 𝔟 ^ (0.0033 : ℝ) := by
    refine hJ.trans ?_
    calc 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s) ≤ 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (0.0001 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h𝔟0.le _)
          rw [Real.rpow_def_of_pos h𝔟0]
          exact Real.exp_le_exp.2 (by linarith)
      _ = 𝔟 ^ (0.0033 : ℝ) := by
          rw [← Real.rpow_add h𝔟0]
          norm_num
  have hY2 : 2 * Y ≤ 𝔟 ^ (0.005 : ℝ) := by
    refine le_trans ?_ h1
    have h2 : 1 + Real.log 𝔪 ≤ Ab * (1 + Real.log 𝔟) ^ 2 := by
      have h3 : Ab * (1 + Real.log 𝔟) ≤ Ab * (1 + Real.log 𝔟) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      linarith
    have := hY.trans (mul_le_mul_of_nonneg_left h2 hC.le)
    linarith
  have hε1 : ε ≤ 𝔟 ^ (-(0.99 : ℝ)) := by
    have e1 : ε = J * Y / 𝔪 := by
      rw [hε]
      by_cases h : Y = 0
      · simp [h]
      · field_simp
    have h3 : J * Y / 𝔪 ≤ 𝔟 ^ (0.0033 : ℝ) * Y / 𝔪 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' hY0) h𝔪.le
    have h4 : 𝔟 ^ (0.0033 : ℝ) * Y / 𝔪 ≤ 𝔟 ^ (0.0033 : ℝ) * 𝔟 ^ (0.005 : ℝ) / 𝔟 := by
      rw [div_le_div_iff₀ h𝔪 h𝔟0]
      have hp : 0 ≤ 𝔟 ^ (0.0033 : ℝ) := Real.rpow_nonneg h𝔟0.le _
      have h5 : Y * 𝔟 ≤ 𝔟 ^ (0.005 : ℝ) * 𝔪 := by
        have := mul_le_mul_of_nonneg_left h𝔟𝔪 hY0
        have := mul_le_mul_of_nonneg_right hY2 h𝔪.le
        linarith
      have := mul_le_mul_of_nonneg_left h5 hp
      linarith
    have e2 : 𝔟 ^ (0.0033 : ℝ) * 𝔟 ^ (0.005 : ℝ) / 𝔟 = 𝔟 ^ (0.0033 + 0.005 - 1 : ℝ) := by
      rw [Real.rpow_sub h𝔟0, Real.rpow_add h𝔟0, Real.rpow_one]
    rw [e1]
    refine (h3.trans h4).trans ?_
    rw [e2]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
  have h2 : ε ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-(1 / 2 : ℝ)) := by
    refine (Real.rpow_le_rpow hε0 hε1 (by norm_num)).trans ?_
    rw [← Real.rpow_mul h𝔟0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
  have h3 : ε ≤ 𝔟 ^ (-(1 / 2 : ℝ)) :=
    hε1.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num))
  have h4 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 2 * 𝔟 ^ (-(1 / 2 : ℝ)) := by
    have h5 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 𝔟 / 2)
      (by linarith : 𝔟 / 2 ≤ 𝔪) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    refine h5.trans ?_
    rw [div_eq_mul_inv, Real.mul_rpow h𝔟0.le (by norm_num), mul_comm,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔟0.le _)
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  linarith

/-- For `a > 0`, `C(1 + log x)² ≤ x^a` for all large `x`. -/
private theorem tss_ev (a C : ℝ) (ha : 0 < a) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * (1 + Real.log x) ^ 2 ≤ x ^ a := by
  have h1 : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    isLittleO_log_rpow_rpow_atTop 2 ha
  have h2 : Real.log =o[Filter.atTop] fun x => x ^ a := isLittleO_log_rpow_atTop ha
  have h3 : (fun _ : ℝ => (1 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    (Asymptotics.isLittleO_one_left_iff ℝ).2
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop ha))
  have h := (h3.add (h2.const_mul_left 2)).add h1
  have hc : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    ((h.bound hc).and (Filter.eventually_ge_atTop (0 : ℝ)))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hb, hx0⟩ := hx₀ x hx
  have e : (1 : ℝ) + 2 * Real.log x + Real.log x ^ (2 : ℝ) = (1 + Real.log x) ^ 2 := by
    rw [Real.rpow_two]
    ring
  rw [e, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0 a)] at hb
  have hxa := Real.rpow_nonneg hx0 a
  have hC : C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have hC1 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 := hC
    _ ≤ |C| * (1 / (|C| + 1) * x ^ a) := mul_le_mul_of_nonneg_left hb (abs_nonneg C)
    _ = (|C| * (1 / (|C| + 1))) * x ^ a := by ring
    _ ≤ 1 * x ^ a := mul_le_mul_of_nonneg_right hC1 hxa
    _ = x ^ a := one_mul _

/-- The union bound of the tests at tolerance `r = 𝔟^{−d/100}` with `σ² = C_t T φ`,
`T = d log 𝔟`, `φ = 4𝔟^{−1/2}`, `d = 10⁻¹⁰`: `r²/(8σ²) = 𝔟^{1/2−d/50}/(32C_tT)`, and
`3 · 2c e^{−r²/(8σ²)} ≤ 𝔪^{−D_*}` once `c ≤ 𝔪^{2C_L}` and `𝔟^{1/2−d/50}` dominates. -/
private theorem tss_final {𝔪 𝔟 Ct DS CL Ab c : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hlog𝔟 : 1 ≤ Real.log 𝔟) (hCt : 0 < Ct) (hK : 0 ≤ DS + 2 * CL) (hAb : 0 ≤ Ab)
    (hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟) (hc : c ≤ 𝔪 ^ (2 * CL))
    (h3 : 32 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + Real.log 𝔟) ^ 2 ≤
      𝔟 ^ (1 / 2 - (1e-10 : ℝ) / 50)) :
    3 * (2 * c * Real.exp (-(𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
      (8 * (Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (4 * 𝔟 ^ (-(1 / 2 : ℝ))))))) ≤
      𝔪 ^ (-DS) := by
  rw [neg_div]
  set u := Real.log 𝔟 with hu
  set X := (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
    (8 * (Ct * ((1e-10 : ℝ) * u) * (4 * 𝔟 ^ (-(1 / 2 : ℝ))))) with hXdef
  have hu0 : 0 < u := by linarith
  have hX : X = 𝔟 ^ (1 / 2 - (1e-10 : ℝ) / 50) / (32 * Ct * 1e-10 * u) := by
    have e1 : (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 = 𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
      norm_num
    have e2 : 𝔟 ^ (1 / 2 - (1e-10 : ℝ) / 50) * 𝔟 ^ (-(1 / 2 : ℝ)) =
        𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    have hp : 0 < 𝔟 ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h𝔟 _
    rw [hXdef, e1, ← e2]
    field_simp
    ring
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hKA : 0 ≤ (DS + 2 * CL) * Ab := mul_nonneg hK hAb
  have hXlow : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have h1 : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤
        Real.log 6 + (DS + 2 * CL) * Ab * u := by
      have := mul_le_mul_of_nonneg_left hlogA hK
      linarith
    have h2 : u * (Real.log 6 + (DS + 2 * CL) * Ab * u) ≤
        (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2 := by
      have a1 : Real.log 6 * u ≤ Real.log 6 * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlog6
      have a2 : (DS + 2 * CL) * Ab * u ^ 2 ≤ (DS + 2 * CL) * Ab * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hKA
      nlinarith
    have h4 : 0 ≤ 32 * Ct * 1e-10 := by positivity
    calc (Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) * (32 * Ct * 1e-10 * u) ≤
          (Real.log 6 + (DS + 2 * CL) * Ab * u) * (32 * Ct * 1e-10 * u) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 32 * Ct * 1e-10 * (u * (Real.log 6 + (DS + 2 * CL) * Ab * u)) := by ring
      _ ≤ 32 * Ct * 1e-10 * ((Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
      _ ≤ _ := h3
  have hE : Real.exp (-X) ≤ (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
    calc Real.exp (-X) ≤ Real.exp (-(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
        have e : -(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) =
            -Real.log 6 + Real.log 𝔪 * (-(DS + 2 * CL)) := by ring
        rw [e, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
          ← Real.rpow_def_of_pos h𝔪]
        ring
  have hpow : 𝔪 ^ (2 * CL) * 𝔪 ^ (-(DS + 2 * CL)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪]
    ring_nf
  have hexp := Real.exp_pos (-X)
  have hm1 : 0 ≤ 𝔪 ^ (2 * CL) := Real.rpow_nonneg h𝔪.le _
  calc 3 * (2 * c * Real.exp (-X)) ≤ 3 * (2 * 𝔪 ^ (2 * CL) * Real.exp (-X)) := by
        have := mul_le_mul_of_nonneg_right hc hexp.le
        linarith
    _ ≤ 3 * (2 * 𝔪 ^ (2 * CL) * ((1 / 6) * 𝔪 ^ (-(DS + 2 * CL)))) := by
        have := mul_le_mul_of_nonneg_left hE hm1
        linarith
    _ = 𝔪 ^ (-DS) := by
        rw [← hpow]
        ring

/-! ### The normalization `U_r^{−1/2}` of (13.14) -/

/-- The counting projection onto constants is idempotent and symmetric. -/
private theorem tss_constProj :
    constProj (l := l) * constProj = constProj ∧ (constProj (l := l))ᵀ = constProj := by
  have hN : (Fintype.card (Site l) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply]
    simp only [constProj, of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · ext a b
    simp [constProj]

/-- For a real symmetric `U ≽ 0` that kills constants and is invertible on the range of `Π₀`,
the pseudo-inverse root `W = f(U)`, `f(t) = (√t)⁻¹` (`f(0) = 0`), is symmetric and
`W² = U⁻¹` on the range of `Π₀` (the normalization of (13.14) [cl:primitive]). -/
private theorem tss_invRoot {U : Matrix (Site l) (Site l) ℝ} (hU : Uᵀ = U) (hU0 : LoewnerLe 0 U)
    (hUP : U * constProj = 0) (hdet : IsUnit (U + constProj).det) :
    (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U)ᵀ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U ∧
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U =
        offConstInv U := by
  have hsa : IsSelfAdjoint U := by
    change star U = U
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hU]
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ U) := fun f =>
    U.finite_real_spectrum.continuousOn f
  have hpsd : U.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hU]
    · have := hU0 x
      simpa using this
  have hspec : ∀ t ∈ spectrum ℝ U, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hpsd.nonneg ht
  set f : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ with hf
  set g : ℝ → ℝ := fun t => t⁻¹ with hg
  obtain ⟨hPP, hPT⟩ := tss_constProj (l := l)
  -- `W` is symmetric
  refine ⟨?_, ?_⟩
  · have h := (cfc_predicate f U : IsSelfAdjoint (cfc f U))
    change star (cfc f U) = cfc f U at h
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  -- `W² = g(U)`
  have hWW : cfc f U * cfc f U = cfc g U := by
    rw [← cfc_mul f f U (hc f) (hc f)]
    refine cfc_congr fun t ht => ?_
    have h0 := hspec t ht
    simp only [hf, hg]
    rw [← mul_inv, Real.mul_self_sqrt h0]
  rw [hWW]
  -- `e(U) = U g(U)`, `U e(U) = U`, `g(U) = g(U)² U`
  have hid : cfc (fun t : ℝ => t) U = U := cfc_id' ℝ U hsa
  have hE : cfc (fun t : ℝ => t * t⁻¹) U = U * cfc g U := by
    rw [cfc_mul (fun t : ℝ => t) g U (hc _) (hc g), hid]
  have hUE : U * cfc (fun t : ℝ => t * t⁻¹) U = U := by
    calc U * cfc (fun t : ℝ => t * t⁻¹) U =
          cfc (fun t : ℝ => t) U * cfc (fun t : ℝ => t * t⁻¹) U := by rw [hid]
      _ = cfc (fun t : ℝ => t * (t * t⁻¹)) U :=
          (cfc_mul (fun t : ℝ => t) (fun t : ℝ => t * t⁻¹) U (hc _) (hc _)).symm
      _ = cfc (fun t : ℝ => t) U := cfc_congr fun t _ => by
          by_cases h : t = 0
          · simp [h]
          · field_simp
      _ = U := hid
  have hG : cfc g U = cfc g U * cfc g U * U := by
    calc cfc g U = cfc (fun t => g t * g t * t) U := cfc_congr fun t _ => by
          simp only [hg]
          by_cases h : t = 0
          · simp [h]
          · field_simp
      _ = cfc (fun t => g t * g t) U * cfc (fun t : ℝ => t) U :=
          cfc_mul (fun t => g t * g t) (fun t : ℝ => t) U (hc _) (hc _)
      _ = cfc g U * cfc g U * U := by rw [cfc_mul g g U (hc g) (hc g), hid]
  have hPU : constProj * U = 0 := by
    have := congrArg Matrix.transpose hUP
    rwa [transpose_mul, hPT, hU, transpose_zero] at this
  have hGP : cfc g U * constProj = 0 := by
    rw [hG, Matrix.mul_assoc, hUP, Matrix.mul_zero]
  have hPE : constProj * cfc (fun t : ℝ => t * t⁻¹) U = 0 := by
    rw [hE, ← Matrix.mul_assoc, hPU, Matrix.zero_mul]
  -- `e(U) + Π₀ᶜ = 1`
  have hU1 : IsUnit (U + constProj) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hEP : cfc (fun t : ℝ => t * t⁻¹) U + constProj = 1 := by
    have h0 : (U + constProj) * (1 - cfc (fun t : ℝ => t * t⁻¹) U - constProj) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
        hUE, hPE, hUP, hPP]
      abel
    have h1 := congrArg (fun M => hU1.unit⁻¹.val * M) h0
    simp only [← Matrix.mul_assoc, IsUnit.val_inv_mul, Matrix.one_mul, Matrix.mul_zero] at h1
    rw [sub_sub, sub_eq_zero] at h1
    exact h1.symm
  -- `(g(U) + Π)(U + Π) = 1`
  have hinv : (cfc g U + constProj) * (U + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hGP, hPU, hPP, ← hEP, hE]
    have : cfc g U * U = U * cfc g U := by
      calc cfc g U * U = cfc g U * cfc (fun t : ℝ => t) U := by rw [hid]
        _ = cfc (fun t => g t * t) U := (cfc_mul g (fun t : ℝ => t) U (hc g) (hc _)).symm
        _ = cfc (fun t => t * g t) U := cfc_congr fun t _ => mul_comm _ _
        _ = cfc (fun t : ℝ => t) U * cfc g U := cfc_mul (fun t : ℝ => t) g U (hc _) (hc g)
        _ = U * cfc g U := by rw [hid]
    rw [this]
    abel
  rw [offConstInv, Matrix.inv_eq_left_inv hinv]
  abel

/-! ### Real brackets against `Π₀` give complex brackets -/

/-- The form of `Π₀` is at most the identity form. -/
private theorem tss_offConst_le (f : Site l → ℝ) :
    f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f) ≤ f ⬝ᵥ f := by
  have hP : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f =
      fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b := by
    ext a
    simp [constProj, mulVec, dotProduct, Finset.mul_sum]
  rw [offConst, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hP]
  have e1 : f ⬝ᵥ (fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b) =
      (Fintype.card (Site l) : ℝ)⁻¹ * (∑ b, f b) ^ 2 := by
    simp only [dotProduct]
    rw [← Finset.sum_mul]
    ring
  rw [e1]
  have : 0 ≤ (Fintype.card (Site l) : ℝ)⁻¹ * (∑ b, f b) ^ 2 := by positivity
  linarith

/-- For a real symmetric `M`, `∑_p (Mf)_p² = f·M²f`. -/
private theorem tss_sq_form {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (f : Site l → ℝ) :
    ∑ p, (M *ᵥ f) p ^ 2 = f ⬝ᵥ ((M * M) *ᵥ f) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]
  simp only [dotProduct, sq]

/-- The entries of a real matrix applied to a complex vector: `|(Mw)_p|² = (M Re w)_p² +
(M Im w)_p²`. -/
private theorem tss_real_apply (M : Matrix (Site l) (Site l) ℝ) (w : Site l → ℂ) (p : Site l) :
    ‖((M.map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      (M *ᵥ fun q => (w q).re) p ^ 2 + (M *ᵥ fun q => (w q).im) p ^ 2 := by
  have hre : (((M.map Complex.ofReal) *ᵥ w) p).re = (M *ᵥ fun q => (w q).re) p := by
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : (((M.map Complex.ofReal) *ᵥ w) p).im = (M *ᵥ fun q => (w q).im) p := by
    simp [mulVec, dotProduct, Complex.im_sum]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  ring

/-- A real bracket `v∑_y B_y² ≼ KΠ₀` of real symmetric `B_y` bounds the complex bracket:
`v∑_y‖B_y w‖² ≤ K‖w‖²`. -/
private theorem tss_realBracket {ι : Type*} [Fintype ι] (BK : ι → Matrix (Site l) (Site l) ℝ)
    (hsym : ∀ y, (BK y)ᵀ = BK y) {v K : ℝ} (hK : 0 ≤ K)
    (h : LoewnerLe (v • ∑ y, BK y * BK y) (K • offConst)) (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖(((BK y).map Complex.ofReal) *ᵥ w) p‖ ^ 2 ≤ K * ∑ p, ‖w p‖ ^ 2 := by
  set a : Site l → ℝ := fun q => (w q).re with ha
  set b : Site l → ℝ := fun q => (w q).im with hb
  have hform : ∀ f : Site l → ℝ, f ⬝ᵥ ((v • ∑ y, BK y * BK y) *ᵥ f) =
      v * ∑ y, ∑ p, (BK y *ᵥ f) p ^ 2 := fun f => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => (tss_sq_form (hsym y) f).symm
  have hKf : ∀ f : Site l → ℝ, f ⬝ᵥ ((K • offConst) *ᵥ f) ≤ K * f ⬝ᵥ f := fun f => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (tss_offConst_le f) hK
  have h1 := (h a).trans (hKf a)
  have h2 := (h b).trans (hKf b)
  rw [hform] at h1 h2
  have e : v * ∑ y, ∑ p, ‖(((BK y).map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      v * (∑ y, ∑ p, (BK y *ᵥ a) p ^ 2) + v * ∑ y, ∑ p, (BK y *ᵥ b) p ^ 2 := by
    simp only [tss_real_apply, Finset.sum_add_distrib, mul_add]
    rfl
  have e2 : ∑ p, ‖w p‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [dotProduct, ← Finset.sum_add_distrib, ha, hb]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [e, e2]
  linarith

/-! ### The coefficient of the normalized inverse is real symmetric -/

/-- The derivative of a real function read in `ℂ` is real. -/
private theorem tss_fderiv_ofReal {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E' → ℝ) (x v : E') :
    fderiv ℝ (fun z => ((f z : ℝ) : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h
    rw [h]
    rfl
  · have hg : ¬ DifferentiableAt ℝ (fun z => ((f z : ℝ) : ℂ)) x := by
      intro hg
      apply hf
      have := Complex.reCLM.differentiableAt.comp x hg
      simpa [Function.comp_def] using this
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg]
    simp

/-- The pencil of a state is symmetric. -/
private theorem tss_pencil_symm (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    (fieldPencil (respHam Z) E β ν)ᵀ = fieldPencil (respHam Z) E β ν := by
  have hH : (respHam Z)ᵀ = respHam Z := root_transpose_eq (gen_herm Z) (gen_real Z)
  rw [fieldPencil, transpose_sub, transpose_sub, hH, transpose_smul, transpose_one,
    transpose_smul, diagonal_transpose]

/-- `𝓛` of the data of §13 is symmetric at every state and field. -/
private theorem tss_Lap_symm (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E γ Y p ν).Lapᵀ = (clData E γ Y p ν).Lap := by
  have hG : ∀ a b, (clData E γ Y p ν).G b a = (clData E γ Y p ν).G a b := fun a b => by
    have h := congrArg (fun M => M a b)
      (Matrix.transpose_nonsing_inv (fieldPencil (respHam p.1) E (remVar γ p.2) ν))
    simp only [transpose_apply, tss_pencil_symm] at h
    change ((Y⁻¹ : ℝ) : ℂ) * _ = ((Y⁻¹ : ℝ) : ℂ) * _
    rw [h]
  have hC : ∀ a b, (clData E γ Y p ν).C b a = (clData E γ Y p ν).C a b := fun a b => by
    simp only [RespData.C, of_apply, hG a b]
    ring
  ext a b
  simp only [RespData.Lap, transpose_apply, Matrix.sub_apply, diagonal_apply, of_apply,
    RespData.T0, hC a b, eq_comm (a := b)]
  split_ifs with h
  · rw [h]
  · rfl

/-- `offConstInv` keeps symmetry. -/
private theorem tss_offConstInv_symm {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) :
    (offConstInv X)ᵀ = offConstInv X := by
  have hP := (tss_constProj (l := l)).2
  rw [offConstInv, transpose_sub, Matrix.transpose_nonsing_inv, transpose_add, hX, hP]

/-- The stopped coefficient of `𝒦 = 𝓛⁺` is real and symmetric. -/
private theorem tss_K_real {n : ℕ} {Ωs : Fin (n + 1) → Type} (E 𝔪 cg ρ : ℝ) (m : ℂ)
    (g : GridNodes n) (j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) :
    ((comparisonStep_linProc E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re).map
        Complex.ofReal =
      comparisonStep_linProc E 𝔪 cg ρ m g (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
        j y ω ∧
    ((comparisonStep_linProc E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re)ᵀ =
      (comparisonStep_linProc E 𝔪 cg ρ m g
        (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re := by
  unfold comparisonStep_linProc
  split_ifs with hgood
  · refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.map_apply, comparisonStep_lin, of_apply, comparisonNode_fn]
      rw [tss_fderiv_ofReal]
      simp
    · ext a b
      simp only [Matrix.map_apply, transpose_apply, comparisonStep_lin, of_apply,
        comparisonNode_fn]
      congr 3
      funext Z
      have h := congrArg (fun M => M a b) (tss_offConstInv_symm (tss_Lap_symm E (1 / 𝔪) m.im
        (Z, gridTime g j) ((contStep E (1 / 𝔪) ρ (Z, gridTime g j)
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)))
      simp only [transpose_apply] at h
      rw [h]
  · simp

/-- The derivative of `U F V` for constant `U`, `V` and entrywise differentiable `F`. -/
private theorem tss_fderiv_sandwich {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (U V : Matrix (Site l) (Site l) ℂ) (F : E' → Matrix (Site l) (Site l) ℂ) (x v : E')
    (hF : ∀ a b, DifferentiableAt ℝ (fun z => F z a b) x) :
    (of fun a b => fderiv ℝ (fun z => (U * F z * V) a b) x v) =
      U * (of fun a b => fderiv ℝ (fun z => F z a b) x v) * V := by
  ext a b
  simp only [of_apply, Matrix.mul_apply]
  have h : HasFDerivAt (fun z => ∑ d, (∑ c, U a c * F z c d) * V d b)
      (∑ d, V d b • ∑ c, U a c • fderiv ℝ (fun z => F z c d) x) x :=
    HasFDerivAt.fun_sum fun d _ => (HasFDerivAt.fun_sum fun c _ =>
      (hF c d).hasFDerivAt.const_mul (U a c)).mul_const (V d b)
  rw [h.fderiv]
  simp [mul_comm]

/-! ### Inputs at a state of a branch -/

open Anderson2D.Warm

/-- Weighted Cauchy–Schwarz for complex sums: `|∑ xy|² ≤ (∑|x|²/c)(∑ c|y|²)`. -/
private theorem tss_ccs_w {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2 / c i) * ∑ i ∈ s, c i * ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖x i‖ / Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * ‖y i‖)
  have e1 : ∀ i, ‖x i‖ / Real.sqrt (c i) * (Real.sqrt (c i) * ‖y i‖) = ‖x i‖ * ‖y i‖ :=
    fun i => by
      have := Real.sqrt_pos.2 (hc i)
      field_simp
  have e2 : ∀ i, (‖x i‖ / Real.sqrt (c i)) ^ 2 = ‖x i‖ ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (Real.sqrt (c i) * ‖y i‖) ^ 2 = c i * ‖y i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- From `S² ≤ t S` with `S ≥ 0` and `t ≥ 0`: `S ≤ t`. -/
private theorem tss_sq_le {S t : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) (h : S ^ 2 ≤ t * S) : S ≤ t := by
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0] at h ⊢
    nlinarith
  · nlinarith

/-- `ξ(j)_k = 𝒮_kj/√(𝔪c_j)`. -/
private theorem tss_xi_apply (d : RespData l) (j k : Site l) :
    d.ξ j k = d.S k j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
  simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The noise `Z` is white with variance `1/𝔪` in `L²(c)`: under `‖𝒮‖_{L²(c)} ≤ C₀`,
`∑ⱼ|∑ₖ ρₖ ξ(j)ₖ|² ≤ C₀²𝔪⁻¹∑ₖ|ρₖ|²/cₖ`. -/
private theorem tss_white (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) {C₀ : ℝ}
    (hS : L2cLe d.mass d.S C₀) (ρ : Site l → ℂ) :
    ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 ≤ C₀ ^ 2 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := by
  set τ : Site l → ℂ := fun j => ∑ k, ρ k * d.S k j with hτ
  set T := ∑ j, ‖τ j‖ ^ 2 / d.mass j with hT
  set R := ∑ k, ‖ρ k‖ ^ 2 / d.mass k with hR
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hL : ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 = T / d.m := by
    rw [hT, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∑ k, ρ k * d.ξ j k = τ j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
      rw [hτ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [tss_xi_apply]; ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (mul_pos hm (hc j)).le]
    field_simp
  set g : Site l → ℂ := fun j => star (τ j) / (d.mass j : ℂ) with hg
  have hgT : ∑ j, d.mass j * ‖g j‖ ^ 2 = T := Finset.sum_congr rfl fun j _ => by
    rw [hg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc j).le]
    have := (hc j).ne'
    field_simp
  have e : (T : ℂ) = ∑ k, ρ k * (d.S *ᵥ g) k := by
    have e1 : (T : ℂ) = ∑ j, τ j * g j := by
      rw [hT]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg, Complex.star_def, mul_div_assoc', Complex.mul_conj']
    rw [e1]
    simp only [hτ, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : T ^ 2 ≤ R * (C₀ ^ 2 * T) := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hT0] at this
    rw [show T ^ 2 = ‖∑ k, ρ k * (d.S *ᵥ g) k‖ ^ 2 by rw [← this]]
    calc _ ≤ R * ∑ k, d.mass k * ‖(d.S *ᵥ g) k‖ ^ 2 := tss_ccs_w _ _ hc _ _
      _ ≤ R * (C₀ ^ 2 * T) := by
        rw [← hgT]
        exact mul_le_mul_of_nonneg_left (hS g) hR0
  have h2 : T ≤ C₀ ^ 2 * R := tss_sq_le hT0 (by positivity) (by nlinarith)
  rw [hL, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
  linarith

open Filter Topology

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem tss_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The noise commutes with a real-linear map. -/
private theorem tss_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (tss_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

omit [NeZero l] in
/-- The noise only depends on the germ at `p`. -/
private theorem tss_nz_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) (j : Site l) : noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  simp only [noiseCoef, hZ.fderiv_eq]

/-- The rows of `J₀`: `∑_b |C_ab|⁴/c_b ≤ 𝔪²c_a²J₀` ((5.10)). -/
private theorem tss_Jrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (a : Site l) : ∑ b, ‖d.C a b‖ ^ 4 / d.mass b ≤ d.m ^ 2 * d.mass a ^ 2 * d.J 0 := by
  have hterm : ∀ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 =
      ‖d.C a b‖ ^ 4 / d.mass b / (d.m ^ 2 * d.mass a ^ 2) := fun b => by
    have := (hc a).ne'
    have := (hc b).ne'
    have := hm.ne'
    rw [RespData.D, mul_zero, pow_zero, mul_one]
    field_simp
  have hJ : ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_div] at hJ
  have hpos : 0 < d.m ^ 2 * d.mass a ^ 2 := by
    have := hc a
    positivity
  rw [div_le_iff₀ hpos] at hJ
  linarith

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem tss_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a state of a branch, the §13 data are those of a positive root of `YH`, `YE`. -/
private theorem tss_root {E γ Y : ℝ} (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p' : (Site l → ℝ) × ℝ}
    (hp' : p' ∈ U) :
    ((Y : ℂ) • respHam p'.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
        (branchCl E γ Y ν p').ν ∧
      (branchCl E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E)
        (branchCl E γ Y ν p').β (branchCl E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hν.2.2 p' hp'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν = (Y : ℂ) • fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p') :=
    tss_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν)⁻¹ = (branchCl E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p'.1) E (remVar γ p'.2)
      (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The data of §13 and of the branch at a state agree in `C`, `𝒬` and `𝔪c`; `y` and `c`
scale by `Y`. -/
private theorem tss_units0 {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').C = (branchData (1 / γ) E γ ν p').C ∧
      (branchCl E γ Y ν p').Qd = (branchData (1 / γ) E γ ν p').Qd ∧
      (∀ a, (branchCl E γ Y ν p').m * (branchCl E γ Y ν p').mass a =
        (branchData (1 / γ) E γ ν p').m * (branchData (1 / γ) E γ ν p').mass a) ∧
      (∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y) ∧
      (∀ a, (branchCl E γ Y ν p').mass a = Y * (branchData (1 / γ) E γ ν p').mass a) := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hy : ∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y := fun a => by
    simp only [RespData.y, branchCl, clData, branchData, Complex.div_ofReal_im]
  have hs : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY.le
  have hs0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY).ne'
  refine ⟨?_, ?_, fun a => ?_, hy, fun a => ?_⟩
  · ext a b
    simp only [RespData.C, of_apply, hy, Real.sqrt_div' _ hY.le]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    push_cast
    have hs' : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hs]
    have hs0' : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    field_simp
    rw [hs']
    ring
  · ext a b
    simp only [RespData.Qd, of_apply, hy]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    rw [div_div_div_cancel_right₀ hY0]
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    push_cast
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp

/-- The noise, drift and coefficient data of (5.12) are unit free. -/
private theorem tss_units {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir ∧
      (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S ∧
      (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u ∧
      (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ ∧
      (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi ∧
      (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B ∧
      (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v ∧
      (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
  obtain ⟨hC, hQ, hM, -, -⟩ := tss_units0 (E := E) hγ hY ν p'
  have hZ : (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir := by
    funext j a
    simp only [RespData.Zdir, hM]
  have hS : (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S := by
    simp only [RespData.S, hQ]
  have hu : (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hξ : (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ := by
    funext j
    simp only [RespData.ξ, hS, hZ]
  have hN : (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi := by
    funext j
    simp only [RespData.Nxi, hC, hξ]
  have hB : (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B := by
    simp only [RespData.B, hu, hC, hZ]
  have hv : (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v := by
    have hg : (branchCl E γ Y ν p').gd = (branchData (1 / γ) E γ ν p').gd := by
      funext a
      simp only [RespData.gd, hC, hB, hM]
    simp only [RespData.v, hS, hg]
  have hV : (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
    simp only [RespData.Vc, hv, hB]
  exact ⟨hZ, hS, hu, hξ, hN, hB, hv, hV⟩

/-! ### Smoothness along a branch -/

section Smooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem tss_pencil0 (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The entries of a branch are `C²` at a state of `U`. -/
private theorem tss_nu_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le (by norm_num)

/-- The entries of the resolvent of a branch are `C²` at a state of `U`. -/
private theorem tss_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν' : ContDiffAt ℝ 2 ν p := (hν.2.1.contDiffAt (hν.1.mem_nhds hp)).of_le (by norm_num)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν' x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (hν.2.2 p hp).1
    rw [tss_pencil0] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData (1 / γ) E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    rw [Function.comp_apply, Function.comp_apply]
    change (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b = _
    rw [tss_pencil0]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end Smooth

omit [NeZero l] in
/-- The square root is `C²` at a positive point. -/
private theorem tss_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- `remVar γ s` as a complex function of the state is `C²`. -/
private theorem tss_rv_smooth (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
  (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt

/-- The §13 data along a branch are `C²` at a state of `U`: `C_ab`, `G_ab`, `y_a` and `β`. -/
private theorem tss_smooth {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ a b, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').C a b) p) ∧
      (∀ a b, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').G a b) p) ∧
      (∀ a, ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').y a : ℝ) : ℂ)) p) ∧
      ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p := by
  have hy := (hν.2.2 p hp).2.2
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((tss_sqrt_smooth (hy x)).comp p
        (Complex.imCLM.contDiff.contDiffAt.comp p (tss_nu_smooth hν hp x)))
  refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_, ?_⟩
  · have hfun : (fun p' => (branchCl E γ Y ν p').C a b) = fun p' =>
        ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
          (branchData (1 / γ) E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := by
      funext p'
      rw [(tss_units0 hγ hY ν p').1]
      rfl
    rw [hfun]
    exact (((tss_rv_smooth γ p).mul (hSs a)).mul (tss_G_smooth hν hp a b)).mul (hSs b)
  · have hfun : (fun p' => (branchCl E γ Y ν p').G a b) = fun p' =>
        ((Y⁻¹ : ℝ) : ℂ) * (branchData (1 / γ) E γ ν p').G a b := rfl
    rw [hfun]
    exact contDiffAt_const.mul (tss_G_smooth hν hp a b)
  · have hfun : (fun p' => (((branchCl E γ Y ν p').y a : ℝ) : ℂ)) = fun p' =>
        Complex.ofRealCLM (Complex.imCLM (((Y⁻¹ : ℝ) : ℂ) * ν p' a)) := by
      funext p'
      simp only [RespData.y, branchCl, clData, Complex.ofRealCLM_apply, Complex.imCLM_apply]
      congr 1
      rw [div_eq_inv_mul, Complex.ofReal_inv]
    rw [hfun]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (Complex.imCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.mul (tss_nu_smooth hν hp a)))
  · have hfun : (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
        ((Y ^ 2 : ℝ) : ℂ) * ((remVar γ p'.2 : ℝ) : ℂ) := by
      funext p'
      simp only [branchCl, clData]
      push_cast
      ring
    rw [hfun]
    exact contDiffAt_const.mul (tss_rv_smooth γ p)

private theorem tss_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  rw [e, ← Real.rpow_mul_natCast hS]
  norm_num

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem tss_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- (13.2) in the units of §13 at a state of `BranchState`: the noise of `y_a`, `β` and `C_ab`. -/
private theorem tss_resp {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (j x z : Site l) :
    noiseCoef γ (fun p' => (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((branchCl E γ Y ν p).y x * ((branchCl E γ Y ν p).u j x).im : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p j = 0 ∧
      noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j =
        (branchCl E γ Y ν p).Nxi j x z + ((((branchCl E γ Y ν p).u j x).im +
          ((branchCl E γ Y ν p).u j z).im) / 2 : ℝ) * (branchCl E γ Y ν p).C x z := by
  obtain ⟨hγ, hY, -, hν, hp, hinv, -⟩ := hst
  obtain ⟨hC, hQ, -, hy, -⟩ := tss_units0 (E := E) hγ hY ν p
  obtain ⟨-, -, hu, -, hN, -, -, -⟩ := tss_units (E := E) hγ hY ν p
  have hinv' : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det := by
    rw [← hQ]
    exact hinv.1
  have R := branch_response hγ hν hp hinv' j x z
  have hνs := tss_nu_smooth hν hp x
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (Y⁻¹ • Complex.imCLM) with hL
  have hLz : ∀ w : ℂ, L w = ((Y⁻¹ * w.im : ℝ) : ℂ) := fun w => by
    simp [hL]
  have hyfun : (fun p' => (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) = fun p' => L (ν p' x) := by
    funext p'
    rw [hLz]
    simp only [RespData.y, branchCl, clData, Complex.div_ofReal_im]
    rw [div_eq_inv_mul]
  have hyx : (branchCl E γ Y ν p).y x = (branchData (1 / γ) E γ ν p).y x / Y := hy x
  have hY0 : Y ≠ 0 := hY.ne'
  have hβfun : (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
      ((Y ^ 2 * remVar γ p'.2 : ℝ) : ℂ) := rfl
  have hCfun : (fun p' => (branchCl E γ Y ν p').C x z) = fun p' =>
      (branchData (1 / γ) E γ ν p').C x z := by
    funext p'
    rw [(tss_units0 hγ hY ν p').1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hyfun, tss_nz_clm γ L hνs, R.1, hLz, hyx, hu]
    congr 1
    rw [Complex.im_ofReal_mul]
    field_simp
  · rw [hβfun]
    simp [noiseCoef]
  · rw [hCfun, R.2.2.1, hC, hu, hN]

/-- The entries of `𝒬` along a branch are `C²`, and their noise at a state of `BranchState` is
`𝔪c_a·d𝒬_ab = 2C_ab N_ab + C_ab²(Im u_b − Im u_a)`, from (13.2) and `𝒬_ab𝔪c_a = C_ab²`
(§13.9, the analytic powers of (14.6) [wa:triangular]). -/
private theorem tss_Qd_noise {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').Qd x z) p ∧
    ∀ j, noiseCoef γ (fun p' => (branchCl E γ Y ν p').Qd x z) p j *
        (((branchCl E γ Y ν p).m * (branchCl E γ Y ν p).mass x : ℝ) : ℂ) =
      2 * (branchCl E γ Y ν p).C x z * (branchCl E γ Y ν p).Nxi j x z +
        (branchCl E γ Y ν p).C x z ^ 2 *
          ((((branchCl E γ Y ν p).u j z).im - ((branchCl E γ Y ν p).u j x).im : ℝ) : ℂ) := by
  obtain ⟨hγ, hY, -, hν, hp, -, -⟩ := id hst
  obtain ⟨-, hGs, hys, hβs⟩ := tss_smooth (E := E) hγ hY hν hp
  have hypos : ∀ p' ∈ U, ∀ w, 0 < (branchCl E γ Y ν p').y w := fun p' hp' w => by
    change 0 < (ν p' w / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos ((hν.2.2 p' hp').2.2 w) hY
  -- the real coordinates `y` are `C²`
  have hyr : ∀ w, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').y w) p := fun w => by
    have h := Complex.imCLM.contDiff.contDiffAt.comp p (tss_nu_smooth hν hp w)
    have e : (fun p' => (branchCl E γ Y ν p').y w) = fun p' => (ν p' w).im / Y := by
      funext p'
      simp only [RespData.y, branchCl, clData, Complex.div_ofReal_im]
    rw [e]
    exact h.div_const Y
  have hQs : ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').Qd x z) p := by
    have hr : ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').y z / (branchCl E γ Y ν p').y x) p :=
      (hyr z).div (hyr x) (hypos p hp x).ne'
    have hrc := Complex.ofRealCLM.contDiff.contDiffAt.comp p hr
    have e : (fun p' => (branchCl E γ Y ν p').Qd x z) = fun p' =>
        (((branchCl E γ Y ν p').β : ℝ) : ℂ) * (branchCl E γ Y ν p').G x z ^ 2 *
          Complex.ofRealCLM ((branchCl E γ Y ν p').y z / (branchCl E γ Y ν p').y x) := rfl
    rw [e]
    exact (hβs.mul ((hGs x z).pow 2)).mul hrc
  refine ⟨hQs, fun j => ?_⟩
  obtain ⟨R1, R2, R3⟩ := tss_resp hst j x z
  set d := branchCl E γ Y ν p with hd
  -- the identity `𝒬_xz · βy_x² = C_xz²` near `p`
  have hid : ∀ p' ∈ U, (branchCl E γ Y ν p').Qd x z * ((((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      ((((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y x : ℝ) : ℂ))) =
      (branchCl E γ Y ν p').C x z * (branchCl E γ Y ν p').C x z := fun p' hp' => by
    set e := branchCl E γ Y ν p'
    have hx0 := hypos p' hp' x
    have hz0 := hypos p' hp' z
    have hx : ((Real.sqrt (e.y x) : ℝ) : ℂ) * ((Real.sqrt (e.y x) : ℝ) : ℂ) =
        ((e.y x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx0.le]
    have hz : ((Real.sqrt (e.y z) : ℝ) : ℂ) * ((Real.sqrt (e.y z) : ℝ) : ℂ) =
        ((e.y z : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hz0.le]
    have hdiv : ((e.y z / e.y x : ℝ) : ℂ) * (((e.y x : ℝ) : ℂ) * ((e.y x : ℝ) : ℂ)) =
        ((e.y z : ℝ) : ℂ) * ((e.y x : ℝ) : ℂ) := by
      have : ((e.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
      push_cast
      field_simp
    simp only [RespData.Qd, RespData.C, of_apply]
    linear_combination ((e.β : ℂ) ^ 2 * e.G x z ^ 2) * hdiv +
      (-((e.β : ℂ) ^ 2 * e.G x z ^ 2 * ((e.y z : ℝ) : ℂ))) * hx +
      (-((e.β : ℂ) ^ 2 * e.G x z ^ 2 * ((Real.sqrt (e.y x) : ℝ) : ℂ) *
        ((Real.sqrt (e.y x) : ℝ) : ℂ))) * hz
  have hloc : (fun p' => (branchCl E γ Y ν p').Qd x z * ((((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      ((((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y x : ℝ) : ℂ)))) =ᶠ[𝓝 p]
      fun p' => (branchCl E γ Y ν p').C x z * (branchCl E γ Y ν p').C x z :=
    Filter.eventually_of_mem (hν.1.mem_nhds hp) hid
  have hCs := (tss_smooth (E := E) hγ hY hν hp).1 x z
  have hyy := (gen_prod_rule hγ (hys x) (hys x)).1 j
  have hBs := hβs.mul ((hys x).mul (hys x))
  have hB := (gen_prod_rule hγ hβs ((hys x).mul (hys x))).1 j
  have h1 := (gen_prod_rule hγ hQs hBs).1 j
  have h2 := (gen_prod_rule hγ hCs hCs).1 j
  have hc := tss_nz_congr γ hloc j
  rw [h1, h2, hB, hyy, R1, R2, R3] at hc
  have e0 := hid p hp
  have hmass : (((d.m * d.mass x : ℝ)) : ℂ) = ((d.β : ℝ) : ℂ) * (((d.y x : ℝ) : ℂ) *
      ((d.y x : ℝ) : ℂ)) := by
    have hm0 : d.m ≠ 0 := by
      change 1 / (γ * Y) ≠ 0
      positivity
    have hm0' : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0
    simp only [RespData.mass, RespData.h]
    push_cast
    field_simp
  rw [hmass]
  push_cast at hc ⊢
  linear_combination hc - 2 * (((d.u j x).im : ℝ) : ℂ) * e0

/-! ### The row bound for the noise of `𝒬` -/

/-- `ε·ε^{1/3} = (ε^{2/3})²`. -/
private theorem tss_eps {ε : ℝ} (hε : 0 ≤ ε) : ε * ε ^ (1 / 3 : ℝ) = (ε ^ (2 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
  calc ε * ε ^ (1 / 3 : ℝ) = ε ^ (1 : ℝ) * ε ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
    _ = ε ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add' hε (by norm_num)).symm
    _ = _ := by norm_num

omit [NeZero l] in
/-- `(∑ ab/c)² ≤ (∑ a²/c)(∑ b²/c)`. -/
private theorem tss_cs_c {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    (∑ i ∈ s, a i * b i / c i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 / c i) * ∑ i ∈ s, b i ^ 2 / c i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (c i))
    (fun i => b i / Real.sqrt (c i))
  have e1 : ∀ i, a i / Real.sqrt (c i) * (b i / Real.sqrt (c i)) = a i * b i / c i := fun i => by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc i).le]
  have e2 : ∀ i, (a i / Real.sqrt (c i)) ^ 2 = a i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (b i / Real.sqrt (c i)) ^ 2 = b i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h
  exact h

/-- `𝒬_xz·𝔪c_x = C_xz²` for data with `𝔪 ≠ 0` and `y > 0`. -/
private theorem tss_Qd_eq (d : RespData l) (hm : d.m ≠ 0) (hy : ∀ w, 0 < d.y w) (x z : Site l) :
    d.Qd x z * ((d.m * d.mass x : ℝ) : ℂ) = d.C x z ^ 2 := by
  have hx : ((Real.sqrt (d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) = ((d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hz : ((Real.sqrt (d.y z) : ℝ) : ℂ) * ((Real.sqrt (d.y z) : ℝ) : ℂ) = ((d.y z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy z).le]
  have hmass : (((d.m * d.mass x : ℝ)) : ℂ) = ((d.β : ℝ) : ℂ) * (((d.y x : ℝ) : ℂ) *
      ((d.y x : ℝ) : ℂ)) := by
    have hm0' : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
    simp only [RespData.mass, RespData.h]
    push_cast
    field_simp
  have hdiv : ((d.y z / d.y x : ℝ) : ℂ) * (((d.y x : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ)) =
      ((d.y z : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) := by
    have : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    push_cast
    field_simp
  rw [hmass]
  simp only [RespData.Qd, RespData.C, of_apply]
  linear_combination ((d.β : ℂ) ^ 2 * d.G x z ^ 2) * hdiv +
    (-((d.β : ℂ) ^ 2 * d.G x z ^ 2 * ((d.y z : ℝ) : ℂ))) * hx +
    (-((d.β : ℂ) ^ 2 * d.G x z ^ 2 * ((Real.sqrt (d.y x) : ℝ) : ℂ) *
      ((Real.sqrt (d.y x) : ℝ) : ℂ))) * hz

/-- The row bound for the noise of `𝒬` (§13.9, the analytic powers of (14.6) [wa:triangular]): if
`N_jz𝔪c_x = 2C_xz N(j)_xz + C_xz²(Im u(j)_z − Im u(j)_x)` then, for `‖f‖_∞ ≤ 1`,
`∑_j|∑_z N_jz f_z|² ≤ (16C₀² + 8C_W)(ε^{2/3} + ε)`, from the white noise of `𝒮Z`, the rows of
`J₀`, the first clause of (13.8) [cl:mixed], the Ward identity and `∑_j|u(j)_x|² ≤ C_Wε`. -/
private theorem tss_row_core (d : RespData l) {C₀ CW : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hCW : 0 ≤ CW) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ CW * (d.J 0 / d.m))
    (hM4 : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (x : Site l) (N : Site l → Site l → ℂ)
    (hN : ∀ j z, N j z * ((d.m * d.mass x : ℝ) : ℂ) = 2 * d.C x z * d.Nxi j x z +
      d.C x z ^ 2 * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ))
    (f : Site l → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∑ j, ‖∑ z, N j z * f z‖ ^ 2 ≤
      (16 * C₀ ^ 2 + 8 * CW) * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) := by
  set ε := d.J 0 / d.m with hεdef
  set M := d.m * d.mass x with hMdef
  have hM : 0 < M := mul_pos hm (hc x)
  have hM' : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have hJ0 : d.J 0 = d.m * ε := by
    rw [hεdef]
    field_simp
  -- the two parts of the row
  set g : Site l → ℂ := fun z => d.C x z * f z with hg
  set ρ : Site l → ℂ := fun k => d.C x k * (d.C *ᵥ g) k with hρ
  set A : Site l → ℂ := fun j => -(2 * ∑ k, ρ k * d.ξ j k) with hA
  set B : Site l → ℂ := fun j => ∑ z, d.C x z ^ 2 *
    (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z with hB
  have hsplit : ∀ j, ∑ z, N j z * f z = (A j + B j) / ((M : ℝ) : ℂ) := fun j => by
    rw [eq_div_iff hM', Finset.sum_mul]
    have e : ∀ z, N j z * f z * ((M : ℝ) : ℂ) = 2 * d.C x z * d.Nxi j x z * f z +
        d.C x z ^ 2 * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z := fun z => by
      rw [mul_right_comm, hN j z]
      ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib]
    congr 1
    have hNxi : ∀ z, d.Nxi j x z = -∑ k, d.C x k * d.ξ j k * d.C k z := fun z => by
      rw [RespData.Nxi, Matrix.neg_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
    have e1 : ∀ z, 2 * d.C x z * d.Nxi j x z * f z =
        ∑ k, -(2 * (d.C x k * d.ξ j k) * (d.C k z * (d.C x z * f z))) := fun z => by
      rw [hNxi, Finset.sum_neg_distrib]
      simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_comm]
    simp only [hA, hρ, hg, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring
  -- the white part
  have hg2 : ∑ z, ‖g z‖ ^ 2 ≤ M := by
    rw [hMdef, ← hrow x]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hg, norm_mul, mul_pow]
    have := pow_le_pow_left₀ (norm_nonneg _) (hf z) 2
    rw [one_pow] at this
    exact mul_le_of_le_one_right (sq_nonneg _) this
  have hR : ∑ k, ‖ρ k‖ ^ 2 / d.mass k ≤ 2 * d.m * M ^ 2 * ε ^ (2 / 3 : ℝ) := by
    set R := ∑ k, ‖ρ k‖ ^ 2 / d.mass k with hRdef
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hc k).le
    have e : R = ∑ k, ‖d.C x k‖ ^ 2 * ‖(d.C *ᵥ g) k‖ ^ 2 / d.mass k :=
      Finset.sum_congr rfl fun k _ => by rw [hρ, norm_mul, mul_pow]
    have hcs := tss_cs_c Finset.univ (fun k => ‖d.C x k‖ ^ 2) (fun k => ‖(d.C *ᵥ g) k‖ ^ 2)
      d.mass hc
    simp only [← pow_mul] at hcs
    rw [← e] at hcs
    have h4 := hM4 g
    have hg4 : (∑ k, ‖g k‖ ^ 2) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg _) hg2 2
    have hr1 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε _
    have hA0 : 0 ≤ ∑ k, ‖d.C x k‖ ^ 4 / d.mass k :=
      Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
    have hB0 : 0 ≤ ∑ k, ‖(d.C *ᵥ g) k‖ ^ 4 / d.mass k :=
      Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
    have h1 : R ^ 2 ≤ (d.m ^ 2 * d.mass x ^ 2 * d.J 0) *
        (2 * d.m * ε ^ (1 / 3 : ℝ) * M ^ 2) := by
      refine hcs.trans (mul_le_mul (hJ x) (h4.trans ?_) hB0 (by
        have := hc x
        rw [hJ0]
        positivity))
      exact mul_le_mul_of_nonneg_left hg4 (by positivity)
    have h2 : (d.m ^ 2 * d.mass x ^ 2 * d.J 0) * (2 * d.m * ε ^ (1 / 3 : ℝ) * M ^ 2) =
        2 * (d.m * M ^ 2 * ε ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [hJ0, hMdef]
      rw [show (d.m ^ 2 * d.mass x ^ 2 * (d.m * ε)) * (2 * d.m * ε ^ (1 / 3 : ℝ) *
        (d.m * d.mass x) ^ 2) = 2 * (d.m ^ 3 * d.mass x ^ 2) ^ 2 * (ε * ε ^ (1 / 3 : ℝ)) by ring,
        tss_eps hε]
      ring
    have h3 : R ^ 2 ≤ (2 * d.m * M ^ 2 * ε ^ (2 / 3 : ℝ)) ^ 2 := by
      have : 0 ≤ (d.m * M ^ 2 * ε ^ (2 / 3 : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    exact (pow_le_pow_iff_left₀ hR0 (by positivity) (by norm_num)).1 h3
  have hAj : ∑ j, ‖A j‖ ^ 2 ≤ 8 * C₀ ^ 2 * M ^ 2 * ε ^ (2 / 3 : ℝ) := by
    have hw := tss_white d hm hc hS ρ
    have e : ∀ j, ‖A j‖ ^ 2 = 4 * ‖∑ k, ρ k * d.ξ j k‖ ^ 2 := fun j => by
      rw [hA, norm_neg, norm_mul, mul_pow]
      norm_num
    simp only [e, ← Finset.mul_sum]
    calc 4 * ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 ≤ 4 * (C₀ ^ 2 / d.m * (2 * d.m * M ^ 2 *
          ε ^ (2 / 3 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hw.trans ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 8 * C₀ ^ 2 * M ^ 2 * ε ^ (2 / 3 : ℝ) := by
          field_simp
          ring
  -- the `u` part
  have hBj : ∑ j, ‖B j‖ ^ 2 ≤ 4 * CW * M ^ 2 * ε := by
    have hΔ : ∀ j z, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
        2 * ‖d.u j z‖ ^ 2 + 2 * ‖d.u j x‖ ^ 2 := fun j z => by
      have h1 := Complex.abs_im_le_norm (d.u j z)
      have h2 := Complex.abs_im_le_norm (d.u j x)
      nlinarith [sq_abs (d.u j z).im, sq_abs (d.u j x).im, abs_nonneg (d.u j z).im,
        abs_nonneg (d.u j x).im, sq_nonneg ((d.u j z).im + (d.u j x).im)]
    have h1 : ∀ j, ‖B j‖ ^ 2 ≤ M * ∑ z, ‖d.C x z‖ ^ 2 *
        ((d.u j z).im - (d.u j x).im) ^ 2 := fun j => by
      have hc1 := tss_ccs_w Finset.univ (fun _ => (1 : ℝ)) (fun _ => one_pos) (fun z => d.C x z)
        (fun z => d.C x z * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z)
      simp only [div_one, one_mul] at hc1
      have eB : B j = ∑ z, d.C x z * (d.C x z * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z) := by
        rw [hB]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [eB]
      refine hc1.trans ?_
      rw [hrow x]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hM.le
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have := pow_le_pow_left₀ (norm_nonneg _) (hf z) 2
      rw [one_pow] at this
      have h0 : 0 ≤ ‖d.C x z‖ ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 := by positivity
      nlinarith
    calc ∑ j, ‖B j‖ ^ 2 ≤ ∑ j, M * ∑ z, ‖d.C x z‖ ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = M * ∑ z, ‖d.C x z‖ ^ 2 * ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ M * ∑ z, ‖d.C x z‖ ^ 2 * (4 * CW * ε) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hM.le
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
                ∑ j, (2 * ‖d.u j z‖ ^ 2 + 2 * ‖d.u j x‖ ^ 2) :=
                Finset.sum_le_sum fun j _ => hΔ j z
            _ = 2 * (∑ j, ‖d.u j z‖ ^ 2) + 2 * ∑ j, ‖d.u j x‖ ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ ≤ 2 * (CW * ε) + 2 * (CW * ε) := by linarith [hu z, hu x]
            _ = 4 * CW * ε := by ring
      _ = 4 * CW * M ^ 2 * ε := by
          rw [← Finset.sum_mul, hrow x]
          ring
  -- assembly
  have hsum : ∑ j, ‖∑ z, N j z * f z‖ ^ 2 = (∑ j, ‖A j + B j‖ ^ 2) / M ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsplit j, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_pow]
  rw [hsum, div_le_iff₀ (by positivity)]
  have hAB : ∑ j, ‖A j + B j‖ ^ 2 ≤ 2 * (∑ j, ‖A j‖ ^ 2) + 2 * ∑ j, ‖B j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A j) (B j)) 2
    nlinarith [sq_nonneg (‖A j‖ - ‖B j‖)]
  have hr : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C₀) (sq_nonneg M)) hε,
    mul_nonneg (mul_nonneg hCW (sq_nonneg M)) hr]

/-- `ε = J₀/𝔪 ≥ 0` at a state of `BranchState`. -/
private theorem tss_epsb {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) :
    0 ≤ (branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m :=
  tsEvent_eps_nonneg hst.1.le hst.2.1.le p (ν p)

/-- At a state of `BranchState`: the entries of `𝒬` are `C²`, the rows of `|𝒬|` sum to `1`
(Ward), and the row bound for the noise of `𝒬` holds with `K₀ = 16C₀² + 8C_W` (§13.9). -/
private theorem tss_Qd_row (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    (∀ x z, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').Qd x z) p) ∧
    (∀ x, ∑ z, ‖(branchCl E γ Y ν p).Qd x z‖ ≤ 1) ∧
    ∀ x (f : Site l → ℂ), (∀ z, ‖f z‖ ≤ 1) →
      ∑ j, ‖∑ z, noiseCoef γ (fun p' => (branchCl E γ Y ν p').Qd x z) p j * f z‖ ^ 2 ≤
        K₀ * (((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) ^ (2 / 3 : ℝ) +
          (branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) := by
  obtain ⟨CW, hCW, hW⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨CM, -, hM⟩ := cl_mixed
  refine ⟨16 * C₀ ^ 2 + 8 * CW, by positivity, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst
  obtain ⟨hγ, hY, h𝔟, hν, hp, hinv, hsize⟩ := id hst
  obtain ⟨hH, hHr, hroot, hG⟩ := tss_root hY hν hp
  set d := branchCl E γ Y ν p with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hc, -, hrow⟩ := typicalImproveSteps_wardC hH hHr d hm hβ hroot hG
  have W := hW l ((Y : ℂ) • respHam p.1) (Y * E) 𝔟 d hH hHr hβ hm h𝔟 hroot hG hinv hsize
  have M := (hM l ((Y : ℂ) • respHam p.1) (Y * E) d hH hHr hβ hm hroot hG).1
  have hJ := tss_Jrow d hm hc
  have hy : ∀ w, 0 < d.y w := fun w => hroot.2.2 w
  have hε : 0 ≤ d.J 0 / d.m := by
    have h1 : 0 ≤ ∑ z, ‖d.C 0 z‖ ^ 4 / d.mass z :=
      Finset.sum_nonneg fun z _ => div_nonneg (by positivity) (hc z).le
    have h2 : 0 < d.m ^ 2 * d.mass 0 ^ 2 := by
      have := hc 0
      positivity
    have h0 : 0 ≤ d.J 0 := (mul_nonneg_iff_of_pos_left h2).1 (h1.trans (hJ 0))
    exact div_nonneg h0 hm.le
  have hM4 : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2 := fun q => by
    have := M q
    rw [tss_w4 (fun k => (hc k).le), tss_w2,
      show Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 4 = (Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at this
    exact this
  refine ⟨fun x z => (tss_Qd_noise hst x z).1, fun x => ?_, fun x f hf => ?_⟩
  · have hM0 : 0 < d.m * d.mass x := mul_pos hm (hc x)
    have e : ∀ z, ‖d.Qd x z‖ = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := fun z => by
      have h := congrArg norm (tss_Qd_eq d hm.ne' hy x z)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM0.le, norm_pow] at h
      rw [← h, mul_div_assoc, div_self hM0.ne', mul_one]
    simp only [e, ← Finset.sum_div, hrow x, div_self hM0.ne', le_refl]
  · exact tss_row_core d hm hc hrow hinv.2 hCW.le W.1 hM4 hJ hε x _
      (fun j z => (tss_Qd_noise hst x z).2 j) f hf

/-! ### The analytic powers `𝒬^k1` and their noise -/

/-- The noise of `𝒬^k1` by the product rule: `δ₀ = 0`, `δ_{k+1}(j) = L_j𝒬^k1 + 𝒬δ_k(j)`. -/
def tsSmoothStart_dpow (A : Matrix (Site l) (Site l) ℂ) (L : Site l → Matrix (Site l) (Site l) ℂ) :
    ℕ → Site l → Site l → ℂ
  | 0 => fun _ _ => 0
  | k + 1 => fun j => L j *ᵥ (A ^ k *ᵥ fun _ => 1) + A *ᵥ tsSmoothStart_dpow A L k j

/-- Rows of `|A|` summing to at most `1` keep `‖A^k1‖_∞ ≤ 1`. -/
private theorem tss_pow_sup (A : Matrix (Site l) (Site l) ℂ) (hA : ∀ x, ∑ b, ‖A x b‖ ≤ 1)
    (k : ℕ) (x : Site l) : ‖(A ^ k *ᵥ fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc ‖(A *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ ≤
          ∑ b, ‖A x b‖ * ‖(A ^ k *ᵥ fun _ => (1 : ℂ)) b‖ := by
          simp only [mulVec, dotProduct]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
      _ ≤ ∑ b, ‖A x b‖ := Finset.sum_le_sum fun b _ =>
          mul_le_of_le_one_right (norm_nonneg _) (ih b)
      _ ≤ 1 := hA x

/-- `|∑_b A_xb δ_b|² ≤ (∑_b|A_xb|)·∑_b|A_xb||δ_b|²`. -/
private theorem tss_wcs (a : Site l → ℂ) (δ : Site l → ℂ) :
    ‖∑ b, a b * δ b‖ ^ 2 ≤ (∑ b, ‖a b‖) * ∑ b, ‖a b‖ * ‖δ b‖ ^ 2 := by
  have h1 : ‖∑ b, a b * δ b‖ ≤ ∑ b, Real.sqrt ‖a b‖ * (Real.sqrt ‖a b‖ * ‖δ b‖) :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => by
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt ‖a b‖)
    (fun b => Real.sqrt ‖a b‖ * ‖δ b‖)
  simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The product-rule bound (§13.9, the analytic powers of (14.6) [wa:triangular]): if the rows of
`|A|` sum to at most `1` and `∑_j|(L_jf)_x|² ≤ K` for `‖f‖_∞ ≤ 1`, then
`∑_j|δ_k(j)_x|² ≤ 4^kK`. -/
private theorem tss_dpow_bound (A : Matrix (Site l) (Site l) ℂ)
    (L : Site l → Matrix (Site l) (Site l) ℂ) (hA : ∀ x, ∑ b, ‖A x b‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ x (f : Site l → ℂ), (∀ z, ‖f z‖ ≤ 1) → ∑ j, ‖(L j *ᵥ f) x‖ ^ 2 ≤ K) (k : ℕ)
    (x : Site l) : ∑ j, ‖tsSmoothStart_dpow A L k j x‖ ^ 2 ≤ 4 ^ k * K := by
  induction k generalizing x with
  | zero => simp [tsSmoothStart_dpow, hK]
  | succ k ih =>
    have hA0 : ∀ b, 0 ≤ ‖A x b‖ := fun b => norm_nonneg _
    have h1 : ∀ j, ‖tsSmoothStart_dpow A L (k + 1) j x‖ ^ 2 ≤
        2 * ‖(L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ ^ 2 +
          2 * ∑ b, ‖A x b‖ * ‖tsSmoothStart_dpow A L k j b‖ ^ 2 := fun j => by
      simp only [tsSmoothStart_dpow, Pi.add_apply]
      have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
        ((L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x) ((A *ᵥ tsSmoothStart_dpow A L k j) x)) 2
      have hb : ‖(A *ᵥ tsSmoothStart_dpow A L k j) x‖ ^ 2 ≤
          ∑ b, ‖A x b‖ * ‖tsSmoothStart_dpow A L k j b‖ ^ 2 := by
        have := tss_wcs (fun b => A x b) (tsSmoothStart_dpow A L k j)
        have hs : 0 ≤ ∑ b, ‖A x b‖ * ‖tsSmoothStart_dpow A L k j b‖ ^ 2 :=
          Finset.sum_nonneg fun b _ => mul_nonneg (hA0 b) (sq_nonneg _)
        exact this.trans (mul_le_of_le_one_left hs (hA x))
      nlinarith [sq_nonneg (‖(L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ -
        ‖(A *ᵥ tsSmoothStart_dpow A L k j) x‖)]
    have h2 := hL x (A ^ k *ᵥ fun _ => (1 : ℂ)) (tss_pow_sup A hA k)
    have h3 : ∑ j, ∑ b, ‖A x b‖ * ‖tsSmoothStart_dpow A L k j b‖ ^ 2 ≤ 4 ^ k * K := by
      rw [Finset.sum_comm]
      calc ∑ b, ∑ j, ‖A x b‖ * ‖tsSmoothStart_dpow A L k j b‖ ^ 2 =
            ∑ b, ‖A x b‖ * ∑ j, ‖tsSmoothStart_dpow A L k j b‖ ^ 2 :=
            Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ b, ‖A x b‖ * (4 ^ k * K) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) (hA0 b)
        _ = (∑ b, ‖A x b‖) * (4 ^ k * K) := (Finset.sum_mul _ _ _).symm
        _ ≤ 4 ^ k * K := mul_le_of_le_one_left (by positivity) (hA x)
    calc ∑ j, ‖tsSmoothStart_dpow A L (k + 1) j x‖ ^ 2 ≤ ∑ j, (2 * ‖(L j *ᵥ (A ^ k *ᵥ
          fun _ => (1 : ℂ))) x‖ ^ 2 + 2 * ∑ b, ‖A x b‖ * ‖tsSmoothStart_dpow A L k j b‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = 2 * (∑ j, ‖(L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ ^ 2) +
          2 * ∑ j, ∑ b, ‖A x b‖ * ‖tsSmoothStart_dpow A L k j b‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * K + 2 * (4 ^ k * K) := by linarith
      _ ≤ 4 ^ (k + 1) * K := by
          have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
          rw [pow_succ]
          nlinarith

/-- The derivative of `F(Z)^k1` along `e_j`, scaled by `c`, is `δ_k(j)` with
`L_j = c∂_{Z_j}F`. -/
private theorem tss_dpow_fderiv (F : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (X : Site l → ℝ) (hF : ∀ a b, DifferentiableAt ℝ (fun Z => F Z a b) X) (c : ℂ)
    (L : Site l → Matrix (Site l) (Site l) ℂ)
    (hL : ∀ j a b, L j a b = c * fderiv ℝ (fun Z => F Z a b) X (Pi.single j 1)) (k : ℕ) :
    (∀ a, DifferentiableAt ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) a) X) ∧
    ∀ j a, c * fderiv ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) a) X (Pi.single j 1) =
      tsSmoothStart_dpow (F X) L k j a := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    refine ⟨fun a => differentiableAt_const _, fun j a => ?_⟩
    simp [tsSmoothStart_dpow]
  | succ k ih =>
    have e : ∀ Z a, (F Z ^ (k + 1) *ᵥ fun _ => (1 : ℂ)) a =
        ∑ b, F Z a b * (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b := fun Z a => by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    have hfun : ∀ a, (fun Z => (F Z ^ (k + 1) *ᵥ fun _ => (1 : ℂ)) a) =
        fun Z => ∑ b, F Z a b * (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b := fun a => funext fun Z => e Z a
    have hd : ∀ a, HasFDerivAt (fun Z => ∑ b, F Z a b * (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b)
        (∑ b, (F X a b • fderiv ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b) X +
          (F X ^ k *ᵥ fun _ => (1 : ℂ)) b • fderiv ℝ (fun Z => F Z a b) X)) X := fun a =>
      HasFDerivAt.fun_sum fun b _ => (hF a b).hasFDerivAt.mul (ih.1 b).hasFDerivAt
    refine ⟨fun a => ?_, fun j a => ?_⟩
    · rw [hfun a]
      exact (hd a).differentiableAt
    · rw [hfun a, (hd a).fderiv]
      simp only [tsSmoothStart_dpow, Pi.add_apply, mulVec, dotProduct, FunLike.coe_sum,
        Finset.sum_apply, add_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h2 := ih.2 j b
      simp only [mulVec, dotProduct] at h2
      rw [hL j a b, ← h2, ← Finset.mul_sum]
      ring

/-- At a state of `BranchState`, the analytic powers `𝒬^k1` are differentiable in `Z`, and
`β∑_j|∂_{Z_j}(𝒬^k1)_x|² ≤ 4^kK₀(ε^{2/3} + ε)` (§13.9, (14.6) [wa:triangular]). -/
private theorem tss_pow_node (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    ∀ k : ℕ,
    (∀ x, DifferentiableAt ℝ
      (fun Z => ((branchCl E γ Y ν (Z, p.2)).Qd ^ k *ᵥ fun _ => (1 : ℂ)) x) p.1) ∧
    ∀ x, remVar γ p.2 * ∑ j, ‖fderiv ℝ
      (fun Z => ((branchCl E γ Y ν (Z, p.2)).Qd ^ k *ᵥ fun _ => (1 : ℂ)) x) p.1
        (Pi.single j 1)‖ ^ 2 ≤
      4 ^ k * (K₀ * (((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) ^ (2 / 3 : ℝ) +
        (branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m)) := by
  obtain ⟨K₀, hK₀, hR⟩ := tss_Qd_row C₀ a hC₀ ha
  refine ⟨K₀, hK₀, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst k
  obtain ⟨hs, hA, hrow⟩ := hR l E γ Y 𝔟 ν U p hst
  have hγ : 0 < γ := hst.1
  set F : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun Z => (branchCl E γ Y ν (Z, p.2)).Qd
    with hFdef
  have hF : ∀ a b, DifferentiableAt ℝ (fun Z => F Z a b) p.1 := fun a b =>
    (tss_sZ (hs a b)).differentiableAt (by norm_num)
  set c : ℂ := ((Real.sqrt (remVar γ p.2) : ℝ) : ℂ) with hc
  set L : Site l → Matrix (Site l) (Site l) ℂ := fun j =>
    of fun a b => noiseCoef γ (fun p' => (branchCl E γ Y ν p').Qd a b) p j with hLdef
  have hL : ∀ j a b, L j a b = c * fderiv ℝ (fun Z => F Z a b) p.1 (Pi.single j 1) :=
    fun j a b => rfl
  obtain ⟨hd, he⟩ := tss_dpow_fderiv F p.1 hF c L hL k
  refine ⟨hd, fun x => ?_⟩
  have hFp : F p.1 = (branchCl E γ Y ν p).Qd := rfl
  have hb := tss_dpow_bound (F p.1) L (by rw [hFp]; exact hA) (mul_nonneg hK₀.le
    (add_nonneg (Real.rpow_nonneg (tss_epsb hst) _) (tss_epsb hst)))
    (fun x f hf => by
      have := hrow x f hf
      simpa only [hLdef, mulVec, dotProduct, of_apply] using this) k x
  have hβ : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
  have e : ∀ j, remVar γ p.2 * ‖fderiv ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) x) p.1
      (Pi.single j 1)‖ ^ 2 = ‖tsSmoothStart_dpow (F p.1) L k j x‖ ^ 2 := fun j => by
    rw [← he j x, norm_mul, mul_pow, hc, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Real.sq_sqrt hβ]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => e j]
  exact hb

/-! ### Measurability of the coefficients -/

/-- The entries of `𝒬^k1` of the data of §13 are Borel functions of the state and the field. -/
private theorem tss_Qpow_borel (E γ Y : ℝ) (k : ℕ) (x : Site l) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((clData E γ Y q.1 q.2).Qd ^ k *ᵥ fun _ => (1 : ℂ)) x := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hGm := tsEvent_meas_inv hP.measurable
  have hQ : ∀ a b, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E γ Y q.1 q.2).Qd a b := fun a b => by
    have hG : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ a b :=
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hGm)
    have hβ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (((Y ^ 2 * remVar γ q.1.2 : ℝ)) : ℂ) := by
      refine Complex.measurable_ofReal.comp ?_
      simp only [remVar]
      fun_prop
    have hy : ∀ w, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (q.2 w / (Y : ℂ)).im := fun w => by
      refine Complex.measurable_im.comp ?_
      exact ((measurable_pi_apply w).comp measurable_snd).div_const _
    have e : (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).Qd a b) =
        fun q => (((Y ^ 2 * remVar γ q.1.2 : ℝ)) : ℂ) *
          (((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ a b) ^ 2 *
          ((((q.2 b / (Y : ℂ)).im / (q.2 a / (Y : ℂ)).im : ℝ)) : ℂ) := rfl
    rw [e]
    exact (hβ.mul ((measurable_const.mul hG).pow_const 2)).mul
      (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    exact measurable_const
  | succ k ih =>
    have e : (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        ((clData E γ Y q.1 q.2).Qd ^ (k + 1) *ᵥ fun _ => (1 : ℂ)) x) = fun q =>
        ∑ b, (clData E γ Y q.1 q.2).Qd x b *
          ((clData E γ Y q.1 q.2).Qd ^ k *ᵥ fun _ => (1 : ℂ)) b := by
      funext q
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    rw [e]
    exact Finset.measurable_sum _ fun b _ => (hQ x b).mul (ih b)

omit [NeZero l] in
/-- The derivative of a diagonal function is the diagonal of the derivatives. -/
private theorem tss_fderiv_diag (v : (Site l → ℝ) → Site l → ℂ) (X e : Site l → ℝ) :
    (of fun a b => fderiv ℝ (fun Z => diagonal (v Z) a b) X e) =
      diagonal fun a => fderiv ℝ (fun Z => v Z a) X e := by
  ext a b
  by_cases h : a = b
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-! ### The coefficients of the start tests -/

/-- A diagonal coefficient has the same bracket as its adjoint. -/
private theorem tss_diag_adj {A : Matrix (Site l) (Site l) ℂ} (hA : ∀ a b, a ≠ b → A a b = 0)
    (w : Site l → ℂ) : ∑ p, ‖(Aᴴ *ᵥ w) p‖ ^ 2 = ∑ p, ‖(A *ᵥ w) p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (Aᴴ *ᵥ w) p = star (A p p) * w p := by
    simp only [mulVec, dotProduct, conjTranspose_apply]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA q p hq, star_zero, zero_mul])
      (by simp)]
  have h2 : (A *ᵥ w) p = A p p * w p := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA p q (Ne.symm hq), zero_mul])
      (by simp)]
  rw [h1, h2, norm_mul, norm_mul, norm_star]

/-- Reading real matrices in `ℂ` commutes with products. -/
private theorem tss_ofReal_mul (A B : Matrix (Site l) (Site l) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext a b
  simp [Matrix.mul_apply]

omit [NeZero l] in
/-- The adjoint of a real matrix read in `ℂ` is its transpose. -/
private theorem tss_ofReal_ct (A : Matrix (Site l) (Site l) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext a b
  simp [conjTranspose_apply]

section Coef

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The coefficient of the test of `U_r^{−1/2}𝒦U_r^{−1/2}` (13.14) [cl:primitive] at node `j`:
`U_r^{−1/2}∂_{Z_y}𝒦U_r^{−1/2}` at nodes with `s₂ ≤ s_j ≤ r`, `0` elsewhere. -/
def tsSmoothStart_BK (E 𝔪 cg ρ s₂ r : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if s₂ ≤ gridTime g j ∧ gridTime g j ≤ r then
    tsEventMeas_Uh E 𝔪 m r * comparisonStep_linProc E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω * tsEventMeas_Uh E 𝔪 m r
  else 0

/-- The coefficient of the test of `diag(𝒬^k1)` (14.6) [wa:triangular] at node `j`:
`∂_{Z_y}diag(𝒬^k1)` at good nodes with `s₂ ≤ s_j`, `0` elsewhere. -/
def tsSmoothStart_Bpow (E 𝔪 cg ρ s₂ : ℝ) (m : ℂ) (g : GridNodes n) (k j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j ∧ s₂ ≤ gridTime g j then
    of fun a b => fderiv ℝ (fun Z => diagonal ((clData E (1 / 𝔪) m.im (Z, gridTime g j)
      (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd ^ k *ᵥ
        fun _ => (1 : ℂ)) a b) (gridX g (1 / 𝔪) j ω) (Pi.single y 1)
  else 0

/-- The coefficient of `U_r^{−1/2}𝒦U_r^{−1/2}` is measurable for the past. -/
private theorem tss_BK_meas (E 𝔪 cg ρ s₂ r : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ) (y : Site l)
    (hK : Measurable[gridPast j] (comparisonStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y)) :
    Measurable[gridPast j] (tsSmoothStart_BK (Ωs := Ωs) E 𝔪 cg ρ s₂ r m g j y) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  by_cases hc : s₂ ≤ gridTime g j ∧ gridTime g j ≤ r
  · have e : tsSmoothStart_BK (Ωs := Ωs) E 𝔪 cg ρ s₂ r m g j y = fun ω => tsEventMeas_Uh E 𝔪 m r *
        comparisonStep_linProc E 𝔪 cg ρ m g (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
          j y ω * tsEventMeas_Uh E 𝔪 m r := by
      funext ω
      unfold tsSmoothStart_BK
      exact ite_eq_left_of_eq_true _ _ (eq_true hc)
    rw [e]
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun c _ => (Finset.measurable_sum _ fun d _ =>
      (measurable_const.mul hK.eval_matrix)).mul measurable_const
  · have e : tsSmoothStart_BK (Ωs := Ωs) E 𝔪 cg ρ s₂ r m g j y = fun _ => 0 := by
      funext ω
      unfold tsSmoothStart_BK
      exact ite_eq_right_of_eq_false _ _ (eq_false hc)
    rw [e]
    exact measurable_const

/-- The coefficient of `diag(𝒬^k1)` is measurable for the past. -/
private theorem tss_Bpow_meas (E 𝔪 cg ρ s₂ : ℝ) (m : ℂ) (g : GridNodes n) (k j : ℕ) (y : Site l)
    (hS : MeasurableSet[gridPast j]
      {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j})
    (hd : ∀ ω : GridSpace (Site l) n Ωs, comparisonStep_good E 𝔪 cg ρ m g ω j → ∀ a,
      DifferentiableAt ℝ (fun Z => ((clData E (1 / 𝔪) m.im (Z, gridTime g j)
        (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd ^ k
          *ᵥ fun _ => (1 : ℂ)) a) (gridX g (1 / 𝔪) j ω)) :
    Measurable[gridPast j] (tsSmoothStart_Bpow (Ωs := Ωs) E 𝔪 cg ρ s₂ m g k j y) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j ∧
    s₂ ≤ gridTime g j} with hSdef
  have hS' : MeasurableSet S := by
    by_cases h : s₂ ≤ gridTime g j
    · simpa [hSdef, h] using hS
    · simp [hSdef, h]
  have hZ : Measurable (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    tsEvent_gridX_measurable g _ le_rfl
  have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j).2
  have hfm : ∀ a, ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable z →
      Measurable (fun ω => ((clData E (1 / 𝔪) m.im (z ω, gridTime g j)
        (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω))).Qd
          ^ k *ᵥ fun _ => (1 : ℂ)) a) := by
    intro a z hz
    have h2 : Measurable fun ω : GridSpace (Site l) n Ωs => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
      (hz.prodMk measurable_const).prodMk hν
    have h3 := (contStep_measurable (l := l) E (1 / 𝔪) ρ).2.comp h2
    have h4 := (tss_Qpow_borel E (1 / 𝔪) m.im k a).comp (h2.fst.prodMk h3)
    simp only [Function.comp_def] at h4
    exact h4
  refine Measurable.of_eval_matrix _ fun a b => ?_
  by_cases hab : a = b
  · subst hab
    have e : (fun ω : GridSpace (Site l) n Ωs => tsSmoothStart_Bpow E 𝔪 cg ρ s₂ m g k j y ω a a) =
        S.indicator (fun ω => fderiv ℝ (fun Z => ((clData E (1 / 𝔪) m.im (Z, gridTime g j)
          (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd
            ^ k *ᵥ fun _ => (1 : ℂ)) a) (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : ω ∈ S
      · rw [Set.indicator_of_mem h]
        have h' : comparisonStep_good E 𝔪 cg ρ m g ω j ∧ s₂ ≤ gridTime g j := h
        simp only [tsSmoothStart_Bpow, h', and_self, ↓reduceIte, of_apply, diagonal_apply_eq]
      · rw [Set.indicator_of_notMem h]
        have h' : ¬ (comparisonStep_good E 𝔪 cg ρ m g ω j ∧ s₂ ≤ gridTime g j) := h
        simp only [tsSmoothStart_Bpow, h', ↓reduceIte]
        rfl
    rw [e]
    exact tsEvent_meas_fderiv hS' _ (fun t => hfm a _ (hZ.add measurable_const))
      fun ω hω => hd ω hω.1 a
  · have e : (fun ω : GridSpace (Site l) n Ωs => tsSmoothStart_Bpow E 𝔪 cg ρ s₂ m g k j y ω a b) =
        fun _ => 0 := by
      funext ω
      unfold tsSmoothStart_Bpow
      split_ifs
      · simp [diagonal_apply_ne _ hab]
      · rfl
    rw [e]
    exact measurable_const

end Coef

/-- The bracket of a diagonal coefficient: if `v ≤ βΔs` and `β∑_y|D_{y,p}|² ≤ K` at every `p`,
then `v∑_y‖diag(D_y)w‖² ≤ K‖w‖²Δs`. -/
private theorem tss_powBound (D : Site l → Site l → ℂ) {v β Δs K : ℝ} (hv : v ≤ β * Δs)
    (hΔs : 0 ≤ Δs) (hD : ∀ p, β * ∑ y, ‖D y p‖ ^ 2 ≤ K) (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 ≤ K * (∑ p, ‖w p‖ ^ 2) * Δs := by
  have e : ∀ y p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 = ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 := fun y p => by
    rw [mulVec_diagonal, norm_mul, mul_pow]
  simp only [e]
  have h0 : 0 ≤ ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc v * ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 ≤ β * Δs * ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hv h0
    _ = Δs * ∑ p : Site l, ‖w p‖ ^ 2 * (β * ∑ y : Site l, ‖D y p‖ ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ Δs * ∑ p : Site l, ‖w p‖ ^ 2 * K := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (hD p) (sq_nonneg _)) hΔs
    _ = K * (∑ p, ‖w p‖ ^ 2) * Δs := by
        rw [← Finset.sum_mul]
        ring

/-- `h(E) ≤ 1 + log 𝔪` for the height of §1 at size `𝔪 ≥ 1`. -/
private theorem tss_height {𝔪 : ℝ} (E : ℝ) (h𝔪 : 1 ≤ 𝔪) : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have h1 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hpos, mul_add, mul_one_div, div_self h𝔪0.ne']
    linarith [mul_nonneg h𝔪0.le (abs_nonneg E)]
  unfold heightFn
  linarith [max_le (Real.log_nonneg h𝔪) h1]

/-! ### The probability of the start tests before the stop -/

set_option maxHeartbeats 1000000 in
-- the node brackets, the coefficients and the union bound share one context
/-- Before the stop of §19.2 the start tests fail with probability at most `𝔪^{−D_*}`: the
normalized inverse at the endpoints `r` and the analytic powers `j < j_max` are martingale
primitives with brackets `≤ C_tφΔs`, `φ = 4𝔟^{−1/2}`, at the nodes of `[s₀/2, s₀]`, and the union
bound of the `≤ s₀ + 2 + j_max ≤ 3𝔪` primitive tests closes. -/
private theorem tss_fail (κ c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ jmax : ℕ, 0 < κ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → TsFree l 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 →
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs |
      n < tsNodeStop true E 𝔪 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) m g ω ∧
        ω ∉ startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g} ≤ 𝔪 ^ (-DS) := by
  classical
  intro CL DS Ab aρ hCL hDS hAb haρ jmax hκ
  obtain ⟨C₁, A₁, C₂, 𝔪₁, -, -, hC₂, hPc⟩ := tsStep_procCaps c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪₂, hMs⟩ := tsStep_measurable c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪₃, -, hBr⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  obtain ⟨C₃, A₃, 𝔪₅, hC₃, -, hCp⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  have hmc : 0 < min 1 c := lt_min one_pos hc
  have hmc1 : min 1 c ≤ 1 := min_le_left _ _
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hmc]
    linarith
  obtain ⟨K₀, hK₀, hPow⟩ := tss_pow_node (4 / min 1 c) (2 * CL + 10) hCa (by linarith)
  set Ct : ℝ := C₂ + 4 ^ jmax * K₀ with hCt
  have hCt0 : 0 < Ct := by positivity
  obtain ⟨b₁, hb₁⟩ := tss_ev (1 / 2 - (1e-10 : ℝ) / 50)
    (32 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * (CL + 1 / 2)) * Ab)) (by norm_num)
  obtain ⟨b₂, hb₂⟩ := tss_ev 0.005 (2 * C * Ab) (by norm_num)
  obtain ⟨b₃, hb₃⟩ := tss_ev ((1e-10 : ℝ) / 2) (8 / (3 * min 1 c)) (by norm_num)
  set B₀ : ℝ := max (max b₁ b₂) (max b₃ (Real.exp 1)) with hB₀
  refine ⟨max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₅))
    (max (max (B₀ ^ Ab) (Real.exp 1)) ((jmax : ℝ) + 2)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l _ hev hl hlC E hE m hm hF n Ωs _ P _ g hT
  obtain ⟨⟨⟨h𝔪1, h𝔪2⟩, h𝔪3, h𝔪5⟩, ⟨h𝔪B, h𝔪e⟩, h𝔪j⟩ := by
    simp only [max_le_iff] at h𝔪
    exact h𝔪
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  -- scales
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h𝔪2' : 2 ≤ 𝔪 := le_trans hexp1 h𝔪e
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪one : 1 ≤ 𝔪 := by linarith
  have hlog𝔪 : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪e
  have hγ0 : (0 : ℝ) < 1 / 𝔪 := by positivity
  -- the free data at the size `𝔪`
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    have := Real.rpow_le_rpow_of_exponent_le h𝔪one (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  obtain ⟨hO, hF2⟩ := hF
  obtain ⟨hR, hA, -⟩ := hF2 𝔪 h13 le_rfl m hm
  have hE4 : |E| ≤ 4 := hE.2.trans (by linarith)
  have hframe : TsNodeFrame l 𝔪 𝔪 E m c C := ⟨h13, le_rfl, hE4, hm, hR, hA⟩
  have hcY : c ≤ m.im :=
    (le_mul_of_one_le_right hc.le (Defs_one_le_heightFn 𝔪 E)).trans hR.2.1
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hcY
  have hYhi : m.im ≤ C * (1 + Real.log 𝔪) :=
    hR.2.2.1.trans (mul_le_mul_of_nonneg_left (tss_height E h𝔪one) hC.le)
  obtain ⟨cg, Cg, hcg, hgap⟩ := tsEvent_freeGap hc h𝔪one hY0 hO hA
  -- the base is large
  have hB1 : 1 ≤ B₀ := by
    have h1 : Real.exp 1 ≤ B₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hB0𝔟 : B₀ ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟.le (by linarith)).1 (h𝔪B.trans h𝔪𝔟)
  have h𝔟1 : 1 ≤ 𝔟 := hB1.trans hB0𝔟
  have hlog𝔟 : 1 ≤ Real.log 𝔟 :=
    (Real.le_log_iff_exp_le h𝔟).2 ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hB0𝔟)
  have hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟] at this
  have hlog𝔟𝔪 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have h1 := Real.log_le_log h𝔟 h𝔟𝔪
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hT' : g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 := hT.le
  have hTm : g.time (Fin.last n) ≤ Real.log 𝔪 := by linarith
  have hsT : ∀ j, gridTime g j ≤ Real.log 𝔪 := fun j => (tsEvent_time_le g j).trans hTm
  have h3 := hb₁ 𝔟 ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hB0𝔟)
  have h3' := hb₂ 𝔟 ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hB0𝔟)
  have hbase : 8 / (3 * min 1 c) ≤ 𝔟 ^ ((1e-10 : ℝ) / 2) := by
    refine le_trans ?_ (hb₃ 𝔟 ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hB0𝔟))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hcard : (Fintype.card (Site l) : ℝ) ≤ 𝔪 ^ (2 * CL) := by
    rw [tsEvent_card, mul_comm, Real.rpow_mul h𝔪0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlC 2
  -- the stopping index
  obtain ⟨hstop, hstopN⟩ := tsNodeStop_isStopIdx (l := l) (Ωs := Ωs) true E 𝔪 𝔟 c ρ m g
  set τ' : GridSpace (Site l) n Ωs → ℕ := tsNodeStop true E 𝔪 𝔟 c ρ m g with hτ'
  set s₂ : ℝ := (1e-10 : ℝ) * Real.log 𝔟 / 2 with hs₂
  have hMj := fun j => (hMs 𝔪 h𝔪2 𝔪 l hev hl hlC E m hframe n Ωs g hTm j).2.2 hO
  have hobsK : (fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ)) ∈
      comparisonNode_obs (l := l) := by
    simp [comparisonNode_obs]
  have hbranch : ∀ (ω : GridSpace (Site l) n Ωs) j, comparisonStep_good E 𝔪 c ρ m g ω j →
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 c) 𝔪
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)
        {q | ‖q.1 - gridX g (1 / 𝔪) j ω‖ + |q.2 - gridTime g j| <
          1 / (1000 * (4 / min 1 c)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ}
        (gridX g (1 / 𝔪) j ω, gridTime g j) ∧
      (contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0 = (rootPath E (1 / 𝔪) ρ m g ω j).getD 0 :=
    fun ω j hgood => by
      obtain ⟨h1, h2, -⟩ := hBr 𝔪 h𝔪3 𝔪 l hev hl hlC E m hframe
        (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
        (tsEvent_time_nonneg g j) (hsT j) (tsEvent_margin_ts hgood.2)
      exact ⟨h1, h2⟩
  -- the constants of a node
  set εf : GridSpace (Site l) n Ωs → ℕ → ℝ := fun ω j => (clData E (1 / 𝔪) m.im
    (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
      (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m with hεf
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 4 * 𝔟 ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hφ0 : 0 < φ := by
    have := Real.rpow_pos_of_pos h𝔟 (-(1 / 2 : ℝ))
    rw [hφ]
    positivity
  have hgen : ∀ k e W Δs : ℝ, 0 ≤ k → k ≤ Ct → 0 ≤ e → e ≤ φ → 0 ≤ W → 0 ≤ Δs →
      k * e * W * Δs ≤ Ct * φ * W * Δs := by
    intro k e W Δs hk hkC he heφ hW hΔs
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hkC heφ he (by linarith)) hW) hΔs
  have hm0 : 0 ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have hnodeε : ∀ ω j, j < min (τ' ω) n →
      comparisonStep_good E 𝔪 c ρ m g ω j ∧ 0 ≤ εf ω j ∧
      εf ω j ^ (2 / 3 : ℝ) + εf ω j + 𝔪 ^ (-(1 / 2 : ℝ)) ≤ φ := by
    intro ω j hj
    obtain ⟨hsome, -, hJ, hmarg⟩ := (hstopN ω).1 j (lt_of_lt_of_le hj (min_le_left _ _))
    have hε0 := tsEvent_eps_nonneg (E := E) hγ0.le hY0.le
      (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
    refine ⟨⟨hsome, hmarg rfl⟩, hε0, ?_⟩
    rw [hφ]
    exact tss_rate h𝔪0 h𝔟1 h𝔟𝔪 hC hAb hlogA hY0.le hYhi hε0 rfl hJ
      ((tsEvent_time_le g j).trans hT') h3'
  -- the normalized inverse at a node
  have hnodeK : ∀ r ω j, j < min (τ' ω) n → s₂ ≤ gridTime g j → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) j *
          ∑ y, ∑ p, ‖(tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN (1 / 𝔪) j *
          ∑ y, ∑ p, ‖((tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by
    intro r ω j hj hs2 w
    obtain ⟨-, hε0, hεb⟩ := hnodeε ω j hj
    have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    by_cases hr : gridTime g j ≤ r
    · have hr0 : 0 ≤ r := (tsEvent_time_nonneg g j).trans hr
      obtain ⟨h1, h2, h3, h4⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap r hr0
      obtain ⟨hWT, hWW⟩ := tss_invRoot h1 h2 h3 h4
      set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (refU (clData E (1 / 𝔪) m.im
        ((0 : Site l → ℝ), 0) (fun _ => m)).Lap ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0)
          (fun _ => m)).β / (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) r)
        with hWdef
      set BK' : Site l → Matrix (Site l) (Site l) ℝ := fun y => W *
        (comparisonStep_linProc E 𝔪 c ρ m g (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
          j y ω).map Complex.re * W with hBK'
      have hB : LoewnerLe (g.stepVarN (1 / 𝔪) j • ∑ y, BK' y * BK' y)
          ((C₂ * (gridTime g (j + 1) - gridTime g j) * (εf ω j ^ (2 / 3 : ℝ) + εf ω j +
            𝔪 ^ (-(1 / 2 : ℝ)))) • offConst) :=
        ((hPc 𝔪 h𝔪1 𝔪 l hev hl hlC E m hframe n Ωs g hTm ω j).2.2.2.2 hO).2 r hr W hWT hWW
      have hsym : ∀ y, (BK' y)ᵀ = BK' y := fun y => by
        simp only [hBK', transpose_mul, hWT, (tss_K_real E 𝔪 c ρ m g j y ω).2, Matrix.mul_assoc]
      have eB : ∀ y, tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω = (BK' y).map Complex.ofReal := by
        intro y
        unfold tsSmoothStart_BK
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hs2, hr⟩)]
        simp only [hBK', tss_ofReal_mul, (tss_K_real E 𝔪 c ρ m g j y ω).1]
        rfl
      have eH : ∀ y, (tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω)ᴴ =
          tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω :=
        fun y => by rw [eB, tss_ofReal_ct, hsym]
      have hb0 : 0 ≤ εf ω j ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε0 _
      have hK' : 0 ≤ C₂ * (gridTime g (j + 1) - gridTime g j) * (εf ω j ^ (2 / 3 : ℝ) + εf ω j +
          𝔪 ^ (-(1 / 2 : ℝ))) := by positivity
      have hbr := tss_realBracket BK' hsym hK' hB w
      have hfin : g.stepVarN (1 / 𝔪) j *
          ∑ y, ∑ p, ‖(tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω *ᵥ w) p‖ ^ 2 ≤
          Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by
        simp only [eB]
        refine hbr.trans ?_
        have hg := hgen C₂ (εf ω j ^ (2 / 3 : ℝ) + εf ω j + 𝔪 ^ (-(1 / 2 : ℝ)))
          (∑ p, ‖w p‖ ^ 2) (gridTime g (j + 1) - gridTime g j) hC₂.le
          (by have : (0 : ℝ) ≤ 4 ^ jmax * K₀ := by positivity
              linarith) (by positivity) hεb hW0 hΔs
        have e : C₂ * (εf ω j ^ (2 / 3 : ℝ) + εf ω j + 𝔪 ^ (-(1 / 2 : ℝ))) *
            (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) =
            C₂ * (gridTime g (j + 1) - gridTime g j) * (εf ω j ^ (2 / 3 : ℝ) + εf ω j +
              𝔪 ^ (-(1 / 2 : ℝ))) * ∑ p, ‖w p‖ ^ 2 := by ring
        linarith
      refine ⟨hfin, ?_⟩
      simp only [eH]
      exact hfin
    · have e0 : ∀ y, tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω = 0 := fun y => by
        unfold tsSmoothStart_BK
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hr h.2)
      have hR : 0 ≤ Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by
        positivity
      simp only [e0, conjTranspose_zero, Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
      exact ⟨hR, hR⟩
  -- the analytic powers at a node
  have hnodeP : ∀ k, k < jmax → ∀ ω j, j < min (τ' ω) n → s₂ ≤ gridTime g j →
      ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) j *
          ∑ y, ∑ p, ‖(tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN (1 / 𝔪) j *
          ∑ y, ∑ p, ‖((tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by
    intro k hk ω j hj hs2 w
    obtain ⟨hgood, hε0, hεb⟩ := hnodeε ω j hj
    obtain ⟨-, hvle, -⟩ := tsEvent_stepVar g hγ0.le j
    have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    obtain ⟨hst, hνp⟩ := hbranch ω j hgood
    obtain ⟨-, hb⟩ := hPow l E (1 / 𝔪) m.im 𝔪 _ _ _ hst k
    set D : Site l → Site l → ℂ := fun y a => fderiv ℝ (fun Z => ((clData E (1 / 𝔪) m.im
      (Z, gridTime g j) (localRoot E (1 / 𝔪) ρ (gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd ^ k *ᵥ fun _ => (1 : ℂ)) a)
      (gridX g (1 / 𝔪) j ω) (Pi.single y 1) with hD
    have eB : ∀ y, tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω = diagonal (D y) := fun y => by
      unfold tsSmoothStart_Bpow
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hgood, hs2⟩)]
      exact tss_fderiv_diag _ _ _
    have e : branchCl E (1 / 𝔪) m.im
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)
        (gridX g (1 / 𝔪) j ω, gridTime g j) = clData E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) := by
      simp only [branchCl]
      rw [hνp]
    have hDb : ∀ p, remVar (1 / 𝔪) (gridTime g j) * ∑ y, ‖D y p‖ ^ 2 ≤
        4 ^ k * (K₀ * (εf ω j ^ (2 / 3 : ℝ) + εf ω j)) := fun p => by
      have h := hb p
      rw [e] at h
      exact h
    have hP := tss_powBound D hvle hΔs hDb w
    have h4 : (4 : ℝ) ^ k * K₀ ≤ Ct := by
      have : (4 : ℝ) ^ k ≤ 4 ^ jmax := pow_le_pow_right₀ (by norm_num) hk.le
      have := mul_le_mul_of_nonneg_right this hK₀.le
      linarith
    have hb0 : 0 ≤ εf ω j ^ (2 / 3 : ℝ) + εf ω j := add_nonneg (Real.rpow_nonneg hε0 _) hε0
    have hg := hgen (4 ^ k * K₀) (εf ω j ^ (2 / 3 : ℝ) + εf ω j) (∑ p, ‖w p‖ ^ 2)
      (gridTime g (j + 1) - gridTime g j) (by positivity) h4 hb0 (by linarith) hW0 hΔs
    have hfin : g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖(tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by
      have e3 : ∀ y, ∑ p, ‖(tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 =
          ∑ p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 := fun y => by rw [eB y]
      rw [Finset.sum_congr rfl fun y _ => e3 y]
      have e2 : 4 ^ k * (K₀ * (εf ω j ^ (2 / 3 : ℝ) + εf ω j)) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) = 4 ^ k * K₀ * (εf ω j ^ (2 / 3 : ℝ) + εf ω j) *
            (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by ring
      exact (hP.trans_eq e2).trans hg
    refine ⟨hfin, ?_⟩
    have e2 : ∀ y, ∑ p, ‖((tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω)ᴴ *ᵥ w) p‖ ^ 2 =
        ∑ p, ‖(tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 := fun y =>
      tss_diag_adj (fun a b hab => by rw [eB y]; exact diagonal_apply_ne _ hab) w
    simp only [e2]
    exact hfin
  have hσ0 : 0 < Ct * ((1e-10 : ℝ) * Real.log 𝔟) * φ := by
    have : 0 < Real.log 𝔟 := lt_of_lt_of_le one_pos hlog𝔟
    positivity
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = Real.sqrt (Ct * ((1e-10 : ℝ) * Real.log 𝔟) * φ) := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ Real.sqrt_pos.2 hσ0
  have hσ2 : σ ^ 2 = Ct * ((1e-10 : ℝ) * Real.log 𝔟) * φ := by
    rw [hσdef]
    exact Real.sq_sqrt hσ0.le
  have hcap : ∀ (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      (∀ j y ω, ¬ s₂ ≤ gridTime g j → B j y ω = 0) →
      (∀ ω j, j < min (τ' ω) n → s₂ ≤ gridTime g j → ∀ w : Site l → ℂ,
        g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤
          Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j)) →
      ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range (min (τ' ω) n), g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro B hB0 hB ω w
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hK : 0 ≤ Ct * φ * (∑ p, ‖w p‖ ^ 2) := by positivity
    have h := tss_cap_sum g (fun j => g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2)
      (τ' ω) hK hT' fun j hj => by
        by_cases hs2 : s₂ ≤ gridTime g j
        · exact hB ω j hj hs2 w
        · simp only [hB0 j _ ω hs2, Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
          exact mul_nonneg hK (sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j)))
    rw [hσ2]
    linarith
  have hadj : ∀ (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      (∀ j y ω, ¬ s₂ ≤ gridTime g j → B j y ω = 0) →
      ∀ j y ω, ¬ s₂ ≤ gridTime g j → (B j y ω)ᴴ = 0 := fun B hB j y ω hs2 => by
    rw [hB j y ω hs2, conjTranspose_zero]
  have hK0 : ∀ (r : ℝ) (j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs),
      ¬ s₂ ≤ gridTime g j → tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω = 0 :=
    fun r j y ω hs2 => by
      unfold tsSmoothStart_BK
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hs2 h.1)
  have hP0 : ∀ (k j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs),
      ¬ s₂ ≤ gridTime g j → tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω = 0 :=
    fun k j y ω hs2 => by
      unfold tsSmoothStart_Bpow
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hs2 h.2)
  let tol : ℝ := 𝔟 ^ (-((1e-10 : ℝ) / 100))
  have htol : tol = 𝔟 ^ (-((1e-10 : ℝ) / 100)) := rfl
  have hr0 : 0 ≤ tol := Real.rpow_nonneg h𝔟.le _
  let EvK : ℝ → Set (GridSpace (Site l) n Ωs) := fun r => {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧
    k₂ ≤ min (τ' ω) n ∧ tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂,
      ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • tsSmoothStart_BK E 𝔪 c ρ s₂ r m g i y ω)}
  let EvP : ℕ → Set (GridSpace (Site l) n Ωs) := fun k => {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧
    k₂ ≤ min (τ' ω) n ∧ tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂,
      ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k i y ω)}
  have tK : ∀ r, (gridMeasure P).real (EvK r) ≤
      2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := fun r =>
    latePrim_test P g hγ0 hσ hr0 (fun j y ω => tsSmoothStart_BK E 𝔪 c ρ s₂ r m g j y ω)
      (fun j y => tss_BK_meas E 𝔪 c ρ s₂ r m g j y (((hMj j).2 _ hobsK).1 y)) τ' hstop
      (hcap _ (hK0 r) fun ω j hj hs2 w => (hnodeK r ω j hj hs2 w).1)
      (hcap _ (hadj _ (hK0 r)) fun ω j hj hs2 w => (hnodeK r ω j hj hs2 w).2)
  have tP : ∀ k, k < jmax → (gridMeasure P).real (EvP k) ≤
      2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := fun k hk =>
    latePrim_test P g hγ0 hσ hr0 (fun j y ω => tsSmoothStart_Bpow E 𝔪 c ρ s₂ m g k j y ω)
      (fun j y => tss_Bpow_meas E 𝔪 c ρ s₂ m g k j y (hMj j).1 fun ω hgood a =>
        (hPow l E (1 / 𝔪) m.im 𝔪 _ _ _ (hbranch ω j hgood).1 k).1 a) τ' hstop
      (hcap _ (hP0 k) fun ω j hj hs2 w => (hnodeP k hk ω j hj hs2 w).1)
      (hcap _ (hadj _ (hP0 k)) fun ω j hj hs2 w => (hnodeP k hk ω j hj hs2 w).2)
  -- the failure event lies in the union of the test events
  let s₀ : ℝ := dExp * Real.log 𝔟
  have hs₀ : s₀ = dExp * Real.log 𝔟 := rfl
  have hdE : dExp = (1e-10 : ℝ) := rfl
  have hs₀0 : 0 ≤ s₀ := by
    rw [hs₀, hdE]
    positivity
  have hs₀₂ : s₀ / 2 = s₂ := by rw [hs₀, hs₂, hdE]
  let Rset : Finset ℝ := insert s₀ ((Finset.range (⌊s₀⌋₊ + 1)).image fun q : ℕ => (q : ℝ))
  have hsub : {ω : GridSpace (Site l) n Ωs | n < τ' ω ∧ ω ∉ startTests E 𝔪 𝔟 ρ jmax m g} ⊆
      (⋃ r ∈ Rset, EvK r) ∪ ⋃ k ∈ Finset.Ico 1 jmax, EvP k := by
    rintro ω ⟨hG, hnS⟩
    by_contra hU
    apply hnS
    have hτn : min (τ' ω) n = n := min_eq_right hG.le
    have hall : ∀ i, i ≤ n → TsNode true E 𝔪 𝔟 c ρ m g ω i := fun i hi =>
      (hstopN ω).1 i (lt_of_le_of_lt hi hG)
    have hgC : ∀ i, i ≤ n → comparisonStep_good E 𝔪 c ρ m g ω i := fun i hi =>
      ⟨(hall i hi).1, (hall i hi).2.2.2 rfl⟩
    have hgR : ∀ i, i ≤ n → s₂ ≤ gridTime g i → (rootPath E (1 / 𝔪) ρ m g ω i).isSome ∧
        opNorm (analyticQ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i)
          ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)).G (clData E (1 / 𝔪) m.im
            (gridX g (1 / 𝔪) i ω, gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)).β) < 1 :=
      fun i hi hs => by
        have hs0 := tsEvent_time_nonneg g i
        refine ⟨(hall i hi).1, ?_⟩
        have hQ1 := (refQ_multiplier 𝔪 h𝔪0 l E m cg Cg hcg hm hgap 0 le_rfl).1
        have hQb := tss_refQ hγ0 hc hm hY0 hQ1 (fun ξ => (hA ξ).1) hs0
        have hbd : Real.exp (-gridTime g i) / min 1 c ≤ 3 / 8 := by
          have h1 : Real.exp (-gridTime g i) * 𝔟 ^ ((1e-10 : ℝ) / 2) ≤ 1 := by
            rw [Real.rpow_def_of_pos h𝔟, ← Real.exp_add]
            exact Real.exp_le_one_iff.2 (by linarith)
          have h2 := (mul_le_mul_of_nonneg_left hbase (Real.exp_pos (-gridTime g i)).le).trans h1
          have h3 : Real.exp (-gridTime g i) * (8 / (3 * min 1 c)) =
              Real.exp (-gridTime g i) / min 1 c * (8 / 3) := by field_simp
          rw [h3] at h2
          linarith
        exact tss_gate (by positivity) (by linarith) (by positivity) hbd (hall i hi).2.1.2.2 hQb
    have hwin : ∀ k₁ k₂ i, k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ → i ∈ Finset.Ico k₁ k₂ →
        i ≤ n ∧ s₂ ≤ gridTime g i := fun k₁ k₂ i h2n hs1 hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      exact ⟨by omega, hs₀₂ ▸ hs1.trans (tsEvent_time_mono g hi1)⟩
    refine ⟨fun r hr k₁ k₂ h12 h2n hs1 hr1 hr2 => ?_, fun j hj1 hj2 k₁ k₂ h12 h2n hs1 => ?_⟩
    · by_contra hlt
      push Not at hlt
      apply hU
      refine Or.inl (Set.mem_biUnion (x := r) ?_ ⟨k₁, k₂, h12, by rw [hτn]; exact h2n,
        hlt.le.trans_eq (congrArg opNorm ?_)⟩)
      · rcases hr with h | ⟨⟨q, hq⟩, hq1, hq2⟩
        · rw [h]
          exact Finset.mem_insert_self _ _
        · have hq0 : 0 ≤ q := by
            have : (0 : ℝ) ≤ q := by
              rw [← hq]
              linarith
            exact_mod_cast this
          have e : ((q.toNat : ℕ) : ℝ) = r := by
            rw [hq]
            exact_mod_cast Int.toNat_of_nonneg hq0
          refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q.toNat, Finset.mem_range.2 ?_, e⟩)
          exact Nat.lt_succ_of_le (Nat.le_floor (by rw [e]; exact hq2))
      · unfold regPrimitive
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hin, hsi⟩ := hwin k₁ k₂ i h2n hs1 hi
        have hir : gridTime g i ≤ r :=
          (tsEvent_time_mono g (Finset.mem_Ico.1 hi).2.le).trans hr2
        obtain ⟨-, hX⟩ := hCp 𝔪 h𝔪5 𝔪 l hev hl hlC E m hframe
          (gridX g (1 / 𝔪) i ω, gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)
          (tsEvent_time_nonneg g i) (hsT i) (hall i hin).2.1
        have hcW : 0 < 1 / C₃ * ((l : ℝ) ^ 2) ^ (-A₃) := by
          have : (1 : ℝ) ≤ (l : ℝ) ^ 2 := tsEvent_V1
          have : 0 < C₃ := by linarith
          positivity
        have hFd : ∀ a b, DifferentiableAt ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ
            (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
              ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) (Z, gridTime g i) a b)
            (gridX g (1 / 𝔪) i ω) := fun a b =>
          (tsEvent_slice (hX _ hobsK (Or.inr ⟨hO, (hgC i hin).2⟩) a b).1
            (by simpa using hcW)).differentiableAt (by norm_num)
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hgR i hin hsi))]
        refine (tss_fderiv_sandwich (tsEventMeas_Uh E 𝔪 m r) (tsEventMeas_Uh E 𝔪 m r)
          _ _ _ hFd).trans ?_
        unfold tsSmoothStart_BK
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hsi, hir⟩)]
        unfold comparisonStep_linProc
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hgC i hin))]
        rfl
    · by_contra hlt
      push Not at hlt
      apply hU
      refine Or.inr (Set.mem_biUnion (x := j) (Finset.mem_Ico.2 ⟨hj1, hj2⟩)
        ⟨k₁, k₂, h12, by rw [hτn]; exact h2n, hlt.le.trans_eq (congrArg opNorm ?_)⟩)
      unfold regPrimitive
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hin, hsi⟩ := hwin k₁ k₂ i h2n hs1 hi
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hgR i hin hsi))]
      unfold tsSmoothStart_Bpow
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hgC i hin, hsi⟩)]
  -- the union bound
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  let X : ℝ := 2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2))
  have hX : X = 2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := rfl
  have hU1 := measureReal_biUnion_finset_le (μ := gridMeasure P) Rset EvK
  have hU2 := measureReal_biUnion_finset_le (μ := gridMeasure P) (Finset.Ico 1 jmax) EvP
  have hS1 : ∑ r ∈ Rset, (gridMeasure P).real (EvK r) ≤ Rset.card * X := by
    calc ∑ r ∈ Rset, (gridMeasure P).real (EvK r) ≤ ∑ _r ∈ Rset, X :=
          Finset.sum_le_sum fun r _ => tK r
      _ = Rset.card * X := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS2 : ∑ k ∈ Finset.Ico 1 jmax, (gridMeasure P).real (EvP k) ≤
      (Finset.Ico 1 jmax).card * X := by
    calc ∑ k ∈ Finset.Ico 1 jmax, (gridMeasure P).real (EvP k) ≤
          ∑ _k ∈ Finset.Ico 1 jmax, X :=
          Finset.sum_le_sum fun k hk => tP k (Finset.mem_Ico.1 hk).2
      _ = (Finset.Ico 1 jmax).card * X := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN : (Rset.card : ℝ) + (Finset.Ico 1 jmax).card ≤ 3 * 𝔪 := by
    have h1 : (Rset.card : ℝ) ≤ s₀ + 2 := by
      have hc1 := Finset.card_insert_le s₀
        ((Finset.range (⌊s₀⌋₊ + 1)).image fun q : ℕ => (q : ℝ))
      have hc2 := Finset.card_image_le (s := Finset.range (⌊s₀⌋₊ + 1)) (f := fun q : ℕ => (q : ℝ))
      rw [Finset.card_range] at hc2
      have h3 : (⌊s₀⌋₊ : ℝ) ≤ s₀ := Nat.floor_le hs₀0
      have : (Rset.card : ℝ) ≤ ⌊s₀⌋₊ + 1 + 1 := by
        exact_mod_cast hc1.trans (Nat.add_le_add_right hc2 1)
      linarith
    have h2 : ((Finset.Ico 1 jmax).card : ℝ) ≤ jmax := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le _ _
    have h3 : s₀ ≤ 2 * 𝔪 := by
      have h4 : Real.log 𝔪 ≤ 𝔪 - 1 := Real.log_le_sub_one_of_pos h𝔪0
      have h5 : s₀ ≤ Real.log 𝔟 := by
        rw [hs₀, hdE]
        linarith
      linarith
    linarith
  have hcN : ((Rset.card : ℝ) + (Finset.Ico 1 jmax).card) * Fintype.card (Site l) / 3 ≤
      𝔪 ^ (2 * (CL + 1 / 2)) := by
    rw [show 2 * (CL + 1 / 2) = 2 * CL + 1 by ring, Real.rpow_add h𝔪0, Real.rpow_one]
    have := mul_le_mul hN hcard (Nat.cast_nonneg _) (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hfin := tss_final h𝔪0 h𝔟 hlog𝔟 hCt0 (by linarith) (by linarith) hlogA hcN h3
  rw [← hφ, ← hσ2] at hfin
  have hX0 : 0 ≤ X := by positivity
  have hmono := measureReal_mono (μ := gridMeasure P) hsub
  have hun := measureReal_union_le (μ := gridMeasure P) (⋃ r ∈ Rset, EvK r)
    (⋃ k ∈ Finset.Ico 1 jmax, EvP k)
  have e : ((Rset.card : ℝ) + (Finset.Ico 1 jmax).card) * X =
      3 * (2 * (((Rset.card : ℝ) + (Finset.Ico 1 jmax).card) * Fintype.card (Site l) / 3) *
        Real.exp (-tol ^ 2 / (8 * σ ^ 2))) := by
    rw [hX]
    ring
  rw [htol] at e
  linarith
/-- The start tests on `[s₀/2, s₀]` at `γ = 1/𝔪`: outside probability `𝔪^{−D_*}`, before the stop
of §19.2, the regularized primitives of `𝒦` and of the powers `𝒬^j 1`, `1 ≤ j < j_max`, are at most
`𝔟^{−d/100}`. -/
theorem tsSmoothStart_prob (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ jmax : ℕ,
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧
      ω ∉ startTests E 𝔪 𝔟 ρ jmax m g} ≤
      𝔪 ^ (-DS) := by
  intro CL DS Ab aρ hCL hDS hAb haρ jmax
  obtain ⟨𝔪₀, h⟩ := tss_fail κ c C hc hC CL DS Ab aρ hCL hDS hAb haρ jmax hκ.1
  exact ⟨0, 𝔪₀, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L _ hev hl hlC E hE m hm hF n Ωs _ P _ g hT _ =>
    h 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hev hl hlC E hE m hm hF n Ωs P g hT⟩

end Anderson2D.PathWarm
