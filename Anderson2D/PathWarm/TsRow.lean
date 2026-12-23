module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.StartTests
public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.RowClean
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The clean tests and the analytic row on the transition window

The clean tests of §19.3 for Proposition 15 [ts:clean] and the row bound on `𝒬^j1` at the end of
the first proposal.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The clean observables of §19.3: `Q`, `𝒫^♮` and `diag(𝒬^j1)` for `1 ≤ j < j_max`. -/
def tsCleanObs (jmax : ℕ) : List (RespData l → Matrix (Site l) (Site l) ℂ) :=
  [fun d => analyticQ d.G d.β, pNat] ++
    (List.range (jmax - 1)).map (fun j => fun d => diagonal (d.Qd ^ (j + 1) *ᵥ fun _ => 1))

/-- The clean tests of the row estimate of §19.3: draw bounds at every node, and chaos sums of
the clean observables with the regularized Hessian on windows after `s₀/2`. -/
def tsCleanTests {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 cg ρ : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω |
    let γ := 1 / 𝔪
    let s₀ := dExp * Real.log 𝔟
    let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
    (∀ i, i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
    ∀ X ∈ tsCleanObs (l := l) jmax, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ →
      ∀ a a' : Site l,
        ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (comparisonStep_quadProc E 𝔪 cg ρ m g X i a a' ω *ᵥ w i) -
            (comparisonStep_quadProc E 𝔪 cg ρ m g X i a a' ω).trace)‖ ≤
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ))}

private theorem tsRow_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem tsRow_phase_neg (k x : Site l) : phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem tsRow_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem tsRow_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem tsRow_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem tsRow_ker_sub (σ : Site l → ℝ) (a b : Site l) : inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, tsRow_phase_add, tsRow_phase_neg]

private theorem tsRow_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    tsRow_phase_neg]

private theorem tsRow_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => tsRow_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

private theorem tsRow_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  have e : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp),
    typicalImproveSteps_card, e]
  simp only [↓reduceIte, tsRow_phase_zero, Complex.ofReal_one, mul_one, Complex.ofReal_re]

private theorem tsRow_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem tsRow_circ_smul (c : ℝ) (σ : Site l → ℝ) :
    inverse_circ (c • σ) = c • inverse_circ σ := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (∑ k, (c : ℂ) * (σ k : ℂ) * phase l k (a - b)) =
      (c : ℂ) * ∑ k, (σ k : ℂ) * phase l k (a - b) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring]
  rw [mul_left_comm, Complex.re_ofReal_mul]

private theorem tsRow_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ :=
  eq_sub_of_add_eq (by rw [← tsRow_circ_add, sub_add_cancel])

private theorem tsRow_circ_transpose (σ : Site l → ℝ) : (inverse_circ σ)ᵀ = inverse_circ σ := by
  ext a b
  simp only [transpose_apply, inverse_circ, of_apply]
  rw [← neg_sub, tsRow_ker_neg, Complex.conj_re]

private theorem tsRow_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, tsRow_constProj, ← tsRow_circ_one, ← tsRow_circ_sub]
  congr 1
  funext k
  by_cases h : k = 0 <;> simp [h]

private theorem tsRow_quad (σ f : Site l → ℝ) : f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have h : ((f ⬝ᵥ (inverse_circ σ *ᵥ f) : ℝ) : ℂ) =
      ((((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 : ℝ) : ℂ).re := by
    have e1 : f ⬝ᵥ (inverse_circ σ *ᵥ f) =
        (∑ a, ∑ b, (f a : ℂ) * (f b : ℂ) * inverse_ker σ (a - b)).re := by
      simp only [dotProduct, mulVec, inverse_circ, of_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    have e2 : ∑ a, ∑ b, (f a : ℂ) * (f b : ℂ) * inverse_ker σ (a - b) =
        ((((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 : ℝ) : ℂ) := by
      have e3 : ∀ k : Site l, ((‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 : ℝ) : ℂ) =
          ∑ a, ∑ b, (f a : ℂ) * (f b : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
        intro k
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
      have e4 : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.ofReal_mul, Complex.ofReal_sum, ← e4]
      simp only [Complex.ofReal_mul, e3, Finset.mul_sum, tsRow_ker_sub]
      conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, Complex.ofReal_re]
  rw [Complex.ofReal_re] at h
  exact Complex.ofReal_injective h

private theorem tsRow_quad_mono (σ τ : Site l → ℝ) (h : ∀ k, σ k ≤ τ k) (f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) ≤ f ⬝ᵥ (inverse_circ τ *ᵥ f) := by
  rw [tsRow_quad, tsRow_quad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

private theorem tsRow_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by
    simp [tsRow_phase_negk, dispersion_neg]

private theorem tsRow_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← tsRow_F_neg z (a - b)]
  simp [freeKernel]

private theorem tsRow_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← tsRow_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [tsRow_F_neg]

private theorem tsRow_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  have key : ∀ y : Site l, ((l : ℂ) ^ 2)⁻¹ * ∑ k, freePhat l γ z k * phase l k y =
      ((γ * ‖freeKernel l z 0 y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    simp only [freePhat, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ x : Site l, ∑ k, ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) * phase l k x *
        phase l k y = ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) *
          (if x + y = 0 then (l : ℂ) ^ 2 else 0) := by
      intro x
      rw [← phase_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [mul_assoc, ← tsRow_phase_add, tsRow_phase_comm]
    simp only [e]
    rw [Finset.sum_eq_single (-y) (fun x _ hx => by
      rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
    rw [ite_eq_left (neg_add_cancel y), tsRow_F_neg, mul_comm, mul_assoc, mul_inv_cancel₀ hL,
      mul_one]
  simp only [inverse_circ, inverse_ker, of_apply, tsRow_Phat_real, key, Complex.ofReal_re]
  rw [tsRow_F_apply z a b]

private theorem tsRow_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = γ ^ 2 * m.im ^ 3 ∧ d0.m = 1 / (γ * m.im) ∧
      d0.Lap = inverse_circ (fun k => d0.β / d0.m * (1 - (freePhat l γ (E + γ * m) k).re)) := by
  intro d0
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
    exact pos_of_mul_pos_right h hγ.le
  set Y := m.im with hYdef
  set z : ℂ := E + γ * m with hz
  have hfp := (typicalImproveSteps_freePencil E γ hγ m hm).1
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := hfp
  have hβ : d0.β = Y ^ 2 * γ := by
    simp only [d0, clData, remVar, Real.exp_zero, neg_zero, mul_one]
    rfl
  have hdm : d0.m = 1 / (γ * Y) := rfl
  have hcm : d0.β / d0.m = γ ^ 2 * Y ^ 3 := by
    rw [hβ, hdm]; field_simp
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [d0, clData, RespData.y]
    rw [Complex.div_ofReal_im, ← hYdef, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    simp only [d0, clData]
    rw [hinv]
    rfl
  refine ⟨hY, hcm, hdm, ?_⟩
  have hsplit : (fun k => d0.β / d0.m * (1 - (freePhat l γ z k).re)) =
      (d0.β / d0.m) • ((fun _ => (1 : ℝ)) - fun k => (freePhat l γ z k).re) := by
    funext k; simp
  rw [hsplit, tsRow_circ_smul, tsRow_circ_sub, tsRow_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, tsRow_circ_Phat, RespData.Lap, Matrix.sub_apply,
    of_apply, smul_eq_mul]
  have hT : d0.T0 a b = γ ^ 2 * Y ^ 3 * (γ * ‖freeKernel l z a b‖ ^ 2) := by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
  have hmass : ∀ x, d0.mass x = γ ^ 2 * Y ^ 3 := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  rw [hT, hcm]
  by_cases h : a = b
  · subst h; simp [hmass]; ring
  · simp [h]

private theorem tsRow_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem tsRow_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases tsRow_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem tsRow_freqNorm_ge (k : Site l) (hk : k ≠ 0) : 2 * Real.pi / l ≤ freqNorm l k := by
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
    exact hk (Prod.ext (tsRow_cd_zero _ h1) (tsRow_cd_zero _ h2))
  have hs : 1 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hq
  have := Real.pi_pos
  calc 2 * Real.pi / l = 2 * Real.pi / l * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- The form of `𝓛₀` of the free data on the transition window: with the gap `a₀ ≥ cY⁻¹min(1, v²)`
of (19.3) [ts:freq] and `v ≥ 1/L` off zero, `𝓛₀ ≽ L^{−4}Π₀`. -/
private theorem tsRow_freeLap {𝔪 E c C : ℝ} {m : ℂ} (h𝔪 : 1 ≤ 𝔪) (hc : 0 < c) (hcY : c ≤ m.im)
    (hY𝔪 : m.im ≤ 𝔪) (hc3 : 1 ≤ c ^ 3 * 𝔪) (hl : 𝔪 ^ 7 ≤ (l : ℝ)) (hm : FreeRoot l E (1 / 𝔪) m)
    (hO : TsGapOrig l 𝔪 E m c C) (f : Site l → ℝ) :
    (((l : ℝ) ^ 2) ^ 2)⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) ≤
      f ⬝ᵥ ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap *ᵥ f) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc.trans_le hcY
  have hl1 : (1 : ℝ) ≤ l := (one_le_pow₀ h𝔪).trans hl
  have hl0 : (0 : ℝ) < l := by linarith
  obtain ⟨-, hc₀, -, hLap⟩ := tsRow_free E (1 / 𝔪) (one_div_pos.2 h𝔪0) m hm
  have hLap' : (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap = _ := hLap
  rw [hLap', hc₀, tsRow_offConst]
  have e : (((l : ℝ) ^ 2) ^ 2)⁻¹ * (f ⬝ᵥ (inverse_circ (fun k : Site l => if k = 0 then 0 else 1) *ᵥ
      f)) = f ⬝ᵥ (inverse_circ ((((l : ℝ) ^ 2) ^ 2)⁻¹ •
        fun k : Site l => if k = 0 then (0 : ℝ) else 1) *ᵥ f) := by
    rw [tsRow_circ_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e]
  refine tsRow_quad_mono _ _ (fun k => ?_) f
  obtain ⟨-, h2, -⟩ := hO.1 k
  simp only [freeZ] at h2
  set a₀ : ℝ := 1 - (freePhat l (1 / 𝔪) ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re with ha₀
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
  rw [hzim] at h2
  have hv0 : 0 ≤ freqNorm l k / (1 / 𝔪 * m.im) := by
    refine div_nonneg ?_ (by positivity)
    simp only [freqNorm]
    positivity
  have ha0 : 0 ≤ a₀ := le_trans (by positivity) h2
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with hk
  · rw [mul_zero]
    positivity
  · rw [mul_one]
    have hv1 : 1 / (l : ℝ) ≤ freqNorm l k / (1 / 𝔪 * m.im) := by
      have h3 := tsRow_freqNorm_ge k hk
      have h4 : 1 / (l : ℝ) ≤ freqNorm l k := by
        refine le_trans (div_le_div_of_nonneg_right ?_ hl0.le) h3
        linarith [Real.pi_gt_three]
      have h5 : 1 / 𝔪 * m.im ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one h𝔪0]
        exact hY𝔪
      refine h4.trans ?_
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (le_trans (by positivity) h4) h5
    have hv2 : 1 / (l : ℝ) ^ 2 ≤ min 1 ((freqNorm l k / (1 / 𝔪 * m.im)) ^ 2) := by
      refine le_min ?_ ?_
      · rw [div_le_one (by positivity)]
        exact one_le_pow₀ hl1
      · have := pow_le_pow_left₀ (by positivity) hv1 2
        rwa [div_pow, one_pow] at this
    have h6 : c * (1 / (l : ℝ) ^ 2) / m.im ≤ a₀ := le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv2 hc.le) hY0.le) h2
    have h7 : (1 / 𝔪) ^ 2 * m.im ^ 3 * (c * (1 / (l : ℝ) ^ 2) / m.im) ≤
        (1 / 𝔪) ^ 2 * m.im ^ 3 * a₀ := mul_le_mul_of_nonneg_left h6 (by positivity)
    refine le_trans ?_ h7
    have e2 : (1 / 𝔪) ^ 2 * m.im ^ 3 * (c * (1 / (l : ℝ) ^ 2) / m.im) =
        c * m.im ^ 2 / (𝔪 ^ 2 * (l : ℝ) ^ 2) := by field_simp
    rw [e2, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h8 : c ^ 3 ≤ c * m.im ^ 2 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hcY 2) hc.le
      calc c ^ 3 = c * c ^ 2 := by ring
        _ ≤ _ := this
    have h9 : 𝔪 ^ 3 ≤ (l : ℝ) ^ 2 := by
      calc 𝔪 ^ 3 ≤ 𝔪 ^ 7 := pow_le_pow_right₀ h𝔪 (by norm_num)
        _ ≤ l := hl
        _ ≤ (l : ℝ) ^ 2 := le_self_pow₀ hl1 (by norm_num)
    have h10 : 𝔪 ^ 2 ≤ (l : ℝ) ^ 2 * (c * m.im ^ 2) := by
      calc 𝔪 ^ 2 = 𝔪 ^ 2 * 1 := (mul_one _).symm
        _ ≤ 𝔪 ^ 2 * (c ^ 3 * 𝔪) := mul_le_mul_of_nonneg_left hc3 (by positivity)
        _ = 𝔪 ^ 3 * c ^ 3 := by ring
        _ ≤ (l : ℝ) ^ 2 * (c * m.im ^ 2) := mul_le_mul h9 h8 (by positivity) (by positivity)
    calc 𝔪 ^ 2 * (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 * (c * m.im ^ 2) * (l : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = _ := by ring

/-- A symmetric matrix with entries at most `K` is `≼ KN·1`, `N` the number of sites. -/
private theorem tsRow_form_entry {M : Matrix (Site l) (Site l) ℝ} {K : ℝ}
    (hK : ∀ a b, |M a b| ≤ K) :
    LoewnerLe M ((K * (l : ℝ) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)) := by
  intro f
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
  have h1 : f ⬝ᵥ (M *ᵥ f) ≤ K * (∑ a, |f a|) ^ 2 := by
    calc f ⬝ᵥ (M *ᵥ f) = ∑ a, ∑ b, f a * (M a b * f b) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ a, ∑ b, |f a| * (K * |f b|) := Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK a b) (abs_nonneg _))
              (abs_nonneg _)
      _ = _ := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : (∑ a, |f a|) ^ 2 ≤ (l : ℝ) ^ 2 * ∑ a, f a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |f a|)
    simp only [sq_abs, Finset.card_univ, tsEvent_card] at this
    exact this
  have e : f ⬝ᵥ (((K * (l : ℝ) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)) *ᵥ f) =
      K * ((l : ℝ) ^ 2 * ∑ a, f a ^ 2) := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    simp only [dotProduct, sq]
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0)

/-- The polynomial gap of the reference form (13.1) [cl:reference] on the transition window:
`(7/8)𝓛̄_s ≽ V^{−4}Π₀`, `V = L²`, for `e^s ≤ 2𝔪`. -/
private theorem tsRow_refGap {𝔪 E c C : ℝ} {m : ℂ} (h𝔪 : 2 ≤ 𝔪) (hc : 0 < c) (hcY : c ≤ m.im)
    (hY𝔪 : m.im ≤ 𝔪) (hc3 : 1 ≤ c ^ 3 * 𝔪) (hl : 𝔪 ^ 7 ≤ (l : ℝ)) (hm : FreeRoot l E (1 / 𝔪) m)
    (hO : TsGapOrig l 𝔪 E m c C) (hA : TsGapAux l 𝔪 E m c) {s : ℝ} (hs : 0 ≤ s)
    (hs𝔪 : Real.exp s ≤ 2 * 𝔪) (f : Site l → ℝ) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    (((l : ℝ) ^ 2) ^ 4)⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) ≤
      7 / 8 * (f ⬝ᵥ (refL d0.Lap (d0.β / d0.m) s *ᵥ f)) := by
  intro d0
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc.trans_le hcY
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hlV : 𝔪 ^ 7 ≤ V := by
    have hl1 : (1 : ℝ) ≤ l := (one_le_pow₀ h𝔪1).trans hl
    exact hl.trans (le_self_pow₀ hl1 (by norm_num))
  have hV128 : 128 ≤ V := by
    have := pow_le_pow_left₀ (by norm_num) h𝔪 7
    norm_num at this
    linarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  obtain ⟨cg, Cg, hcg, hgap⟩ := tsEvent_freeGap hc h𝔪1 hY0 hO hA
  obtain ⟨-, hc₀, -, hLap⟩ := tsRow_free E (1 / 𝔪) (one_div_pos.2 h𝔪0) m hm
  have hc₀' : d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 := hc₀
  have hLap' : d0.Lap = _ := hLap
  have hLT : d0.Lapᵀ = d0.Lap := by rw [hLap']; exact tsRow_circ_transpose _
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  obtain ⟨-, hK⟩ := be_gap_inv hV2 hLT (tsRow_freeLap h𝔪1 hc hcY hY𝔪 hc3 hl hm hO)
  have hU : LoewnerLe (refU d0.Lap (d0.β / d0.m) 0)
      ((2 * V ^ 2 * V) • (1 : Matrix (Site l) (Site l) ℝ)) := by
    refine tsRow_form_entry fun a b => ?_
    simp only [refU, Real.exp_zero, sub_self, mul_zero, zero_smul, add_zero, offConstInv,
      Matrix.sub_apply]
    have h1 : |(constProj : Matrix (Site l) (Site l) ℝ) a b| ≤ 1 := by
      simp only [constProj, of_apply, tsEvent_card]
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ hV1
    have h2 := abs_sub ((d0.Lap + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b)
      ((constProj : Matrix (Site l) (Site l) ℝ) a b)
    linarith [hK a b]
  have hG := refL_gap 𝔪 E m cg Cg (2 * V ^ 2 * V) s h𝔪0 hY0 hcg hm hgap (by positivity) hs hU f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hG
  change (2 * V ^ 2 * V + (d0.β / d0.m)⁻¹ * (Real.exp s - 1))⁻¹ * _ ≤ _ at hG
  have hq := tsEvent_off_nonneg f
  set q := f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)
  set W := 2 * V ^ 2 * V + (d0.β / d0.m)⁻¹ * (Real.exp s - 1) with hW
  have he : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hci : (d0.β / d0.m)⁻¹ ≤ 𝔪 ^ 3 := by
    rw [hc₀', inv_le_comm₀ (by positivity) (by positivity)]
    have h1 : c ^ 3 ≤ m.im ^ 3 := pow_le_pow_left₀ hc.le hcY 3
    calc (𝔪 ^ 3)⁻¹ ≤ (𝔪 ^ 3)⁻¹ * (c ^ 3 * 𝔪) := le_mul_of_one_le_right (by positivity) hc3
      _ = (1 / 𝔪) ^ 2 * c ^ 3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hci0 : 0 ≤ (d0.β / d0.m)⁻¹ := by rw [hc₀']; positivity
  have hW1 : (d0.β / d0.m)⁻¹ * (Real.exp s - 1) ≤ 2 * V := by
    calc (d0.β / d0.m)⁻¹ * (Real.exp s - 1) ≤ 𝔪 ^ 3 * (2 * 𝔪) :=
          mul_le_mul hci (by linarith) he (by positivity)
      _ = 2 * 𝔪 ^ 4 := by ring
      _ ≤ 2 * 𝔪 ^ 7 := by linarith [pow_le_pow_right₀ h𝔪1 (show 4 ≤ 7 by norm_num)]
      _ ≤ 2 * V := by linarith
  have hW0 : 0 < W := by
    have : 0 ≤ (d0.β / d0.m)⁻¹ * (Real.exp s - 1) := mul_nonneg hci0 he
    positivity
  have hWV : 8 / 7 * W ≤ V ^ 4 := by
    have h1 : V ≤ V ^ 3 := le_self_pow₀ hV1 (by norm_num)
    have h2 : 128 * V ^ 3 ≤ V ^ 4 := by
      calc 128 * V ^ 3 ≤ V * V ^ 3 := mul_le_mul_of_nonneg_right hV128 (by positivity)
        _ = V ^ 4 := by ring
    have h3 : 2 * V ^ 2 * V = 2 * V ^ 3 := by ring
    rw [hW, h3]
    have h4 : 0 ≤ V ^ 3 := by positivity
    linarith
  have h5 : (V ^ 4)⁻¹ * q ≤ (8 / 7 * W)⁻¹ * q :=
    mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hWV) hq
  have e : (8 / 7 * W)⁻¹ * q = 7 / 8 * (W⁻¹ * q) := by
    rw [mul_inv]
    ring
  rw [e] at h5
  linarith

/-! ### Caps of the clean observables along a step (§19.3) -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem tsRow_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `c` multiplies the cap by `c`. -/
private theorem tsRow_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T c : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    branchStep_cap U (fun q => L (f q)) (c * T) := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨mul_nonneg hc hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) hc

/-- The cap of a sum. -/
private theorem tsRow_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem tsRow_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := tsRow_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem tsRow_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv (𝕜 := ℝ) i t
  rw [show (fun t : ℝ => t⁻¹) = Inv.inv from rfl, h]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
    rw [e]
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  have hz0 : 0 ≤ t ^ (-1 - i : ℤ) := (zpow_pos ht0 _).le
  calc (i.factorial : ℝ) * t ^ (-1 - i : ℤ) ≤ 6 * δ⁻¹ ^ 4 :=
        mul_le_mul hf hz hz0 (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem tsRow_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  have hδi : 1 ≤ δ⁻¹ := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have hK0 : 0 ≤ 36 * T ^ 3 * δ⁻¹ ^ 4 := by positivity
  refine ⟨hK0, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => tsRow_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

/-- A continuous real-linear map with `‖Lv‖ ≤ ‖v‖` has operator norm at most `1`. -/
private theorem tsRow_clm_le_one {F'' G'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [NormedAddCommGroup G''] [NormedSpace ℝ G''] (L : F'' →L[ℝ] G'')
    (h : ∀ v, ‖L v‖ ≤ ‖v‖) : ‖L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact h v

end Caps

section Obs

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The imaginary part of the field is capped by `T`. -/
private theorem tsRow_cap_im (h : BaseExpand_Prim H0 E γ ν U V T) (x : Site l) :
    branchStep_cap U (fun q => (ν q x).im) T := by
  have := tsRow_cap_clm h.isOpen (h.cap_nu x) Complex.imCLM zero_le_one
    (tsRow_clm_le_one _ fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z)
  rw [one_mul] at this
  exact this

/-- `β` as a complex function of the state is capped by `T`. -/
private theorem tsRow_cap_betaC (h : BaseExpand_Prim H0 E γ ν U V T) :
    branchStep_cap U (fun q => ((remVar γ q.2 : ℝ) : ℂ)) T := by
  have := tsRow_cap_clm h.isOpen h.cap_beta Complex.ofRealCLM zero_le_one
    (tsRow_clm_le_one _ fun z => by rw [Complex.ofRealCLM_apply, Complex.norm_real])
  rw [one_mul] at this
  exact this

/-- The reciprocal of `y_x = Im ν_x` is capped by `576T⁵`. -/
private theorem tsRow_cap_rec (h : BaseExpand_Prim H0 E γ ν U V T) (x : Site l) :
    branchStep_cap U (fun q => ((ν q x).im)⁻¹) (576 * T ^ 5) := by
  have hV1 := h.one_le
  have hδ : 0 < (2 * V)⁻¹ := by positivity
  have hδ1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have := tsRow_cap_inv h.isOpen (tsRow_cap_im h x) h.one_le_T hδ hδ1
    (fun q hq => (h.field q hq x).2)
  refine be_cap_mono this ?_
  rw [inv_inv]
  have h4 : (2 * V) ^ 4 ≤ 16 * T ^ 2 := by
    have e : (2 * V) ^ 4 = 16 * (V ^ 2) ^ 2 := by ring
    have : (V ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h.sq_le 2
    rw [e]
    linarith
  calc 36 * T ^ 3 * (2 * V) ^ 4 ≤ 36 * T ^ 3 * (16 * T ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by have := h.one_le_T; positivity)
    _ = 576 * T ^ 5 := by ring

/-- `𝒬` of the base data is `baseExpand_Q`. -/
private theorem tsRow_Qd_eq {Y : ℝ} (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) :
    (baseData H0 E γ Y q (ν q)).Qd = baseExpand_Q H0 E γ ν q := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  ext a b
  simp only [RespData.Qd, RespData.y, baseData, baseExpand_Q, baseBranch_G, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.div_ofReal_im]
  rw [div_div_div_cancel_right₀ hY.ne', div_eq_mul_inv]
  push_cast
  field_simp

/-- The entries of `𝒬` have caps `2359296T⁹`. -/
private theorem tsRow_cap_Qd (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => baseExpand_Q H0 E γ ν q a b) (2359296 * T ^ 9) := by
  have hy := be_cap_mul h.isOpen (tsRow_cap_im h b) (tsRow_cap_rec h a)
  have hyc := tsRow_cap_clm h.isOpen hy Complex.ofRealCLM zero_le_one
    (tsRow_clm_le_one _ fun z => by rw [Complex.ofRealCLM_apply, Complex.norm_real])
  rw [one_mul] at hyc
  have hc := be_cap_mul h.isOpen
    (be_cap_mul h.isOpen (tsRow_cap_betaC h) (be_cap_mul h.isOpen (h.cap_G a b) (h.cap_G a b))) hyc
  exact be_cap_mono hc (le_of_eq (by ring))

/-- The `j`-th power of `𝒬` applied to the constant vector: entries have caps `(8NK)^j`. -/
private theorem tsRow_cap_Qpow (h : BaseExpand_Prim H0 E γ ν U V T) {K : ℝ}
    (hK : ∀ a b, branchStep_cap U (fun q => baseExpand_Q H0 E γ ν q a b) K) (j : ℕ) (x : Site l) :
    branchStep_cap U (fun q => ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) x)
      ((8 * (Fintype.card (Site l) : ℝ) * K) ^ j) := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    exact be_cap_const (by simp)
  | succ j ih =>
    have e : ∀ q, ((baseExpand_Q H0 E γ ν q) ^ (j + 1) *ᵥ (fun _ => (1 : ℂ))) x =
        ∑ b, baseExpand_Q H0 E γ ν q x b *
          ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) b := by
      intro q
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    have hs := tsRow_cap_sum h.isOpen Finset.univ (f := fun b q =>
        baseExpand_Q H0 E γ ν q x b * ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) b)
      (T := 8 * K * (8 * (Fintype.card (Site l) : ℝ) * K) ^ j)
      (fun b _ => be_cap_mul h.isOpen (hK x b) (ih b))
    refine tsRow_cap_congr h.isOpen (be_cap_mono hs (le_of_eq ?_)) fun q _ => (e q).symm
    rw [Finset.card_univ, pow_succ]
    ring

end Obs

/-! ### The size frame of the transition window (19.1) [ts:range] -/

private theorem tsRow_height (𝔪 E : ℝ) (h𝔪 : 1 ≤ 𝔪) : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have h1 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hpos, mul_add, mul_one_div, div_self h𝔪0.ne']
    linarith [mul_nonneg h𝔪0.le (abs_nonneg E)]
  unfold heightFn
  linarith [max_le (Real.log_nonneg h𝔪) h1]

/-- The scale conditions of the transition window for large `𝔪`: `c ≤ Y ≤ 𝔪` and polynomial bounds
of the field constants. -/
private theorem tsRow_scale (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ 𝔪₁ : ℝ, 2 ≤ 𝔪₁ ∧ 4000 / min 1 c ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (𝔪' E : ℝ) (m : ℂ), 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → TsRoot 𝔪' E m c C →
    1 ≤ 𝔪' ∧ c ≤ m.im ∧ m.im ≤ 𝔪 ∧ (C + 1 / 8) * m.im + 8 / (7 * c) ≤ 𝔪 ^ 2 ∧
      2 ≤ c ^ 3 * 𝔪 ∧ 1 ≤ c * 𝔪 := by
  refine ⟨max (max (max 2 (9 * C ^ 2)) (C + 1 / 8 + 8 / (7 * c)))
    (max (max (2 / c ^ 3) (1 / c)) (4000 / min 1 c)), ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  intro 𝔪 h𝔪 𝔪' E m h13 hle hR
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h2, h9⟩, hK⟩, ⟨h3, h1c⟩, -⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'1 : 1 ≤ 𝔪' := le_trans (Real.one_le_rpow h𝔪1 (by norm_num)) h13
  have h𝔪'0 : 0 < 𝔪' := by linarith
  obtain ⟨-, hlo, hhi, -, -⟩ := hR
  have hH1 := Defs_one_le_heightFn 𝔪' E
  have hcY : c ≤ m.im := le_trans (le_mul_of_one_le_right hc.le hH1) hlo
  have hH2 : heightFn 𝔪' E ≤ 1 + 2 * Real.sqrt 𝔪 := by
    have hlog : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
      have h := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at h
      linarith
    linarith [tsRow_height 𝔪' E h𝔪'1, Real.log_le_log h𝔪'0 hle]
  have hsq1 : 1 ≤ Real.sqrt 𝔪 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h𝔪1
  have h3C : 3 * C ≤ Real.sqrt 𝔪 := by
    rw [show 3 * C = Real.sqrt ((3 * C) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hY𝔪 : m.im ≤ 𝔪 := by
    refine hhi.trans ((mul_le_mul_of_nonneg_left hH2 hC.le).trans ?_)
    have e : Real.sqrt 𝔪 * Real.sqrt 𝔪 = 𝔪 := Real.mul_self_sqrt h𝔪0.le
    have h4 : C * (1 + 2 * Real.sqrt 𝔪) ≤ 3 * C * Real.sqrt 𝔪 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq1 hC.le]
    have h5 := mul_le_mul_of_nonneg_right h3C (Real.sqrt_nonneg 𝔪)
    linarith
  have hc3 : 0 < c ^ 3 := by positivity
  refine ⟨h𝔪'1, hcY, hY𝔪, ?_, ?_, ?_⟩
  · have h87 : 0 ≤ 8 / (7 * c) := by positivity
    calc (C + 1 / 8) * m.im + 8 / (7 * c) ≤ (C + 1 / 8) * 𝔪 + 8 / (7 * c) * 𝔪 :=
          add_le_add (mul_le_mul_of_nonneg_left hY𝔪 (by linarith)) (le_mul_of_one_le_right h87 h𝔪1)
      _ = (C + 1 / 8 + 8 / (7 * c)) * 𝔪 := by ring
      _ ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right hK h𝔪0.le
      _ = 𝔪 ^ 2 := (sq 𝔪).symm
  · rw [div_le_iff₀ hc3] at h3; linarith
  · rw [div_le_iff₀ hc] at h1c; linarith

/-- At a node with `‖ν/Y − m/Y‖_∞ ≤ 1/8`: `7/8 ≤ y ≤ 9/8` and the field cap. -/
private theorem tsRow_nfield {E γ c C : ℝ} {m : ℂ} (hc : 0 < c) (hcY : c ≤ m.im)
    (hm : ‖m‖ ≤ C * m.im) {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hsup : supNorm (fun x => (clData E γ m.im p ν₀).ν x - m / (m.im : ℂ)) ≤ 1 / 8) :
    (∀ x, 7 / 8 ≤ (clData E γ m.im p ν₀).y x ∧ (clData E γ m.im p ν₀).y x ≤ 9 / 8) ∧
      ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ (C + 1 / 8) * m.im + 8 / (7 * c) := by
  set Y := m.im with hYdef
  have hY0 : 0 < Y := lt_of_lt_of_le hc hcY
  have hpt : ∀ x, ‖ν₀ x / (Y : ℂ) - m / (Y : ℂ)‖ ≤ 1 / 8 := fun x =>
    le_trans (le_ciSup (f := fun x => ‖(clData E γ Y p ν₀).ν x - m / (Y : ℂ)‖)
      (Set.finite_range _).bddAbove x) hsup
  have hdy : ∀ x, (clData E γ Y p ν₀).y x = (ν₀ x).im / Y := fun x => by
    simp only [RespData.y, clData, Complex.div_ofReal_im]
  have hy : ∀ x, 7 / 8 ≤ (clData E γ Y p ν₀).y x ∧ (clData E γ Y p ν₀).y x ≤ 9 / 8 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans (hpt x)
    have e : (ν₀ x / (Y : ℂ) - m / (Y : ℂ)).im = (clData E γ Y p ν₀).y x - 1 := by
      rw [hdy, Complex.sub_im, Complex.div_ofReal_im, Complex.div_ofReal_im, ← hYdef,
        div_self hY0.ne']
    rw [e, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨hy, fun x => ?_⟩
  have hn : ‖ν₀ x‖ ≤ ‖m‖ + Y / 8 := by
    have h1 : ‖ν₀ x - m‖ ≤ Y / 8 := by
      have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0.ne'
      have e : ν₀ x - m = (Y : ℂ) * (ν₀ x / (Y : ℂ) - m / (Y : ℂ)) := by field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
      nlinarith [hpt x]
    calc ‖ν₀ x‖ = ‖m + (ν₀ x - m)‖ := by ring_nf
      _ ≤ ‖m‖ + ‖ν₀ x - m‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have him : 7 * c / 8 ≤ (ν₀ x).im := by
    have := (hy x).1
    rw [hdy, le_div_iff₀ hY0] at this
    linarith
  have hinv : 1 / (ν₀ x).im ≤ 8 / (7 * c) := by
    have h := one_div_le_one_div_of_le (by positivity) him
    rwa [one_div_div] at h
  linarith

/-- The frame of the original variance `𝔪' = 𝔪` for large `𝔪`: the node frame of §19.2, the scale
conditions and `s₀ ≤ log 𝔪`. -/
private theorem tsRow_frame (κ c C : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C) :
    ∃ 𝔪₁ : ℝ, 4000 / min 1 c ≤ 𝔪₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    ∀ (L : ℕ) [NeZero L] (E : ℝ), TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    TsFree L 𝔪 𝔟 E m c C →
    2 ≤ 𝔪 ∧ TsNodeFrame L 𝔪 𝔪 E m c C ∧ c ≤ m.im ∧ m.im ≤ 𝔪 ∧ 1 ≤ c ^ 3 * 𝔪 ∧ ‖m‖ ≤ C * m.im ∧
      (C + 1 / 8) * m.im + 8 / (7 * c) ≤ 𝔪 ^ 2 ∧ dExp * Real.log 𝔟 ≤ Real.log 𝔪 := by
  obtain ⟨𝔪₁, h2, h4, h⟩ := tsRow_scale c C hc hC
  refine ⟨𝔪₁, h4, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 L _ E hE m hm hF => ?_⟩
  have h𝔪2 : 2 ≤ 𝔪 := h2.trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  obtain ⟨hR, hA, -⟩ := hF.2 𝔪 h13 le_rfl m hm
  obtain ⟨-, hcY, hY𝔪, hn, hc3, -⟩ := h 𝔪 h𝔪 𝔪 E m h13 le_rfl hR
  refine ⟨h𝔪2, ⟨h13, le_rfl, by linarith [hE.2], hm, hR, hA⟩, hcY, hY𝔪, by linarith, hR.2.2.2.1,
    hn, ?_⟩
  have h1 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    calc Real.log 𝔟 ≤ Real.log (𝔪 * 𝔪) :=
          Real.log_le_log h𝔟 (h𝔟𝔪.trans (mul_le_mul_of_nonneg_right h𝔪2 h𝔪0.le))
      _ = 2 * Real.log 𝔪 := by rw [Real.log_mul h𝔪0.ne' h𝔪0.ne']; ring
  have h3 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  calc dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log 𝔪) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num [dExp])
    _ ≤ Real.log 𝔪 := by norm_num [dExp]; linarith

omit [NeZero l] in
/-- The analytic matrix is invariant under the scaling `(G, β) ↦ (Y⁻¹G, Y²β)`. -/
private theorem tsRow_analyticQ_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ)
    (β : ℝ) : analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The inverse bound (4.10) in the units of the hopping base from the bound of `(1 − Q)⁻¹` at the
data of §13. -/
private theorem tsRow_invBound {E γ Y C₀ : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (hdet : IsUnit (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β).det)
    (hinv : OpNormLe (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β)⁻¹ C₀) :
    Warm.InvBound (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p) C₀ := by
  refine (invBound_iff_opNormLe _ C₀ ?_ ?_).mpr ?_
  · simp only [RespData.h, branchData', remVar]
    positivity
  · intro a
    exact hroot.2.2 a
  · have e : analyticQ (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p).G
        (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p).β =
        analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β := by
      change _ = analyticQ (((Y⁻¹ : ℝ) : ℂ) • _) (Y ^ 2 * remVar γ p.2)
      rw [tsRow_analyticQ_scale hY.ne']
      rfl
    rw [e]
    exact ⟨hdet, hinv⟩

/-- The caps of the clean observables along a base branch: every entry of `Q`, `𝒫^♮` and
`diag(𝒬^j1)`, `1 ≤ j < j_max`, has caps `(18874368NT⁹)^{j_max+1}`. -/
private theorem tsRow_obsCap {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (h : BaseExpand_Prim (hopping l) E γ ν U V T) {Y : ℝ}
    (hY : 0 < Y) (jmax : ℕ) :
    ∀ X ∈ tsCleanObs (l := l) jmax, ∀ a b : Site l,
      branchStep_cap U (fun q => X (baseData (hopping l) E γ Y q (ν q)) a b)
        ((18874368 * (l : ℝ) ^ 2 * T ^ 9) ^ (jmax + 1)) := by
  intro X hX a b
  have hT := h.one_le_T
  have hN : (1 : ℝ) ≤ (l : ℝ) ^ 2 := tsEvent_V1
  set K : ℝ := 18874368 * (l : ℝ) ^ 2 * T ^ 9 with hK
  have hT3 : T ^ 3 ≤ T ^ 9 := pow_le_pow_right₀ hT (by norm_num)
  have hT30 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have hK3 : 128 * T ^ 3 ≤ K := by
    have h1 : 18874368 * T ^ 9 ≤ 18874368 * (l : ℝ) ^ 2 * T ^ 9 := by
      have := mul_le_mul_of_nonneg_right hN (show 0 ≤ 18874368 * T ^ 9 by positivity)
      linarith
    linarith
  have hK1 : 1 ≤ K := by linarith
  have hKp : K ≤ K ^ (jmax + 1) := le_self_pow₀ hK1 (by omega)
  simp only [tsCleanObs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hX
  rcases hX with (rfl | rfl) | ⟨i, hi, rfl⟩
  · exact be_cap_mono (be_obs_Q h hY a b) (by linarith)
  · exact be_cap_mono (be_obs_pNat h hY a b) (by linarith)
  · by_cases hab : a = b
    · subst hab
      have h1 := tsRow_cap_Qpow h (tsRow_cap_Qd h) (i + 1) a
      have e : 8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9) = K := by
        rw [tsEvent_card, hK]
        ring
      rw [e] at h1
      refine tsRow_cap_congr h.isOpen (be_cap_mono h1 (pow_le_pow_right₀ hK1 (by omega)))
        fun q _ => ?_
      simp only [diagonal_apply_eq, tsRow_Qd_eq hY]
    · refine tsRow_cap_congr h.isOpen (be_cap_const (c := (0 : ℂ))
        (T := K ^ (jmax + 1)) (by rw [norm_zero]; positivity)) fun q _ => ?_
      simp only [diagonal_apply_ne _ hab]

/-- The derivative caps of the clean observables at a node of the transition window (§19.3): where
the node conditions of the original variance hold, the entries of `Q`, `𝒫^♮` and `diag(𝒬^j1)`,
`1 ≤ j < j_max`, along the continuation step are `C³` on a step ball whose radius does not depend
on the node, with second derivative at most `CV^A` at the node, `V = L²`. -/
private theorem tsRow_nodeCaps (κ c C CL aρ : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C)
    (hCL : 7 ≤ CL) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∃ r : ℝ, 0 < r ∧ ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    comparisonNode_margin E 𝔪 c m p ν₀ → ∀ X ∈ tsCleanObs (l := L) jmax, ∀ a b : Site L,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im (((L : ℝ) ^ 2) ^ (-aρ)) X ν₀ q a b)
        {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      ‖iteratedFDeriv ℝ 2 (fun q => comparisonNode_fn E (1 / 𝔪) m.im (((L : ℝ) ^ 2) ^ (-aρ)) X ν₀
        q a b) p‖ ≤ C₁ * ((L : ℝ) ^ 2) ^ A₁ := by
  set Ca : ℝ := 4 / min 1 c with hCa
  have hmc : 0 < min 1 c := lt_min one_pos hc
  have hCa4 : 4 ≤ Ca := by
    rw [hCa, le_div_iff₀ hmc]
    linarith [min_le_left 1 c]
  have hCa1 : 1 ≤ Ca := by linarith
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch Ca hCa1
  obtain ⟨𝔪f, h𝔪f, hfr⟩ := tsRow_frame κ c C hκ hc hC
  obtain ⟨𝔪b, -, hnb⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  refine ⟨(18874368 * (Cd + 16) ^ 9) ^ (jmax + 1), (1 + (A + 2) * 9) * (jmax + 1 : ℕ),
    max 𝔪f 𝔪b, one_le_pow₀ ?_, by positivity, ?_⟩
  · have : 1 ≤ (Cd + 16) ^ 9 := one_le_pow₀ (by linarith)
    linarith
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 L _ hLe hl hlC E hE m hm hF
  obtain ⟨h𝔪2, hframe, hcY, hY𝔪, -, hmn, hfield, -⟩ :=
    hfr 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟𝔪 L E hE m hm hF
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hY0 : 0 < m.im := hc.trans_le hcY
  set V : ℝ := (L : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := tsEvent_V1
  have hV0 : 0 < V := by linarith
  have h2V : 𝔪 ^ 2 ≤ V := by
    have h1 : 𝔪 ≤ (L : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl
    exact pow_le_pow_left₀ h𝔪0.le h1 2
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans h2V
  set ρ : ℝ := V ^ (-aρ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  have hρ1 : ρ ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) := by
    have h1 : 1000 * Ca ≤ V := by
      have : 1000 * Ca = 4000 / min 1 c := by rw [hCa]; ring
      rw [this]
      exact h𝔪f.trans ((le_max_left _ _).trans (h𝔪.trans h𝔪V))
    have h2 : ρ ≤ V ^ (-1 + -18 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    rw [Real.rpow_add hV0, Real.rpow_neg_one] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _))
    rw [one_div]
    exact inv_anti₀ (by positivity) h1
  have hρV : ρ ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hr0 : 0 < 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ := by
    have := Real.rpow_pos_of_pos hV0 (-18)
    positivity
  refine ⟨1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ, hr0, fun p ν₀ hp0 hpT hmarg X hX a b => ?_⟩
  obtain ⟨⟨-, -, -, -, -, hinvB, -⟩, hνp, -, -, -⟩ := hnb 𝔪 ((le_max_right _ _).trans h𝔪) 𝔪 L hLe
    hl hlC E m hframe p ν₀ hp0 hpT (tsEvent_margin_ts hmarg)
  have hroot : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ := hmarg.1
  have hνp' : (contStep E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ := hνp
  simp only [branchCl] at hinvB
  rw [hνp'] at hinvB
  obtain ⟨hdet, hinv⟩ := (invBound_iff_opNormLe _ _ (by
      change 0 < (m.im ^ 2 * remVar (1 / 𝔪) p.2) / (1 / (1 / 𝔪 * m.im))
      rw [remVar]; positivity) (fun x => by
      change 0 < (ν₀ x / (m.im : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos (hroot.2.2 x) hY0)).mp hinvB
  have hβV : (remVar (1 / 𝔪) p.2)⁻¹ ≤ V := by
    refine le_trans ?_ h2V
    rw [remVar, mul_inv, Real.exp_neg, inv_inv, one_div, inv_inv, sq]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hpT).trans_eq (Real.exp_log h𝔪0)) h𝔪0.le
  have hcap : FieldCap (branchData' (hopping L) (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V :=
    fun x => ((tsRow_nfield hc hcY hmn hmarg.2.1).2 x).trans (hfield.trans h2V)
  have hRS : RealSym (hopping L) := Anderson2D.Probe.realSym_hopping
  obtain ⟨hB, hpU, -, hstepU, -, hderU⟩ := hbr L (hopping L) E (1 / 𝔪) V ρ p ν₀ hRS hγ le_rfl hβV
    hroot (tsRow_invBound hγ hY0 hroot hdet hinv) hcap hρ0 hρ1
  set U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ} with hU
  have hsmall : 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
    have h1 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    have h2 : ρ ≤ 1 := hρV.trans (inv_le_one_of_one_le₀ hV1)
    have h3 : 1 / (1000 * Ca) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 * 1 * 1 := by
          have := Real.rpow_nonneg hV0.le (-18 : ℝ)
          gcongr
      _ = 1 / 2 := by norm_num
  obtain ⟨hP, -⟩ := be_prim hRS hγ le_rfl hβV hroot hcap hρV hCd hA hB
    (fun q hq => by
      have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < _ := hq
      linarith [norm_nonneg (q.1 - p.1)])
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  obtain ⟨-, h1, h2⟩ := tsRow_obsCap hP hY0 jmax X hX a b
  refine ⟨h1, (h2 p hpU 2 (by norm_num)).trans (le_of_eq ?_)⟩
  rw [Real.rpow_mul hV0.le, Real.rpow_natCast, ← mul_pow]
  congr 1
  have e : ((Cd + 16) * V ^ (A + 2)) ^ 9 = (Cd + 16) ^ 9 * V ^ ((A + 2) * 9) := by
    rw [mul_pow, Real.rpow_mul hV0.le]
    norm_cast
  rw [e, Real.rpow_add hV0, Real.rpow_one]
  ring

/-! ### The clean observables along the grid (§19.3) -/

/-- A clean observable along the continuation step is a Borel function of the state and the
previous root. -/
private theorem tsRow_fn_meas (E γ Y ρ : ℝ) (jmax : ℕ) :
    ∀ X ∈ tsCleanObs (l := l) jmax, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ X q.2 q.1 := by
  intro X hX
  obtain ⟨hG, hβ, hν, -⟩ := tsEvent_clData_measurable (l := l) E γ Y
  have hd : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => X (clData E γ Y q.1 q.2) := by
    have hGe : ∀ a b, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (clData E γ Y q.1 q.2).G a b := fun a b => hG.eval_matrix
    simp only [tsCleanObs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hX
    rcases hX with (rfl | rfl) | ⟨i, -, rfl⟩
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [analyticQ, of_apply]
      exact (Complex.measurable_ofReal.comp hβ).mul ((hGe a b).pow_const 2)
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [pNat, of_apply]
      exact Complex.measurable_ofReal.comp (hβ.mul ((hGe a b).norm.pow_const 2))
    · have hy : ∀ a, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
          (clData E γ Y q.1 q.2).y a := fun a => by
        simp only [RespData.y]
        exact Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
      have hQd : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
          (clData E γ Y q.1 q.2).Qd := by
        refine Measurable.of_eval_matrix _ fun a b => ?_
        simp only [RespData.Qd, of_apply]
        exact ((Complex.measurable_ofReal.comp hβ).mul ((hGe a b).pow_const 2)).mul
          (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
      have hc : Continuous fun M : Matrix (Site l) (Site l) ℂ =>
          diagonal (M ^ (i + 1) *ᵥ fun _ => (1 : ℂ)) :=
        ((continuous_pow (i + 1)).matrix_mulVec continuous_const).matrix_diagonal
      exact hc.measurable.comp hQd
  exact hd.comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2)

/-- The stopped second-order coefficients of the clean observables at a node are measurable for the
past at the node and at most `CV^A`, `V = L²` (§19.3). -/
private theorem tsRow_proc (κ c C CL aρ : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C)
    (hCL : 7 ≤ CL) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    ∀ X ∈ tsCleanObs (l := L) jmax, ∀ a b : Site L, ∀ j : ℕ,
      Measurable[gridPast j] (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 c
        (((L : ℝ) ^ 2) ^ (-aρ)) m g X j a b) ∧
      ∀ (ω : GridSpace (Site L) n Ωs) (y y' : Site L),
        ‖comparisonStep_quadProc E 𝔪 c (((L : ℝ) ^ 2) ^ (-aρ)) m g X j a b ω y y'‖ ≤
          C₁ * ((L : ℝ) ^ 2) ^ A₁ := by
  obtain ⟨C₁, A₁, 𝔪c, hC₁, hA₁, hcaps⟩ := tsRow_nodeCaps κ c C CL aρ hκ hc hC hCL haρ jmax
  obtain ⟨𝔪s, hmeas⟩ := tsStep_measurable c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪f, -, hfr⟩ := tsRow_frame κ c C hκ hc hC
  refine ⟨C₁, A₁, max 𝔪c (max 𝔪s 𝔪f), hC₁, hA₁, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 L _ hLe hl hlC E hE m hm hF n Ωs _ g hT X hX a b j
  have h𝔪s : 𝔪s ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have hframe := (hfr 𝔪 𝔟 ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)) h𝔟 h𝔟𝔪 L E hE
    m hm hF).2.1
  obtain ⟨r, hr0, hcap⟩ := hcaps 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟𝔪 L hLe hl hlC E hE m hm hF
  set ρ : ℝ := ((L : ℝ) ^ 2) ^ (-aρ) with hρ
  have hnode := fun (ω : GridSpace (Site L) n Ωs) (hω : comparisonStep_good E 𝔪 c ρ m g ω j) =>
    hcap (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
      (tsEvent_time_nonneg g j) ((tsEvent_time_le g j).trans hT) hω.2 X hX a b
  refine ⟨?_, fun ω y y' => ?_⟩
  · let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site L) n Ωs => gridX g (1 / 𝔪) j ω) :=
      tsEvent_gridX_measurable g _ le_rfl
    obtain ⟨-, hν⟩ := rootPath_measurable (l := L) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
    set S := {ω : GridSpace (Site L) n Ωs | comparisonStep_good E 𝔪 c ρ m g ω j} with hSdef
    have hS : MeasurableSet[gridPast j] S :=
      ((hmeas 𝔪 h𝔪s 𝔪 L hLe hl hlC E m hframe n Ωs g hT j).2.2 hF.1).1
    have hfm : ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable[gridPast j] z →
        Measurable[gridPast j] (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
      fun z hz => ((tsRow_fn_meas E (1 / 𝔪) m.im ρ jmax X hX).comp
        ((hz.prodMk measurable_const).prodMk hν)).eval_matrix
    refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => comparisonStep_quadProc E 𝔪 c ρ m g X j a b ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 c ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine tsEvent_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (tsEvent_slice (hnode ω hω).1 hz).differentiableAt (by norm_num))
      fun ω hω => ?_
    exact ((tsEvent_slice (hnode ω hω).1 (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  · by_cases h : comparisonStep_good E 𝔪 c ρ m g ω j
    · have e : comparisonStep_quadProc E 𝔪 c ρ m g X j a b ω y y' =
          iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ X
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
            (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1] := by
        simp only [comparisonStep_quadProc, h, ↓reduceIte, comparisonStep_quad, of_apply]
      rw [e]
      have hpW : (gridX g (1 / 𝔪) j ω, gridTime g j) ∈ {q : (Site L → ℝ) × ℝ |
          ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
            |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < r} := by
        simpa using hr0
      have h1 := hnode ω h
      exact (tsEvent_quad_le (tsEvent_W _ _).1 h1.1 hpW y y').trans h1.2
    · simp only [comparisonStep_quadProc, h, ↓reduceIte, Matrix.zero_apply, norm_zero]
      have := Real.rpow_nonneg (sq_nonneg (L : ℝ)) A₁
      positivity

/-- The chaos rate of the clean tests: `L·V²` sums at tolerance `V^{−4}`, each of bracket at most
`γ²·mesh·V²(CV^A)²`, `γ = 1/𝔪`, fail with total rate at most `𝔪^{−D_S}/2` when
`16LC² ≤ 𝔪²`, `𝔪 ≤ V`, `mesh ≤ V^{−A_g}` and `A_g ≥ 2A + 12 + D_S`. -/
private theorem tsRow_rate_chaos {V 𝔪 DS C A Ag M L : ℝ} (h𝔪 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hL : 0 ≤ L)
    (hLC : 16 * L * C ^ 2 ≤ 𝔪 ^ 2) (hM : M ≤ V ^ (-Ag))
    (hAg : 2 * A + 12 + DS ≤ Ag) (hDS : 0 ≤ DS) :
    L * V ^ 2 * (8 * (1 / 𝔪 * M * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2) ≤
      𝔪 ^ (-DS) / 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  have hpow : V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 * V ^ (-Ag) =
      V ^ (2 * A + 12 - Ag) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
    rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le]
    simp only [← Real.rpow_add hV0]
    congr 1
    push_cast
    ring
  have hfin : V ^ (2 * A + 12 - Ag) ≤ 𝔪 ^ (-DS) :=
    (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith))
  have hX : 0 ≤ V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 := by positivity
  have e : L * V ^ 2 * (8 * (1 / 𝔪 * M * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2) /
      (V ^ (-(4 : ℝ))) ^ 2) =
      8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * (M * (V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) := by
    ring
  rw [e]
  have h8 : 0 ≤ 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) := by positivity
  calc 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * (M * (V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) ≤
      8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * (V ^ (-Ag) *
        (V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) := by gcongr
    _ = 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * V ^ (2 * A + 12 - Ag) := by rw [← hpow]; ring
    _ ≤ 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * 𝔪 ^ (-DS) := by gcongr
    _ ≤ 𝔪 ^ (-DS) / 2 := by
        have h1 : 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
        nlinarith

/-- The clean tests of §19.3 at `γ = 1/𝔪` fail before the stop of §19.2 with probability at most
`𝔪^{−D_*}`. -/
theorem tsClean_prob (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ → ∀ jmax : ℕ,
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧
      ω ∉ tsCleanTests (l := L) (Ωs := Ωs) E 𝔪 𝔟 c ρ jmax m g} ≤ 𝔪 ^ (-DS) := by
  classical
  intro CL DS Ab aρ hCL hDS _ haρ jmax
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, hcl⟩ := tsRow_proc κ c C CL aρ hκ.1 hc hC hCL haρ jmax
  obtain ⟨𝔪f, -, hfr⟩ := tsRow_frame κ c C hκ.1 hc hC
  set c₀ : ℝ := 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) with hc₀
  refine ⟨max (1 + DS) (2 * A₁ + 12 + DS),
    max (max 𝔪f 𝔪₁) (max c₀ (4 * ((jmax : ℝ) + 2) * C₁)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 _ L _ hLe hl hlC E hE m hm hF n Ωs _ P _ g hT hmesh ρ
  have h𝔪f : 𝔪f ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪c : c₀ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 4 * ((jmax : ℝ) + 2) * C₁ ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  obtain ⟨h𝔪2, -, -, -, -, -, -, hs₀⟩ := hfr 𝔪 𝔟 h𝔪f h𝔟 h𝔟𝔪 L E hE m hm hF
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hcaps := hcl 𝔪 𝔟 h𝔪₁ h𝔟 h𝔟𝔪 L hLe hl hlC E hE m hm hF n Ωs g (hT.le.trans hs₀)
  set V : ℝ := (L : ℝ) ^ 2 with hV
  have hl1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hVm : 𝔪 ≤ V := by
    have h1 : 𝔪 ≤ 𝔪 ^ 7 := le_self_pow₀ h𝔪1 (by norm_num)
    have h2 : (L : ℝ) ≤ V := by rw [hV]; nlinarith
    linarith
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hmeshV : g.mesh ≤ V ^ (-max (1 + DS) (2 * A₁ + 12 + DS)) := hmesh
  have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
    ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
  -- the draw bound
  have hDr := condDraw_test (l := L) P g hγ 0 n
  -- the chaos sums
  set N : ℕ := (tsCleanObs (l := L) jmax).length with hL
  have hLj : (N : ℝ) ≤ (jmax : ℝ) + 2 := by
    have : N ≤ jmax + 2 := by
      simp only [hL, tsCleanObs, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]
      omega
    exact_mod_cast this
  have hσ0 : 0 ≤ 1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C₁ * V ^ A₁) ^ 2 := by positivity
  set σ₂ : ℝ := Real.sqrt (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C₁ * V ^ A₁) ^ 2) with hσ₂
  have hσ₂2 : σ₂ ^ 2 = 1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C₁ * V ^ A₁) ^ 2 := Real.sq_sqrt hσ0
  have hr : (0 : ℝ) < V ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hV0 _
  have hτ : IsStopIdx (ι := Site L) (Ωs := Ωs) 0 (fun _ => n) := fun j => MeasurableSet.const _
  have hv0 : ∀ i, 0 ≤ g.stepVarN (1 / 𝔪) i := fun i => (stb_stepVar g hγ.le i).1
  have hCh : ∀ i : Fin N × Site L × Site L,
      Return.JointFailureBound (gridMeasure (ι := Site L) P) (gridPast 0)
      {ω | ∃ k₁ k₂ : ℕ, 0 ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (0 + n) n ∧
        V ^ (-(4 : ℝ)) ≤ ‖∑ j ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω j y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quadProc E 𝔪 c ρ m g ((tsCleanObs jmax).get i.1) j i.2.1 i.2.2 ω *ᵥ
              fun y => ((drawAt ω j y : ℝ) : ℂ)) -
            (comparisonStep_quadProc E 𝔪 c ρ m g ((tsCleanObs jmax).get i.1) j i.2.1
              i.2.2 ω).trace)‖}
      (8 * σ₂ ^ 2 / (V ^ (-(4 : ℝ))) ^ 2) := by
    intro i
    have hX : (tsCleanObs (l := L) jmax).get i.1 ∈ tsCleanObs (l := L) jmax := List.get_mem _ _
    refine condChaos_test P g hγ hr 0 _ (fun j => (hcaps _ hX i.2.1 i.2.2 j).1) _ hτ
      fun ω => ?_
    have hKK : ∀ j, ∑ y, ∑ y', ‖comparisonStep_quadProc E 𝔪 c ρ m g
        ((tsCleanObs jmax).get i.1) j i.2.1 i.2.2 ω y y'‖ ^ 2 ≤ V ^ 2 * (C₁ * V ^ A₁) ^ 2 := by
      intro j
      calc ∑ y, ∑ y', ‖comparisonStep_quadProc E 𝔪 c ρ m g
            ((tsCleanObs jmax).get i.1) j i.2.1 i.2.2 ω y y'‖ ^ 2 ≤
          ∑ _y : Site L, ∑ _y' : Site L, (C₁ * V ^ A₁) ^ 2 :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
              pow_le_pow_left₀ (norm_nonneg _) ((hcaps _ hX i.2.1 i.2.2 j).2 ω y y') 2
        _ = V ^ 2 * (C₁ * V ^ A₁) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stb_card]
            ring
    calc ∑ j ∈ Finset.Ico 0 (min (0 + n) n), g.stepVarN (1 / 𝔪) j ^ 2 *
          ∑ y, ∑ y', ‖comparisonStep_quadProc E 𝔪 c ρ m g
            ((tsCleanObs jmax).get i.1) j i.2.1 i.2.2 ω y y'‖ ^ 2 ≤
        ∑ j ∈ Finset.Ico 0 (min (0 + n) n), g.stepVarN (1 / 𝔪) j *
          (1 / 𝔪 * g.mesh * (V ^ 2 * (C₁ * V ^ A₁) ^ 2)) :=
          Finset.sum_le_sum fun j _ => by
            rw [sq, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hv0 j)
            exact mul_le_mul (stb_stepVar_mesh g hγ.le j) (hKK j)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity)
      _ = (∑ j ∈ Finset.Ico 0 (min (0 + n) n), g.stepVarN (1 / 𝔪) j) *
          (1 / 𝔪 * g.mesh * (V ^ 2 * (C₁ * V ^ A₁) ^ 2)) := by rw [Finset.sum_mul]
      _ ≤ (1 / 𝔪) * (1 / 𝔪 * g.mesh * (V ^ 2 * (C₁ * V ^ A₁) ^ 2)) :=
          mul_le_mul_of_nonneg_right (stb_sum_stepVar g hγ.le _ _) (by positivity)
      _ = σ₂ ^ 2 := by rw [hσ₂2]; ring
  -- the union of the failure sets
  have hBad := stb_jfb_union (by positivity) (Finset.sum_nonneg fun _ _ => by positivity) hDr
    (stb_jfb_iUnion (fun _ => by positivity) hCh)
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  set Bad := {ω : GridSpace (Site L) n Ωs | ∃ i, 0 ≤ i ∧ i < n ∧ i < n ∧ ∃ y,
      g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) < |drawAt ω i y|} ∪
    ⋃ i : Fin N × Site L × Site L, {ω | ∃ k₁ k₂ : ℕ, 0 ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (0 + n) n ∧
        V ^ (-(4 : ℝ)) ≤ ‖∑ j ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω j y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quadProc E 𝔪 c ρ m g ((tsCleanObs jmax).get i.1) j i.2.1 i.2.2 ω *ᵥ
              fun y => ((drawAt ω j y : ℝ) : ℂ)) -
            (comparisonStep_quadProc E 𝔪 c ρ m g ((tsCleanObs jmax).get i.1) j i.2.1
              i.2.2 ω).trace)‖} with hBaddef
  set rate : ℝ := 2 * Fintype.card (Site L) * (∑ i ∈ Finset.Ico 0 (min n n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
    ∑ _i : Fin N × Site L × Site L, 8 * σ₂ ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 with hrate
  have hrate0 : 0 ≤ rate := by positivity
  have hPB : (gridMeasure P).real Bad ≤ rate := by
    have h := hBad Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at h
    exact ENNReal.toReal_le_of_le_ofReal hrate0 h
  -- the rates
  have hr1 : 2 * Fintype.card (Site L) * ∑ i ∈ Finset.Ico 0 (min n n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 12 := by
    refine stb_rate_draw g h𝔪1 ?_ hVm (hmeshV.trans (Real.rpow_le_rpow_of_exponent_le hV1
      (neg_le_neg (le_max_left _ _)))) le_rfl hDS.le 0 n
    have : c₀ ≤ 𝔪 ^ 2 := h𝔪c.trans (le_self_pow₀ h𝔪1 (by norm_num))
    rw [hc₀] at this
    exact this
  have hr2 : ∑ _i : Fin N × Site L × Site L, 8 * σ₂ ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 ≤
      𝔪 ^ (-DS) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, hσ₂2]
    push_cast
    rw [stb_card]
    have e : (N : ℝ) * (V * V) * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C₁ * V ^ A₁) ^ 2) /
        (V ^ (-(4 : ℝ))) ^ 2) = (N : ℝ) * V ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 *
          (C₁ * V ^ A₁) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2) := by ring
    rw [← hV, e]
    refine tsRow_rate_chaos h𝔪1 hVm (Nat.cast_nonneg _) ?_ (hmeshV.trans
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))) le_rfl hDS.le
    have h1 : 16 * (N : ℝ) * C₁ ^ 2 ≤ (4 * ((jmax : ℝ) + 2) * C₁) ^ 2 := by
      have hj : (1 : ℝ) ≤ (jmax : ℝ) + 2 := by
        have := Nat.cast_nonneg (α := ℝ) jmax
        linarith
      have hC0 : 0 ≤ C₁ ^ 2 := sq_nonneg C₁
      have h3 : (N : ℝ) ≤ ((jmax : ℝ) + 2) ^ 2 := hLj.trans (le_self_pow₀ hj (by norm_num))
      have e : (4 * ((jmax : ℝ) + 2) * C₁) ^ 2 = 16 * ((jmax : ℝ) + 2) ^ 2 * C₁ ^ 2 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h3 hC0
      linarith
    have h2 : (4 * ((jmax : ℝ) + 2) * C₁) ^ 2 ≤ 𝔪 ^ 2 :=
      pow_le_pow_left₀ (by positivity) h𝔪C 2
    linarith
  -- the clean tests hold off the failure sets
  have hsub : (tsCleanTests (l := L) (Ωs := Ωs) E 𝔪 𝔟 c ρ jmax m g)ᶜ ⊆ Bad := by
    intro ω hω
    by_contra hB
    apply hω
    refine ⟨fun i hi y => ?_, fun X hX k₁ k₂ h12 h2n _ a a' => ?_⟩
    · by_contra h
      exact hB (Or.inl ⟨i, Nat.zero_le _, hi, hi, y, not_le.1 h⟩)
    · by_contra h
      obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hX
      refine hB (Or.inr (Set.mem_iUnion.2 ⟨(t, a, a'), k₁, k₂, Nat.zero_le _, h12, ?_,
        (not_le.1 h).le⟩))
      simpa using h2n
  have hle := measureReal_mono (μ := gridMeasure P) (Set.Subset.trans (Set.inter_subset_right
    (s := {ω : GridSpace (Site L) n Ωs | n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω})) hsub)
  refine hle.trans (hPB.trans ?_)
  have h1 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  linarith

/-! ### One step of `𝒬^j1` along the path (§19.3) -/

section Node

open Filter Topology

/-- The continuation step is the unique positive root within `ρ` of `ν₀`. -/
private theorem tsRow_contStep_unique {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ ν ν' : Site l → ℂ}
    (h : contStep E γ ρ p ν₀ = some ν) (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν')
    (hd : ∀ x, ‖ν' x - ν₀ x‖ ≤ ρ) : ν' = ν := by
  unfold contStep at h
  split_ifs at h with hu
  simp only [Option.some.injEq] at h
  subst h
  exact hu.unique ⟨hr, hd⟩ hu.exists.choose_spec

/-- The constants of `rowClean_nodeStep`. -/
private theorem tsRow_node (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (J : ℕ) : ∃ C₁ A₁ Cw : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    0 < Cw ∧ ∀ (l : ℕ) [NeZero l], rowClean_nodeStep C₀ C₁ A₁ Cw J l := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := baseStep_expand C₀ hC₀ J
  obtain ⟨Cd, A, -, -, hbr⟩ := baseStep_branch C₀ hC₀
  obtain ⟨Cj, hCj, hwa⟩ := wa_triangular_coeff'
  refine ⟨C₁, A₁, ∑ i ∈ Finset.range (J + 1), Cj i, hC₁, hA₁,
    Finset.sum_pos (fun i _ => hCj i) ⟨0, by simp⟩, ?_⟩
  intro l _
  unfold rowClean_nodeStep
  intro E γ Y V ρ ρ' p p' ν₀ ν₁ hγ hY hVγ hγV hVY hYV hlV hβV hroot hdet hinvop hcap hgap
    hρ' hρ'le hρρ hs hball hball' hloc hnext hQ4 hy hε j hj hjJ x F H dZ
  have hRS : RealSym (hopping l) := Anderson2D.Probe.realSym_hopping
  -- the node hypotheses of the base step at `H₀ = A`
  have hroot' : IsPositiveRoot (respHam' (hopping l) p.1) E (remVar γ p.2) ν₀ := hroot
  have hinv : Warm.InvBound (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p) C₀ :=
    tsRow_invBound hγ hY hroot hdet hinvop
  have hcap' : FieldCap (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p) V := fun a => hcap a
  -- the branch at radius `ρ'`
  obtain ⟨⟨hUo, -, hUr⟩, hpU, hνp, hstepU, -, -⟩ :=
    hbr l (hopping l) E γ V ρ' p ν₀ hRS hγ hlV hβV hroot' hinv hcap' hρ' hρ'le
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ'} with hUdef
  set ν' : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep (hopping l) E γ ρ' q ν₀).getD 0
    with hν'def
  -- the base branch is the clean continuation where the latter exists
  have hagree : ∀ q ∈ U, ∀ ν : Site l → ℂ, contStep E γ ρ q ν₀ = some ν → ν' q = ν := by
    intro q hq ν hν
    have h1 := hUr q hq
    have h2 := (hstepU q hq).2
    exact tsRow_contStep_unique hν h1 fun z => (h2 z).trans (by linarith)
  have hp'U : p' ∈ U := by
    change ‖p'.1 - p.1‖ + |p'.2 - p.2| < _
    rw [abs_of_nonneg (sub_nonneg.2 hs)]
    exact hball'
  have hν'1 : ν' p' = ν₁ := hagree p' hp'U ν₁ hnext
  -- the local agreement of the two continuations in the `Z`-slice
  set X : RespData l → Matrix (Site l) (Site l) ℂ := fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)
    with hXdef
  set F' := baseObsFn (hopping l) E γ Y ρ' X ν₀ with hF'def
  have hev : (fun Z => F' (Z, p.2) x x) =ᶠ[𝓝 p.1] (fun Z => F (Z, p.2) x x) := by
    have hc : Continuous fun Z : Site l → ℝ => (Z, p.2) := continuous_id.prodMk continuous_const
    have hU : ∀ᶠ Z in 𝓝 p.1, (Z, p.2) ∈ U :=
      hc.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by simpa using hpU))
    filter_upwards [hU, hloc] with Z hZU hZs
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hZs
    have h1 := hagree (Z, p.2) hZU ν hν
    change X (clData E γ Y (Z, p.2) (ν' (Z, p.2))) x x =
      X (clData E γ Y (Z, p.2) ((contStep E γ ρ (Z, p.2) ν₀).getD 0)) x x
    rw [h1, hν]
    rfl
  have hlin : ∀ y, comparisonStep_lin F' p y x x =
      fderiv ℝ (fun Z => F (Z, p.2) x x) p.1 (Pi.single y 1) := by
    intro y
    simp only [comparisonStep_lin, of_apply]
    rw [hev.fderiv_eq]
  have hquad : comparisonStep_quad F' p x x = H := by
    ext y y'
    simp only [H, comparisonStep_quad, of_apply]
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
  -- the expansion of the base step
  have hX : X ∈ baseObs (l := l) J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hjJ.le, rfl⟩))))
  have hE := hexp l (hopping l) E γ Y V ρ' p p' ν₀ hRS hγ hY hVγ hγV hVY hYV hlV hβV hroot' hinv
    hcap' hgap hρ' hρ'le hs hball X hX x x
  simp only at hE
  rw [← hF'def, hquad] at hE
  have e1 : F' p' x x = ((clData E γ Y p' ν₁).Qd ^ j *ᵥ fun _ => 1) x := by
    change X (clData E γ Y p' (ν' p')) x x = _
    rw [hν'1]
    simp [hXdef]
  have e0j : F' p x x = ((clData E γ Y p ν₀).Qd ^ j *ᵥ fun _ => 1) x := by
    change X (clData E γ Y p (ν' p)) x x = _
    rw [hνp]
    simp [hXdef]
  rw [e1, e0j] at hE
  simp only [hlin] at hE
  -- the drift of `wa_triangular_coeff'` along the base branch
  have hD : baseData (hopping l) E γ Y p (ν' p) = clData E γ Y p ν₀ := by rw [hνp]; rfl
  have hW := hwa l (hopping l) E γ Y ν' U p hRS hγ hY hUo (by
      obtain ⟨⟨-, h, -⟩, -⟩ := hbr l (hopping l) E γ V ρ' p ν₀ hRS hγ hlV hβV hroot' hinv hcap'
        hρ' hρ'le
      exact h) hUr hpU
  simp only [hD] at hW
  obtain ⟨hWd, -⟩ := hW hQ4 hy hε j hj
  have hWdx := hWd x
  simp only [diagonal_apply_eq] at hWdx
  have hgenM : genM γ (fun p' => diagonal ((baseData (hopping l) E γ Y p' (ν' p')).Qd ^ j *ᵥ
      fun _ => 1)) p x x = genM γ F' p x x := rfl
  rw [hgenM] at hWdx
  have hCj : Cj j ≤ ∑ i ∈ Finset.range (J + 1), Cj i :=
    Finset.single_le_sum (fun i _ => (hCj i).le) (Finset.mem_range.2 (by omega))
  have hΔ : 0 ≤ p'.2 - p.2 := sub_nonneg.2 hs
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlog : 0 ≤ 1 + Real.log l := by have := Real.log_nonneg hl1; linarith
  have hεr : 0 ≤ ((clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (tsEvent_eps_nonneg hγ.le hY.le _ _) _
  have hsplit : ∀ (A B B' G L Qt : ℂ), A - B - (((p'.2 - p.2) * j : ℝ) : ℂ) * (-B + B') - L - Qt =
      (A - B - ((p'.2 - p.2 : ℝ) : ℂ) * G - L - Qt) +
        ((p'.2 - p.2 : ℝ) : ℂ) * (G - (j : ℂ) * (-B + B')) := by
    intros
    push_cast
    ring
  rw [hsplit _ _ _ (genM γ F' p x x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ]
  have h1 := mul_le_mul_of_nonneg_left hWdx hΔ
  have h2 : Cj j * (1 + Real.log l) * ((clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m) ^
      (1 / 3 : ℝ) ≤ (∑ i ∈ Finset.range (J + 1), Cj i) * (1 + Real.log l) *
      ((clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCj hlog) hεr
  have h3 := mul_le_mul_of_nonneg_left h2 hΔ
  linarith

end Node

section Window

open Filter Topology

section Entry

open scoped Matrix.Norms.L2Operator

/-- `opNorm` is an operator bound. -/
private theorem tsRow_entry' (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    ‖M a b‖ ≤ opNorm M := by
  rw [lateSmoothSteps_opNorm_eq]
  exact lateSmoothSteps_entry_le M a b

end Entry

omit [NeZero l] in
/-- A step of the grid is at most its mesh: `s_{i+1} − s_i ≤ δ_g` for `i < n`. -/
private theorem tsRow_step_le_mesh {n : ℕ} (g : GridNodes n) {i : ℕ} (hi : i < n) :
    gridTime g (i + 1) - gridTime g i ≤ g.mesh := by
  have h := le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
    (Set.finite_range _).bddAbove ⟨i, hi⟩
  simp only [gridTime]
  have e1 : (⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
      (⟨i, hi⟩ : Fin n).succ := by ext; simp; omega
  have e2 : (⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
      (⟨i, hi⟩ : Fin n).castSucc := by ext; simp; omega
  rw [e1, e2]
  exact h

omit [NeZero l] in
/-- The step variance is the drop of the remaining variance: `v_i = γe^{−s_i} − γe^{−s_{i+1}}`. -/
private theorem tsRow_stepVar {n : ℕ} (g : GridNodes n) (γ : ℝ) {i : ℕ} (hi : i < n) :
    g.stepVarN γ i = remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) := by
  simp only [GridNodes.stepVarN, dite_eq_left hi, GridNodes.stepVar, gridTime]
  congr 3 <;> ext <;> simp <;> omega

set_option hygiene false
/-- The data of §13 at node `k` along the grid path. -/
local notation "§D[" k "]" => clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
  ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)

/-- The root at node `k`. -/
local notation "§ν[" k "]" => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0

/-- The state at node `k`. -/
local notation "§P[" k "]" => ((gridX g (1 / 𝔪) k ω, gridTime g k) : (Site l → ℝ) × ℝ)
set_option hygiene true

/-- The increments of a step: `0 < v_i ≤ s_{i+1} − s_i` for `γ ≤ 1`, and
`‖X_{i+1} − X_i‖_∞ ≤ v_i^{5/12}` when the draw is at most `v_i^{−1/12}`. -/
private theorem tsRow_incr {n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {i : ℕ} (hi : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) :
    0 < g.stepVarN γ i ∧ g.stepVarN γ i ≤ gridTime g (i + 1) - gridTime g i ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ g.stepVarN γ i ^ (5 / 12 : ℝ) := by
  have hlt : gridTime g i < gridTime g (i + 1) := by
    simp only [gridTime]
    exact g.strictMono (Fin.mk_lt_mk.2 (by omega))
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have he : Real.exp (-gridTime g (i + 1)) < Real.exp (-gridTime g i) :=
    Real.exp_lt_exp.2 (by linarith only [hlt])
  have hv0 : 0 < g.stepVarN γ i := by
    rw [tsRow_stepVar g γ hi]
    simp only [remVar]
    nlinarith
  refine ⟨hv0, ?_, ?_⟩
  · rw [tsRow_stepVar g γ hi]
    simp only [remVar]
    set Δ := gridTime g (i + 1) - gridTime g i with hΔ
    have h2 : 1 - Real.exp (-Δ) ≤ Δ := by
      have := Real.add_one_le_exp (-Δ)
      linarith only [this]
    have h3 : Real.exp (-gridTime g i) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ht0])
    have h4 : 0 ≤ 1 - Real.exp (-Δ) := by
      have := Real.exp_le_one_iff.2 (show -Δ ≤ 0 by linarith only [hlt, hΔ])
      linarith only [this]
    have e : Real.exp (-gridTime g i) * (1 - Real.exp (-Δ)) =
        Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, hΔ]
      ring_nf
    have h1 : Real.exp (-gridTime g i) * (1 - Real.exp (-Δ)) ≤ Δ := by nlinarith
    have h5 : 0 ≤ Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)) := by
      linarith only [he]
    calc γ * Real.exp (-gridTime g i) - γ * Real.exp (-gridTime g (i + 1)) =
        γ * (Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1))) := by ring
      _ ≤ 1 * (Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1))) :=
          mul_le_mul_of_nonneg_right hγ1 h5
      _ ≤ _ := by rw [one_mul, ← e]; exact h1
  · rw [gridX_succ_sub g γ i hi ω]
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have e : g.stepVarN γ i ^ (5 / 12 : ℝ) =
        Real.sqrt (g.stepVarN γ i) * g.stepVarN γ i ^ (-(1 / 12 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)

/-- The noise of one step: the summand at `(x, x)` of the primitive test of `diag(𝒬^j1)` and of
its chaos test is the first- and second-order part of the expansion of (14.6) [wa:triangular]
along the step `i → i + 1`, at a node that is good for both tests. -/
private theorem tsRow_noise {E 𝔪 cg ρ : ℝ} {m : ℂ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {g : GridNodes n} {ω : GridSpace (Site l) n Ωs} (h𝔪 : 0 < 𝔪) {i : ℕ} (hin : i < n) (j : ℕ)
    (x : Site l) (goodS : ℕ → Prop) (hgS : goodS i) (hgood : comparisonStep_good E 𝔪 cg ρ m g ω i) :
    let X : RespData l → Matrix (Site l) (Site l) ℂ := fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)
    let F := comparisonNode_fn E (1 / 𝔪) m.im ρ X §ν[i]
    let H := comparisonStep_quad F §P[i] x x
    let dZ : Site l → ℂ := fun y => ((§P[i + 1].1 y - §P[i].1 y : ℝ) : ℂ)
    let w : Site l → ℂ := fun y => ((drawAt ω i y : ℝ) : ℂ)
    regPrimitive g (1 / 𝔪) goodS (fun k Z => diagonal ((clData E (1 / 𝔪) m.im (Z, gridTime g k)
        (localRoot E (1 / 𝔪) ρ (gridTime g k) §ν[k] Z)).Qd ^ j *ᵥ fun _ => 1)) ω i (i + 1) x x +
      ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        (w ⬝ᵥ (comparisonStep_quadProc E 𝔪 cg ρ m g X i x x ω *ᵥ w) -
          (comparisonStep_quadProc E 𝔪 cg ρ m g X i x x ω).trace) =
      (∑ y, dZ y * fderiv ℝ (fun Z => F (Z, §P[i].2) x x) §P[i].1 (Pi.single y 1)) +
        ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
          (((remVar (1 / 𝔪) §P[i].2 - remVar (1 / 𝔪) §P[i + 1].2) / 2 : ℝ) : ℂ) * H.trace) := by
  intro X F H dZ w
  set v := g.stepVarN (1 / 𝔪) i with hv
  have hv0 : 0 ≤ v := by
    rw [hv, tsRow_stepVar g _ hin]
    simp only [remVar]
    have : Real.exp (-gridTime g (i + 1)) ≤ Real.exp (-gridTime g i) :=
      Real.exp_le_exp.2 (neg_le_neg (stb_time_mono g (Nat.le_succ i)))
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / 𝔪 by positivity)
    linarith only [this]
  have hdZ : dZ = ((Real.sqrt v : ℝ) : ℂ) • w := by
    funext y
    have h := congrFun (gridX_succ_sub g (1 / 𝔪) i hin ω) y
    simp only [Pi.sub_apply] at h
    simp only [dZ, w, Pi.smul_apply, smul_eq_mul]
    change ((gridX g (1 / 𝔪) (i + 1) ω y - gridX g (1 / 𝔪) i ω y : ℝ) : ℂ) = _
    rw [h]
    push_cast
    ring
  have hrem : remVar (1 / 𝔪) §P[i].2 - remVar (1 / 𝔪) §P[i + 1].2 = v := by
    rw [hv, tsRow_stepVar g _ hin]
  have hQ : comparisonStep_quadProc E 𝔪 cg ρ m g X i x x ω = H := by
    simp only [comparisonStep_quadProc, ite_eq_left hgood]
    rfl
  have hR : regPrimitive g (1 / 𝔪) goodS (fun k Z => diagonal ((clData E (1 / 𝔪) m.im
      (Z, gridTime g k) (localRoot E (1 / 𝔪) ρ (gridTime g k) §ν[k] Z)).Qd ^ j *ᵥ
        fun _ => 1)) ω i (i + 1) x x =
      ((Real.sqrt v : ℝ) : ℂ) * ∑ y, w y * fderiv ℝ (fun Z => F (Z, §P[i].2) x x) §P[i].1
        (Pi.single y 1) := by
    simp only [regPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, ite_eq_left hgS]
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rfl
  rw [hR, hQ, hrem, hdZ]
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_smul, dotProduct_smul, smul_dotProduct]
  have hs : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = ((v : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  rw [← mul_assoc ((Real.sqrt v : ℝ) : ℂ) ((Real.sqrt v : ℝ) : ℂ), hs]
  push_cast
  ring

/-- The remainder of a step: for `0 < v ≤ Δ ≤ M ≤ 1` and `0 ≤ z ≤ v^{5/12}`,
`z³ + Δ^{3/2} ≤ 2ΔM^{1/4}`. -/
private theorem tsRow_rem {v Δ M z : ℝ} (hv : 0 < v) (hvΔ : v ≤ Δ) (hΔM : Δ ≤ M) (hM : M ≤ 1)
    (hz0 : 0 ≤ z) (hz : z ≤ v ^ (5 / 12 : ℝ)) :
    z ^ 3 + Δ ^ (3 / 2 : ℝ) ≤ 2 * Δ * M ^ (1 / 4 : ℝ) := by
  have hΔ : 0 < Δ := hv.trans_le hvΔ
  have hM0 : 0 < M := hΔ.trans_le hΔM
  have h1 : z ^ 3 ≤ v * v ^ (1 / 4 : ℝ) := by
    calc z ^ 3 ≤ (v ^ (5 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ hz0 hz 3
      _ = v * v ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
        have e : v * v ^ (1 / 4 : ℝ) = v ^ ((1 : ℝ) + 1 / 4) := by
          rw [Real.rpow_add hv, Real.rpow_one]
        rw [e]
        norm_num
  have h2 : v * v ^ (1 / 4 : ℝ) ≤ Δ * M ^ (1 / 4 : ℝ) :=
    mul_le_mul hvΔ (Real.rpow_le_rpow hv.le (hvΔ.trans hΔM) (by norm_num))
      (Real.rpow_nonneg hv.le _) hΔ.le
  have h3 : Δ ^ (3 / 2 : ℝ) ≤ Δ * M ^ (1 / 4 : ℝ) := by
    have e : Δ ^ (3 / 2 : ℝ) = Δ * Δ ^ (1 / 2 : ℝ) := by
      have e' : Δ * Δ ^ (1 / 2 : ℝ) = Δ ^ ((1 : ℝ) + 1 / 2) := by
        rw [Real.rpow_add hΔ, Real.rpow_one]
      rw [e']
      norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hΔ.le
    calc Δ ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hΔ.le hΔM (by norm_num)
      _ ≤ M ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hM0.le hM (by norm_num) (by norm_num)
  linarith only [h1, h2, h3]

/-- The node facts of the row estimate of §19.3 at a node where the original node conditions,
(19.4) [ts:flow] and (13.5) [cl:smooth] hold: `P` is stochastic, `1/2 ≤ y ≤ 3/2`, the field cap,
`𝓛 ≽ V^{−4}Π₀`, the inverse bound, `‖Q‖ ≤ 𝔟^{−d/4000}` and `ε ≤ 𝔪^{−.99}`. -/
private theorem tsRow_nodeFacts {E 𝔪 𝔟 c C ρ Ca C₀ bInt : ℝ} {m : ℂ} {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} (h𝔪 : 2 ≤ 𝔪) (hc : 0 < c) (hcY : c ≤ m.im) (hY𝔪 : m.im ≤ 𝔪)
    (hc3 : 1 ≤ c ^ 3 * 𝔪) (hmn : ‖m‖ ≤ C * m.im)
    (hfield : (C + 1 / 8) * m.im + 8 / (7 * c) ≤ 𝔪 ^ 2)
    (hl : 𝔪 ^ 7 ≤ (l : ℝ)) (hm : FreeRoot l E (1 / 𝔪) m) (hO : TsGapOrig l 𝔪 E m c C)
    (hA : TsGapAux l 𝔪 E m c) (hCa : 0 < Ca) (hCaC : Ca ≤ C₀) {i : ℕ}
    (hs : Real.exp (gridTime g i) ≤ 2 * 𝔪)
    (hgood : comparisonStep_good E 𝔪 c ρ m g ω i)
    (hflow : TsFlowAt §D[i] (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m (gridTime g i) 𝔪 𝔟 Ca
      bInt)
    (hsm : SmoothSplit §D[i] Ca (𝔟 ^ (-(dExp / 4000)))) :
    rootPath E (1 / 𝔪) ρ m g ω i = some §ν[i] ∧ comparisonStep_good E 𝔪 c ρ m g ω i ∧
      0 < §D[i].m ∧ 0 < §D[i].β ∧ (∀ a, 0 < §D[i].y a) ∧ (∀ a, ∑ b, §D[i].P a b = 1) ∧
      (∀ a, 1 / 2 ≤ §D[i].y a ∧ §D[i].y a ≤ 3 / 2) ∧
      (∀ a, ‖§ν[i] a‖ + 1 / (§ν[i] a).im ≤ ((l : ℝ) ^ 2) ^ 4) ∧
      (∀ f : Site l → ℝ, (((l : ℝ) ^ 2) ^ 4)⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ (§D[i].Lap *ᵥ f)) ∧
      IsUnit (1 - analyticQ §D[i].G §D[i].β).det ∧
      OpNormLe (1 - analyticQ §D[i].G §D[i].β)⁻¹ C₀ ∧
      OpNormLe (analyticQ §D[i].G §D[i].β) (𝔟 ^ (-(dExp / 4000))) ∧
      §D[i].J 0 / §D[i].m ≤ 𝔪 ^ (-(0.99 : ℝ)) := by
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hY : 0 < m.im := hc.trans_le hcY
  have ht0 : 0 ≤ gridTime g i := tsEvent_time_nonneg g i
  obtain ⟨hsome, hmarg⟩ := hgood
  have hroot : rootPath E (1 / 𝔪) ρ m g ω i = some §ν[i] := by
    obtain ⟨ν', hν'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hν']
    rfl
  obtain ⟨hy, -, -, -, -, -, hrow, -⟩ :=
    highRatioSteps_node (q := (gridX g (1 / 𝔪) i ω, gridTime g i)) hγ hY hmarg.1
  obtain ⟨hy1, hcap⟩ := tsRow_nfield hc hcY hmn hmarg.2.1
  obtain ⟨-, hε, -, hdet, hinv, -⟩ := hflow
  obtain ⟨-, -, e, -, -, -, -, -, -, he0, heQ⟩ := hsm
  have hop0 : 0 ≤ opNorm (analyticQ §D[i].G §D[i].β) := Real.sInf_nonneg fun _ h => h.1
  have hV : 𝔪 ^ 2 ≤ ((l : ℝ) ^ 2) ^ 4 := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl
    calc 𝔪 ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ h𝔪0.le h1 2
      _ ≤ _ := le_self_pow₀ tsEvent_V1 (by norm_num)
  refine ⟨hroot, ⟨hsome, hmarg⟩, ?_, ?_, hy, hrow, fun a => ?_, fun a => ((hcap a).trans
    hfield).trans hV, fun f => ?_, hdet, tsEvent_op_mono hCa.le hCaC hinv,
    tsEvent_op_mono hop0 (by linarith only [he0, heQ]) (opNormLe_opNorm _), hε⟩
  · change 0 < 1 / (1 / 𝔪 * m.im)
    positivity
  · change 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  · constructor <;> linarith only [(hy1 a).1, (hy1 a).2]
  · have h1 := hmarg.2.2.2.1 f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    exact (tsRow_refGap h𝔪 hc hcY hY𝔪 hc3 hl hm hO hA ht0 hs f).trans h1

/-- The node expansion of `rowClean_nodeStep` at a step `i → i + 1` of the clean half, from the
node facts. -/
private theorem tsRow_stepAt {C₀ C₁ A₁ Cw : ℝ} {J : ℕ} (hN : rowClean_nodeStep C₀ C₁ A₁ Cw J l)
    {E 𝔪 𝔟 cg ρ V ρ' : ℝ} {m : ℂ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n} {ω : GridSpace (Site l) n Ωs}
    (hT : gridTime g n = dExp * Real.log 𝔟)
    (h𝔪1 : 1 ≤ 𝔪) (hY : 0 < m.im) (hVY : V⁻¹ ≤ m.im) (hYV : m.im ≤ V) (h𝔪V : 𝔪 ≤ V)
    (hlV : (l : ℝ) ^ 2 ≤ V) (hβV : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ V)
    (hρ' : 0 < ρ') (hρ'1 : ρ' ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ)) (hρ'2 : ρ' ≤ ρ)
    (hmesh1 : g.mesh ≤ 1)
    (hball : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / C₁ * V ^ (-A₁) * ρ')
    (hball' : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ')
    (hbr : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
      comparisonNode_margin E 𝔪 cg m p ν₀ →
      ∀ᶠ Z in 𝓝 p.1, (contStep E (1 / 𝔪) ρ (Z, p.2) ν₀).isSome)
    (h𝔟 : 1 < 𝔟) (hQt : 𝔟 ^ (-(dExp / 4000)) ≤ 1 / 4) {εm : ℝ} (hεm : εm ≤ 1) {i : ℕ}
    (hin : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (hroot : rootPath E (1 / 𝔪) ρ m g ω i = some §ν[i])
    (hgood : comparisonStep_good E 𝔪 cg ρ m g ω i)
    (hy : ∀ a, 1 / 2 ≤ §D[i].y a ∧ §D[i].y a ≤ 3 / 2)
    (hcap : ∀ a, ‖§ν[i] a‖ + 1 / (§ν[i] a).im ≤ V)
    (hgap : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (§D[i].Lap *ᵥ f))
    (hdet : IsUnit (1 - analyticQ §D[i].G §D[i].β).det)
    (hinv : OpNormLe (1 - analyticQ §D[i].G §D[i].β)⁻¹ C₀)
    (hQ : OpNormLe (analyticQ §D[i].G §D[i].β) (𝔟 ^ (-(dExp / 4000))))
    (hεi : §D[i].J 0 / §D[i].m ≤ εm)
    (hroot1 : rootPath E (1 / 𝔪) ρ m g ω (i + 1) = some §ν[i + 1]) :
    ∀ j : ℕ, 1 ≤ j → j < J → ∀ x : Site l,
      let F := comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1))
        §ν[i]
      let H := comparisonStep_quad F §P[i] x x
      let dZ : Site l → ℂ := fun y => ((§P[i + 1].1 y - §P[i].1 y : ℝ) : ℂ)
      ‖(§D[i + 1].Qd ^ j *ᵥ fun _ => 1) x - (§D[i].Qd ^ j *ᵥ fun _ => 1) x -
          (((§P[i + 1].2 - §P[i].2) * j : ℝ) : ℂ) * (-(§D[i].Qd ^ j *ᵥ fun _ => 1) x +
            (§D[i].Qd ^ (j + 1) *ᵥ fun _ => 1) x) -
          (∑ y, dZ y * fderiv ℝ (fun Z => F (Z, §P[i].2) x x) §P[i].1 (Pi.single y 1)) -
          ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
            (((remVar (1 / 𝔪) §P[i].2 - remVar (1 / 𝔪) §P[i + 1].2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
        (§P[i + 1].2 - §P[i].2) * (Cw * (1 + Real.log l) * (§D[i].J 0 / §D[i].m) ^ (1 / 3 : ℝ)) +
        C₁ * V ^ A₁ * (‖§P[i + 1].1 - §P[i].1‖ ^ 3 + (§P[i + 1].2 - §P[i].2) ^ (3 / 2 : ℝ)) := by
  have h𝔪 : 0 < 𝔪 := by linarith only [h𝔪1]
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪]; exact h𝔪1
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have htle : gridTime g i ≤ dExp * Real.log 𝔟 := by
    rw [← hT]
    simp only [gridTime]
    exact g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))
  have hnext : contStep E (1 / 𝔪) ρ §P[i + 1] §ν[i] = some §ν[i + 1] := by
    have h1 : rootPath E (1 / 𝔪) ρ m g ω (i + 1) =
        (rootPath E (1 / 𝔪) ρ m g ω i).bind (contStep E (1 / 𝔪) ρ §P[i + 1]) := rfl
    rw [hroot, Option.bind_some] at h1
    rw [← h1]
    exact hroot1
  have hmarg := hgood.2
  have hrt : IsPositiveRoot (respHam §P[i].1) E (remVar (1 / 𝔪) §P[i].2) §ν[i] := hmarg.1
  -- the step ball
  obtain ⟨hv0, hvs, hdZ⟩ := tsRow_incr g ω hγ hγ1 hin hdraw
  have hΔs := tsRow_step_le_mesh g hin
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hballs : ‖§P[i + 1].1 - §P[i].1‖ + (§P[i + 1].2 - §P[i].2) ≤
      2 * g.mesh ^ (5 / 12 : ℝ) := by
    have h2 : g.stepVarN (1 / 𝔪) i ^ (5 / 12 : ℝ) ≤ g.mesh ^ (5 / 12 : ℝ) :=
      Real.rpow_le_rpow hv0.le (hvs.trans hΔs) (by norm_num)
    have h3 : gridTime g (i + 1) - gridTime g i ≤ g.mesh ^ (5 / 12 : ℝ) := by
      refine hΔs.trans ?_
      calc g.mesh = g.mesh ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ g.mesh ^ (5 / 12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hmesh0 hmesh1 (by norm_num) (by norm_num)
    change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) ≤ _
    linarith only [hdZ, h2, h3]
  have hβV' : (remVar (1 / 𝔪) §P[i].2)⁻¹ ≤ V := by
    change (1 / 𝔪 * Real.exp (-gridTime g i))⁻¹ ≤ V
    rw [mul_inv, Real.exp_neg, inv_inv, one_div, inv_inv]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 htle) h𝔪.le) hβV
  have hVγ : V⁻¹ ≤ 1 / 𝔪 := by
    rw [one_div]
    exact inv_anti₀ h𝔪 h𝔪V
  have hγV : 1 / 𝔪 ≤ V := by linarith only [hγ1, h𝔪1, h𝔪V]
  have hstp : §P[i].2 ≤ §P[i + 1].2 := stb_time_mono g (Nat.le_succ i)
  exact hN E (1 / 𝔪) m.im V ρ ρ' §P[i] §P[i + 1] §ν[i] §ν[i + 1] hγ hY hVγ hγV hVY hYV hlV
    hβV' hrt hdet hinv hcap hgap hρ' hρ'1 hρ'2 hstp
    (lt_of_le_of_lt hballs hball) (lt_of_le_of_lt hballs hball')
    (hbr §P[i] §ν[i] ht0 htle hmarg) hnext
    (tsEvent_op_mono (Real.rpow_nonneg (by linarith only [h𝔟]) _) hQt hQ) hy
    (hεi.trans hεm)

/-- The clean triangular system of §14.1 along the clean path of a grid that ends at `s₀`, with
the node bounds as hypotheses: on the start and clean tests, solving
(14.6) [wa:triangular] from `s₀/2` gives `‖𝒬^j1‖_∞ ≤ 𝔟^{−d/150}` at the last node. -/
private theorem tsRow_window {C₀ C₁ A₁ Cw : ℝ} {J jmax : ℕ}
    (hN : rowClean_nodeStep C₀ C₁ A₁ Cw J l)
    {E 𝔪 𝔟 cg ρ V ρ' εm : ℝ} {m : ℂ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n} {ω : GridSpace (Site l) n Ωs}
    (hω2 : ω ∈ startTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ jmax m g)
    (hω3 : ω ∈ tsCleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ jmax m g)
    (hT : gridTime g n = dExp * Real.log 𝔟)
    (h𝔪1 : 1 ≤ 𝔪) (h𝔟 : 1 < 𝔟) (hY : 0 < m.im) (hVY : V⁻¹ ≤ m.im) (hYV : m.im ≤ V) (h𝔪V : 𝔪 ≤ V)
    (hlV : (l : ℝ) ^ 2 ≤ V) (hβV : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ V)
    (hNF : ∀ i, i ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g i →
      rootPath E (1 / 𝔪) ρ m g ω i = some §ν[i] ∧ comparisonStep_good E 𝔪 cg ρ m g ω i ∧
      0 < §D[i].m ∧ 0 < §D[i].β ∧ (∀ a, 0 < §D[i].y a) ∧ (∀ a, ∑ b, §D[i].P a b = 1) ∧
      (∀ a, 1 / 2 ≤ §D[i].y a ∧ §D[i].y a ≤ 3 / 2) ∧
      (∀ a, ‖§ν[i] a‖ + 1 / (§ν[i] a).im ≤ V) ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (§D[i].Lap *ᵥ f)) ∧
      IsUnit (1 - analyticQ §D[i].G §D[i].β).det ∧
      OpNormLe (1 - analyticQ §D[i].G §D[i].β)⁻¹ C₀ ∧
      OpNormLe (analyticQ §D[i].G §D[i].β) (𝔟 ^ (-(dExp / 4000))) ∧
      §D[i].J 0 / §D[i].m ≤ εm)
    (hC₁ : 1 ≤ C₁) (hCw : 0 < Cw)
    (hρ' : 0 < ρ') (hρ'1 : ρ' ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ)) (hρ'2 : ρ' ≤ ρ)
    (hmesh1 : g.mesh ≤ 1)
    (hball : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / C₁ * V ^ (-A₁) * ρ')
    (hball' : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ')
    (hbr : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
      comparisonNode_margin E 𝔪 cg m p ν₀ →
      ∀ᶠ Z in 𝓝 p.1, (contStep E (1 / 𝔪) ρ (Z, p.2) ν₀).isSome)
    (hQt : 𝔟 ^ (-(dExp / 4000)) ≤ 1 / 4)
    (hεm : εm ≤ 1) (hJm : J ≤ jmax) (hJmesh : (J : ℝ) * g.mesh ≤ 1)
    (hexpm : Real.exp (g.mesh / 2) ≤ 2)
    (hfin : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) + 3 * l * (𝔟 ^ (-(dExp / 4000))) ^ J +
      J * (2 * (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) +
        (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ)) +
          2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟))) ≤
        𝔟 ^ (-(dExp / 150))) :
    ∀ j : ℕ, 1 ≤ j → ∀ x : Site l, ‖(§D[n].Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)) := by
  intro j hj x
  have h𝔪 : 0 < 𝔪 := by linarith only [h𝔪1]
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟
  have hs₀0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) hlog𝔟
  obtain ⟨-, hst⟩ := hω2
  obtain ⟨hdraw, hchaos⟩ := hω3
  have htmono : ∀ a b : ℕ, a ≤ b → gridTime g a ≤ gridTime g b := fun a b h => stb_time_mono g h
  have ht0 : ∀ i, 0 ≤ gridTime g i := fun i => stb_time_nonneg g i
  -- the start of the clean half
  classical
  have hex : ∃ i, dExp * Real.log 𝔟 / 2 ≤ gridTime g i :=
    ⟨n, by rw [hT]; linarith only [hs₀0]⟩
  set i₀ := Nat.find hex with hi₀def
  have hi₀ : dExp * Real.log 𝔟 / 2 ≤ gridTime g i₀ := Nat.find_spec hex
  have hi₀n : i₀ ≤ n := Nat.find_min' hex (by rw [hT]; linarith only [hs₀0])
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hti₀ : gridTime g i₀ ≤ dExp * Real.log 𝔟 / 2 + g.mesh := by
    rcases Nat.eq_zero_or_pos i₀ with h0 | h0
    · rw [h0]
      have : gridTime g 0 = 0 := by simp [gridTime, g.time_zero]
      rw [this]
      linarith only [hs₀0, hmesh0]
    · have hlt : i₀ - 1 < i₀ := by omega
      have h1 : ¬ dExp * Real.log 𝔟 / 2 ≤ gridTime g (i₀ - 1) := Nat.find_min hex hlt
      have h2 := tsRow_step_le_mesh g (i := i₀ - 1) (by omega)
      rw [show i₀ - 1 + 1 = i₀ by omega] at h2
      linarith only [h1, h2]
  have hwin : ∀ i, i₀ ≤ i → dExp * Real.log 𝔟 / 2 ≤ gridTime g i :=
    fun i hi => hi₀.trans (htmono _ _ hi)
  -- the dimension bound
  set t := 𝔟 ^ (-(dExp / 4000)) with htdef
  have ht0' : 0 ≤ t := Real.rpow_nonneg (by linarith only [h𝔟]) _
  have hdim : ∀ i, i ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g i → ∀ k, J ≤ k →
      ‖(§D[i].Qd ^ k *ᵥ fun _ => 1) x‖ ≤ 3 * l * t ^ J := by
    intro i hi hti k hk
    obtain ⟨-, -, -, -, -, -, hy, -, -, -, -, hQ, -⟩ := hNF i hi hti
    refine (rowClean_pow_dim _ ht0' hQ hy k x).trans ?_
    have : t ^ k ≤ t ^ J := pow_le_pow_of_le_one ht0' (by linarith only [hQt]) hk
    have hl0 : (0 : ℝ) ≤ 3 * l := by positivity
    exact mul_le_mul_of_nonneg_left this hl0
  -- the nonnegative pieces of the final bound
  set η := 𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hηdef
  have hη : 0 ≤ η := add_nonneg (Real.rpow_nonneg (by linarith only [h𝔟]) _)
    (Real.rpow_nonneg (by positivity) _)
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hεm0 : 0 ≤ εm := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
      hNF n le_rfl (by rw [hT]; linarith only [hs₀0])
    exact (tsEvent_eps_nonneg (by positivity) hY.le _ _).trans h
  set K₀ := Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ) + 2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)
    with hK₀
  have hV0 : 0 < V := by linarith only [h𝔪1, h𝔪V]
  have hK₀0 : 0 ≤ K₀ := by
    have := Real.rpow_nonneg hεm0 (1 / 3 : ℝ)
    have := Real.rpow_nonneg hmesh0 (1 / 4 : ℝ)
    have := Real.rpow_nonneg hV0.le A₁
    positivity
  set R := dExp * Real.log 𝔟 * K₀ with hRdef
  have hR0 : 0 ≤ R := mul_nonneg hs₀0.le hK₀0
  have hfin' : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) + 3 * l * t ^ J + J * (2 * η + R) ≤
      𝔟 ^ (-(dExp / 150)) := by
    convert hfin using 3
    rw [hRdef, hK₀]
    ring
  have hp1 : 0 ≤ 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
  have hp3 : 0 ≤ (J : ℝ) * (2 * η + R) := by positivity
  by_cases hjJ : J ≤ j
  · have := hdim n le_rfl (by rw [hT]; linarith only [hs₀0]) j hjJ
    linarith only [this, hfin', hp1, hp3]
  push Not at hjJ
  -- the good set of the primitive tests
  set goodS : ℕ → Prop := fun i => (rootPath E (1 / 𝔪) ρ m g ω i).isSome ∧
    opNorm (analyticQ §D[i].G §D[i].β) < 1 with hgoodS
  set Fj : ℕ → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun j k Z =>
    diagonal ((clData E (1 / 𝔪) m.im (Z, gridTime g k)
      (localRoot E (1 / 𝔪) ρ (gridTime g k) §ν[k] Z)).Qd ^ j *ᵥ fun _ => 1) with hFj
  set Xj : ℕ → RespData l → Matrix (Site l) (Site l) ℂ := fun j d =>
    diagonal (d.Qd ^ j *ᵥ fun _ => 1) with hXj
  set nn : ℕ → ℕ → ℂ := fun j k =>
    regPrimitive g (1 / 𝔪) goodS (Fj j) ω k (k + 1) x x +
      ((g.stepVarN (1 / 𝔪) k / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω k y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω *ᵥ
            fun y => ((drawAt ω k y : ℝ) : ℂ)) -
          (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω).trace) with hnn
  have hgS : ∀ i, i ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g i → goodS i := by
    intro i hi hti
    obtain ⟨hroot, -, -, -, -, -, -, -, -, -, -, hQ, -⟩ := hNF i hi hti
    refine ⟨by rw [hroot]; rfl, ?_⟩
    have : opNorm (analyticQ §D[i].G §D[i].β) ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0', hQ⟩
    linarith only [this, hQt]
  -- the partial sums of the noise
  have hNs : ∀ j, 1 ≤ j → j < J → ∀ i, i₀ ≤ i → i ≤ n →
      ‖∑ k ∈ Finset.Ico i₀ i, nn j k‖ ≤ η := by
    intro j hj hjJ i hi hin
    have hsplit : ∀ k₁ k₂, regPrimitive g (1 / 𝔪) goodS (Fj j) ω k₁ k₂ =
        ∑ k ∈ Finset.Ico k₁ k₂, regPrimitive g (1 / 𝔪) goodS (Fj j) ω k (k + 1) := by
      intro k₁ k₂
      simp only [regPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton]
    have e : ∑ k ∈ Finset.Ico i₀ i, nn j k =
        regPrimitive g (1 / 𝔪) goodS (Fj j) ω i₀ i x x +
          ∑ k ∈ Finset.Ico i₀ i, ((g.stepVarN (1 / 𝔪) k / 2 : ℝ) : ℂ) *
            ((fun y => ((drawAt ω k y : ℝ) : ℂ)) ⬝ᵥ
              (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω *ᵥ
                fun y => ((drawAt ω k y : ℝ) : ℂ)) -
              (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω).trace) := by
      rw [hsplit, Matrix.sum_apply, ← Finset.sum_add_distrib]
    rw [e]
    have h1 : opNorm (regPrimitive g (1 / 𝔪) goodS (Fj j) ω i₀ i) ≤ 𝔟 ^ (-(dExp / 100)) :=
      hst j hj (by omega) i₀ i hi hin hi₀
    have hX : Xj j ∈ tsCleanObs (l := l) jmax := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine List.mem_append_right _ (List.mem_map.2 ⟨j', List.mem_range.2 (by omega), rfl⟩)
    have h2 := hchaos (Xj j) hX i₀ i hi hin hi₀ x x
    have h3 := tsRow_entry' (regPrimitive g (1 / 𝔪) goodS (Fj j) ω i₀ i) x x
    exact (norm_add_le _ _).trans (by rw [hηdef]; linarith only [h1, h2, h3])
  -- one step
  have hstep : ∀ j, 1 ≤ j → j < J → ∀ i, i₀ ≤ i → i < n →
      ‖(§D[i + 1].Qd ^ j *ᵥ fun _ => 1) x - (§D[i].Qd ^ j *ᵥ fun _ => 1) x -
        (((gridTime g (i + 1) - gridTime g i) * j : ℝ) : ℂ) *
          (-(§D[i].Qd ^ j *ᵥ fun _ => 1) x + (§D[i].Qd ^ (j + 1) *ᵥ fun _ => 1) x) - nn j i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * K₀ := by
    intro j hj hjJ i hi hin
    obtain ⟨hroot, hgood, -, -, -, -, hy, hcapi, hgapi, hdet, hinv, hQ, hεi⟩ :=
      hNF i hin.le (hwin i hi)
    obtain ⟨hroot1, -⟩ := hNF (i + 1) hin (hwin (i + 1) (by omega))
    have hE := tsRow_stepAt hN hT h𝔪1 hY hVY hYV h𝔪V hlV hβV hρ' hρ'1 hρ'2 hmesh1 hball hball' hbr
      h𝔟 hQt hεm hin (hdraw i hin) hroot hgood hy hcapi hgapi hdet hinv hQ hεi hroot1 j hj hjJ x
    have hn := tsRow_noise (E := E) (cg := cg) (ρ := ρ) (m := m) (ω := ω) h𝔪 hin j x goodS
      (hgS i hin.le (hwin i hi)) hgood
    simp only at hE hn
    have hn' : nn j i = _ := hn
    rw [hn', ← sub_sub]
    refine hE.trans ?_
    -- the remainder
    obtain ⟨hv0, hvs, hdZ⟩ := tsRow_incr g ω (by positivity) (by rw [div_le_one h𝔪]; exact h𝔪1) hin
      (hdraw i hin)
    have hΔs := tsRow_step_le_mesh g hin
    have hrem := tsRow_rem hv0 hvs hΔs hmesh1 (norm_nonneg _) hdZ
    have hε3 : ((clData E (1 / 𝔪) m.im §P[i] §ν[i]).J 0 /
        (clData E (1 / 𝔪) m.im §P[i] §ν[i]).m) ^ (1 / 3 : ℝ) ≤ εm ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (tsEvent_eps_nonneg (by positivity) hY.le _ _) hεi (by norm_num)
    have hstep0 : 0 ≤ gridTime g (i + 1) - gridTime g i := by
      linarith only [htmono i (i + 1) (by omega)]
    have hCV : 0 ≤ C₁ * V ^ A₁ := mul_nonneg (by linarith only [hC₁]) (Real.rpow_nonneg hV0.le _)
    have hcw : 0 ≤ Cw * (1 + Real.log l) := mul_nonneg hCw.le (by linarith only [hlogl])
    have h1 := mul_le_mul_of_nonneg_left hε3 hcw
    have h2 := mul_le_mul_of_nonneg_left h1 hstep0
    have h3 := mul_le_mul_of_nonneg_left hrem hCV
    change _ ≤ (gridTime g (i + 1) - gridTime g i) *
      (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ) + 2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ))
    change (gridTime g (i + 1) - gridTime g i) * (Cw * (1 + Real.log l) * _) +
      C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤ _
    nlinarith only [h2, h3]
  -- the Duhamel bound
  have hΔ' : ∀ i, i₀ ≤ i → i < n → 0 ≤ gridTime g (i + 1) - gridTime g i ∧
      (J : ℝ) * (gridTime g (i + 1) - gridTime g i) ≤ 1 := by
    intro i _ hin
    have h1 := tsRow_step_le_mesh g hin
    have h0 : 0 ≤ gridTime g (i + 1) - gridTime g i := by
      linarith only [htmono i (i + 1) (by omega)]
    refine ⟨h0, le_trans ?_ hJmesh⟩
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J)
  have hRs : ∀ j, 1 ≤ j → j < J →
      ∑ k ∈ Finset.Ico i₀ n, (gridTime g (k + 1) - gridTime g k) * K₀ ≤ R := by
    intro _ _ _
    have e := Finset.sum_range_sub (fun k => gridTime g (i₀ + k)) (n - i₀)
    simp only [← add_assoc] at e
    rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range, e]
    rw [show i₀ + (n - i₀) = n by omega, add_zero, hT, hRdef]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht0 i₀]) hK₀0
  have h0 : ∀ j, 1 ≤ j → j < J → ‖(§D[i₀].Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 1 := by
    intro j _ _
    obtain ⟨-, -, hm0, hβ0, hy0, hrow, -⟩ := hNF i₀ hi₀n hi₀
    exact rowClean_pow_le_one _ hβ0 hm0 hy0 hrow j x
  have hb : ∀ i, i₀ ≤ i → i ≤ n → ‖(§D[i].Qd ^ J *ᵥ fun _ => 1) x‖ ≤ 3 * l * t ^ J :=
    fun i hi hin => hdim i hin (hwin i hi) J le_rfl
  have key := rowClean_duhamel J i₀ n hi₀n (gridTime g) (fun j i => (§D[i].Qd ^ j *ᵥ fun _ => 1) x)
    nn (fun _ i => (gridTime g (i + 1) - gridTime g i) * K₀) η (3 * l * t ^ J) R hΔ' hstep hNs
    hRs h0 hb hη hR0 j hj hjJ.le
  -- the decay from `s₀/2`
  have hexp : Real.exp (-(gridTime g n - gridTime g i₀) / 2) ≤ 2 * 𝔟 ^ (-(dExp / 4)) := by
    have e : 𝔟 ^ (-(dExp / 4)) = Real.exp (-(dExp * Real.log 𝔟) / 4) := by
      rw [Real.rpow_def_of_pos (by linarith only [h𝔟])]
      ring_nf
    rw [e, hT]
    calc Real.exp (-(dExp * Real.log 𝔟 - gridTime g i₀) / 2) ≤
        Real.exp (-(dExp * Real.log 𝔟) / 4 + g.mesh / 2) :=
          Real.exp_le_exp.2 (by linarith only [hti₀])
      _ = Real.exp (g.mesh / 2) * Real.exp (-(dExp * Real.log 𝔟) / 4) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 2 * Real.exp (-(dExp * Real.log 𝔟) / 4) :=
          mul_le_mul_of_nonneg_right hexpm (Real.exp_pos _).le
  have h2J : (0 : ℝ) ≤ 2 ^ J := by positivity
  have := mul_le_mul_of_nonneg_left hexp h2J
  linarith only [key, this, hfin']

end Window

/-! ### Large `𝔟` -/

section Large

open Filter Topology

/-- `K(1 + log b)³b^{−δ} ≤ 1` for large `b`. -/
private theorem tsRow_ev {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, K * (1 + Real.log b) ^ 3 * b ^ (-δ) ≤ 1 := by
  set c := (1 + 6 / δ) ^ 3 * K + 1 with hc
  have hc0 : 0 < c := by positivity
  have h1 := (tendsto_rpow_neg_atTop (show 0 < δ / 2 by linarith)).eventually
    (ge_mem_nhds (show (0 : ℝ) < c⁻¹ by positivity))
  filter_upwards [h1, eventually_ge_atTop 1] with b hb hb1
  have hb0 : 0 < b := by linarith
  have hlog : Real.log b ≤ b ^ (δ / 6) / (δ / 6) := Real.log_le_rpow_div hb0.le (by positivity)
  have hp : 1 ≤ b ^ (δ / 6) := Real.one_le_rpow hb1 (by positivity)
  have hl0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  have e6 : b ^ (δ / 6) / (δ / 6) = 6 / δ * b ^ (δ / 6) := by field_simp
  have h2 : 1 + Real.log b ≤ (1 + 6 / δ) * b ^ (δ / 6) := by
    rw [e6] at hlog
    nlinarith
  have h3 : (1 + Real.log b) ^ 3 ≤ (1 + 6 / δ) ^ 3 * b ^ (δ / 2) := by
    calc (1 + Real.log b) ^ 3 ≤ ((1 + 6 / δ) * b ^ (δ / 6)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) h2 3
      _ = (1 + 6 / δ) ^ 3 * (b ^ (δ / 6)) ^ 3 := mul_pow _ _ _
      _ = _ := by
          rw [← Real.rpow_natCast (b ^ (δ / 6)), ← Real.rpow_mul hb0.le]
          congr 2
          push_cast
          ring
  have e : b ^ (δ / 2) * b ^ (-δ) = b ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hb0]
    ring_nf
  have hK3 : 0 ≤ (1 + 6 / δ) ^ 3 * K := by positivity
  calc K * (1 + Real.log b) ^ 3 * b ^ (-δ) ≤ K * ((1 + 6 / δ) ^ 3 * b ^ (δ / 2)) * b ^ (-δ) := by
        gcongr
    _ = (1 + 6 / δ) ^ 3 * K * b ^ (-(δ / 2)) := by rw [← e]; ring
    _ ≤ (1 + 6 / δ) ^ 3 * K * c⁻¹ := mul_le_mul_of_nonneg_left hb hK3
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hc0]
        linarith

/-- From `6K(1 + log b)³b^{−(γ−β)} ≤ 1`: `K(1 + log b)³b^{−γ} ≤ b^{−β}/6`. -/
private theorem tsRow_piece {K γ β b : ℝ} (hb : 0 < b)
    (h : 6 * K * (1 + Real.log b) ^ 3 * b ^ (-(γ - β)) ≤ 1) :
    K * (1 + Real.log b) ^ 3 * b ^ (-γ) ≤ b ^ (-β) / 6 := by
  have e : b ^ (-γ) = b ^ (-β) * b ^ (-(γ - β)) := by
    rw [← Real.rpow_add hb]
    ring_nf
  have hp : 0 ≤ b ^ (-β) := (Real.rpow_pos_of_pos hb _).le
  rw [e]
  have : b ^ (-β) * (6 * K * (1 + Real.log b) ^ 3 * b ^ (-(γ - β))) ≤ b ^ (-β) * 1 :=
    mul_le_mul_of_nonneg_left h hp
  linarith

/-- `2L^{−e} < K⁻¹L^{−f}` for `L > 2K`, `L ≥ 1` and `e ≥ f + 1`. -/
private theorem tsRow_small {L K e f : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hKL : 2 * K < L)
    (hef : f + 1 ≤ e) : 2 * L ^ (-e) < K⁻¹ * L ^ (-f) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (-e) ≤ L ^ (-(f + 1)) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e1 : L ^ (-(f + 1)) = L ^ (-f) * L⁻¹ := by
    rw [neg_add, Real.rpow_add hL0, Real.rpow_neg_one]
  have hp : 0 < L ^ (-f) := Real.rpow_pos_of_pos hL0 _
  have h2 : 2 * L⁻¹ < K⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hL0, inv_mul_eq_div, lt_div_iff₀ hK]
    linarith
  calc 2 * L ^ (-e) ≤ 2 * (L ^ (-f) * L⁻¹) := by rw [← e1]; linarith
    _ = L ^ (-f) * (2 * L⁻¹) := by ring
    _ < L ^ (-f) * K⁻¹ := mul_lt_mul_of_pos_left h2 hp
    _ = _ := by ring

end Large

/-- The analytic row of §19.3, the triangular system (14.6) [wa:triangular]: on a history
with (19.4) [ts:flow] at every node, the start tests, (13.5) [cl:smooth], the primitive tests
and the clean tests on `[s₀/2, s₀]`, the powers `u_j = 𝒬^j1` satisfy `‖u_j‖_∞ ≤ 𝔟^{−d/150}`
at `s₀` for every `j ≥ 1`. -/
theorem ts_row (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL Ab aρ : ℝ, 7 ≤ CL → 1 ≤ Ab → 19 ≤ aρ →
    ∃ jstar : ℕ, ∀ Ca : ℝ, 0 < Ca → ∀ jmax : ℕ, jstar ≤ jmax →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ ω : GridSpace (Site L) n Ωs, n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω →
      (∀ k : ℕ, k ≤ n → TsFlowAt (tsDk E 𝔪 ρ m g ω k)
        (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m (gridTime g k) 𝔪 𝔟 Ca
        (bSum g (tsDk E 𝔪 ρ m g ω) k)) →
      ω ∈ startTests E 𝔪 𝔟 ρ jmax m g →
      (∀ k : ℕ, k ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k →
        SmoothSplit (tsDk E 𝔪 ρ m g ω k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))) →
      (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ →
        LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω k₁ k₂) →
      ω ∈ tsCleanTests (l := L) (Ωs := Ωs) E 𝔪 𝔟 c ρ jmax m g →
      ∀ j : ℕ, 1 ≤ j → ∀ x : Site L,
        ‖((tsDk E 𝔪 ρ m g ω n).Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)) := by
  intro CL Ab aρ hCL hAb haρ
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hd1 : (dExp : ℝ) ≤ 1 := by norm_num [dExp]
  have hd2 : (dExp : ℝ) = 1e-10 := rfl
  set AB := Ab * CL with hABdef
  have hAB : 1 ≤ AB := by nlinarith
  set J : ℕ := ⌈4000 * (AB + 1) / dExp⌉₊ + 2 with hJdef
  refine ⟨J, ?_⟩
  intro Ca hCa jmax hJm
  set C₀ := max Ca 1 with hC₀def
  have hC₀ : 1 ≤ C₀ := le_max_right _ _
  obtain ⟨C₁, A₁, Cw, hC₁, hA₁, hCw, hNode⟩ := tsRow_node C₀ hC₀ J
  set Ag := 12 * (2 * A₁ + aρ + 40) with hAgdef
  set β : ℝ := dExp / 150 with hβdef
  have hβ : β ≤ 1 / 100 := by rw [hβdef, hd2]; norm_num
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  -- the conditions for large `𝔟`
  have hE := (tsRow_ev (K := 6 * 2 ^ (J + 1)) (δ := dExp / 4 - β) (by positivity)
      (by rw [hβdef]; linarith)).and <|
    (tsRow_ev (K := 6 * 3) (δ := 1 - β) (by norm_num) (by linarith)).and <|
    (tsRow_ev (K := 6 * (2 * J)) (δ := dExp / 100 - β) (by positivity)
      (by rw [hβdef]; linarith)).and <|
    (tsRow_ev (K := 6 * (4 * J)) (δ := 1 - β) (by positivity) (by linarith)).and <|
    (tsRow_ev (K := 6 * (2 * J * Cw * AB)) (δ := 33 / 100 - β) (by positivity) (by linarith)).and <|
    (tsRow_ev (K := 6 * (4 * J * C₁)) (δ := 1 - β) (by positivity) (by linarith)).and <|
    (tsRow_ev (K := 4) (δ := dExp / 4000) (by norm_num) (by positivity)).and <|
    Filter.eventually_ge_atTop 2
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.1 hE
  -- the conditions for large `𝔪`
  obtain ⟨𝔪f, -, hfr⟩ := tsRow_frame κ c C hκ.1 hc hC
  obtain ⟨𝔪B, -, hBr⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  refine ⟨Ag, max (max 𝔪f (max 𝔪B (b₁ ^ Ab)))
    (max (max 4 (J : ℝ)) (max (2000 * C₀ * C₁ + 1) (2 * (1000 * C₀) ^ 2 + 1))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hLe hl1 hl2 E hE m hm hF n Ωs _ g hTg hmesh ρ ω hstop hflow hω2
    hsm _ hω3
  have h𝔪f : 𝔪f ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪B' : 𝔪B ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪b₁ : b₁ ^ Ab ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪4 : 4 ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪J : (J : ℝ) ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪C1 : 2000 * C₀ * C₁ + 1 ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪C2 : 2 * (1000 * C₀) ^ 2 + 1 ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  -- `𝔟 ≥ b₁`
  have hAb0 : 0 < Ab := by linarith
  have hb₁2 : 2 ≤ b₁ := (hb₁ b₁ le_rfl).2.2.2.2.2.2.2
  have h𝔟b : b₁ ≤ 𝔟 := by
    have h1 : (b₁ ^ Ab) ^ (1 / Ab) ≤ 𝔪 ^ (1 / Ab) :=
      Real.rpow_le_rpow (by positivity) h𝔪b₁ (by positivity)
    have h2 : 𝔪 ^ (1 / Ab) ≤ (𝔟 ^ Ab) ^ (1 / Ab) :=
      Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by positivity)
    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hAb0.ne', Real.rpow_one] at h1
    rw [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel hAb0.ne', Real.rpow_one] at h2
    linarith
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6, hQ7, h𝔟2'⟩ := hb₁ 𝔟 h𝔟b
  have h𝔟1 : 1 < 𝔟 := by linarith
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟1
  -- the frame
  obtain ⟨h𝔪2, hframe, hcY, hY𝔪, hc3, hmn, hfield, hs₀⟩ := hfr 𝔪 𝔟 h𝔪f h𝔟0 h𝔟2 l E hE m hm hF
  have hY : 0 < m.im := hc.trans_le hcY
  have hT : gridTime g n = dExp * Real.log 𝔟 := by
    rw [← hTg]
    simp only [gridTime, min_self]
    rfl
  -- the sizes
  have h𝔪l : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl1
  set L : ℝ := (l : ℝ) ^ 2 with hLdef
  have hl1' : (1 : ℝ) ≤ l := by linarith
  have hlL : (l : ℝ) ≤ L := le_self_pow₀ hl1' (by norm_num)
  have h𝔪L : 𝔪 ≤ L := h𝔪l.trans hlL
  have hL4 : 4 ≤ L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hL0 : (0 : ℝ) < L := by linarith only [hL4]
  set V : ℝ := L ^ 4 with hVdef
  have hLV : L ≤ V := le_self_pow₀ hL1 (by norm_num)
  have hV0 : 0 < V := by linarith only [hLV, hL4]
  have hbr : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 →
      p.2 ≤ dExp * Real.log 𝔟 → comparisonNode_margin E 𝔪 c m p ν₀ →
      ∀ᶠ Z in nhds p.1, (contStep E (1 / 𝔪) ρ (Z, p.2) ν₀).isSome := by
    intro p ν₀ hp0 hpT hmarg
    obtain ⟨-, -, hU, -⟩ := hBr 𝔪 h𝔪B' 𝔪 l hLe hl1 hl2 E m hframe p ν₀ hp0 (hpT.trans hs₀)
      (tsEvent_margin_ts hmarg)
    have hc : 0 < min 1 c := lt_min one_pos hc
    have hr : 0 < 1 / (1000 * (4 / min 1 c)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) *
        ((l : ℝ) ^ 2) ^ (-aρ) := by
      have : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
      have := Real.rpow_pos_of_pos this (-18 : ℝ)
      have := Real.rpow_pos_of_pos this (-aρ)
      positivity
    filter_upwards [Metric.ball_mem_nhds p.1 hr] with Z hZ
    refine hU (Z, p.2) ?_
    rw [Metric.mem_ball, dist_eq_norm] at hZ
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, add_zero]
    exact hZ
  -- the radius
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [haρ])
  have hV18 : 0 < V ^ (-18 : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hV18' : V ^ (-18 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hLV, hL4]) (by norm_num)
  have hC₀0 : 0 < C₀ := by linarith only [hC₀]
  have hκ₀ : 0 < 1 / (1000 * C₀) * V ^ (-18 : ℝ) := by positivity
  have hc1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 := by
    have : 1 / (1000 * C₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hC₀]
    calc 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 * 1 :=
          mul_le_mul this hV18' hV18.le (by norm_num)
      _ = 1 := one_mul 1
  set ρ' : ℝ := ρ * (1 / (1000 * C₀) * V ^ (-18 : ℝ)) with hρ'def
  have hρ' : 0 < ρ' := mul_pos hρ0 hκ₀
  have hρ'1 : ρ' ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) := by
    calc ρ' ≤ 1 * (1 / (1000 * C₀) * V ^ (-18 : ℝ)) := mul_le_mul_of_nonneg_right hρ1 hκ₀.le
      _ = _ := one_mul _
  have hρ'2 : ρ' ≤ ρ := mul_le_of_le_one_right hρ0.le hc1
  -- the mesh
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hmeshL : g.mesh ≤ L ^ (-Ag) := hmesh
  have hAg1 : 1 ≤ Ag := by rw [hAgdef]; linarith only [hA₁, haρ]
  have hmL : g.mesh ≤ L⁻¹ := by
    refine hmeshL.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hAg1])
  have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hmesh1 : g.mesh ≤ 1 := hmL.trans hLinv
  have hJmesh : (J : ℝ) * g.mesh ≤ 1 := by
    calc (J : ℝ) * g.mesh ≤ L * L⁻¹ :=
          mul_le_mul (h𝔪J.trans h𝔪L) hmL hmesh0 hL0.le
      _ = 1 := mul_inv_cancel₀ hL0.ne'
  have hexpm : Real.exp (g.mesh / 2) ≤ 2 := by
    have h1 : g.mesh / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith only [this, hmesh1]
    calc Real.exp (g.mesh / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 := Real.exp_log (by norm_num)
  have hm512 : g.mesh ^ (5 / 12 : ℝ) ≤ L ^ (-(Ag * (5 / 12))) := by
    calc g.mesh ^ (5 / 12 : ℝ) ≤ (L ^ (-Ag)) ^ (5 / 12 : ℝ) :=
          Real.rpow_le_rpow hmesh0 hmeshL (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hL0.le]; ring_nf
  have hVL : ∀ z : ℝ, z ≤ 0 → (L ^ 4) ^ z ≤ V ^ z := fun z hz =>
    le_rfl
  have hL3 : ∀ z : ℝ, (L ^ 4) ^ z = L ^ (4 * z) := fun z => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hball : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / C₁ * V ^ (-A₁) * ρ' := by
    have hK : 0 < C₁ * (1000 * C₀) := by positivity
    have h1 := tsRow_small (e := Ag * (5 / 12)) (f := 4 * A₁ + aρ + 72) hL1 hK
      (by linarith only [h𝔪C1, h𝔪L]) (by rw [hAgdef]; linarith only [hA₁, haρ])
    have e1 : L ^ (-(4 * A₁ + aρ + 72)) = (L ^ 4) ^ (-A₁) * ρ * (L ^ 4) ^ (-18 : ℝ) := by
      rw [hL3, hL3]
      change _ = L ^ (4 * -A₁) * L ^ (-aρ) * L ^ (4 * (-18 : ℝ))
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h2 : (L ^ 4) ^ (-A₁) * ρ * (L ^ 4) ^ (-18 : ℝ) ≤ V ^ (-A₁) * ρ * V ^ (-18 : ℝ) := by
      have a1 := hVL (-A₁) (by linarith only [hA₁])
      have a2 := hVL (-18) (by norm_num)
      have p1 : 0 ≤ (L ^ 4) ^ (-A₁) := Real.rpow_nonneg (by positivity) _
      have p2 : 0 ≤ (L ^ 4) ^ (-18 : ℝ) := Real.rpow_nonneg (by positivity) _
      have p3 : 0 ≤ V ^ (-A₁) := Real.rpow_nonneg hV0.le _
      gcongr
    have e2 : 1 / C₁ * V ^ (-A₁) * ρ' =
        (C₁ * (1000 * C₀))⁻¹ * (V ^ (-A₁) * ρ * V ^ (-18 : ℝ)) := by
      rw [hρ'def]
      field_simp
    rw [e2]
    calc 2 * g.mesh ^ (5 / 12 : ℝ) ≤ 2 * L ^ (-(Ag * (5 / 12))) := by linarith only [hm512]
      _ < (C₁ * (1000 * C₀))⁻¹ * L ^ (-(4 * A₁ + aρ + 72)) := h1
      _ ≤ _ := by
          rw [e1]
  have hball' : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ' := by
    have hK : 0 < (1000 * C₀) ^ 2 := by positivity
    have h1 := tsRow_small (e := Ag * (5 / 12)) (f := aρ + 144) hL1 hK
      (by linarith only [h𝔪C2, h𝔪L]) (by rw [hAgdef]; linarith only [hA₁, haρ])
    have e1 : L ^ (-(aρ + 144)) = (L ^ 4) ^ (-18 : ℝ) * ρ * (L ^ 4) ^ (-18 : ℝ) := by
      rw [hL3]
      change _ = L ^ (4 * (-18 : ℝ)) * L ^ (-aρ) * L ^ (4 * (-18 : ℝ))
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h2 : (L ^ 4) ^ (-18 : ℝ) * ρ * (L ^ 4) ^ (-18 : ℝ) ≤
        V ^ (-18 : ℝ) * ρ * V ^ (-18 : ℝ) := by
      have a2 := hVL (-18) (by norm_num)
      have p2 : 0 ≤ (L ^ 4) ^ (-18 : ℝ) := Real.rpow_nonneg (by positivity) _
      gcongr
    have e2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ' =
        ((1000 * C₀) ^ 2)⁻¹ * (V ^ (-18 : ℝ) * ρ * V ^ (-18 : ℝ)) := by
      rw [hρ'def]
      field_simp
    rw [e2]
    calc 2 * g.mesh ^ (5 / 12 : ℝ) ≤ 2 * L ^ (-(Ag * (5 / 12))) := by linarith only [hm512]
      _ < ((1000 * C₀) ^ 2)⁻¹ * L ^ (-(aρ + 144)) := h1
      _ ≤ _ := by
          rw [e1]
  -- the sizes at the nodes
  have hYV : m.im ≤ V := by linarith only [hY𝔪, h𝔪L, hLV]
  have h𝔪V : 𝔪 ≤ V := by linarith only [h𝔪L, hLV]
  have hexps₀ : Real.exp (dExp * Real.log 𝔟) ≤ 𝔟 := by
    calc Real.exp (dExp * Real.log 𝔟) ≤ Real.exp (Real.log 𝔟) :=
          Real.exp_le_exp.2 (by
            have := mul_le_mul_of_nonneg_right hd1 hlog𝔟.le
            linarith only [this])
      _ = 𝔟 := Real.exp_log h𝔟0
  have hβV : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ V := by
    have h1 : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ 𝔪 * (2 * 𝔪) :=
      mul_le_mul_of_nonneg_left (hexps₀.trans h𝔟2) h𝔪0.le
    have h2 : 𝔪 * 𝔪 ≤ L * L := mul_le_mul h𝔪L h𝔪L h𝔪0.le hL0.le
    calc 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ 𝔪 * (2 * 𝔪) := h1
      _ = 2 * (𝔪 * 𝔪) := by ring
      _ ≤ 2 * (L * L) := by linarith only [h2]
      _ = 2 * L ^ 2 := by ring
      _ ≤ L ^ 2 * L ^ 2 := by
        have h3 := pow_le_pow_left₀ (by norm_num) hL4 2
        exact mul_le_mul_of_nonneg_right (by linarith only [h3]) (sq_nonneg L)
      _ = V := by rw [hVdef]; ring
  have hVY : V⁻¹ ≤ m.im := by
    refine le_trans ?_ hcY
    rw [inv_le_comm₀ hV0 hc]
    have h1 : c⁻¹ ≤ 𝔪 ⊔ 1 := by
      rcases le_total 1 c with h | h
      · exact (inv_le_one_of_one_le₀ h).trans (le_max_right _ _)
      · refine le_trans ?_ (le_max_left _ _)
        rw [inv_le_iff_one_le_mul₀ hc]
        have h2 : c ^ 3 ≤ c := pow_le_of_le_one hc.le h (by norm_num)
        linarith only [hc3, mul_le_mul_of_nonneg_right h2 h𝔪0.le]
    refine h1.trans (max_le h𝔪V ?_)
    linarith only [h𝔪V, h𝔪1]
  -- powers of `𝔟`
  have hrp : ∀ z : ℝ, 𝔟 ^ z = Real.exp (Real.log 𝔟 * z) := fun z => Real.rpow_def_of_pos h𝔟0 z
  have hpow0 : ∀ z : ℝ, 0 ≤ 𝔟 ^ z := fun z => Real.rpow_nonneg h𝔟0.le z
  have hmono : ∀ y z : ℝ, y ≤ z → 𝔟 ^ y ≤ 𝔟 ^ z := fun y z h =>
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le h
  set lb := 1 + Real.log 𝔟 with hlb
  have hlb1 : 1 ≤ lb := by linarith only [hlog𝔟]
  have hlb3 : 1 ≤ lb ^ 3 := one_le_pow₀ hlb1
  have hlog𝔪𝔟 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have hinv𝔟 : 𝔪⁻¹ ≤ 2 * 𝔟 ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ h𝔟0, ← div_eq_inv_mul,
      div_le_iff₀ h𝔪0]
    linarith only [h𝔟2]
  -- the error level
  set εm : ℝ := 𝔪 ^ (-(0.99 : ℝ)) with hεmdef
  have hεm : εm ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num)
  have hε3 : εm ^ (1 / 3 : ℝ) ≤ 2 * 𝔟 ^ (-(33 / 100 : ℝ)) := by
    have e1 : εm ^ (1 / 3 : ℝ) = 𝔪 ^ (-(33 / 100 : ℝ)) := by
      rw [hεmdef, ← Real.rpow_mul h𝔪0.le]
      norm_num
    have h1 : 𝔪 ^ (-(33 / 100 : ℝ)) ≤ (𝔟 / 2) ^ (-(33 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [h𝔟0]) (by linarith only [h𝔟2]) (by norm_num)
    have h2 : (𝔟 / 2) ^ (-(33 / 100 : ℝ)) = 2 ^ (33 / 100 : ℝ) * 𝔟 ^ (-(33 / 100 : ℝ)) := by
      rw [Real.div_rpow h𝔟0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    have h3 : (2 : ℝ) ^ (33 / 100 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (33 / 100 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [e1]
    refine h1.trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_right h3 (hpow0 _)
  have hQt : 𝔟 ^ (-(dExp / 4000)) ≤ 1 / 4 := by
    have := le_mul_of_one_le_left (hpow0 (-(dExp / 4000))) hlb3
    linarith only [this, hQ7]
  -- the final bound, piece by piece
  set u := 𝔟 ^ (-β) with hu
  have hm1 : ∀ x : ℝ, 0 ≤ x → x ≤ lb ^ 3 * x := fun x hx => le_mul_of_one_le_left hx hlb3
  have hq1 : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) ≤ u / 6 := by
    have h := tsRow_piece (K := 2 ^ (J + 1)) (γ := dExp / 4) (β := β) h𝔟0 hP1
    have := hm1 _ (hpow0 (-(dExp / 4)))
    have e : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) = 2 ^ (J + 1) * 𝔟 ^ (-(dExp / 4)) := by ring
    rw [e]
    calc 2 ^ (J + 1) * 𝔟 ^ (-(dExp / 4)) ≤ 2 ^ (J + 1) * (lb ^ 3 * 𝔟 ^ (-(dExp / 4))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ (J + 1) * lb ^ 3 * 𝔟 ^ (-(dExp / 4)) := by ring
      _ ≤ _ := h
  have hq2 : 3 * l * (𝔟 ^ (-(dExp / 4000))) ^ J ≤ u / 6 := by
    have h := tsRow_piece (K := 3) (γ := 1) (β := β) h𝔟0 hP2
    have hJc : (4000 * (AB + 1) / dExp : ℝ) ≤ J := by
      have := Nat.le_ceil (4000 * (AB + 1) / dExp)
      rw [hJdef]
      push_cast
      linarith only [this]
    have hJ4 : AB + 1 ≤ dExp / 4000 * J := by
      have := mul_le_mul_of_nonneg_left hJc (show 0 ≤ dExp / 4000 by positivity)
      have e : dExp / 4000 * (4000 * (AB + 1) / dExp) = AB + 1 := by field_simp
      linarith only [this, e]
    have hl𝔟 : (l : ℝ) ≤ 𝔟 ^ AB := by
      refine hl2.trans ?_
      calc 𝔪 ^ CL ≤ (𝔟 ^ Ab) ^ CL :=
            Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith only [hCL])
        _ = 𝔟 ^ AB := by rw [← Real.rpow_mul h𝔟0.le]
    have e : (𝔟 ^ (-(dExp / 4000))) ^ J = 𝔟 ^ (-(dExp / 4000 * J)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
      ring_nf
    rw [e]
    have h1 : (l : ℝ) * 𝔟 ^ (-(dExp / 4000 * J)) ≤ 𝔟 ^ (-1 : ℝ) := by
      calc (l : ℝ) * 𝔟 ^ (-(dExp / 4000 * J)) ≤ 𝔟 ^ AB * 𝔟 ^ (-(dExp / 4000 * J)) :=
            mul_le_mul_of_nonneg_right hl𝔟 (hpow0 _)
        _ = 𝔟 ^ (AB + -(dExp / 4000 * J)) := (Real.rpow_add h𝔟0 _ _).symm
        _ ≤ 𝔟 ^ (-1 : ℝ) := hmono _ _ (by linarith only [hJ4])
    have := hm1 _ (hpow0 (-1 : ℝ))
    calc 3 * l * 𝔟 ^ (-(dExp / 4000 * J)) = 3 * ((l : ℝ) * 𝔟 ^ (-(dExp / 4000 * J))) := by ring
      _ ≤ 3 * (lb ^ 3 * 𝔟 ^ (-1 : ℝ)) := by linarith only [h1, this]
      _ = 3 * lb ^ 3 * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ _ := h
  have hq3 : J * (2 * 𝔟 ^ (-(dExp / 100))) ≤ u / 6 := by
    have h := tsRow_piece (K := 2 * J) (γ := dExp / 100) (β := β) h𝔟0 hP3
    have := mul_le_mul_of_nonneg_left (hm1 _ (hpow0 (-(dExp / 100)))) (show 0 ≤ 2 * (J : ℝ) by
      positivity)
    calc (J : ℝ) * (2 * 𝔟 ^ (-(dExp / 100))) = 2 * J * 𝔟 ^ (-(dExp / 100)) := by ring
      _ ≤ 2 * J * (lb ^ 3 * 𝔟 ^ (-(dExp / 100))) := this
      _ = 2 * J * lb ^ 3 * 𝔟 ^ (-(dExp / 100)) := by ring
      _ ≤ _ := h
  have hL𝔟 : L⁻¹ ≤ 2 * 𝔟 ^ (-1 : ℝ) := (inv_anti₀ h𝔪0 h𝔪L).trans hinv𝔟
  have hq4 : J * (2 * L ^ (-(4 : ℝ))) ≤ u / 6 := by
    have h := tsRow_piece (K := 4 * J) (γ := 1) (β := β) h𝔟0 hP4
    have h1 : L ^ (-(4 : ℝ)) ≤ L⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hL𝔟) (show 0 ≤ 2 * (J : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hm1 _ (hpow0 (-1 : ℝ))) (show 0 ≤ 4 * (J : ℝ) by
      positivity)
    calc (J : ℝ) * (2 * L ^ (-(4 : ℝ))) = 2 * J * L ^ (-(4 : ℝ)) := by ring
      _ ≤ 2 * J * (2 * 𝔟 ^ (-1 : ℝ)) := h2
      _ = 4 * J * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ 4 * J * (lb ^ 3 * 𝔟 ^ (-1 : ℝ)) := h3
      _ = 4 * J * lb ^ 3 * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ _ := h
  have hs₀lb : dExp * Real.log 𝔟 ≤ lb := by
    have := mul_le_mul_of_nonneg_right hd1 hlog𝔟.le
    linarith only [this, hlb]
  have hs₀0 : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg hd.le hlog𝔟.le
  have hq5 : J * (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ))) ≤ u / 6 := by
    have h := tsRow_piece (K := 2 * J * Cw * AB) (γ := 33 / 100) (β := β) h𝔟0 hP5
    have hlogl : 1 + Real.log l ≤ AB * lb := by
      have a1 : Real.log l ≤ AB * Real.log 𝔟 := by
        rw [← Real.log_rpow h𝔟0]
        refine Real.log_le_log (by linarith only [hl1']) (hl2.trans ?_)
        calc 𝔪 ^ CL ≤ (𝔟 ^ Ab) ^ CL :=
              Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith only [hCL])
          _ = 𝔟 ^ AB := by rw [← Real.rpow_mul h𝔟0.le]
      rw [hlb, mul_add, mul_one]
      linarith only [a1, hAB]
    have a3 := hpow0 (-(33 / 100 : ℝ))
    have a4 : 0 ≤ εm ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Real.rpow_nonneg h𝔪0.le _) _
    have hlogl0 : 0 ≤ 1 + Real.log l := by
      have := Real.log_natCast_nonneg l
      linarith only [this]
    have hAB0 : 0 ≤ AB := by linarith only [hAB]
    have h6 : lb ^ 2 ≤ lb ^ 3 := pow_le_pow_right₀ hlb1 (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * J * Cw * AB * 𝔟 ^ (-(33 / 100 : ℝ)) by
      positivity)
    calc (J : ℝ) * (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ))) ≤
        J * (lb * (Cw * (AB * lb) * (2 * 𝔟 ^ (-(33 / 100 : ℝ))))) := by gcongr
      _ = 2 * J * Cw * AB * 𝔟 ^ (-(33 / 100 : ℝ)) * lb ^ 2 := by ring
      _ ≤ 2 * J * Cw * AB * 𝔟 ^ (-(33 / 100 : ℝ)) * lb ^ 3 := h7
      _ = 2 * J * Cw * AB * lb ^ 3 * 𝔟 ^ (-(33 / 100 : ℝ)) := by ring
      _ ≤ _ := h
  have hq6 : J * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) ≤ u / 6 := by
    have h := tsRow_piece (K := 4 * J * C₁) (γ := 1) (β := β) h𝔟0 hP6
    have h1 : V ^ A₁ ≤ L ^ (4 * A₁) := by
      rw [← hL3]
    have h2 : g.mesh ^ (1 / 4 : ℝ) ≤ L ^ (-(Ag * (1 / 4))) := by
      calc g.mesh ^ (1 / 4 : ℝ) ≤ (L ^ (-Ag)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hmesh0 hmeshL (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hL0.le]; ring_nf
    have h3 : V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) ≤ L⁻¹ := by
      calc V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) ≤ L ^ (4 * A₁) * L ^ (-(Ag * (1 / 4))) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hmesh0 _) (Real.rpow_nonneg hL0.le _)
        _ = L ^ (4 * A₁ + -(Ag * (1 / 4))) := (Real.rpow_add hL0 _ _).symm
        _ ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1
            (by rw [hAgdef]; linarith only [hA₁, haρ])
        _ = L⁻¹ := Real.rpow_neg_one L
    have hVm0 : 0 ≤ V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hV0.le _) (Real.rpow_nonneg hmesh0 _)
    have h4 : V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟) ≤
        2 * 𝔟 ^ (-1 : ℝ) * lb :=
      mul_le_mul (h3.trans hL𝔟) hs₀lb hs₀0 (by have := hpow0 (-1 : ℝ); positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * C₁ * (J : ℝ) by positivity)
    have h6 : lb ≤ lb ^ 3 := le_self_pow₀ hlb1 (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6
      (show 0 ≤ 4 * J * C₁ * 𝔟 ^ (-1 : ℝ) by have := hpow0 (-1 : ℝ); positivity)
    calc (J : ℝ) * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) =
        2 * C₁ * J * (V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) := by ring
      _ ≤ 2 * C₁ * J * (2 * 𝔟 ^ (-1 : ℝ) * lb) := h5
      _ = 4 * J * C₁ * 𝔟 ^ (-1 : ℝ) * lb := by ring
      _ ≤ 4 * J * C₁ * 𝔟 ^ (-1 : ℝ) * lb ^ 3 := h7
      _ = 4 * J * C₁ * lb ^ 3 * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ _ := h
  have hfin : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) + 3 * l * (𝔟 ^ (-(dExp / 4000))) ^ J +
      J * (2 * (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) +
        (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ)) +
          2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟))) ≤
        𝔟 ^ (-(dExp / 150)) := by
    change _ ≤ u
    rw [← hLdef]
    have e : (J : ℝ) * (2 * (𝔟 ^ (-(dExp / 100)) + L ^ (-(4 : ℝ))) +
        (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ)) +
          2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟))) =
        J * (2 * 𝔟 ^ (-(dExp / 100))) + J * (2 * L ^ (-(4 : ℝ))) +
          J * (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ))) +
          J * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) := by ring
    rw [e]
    linarith only [hq1, hq2, hq3, hq4, hq5, hq6]
  -- the nodes
  have hTs := (tsNodeStop_isStopIdx (Ωs := Ωs) true E 𝔪 𝔟 c ρ m g).2 ω
  have hNF := fun (i : ℕ) (hi : i ≤ n) (hti : dExp * Real.log 𝔟 / 2 ≤ gridTime g i) =>
    have hN := hTs.1 i (lt_of_le_of_lt hi hstop)
    have hti' : gridTime g i ≤ dExp * Real.log 𝔟 := (tsEvent_time_mono g hi).trans_eq hT
    tsRow_nodeFacts (C₀ := C₀) h𝔪2 hc hcY hY𝔪 hc3 hmn hfield hl1 hm hF.1 hframe.2.2.2.2.2 hCa
      (le_max_left _ _) (((Real.exp_le_exp.2 hti').trans hexps₀).trans h𝔟2) ⟨hN.1, hN.2.2.2 rfl⟩
      (hflow i hi) (hsm i hi hti)
  exact tsRow_window (V := V) (ρ' := ρ') (εm := εm) (hNode l) hω2 hω3 hT h𝔪1 h𝔟1 hY hVY hYV
    h𝔪V hLV hβV hNF hC₁ hCw hρ' hρ'1 hρ'2 hmesh1 hball hball' hbr hQt hεm hJm hJmesh hexpm hfin

end Anderson2D.PathWarm
