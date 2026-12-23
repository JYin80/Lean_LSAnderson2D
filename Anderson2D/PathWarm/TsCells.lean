module

public import Anderson2D.PathWarm.Free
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
# Cells and the injection bound on the transition window

The transition-window forms of (13.40) [cl:cells] and of the second bound of (13.15) [cl:inj]
used in §19.3 for the smoothing of Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Circulant matrices, the free data and the reference flow -/

private theorem tsc_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem tsc_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem tsc_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem tsc_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem tsc_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem tsc_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem tsc_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem tsc_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem tsc_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [tsc_phase_negk, tsc_phase_neg]
      _ = phase l x (k + -k') := by
          rw [tsc_phase_comm k, tsc_phase_comm (-k'), tsc_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, tsc_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem tsc_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, tsc_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem tsc_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, tsc_phase_add, tsc_phase_neg]

private theorem tsc_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    tsc_phase_neg]

private theorem tsc_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← tsc_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, tsc_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem tsc_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [tsc_ker_real σ hσ, tsc_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem tsc_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem tsc_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, tsc_circ_map σ hσ, tsc_circ_map τ hτ, tsc_circ_map _ (tsc_even_mul hσ hτ)]
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  rw [smul_mul_smul_comm]
  have e : (inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l *
      ((inverse_W l)ᴴ * diagonal (fun k => (τ k : ℂ)) * inverse_W l) =
      ((l : ℂ) ^ 2) • ((inverse_W l)ᴴ * diagonal (fun k => ((σ * τ) k : ℂ)) * inverse_W l) := by
    have hd : diagonal (fun k => (σ k : ℂ)) * diagonal (fun k => (τ k : ℂ)) =
        diagonal (fun k => ((σ * τ) k : ℂ)) := by
      rw [diagonal_mul_diagonal]
      simp
    calc _ = (inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * (inverse_W l * (inverse_W l)ᴴ) *
          diagonal (fun k => (τ k : ℂ)) * inverse_W l := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [tsc_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem tsc_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => tsc_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem tsc_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem tsc_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), tsc_card,
    tsc_Nc]
  simp only [↓reduceIte, tsc_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem tsc_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem tsc_circ_smul (c : ℝ) (σ : Site l → ℝ) :
    inverse_circ (c • σ) = c • inverse_circ σ := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  rw [show (∑ k, (c : ℂ) * (σ k : ℂ) * phase l k (a - b)) =
      (c : ℂ) * ∑ k, (σ k : ℂ) * phase l k (a - b) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring]
  rw [mul_left_comm, Complex.re_ofReal_mul]

private theorem tsc_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := tsc_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem tsc_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [tsc_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (tsc_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem tsc_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, tsc_constProj, ← hδ, ← tsc_circ_add, tsc_circ_inv _ hse hs, ← tsc_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem tsc_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, tsc_constProj, ← tsc_circ_one, ← tsc_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem tsc_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem tsc_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, tsc_ker_sub, Finset.sum_mul]
    rw [tsc_sum3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hre := congrArg Complex.re hS
  simp only [Complex.mul_conj', Complex.re_sum] at hre
  have e1 : ∀ k, ((σ k : ℂ) * ((‖∑ x, (f x : ℂ) * phase l k x‖ : ℂ) ^ 2)).re =
      σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := fun k => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [e1] at hre
  have e2 : ((l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b).re =
      (l : ℝ) ^ 2 * (f ⬝ᵥ (inverse_circ σ *ᵥ f)) := by
    rw [show ((l : ℂ) ^ 2) = (((l : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, dotProduct, mulVec, inverse_circ, of_apply, Finset.mul_sum,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2] at hre
  rw [hre]
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem tsc_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [tsc_phase_negk, dispersion_neg]

private theorem tsc_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← tsc_F_neg z (a - b)]
  simp [freeKernel]

private theorem tsc_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← tsc_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [tsc_F_neg]

private theorem tsc_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := tsc_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, tsc_phase_negk, tsc_phase_neg]
  rw [h2, Complex.conj_re]

private theorem tsc_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
    ((l : ℂ) ^ 2)⁻¹ * ∑ k, freePhat l γ z k * phase l k y =
      ((γ * ‖freeKernel l z 0 y‖ ^ 2 : ℝ) : ℂ) := by
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [freePhat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ x : Site l, ∑ k, ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) * phase l k x *
      phase l k y = ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) *
        (if x + y = 0 then (l : ℂ) ^ 2 else 0) := by
    intro x
    rw [← phase_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← tsc_phase_add, tsc_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), tsc_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem tsc_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, tsc_Phat_real, tsc_Phat_inv, Complex.ofReal_re]
  rw [tsc_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem tsc_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  have hzim : z.im = γ * Y := by simp [hz, hYdef]
  have hpen : fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m) = hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, Real.exp_neg, Real.exp_zero, inv_one, mul_one]
    ext a b
    by_cases h : a = b
    · subst h; simp [hz]; ring
    · simp [h, hz]
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z (by rw [hzim]; positivity))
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
  rw [hsplit, tsc_circ_smul, tsc_circ_sub, tsc_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, tsc_circ_Phat, RespData.Lap, Matrix.sub_apply,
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

/-! ### The reference flow as circulants -/

/-- `U_s` and `𝓛̄_s` of (13.1) when `𝓛₀` is the circulant of `c₀A`, `A₀ = 0`, `A > 0` off zero. -/
private theorem tsc_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, tsc_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), tsc_offConst, ← tsc_circ_smul,
      ← tsc_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, tsc_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem tsc_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem tsc_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases tsc_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem tsc_sum_val (F : ℕ → ℝ) : ∑ j : ZMod l, F j.val = ∑ d ∈ Finset.range l, F d := by
  obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  subst hn
  exact Fin.sum_univ_eq_sum_range F (n + 1)

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem tsc_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases tsc_cd_eq j with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hd, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hd, e.symm⟩)
  rw [Finset.sum_boole]
  have hc : ((Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R).card : ℝ) ≤
      S.card := by exact_mod_cast Finset.card_le_card hsub
  have hS2 : (S.card : ℝ) ≤ 2 * (⌊R⌋₊ + 1) := by
    have := Finset.card_union_le ((Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)))
      ((Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)))
    have h1 := Finset.card_image_le (s := Finset.range (⌊R⌋₊ + 1)) (f := fun d : ℕ => (d : ZMod l))
    have h2 := Finset.card_image_le (s := Finset.range (⌊R⌋₊ + 1))
      (f := fun d : ℕ => -(d : ZMod l))
    simp only [Finset.card_range] at h1 h2
    have : S.card ≤ 2 * (⌊R⌋₊ + 1) := by rw [hS]; omega
    exact_mod_cast this
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  linarith

/-- Parseval: `Σ_k |f̂_k|² = l² Σ_x f_x²`. -/
private theorem tsc_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := tsc_quad (fun _ => (1 : ℝ)) f
  rw [tsc_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (tsc_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem tsc_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (tsc_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (tsc_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem tsc_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [tsc_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, tsc_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-! ### Distances on the cyclic factors -/

omit [NeZero l] in
private theorem tsc_cd_sub (x y : ZMod l) : cyclicDist x y = cyclicDist (x - y) 0 := by
  simp only [cyclicDist, sub_zero, zero_sub, neg_sub]

omit [NeZero l] in
private theorem tsc_cd_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

omit [NeZero l] in
private theorem tsc_cd_int (z : ℤ) : cyclicDist ((z : ZMod l)) 0 ≤ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp only [Int.cast_natCast, Int.natAbs_natCast, cyclicDist, sub_zero]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  · simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast, cyclicDist,
      zero_sub, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _

/-- Every residue is the cast of an integer of absolute value its cyclic norm. -/
private theorem tsc_cd_lift (x : ZMod l) :
    ∃ z : ℤ, (z : ZMod l) = x ∧ z.natAbs = cyclicDist x 0 := by
  rcases tsc_cd_eq x with h | h
  · exact ⟨(cyclicDist x 0 : ℤ), by rw [Int.cast_natCast]; exact h.symm, Int.natAbs_natCast _⟩
  · exact ⟨-(cyclicDist x 0 : ℤ), by rw [Int.cast_neg, Int.cast_natCast]; exact h.symm,
      by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

private theorem tsc_cd_add (x y : ZMod l) :
    cyclicDist (x + y) 0 ≤ cyclicDist x 0 + cyclicDist y 0 := by
  obtain ⟨zx, hx, hzx⟩ := tsc_cd_lift x
  obtain ⟨zy, hy, hzy⟩ := tsc_cd_lift y
  have h := tsc_cd_int (l := l) (zx + zy)
  rw [Int.cast_add, hx, hy] at h
  exact h.trans ((Int.natAbs_add_le _ _).trans (by rw [hzx, hzy]))

private theorem tsc_cd_tri (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  rw [tsc_cd_sub x z, tsc_cd_sub x y, tsc_cd_sub y z]
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact tsc_cd_add _ _

/-- Two points of one arc of length `len` are at cyclic distance `< len`. -/
private theorem tsc_arc_dist (a x y : ZMod l) (len : ℕ) (hx : (x - a).val < len)
    (hy : (y - a).val < len) : cyclicDist x y + 1 ≤ len := by
  set u := (x - a).val with hu
  set v := (y - a).val with hv
  have hxu : x - a = (u : ZMod l) := (ZMod.natCast_zmod_val (x - a)).symm
  have hyv : y - a = (v : ZMod l) := (ZMod.natCast_zmod_val (y - a)).symm
  rcases le_total v u with h | h
  · have e : x - y = ((u - v : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← hxu, ← hyv]; ring
    have := tsc_cd_int (l := l) ((u - v : ℕ) : ℤ)
    rw [Int.cast_natCast, Int.natAbs_natCast, ← e, ← tsc_cd_sub] at this
    omega
  · have e : y - x = ((v - u : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← hxu, ← hyv]; ring
    have := tsc_cd_int (l := l) ((v - u : ℕ) : ℤ)
    rw [Int.cast_natCast, Int.natAbs_natCast, ← e, ← tsc_cd_sub, tsc_cd_comm] at this
    omega


/-! ### Characters and translations -/

private theorem tsc_char_int (z : ℤ) :
    ‖1 - ZMod.stdAddChar ((z : ZMod l))‖ ≤ 2 * Real.pi * z.natAbs / l := by
  rw [ZMod.stdAddChar_coe, norm_sub_rev]
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have e : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (l : ℂ)) =
      Complex.I * ((2 * Real.pi * z / l : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hl,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Nat.cast_natAbs, Int.cast_abs]

private theorem tsc_char_norm (x : ZMod l) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

/-- `|1 − e^{ip_k·h}|² ≤ 2R²|ξ_k|²` when both coordinates of `h` have cyclic norm `≤ R`. -/
private theorem tsc_phase_le (k h : Site l) (R : ℝ) (h1 : (cyclicDist h.1 0 : ℝ) ≤ R)
    (h2 : (cyclicDist h.2 0 : ℝ) ≤ R) :
    ‖1 - phase l k h‖ ^ 2 ≤ 2 * R ^ 2 * freqNorm l k ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  obtain ⟨zk1, hk1, ek1⟩ := tsc_cd_lift k.1
  obtain ⟨zk2, hk2, ek2⟩ := tsc_cd_lift k.2
  obtain ⟨zh1, hh1, eh1⟩ := tsc_cd_lift h.1
  obtain ⟨zh2, hh2, eh2⟩ := tsc_cd_lift h.2
  set a1 : ℝ := (cyclicDist k.1 0 : ℝ)
  set a2 : ℝ := (cyclicDist k.2 0 : ℝ)
  set n1 : ℝ := (cyclicDist h.1 0 : ℝ)
  set n2 : ℝ := (cyclicDist h.2 0 : ℝ)
  have ha1 : 0 ≤ a1 := Nat.cast_nonneg _
  have ha2 : 0 ≤ a2 := Nat.cast_nonneg _
  have hn1 : 0 ≤ n1 := Nat.cast_nonneg _
  have hR : 0 ≤ R := hn1.trans h1
  have e1 : k.1 * h.1 = ((zk1 * zh1 : ℤ) : ZMod l) := by rw [Int.cast_mul, hk1, hh1]
  have e2 : k.2 * h.2 = ((zk2 * zh2 : ℤ) : ZMod l) := by rw [Int.cast_mul, hk2, hh2]
  have b1 := tsc_char_int (l := l) (zk1 * zh1)
  have b2 := tsc_char_int (l := l) (zk2 * zh2)
  rw [← e1, Int.natAbs_mul, ek1, eh1] at b1
  rw [← e2, Int.natAbs_mul, ek2, eh2] at b2
  push_cast at b1 b2
  have hsplit : ‖1 - phase l k h‖ ≤ ‖1 - ZMod.stdAddChar (k.1 * h.1)‖ +
      ‖1 - ZMod.stdAddChar (k.2 * h.2)‖ := by
    have e : (1 : ℂ) - phase l k h = (1 - ZMod.stdAddChar (k.1 * h.1)) +
        ZMod.stdAddChar (k.1 * h.1) * (1 - ZMod.stdAddChar (k.2 * h.2)) := by
      simp only [phase]; ring
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, tsc_char_norm, one_mul]
  have hb : ‖1 - phase l k h‖ ≤ 2 * Real.pi / l * (R * (a1 + a2)) := by
    have : 2 * Real.pi * (a1 * n1) / l + 2 * Real.pi * (a2 * n2) / l ≤
        2 * Real.pi / l * (R * (a1 + a2)) := by
      rw [← add_div, div_le_iff₀ hl]
      have hpi := Real.pi_pos
      have : a1 * n1 + a2 * n2 ≤ R * (a1 + a2) := by nlinarith
      field_simp
      nlinarith
    linarith
  have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l) ^ 2 * (a1 ^ 2 + a2 ^ 2) := by
    unfold freqNorm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hfn]
  have h0 : 0 ≤ ‖1 - phase l k h‖ := norm_nonneg _
  calc ‖1 - phase l k h‖ ^ 2 ≤ (2 * Real.pi / l * (R * (a1 + a2))) ^ 2 :=
        pow_le_pow_left₀ h0 hb 2
    _ ≤ 2 * R ^ 2 * ((2 * Real.pi / l) ^ 2 * (a1 ^ 2 + a2 ^ 2)) := by
        have : (a1 + a2) ^ 2 ≤ 2 * (a1 ^ 2 + a2 ^ 2) := by nlinarith [sq_nonneg (a1 - a2)]
        have hq : 0 ≤ (2 * Real.pi / l) ^ 2 * R ^ 2 := by positivity
        nlinarith

private theorem tsc_phase_two (k h : Site l) : ‖1 - phase l k h‖ ^ 2 ≤ 4 := by
  have : ‖1 - phase l k h‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, tsc_phase_norm]; norm_num
  have h0 := norm_nonneg (1 - phase l k h)
  nlinarith

/-- The Fourier transform of `f − f(· − h)` is `(1 − e^{ip_k·h})f̂`. -/
private theorem tsc_shift_hat (f : Site l → ℝ) (h k : Site l) :
    ∑ a, (((f a - f (a - h) : ℝ)) : ℂ) * phase l k a =
      (1 - phase l k h) * ∑ a, (f a : ℂ) * phase l k a := by
  have e : ∑ a, (f (a - h) : ℂ) * phase l k a = phase l k h * ∑ a, (f a : ℂ) * phase l k a := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun a => ?_
    have : phase l k a = phase l k (a - h) * phase l k h := by
      rw [← tsc_phase_add, sub_add_cancel]
    simp only [Equiv.subRight_apply, this]
    ring
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, e]
  ring

/-- `∑_a (f_a − f_{a−h})² = l⁻² ∑_k |1 − e^{ip_k·h}|² |f̂_k|²`. -/
private theorem tsc_shift_sq (f : Site l → ℝ) (h : Site l) :
    ∑ a, (f a - f (a - h)) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖1 - phase l k h‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hp := tsc_parseval (fun a => f a - f (a - h))
  simp only [tsc_shift_hat, norm_mul, mul_pow] at hp
  rw [hp, ← mul_assoc, inv_mul_cancel₀ (tsc_l2 (l := l)).ne', one_mul]


/-! ### The local pair sum -/

omit [NeZero l] in
private theorem tsc_td_sub (a b : Site l) : torusDist a b = torusDist (a - b) 0 := by
  simp only [torusDist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  rw [tsc_cd_sub a.1, tsc_cd_sub a.2]

/-- `#{h : |h|_∞ ≤ R} ≤ 4(R + 1)²`. -/
private theorem tsc_ball_count (R : ℝ) (hR : 0 ≤ R) :
    ∑ h : Site l, (if (torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 4 * (R + 1) ^ 2 := by
  have hle : ∀ h : Site l, (if (torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0) =
      (if (cyclicDist h.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (cyclicDist h.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := by
    intro h
    simp only [torusDist, Prod.fst_zero, Prod.snd_zero, Nat.cast_max, max_le_iff]
    split_ifs <;> simp_all
  have h1 := tsc_count_cd (l := l) R hR
  have h0 : 0 ≤ ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  calc _ = ∑ h : Site l, (if (cyclicDist h.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (cyclicDist h.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := Finset.sum_congr rfl fun h _ => hle h
    _ = (∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (2 * (R + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * (R + 1) ^ 2 := by ring

/-- The pair sum `∑_{|a − b|_∞ ≤ R} (f_a − f_b)²` is at most
`l⁻² ∑_k 4(R + 1)² min(4, 2R²|ξ_k|²) |f̂_k|²`. -/
private theorem tsc_pair_le (R : ℝ) (hR : 0 ≤ R) (f : Site l → ℝ) :
    (∑ a, ∑ b, if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) ≤
      4 * (R + 1) ^ 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
  set ι : Site l → ℝ := fun h => if (torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0 with hι
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hF
  set S : ℝ := ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) * F k with hS
  have hre : ∀ a, (∑ b, if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) =
      ∑ h, ι h * (f a - f (a - h)) ^ 2 := by
    intro a
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, hι, ← tsc_td_sub, ite_mul, one_mul, zero_mul]
  have hh : ∀ h, ι h * ∑ a, (f a - f (a - h)) ^ 2 ≤ ι h * S := by
    intro h
    simp only [hι]
    split_ifs with hd
    · rw [one_mul, one_mul, tsc_shift_sq, hS]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hd' : max (cyclicDist h.1 0 : ℝ) (cyclicDist h.2 0 : ℝ) ≤ R := by
        simpa [torusDist] using hd
      exact le_min (tsc_phase_two k h)
        (tsc_phase_le k h R ((le_max_left _ _).trans hd') ((le_max_right _ _).trans hd'))
    · simp
  have hS0 : 0 ≤ S := by
    rw [hS]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _))
    exact le_min (by norm_num) (by positivity)
  calc (∑ a, ∑ b, if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) =
        ∑ h, ι h * ∑ a, (f a - f (a - h)) ^ 2 := by
        simp only [hre, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ h, ι h * S := Finset.sum_le_sum fun h _ => hh h
    _ = (∑ h, ι h) * S := by rw [Finset.sum_mul]
    _ ≤ 4 * (R + 1) ^ 2 * S := mul_le_mul_of_nonneg_right (tsc_ball_count R hR) hS0

/-! ### Cells of a comparable grid -/

/-- An arc `{a, …, a + len − 1}` with `len ≤ l` has `len` points. -/
private theorem tsc_arc_card {k : ℕ} (cz : ZMod l → Fin k) (i : Fin k) (a : ZMod l) (len : ℕ)
    (hlen : len ≤ l) (hmem : ∀ t, cz t = i ↔ (t - a).val < len) :
    ∑ t : ZMod l, (if cz t = i then (1 : ℝ) else 0) = len := by
  have e1 : ∑ t : ZMod l, (if cz t = i then (1 : ℝ) else 0) =
      ∑ w : ZMod l, (if w.val < len then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ fun t => by simp only [Equiv.subRight_apply, hmem]
  rw [e1]
  refine (tsc_sum_val (fun d => if d < len then (1 : ℝ) else 0)).trans ?_
  rw [Finset.sum_boole]
  have : (Finset.range l).filter (fun d => d < len) = Finset.range len := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

/-- Two points of one arc of a partition comparable to `ℓ` are at cyclic distance
`≤ κ₊ℓ − 1`. -/
private theorem tsc_same_arc {k : ℕ} (cz : ZMod l → Fin k) (κm κp ℓ : ℝ)
    (h : ArcComparable cz κm κp ℓ) (x y : ZMod l) (hxy : cz x = cz y) :
    (cyclicDist x y : ℝ) + 1 ≤ κp * ℓ := by
  obtain ⟨a, len, -, -, hmem, -, hup⟩ := h (cz x)
  have hx := (hmem x).1 rfl
  have hy := (hmem y).1 hxy.symm
  have := tsc_arc_dist a x y len hx hy
  have : ((cyclicDist x y + 1 : ℕ) : ℝ) ≤ len := by exact_mod_cast this
  push_cast at this
  linarith

/-- The number of sites of a cell and the arc lengths. -/
private theorem tsc_cell_count (G : CellGrid l) (κm κp ℓ : ℝ) (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) : ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧
      (κm * ℓ ≤ n₁ ∨ n₁ = l) ∧ (n₁ : ℝ) ≤ κp * ℓ ∧ (κm * ℓ ≤ n₂ ∨ n₂ = l) ∧
      (n₂ : ℝ) ≤ κp * ℓ ∧ ∑ a : Site l, (if G.cell a = I then (1 : ℝ) else 0) = n₁ * n₂ := by
  obtain ⟨a₁, n₁, hn₁, hl₁, hm₁, hlo₁, hup₁⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, hn₂, hl₂, hm₂, hlo₂, hup₂⟩ := hG.2 I.2
  refine ⟨n₁, n₂, hn₁, hn₂, hlo₁, hup₁, hlo₂, hup₂, ?_⟩
  have e : ∀ a : Site l, (if G.cell a = I then (1 : ℝ) else 0) =
      (if G.cx a.1 = I.1 then (1 : ℝ) else 0) * (if G.cy a.2 = I.2 then (1 : ℝ) else 0) := by
    intro a
    simp only [CellGrid.cell, Prod.ext_iff]
    split_ifs <;> simp_all
  calc _ = ∑ a : Site l, (if G.cx a.1 = I.1 then (1 : ℝ) else 0) *
        (if G.cy a.2 = I.2 then (1 : ℝ) else 0) := Finset.sum_congr rfl fun a _ => e a
    _ = (∑ t : ZMod l, (if G.cx t = I.1 then (1 : ℝ) else 0)) *
        ∑ t : ZMod l, (if G.cy t = I.2 then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := by rw [tsc_arc_card _ _ _ _ hl₁ hm₁, tsc_arc_card _ _ _ _ hl₂ hm₂]

/-- A comparable grid has `κ₊ℓ ≥ 1`. -/
private theorem tsc_kp_one (G : CellGrid l) (κm κp ℓ : ℝ) (hG : G.Comparable κm κp ℓ) :
    1 ≤ κp * ℓ := by
  obtain ⟨n₁, -, hn₁, -, -, hup₁, -⟩ := tsc_cell_count G κm κp ℓ hG (G.cell 0)
  have : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  linarith

/-- Cell masses of a grid comparable to `ℓ`, for masses within a factor two of `c = ℓ⁻²`
and `ℓ ≤ l`: `min(κ₋, 1)²/2 ≤ c(I) ≤ 2κ₊²`. -/
private theorem tsc_cellMass (G : CellGrid l) (κm κp ℓ c : ℝ) (mass : Site l → ℝ)
    (hκ : 0 < κm ∧ κm ≤ κp) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1) (hℓl : ℓ ≤ l)
    (hmass : ∀ x, c / 2 ≤ mass x ∧ mass x ≤ 2 * c) (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) :
    min κm 1 ^ 2 / 2 ≤ G.cellMass mass I ∧ G.cellMass mass I ≤ 2 * κp ^ 2 := by
  obtain ⟨n₁, n₂, -, -, hlo₁, hup₁, hlo₂, hup₂, hcnt⟩ := tsc_cell_count G κm κp ℓ hG I
  have hc : 0 < c := by
    by_contra h; push Not at h; nlinarith [sq_nonneg ℓ]
  have hlow : ∀ n : ℕ, (κm * ℓ ≤ n ∨ n = l) → min κm 1 * ℓ ≤ n := by
    intro n hn
    rcases hn with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ.le).trans h
    · rw [h]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ.le).trans (by linarith)
  have hm0 : 0 ≤ min κm 1 * ℓ := mul_nonneg (le_min hκ.1.le zero_le_one) hℓ.le
  have hlo := mul_le_mul (hlow n₁ hlo₁) (hlow n₂ hlo₂) hm0 (Nat.cast_nonneg _)
  have hn0 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hup := mul_le_mul hup₁ hup₂ (Nat.cast_nonneg _) (by linarith)
  unfold CellGrid.cellMass
  constructor
  · calc min κm 1 ^ 2 / 2 = c / 2 * ((min κm 1 * ℓ) * (min κm 1 * ℓ)) := by
          linear_combination (min κm 1 ^ 2 / 2) * hcℓ.symm
      _ ≤ c / 2 * (n₁ * n₂) := by gcongr
      _ = ∑ a : Site l, c / 2 * (if G.cell a = I then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, hcnt]
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
          split_ifs
          · rw [mul_one]; exact (hmass a).1
          · rw [mul_zero]
  · calc ∑ a : Site l, (if G.cell a = I then mass a else 0) ≤
          ∑ a : Site l, 2 * c * (if G.cell a = I then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun a _ => by
            split_ifs
            · rw [mul_one]; exact (hmass a).2
            · rw [mul_zero]
      _ = 2 * c * (n₁ * n₂) := by rw [← Finset.mul_sum, hcnt]
      _ ≤ 2 * c * ((κp * ℓ) * (κp * ℓ)) := by gcongr
      _ = 2 * κp ^ 2 := by linear_combination (2 * κp ^ 2) * hcℓ

/-- Weighted Jensen: `((∑wx)/∑w)² ≤ (∑wx²)/∑w`. -/
private theorem tsc_jensen {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) :
    ((∑ i, w i * x i) / ∑ i, w i) ^ 2 ≤ (∑ i, w i * x i ^ 2) / ∑ i, w i := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun i => w i * x i)
    (f := w) (g := fun i => w i * x i ^ 2) (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  rw [div_pow, div_le_div_iff₀ (by positivity) hW]
  nlinarith [mul_le_mul_of_nonneg_right h hW.le]

/-- The neighbour form of a grid is at most `(h²/m + h²/m²)` times the pair sum at a radius `R`
that covers every cell and every pair of neighbouring cells, for masses `≤ h` and cell
masses `≥ m`. -/
private theorem tsc_form_le (G : CellGrid l) (mass f : Site l → ℝ) (hi mlo R : ℝ)
    (hmlo : 0 < mlo) (hm0 : ∀ x, 0 ≤ mass x) (hhi : ∀ x, mass x ≤ hi)
    (hcm : ∀ I, mlo ≤ G.cellMass mass I)
    (hsame : ∀ a b, G.cell a = G.cell b → (torusDist a b : ℝ) ≤ R)
    (hadj : ∀ a b, G.Adj (G.cell a) (G.cell b) → (torusDist a b : ℝ) ≤ R) :
    G.form mass f ≤ (hi ^ 2 / mlo + hi ^ 2 / mlo ^ 2) *
      ∑ a, ∑ b, if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0 := by
  classical
  set T : Site l → Site l → ℝ := fun a b =>
    if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0 with hT
  have hT0 : ∀ a b, 0 ≤ T a b := fun a b => by simp only [hT]; split_ifs <;> positivity
  set w : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I a => if G.cell a = I then mass a else 0
    with hw
  have hw0 : ∀ I a, 0 ≤ w I a := fun I a => by simp only [hw]; split_ifs <;> simp [hm0]
  have hwhi : ∀ I a, w I a ≤ hi * (if G.cell a = I then (1 : ℝ) else 0) := fun I a => by
    simp only [hw]; split_ifs <;> simp [hhi]
  have hW : ∀ I, G.cellMass mass I = ∑ a, w I a := fun I => rfl
  have hWpos : ∀ I, 0 < ∑ a, w I a := fun I => by rw [← hW]; exact hmlo.trans_le (hcm I)
  have hmean : ∀ I, G.cellMean mass f I = (∑ a, w I a * f a) / ∑ a, w I a := fun I => by
    simp only [CellGrid.cellMean, hW, hw, ite_mul, zero_mul]
  have hhi0 : 0 ≤ hi := (hm0 0).trans (hhi 0)
  -- the cells
  have hin : ∀ a, mass a * (f a - G.cellMean mass f (G.cell a)) ^ 2 ≤
      hi ^ 2 / mlo * ∑ b, T a b := by
    intro a
    set I := G.cell a
    have e : f a - G.cellMean mass f I = (∑ b, w I b * (f a - f b)) / ∑ b, w I b := by
      rw [hmean, eq_div_iff (hWpos I).ne', sub_mul, div_mul_cancel₀ _ (hWpos I).ne']
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hj := tsc_jensen (w I) (fun b => f a - f b) (hw0 I) (hWpos I)
    rw [← e] at hj
    have hnum : ∑ b, w I b * (f a - f b) ^ 2 ≤ hi * ∑ b, T a b := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : G.cell b = I
      · have := hsame a b hb.symm
        simp only [hw, hb, ↓reduceIte, hT, this]
        exact mul_le_mul_of_nonneg_right (hhi b) (sq_nonneg _)
      · simp only [hw, hb, ↓reduceIte, zero_mul]
        exact mul_nonneg hhi0 (hT0 a b)
    have hWI := hcm I
    rw [hW] at hWI
    calc mass a * (f a - G.cellMean mass f I) ^ 2 ≤ hi * ((∑ b, w I b * (f a - f b) ^ 2) /
          ∑ b, w I b) := mul_le_mul (hhi a) hj (sq_nonneg _) hhi0
      _ ≤ hi * (hi * (∑ b, T a b) / mlo) := by
          refine mul_le_mul_of_nonneg_left (div_le_div₀ ?_ hnum hmlo hWI) hhi0
          exact mul_nonneg hhi0 (Finset.sum_nonneg fun b _ => hT0 a b)
      _ = hi ^ 2 / mlo * ∑ b, T a b := by ring
  -- neighbouring cells
  have hnb : ∀ I J, G.Adj I J → (G.cellMean mass f I - G.cellMean mass f J) ^ 2 ≤
      hi ^ 2 / mlo ^ 2 * ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
        (if G.cell b = J then (1 : ℝ) else 0) * T a b := by
    intro I J hIJ
    set v : Site l × Site l → ℝ := fun p => w I p.1 * w J p.2 with hv
    have hv0 : ∀ p, 0 ≤ v p := fun p => mul_nonneg (hw0 I p.1) (hw0 J p.2)
    have hsv : ∑ p, v p = (∑ a, w I a) * ∑ b, w J b := by
      rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    have hvpos : 0 < ∑ p, v p := by rw [hsv]; exact mul_pos (hWpos I) (hWpos J)
    have e : G.cellMean mass f I - G.cellMean mass f J =
        (∑ p, v p * (f p.1 - f p.2)) / ∑ p, v p := by
      have h1 := (hWpos I).ne'
      have h2 := (hWpos J).ne'
      have hnum : ∑ p, v p * (f p.1 - f p.2) =
          (∑ a, w I a * f a) * (∑ b, w J b) - (∑ a, w I a) * (∑ b, w J b * f b) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hv]
        ring
      rw [hmean, hmean, hsv, hnum, div_sub_div _ _ h1 h2]
    have hj := tsc_jensen v (fun p => f p.1 - f p.2) hv0 hvpos
    rw [← e] at hj
    have hnum : ∑ p, v p * (f p.1 - f p.2) ^ 2 ≤ hi ^ 2 * ∑ a, ∑ b,
        (if G.cell a = I then (1 : ℝ) else 0) * (if G.cell b = J then (1 : ℝ) else 0) * T a b := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases ha : G.cell a = I
      · by_cases hb : G.cell b = J
        · have := hadj a b (by rw [ha, hb]; exact hIJ)
          simp only [hv, hw, ha, hb, ↓reduceIte, hT, this, one_mul]
          have := mul_le_mul (hhi a) (hhi b) (hm0 b) hhi0
          nlinarith [sq_nonneg (f a - f b)]
        · simp [hv, hw, hb]
      · simp [hv, hw, ha]
    have hvl : mlo ^ 2 ≤ ∑ p, v p := by
      rw [hsv, sq]
      have h1 := hcm I
      have h2 := hcm J
      rw [hW] at h1 h2
      exact mul_le_mul h1 h2 hmlo.le (hWpos I).le
    have hS0 : 0 ≤ ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
        (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (by split_ifs <;> norm_num) (hT0 a b)
    calc _ ≤ (∑ p, v p * (f p.1 - f p.2) ^ 2) / ∑ p, v p := hj
      _ ≤ (hi ^ 2 * ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
            (if G.cell b = J then (1 : ℝ) else 0) * T a b) / mlo ^ 2 :=
          div_le_div₀ (mul_nonneg (sq_nonneg _) hS0) hnum (by positivity) hvl
      _ = _ := by ring
  -- the exchange of the cell sums
  have hex : ∑ I, ∑ J, ∑ a, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
      (if G.cell b = J then (1 : ℝ) else 0) * T a b = ∑ a, ∑ b, T a b := by
    calc _ = ∑ I, ∑ a, ∑ J, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
          Finset.sum_congr rfl fun I _ => Finset.sum_comm
      _ = ∑ a, ∑ I, ∑ J, ∑ b, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b := Finset.sum_comm
      _ = ∑ a, ∑ I, ∑ b, ∑ J, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun I _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ I, ∑ J, (if G.cell a = I then (1 : ℝ) else 0) *
          (if G.cell b = J then (1 : ℝ) else 0) * T a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single (G.cell a) (fun I _ hI => by simp [Ne.symm hI]) (by simp),
            Finset.sum_eq_single (G.cell b) (fun J _ hJ => by simp [Ne.symm hJ]) (by simp)]
          simp
  have hP0 : 0 ≤ ∑ a, ∑ b, T a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hT0 a b
  unfold CellGrid.form
  have h1 : ∑ a, mass a * (f a - G.cellMean mass f (G.cell a)) ^ 2 ≤
      hi ^ 2 / mlo * ∑ a, ∑ b, T a b := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => hin a
  have h2 : (∑ I, ∑ I', if G.Adj I I' then
      (G.cellMean mass f I - G.cellMean mass f I') ^ 2 else 0) ≤
      hi ^ 2 / mlo ^ 2 * ∑ a, ∑ b, T a b := by
    rw [← hex, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    split_ifs with hIJ
    · exact hnb I J hIJ
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (by split_ifs <;> norm_num) (hT0 a b))
  have : (hi ^ 2 / mlo + hi ^ 2 / mlo ^ 2) * ∑ a, ∑ b, T a b =
      hi ^ 2 / mlo * (∑ a, ∑ b, T a b) + hi ^ 2 / mlo ^ 2 * ∑ a, ∑ b, T a b := by ring
  rw [this]
  linarith


private theorem tsc_min_le (K y : ℝ) (hK : 0 ≤ K) (hy : 0 ≤ y) :
    min 4 (K * y) ≤ (4 + K) * min 1 y := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by nlinarith)
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)

/-- The deterministic core of (13.40) [cl:cells]: masses within a factor two of `c = ℓ⁻²`,
`ℓ ≤ l`, a grid comparable to `ℓ` and the lower bound
`f*𝓛f ≥ b c l⁻² Σ_k min(1, |ξ_k|²/c)|f̂_k|²` give cell masses in `[min(κ₋, 1)²/2, 2κ₊²]` and
the cell energy `≲ f*𝓛f`. -/
private theorem tsc_cells_core (c ℓ b κm κp : ℝ) (G : CellGrid l) (mass : Site l → ℝ)
    (Lap : Matrix (Site l) (Site l) ℝ) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1) (hb : 0 < b)
    (hκ : 0 < κm ∧ κm ≤ κp) (hℓl : ℓ ≤ l)
    (hmass : ∀ x, c / 2 ≤ mass x ∧ mass x ≤ 2 * c)
    (hL : ∀ f : Site l → ℝ, b * c * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (Lap *ᵥ f))
    (hG : G.Comparable κm κp ℓ) :
    (∀ f : Site l → ℝ, G.form mass f ≤ (2 / min κm 1 ^ 2 + 4 / min κm 1 ^ 4) *
      (144 * κp ^ 2 * (4 + 8 * κp ^ 2) / b) * (f ⬝ᵥ (Lap *ᵥ f))) ∧
      ∀ I, min κm 1 ^ 2 / 2 ≤ G.cellMass mass I ∧ G.cellMass mass I ≤ 2 * κp ^ 2 := by
  have hc : 0 < c := by
    by_contra h; push Not at h; nlinarith [sq_nonneg ℓ]
  have hcm := tsc_cellMass G κm κp ℓ c mass hκ hℓ hcℓ hℓl hmass hG
  refine ⟨fun f => ?_, hcm⟩
  have hκℓ := tsc_kp_one G κm κp ℓ hG
  have hκp : 0 < κp := by
    by_contra h; push Not at h; nlinarith
  set R : ℝ := 2 * (κp * ℓ) with hR
  have hR0 : 0 ≤ R := by positivity
  set mlo : ℝ := min κm 1 ^ 2 / 2 with hmlo
  have hm1 : 0 < min κm 1 := lt_min hκ.1 one_pos
  have hmlo0 : 0 < mlo := by positivity
  have hsame : ∀ a b, G.cell a = G.cell b → (torusDist a b : ℝ) ≤ R := by
    intro a b h
    simp only [CellGrid.cell, Prod.ext_iff] at h
    have h1 := tsc_same_arc G.cx κm κp ℓ hG.1 a.1 b.1 h.1
    have h2 := tsc_same_arc G.cy κm κp ℓ hG.2 a.2 b.2 h.2
    simp only [torusDist, Nat.cast_max, max_le_iff]
    constructor <;> linarith
  have hadj : ∀ a b, G.Adj (G.cell a) (G.cell b) → (torusDist a b : ℝ) ≤ R := by
    intro a b ⟨_, a', b', ha', hb', hd⟩
    simp only [CellGrid.cell, Prod.ext_iff] at ha' hb'
    have hd1 : (cyclicDist a'.1 b'.1 : ℝ) ≤ 1 := by
      have : cyclicDist a'.1 b'.1 ≤ 1 := hd ▸ le_max_left _ _
      exact_mod_cast this
    have hd2 : (cyclicDist a'.2 b'.2 : ℝ) ≤ 1 := by
      have : cyclicDist a'.2 b'.2 ≤ 1 := hd ▸ le_max_right _ _
      exact_mod_cast this
    have t1 : (cyclicDist a.1 b.1 : ℝ) ≤ cyclicDist a.1 a'.1 + cyclicDist a'.1 b'.1 +
        cyclicDist b'.1 b.1 := by
      have u1 := tsc_cd_tri a.1 a'.1 b.1
      have u2 := tsc_cd_tri a'.1 b'.1 b.1
      exact_mod_cast (by omega : cyclicDist a.1 b.1 ≤
        cyclicDist a.1 a'.1 + cyclicDist a'.1 b'.1 + cyclicDist b'.1 b.1)
    have t2 : (cyclicDist a.2 b.2 : ℝ) ≤ cyclicDist a.2 a'.2 + cyclicDist a'.2 b'.2 +
        cyclicDist b'.2 b.2 := by
      have u1 := tsc_cd_tri a.2 a'.2 b.2
      have u2 := tsc_cd_tri a'.2 b'.2 b.2
      exact_mod_cast (by omega : cyclicDist a.2 b.2 ≤
        cyclicDist a.2 a'.2 + cyclicDist a'.2 b'.2 + cyclicDist b'.2 b.2)
    have s1 := tsc_same_arc G.cx κm κp ℓ hG.1 a.1 a'.1 ha'.1.symm
    have s2 := tsc_same_arc G.cx κm κp ℓ hG.1 b'.1 b.1 hb'.1
    have s3 := tsc_same_arc G.cy κm κp ℓ hG.2 a.2 a'.2 ha'.2.symm
    have s4 := tsc_same_arc G.cy κm κp ℓ hG.2 b'.2 b.2 hb'.2
    simp only [torusDist, Nat.cast_max, max_le_iff]
    constructor <;> linarith
  have hform := tsc_form_le G mass f (2 * c) mlo R hmlo0 (fun x => by linarith [(hmass x).1])
    (fun x => (hmass x).2) (fun I => (hcm I).1) hsame hadj
  have hpair := tsc_pair_le R hR0 f
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hF
  set S : ℝ := ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) * F k with hS
  have hS0 : 0 ≤ S := by
    rw [hS]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _))
    exact le_min zero_le_one (by positivity)
  have hS4 : ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) * F k ≤
      (4 + 8 * κp ^ 2) * S := by
    have hpt : ∀ k, min 4 (2 * R ^ 2 * freqNorm l k ^ 2) * F k ≤
        (4 + 8 * κp ^ 2) * (min 1 (freqNorm l k ^ 2 / c) * F k) := by
      intro k
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e : 2 * R ^ 2 * freqNorm l k ^ 2 = 8 * κp ^ 2 * (freqNorm l k ^ 2 / c) := by
        rw [hR, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hcℓ]; ring
      rw [e]
      exact tsc_min_le _ _ (by positivity) (by positivity)
    calc _ ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ k, (4 + 8 * κp ^ 2) * (min 1 (freqNorm l k ^ 2 / c) * F k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt k) (by positivity)
      _ = _ := by rw [hS, ← Finset.mul_sum]; ring
  have hRl : (R + 1) ^ 2 ≤ 9 * κp ^ 2 * ℓ ^ 2 := by
    have : R + 1 ≤ 3 * (κp * ℓ) := by rw [hR]; linarith
    nlinarith
  have hE := hL f
  have hQ : (2 * c) ^ 2 * (∑ a, ∑ b, if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) ≤
      144 * κp ^ 2 * (4 + 8 * κp ^ 2) / b * (f ⬝ᵥ (Lap *ᵥ f)) := by
    have h1 : (∑ a, ∑ b, if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) ≤
        4 * (9 * κp ^ 2 * ℓ ^ 2) * ((4 + 8 * κp ^ 2) * S) := by
      refine hpair.trans ?_
      gcongr
    have h2 : (2 * c) ^ 2 * (4 * (9 * κp ^ 2 * ℓ ^ 2) * ((4 + 8 * κp ^ 2) * S)) =
        144 * κp ^ 2 * (4 + 8 * κp ^ 2) * (c * S) := by
      linear_combination (144 * κp ^ 2 * (4 + 8 * κp ^ 2) * c * S) * hcℓ
    have h3 : c * S ≤ (f ⬝ᵥ (Lap *ᵥ f)) / b := by
      rw [le_div_iff₀ hb]; linarith
    calc _ ≤ (2 * c) ^ 2 * (4 * (9 * κp ^ 2 * ℓ ^ 2) * ((4 + 8 * κp ^ 2) * S)) := by gcongr
      _ = 144 * κp ^ 2 * (4 + 8 * κp ^ 2) * (c * S) := h2
      _ ≤ 144 * κp ^ 2 * (4 + 8 * κp ^ 2) * ((f ⬝ᵥ (Lap *ᵥ f)) / b) := by gcongr
      _ = _ := by ring
  have hco : (2 * c) ^ 2 / mlo + (2 * c) ^ 2 / mlo ^ 2 =
      (2 / min κm 1 ^ 2 + 4 / min κm 1 ^ 4) * (2 * c) ^ 2 := by
    rw [hmlo]; field_simp; ring
  rw [hco] at hform
  have hk0 : 0 ≤ 2 / min κm 1 ^ 2 + 4 / min κm 1 ^ 4 := by positivity
  calc G.form mass f ≤ (2 / min κm 1 ^ 2 + 4 / min κm 1 ^ 4) * ((2 * c) ^ 2 *
        ∑ a, ∑ b, if (torusDist a b : ℝ) ≤ R then (f a - f b) ^ 2 else 0) := by
        rw [← mul_assoc]; exact hform
    _ ≤ (2 / min κm 1 ^ 2 + 4 / min κm 1 ^ 4) *
        (144 * κp ^ 2 * (4 + 8 * κp ^ 2) / b * (f ⬝ᵥ (Lap *ᵥ f))) := by gcongr
    _ = _ := by ring

/-! ### The free symbol on the transition window -/

/-- The lower bound `cY⁻¹min(1, v²) ≤ a₀` of (19.3) [ts:freq], with `v = |ξ|/η` and
`η = Y/𝔪`. -/
private theorem tsc_gap_low {c C 𝔪 E : ℝ} {m : ℂ} (hgap : TsGapOrig l 𝔪 E m c C) (k : Site l) :
    c * min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  have h := (hgap.1 k).2.1
  simp only [Defs_freeZ_im] at h
  exact h

/-- `a₀ > 0` off the zero frequency. -/
private theorem tsc_gap_pos {c C 𝔪 E : ℝ} {m : ℂ} (hc : 0 < c) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (hgap : TsGapOrig l 𝔪 E m c C) (k : Site l) (hk : k ≠ 0) :
    0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  refine lt_of_lt_of_le ?_ (tsc_gap_low hgap k)
  have hv : 0 < freqNorm l k / (m.im / 𝔪) := div_pos (tsc_freqNorm_pos k hk) (by positivity)
  have : 0 < min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) := lt_min one_pos (pow_pos hv 2)
  positivity

/-- The reference flow (13.1) at a free root: `Y > 0`, `c₀° = γ²Y³`, and `𝓛̄_s` is the circulant
of the symbol equal to `0` at `ξ = 0` and to `c₀a₀/(1 + (e^s − 1)a₀)` elsewhere. -/
private theorem tsc_flow {c C 𝔪 E : ℝ} {m : ℂ} (hc : 0 < c) (h𝔪 : 0 < 𝔪)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : TsGapOrig l 𝔪 E m c C) (s : ℝ) (hs : 0 ≤ s) :
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 ∧
      refL d0.Lap (d0.β / d0.m) s = inverse_circ (fun k => if k = 0 then 0 else
        (((1 / 𝔪) ^ 2 * m.im ^ 3 *
            (1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re))⁻¹ +
          ((1 / 𝔪) ^ 2 * m.im ^ 3)⁻¹ * (Real.exp s - 1))⁻¹) := by
  intro d0
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hY, hc₀, -, hLap0⟩ := tsc_free E (1 / 𝔪) hγ m hm
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℝ,
      A = fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (tsc_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by rw [hA]; simp only [tsc_Phat_zero E (1 / 𝔪) hγ m hm, sub_self]
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by
    rw [hA]; exact tsc_gap_pos hc h𝔪 hY hgap k hk
  have hc₀pos : 0 < (1 / 𝔪) ^ 2 * m.im ^ 3 := by positivity
  obtain ⟨-, hL⟩ := tsc_ref A hAeven hA0 hApos _ hc₀pos s hs
  refine ⟨hY, hc₀, ?_⟩
  have hd0 : d0.Lap = inverse_circ (fun k => (1 / 𝔪) ^ 2 * m.im ^ 3 * A k) := by
    rw [hA, ← hc₀]; exact hLap0
  rw [show d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 from hc₀, hd0, hL, hA]

/-- The scalar bound behind (13.40) [cl:cells] on the transition window: if
`a ≥ cY⁻¹min(1, v²)`, `v = |ξ|𝔪/Y`, `0 ≤ s` and `Y ≤ e^s`, then the symbol
`c₀a/(1 + (e^s − 1)a)` of `𝓛̄_s` is at least `(min(1, c)/2) c_s min(1, |ξ|²/c_s)`. -/
private theorem tsc_symbol_low (c 𝔪 Y s fn a : ℝ) (hc : 0 < c) (h𝔪 : 0 < 𝔪) (hY : 0 < Y)
    (hs : 0 ≤ s) (hYs : Y ≤ Real.exp s) (ha : 0 < a)
    (hlow : c * min 1 ((fn / (Y / 𝔪)) ^ 2) / Y ≤ a) :
    min 1 c / 2 * ((1 / 𝔪) ^ 2 * Y ^ 3 * Real.exp (-s)) *
        min 1 (fn ^ 2 / ((1 / 𝔪) ^ 2 * Y ^ 3 * Real.exp (-s))) ≤
      (((1 / 𝔪) ^ 2 * Y ^ 3 * a)⁻¹ + ((1 / 𝔪) ^ 2 * Y ^ 3)⁻¹ * (Real.exp s - 1))⁻¹ := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, (1 / 𝔪) ^ 2 * Y ^ 3 = c₀ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Real.exp s * a = t := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, fn ^ 2 / (c₀ * Real.exp (-s)) = x := ⟨_, rfl⟩
  rw [hc₀, hx]
  have hc₀0 : 0 < c₀ := by rw [← hc₀]; positivity
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hee : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hx0 : 0 ≤ x := by rw [← hx]; positivity
  have ht0 : 0 < t := by rw [← ht]; positivity
  have hD : 0 < 1 + (Real.exp s - 1) * a := by
    have := mul_nonneg (sub_nonneg.2 hes) ha.le
    linarith
  have hlam : ((c₀ * a)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ =
      c₀ * Real.exp (-s) * (t / (1 + (Real.exp s - 1) * a)) := by
    have e : c₀ * Real.exp (-s) * (t / (1 + (Real.exp s - 1) * a)) =
        c₀ * a / (1 + (Real.exp s - 1) * a) := by
      rw [← ht, ← mul_div_assoc]
      congr 1
      linear_combination (c₀ * a) * hee
    rw [e]
    field_simp
  have hxv : x = (fn / (Y / 𝔪)) ^ 2 * Real.exp s / Y := by
    rw [← hx, ← hc₀, Real.exp_neg]
    field_simp
  have hmin : min 1 c * min 1 x ≤ min 1 t := by
    have hmx : 0 ≤ min 1 x := le_min zero_le_one hx0
    refine le_min ((mul_le_of_le_one_left hmx (min_le_left 1 c)).trans (min_le_left 1 x)) ?_
    have hea : Real.exp s * (c * min 1 ((fn / (Y / 𝔪)) ^ 2) / Y) ≤ t := by
      rw [← ht]; exact mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    rcases le_total ((fn / (Y / 𝔪)) ^ 2) 1 with hv | hv
    · rw [min_eq_right hv] at hea
      have : c * x ≤ t := by
        refine le_trans (le_of_eq ?_) hea
        rw [hxv]; ring
      exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) hmx hc.le).trans this
    · rw [min_eq_left hv, mul_one] at hea
      have : c ≤ t := by
        refine le_trans ?_ hea
        rw [← mul_div_assoc, le_div_iff₀ hY, mul_comm (Real.exp s)]
        exact mul_le_mul_of_nonneg_left hYs hc.le
      exact ((mul_le_mul (min_le_right _ _) (min_le_left _ _) hmx hc.le).trans_eq
        (mul_one c)).trans this
  have hfrac : min 1 t / 2 ≤ t / (1 + (Real.exp s - 1) * a) := by
    have hle : 1 + (Real.exp s - 1) * a ≤ 1 + t := by rw [← ht]; nlinarith
    refine le_trans ?_ (div_le_div_of_nonneg_left ht0.le hD hle)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    rcases le_total t 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; linarith
  rw [hlam]
  calc min 1 c / 2 * (c₀ * Real.exp (-s)) * min 1 x
      = c₀ * Real.exp (-s) * (min 1 c * min 1 x / 2) := by ring
    _ ≤ c₀ * Real.exp (-s) * (min 1 t / 2) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)

/-! ### The cell bounds and the injection bound -/

/-- (13.40) [cl:cells] on the transition window: with masses within a factor two of
`c_s° = c₀°e^{−s}`, `(1/2)𝓛̄_s ≼ 𝓛`, `0 ≤ s`, `Y ≤ e^s` and `ℓ_s ≤ L`, every product grid
comparable to `ℓ_s` has cell masses comparable to one and cell energy `≲ f*𝓛_sf`. -/
theorem ts_cells (c C κm κp : ℝ) (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ C' 𝔪₀ : ℝ, 0 < C' ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 4 → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsRoot 𝔪 E m c C →
    TsGapAux L 𝔪 E m c → TsGapOrig L 𝔪 E m c C →
    ∀ (s : ℝ) (d : RespData L) (G : CellGrid L),
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
    (∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-s)) →
    LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ s) d.Lap → 0 ≤ s → m.im ≤ Real.exp s → ℓ ≤ L →
    G.Comparable κm κp ℓ →
    (∀ f : Site L → ℝ, G.form d.mass f ≤ C' * (f ⬝ᵥ (d.Lap *ᵥ f))) ∧
      ∀ I, C'⁻¹ ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ C' := by
  have hc' : 0 < min 1 c := lt_min one_pos hc
  have hm1 : 0 < min κm 1 := lt_min hκ.1 one_pos
  have hκp : 0 < κp := hκ.1.trans_le hκ.2
  set K₁ : ℝ := (2 / min κm 1 ^ 2 + 4 / min κm 1 ^ 4) *
    (144 * κp ^ 2 * (4 + 8 * κp ^ 2) / (min 1 c / 4)) with hK₁
  set K₂ : ℝ := max (2 * κp ^ 2) (2 / min κm 1 ^ 2) with hK₂
  have hK₂0 : 0 < K₂ := lt_max_of_lt_left (by positivity)
  refine ⟨max K₁ K₂, 1, lt_max_of_lt_right hK₂0, ?_⟩
  intro 𝔪 h𝔪 L _ _ E _ m hm _ _ hgap s d G d0 c₀ ℓ hmass hLoew hs0 hYs hℓL hG
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hY, hc₀, hL⟩ := tsc_flow hc h𝔪0 hm hgap s hs0
  have hc₀' : c₀ = (1 / 𝔪) ^ 2 * m.im ^ 3 := hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀']; positivity
  have hℓdef : ℓ = (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) := rfl
  set cs := c₀ * Real.exp (-s) with hcs
  have hcs0 : 0 < cs := mul_pos hc₀pos (Real.exp_pos _)
  have hℓ : 0 < ℓ := by rw [hℓdef]; exact Real.rpow_pos_of_pos hcs0 _
  have hcℓ : cs * ℓ ^ 2 = 1 := by
    have : ℓ ^ 2 = cs⁻¹ := by
      rw [hℓdef, ← Real.rpow_natCast, ← Real.rpow_mul hcs0.le]
      norm_num [Real.rpow_neg_one]
    rw [this, mul_inv_cancel₀ hcs0.ne']
  have hmass' : ∀ x, cs / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * cs := fun x =>
    ⟨(hmass x).1, by rw [hcs, ← mul_assoc]; exact (hmass x).2⟩
  have hbar : ∀ f : Site L → ℝ, min 1 c / 2 * cs * (((L : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm L k ^ 2 / cs) * ‖∑ x, (f x : ℂ) * phase L k x‖ ^ 2) ≤
        f ⬝ᵥ (refL d0.Lap c₀ s *ᵥ f) := by
    intro f
    rw [show refL d0.Lap c₀ s = _ from hL, tsc_quad]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · subst hk
      have : freqNorm L 0 = 0 := by simp [freqNorm, cyclicDist]
      simp [this]
    · simp only [hk, ↓reduceIte]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hcs, hc₀']
      exact tsc_symbol_low c 𝔪 m.im s _ _ hc h𝔪0 hY hs0 hYs
        (tsc_gap_pos hc h𝔪0 hY hgap k hk) (tsc_gap_low hgap k)
  have hL' : ∀ f : Site L → ℝ, min 1 c / 4 * cs * (((L : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm L k ^ 2 / cs) * ‖∑ x, (f x : ℂ) * phase L k x‖ ^ 2) ≤
        f ⬝ᵥ (d.Lap *ᵥ f) := by
    intro f
    have h1 := hbar f
    have h2 := hLoew f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    linarith
  obtain ⟨h1, h2⟩ := tsc_cells_core cs ℓ (min 1 c / 4) κm κp G d.mass d.Lap hℓ hcℓ
    (by positivity) hκ hℓL hmass' hL' hG
  refine ⟨fun f => ?_, fun I => ?_⟩
  · have hE0 : 0 ≤ f ⬝ᵥ (d.Lap *ᵥ f) := by
      refine le_trans ?_ (hL' f)
      refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ => mul_nonneg (le_min zero_le_one (by positivity))
          (sq_nonneg _)))
    exact (h1 f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
  · obtain ⟨hlo, hhi⟩ := h2 I
    refine ⟨?_, hhi.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    have hle : 2 / min κm 1 ^ 2 ≤ max K₁ K₂ := (le_max_right _ _).trans (le_max_right _ _)
    have hpos : 0 < 2 / min κm 1 ^ 2 := by positivity
    calc (max K₁ K₂)⁻¹ ≤ (2 / min κm 1 ^ 2)⁻¹ := inv_anti₀ hpos hle
      _ = min κm 1 ^ 2 / 2 := by rw [inv_div]
      _ ≤ _ := hlo

end Anderson2D.PathWarm
