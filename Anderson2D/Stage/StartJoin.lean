module

public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Return.JumpRest
public import Anderson2D.Stage.FrameSymbol

/-!
# The inputs of the first join

The hypotheses of Proposition 9 [co:jump] and the local Poincaré inequality at the state before
the first join, and the fixed-shift ratio across it (Proposition 8 [wa:prop]).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Circulant matrices, the free data and the translation differences -/

section SjFourier

open Anderson2D.Fourier

private theorem sj_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem sj_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem sj_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem sj_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem sj_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem sj_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem sj_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem sj_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [sj_phase_negk, sj_phase_neg]
      _ = phase l x (k + -k') := by
          rw [sj_phase_comm k, sj_phase_comm (-k'), sj_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, sj_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem sj_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, sj_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem sj_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, sj_phase_add, sj_phase_neg]

private theorem sj_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    sj_phase_neg]

private theorem sj_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← sj_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, sj_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem sj_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [sj_ker_real σ hσ, sj_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem sj_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem sj_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, sj_circ_map σ hσ, sj_circ_map τ hτ, sj_circ_map _ (sj_even_mul hσ hτ)]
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
          rw [sj_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem sj_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => sj_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem sj_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem sj_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), sj_card,
    sj_Nc]
  simp only [↓reduceIte, sj_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem sj_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem sj_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem sj_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := sj_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem sj_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [sj_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (sj_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem sj_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, sj_constProj, ← hδ, ← sj_circ_add, sj_circ_inv _ hse hs, ← sj_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem sj_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, sj_constProj, ← sj_circ_one, ← sj_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem sj_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem sj_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, sj_ker_sub, Finset.sum_mul]
    rw [sj_sum3]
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

private theorem sj_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [sj_phase_negk, dispersion_neg]

private theorem sj_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← sj_F_neg z (a - b)]
  simp [freeKernel]

private theorem sj_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← sj_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [sj_F_neg]

private theorem sj_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := sj_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, sj_phase_negk, sj_phase_neg]
  rw [h2, Complex.conj_re]

private theorem sj_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← sj_phase_add, sj_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), sj_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem sj_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, sj_Phat_real, sj_Phat_inv, Complex.ofReal_re]
  rw [sj_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem sj_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, sj_circ_smul, sj_circ_sub, sj_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, sj_circ_Phat, RespData.Lap, Matrix.sub_apply,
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

/-- `U_s` and `𝓛̄_s` of (13.1) when `𝓛₀` is the circulant of `c₀A`, `A₀ = 0`, `A > 0` off zero. -/
private theorem sj_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, sj_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), sj_offConst, ← sj_circ_smul,
      ← sj_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, sj_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem sj_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem sj_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases sj_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem sj_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases sj_cd_eq j with e | e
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
private theorem sj_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := sj_quad (fun _ => (1 : ℝ)) f
  rw [sj_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (sj_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem sj_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (sj_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (sj_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem sj_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [sj_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, sj_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- A residue lifts to an integer whose absolute value is the cyclic distance to `0`. -/
private theorem sj_rep (a : ZMod l) : ∃ t : ℤ, (t : ZMod l) = a ∧ t.natAbs = cyclicDist a 0 := by
  rcases sj_cd_eq a with e | e
  · exact ⟨(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩
  · exact ⟨-(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩

omit [NeZero l] in
/-- The torus distance from `0` as the maximum of the two cyclic distances to `0`. -/
private theorem sj_td_zero (v : Site l) :
    torusDist 0 v = max (cyclicDist v.1 0) (cyclicDist v.2 0) := by
  simp only [torusDist, cyclicDist, Prod.fst_zero, Prod.snd_zero, zero_sub, sub_zero]
  rw [min_comm (-v.1).val, min_comm (-v.2).val]

omit [NeZero l] in
/-- The cyclic distance is the distance of the difference to `0`. -/
private theorem sj_cd_sub (x z : ZMod l) : cyclicDist x z = cyclicDist (z - x) 0 := by
  unfold cyclicDist
  rw [sub_zero, zero_sub, neg_sub, min_comm]

omit [NeZero l] in
/-- The torus distance is the distance of the difference to `0`. -/
private theorem sj_td_sub (x z : Site l) : torusDist x z = torusDist 0 (z - x) := by
  rw [sj_td_zero]
  simp only [torusDist, sj_cd_sub x.1 z.1, sj_cd_sub x.2 z.2, Prod.fst_sub, Prod.snd_sub]

omit [NeZero l] in
private theorem sj_sq_natAbs (a : ℤ) : (a : ℝ) ^ 2 = ((a.natAbs : ℕ) : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The multiplier of a translation: `|e^{iξ·v} − 1|² ≤ min(4, 2|ξ|²|v|_∞²)`. -/
private theorem sj_phase_sub_one (k v : Site l) :
    ‖phase l k v - 1‖ ^ 2 ≤ min 4 (2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2) := by
  obtain ⟨a1, ha1, hna1⟩ := sj_rep k.1
  obtain ⟨a2, ha2, hna2⟩ := sj_rep k.2
  obtain ⟨b1, hb1, hnb1⟩ := sj_rep v.1
  obtain ⟨b2, hb2, hnb2⟩ := sj_rep v.2
  set α : ℝ := 2 * Real.pi * ((a1 * b1 + a2 * b2 : ℤ) : ℝ) / l with hα
  have hph : phase l k v = Complex.exp (Complex.I * α) := by
    simp only [phase]
    rw [← ha1, ← ha2, ← hb1, ← hb2, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    simp only [hα]
    push_cast
    ring
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have h1 : ‖phase l k v - 1‖ ≤ |α| := by
    rw [hph]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := α)).trans (le_of_eq (Real.norm_eq_abs α))
  have h2 : ‖phase l k v - 1‖ ≤ 2 := by
    rw [hph]
    calc ‖Complex.exp (Complex.I * α) - 1‖ ≤ ‖Complex.exp (Complex.I * α)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num
  have hT1 : (b1 : ℝ) ^ 2 ≤ (torusDist 0 v : ℝ) ^ 2 := by
    have : (b1.natAbs : ℝ) ≤ (torusDist 0 v : ℝ) := by
      rw [hnb1, sj_td_zero]; exact_mod_cast le_max_left _ _
    rw [sj_sq_natAbs]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hT2 : (b2 : ℝ) ^ 2 ≤ (torusDist 0 v : ℝ) ^ 2 := by
    have : (b2.natAbs : ℝ) ≤ (torusDist 0 v : ℝ) := by
      rw [hnb2, sj_td_zero]; exact_mod_cast le_max_right _ _
    rw [sj_sq_natAbs]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l) ^ 2 * ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) := by
    unfold freqNorm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    congr 2
    · rw [← hna1, sj_sq_natAbs]
    · rw [← hna2, sj_sq_natAbs]
  have hα2 : α ^ 2 ≤ 2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2 := by
    have e : α = 2 * Real.pi / l * ((a1 : ℝ) * b1 + a2 * b2) := by
      simp only [hα]; push_cast; ring
    rw [e, hfn, mul_pow]
    have hcs : ((a1 : ℝ) * b1 + a2 * b2) ^ 2 ≤
        ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((a1 : ℝ) * b2 - a2 * b1)]
    have hp : 0 ≤ (2 * Real.pi / l) ^ 2 := by positivity
    calc (2 * Real.pi / l) ^ 2 * ((a1 * b1 + a2 * b2 : ℝ)) ^ 2
        ≤ (2 * Real.pi / l) ^ 2 *
          (((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hp
      _ ≤ (2 * Real.pi / l) ^ 2 *
          (((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) * (2 * (torusDist 0 v : ℝ) ^ 2)) := by
          gcongr
          linarith
      _ = _ := by ring
  refine le_min ?_ ?_
  · nlinarith [norm_nonneg (phase l k v - 1)]
  · calc ‖phase l k v - 1‖ ^ 2 ≤ |α| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = α ^ 2 := sq_abs α
      _ ≤ _ := hα2

/-- The Fourier coefficient of a translate: `(f(· + v) − f)^ = (e^{−iξ·v} − 1) f̂`. -/
private theorem sj_shift_hat (f : Site l → ℝ) (v k : Site l) :
    ∑ x, ((f (x + v) - f x : ℝ) : ℂ) * phase l k x =
      (phase l k (-v) - 1) * ∑ x, (f x : ℂ) * phase l k x := by
  have h1 : ∑ x, (f (x + v) : ℂ) * phase l k x =
      phase l k (-v) * ∑ x, (f x : ℂ) * phase l k x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    have : phase l k x = phase l k (x + v) * phase l k (-v) := by
      rw [← sj_phase_add, add_neg_cancel_right]
    rw [this]
    ring
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h1]
  ring

/-- Parseval for a translation difference:
`Σ_x (f(x + v) − f(x))² = l⁻²Σ_k |e^{iξ_k·v} − 1|²|f̂_k|²`. -/
private theorem sj_diff_parseval (f : Site l → ℝ) (v : Site l) :
    ∑ x, (f (x + v) - f x) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have h := sj_parseval (fun x => f (x + v) - f x)
  have hN := (sj_l2 (l := l)).ne'
  simp only [sj_shift_hat, norm_mul] at h
  have hn : ∀ k : Site l, ‖phase l k (-v) - 1‖ = ‖phase l k v - 1‖ := fun k => by
    rw [sj_phase_neg, show (starRingEnd ℂ) (phase l k v) - 1 = starRingEnd ℂ (phase l k v - 1) by
      simp, RCLike.norm_conj]
  simp only [hn, mul_pow] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

/-- `#{v : |v|_∞ ≤ P} ≤ (2(P + 1))²`. -/
private theorem sj_count_td (P : ℝ) (hP : 0 ≤ P) :
    ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ P then (1 : ℝ) else 0) ≤ (2 * (P + 1)) ^ 2 := by
  have hle : ∀ v : Site l, (if (torusDist 0 v : ℝ) ≤ P then (1 : ℝ) else 0) ≤
      (if (cyclicDist v.1 0 : ℝ) ≤ P then (1 : ℝ) else 0) *
        (if (cyclicDist v.2 0 : ℝ) ≤ P then (1 : ℝ) else 0) := by
    intro v
    by_cases h : (torusDist 0 v : ℝ) ≤ P
    · rw [sj_td_zero] at h
      have h1 : (cyclicDist v.1 0 : ℝ) ≤ P := le_trans (by exact_mod_cast le_max_left _ _) h
      have h2 : (cyclicDist v.2 0 : ℝ) ≤ P := le_trans (by exact_mod_cast le_max_right _ _) h
      rw [sj_td_zero, ite_eq_left (by exact_mod_cast h), ite_eq_left h1, ite_eq_left h2]
      norm_num
    · rw [ite_eq_right h]
      positivity
  calc _ ≤ ∑ v : Site l, (if (cyclicDist v.1 0 : ℝ) ≤ P then (1 : ℝ) else 0) *
        (if (cyclicDist v.2 0 : ℝ) ≤ P then (1 : ℝ) else 0) := Finset.sum_le_sum fun v _ => hle v
    _ = (∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ P then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (2 * (P + 1)) ^ 2 := by
        have := sj_count_cd (l := l) P hP
        have h0 : 0 ≤ ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ P then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun j _ => by positivity
        exact pow_le_pow_left₀ h0 this 2

/-- The multiplier of the translations of range `4ℓ`:
`Σ_{|v|_∞ ≤ 4ℓ}|e^{iξ·v} − 1|² ≤ 3200 ℓ² min(1, ℓ²|ξ|²)`, `ℓ² = 1/h`. -/
private theorem sj_mult_ub (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (k : Site l) :
    ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then ‖phase l k v - 1‖ ^ 2 else 0) ≤
      3200 / h * min 1 (freqNorm l k ^ 2 / h) := by
  set L : ℝ := 1 / Real.sqrt h with hL
  have hsq : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hL1 : 1 ≤ L := by
    rw [hL, le_div_iff₀ hsq, one_mul]
    exact Real.sqrt_le_one.mpr hh1
  have hL2 : L ^ 2 = 1 / h := by
    rw [hL, div_pow, Real.sq_sqrt hh.le]; simp
  have hP : 4 / Real.sqrt h = 4 * L := by rw [hL]; ring
  set θ2 : ℝ := freqNorm l k ^ 2 with hθ2
  have hθ0 : 0 ≤ θ2 := by positivity
  set M : ℝ := min 4 (32 * (θ2 / h)) with hM
  have hterm : ∀ v : Site l,
      (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then ‖phase l k v - 1‖ ^ 2 else 0) ≤
        (if (torusDist 0 v : ℝ) ≤ 4 * L then (1 : ℝ) else 0) * M := by
    intro v
    rw [hP]
    by_cases hv : (torusDist 0 v : ℝ) ≤ 4 * L
    · rw [ite_eq_left hv, ite_eq_left hv, one_mul]
      refine (sj_phase_sub_one k v).trans ?_
      refine min_le_min le_rfl ?_
      have hT : (torusDist 0 v : ℝ) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hv 2
      calc 2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2 ≤ 2 * θ2 * (4 * L) ^ 2 := by
            rw [← hθ2]; gcongr
        _ = 32 * (θ2 / h) := by rw [mul_pow, hL2]; field_simp; ring
    · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
  have hM0 : 0 ≤ M := le_min (by norm_num) (by positivity)
  have hcnt := sj_count_td (l := l) (4 * L) (by positivity)
  have hcnt2 : (2 * (4 * L + 1)) ^ 2 ≤ 100 * L ^ 2 := by nlinarith
  calc _ ≤ ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 * L then (1 : ℝ) else 0) * M :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = (∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 * L then (1 : ℝ) else 0)) * M := by
        rw [Finset.sum_mul]
    _ ≤ (100 * L ^ 2) * M := by
        gcongr
        exact hcnt.trans hcnt2
    _ ≤ (100 * L ^ 2) * (32 * min 1 (θ2 / h)) := by
        gcongr
        rcases le_total 1 (θ2 / h) with h1 | h1
        · rw [min_eq_left h1]
          exact (min_le_left _ _).trans (by norm_num)
        · rw [min_eq_right h1]
          exact min_le_right _ _
    _ = 3200 / h * min 1 (θ2 / h) := by rw [hL2]; ring

/-- The left side of `LocalPoinc` in Fourier variables:
`h²Σ_{dist(x,z) ≤ 4ℓ}(f_x − f_z)² ≤ 3200 h l⁻²Σ_k min(1, |ξ_k|²/h)|f̂_k|²`. -/
private theorem sj_lhs (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (f : Site l → ℝ) :
    h ^ 2 * ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0) ≤
      3200 * h * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
  have e1 : ∀ x : Site l, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2
      else 0) = ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (f (x + v) - f x) ^ 2
      else 0) := by
    intro x
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    simp only [Equiv.subRight_apply, sj_td_sub x z, add_sub_cancel]
    have : (f x - f z) ^ 2 = (f z - f x) ^ 2 := by ring
    rw [this]
  have e2 : ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0) =
      ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2
        else 0) := by
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · exact sj_diff_parseval f v
    · simp
  have e3 : ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2
        else 0) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, (∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ‖phase l k v - 1‖ ^ 2 else 0)) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
    have e : ∀ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2
        else 0) = ((l : ℝ) ^ 2)⁻¹ * ∑ k, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ‖phase l k v - 1‖ ^ 2 else 0) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
      intro v
      split_ifs with hv <;> simp
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [e2, e3]
  have hl2 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
  calc h ^ 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, (∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ‖phase l k v - 1‖ ^ 2 else 0)) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2)
      ≤ h ^ 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, (3200 / h * min 1 (freqNorm l k ^ 2 / h)) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
        gcongr with k _
        exact sj_mult_ub h hh hh1 k
    _ = 3200 * h * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
        have : ∀ k : Site l, 3200 / h * min 1 (freqNorm l k ^ 2 / h) *
            ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 =
            (3200 / h) * (min 1 (freqNorm l k ^ 2 / h) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) :=
          fun k => by ring
        simp only [this, ← Finset.mul_sum]
        field_simp

/-- The Fourier core of (15.17) [co:grid]: a Laplacian above the circulant of a symbol `σ` with
`σ_k ≥ (h/2)κ min(1, |ξ_k|²/h)` satisfies `LocalPoinc` with `C_g = 12800/κ`. -/
private theorem sj_poinc_core (d : RespData l) (κ : ℝ) (hκ : 0 < κ) (σ : Site l → ℝ)
    (hh : 0 < d.h) (hh1 : d.h ≤ 1)
    (hσ : ∀ k, d.h / 2 * (κ * min 1 (freqNorm l k ^ 2 / d.h)) ≤ σ k)
    (hLoew : ∀ f : Site l → ℝ,
      f ⬝ᵥ (((1 / 2 : ℝ) • inverse_circ σ) *ᵥ f) ≤ f ⬝ᵥ (d.Lap *ᵥ f)) :
    LocalPoinc d (12800 / κ) := by
  intro f
  have h1 := sj_lhs d.h hh hh1 f
  have h2 := hLoew f
  rw [Matrix.smul_mulVec, dotProduct_smul, sj_quad, smul_eq_mul] at h2
  set S : ℝ := ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / d.h) *
    ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hS
  have hl2 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
  have h3 : d.h / 2 * κ * S ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
    rw [hS, mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hl2
    refine Finset.sum_le_sum fun k _ => ?_
    calc d.h / 2 * κ * (min 1 (freqNorm l k ^ 2 / d.h) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) =
        (d.h / 2 * (κ * min 1 (freqNorm l k ^ 2 / d.h))) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
          ring
      _ ≤ σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by gcongr; exact hσ k
  have hS0 : 0 ≤ S := by
    rw [hS]
    refine mul_nonneg hl2 (Finset.sum_nonneg fun k _ => ?_)
    positivity
  calc d.h ^ 2 * ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (f x - f z) ^ 2
        else 0) ≤ 3200 * d.h * S := h1
    _ = 12800 / κ * (1 / 2 * (d.h / 2 * κ * S)) := by field_simp; ring
    _ ≤ 12800 / κ * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
        gcongr
        linarith

end SjFourier

/-! ### The state before the first join -/

/-- The state before the first join is a root state once the first line of (14.2)
[wa:ordinary] holds there with an error below one: a failed root search has `ν = 0`. -/
private lemma sj_root {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Δ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (hΔ : Δ < 1)
    (hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ Δ) :
    RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) := by
  have hsome : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome := by
    by_contra h
    rw [Option.not_isSome_iff_eq_none] at h
    have h1 := hν 0
    rw [stagePreE_zero, h] at h1
    have e : (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
        ((none : Option (Site l → ℂ)).getD 0)).ν 0 = 0 := by simp [clData]
    rw [e, zero_sub, norm_neg] at h1
    have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h3 := Complex.abs_im_le_norm (m / (m.im : ℂ))
    rw [h2, abs_one] at h3
    linarith
  have h0 := rowBarrier_preRS (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) (m := m) (g := g)
    (ℰ := fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) => (0 : Matrix (Site l) (Site l) ℝ))
    (ω := ω) (fun _ _ => isSymm_zero) hk h𝔪 hY h𝔟 0 hsome
  rw [stagePreE_zero] at h0 ⊢
  exact h0

/-- The energy of a free root ((12.2) [fr:freq]) is bounded: `|E| ≤ 4 + γ|Re m| + 1/Im m`. -/
private lemma sj_energy (E γ : ℝ) (hγ : 0 ≤ γ) (m : ℂ) (hY : 0 < m.im) (hm : FreeRoot l E γ m) :
    |E| ≤ 4 + γ * |m.re| + 1 / m.im := by
  by_contra h
  push Not at h
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = |E| - 4 - γ * |m.re| := ⟨_, rfl⟩
  have hδY : 1 / m.im < δ := by linarith
  have hδ0 : 0 < δ := lt_trans (by positivity) hδY
  have hlow : ∀ k : Site l,
      δ ≤ ‖((Fourier.dispersion l k : ℝ) : ℂ) - ((E : ℂ) + (γ : ℂ) * m)‖ := by
    intro k
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hd : |Fourier.dispersion l k| ≤ 4 := by
      unfold Fourier.dispersion Fourier.symbol
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      have h1 := Real.abs_cos_le_one (Fourier.freq l k.1)
      have h2 := Real.abs_cos_le_one (Fourier.freq l k.2)
      linarith
    have hre : (((Fourier.dispersion l k : ℝ) : ℂ) - ((E : ℂ) + (γ : ℂ) * m)).re =
        Fourier.dispersion l k - (E + γ * m.re) := by simp
    rw [hre, hδ, abs_sub_comm]
    have h3 : |γ * m.re| = γ * |m.re| := by rw [abs_mul, abs_of_nonneg hγ]
    have h4 := abs_sub_abs_le_abs_sub E (Fourier.dispersion l k - γ * m.re)
    have h5 := abs_sub (Fourier.dispersion l k) (γ * m.re)
    have e : E + γ * m.re - Fourier.dispersion l k =
        E - (Fourier.dispersion l k - γ * m.re) := by ring
    rw [e]
    linarith
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  have hn : ‖m‖ ≤ 1 / δ := by
    have e : m = ((l : ℂ) ^ 2)⁻¹ *
        ∑ k : Site l, (((Fourier.dispersion l k : ℝ) : ℂ) - ((E : ℂ) + (γ : ℂ) * m))⁻¹ := hm.2
    have hN : ‖((l : ℂ) ^ 2)⁻¹‖ = ((l : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_natCast]
    calc ‖m‖ = ‖((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l,
          (((Fourier.dispersion l k : ℝ) : ℂ) - ((E : ℂ) + (γ : ℂ) * m))⁻¹‖ :=
          congrArg norm e
      _ ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ _k : Site l, 1 / δ := by
          rw [norm_mul, hN]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_inv, one_div]
          exact inv_anti₀ hδ0 (hlow k)
      _ = 1 / δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
            simp [Fintype.card_prod, ZMod.card, sq]
          rw [this, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  have h1 : m.im ≤ 1 / δ := (Complex.im_le_norm m).trans hn
  have h2 : 1 / δ < m.im := by
    rw [div_lt_iff₀ hδ0, mul_comm]
    exact (div_lt_iff₀ hY).mp hδY
  linarith

/-- `‖G⁻¹‖ ≤ Y(5 + 3M)` for `G = Y⁻¹(H − E − β[ν])⁻¹`, `H` the hopping with potential `X`,
when `|X_x − E − βν_x| ≤ M` at every site. -/
private lemma sj_inv (X : Site l → ℝ) (E β Y M : ℝ) (ν : Site l → ℂ) (hY : 0 < Y) (hM : 0 ≤ M)
    (hP : IsUnit (fieldPencil (respHam X) E β ν).det)
    (hb : ∀ x, ‖(X x : ℂ) - E - β * ν x‖ ≤ M) :
    OpNormLe (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam X) E β ν)⁻¹)⁻¹ (Y * (5 + 3 * M)) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hinv : (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam X) E β ν)⁻¹)⁻¹ =
      (Y : ℂ) • fieldPencil (respHam X) E β ν := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hP,
      Complex.ofReal_inv, inv_mul_cancel₀ hY', one_smul]
  rw [hinv]
  have h1 : fieldPencil (respHam X) E β ν =
      hopping l + diagonal (fun x => (X x : ℂ) - E - β * ν x) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [fieldPencil, respHam]
      ring
    · simp [fieldPencil, respHam, h]
  intro v
  have hP2 : ∀ a, (fieldPencil (respHam X) E β ν *ᵥ v) a =
      v (a + (1, 0)) + v (a - (1, 0)) + v (a + (0, 1)) + v (a - (0, 1)) +
        ((X a : ℂ) - E - β * ν a) * v a := by
    intro a
    rw [h1, Matrix.add_mulVec, Pi.add_apply, mulVec_diagonal]
    congr 1
    simp only [mulVec, dotProduct, hopping, of_apply, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsq : ∀ a, ‖(((Y : ℂ) • fieldPencil (respHam X) E β ν) *ᵥ v) a‖ ^ 2 ≤
      Y ^ 2 * (5 * (‖v (a + (1, 0))‖ ^ 2 + ‖v (a - (1, 0))‖ ^ 2 + ‖v (a + (0, 1))‖ ^ 2 +
        ‖v (a - (0, 1))‖ ^ 2 + M ^ 2 * ‖v a‖ ^ 2)) := by
    intro a
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg hY.le, hP2]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hn : ‖v (a + (1, 0)) + v (a - (1, 0)) + v (a + (0, 1)) + v (a - (0, 1)) +
        ((X a : ℂ) - E - β * ν a) * v a‖ ≤ ‖v (a + (1, 0))‖ + ‖v (a - (1, 0))‖ +
          ‖v (a + (0, 1))‖ + ‖v (a - (0, 1))‖ + M * ‖v a‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_add_le _ _).trans (add_le_add (norm_add₃_le) le_rfl)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb a) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    have e : M ^ 2 * ‖v a‖ ^ 2 = (M * ‖v a‖) ^ 2 := by ring
    rw [e]
    generalize ‖v (a + (1, 0))‖ = p
    generalize ‖v (a - (1, 0))‖ = q
    generalize ‖v (a + (0, 1))‖ = r
    generalize ‖v (a - (0, 1))‖ = s
    generalize M * ‖v a‖ = t
    nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (p - t),
      sq_nonneg (q - r), sq_nonneg (q - s), sq_nonneg (q - t), sq_nonneg (r - s),
      sq_nonneg (r - t), sq_nonneg (s - t)]
  refine (Finset.sum_le_sum fun a _ => hsq a).trans ?_
  have hsh : ∀ c : Site l, ∑ a, ‖v (a + c)‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := fun c =>
    Equiv.sum_comp (Equiv.addRight c) fun a => ‖v a‖ ^ 2
  have hsh' : ∀ c : Site l, ∑ a, ‖v (a - c)‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := fun c =>
    Equiv.sum_comp (Equiv.subRight c) fun a => ‖v a‖ ^ 2
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsh, hsh']
  have hS : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  generalize (∑ a, ‖v a‖ ^ 2) = S at hS ⊢
  have e : Y ^ 2 * (5 * (S + S + S + S + M ^ 2 * S)) = Y ^ 2 * (20 + 5 * M ^ 2) * S := by ring
  rw [e, mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hS
  nlinarith

/-- `K(2 + log 𝔪) ≤ 𝔟^d` once `𝔪 ≤ 𝔟^{A_b}` and `log 𝔪` is large. -/
private lemma sj_room (K Ab : ℝ) (hK : 0 < K) (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      1 ≤ Real.log 𝔪 ∧ 1 < 𝔟 ∧ 10000 ≤ dExp * Real.log 𝔟 ∧
        K * (2 + Real.log 𝔪) ≤ 𝔟 ^ dExp := by
  have hd : 0 < dExp := by unfold dExp; norm_num
  have hd1 : dExp ≤ 1 := by unfold dExp; norm_num
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max (10000 / dExp) (2 * K * (2 + Ab) / dExp ^ 2) := ⟨_, rfl⟩
  have hT1 : 10000 / dExp ≤ T := hT ▸ le_max_left _ _
  have hT2 : 2 * K * (2 + Ab) / dExp ^ 2 ≤ T := hT ▸ le_max_right _ _
  have hT0 : 1 ≤ T := by
    refine le_trans ?_ hT1
    rw [le_div_iff₀ hd]; linarith
  refine ⟨Real.exp (Ab * T), fun 𝔪 𝔟 h𝔪 h𝔟 hm => ?_⟩
  have h𝔪0 : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪
  have hx : Ab * T ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).mpr h𝔪
  have hxb : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 hm
    rwa [Real.log_rpow h𝔟] at this
  have hL : T ≤ Real.log 𝔟 := le_of_mul_le_mul_left (hx.trans hxb) hAb0
  have hL1 : 1 ≤ Real.log 𝔟 := hT0.trans hL
  have hx1 : 1 ≤ Real.log 𝔪 := le_trans (by nlinarith) hx
  have h𝔟1 : 1 < 𝔟 := (Real.log_pos_iff h𝔟.le).mp (by linarith)
  have hsmall : 10000 ≤ dExp * Real.log 𝔟 := by
    have := (div_le_iff₀ hd).mp (hT1.trans hL)
    linarith
  have hbig : 2 * K * (2 + Ab) ≤ Real.log 𝔟 * dExp ^ 2 :=
    (div_le_iff₀ (by positivity)).mp (hT2.trans hL)
  refine ⟨hx1, h𝔟1, hsmall, ?_⟩
  have h1 : K * (2 + Real.log 𝔪) ≤ K * (2 + Ab) * Real.log 𝔟 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    nlinarith
  have h2 : K * (2 + Ab) * Real.log 𝔟 ≤ (dExp * Real.log 𝔟) ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbig (by linarith : (0 : ℝ) ≤ Real.log 𝔟)]
  have h3 : (dExp * Real.log 𝔟) ^ 2 / 2 ≤ Real.exp (dExp * Real.log 𝔟) := by
    have := Real.pow_div_factorial_le_exp (dExp * Real.log 𝔟) (by positivity) 2
    simpa [Nat.factorial] using this
  rw [Real.rpow_def_of_pos h𝔟, mul_comm (Real.log 𝔟)]
  exact h1.trans (h2.trans h3)

/-- `C(5 + 2 log 𝔪) ≤ 𝔪` once `𝔪 ≥ max(1, 81C²)`. -/
private lemma sj_log (C 𝔪 : ℝ) (hC : 0 < C) (h1 : 1 ≤ 𝔪) (h : 81 * C ^ 2 ≤ 𝔪) :
    C * (5 + 2 * Real.log 𝔪) ≤ 𝔪 := by
  have h𝔪0 : 0 ≤ 𝔪 := by linarith
  have hr : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
    have := Real.log_le_rpow_div h𝔪0 (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hs1 : 1 ≤ Real.sqrt 𝔪 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have hs9 : 9 * C ≤ Real.sqrt 𝔪 := by
    refine (Real.le_sqrt (by positivity) h𝔪0).mpr ?_
    linarith [show (9 * C) ^ 2 = 81 * C ^ 2 by ring]
  have h2 : C * (5 + 2 * Real.log 𝔪) ≤ 9 * C * Real.sqrt 𝔪 := by
    have : 5 + 2 * Real.log 𝔪 ≤ 9 * Real.sqrt 𝔪 := by linarith
    have := mul_le_mul_of_nonneg_left this hC.le
    linarith
  have h3 := mul_le_mul_of_nonneg_right hs9 (Real.sqrt_nonneg 𝔪)
  rw [Real.mul_self_sqrt h𝔪0] at h3
  exact h2.trans h3

/-- `𝓛̄/2 ⪯ 𝓛` from the two form bounds of (14.2) [wa:ordinary] with `0 ≤ Δ ≤ 1/2` at a root
state, where `𝓛 ⪰ 0`. -/
private lemma sj_half (d : RespData l) (hd : RootState d) (R : Matrix (Site l) (Site l) ℝ)
    (Δ : ℝ) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 2) (h1 : LoewnerLe ((1 - Δ) • R) d.Lap)
    (h2 : LoewnerLe d.Lap ((1 + Δ) • R)) : LoewnerLe ((1 / 2 : ℝ) • R) d.Lap := by
  intro f
  have h0 := (field_markov d hd).2.2.2.2.2.1 f
  have a := h1 f
  have b := h2 f
  simp only [zero_mulVec, dotProduct_zero, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h0 a b ⊢
  have hq : 0 ≤ f ⬝ᵥ (R *ᵥ f) :=
    nonneg_of_mul_nonneg_right (h0.trans b) (by linarith : (0 : ℝ) < 1 + Δ)
  have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - Δ by linarith) hq
  exact this.trans a

/-- The hypotheses of Proposition 9 [co:jump] before the first join at the rate `a_end`, over
every frame, given the first line of (14.3) [wa:spatial] at that rate. The bound of the scaled
Hamiltonian uses `startPot`. -/
theorem start_jumpHyp : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ l _ t8 c Fam d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C →
      JumpHyp d (ref0 l c) ((ref0 l c).β / (ref0 l c).m) s c.𝔪 c.𝔟 (c.A s) (c.B s) t8.C t6.aEnd
        t6.bS (capLen c.𝔟 c.s₀ s))) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hOK t2 h2 Ab hAb B₀ DS aρ CF Cc _ t6 _
  obtain ⟨hB, hR, -, -, hD, -⟩ := hOK
  obtain ⟨-, -, hBs, hCpass, hCP⟩ := h2
  have hCP0 : 0 < t2.CP := hCpass.trans_le hCP
  have hc1 : 0 < C₀ / c₀ := by positivity
  have hc2 : 0 < 1 / c₀ := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 + t2.CP + t2.Bs + C₀ / c₀ + 1 / c₀ + 3 * C₀ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨K, 1, hK0, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hKC, hϑ0, -⟩ := hok
  simp only at hKC hϑ0
  have hC0 : 0 < C := hK0.trans_le hKC
  obtain ⟨𝔪₁, h1⟩ := hB Ab
  obtain ⟨𝔪₂, h2⟩ := hR Ab
  obtain ⟨𝔪₃, h3⟩ := hD ⟨Cs, jmax, C, ϑ⟩ hϑ0 hC0 (1 / 10) (by norm_num) Ab
  have hK1 : 0 < C₀ * (26 + 3 / c₀) := by positivity
  obtain ⟨𝔪₄, h4⟩ := sj_room _ Ab hK1 hAb
  refine ⟨0, max 𝔪₁ (max 𝔪₂ (max 𝔪₃ (max 𝔪₄ (max 1 (max C₀ (max (81 * C₀ ^ 2)
    (max (2 / c₀ ^ 3) (2 / c₀ ^ 2)))))))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hFam t8 s₀ A B hcap c ω hω ℰ d hord hsp
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := h𝔪
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, -, hroot, -, hk⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  obtain ⟨hYlo, hYup, hre⟩ := h2 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m2 hf
  obtain ⟨hΔ0, hΔ1⟩ := h3 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m3 hf
  obtain ⟨hΛ, h𝔟1, hsmall, hpow⟩ := h4 𝔪 𝔟 m4 h𝔟0 h𝔪𝔟
  have hd1 : dExp ≤ 1 := by unfold dExp; norm_num
  have hd0 : 0 < dExp := by unfold dExp; norm_num
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := m5
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hs : gridTime g (k 0) = dExp * Real.log 𝔟 := hk.2.2.1
  obtain ⟨o1, o2, o3, o4, -, o6, -, -, o9, o10, o11, -⟩ := hord
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = U.delta t8 𝔟 m.im := ⟨_, rfl⟩
  rw [← hΔ] at o1 o2 o3
  change 0 ≤ U.delta t8 𝔟 m.im at hΔ0
  change U.delta t8 𝔟 m.im ≤ 1 / 10 at hΔ1
  rw [← hΔ] at hΔ0 hΔ1
  have hRS : RootState d := sj_root hk.1 h𝔪0 hY h𝔟1 (by linarith) o1
  obtain ⟨hA, hBA, hAB, -⟩ := hcap.2.1 (gridTime g (k 0)) (le_of_eq hs.symm)
  have hC2 : 2 ≤ C := by
    refine le_trans ?_ hKC
    rw [hK]; linarith
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hCPC : t2.CP ≤ C := by
    refine le_trans ?_ hKC
    rw [hK]; linarith
  have hBsC : t2.Bs + 2 ≤ C := by
    refine le_trans ?_ hKC
    rw [hK]; linarith
  have hYC : C₀ / c₀ + 2 ≤ C := by
    refine le_trans ?_ hKC
    rw [hK]; linarith
  have hcC : 1 / c₀ ≤ C := by
    refine le_trans ?_ hKC
    rw [hK]; linarith
  have h3C : 3 * C₀ ≤ C := by
    refine le_trans ?_ hKC
    rw [hK]; linarith
  have h𝔟1' : (1 : ℝ) ≤ 𝔟 := h𝔟1.le
  have hmass : ∀ x, 0 < d.mass x := (field_markov d hRS).2.2.2.2.1
  have hwN : ∀ (p : ℝ) (x : Site l → ℂ), 0 ≤ wNorm p d.mass x := fun p x =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hA4 : 0 ≤ A (gridTime g (k 0)) ^ 4 := by positivity
  have hB0 : 0 ≤ B (gridTime g (k 0)) :=
    le_trans (mul_nonneg (Real.rpow_nonneg h𝔟0.le _) hA4) hBA
  have hdd : d = clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0) := stagePreE_zero ..
  have hdm : d.m = 𝔪 / m.im := by
    rw [hdd]
    change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
    field_simp
  have hβ : d.β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (k 0))) := by
    rw [hdd]; rfl
  have hGd : d.G = ((m.im⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam (gridX g (1 / 𝔪) (k 0) ω)) E
      (remVar (1 / 𝔪) (gridTime g (k 0)))
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0))⁻¹ := by
    rw [hdd]; rfl
  have hνd : ∀ x, ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0) x =
      d.ν x * (m.im : ℂ) := by
    intro x
    rw [hdd]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hY.ne')).symm
  have hU : IsUnit d.G.det := by
    obtain ⟨-, -, H, E', -, hν, hG⟩ := hRS
    rw [hG]
    exact Matrix.isUnit_nonsing_inv_det _ hν.1
  -- the field
  have hmY : ‖m / (m.im : ℂ)‖ ≤ C₀ / c₀ + 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    refine (Complex.norm_le_abs_re_add_abs_im m).trans ?_
    rw [abs_of_pos hY, add_mul, one_mul]
    have : C₀ ≤ C₀ / c₀ * m.im := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      exact mul_le_mul_of_nonneg_left hYlo hC₀.le
    linarith
  have hνb : ∀ x, ‖d.ν x‖ ≤ ‖m / (m.im : ℂ)‖ + Δ := by
    intro x
    have := norm_le_norm_add_norm_sub' (d.ν x) (m / (m.im : ℂ))
    linarith [o1 x]
  have hfield : ∀ x, ‖d.ν x‖ ≤ C ∧ C⁻¹ ≤ d.y x ∧ d.y x ≤ C := by
    intro x
    have hy : |d.y x - 1| ≤ Δ := by
      have e : (d.ν x - m / (m.im : ℂ)).im = d.y x - 1 := by
        rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
        rfl
      rw [← e]
      exact (Complex.abs_im_le_norm _).trans (o1 x)
    have hy' := abs_le.mp hy
    refine ⟨(hνb x).trans (by linarith), ?_, by linarith [hy'.2]⟩
    have : C⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hC2
    linarith [hy'.1]
  -- the gap of `Q`
  have hQ : OpNormLe (analyticQ d.G d.β) (1 / 2) := by
    have hq : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2 := by
      rw [Real.rpow_def_of_pos h𝔟0]
      have h1 : Real.log 𝔟 * -(dExp / 10000) ≤ -1 := by linarith
      linarith [Real.exp_le_exp.mpr h1, Real.exp_neg_one_lt_d9]
    intro x
    refine (o4 x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => sq_nonneg _))
    exact pow_le_pow_left₀ (Real.rpow_nonneg h𝔟0.le _) hq 2
  -- the form bound, the moments and the mixed norms
  have hL := sj_half d hRS _ Δ hΔ0 (by linarith) o2 o3
  have hJ : d.J 0 ≤ C * B (gridTime g (k 0)) := o6.trans (le_mul_of_one_le_left hB0 hC1)
  have hBA4 : B (gridTime g (k 0)) ≤ C * A (gridTime g (k 0)) ^ 4 := by
    refine hAB.trans (mul_le_mul_of_nonneg_right ?_ hA4)
    refine le_trans (mul_le_of_le_one_right (by linarith) ?_) hBsC
    exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟1' (by linarith)
  have hmix : MixLe d.mass d.C (C * A (gridTime g (k 0)) ^ 2) := fun x =>
    (o9 x).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hC1) (hwN _ _))
  have hmixN : ∀ w : ℝ, 1 ≤ w →
      MixLe d.mass (passiveN d.C w) (C * 𝔟 ^ kwExp * A (gridTime g (k 0)) ^ 2) := by
    intro w hw x
    refine (o11 w hw x).trans (mul_le_mul_of_nonneg_right ?_ (hwN _ _))
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul hCPC ?_ (Real.rpow_nonneg h𝔟0.le _) hC0.le
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1' (by unfold aExp kwExp; norm_num)
  have hsp' : SpatialFirst d distFam t6.aEnd t6.bS (capLen 𝔟 (dExp * Real.log 𝔟)
      (gridTime g (k 0))) C :=
    ⟨hsp.1, fun w hw F hF σ hσ => hsp.2 w hw F (hFam.2.1 hF) σ hσ⟩
  -- the inverse of `G`
  have hX : ∀ x, |gridX g (1 / 𝔪) (k 0) ω x| ≤ 1 := fun x =>
    (hω.2 x).trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num))
  have hsm := sj_log C₀ 𝔪 hC₀ h𝔪1 m7
  have hE : |E| ≤ 5 + 1 / c₀ := by
    have h1 := sj_energy E (1 / 𝔪) (by positivity) m hY hroot
    have h2 : 1 / 𝔪 * |m.re| ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one h𝔪0]
      exact hre.trans m6
    have h3 : 1 / m.im ≤ 1 / c₀ := one_div_le_one_div_of_le hc₀ hYlo
    linarith
  have hβν : ∀ x, ‖((remVar (1 / 𝔪) (gridTime g (k 0)) : ℝ) : ℂ) *
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0) x‖ ≤ 1 := by
    intro x
    have hs0 : 0 ≤ gridTime g (k 0) := by rw [hs]; linarith
    have hr0 : 0 ≤ remVar (1 / 𝔪) (gridTime g (k 0)) := by
      unfold remVar; positivity
    have hr1 : remVar (1 / 𝔪) (gridTime g (k 0)) ≤ 1 / 𝔪 := by
      unfold remVar
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
    have hν : ‖((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0) x‖ ≤ 𝔪 := by
      rw [hνd, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
      have h1 : ‖d.ν x‖ * m.im ≤ (‖m‖ / m.im + Δ) * m.im := by
        refine mul_le_mul_of_nonneg_right ((hνb x).trans (le_of_eq ?_)) hY.le
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le]
      have h2 : (‖m‖ / m.im + Δ) * m.im = ‖m‖ + Δ * m.im := by
        rw [add_mul, div_mul_cancel₀ _ hY.ne']
      have h3 : ‖m‖ ≤ C₀ + m.im := by
        refine (Complex.norm_le_abs_re_add_abs_im m).trans ?_
        rw [abs_of_pos hY]; linarith
      have h4 : Δ * m.im ≤ m.im := mul_le_of_le_one_left hY.le (by linarith)
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    refine (mul_le_mul hr1 hν (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hGinv : OpNormLe d.G⁻¹ (𝔟 ^ dExp) := by
    have hP : IsUnit (fieldPencil (respHam (gridX g (1 / 𝔪) (k 0) ω)) E
        (remVar (1 / 𝔪) (gridTime g (k 0)))
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0)).det := by
      have h := hU
      rw [hGd, Matrix.det_smul] at h
      exact Matrix.isUnit_nonsing_inv_det_iff.mp (isUnit_of_mul_isUnit_right h)
    have hb := sj_inv (gridX g (1 / 𝔪) (k 0) ω) E (remVar (1 / 𝔪) (gridTime g (k 0))) m.im
      (7 + 1 / c₀) ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0) hY
      (by positivity) hP (fun x => by
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖((gridX g (1 / 𝔪) (k 0) ω x : ℝ) : ℂ) - (E : ℂ)‖ ≤ 1 + (5 + 1 / c₀) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [Complex.norm_real, Real.norm_eq_abs]; exact hX x
          · rw [Complex.norm_real, Real.norm_eq_abs]; exact hE
        linarith [hβν x])
    rw [← hGd] at hb
    have hle : m.im * (5 + 3 * (7 + 1 / c₀)) ≤ 𝔟 ^ dExp := by
      have e : 5 + 3 * (7 + 1 / c₀) = 26 + 3 / c₀ := by ring
      rw [e]
      refine le_trans (mul_le_mul_of_nonneg_right hYup (by positivity)) (le_trans ?_ hpow)
      exact le_of_eq (by ring)
    have h0 : 0 ≤ m.im * (5 + 3 * (7 + 1 / c₀)) := by positivity
    intro x
    refine (hb x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => sq_nonneg _))
    exact pow_le_pow_left₀ h0 hle 2
  -- the scales
  have hK' : 𝔪 / d.m = m.im := by
    rw [hdm]
    field_simp
  have hYC' : C⁻¹ ≤ 𝔪 / d.m := by
    rw [hK']
    refine le_trans (inv_anti₀ hc2 hcC) (le_trans (le_of_eq ?_) hYlo)
    rw [one_div, inv_inv]
  have hYlog : 𝔪 / d.m ≤ C * Real.log 𝔪 := by
    rw [hK']
    refine le_trans hYup (le_trans ?_ (mul_le_mul_of_nonneg_right h3C (by linarith)))
    have := mul_le_mul_of_nonneg_left (show 2 + Real.log 𝔪 ≤ 3 * Real.log 𝔪 by linarith) hC₀.le
    linarith
  have hes : Real.exp (gridTime g (k 0)) ≤ 2 * 𝔪 ^ dExp := by
    have e : Real.exp (gridTime g (k 0)) = 𝔟 ^ dExp := by
      rw [hs, Real.rpow_def_of_pos h𝔟0, mul_comm]
    rw [e]
    refine (Real.rpow_le_rpow h𝔟0.le h𝔟2 hd0.le).trans ?_
    rw [Real.mul_rpow zero_le_two h𝔪0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔪0.le _)
    have := Real.rpow_le_rpow_of_exponent_le one_le_two hd1
    rwa [Real.rpow_one] at this
  have hsplit : ∀ j : ℕ, 𝔪 ^ ((j : ℝ) + dExp) = 𝔪 ^ dExp * 𝔪 ^ j := fun j => by
    rw [Real.rpow_add h𝔪0, Real.rpow_natCast, mul_comm]
  have hpd : 0 < 𝔪 ^ dExp := Real.rpow_pos_of_pos h𝔪0 _
  have hpd1 : 1 ≤ 𝔪 ^ dExp := Real.one_le_rpow h𝔪1 hd0.le
  have hinvβ : 1 / d.β = 𝔪 * Real.exp (gridTime g (k 0)) / m.im ^ 2 := by
    rw [hβ, Real.exp_neg]
    field_simp
  have hβs : 1 / d.β ≤ 𝔪 ^ (61 + dExp) := by
    have h1 : 1 / d.β ≤ 𝔪 ^ dExp * 𝔪 * (2 / c₀ ^ 2) := by
      rw [hinvβ]
      have h2 : 𝔪 * Real.exp (gridTime g (k 0)) / m.im ^ 2 ≤ 𝔪 * (2 * 𝔪 ^ dExp) / c₀ ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hes h𝔪0.le) (by positivity)
          (pow_le_pow_left₀ hc₀.le hYlo 2)
      exact h2.trans (le_of_eq (by ring))
    have h2 : 𝔪 * (2 / c₀ ^ 2) ≤ 𝔪 ^ 61 := by
      refine le_trans (mul_le_mul_of_nonneg_left m9 h𝔪0.le) ?_
      rw [← sq]
      exact pow_le_pow_right₀ h𝔪1 (by norm_num)
    have e : (61 : ℝ) + dExp = ((61 : ℕ) : ℝ) + dExp := by norm_num
    rw [e, hsplit 61]
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hpd.le
  have hhs : 1 / Real.sqrt d.h ≤ 𝔪 ^ (31 + dExp) := by
    have h0 : 1 / d.h = d.m * (1 / d.β) := by
      unfold RespData.h
      rw [one_div_div, mul_one_div]
    have h1 : 1 / d.h ≤ 𝔪 ^ dExp * 𝔪 ^ 2 * (2 / c₀ ^ 3) := by
      rw [h0, hdm, hinvβ]
      have h2 : 𝔪 / m.im * (𝔪 * Real.exp (gridTime g (k 0)) / m.im ^ 2) =
          𝔪 ^ 2 * Real.exp (gridTime g (k 0)) / m.im ^ 3 := by
        field_simp
      have h3 : 𝔪 ^ 2 * Real.exp (gridTime g (k 0)) / m.im ^ 3 ≤
          𝔪 ^ 2 * (2 * 𝔪 ^ dExp) / c₀ ^ 3 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hes (by positivity))
          (by positivity) (pow_le_pow_left₀ hc₀.le hYlo 3)
      rw [h2]
      exact h3.trans (le_of_eq (by ring))
    have h4 : 𝔪 ^ 2 * (2 / c₀ ^ 3) ≤ (𝔪 ^ 31) ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left m8 (by positivity)) ?_
      rw [← pow_succ, ← pow_mul]
      exact pow_le_pow_right₀ h𝔪1 (by norm_num)
    have h5 : 1 / d.h ≤ (𝔪 ^ (31 + dExp)) ^ 2 := by
      have e : (31 : ℝ) + dExp = ((31 : ℕ) : ℝ) + dExp := by norm_num
      rw [e, hsplit 31, mul_pow]
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul ?_ h4 (by positivity) (by positivity)
      rw [sq]
      exact le_mul_of_one_le_left hpd.le hpd1
    have h6 := Real.sqrt_le_sqrt h5
    rw [Real.sqrt_sq (Real.rpow_nonneg h𝔪0.le _), one_div, Real.sqrt_inv, ← one_div] at h6
    exact h6
  exact ⟨hfield, hQ, hL, hJ, hBA4, hmix, fun w hw x => (o10 w hw x).trans hCPC, hmixN, hsp', hU,
    hGinv, hYC', hYlog, hhs, hβs, hl32⟩

/-- The local Poincaré inequality before the first join, over every frame, with a constant of the
frame. -/
theorem start_poinc : FrameGen (fun U => ∃ Cg₀ : ℝ, 0 < Cg₀ ∧ ∀ t2 : Tier2, t2.OK →
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ _ _ d _ => LocalPoinc d Cg₀)) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ hcf hCf _ hOK
  obtain ⟨hB, hR, hS, -, hD, -⟩ := hOK
  have hκ : 0 < min 1 cf := lt_min one_pos hcf
  refine ⟨12800 / min 1 cf, by positivity, fun t2 _ Ab hAb B₀ DS aρ CF Cc _ t6 _ => ?_⟩
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC, hϑ0, -⟩ := hok
  simp only at hC hϑ0
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨𝔪₁, h1⟩ := hB Ab
  obtain ⟨𝔪₂, h2⟩ := hR Ab
  obtain ⟨𝔪₃, h3⟩ := hD ⟨Cs, jmax, C, ϑ⟩ hϑ0 hC0 (1 / 10) (by norm_num) Ab
  obtain ⟨𝔪₄, h4⟩ := sj_room C₀ Ab hC₀ hAb
  obtain ⟨𝔪₅, h5⟩ := hS Ab
  refine ⟨0, max 𝔪₁ (max 𝔪₂ (max 𝔪₃ (max 𝔪₄ (max 𝔪₅ (max 1 (81 * C₀ ^ 2)))))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ t8 s₀ A B _ c ω _ ℰ d hord
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := h𝔪
  obtain ⟨h𝔟0, -, h𝔪𝔟, -, -, -, hroot, -, hk⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  obtain ⟨hYlo, hYup, -⟩ := h2 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m2 hf
  obtain ⟨hΔ0, hΔ1⟩ := h3 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m3 hf
  obtain ⟨hΛ, h𝔟1, hsmall, hpow⟩ := h4 𝔪 𝔟 m4 h𝔟0 h𝔪𝔟
  have hsym := h5 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m5 hf
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hs : gridTime g (k 0) = dExp * Real.log 𝔟 := hk.2.2.1
  obtain ⟨o1, o2, o3, -⟩ := hord
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = U.delta t8 𝔟 m.im := ⟨_, rfl⟩
  rw [← hΔ] at o1 o2 o3
  change 0 ≤ U.delta t8 𝔟 m.im at hΔ0
  change U.delta t8 𝔟 m.im ≤ 1 / 10 at hΔ1
  rw [← hΔ] at hΔ0 hΔ1
  have hRS : RootState d := sj_root hk.1 h𝔪0 hY h𝔟1 (by linarith) o1
  have hL := sj_half d hRS _ Δ hΔ0 (by linarith) o2 o3
  -- the time `s₀`
  have hs0 : 0 ≤ gridTime g (k 0) := by rw [hs]; linarith
  have hes : Real.exp (gridTime g (k 0)) = 𝔟 ^ dExp := by
    rw [hs, Real.rpow_def_of_pos h𝔟0, mul_comm]
  have hes2 : 2 ≤ Real.exp (gridTime g (k 0)) := by
    have := Real.add_one_le_exp (gridTime g (k 0))
    linarith
  have hYes : m.im ≤ Real.exp (gridTime g (k 0)) := by
    rw [hes]
    exact hYup.trans hpow
  have hY𝔪 : m.im ≤ 𝔪 := by
    have h1 := sj_log C₀ 𝔪 hC₀ m6 m7
    have h2 : C₀ * (2 + Real.log 𝔪) ≤ C₀ * (5 + 2 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    exact hYup.trans (h2.trans h1)
  -- the free data and the reference flow
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨-, hc0, -, hLap⟩ := sj_free E (1 / 𝔪) hγ m hroot
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : RespData l, d₀ = clData E (1 / 𝔪) m.im (0, 0) (fun _ => m) :=
    ⟨_, rfl⟩
  rw [← hd₀] at hc0 hLap
  obtain ⟨a, ha⟩ : ∃ a : Site l → ℝ, a = fun ξ =>
      1 - (freePhat l (1 / 𝔪) ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) ξ).re := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = d₀.β / d₀.m := ⟨_, rfl⟩
  have hc₁v : c₁ = (1 / 𝔪) ^ 2 * m.im ^ 3 := hc₁.trans hc0
  have hc₁0 : 0 < c₁ := by rw [hc₁v]; positivity
  have hLap' : d₀.Lap = inverse_circ (fun ξ => c₁ * a ξ) := by rw [hc₁, ha]; exact hLap
  have haeven : ∀ ξ, a (-ξ) = a ξ := fun ξ => by
    simp only [ha, sj_Phat_even]
  have ha0 : a 0 = 0 := by
    have := sj_Phat_zero E (1 / 𝔪) hγ m hroot
    simp only [ha, this, sub_self]
  have hzim : (PathWarm.freeZ 𝔪 E m).im = m.im / 𝔪 := by
    change ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add, one_div_mul_eq_div]
  have hapos : ∀ ξ, ξ ≠ 0 → 0 < a ξ := by
    intro ξ hξ
    have h := (hsym.1 ξ).2.2.1
    have hv : 0 < (freqNorm l ξ / (PathWarm.freeZ 𝔪 E m).im) ^ 2 := by
      have := sj_freqNorm_pos ξ hξ
      rw [hzim]; positivity
    have h0 : 0 < cf * min 1 ((freqNorm l ξ / (PathWarm.freeZ 𝔪 E m).im) ^ 2) / m.im :=
      div_pos (mul_pos hcf (lt_min one_pos hv)) hY
    rw [ha]
    exact h0.trans_le h
  have href := (sj_ref a haeven ha0 hapos c₁ hc₁0 (gridTime g (k 0)) hs0).2
  obtain ⟨σ, hσ⟩ : ∃ σ : Site l → ℝ, σ = fun ξ => if ξ = 0 then 0 else
      ((c₁ * a ξ)⁻¹ + c₁⁻¹ * (Real.exp (gridTime g (k 0)) - 1))⁻¹ := ⟨_, rfl⟩
  have hbar : refL d₀.Lap c₁ (gridTime g (k 0)) = inverse_circ σ := by
    rw [hLap', hσ]; exact href
  -- the scale `h`
  have hhv : d.h = c₁ * Real.exp (-gridTime g (k 0)) := by
    have hdd : d = clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0) := stagePreE_zero ..
    rw [hdd, hc₁v]
    change m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (k 0))) / (1 / (1 / 𝔪 * m.im)) = _
    field_simp
  have hh0 : 0 < d.h := by rw [hhv]; exact mul_pos hc₁0 (Real.exp_pos _)
  have hh1 : d.h ≤ 1 := by
    rw [hhv, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), hc₁v, div_pow, one_pow,
      one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have h1 : m.im ^ 2 ≤ 𝔪 ^ 2 := pow_le_pow_left₀ hY.le hY𝔪 2
    have h2 := mul_le_mul h1 hYes hY.le (sq_nonneg _)
    calc m.im ^ 3 = m.im ^ 2 * m.im := by ring
      _ ≤ 𝔪 ^ 2 * Real.exp (gridTime g (k 0)) := h2
      _ = _ := by ring
  have hform := formSymbol_of_frameSymbol l 𝔪 E m cf Cf (gridTime g (k 0)) hcf hCf hY hYes hes2
    hsym
  refine sj_poinc_core d (min 1 cf) hκ σ hh0 hh1 (fun ξ => ?_) ?_
  · by_cases hξ : ξ = 0
    · have h0 : freqNorm l (0 : Site l) = 0 := by
        simp [freqNorm, cyclicDist]
      simp [hσ, hξ, h0]
    · have hA := hapos ξ hξ
      have h := (hform ξ).1
      have eA : 1 - (freePhat l (1 / 𝔪) (PathWarm.freeZ 𝔪 E m) ξ).re = a ξ := by rw [ha]; rfl
      rw [eA] at h
      have eu : Real.exp (gridTime g (k 0)) / (m.im * (PathWarm.freeZ 𝔪 E m).im ^ 2) *
          freqNorm l ξ ^ 2 = freqNorm l ξ ^ 2 / d.h := by
        rw [hzim, hhv, hc₁v, Real.exp_neg]
        field_simp
      rw [eu] at h
      have esig : σ ξ = d.h * (a ξ / (Real.exp (-gridTime g (k 0)) +
          (1 - Real.exp (-gridTime g (k 0))) * a ξ)) := by
        have he : 0 ≤ Real.exp (gridTime g (k 0)) - 1 := by linarith
        have hden : 0 < 1 + (Real.exp (gridTime g (k 0)) - 1) * a ξ := by
          have := mul_nonneg he hA.le
          linarith
        have e1 : Real.exp (-gridTime g (k 0)) + (1 - Real.exp (-gridTime g (k 0))) * a ξ =
            (1 + (Real.exp (gridTime g (k 0)) - 1) * a ξ) / Real.exp (gridTime g (k 0)) := by
          rw [Real.exp_neg]; field_simp
        have e2 : (c₁ * a ξ)⁻¹ + c₁⁻¹ * (Real.exp (gridTime g (k 0)) - 1) =
            (1 + (Real.exp (gridTime g (k 0)) - 1) * a ξ) / (c₁ * a ξ) := by
          field_simp
        simp only [hσ, hξ, ↓reduceIte]
        rw [e1, e2, inv_div, hhv, Real.exp_neg]
        field_simp
      rw [esig]
      have h' := mul_le_mul_of_nonneg_left h hh0.le
      refine le_trans (le_of_eq ?_) h'
      ring
  · rw [← hbar]
    have e : (ref0 l c).Lap = d₀.Lap := by rw [hd₀]; rfl
    have e' : (ref0 l c).β / (ref0 l c).m = c₁ := by rw [hc₁, hd₀]; rfl
    rw [e, e'] at hL
    exact hL

/-! ### The fixed-shift ratio across the first join -/

/-- The mixed norm is unchanged when the masses are multiplied by `e⁴` and the kernel is
conjugated by `diag e`. -/
private lemma sj_mix (c c' e : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (t : ℝ)
    (hc : ∀ x, 0 < c x) (he : ∀ x, 0 < e x) (hcc : ∀ x, c' x = c x * e x ^ 4)
    (h : MixLe c M t) :
    MixLe c' (diagonal (fun x => ((e x : ℝ) : ℂ)) * M * diagonal (fun x => ((e x : ℝ) : ℂ))) t := by
  intro x
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Site l) (Site l) ℂ, E = diagonal (fun x => ((e x : ℝ) : ℂ)) :=
    ⟨_, rfl⟩
  have hEv : ∀ (z : Site l → ℂ) a, ‖(E *ᵥ z) a‖ = e a * ‖z a‖ := fun z a => by
    rw [hE, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he a).le]
  have h4 : wNorm 4 c' ((E * M * E) *ᵥ x) = wNorm 4 c (M *ᵥ (E *ᵥ x)) := by
    have ev : (E * M * E) *ᵥ x = E *ᵥ (M *ᵥ (E *ᵥ x)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    unfold wNorm
    rw [ev]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hca := (hc a).le
    have hea := (he a).le
    rw [hEv, hcc, show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one,
      Real.mul_rpow hea (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    have := (he a).ne'
    have := (hc a).ne'
    field_simp
  have h43 : wNorm (4 / 3) c' x = wNorm (4 / 3) c (E *ᵥ x) := by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hca := (hc a).le
    have hea := (he a).le
    have e1 : (1 : ℝ) - 4 / 3 / 2 = 1 / 3 := by norm_num
    have e2 : (e a ^ 4) ^ (1 / 3 : ℝ) = e a ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (e a) 4, ← Real.rpow_mul hea]
      norm_num
    rw [hEv, hcc, e1, Real.mul_rpow hca (pow_nonneg hea _), e2,
      Real.mul_rpow hea (norm_nonneg _)]
    ring
  rw [← hE, h4, h43]
  exact h _

/-- The first join: a fixed-shift ratio `1/2` in the masses of the incoming state is a ratio at
most one in the masses after the join. -/
theorem start_fixed (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ 𝔟₀ : ℝ, ∀ (l : ℕ) [NeZero l] (𝔟 : ℝ), 𝔟₀ ≤ 𝔟 →
    ∀ (d d' : RespData l) (Ab aEnd bS s₀ s Q vlo vhi : ℝ) (A : ℝ → ℝ)
      (ℰ : Matrix (Site l) (Site l) ℝ), RootState d → RootState d' → d'.m = d.m → d'.β = d.β →
      (∀ x, C₁⁻¹ ≤ d.y x) → 0 ≤ Q → FixedRatioLine d d 𝔟 Q (1 / 2) vlo vhi →
      JoinOK 𝔟 Ab aEnd bS A s₀ d d' ℰ s → FixedRatioLine d' d 𝔟 Q 1 vlo vhi := by
  refine ⟨1, fun l _ 𝔟 h𝔟 d d' _ _ _ _ _ Q vlo vhi _ _ hd hd' hm hβ _ hQ hline _ => ?_⟩
  have hβ0 : 0 < d.β := hd.1
  have hm0 : 0 < d.m := hd.2.1
  have hy : ∀ x, 0 < d.y x := by
    obtain ⟨-, -, H, E, -, hν, -⟩ := hd
    exact hν.2.2
  have hy' : ∀ x, 0 < d'.y x := by
    obtain ⟨-, -, H, E, -, hν, -⟩ := hd'
    exact hν.2.2
  obtain ⟨e, he⟩ : ∃ e : Site l → ℝ, e = fun x => Real.sqrt (d'.y x) / Real.sqrt (d.y x) :=
    ⟨_, rfl⟩
  have he0 : ∀ x, 0 < e x := fun x => by
    rw [he]
    exact div_pos (Real.sqrt_pos.mpr (hy' x)) (Real.sqrt_pos.mpr (hy x))
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    mul_pos (div_pos hβ0 hm0) (pow_pos (hy x) 2)
  have hcc : ∀ x, d'.mass x = d.mass x * e x ^ 4 := by
    intro x
    have h1 : e x ^ 2 = d'.y x / d.y x := by
      rw [he]
      simp only [div_pow, Real.sq_sqrt (hy' x).le, Real.sq_sqrt (hy x).le]
    have h2 : d'.h = d.h := by unfold RespData.h; rw [hm, hβ]
    unfold RespData.mass
    rw [h2, show e x ^ 4 = (e x ^ 2) ^ 2 by ring, h1]
    have := (hy x).ne'
    field_simp
  have hrd : ratioDiag d' d = diagonal (fun x => ((e x : ℝ) : ℂ)) := by
    unfold ratioDiag
    congr 1
    funext x
    have hsb : Real.sqrt d.β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
    rw [hβ, Real.sqrt_mul hβ0.le, Real.sqrt_mul hβ0.le, mul_div_mul_left _ _ hsb, he]
  have hrd1 : ratioDiag d d = 1 := by
    unfold ratioDiag
    rw [← diagonal_one]
    congr 1
    funext x
    rw [div_self (Real.sqrt_pos.mpr (mul_pos hβ0 (hy x))).ne', Complex.ofReal_one]
  have hF : ∀ v, fixedShift d d v = shiftRes d v := fun v => by
    unfold fixedShift
    rw [hrd1, Matrix.one_mul, Matrix.mul_one]
  have hF' : ∀ v, fixedShift d' d v = diagonal (fun x => ((e x : ℝ) : ℂ)) * shiftRes d v *
      diagonal (fun x => ((e x : ℝ) : ℂ)) := fun v => by
    unfold fixedShift
    rw [hrd]
  have hIm : ∀ M : Matrix (Site l) (Site l) ℂ,
      Warm.imPart (diagonal (fun x => ((e x : ℝ) : ℂ)) * M *
        diagonal (fun x => ((e x : ℝ) : ℂ))) = diagonal (fun x => ((e x : ℝ) : ℂ)) *
          Warm.imPart M * diagonal (fun x => ((e x : ℝ) : ℂ)) := by
    intro M
    have hs : (diagonal (fun x => ((e x : ℝ) : ℂ)))ᴴ = diagonal (fun x => ((e x : ℝ) : ℂ)) := by
      rw [diagonal_conjTranspose]
      congr 1
      funext x
      simp
    unfold Warm.imPart
    rw [conjTranspose_mul, conjTranspose_mul, hs, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have hmono : ∀ (M : Matrix (Site l) (Site l) ℂ) (t t' : ℝ), t ≤ t' → MixLe d'.mass M t →
      MixLe d'.mass M t' := by
    intro M t t' htt h x
    refine (h x).trans (mul_le_mul_of_nonneg_right htt ?_)
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (by rw [hcc]; exact (mul_pos (hmass a) (pow_pos (he0 a) 4)).le) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  have h𝔟0 : 0 ≤ 𝔟 := le_trans zero_le_one h𝔟
  refine ⟨?_, fun v hv => ?_⟩
  · rw [hF']
    have h := hline.1
    rw [hF] at h
    exact hmono _ _ _ (by linarith) (sj_mix d.mass d'.mass e _ _ hmass he0 hcc h)
  · rw [hF', hIm]
    have h := hline.2 v hv
    rw [hF] at h
    refine hmono _ _ _ ?_ (sj_mix d.mass d'.mass e _ _ hmass he0 hcc h)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg h𝔟0 _)) hQ

end Anderson2D.Stage
