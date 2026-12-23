module

public import Anderson2D.Return.JumpDefs
public import Anderson2D.Stage.Caps
public import Anderson2D.Stage.Window
public import Anderson2D.Evol.Reference

/-!
# The local Poincaré inequality at a join

The grid-free form of (15.17) [co:grid], its derivation from the incoming form inequality and
the free lower bound of (12.2) [fr:freq], and the relative form error of line 4 of (15.3)
[co:active].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

section JgFourier

open Anderson2D.Fourier

private theorem jg_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem jg_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem jg_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem jg_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem jg_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem jg_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem jg_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem jg_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [jg_phase_negk, jg_phase_neg]
      _ = phase l x (k + -k') := by
          rw [jg_phase_comm k, jg_phase_comm (-k'), jg_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, jg_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]
private theorem jg_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, jg_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem jg_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, jg_phase_add, jg_phase_neg]

private theorem jg_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    jg_phase_neg]

private theorem jg_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← jg_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, jg_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem jg_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [jg_ker_real σ hσ, jg_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem jg_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem jg_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, jg_circ_map σ hσ, jg_circ_map τ hτ, jg_circ_map _ (jg_even_mul hσ hτ)]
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
          rw [jg_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem jg_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => jg_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem jg_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem jg_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), jg_card,
    jg_Nc]
  simp only [↓reduceIte, jg_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem jg_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem jg_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem jg_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := jg_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem jg_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [jg_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (jg_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem jg_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, jg_constProj, ← hδ, ← jg_circ_add, jg_circ_inv _ hse hs, ← jg_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem jg_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, jg_constProj, ← jg_circ_one, ← jg_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem jg_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem jg_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, jg_ker_sub, Finset.sum_mul]
    rw [jg_sum3]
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

/-! ### The free data at the state `(0, 0)` -/

private theorem jg_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [jg_phase_negk, dispersion_neg]

private theorem jg_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← jg_F_neg z (a - b)]
  simp [freeKernel]

private theorem jg_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← jg_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [jg_F_neg]

private theorem jg_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := jg_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, jg_phase_negk, jg_phase_neg]
  rw [h2, Complex.conj_re]

private theorem jg_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← jg_phase_add, jg_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), jg_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem jg_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, jg_Phat_real, jg_Phat_inv, Complex.ofReal_re]
  rw [jg_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem jg_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, jg_circ_smul, jg_circ_sub, jg_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, jg_circ_Phat, RespData.Lap, Matrix.sub_apply,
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
private theorem jg_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, jg_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), jg_offConst, ← jg_circ_smul,
      ← jg_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, jg_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem jg_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem jg_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases jg_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem jg_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases jg_cd_eq j with e | e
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
private theorem jg_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := jg_quad (fun _ => (1 : ℝ)) f
  rw [jg_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (jg_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

/-! ### The symbol `a₀` under the free gap data -/

private theorem jg_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (jg_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (jg_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem jg_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [jg_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, jg_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- A residue lifts to an integer whose absolute value is the cyclic distance to `0`. -/
private theorem jg_rep (a : ZMod l) : ∃ t : ℤ, (t : ZMod l) = a ∧ t.natAbs = cyclicDist a 0 := by
  rcases jg_cd_eq a with e | e
  · exact ⟨(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩
  · exact ⟨-(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩

omit [NeZero l] in
/-- The torus distance from `0` as the maximum of the two cyclic distances to `0`. -/
private theorem jg_td_zero (v : Site l) :
    torusDist 0 v = max (cyclicDist v.1 0) (cyclicDist v.2 0) := by
  simp only [torusDist, cyclicDist, Prod.fst_zero, Prod.snd_zero, zero_sub, sub_zero]
  rw [min_comm (-v.1).val, min_comm (-v.2).val]

omit [NeZero l] in
/-- The cyclic distance is the distance of the difference to `0`. -/
private theorem jg_cd_sub (x z : ZMod l) : cyclicDist x z = cyclicDist (z - x) 0 := by
  unfold cyclicDist
  rw [sub_zero, zero_sub, neg_sub, min_comm]

omit [NeZero l] in
/-- The torus distance is the distance of the difference to `0`. -/
private theorem jg_td_sub (x z : Site l) : torusDist x z = torusDist 0 (z - x) := by
  rw [jg_td_zero]
  simp only [torusDist, jg_cd_sub x.1 z.1, jg_cd_sub x.2 z.2, Prod.fst_sub, Prod.snd_sub]

omit [NeZero l] in
private theorem jg_sq_natAbs (a : ℤ) : (a : ℝ) ^ 2 = ((a.natAbs : ℕ) : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The multiplier of a translation: `|e^{iξ·v} − 1|² ≤ min(4, 2|ξ|²|v|_∞²)`. -/
private theorem jg_phase_sub_one (k v : Site l) :
    ‖phase l k v - 1‖ ^ 2 ≤ min 4 (2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2) := by
  obtain ⟨a1, ha1, hna1⟩ := jg_rep k.1
  obtain ⟨a2, ha2, hna2⟩ := jg_rep k.2
  obtain ⟨b1, hb1, hnb1⟩ := jg_rep v.1
  obtain ⟨b2, hb2, hnb2⟩ := jg_rep v.2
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
      rw [hnb1, jg_td_zero]; exact_mod_cast le_max_left _ _
    rw [jg_sq_natAbs]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hT2 : (b2 : ℝ) ^ 2 ≤ (torusDist 0 v : ℝ) ^ 2 := by
    have : (b2.natAbs : ℝ) ≤ (torusDist 0 v : ℝ) := by
      rw [hnb2, jg_td_zero]; exact_mod_cast le_max_right _ _
    rw [jg_sq_natAbs]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l) ^ 2 * ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) := by
    unfold freqNorm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    congr 2
    · rw [← hna1, jg_sq_natAbs]
    · rw [← hna2, jg_sq_natAbs]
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
private theorem jg_shift_hat (f : Site l → ℝ) (v k : Site l) :
    ∑ x, ((f (x + v) - f x : ℝ) : ℂ) * phase l k x =
      (phase l k (-v) - 1) * ∑ x, (f x : ℂ) * phase l k x := by
  have h1 : ∑ x, (f (x + v) : ℂ) * phase l k x =
      phase l k (-v) * ∑ x, (f x : ℂ) * phase l k x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    have : phase l k x = phase l k (x + v) * phase l k (-v) := by
      rw [← jg_phase_add, add_neg_cancel_right]
    rw [this]
    ring
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h1]
  ring

/-- Parseval for a translation difference:
`Σ_x (f(x + v) − f(x))² = l⁻²Σ_k |e^{iξ_k·v} − 1|²|f̂_k|²`. -/
private theorem jg_diff_parseval (f : Site l → ℝ) (v : Site l) :
    ∑ x, (f (x + v) - f x) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have h := jg_parseval (fun x => f (x + v) - f x)
  have hN := (jg_l2 (l := l)).ne'
  simp only [jg_shift_hat, norm_mul] at h
  have hn : ∀ k : Site l, ‖phase l k (-v) - 1‖ = ‖phase l k v - 1‖ := fun k => by
    rw [jg_phase_neg, show (starRingEnd ℂ) (phase l k v) - 1 = starRingEnd ℂ (phase l k v - 1) by
      simp, RCLike.norm_conj]
  simp only [hn, mul_pow] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

/-- `#{v : |v|_∞ ≤ P} ≤ (2(P + 1))²`. -/
private theorem jg_count_td (P : ℝ) (hP : 0 ≤ P) :
    ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ P then (1 : ℝ) else 0) ≤ (2 * (P + 1)) ^ 2 := by
  have hle : ∀ v : Site l, (if (torusDist 0 v : ℝ) ≤ P then (1 : ℝ) else 0) ≤
      (if (cyclicDist v.1 0 : ℝ) ≤ P then (1 : ℝ) else 0) *
        (if (cyclicDist v.2 0 : ℝ) ≤ P then (1 : ℝ) else 0) := by
    intro v
    by_cases h : (torusDist 0 v : ℝ) ≤ P
    · rw [jg_td_zero] at h
      have h1 : (cyclicDist v.1 0 : ℝ) ≤ P := le_trans (by exact_mod_cast le_max_left _ _) h
      have h2 : (cyclicDist v.2 0 : ℝ) ≤ P := le_trans (by exact_mod_cast le_max_right _ _) h
      rw [jg_td_zero, ite_eq_left (by exact_mod_cast h), ite_eq_left h1, ite_eq_left h2]
      norm_num
    · rw [ite_eq_right h]
      positivity
  calc _ ≤ ∑ v : Site l, (if (cyclicDist v.1 0 : ℝ) ≤ P then (1 : ℝ) else 0) *
        (if (cyclicDist v.2 0 : ℝ) ≤ P then (1 : ℝ) else 0) := Finset.sum_le_sum fun v _ => hle v
    _ = (∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ P then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (2 * (P + 1)) ^ 2 := by
        have := jg_count_cd (l := l) P hP
        have h0 : 0 ≤ ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ P then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun j _ => by positivity
        exact pow_le_pow_left₀ h0 this 2

/-- The multiplier of the translations of range `4ℓ`:
`Σ_{|v|_∞ ≤ 4ℓ}|e^{iξ·v} − 1|² ≤ 3200 ℓ² min(1, ℓ²|ξ|²)`, `ℓ² = 1/h`. -/
private theorem jg_mult_ub (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (k : Site l) :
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
      refine (jg_phase_sub_one k v).trans ?_
      refine min_le_min le_rfl ?_
      have hT : (torusDist 0 v : ℝ) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hv 2
      calc 2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2 ≤ 2 * θ2 * (4 * L) ^ 2 := by
            rw [← hθ2]; gcongr
        _ = 32 * (θ2 / h) := by rw [mul_pow, hL2]; field_simp; ring
    · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
  have hM0 : 0 ≤ M := le_min (by norm_num) (by positivity)
  have hcnt := jg_count_td (l := l) (4 * L) (by positivity)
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
private theorem jg_lhs (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (f : Site l → ℝ) :
    h ^ 2 * ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0) ≤
      3200 * h * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
  have e1 : ∀ x : Site l, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2
      else 0) = ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (f (x + v) - f x) ^ 2
      else 0) := by
    intro x
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    simp only [Equiv.subRight_apply, jg_td_sub x z, add_sub_cancel]
    have : (f x - f z) ^ 2 = (f z - f x) ^ 2 := by ring
    rw [this]
  have e2 : ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0) =
      ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2
        else 0) := by
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · exact jg_diff_parseval f v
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
        exact jg_mult_ub h hh hh1 k
    _ = 3200 * h * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
        have : ∀ k : Site l, 3200 / h * min 1 (freqNorm l k ^ 2 / h) *
            ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 =
            (3200 / h) * (min 1 (freqNorm l k ^ 2 / h) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) :=
          fun k => by ring
        simp only [this, ← Finset.mul_sum]
        field_simp
/-- `log(1 + t) ≥ t/(1 + t)`. -/
private theorem jg_log_ge (t : ℝ) (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + t) (by linarith)
  have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  linarith

/-- `log(1 + t) ≥ ½ min(1, t)`. -/
private theorem jg_log_half (t : ℝ) (ht : 0 ≤ t) : min 1 t / 2 ≤ Real.log (1 + t) := by
  refine le_trans ?_ (jg_log_ge t ht)
  rw [le_div_iff₀ (by linarith)]
  rcases le_total 1 t with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; nlinarith

/-- The multiplier of `ℒ̄_s` at a nonzero frequency with `a₀ = A`:
`(c₀A/(1 + (e^s − 1)A)) ≥ (c₀e^{−s}/2) min(1, e^sA)`. -/
private theorem jg_sigma_lb (c₀ s A : ℝ) (hc : 0 < c₀) (hs : 0 ≤ s) (hA : 0 < A) :
    c₀ * Real.exp (-s) / 2 * min 1 (Real.exp s * A) ≤
      ((c₀ * A)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ := by
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  set E := Real.exp s with hE
  have hE0 : 0 < E := by positivity
  have hEe : Real.exp (-s) = E⁻¹ := Real.exp_neg s
  have hden : 0 < 1 + (E - 1) * A := by nlinarith
  have hform : ((c₀ * A)⁻¹ + c₀⁻¹ * (E - 1))⁻¹ = c₀ * A / (1 + (E - 1) * A) := by
    field_simp
  rw [hform, hEe, le_div_iff₀ hden]
  rcases le_total 1 (E * A) with h1 | h1
  · rw [min_eq_left h1]
    have key : E⁻¹ / 2 * (1 + (E - 1) * A) ≤ A := by
      rw [show E⁻¹ / 2 * (1 + (E - 1) * A) = (1 + (E - 1) * A) / (2 * E) by field_simp,
        div_le_iff₀ (by positivity)]
      nlinarith
    calc c₀ * E⁻¹ / 2 * 1 * (1 + (E - 1) * A) = c₀ * (E⁻¹ / 2 * (1 + (E - 1) * A)) := by ring
      _ ≤ c₀ * A := mul_le_mul_of_nonneg_left key hc.le
  · rw [min_eq_right h1]
    have key : E⁻¹ / 2 * (E * A) * (1 + (E - 1) * A) ≤ A := by
      have : E⁻¹ / 2 * (E * A) = A / 2 := by field_simp
      rw [this]
      nlinarith
    calc c₀ * E⁻¹ / 2 * (E * A) * (1 + (E - 1) * A) =
        c₀ * (E⁻¹ / 2 * (E * A) * (1 + (E - 1) * A)) := by ring
      _ ≤ c₀ * A := mul_le_mul_of_nonneg_left key hc.le

/-- The lower bound on the free symbol `a₀` from the free gap data (12.2) [fr:freq], at a nonzero
frequency: `a₀ ≥ κ Y⁻¹ min(1, v²)` with `v = |ξ|/Im z`, for `κ = min(c/2, c/C, 1)`. -/
private theorem jg_a0_lb (L : ℕ) [NeZero L] (𝔪 E cg Cf C : ℝ) (m : ℂ) (hcg : 0 < cg) (hC : 0 < C)
    (hgap : FreeGapHyp L 𝔪 E m cg Cf) (hY : C⁻¹ ≤ m.im) (ξ : Site L) :
    min (min (cg / 2) (cg / C)) 1 / m.im *
        min 1 ((freqNorm L ξ / (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im) ^ 2) ≤
      1 - (freePhat L (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) ξ).re := by
  obtain ⟨-, -, -, hlow, hhigh⟩ := hgap ξ
  set z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m with hz
  set v : ℝ := freqNorm L ξ / z.im with hv
  set a₀ : ℝ := 1 - (freePhat L (1 / 𝔪) z ξ).re with ha₀
  have hYpos : 0 < m.im := lt_of_lt_of_le (inv_pos.mpr hC) hY
  set κ : ℝ := min (min (cg / 2) (cg / C)) 1 with hκ
  have hκ0 : 0 < κ := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hκ1 : κ ≤ 1 := min_le_right _ _
  have hκa : κ ≤ cg / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκb : κ ≤ cg / C := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : min 1 (v ^ 2) ≤ 1 := min_le_left _ _
  by_cases hv : v ≤ 𝔪 ^ (0.0001 : ℝ)
  · have h1 := hlow hv
    have h2 : min 1 (v ^ 2) / 2 ≤ Real.log (1 + v ^ 2) := jg_log_half _ (sq_nonneg v)
    calc κ / m.im * min 1 (v ^ 2) ≤ (cg / 2) / m.im * min 1 (v ^ 2) := by gcongr
      _ = cg * (min 1 (v ^ 2) / 2) / m.im := by ring
      _ ≤ cg * Real.log (1 + v ^ 2) / m.im := by gcongr
      _ ≤ a₀ := h1
  · have h1 := hhigh (lt_of_not_ge hv)
    push Not at hv
    calc κ / m.im * min 1 (v ^ 2) ≤ κ / m.im * 1 := by gcongr
      _ ≤ cg := by
          rw [mul_one, div_le_iff₀ hYpos]
          calc κ ≤ cg / C := hκb
            _ = cg * C⁻¹ := by ring
            _ ≤ cg * m.im := by gcongr
      _ ≤ a₀ := h1

/-- The multiplier of `ℒ̄_s` against `(h/2) κ min(1, |ξ|²/h)`, `h = c₀e^{−s}`, `c₀ = γ²Y³`, for
a nonzero frequency of size `θ` with `a₀ ≥ κY⁻¹min(1, (θ/(γY))²)` and `e^s ≥ Y/κ`. -/
private theorem jg_sym_lb (κ γ Y s θ A : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hγ : 0 < γ)
    (hY : 0 < Y) (hs : 0 ≤ s) (hes : Y / κ ≤ Real.exp s) (hθ : 0 < θ)
    (hA : κ / Y * min 1 ((θ / (γ * Y)) ^ 2) ≤ A) :
    γ ^ 2 * Y ^ 3 * Real.exp (-s) / 2 *
        (κ * min 1 (θ ^ 2 / (γ ^ 2 * Y ^ 3 * Real.exp (-s)))) ≤
      ((γ ^ 2 * Y ^ 3 * A)⁻¹ + (γ ^ 2 * Y ^ 3)⁻¹ * (Real.exp s - 1))⁻¹ := by
  have hc : 0 < γ ^ 2 * Y ^ 3 := by positivity
  have hv : 0 < (θ / (γ * Y)) ^ 2 := by positivity
  have hA0 : 0 < A := lt_of_lt_of_le (mul_pos (by positivity) (lt_min one_pos hv)) hA
  refine le_trans ?_ (jg_sigma_lb _ s A hc hs hA0)
  have hpos : 0 ≤ γ ^ 2 * Y ^ 3 * Real.exp (-s) / 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpos
  set t : ℝ := θ ^ 2 / (γ ^ 2 * Y ^ 3 * Real.exp (-s)) with ht
  have ht0 : 0 ≤ t := by positivity
  refine le_min ?_ ?_
  · have h1 : min 1 t ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ min 1 t := le_min zero_le_one ht0
    nlinarith
  · set r : ℝ := Real.exp s / Y with hr
    have hr1 : 1 ≤ r := by
      have h1 : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; linarith
      have h2 : 1 / κ ≤ r := by
        rw [hr, div_le_div_iff₀ hκ0 hY, one_mul]
        exact (div_le_iff₀ hκ0).mp hes
      linarith
    have hrv : r * (θ / (γ * Y)) ^ 2 = t := by
      rw [ht, hr, Real.exp_neg]
      field_simp
    have hrm : r * min 1 ((θ / (γ * Y)) ^ 2) = min r t := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one, hrv]
    calc κ * min 1 t ≤ κ * min r t := by gcongr
      _ = Real.exp s * (κ / Y * min 1 ((θ / (γ * Y)) ^ 2)) := by
          rw [← hrm, hr]; field_simp
      _ ≤ Real.exp s * A := by gcongr


end JgFourier

/-- The local Poincaré inequality behind (15.17) [co:grid], in grid-free form:
`ℓ⁻⁴Σ_{dist(x,z) ≤ 4ℓ}(f_x − f_z)² ≤ C_g⟨f, ℒf⟩`, `ℓ = h^{−1/2}`. -/
def LocalPoinc (d : RespData l) (Cg : ℝ) : Prop :=
  ∀ f : Site l → ℝ,
    d.h ^ 2 * ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (f x - f z) ^ 2 else 0) ≤
      Cg * (f ⬝ᵥ (d.Lap *ᵥ f))

section JgCore

open Anderson2D.Fourier

/-- The Fourier core of (15.17) [co:grid]: a Laplacian above the circulant of a symbol `σ` with
`σ_k ≥ (h/2)κ min(1, |ξ_k|²/h)` satisfies `LocalPoinc` with `C_g = 12800/κ`. -/
private theorem jg_poinc_core (d : RespData l) (κ : ℝ) (hκ : 0 < κ) (σ : Site l → ℝ)
    (hh : 0 < d.h) (hh1 : d.h ≤ 1)
    (hσ : ∀ k, d.h / 2 * (κ * min 1 (freqNorm l k ^ 2 / d.h)) ≤ σ k)
    (hLoew : ∀ f : Site l → ℝ,
      f ⬝ᵥ (((1 / 2 : ℝ) • inverse_circ σ) *ᵥ f) ≤ f ⬝ᵥ (d.Lap *ᵥ f)) :
    LocalPoinc d (12800 / κ) := by
  intro f
  have h1 := jg_lhs d.h hh hh1 f
  have h2 := hLoew f
  rw [Matrix.smul_mulVec, dotProduct_smul, jg_quad, smul_eq_mul] at h2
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

end JgCore

/-- (15.17) [co:grid] from the incoming form inequality `ℒ ⪰ ℒ̄_s/2` and the free lower bound
`a₀(ζ) ≳ Y⁻¹min(1, K²|ζ|²)` of (12.2) [fr:freq]: the reference state is the free
state of §13 at the root `m`, `c₀ = h₀`, `h = c₀e^{−s}` and `s ≥ d log 𝔟`. -/
theorem localPoinc_of_ref (cg Cf C Ab : ℝ) (hcg : 0 < cg) (hCf : 0 < Cf) (hC : 0 < C)
    (hAb : 1 ≤ Ab) :
    ∃ Cg 𝔪₀ : ℝ, 0 < Cg ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 4 ≤ (l : ℝ) → ∀ (E : ℝ) (m : ℂ),
      FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cf → C⁻¹ ≤ m.im →
      m.im ≤ C * Real.log 𝔪 →
      ∀ (d : RespData l) (s : ℝ),
      let d₀ : RespData l := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      dExp * Real.log 𝔟 ≤ s → d.h = d₀.h * Real.exp (-s) →
      (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) →
      LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap d₀.h s) d.Lap → LocalPoinc d Cg := by
  set κ : ℝ := min (min (cg / 2) (cg / C)) 1 with hκ
  have hκ0 : 0 < κ := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hdE : 0 < dExp := by unfold dExp; norm_num
  set X₀ : ℝ := max 1 (max (2 * C ^ 3) (2 * C * Ab ^ 2 / (κ * dExp ^ 2))) with hX₀
  refine ⟨12800 / κ, Real.exp X₀, by positivity, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟Ab l _ hev hl E m hroot hgap hY1 hY2 d s d₀ hs hh hy hLoew
  have hAb0 : 0 < Ab := by linarith
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪
  have hx : X₀ ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪pos).mpr h𝔪
  set x : ℝ := Real.log 𝔪 with hxdef
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 * C ^ 3 ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hx3 : 2 * C * Ab ^ 2 / (κ * dExp ^ 2) ≤ x :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have h𝔪1 : 1 < 𝔪 := (Real.log_pos_iff h𝔪pos.le).mp (by linarith)
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hcon
    push Not at hcon
    have : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one h𝔟.le hcon hAb0.le
    linarith
  have hlogb : x ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪pos h𝔟Ab
    rwa [Real.log_rpow h𝔟] at this
  have hs1 : dExp * x / Ab ≤ s := by
    calc dExp * x / Ab ≤ dExp * Real.log 𝔟 := by
          rw [div_le_iff₀ hAb0]; nlinarith
      _ ≤ s := hs
  have hs0 : 0 ≤ s := le_trans (by positivity) hs1
  have hCinv : 0 < C⁻¹ := inv_pos.mpr hC
  have hYpos : 0 < m.im := lt_of_lt_of_le hCinv hY1
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hfree : 0 < m.im ∧ d₀.β / d₀.m = (1 / 𝔪) ^ 2 * m.im ^ 3 ∧ d₀.m = 1 / ((1 / 𝔪) * m.im) ∧
      d₀.Lap = inverse_circ (fun k => d₀.β / d₀.m *
        (1 - (freePhat l (1 / 𝔪) ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re)) :=
    jg_free E (1 / 𝔪) hγ m hroot
  obtain ⟨-, hc₀, -, hLap⟩ := hfree
  set c₀ : ℝ := d₀.β / d₀.m with hc₀def
  have hc₀pos : 0 < c₀ := by rw [hc₀]; positivity
  have hdh : d.h = c₀ * Real.exp (-s) := hh
  have hY3 : m.im ^ 3 ≤ 𝔪 ^ 2 := by
    have h1 : m.im ^ 3 ≤ (C * x) ^ 3 := pow_le_pow_left₀ hYpos.le hY2 3
    have h2 : (2 * x) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (2 * x) :=
      Real.pow_div_factorial_le_exp (2 * x) (by linarith) 4
    have h3 : Real.exp (2 * x) = 𝔪 ^ 2 := by
      rw [show 2 * x = x + x by ring, Real.exp_add, hxdef, Real.exp_log h𝔪pos, sq]
    rw [h3] at h2
    have h4 : C ^ 3 * x ^ 3 ≤ x / 2 * x ^ 3 := by gcongr; linarith
    calc m.im ^ 3 ≤ (C * x) ^ 3 := h1
      _ = C ^ 3 * x ^ 3 := by ring
      _ ≤ x / 2 * x ^ 3 := h4
      _ ≤ (2 * x) ^ 4 / (Nat.factorial 4 : ℝ) := by
          norm_num [Nat.factorial]; nlinarith [pow_pos (by linarith : (0 : ℝ) < x) 4]
      _ ≤ 𝔪 ^ 2 := h2
  have hc₀1 : c₀ ≤ 1 := by
    rw [hc₀, div_pow, one_pow, one_div, ← div_eq_inv_mul, div_le_one (by positivity)]
    exact hY3
  have hes : m.im / κ ≤ Real.exp s := by
    have h1 : s ^ 2 / 2 ≤ Real.exp s := by
      have := Real.pow_div_factorial_le_exp s hs0 2
      simpa [Nat.factorial] using this
    have h2 : (dExp * x / Ab) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
    have h3 : C * x / κ ≤ (dExp * x / Ab) ^ 2 / 2 := by
      rw [div_le_iff₀ hκ0]
      have key : (dExp * x / Ab) ^ 2 / 2 * κ = κ * dExp ^ 2 * x ^ 2 / (2 * Ab ^ 2) := by
        field_simp
      rw [key, le_div_iff₀ (by positivity)]
      have h4 : 2 * C * Ab ^ 2 ≤ x * (κ * dExp ^ 2) := (div_le_iff₀ (by positivity)).mp hx3
      nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ x)]
    calc m.im / κ ≤ C * x / κ := by gcongr
      _ ≤ (dExp * x / Ab) ^ 2 / 2 := h3
      _ ≤ s ^ 2 / 2 := by gcongr
      _ ≤ Real.exp s := h1
  set z : ℂ := (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m with hz
  have hzim : z.im = (1 / 𝔪) * m.im := by simp [hz]
  set A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) z k).re with hA
  have hAeven : ∀ k, A (-k) = A k := fun k => by simp only [hA, jg_Phat_even]
  have hA0 : A 0 = 0 := by
    simp only [hA]
    rw [jg_Phat_zero E (1 / 𝔪) hγ m hroot]
    ring
  have hAlb : ∀ k, k ≠ 0 →
      κ / m.im * min 1 ((freqNorm l k / ((1 / 𝔪) * m.im)) ^ 2) ≤ A k := by
    intro k hk
    have := jg_a0_lb l 𝔪 E cg Cf C m hcg hC hgap hY1 k
    rwa [hzim] at this
  have hApos : ∀ k, k ≠ 0 → 0 < A k := by
    intro k hk
    refine lt_of_lt_of_le ?_ (hAlb k hk)
    have := jg_freqNorm_pos k hk
    have hv : 0 < (freqNorm l k / ((1 / 𝔪) * m.im)) ^ 2 := by positivity
    exact mul_pos (by positivity) (lt_min one_pos hv)
  have hLap' : d₀.Lap = inverse_circ (fun k => c₀ * A k) := hLap
  obtain ⟨-, hrefL⟩ := jg_ref A hAeven hA0 hApos c₀ hc₀pos s hs0
  have hrefL' : refL d₀.Lap d₀.h s = inverse_circ (fun k => if k = 0 then 0 else
      ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
    rw [hLap']
    exact hrefL
  have hh0 : 0 < d.h := by rw [hdh]; positivity
  have hh1 : d.h ≤ 1 := by
    rw [hdh]
    calc c₀ * Real.exp (-s) ≤ c₀ * 1 := by
          gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
      _ ≤ 1 := by linarith
  refine jg_poinc_core d κ hκ0 (fun k => if k = 0 then 0 else
      ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) hh0 hh1 ?_ ?_
  · intro k
    by_cases hk : k = 0
    · subst hk
      have : freqNorm l (0 : Site l) = 0 := by simp [freqNorm, cyclicDist]
      simp [this]
    · simp only [hk, ↓reduceIte]
      have hθ := jg_freqNorm_pos k hk
      have hsym := jg_sym_lb κ (1 / 𝔪) m.im s (freqNorm l k) (A k) hκ0 (min_le_right _ _) hγ hYpos
        hs0 hes hθ (hAlb k hk)
      rw [hdh, hc₀]
      exact hsym
  · intro f
    have := hLoew f
    rwa [hrefL'] at this

section JgChain

omit [NeZero l] in
/-- The cyclic distance of a natural number is at most that number. -/
private theorem jg_cd_nat_le (a : ℕ) : cyclicDist (a : ZMod l) 0 ≤ a := by
  unfold cyclicDist
  rw [sub_zero]
  refine (min_le_left _ _).trans ?_
  rw [ZMod.val_natCast]
  exact Nat.mod_le _ _

omit [NeZero l] in
/-- The cyclic distance of a residue and of its negative agree. -/
private theorem jg_cd_neg (a : ZMod l) : cyclicDist (-a) 0 = cyclicDist a 0 := by
  unfold cyclicDist
  rw [sub_zero, zero_sub, neg_neg, sub_zero, zero_sub, min_comm]

omit [NeZero l] in
/-- The cyclic distance of an integer is at most its absolute value. -/
private theorem jg_cd_int_le (t : ℤ) : cyclicDist (t : ZMod l) 0 ≤ t.natAbs := by
  have h := jg_cd_nat_le (l := l) t.natAbs
  rcases Int.natAbs_eq t with e | e
  · have e' : (t : ZMod l) = ((t.natAbs : ℕ) : ZMod l) := by
      simpa using congrArg (Int.cast : ℤ → ZMod l) e
    rwa [e']
  · have e' : (t : ZMod l) = -((t.natAbs : ℕ) : ZMod l) := by
      simpa using congrArg (Int.cast : ℤ → ZMod l) e
    rw [e', jg_cd_neg]
    exact h

/-- The triangle inequality for the cyclic distance to `0`. -/
private theorem jg_cd_add (a b : ZMod l) :
    cyclicDist (a + b) 0 ≤ cyclicDist a 0 + cyclicDist b 0 := by
  obtain ⟨t₁, h₁, n₁⟩ := jg_rep a
  obtain ⟨t₂, h₂, n₂⟩ := jg_rep b
  have := jg_cd_int_le (l := l) (t₁ + t₂)
  rw [Int.cast_add, h₁, h₂] at this
  refine this.trans ?_
  rw [← n₁, ← n₂]
  exact Int.natAbs_add_le _ _

/-- The triangle inequality for the torus distance to `0`. -/
private theorem jg_td_add (a b : Site l) : torusDist 0 (a + b) ≤ torusDist 0 a + torusDist 0 b := by
  rw [jg_td_zero, jg_td_zero, jg_td_zero]
  simp only [Prod.fst_add, Prod.snd_add, max_le_iff]
  constructor
  · exact (jg_cd_add _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (jg_cd_add _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

omit [NeZero l] in
/-- The torus distance of a negative. -/
private theorem jg_td_neg (a : Site l) : torusDist 0 (-a) = torusDist 0 a := by
  rw [jg_td_zero, jg_td_zero]
  simp only [Prod.fst_neg, Prod.snd_neg, jg_cd_neg]

/-- A vanishing torus distance means the zero site. -/
private theorem jg_td_eq_zero {u : Site l} (h : torusDist 0 u = 0) : u = 0 := by
  rw [jg_td_zero] at h
  exact Prod.ext (jg_cd_zero _ (Nat.le_zero.mp (h ▸ le_max_left _ _)))
    (jg_cd_zero _ (Nat.le_zero.mp (h ▸ le_max_right _ _)))

/-- One coordinate of a chain step: a residue at distance `≤ (k+1)ρ` is a residue at distance
`≤ ρ` plus one at distance `≤ kρ`. -/
private theorem jg_cd_split (a : ZMod l) (ρ k : ℕ) (h : cyclicDist a 0 ≤ (k + 1) * ρ) :
    ∃ a' : ZMod l, cyclicDist a' 0 ≤ ρ ∧ cyclicDist (a - a') 0 ≤ k * ρ := by
  by_cases hc : cyclicDist a 0 ≤ ρ
  · exact ⟨a, hc, by simp [cyclicDist]⟩
  push Not at hc
  have hsub : ((cyclicDist a 0 - ρ : ℕ) : ZMod l) = (cyclicDist a 0 : ZMod l) - ρ :=
    Nat.cast_sub hc.le
  have hk : cyclicDist a 0 - ρ ≤ k * ρ := by
    have : (k + 1) * ρ = k * ρ + ρ := by ring
    omega
  rcases jg_cd_eq a with e | e
  · refine ⟨(ρ : ZMod l), by simpa using jg_cd_nat_le (l := l) ρ, ?_⟩
    have : a - (ρ : ZMod l) = ((cyclicDist a 0 - ρ : ℕ) : ZMod l) := by
      rw [hsub]; nth_rewrite 1 [e]; rfl
    rw [this]
    exact (jg_cd_nat_le _).trans hk
  · refine ⟨-(ρ : ZMod l), by rw [jg_cd_neg]; exact jg_cd_nat_le (l := l) ρ, ?_⟩
    have : a - -(ρ : ZMod l) = -((cyclicDist a 0 - ρ : ℕ) : ZMod l) := by
      rw [hsub]; nth_rewrite 1 [e]; ring
    rw [this, jg_cd_neg]
    exact (jg_cd_nat_le _).trans hk

/-- A chain step on the torus: a site at distance `≤ (k+1)ρ` is a site at distance `≤ ρ` plus a
site at distance `≤ kρ`. -/
private theorem jg_split (u : Site l) (ρ k : ℕ) (h : torusDist 0 u ≤ (k + 1) * ρ) :
    ∃ s : Site l, torusDist 0 s ≤ ρ ∧ torusDist 0 (u - s) ≤ k * ρ := by
  rw [jg_td_zero, max_le_iff] at h
  obtain ⟨a, ha1, ha2⟩ := jg_cd_split u.1 ρ k h.1
  obtain ⟨b, hb1, hb2⟩ := jg_cd_split u.2 ρ k h.2
  refine ⟨(a, b), ?_, ?_⟩
  · rw [jg_td_zero]; exact max_le ha1 hb1
  · rw [jg_td_zero]; exact max_le ha2 hb2

/-- The chain estimate: if translations of `g` by steps of range `ρ` cost at most `B` in `ℓ²`,
then translations of range `kρ` cost at most `k²B`. -/
private theorem jg_chain (g : Site l → ℝ) (ρ : ℕ) (B : ℝ)
    (hstep : ∀ s : Site l, torusDist 0 s ≤ ρ → ∑ y, (g (y + s) - g y) ^ 2 ≤ B) :
    ∀ k : ℕ, ∀ u : Site l, torusDist 0 u ≤ k * ρ →
      ∑ y, (g (y + u) - g y) ^ 2 ≤ (k : ℝ) ^ 2 * B := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have : u = 0 := jg_td_eq_zero (by simpa using hu)
    subst this
    simp
  | succ k ih =>
    intro u hu
    obtain ⟨s, hs, hu'⟩ := jg_split u ρ k hu
    have hB := hstep s hs
    have hb := ih (u - s) hu'
    have hsum : ∑ y, (g (y + (u - s) + s) - g (y + (u - s))) ^ 2 ≤ B := by
      refine le_trans (le_of_eq ?_) hB
      exact Fintype.sum_equiv (Equiv.addRight (u - s)) _ _ fun y => rfl
    have hyu : ∀ y : Site l, y + (u - s) + s = y + u := fun y => by abel
    simp only [hyu] at hsum
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : u - s = 0 := jg_td_eq_zero (by simpa using hu')
      have hus : u = s := sub_eq_zero.mp this
      subst hus
      simpa using hB
    · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      have hpt : ∀ y : Site l, (g (y + u) - g y) ^ 2 ≤
          (1 + k) * (g (y + u) - g (y + (u - s))) ^ 2 +
            (1 + 1 / k) * (g (y + (u - s)) - g y) ^ 2 := by
        intro y
        set a := g (y + u) - g (y + (u - s))
        set b := g (y + (u - s)) - g y
        have h2 : 2 * a * b ≤ k * a ^ 2 + b ^ 2 / k := by
          rw [← sub_nonneg]
          have : (k : ℝ) * a ^ 2 + b ^ 2 / k - 2 * a * b = (k * a - b) ^ 2 / k := by
            field_simp; ring
          rw [this]; positivity
        have : g (y + u) - g y = a + b := by ring
        rw [this]
        have e : (1 + 1 / (k : ℝ)) * b ^ 2 = b ^ 2 + b ^ 2 / k := by ring
        nlinarith [e]
      calc ∑ y, (g (y + u) - g y) ^ 2
          ≤ ∑ y, ((1 + k) * (g (y + u) - g (y + (u - s))) ^ 2 +
            (1 + 1 / k) * (g (y + (u - s)) - g y) ^ 2) := Finset.sum_le_sum fun y _ => hpt y
        _ = (1 + k) * (∑ y, (g (y + u) - g (y + (u - s))) ^ 2) +
            (1 + 1 / k) * ∑ y, (g (y + (u - s)) - g y) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ (1 + k) * B + (1 + 1 / k) * (k ^ 2 * B) := by
            gcongr
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * B := by
            push_cast; field_simp; ring

/-- The window average differs from `f` by at most the mean translation cost:
`Σ_y (f_y − ⟨f⟩_W(y))² ≤ n⁻¹Σ_{w ∈ W}Σ_y (f(y + w) − f(y))²`. -/
private theorem jg_smooth_f (f : Site l → ℝ) (W : Finset (Site l)) (hW : W.Nonempty) :
    ∑ y, (f y - (W.card : ℝ)⁻¹ * ∑ w ∈ W, f (y + w)) ^ 2 ≤
      (W.card : ℝ)⁻¹ * ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2 := by
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hpt : ∀ y, (f y - (W.card : ℝ)⁻¹ * ∑ w ∈ W, f (y + w)) ^ 2 ≤
      (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (y + w) - f y) ^ 2 := by
    intro y
    have e : f y - (W.card : ℝ)⁻¹ * ∑ w ∈ W, f (y + w) =
        (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f y - f (y + w)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [e, mul_pow]
    have h := sq_sum_le_card_mul_sum_sq (s := W) (f := fun w => f y - f (y + w))
    have h2 : ∀ w, (f y - f (y + w)) ^ 2 = (f (y + w) - f y) ^ 2 := fun w => by ring
    simp only [h2] at h
    calc ((W.card : ℝ)⁻¹) ^ 2 * (∑ w ∈ W, (f y - f (y + w))) ^ 2
        ≤ ((W.card : ℝ)⁻¹) ^ 2 * (W.card * ∑ w ∈ W, (f y - f (y + w)) ^ 2) := by
          gcongr
          simpa [h2] using h
      _ = (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (y + w) - f y) ^ 2 := by
          simp only [h2]; field_simp
  calc _ ≤ ∑ y, (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (y + w) - f y) ^ 2 :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- Averaging twice over the window: for steps `s` whose differences `s + w − w'` lie in `P`,
`Σ_y (⟨f⟩_W(y + s) − ⟨f⟩_W(y))² ≤ n⁻¹Σ_{v ∈ P}Σ_y (f(y + v) − f(y))²`. -/
private theorem jg_smooth_s (f : Site l → ℝ) (W : Finset (Site l)) (hW : W.Nonempty) (s : Site l)
    (P : Site l → Prop) [DecidablePred P] (hP : ∀ w ∈ W, ∀ w' ∈ W, P (s + w - w')) :
    ∑ y, ((W.card : ℝ)⁻¹ * (∑ w ∈ W, f (y + s + w)) - (W.card : ℝ)⁻¹ * ∑ w ∈ W, f (y + w)) ^ 2 ≤
      (W.card : ℝ)⁻¹ * ∑ v : Site l, if P v then ∑ y, (f (y + v) - f y) ^ 2 else 0 := by
  set n : ℝ := (W.card : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hW.card_pos
  have hpt : ∀ y, (n⁻¹ * (∑ w ∈ W, f (y + s + w)) - n⁻¹ * ∑ w ∈ W, f (y + w)) ^ 2 ≤
      n⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, (f (y + s + w) - f (y + w')) ^ 2 := by
    intro y
    have e1 : ∑ p ∈ W ×ˢ W, (f (y + s + p.1) - f (y + p.2)) =
        n * (∑ w ∈ W, f (y + s + w)) - n * ∑ w ∈ W, f (y + w) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hn_def,
        ← Finset.mul_sum]
    have e : n⁻¹ * (∑ w ∈ W, f (y + s + w)) - n⁻¹ * ∑ w ∈ W, f (y + w) =
        n⁻¹ * (n⁻¹ * ∑ p ∈ W ×ˢ W, (f (y + s + p.1) - f (y + p.2))) := by
      rw [e1]
      field_simp
    rw [e]
    have h := sq_sum_le_card_mul_sum_sq (s := W ×ˢ W)
      (f := fun p => f (y + s + p.1) - f (y + p.2))
    have hs : ∑ p ∈ W ×ˢ W, (f (y + s + p.1) - f (y + p.2)) ^ 2 =
        ∑ w ∈ W, ∑ w' ∈ W, (f (y + s + w) - f (y + w')) ^ 2 := Finset.sum_product _ _ _
    rw [Finset.card_product, Nat.cast_mul, ← hn_def, hs] at h
    calc (n⁻¹ * (n⁻¹ * ∑ p ∈ W ×ˢ W, (f (y + s + p.1) - f (y + p.2)))) ^ 2
        = n⁻¹ ^ 4 * (∑ p ∈ W ×ˢ W, (f (y + s + p.1) - f (y + p.2))) ^ 2 := by ring
      _ ≤ n⁻¹ ^ 4 * ((n * n) * ∑ w ∈ W, ∑ w' ∈ W, (f (y + s + w) - f (y + w')) ^ 2) := by
          gcongr
      _ = n⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, (f (y + s + w) - f (y + w')) ^ 2 := by
          field_simp
  have hD : ∀ w ∈ W, ∀ w' ∈ W, ∑ y, (f (y + s + w) - f (y + w')) ^ 2 =
      ∑ y, (f (y + (s + w - w')) - f y) ^ 2 := by
    intro w _ w' _
    refine Fintype.sum_equiv (Equiv.addRight w') _ _ fun y => ?_
    simp only [Equiv.coe_addRight]
    have : y + w' + (s + w - w') = y + s + w := by abel
    rw [this]
  set Dv : Site l → ℝ := fun v => ∑ y, (f (y + v) - f y) ^ 2 with hDv
  have hD0 : ∀ v, 0 ≤ Dv v := fun v => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hQ : ∀ w' ∈ W, ∑ w ∈ W, Dv (s + w - w') ≤ ∑ v : Site l, if P v then Dv v else 0 := by
    intro w' hw'
    have hinj : Set.InjOn (fun w => s + w - w') (W : Set (Site l)) := by
      intro a _ b _ hab
      simpa using hab
    calc ∑ w ∈ W, Dv (s + w - w') = ∑ w ∈ W, (if P (s + w - w') then Dv (s + w - w') else 0) :=
          Finset.sum_congr rfl fun w hw => by rw [ite_eq_left (hP w hw w' hw')]
      _ = ∑ v ∈ W.image (fun w => s + w - w'), (if P v then Dv v else 0) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ v : Site l, if P v then Dv v else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => by
            split_ifs
            · exact hD0 v
            · exact le_rfl
  calc ∑ y, (n⁻¹ * (∑ w ∈ W, f (y + s + w)) - n⁻¹ * ∑ w ∈ W, f (y + w)) ^ 2
      ≤ ∑ y, n⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, (f (y + s + w) - f (y + w')) ^ 2 :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = n⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, ∑ y, (f (y + s + w) - f (y + w')) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
    _ = n⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, Dv (s + w - w') := by
        congr 1
        refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun w' hw' => ?_
        exact hD w hw w' hw'
    _ = n⁻¹ ^ 2 * ∑ w' ∈ W, ∑ w ∈ W, Dv (s + w - w') := by
        rw [Finset.sum_comm]
    _ ≤ n⁻¹ ^ 2 * ∑ w' ∈ W, ∑ v : Site l, if P v then Dv v else 0 := by
        gcongr with w' hw'
        exact hQ w' hw'
    _ = n⁻¹ * ∑ v : Site l, if P v then ∑ y, (f (y + v) - f y) ^ 2 else 0 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hn_def]
        field_simp
        rfl

/-- Shifts by chains of window steps: with `W` the window of sites at torus distance at most `ρ`
from `0`, `3ρ ≤ R4`, `k ≥ 1` and `|u|_∞ ≤ kρ`,
`Σ_y(f_{y+u} − f_y)² ≤ 9k²·|W|⁻¹Σ_{|v|_∞ ≤ R4}Σ_y(f_{y+v} − f_y)²`. -/
private theorem jg_shift_bound (f : Site l → ℝ) (ρ : ℕ) (R4 : ℝ) (h3 : 3 * (ρ : ℝ) ≤ R4)
    (k : ℕ) (hk : 1 ≤ k) (u : Site l) (hu : torusDist 0 u ≤ k * ρ) :
    ∑ y, (f (y + u) - f y) ^ 2 ≤ 9 * (k : ℝ) ^ 2 *
      (((Finset.univ.filter fun w : Site l => torusDist 0 w ≤ ρ).card : ℝ)⁻¹ *
        ∑ v : Site l, if (torusDist 0 v : ℝ) ≤ R4 then ∑ y, (f (y + v) - f y) ^ 2 else 0) := by
  set W : Finset (Site l) := Finset.univ.filter fun w : Site l => torusDist 0 w ≤ ρ with hW
  have hW0 : (0 : Site l) ∈ W := by simp [hW, torusDist, cyclicDist]
  have hWne : W.Nonempty := ⟨0, hW0⟩
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
  set Qs : ℝ := ∑ v : Site l, if (torusDist 0 v : ℝ) ≤ R4 then ∑ y, (f (y + v) - f y) ^ 2 else 0
    with hQs
  have hD0 : ∀ v : Site l, 0 ≤ ∑ y, (f (y + v) - f y) ^ 2 := fun v =>
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have hQ0 : 0 ≤ Qs := Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact hD0 v
    · exact le_rfl
  set g : Site l → ℝ := fun y => (W.card : ℝ)⁻¹ * ∑ w ∈ W, f (y + w) with hg
  have hWQ : ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2 ≤ Qs := by
    calc ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2
        = ∑ w ∈ W, (if (torusDist 0 w : ℝ) ≤ R4 then ∑ y, (f (y + w) - f y) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hw' : torusDist 0 w ≤ ρ := (Finset.mem_filter.mp hw).2
          have : (torusDist 0 w : ℝ) ≤ R4 := by
            have : (torusDist 0 w : ℝ) ≤ ρ := by exact_mod_cast hw'
            have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
            linarith
          rw [ite_eq_left this]
      _ ≤ Qs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => by
          split_ifs
          · exact hD0 v
          · exact le_rfl
  have h1 : ∑ y, (f y - g y) ^ 2 ≤ (W.card : ℝ)⁻¹ * Qs := by
    refine (jg_smooth_f f W hWne).trans ?_
    gcongr
  have h2 : ∀ s : Site l, torusDist 0 s ≤ ρ → ∑ y, (g (y + s) - g y) ^ 2 ≤ (W.card : ℝ)⁻¹ * Qs := by
    intro s hs
    refine (jg_smooth_s f W hWne s (fun v => (torusDist 0 v : ℝ) ≤ R4) ?_)
    intro w hw w' hw'
    have hw1 : torusDist 0 w ≤ ρ := (Finset.mem_filter.mp hw).2
    have hw2 : torusDist 0 w' ≤ ρ := (Finset.mem_filter.mp hw').2
    have : torusDist 0 (s + w - w') ≤ 3 * ρ := by
      rw [sub_eq_add_neg]
      refine (jg_td_add _ _).trans ?_
      rw [jg_td_neg]
      refine (add_le_add (jg_td_add _ _) le_rfl).trans ?_
      omega
    have h' : (torusDist 0 (s + w - w') : ℝ) ≤ 3 * ρ := by exact_mod_cast this
    exact h'.trans h3
  have h3' := jg_chain g ρ ((W.card : ℝ)⁻¹ * Qs) h2 k u hu
  have hdec : ∀ y, (f (y + u) - f y) ^ 2 ≤ 3 * ((f (y + u) - g (y + u)) ^ 2 +
      (g (y + u) - g y) ^ 2 + (g y - f y) ^ 2) := by
    intro y
    nlinarith [sq_nonneg (f (y + u) - g (y + u) - (g (y + u) - g y)),
      sq_nonneg (g (y + u) - g y - (g y - f y)),
      sq_nonneg (f (y + u) - g (y + u) - (g y - f y))]
  have e1 : ∑ y, (f (y + u) - g (y + u)) ^ 2 = ∑ y, (f y - g y) ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ fun y => rfl
  have e3 : ∑ y, (g y - f y) ^ 2 = ∑ y, (f y - g y) ^ 2 :=
    Finset.sum_congr rfl fun y _ => by ring
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 ≤ (W.card : ℝ)⁻¹ * Qs := by positivity
  calc ∑ y, (f (y + u) - f y) ^ 2
      ≤ ∑ y, 3 * ((f (y + u) - g (y + u)) ^ 2 + (g (y + u) - g y) ^ 2 + (g y - f y) ^ 2) :=
        Finset.sum_le_sum fun y _ => hdec y
    _ = 3 * ((∑ y, (f (y + u) - g (y + u)) ^ 2) + (∑ y, (g (y + u) - g y) ^ 2) +
        ∑ y, (g y - f y) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * ((W.card : ℝ)⁻¹ * Qs + (k : ℝ) ^ 2 * ((W.card : ℝ)⁻¹ * Qs) +
        (W.card : ℝ)⁻¹ * Qs) := by
        rw [e1, e3]
        gcongr
    _ ≤ 9 * (k : ℝ) ^ 2 * ((W.card : ℝ)⁻¹ * Qs) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hB0,
          mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hB0,
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hk1)) hB0]

/-- The window of range `ρ ≤ l` has at least `ρ²` sites. -/
private theorem jg_card_W (ρ : ℕ) (hρ : ρ ≤ l) :
    ρ * ρ ≤ (Finset.univ.filter fun w : Site l => torusDist 0 w ≤ ρ).card := by
  have hinj : ∀ a b : ℕ, a < ρ → b < ρ → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rwa [Nat.mod_eq_of_lt (ha.trans_le hρ), Nat.mod_eq_of_lt (hb.trans_le hρ)] at hab
  have := Finset.card_le_card_of_injOn (s := Finset.range ρ ×ˢ Finset.range ρ)
    (t := Finset.univ.filter fun w : Site l => torusDist 0 w ≤ ρ)
    (fun p => ((p.1 : ZMod l), (p.2 : ZMod l))) ?_ ?_
  · simpa using this
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [jg_td_zero]
    exact max_le ((jg_cd_nat_le _).trans hp.1.le) ((jg_cd_nat_le _).trans hp.2.le)
  · intro p hp q hq hpq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (hinj _ _ hp.1 hq.1 hpq.1) (hinj _ _ hp.2 hq.2 hpq.2)

/-- `#{u : |u|_∞ = D} ≤ 16 D` for `D ≥ 1`. -/
private theorem jg_card_td_eq (D : ℕ) (hD : 1 ≤ D) :
    ((Finset.univ.filter fun u : Site l => torusDist 0 u = D).card : ℝ) ≤ 16 * D := by
  classical
  set Seq : Finset (ZMod l) := Finset.univ.filter fun a => cyclicDist a 0 = D with hSeq
  set Sle : Finset (ZMod l) := Finset.univ.filter fun a => cyclicDist a 0 ≤ D with hSle
  have h1 : Seq.card ≤ 2 := by
    refine (Finset.card_le_card (t := {(D : ZMod l), -(D : ZMod l)}) ?_).trans
      Finset.card_le_two
    intro a ha
    simp only [hSeq, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases jg_cd_eq a with e | e
    · rw [ha] at e; simp [e]
    · rw [ha] at e; simp [e]
  have h2 : (Sle.card : ℝ) ≤ 2 * (D + 1) := by
    have := jg_count_cd (l := l) (D : ℝ) (Nat.cast_nonneg _)
    rw [Finset.sum_boole] at this
    simpa [hSle] using this
  have hsub : (Finset.univ.filter fun u : Site l => torusDist 0 u = D) ⊆
      (Seq ×ˢ Sle) ∪ (Sle ×ˢ Seq) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [jg_td_zero] at hu
    simp only [Finset.mem_union, Finset.mem_product, hSeq, hSle, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases le_total (cyclicDist u.1 0) (cyclicDist u.2 0) with hab | hab
    · rw [max_eq_right hab] at hu
      right
      exact ⟨hab.trans hu.le, hu⟩
    · rw [max_eq_left hab] at hu
      left
      exact ⟨hu, hab.trans hu.le⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product] at hc
  have hc' : ((Finset.univ.filter fun u : Site l => torusDist 0 u = D).card : ℝ) ≤
      (Seq.card : ℝ) * Sle.card + (Sle.card : ℝ) * Seq.card := by exact_mod_cast hc
  have h1' : (Seq.card : ℝ) ≤ 2 := by exact_mod_cast h1
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hS0 : (0 : ℝ) ≤ Sle.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul h1' h2 hS0 (by norm_num : (0 : ℝ) ≤ 2)]

omit [NeZero l] in
/-- The torus distance is below the side. -/
private theorem jg_td_lt [NeZero l] (u : Site l) : torusDist 0 u < l := by
  rw [jg_td_zero]
  refine max_lt ?_ ?_
  · exact lt_of_le_of_lt (min_le_left _ _) (by rw [sub_zero]; exact ZMod.val_lt _)
  · exact lt_of_le_of_lt (min_le_left _ _) (by rw [sub_zero]; exact ZMod.val_lt _)

/-- The chain length of an offset: `⌈|u|_∞/⌊ℓ⌋⌉ ≤ 2|u|_∞/ℓ + 1`. -/
private theorem jg_ceil_le (T L : ℝ) (hT : 0 ≤ T) (hL : 1 ≤ L) :
    (⌈T / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) ≤ 2 * T / L + 1 := by
  have h1 : 1 ≤ ⌊L⌋₊ := (Nat.one_le_floor_iff L).mpr hL
  have h1' : (1 : ℝ) ≤ ⌊L⌋₊ := by exact_mod_cast h1
  have h2 : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have hρ : L / 2 ≤ ⌊L⌋₊ := by linarith
  have hx : 0 ≤ T / (⌊L⌋₊ : ℝ) := by positivity
  have := Nat.ceil_lt_add_one hx
  have h3 : T / (⌊L⌋₊ : ℝ) ≤ 2 * T / L := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hρ hT]
  linarith

/-- The tail of the exponential: `e^{−q s^b} ≤ c s^{−5}` for `s ≥ 1`, `c = n!/q^n`, `n = ⌈5/b⌉`. -/
private theorem jg_exp_tail (q bS : ℝ) (hq : 0 < q) (hb : 0 < bS) (s : ℝ) (hs : 1 ≤ s) :
    Real.exp (-(q * s ^ bS)) ≤
      (((⌈5 / bS⌉₊).factorial : ℝ) / q ^ ⌈5 / bS⌉₊) / s ^ 5 := by
  set n₁ : ℕ := ⌈5 / bS⌉₊ with hn₁
  have hs0 : 0 < s := by linarith
  have hsb : 1 ≤ s ^ bS := Real.one_le_rpow hs hb.le
  have hpow : s ^ 5 ≤ (s ^ bS) ^ n₁ := by
    have e1 : (s ^ bS) ^ (5 / bS) = s ^ (5 : ℕ) := by
      rw [← Real.rpow_mul hs0.le, mul_div_cancel₀ _ hb.ne']
      exact_mod_cast Real.rpow_natCast s 5
    rw [← e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hsb (Nat.le_ceil _)
  have hexp : (q * s ^ bS) ^ n₁ / (n₁.factorial : ℝ) ≤ Real.exp (q * s ^ bS) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n₁
  have hfac : (0 : ℝ) < n₁.factorial := by exact_mod_cast Nat.factorial_pos n₁
  have hqn : 0 < q ^ n₁ := by positivity
  rw [div_le_iff₀ hfac, mul_pow] at hexp
  have key : q ^ n₁ * s ^ 5 ≤ Real.exp (q * s ^ bS) * n₁.factorial := by
    nlinarith [mul_le_mul_of_nonneg_left hpow hqn.le]
  rw [Real.exp_neg, div_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  exact key

omit [NeZero l] in
/-- The tail of the series `Σ D⁻²` beyond `k`: `Σ_{k < D < n} D⁻² ≤ 2/(k + 1)`. -/
private theorem jg_sum_inv_sq (k n : ℕ) :
    ∑ D ∈ Finset.Ioo k n, (((D : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / ((k : ℝ) + 1) := by
  have key : ∀ n : ℕ, k + 1 ≤ n →
      ∑ D ∈ Finset.Ico (k + 1) n, (((D : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / ((k : ℝ) + 1) - 2 / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      push_cast
      have : ((n : ℝ) ^ 2)⁻¹ ≤ 2 / n - 2 / (n + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hIoo : Finset.Ioo k n = Finset.Ico (k + 1) n := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  rw [hIoo]
  by_cases hkn : k + 1 ≤ n
  · have := key n hkn
    have h2 : 0 ≤ 2 / (n : ℝ) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity

/-- The offset sum: `Σ_u e^{−q(|u|_∞/(ℓR))^b}⌈|u|_∞/⌊ℓ⌋⌉² ≤ C(q, b)ℓ²R⁴` for `ℓ, R ≥ 1`. -/
private theorem jg_offset_sum (q bS : ℝ) (hq : 0 < q) (hb : 0 < bS) (L R : ℝ) (hL : 1 ≤ L)
    (hR : 1 ≤ R) :
    ∑ u : Site l, Real.exp (-(q * ((torusDist 0 u : ℝ) / (L * R)) ^ bS)) *
        (⌈(torusDist 0 u : ℝ) / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) ^ 2 ≤
      (144 + 288 * (((⌈5 / bS⌉₊).factorial : ℝ) / q ^ ⌈5 / bS⌉₊)) * L ^ 2 * R ^ 4 := by
  classical
  set τ : ℝ := L * R with hτ
  have hτ1 : 1 ≤ τ := by nlinarith
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  set c : ℝ := ((⌈5 / bS⌉₊).factorial : ℝ) / q ^ ⌈5 / bS⌉₊ with hc
  have hc0 : 0 ≤ c := by positivity
  set a : Site l → ℝ := fun u => Real.exp (-(q * ((torusDist 0 u : ℝ) / τ) ^ bS)) *
    (⌈(torusDist 0 u : ℝ) / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) ^ 2 with ha
  have ha0 : ∀ u, 0 ≤ a u := fun u => by positivity
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Site l => (torusDist 0 u : ℝ) ≤ τ)]
  have hI : ∑ u ∈ Finset.univ.filter (fun u : Site l => (torusDist 0 u : ℝ) ≤ τ), a u ≤
      144 * L ^ 2 * R ^ 4 := by
    have hpt : ∀ u ∈ Finset.univ.filter (fun u : Site l => (torusDist 0 u : ℝ) ≤ τ),
        a u ≤ 9 * R ^ 2 := by
      intro u hu
      have hT : (torusDist 0 u : ℝ) ≤ τ := (Finset.mem_filter.mp hu).2
      have hT0 : (0 : ℝ) ≤ torusDist 0 u := Nat.cast_nonneg _
      have hk := jg_ceil_le (torusDist 0 u : ℝ) L hT0 hL
      have hk2 : 2 * (torusDist 0 u : ℝ) / L ≤ 2 * R := by
        rw [div_le_iff₀ hL0]; nlinarith
      have hk3 : (⌈(torusDist 0 u : ℝ) / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) ≤ 3 * R := by linarith
      have hk0 : (0 : ℝ) ≤ (⌈(torusDist 0 u : ℝ) / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
      have hexp : Real.exp (-(q * ((torusDist 0 u : ℝ) / τ) ^ bS)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ q * ((torusDist 0 u : ℝ) / τ) ^ bS := by positivity
        linarith
      calc a u = Real.exp (-(q * ((torusDist 0 u : ℝ) / τ) ^ bS)) *
            (⌈(torusDist 0 u : ℝ) / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) ^ 2 := rfl
        _ ≤ 1 * (3 * R) ^ 2 := by gcongr
        _ = 9 * R ^ 2 := by ring
    calc ∑ u ∈ Finset.univ.filter (fun u : Site l => (torusDist 0 u : ℝ) ≤ τ), a u
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Site l => (torusDist 0 u : ℝ) ≤ τ), 9 * R ^ 2 :=
          Finset.sum_le_sum hpt
      _ = (Finset.univ.filter (fun u : Site l => (torusDist 0 u : ℝ) ≤ τ)).card * (9 * R ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (τ + 1)) ^ 2 * (9 * R ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := jg_count_td (l := l) τ (by linarith)
          rw [Finset.sum_boole] at this
          exact this
      _ ≤ (4 * τ) ^ 2 * (9 * R ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 144 * L ^ 2 * R ^ 4 := by rw [hτ]; ring
  have hII : ∑ u ∈ Finset.univ.filter (fun u : Site l => ¬ ((torusDist 0 u : ℝ) ≤ τ)), a u ≤
      288 * c * L ^ 2 * R ^ 4 := by
    set S : Finset (Site l) := Finset.univ.filter (fun u : Site l => ¬ ((torusDist 0 u : ℝ) ≤ τ))
      with hS
    set K : ℝ := 9 * c * τ ^ 5 / L ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    have hpt : ∀ u ∈ S, a u ≤ K * (((torusDist 0 u : ℕ) : ℝ) ^ 3)⁻¹ := by
      intro u hu
      have hT : τ < (torusDist 0 u : ℝ) := not_le.mp (Finset.mem_filter.mp hu).2
      set T : ℝ := (torusDist 0 u : ℝ) with hTdef
      have hT0 : 0 < T := by linarith
      have hs1 : 1 ≤ T / τ := by rw [le_div_iff₀ (by linarith)]; linarith
      have h1 := jg_exp_tail q bS hq hb (T / τ) hs1
      have hk := jg_ceil_le T L hT0.le hL
      have hLT : L ≤ T := by nlinarith
      have hk3 : (⌈T / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) ≤ 3 * T / L := by
        have h2 : (1 : ℝ) ≤ T / L := by rw [le_div_iff₀ hL0]; linarith
        have h3 : 2 * T / L + 1 ≤ 3 * T / L := by
          rw [show 3 * T / L = 3 * (T / L) by ring, show 2 * T / L = 2 * (T / L) by ring]
          linarith
        linarith
      have hk0 : (0 : ℝ) ≤ (⌈T / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
      calc a u = Real.exp (-(q * (T / τ) ^ bS)) * (⌈T / (⌊L⌋₊ : ℝ)⌉₊ : ℝ) ^ 2 := rfl
        _ ≤ (c / (T / τ) ^ 5) * (3 * T / L) ^ 2 := by gcongr
        _ = K * (T ^ 3)⁻¹ := by
            rw [hK]; field_simp; ring
    have hmaps : ∀ u ∈ S, torusDist 0 u ∈ Finset.Ioo ⌊τ⌋₊ (l + 1) := by
      intro u hu
      have hT : τ < (torusDist 0 u : ℝ) := not_le.mp (Finset.mem_filter.mp hu).2
      rw [Finset.mem_Ioo]
      exact ⟨(Nat.floor_lt (by linarith)).mpr hT, Nat.lt_succ_of_lt (jg_td_lt u)⟩
    have hfl : 1 ≤ ⌊τ⌋₊ := (Nat.one_le_floor_iff τ).mpr hτ1
    calc ∑ u ∈ S, a u ≤ ∑ u ∈ S, K * (((torusDist 0 u : ℕ) : ℝ) ^ 3)⁻¹ := Finset.sum_le_sum hpt
      _ = ∑ D ∈ Finset.Ioo ⌊τ⌋₊ (l + 1), ∑ u ∈ S with torusDist 0 u = D,
            K * (((torusDist 0 u : ℕ) : ℝ) ^ 3)⁻¹ := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ D ∈ Finset.Ioo ⌊τ⌋₊ (l + 1), 16 * K * (((D : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hD1 : 1 ≤ D := by
            have := (Finset.mem_Ioo.mp hD).1
            omega
          have hDR : (0 : ℝ) < D := by exact_mod_cast hD1
          have hcard : ((S.filter fun u => torusDist 0 u = D).card : ℝ) ≤ 16 * D := by
            refine le_trans ?_ (jg_card_td_eq (l := l) D hD1)
            exact_mod_cast Finset.card_le_card (fun u hu => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact hu.2)
          calc ∑ u ∈ S with torusDist 0 u = D, K * (((torusDist 0 u : ℕ) : ℝ) ^ 3)⁻¹
              = ∑ u ∈ S with torusDist 0 u = D, K * (((D : ℕ) : ℝ) ^ 3)⁻¹ :=
                Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
            _ = ((S.filter fun u => torusDist 0 u = D).card : ℝ) * (K * (((D : ℕ) : ℝ) ^ 3)⁻¹) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (16 * D) * (K * (((D : ℕ) : ℝ) ^ 3)⁻¹) := by gcongr
            _ = 16 * K * (((D : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp
      _ = 16 * K * ∑ D ∈ Finset.Ioo ⌊τ⌋₊ (l + 1), (((D : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 16 * K * (2 / (⌊τ⌋₊ + 1)) := by
          gcongr
          exact jg_sum_inv_sq _ _
      _ ≤ 16 * K * (2 / τ) := by
          gcongr
          exact (Nat.lt_floor_add_one τ).le
      _ = 288 * c * L ^ 2 * R ^ 4 := by
          rw [hK, hτ]; field_simp; ring
  calc _ ≤ 144 * L ^ 2 * R ^ 4 + 288 * c * L ^ 2 * R ^ 4 := add_le_add hI hII
    _ = _ := by rw [hc]; ring

omit [NeZero l] in
/-- The quadratic form of a Laplacian with symmetric kernel and row sums equal to the mass:
`⟨f, ℒf⟩ = ½Σ_{x,z}T⁰_{xz}(f_x − f_z)²`. -/
private theorem jg_form [NeZero l] (d : RespData l) (hsym : ∀ x z, d.T0 x z = d.T0 z x)
    (hrow : ∀ x, ∑ z, d.T0 x z = d.mass x) (f : Site l → ℝ) :
    f ⬝ᵥ (d.Lap *ᵥ f) = (1 / 2) * ∑ x, ∑ z, d.T0 x z * (f x - f z) ^ 2 := by
  have hA : ∑ x, ∑ z, d.T0 x z * f x ^ 2 = ∑ x, d.mass x * f x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hrow]
  have hC : ∑ x, ∑ z, d.T0 x z * f z ^ 2 = ∑ x, d.mass x * f x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    simp only [hsym _ z]
    rw [hrow]
  have hexp : ∑ x, ∑ z, d.T0 x z * (f x - f z) ^ 2 =
      (∑ x, ∑ z, d.T0 x z * f x ^ 2) - 2 * (∑ x, ∑ z, d.T0 x z * (f x * f z)) +
        ∑ x, ∑ z, d.T0 x z * f z ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hLf : d.Lap *ᵥ f = fun x => d.mass x * f x - ∑ z, d.T0 x z * f z := by
    ext x
    rw [RespData.Lap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
    congr 1
  have hform : f ⬝ᵥ (d.Lap *ᵥ f) =
      (∑ x, d.mass x * f x ^ 2) - ∑ x, ∑ z, d.T0 x z * (f x * f z) := by
    rw [hLf]
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
  rw [hform, hexp, hA, hC]
  ring

/-- The outer terms of the insertion of means: row sums of `B` against the window cost. -/
private theorem jg_outer (B : Site l → Site l → ℝ) (r₀ : ℝ)
    (hrow : ∀ x, ∑ z, B x z ≤ r₀) (f : Site l → ℝ) (W : Finset (Site l)) :
    ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (x + w) - f x) ^ 2) ≤
      r₀ * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2) := by
  have hA0 : ∀ x, 0 ≤ (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (x + w) - f x) ^ 2 := fun x => by positivity
  calc ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (x + w) - f x) ^ 2)
      = ∑ x, (∑ z, B x z) * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (x + w) - f x) ^ 2) := by
        simp only [Finset.sum_mul]
    _ ≤ ∑ x, r₀ * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (x + w) - f x) ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hrow x) (hA0 x)
    _ = r₀ * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

/-- The averaged kernel bound of the middle term: the weighted row bound
`Σ_z e^{q r_{xz}^b}B_{xz} ≤ r₀` gives, for the window `W` of range `ρ` with `ρ√h ≤ 1`, `R ≥ 1`,
`Σ_{w,w'}B_{y−w, y+u−w'} ≤ n r₀ e^{2^b q} e^{−q r_u^b}`, `r_u = |u|_∞√h/R`. -/
private theorem jg_ker (q bS : ℝ) (hq : 0 < q) (hb : 0 < bS) (hb1 : bS < 1) (d : RespData l)
    (R : ℝ) (hR : 1 ≤ R) (B : Site l → Site l → ℝ) (hB0 : ∀ x z, 0 ≤ B x z) (r₀ : ℝ)
    (hdec : ∀ x, ∑ z, Real.exp (q * rDist d R x z ^ bS) * B x z ≤ r₀)
    (ρ : ℕ) (hρ : (ρ : ℝ) * Real.sqrt d.h ≤ 1)
    (W : Finset (Site l)) (hW : ∀ w ∈ W, torusDist 0 w ≤ ρ) (y u : Site l) :
    ∑ w ∈ W, ∑ w' ∈ W, B (y - w) (y + u - w') ≤
      W.card * (r₀ * (Real.exp (2 ^ bS * q) *
        Real.exp (-(q * ((torusDist 0 u : ℝ) * Real.sqrt d.h / R) ^ bS)))) := by
  set s : ℝ := Real.sqrt d.h with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hR0 : 0 < R := by linarith
  set ε : ℝ := Real.exp (2 ^ bS * q) *
    Real.exp (-(q * ((torusDist 0 u : ℝ) * s / R) ^ bS)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hpt : ∀ w ∈ W, ∀ w' ∈ W, B (y - w) (y + u - w') ≤
      ε * (Real.exp (q * rDist d R (y - w) (y + u - w') ^ bS) * B (y - w) (y + u - w')) := by
    intro w hw w' hw'
    set x : Site l := y - w with hx
    set z : Site l := y + u - w' with hz
    have hT : torusDist 0 u ≤ torusDist x z + 2 * ρ := by
      have e : u = (z - x) + (w' + -w) := by rw [hx, hz]; abel
      calc torusDist 0 u = torusDist 0 ((z - x) + (w' + -w)) := by rw [← e]
        _ ≤ torusDist 0 (z - x) + torusDist 0 (w' + -w) := jg_td_add _ _
        _ ≤ torusDist 0 (z - x) + (torusDist 0 w' + torusDist 0 (-w)) :=
            add_le_add le_rfl (jg_td_add _ _)
        _ ≤ torusDist x z + 2 * ρ := by
            rw [jg_td_neg, ← jg_td_sub]
            have := hW w hw
            have := hW w' hw'
            omega
    have hTR : (torusDist 0 u : ℝ) ≤ torusDist x z + 2 * ρ := by exact_mod_cast hT
    have hru : (torusDist 0 u : ℝ) * s / R ≤ rDist d R x z + 2 := by
      have e : rDist d R x z = (torusDist x z : ℝ) * s / R := by
        simp only [rDist, RespData.rho, hs]
      rw [e]
      have h1 : (torusDist 0 u : ℝ) * s ≤ torusDist x z * s + 2 * R := by
        nlinarith [mul_le_mul_of_nonneg_right hTR hs0]
      calc (torusDist 0 u : ℝ) * s / R ≤ ((torusDist x z : ℝ) * s + 2 * R) / R := by gcongr
        _ = (torusDist x z : ℝ) * s / R + 2 := by field_simp
    have hrd0 : 0 ≤ rDist d R x z := by
      simp only [rDist, RespData.rho]; positivity
    have hpow : ((torusDist 0 u : ℝ) * s / R) ^ bS ≤ rDist d R x z ^ bS + 2 ^ bS :=
      (Real.rpow_le_rpow (by positivity) hru hb.le).trans
        (Real.rpow_add_le_add_rpow hrd0 (by norm_num) hb.le hb1.le)
    have hone : 1 ≤ ε * Real.exp (q * rDist d R x z ^ bS) := by
      rw [hε, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    calc B x z = 1 * B x z := (one_mul _).symm
      _ ≤ (ε * Real.exp (q * rDist d R x z ^ bS)) * B x z :=
          mul_le_mul_of_nonneg_right hone (hB0 x z)
      _ = ε * (Real.exp (q * rDist d R x z ^ bS) * B x z) := by ring
  have hrow : ∀ w ∈ W, ∑ w' ∈ W, B (y - w) (y + u - w') ≤ ε * r₀ := by
    intro w hw
    set x : Site l := y - w with hx
    have hinj : Set.InjOn (fun w' => y + u - w') (W : Set (Site l)) := by
      intro a _ b _ hab
      simpa using hab
    calc ∑ w' ∈ W, B x (y + u - w')
        ≤ ∑ w' ∈ W, ε * (Real.exp (q * rDist d R x (y + u - w') ^ bS) * B x (y + u - w')) :=
          Finset.sum_le_sum fun w' hw' => hpt w hw w' hw'
      _ = ε * ∑ w' ∈ W, (Real.exp (q * rDist d R x (y + u - w') ^ bS) * B x (y + u - w')) := by
          rw [Finset.mul_sum]
      _ = ε * ∑ z ∈ W.image (fun w' => y + u - w'),
            (Real.exp (q * rDist d R x z ^ bS) * B x z) := by
          rw [Finset.sum_image hinj]
      _ ≤ ε * ∑ z, (Real.exp (q * rDist d R x z ^ bS) * B x z) := by
          refine mul_le_mul_of_nonneg_left ?_ hε0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
            mul_nonneg (Real.exp_pos _).le (hB0 x z)
      _ ≤ ε * r₀ := mul_le_mul_of_nonneg_left (hdec x) hε0
  calc ∑ w ∈ W, ∑ w' ∈ W, B (y - w) (y + u - w')
      ≤ ∑ w ∈ W, ε * r₀ := Finset.sum_le_sum hrow
    _ = W.card * (r₀ * ε) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

omit [NeZero l] in
/-- Exchange of a double sum over a window with a double sum over a pair of index types. -/
private theorem jg_sum4 {X Z : Type*} [Fintype X] [Fintype Z] (W : Finset (Site l))
    (F : X → Z → Site l → Site l → ℝ) :
    ∑ x, ∑ z, ∑ w ∈ W, ∑ w' ∈ W, F x z w w' = ∑ w ∈ W, ∑ w' ∈ W, ∑ x, ∑ z, F x z w w' := by
  calc ∑ x, ∑ z, ∑ w ∈ W, ∑ w' ∈ W, F x z w w'
      = ∑ x, ∑ w ∈ W, ∑ z, ∑ w' ∈ W, F x z w w' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ w ∈ W, ∑ w' ∈ W, ∑ z, F x z w w' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ w ∈ W, ∑ x, ∑ w' ∈ W, ∑ z, F x z w w' := Finset.sum_comm
    _ = ∑ w ∈ W, ∑ w' ∈ W, ∑ x, ∑ z, F x z w w' :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm

/-- The middle term of the insertion of means, from the averaged kernel bound. -/
private theorem jg_middle (B : Site l → Site l → ℝ) (f : Site l → ℝ) (W : Finset (Site l))
    (hWne : W.Nonempty) (r₀ : ℝ) (ε : Site l → ℝ)
    (hker : ∀ y u, ∑ w ∈ W, ∑ w' ∈ W, B (y - w) (y + u - w') ≤ W.card * (r₀ * ε u)) :
    ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ ^ 2 *
        ∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2) ≤
      (W.card : ℝ)⁻¹ * r₀ * ∑ u, ε u * ∑ y, (f (y + u) - f y) ^ 2 := by
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
  have hre : ∀ w w' : Site l, ∑ x, ∑ z, B x z * (f (x + w) - f (z + w')) ^ 2 =
      ∑ y, ∑ u, B (y - w) (y + u - w') * (f (y + u) - f y) ^ 2 := by
    intro w w'
    have step1 : ∀ x : Site l, ∑ z, B x z * (f (x + w) - f (z + w')) ^ 2 =
        ∑ u, B x (x + w - w' + u) * (f (x + w + u) - f (x + w)) ^ 2 := by
      intro x
      refine Fintype.sum_equiv (Equiv.subRight (x + w - w')) _ _ fun z => ?_
      simp only [Equiv.subRight_apply]
      have e1 : x + w - w' + (z - (x + w - w')) = z := add_sub_cancel _ _
      have e2 : x + w + (z - (x + w - w')) = z + w' := by abel
      rw [e1, e2]
      ring
    rw [Finset.sum_congr rfl fun x _ => step1 x]
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e1 : x + w - w = x := add_sub_cancel_right _ _
    have e2 : x + w + u - w' = x + w - w' + u := by abel
    rw [e1, e2]
  calc ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2)
      = (W.card : ℝ)⁻¹ ^ 2 * ∑ x, ∑ z, ∑ w ∈ W, ∑ w' ∈ W,
          B x z * (f (x + w) - f (z + w')) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        ring
    _ = (W.card : ℝ)⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, ∑ y, ∑ u,
          B (y - w) (y + u - w') * (f (y + u) - f y) ^ 2 := by
        rw [jg_sum4 W (fun x z w w' => B x z * (f (x + w) - f (z + w')) ^ 2)]
        congr 1
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        exact hre w w'
    _ = (W.card : ℝ)⁻¹ ^ 2 * ∑ y, ∑ u, (∑ w ∈ W, ∑ w' ∈ W, B (y - w) (y + u - w')) *
          (f (y + u) - f y) ^ 2 := by
        congr 1
        rw [← jg_sum4 W (fun y u w w' => B (y - w) (y + u - w') * (f (y + u) - f y) ^ 2)]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
    _ ≤ (W.card : ℝ)⁻¹ ^ 2 * ∑ y, ∑ u, (W.card * (r₀ * ε u)) * (f (y + u) - f y) ^ 2 := by
        gcongr with y _ u _
        exact hker y u
    _ = (W.card : ℝ)⁻¹ * r₀ * ∑ u, ε u * ∑ y, (f (y + u) - f y) ^ 2 := by
        have h : ∑ y, ∑ u, ((W.card : ℝ) * (r₀ * ε u)) * (f (y + u) - f y) ^ 2 =
            (W.card : ℝ) * r₀ * ∑ u, ε u * ∑ y, (f (y + u) - f y) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [h]
        field_simp

/-- The change of the quadratic form of two Laplacians with symmetric kernels and row sums equal
to the masses is bounded by half the weighted sum of squared differences. -/
private theorem jg_form_abs (d d' : RespData l) (hs : ∀ x z, d.T0 x z = d.T0 z x)
    (hs' : ∀ x z, d'.T0 x z = d'.T0 z x) (hr : ∀ x, ∑ z, d.T0 x z = d.mass x)
    (hr' : ∀ x, ∑ z, d'.T0 x z = d'.mass x) (f : Site l → ℝ) :
    |f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f)| ≤
      (1 / 2) * ∑ x, ∑ z, |d'.T0 x z - d.T0 x z| * (f x - f z) ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, jg_form d' hs' hr' f, jg_form d hs hr f,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have e : ∀ x, (∑ z, d'.T0 x z * (f x - f z) ^ 2) - ∑ z, d.T0 x z * (f x - f z) ^ 2 =
      ∑ z, (d'.T0 x z - d.T0 x z) * (f x - f z) ^ 2 := by
    intro x
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [e]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
  rw [abs_mul, abs_of_nonneg (sq_nonneg (f x - f z))]

/-- The sum over pairs at distance at most `R4` of squared differences, in terms of shifts. -/
private theorem jg_window_sum (R4 : ℝ) (f : Site l → ℝ) :
    ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ R4 then (f x - f z) ^ 2 else 0) =
      ∑ v : Site l, if (torusDist 0 v : ℝ) ≤ R4 then ∑ y, (f (y + v) - f y) ^ 2 else 0 := by
  have e1 : ∀ x : Site l, ∑ z, (if (torusDist x z : ℝ) ≤ R4 then (f x - f z) ^ 2 else 0) =
      ∑ v, (if (torusDist 0 v : ℝ) ≤ R4 then (f (x + v) - f x) ^ 2 else 0) := by
    intro x
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    simp only [Equiv.subRight_apply, jg_td_sub x z, add_sub_cancel]
    have : (f x - f z) ^ 2 = (f z - f x) ^ 2 := by ring
    rw [this]
  rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · simp

omit [NeZero l] in
/-- Insertion of means: `(f_x − f_z)² ≤ 3(A_x + M_{xz} + A_z)` for window averages. -/
private theorem jg_pt (f : Site l → ℝ) (W : Finset (Site l)) (hW : W.Nonempty) (x z : Site l) :
    (f x - f z) ^ 2 ≤ 3 * ((W.card : ℝ)⁻¹ * (∑ w ∈ W, (f (x + w) - f x) ^ 2) +
      (W.card : ℝ)⁻¹ ^ 2 * (∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2) +
      (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (z + w) - f z) ^ 2) := by
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have h1 : ∀ w ∈ W, ∀ w' ∈ W, (f x - f z) ^ 2 ≤ 3 * ((f (x + w) - f x) ^ 2 +
      (f (x + w) - f (z + w')) ^ 2 + (f (z + w') - f z) ^ 2) := by
    intro w _ w' _
    nlinarith [sq_nonneg ((f x - f (x + w)) - (f (x + w) - f (z + w'))),
      sq_nonneg ((f (x + w) - f (z + w')) - (f (z + w') - f z)),
      sq_nonneg ((f x - f (x + w)) - (f (z + w') - f z))]
  have h2 : (W.card : ℝ) ^ 2 * (f x - f z) ^ 2 ≤
      3 * ((W.card : ℝ) * (∑ w ∈ W, (f (x + w) - f x) ^ 2) +
        (∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2) +
        (W.card : ℝ) * ∑ w' ∈ W, (f (z + w') - f z) ^ 2) := by
    calc (W.card : ℝ) ^ 2 * (f x - f z) ^ 2 = ∑ w ∈ W, ∑ w' ∈ W, (f x - f z) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ w ∈ W, ∑ w' ∈ W, 3 * ((f (x + w) - f x) ^ 2 +
            (f (x + w) - f (z + w')) ^ 2 + (f (z + w') - f z) ^ 2) :=
          Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun w' hw' => h1 w hw w' hw'
      _ = _ := by
          have e : ∀ w ∈ W, ∑ w' ∈ W, 3 * ((f (x + w) - f x) ^ 2 +
              (f (x + w) - f (z + w')) ^ 2 + (f (z + w') - f z) ^ 2) =
              3 * ((W.card : ℝ) * (f (x + w) - f x) ^ 2 +
                (∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2) + ∑ w' ∈ W, (f (z + w') - f z) ^ 2) := by
            intro w _
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hn2 : (0 : ℝ) < (W.card : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hn2
  calc (W.card : ℝ) ^ 2 * (f x - f z) ^ 2 ≤ _ := h2
    _ = _ := by
        have : (W.card : ℝ) ≠ 0 := hn.ne'
        field_simp

/-- The sum of squared differences against a symmetric kernel, after insertion of window means. -/
private theorem jg_S_bound (B : Site l → Site l → ℝ) (hB0 : ∀ x z, 0 ≤ B x z)
    (hsym : ∀ x z, B x z = B z x) (r₀ : ℝ) (hrow : ∀ x, ∑ z, B x z ≤ r₀) (f : Site l → ℝ)
    (W : Finset (Site l)) (hW : W.Nonempty) :
    ∑ x, ∑ z, B x z * (f x - f z) ^ 2 ≤
      3 * (2 * (r₀ * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2)) +
        ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ ^ 2 *
          ∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2)) := by
  have h1 : ∑ x, ∑ z, B x z * (f x - f z) ^ 2 ≤ ∑ x, ∑ z, B x z * (3 *
      ((W.card : ℝ)⁻¹ * (∑ w ∈ W, (f (x + w) - f x) ^ 2) +
      (W.card : ℝ)⁻¹ ^ 2 * (∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2) +
      (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (z + w) - f z) ^ 2)) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (jg_pt f W hW x z) (hB0 x z)
  have h2 : ∀ x z, B x z * (3 * ((W.card : ℝ)⁻¹ * (∑ w ∈ W, (f (x + w) - f x) ^ 2) +
      (W.card : ℝ)⁻¹ ^ 2 * (∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2) +
      (W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (z + w) - f z) ^ 2)) =
      3 * (B x z * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (x + w) - f x) ^ 2)) +
      3 * (B x z * ((W.card : ℝ)⁻¹ ^ 2 * ∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2)) +
      3 * (B x z * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (z + w) - f z) ^ 2)) := fun x z => by ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h3 : ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (z + w) - f z) ^ 2) =
      ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, (f (x + w) - f x) ^ 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by rw [hsym x z]
  have h4 := jg_outer B r₀ hrow f W
  rw [h3] at h1
  linarith

/-- The form comparison with an explicit constant: with the hypotheses below,
`|⟨f, (ℒ' − ℒ)f⟩| ≤ Cf η R⁴ ⟨f, ℒf⟩`. -/
private theorem jg_main (q bS Cg C : ℝ) (hq : 0 < q) (hbS : 0 < bS) (hb1 : bS < 1)
    (hCg : 0 < Cg) (hC : 0 < C) (d d' : RespData l) (R η : ℝ) (hR : 1 ≤ R) (hη : 0 ≤ η)
    (hh : 0 < d.h) (hh1 : d.h ≤ 1) (hl : 1 / Real.sqrt d.h ≤ (l : ℝ))
    (hy : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C)
    (hs : ∀ x z, d.T0 x z = d.T0 z x) (hs' : ∀ x z, d'.T0 x z = d'.T0 z x)
    (hr : ∀ x, ∑ z, d.T0 x z = d.mass x) (hr' : ∀ x, ∑ z, d'.T0 x z = d'.mass x)
    (hLP : LocalPoinc d Cg)
    (hdec : ∀ x, ∑ z, Real.exp (q * rDist d R x z ^ bS) * |d'.T0 x z - d.T0 x z| ≤
      η * d.mass x) (f : Site l → ℝ) :
    |f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f)| ≤
      ((3 / 2) * (8 + 144 * Real.exp (2 ^ bS * q) *
        (144 + 288 * (((⌈5 / bS⌉₊).factorial : ℝ) / q ^ ⌈5 / bS⌉₊))) * C ^ 2 * Cg) * η * R ^ 4 *
        (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  classical
  have hR0 : 0 < R := by linarith
  set s : ℝ := Real.sqrt d.h with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.mpr hh
  have hs2 : s ^ 2 = d.h := Real.sq_sqrt hh.le
  have hs1 : s ≤ 1 := by
    have := Real.sqrt_le_sqrt hh1
    rwa [Real.sqrt_one] at this
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = 1 / s := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL_def, le_div_iff₀ hs0]; linarith
  have hLl : L ≤ (l : ℝ) := by rw [hL_def]; exact hl
  have hL0 : 0 < L := by linarith
  have hLs : L * s = 1 := by rw [hL_def]; field_simp
  have hL2 : L ^ 2 * d.h = 1 := by rw [← hs2, ← mul_pow, hLs, one_pow]
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℕ, ρ = ⌊L⌋₊ := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by rw [hρ_def]; exact (Nat.one_le_floor_iff L).mpr hL1
  have hρ1' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hρL : (ρ : ℝ) ≤ L := by rw [hρ_def]; exact Nat.floor_le hL0.le
  have hLρ : L < ρ + 1 := by rw [hρ_def]; exact Nat.lt_floor_add_one L
  have hρ2 : L / 2 ≤ ρ := by linarith
  have hρl : ρ ≤ l := by exact_mod_cast hρL.trans hLl
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρs : (ρ : ℝ) * s ≤ 1 := by
    calc (ρ : ℝ) * s ≤ L * s := mul_le_mul_of_nonneg_right hρL hs0.le
      _ = 1 := hLs
  set W : Finset (Site l) := Finset.univ.filter fun w : Site l => torusDist 0 w ≤ ρ with hW
  have hW0 : (0 : Site l) ∈ W := by simp [hW, torusDist, cyclicDist]
  have hWne : W.Nonempty := ⟨0, hW0⟩
  have hWmem : ∀ w ∈ W, torusDist 0 w ≤ ρ := fun w hw => (Finset.mem_filter.mp hw).2
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
  have hn1 : (ρ : ℝ) * ρ ≤ W.card := by exact_mod_cast jg_card_W ρ hρl
  have hn4 : L ^ 2 / 4 ≤ W.card := by
    have := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ L / 2) hρ2
    linarith
  have hninv : (W.card : ℝ)⁻¹ ≤ 4 * d.h := by
    calc (W.card : ℝ)⁻¹ ≤ (L ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hn4
      _ = 4 / L ^ 2 := by rw [inv_div]
      _ = 4 * d.h := by rw [div_eq_iff (by positivity)]; linarith [hL2]
  have hLn : L ^ 2 * (W.card : ℝ)⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hn]; linarith
  have hmass : ∀ x, d.mass x ≤ C ^ 2 * d.h := by
    intro x
    have h1 := hy x
    have hy0 : 0 ≤ d.y x := le_trans (inv_nonneg.mpr hC.le) h1.1
    have h2 : d.y x ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hy0 h1.2 2
    rw [RespData.mass]
    calc d.h * d.y x ^ 2 ≤ d.h * C ^ 2 := mul_le_mul_of_nonneg_left h2 hh.le
      _ = C ^ 2 * d.h := mul_comm _ _
  obtain ⟨B, hB⟩ : ∃ B : Site l → Site l → ℝ, ∀ x z, B x z = |d'.T0 x z - d.T0 x z| :=
    ⟨_, fun _ _ => rfl⟩
  have hB0 : ∀ x z, 0 ≤ B x z := fun x z => by rw [hB]; exact abs_nonneg _
  have hBsym : ∀ x z, B x z = B z x := fun x z => by rw [hB, hB, hs x z, hs' x z]
  have hform := jg_form_abs d d' hs hs' hr hr' f
  simp only [← hB] at hform
  have hdec2 : ∀ x, ∑ z, Real.exp (q * rDist d R x z ^ bS) * B x z ≤ η * d.mass x := by
    intro x
    simpa only [hB] using hdec x
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = η * (C ^ 2 * d.h) := ⟨_, rfl⟩
  have hr₀0 : 0 ≤ r₀ := by rw [hr₀]; positivity
  have hdec' : ∀ x, ∑ z, Real.exp (q * rDist d R x z ^ bS) * B x z ≤ r₀ := fun x =>
    (hdec2 x).trans (by rw [hr₀]; exact mul_le_mul_of_nonneg_left (hmass x) hη)
  have hrow : ∀ x, ∑ z, B x z ≤ r₀ := by
    intro x
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (hdec' x)
    have hrd : 0 ≤ rDist d R x z := by simp only [rDist, RespData.rho]; positivity
    have h1 : 1 ≤ Real.exp (q * rDist d R x z ^ bS) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hq.le (Real.rpow_nonneg hrd _))
    exact le_mul_of_one_le_left (hB0 x z) h1
  have hS := jg_S_bound B hB0 hBsym r₀ hrow f W hWne
  set Qs : ℝ := ∑ v : Site l, if (torusDist 0 v : ℝ) ≤ 4 / s then ∑ y, (f (y + v) - f y) ^ 2
    else 0 with hQs
  have hD0 : ∀ v : Site l, 0 ≤ ∑ y, (f (y + v) - f y) ^ 2 := fun v =>
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have hQ0 : 0 ≤ Qs := Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact hD0 v
    · exact le_rfl
  have hLPf : d.h ^ 2 * Qs ≤ Cg * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
    have := hLP f
    rw [jg_window_sum] at this
    exact this
  have hX0 : 0 ≤ f ⬝ᵥ (d.Lap *ᵥ f) := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := mul_pos hCg (neg_pos.mpr hneg)
    have h2 := mul_nonneg (sq_nonneg d.h) hQ0
    linarith
  have h4s : (4 : ℝ) / s = 4 * L := by rw [hL_def]; ring
  have hWQ : ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2 ≤ Qs := by
    calc ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2
        = ∑ w ∈ W, (if (torusDist 0 w : ℝ) ≤ 4 / s then ∑ y, (f (y + w) - f y) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hle : (torusDist 0 w : ℝ) ≤ 4 / s := by
            have : (torusDist 0 w : ℝ) ≤ ρ := by exact_mod_cast hWmem w hw
            rw [h4s]; linarith
          simp [hle]
      _ ≤ Qs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun v _ _ => by
          split_ifs
          · exact hD0 v
          · exact le_rfl
  have hO : r₀ * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2) ≤
      4 * (η * C ^ 2 * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f)))) := by
    calc r₀ * ((W.card : ℝ)⁻¹ * ∑ w ∈ W, ∑ y, (f (y + w) - f y) ^ 2)
        ≤ r₀ * ((W.card : ℝ)⁻¹ * Qs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWQ (inv_nonneg.mpr hn.le)) hr₀0
      _ ≤ r₀ * ((4 * d.h) * Qs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hninv hQ0) hr₀0
      _ = 4 * (η * C ^ 2) * (d.h ^ 2 * Qs) := by rw [hr₀]; ring
      _ ≤ 4 * (η * C ^ 2) * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f))) :=
          mul_le_mul_of_nonneg_left hLPf (by positivity)
      _ = _ := by ring
  have hker : ∀ y u : Site l, ∑ w ∈ W, ∑ w' ∈ W, B (y - w) (y + u - w') ≤
      W.card * (r₀ * (Real.exp (2 ^ bS * q) *
        Real.exp (-(q * ((torusDist 0 u : ℝ) * s / R) ^ bS)))) := fun y u =>
    jg_ker q bS hq hbS hb1 d R hR B hB0 r₀ hdec' ρ hρs W hWmem y u
  have hM := jg_middle B f W hWne r₀ (fun u => Real.exp (2 ^ bS * q) *
    Real.exp (-(q * ((torusDist 0 u : ℝ) * s / R) ^ bS))) hker
  have h3 : 3 * (ρ : ℝ) ≤ 4 / s := by rw [h4s]; linarith
  have hDu : ∀ u : Site l, ∑ y, (f (y + u) - f y) ^ 2 ≤
      9 * ((⌈(torusDist 0 u : ℝ) / ρ⌉₊ : ℕ) : ℝ) ^ 2 * ((W.card : ℝ)⁻¹ * Qs) := by
    intro u
    by_cases hu : torusDist 0 u = 0
    · have hu0 : u = 0 := jg_td_eq_zero hu
      have h0 : ∑ y, (f (y + u) - f y) ^ 2 = 0 := by rw [hu0]; simp
      rw [h0]
      exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hn.le) hQ0)
    · have hTpos : (0 : ℝ) < torusDist 0 u := by exact_mod_cast Nat.pos_of_ne_zero hu
      have hk1 : 1 ≤ ⌈(torusDist 0 u : ℝ) / ρ⌉₊ := Nat.ceil_pos.mpr (div_pos hTpos hρ0)
      have hku : torusDist 0 u ≤ ⌈(torusDist 0 u : ℝ) / ρ⌉₊ * ρ := by
        have h1 := Nat.le_ceil ((torusDist 0 u : ℝ) / ρ)
        rw [div_le_iff₀ hρ0] at h1
        exact_mod_cast h1
      exact jg_shift_bound f ρ (4 / s) h3 _ hk1 u hku
  obtain ⟨c₈, hc₈⟩ : ∃ c₈ : ℝ, c₈ = 144 + 288 * (((⌈5 / bS⌉₊).factorial : ℝ) /
      q ^ ⌈5 / bS⌉₊) := ⟨_, rfl⟩
  have hc₈0 : 0 < c₈ := by rw [hc₈]; positivity
  have hoff : ∑ u : Site l, Real.exp (-(q * ((torusDist 0 u : ℝ) / (L * R)) ^ bS)) *
      ((⌈(torusDist 0 u : ℝ) / ρ⌉₊ : ℕ) : ℝ) ^ 2 ≤ c₈ * L ^ 2 * R ^ 4 := by
    rw [hc₈, hρ_def]
    exact jg_offset_sum q bS hq hbS L R hL1 hR
  have he : ∀ u : Site l, (torusDist 0 u : ℝ) * s / R = (torusDist 0 u : ℝ) / (L * R) := fun u => by
    rw [hL_def]; field_simp
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (2 ^ bS * q) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hnQ : 0 ≤ (W.card : ℝ)⁻¹ * Qs := mul_nonneg (inv_nonneg.mpr hn.le) hQ0
  have hT : ∑ u : Site l, (E * Real.exp (-(q * ((torusDist 0 u : ℝ) * s / R) ^ bS))) *
      ∑ y, (f (y + u) - f y) ^ 2 ≤ (E * 9 * ((W.card : ℝ)⁻¹ * Qs)) * (c₈ * L ^ 2 * R ^ 4) := by
    calc _ ≤ ∑ u : Site l, (E * 9 * ((W.card : ℝ)⁻¹ * Qs)) *
          (Real.exp (-(q * ((torusDist 0 u : ℝ) / (L * R)) ^ bS)) *
            ((⌈(torusDist 0 u : ℝ) / ρ⌉₊ : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun u _ => ?_
          calc (E * Real.exp (-(q * ((torusDist 0 u : ℝ) * s / R) ^ bS))) *
                ∑ y, (f (y + u) - f y) ^ 2
              ≤ (E * Real.exp (-(q * ((torusDist 0 u : ℝ) * s / R) ^ bS))) *
                (9 * ((⌈(torusDist 0 u : ℝ) / ρ⌉₊ : ℕ) : ℝ) ^ 2 * ((W.card : ℝ)⁻¹ * Qs)) :=
                mul_le_mul_of_nonneg_left (hDu u) (by positivity)
            _ = _ := by rw [he u]; ring
      _ = (E * 9 * ((W.card : ℝ)⁻¹ * Qs)) * ∑ u : Site l,
          (Real.exp (-(q * ((torusDist 0 u : ℝ) / (L * R)) ^ bS)) *
            ((⌈(torusDist 0 u : ℝ) / ρ⌉₊ : ℕ) : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hoff (by positivity)
  have hM2 : ∑ x, ∑ z, B x z * ((W.card : ℝ)⁻¹ ^ 2 *
      ∑ w ∈ W, ∑ w' ∈ W, (f (x + w) - f (z + w')) ^ 2) ≤
      144 * E * c₈ * R ^ 4 * (η * C ^ 2 * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f)))) := by
    rw [← hE] at hM
    have hP : 0 ≤ 9 * E * c₈ * R ^ 4 * r₀ * Qs := by positivity
    calc _ ≤ (W.card : ℝ)⁻¹ * r₀ * ∑ u : Site l, (E * Real.exp
          (-(q * ((torusDist 0 u : ℝ) * s / R) ^ bS))) * ∑ y, (f (y + u) - f y) ^ 2 := hM
      _ ≤ (W.card : ℝ)⁻¹ * r₀ * ((E * 9 * ((W.card : ℝ)⁻¹ * Qs)) * (c₈ * L ^ 2 * R ^ 4)) :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg (inv_nonneg.mpr hn.le) hr₀0)
      _ = (9 * E * c₈ * R ^ 4 * r₀ * Qs) * ((W.card : ℝ)⁻¹ * (L ^ 2 * (W.card : ℝ)⁻¹)) := by ring
      _ ≤ (9 * E * c₈ * R ^ 4 * r₀ * Qs) * ((4 * d.h) * 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hninv hLn (by positivity) (by positivity)) hP
      _ = 144 * E * c₈ * R ^ 4 * (η * C ^ 2) * (d.h ^ 2 * Qs) := by rw [hr₀]; ring
      _ ≤ 144 * E * c₈ * R ^ 4 * (η * C ^ 2) * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f))) :=
          mul_le_mul_of_nonneg_left hLPf (by positivity)
      _ = _ := by ring
  have hY0 : 0 ≤ η * C ^ 2 * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f))) :=
    mul_nonneg (by positivity) (mul_nonneg hCg.le hX0)
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have h8 : η * C ^ 2 * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f))) ≤
      R ^ 4 * (η * C ^ 2 * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f)))) := le_mul_of_one_le_left hY0 hR4
  rw [← hE, ← hc₈]
  have hS' : ∑ x, ∑ z, B x z * (f x - f z) ^ 2 ≤ 3 * (2 * (4 * (η * C ^ 2 *
      (Cg * (f ⬝ᵥ (d.Lap *ᵥ f))))) + 144 * E * c₈ * R ^ 4 * (η * C ^ 2 *
      (Cg * (f ⬝ᵥ (d.Lap *ᵥ f))))) := by
    refine hS.trans ?_
    linarith
  refine hform.trans ?_
  calc 1 / 2 * ∑ x, ∑ z, B x z * (f x - f z) ^ 2
      ≤ 1 / 2 * (3 * (2 * (4 * (η * C ^ 2 * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f))))) + 144 * E * c₈ * R ^ 4 *
        (η * C ^ 2 * (Cg * (f ⬝ᵥ (d.Lap *ᵥ f)))))) :=
        mul_le_mul_of_nonneg_left hS' (by norm_num)
    _ ≤ _ := by linarith [h8]

end JgChain

/-- The relative form error of (15.3) [co:active], line 4: for two Laplacians whose
kernel change `B' = |T⁰⁺ − T⁰|` has `Σ_z e^{q r_xz^b}B'_xz ≤ ηc_x`, under (15.17) [co:grid] in the
form `LocalPoinc` and `ℓ ≤ l`, `|⟨f, (ℒ⁺ − ℒ)f⟩| ≤ C_f ηR⁴⟨f, ℒf⟩`. -/
theorem form_rel (q bS Cg C : ℝ) (hq : 0 < q) (hbS : 0 < bS) (hb1 : bS < 1) (hCg : 0 < Cg)
    (hC : 0 < C) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (R η : ℝ), 1 ≤ R → 0 ≤ η →
      0 < d.h → d.h ≤ 1 → 1 / Real.sqrt d.h ≤ (l : ℝ) → (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) →
      (∀ x z, d.T0 x z = d.T0 z x) → (∀ x z, d'.T0 x z = d'.T0 z x) →
      (∀ x, ∑ z, d.T0 x z = d.mass x) → (∀ x, ∑ z, d'.T0 x z = d'.mass x) →
      LocalPoinc d Cg →
      (∀ x, ∑ z, Real.exp (q * rDist d R x z ^ bS) * |d'.T0 x z - d.T0 x z| ≤ η * d.mass x) →
      ∀ f : Site l → ℝ,
        |f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f)| ≤ Cf * η * R ^ 4 * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  refine ⟨(3 / 2) * (8 + 144 * Real.exp (2 ^ bS * q) *
    (144 + 288 * (((⌈5 / bS⌉₊).factorial : ℝ) / q ^ ⌈5 / bS⌉₊))) * C ^ 2 * Cg, by positivity, ?_⟩
  intro l _ d d' R η hR hη hh hh1 hl hy hs hs' hr hr' hLP hdec f
  exact jg_main q bS Cg C hq hbS hb1 hCg hC d d' R η hR hη hh hh1 hl hy hs hs' hr hr' hLP hdec f

end Anderson2D.Stage
