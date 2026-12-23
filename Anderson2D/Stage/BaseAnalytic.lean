module

public import Anderson2D.Stage.BaseLocal

/-!
# The inverse drift lemma for a real symmetric base

(13.13) [cl:inverse] with the bracket of (13.14) [cl:primitive] for a real symmetric base
`H₀ + diag Z`, against the free reference.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Circulant matrices of a real symbol -/


private theorem inv_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem inv_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem inv_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem inv_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem inv_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem inv_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem inv_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem inv_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem inv_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [inv_phase_negk, inv_phase_neg]
      _ = phase l x (k + -k') := by
          rw [inv_phase_comm k, inv_phase_comm (-k'), inv_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, inv_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem inv_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, inv_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem inv_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, inv_phase_add, inv_phase_neg]

private theorem inv_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    inv_phase_neg]

private theorem inv_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← inv_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, inv_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem inv_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [inv_ker_real σ hσ, inv_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem inv_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem inv_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, inv_circ_map σ hσ, inv_circ_map τ hτ, inv_circ_map _ (inv_even_mul hσ hτ)]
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
          rw [inv_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem inv_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => inv_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem inv_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem inv_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), inv_card,
    inv_Nc]
  simp only [↓reduceIte, inv_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem inv_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem inv_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem inv_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := inv_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem inv_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [inv_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (inv_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem inv_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, inv_constProj, ← hδ, ← inv_circ_add, inv_circ_inv _ hse hs, ← inv_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem inv_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, inv_constProj, ← inv_circ_one, ← inv_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem inv_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem inv_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, inv_ker_sub, Finset.sum_mul]
    rw [inv_sum3]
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

private theorem inv_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [inv_phase_negk, dispersion_neg]

private theorem inv_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← inv_F_neg z (a - b)]
  simp [freeKernel]

private theorem inv_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← inv_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [inv_F_neg]

private theorem inv_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := inv_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, inv_phase_negk, inv_phase_neg]
  rw [h2, Complex.conj_re]

private theorem inv_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← inv_phase_add, inv_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), inv_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem inv_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, inv_Phat_real, inv_Phat_inv, Complex.ofReal_re]
  rw [inv_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem inv_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, inv_circ_smul, inv_circ_sub, inv_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, inv_circ_Phat, RespData.Lap, Matrix.sub_apply,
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
private theorem inv_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, inv_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), inv_offConst, ← inv_circ_smul,
      ← inv_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, inv_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem inv_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem inv_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases inv_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem inv_sum_val (F : ℕ → ℝ) : ∑ j : ZMod l, F j.val = ∑ d ∈ Finset.range l, F d := by
  obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  subst hn
  exact Fin.sum_univ_eq_sum_range F (n + 1)

/-- One coordinate: `Σ_j h(|j|) ≤ 2 Σ_{d<l} h(d)` for `h ≥ 0`. -/
private theorem inv_sum_cd (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
    ∑ j : ZMod l, F (cyclicDist j 0) ≤ 2 * ∑ d ∈ Finset.range l, F d := by
  have h1 : ∀ j : ZMod l, F (cyclicDist j 0) ≤ F j.val + F (-j).val := by
    intro j
    unfold cyclicDist
    rw [sub_zero, zero_sub]
    rcases le_total j.val (-j).val with h | h
    · rw [min_eq_left h]; linarith [hF (-j).val]
    · rw [min_eq_right h]; linarith [hF j.val]
  have h2 : ∑ j : ZMod l, F (-j).val = ∑ j : ZMod l, F j.val :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun j => rfl
  calc _ ≤ ∑ j : ZMod l, (F j.val + F (-j).val) := Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by rw [Finset.sum_add_distrib, h2, inv_sum_val]; ring

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem inv_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases inv_cd_eq j with e | e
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

omit [NeZero l] in
/-- `Σ_{i<n} 1/(i + 1) ≤ 1 + log n`. -/
private theorem inv_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have hn : (0 : ℝ) < n := by exact_mod_cast h0
      have key : 1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
        rw [← Real.log_div (by positivity) hn.ne']
        have := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
        rw [inv_div] at this
        push_cast at this ⊢
        have e : 1 - (n : ℝ) / (n + 1) = 1 / ((n : ℝ) + 1) := by field_simp; ring
        linarith
      linarith

/-- `#{k ≠ 0 : |ξ_k| < w} ≤ l²w²`. -/
private theorem inv_count (w : ℝ) :
    ∑ k : Site l, (if k ≠ 0 ∧ freqNorm l k < w then (1 : ℝ) else 0) ≤ (l : ℝ) ^ 2 * w ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set R : ℝ := w * l / (2 * Real.pi) with hR
  have hpi := Real.pi_pos
  by_cases hR1 : R < 1
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun k _ => ?_) (by positivity)
    rw [ite_eq_right]
    rintro ⟨hk, hw⟩
    have hk' : cyclicDist k.1 0 ≠ 0 ∨ cyclicDist k.2 0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (Prod.ext (inv_cd_zero _ h.1) (inv_cd_zero _ h.2))
    have hsq : (1 : ℝ) ≤ (cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2 := by
      rcases hk' with h | h
      · have : (1 : ℝ) ≤ cyclicDist k.1 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        nlinarith [sq_nonneg (cyclicDist k.2 0 : ℝ)]
      · have : (1 : ℝ) ≤ cyclicDist k.2 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        nlinarith [sq_nonneg (cyclicDist k.1 0 : ℝ)]
    have h1 : 1 ≤ Real.sqrt ((cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2) :=
      Real.one_le_sqrt.mpr hsq
    unfold freqNorm at hw
    have : 2 * Real.pi / l ≤ w := by
      calc 2 * Real.pi / l = 2 * Real.pi / l * 1 := by ring
        _ ≤ 2 * Real.pi / l * Real.sqrt _ := by gcongr
        _ ≤ w := hw.le
    have : 1 ≤ R := by
      rw [hR, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hl] at this
      linarith
    linarith
  push Not at hR1
  have hle : ∀ k : Site l, (if k ≠ 0 ∧ freqNorm l k < w then (1 : ℝ) else 0) ≤
      (if (cyclicDist k.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (cyclicDist k.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := by
    intro k
    by_cases h1 : k ≠ 0 ∧ freqNorm l k < w
    · rw [ite_eq_left h1]
      obtain ⟨-, hw⟩ := h1
      unfold freqNorm at hw
      set q := (cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2 with hq
      have hsq : Real.sqrt q < R := by
        rw [hR, lt_div_iff₀ (by positivity)]
        rw [← lt_div_iff₀' (by positivity)] at hw
        calc Real.sqrt q * (2 * Real.pi) < w / (2 * Real.pi / l) * (2 * Real.pi) := by gcongr
          _ = w * l := by field_simp
      have e1 : (cyclicDist k.1 0 : ℝ) ≤ Real.sqrt q :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (cyclicDist k.2 0 : ℝ)])
      have e2 : (cyclicDist k.2 0 : ℝ) ≤ Real.sqrt q :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (cyclicDist k.1 0 : ℝ)])
      rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
      norm_num
    · rw [ite_eq_right h1]
      positivity
  have h1 := inv_count_cd (l := l) R (by linarith)
  calc _ ≤ ∑ k : Site l, (if (cyclicDist k.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (cyclicDist k.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := Finset.sum_le_sum fun k _ => hle k
    _ = (∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (2 * (R + 1)) ^ 2 := by gcongr
    _ ≤ (4 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 16 / (4 * Real.pi ^ 2) * ((l : ℝ) ^ 2 * w ^ 2) := by rw [hR]; field_simp; ring
    _ ≤ 1 * ((l : ℝ) ^ 2 * w ^ 2) := by
        gcongr
        rw [div_le_one (by positivity)]
        nlinarith [Real.two_le_pi]
    _ = _ := one_mul _

/-- `Σ_{k ≠ 0} |ξ_k|⁻² ≤ l²(2 + log l)²`. -/
private theorem inv_sum_inv_sq :
    ∑ k : Site l, (if k ≠ 0 then (freqNorm l k ^ 2)⁻¹ else 0) ≤
      (l : ℝ) ^ 2 * (2 + Real.log l) ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hpi := Real.pi_pos
  set h : ℕ → ℝ := fun d => if d = 0 then 1 else (d : ℝ)⁻¹ with hh
  have hh0 : ∀ d, 0 ≤ h d := fun d => by simp only [hh]; split_ifs <;> positivity
  have hpair : ∀ k : Site l, (if k ≠ 0 then (freqNorm l k ^ 2)⁻¹ else 0) ≤
      (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) * (h (cyclicDist k.1 0) * h (cyclicDist k.2 0)) := by
    intro k
    split_ifs with hk
    · set a : ℝ := (cyclicDist k.1 0 : ℝ)
      set b : ℝ := (cyclicDist k.2 0 : ℝ)
      have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l) ^ 2 * (a ^ 2 + b ^ 2) := by
        unfold freqNorm
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hab : 0 < a ^ 2 + b ^ 2 := by
        by_contra hc
        push Not at hc
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact hk (Prod.ext (inv_cd_zero _ (Nat.cast_eq_zero.mp ha))
          (inv_cd_zero _ (Nat.cast_eq_zero.mp hb)))
      have hc : ((2 * Real.pi / l) ^ 2)⁻¹ = (l : ℝ) ^ 2 / (2 * Real.pi) ^ 2 := by
        field_simp
      rw [hfn, mul_inv, hc]
      have hmain : (a ^ 2 + b ^ 2)⁻¹ ≤ h (cyclicDist k.1 0) * h (cyclicDist k.2 0) := by
        simp only [hh]
        by_cases h1 : cyclicDist k.1 0 = 0 <;> by_cases h2 : cyclicDist k.2 0 = 0
        · exfalso; exact hk (Prod.ext (inv_cd_zero _ h1) (inv_cd_zero _ h2))
        · have ha : a = 0 := by simp [a, h1]
          have hb : 1 ≤ b := by
            simpa [b] using (Nat.one_le_cast (α := ℝ)).mpr (Nat.one_le_iff_ne_zero.mpr h2)
          simp only [h1, h2, ↓reduceIte, one_mul, ha]
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith
        · have hb : b = 0 := by simp [b, h2]
          have ha : 1 ≤ a := by
            simpa [a] using (Nat.one_le_cast (α := ℝ)).mpr (Nat.one_le_iff_ne_zero.mpr h1)
          simp only [h1, h2, ↓reduceIte, mul_one, hb]
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith
        · have ha : 1 ≤ a := by
            simpa [a] using (Nat.one_le_cast (α := ℝ)).mpr (Nat.one_le_iff_ne_zero.mpr h1)
          have hb : 1 ≤ b := by
            simpa [b] using (Nat.one_le_cast (α := ℝ)).mpr (Nat.one_le_iff_ne_zero.mpr h2)
          simp only [h1, h2, ↓reduceIte]
          rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (a - b)]
      calc (l : ℝ) ^ 2 / (2 * Real.pi) ^ 2 * (a ^ 2 + b ^ 2)⁻¹ ≤
            (l : ℝ) ^ 2 / (2 * Real.pi) ^ 2 * (h (cyclicDist k.1 0) * h (cyclicDist k.2 0)) := by
            gcongr
        _ = _ := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg (hh0 _) (hh0 _))
  have hsum1 : ∑ j : ZMod l, h (cyclicDist j 0) ≤ 2 * (2 + Real.log l) := by
    refine (inv_sum_cd h hh0).trans ?_
    obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
    rw [hn, Finset.sum_range_succ']
    have hH : ∑ i ∈ Finset.range n, h (i + 1) = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hh]
    rw [hH]
    have h1 := inv_harmonic n
    have h2 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
    simp only [hh, ↓reduceIte]
    linarith
  calc _ ≤ ∑ k : Site l, (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) *
        (h (cyclicDist k.1 0) * h (cyclicDist k.2 0)) := Finset.sum_le_sum fun k _ => hpair k
    _ = (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) * (∑ j : ZMod l, h (cyclicDist j 0)) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) * (2 * (2 + Real.log l)) ^ 2 := by gcongr
    _ = (l : ℝ) ^ 2 * (2 + Real.log l) ^ 2 * (1 / Real.pi ^ 2) := by field_simp; norm_num
    _ ≤ (l : ℝ) ^ 2 * (2 + Real.log l) ^ 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        nlinarith [Real.two_le_pi]
    _ = _ := mul_one _

/-- Lemma 2 in the window: `(a′log 𝔪 + log 8)/(4π) ≤ Y ≤ 3(log 16 + log 𝔪)/(4π)`,
`a′ = min(a_E, 1)`. -/
private theorem inv_Y (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ,
    FreeRoot l E (1 / 𝔪) m →
    (min aE 1 * Real.log 𝔪 + Real.log 8) / (4 * Real.pi) ≤ m.im ∧
      m.im ≤ 3 * (Real.log 16 + Real.log 𝔪) / (4 * Real.pi) := by
  obtain ⟨𝔪₁, h₁⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  refine ⟨max 𝔪₁ 1, le_max_right _ _, fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hc := ((h₁ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE).2 m hm).2.1
  set h := freeHeight E (1 / 𝔪) with hh
  set a' := min aE 1 with ha'
  have ha'0 : 0 < a' := lt_min haE one_pos
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have hup : h ≤ Real.log 16 + Real.log 𝔪 := by
    rw [hh, freeHeight, ← Real.log_mul (by norm_num) h𝔪0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hpos]
    have : 1 ≤ 𝔪 * (|E| + 1 / 𝔪) := by
      rw [mul_add, mul_one_div_cancel h𝔪0.ne']
      nlinarith [abs_nonneg E]
    nlinarith
  have hlow : Real.log 8 + a' * Real.log 𝔪 ≤ h := by
    have e1 : |E| ≤ 𝔪 ^ (-a') :=
      hE.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (neg_le_neg (min_le_left _ _)))
    have e2 : 1 / 𝔪 ≤ 𝔪 ^ (-a') := by
      rw [Real.rpow_neg h𝔪0.le, one_div]
      apply inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _)
      calc 𝔪 ^ a' ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (min_le_right _ _)
        _ = 𝔪 := Real.rpow_one 𝔪
    have hp : 0 < 𝔪 ^ a' := Real.rpow_pos_of_pos h𝔪0 _
    have e3 : 8 * 𝔪 ^ a' ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hpos]
      have : 𝔪 ^ a' * 𝔪 ^ (-a') = 1 := by
        rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
      nlinarith
    rw [hh, freeHeight]
    calc Real.log 8 + a' * Real.log 𝔪 = Real.log (8 * 𝔪 ^ a') := by
          rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow h𝔪0]
      _ ≤ _ := Real.log_le_log (by positivity) e3
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hh0 : 0 ≤ h := by nlinarith
  have hpi := Real.pi_pos
  rw [abs_le] at hc
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- Parseval: `Σ_k |f̂_k|² = l² Σ_x f_x²`. -/
private theorem inv_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := inv_quad (fun _ => (1 : ℝ)) f
  rw [inv_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (inv_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem inv_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (inv_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (inv_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem inv_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [inv_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, inv_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- `log(1 + t) ≥ t/(1 + t)`. -/
private theorem inv_log_ge (t : ℝ) (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + t) (by linarith)
  have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  linarith

private theorem inv_big_high (𝔪 : ℝ) (h1 : 1 ≤ 𝔪) (h : 11 ≤ 𝔪 ^ (0.1499 : ℝ)) :
    Real.log 𝔪 * 𝔪 ^ (0.0001 : ℝ) < 𝔪 ^ (1 / 4 : ℝ) := by
  have h0 : 0 < 𝔪 := by linarith
  have hl := Real.log_le_rpow_div h0.le (show (0 : ℝ) < 0.1 by norm_num)
  have hp1 : 0 < 𝔪 ^ (0.0001 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hp2 : 0 < 𝔪 ^ (0.1001 : ℝ) := Real.rpow_pos_of_pos h0 _
  have e1 : 𝔪 ^ (0.1 : ℝ) * 𝔪 ^ (0.0001 : ℝ) = 𝔪 ^ (0.1001 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have e2 : 𝔪 ^ (0.1001 : ℝ) * 𝔪 ^ (0.1499 : ℝ) = 𝔪 ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  calc Real.log 𝔪 * 𝔪 ^ (0.0001 : ℝ) ≤ 𝔪 ^ (0.1 : ℝ) / 0.1 * 𝔪 ^ (0.0001 : ℝ) :=
        mul_le_mul_of_nonneg_right hl hp1.le
    _ = 10 * 𝔪 ^ (0.1001 : ℝ) := by rw [← e1]; ring
    _ < 11 * 𝔪 ^ (0.1001 : ℝ) := by linarith
    _ ≤ 𝔪 ^ (0.1499 : ℝ) * 𝔪 ^ (0.1001 : ℝ) := by gcongr
    _ = _ := by rw [mul_comm, e2]

/-- Above the scale `|ξ| ≥ 𝔪^{−3/4}` the ratio `v = |ξ|/η`, `η = Y/𝔪`, exceeds `𝔪^{.0001}`. -/
private theorem inv_high (𝔪 Y fn : ℝ) (h1 : 1 ≤ 𝔪) (hY : 0 < Y) (hYl : Y ≤ Real.log 𝔪)
    (hbig : Real.log 𝔪 * 𝔪 ^ (0.0001 : ℝ) < 𝔪 ^ (1 / 4 : ℝ)) (hfn : 𝔪 ^ (-(3 / 4) : ℝ) ≤ fn) :
    𝔪 ^ (0.0001 : ℝ) < fn / (1 / 𝔪 * Y) := by
  have h0 : 0 < 𝔪 := by linarith
  have e : 𝔪 ^ (-(3 / 4) : ℝ) * 𝔪 = 𝔪 ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add_one h0.ne']; norm_num
  rw [lt_div_iff₀ (by positivity)]
  have hp : 0 < 𝔪 ^ (0.0001 : ℝ) := Real.rpow_pos_of_pos h0 _
  have h2 : 𝔪 ^ (0.0001 : ℝ) * Y < 𝔪 ^ (1 / 4 : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hYl hp.le) (by linarith)
  calc 𝔪 ^ (0.0001 : ℝ) * (1 / 𝔪 * Y) = 𝔪 ^ (0.0001 : ℝ) * Y / 𝔪 := by ring
    _ < 𝔪 ^ (1 / 4 : ℝ) / 𝔪 := by gcongr
    _ = 𝔪 ^ (-(3 / 4) : ℝ) := by rw [← e]; field_simp
    _ ≤ fn := hfn

/-- The large-`𝔪` facts. -/
private theorem inv_mbig (K : ℝ) : ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → 1 ≤ 𝔪 ∧ K ≤ Real.log 𝔪 ∧
    11 ≤ 𝔪 ^ (0.1499 : ℝ) ∧ 6404 ≤ 𝔪 ^ (0.05 : ℝ) ∧ K ≤ 𝔪 ^ (3 / 8 : ℝ) := by
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  have e2 := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e3 := (tendsto_rpow_atTop (y := 0.1499) (by norm_num)).eventually_ge_atTop 11
  have e4 := (tendsto_rpow_atTop (y := 0.05) (by norm_num)).eventually_ge_atTop 6404
  have e5 := (tendsto_rpow_atTop (y := 3 / 8) (by norm_num)).eventually_ge_atTop K
  obtain ⟨𝔪₁, h⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and e5))))
  exact ⟨𝔪₁, fun 𝔪 h𝔪 => by
    obtain ⟨a, b, c, d, e⟩ := h 𝔪 h𝔪
    exact ⟨a, b, c, d, e⟩⟩

/-- The scale facts in the window: `log 𝔪 ≥ max(K, 1)`, `Y ≥ Y₀` and `Y ≤ log 𝔪`. -/
private theorem inv_scale (aE Y₀ 𝔪 Y K : ℝ) (haE : 0 < aE)
    (hK : max (max K (max 1 (Real.log 16))) (4 * Real.pi * |Y₀| / min aE 1) ≤ Real.log 𝔪)
    (hYlo : (min aE 1 * Real.log 𝔪 + Real.log 8) / (4 * Real.pi) ≤ Y)
    (hYhi : Y ≤ 3 * (Real.log 16 + Real.log 𝔪) / (4 * Real.pi)) :
    K ≤ Real.log 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧ Y₀ ≤ Y ∧ Y ≤ Real.log 𝔪 := by
  have ha'0 : 0 < min aE 1 := lt_min haE one_pos
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  have h1 : K ≤ Real.log 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have h2 : 1 ≤ Real.log 𝔪 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hK
  have h3 : Real.log 16 ≤ Real.log 𝔪 :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hK
  have h4 : 4 * Real.pi * |Y₀| / min aE 1 ≤ Real.log 𝔪 := (le_max_right _ _).trans hK
  refine ⟨h1, h2, ?_, ?_⟩
  · have e1 : 4 * Real.pi * |Y₀| ≤ min aE 1 * Real.log 𝔪 := by
      rw [div_le_iff₀ ha'0] at h4; linarith
    have e2 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    refine le_trans ?_ hYlo
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self Y₀]
  · refine hYhi.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-! ### The data along a base branch -/

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem inv_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem inv_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

omit [NeZero l] in
/-- `respHam' H₀ Z` is symmetric for a real symmetric base `H₀`. -/
private theorem inv_H_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ)
    (a b : Site l) : respHam' H0 Z b a = respHam' H0 Z a b := by
  have h := congrFun (congrFun (inv_herm hH Z) a) b
  rw [conjTranspose_apply] at h
  apply Complex.ext
  · rw [← h, Complex.star_def, Complex.conj_re]
  · rw [inv_real hH Z b a, inv_real hH Z a b]

/-- The pencil `H − E − β[ν]` of a real symmetric `H₀ + diag Z` has a symmetric inverse. -/
private theorem inv_pencil_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (a b : Site l) :
    (fieldPencil (respHam' H0 Z) E β ν)⁻¹ b a = (fieldPencil (respHam' H0 Z) E β ν)⁻¹ a b := by
  have hT : (fieldPencil (respHam' H0 Z) E β ν)ᵀ = fieldPencil (respHam' H0 Z) E β ν := by
    ext x z
    by_cases h : x = z
    · subst h; rfl
    · simp [fieldPencil, Matrix.sub_apply, h, Ne.symm h, inv_H_symm hH Z x z]
  rw [← transpose_apply (fieldPencil (respHam' H0 Z) E β ν)⁻¹ a b, transpose_nonsing_inv, hT]

/-- `|C_ba| = |C_ab|` for the base data along a branch, at every state. -/
private theorem inv_C_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (E γ Y : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    ‖(baseBranch H0 E γ Y ν p).C b a‖ = ‖(baseBranch H0 E γ Y ν p).C a b‖ := by
  have hG : (baseBranch H0 E γ Y ν p).G b a = (baseBranch H0 E γ Y ν p).G a b := by
    change (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (ν p))⁻¹) b a =
      (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (ν p))⁻¹) a b
    rw [Matrix.smul_apply, Matrix.smul_apply, inv_pencil_symm hH]
  simp only [RespData.C, of_apply, hG]
  congr 1
  ring

/-- `𝓛` is symmetric once `|C|` is. -/
private theorem inv_Lap_symm (d : RespData l) (h : ∀ a b, ‖d.C b a‖ = ‖d.C a b‖) (a b : Site l) :
    d.Lap b a = d.Lap a b := by
  by_cases hab : a = b
  · rw [hab]
  · simp [RespData.Lap, RespData.T0, h a b, hab, Ne.symm hab]

/-- The real part of the noise of `𝓛` along a base branch is a symmetric matrix. -/
private theorem inv_Nr_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (γ E Y : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    ((noiseM γ (baseLap H0 E γ Y ν) p j).map Complex.re)ᵀ =
      (noiseM γ (baseLap H0 E γ Y ν) p j).map Complex.re := by
  ext a b
  have e : (fun p' => baseLap H0 E γ Y ν p' b a) = fun p' => baseLap H0 E γ Y ν p' a b := by
    funext p'
    simp only [baseLap, Matrix.map_apply]
    rw [inv_Lap_symm _ (inv_C_symm hH E γ Y ν p')]
  simp only [transpose_apply, Matrix.map_apply, noiseM, of_apply, e]

/-- The Ward identity `∑_b|C_ab|² = 𝔪c_a` of (5.11) at a positive root of a real symmetric `H`
with no gap. -/
private theorem inv_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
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
  intro a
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

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem inv_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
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

/-- At a state of a base branch, the §13 data are those of a positive root of `Y(H₀ + diag Z)`,
`YE`. -/
private theorem inv_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (hν : IsBranch' H0 E γ ν U) {p' : (Site l → ℝ) × ℝ} (hp' : p' ∈ U) :
    ((Y : ℂ) • respHam' H0 p'.1).IsHermitian ∧
      (∀ x z, (((Y : ℂ) • respHam' H0 p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
        (baseBranch H0 E γ Y ν p').ν ∧
      (baseBranch H0 E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E)
        (baseBranch H0 E γ Y ν p').β (baseBranch H0 E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hν.2.2 p' hp'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν =
      (Y : ℂ) • fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2) (ν p') :=
    inv_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν)⁻¹ = (baseBranch H0 E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(inv_herm hH _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_,
    fun x => ?_⟩, hinv.symm⟩
  · simp [Complex.mul_im, inv_real hH p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p'.1) E
      (remVar γ p'.2) (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The Markov structure of the data at a state of `BranchState'`: `𝔪 > 0`, `β > 0`, `y > 0` and
`∑_b|C_ab|² = 𝔪c_a` ((5.11)). -/
private theorem inv_branch {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    0 < (baseBranch H0 E γ Y ν p).m ∧ 0 < (baseBranch H0 E γ Y ν p).β ∧
      (∀ x, 0 < (baseBranch H0 E γ Y ν p).y x) ∧
      ∀ x, ∑ b, ‖(baseBranch H0 E γ Y ν p).C x b‖ ^ 2 =
        (baseBranch H0 E γ Y ν p).m * (baseBranch H0 E γ Y ν p).mass x := by
  obtain ⟨hRS, hγ, hY, -, hν, hp, -⟩ := hst
  obtain ⟨hH, -, hroot, hG⟩ := inv_root hRS hY hν hp
  have hm : 0 < (baseBranch H0 E γ Y ν p).m := by
    change 0 < 1 / (γ * Y); positivity
  have hβ : 0 < (baseBranch H0 E γ Y ν p).β := by
    change 0 < Y ^ 2 * remVar γ p.2; unfold remVar; positivity
  exact ⟨hm, hβ, fun x => hroot.2.2 x, inv_ward hH _ hm hβ hroot hG⟩

/-- `f·(SAS)f = (Sf)·A(Sf)` for symmetric `S`. -/
private theorem inv_sandwich (S A : Matrix (Site l) (Site l) ℝ) (hS : Sᵀ = S)
    (f : Site l → ℝ) : f ⬝ᵥ ((S * A * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (A *ᵥ (S *ᵥ f)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS]

/-- `f·((cX)f) = c f·Xf`. -/
private theorem inv_smul_form (c : ℝ) (X : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((c • X) *ᵥ f) = c * (f ⬝ᵥ (X *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Circulant forms are monotone in the symbol. -/
private theorem inv_quad_mono (σ τ : Site l → ℝ) (h : ∀ k, σ k ≤ τ k) (f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) ≤ f ⬝ᵥ (inverse_circ τ *ᵥ f) := by
  rw [inv_quad, inv_quad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

/-- A circulant with nonnegative symbol is positive semidefinite. -/
private theorem inv_quad_nonneg (σ : Site l → ℝ) (h : ∀ k, 0 ≤ σ k) (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ (inverse_circ σ *ᵥ f) := by
  rw [inv_quad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (h k) (sq_nonneg _))

private theorem inv_constProj_sq :
    (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
  have hN : (Fintype.card (Site l) : ℝ) ≠ 0 := by
    rw [inv_card]; exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  ext a b
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- For symmetric `𝓛` with `𝓛1 = 0`: `K = 𝓛⁻¹` on `Π₀` is symmetric, and `K𝓛K = K` when
`𝓛 + Π` is invertible, `K𝓛K = 0` otherwise. -/
private theorem inv_Kd (L : Matrix (Site l) (Site l) ℝ) (hLs : ∀ a b, L b a = L a b)
    (hrow : ∀ a, ∑ b, L a b = 0) :
    (offConstInv L)ᵀ = offConstInv L ∧
      (IsUnit (L + constProj).det → offConstInv L * L * offConstInv L = offConstInv L) ∧
      (¬IsUnit (L + constProj).det → offConstInv L * L * offConstInv L = 0) := by
  have hT : Lᵀ = L := by ext a b; exact hLs a b
  have hPT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by ext a b; rfl
  have hLP : L * constProj = 0 := by
    ext a b
    simp only [constProj, Matrix.mul_apply, of_apply, ← Finset.sum_mul, hrow, zero_mul,
      Matrix.zero_apply]
  have hPL : constProj * L = 0 := by
    ext a b
    simp only [constProj, Matrix.mul_apply, of_apply, ← Finset.mul_sum, Matrix.zero_apply]
    rw [show ∑ c, L c b = ∑ c, L b c from Finset.sum_congr rfl fun c _ => hLs b c, hrow,
      mul_zero]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · unfold offConstInv
    rw [transpose_sub, transpose_nonsing_inv, transpose_add, hT, hPT]
  · set X := (L + constProj)⁻¹ with hX
    have h1 : X * (L + constProj) = 1 := nonsing_inv_mul _ h
    have h2 : (L + constProj) * X = 1 := mul_nonsing_inv _ h
    have hPX : constProj * X = constProj := by
      have e : constProj * (L + constProj) = constProj := by
        rw [Matrix.mul_add, hPL, zero_add, inv_constProj_sq]
      calc constProj * X = (constProj * (L + constProj)) * X := by rw [e]
        _ = constProj := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    have hXP : X * constProj = constProj := by
      have e : (L + constProj) * constProj = constProj := by
        rw [Matrix.add_mul, hLP, zero_add, inv_constProj_sq]
      calc X * constProj = X * ((L + constProj) * constProj) := by rw [e]
        _ = constProj := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    have hXL : X * L = 1 - constProj := by
      rw [Matrix.mul_add, hXP] at h1
      rw [← h1]; abel
    unfold offConstInv
    rw [← hX, Matrix.sub_mul, Matrix.sub_mul, hXL, hPL, Matrix.zero_mul, sub_zero,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hPX, inv_constProj_sq]
    abel
  · unfold offConstInv
    rw [nonsing_inv_apply_not_isUnit _ h, zero_sub, Matrix.neg_mul, Matrix.neg_mul, hPL,
      Matrix.zero_mul, neg_zero]

private theorem inv_var_real (d : RespData l) (f : Site l → ℝ) (x : Site l) :
    d.varAt (fun i => (f i : ℂ)) x = ∑ a, d.P x a * (f a - f x) ^ 2 := by
  simp only [RespData.varAt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `∑_x c_xV_x(f) = 2 f·𝓛f` under the Markov structure of (5.11). -/
private theorem inv_varsum (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, ‖d.C b a‖ = ‖d.C a b‖) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (f : Site l → ℝ) :
    ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x = 2 * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  have hT : ∀ a b, d.mass a * d.P a b = d.T0 a b := fun a b => by
    simp only [RespData.P, RespData.D, RespData.T0]
    have := (hc a).ne'
    have := (hc b).ne'
    have := hm.ne'
    field_simp
  have hTs : ∀ a b, d.T0 b a = d.T0 a b := fun a b => by simp only [RespData.T0, hsym a b]
  have hTr : ∀ a, ∑ b, d.T0 a b = d.mass a := fun a => by
    simp only [RespData.T0, ← Finset.sum_div, hrow a]
    field_simp
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) = (∑ x, d.mass x * f x ^ 2) - ∑ x, ∑ a, d.T0 x a * f x * f a := by
    simp only [RespData.Lap, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun x _ => by rw [mulVec_diagonal]; ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
  have e0 : ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x =
      ∑ x, ∑ a, d.T0 x a * (f a - f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inv_var_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, hT]
  have e1 : ∑ x, ∑ a, d.T0 x a * (f a - f x) ^ 2 = (∑ x, ∑ a, d.T0 x a * f a ^ 2) +
      (∑ x, ∑ a, d.T0 x a * f x ^ 2) - 2 * ∑ x, ∑ a, d.T0 x a * f x * f a := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ x, ∑ a, d.T0 x a * f a ^ 2 = ∑ x, d.mass x * f x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hTr a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hTs]
  have e3 : ∑ x, ∑ a, d.T0 x a * f x ^ 2 = ∑ x, d.mass x * f x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [← hTr x, Finset.sum_mul]
  rw [e0, e1, e2, e3, hL]
  ring

private theorem inv_re_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2

/-- `V_x(u) ≤ 4` for a test `|u| ≤ 1` and a stochastic row `P_x`. -/
private theorem inv_var_le (d : RespData l) (hP : ∀ x a, 0 ≤ d.P x a)
    (hP1 : ∀ x, ∑ a, d.P x a = 1) (u : Site l → ℝ) (hu : ∀ x, |u x| ≤ 1) (x : Site l) :
    d.varAt (fun i => (u i : ℂ)) x ≤ 4 := by
  rw [inv_var_real]
  calc ∑ a, d.P x a * (u a - u x) ^ 2 ≤ ∑ a, d.P x a * 4 := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hP x a)
        have h1 := abs_le.mp (hu a)
        have h2 := abs_le.mp (hu x)
        nlinarith
    _ = 4 := by rw [← Finset.sum_mul, hP1, one_mul]

/-- The noise `N_j` of (13.10) against a circulant `U = circ(σ)` with `σ ≤ B + ρ`:
`∑_j (N_jf)·U(N_jf) ≤ (BMK₁ + 8K₂ l⁻²∑ρ) ∑_x c_xV_x(f)`, from the two clauses of (13.10). -/
private theorem inv_noise (d : RespData l) (N : Site l → Matrix (Site l) (Site l) ℂ)
    (hNs : ∀ j, ((N j).map Complex.re)ᵀ = (N j).map Complex.re)
    (σ ρ : Site l → ℝ) (B M K1 K2 : ℝ) (hB : 0 ≤ B) (hM : ∀ x, d.mass x ≤ M)
    (hc : ∀ x, 0 < d.mass x) (hK2 : 0 ≤ K2) (hρ : ∀ k, 0 ≤ ρ k) (hσ : ∀ k, σ k ≤ B + ρ k)
    (hP : ∀ x a, 0 ≤ d.P x a) (hP1 : ∀ x, ∑ a, d.P x a = 1)
    (h1 : ∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        K1 * d.varAt (fun i => (f i : ℂ)) x)
    (h2 : ∀ f h : Site l → ℝ,
      ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        K2 * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x * d.varAt (fun i => (h i : ℂ)) x)
    (f : Site l → ℝ) :
    f ⬝ᵥ ((∑ j, (N j).map Complex.re * inverse_circ σ * (N j).map Complex.re) *ᵥ f) ≤
      (B * M * K1 + 8 * K2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k)) *
        ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x := by
  set S := ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x with hSdef
  have hV : ∀ (u : Site l → ℝ) x, 0 ≤ d.varAt (fun i => (u i : ℂ)) x := fun u x => by
    rw [inv_var_real]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hP x a) (sq_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (hV f x)
  set g : Site l → Site l → ℝ := fun j => (N j).map Complex.re *ᵥ f with hg
  have hgre : ∀ j x, g j x = ((N j *ᵥ fun i => (f i : ℂ)) x).re := fun j x => by
    simp only [hg, mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_mul_ofReal]
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  set gh : Site l → Site l → ℂ := fun j k => ∑ x, (g j x : ℂ) * phase l k x with hgh
  -- the form of one term
  have hterm : ∀ j, (g j) ⬝ᵥ (inverse_circ σ *ᵥ g j) ≤
      B * (∑ x, g j x ^ 2) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ‖gh j k‖ ^ 2 := fun j => by
    rw [inv_quad]
    have hp := inv_parseval (g j)
    calc ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (g j x : ℂ) * phase l k x‖ ^ 2 ≤
          ((l : ℝ) ^ 2)⁻¹ * ∑ k, (B + ρ k) * ‖gh j k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (hσ k) (sq_nonneg _)
      _ = B * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖gh j k‖ ^ 2) +
          ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ‖gh j k‖ ^ 2 := by
          simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = _ := by
          rw [show ∑ k, ‖gh j k‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, g j x ^ 2 from hp,
            ← mul_assoc ((l : ℝ) ^ 2)⁻¹, inv_mul_cancel₀ hl2.ne', one_mul]
  -- the local clause
  have hloc : ∑ j, ∑ x, g j x ^ 2 ≤ M * K1 * S := by
    rw [Finset.sum_comm, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hcx := hc x
    have hK := h1 f x
    have hL0 : 0 ≤ ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have e : ∀ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x‖ ^ 2 =
        d.mass x ^ 2 * ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 := fun j => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcx.le, div_pow]
      field_simp
    calc ∑ j, g j x ^ 2 ≤ ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => by rw [hgre]; exact inv_re_sq _
      _ = d.mass x ^ 2 * ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => e j
      _ ≤ d.mass x ^ 2 * (K1 * d.varAt (fun i => (f i : ℂ)) x) :=
          mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ ≤ M * K1 * (d.mass x * d.varAt (fun i => (f i : ℂ)) x) := by
          have hKV : 0 ≤ K1 * d.varAt (fun i => (f i : ℂ)) x := hL0.trans hK
          have := mul_le_mul_of_nonneg_right (hM x) (mul_nonneg hcx.le hKV)
          nlinarith
  -- the pairing clause, one frequency at a time
  have hpair : ∀ u : Site l → ℝ, (∀ x, |u x| ≤ 1) →
      ∑ j, (∑ x, g j x * u x) ^ 2 ≤ 4 * K2 * S := fun u hu => by
    have e : ∀ j, ∑ x, g j x * u x =
        ((fun i => (u i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (f i : ℂ))).re := fun j => by
      simp only [dotProduct, Complex.re_sum, Complex.re_ofReal_mul, hgre]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    calc ∑ j, (∑ x, g j x * u x) ^ 2 ≤
          ∑ j, ‖(fun i => (u i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (f i : ℂ))‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => by rw [e]; exact inv_re_sq _
      _ ≤ K2 * ∑ x, d.mass x * d.varAt (fun i => (u i : ℂ)) x *
          d.varAt (fun i => (f i : ℂ)) x := h2 u f
      _ ≤ K2 * ∑ x, d.mass x * 4 * d.varAt (fun i => (f i : ℂ)) x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hK2
          have := inv_var_le d hP hP1 u hu x
          have := hc x
          have := hV f x
          gcongr
      _ = 4 * K2 * S := by
          rw [hSdef, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hfreq : ∀ k, ∑ j, ‖gh j k‖ ^ 2 ≤ 8 * K2 * S := fun k => by
    have hR := hpair (fun x => (phase l k x).re) fun x =>
      (Complex.abs_re_le_norm _).trans (inv_phase_norm k x).le
    have hI := hpair (fun x => (phase l k x).im) fun x =>
      (Complex.abs_im_le_norm _).trans (inv_phase_norm k x).le
    have e : ∀ j, ‖gh j k‖ ^ 2 = (∑ x, g j x * (phase l k x).re) ^ 2 +
        (∑ x, g j x * (phase l k x).im) ^ 2 := fun j => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [hgh, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      ring
    simp only [e, Finset.sum_add_distrib]
    linarith
  -- assembly
  have hsum : f ⬝ᵥ ((∑ j, (N j).map Complex.re * inverse_circ σ * (N j).map Complex.re) *ᵥ f) =
      ∑ j, (g j) ⬝ᵥ (inverse_circ σ *ᵥ g j) := by
    rw [sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ => inv_sandwich _ _ (hNs j) f
  rw [hsum]
  calc ∑ j, (g j) ⬝ᵥ (inverse_circ σ *ᵥ g j) ≤
        ∑ j, (B * (∑ x, g j x ^ 2) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ‖gh j k‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = B * (∑ j, ∑ x, g j x ^ 2) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ∑ j, ‖gh j k‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ B * (M * K1 * S) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * (8 * K2 * S) := by
        gcongr with k
        · exact hρ k
        · exact hfreq k
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- `a₀⁻¹ ≤ (Y/c)(1 + v⁻²)` at `ξ ≠ 0` from the two lower bounds of (12.2), `v = |ξ|/η`. -/
private theorem inv_Ainv (cg Y M η fn a : ℝ) (hcg : 0 < cg) (hY : 1 ≤ Y) (hη : 0 < η)
    (hfn : 0 < fn) (hg1 : fn / η ≤ M → cg * Real.log (1 + (fn / η) ^ 2) / Y ≤ a)
    (hg2 : M < fn / η → cg ≤ a) : 0 < a ∧ a⁻¹ ≤ Y / cg * (1 + η ^ 2 / fn ^ 2) := by
  have hv : 0 < fn / η := div_pos hfn hη
  have hv2 : η ^ 2 / fn ^ 2 = ((fn / η) ^ 2)⁻¹ := by field_simp
  rw [hv2]
  set v := fn / η
  have hY0 : 0 < Y := by linarith
  by_cases h : v ≤ M
  · have hA := hg1 h
    have hlg := inv_log_ge (v ^ 2) (sq_nonneg _)
    have hq : 0 < v ^ 2 / (1 + v ^ 2) := by positivity
    have hlow : cg * (v ^ 2 / (1 + v ^ 2)) / Y ≤ a := le_trans (by gcongr) hA
    have ha : 0 < a := lt_of_lt_of_le (by positivity) hlow
    refine ⟨ha, ?_⟩
    rw [inv_le_comm₀ ha (by positivity)]
    calc (Y / cg * (1 + (v ^ 2)⁻¹))⁻¹ = cg * (v ^ 2 / (1 + v ^ 2)) / Y := by
          field_simp
          ring
      _ ≤ a := hlow
  · push Not at h
    have hA := hg2 h
    have ha : 0 < a := lt_of_lt_of_le hcg hA
    refine ⟨ha, ?_⟩
    have hi : 0 ≤ (v ^ 2)⁻¹ := by positivity
    calc a⁻¹ ≤ cg⁻¹ := inv_anti₀ hcg hA
      _ = 1 / cg * 1 := by ring
      _ ≤ Y / cg * (1 + (v ^ 2)⁻¹) := by gcongr; linarith

/-- The symbol of `U_s` off zero: `(c₀a₀)⁻¹ + c₀⁻¹(e^s − 1) ≤ (1 + 1/c)e^s/c₀ + 1_B(c₀a₀)⁻¹`,
where `a₀ ≥ c` off the ball `B`. -/
private theorem inv_usym_le (c₀ cg s a : ℝ) (hc₀ : 0 < c₀) (hcg : 0 < cg) (hs : 0 ≤ s)
    (P : Prop) [Decidable P] (hP : ¬P → cg ≤ a) :
    (c₀ * a)⁻¹ + c₀⁻¹ * (Real.exp s - 1) ≤
      (1 + 1 / cg) * Real.exp s / c₀ + (if P then (c₀ * a)⁻¹ else 0) := by
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hc : 0 < c₀⁻¹ := inv_pos.mpr hc₀
  have h1 : c₀⁻¹ * (Real.exp s - 1) ≤ c₀⁻¹ * Real.exp s :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h2 : (1 + 1 / cg) * Real.exp s / c₀ = c₀⁻¹ * Real.exp s + c₀⁻¹ * (1 / cg * Real.exp s) := by
    field_simp
  split_ifs with h
  · have : 0 ≤ c₀⁻¹ * (1 / cg * Real.exp s) := by positivity
    linarith
  · have h3 : (c₀ * a)⁻¹ ≤ c₀⁻¹ * (1 / cg * Real.exp s) := by
      rw [mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      calc a⁻¹ ≤ cg⁻¹ := inv_anti₀ hcg (hP h)
        _ = 1 / cg * 1 := by ring
        _ ≤ 1 / cg * Real.exp s := by gcongr
    linarith

/-- The low frequencies of (13.13): `l⁻²∑_{0<|ξ|<𝔪^{−3/4}}(c₀a₀)⁻¹ ≤ 𝔪_K(2/c)𝔪^{−1/2}`, with
`c₀𝔪_K = Y²/𝔪`. -/
private theorem inv_low (𝔪 Y cg c₀ mm : ℝ) (A : Site l → ℝ) (h𝔪 : 1 ≤ 𝔪) (hY : 1 ≤ Y)
    (hcg : 0 < cg) (hc₀ : c₀ * mm = Y ^ 2 / 𝔪) (hc₀0 : 0 < c₀) (hmm : 0 < mm)
    (hA : ∀ k, k ≠ 0 → 0 < A k ∧ (A k)⁻¹ ≤ Y / cg * (1 + (1 / 𝔪 * Y) ^ 2 / freqNorm l k ^ 2))
    (hlog : Y * (2 + Real.log l) ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ)) :
    ((l : ℝ) ^ 2)⁻¹ * ∑ k, (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then (c₀ * A k)⁻¹
      else 0) ≤ mm * (2 / cg * 𝔪 ^ (-(1 / 2) : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hc₀inv : c₀⁻¹ = mm * 𝔪 / Y ^ 2 := by
    have h' : c₀ * mm * 𝔪 = Y ^ 2 := by rw [hc₀]; field_simp
    rw [eq_div_iff (by positivity), inv_mul_eq_iff_eq_mul₀ hc₀0.ne']
    linear_combination -h'
  have hterm : ∀ k, (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then (c₀ * A k)⁻¹ else 0) ≤
      mm * (𝔪 / (Y * cg)) * (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then 1 else 0) +
      mm * (Y / (𝔪 * cg)) * (if k ≠ 0 then (freqNorm l k ^ 2)⁻¹ else 0) := fun k => by
    by_cases hk : k = 0
    · simp [hk]
    have hfn := inv_freqNorm_pos k hk
    have hI : 0 ≤ mm * (Y / (𝔪 * cg)) * (freqNorm l k ^ 2)⁻¹ := by positivity
    by_cases hw : freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ)
    · simp only [ne_eq, hk, not_false_eq_true, true_and, hw, ↓reduceIte, mul_one]
      obtain ⟨hA0, hAi⟩ := hA k hk
      rw [mul_inv, hc₀inv]
      calc mm * 𝔪 / Y ^ 2 * (A k)⁻¹ ≤
            mm * 𝔪 / Y ^ 2 * (Y / cg * (1 + (1 / 𝔪 * Y) ^ 2 / freqNorm l k ^ 2)) :=
            mul_le_mul_of_nonneg_left hAi (by positivity)
        _ = _ := by field_simp
    · simp only [ne_eq, hk, not_false_eq_true, true_and, hw, ↓reduceIte, mul_zero, zero_add]
      exact hI
  have hcount := inv_count (l := l) (𝔪 ^ (-(3 / 4) : ℝ))
  have hinv := inv_sum_inv_sq (l := l)
  have hw2 : (𝔪 ^ (-(3 / 4) : ℝ)) ^ 2 * 𝔪 = 𝔪 ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le, ← Real.rpow_add_one h𝔪0.ne']
    norm_num
  have hh2 : 𝔪 ^ (1 / 2 : ℝ) / 𝔪 = 𝔪 ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_iff h𝔪0.ne', ← Real.rpow_add_one h𝔪0.ne']
    norm_num
  have hp : 0 < 𝔪 ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  calc ((l : ℝ) ^ 2)⁻¹ * ∑ k, (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then (c₀ * A k)⁻¹
        else 0) ≤ ((l : ℝ) ^ 2)⁻¹ * (mm * (𝔪 / (Y * cg)) * ((l : ℝ) ^ 2 *
          (𝔪 ^ (-(3 / 4) : ℝ)) ^ 2) + mm * (Y / (𝔪 * cg)) * ((l : ℝ) ^ 2 *
          (2 + Real.log l) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
    _ = mm * (1 / (Y * cg) * ((𝔪 ^ (-(3 / 4) : ℝ)) ^ 2 * 𝔪) +
          1 / cg * (Y * (2 + Real.log l) ^ 2) / 𝔪) := by
        field_simp
    _ ≤ mm * (1 / cg * 𝔪 ^ (-(1 / 2) : ℝ) + 1 / cg * 𝔪 ^ (1 / 2 : ℝ) / 𝔪) := by
        rw [hw2]
        have hA1 : 1 / (Y * cg) ≤ 1 / cg := one_div_le_one_div_of_le hcg (by nlinarith)
        have hB1 : 1 / cg * (Y * (2 + Real.log l) ^ 2) / 𝔪 ≤ 1 / cg * 𝔪 ^ (1 / 2 : ℝ) / 𝔪 := by
          gcongr
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hA1 hp.le) hB1)
          hmm.le
    _ = mm * (2 / cg * 𝔪 ^ (-(1 / 2) : ℝ)) := by
        rw [mul_div_assoc, hh2]; ring

/-- The polylogarithmic loss: `Y(2 + log l)² ≤ 𝔪^{1/2}` for `l ≤ 𝔪^{C_L}`, `Y ≤ log 𝔪` and
`1728(2 + |C_L|)² ≤ 𝔪^{1/4}`. -/
private theorem inv_polylog (𝔪 Y CL : ℝ) (l : ℕ) [NeZero l] (h𝔪 : 1 ≤ 𝔪) (hl : (l : ℝ) ≤ 𝔪 ^ CL)
    (hYl : Y ≤ Real.log 𝔪) (hlog1 : 1 ≤ Real.log 𝔪)
    (hbig : 1728 * (2 + |CL|) ^ 2 ≤ 𝔪 ^ (1 / 4 : ℝ)) :
    Y * (2 + Real.log l) ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hll0 : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hll : Real.log l ≤ |CL| * Real.log 𝔪 := by
    calc Real.log l ≤ Real.log (𝔪 ^ CL) := Real.log_le_log (by linarith) hl
      _ = CL * Real.log 𝔪 := Real.log_rpow h𝔪0 CL
      _ ≤ |CL| * Real.log 𝔪 := by gcongr; exact le_abs_self CL
  have h2 : 2 + Real.log l ≤ (2 + |CL|) * Real.log 𝔪 := by nlinarith
  have h3 : Real.log 𝔪 ≤ 12 * 𝔪 ^ (1 / 12 : ℝ) := by
    have := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 12 by norm_num)
    linarith [show 𝔪 ^ (1 / 12 : ℝ) / (1 / 12) = 12 * 𝔪 ^ (1 / 12 : ℝ) by ring]
  have h4 : Real.log 𝔪 ^ 3 ≤ 1728 * 𝔪 ^ (1 / 4 : ℝ) := by
    calc Real.log 𝔪 ^ 3 ≤ (12 * 𝔪 ^ (1 / 12 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) h3 3
      _ = 1728 * 𝔪 ^ (1 / 4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (𝔪 ^ (1 / 12 : ℝ)), ← Real.rpow_mul h𝔪0.le]
          norm_num
  have e : 𝔪 ^ (1 / 4 : ℝ) * 𝔪 ^ (1 / 4 : ℝ) = 𝔪 ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add h𝔪0]; norm_num
  have hq : 0 ≤ (2 + |CL|) ^ 2 := sq_nonneg _
  calc Y * (2 + Real.log l) ^ 2 ≤ Real.log 𝔪 * ((2 + |CL|) * Real.log 𝔪) ^ 2 := by
        gcongr
    _ = (2 + |CL|) ^ 2 * Real.log 𝔪 ^ 3 := by ring
    _ ≤ (2 + |CL|) ^ 2 * (1728 * 𝔪 ^ (1 / 4 : ℝ)) := by gcongr
    _ = (1728 * (2 + |CL|) ^ 2) * 𝔪 ^ (1 / 4 : ℝ) := by ring
    _ ≤ 𝔪 ^ (1 / 4 : ℝ) * 𝔪 ^ (1 / 4 : ℝ) := by
        gcongr
    _ = _ := e

/-! ### The inverse bound along a base branch -/

/-- (13.13) [cl:inverse] and the bracket of (13.14) [cl:primitive] for a real symmetric base,
against the free reference (the base form of `cl_inverse`). -/
theorem cl_inverse' (C₀ a cg Cg aE CL : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hcg : 0 < cg)
    (haE : 0 < aE) : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
      BranchState' H0 E (1 / 𝔪) m.im a C₀ 𝔪 ν U p → 0 ≤ p.2 →
    let d := baseBranch H0 E (1 / 𝔪) m.im ν p
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ε := d.J 0 / d.m
    let Kd := offConstInv d.Lap
    let Nr : Site l → Matrix (Site l) (Site l) ℝ := fun j =>
      (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
    LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ p.2) Kd → LoewnerLe Kd ((2 : ℝ) • refU d0.Lap c₀ p.2) →
    LoewnerLe (∑ j, Nr j * refU d0.Lap c₀ p.2 * Nr j)
        ((C * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • d.Lap) ∧
      ∀ r : ℝ, p.2 ≤ r → LoewnerLe (Kd * refL d0.Lap c₀ r * Kd) ((2 : ℝ) • Kd) →
        LoewnerLe (∑ j, (Kd * Nr j * Kd) * refL d0.Lap c₀ r * (Kd * Nr j * Kd))
          ((C * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • refU d0.Lap c₀ r) := by
  obtain ⟨Cr, hCr, hrow⟩ := cl_row' C₀ a hC₀ ha
  obtain ⟨𝔪Y, -, hYs⟩ := inv_Y aE haE
  obtain ⟨𝔪₁, h𝔪₁⟩ := inv_mbig (max (max 0 (max 1 (Real.log 16))) (4 * Real.pi * |1| / min aE 1))
  obtain ⟨𝔪₂, h𝔪₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (y := 1 / 4) (by norm_num)).eventually_ge_atTop (1728 * (2 + |CL|) ^ 2))
  set C₁ : ℝ := 8 * (1 + 1 / cg) * Cr + 32 * Cr / cg with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨8 * C₁, max (max 𝔪Y 𝔪₁) 𝔪₂, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap H0 ν U p hst hs0 d d0 c₀ ε Kd Nr hy _ hU2
  obtain ⟨h𝔪1, hK, hb1, -, -⟩ := h𝔪₁ 𝔪 ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  have hbig4 := h𝔪₂ 𝔪 ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hYlo, hYhi⟩ := hYs 𝔪 ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)) l hl E hE m hm
  obtain ⟨-, hlog1, hY1, hYlog⟩ := inv_scale aE 1 𝔪 m.im 0 haE hK hYlo hYhi
  have hY0 : 0 < m.im := by linarith
  obtain ⟨-, hc₀, -, hLap0⟩ := inv_free E (1 / 𝔪) hγ m hm
  have hc₀Y : c₀ = (1 / 𝔪) ^ 2 * m.im ^ 3 := hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀Y]; positivity
  -- the symbol `a₀`
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℝ,
      A = fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (inv_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by rw [hA]; simp only [inv_Phat_zero E (1 / 𝔪) hγ m hm, sub_self]
  have hgapk : ∀ k, (freqNorm l k / (1 / 𝔪 * m.im) ≤ 𝔪 ^ (0.0001 : ℝ) →
      cg * Real.log (1 + (freqNorm l k / (1 / 𝔪 * m.im)) ^ 2) / m.im ≤ A k) ∧
      (𝔪 ^ (0.0001 : ℝ) < freqNorm l k / (1 / 𝔪 * m.im) → cg ≤ A k) := fun k => by
    have h := hgap k
    simp only [hzim] at h
    rw [hA]
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  have hAinv : ∀ k, k ≠ 0 → 0 < A k ∧
      (A k)⁻¹ ≤ m.im / cg * (1 + (1 / 𝔪 * m.im) ^ 2 / freqNorm l k ^ 2) := fun k hk =>
    inv_Ainv cg m.im _ _ _ (A k) hcg hY1 (by positivity) (inv_freqNorm_pos k hk) (hgapk k).1
      (hgapk k).2
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => (hAinv k hk).1
  obtain ⟨hU, -⟩ := inv_ref A hAeven hA0 hApos c₀ hc₀pos p.2 hs0
  have hd0 : d0.Lap = inverse_circ (fun k => c₀ * A k) := by rw [hLap0, hA]
  -- the data at the state
  obtain ⟨hm'0, -, -, hrowC0⟩ := inv_branch hst
  have hm' : 0 < d.m := hm'0
  have hrowC : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x := hrowC0
  have hCs := inv_C_symm hst.1 E (1 / 𝔪) m.im ν p
  have hh : d.h = c₀ * Real.exp (-p.2) := by
    rw [hc₀Y]
    change m.im ^ 2 * remVar (1 / 𝔪) p.2 / (1 / (1 / 𝔪 * m.im)) = _
    unfold remVar
    field_simp
  have hdm : d.m = 1 / (1 / 𝔪 * m.im) := rfl
  have hcs0 : 0 < c₀ * Real.exp (-p.2) := mul_pos hc₀pos (Real.exp_pos _)
  have hc : ∀ x, 0 < d.mass x := fun x => by
    change 0 < d.h * d.y x ^ 2
    rw [hh]
    have := (hy x).1
    positivity
  have hM : ∀ x, d.mass x ≤ 4 * (c₀ * Real.exp (-p.2)) := fun x => by
    change d.h * d.y x ^ 2 ≤ _
    rw [hh]
    have h1 := (hy x).1
    have h2 := (hy x).2
    have : d.y x ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hP : ∀ x z, 0 ≤ d.P x z := fun x z => by
    simp only [RespData.P, RespData.D]
    have := hc x
    have := hc z
    positivity
  have hP1 : ∀ x, ∑ z, d.P x z = 1 := fun x => by
    have hx := (hc x).ne'
    have e : ∀ z, d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := fun z => by
      simp only [RespData.P, RespData.D]
      have := (hc z).ne'
      field_simp
    simp only [e, ← Finset.sum_div, hrowC x]
    exact div_self (mul_pos hm' (hc x)).ne'
  have hLs : ∀ x z, d.Lap z x = d.Lap x z := inv_Lap_symm d hCs
  have hLrow : ∀ x, ∑ z, d.Lap x z = 0 := fun x => by
    simp only [RespData.Lap, Matrix.sub_apply, of_apply, Finset.sum_sub_distrib, diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, RespData.T0, ← Finset.sum_div, hrowC x]
    rw [mul_div_cancel_left₀ _ hm'.ne', sub_self]
  have hvar := inv_varsum d hm' hc hCs hrowC
  have hV : ∀ (u : Site l → ℝ) x, 0 ≤ d.varAt (fun i => (u i : ℂ)) x := fun u x => by
    rw [inv_var_real]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hP x z) (sq_nonneg _)
  have hLpos : ∀ g : Site l → ℝ, 0 ≤ g ⬝ᵥ (d.Lap *ᵥ g) := fun g => by
    have := hvar g
    have : 0 ≤ ∑ x, d.mass x * d.varAt (fun i => (g i : ℂ)) x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (hV g x)
    linarith
  -- (13.10)
  obtain ⟨hr1, hr2⟩ := hrow l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst
  have hJ : 0 ≤ d.J 0 := by
    have h0 : 0 ≤ ∑ z, d.mass z * d.rho 0 z ^ (2 * 0) * d.D 0 z ^ 2 :=
      Finset.sum_nonneg fun z _ => by
        rw [mul_zero, pow_zero, mul_one]
        exact mul_nonneg (hc z).le (sq_nonneg _)
    exact h0.trans (le_ciSup (f := fun x => ∑ z, d.mass z * d.rho x z ^ (2 * 0) * d.D x z ^ 2)
      (Set.finite_range _).bddAbove 0)
  have hε : 0 ≤ ε := div_nonneg hJ hm'.le
  have hb2 : 0 ≤ ε ^ (2 / 3 : ℝ) + ε := add_nonneg (Real.rpow_nonneg hε _) hε
  have hw : 0 < 𝔪 ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
  -- the symbol of `U_s`
  set B : ℝ := (1 + 1 / cg) * Real.exp p.2 / c₀ with hB
  have hB0 : 0 ≤ B := by positivity
  set ρ : Site l → ℝ := fun k => if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then (c₀ * A k)⁻¹
    else 0 with hρ
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => by
    simp only [hρ]
    split_ifs with h
    · exact (inv_pos.mpr (mul_pos hc₀pos (hApos k h.1))).le
    · exact le_refl 0
  have hσ : ∀ k, (if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp p.2 - 1)) ≤ B + ρ k := by
    intro k
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      have := hρ0 k
      linarith
    · rw [ite_eq_right hk]
      refine inv_usym_le c₀ cg p.2 (A k) hc₀pos hcg hs0 _ fun hP' => ?_
      have hfn : 𝔪 ^ (-(3 / 4) : ℝ) ≤ freqNorm l k := by
        by_contra h
        exact hP' ⟨hk, not_le.mp h⟩
      exact (hgapk k).2 (inv_high 𝔪 m.im _ h𝔪1 hY0 hYlog (inv_big_high 𝔪 h𝔪1 hb1) hfn)
  have hc₀m : c₀ * d.m = m.im ^ 2 / 𝔪 := by
    rw [hc₀Y, hdm]
    field_simp
  have hlow := inv_low 𝔪 m.im cg c₀ d.m A h𝔪1 hY1 hcg hc₀m hc₀pos hm' hAinv
    (inv_polylog 𝔪 m.im CL l h𝔪1 hlC hYlog hlog1 hbig4)
  -- (13.13)
  have hcl1 : ∀ g : Site l → ℝ, g ⬝ᵥ ((∑ j, Nr j * refU d0.Lap c₀ p.2 * Nr j) *ᵥ g) ≤
      C₁ * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ))) * (g ⬝ᵥ (d.Lap *ᵥ g)) := by
    intro g
    have hN := inv_noise d (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p)
      (fun j => inv_Nr_symm hst.1 _ _ _ _ _ j) _ ρ B (4 * (c₀ * Real.exp (-p.2)))
      (Cr * (ε ^ (2 / 3 : ℝ) + ε)) (Cr / d.m) hB0 hM hc (div_nonneg hCr.le hm'.le) hρ0 hσ hP
      hP1 hr1 hr2 g
    rw [hvar g] at hN
    have e : refU d0.Lap c₀ p.2 = inverse_circ (fun k => if k = 0 then 0 else
        (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp p.2 - 1)) := by rw [hd0, hU]
    rw [e]
    refine le_trans hN ?_
    have hBM : B * (4 * (c₀ * Real.exp (-p.2))) = 4 * (1 + 1 / cg) := by
      rw [hB, Real.exp_neg]
      field_simp
    have hK2 : 8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤
        16 * Cr / cg * 𝔪 ^ (-(1 / 2 : ℝ)) := by
      calc 8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤
            8 * (Cr / d.m) * (d.m * (2 / cg * 𝔪 ^ (-(1 / 2) : ℝ))) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = 16 * Cr / cg * 𝔪 ^ (-(1 / 2 : ℝ)) := by
            field_simp
            ring
    have hcoef : B * (4 * (c₀ * Real.exp (-p.2))) * (Cr * (ε ^ (2 / 3 : ℝ) + ε)) +
        8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤
        4 * (1 + 1 / cg) * Cr * (ε ^ (2 / 3 : ℝ) + ε) + 16 * Cr / cg * 𝔪 ^ (-(1 / 2 : ℝ)) := by
      rw [hBM]
      linarith
    have hC : 2 * (4 * (1 + 1 / cg) * Cr * (ε ^ (2 / 3 : ℝ) + ε) +
        16 * Cr / cg * 𝔪 ^ (-(1 / 2 : ℝ))) ≤ C₁ * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ))) := by
      have h1 : 0 ≤ 32 * Cr / cg * (ε ^ (2 / 3 : ℝ) + ε) := by positivity
      have h2 : 0 ≤ 8 * (1 + 1 / cg) * Cr * 𝔪 ^ (-(1 / 2 : ℝ)) := by positivity
      have e : C₁ * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ))) -
          2 * (4 * (1 + 1 / cg) * Cr * (ε ^ (2 / 3 : ℝ) + ε) +
            16 * Cr / cg * 𝔪 ^ (-(1 / 2 : ℝ))) = 32 * Cr / cg * (ε ^ (2 / 3 : ℝ) + ε) +
          8 * (1 + 1 / cg) * Cr * 𝔪 ^ (-(1 / 2 : ℝ)) := by
        rw [hC₁]; ring
      linarith
    have hg := hLpos g
    calc (B * (4 * (c₀ * Real.exp (-p.2))) * (Cr * (ε ^ (2 / 3 : ℝ) + ε)) +
          8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k)) * (2 * (g ⬝ᵥ (d.Lap *ᵥ g))) ≤
          (4 * (1 + 1 / cg) * Cr * (ε ^ (2 / 3 : ℝ) + ε) + 16 * Cr / cg * 𝔪 ^ (-(1 / 2 : ℝ))) *
            (2 * (g ⬝ᵥ (d.Lap *ᵥ g))) := mul_le_mul_of_nonneg_right hcoef (by linarith)
      _ = 2 * (4 * (1 + 1 / cg) * Cr * (ε ^ (2 / 3 : ℝ) + ε) +
            16 * Cr / cg * 𝔪 ^ (-(1 / 2 : ℝ))) * (g ⬝ᵥ (d.Lap *ᵥ g)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hg
  have hbC : 0 ≤ C₁ * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ))) := by positivity
  refine ⟨fun g => ?_, fun r hr hKL f => ?_⟩
  · rw [inv_smul_form]
    have := hcl1 g
    have := hLpos g
    nlinarith
  -- (13.14)
  obtain ⟨hUr, -⟩ := inv_ref A hAeven hA0 hApos c₀ hc₀pos r (hs0.trans hr)
  have hUsr : ∀ g : Site l → ℝ, g ⬝ᵥ (refU d0.Lap c₀ p.2 *ᵥ g) ≤
      g ⬝ᵥ (refU d0.Lap c₀ r *ᵥ g) := fun g => by
    rw [hd0, hU, hUr]
    refine inv_quad_mono _ _ (fun k => ?_) g
    split_ifs
    · exact le_refl 0
    · have h1 : Real.exp p.2 ≤ Real.exp r := Real.exp_le_exp.mpr hr
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) (inv_pos.mpr hc₀pos).le
      linarith
  have hUr0 : ∀ g : Site l → ℝ, 0 ≤ g ⬝ᵥ (refU d0.Lap c₀ r *ᵥ g) := fun g => by
    rw [hd0, hUr]
    refine inv_quad_nonneg _ (fun k => ?_) g
    split_ifs with hk
    · exact le_refl 0
    · have := (inv_pos.mpr (mul_pos hc₀pos (hApos k hk))).le
      have : 0 ≤ c₀⁻¹ * (Real.exp r - 1) :=
        mul_nonneg (inv_pos.mpr hc₀pos).le (by linarith [Real.one_le_exp (hs0.trans hr)])
      linarith
  have hKd : Kd = offConstInv d.Lap := rfl
  obtain ⟨hKs, hKinv, hKsing⟩ := inv_Kd d.Lap hLs hLrow
  rw [← hKd] at hKs hKinv hKsing
  have hNs : ∀ j, (Nr j)ᵀ = Nr j := fun j => inv_Nr_symm hst.1 _ _ _ _ _ j
  have hKLK : f ⬝ᵥ ((Kd * d.Lap * Kd) *ᵥ f) ≤ 2 * (f ⬝ᵥ (refU d0.Lap c₀ r *ᵥ f)) := by
    by_cases h : IsUnit (d.Lap + constProj).det
    · rw [hKinv h]
      have := hU2 f
      rw [inv_smul_form] at this
      linarith [hUsr f]
    · rw [hKsing h, zero_mulVec, dotProduct_zero]
      linarith [hUr0 f]
  have hj : ∀ j, f ⬝ᵥ (((Kd * Nr j * Kd) * refL d0.Lap c₀ r * (Kd * Nr j * Kd)) *ᵥ f) ≤
      4 * ((Kd *ᵥ f) ⬝ᵥ ((Nr j * refU d0.Lap c₀ p.2 * Nr j) *ᵥ (Kd *ᵥ f))) := fun j => by
    have hMs : (Kd * Nr j * Kd)ᵀ = Kd * Nr j * Kd := by
      rw [transpose_mul, transpose_mul, hKs, hNs j, Matrix.mul_assoc]
    have e : (Kd * Nr j * Kd) *ᵥ f = Kd *ᵥ (Nr j *ᵥ (Kd *ᵥ f)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    rw [inv_sandwich _ _ hMs, e, ← inv_sandwich Kd (refL d0.Lap c₀ r) hKs,
      inv_sandwich (Nr j) _ (hNs j)]
    have h1 := hKL (Nr j *ᵥ (Kd *ᵥ f))
    rw [inv_smul_form] at h1
    have h2 := hU2 (Nr j *ᵥ (Kd *ᵥ f))
    rw [inv_smul_form] at h2
    linarith
  rw [sum_mulVec, dotProduct_sum, inv_smul_form]
  have hq := hcl1 (Kd *ᵥ f)
  rw [← inv_sandwich Kd d.Lap hKs] at hq
  have hsum : ∑ j, 4 * ((Kd *ᵥ f) ⬝ᵥ ((Nr j * refU d0.Lap c₀ p.2 * Nr j) *ᵥ (Kd *ᵥ f))) =
      4 * ((Kd *ᵥ f) ⬝ᵥ ((∑ j, Nr j * refU d0.Lap c₀ p.2 * Nr j) *ᵥ (Kd *ᵥ f))) := by
    rw [← Finset.mul_sum, sum_mulVec, dotProduct_sum]
  calc ∑ j, f ⬝ᵥ (((Kd * Nr j * Kd) * refL d0.Lap c₀ r * (Kd * Nr j * Kd)) *ᵥ f) ≤
        ∑ j, 4 * ((Kd *ᵥ f) ⬝ᵥ ((Nr j * refU d0.Lap c₀ p.2 * Nr j) *ᵥ (Kd *ᵥ f))) :=
        Finset.sum_le_sum fun j _ => hj j
    _ ≤ 4 * (C₁ * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ))) *
          (f ⬝ᵥ ((Kd * d.Lap * Kd) *ᵥ f))) := by
        rw [hsum]; linarith
    _ ≤ 4 * (C₁ * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ))) *
          (2 * (f ⬝ᵥ (refU d0.Lap c₀ r *ᵥ f)))) := by
        gcongr
    _ = _ := by ring

end Anderson2D.Stage
