module

public import Anderson2D.Evol.Inverse
public import Anderson2D.Spatial.CellGrid

/-!
# Cell masses and heat-kernel bounds along the evolution

The cell bounds (13.40) and the lazy heat-kernel bounds (13.41) of §13.9 at a state on the
event of the comparison with the reference evolution.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The lazy operator `𝖯 = (I + 𝒫_r)/2` of §13.9. -/
def lazyP (P : Matrix (Site l) (Site l) ℝ) : Matrix (Site l) (Site l) ℝ := (1 / 2 : ℝ) • (1 + P)

/-! ### Circulant matrices, the free data and the reference flow -/

private theorem sm_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem sm_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem sm_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem sm_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem sm_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem sm_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem sm_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem sm_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem sm_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [sm_phase_negk, sm_phase_neg]
      _ = phase l x (k + -k') := by
          rw [sm_phase_comm k, sm_phase_comm (-k'), sm_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, sm_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem sm_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, sm_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem sm_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, sm_phase_add, sm_phase_neg]

private theorem sm_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    sm_phase_neg]

private theorem sm_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← sm_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, sm_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem sm_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [sm_ker_real σ hσ, sm_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem sm_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem sm_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, sm_circ_map σ hσ, sm_circ_map τ hτ, sm_circ_map _ (sm_even_mul hσ hτ)]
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
          rw [sm_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem sm_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => sm_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem sm_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem sm_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), sm_card,
    sm_Nc]
  simp only [↓reduceIte, sm_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem sm_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem sm_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem sm_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := sm_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem sm_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [sm_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (sm_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem sm_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, sm_constProj, ← hδ, ← sm_circ_add, sm_circ_inv _ hse hs, ← sm_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem sm_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, sm_constProj, ← sm_circ_one, ← sm_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem sm_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem sm_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, sm_ker_sub, Finset.sum_mul]
    rw [sm_sum3]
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

private theorem sm_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [sm_phase_negk, dispersion_neg]

private theorem sm_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← sm_F_neg z (a - b)]
  simp [freeKernel]

private theorem sm_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← sm_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [sm_F_neg]

private theorem sm_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := sm_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, sm_phase_negk, sm_phase_neg]
  rw [h2, Complex.conj_re]

private theorem sm_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← sm_phase_add, sm_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), sm_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem sm_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, sm_Phat_real, sm_Phat_inv, Complex.ofReal_re]
  rw [sm_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem sm_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, sm_circ_smul, sm_circ_sub, sm_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, sm_circ_Phat, RespData.Lap, Matrix.sub_apply,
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
private theorem sm_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, sm_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), sm_offConst, ← sm_circ_smul,
      ← sm_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, sm_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity


private theorem sm_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem sm_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases sm_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem sm_sum_val (F : ℕ → ℝ) : ∑ j : ZMod l, F j.val = ∑ d ∈ Finset.range l, F d := by
  obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  subst hn
  exact Fin.sum_univ_eq_sum_range F (n + 1)

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem sm_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases sm_cd_eq j with e | e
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

/-- `#{k ≠ 0 : |ξ_k| < w} ≤ l²w²`. -/
private theorem sm_count (w : ℝ) :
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
      exact hk (Prod.ext (sm_cd_zero _ h.1) (sm_cd_zero _ h.2))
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
  have h1 := sm_count_cd (l := l) R (by linarith)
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

/-- Lemma 2 in the window: `(a′log 𝔪 + log 8)/(4π) ≤ Y ≤ 3(log 16 + log 𝔪)/(4π)`,
`a′ = min(a_E, 1)`. -/
private theorem sm_Y (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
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
private theorem sm_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := sm_quad (fun _ => (1 : ℝ)) f
  rw [sm_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (sm_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem sm_hat_le (f : Site l → ℝ) (k : Site l) :
    ‖∑ x, (f x : ℂ) * phase l k x‖ ≤ ∑ x, |f x| := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, sm_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem sm_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (sm_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (sm_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem sm_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [sm_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, sm_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- `log(1 + t) ≥ t/(1 + t)`. -/
private theorem sm_log_ge (t : ℝ) (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + t) (by linarith)
  have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  linarith


/-! ### Distances on the cyclic factors -/

omit [NeZero l] in
private theorem sm_cd_sub (x y : ZMod l) : cyclicDist x y = cyclicDist (x - y) 0 := by
  simp only [cyclicDist, sub_zero, zero_sub, neg_sub]

omit [NeZero l] in
private theorem sm_cd_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

omit [NeZero l] in
private theorem sm_cd_int (z : ℤ) : cyclicDist ((z : ZMod l)) 0 ≤ z.natAbs := by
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
private theorem sm_cd_lift (x : ZMod l) :
    ∃ z : ℤ, (z : ZMod l) = x ∧ z.natAbs = cyclicDist x 0 := by
  rcases sm_cd_eq x with h | h
  · exact ⟨(cyclicDist x 0 : ℤ), by rw [Int.cast_natCast]; exact h.symm, Int.natAbs_natCast _⟩
  · exact ⟨-(cyclicDist x 0 : ℤ), by rw [Int.cast_neg, Int.cast_natCast]; exact h.symm,
      by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

private theorem sm_cd_add (x y : ZMod l) :
    cyclicDist (x + y) 0 ≤ cyclicDist x 0 + cyclicDist y 0 := by
  obtain ⟨zx, hx, hzx⟩ := sm_cd_lift x
  obtain ⟨zy, hy, hzy⟩ := sm_cd_lift y
  have h := sm_cd_int (l := l) (zx + zy)
  rw [Int.cast_add, hx, hy] at h
  exact h.trans ((Int.natAbs_add_le _ _).trans (by rw [hzx, hzy]))

private theorem sm_cd_tri (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  rw [sm_cd_sub x z, sm_cd_sub x y, sm_cd_sub y z]
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact sm_cd_add _ _

/-- Two points of one arc of length `len` are at cyclic distance `< len`. -/
private theorem sm_arc_dist (a x y : ZMod l) (len : ℕ) (hx : (x - a).val < len)
    (hy : (y - a).val < len) : cyclicDist x y + 1 ≤ len := by
  set u := (x - a).val with hu
  set v := (y - a).val with hv
  have hxu : x - a = (u : ZMod l) := (ZMod.natCast_zmod_val (x - a)).symm
  have hyv : y - a = (v : ZMod l) := (ZMod.natCast_zmod_val (y - a)).symm
  rcases le_total v u with h | h
  · have e : x - y = ((u - v : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← hxu, ← hyv]; ring
    have := sm_cd_int (l := l) ((u - v : ℕ) : ℤ)
    rw [Int.cast_natCast, Int.natAbs_natCast, ← e, ← sm_cd_sub] at this
    omega
  · have e : y - x = ((v - u : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← hxu, ← hyv]; ring
    have := sm_cd_int (l := l) ((v - u : ℕ) : ℤ)
    rw [Int.cast_natCast, Int.natAbs_natCast, ← e, ← sm_cd_sub, sm_cd_comm] at this
    omega


/-! ### Characters and translations -/

private theorem sm_char_int (z : ℤ) :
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

private theorem sm_char_norm (x : ZMod l) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

/-- `|1 − e^{ip_k·h}|² ≤ 2R²|ξ_k|²` when both coordinates of `h` have cyclic norm `≤ R`. -/
private theorem sm_phase_le (k h : Site l) (R : ℝ) (h1 : (cyclicDist h.1 0 : ℝ) ≤ R)
    (h2 : (cyclicDist h.2 0 : ℝ) ≤ R) :
    ‖1 - phase l k h‖ ^ 2 ≤ 2 * R ^ 2 * freqNorm l k ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  obtain ⟨zk1, hk1, ek1⟩ := sm_cd_lift k.1
  obtain ⟨zk2, hk2, ek2⟩ := sm_cd_lift k.2
  obtain ⟨zh1, hh1, eh1⟩ := sm_cd_lift h.1
  obtain ⟨zh2, hh2, eh2⟩ := sm_cd_lift h.2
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
  have b1 := sm_char_int (l := l) (zk1 * zh1)
  have b2 := sm_char_int (l := l) (zk2 * zh2)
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
    rw [norm_mul, sm_char_norm, one_mul]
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

private theorem sm_phase_two (k h : Site l) : ‖1 - phase l k h‖ ^ 2 ≤ 4 := by
  have : ‖1 - phase l k h‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, sm_phase_norm]; norm_num
  have h0 := norm_nonneg (1 - phase l k h)
  nlinarith

/-- The Fourier transform of `f − f(· − h)` is `(1 − e^{ip_k·h})f̂`. -/
private theorem sm_shift_hat (f : Site l → ℝ) (h k : Site l) :
    ∑ a, (((f a - f (a - h) : ℝ)) : ℂ) * phase l k a =
      (1 - phase l k h) * ∑ a, (f a : ℂ) * phase l k a := by
  have e : ∑ a, (f (a - h) : ℂ) * phase l k a = phase l k h * ∑ a, (f a : ℂ) * phase l k a := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun a => ?_
    have : phase l k a = phase l k (a - h) * phase l k h := by
      rw [← sm_phase_add, sub_add_cancel]
    simp only [Equiv.subRight_apply, this]
    ring
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, e]
  ring

/-- `∑_a (f_a − f_{a−h})² = l⁻² ∑_k |1 − e^{ip_k·h}|² |f̂_k|²`. -/
private theorem sm_shift_sq (f : Site l → ℝ) (h : Site l) :
    ∑ a, (f a - f (a - h)) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖1 - phase l k h‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hp := sm_parseval (fun a => f a - f (a - h))
  simp only [sm_shift_hat, norm_mul, mul_pow] at hp
  rw [hp, ← mul_assoc, inv_mul_cancel₀ (sm_l2 (l := l)).ne', one_mul]


/-! ### The local pair sum -/

omit [NeZero l] in
private theorem sm_td_sub (a b : Site l) : torusDist a b = torusDist (a - b) 0 := by
  simp only [torusDist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  rw [sm_cd_sub a.1, sm_cd_sub a.2]

/-- `#{h : |h|_∞ ≤ R} ≤ 4(R + 1)²`. -/
private theorem sm_ball_count (R : ℝ) (hR : 0 ≤ R) :
    ∑ h : Site l, (if (torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 4 * (R + 1) ^ 2 := by
  have hle : ∀ h : Site l, (if (torusDist h 0 : ℝ) ≤ R then (1 : ℝ) else 0) =
      (if (cyclicDist h.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (cyclicDist h.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := by
    intro h
    simp only [torusDist, Prod.fst_zero, Prod.snd_zero, Nat.cast_max, max_le_iff]
    split_ifs <;> simp_all
  have h1 := sm_count_cd (l := l) R hR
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
private theorem sm_pair_le (R : ℝ) (hR : 0 ≤ R) (f : Site l → ℝ) :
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
    simp only [Equiv.subLeft_apply, sub_sub_cancel, hι, ← sm_td_sub, ite_mul, one_mul, zero_mul]
  have hh : ∀ h, ι h * ∑ a, (f a - f (a - h)) ^ 2 ≤ ι h * S := by
    intro h
    simp only [hι]
    split_ifs with hd
    · rw [one_mul, one_mul, sm_shift_sq, hS]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hd' : max (cyclicDist h.1 0 : ℝ) (cyclicDist h.2 0 : ℝ) ≤ R := by
        simpa [torusDist] using hd
      exact le_min (sm_phase_two k h)
        (sm_phase_le k h R ((le_max_left _ _).trans hd') ((le_max_right _ _).trans hd'))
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
    _ ≤ 4 * (R + 1) ^ 2 * S := mul_le_mul_of_nonneg_right (sm_ball_count R hR) hS0


/-! ### Cells of a comparable grid -/

/-- An arc `{a, …, a + len − 1}` with `len ≤ l` has `len` points. -/
private theorem sm_arc_card {k : ℕ} (cz : ZMod l → Fin k) (i : Fin k) (a : ZMod l) (len : ℕ)
    (hlen : len ≤ l) (hmem : ∀ t, cz t = i ↔ (t - a).val < len) :
    ∑ t : ZMod l, (if cz t = i then (1 : ℝ) else 0) = len := by
  have e1 : ∑ t : ZMod l, (if cz t = i then (1 : ℝ) else 0) =
      ∑ w : ZMod l, (if w.val < len then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ fun t => by simp only [Equiv.subRight_apply, hmem]
  rw [e1]
  refine (sm_sum_val (fun d => if d < len then (1 : ℝ) else 0)).trans ?_
  rw [Finset.sum_boole]
  have : (Finset.range l).filter (fun d => d < len) = Finset.range len := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

/-- Two points of one arc of a partition comparable to `ℓ` are at cyclic distance
`≤ κ₊ℓ − 1`. -/
private theorem sm_same_arc {k : ℕ} (cz : ZMod l → Fin k) (κm κp ℓ : ℝ)
    (h : ArcComparable cz κm κp ℓ) (x y : ZMod l) (hxy : cz x = cz y) :
    (cyclicDist x y : ℝ) + 1 ≤ κp * ℓ := by
  obtain ⟨a, len, -, -, hmem, -, hup⟩ := h (cz x)
  have hx := (hmem x).1 rfl
  have hy := (hmem y).1 hxy.symm
  have := sm_arc_dist a x y len hx hy
  have : ((cyclicDist x y + 1 : ℕ) : ℝ) ≤ len := by exact_mod_cast this
  push_cast at this
  linarith

/-- The number of sites of a cell and the arc lengths. -/
private theorem sm_cell_count (G : CellGrid l) (κm κp ℓ : ℝ) (hG : G.Comparable κm κp ℓ)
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
    _ = _ := by rw [sm_arc_card _ _ _ _ hl₁ hm₁, sm_arc_card _ _ _ _ hl₂ hm₂]

/-- A comparable grid has `κ₊ℓ ≥ 1`. -/
private theorem sm_kp_one (G : CellGrid l) (κm κp ℓ : ℝ) (hG : G.Comparable κm κp ℓ) :
    1 ≤ κp * ℓ := by
  obtain ⟨n₁, -, hn₁, -, -, hup₁, -⟩ := sm_cell_count G κm κp ℓ hG (G.cell 0)
  have : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  linarith

/-- Cell masses of a grid comparable to `ℓ`, for masses within a factor two of `c = ℓ⁻²`
and `ℓ ≤ l`: `min(κ₋, 1)²/2 ≤ c(I) ≤ 2κ₊²`. -/
private theorem sm_cellMass (G : CellGrid l) (κm κp ℓ c : ℝ) (mass : Site l → ℝ)
    (hκ : 0 < κm ∧ κm ≤ κp) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1) (hℓl : ℓ ≤ l)
    (hmass : ∀ x, c / 2 ≤ mass x ∧ mass x ≤ 2 * c) (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) :
    min κm 1 ^ 2 / 2 ≤ G.cellMass mass I ∧ G.cellMass mass I ≤ 2 * κp ^ 2 := by
  obtain ⟨n₁, n₂, -, -, hlo₁, hup₁, hlo₂, hup₂, hcnt⟩ := sm_cell_count G κm κp ℓ hG I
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
private theorem sm_jensen {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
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
private theorem sm_form_le (G : CellGrid l) (mass f : Site l → ℝ) (hi mlo R : ℝ)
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
    have hj := sm_jensen (w I) (fun b => f a - f b) (hw0 I) (hWpos I)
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
    have hj := sm_jensen v (fun p => f p.1 - f p.2) hv0 hvpos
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


private theorem sm_min_le (K y : ℝ) (hK : 0 ≤ K) (hy : 0 ≤ y) :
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
private theorem sm_cells_core (c ℓ b κm κp : ℝ) (G : CellGrid l) (mass : Site l → ℝ)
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
  have hcm := sm_cellMass G κm κp ℓ c mass hκ hℓ hcℓ hℓl hmass hG
  refine ⟨fun f => ?_, hcm⟩
  have hκℓ := sm_kp_one G κm κp ℓ hG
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
    have h1 := sm_same_arc G.cx κm κp ℓ hG.1 a.1 b.1 h.1
    have h2 := sm_same_arc G.cy κm κp ℓ hG.2 a.2 b.2 h.2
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
      have u1 := sm_cd_tri a.1 a'.1 b.1
      have u2 := sm_cd_tri a'.1 b'.1 b.1
      exact_mod_cast (by omega : cyclicDist a.1 b.1 ≤
        cyclicDist a.1 a'.1 + cyclicDist a'.1 b'.1 + cyclicDist b'.1 b.1)
    have t2 : (cyclicDist a.2 b.2 : ℝ) ≤ cyclicDist a.2 a'.2 + cyclicDist a'.2 b'.2 +
        cyclicDist b'.2 b.2 := by
      have u1 := sm_cd_tri a.2 a'.2 b.2
      have u2 := sm_cd_tri a'.2 b'.2 b.2
      exact_mod_cast (by omega : cyclicDist a.2 b.2 ≤
        cyclicDist a.2 a'.2 + cyclicDist a'.2 b'.2 + cyclicDist b'.2 b.2)
    have s1 := sm_same_arc G.cx κm κp ℓ hG.1 a.1 a'.1 ha'.1.symm
    have s2 := sm_same_arc G.cx κm κp ℓ hG.1 b'.1 b.1 hb'.1
    have s3 := sm_same_arc G.cy κm κp ℓ hG.2 a.2 a'.2 ha'.2.symm
    have s4 := sm_same_arc G.cy κm κp ℓ hG.2 b'.2 b.2 hb'.2
    simp only [torusDist, Nat.cast_max, max_le_iff]
    constructor <;> linarith
  have hform := sm_form_le G mass f (2 * c) mlo R hmlo0 (fun x => by linarith [(hmass x).1])
    (fun x => (hmass x).2) (fun I => (hcm I).1) hsame hadj
  have hpair := sm_pair_le R hR0 f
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
      exact sm_min_le _ _ (by positivity) (by positivity)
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


/-! ### The lazy chain -/

/-- `c_x P_xb = T⁰_xb` for positive masses. -/
private theorem sm_massP (d : RespData l) (hm : ∀ x, 0 < d.mass x) (x b : Site l) :
    d.mass x * d.P x b = d.T0 x b := by
  by_cases h : d.m = 0
  · simp [RespData.P, RespData.D, RespData.T0, h]
  · have := (hm x).ne'
    have := (hm b).ne'
    simp only [RespData.P, RespData.D, RespData.T0]
    field_simp

/-- `⟨f, 𝒫f⟩_c = ‖f‖²_{L²(c)} − f*𝓛f`. -/
private theorem sm_lap_form (d : RespData l) (hm : ∀ x, 0 < d.mass x) (f : Site l → ℝ) :
    ∑ x, d.mass x * f x * ∑ b, d.P x b * f b =
      (∑ x, d.mass x * f x ^ 2) - f ⬝ᵥ (d.Lap *ᵥ f) := by
  simp only [dotProduct, mulVec, RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_sub, Finset.mul_sum]
  rw [show ∑ x, f x * (d.mass x * f x) = ∑ x, d.mass x * f x ^ 2 from
    Finset.sum_congr rfl fun x _ => by ring, sub_sub_cancel]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← sm_massP d hm x b]
  ring

private theorem sm_lazy_apply (P : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) (x : Site l) :
    (lazyP P *ᵥ f) x = (f x + ∑ b, P x b * f b) / 2 := by
  rw [lazyP, smul_mulVec, add_mulVec, one_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec, dotProduct]
  ring

/-- `⟨f, (I − 𝖯)f⟩_c = f*𝓛f/2`. -/
private theorem sm_lazy_form (d : RespData l) (hm : ∀ x, 0 < d.mass x) (f : Site l → ℝ) :
    ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x = f ⬝ᵥ (d.Lap *ᵥ f) / 2 := by
  have h := sm_lap_form d hm f
  have e : ∀ x, ((1 - lazyP (of d.P)) *ᵥ f) x = (f x - ∑ b, d.P x b * f b) / 2 := by
    intro x
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, sm_lazy_apply]
    simp only [of_apply]
    ring
  simp only [e]
  have : ∑ x, d.mass x * f x * ((f x - ∑ b, d.P x b * f b) / 2) =
      ((∑ x, d.mass x * f x ^ 2) - ∑ x, d.mass x * f x * ∑ b, d.P x b * f b) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [this, h]
  ring

/-- The deterministic core of (13.41) [cl:heat]: for masses within a factor two of `c = ℓ⁻²`
and `f*𝓛f ≥ b c l⁻² Σ_k min(1, |ξ_k|²/c)|f̂_k|²`,
`‖f‖² ≤ (8 + 4/b)((u² + (ℓ/l)²)‖f‖₁² + u⁻²⟨f, (I − 𝖯)f⟩)` for `0 < u ≤ 1`. -/
private theorem sm_nash (c ℓ b u : ℝ) (d : RespData l) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1)
    (hb : 0 < b) (hu0 : 0 < u) (hu1 : u ≤ 1) (hmass : ∀ x, c / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c)
    (hL : ∀ f : Site l → ℝ, b * c * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (d.Lap *ᵥ f))
    (f : Site l → ℝ) :
    ∑ x, d.mass x * f x ^ 2 ≤ (8 + 4 / b) * ((u ^ 2 + (ℓ / l) ^ 2) *
      (∑ x, d.mass x * |f x|) ^ 2 +
        u⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x) := by
  have hc : 0 < c := by
    by_contra h; push Not at h; nlinarith [sq_nonneg ℓ]
  have hm : ∀ x, 0 < d.mass x := fun x => lt_of_lt_of_le (by linarith) (hmass x).1
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  rw [sm_lazy_form d hm f]
  set E := f ⬝ᵥ (d.Lap *ᵥ f) with hE
  set N := ∑ x, d.mass x * |f x| with hN
  set S1 := ∑ x, |f x| with hS1
  set S2 := ∑ x, f x ^ 2 with hS2
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hF
  set Sm := ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) * F k with hSm
  have hmin0 : ∀ k, 0 ≤ min 1 (freqNorm l k ^ 2 / c) := fun k =>
    le_min zero_le_one (by positivity)
  have hSm0 : 0 ≤ Sm :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (hmin0 k) (sq_nonneg _))
  have hEb : b * (c * Sm) ≤ E := by have := hL f; rw [← mul_assoc]; exact this
  have hE0 : 0 ≤ E := le_trans (by positivity) hEb
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (abs_nonneg _)
  -- (i) the masses
  have h1 : ∑ x, d.mass x * f x ^ 2 ≤ 2 * c * S2 := by
    rw [hS2, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmass x).2 (sq_nonneg _)
  have h4 : c * S1 ≤ 2 * N := by
    rw [hS1, hN, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      have := (hmass x).1
      nlinarith [abs_nonneg (f x)]
  -- (ii) Parseval
  have h2 : ∑ k, F k = (l : ℝ) ^ 2 * S2 := sm_parseval f
  -- (iii) the split at `|ξ| = u/ℓ`
  set B : Site l → ℝ := fun k => if k = 0 ∨ freqNorm l k < u / ℓ then 1 else 0 with hB
  have hpt : ∀ k, F k ≤ B k * S1 ^ 2 + u⁻¹ ^ 2 * (min 1 (freqNorm l k ^ 2 / c) * F k) := by
    intro k
    have hF0 : 0 ≤ F k := sq_nonneg _
    by_cases hk : k = 0 ∨ freqNorm l k < u / ℓ
    · simp only [hB, hk, ↓reduceIte, one_mul]
      have := pow_le_pow_left₀ (norm_nonneg _) (sm_hat_le f k) 2
      have : 0 ≤ u⁻¹ ^ 2 * (min 1 (freqNorm l k ^ 2 / c) * F k) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (hmin0 k) hF0)
      linarith
    · simp only [hB, hk, ↓reduceIte, zero_mul, zero_add]
      push Not at hk
      have hfn : u / ℓ ≤ freqNorm l k := hk.2
      have hu2 : u ^ 2 ≤ min 1 (freqNorm l k ^ 2 / c) := by
        refine le_min (by nlinarith) ?_
        have e : freqNorm l k ^ 2 / c = (ℓ * freqNorm l k) ^ 2 := by
          rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hcℓ]; ring
        rw [e]
        have : u ≤ ℓ * freqNorm l k := by rw [div_le_iff₀ hℓ] at hfn; linarith
        exact pow_le_pow_left₀ hu0.le this 2
      have : F k ≤ u⁻¹ ^ 2 * (u ^ 2 * F k) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0.ne', one_pow, one_mul]
      refine this.trans ?_
      gcongr
  have hcnt : ∑ k, B k ≤ 1 + (l : ℝ) ^ 2 * (u / ℓ) ^ 2 := by
    have h1 : ∀ k, B k ≤ (if k = 0 then 1 else 0) +
        (if k ≠ 0 ∧ freqNorm l k < u / ℓ then (1 : ℝ) else 0) := by
      intro k
      simp only [hB]
      by_cases hk : k = 0 <;> by_cases hw : freqNorm l k < u / ℓ <;> simp [hk, hw]
    calc ∑ k, B k ≤ ∑ k, ((if k = 0 then (1 : ℝ) else 0) +
          (if k ≠ 0 ∧ freqNorm l k < u / ℓ then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ ≤ 1 + (l : ℝ) ^ 2 * (u / ℓ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Site l)]
          simp only [Finset.mem_univ, ↓reduceIte]
          linarith [sm_count (l := l) (u / ℓ)]
  have h3 : ∑ k, F k ≤ (1 + (l : ℝ) ^ 2 * (u / ℓ) ^ 2) * S1 ^ 2 +
      u⁻¹ ^ 2 * ((l : ℝ) ^ 2 * Sm) := by
    have e : (l : ℝ) ^ 2 * Sm = ∑ k, min 1 (freqNorm l k ^ 2 / c) * F k := by
      rw [hSm, ← mul_assoc, mul_inv_cancel₀ (sm_l2 (l := l)).ne', one_mul]
    rw [e]
    calc ∑ k, F k ≤ ∑ k, (B k * S1 ^ 2 + u⁻¹ ^ 2 * (min 1 (freqNorm l k ^ 2 / c) * F k)) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = (∑ k, B k) * S1 ^ 2 + u⁻¹ ^ 2 * ∑ k, min 1 (freqNorm l k ^ 2 / c) * F k := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := by gcongr
  -- assembly
  have hS2' : 2 * c * S2 ≤ 2 * c * ((l : ℝ) ^ 2)⁻¹ * ((1 + (l : ℝ) ^ 2 * (u / ℓ) ^ 2) * S1 ^ 2 +
      u⁻¹ ^ 2 * ((l : ℝ) ^ 2 * Sm)) := by
    have : S2 = ((l : ℝ) ^ 2)⁻¹ * ∑ k, F k := by
      rw [h2, ← mul_assoc, inv_mul_cancel₀ (sm_l2 (l := l)).ne', one_mul]
    rw [this, mul_assoc (2 * c)]
    gcongr
  have hℓ2 : ℓ ^ 2 = c⁻¹ := (inv_eq_of_mul_eq_one_right hcℓ).symm
  have e1 : 2 * c * ((l : ℝ) ^ 2)⁻¹ * ((1 + (l : ℝ) ^ 2 * (u / ℓ) ^ 2) * S1 ^ 2 +
      u⁻¹ ^ 2 * ((l : ℝ) ^ 2 * Sm)) =
      2 * (c * S1) ^ 2 * ((ℓ / l) ^ 2 + u ^ 2) + 2 * u⁻¹ ^ 2 * (c * Sm) := by
    rw [div_pow, div_pow, hℓ2]
    field_simp
  have h5 : (c * S1) ^ 2 ≤ 4 * N ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have h6 : 2 * u⁻¹ ^ 2 * (c * Sm) ≤ 4 / b * u⁻¹ ^ 2 * (E / 2) := by
    have : c * Sm ≤ E / b := by rw [le_div_iff₀ hb]; linarith
    calc 2 * u⁻¹ ^ 2 * (c * Sm) ≤ 2 * u⁻¹ ^ 2 * (E / b) := by gcongr
      _ = _ := by ring
  have hq : 0 ≤ (ℓ / l) ^ 2 + u ^ 2 := by positivity
  have h7 : 2 * (c * S1) ^ 2 * ((ℓ / l) ^ 2 + u ^ 2) ≤ 8 * ((u ^ 2 + (ℓ / l) ^ 2) * N ^ 2) := by
    nlinarith
  have h8 : 0 ≤ (u ^ 2 + (ℓ / l) ^ 2) * N ^ 2 := by positivity
  have h9 : 0 ≤ u⁻¹ ^ 2 * (E / 2) := by positivity
  have h10 : 0 ≤ 4 / b := by positivity
  nlinarith


/-- For a reversible Markov `𝒫`: `‖𝖯g‖_{L¹(c)} ≤ ‖g‖_{L¹(c)}` and
`‖𝖯g‖²_{L²(c)} ≤ ‖g‖²_{L²(c)} − ⟨g, (I − 𝖯)g⟩_c`. -/
private theorem sm_lazy_contr (d : RespData l) (hm : ∀ x, 0 < d.mass x)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hP0 : ∀ a b, 0 ≤ d.P a b)
    (hrow : ∀ a, ∑ b, d.P a b = 1) (g : Site l → ℝ) :
    ∑ x, d.mass x * |(lazyP (of d.P) *ᵥ g) x| ≤ ∑ x, d.mass x * |g x| ∧
      ∑ x, d.mass x * (lazyP (of d.P) *ᵥ g) x ^ 2 ≤
        (∑ x, d.mass x * g x ^ 2) - ∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x := by
  set Pg : Site l → ℝ := fun x => ∑ b, d.P x b * g b with hPg
  have hcol : ∀ b, ∑ x, d.mass x * d.P x b = d.mass b := fun b => by
    simp only [hrev _ b, ← Finset.mul_sum, hrow b, mul_one]
  have hswap : ∀ h : Site l → ℝ, ∑ x, d.mass x * ∑ b, d.P x b * h b = ∑ b, d.mass b * h b := by
    intro h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hcol b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hlz : ∀ x, (lazyP (of d.P) *ᵥ g) x = (g x + Pg x) / 2 := fun x => by
    rw [sm_lazy_apply]; simp only [of_apply, hPg]
  have habs : ∀ x, |Pg x| ≤ ∑ b, d.P x b * |g b| := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    rw [abs_mul, abs_of_nonneg (hP0 x b)]
  have hsq : ∀ x, Pg x ^ 2 ≤ ∑ b, d.P x b * g b ^ 2 := fun x => by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun b => d.P x b * g b) (f := fun b => d.P x b) (g := fun b => d.P x b * g b ^ 2)
      (fun b _ => hP0 x b) (fun b _ => mul_nonneg (hP0 x b) (sq_nonneg _))
      (fun b _ => le_of_eq (by ring))
    rw [hrow x, one_mul] at h
    exact h
  constructor
  · have h1 : ∑ x, d.mass x * |Pg x| ≤ ∑ x, d.mass x * |g x| := by
      rw [← hswap (fun b => |g b|)]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (habs x) (hm x).le
    have h2 : ∀ x, d.mass x * |(lazyP (of d.P) *ᵥ g) x| ≤
        (d.mass x * |g x| + d.mass x * |Pg x|) / 2 := fun x => by
      rw [hlz, abs_div, abs_two]
      have := abs_add_le (g x) (Pg x)
      have := (hm x).le
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
    calc _ ≤ ∑ x, (d.mass x * |g x| + d.mass x * |Pg x|) / 2 := Finset.sum_le_sum fun x _ => h2 x
      _ = ((∑ x, d.mass x * |g x|) + ∑ x, d.mass x * |Pg x|) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ _ := by linarith
  · have hB : ∑ x, d.mass x * Pg x ^ 2 ≤ ∑ x, d.mass x * g x ^ 2 := by
      rw [← hswap (fun b => g b ^ 2)]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsq x) (hm x).le
    have e1 : ∑ x, d.mass x * (lazyP (of d.P) *ᵥ g) x ^ 2 = ((∑ x, d.mass x * g x ^ 2) +
        2 * (∑ x, d.mass x * g x * Pg x) + ∑ x, d.mass x * Pg x ^ 2) / 4 := by
      simp only [hlz, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x =
        ((∑ x, d.mass x * g x ^ 2) - ∑ x, d.mass x * g x * Pg x) / 2 := by
      have : ∀ x, ((1 - lazyP (of d.P)) *ᵥ g) x = (g x - Pg x) / 2 := fun x => by
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, hlz]; ring
      simp only [this, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2]
    linarith

/-- The decay of a nonincreasing sequence `a ≥ 0` with `a₀ ≤ Λ` under the Nash steps
`a_i ≤ C₁((u² + ε) + u⁻²(a_i − a_{i+1}))`, `0 < u ≤ 1`: after `j₁` steps with
`Λ(1 − 1/(2C₁))^{j₁} ≤ 4C₁`, `a_{j₁+i} ≤ max(4C₁ε, 8C₁²/(i + 2C₁))`. -/
private theorem sm_seq (C₁ ε Λ : ℝ) (hC : 1 ≤ C₁) (hε : 0 ≤ ε) (a : ℕ → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hmono : ∀ i, a (i + 1) ≤ a i)
    (hstep : ∀ i (u : ℝ), 0 < u → u ≤ 1 →
      a i ≤ C₁ * ((u ^ 2 + ε) + u⁻¹ ^ 2 * (a i - a (i + 1))))
    (hstart : a 0 ≤ Λ) (j₁ : ℕ) (hj₁ : Λ * (1 - 1 / (2 * C₁)) ^ j₁ ≤ 4 * C₁) (i : ℕ) :
    a (j₁ + i) ≤ max (4 * C₁ * ε) (8 * C₁ ^ 2 / (i + 2 * C₁)) := by
  have hC0 : 0 < C₁ := by linarith
  set ρ := 1 - 1 / (2 * C₁) with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by linarith)]; linarith
  have big : ∀ i, 4 * C₁ ≤ a i → 4 * C₁ * ε < a i → a (i + 1) ≤ ρ * a i := by
    intro i h1 h2
    have h := hstep i 1 one_pos le_rfl
    simp only [one_pow, inv_one, one_mul] at h
    have : a i / (2 * C₁) ≤ a i - a (i + 1) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have e : (1 - 1 / (2 * C₁)) * a i = a i - a i / (2 * C₁) := by ring
    rw [hρ]
    linarith
  have small : ∀ i, 4 * C₁ * ε < a i → a i ≤ 4 * C₁ →
      a (i + 1) ≤ a i - a i ^ 2 / (8 * C₁ ^ 2) := by
    intro i h1 h2
    have hapos : 0 < a i := lt_of_le_of_lt (by positivity) h1
    set u := Real.sqrt (a i / (4 * C₁)) with hu
    have hu2 : u ^ 2 = a i / (4 * C₁) := Real.sq_sqrt (by positivity)
    have hu0 : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hu1 : u ≤ 1 := by
      calc u ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by rw [div_le_one (by positivity)]; exact h2)
        _ = 1 := Real.sqrt_one
    have h := hstep i u hu0 hu1
    rw [inv_pow, hu2] at h
    have e : C₁ * ((a i / (4 * C₁) + ε) + (a i / (4 * C₁))⁻¹ * (a i - a (i + 1))) =
        a i / 4 + C₁ * ε + 4 * C₁ ^ 2 * (a i - a (i + 1)) / a i := by
      field_simp
    rw [e] at h
    have h3 : a i / 2 ≤ 4 * C₁ ^ 2 * (a i - a (i + 1)) / a i := by linarith
    rw [le_div_iff₀ hapos] at h3
    have : a i ^ 2 / (8 * C₁ ^ 2) ≤ a i - a (i + 1) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have ph1 : ∀ i, a i ≤ max (max (4 * C₁ * ε) (4 * C₁)) (Λ * ρ ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero, mul_one]; exact le_max_of_le_right hstart
    | succ n ih =>
      by_cases hT : a n ≤ max (4 * C₁ * ε) (4 * C₁)
      · exact (hmono n).trans (hT.trans (le_max_left _ _))
      · push Not at hT
        have h1 : 4 * C₁ ≤ a n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hT)
        have h2 : 4 * C₁ * ε < a n := lt_of_le_of_lt (le_max_left _ _) hT
        have h3 : a n ≤ Λ * ρ ^ n := by
          rcases le_max_iff.mp ih with h | h
          · linarith
          · exact h
        refine le_max_of_le_right ?_
        calc a (n + 1) ≤ ρ * a n := big n h1 h2
          _ ≤ ρ * (Λ * ρ ^ n) := mul_le_mul_of_nonneg_left h3 hρ0
          _ = Λ * ρ ^ (n + 1) := by ring
  have hj : a j₁ ≤ max (4 * C₁ * ε) (4 * C₁) := by
    rcases le_max_iff.mp (ph1 j₁) with h | h
    · exact h
    · exact h.trans hj₁ |>.trans (le_max_right _ _)
  induction i with
  | zero =>
    have : (8 * C₁ ^ 2 / (((0 : ℕ) : ℝ) + 2 * C₁)) = 4 * C₁ := by
      push_cast; field_simp; ring
    rw [this, Nat.add_zero]
    exact hj
  | succ n ih =>
    rw [show j₁ + (n + 1) = (j₁ + n) + 1 by omega]
    set x := a (j₁ + n) with hx
    by_cases hxε : x ≤ 4 * C₁ * ε
    · exact le_max_of_le_left ((hmono _).trans hxε)
    · push Not at hxε
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      set m : ℝ := (n : ℝ) + 2 * C₁ with hm
      have hm2 : 2 ≤ m := by linarith
      have hmpos : 0 < m := by linarith
      have hxb : x ≤ 8 * C₁ ^ 2 / m := by
        rcases le_max_iff.mp ih with h | h
        · linarith
        · exact h
      have hb4 : 8 * C₁ ^ 2 / m ≤ 4 * C₁ := by
        rw [div_le_iff₀ hmpos]; nlinarith
      have hs := small (j₁ + n) hxε (hxb.trans hb4)
      refine le_max_of_le_right ?_
      have hcast : (((n + 1 : ℕ) : ℝ) + 2 * C₁) = m + 1 := by push_cast; ring
      rw [hcast]
      set K : ℝ := 8 * C₁ ^ 2 with hK
      have hK0 : 0 < K := by positivity
      set bb := K / m with hbb
      have hx0 : 0 ≤ x := ha0 _
      have hg : x - x ^ 2 / K ≤ bb - bb ^ 2 / K := by
        have e : bb - bb ^ 2 / K - (x - x ^ 2 / K) = (bb - x) * (1 - (bb + x) / K) := by
          field_simp; ring
        have h1 : 0 ≤ bb - x := by linarith
        have h2 : 0 ≤ 1 - (bb + x) / K := by
          rw [sub_nonneg, div_le_one hK0]
          have : bb ≤ K / 2 := by
            rw [hbb, div_le_div_iff₀ hmpos (by norm_num)]; nlinarith
          linarith
        nlinarith [mul_nonneg h1 h2]
      have hgb : bb - bb ^ 2 / K ≤ K / (m + 1) := by
        have e : bb - bb ^ 2 / K = K * (m - 1) / m ^ 2 := by
          rw [hbb]; field_simp
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith


/-- The deterministic core of (13.41) [cl:heat] and of the lazy iterates of §13.9: for masses
within a factor two of `c = ℓ⁻²`, a reversible Markov `𝒫` and
`f*𝓛f ≥ b c l⁻² Σ_k min(1, |ξ_k|²/c)|f̂_k|²`, the Nash bound holds with `C₁ = 8 + 4/b`, and
`‖𝖯^j f‖²_{L²(c)} ≤ (C(j^{−1/2} + Cℓ/l))²‖f‖²_{L¹(c)}`, `C = 4C₁`, once `j ≥ 2j₁` with
`2ℓ²(1 − 1/(2C₁))^{j₁} ≤ 4C₁`. -/
private theorem sm_heat_core (c ℓ b : ℝ) (d : RespData l) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1)
    (hb : 0 < b) (hmass : ∀ x, c / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hP0 : ∀ a b, 0 ≤ d.P a b)
    (hrow : ∀ a, ∑ b, d.P a b = 1)
    (hL : ∀ f : Site l → ℝ, b * c * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (d.Lap *ᵥ f)) :
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ f : Site l → ℝ,
      ∑ x, d.mass x * f x ^ 2 ≤ (8 + 4 / b) * ((u ^ 2 + (ℓ / l) ^ 2) *
        (∑ x, d.mass x * |f x|) ^ 2 +
        u⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x)) ∧
    ∀ j₁ : ℕ, 2 * ℓ ^ 2 * (1 - 1 / (2 * (8 + 4 / b))) ^ j₁ ≤ 4 * (8 + 4 / b) →
      ∀ j : ℕ, 2 * j₁ ≤ j → 1 ≤ j → ∀ f : Site l → ℝ,
        ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
          (4 * (8 + 4 / b) * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (8 + 4 / b) * ℓ / l)) ^ 2 *
            (∑ x, d.mass x * |f x|) ^ 2 := by
  have hc : 0 < c := by
    by_contra h; push Not at h; nlinarith [sq_nonneg ℓ]
  have hm : ∀ x, 0 < d.mass x := fun x => lt_of_lt_of_le (by linarith) (hmass x).1
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hnash := fun u hu0 hu1 f => sm_nash c ℓ b u d hℓ hcℓ hb hu0 hu1 hmass hL f
  refine ⟨hnash, ?_⟩
  intro j₁ hj₁ j hj hj1 f
  set C₁ : ℝ := 8 + 4 / b with hC₁
  have hC1 : 1 ≤ C₁ := by have : 0 ≤ 4 / b := by positivity
                          linarith
  set Pz := lazyP (of d.P) with hPz
  set g : ℕ → Site l → ℝ := fun i => (Pz ^ i) *ᵥ f with hgdef
  have hg : ∀ i, g (i + 1) = Pz *ᵥ g i := fun i => by
    simp only [hgdef, pow_succ', ← mulVec_mulVec]
  have hg0 : g 0 = f := by simp only [hgdef, pow_zero, one_mulVec]
  set N := ∑ x, d.mass x * |f x| with hN
  set A : ℕ → ℝ := fun i => ∑ x, d.mass x * g i x ^ 2 with hA
  have hD0 : ∀ h : Site l → ℝ, 0 ≤ ∑ x, d.mass x * h x * ((1 - Pz) *ᵥ h) x := by
    intro h
    rw [hPz, sm_lazy_form d hm h]
    have h1 := hL h
    have : 0 ≤ b * c * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) *
        ‖∑ x, (h x : ℂ) * phase l k x‖ ^ 2) := by
      refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ => mul_nonneg (le_min zero_le_one (by positivity))
          (sq_nonneg _)))
    linarith
  have hNi : ∀ i, ∑ x, d.mass x * |g i x| ≤ N := by
    intro i
    induction i with
    | zero => rw [hg0]
    | succ n ih => rw [hg]; exact (sm_lazy_contr d hm hrev hP0 hrow (g n)).1.trans ih
  have hAi : ∀ i, A (i + 1) ≤ A i - ∑ x, d.mass x * g i x * ((1 - Pz) *ᵥ g i) x := by
    intro i
    simp only [hA, hg]
    exact (sm_lazy_contr d hm hrev hP0 hrow (g i)).2
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (abs_nonneg _)
  rcases hN0.lt_or_eq with hNpos | hN0
  swap
  · have hf : ∀ x, f x = 0 := by
      intro x
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hm x).le
        (abs_nonneg (f x)))).mp hN0.symm x (Finset.mem_univ x)
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hm x).ne'
      · exact abs_eq_zero.mp h
    have : f = 0 := funext hf
    rw [this, mulVec_zero]
    refine le_trans (le_of_eq ?_) (by positivity)
    simp
  set ε : ℝ := (ℓ / l) ^ 2 with hε
  set a : ℕ → ℝ := fun i => A i / N ^ 2 with ha
  have hN2 : 0 < N ^ 2 := by positivity
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (sq_nonneg _)) hN2.le
  have hmono : ∀ i, a (i + 1) ≤ a i := fun i => by
    simp only [ha]
    exact div_le_div_of_nonneg_right (by linarith [hAi i, hD0 (g i)]) hN2.le
  have hstep : ∀ i (u : ℝ), 0 < u → u ≤ 1 →
      a i ≤ C₁ * ((u ^ 2 + ε) + u⁻¹ ^ 2 * (a i - a (i + 1))) := by
    intro i u hu0 hu1
    have h1 := hnash u hu0 hu1 (g i)
    have hNg := hNi i
    have hNg0 : 0 ≤ ∑ x, d.mass x * |g i x| :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (abs_nonneg _)
    have h2 : (∑ x, d.mass x * |g i x|) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hNg0 hNg 2
    have h3 := hAi i
    have key : A i ≤ C₁ * ((u ^ 2 + ε) * N ^ 2 + u⁻¹ ^ 2 * (A i - A (i + 1))) := by
      refine h1.trans ?_
      gcongr
      linarith
    have e : C₁ * ((u ^ 2 + ε) + u⁻¹ ^ 2 * (a i - a (i + 1))) =
        C₁ * ((u ^ 2 + ε) * N ^ 2 + u⁻¹ ^ 2 * (A i - A (i + 1))) / N ^ 2 := by
      simp only [ha]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right key hN2.le
  have hstart : a 0 ≤ 2 * ℓ ^ 2 := by
    simp only [ha]
    rw [div_le_iff₀ hN2]
    have hℓ2 : ℓ ^ 2 = c⁻¹ := (inv_eq_of_mul_eq_one_right hcℓ).symm
    have hpt : ∀ x, |f x| ≤ 2 * ℓ ^ 2 * N := by
      intro x
      have h1 : d.mass x * |f x| ≤ N := by
        rw [hN]
        exact Finset.single_le_sum (f := fun y => d.mass y * |f y|)
          (fun y _ => mul_nonneg (hm y).le (abs_nonneg _)) (Finset.mem_univ x)
      have h2 := (hmass x).1
      rw [hℓ2]
      have h3 : |f x| ≤ N / d.mass x := by
        rw [le_div_iff₀ (hm x)]; linarith [mul_comm (d.mass x) |f x|]
      have h4 : N / d.mass x ≤ N / (c / 2) :=
        div_le_div_of_nonneg_left hNpos.le (by positivity) h2
      calc |f x| ≤ N / (c / 2) := h3.trans h4
        _ = 2 * c⁻¹ * N := by field_simp
    simp only [hA, hg0]
    calc ∑ x, d.mass x * f x ^ 2 = ∑ x, d.mass x * |f x| * |f x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_assoc, ← sq, sq_abs]
      _ ≤ ∑ x, d.mass x * |f x| * (2 * ℓ ^ 2 * N) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x)
            (mul_nonneg (hm x).le (abs_nonneg _))
      _ = 2 * ℓ ^ 2 * N ^ 2 := by rw [← Finset.sum_mul, ← hN]; ring
  have hseq := sm_seq C₁ ε (2 * ℓ ^ 2) hC1 (sq_nonneg _) a ha0 hmono hstep hstart j₁ hj₁ (j - j₁)
  rw [show j₁ + (j - j₁) = j by omega] at hseq
  -- the final bound
  set t : ℝ := (j : ℝ) ^ (-(1 / 2 : ℝ)) with ht
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg j) _
  have ht2 : t ^ 2 = (j : ℝ)⁻¹ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j)]
    norm_num [Real.rpow_neg_one]
  set e : ℝ := ℓ / l with he
  have he0 : 0 ≤ e := by positivity
  set C : ℝ := 4 * C₁ with hC
  have hC4 : 4 ≤ C := by linarith
  have hmax : max (4 * C₁ * ε) (8 * C₁ ^ 2 / (((j - j₁ : ℕ) : ℝ) + 2 * C₁)) ≤
      (C * (t + C * e)) ^ 2 := by
    have hsq1 : C ^ 2 * t ^ 2 ≤ (C * (t + C * e)) ^ 2 := by
      have : C * t ≤ C * (t + C * e) := by
        have : 0 ≤ C * e := by positivity
        nlinarith
      have h0 : 0 ≤ C * t := by positivity
      nlinarith
    have hsq2 : C ^ 4 * e ^ 2 ≤ (C * (t + C * e)) ^ 2 := by
      have : C * (C * e) ≤ C * (t + C * e) := by nlinarith
      have h0 : 0 ≤ C * (C * e) := by positivity
      nlinarith
    refine max_le ?_ ?_
    · rw [hε]
      have : 4 * C₁ ≤ C ^ 4 := by
        have : C ≤ C ^ 4 := by
          have h1 : 1 ≤ C := by linarith
          calc C = C ^ 1 := (pow_one C).symm
            _ ≤ C ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
        linarith
      nlinarith [sq_nonneg e]
    · have hjj : ((j - j₁ : ℕ) : ℝ) = (j : ℝ) - j₁ := by
        rw [Nat.cast_sub (by omega)]
      have hj2 : (2 : ℝ) * j₁ ≤ j := by exact_mod_cast hj
      have hden : (j : ℝ) / 2 ≤ ((j - j₁ : ℕ) : ℝ) + 2 * C₁ := by rw [hjj]; linarith
      calc 8 * C₁ ^ 2 / (((j - j₁ : ℕ) : ℝ) + 2 * C₁) ≤ 8 * C₁ ^ 2 / ((j : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = C ^ 2 * t ^ 2 := by rw [ht2, hC]; field_simp; ring
        _ ≤ _ := hsq1
  have hfin : A j ≤ (C * (t + C * e)) ^ 2 * N ^ 2 := by
    have : a j * N ^ 2 = A j := by simp only [ha]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right (hseq.trans hmax) hN2.le
  have e1 : 4 * (8 + 4 / b) * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (8 + 4 / b) * ℓ / l) =
      C * (t + C * e) := by
    rw [hC, hC₁, ht, he]; ring
  rw [e1]
  exact hfin


/-! ### The reference symbol in the window -/

private theorem sm_min_mul (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    min 1 a * min 1 x ≤ min 1 (a * x) := by
  refine le_min ?_ ?_
  · calc min 1 a * min 1 x ≤ 1 * 1 :=
          mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min zero_le_one hx) zero_le_one
      _ = 1 := one_mul 1
  · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min zero_le_one hx) ha

/-- The lower bound (M) of the reference symbol: off zero,
`λ̄_s = ((c₀a₀)⁻¹ + (c₀)⁻¹(e^s − 1))⁻¹ ≥ (c′/2) c_s min(1, |ξ|²/c_s)` with `c′ = min(1, c_g/2)`,
from the two lower bounds of the free gap data and `e^s ≥ Y`. -/
private theorem sm_M (cg 𝔪 Y s fn A c₀ : ℝ) (hcg : 0 < cg) (h𝔪 : 1 ≤ 𝔪) (hY : 0 < Y) (hfn : 0 ≤ fn)
    (hYs : Y ≤ Real.exp s) (hs : 0 ≤ s) (hA : 0 < A) (hc₀ : c₀ = (1 / 𝔪) ^ 2 * Y ^ 3)
    (hg1 : fn / (1 / 𝔪 * Y) ≤ 𝔪 ^ (0.0001 : ℝ) →
      cg * Real.log (1 + (fn / (1 / 𝔪 * Y)) ^ 2) / Y ≤ A)
    (hg2 : 𝔪 ^ (0.0001 : ℝ) < fn / (1 / 𝔪 * Y) → cg ≤ A) :
    min 1 (cg / 2) / 2 * (c₀ * Real.exp (-s)) * min 1 (fn ^ 2 / (c₀ * Real.exp (-s))) ≤
      ((c₀ * A)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  have hes : 0 < Real.exp s := Real.exp_pos s
  have hes1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hee : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  set cs := c₀ * Real.exp (-s) with hcs
  have hcs0 : 0 < cs := mul_pos hc₀0 (Real.exp_pos _)
  set v := fn / (1 / 𝔪 * Y) with hv
  set x := fn ^ 2 / cs with hx
  set t := A * Real.exp s with ht
  have ht0 : 0 < t := mul_pos hA hes
  have hx0 : 0 ≤ x := by positivity
  set c' := min 1 (cg / 2) with hc'
  have hc'1 : c' ≤ 1 := min_le_left _ _
  have hc'g : c' ≤ cg / 2 := min_le_right _ _
  have hc'0 : 0 < c' := lt_min one_pos (by positivity)
  have hxv : x = v ^ 2 * Real.exp s / Y := by
    rw [hx, hv, hcs, hc₀, Real.exp_neg]
    field_simp
  -- claim 1: `c′ min(1, x) ≤ min(1, t)`
  have hm1 : 1 ≤ 𝔪 ^ (0.0001 : ℝ) := Real.one_le_rpow h𝔪 (by norm_num)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num); norm_num at this ⊢; linarith
  have claim1 : c' * min 1 x ≤ min 1 t := by
    by_cases hv1 : v ≤ 1
    · have hA1 := hg1 (hv1.trans hm1)
      have hv0 : 0 ≤ v ^ 2 := sq_nonneg v
      have hlog := sm_log_ge (v ^ 2) hv0
      have hvv : 0 ≤ v := by rw [hv]; positivity
      have hv2 : v ^ 2 ≤ 1 := by nlinarith
      have h1 : v ^ 2 / 2 ≤ v ^ 2 / (1 + v ^ 2) :=
        div_le_div_of_nonneg_left hv0 (by positivity) (by linarith)
      have h2 : cg * (v ^ 2 / 2) / Y ≤ A := by
        refine le_trans ?_ hA1
        gcongr
        linarith
      have h3 : cg / 2 * x ≤ t := by
        rw [hxv, ht]
        calc cg / 2 * (v ^ 2 * Real.exp s / Y) = cg * (v ^ 2 / 2) / Y * Real.exp s := by ring
          _ ≤ A * Real.exp s := by gcongr
      calc c' * min 1 x ≤ min 1 c' * min 1 x := by rw [min_eq_right hc'1]
        _ ≤ min 1 (c' * x) := sm_min_mul c' x hc'0.le hx0
        _ ≤ min 1 t := min_le_min_left _ (le_trans (by gcongr) h3)
    · push Not at hv1
      have hct : c' ≤ t := by
        by_cases hvm : v ≤ 𝔪 ^ (0.0001 : ℝ)
        · have hA1 := hg1 hvm
          have hlog : Real.log 2 ≤ Real.log (1 + v ^ 2) :=
            Real.log_le_log (by norm_num) (by nlinarith)
          have h2 : cg * (1 / 2) / Y ≤ A := by
            refine le_trans ?_ hA1
            gcongr
            linarith
          calc c' ≤ cg / 2 := hc'g
            _ ≤ cg * (1 / 2) / Y * Real.exp s := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hY]; nlinarith
            _ ≤ A * Real.exp s := by gcongr
        · push Not at hvm
          have hA2 := hg2 hvm
          calc c' ≤ cg := by linarith
            _ ≤ A := hA2
            _ ≤ A * Real.exp s := by nlinarith
      calc c' * min 1 x ≤ c' * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hc'0.le
        _ = c' := mul_one c'
        _ ≤ min 1 t := le_min hc'1 hct
  -- claim 2: `c_s min(1, t)/2 ≤ λ̄`
  have claim2 : cs * min 1 t / 2 ≤ ((c₀ * A)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ := by
    have hD : 1 ≤ 1 + (Real.exp s - 1) * A := by nlinarith
    have hinv : ((c₀ * A)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ =
        c₀ * A / (1 + (Real.exp s - 1) * A) := by
      field_simp
    rw [hinv]
    have hct : c₀ * A = cs * t := by
      rw [hcs, ht]; linear_combination (-(c₀ * A)) * hee
    have hDt : 1 + (Real.exp s - 1) * A ≤ 1 + t := by rw [ht]; nlinarith
    have h1 : cs * t / (1 + t) ≤ c₀ * A / (1 + (Real.exp s - 1) * A) := by
      rw [hct]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hDt
    have h2 : min 1 t / 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]
      rcases le_total t 1 with h | h
      · rw [min_eq_right h]; nlinarith
      · rw [min_eq_left h]; nlinarith
    calc cs * min 1 t / 2 = cs * (min 1 t / 2) := by ring
      _ ≤ cs * (t / (1 + t)) := by gcongr
      _ = cs * t / (1 + t) := by ring
      _ ≤ _ := h1
  calc c' / 2 * cs * min 1 x = cs * (c' * min 1 x) / 2 := by ring
    _ ≤ cs * min 1 t / 2 := by gcongr
    _ ≤ _ := claim2

/-- In the window `𝔪 ≥ 𝔪₀`, `𝔪⁴ ≤ l`, `|E| ≤ 𝔪^{−a_E}`: `𝔪 ≥ 1`, `log 𝔪 ≥ 1`, `c₀° > 0`, and for
`e^s ≥ Y` the reference form dominates `(c′/2) c_s l⁻² Σ_k min(1, |ξ_k|²/c_s)|f̂_k|²`,
`c′ = min(1, c_g/2)`. -/
private theorem sm_window (cg Cg aE : ℝ) (hcg : 0 < cg) (haE : 0 < aE) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ s : ℝ, m.im ≤ Real.exp s →
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    1 ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧ 0 < c₀ ∧ ∀ f : Site l → ℝ,
      min 1 (cg / 2) / 2 * (c₀ * Real.exp (-s)) * (((l : ℝ) ^ 2)⁻¹ *
        ∑ k, min 1 (freqNorm l k ^ 2 / (c₀ * Real.exp (-s))) *
          ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (refL d0.Lap c₀ s *ᵥ f) := by
  obtain ⟨𝔪Y, h𝔪Y1, hYs⟩ := sm_Y aE haE
  have ha'0 : 0 < min aE 1 := lt_min haE one_pos
  refine ⟨max 𝔪Y (max (Real.exp 1) (Real.exp (4 * Real.pi / min aE 1))), ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm hgap s hYexp d0 c₀
  have h𝔪1 : 1 ≤ 𝔪 := h𝔪Y1.trans ((le_max_left _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    have : Real.exp 1 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) this
  have hlog2 : 4 * Real.pi / min aE 1 ≤ Real.log 𝔪 := by
    have : Real.exp (4 * Real.pi / min aE 1) ≤ 𝔪 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
    calc 4 * Real.pi / min aE 1 = Real.log (Real.exp (4 * Real.pi / min aE 1)) :=
          (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) this
  set Y := m.im with hYdef
  obtain ⟨hYlo, -⟩ := hYs 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  have hY1 : 1 ≤ Y := by
    have hpi := Real.pi_pos
    have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have : 4 * Real.pi ≤ min aE 1 * Real.log 𝔪 := by
      rw [div_le_iff₀ ha'0] at hlog2; linarith
    refine le_trans ?_ hYlo
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hY0 : 0 < Y := by linarith
  have hs0 : 0 ≤ s := Real.one_le_exp_iff.mp (by linarith)
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, hc₀, -, hLap0⟩ := sm_free E (1 / 𝔪) hγ m hm
  have hc₀Y : c₀ = (1 / 𝔪) ^ 2 * Y ^ 3 := hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀Y]; positivity
  refine ⟨h𝔪1, hlog1, hc₀pos, fun f => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℝ,
      A = fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * Y := by simp [Y]
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (sm_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by rw [hA]; simp only [sm_Phat_zero E (1 / 𝔪) hγ m hm, sub_self]
  have hgapk : ∀ k, (freqNorm l k / (1 / 𝔪 * Y) ≤ 𝔪 ^ (0.0001 : ℝ) →
      cg * Real.log (1 + (freqNorm l k / (1 / 𝔪 * Y)) ^ 2) / Y ≤ A k) ∧
      (𝔪 ^ (0.0001 : ℝ) < freqNorm l k / (1 / 𝔪 * Y) → cg ≤ A k) := fun k => by
    have h := hgap k
    simp only [hzim] at h
    rw [hA]
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  have hvpos : ∀ k, k ≠ 0 → 0 < freqNorm l k / (1 / 𝔪 * Y) := fun k hk =>
    div_pos (sm_freqNorm_pos k hk) (by positivity)
  have hApos : ∀ k, k ≠ 0 → 0 < A k := by
    intro k hk
    by_cases hv : freqNorm l k / (1 / 𝔪 * Y) ≤ 𝔪 ^ (0.0001 : ℝ)
    · refine lt_of_lt_of_le ?_ ((hgapk k).1 hv)
      have h1 := hvpos k hk
      have : 0 < Real.log (1 + (freqNorm l k / (1 / 𝔪 * Y)) ^ 2) :=
        Real.log_pos (by have := pow_pos h1 2; linarith)
      positivity
    · exact lt_of_lt_of_le hcg ((hgapk k).2 (not_le.mp hv))
  obtain ⟨-, hL⟩ := sm_ref A hAeven hA0 hApos c₀ hc₀pos s hs0
  have hd0 : d0.Lap = inverse_circ (fun k => c₀ * A k) := by rw [hLap0, hA]
  rw [hd0, hL, sm_quad, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hF0 : 0 ≤ ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := sq_nonneg _
  by_cases hk : k = 0
  · subst hk
    have : freqNorm l 0 = 0 := by simp [freqNorm, cyclicDist]
    simp [this]
  · simp only [hk, ↓reduceIte]
    have hfn : 0 ≤ freqNorm l k := by unfold freqNorm; positivity
    have hM := sm_M cg 𝔪 Y s (freqNorm l k) (A k) c₀ hcg h𝔪1 hY0 hfn hYexp hs0 (hApos k hk) hc₀Y
      (hgapk k).1 (hgapk k).2
    have hl2 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
    calc min 1 (cg / 2) / 2 * (c₀ * Real.exp (-s)) * (((l : ℝ) ^ 2)⁻¹ *
          (min 1 (freqNorm l k ^ 2 / (c₀ * Real.exp (-s))) *
            ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2)) =
        ((l : ℝ) ^ 2)⁻¹ * ((min 1 (cg / 2) / 2 * (c₀ * Real.exp (-s)) *
          min 1 (freqNorm l k ^ 2 / (c₀ * Real.exp (-s)))) *
            ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by ring
      _ ≤ _ := by gcongr


/-! ### The cell bounds (13.40) and the heat-kernel bounds (13.41) -/

/-- (13.40) [cl:cells]: on the comparison event with error `≤ 1/2`, masses within a factor two of
`c_s° = c₀°e^{−s}`, `e^s ≥ Y` and `ℓ_s ≤ L`, every product grid comparable to `ℓ_s` has cell
masses comparable to one and cell energy `≲ f*𝓛_sf`, with constants independent of `C_L, D_*`. -/
theorem cl_cells (cg Cg aE κm κp : ℝ) (hcg : 0 < cg) (haE : 0 < aE) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (s : ℝ) (d : RespData l) (G : CellGrid l),
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
    (∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-s)) →
    LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ s) d.Lap → m.im ≤ Real.exp s → ℓ ≤ l →
    G.Comparable κm κp ℓ →
    (∀ f : Site l → ℝ, G.form d.mass f ≤ C * (f ⬝ᵥ (d.Lap *ᵥ f))) ∧
      ∀ I, C⁻¹ ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ C := by
  obtain ⟨𝔪₀, hW⟩ := sm_window cg Cg aE hcg haE
  have hc' : 0 < min 1 (cg / 2) := lt_min one_pos (by positivity)
  have hm1 : 0 < min κm 1 := lt_min hκ.1 one_pos
  have hκp : 0 < κp := hκ.1.trans_le hκ.2
  set K₁ : ℝ := (2 / min κm 1 ^ 2 + 4 / min κm 1 ^ 4) *
    (144 * κp ^ 2 * (4 + 8 * κp ^ 2) / (min 1 (cg / 2) / 4)) with hK₁
  set K₂ : ℝ := max (2 * κp ^ 2) (2 / min κm 1 ^ 2) with hK₂
  have hK₂0 : 0 < K₂ := lt_max_of_lt_left (by positivity)
  refine ⟨max K₁ K₂, 𝔪₀, lt_max_of_lt_right hK₂0, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm hgap s d G d0 c₀ ℓ hmass hLoew hYs hℓl hG
  obtain ⟨-, -, hc₀, hL⟩ : 1 ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧ 0 < c₀ ∧ ∀ f : Site l → ℝ,
      min 1 (cg / 2) / 2 * (c₀ * Real.exp (-s)) * (((l : ℝ) ^ 2)⁻¹ *
        ∑ k, min 1 (freqNorm l k ^ 2 / (c₀ * Real.exp (-s))) *
          ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (refL d0.Lap c₀ s *ᵥ f) :=
    hW 𝔪 h𝔪 l hl E hE m hm hgap s hYs
  have hℓdef : ℓ = (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) := rfl
  set c := c₀ * Real.exp (-s) with hc
  have hc0 : 0 < c := mul_pos hc₀ (Real.exp_pos _)
  have hℓ : 0 < ℓ := by rw [hℓdef]; exact Real.rpow_pos_of_pos hc0 _
  have hcℓ : c * ℓ ^ 2 = 1 := by
    have : ℓ ^ 2 = c⁻¹ := by
      rw [hℓdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
      norm_num [Real.rpow_neg_one]
    rw [this, mul_inv_cancel₀ hc0.ne']
  have hmass' : ∀ x, c / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c := fun x =>
    ⟨(hmass x).1, by rw [← mul_assoc]; exact (hmass x).2⟩
  have hL' : ∀ f : Site l → ℝ, min 1 (cg / 2) / 4 * c * (((l : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm l k ^ 2 / c) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤
        f ⬝ᵥ (d.Lap *ᵥ f) := by
    intro f
    have h1 := hL f
    have h2 := hLoew f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    linarith
  obtain ⟨h1, h2⟩ := sm_cells_core c ℓ (min 1 (cg / 2) / 4) κm κp G d.mass d.Lap hℓ hcℓ
    (by positivity) hκ hℓl hmass' hL' hG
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

/-- (13.41) [cl:heat] and the lazy iterates of §13.9: with `𝖯 = (I + 𝒫_r)/2`,
`‖f‖² ≲ (u² + (ℓ_r/L)²)‖f‖₁² + u⁻²⟨f, (I − 𝖯)f⟩` for `0 < u ≤ 1`, and
`‖𝖯^j‖_{L¹(c)→L²(c)} ≲ j^{−1/2} + ℓ_r/L` for `j ≥ C''Λ`, for polynomial `ℓ_r ≤ 𝔪^A`. -/
theorem cl_heat (cg Cg aE A : ℝ) (hcg : 0 < cg) (haE : 0 < aE) (hA : 0 < A) :
    ∃ C C'' 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (r : ℝ) (d : RespData l),
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-r)) ^ (-(1 / 2 : ℝ))
    let Pz := lazyP (of d.P)
    (∀ x, c₀ * Real.exp (-r) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-r)) →
    (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
    (∀ a, ∑ b, d.P a b = 1) →
    LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ r) d.Lap → m.im ≤ Real.exp r → ℓ ≤ l →
    ℓ ≤ 𝔪 ^ A →
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ f : Site l → ℝ,
      ∑ x, d.mass x * f x ^ 2 ≤ C * ((u ^ 2 + (ℓ / l) ^ 2) * (∑ x, d.mass x * |f x|) ^ 2 +
        u⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - Pz) *ᵥ f) x)) ∧
      ∀ j : ℕ, C'' * Real.log 𝔪 ≤ j → ∀ f : Site l → ℝ,
        ∑ x, d.mass x * ((Pz ^ j) *ᵥ f) x ^ 2 ≤
          (C * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + C * ℓ / l)) ^ 2 * (∑ x, d.mass x * |f x|) ^ 2 := by
  obtain ⟨𝔪₀, hW⟩ := sm_window cg Cg aE hcg haE
  have hc' : 0 < min 1 (cg / 2) := lt_min one_pos (by positivity)
  set b : ℝ := min 1 (cg / 2) / 4 with hb
  have hb0 : 0 < b := by positivity
  set C₁ : ℝ := 8 + 4 / b with hC₁
  have hC1 : 1 ≤ C₁ := by have : 0 ≤ 4 / b := by positivity
                          linarith
  refine ⟨4 * (8 + 4 / b), 8 * A * C₁ + 2, 𝔪₀, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm hgap r d d0 c₀ ℓ Pz hmass hrev hP0 hrow hLoew hYr hℓl hℓA
  obtain ⟨h𝔪1, hlog1, hc₀, hL⟩ : 1 ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧ 0 < c₀ ∧ ∀ f : Site l → ℝ,
      min 1 (cg / 2) / 2 * (c₀ * Real.exp (-r)) * (((l : ℝ) ^ 2)⁻¹ *
        ∑ k, min 1 (freqNorm l k ^ 2 / (c₀ * Real.exp (-r))) *
          ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (refL d0.Lap c₀ r *ᵥ f) :=
    hW 𝔪 h𝔪 l hl E hE m hm hgap r hYr
  have hℓdef : ℓ = (c₀ * Real.exp (-r)) ^ (-(1 / 2 : ℝ)) := rfl
  have hPz : Pz = lazyP (of d.P) := rfl
  set c := c₀ * Real.exp (-r) with hc
  have hc0 : 0 < c := mul_pos hc₀ (Real.exp_pos _)
  have hℓ : 0 < ℓ := by rw [hℓdef]; exact Real.rpow_pos_of_pos hc0 _
  have hcℓ : c * ℓ ^ 2 = 1 := by
    have : ℓ ^ 2 = c⁻¹ := by
      rw [hℓdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
      norm_num [Real.rpow_neg_one]
    rw [this, mul_inv_cancel₀ hc0.ne']
  have hmass' : ∀ x, c / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c := fun x =>
    ⟨(hmass x).1, by rw [← mul_assoc]; exact (hmass x).2⟩
  have hm : ∀ x, 0 < d.mass x := fun x => lt_of_lt_of_le (by linarith) (hmass' x).1
  have hL' : ∀ f : Site l → ℝ, b * c * (((l : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm l k ^ 2 / c) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤
        f ⬝ᵥ (d.Lap *ᵥ f) := by
    intro f
    have h1 := hL f
    have h2 := hLoew f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    rw [hb]
    linarith
  obtain ⟨hN, hI⟩ := sm_heat_core c ℓ b d hℓ hcℓ hb0 hmass' hrev hP0 hrow hL'
  refine ⟨fun u hu0 hu1 f => ?_, fun j hj f => ?_⟩
  · refine (hN u hu0 hu1 f).trans ?_
    have hD : 0 ≤ ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x := by
      rw [sm_lazy_form d hm f]
      have := le_trans (mul_nonneg (mul_nonneg hb0.le hc0.le) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ => mul_nonneg (le_min zero_le_one (by positivity))
          (sq_nonneg _)))) (hL' f)
      linarith
    have hX : 0 ≤ (u ^ 2 + (ℓ / l) ^ 2) * (∑ x, d.mass x * |f x|) ^ 2 +
        u⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x := by positivity
    rw [hPz]
    nlinarith
  · -- the number of steps of the geometric phase
    set j₁ : ℕ := ⌈4 * A * C₁ * Real.log 𝔪⌉₊ with hj₁
    have hlog0 : 0 ≤ Real.log 𝔪 := by linarith
    have hx0 : 0 ≤ 4 * A * C₁ * Real.log 𝔪 := by positivity
    have hj₁lt : (j₁ : ℝ) < 4 * A * C₁ * Real.log 𝔪 + 1 := Nat.ceil_lt_add_one hx0
    have hj₁ge : 4 * A * C₁ * Real.log 𝔪 ≤ j₁ := Nat.le_ceil _
    have hjr : (8 * A * C₁ + 2) * Real.log 𝔪 ≤ j := hj
    have h2j : 2 * j₁ ≤ j := by
      have : (2 * j₁ : ℝ) < j := by nlinarith
      exact_mod_cast this.le
    have h1j : 1 ≤ j := by
      have : (1 : ℝ) ≤ j := by nlinarith
      exact_mod_cast this
    have h𝔪0 : 0 < 𝔪 := by linarith
    have hρ : 1 - 1 / (2 * C₁) ≤ Real.exp (-(1 / (2 * C₁))) := by
      have := Real.add_one_le_exp (-(1 / (2 * C₁))); linarith
    have hρ0 : 0 ≤ 1 - 1 / (2 * C₁) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hpow : (1 - 1 / (2 * C₁)) ^ j₁ ≤ Real.exp (-(2 * A * Real.log 𝔪)) := by
      calc (1 - 1 / (2 * C₁)) ^ j₁ ≤ Real.exp (-(1 / (2 * C₁))) ^ j₁ :=
            pow_le_pow_left₀ hρ0 hρ _
        _ = Real.exp (j₁ * (-(1 / (2 * C₁)))) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp (-(2 * A * Real.log 𝔪)) := by
            apply Real.exp_le_exp.mpr
            have hC0 : 0 < C₁ := by linarith
            have : 2 * A * Real.log 𝔪 ≤ j₁ / (2 * C₁) := by
              rw [le_div_iff₀ (by linarith)]; nlinarith
            have e : (j₁ : ℝ) * (-(1 / (2 * C₁))) = -(j₁ / (2 * C₁)) := by ring
            rw [e]; linarith
    have hℓ2 : ℓ ^ 2 ≤ Real.exp (2 * A * Real.log 𝔪) := by
      have h1 : ℓ ^ 2 ≤ (𝔪 ^ A) ^ 2 := pow_le_pow_left₀ hℓ.le hℓA 2
      have h2 : (𝔪 ^ A) ^ 2 = Real.exp (2 * A * Real.log 𝔪) := by
        rw [Real.rpow_def_of_pos h𝔪0, ← Real.exp_natCast_mul]; push_cast; ring_nf
      rw [← h2]; exact h1
    have hstart : 2 * ℓ ^ 2 * (1 - 1 / (2 * (8 + 4 / b))) ^ j₁ ≤ 4 * (8 + 4 / b) := by
      rw [← hC₁]
      have e : Real.exp (2 * A * Real.log 𝔪) * Real.exp (-(2 * A * Real.log 𝔪)) = 1 := by
        rw [← Real.exp_add]; simp
      have hp0 : 0 ≤ (1 - 1 / (2 * C₁)) ^ j₁ := pow_nonneg hρ0 _
      calc 2 * ℓ ^ 2 * (1 - 1 / (2 * C₁)) ^ j₁ ≤
            2 * Real.exp (2 * A * Real.log 𝔪) * Real.exp (-(2 * A * Real.log 𝔪)) := by
            gcongr
        _ = 2 := by rw [mul_assoc, e, mul_one]
        _ ≤ 4 * C₁ := by linarith
    have := hI j₁ hstart j h2j h1j f
    rw [hPz]
    exact this


end Anderson2D.Evol
