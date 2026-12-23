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
# The heat bound and the grid steps on the transition window

The lower form of `𝓛_s` and the lazy iterates of (13.41) [cl:heat] under (19.3) [ts:freq], for
`0 ≤ s` and `Y ≤ e^s`; the one-step expansions of `Q = βG∘G` and of `𝒫^♮ = β|G|²` at the nodes
of the grid of §19.2, with the caps and brackets of (13.12) [cl:analytic].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free Anderson2D.Warm
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Characters and circulants on the torus -/

private theorem tsh_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem tsh_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem tsh_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem tsh_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem tsh_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem tsh_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem tsh_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem tsh_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem tsh_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [tsh_phase_negk, tsh_phase_neg]
      _ = phase l x (k + -k') := by
          rw [tsh_phase_comm k, tsh_phase_comm (-k'), tsh_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, tsh_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem tsh_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, tsh_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem tsh_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, tsh_phase_add, tsh_phase_neg]

private theorem tsh_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    tsh_phase_neg]

private theorem tsh_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← tsh_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, tsh_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem tsh_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [tsh_ker_real σ hσ, tsh_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem tsh_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem tsh_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, tsh_circ_map σ hσ, tsh_circ_map τ hτ, tsh_circ_map _ (tsh_even_mul hσ hτ)]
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
          rw [tsh_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem tsh_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => tsh_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem tsh_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem tsh_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), tsh_card,
    tsh_Nc]
  simp only [↓reduceIte, tsh_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem tsh_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem tsh_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem tsh_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := tsh_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem tsh_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [tsh_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (tsh_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem tsh_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, tsh_constProj, ← hδ, ← tsh_circ_add, tsh_circ_inv _ hse hs, ← tsh_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem tsh_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, tsh_constProj, ← tsh_circ_one, ← tsh_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem tsh_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem tsh_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, tsh_ker_sub, Finset.sum_mul]
    rw [tsh_sum3]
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

private theorem tsh_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [tsh_phase_negk, dispersion_neg]

private theorem tsh_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← tsh_F_neg z (a - b)]
  simp [freeKernel]

private theorem tsh_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← tsh_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [tsh_F_neg]

private theorem tsh_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := tsh_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, tsh_phase_negk, tsh_phase_neg]
  rw [h2, Complex.conj_re]

private theorem tsh_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← tsh_phase_add, tsh_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), tsh_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem tsh_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, tsh_Phat_real, tsh_Phat_inv, Complex.ofReal_re]
  rw [tsh_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem tsh_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, tsh_circ_smul, tsh_circ_sub, tsh_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, tsh_circ_Phat, RespData.Lap, Matrix.sub_apply,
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
private theorem tsh_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, tsh_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), tsh_offConst, ← tsh_circ_smul,
      ← tsh_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, tsh_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem tsh_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem tsh_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases tsh_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem tsh_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases tsh_cd_eq j with e | e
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
private theorem tsh_count (w : ℝ) :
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
      exact hk (Prod.ext (tsh_cd_zero _ h.1) (tsh_cd_zero _ h.2))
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
  have h1 := tsh_count_cd (l := l) R (by linarith)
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

/-- Parseval: `Σ_k |f̂_k|² = l² Σ_x f_x²`. -/
private theorem tsh_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := tsh_quad (fun _ => (1 : ℝ)) f
  rw [tsh_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (tsh_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem tsh_hat_le (f : Site l → ℝ) (k : Site l) :
    ‖∑ x, (f x : ℂ) * phase l k x‖ ≤ ∑ x, |f x| := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, tsh_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem tsh_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (tsh_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (tsh_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem tsh_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [tsh_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, tsh_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-! ### The lazy walk and the Nash iteration -/

/-- `c_x P_xb = T⁰_xb` for positive masses. -/
private theorem tsh_massP (d : RespData l) (hm : ∀ x, 0 < d.mass x) (x b : Site l) :
    d.mass x * d.P x b = d.T0 x b := by
  by_cases h : d.m = 0
  · simp [RespData.P, RespData.D, RespData.T0, h]
  · have := (hm x).ne'
    have := (hm b).ne'
    simp only [RespData.P, RespData.D, RespData.T0]
    field_simp

/-- `⟨f, 𝒫f⟩_c = ‖f‖²_{L²(c)} − f*𝓛f`. -/
private theorem tsh_lap_form (d : RespData l) (hm : ∀ x, 0 < d.mass x) (f : Site l → ℝ) :
    ∑ x, d.mass x * f x * ∑ b, d.P x b * f b =
      (∑ x, d.mass x * f x ^ 2) - f ⬝ᵥ (d.Lap *ᵥ f) := by
  simp only [dotProduct, mulVec, RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_sub, Finset.mul_sum]
  rw [show ∑ x, f x * (d.mass x * f x) = ∑ x, d.mass x * f x ^ 2 from
    Finset.sum_congr rfl fun x _ => by ring, sub_sub_cancel]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← tsh_massP d hm x b]
  ring

private theorem tsh_lazy_apply (P : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) (x : Site l) :
    (lazyP P *ᵥ f) x = (f x + ∑ b, P x b * f b) / 2 := by
  rw [lazyP, smul_mulVec, add_mulVec, one_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec, dotProduct]
  ring

/-- `⟨f, (I − 𝖯)f⟩_c = f*𝓛f/2`. -/
private theorem tsh_lazy_form (d : RespData l) (hm : ∀ x, 0 < d.mass x) (f : Site l → ℝ) :
    ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x = f ⬝ᵥ (d.Lap *ᵥ f) / 2 := by
  have h := tsh_lap_form d hm f
  have e : ∀ x, ((1 - lazyP (of d.P)) *ᵥ f) x = (f x - ∑ b, d.P x b * f b) / 2 := by
    intro x
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, tsh_lazy_apply]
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
private theorem tsh_nash (c ℓ b u : ℝ) (d : RespData l) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1)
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
  rw [tsh_lazy_form d hm f]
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
  have h2 : ∑ k, F k = (l : ℝ) ^ 2 * S2 := tsh_parseval f
  -- (iii) the split at `|ξ| = u/ℓ`
  set B : Site l → ℝ := fun k => if k = 0 ∨ freqNorm l k < u / ℓ then 1 else 0 with hB
  have hpt : ∀ k, F k ≤ B k * S1 ^ 2 + u⁻¹ ^ 2 * (min 1 (freqNorm l k ^ 2 / c) * F k) := by
    intro k
    have hF0 : 0 ≤ F k := sq_nonneg _
    by_cases hk : k = 0 ∨ freqNorm l k < u / ℓ
    · simp only [hB, hk, ↓reduceIte, one_mul]
      have := pow_le_pow_left₀ (norm_nonneg _) (tsh_hat_le f k) 2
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
          linarith [tsh_count (l := l) (u / ℓ)]
  have h3 : ∑ k, F k ≤ (1 + (l : ℝ) ^ 2 * (u / ℓ) ^ 2) * S1 ^ 2 +
      u⁻¹ ^ 2 * ((l : ℝ) ^ 2 * Sm) := by
    have e : (l : ℝ) ^ 2 * Sm = ∑ k, min 1 (freqNorm l k ^ 2 / c) * F k := by
      rw [hSm, ← mul_assoc, mul_inv_cancel₀ (tsh_l2 (l := l)).ne', one_mul]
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
      rw [h2, ← mul_assoc, inv_mul_cancel₀ (tsh_l2 (l := l)).ne', one_mul]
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
private theorem tsh_lazy_contr (d : RespData l) (hm : ∀ x, 0 < d.mass x)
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
    rw [tsh_lazy_apply]; simp only [of_apply, hPg]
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
private theorem tsh_seq (C₁ ε Λ : ℝ) (hC : 1 ≤ C₁) (hε : 0 ≤ ε) (a : ℕ → ℝ)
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
private theorem tsh_heat_core (c ℓ b : ℝ) (d : RespData l) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1)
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
  have hnash := fun u hu0 hu1 f => tsh_nash c ℓ b u d hℓ hcℓ hb hu0 hu1 hmass hL f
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
    rw [hPz, tsh_lazy_form d hm h]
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
    | succ n ih => rw [hg]; exact (tsh_lazy_contr d hm hrev hP0 hrow (g n)).1.trans ih
  have hAi : ∀ i, A (i + 1) ≤ A i - ∑ x, d.mass x * g i x * ((1 - Pz) *ᵥ g i) x := by
    intro i
    simp only [hA, hg]
    exact (tsh_lazy_contr d hm hrev hP0 hrow (g i)).2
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
  have hseq := tsh_seq C₁ ε (2 * ℓ ^ 2) hC1 (sq_nonneg _) a ha0 hmono hstep hstart j₁ hj₁ (j - j₁)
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

/-! ### The free symbol on the transition window -/

/-- The lower bound `cY⁻¹min(1, v²) ≤ a₀` of (19.3) [ts:freq], with `v = |ξ|/η` and
`η = Y/𝔪`. -/
private theorem tsh_gap_low {c C 𝔪 E : ℝ} {m : ℂ} (hgap : TsGapOrig l 𝔪 E m c C) (k : Site l) :
    c * min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  have h := (hgap.1 k).2.1
  simp only [Defs_freeZ_im] at h
  exact h

/-- `a₀ > 0` off the zero frequency. -/
private theorem tsh_gap_pos {c C 𝔪 E : ℝ} {m : ℂ} (hc : 0 < c) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (hgap : TsGapOrig l 𝔪 E m c C) (k : Site l) (hk : k ≠ 0) :
    0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  refine lt_of_lt_of_le ?_ (tsh_gap_low hgap k)
  have hv : 0 < freqNorm l k / (m.im / 𝔪) := div_pos (tsh_freqNorm_pos k hk) (by positivity)
  have : 0 < min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) := lt_min one_pos (pow_pos hv 2)
  positivity

/-- The reference flow (13.1) at a free root: `Y > 0`, `c₀° = γ²Y³`, and `𝓛̄_s` is the circulant
of the symbol equal to `0` at `ξ = 0` and to `c₀a₀/(1 + (e^s − 1)a₀)` elsewhere. -/
private theorem tsh_flow {c C 𝔪 E : ℝ} {m : ℂ} (hc : 0 < c) (h𝔪 : 0 < 𝔪)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : TsGapOrig l 𝔪 E m c C) (s : ℝ) (hs : 0 ≤ s) :
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 ∧
      refL d0.Lap (d0.β / d0.m) s = inverse_circ (fun k => if k = 0 then 0 else
        (((1 / 𝔪) ^ 2 * m.im ^ 3 *
            (1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re))⁻¹ +
          ((1 / 𝔪) ^ 2 * m.im ^ 3)⁻¹ * (Real.exp s - 1))⁻¹) := by
  intro d0
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hY, hc₀, -, hLap0⟩ := tsh_free E (1 / 𝔪) hγ m hm
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℝ,
      A = fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (tsh_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by rw [hA]; simp only [tsh_Phat_zero E (1 / 𝔪) hγ m hm, sub_self]
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by
    rw [hA]; exact tsh_gap_pos hc h𝔪 hY hgap k hk
  have hc₀pos : 0 < (1 / 𝔪) ^ 2 * m.im ^ 3 := by positivity
  obtain ⟨-, hL⟩ := tsh_ref A hAeven hA0 hApos _ hc₀pos s hs
  refine ⟨hY, hc₀, ?_⟩
  have hd0 : d0.Lap = inverse_circ (fun k => (1 / 𝔪) ^ 2 * m.im ^ 3 * A k) := by
    rw [hA, ← hc₀]; exact hLap0
  rw [show d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 from hc₀, hd0, hL, hA]

/-- The scalar bound behind (13.40) [cl:cells] on the transition window: if
`a ≥ cY⁻¹min(1, v²)`, `v = |ξ|𝔪/Y`, `0 ≤ s` and `Y ≤ e^s`, then the symbol
`c₀a/(1 + (e^s − 1)a)` of `𝓛̄_s` is at least `(min(1, c)/2) c_s min(1, |ξ|²/c_s)`. -/
private theorem tsh_symbol_low (c 𝔪 Y s fn a : ℝ) (hc : 0 < c) (h𝔪 : 0 < 𝔪) (hY : 0 < Y)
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

/-! ### The lower form and the heat bound -/

/-- The lower form behind (13.41) [cl:heat] under (19.3) [ts:freq]: if `(1/2)𝓛̄_s ≼ 𝓛`, `0 ≤ s`
and `Y ≤ e^s`, then with `c_s = c₀°e^{−s}`,
`(min(1, c)/4) c_s L⁻² Σ_k min(1, |ξ_k|²/c_s)|f̂_k|² ≤ f*𝓛f`. -/
theorem tsSmoothHeat_low {c C 𝔪 E : ℝ} {m : ℂ} (hc : 0 < c) (h𝔪 : 0 < 𝔪)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : TsGapOrig l 𝔪 E m c C) (s : ℝ) (hs : 0 ≤ s)
    (hYs : m.im ≤ Real.exp s) (Lap : Matrix (Site l) (Site l) ℝ)
    (hLoew : LoewnerLe ((1 / 2 : ℝ) • refL (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
      ((1 / 𝔪) ^ 2 * m.im ^ 3) s) Lap) (f : Site l → ℝ) :
    min 1 c / 4 * ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s)) * (((l : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm l k ^ 2 / ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s))) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (Lap *ᵥ f) := by
  obtain ⟨hY, hc₀, hL⟩ := tsh_flow hc h𝔪 hm hgap s hs
  have hc' : 0 < min 1 c := lt_min one_pos hc
  have hbar : min 1 c / 2 * ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s)) * (((l : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm l k ^ 2 / ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s))) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤
      f ⬝ᵥ (refL (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
        ((1 / 𝔪) ^ 2 * m.im ^ 3) s *ᵥ f) := by
    rw [← hc₀, hL, tsh_quad, hc₀, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · subst hk
      have : freqNorm l 0 = 0 := by simp [freqNorm, cyclicDist]
      simp [this]
    · simp only [hk, ↓reduceIte]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact tsh_symbol_low c 𝔪 m.im s _ _ hc h𝔪 hY hs hYs
        (tsh_gap_pos hc h𝔪 hY hgap k hk) (tsh_gap_low hgap k)
  have h2 := hLoew f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  linarith

/-- (13.41) [cl:heat] and the lazy iterates of §13.9 on the transition window: under (19.3)
[ts:freq], `0 ≤ r`, `Y ≤ e^r`, `ℓ_r ≤ L` and `ℓ_r ≤ 𝔪^A`, with `𝖯 = (I + 𝒫_r)/2`,
`‖f‖² ≲ (u² + (ℓ_r/L)²)‖f‖₁² + u⁻²⟨f, (I − 𝖯)f⟩` for `0 < u ≤ 1`, and
`‖𝖯^j‖_{L¹(c)→L²(c)} ≲ j^{−1/2} + ℓ_r/L` for `j ≥ C''log 𝔪`, with constants depending on the
gap constant `c` and on `A` only. -/
theorem tsSmoothHeat_heat (c A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    ∃ Ch C'' : ℝ, 0 < Ch ∧ 0 ≤ C'' ∧ ∀ (C 𝔪 : ℝ), Real.exp 1 ≤ 𝔪 → ∀ (l : ℕ) [NeZero l],
    ∀ (E : ℝ) (m : ℂ), FreeRoot l E (1 / 𝔪) m → TsGapOrig l 𝔪 E m c C →
    ∀ (r : ℝ) (d : RespData l),
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-r)) ^ (-(1 / 2 : ℝ))
    let Pz := lazyP (of d.P)
    (∀ x, c₀ * Real.exp (-r) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-r)) →
    (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
    (∀ a, ∑ b, d.P a b = 1) →
    LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ r) d.Lap → 0 ≤ r → m.im ≤ Real.exp r → ℓ ≤ l →
    ℓ ≤ 𝔪 ^ A →
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ f : Site l → ℝ,
      ∑ x, d.mass x * f x ^ 2 ≤ Ch * ((u ^ 2 + (ℓ / l) ^ 2) * (∑ x, d.mass x * |f x|) ^ 2 +
        u⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - Pz) *ᵥ f) x)) ∧
      ∀ j : ℕ, C'' * Real.log 𝔪 ≤ j → ∀ f : Site l → ℝ,
        ∑ x, d.mass x * ((Pz ^ j) *ᵥ f) x ^ 2 ≤
          (Ch * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + Ch * ℓ / l)) ^ 2 *
            (∑ x, d.mass x * |f x|) ^ 2 := by
  have hc' : 0 < min 1 c := lt_min one_pos hc
  set b : ℝ := min 1 c / 4 with hb
  have hb0 : 0 < b := by positivity
  set C₁ : ℝ := 8 + 4 / b with hC₁
  have hC1 : 1 ≤ C₁ := by have : 0 ≤ 4 / b := by positivity
                          linarith
  refine ⟨4 * (8 + 4 / b), 8 * A * C₁ + 2, by positivity, by positivity, ?_⟩
  intro C 𝔪 h𝔪 l _ E m hm hgap r d d0 c₀ ℓ Pz hmass hrev hP0 hrow hLoew hr0 hYr hℓl hℓA
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (Real.one_le_exp zero_le_one) h𝔪
  have h𝔪00 : 0 < 𝔪 := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪00).2 h𝔪
  obtain ⟨hY, hc₀e, -⟩ := tsh_flow hc h𝔪00 hm hgap r hr0
  have hc₀' : c₀ = (1 / 𝔪) ^ 2 * m.im ^ 3 := hc₀e
  have hc₀ : 0 < c₀ := by rw [hc₀']; positivity
  have hL' := tsSmoothHeat_low hc h𝔪00 hm hgap r hr0 hYr d.Lap (by rw [← hc₀']; exact hLoew)
  rw [← hc₀', ← hb] at hL'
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
  obtain ⟨hN, hI⟩ := tsh_heat_core c ℓ b d hℓ hcℓ hb0 hmass' hrev hP0 hrow hL'
  refine ⟨fun u hu0 hu1 f => ?_, fun j hj f => ?_⟩
  · refine (hN u hu0 hu1 f).trans ?_
    have hD : 0 ≤ ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x := by
      rw [tsh_lazy_form d hm f]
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

/-! ### The size frame and the multipliers of `Q̄_s` -/

private theorem tsh_height (𝔪 E : ℝ) (h𝔪 : 1 ≤ 𝔪) : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have h1 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hpos, mul_add, mul_one_div, div_self h𝔪0.ne']
    linarith [mul_nonneg h𝔪0.le (abs_nonneg E)]
  unfold heightFn
  linarith [max_le (Real.log_nonneg h𝔪) h1]

/-- The size frame of §19.2 under (19.2) [ts:root]: `c ≤ Y ≤ C(1 + log 𝔪)`, `Y ≤ 𝔪` and
`(C + 1/8)Y + 2/c ≤ 𝔪²` for large `𝔪`. -/
theorem tsSmoothHeat_scale (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ 𝔪₁ : ℝ, 2 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ (E : ℝ) (m : ℂ), TsRoot 𝔪 E m c C →
    c ≤ m.im ∧ m.im ≤ C * (1 + Real.log 𝔪) ∧ m.im ≤ 𝔪 ∧
      (C + 1 / 8) * m.im + 2 / c ≤ 𝔪 ^ 2 := by
  refine ⟨max (max 2 (9 * C ^ 2)) (C + 1 / 8 + 2 / c),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 E m hR
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h2, h9⟩, hK⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  obtain ⟨-, hlo, hhi, -, -⟩ := hR
  have hH1 := Defs_one_le_heightFn 𝔪 E
  have hcY : c ≤ m.im := le_trans (le_mul_of_one_le_right hc.le hH1) hlo
  have hHl := tsh_height 𝔪 E h𝔪1
  have hYl : m.im ≤ C * (1 + Real.log 𝔪) := hhi.trans (mul_le_mul_of_nonneg_left hHl hC.le)
  have hlog : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
    have h := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hsq1 : 1 ≤ Real.sqrt 𝔪 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h𝔪1
  have h3C : 3 * C ≤ Real.sqrt 𝔪 := by
    rw [show 3 * C = Real.sqrt ((3 * C) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hY𝔪 : m.im ≤ 𝔪 := by
    refine hYl.trans ?_
    have e : Real.sqrt 𝔪 * Real.sqrt 𝔪 = 𝔪 := Real.mul_self_sqrt h𝔪0.le
    have h4 : C * (1 + Real.log 𝔪) ≤ 3 * C * Real.sqrt 𝔪 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq1 hC.le, mul_le_mul_of_nonneg_left hlog hC.le]
    have h5 := mul_le_mul_of_nonneg_right h3C (Real.sqrt_nonneg 𝔪)
    linarith
  refine ⟨hcY, hYl, hY𝔪, ?_⟩
  calc (C + 1 / 8) * m.im + 2 / c ≤ (C + 1 / 8) * 𝔪 + 2 / c * 𝔪 :=
        add_le_add (mul_le_mul_of_nonneg_left hY𝔪 (by linarith))
          (le_mul_of_one_le_right (by positivity) h𝔪1)
    _ = (C + 1 / 8 + 2 / c) * 𝔪 := by ring
    _ ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right hK h𝔪0.le
    _ = 𝔪 ^ 2 := (sq 𝔪).symm

private theorem tsh_inversion (x : Site l → ℂ) (a : Site l) :
    x a = ∑ k, ((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * phase l k a := by
  have horth : ∀ b, ∑ k : Site l, phase l k (-b) * phase l k a =
      if b = a then (l : ℂ) ^ 2 else 0 := by
    intro b
    have h := phase_sum (L := l) (a - b)
    simp only [sub_eq_zero] at h
    rw [if_congr eq_comm rfl rfl, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← tsh_phase_add, tsh_phase_comm, neg_add_eq_sub]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  calc x a = ((l : ℂ) ^ 2)⁻¹ * ∑ b, x b * ∑ k : Site l, phase l k (-b) * phase l k a := by
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        field_simp
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
        ring

/-- Inversion of a matrix with nonzero multipliers on all characters. -/
private theorem tsh_eigen_inv (A : Matrix (Site l) (Site l) ℂ) (μ : Site l → ℂ)
    (hA : ∀ ξ, A *ᵥ phase l ξ = μ ξ • phase l ξ) (hμ : ∀ ξ, μ ξ ≠ 0) :
    IsUnit A.det ∧ ∀ ξ, A⁻¹ *ᵥ phase l ξ = (μ ξ)⁻¹ • phase l ξ := by
  have hsurj : Function.Surjective A.mulVec := by
    intro x
    refine ⟨∑ k, (((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * (μ k)⁻¹) • phase l k, ?_⟩
    rw [Matrix.mulVec_sum]
    funext a
    rw [Finset.sum_apply, tsh_inversion x a]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA k, smul_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_right₀ (hμ k)]
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  refine ⟨hdet, fun ξ => ?_⟩
  have h : A *ᵥ ((μ ξ)⁻¹ • phase l ξ) = phase l ξ := by
    rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ (hμ ξ), one_smul]
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, h]

private theorem tsh_qhat_le (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (ξ : Site l) : ‖freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ‖ ≤ 1 := by
  have h0 := tsh_Phat_zero E γ hγ m hm
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m
  have hS : γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 = 1 := by
    rw [← h0]
    simp only [freePhat, tsh_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re,
      Finset.mul_sum]
  calc ‖freeQhat l γ z ξ‖ ≤ ∑ x : Site l, ‖(γ : ℂ) * freeKernel l z 0 x ^ 2 * phase l ξ x‖ :=
        norm_sum_le _ _
    _ = γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_mul, tsh_phase_norm, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hγ.le, mul_one]
    _ = 1 := hS

private theorem tsh_Q0_eigen (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (hY : 0 < m.im) (ξ : Site l) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    analyticQ d0.G d0.β *ᵥ phase l ξ = freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ • phase l ξ := by
  intro d0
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
    rw [← tsh_phase_add, sub_add_cancel]]
  ring

/-- `‖Q̄_s‖ ≤ e^{−s}/min(1, c)` for the reference flow (13.1) at a free root with
`1 − Re q̂ ≥ c`, the first bound of (19.3) [ts:freq]. -/
theorem tsSmoothHeat_refQ (E γ c : ℝ) (hγ : 0 < γ) (hc : 0 < c) (m : ℂ)
    (hm : FreeRoot l E γ m) (hY : 0 < m.im)
    (hgap : ∀ ξ : Site l, c ≤ 1 - (freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ).re)
    (s : ℝ) (hs : 0 ≤ s) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    OpNormLe (refQ (analyticQ d0.G d0.β) s) (Real.exp (-s) / min 1 c) := by
  intro d0
  set Q0 := analyticQ d0.G d0.β with hQ0
  set q : Site l → ℂ := fun ξ => freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ with hq
  set e : ℂ := ((Real.exp (-s) : ℝ) : ℂ) with he
  set t : ℂ := ((1 - Real.exp (-s) : ℝ) : ℂ) with ht
  have hsc := fun ξ => refQ_scalar (min 1 c) (lt_min one_pos hc) (min_le_left _ _) (q ξ)
    (tsh_qhat_le E γ hγ m hm ξ) ((min_le_right _ _).trans (hgap ξ)) s hs
  have hQe : ∀ ξ, Q0 *ᵥ phase l ξ = q ξ • phase l ξ := fun ξ =>
    tsh_Q0_eigen E γ hγ m hm hY ξ
  have hA : ∀ ξ, (1 - t • Q0) *ᵥ phase l ξ = (1 - t * q ξ) • phase l ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, smul_mulVec, hQe, smul_smul, sub_smul, one_smul]
  obtain ⟨-, hAi⟩ := tsh_eigen_inv _ _ hA fun ξ => (hsc ξ).1
  have hR : ∀ ξ, refQ Q0 s *ᵥ phase l ξ = (e * q ξ / (1 - t * q ξ)) • phase l ξ := fun ξ => by
    rw [refQ, ← mulVec_mulVec, hAi ξ, mulVec_smul, smul_mulVec, hQe, smul_smul, smul_smul]
    congr 1
    rw [he, div_eq_mul_inv]
    ring
  exact opNormLe_of_phase_eigen _ _ _ hR fun ξ => (hsc ξ).2.2.1

/-! ### The caps of `Q` and `𝒫^♮` on a step ball -/

set_option maxHeartbeats 1000000 in
/-- The derivative caps of `𝒫^♮ = β|G|^{∘2}` on a step ball (the noise of (13.12) [cl:analytic]
for `X = 𝒫^♮`): at a state `0 ≤ s ≤ log 𝔪` where the margins of §19.2 hold, along the
continuation step from `ν₀` the entries of `𝒫^♮` are `C³` on the ball
`‖Z' − Z‖_∞ + |s' − s| < V^{−A₁}/C₁`, `V = L²`, with derivatives of order `1` to `3` at most
`C₁V^{A₁}`; the continuation step succeeds on the ball. -/
private theorem tsh_pNatCaps (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪 c m p ν₀ →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    (∀ q ∈ W, (contStep E (1 / 𝔪) ρ q ν₀).isSome) ∧ ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => pNat d) ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j
        (fun q' => comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => pNat d) ν₀ q' a b) q‖ ≤
          C₁ * V ^ A₁ := by
  intro hc hC hCL haρ
  obtain ⟨𝔪b, -, hbranch⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪w, -, hwin⟩ := tsSmoothHeat_scale c C hc hC
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 c]
  set Ca := 4 / min 1 c with hCadef
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch Ca hCa
  obtain ⟨Cf, hCf, hXc⟩ := fourthX_caps
  set C₁ := max (1000 * Ca) (9 * Cf * (Cd + 36) ^ 6) with hC₁
  set A₁ := max (6 * A + 14) (18 + aρ) with hA₁
  refine ⟨C₁, A₁, max (max 𝔪b 𝔪w) (max (1000 * Ca) 64),
    le_trans (by linarith) (le_max_left _ _), le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hev hl hlC E m hfr p ν₀ hs0 hsT hmarg V ρ W
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪w : 𝔪w ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪r := le_trans (le_max_right _ _) h𝔪
  have h𝔪Ca : 1000 * Ca ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪r
  have h𝔪64 : 64 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪r
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hcY, -, hY𝔪, hYV⟩ := hwin 𝔪 h𝔪w E m hfr.2.2.2.2.1
  have hmn : ‖m‖ ≤ C * m.im := hfr.2.2.2.2.1.2.2.2.1
  have hY0 : 0 < m.im := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have h𝔪8 : 𝔪 ^ 8 ≤ V := by
    have h1 : (𝔪 ^ 7) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    have h2 : 𝔪 ^ 8 ≤ 𝔪 ^ 14 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    calc 𝔪 ^ 8 ≤ (𝔪 ^ 7) ^ 2 := by rw [← pow_mul]; exact h2
      _ ≤ _ := h1
  have h𝔪78 : 𝔪 ^ 7 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have h𝔪2 : 𝔪 ^ 2 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) h𝔪8
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hes : Real.exp p.2 ≤ 𝔪 ^ 7 := by
    calc Real.exp p.2 ≤ Real.exp (Real.log 𝔪) := Real.exp_le_exp.mpr hsT
      _ = 𝔪 := Real.exp_log h𝔪0
      _ ≤ 𝔪 ^ 7 := le_self_pow₀ h𝔪1 (by norm_num)
  have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hS3 : Real.exp (p.2 + 1) ≤ 3 * 𝔪 ^ 7 := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos p.2, Real.exp_pos 1]
  -- the branch at the node
  obtain ⟨hst, hνp, hsomeU, hy, -⟩ :=
    hbranch 𝔪 h𝔪b 𝔪 l hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  clear hbranch hwin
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
    have hna : ‖ν₀ a‖ ≤ C * m.im + m.im / 8 := by
      have := norm_le_norm_add_norm_sub' (ν₀ a) m
      linarith
    have hia : 1 / (ν₀ a).im ≤ 2 / c := by
      rw [div_le_div_iff₀ (by linarith [(hyν a).1]) hc]
      linarith [(hyν a).1]
    change ‖ν₀ a‖ + 1 / (ν₀ a).im ≤ V
    calc ‖ν₀ a‖ + 1 / (ν₀ a).im ≤ (C + 1 / 8) * m.im + 2 / c := by linarith
      _ ≤ V := (hYV.trans h𝔪2).trans h𝔪8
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
  have hρY : ρ ≤ m.im / 2 := by
    have h1 : 1 / (1000 * Ca) = min 1 c / 4000 := by
      rw [hCadef]; field_simp; norm_num
    have h2 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    have h3 : min 1 c / 4000 * V ^ (-18 : ℝ) ≤ min 1 c / 4000 :=
      mul_le_of_le_one_right (by positivity) h2
    rw [h1] at hρle
    linarith [min_le_right 1 c]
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
  refine ⟨fun q hq => hsomeU q (hWU q hq), fun a b => ?_⟩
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
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hband b).1 (sq_nonneg ‖G a
            b‖))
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
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun q k =>
    ∑ j, (if k = a ∧ j = a then (1 : ℂ) else 0) * (branchData 𝔪 E (1 / 𝔪) ν' q).G j b with hw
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
  have hsel : ∀ k j : Site l, ‖(if k = a ∧ j = a then (1 : ℂ) else 0)‖ ≤ 1 := fun k j => by
    split_ifs <;> simp
  have hwcaps := fun k => typicalImproveSteps_sumCaps hWo
    (fun j => if k = a ∧ j = a then (1 : ℂ) else 0)
    (fun j q => (branchData 𝔪 E (1 / 𝔪) ν' q).G j b) (fun j => hGcd j b)
    (K := Cd * V ^ A) (fun j => hsel k j)
    (fun j q hq jj hjj => (hcapsU q (hWU q hq) jj hjj).2 j b)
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
    · calc ‖w q k‖ ≤ ∑ j, ‖(if k = a ∧ j = a then (1 : ℂ) else 0) *
            (branchData 𝔪 E (1 / 𝔪) ν' q).G j b‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Site l, 6 * V := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            calc _ ≤ 1 * (6 * V) := mul_le_mul (hsel k j)
                  (hGval q hqW j b) (norm_nonneg _) zero_le_one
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
  have hXeq : (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => pNat d) ν₀ q a b) =
      fun q => ((Real.exp q.2 * (∑ k, ‖w q k‖ ^ 2) / ((fun _ : ℝ => (1 : ℝ)) q.2 * (y q).im ^ 2) :
        ℝ) : ℂ) := by
    funext q
    have hsum : ∑ k, ‖w q k‖ ^ 2 = ‖(branchData 𝔪 E (1 / 𝔪) ν' q).G a b‖ ^ 2 := by
      rw [Finset.sum_eq_single a (fun k _ hk => by simp [hw, hk]) (by simp)]
      simp [hw]
    have hyim : (y q).im = Real.sqrt 𝔪 * Real.exp q.2 := by
      change (((Real.sqrt 𝔪 * Real.exp q.2 : ℝ) : ℂ) * Complex.I).im = _
      rw [Complex.mul_I_im, Complex.ofReal_re]
    rw [hsum, hyim]
    simp only [comparisonNode_fn, pNat, clData, branchData, of_apply, Matrix.smul_apply,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, remVar, hν']
    congr 1
    have he := Real.exp_pos q.2
    have hm0 := hY0.ne'
    rw [abs_of_pos (inv_pos.mpr hY0), Real.exp_neg, show (Real.sqrt 𝔪 * Real.exp q.2) ^ 2 =
      𝔪 * Real.exp q.2 ^ 2 by rw [mul_pow, Real.sq_sqrt h𝔪0.le]]
    field_simp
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

/-- The derivative caps of `Q = βG∘G` and `𝒫^♮ = β|G|²` on a step ball (the noise of (13.12)
[cl:analytic]): at a state `0 ≤ s ≤ log 𝔪` where the margins of §19.2 hold, the continuation
step from `ν₀` succeeds on `‖Z' − Z‖_∞ + |s' − s| < V^{−A₁}/C₁`, `V = L²`, and the entries of
`Q` and `𝒫^♮` along it are `C³` there with derivatives of order `1` to `3` at most
`C₁V^{A₁}`. -/
theorem tsSmoothHeat_caps (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪 c m p ν₀ →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    (∀ q ∈ W, (contStep E (1 / 𝔪) ρ q ν₀).isSome) ∧
      ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ X ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j
        (fun q' => comparisonNode_fn E (1 / 𝔪) m.im ρ X ν₀ q' a b) q‖ ≤ C₁ * V ^ A₁ := by
  intro hc hC hCL haρ
  obtain ⟨Cp, Ap, 𝔪p, hCp, hAp, hP⟩ := tsh_pNatCaps c C CL aρ hc hC hCL haρ
  obtain ⟨Cq, Aq, 𝔪q, hCq, hAq, hQ⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  refine ⟨max Cp Cq, max Ap Aq, max 𝔪p 𝔪q, hCp.trans (le_max_left _ _),
    hAp.trans (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hev hl hlC E m hfr p ν₀ hs0 hsT hmarg V ρ W
  have hV1 : 1 ≤ V := tsEvent_V1
  have hrad : ∀ C' A' : ℝ, 1 ≤ C' → C' ≤ max Cp Cq → A' ≤ max Ap Aq →
      1 / max Cp Cq * V ^ (-max Ap Aq) ≤ 1 / C' * V ^ (-A') := fun C' A' h1 h2 h3 =>
    mul_le_mul (one_div_le_one_div_of_le (by linarith) h2)
      (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)) (by positivity) (by positivity)
  have hcap : ∀ C' A' : ℝ, 1 ≤ C' → C' ≤ max Cp Cq → A' ≤ max Ap Aq →
      C' * V ^ A' ≤ max Cp Cq * V ^ max Ap Aq := fun C' A' h1 h2 h3 =>
    mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le hV1 h3) (by positivity) (by linarith)
  obtain ⟨hs, hPc⟩ := hP 𝔪 ((le_max_left _ _).trans h𝔪) l hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  obtain ⟨-, hQc⟩ := hQ 𝔪 ((le_max_right _ _).trans h𝔪) 𝔪 l hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  have hWp := fun q (hq : q ∈ W) =>
    lt_of_lt_of_le hq (hrad Cp Ap hCp (le_max_left _ _) (le_max_left _ _))
  have hWq := fun q (hq : q ∈ W) =>
    lt_of_lt_of_le hq (hrad Cq Aq hCq (le_max_right _ _) (le_max_right _ _))
  refine ⟨fun q hq => hs q (hWp q hq), fun X hX a b => ?_⟩
  rcases hX with rfl | rfl
  · obtain ⟨h1, h2⟩ := hQc (fun d => analyticQ d.G d.β)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))) a b
    exact ⟨h1.mono hWq, fun q hq j hj => (h2 q (hWq q hq) j hj).trans
      (hcap Cq Aq hCq (le_max_right _ _) (le_max_right _ _))⟩
  · obtain ⟨h1, h2⟩ := hPc a b
    exact ⟨h1.mono hWp, fun q hq j hj => (h2 q (hWp q hq) j hj).trans
      (hcap Cp Ap hCp (le_max_left _ _) (le_max_left _ _))⟩

set_option maxHeartbeats 1000000 in
/-- One grid step of `Q` and of `𝒫^♮` from a node `k < n` with the margins of §19.2 whose step
lies in the ball of radius `V^{−A₁}/C₁`, `V = L²` (the grid form of (13.12) [cl:analytic]): the
positive solution continues through the continuation step, and each entry of
`X ∈ {Q, 𝒫^♮}` moves by `Δs·𝓛X + ∑_y ΔZ_y∂_yX + (v/2)(wᵀHw − tr H)` plus a remainder at most
`C₁V^{A₁}(‖ΔZ‖_∞³ + Δs^{3/2})`, `H = (∂²_{yy'}X)`, `ΔZ = √v w`. -/
theorem tsSmoothHeat_expand (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (ω : GridSpace (Site l) n Ωs) (k : ℕ), k < n → tsStep_good E 𝔪 c ρ m g ω k →
    let ν₀ := (rootPath E γ ρ m g ω k).getD 0
    let p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k)
    let ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω
    let Δs := gridTime g (k + 1) - gridTime g k
    let w : Site l → ℂ := fun y => (drawAt ω k y : ℂ)
    ‖ΔZ‖ + Δs < 1 / C₁ * V ^ (-A₁) →
    rootPath E γ ρ m g ω (k + 1) =
        some ((contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν₀).getD 0) ∧
      ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ a b : Site l,
        let F := comparisonNode_fn E γ m.im ρ X ν₀
        let H := comparisonStep_quad F p a b
        ‖X (clData E γ m.im (gridX g γ (k + 1) ω, gridTime g (k + 1))
              ((rootPath E γ ρ m g ω (k + 1)).getD 0)) a b -
            X (clData E γ m.im p ν₀) a b - (Δs : ℂ) * genM γ F p a b -
            (∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b) -
            ((g.stepVarN γ k / 2 : ℝ) : ℂ) * (w ⬝ᵥ (H *ᵥ w) - H.trace)‖ ≤
          C₁ * V ^ A₁ * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)) := by
  intro hc hC hCL haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ := tsSmoothHeat_caps c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪b, -, hbranch⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  refine ⟨3 * C₁, A₁ + 1, max (max 𝔪c 𝔪b) 1, by linarith, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hev hl hlC E m hfr n Ωs _ g hT γ V ρ ω k hk hgood ν₀ p ΔZ Δs w hball
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hγ0 : 0 ≤ γ := by positivity
  have hs0 : 0 ≤ p.2 := (typicalImproveSteps_time g k).1
  have hsT : p.2 ≤ Real.log 𝔪 := (typicalImproveSteps_time g k).2.1.trans hT
  have hmarg : tsMargin E 𝔪 c m p ν₀ := hgood.2
  obtain ⟨hsome, hc⟩ := hcaps 𝔪 h𝔪c l hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  obtain ⟨-, hνp, -⟩ := hbranch 𝔪 h𝔪b 𝔪 l hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  have hνp' : (contStep E γ ρ p ν₀).getD 0 = ν₀ := hνp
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
  obtain ⟨hWo, hWc⟩ := tsEvent_W p r
  obtain ⟨hv0, hvle, hvsub⟩ := typicalImproveSteps_stepVar g hγ0 k
  have hΔs0 : 0 ≤ Δs := (typicalImproveSteps_time g k).2.2.1
  have hball' : ‖ΔZ‖ + Δs < 1 / (3 * C₁) * V ^ (-(A₁ + 1)) := hball
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqW : q ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |q.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact lt_of_lt_of_le hball' hrad
  have hroot : rootPath E γ ρ m g ω k = some ν₀ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hgood.1
    change rootPath E γ ρ m g ω k = some ((rootPath E γ ρ m g ω k).getD 0)
    rw [hv]
    rfl
  have hsucc := rootPath_succ_eq E γ ρ m g ω k ν₀ hroot (hsome q hqW)
  refine ⟨hsucc, ?_⟩
  intro X hX a b F H
  obtain ⟨hFd, hFb⟩ := hc X hX a b
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    have := norm_nonneg ΔZ
    change Δs ≤ 1
    have h1 : 1 / (3 * C₁) * V ^ (-(A₁ + 1)) ≤ 1 := by
      have h1 : 1 / (3 * C₁) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h2 : V ^ (-(A₁ + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤ remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := q) (γ := γ)
    (K := C₁ * V ^ A₁) (v := g.stepVarN γ k) hWo hWc hFd hpW hqW
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hγ0 hΔs0 hΔs1 hv
  have e1 : X (clData E γ m.im (gridX g γ (k + 1) ω, gridTime g (k + 1))
      ((rootPath E γ ρ m g ω (k + 1)).getD 0)) a b = F q a b := by
    rw [hsucc]
    rfl
  have e2 : X (clData E γ m.im p ν₀) a b = F p a b := by
    change _ = X (clData E γ m.im p ((contStep E γ ρ p ν₀).getD 0)) a b
    rw [hνp']
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) =
      ∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b := by
    change fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 ΔZ = _
    conv_lhs => rw [← Finset.univ_sum_single ΔZ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (ΔZ y) = ΔZ y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := gridX_succ_sub g γ k hk ω
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => q.1 - p.1) =
      (g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) := by
    change iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => ΔZ) = _
    rw [iteratedFDeriv_two_apply, tsEvent_bilin, hZ]
    simp only [dotProduct, mulVec, Finset.mul_sum, H, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have hs : ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * (Real.sqrt (g.stepVarN γ k) : ℝ) =
        (g.stepVarN γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    push_cast
    linear_combination (↑(drawAt ω k y) * ↑(drawAt ω k y') *
      (fderiv ℝ (fderiv ℝ fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)) (Pi.single y' 1)) * hs
  have e6 : H.trace = ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
      (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, H, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e1, e2, e3, ← e4, e6]
  rw [e5] at ht
  have hcard := typicalImproveSteps_card (l := l)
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
  have eΔ : ((q.2 - p.2 : ℝ) : ℂ) = (Δs : ℂ) := rfl
  rw [eΔ] at ht
  calc _ = ‖F q a b - F p a b - (Δs : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) -
        (1 / 2 : ℂ) * ((g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) -
          (g.stepVarN γ k : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
            (fun _ => Pi.single y 1))‖ := by
        congr 1
        push_cast
        ring
    _ ≤ _ := ht
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hR

/-- `𝒫^♮` along the continuation step is a Borel function of the state and the previous
root. -/
private theorem tsh_pNat_fn_meas (E γ Y ρ : ℝ) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ (fun d => pNat d) q.2 q.1 := by
  obtain ⟨hG, hβ, -, -⟩ := tsEvent_clData_measurable (l := l) E γ Y
  have hX : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      pNat (clData E γ Y q.1 q.2) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [pNat, of_apply]
    have := hG.eval_matrix (i := a) (j := b)
    fun_prop
  exact hX.comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2)

set_option maxHeartbeats 1000000 in
/-- The first- and second-order coefficients of `𝒫^♮` at node `j`, kept where the margins of
§19.2 hold, are measurable for the past at `j` (the noise of (13.12) [cl:analytic] for
`X = 𝒫^♮`). -/
private theorem tsh_pNatMeas (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ j : ℕ,
      (∀ y, Measurable[gridPast j]
        (tsStep_linProc (Ωs := Ωs) E 𝔪 c ρ m g (fun d : RespData l => pNat d) j y)) ∧
      ∀ a b, Measurable[gridPast j]
        (tsStep_quadProc (Ωs := Ωs) E 𝔪 c ρ m g (fun d : RespData l => pNat d) j a b) :=
  by
  intro hc hC hCL haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ := tsSmoothHeat_caps c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪s, hmeas⟩ := tsStep_measurable c C CL aρ hc hC hCL haρ
  refine ⟨max 𝔪c 𝔪s, ?_⟩
  intro 𝔪 h𝔪 l _ hev hl hlC E m hfr n Ωs _ g hT ρ j
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    tsEvent_gridX_measurable g _ le_rfl
  obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
  have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  set S := {ω : GridSpace (Site l) n Ωs | tsStep_good E 𝔪 c ρ m g ω j} with hSdef
  have hS : MeasurableSet[gridPast j] S :=
    (hmeas 𝔪 h𝔪s 𝔪 l hev hl hlC E m hfr n Ωs g hT j).1
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  have hcs : ∀ ω ∈ S, ∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ
      (fun d => pNat d) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b)
      {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
        |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁)} :=
    fun ω hω a b => ((hcaps 𝔪 h𝔪c l hev hl hlC E m hfr (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (typicalImproveSteps_time g j).1
      ((typicalImproveSteps_time g j).2.1.trans hT) hω.2).2 _ (Or.inr rfl) a b).1
  have hfm : ∀ a b, ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => pNat d)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
    fun a b z hz => ((tsh_pNat_fn_meas E (1 / 𝔪) m.im ρ).comp (hpν z hz)).eval_matrix
  refine ⟨fun y => ?_, fun a b => ?_⟩
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    have e : (fun ω => tsStep_linProc E 𝔪 c ρ m g (fun d => pNat d) j y ω a b) =
        S.indicator (fun ω => fderiv ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ
          (fun d => pNat d) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : tsStep_good E 𝔪 c ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [tsStep_linProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [tsStep_linProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine tsEvent_meas_fderiv hS _ (fun t => hfm a b _ (hZ.add measurable_const)) fun ω hω => ?_
    exact (tsEvent_slice (hcs ω hω a b) (by simpa using hr0)).differentiableAt (by norm_num)
  · refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => tsStep_quadProc E 𝔪 c ρ m g (fun d => pNat d) j a b ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ
          (fun d => pNat d) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : tsStep_good E 𝔪 c ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [tsStep_quadProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [tsStep_quadProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine tsEvent_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm a b _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (tsEvent_slice (hcs ω hω a b) hz).differentiableAt (by norm_num))
      fun ω hω => ?_
    exact ((tsEvent_slice (hcs ω hω a b) (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)

/-- The first- and second-order coefficients of `Q` and of `𝒫^♮` at node `j`, kept where the
margins of §19.2 hold, are measurable for the past at `j` ((13.12) [cl:analytic]). -/
theorem tsSmoothHeat_measurable (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ j : ℕ,
      (∀ y, Measurable[gridPast j] (tsStep_linProc (Ωs := Ωs) E 𝔪 c ρ m g X j y)) ∧
      ∀ a b, Measurable[gridPast j] (tsStep_quadProc (Ωs := Ωs) E 𝔪 c ρ m g X j a b) := by
  intro hc hC hCL haρ
  obtain ⟨𝔪p, hP⟩ := tsh_pNatMeas c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪q, hQ⟩ := tsStep_measurable c C CL aρ hc hC hCL haρ
  refine ⟨max 𝔪p 𝔪q, ?_⟩
  intro 𝔪 h𝔪 l _ hev hl hlC E m hfr n Ωs _ g hT ρ X hX j
  rcases hX with rfl | rfl
  · exact (hQ 𝔪 ((le_max_right _ _).trans h𝔪) 𝔪 l hev hl hlC E m hfr n Ωs g hT j).2.1 _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · exact hP 𝔪 ((le_max_left _ _).trans h𝔪) l hev hl hlC E m hfr n Ωs g hT j

/-- The square-root form of an operator bound. -/
private theorem tsh_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

/-- Cauchy–Schwarz for the counting pairing. -/
private theorem tsh_dot_cs (x y : Site l → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  calc ‖star x ⬝ᵥ y‖ ≤ ∑ a, ‖x a‖ * ‖y a‖ := by
        simp only [dotProduct, Pi.star_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A form bounded by an operator bound. -/
private theorem tsh_form_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) : ‖star x ⬝ᵥ (M *ᵥ x)‖ ≤ t * ∑ a, ‖x a‖ ^ 2 := by
  have h0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) := tsh_dot_cs _ _
    _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * (t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (tsh_op_sqrt ht h x) (Real.sqrt_nonneg _)
    _ = t * (Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖x a‖ ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt h0]

/-- `v*v = ∑_p |v_p|²`. -/
private theorem tsh_star_dot_self (v : Site l → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- A bracket bound from an operator bound of `v ∑_y B_y*B_y`, `v ≥ 0`. -/
private theorem tsh_bracket {ι : Type*} [Fintype ι] (B : ι → Matrix (Site l) (Site l) ℂ) {v t : ℝ}
    (_hv : 0 ≤ v) (ht : 0 ≤ t) (h : OpNormLe ((v : ℂ) • ∑ y, (B y)ᴴ * B y) t)
    (w : Site l → ℂ) : v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  have e : star w ⬝ᵥ (((v : ℂ) • ∑ y, (B y)ᴴ * B y) *ᵥ w) =
      ((v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum]
    have : ∀ y, star w ⬝ᵥ (((B y)ᴴ * B y) *ᵥ w) = ((∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) :=
      fun y => by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, tsh_star_dot_self]
    simp only [this, smul_eq_mul]
    push_cast
    ring
  have h2 := tsh_form_op ht h w
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

set_option maxHeartbeats 1000000 in
/-- The node caps of `Q` and `𝒫^♮` along the grid of §19.2 ((13.12) [cl:analytic] for
`X ∈ {Q, 𝒫^♮}`): the second-order coefficients kept where the margins hold are at most
`C₁V^{A₁}`, both brackets of the first-order coefficients at node `j` are at most `C₂Δs_jb₂`,
`b₂ = ε^{2/3} + ε`, and at a node with the margins and `ε ≤ 1`,
`‖𝓛X − (−X + X²)‖ ≤ C₃(1 + log 𝔪)√ε`. -/
theorem tsSmoothHeat_nodeCaps (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₁ A₁ C₂ C₃ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ),
      let d := clData E γ m.im (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)
      let ε := d.J 0 / d.m
      let b₂ := ε ^ (2 / 3 : ℝ) + ε
      let Δs := gridTime g (j + 1) - gridTime g j
      ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      let B := tsStep_linProc E 𝔪 c ρ m g X j
      let F := comparisonNode_fn E γ m.im ρ X ((rootPath E γ ρ m g ω j).getD 0)
      let p : (Site l → ℝ) × ℝ := (gridX g γ j ω, gridTime g j)
      (∀ a b y y' : Site l, ‖tsStep_quadProc E 𝔪 c ρ m g X j a b ω y y'‖ ≤
        C₁ * V ^ A₁) ∧
      (∀ w : Site l → ℂ, g.stepVarN γ j * ∑ y, ∑ q, ‖(B y ω *ᵥ w) q‖ ^ 2 ≤
        C₂ * Δs * b₂ * ∑ q, ‖w q‖ ^ 2) ∧
      (∀ w : Site l → ℂ, g.stepVarN γ j * ∑ y, ∑ q, ‖((B y ω)ᴴ *ᵥ w) q‖ ^ 2 ≤
        C₂ * Δs * b₂ * ∑ q, ‖w q‖ ^ 2) ∧
      (tsStep_good E 𝔪 c ρ m g ω j → ε ≤ 1 →
        OpNormLe (genM γ F p - (-F p + F p * F p)) (C₃ * (1 + Real.log 𝔪) * Real.sqrt ε)) := by
  intro hc hC hCL haρ
  obtain ⟨C₁q, A₁q, C₂q, 𝔪q, hC1q, hA1q, hC2q, hpc⟩ :=
    tsStep_procCaps c C CL aρ hc hC hCL haρ
  obtain ⟨C₂d, 𝔪d, hC2d, hdrift⟩ := tsNode_drift c C CL aρ hc hC hCL haρ
  obtain ⟨C₁p, A₁p, 𝔪p, hC1p, hA1p, hcaps⟩ := tsSmoothHeat_caps c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪b, -, hbranch⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 c]
  have ha : (0 : ℝ) < 2 * CL + 10 := by linarith
  obtain ⟨Can, hCan, hanal⟩ := cl_analytic (4 / min 1 c) (2 * CL + 10) hCa ha
  obtain ⟨Cb, hCb, hbq⟩ := bQty_le (4 / min 1 c) (2 * CL + 10) hCa ha
  refine ⟨max C₁q C₁p, max A₁q A₁p, C₂q + C₂d + Can, (C₂d + Can) * (Cb + 2),
    max (max 𝔪q 𝔪d) (max (max 𝔪p 𝔪b) 1),
    le_trans hC1q (le_max_left _ _), le_trans hA1q (le_max_left _ _), by positivity,
    by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hev hl hlC E m hfr n Ωs _ g hT γ V ρ ω j d ε b₂ Δs X hX B F p
  have h𝔪q : 𝔪q ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪p : 𝔪p ≤ 𝔪 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < γ := one_div_pos.mpr h𝔪0
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hY : 0 < m.im := by
    have h := hfr.2.2.2.1.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add] at h
    exact pos_of_mul_pos_right h hγ.le
  have hdm : 0 < d.m := by change 0 < 1 / (γ * m.im); positivity
  have hε : 0 ≤ ε := by
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hdm.le
    have hβd : 0 ≤ d.β := by
      change 0 ≤ m.im ^ 2 * remVar γ (gridTime g j)
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
    have hmb : 0 ≤ d.mass b := by
      simp only [RespData.mass, RespData.h]
      positivity
    simp only [mul_zero, pow_zero, mul_one]
    exact mul_nonneg hmb (sq_nonneg _)
  have hb₂ : 0 ≤ b₂ := add_nonneg (Real.rpow_nonneg hε _) hε
  obtain ⟨hv0, hvle, -⟩ := typicalImproveSteps_stepVar g hγ.le j
  have hΔs : 0 ≤ Δs := (typicalImproveSteps_time g j).2.2.1
  have hC2 : 0 < C₂q + C₂d + Can := by positivity
  have hcapmono : ∀ {C A : ℝ}, C ≤ max C₁q C₁p → A ≤ max A₁q A₁p → 0 ≤ C →
      C * V ^ A ≤ max C₁q C₁p * V ^ max A₁q A₁p := fun hC hA hC0 =>
    mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hV1 hA) (by positivity)
      (hC0.trans hC)
  have hbr2 : ∀ {t : ℝ}, 0 ≤ t → t ≤ C₂q + C₂d + Can → ∀ (B' : Site l → Matrix (Site l) (Site l) ℂ),
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (B' y)ᴴ * B' y) (t * Δs * b₂) →
      ∀ w : Site l → ℂ, g.stepVarN γ j * ∑ y, ∑ q, ‖(B' y *ᵥ w) q‖ ^ 2 ≤
        (C₂q + C₂d + Can) * Δs * b₂ * ∑ q, ‖w q‖ ^ 2 := by
    intro t ht htC B' h w
    have h' := tsEvent_op_mono (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htC hΔs) hb₂) h
    exact tsh_bracket B' hv0 (by positivity) h' w
  have hstar : ∀ (B' : Site l → Matrix (Site l) (Site l) ℂ),
      ∑ y, ((B' y)ᴴ)ᴴ * (B' y)ᴴ = ∑ y, B' y * (B' y)ᴴ := fun B' => by
    simp only [conjTranspose_conjTranspose]
  have hdr : tsStep_good E 𝔪 c ρ m g ω j → ε ≤ 1 → ∀ {K : ℝ}, 0 < K → K ≤ C₂d + Can →
      ∀ {M : Matrix (Site l) (Site l) ℂ}, OpNormLe M (K * (supNorm d.v + Real.sqrt ε + ε)) →
      OpNormLe M ((C₂d + Can) * (Cb + 2) * (1 + Real.log 𝔪) * Real.sqrt ε) := by
    intro hgood hε1 K hK hKC M hM
    obtain ⟨hst, hνp, -⟩ := hbranch 𝔪 h𝔪b 𝔪 l hev hl hlC E m hfr p _
      (typicalImproveSteps_time g j).1 ((typicalImproveSteps_time g j).2.1.trans hT) hgood.2
    have hcl : branchCl E γ m.im (fun q => (contStep E (1 / 𝔪) ρ q
        ((rootPath E γ ρ m g ω j).getD 0)).getD 0) p = d :=
      congrArg (clData E γ m.im p) hνp
    have hb := hbq l E γ m.im 𝔪 _ _ p hst
    rw [hcl] at hb
    have hsv : supNorm d.v ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ε := by
      refine le_trans ?_ hb
      simp only [bQty]
      have h1 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ hs => hs.1
      have h2 := Real.sqrt_nonneg (d.J 0 / d.m)
      linarith
    have hsv0 : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
    have hεs : ε ≤ Real.sqrt ε := by
      have := Real.sqrt_le_sqrt hε1
      rw [Real.sqrt_one] at this
      nlinarith [Real.sq_sqrt hε, Real.sqrt_nonneg ε]
    have hlog : 1 ≤ 1 + Real.log 𝔪 := by linarith [Real.log_nonneg h𝔪1]
    have hsq0 := Real.sqrt_nonneg ε
    refine tsEvent_op_mono (by positivity) ?_ hM
    have h3 : supNorm d.v + Real.sqrt ε + ε ≤ (Cb + 2) * (1 + Real.log 𝔪) * Real.sqrt ε := by
      nlinarith
    calc K * (supNorm d.v + Real.sqrt ε + ε) ≤ (C₂d + Can) * ((Cb + 2) * (1 + Real.log 𝔪) *
          Real.sqrt ε) := mul_le_mul hKC h3 (by positivity) (by positivity)
      _ = _ := by ring
  rcases hX with rfl | rfl
  · obtain ⟨hq, -, hQ1, hQ2, -⟩ := hpc 𝔪 h𝔪q 𝔪 l hev hl hlC E m hfr n Ωs g hT ω j
    have hmem : (fun d : RespData l => analyticQ d.G d.β) ∈ tsNodeObs (l := l) :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    refine ⟨fun a b y y' => (hq _ hmem a b y y').trans (hcapmono (le_max_left _ _)
      (le_max_left _ _) (by linarith)), hbr2 hC2q.le (by linarith) _ hQ1, fun w => ?_,
      fun hgood => ?_⟩
    · have h := hbr2 hC2q.le (by linarith) (fun y => (B y ω)ᴴ) (by rw [hstar]; exact hQ2) w
      exact h
    · intro hε1
      obtain ⟨-, -, hQd, -⟩ := hdrift 𝔪 h𝔪d 𝔪 l hev hl hlC E m hfr p
        ((rootPath E γ ρ m g ω j).getD 0) (typicalImproveSteps_time g j).1
        ((typicalImproveSteps_time g j).2.1.trans hT) hgood.2
      exact hdr hgood hε1 hC2d (by linarith) hQd
  · by_cases hgood : tsStep_good E 𝔪 c ρ m g ω j
    swap
    · have hB0 : ∀ y, B y ω = 0 := fun y => by
        simp only [B, tsStep_linProc, hgood, ↓reduceIte]
      have hQ0 : ∀ a b, tsStep_quadProc E 𝔪 c ρ m g (fun d => pNat d) j a b ω = 0 :=
        fun a b => by simp only [tsStep_quadProc, hgood, ↓reduceIte]
      refine ⟨fun a b y y' => ?_, fun w => ?_, fun w => ?_, fun h => absurd h hgood⟩
      · rw [hQ0]
        simp only [Matrix.zero_apply, norm_zero]
        have := (le_max_left C₁q C₁p)
        positivity
      · simp only [hB0, Matrix.zero_mulVec, Pi.zero_apply, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        positivity
      · simp only [hB0, conjTranspose_zero, Matrix.zero_mulVec, Pi.zero_apply, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        positivity
    set ν₀ := (rootPath E γ ρ m g ω j).getD 0 with hν₀
    have hs0 : 0 ≤ p.2 := (typicalImproveSteps_time g j).1
    have hsT : p.2 ≤ Real.log 𝔪 := (typicalImproveSteps_time g j).2.1.trans hT
    have hmarg : tsMargin E 𝔪 c m p ν₀ := hgood.2
    obtain ⟨-, hcn⟩ := hcaps 𝔪 h𝔪p l hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
    obtain ⟨hst, hνp, -⟩ := hbranch 𝔪 h𝔪b 𝔪 l hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
    have hcl : branchCl E γ m.im (fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0) p = d :=
      congrArg (clData E γ m.im p) hνp
    obtain ⟨hP1, hP2, hP3⟩ := hanal l E γ m.im 𝔪 _ _ p hst F (Or.inr rfl)
    rw [hcl] at hP1 hP2 hP3
    set β := remVar γ p.2 with hβdef
    have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
    set q₀ := Real.sqrt β with hcdef
    have hq0 : 0 < q₀ := Real.sqrt_pos.mpr hβ
    have hcc : q₀ ^ 2 = β := Real.sq_sqrt hβ.le
    have hBN : ∀ y, noiseM γ F p y = ((q₀ : ℝ) : ℂ) • B y ω := by
      intro y
      ext a b
      simp only [B, tsStep_linProc, hgood, ↓reduceIte, noiseM, noiseCoef,
        comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    have hvβ : 0 ≤ g.stepVarN γ j / q₀ ^ 2 := by
      rw [hcc]
      exact div_nonneg hv0 hβ.le
    have hvβΔ : g.stepVarN γ j / q₀ ^ 2 ≤ Δs := by
      rw [hcc, div_le_iff₀ hβ]
      linarith
    have hfin : ∀ {M : Matrix (Site l) (Site l) ℂ}, OpNormLe M (Can * b₂) →
        OpNormLe (((g.stepVarN γ j / q₀ ^ 2 : ℝ) : ℂ) • M) (Can * Δs * b₂) := by
      intro M h
      refine tsEvent_op_mono (mul_nonneg hvβ (by positivity)) ?_ (tsEvent_op_smul h hvβ)
      have := mul_le_mul_of_nonneg_right hvβΔ (show 0 ≤ Can * b₂ by positivity)
      linarith
    refine ⟨fun a b y y' => ?_, fun w => ?_, fun w => ?_, fun _ => ?_⟩
    · have hW := tsEvent_W p (1 / C₁p * V ^ (-A₁p))
      have hpW : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
          1 / C₁p * V ^ (-A₁p)} := by
        simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
        have : 0 < C₁p := by linarith
        positivity
      obtain ⟨hFd, hFb⟩ := hcn _ (Or.inr rfl) a b
      have e : tsStep_quadProc E 𝔪 c ρ m g (fun d => pNat d) j a b ω y y' =
          iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E γ m.im ρ (fun d => pNat d) ν₀
            (Z, p.2) a b) p.1 ![Pi.single y 1, Pi.single y' 1] := by
        simp only [tsStep_quadProc, hgood, ↓reduceIte, comparisonStep_quad, of_apply]
        rfl
      rw [e]
      refine (typicalImproveSteps_quad_le hW.1 hFd hpW y y').trans
        ((hFb p hpW 2 (by simp)).trans ?_)
      exact hcapmono (le_max_right _ _) (le_max_right _ _) (by linarith)
    · refine hbr2 hCan.le (by linarith) _ ?_ w
      rw [(tsEvent_bracket hq0.ne' _).1]
      simp only [← hBN]
      exact hfin hP2
    · refine hbr2 hCan.le (by linarith) (fun y => (B y ω)ᴴ) ?_ w
      rw [hstar, (tsEvent_bracket hq0.ne' _).2]
      simp only [← hBN]
      exact hfin hP3
    · intro hε1
      exact hdr hgood hε1 hCan (by linarith) hP1

end Anderson2D.PathWarm
