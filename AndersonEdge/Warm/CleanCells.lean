module

public import AndersonEdge.Warm.EdgeDefs

/-!
# The cells and the lower form at the scale `h_s` (§17.4)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Characters and circulants on the torus -/

private theorem cells_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem cells_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem cells_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem cells_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem cells_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem cells_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem cells_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [cells_phase_negk, cells_phase_neg]
      _ = phase l x (k + -k') := by
          rw [cells_phase_comm k, cells_phase_comm (-k'), cells_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, cells_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem cells_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, cells_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem cells_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, cells_phase_add, cells_phase_neg]

private theorem cells_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    cells_phase_neg]

private theorem cells_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← cells_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, cells_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem cells_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [cells_ker_real σ hσ, cells_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem cells_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem cells_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, cells_circ_map σ hσ, cells_circ_map τ hτ,
    cells_circ_map _ (cells_even_mul hσ hτ)]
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
          rw [cells_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem cells_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => cells_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem cells_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem cells_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), cells_card,
    cells_Nc]
  simp only [↓reduceIte, cells_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem cells_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem cells_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem cells_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := cells_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem cells_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [cells_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (cells_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem cells_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, cells_constProj, ← hδ, ← cells_circ_add, cells_circ_inv _ hse hs,
    ← cells_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem cells_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, cells_constProj, ← cells_circ_one, ← cells_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem cells_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

private theorem cells_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, cells_ker_sub, Finset.sum_mul]
    rw [cells_sum3]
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

private theorem cells_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [cells_phase_negk, dispersion_neg]

private theorem cells_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← cells_F_neg z (a - b)]
  simp [freeKernel]

private theorem cells_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← cells_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [cells_F_neg]

private theorem cells_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := cells_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, cells_phase_negk, cells_phase_neg]
  rw [h2, Complex.conj_re]

private theorem cells_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← cells_phase_add, cells_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), cells_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem cells_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, cells_Phat_real, cells_Phat_inv,
    Complex.ofReal_re]
  rw [cells_F_apply z a b]

/-! ### The data of §17.2 at a state and at time zero -/

private theorem cells_ratio (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).β / (clData E u γ Y p ν).m = Y ^ 3 * γ / u * Real.exp (-p.2) := by
  simp only [clData, remVar]
  rw [div_div_eq_mul_div]
  ring

private theorem cells_ratio_zero (E u γ : ℝ) (m : ℂ) :
    (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m = symScale u γ m := by
  rw [cells_ratio]
  simp [symScale]

private theorem cells_mass (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (x : Site l) :
    (clData E u γ Y p ν).mass x =
      Y ^ 3 * γ / u * Real.exp (-p.2) * (clData E u γ Y p ν).y x ^ 2 := by
  rw [RespData.mass, RespData.h, cells_ratio]

/-- At a free root the Laplacian at time zero is the circulant of `h₀(1 − Re P̂₀)`. -/
private theorem cells_free {E u γ : ℝ} (hγ : 0 < γ) {m : ℂ} (hm : FreeRoot l E γ m) :
    (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap =
      inverse_circ (fun k => symScale u γ m * (1 - (freePhat l γ (freeZ γ E m) k).re)) := by
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = clData (l := l) E u γ m.im (0, 0) (fun _ => m) := ⟨_, rfl⟩
  rw [← hd0]
  set z : ℂ := freeZ γ E m with hz
  have hzim : z.im = γ * m.im := by simp [hz, freeZ]
  have hpen : fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m) = hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, Real.exp_neg, Real.exp_zero, inv_one, mul_one]
    ext a b
    by_cases h : a = b
    · subst h; simp [hz, freeZ]; ring
    · simp [h]
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z (by rw [hzim]; positivity))
  have hβ : d0.β = m.im ^ 2 * γ := by
    simp only [hd0, clData, remVar, Real.exp_zero, neg_zero, mul_one]
  have hdm : d0.m = u / m.im := by simp only [hd0, clData]
  have hcm : d0.β / d0.m = symScale u γ m := by rw [hd0]; exact cells_ratio_zero E u γ m
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [hd0, clData, RespData.y]
    rw [Complex.div_ofReal_im, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((m.im⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    simp only [hd0, clData]
    rw [hinv]
    simp
  have hsplit : (fun k => symScale u γ m * (1 - (freePhat l γ z k).re)) =
      symScale u γ m • ((fun _ => (1 : ℝ)) - fun k => (freePhat l γ z k).re) := by
    funext k; simp
  rw [hsplit, cells_circ_smul, cells_circ_sub, cells_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, cells_circ_Phat, RespData.Lap, Matrix.sub_apply,
    of_apply, smul_eq_mul]
  have hT : d0.T0 a b = symScale u γ m * (γ * ‖freeKernel l z a b‖ ^ 2) := by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity), symScale,
      div_div_eq_mul_div]
    field_simp
  have hmass : ∀ x, d0.mass x = symScale u γ m := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  rw [hT]
  by_cases h : a = b
  · subst h; simp [hmass]; ring
  · simp [h]

/-! ### The reference flow as circulants -/

/-- `U_s` and `𝓛̄_s` when `𝓛₀` is the circulant of `c₀A`, `A₀ = 0`, `A > 0` off zero. -/
private theorem cells_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, cells_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), cells_offConst, ← cells_circ_smul,
      ← cells_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, cells_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

/-! ### Distances on the cyclic factors -/

private theorem cells_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem cells_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases cells_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem cells_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (cells_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (cells_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

private theorem cells_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [cells_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, cells_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-! ### The scale of the form and the lower form (§17.3, §17.4) -/

/-- The form scale of §17.3: `β₀/K = h₀ = Y³γ/u`, and under the node conditions the masses are
within a factor two of `h_s = h₀e^{−s}`. -/
theorem edgeRef_scale {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ} (hc : 0 < c)
    (hu : 0 < u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    d0.β / d0.m = symScale u γ m ∧ ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ),
      comparisonNode_margin E u γ c m p ν₀ → ∀ x,
        symScale u γ m * Real.exp (-p.2) / 2 ≤ (clData E u γ m.im p ν₀).mass x ∧
          (clData E u γ m.im p ν₀).mass x ≤ 2 * symScale u γ m * Real.exp (-p.2) := by
  intro d0
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hγ : 0 < γ := h.base.1
  refine ⟨cells_ratio_zero E u γ m, fun p ν₀ hmar x => ?_⟩
  obtain ⟨-, hsup, -⟩ := hmar
  have hx : ‖(clData E u γ m.im p ν₀).ν x - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
    (le_ciSup (f := fun x => ‖(clData E u γ m.im p ν₀).ν x - m / (m.im : ℂ)‖)
      (Set.finite_range _).bddAbove x).trans hsup
  have hyx : |(clData E u γ m.im p ν₀).y x - 1| ≤ 1 / 8 := by
    have := (Complex.abs_im_le_norm _).trans hx
    rwa [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne'] at this
  obtain ⟨h1, h2⟩ := abs_le.1 hyx
  have hlo : 1 / 2 ≤ (clData E u γ m.im p ν₀).y x ^ 2 := by nlinarith
  have hhi : (clData E u γ m.im p ν₀).y x ^ 2 ≤ 2 := by nlinarith
  have hH : 0 < symScale u γ m * Real.exp (-p.2) := by
    unfold symScale
    positivity
  have hmass : (clData E u γ m.im p ν₀).mass x =
      symScale u γ m * Real.exp (-p.2) * (clData E u γ m.im p ν₀).y x ^ 2 :=
    cells_mass E u γ m.im p ν₀ x
  rw [hmass]
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hH.le
    linarith
  · have := mul_le_mul_of_nonneg_left hhi hH.le
    linarith

/-- The symbol `h₀a/(1 + (e^s − 1)a)` of `𝓛̄_s` from below, for
`a ≥ c min(1/Y, |ξ|²/h₀)`, `Y ≤ C` and `0 ≤ s`. -/
private theorem cells_symbol_low (c C Y h₀ s fn a : ℝ) (hc : 0 < c) (hC : 0 < C) (hY : 0 < Y)
    (hYC : Y ≤ C) (hh : 0 < h₀) (hs : 0 ≤ s) (ha : 0 < a)
    (hlow : c * min (1 / Y) (fn ^ 2 / h₀) ≤ a) :
    min 1 (min c (c / C)) / 2 * (h₀ * Real.exp (-s)) * min 1 (fn ^ 2 / (h₀ * Real.exp (-s))) ≤
      ((h₀ * a)⁻¹ + h₀⁻¹ * (Real.exp s - 1))⁻¹ := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, min 1 (min c (c / C)) = κ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Real.exp s * a = t := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, fn ^ 2 / (h₀ * Real.exp (-s)) = x := ⟨_, rfl⟩
  rw [hκ, hx]
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hee : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hx0 : 0 ≤ x := by rw [← hx]; positivity
  have ht0 : 0 < t := by rw [← ht]; positivity
  have hκ0 : 0 < κ := by rw [← hκ]; exact lt_min one_pos (lt_min hc (div_pos hc hC))
  have hκ1 : κ ≤ 1 := hκ ▸ min_le_left _ _
  have hκc : κ ≤ c := hκ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ ≤ c / C := hκ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hD : 0 < 1 + (Real.exp s - 1) * a := by
    have := mul_nonneg (sub_nonneg.2 hes) ha.le
    linarith
  have hlam : ((h₀ * a)⁻¹ + h₀⁻¹ * (Real.exp s - 1))⁻¹ =
      h₀ * Real.exp (-s) * (t / (1 + (Real.exp s - 1) * a)) := by
    have e : h₀ * Real.exp (-s) * (t / (1 + (Real.exp s - 1) * a)) =
        h₀ * a / (1 + (Real.exp s - 1) * a) := by
      rw [← ht, ← mul_div_assoc]
      congr 1
      linear_combination (h₀ * a) * hee
    rw [e]
    field_simp
  have hxs : x = Real.exp s * (fn ^ 2 / h₀) := by
    rw [← hx, Real.exp_neg]
    field_simp
  have htlow : c * min (1 / C) x ≤ t := by
    have h1 : 1 / C ≤ Real.exp s * (1 / Y) :=
      (one_div_le_one_div_of_le hY hYC).trans (le_mul_of_one_le_left (by positivity) hes)
    have h2 : min (1 / C) x ≤ Real.exp s * min (1 / Y) (fn ^ 2 / h₀) := by
      rw [mul_min_of_nonneg _ _ (Real.exp_pos s).le]
      exact min_le_min h1 hxs.le
    have h3 := mul_le_mul_of_nonneg_left hlow (Real.exp_pos s).le
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [← ht]
    linarith
  have hmin : κ * min 1 x ≤ min 1 t := by
    have hmx : 0 ≤ min 1 x := le_min zero_le_one hx0
    refine le_min ((mul_le_of_le_one_left hmx hκ1).trans (min_le_left 1 x)) ?_
    rcases le_total x (1 / C) with h | h
    · rw [min_eq_right h] at htlow
      exact (mul_le_mul hκc (min_le_right _ _) hmx hc.le).trans htlow
    · rw [min_eq_left h, mul_one_div] at htlow
      exact ((mul_le_of_le_one_right hκ0.le (min_le_left _ _)).trans hκC).trans htlow
  have hfrac : min 1 t / 2 ≤ t / (1 + (Real.exp s - 1) * a) := by
    have hle : 1 + (Real.exp s - 1) * a ≤ 1 + t := by rw [← ht]; nlinarith
    refine le_trans ?_ (div_le_div_of_nonneg_left ht0.le hD hle)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    rcases le_total t 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; linarith
  rw [hlam]
  calc κ / 2 * (h₀ * Real.exp (-s)) * min 1 x
      = h₀ * Real.exp (-s) * (κ * min 1 x / 2) := by ring
    _ ≤ h₀ * Real.exp (-s) * (min 1 t / 2) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)

/-- The lower form of §17.4 from (17.4) [eq:W4]: if `𝓛̄_s/2 ≼ 𝓛` then
`f*𝓛f ≥ c'h_s l^{−2}∑_k min(1, |ξ_k|²/h_s)|f̂_k|²`, `h_s = h₀e^{−s}`. -/
theorem edgeHeat_low (c C : ℝ) (hc : 0 < c) (hC : 0 < C) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (Ab B₀ u γ 𝔟 : ℝ) (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), 1 ≤ u →
    EdgeClean Ab B₀ c C u γ 𝔟 L E m → ∀ s : ℝ, 0 ≤ s →
    ∀ Lap : Matrix (Site L) (Site L) ℝ,
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let h := symScale u γ m * Real.exp (-s)
    LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap (d0.β / d0.m) s) Lap → ∀ f : Site L → ℝ,
      c' * h * (((L : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm L k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase L k x‖ ^ 2) ≤ f ⬝ᵥ (Lap *ᵥ f) := by
  have hκ0 : 0 < min 1 (min c (c / C)) := lt_min one_pos (lt_min hc (div_pos hc hC))
  refine ⟨min 1 (min c (c / C)) / 4, by positivity, ?_⟩
  intro Ab B₀ u γ 𝔟 L _ E m hu hE s hs Lap d0 H hLoew f
  obtain ⟨hγ, -, -, -, -, -, -, -, hm⟩ := hE.base
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  have hu0 : 0 < u := by linarith
  have hh : 0 < symScale u γ m := by unfold symScale; positivity
  obtain ⟨A, hA⟩ : ∃ A : Site L → ℝ,
      A = fun k => 1 - (freePhat L γ (freeZ γ E m) k).re := ⟨_, rfl⟩
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (cells_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by
    have h1 : (freePhat L γ (freeZ γ E m) 0).re = 1 := cells_Phat_zero E γ hγ m hm
    rw [hA]; simp only [h1, sub_self]
  have hlow : ∀ k, c * min (1 / m.im) (freqNorm L k ^ 2 / symScale u γ m) ≤ A k := fun k => by
    rw [hA]; exact (hE.free.symbol.1 k).2.2.1
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by
    refine lt_of_lt_of_le (mul_pos hc (lt_min (by positivity) ?_)) (hlow k)
    exact div_pos (pow_pos (cells_freqNorm_pos k hk) 2) hh
  have e1 : d0.β / d0.m = symScale u γ m := cells_ratio_zero E u γ m
  have e2 : d0.Lap = inverse_circ (fun k => symScale u γ m * A k) := by
    rw [hA]; exact cells_free hγ hm
  rw [e1, e2] at hLoew
  have hbar : min 1 (min c (c / C)) / 2 * H * (((L : ℝ) ^ 2)⁻¹ *
      ∑ k, min 1 (freqNorm L k ^ 2 / H) * ‖∑ x, (f x : ℂ) * phase L k x‖ ^ 2) ≤
      f ⬝ᵥ (refL (inverse_circ (fun k => symScale u γ m * A k)) (symScale u γ m) s *ᵥ f) := by
    rw [(cells_ref A hAeven hA0 hApos _ hh s hs).2, cells_quad, mul_left_comm]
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
      exact cells_symbol_low c C m.im _ s _ _ hc hC hY hE.free.im_le hh hs (hApos k hk) (hlow k)
  have h2 := hLoew f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  linarith

end AndersonEdge
