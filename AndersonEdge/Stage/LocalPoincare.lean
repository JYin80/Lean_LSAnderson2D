module

public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.Return.JumpGrid
public import AndersonEdge.Stage.StartOrdinary

/-!
# The local Poincaré inequality from the free multipliers at the edge (§17.2, §18.2)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-! ### Circulants and the Fourier core -/

section Fourier

variable {l : ℕ} [NeZero l]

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

/-- Orthogonality of the characters of the torus. -/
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

/-! ### The free kernel and its multiplier -/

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

/-! ### The reference flow as circulants -/

/-- `U_s` and `𝓛̄_s` of §17.3 when `𝓛₀` is the circulant of `c₀A`, `A₀ = 0`, `A > 0` off zero. -/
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

/-- The Fourier core of the local Poincaré inequality of §18.2: a Laplacian above the circulant of
a symbol `σ` with `σ_k ≥ (h/2)κ min(1, |ξ_k|²/h)` satisfies `LocalPoinc` with `C_g = 12800/κ`. -/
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

end Fourier

/-! ### The free data and the reference form -/

/-- The free data of §17.2: `c₀ = β₀/m₀ = h₀ = Y³γ/u`, and `𝓛₀` is the circulant of the symbol
`h₀(1 − Re P̂₀)`. -/
private theorem localPoinc_free {l : ℕ} [NeZero l] {u γ E : ℝ} {m : ℂ} (hu : 0 < u) (hγ : 0 < γ)
    (hY : 0 < m.im) :
    let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
    d₀.β / d₀.m = symScale u γ m ∧
      d₀.Lap = inverse_circ
        (fun k => symScale u γ m * (1 - (freePhat l γ (freeZ γ E m) k).re)) := by
  intro d₀
  set Y := m.im with hYdef
  set z : ℂ := freeZ γ E m with hz
  have hzim : z.im = γ * Y := by simp [hz, freeZ, hYdef]
  have hpen : fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m) = hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hz, freeZ]
      ring
    · simp [h]
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z (by rw [hzim]; positivity))
  have hβ : d₀.β = Y ^ 2 * γ := by
    simp only [d₀, clData, remVar, ← hYdef, neg_zero, Real.exp_zero, mul_one]
  have hdm : d₀.m = u / Y := by simp only [d₀, clData, ← hYdef]
  have hcm : d₀.β / d₀.m = symScale u γ m := by
    rw [hβ, hdm, symScale, ← hYdef]
    field_simp
  have hy : ∀ x, d₀.y x = 1 := fun x => by
    simp only [d₀, clData, RespData.y]
    rw [Complex.div_ofReal_im, ← hYdef, div_self hY.ne']
  have hG : ∀ a b, d₀.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    simp only [d₀, clData]
    rw [hinv]
    rfl
  refine ⟨hcm, ?_⟩
  have hsplit : (fun k => symScale u γ m * (1 - (freePhat l γ z k).re)) =
      symScale u γ m • ((fun _ => (1 : ℝ)) - fun k => (freePhat l γ z k).re) := by
    funext k
    simp
  rw [hsplit, jg_circ_smul, jg_circ_sub, jg_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, jg_circ_Phat, RespData.Lap, Matrix.sub_apply,
    of_apply, smul_eq_mul]
  have hT : d₀.T0 a b = symScale u γ m * (γ * ‖freeKernel l z a b‖ ^ 2) := by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity), symScale, ← hYdef]
    field_simp
  have hmass : ∀ x, d₀.mass x = symScale u γ m := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  rw [hT]
  by_cases h : a = b
  · subst h
    simp [hmass]
    ring
  · simp [h]

/-- The reference form `𝓛̄_s` of §17.3 is the circulant of a symbol `σ` with
`σ ≥ (c_f/(1 + c_f))min(h, |ξ|²)` for `Y ≤ e^s`, `h = h₀e^{−s}`, from (17.4) [eq:W4]. Here
`σ = h₀a/(1 + (e^s − 1)a)`, `a = 1 − Re P̂₀`, and `σ(0) = 0`. -/
private theorem localPoinc_refL_circ {l : ℕ} [NeZero l] {u γ E cf Cf s : ℝ} {m : ℂ} (hu : 0 < u)
    (hγ : 0 < γ) (hY : 0 < m.im) (hcf : 0 < cf) (hm : FreeRoot l E γ m)
    (hsym : FrameSymbol l u γ E m cf Cf) (hs : 0 ≤ s) (hYs : m.im ≤ Real.exp s) :
    let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
    ∃ σ : Site l → ℝ, refL d₀.Lap (d₀.β / d₀.m) s = inverse_circ σ ∧
      ∀ k : Site l, cf / (1 + cf) *
        min (symScale u γ m * Real.exp (-s)) (freqNorm l k ^ 2) ≤ σ k := by
  intro d₀
  obtain ⟨hc, hLap⟩ := localPoinc_free (l := l) (E := E) hu hγ hY
  have hh₀ : 0 < symScale u γ m := by unfold symScale; positivity
  set h₀ := symScale u γ m with hh₀def
  set A : Site l → ℝ := fun k => 1 - (freePhat l γ (freeZ γ E m) k).re with hA
  have hAeven : ∀ k, A (-k) = A k := fun k => by simp only [hA, jg_Phat_even]
  have hA0 : A 0 = 0 := by
    have h1 : (freePhat l γ (freeZ γ E m) 0).re = 1 := jg_Phat_zero E γ hγ m hm
    simp only [hA, h1, sub_self]
  have hlow : ∀ k, cf * min (1 / m.im) (freqNorm l k ^ 2 / h₀) ≤ A k := fun k => by
    obtain ⟨-, -, h, -, -⟩ := hsym.1 k
    exact h
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by
    refine lt_of_lt_of_le ?_ (hlow k)
    have := jg_freqNorm_pos k hk
    exact mul_pos hcf (lt_min (by positivity) (by positivity))
  obtain ⟨-, hrefL⟩ := jg_ref A hAeven hA0 hApos h₀ hh₀ s hs
  refine ⟨fun k => if k = 0 then 0 else ((h₀ * A k)⁻¹ + h₀⁻¹ * (Real.exp s - 1))⁻¹, ?_,
    fun k => ?_⟩
  · rw [hc, hLap]
    exact hrefL
  by_cases hk : k = 0
  · subst hk
    have h0 : freqNorm l (0 : Site l) = 0 := by simp [freqNorm, cyclicDist]
    have h1 : 0 ≤ h₀ * Real.exp (-s) := by positivity
    simp [h0, min_eq_right h1]
  have hAk := hApos k hk
  have hAlow := hlow k
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  set e := Real.exp s with hedef
  have hden : 0 < 1 + (e - 1) * A k := by
    have := mul_nonneg (sub_nonneg.2 he) hAk.le
    linarith
  have hσ : (if k = 0 then 0 else ((h₀ * A k)⁻¹ + h₀⁻¹ * (e - 1))⁻¹) =
      h₀ * A k / (1 + (e - 1) * A k) := by
    rw [ite_eq_right hk]
    field_simp
  have hh : h₀ * Real.exp (-s) = h₀ / e := by rw [Real.exp_neg, ← hedef, div_eq_mul_inv]
  dsimp only
  rw [hσ, hh, le_div_iff₀ hden, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)]
  set t := freqNorm l k ^ 2 with ht
  set w := min (h₀ / e) t with hw
  have he0 : 0 < e := by positivity
  have hw0 : 0 ≤ w := le_min (by positivity) (by positivity)
  have hwh : w * e ≤ h₀ := (le_div_iff₀ he0).1 (min_le_left _ _)
  have hwt : w ≤ t := min_le_right _ _
  have hcross : w * ((e - 1) * A k) ≤ h₀ * A k := by
    have h1 : w * (e - 1) ≤ h₀ := by nlinarith
    calc w * ((e - 1) * A k) = w * (e - 1) * A k := by ring
      _ ≤ h₀ * A k := mul_le_mul_of_nonneg_right h1 hAk.le
  have hfirst : cf * w ≤ h₀ * A k := by
    rcases le_total (t / h₀) (1 / m.im) with h | h
    · rw [min_eq_right h, ← mul_div_assoc, div_le_iff₀ hh₀] at hAlow
      calc cf * w ≤ cf * t := mul_le_mul_of_nonneg_left hwt hcf.le
        _ ≤ h₀ * A k := by linarith
    · rw [min_eq_left h, mul_one_div, div_le_iff₀ hY] at hAlow
      have h1 : cf ≤ A k * e := hAlow.trans (mul_le_mul_of_nonneg_left hYs hAk.le)
      calc cf * w ≤ A k * e * w := mul_le_mul_of_nonneg_right h1 hw0
        _ = w * e * A k := by ring
        _ ≤ h₀ * A k := mul_le_mul_of_nonneg_right hwh hAk.le
  have h2 := mul_le_mul_of_nonneg_left hcross hcf.le
  calc cf * w * (1 + (e - 1) * A k) = cf * w + cf * (w * ((e - 1) * A k)) := by ring
    _ ≤ h₀ * A k + cf * (h₀ * A k) := add_le_add hfirst h2
    _ = h₀ * A k * (1 + cf) := by ring

/-! ### The local Poincaré inequality -/

/-- The lower bound of the reference form `𝓛̄_s` of §17.3 from the free multipliers (17.4) [eq:W4]:
for `s ≥ 0` with `Y ≤ e^s` its symbol is at least `(c_f/(1 + c_f))min(h, |ξ|²)`,
`h = h₀e^{−s}`. -/
theorem refL_symbol_ge {l : ℕ} [NeZero l] {u γ E cf Cf s : ℝ} {m : ℂ} (hu : 0 < u) (hγ : 0 < γ)
    (hY : 0 < m.im) (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l u γ E m cf Cf)
    (hs : 0 ≤ s) (hYs : m.im ≤ Real.exp s) (f : Site l → ℝ) :
    let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
    cf / (1 + cf) * (((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l,
      min (symScale u γ m * Real.exp (-s)) (freqNorm l k ^ 2) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤
      f ⬝ᵥ (refL d₀.Lap (d₀.β / d₀.m) s *ᵥ f) := by
  intro d₀
  obtain ⟨σ, href, hlow⟩ := localPoinc_refL_circ hu hγ hY hcf hm hsym hs hYs
  rw [href, jg_quad, mul_left_comm, Finset.mul_sum (a := cf / (1 + cf))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hlow k) (sq_nonneg _)

/-- The local Poincaré inequality at a state whose form is at least `𝓛̄_s/2`, with a constant that
depends only on the constant `c_f` of the free multipliers (17.4) [eq:W4]. -/
theorem localPoinc_symbol (cf : ℝ) (hcf : 0 < cf) : ∃ Cg : ℝ, 0 < Cg ∧
    ∀ (l : ℕ) [NeZero l] (u γ E Cf s : ℝ) (m : ℂ) (d : RespData l), 0 < u → 0 < γ → 0 < m.im →
    FreeRoot l E γ m → FrameSymbol l u γ E m cf Cf → 0 ≤ s → m.im ≤ Real.exp s →
    d.h = symScale u γ m * Real.exp (-s) → d.h ≤ 1 →
    let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
    LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap (d₀.β / d₀.m) s) d.Lap → LocalPoinc d Cg := by
  refine ⟨12800 / (cf / (2 * (1 + cf))), by positivity, ?_⟩
  intro l _ u γ E Cf s m d hu hγ hY hm hsym hs hYs hdh hh1 d₀ hL
  obtain ⟨σ, href, hlow⟩ := localPoinc_refL_circ hu hγ hY hcf hm hsym hs hYs
  have hh0 : 0 < d.h := by
    rw [hdh]
    unfold symScale
    positivity
  refine jg_poinc_core d (cf / (2 * (1 + cf))) (by positivity) σ hh0 hh1
    (fun k => ?_) (fun f => ?_)
  · have hw : 0 ≤ min d.h (freqNorm l k ^ 2) := le_min hh0.le (sq_nonneg _)
    have h1 : d.h * min 1 (freqNorm l k ^ 2 / d.h) = min d.h (freqNorm l k ^ 2) := by
      rw [mul_min_of_nonneg _ _ hh0.le, mul_one, mul_div_cancel₀ _ hh0.ne']
    have h2 : d.h / 2 * (cf / (2 * (1 + cf)) * min 1 (freqNorm l k ^ 2 / d.h)) =
        cf / (1 + cf) * min d.h (freqNorm l k ^ 2) / 4 := by
      rw [← h1]
      field_simp
      ring
    have h3 : 0 ≤ cf / (1 + cf) * min d.h (freqNorm l k ^ 2) := mul_nonneg (by positivity) hw
    have h4 := hlow k
    rw [← hdh] at h4
    rw [h2]
    linarith
  · have h := hL f
    rwa [href] at h

/-- The local Poincaré inequality on the stages, `s ≥ s₀ = dExp log 𝔟`, over the base relations, the
root bounds and the free multipliers of a frame: the constant `C_g` is fixed before `A_b`. -/
theorem localPoinc_stage (c₀ C₀ cf : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hcf : 0 < cf) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ Ab : ℝ, 1 ≤ Ab → ∃ u₁ : ℝ, ∀ (B₀ u γ 𝔟 : ℝ), u₁ ≤ u →
    ∀ (l : ℕ) [NeZero l] (E Cf : ℝ) (m : ℂ), BasePt Ab B₀ u γ 𝔟 l E m → RootPt c₀ C₀ u m →
    FrameSymbol l u γ E m cf Cf → ∀ (d : RespData l) (s : ℝ), dExp * Real.log 𝔟 ≤ s →
    d.m = u / m.im → d.β = m.im ^ 2 * remVar γ s →
    let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
    LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap (d₀.β / d₀.m) s) d.Lap → LocalPoinc d Cg := by
  obtain ⟨Cg, hCg, hP⟩ := localPoinc_symbol cf hcf
  refine ⟨Cg, hCg, fun Ab hAb => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  have hδ : 0 < dExp / Ab := div_pos (by unfold dExp; norm_num) hAb0
  have hδ1 : dExp / Ab * 3 ≤ 2 := by
    have h1 : dExp / Ab ≤ dExp := div_le_self (by unfold dExp; norm_num) hAb
    have h2 : dExp ≤ 1 / 2 := by unfold dExp; norm_num
    linarith
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 1 ≤ u ∧ C₀ * (2 + Real.log u) ≤ u ^ (dExp / Ab) := by
    filter_upwards [(isLittleO_log_rpow_atTop hδ).bound (show (0 : ℝ) < 1 / (2 * C₀) by positivity),
      (tendsto_rpow_atTop hδ).eventually_ge_atTop (4 * C₀), Filter.eventually_ge_atTop 1]
      with u h1 h2 h3
    refine ⟨h3, ?_⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg h3),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 hC₀.le
    have h5 : C₀ * (1 / (2 * C₀) * u ^ (dExp / Ab)) = u ^ (dExp / Ab) / 2 := by field_simp
    linarith
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨u₁, fun B₀ u γ 𝔟 hu l _ E Cf m hB hR hS d s hs hdm hdβ => ?_⟩
  intro d₀ hL
  obtain ⟨hu1, hlog⟩ := hu₁ u hu
  obtain ⟨hγ, hγu, h𝔟, -, hub, -, -, -, hfr⟩ := hB
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := hc₀.trans_le hR.1
  have hYu : m.im ≤ u ^ (dExp / Ab) := hR.2.1.trans hlog
  have hlogb : Real.log u ≤ Ab * Real.log 𝔟 := by
    have h := Real.log_le_log hu0 hub
    rwa [Real.log_rpow h𝔟] at h
  have hsu : Real.log u * (dExp / Ab) ≤ s := by
    refine le_trans ?_ hs
    rw [mul_div_assoc', div_le_iff₀ hAb0]
    have h1 := mul_le_mul_of_nonneg_left hlogb (show (0 : ℝ) ≤ dExp by unfold dExp; norm_num)
    linarith
  have hs0 : 0 ≤ s := le_trans (mul_nonneg (Real.log_nonneg hu1) hδ.le) hsu
  have hYs : m.im ≤ Real.exp s := by
    refine hYu.trans ?_
    rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 hsu
  have hdh : d.h = symScale u γ m * Real.exp (-s) := by
    rw [RespData.h, hdm, hdβ, remVar, symScale]
    field_simp
  have hh1 : d.h ≤ 1 := by
    have hY3 : m.im ^ 3 ≤ u ^ 2 := by
      refine (pow_le_pow_left₀ hY.le hYu 3).trans ?_
      rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_natCast u 2]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; exact hδ1)
    have h1 : symScale u γ m ≤ 1 := by
      rw [symScale, div_le_one hu0]
      calc m.im ^ 3 * γ ≤ u ^ 2 * γ := mul_le_mul_of_nonneg_right hY3 hγ.le
        _ = u * (γ * u) := by ring
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left hγu hu0.le
        _ = u := mul_one u
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hdh]
    exact (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact hP l u γ E Cf s m d hu0 hγ hY hfr hS hs0 hYs hdh hh1 hL

end AndersonEdge
