module

public import Anderson2D.Evol.LowStop

/-!
# Deterministic node bounds of §13.8

The nonnegativity of the reference form, the decay (13.35) of the columns at a node passing the
state tests of §13.8, the two lines of (13.36), and the `ε` and `b` clauses of (13.4) at such a
node.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The reference form -/

/-- The reference form `𝓛̄_s` of (13.1) is nonnegative for `s ≥ 0` under the
free gap data of Lemma 3. -/
theorem low_refL_nonneg {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {s : ℝ} (hs : 0 ≤ s) :
    LoewnerLe 0 (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) s) :=
  by
  obtain ⟨h1, h2, h3, h4⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap s hs
  obtain ⟨S, W, -, hWT, -, hWW, -⟩ := offConst_sqrt h1 h2 h3 h4
  intro f
  rw [refL, ← hWW, Matrix.zero_mulVec, dotProduct_zero, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWT]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-! ### Circulant matrices of a real symbol -/

private theorem lde_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem lde_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem lde_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem lde_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem lde_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem lde_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- Orthogonality of the characters in the form used below. -/
private theorem lde_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [lde_phase_negk, lde_phase_neg]
      _ = phase l x (k + -k') := by
          rw [lde_phase_comm k, lde_phase_comm (-k'), lde_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, lde_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem lde_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, lde_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem lde_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, lde_phase_add, lde_phase_neg]

private theorem lde_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    lde_phase_neg]

private theorem lde_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← lde_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, lde_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem lde_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [lde_ker_real σ hσ, lde_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem lde_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem lde_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, lde_circ_map σ hσ, lde_circ_map τ hτ, lde_circ_map _ (lde_even_mul hσ hτ)]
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
          rw [lde_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem lde_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => lde_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem lde_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem lde_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), lde_card,
    lde_Nc]
  simp only [↓reduceIte, lde_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem lde_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem lde_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem lde_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := lde_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem lde_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [lde_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (lde_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem lde_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, lde_constProj, ← hδ, ← lde_circ_add, lde_circ_inv _ hse hs, ← lde_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem lde_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, lde_constProj, ← lde_circ_one, ← lde_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem lde_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem lde_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, lde_ker_sub, Finset.sum_mul]
    rw [lde_sum3]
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

private theorem lde_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [lde_phase_negk, dispersion_neg]

private theorem lde_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← lde_F_neg z (a - b)]
  simp [freeKernel]

private theorem lde_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← lde_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [lde_F_neg]

private theorem lde_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := lde_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, lde_phase_negk, lde_phase_neg]
  rw [h2, Complex.conj_re]

private theorem lde_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← lde_phase_add, lde_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), lde_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem lde_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, lde_Phat_real, lde_Phat_inv, Complex.ofReal_re]
  rw [lde_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem lde_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, lde_circ_smul, lde_circ_sub, lde_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, lde_circ_Phat, RespData.Lap, Matrix.sub_apply,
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
private theorem lde_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, lde_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), lde_offConst, ← lde_circ_smul,
      ← lde_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, lde_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem lde_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem lde_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases lde_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem lde_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (lde_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (lde_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem lde_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [lde_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, lde_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- The symbol `a₀ = 1 − Re P̂₀` of the free data under the free gap data: even, zero at `0`,
positive off `0` and at most `2`. -/
private theorem lde_symbol (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (E : ℝ) (m : ℂ) (cg Cg : ℝ)
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) :
    let A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re
    (∀ k, A (-k) = A k) ∧ A 0 = 0 ∧ (∀ k, k ≠ 0 → 0 < A k) ∧ (∀ k, A k ≤ 2) := by
  intro A
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.mpr h𝔪
  have hY : 0 < m.im := (lde_free E (1 / 𝔪) hγ m hm).1
  refine ⟨fun k => by simp only [A, lde_Phat_even], by simp only [A, lde_Phat_zero E _ hγ m hm,
    sub_self], fun k hk => ?_, fun k => ?_⟩
  · obtain ⟨-, -, -, h4, h5⟩ := hgap k
    have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
    have hv : 0 < freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im := by
      rw [hzim]; exact div_pos (lde_freqNorm_pos k hk) (mul_pos hγ hY)
    by_cases hle : freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ 𝔪 ^ (0.0001 : ℝ)
    · have h := h4 hle
      have hlog : 0 < Real.log (1 + (freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im) ^ 2) :=
        Real.log_pos (by nlinarith [sq_pos_of_pos hv])
      exact lt_of_lt_of_le (div_pos (mul_pos hcg hlog) hY) h
    · exact lt_of_lt_of_le hcg (h5 (lt_of_not_ge hle))
  · obtain ⟨-, h2, -, -, -⟩ := hgap k
    simp only [A]
    linarith

/-! ### Branch data at a state -/

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem lde_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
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

/-- At a state of a branch, the data of §13 are those of a positive root of `YH` at `YE`. -/
private theorem lde_root {E γ Y : ℝ} (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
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
    lde_pencil Y E _ hY.ne' _ _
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

/-- The Ward identity (5.11) for the columns of `C` at a positive root:
`∑_y |C_yx|² = 𝔪c_x`. -/
private theorem lde_ward_col {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    ∑ y, ‖d.C y x‖ ^ 2 = d.m * d.mass x := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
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
  have hW := Ward.weighted_column hHs hGK x
  have hGx : (d.G x x).im = d.y x := by
    rw [hG, ← hν.2.1 x]
    rfl
  simp only [Complex.im_ofReal_mul] at hW
  rw [hGx] at hW
  have hterm : ∀ y, ‖d.C y x‖ ^ 2 = d.β * d.y x * (d.β * d.y y * ‖d.G y x‖ ^ 2) := fun y => by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hy y).le, Real.sq_sqrt (hy x).le]
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum]
  change d.β * d.y x * ∑ y, d.β * d.y y * ‖d.G y x‖ ^ 2 = d.m * (d.β / d.m * d.y x ^ 2)
  have : (∑ y, d.β * d.y y * ‖d.G y x‖ ^ 2) = d.y x := by
    rw [hW]
    rfl
  rw [this]
  field_simp

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem lde_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- The triangle inequality of the counting `ℓ²` norm. -/
private theorem lde_l2_add (x y : Site l → ℂ) :
    Real.sqrt (∑ a, ‖x a + y a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖x a‖ ^ 2) + Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq] using h

/-- `‖diag(v) + B‖ ≤ S + T` when `|v| ≤ S` and `‖B‖ ≤ T`. -/
private theorem lde_op_add {v : Site l → ℂ} {B : Matrix (Site l) (Site l) ℂ} {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hv : ∀ x, ‖v x‖ ≤ S) (hB : OpNormLe B T) :
    OpNormLe (diagonal v + B) (S + T) := by
  intro x
  set N := ∑ a, ‖x a‖ ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hu : ∑ a, ‖(diagonal v *ᵥ x) a‖ ^ 2 ≤ S ^ 2 * N := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)
  have hsu : Real.sqrt (∑ a, ‖(diagonal v *ᵥ x) a‖ ^ 2) ≤ S * Real.sqrt N := by
    rw [← Real.sqrt_sq hS, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hu
  have hsw : Real.sqrt (∑ a, ‖(B *ᵥ x) a‖ ^ 2) ≤ T * Real.sqrt N := by
    rw [← Real.sqrt_sq hT, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hB x)
  have htri := lde_l2_add (diagonal v *ᵥ x) (B *ᵥ x)
  have hsum : Real.sqrt (∑ a, ‖((diagonal v + B) *ᵥ x) a‖ ^ 2) ≤ (S + T) * Real.sqrt N := by
    rw [add_mulVec]
    simp only [Pi.add_apply]
    linarith
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), Real.sq_sqrt hN] at h2
  exact h2

/-! ### Elementary facts at a node -/

/-- Node times are nonnegative. -/
private theorem lde_gridTime_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- A field is bounded entrywise by its supremum norm. -/
private theorem lde_le_supNorm (v : Site l → ℂ) (x : Site l) : ‖v x‖ ≤ supNorm v :=
  le_ciSup (f := fun x => ‖v x‖) (Finite.bddAbove_range _) x

/-- `√(e^{−s}) = e^{−s/2}`. -/
private theorem lde_sqrt_exp (s : ℝ) : Real.sqrt (Real.exp (-s)) = Real.exp (-s / 2) :=
  (Real.exp_half (-s)).symm

/-- The column level of §13.8 for the barrier `L_b` has `L_b⁴ ≤ Y` up to `s = 3 log Y` when
`T₀ = Y^δ`, `δ ≤ .65`, and the cap satisfies `L₁⁴ ≤ Y`. -/
private theorem lde_bar4 {L₁ Y δ s : ℝ} (hY : 1 ≤ Y) (hL : L₁ ^ 4 ≤ Y) (hδ : δ ≤ 0.65)
    (hs : s ≤ 3 * Real.log Y) : lowBar L₁ (Y ^ δ) barL s ^ 4 ≤ Y := by
  unfold lowBar
  split_ifs with h
  · exact hL
  · refine (barL_P7 Y δ (Real.exp s) hY (Real.exp_pos s) ?_).2.1 hδ
    rw [Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.2 (by linarith)

/-- The column level of §13.8 for the barrier `H_b` is nonnegative for `L₁ ≥ 0`, `T₀ > 0`. -/
private theorem lde_barH_nonneg {L₁ T₀ s : ℝ} (hL : 0 ≤ L₁) (hT₀ : 0 < T₀) :
    0 ≤ lowBar L₁ T₀ barH s := by
  unfold lowBar barH
  split_ifs
  · exact hL
  · exact mul_nonneg (Real.rpow_nonneg hT₀.le _)
      (Real.rpow_nonneg (div_nonneg (Real.exp_pos s).le hT₀.le) _)

/-- The barriers of (13.34) at `T₀ = e^t`, `T = e^s` in exponential form. -/
private theorem lde_bar_exp {T₀ s : ℝ} (hT₀ : 0 < T₀) :
    barL T₀ (Real.exp s) = Real.exp (0.24 * Real.log T₀ + 0.04 * (s - Real.log T₀)) ∧
      barH T₀ (Real.exp s) = Real.exp (0.46 * Real.log T₀ + 0.03 * (s - Real.log T₀)) := by
  have hd : 0 < Real.exp s / T₀ := div_pos (Real.exp_pos s) hT₀
  have hl : Real.log (Real.exp s / T₀) = s - Real.log T₀ := by
    rw [Real.log_div (Real.exp_pos s).ne' hT₀.ne', Real.log_exp]
  constructor
  · unfold barL
    rw [Real.rpow_def_of_pos hT₀, Real.rpow_def_of_pos hd, hl, ← Real.exp_add]
    ring_nf
  · unfold barH
    rw [Real.rpow_def_of_pos hT₀, Real.rpow_def_of_pos hd, hl, ← Real.exp_add]
    ring_nf

/-- The column terms of (13.22) at the levels of §13.8 are bounded by the decay
profile of (13.35), for every `T₀ ≥ 1` and `s ≥ 0`, with the constant `2 + L₁²`. -/
private theorem lde_decay_arith {L₁ T₀ s : ℝ} (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀) (hs : 0 ≤ s) :
    Real.exp (-s) * (1 + lowBar L₁ T₀ barH s) +
        Real.sqrt (Real.exp (-s)) * (1 + lowBar L₁ T₀ barL s ^ 2) ≤
      (2 + L₁ ^ 2) * (Real.exp (-(0.54 : ℝ) * s) + Real.exp (-(0.02 : ℝ) * s)) := by
  have hT₀p : 0 < T₀ := by linarith
  have ht : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀
  rw [lde_sqrt_exp]
  have h1 : Real.exp (-s) ≤ Real.exp (-(0.54 : ℝ) * s) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-s / 2) ≤ Real.exp (-(0.02 : ℝ) * s) := Real.exp_le_exp.2 (by nlinarith)
  have e1 := Real.exp_pos (-(0.54 : ℝ) * s)
  have e2 := Real.exp_pos (-(0.02 : ℝ) * s)
  have e3 := Real.exp_pos (-s)
  have e4 := Real.exp_pos (-s / 2)
  have hL2 : 0 ≤ L₁ ^ 2 := sq_nonneg _
  unfold lowBar
  split_ifs with h
  · have hA : Real.exp (-s) * (1 + L₁) ≤ (1 + L₁) * Real.exp (-(0.54 : ℝ) * s) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : Real.exp (-s / 2) * (1 + L₁ ^ 2) ≤ (1 + L₁ ^ 2) * Real.exp (-(0.02 : ℝ) * s) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have hC : (1 + L₁) * Real.exp (-(0.54 : ℝ) * s) ≤ (2 + L₁ ^ 2) * Real.exp (-(0.54 : ℝ) * s) :=
      mul_le_mul_of_nonneg_right (by nlinarith) e1.le
    have hD : (1 + L₁ ^ 2) * Real.exp (-(0.02 : ℝ) * s) ≤
        (2 + L₁ ^ 2) * Real.exp (-(0.02 : ℝ) * s) :=
      mul_le_mul_of_nonneg_right (by linarith) e2.le
    nlinarith
  · push Not at h
    obtain ⟨hbL, hbH⟩ := lde_bar_exp (s := s) hT₀p
    rw [hbL, hbH]
    have hH : Real.exp (-s) * Real.exp (0.46 * Real.log T₀ + 0.03 * (s - Real.log T₀)) ≤
        Real.exp (-(0.54 : ℝ) * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hL : Real.exp (-s / 2) * Real.exp (0.24 * Real.log T₀ + 0.04 * (s - Real.log T₀)) ^ 2 ≤
        Real.exp (-(0.02 : ℝ) * s) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    nlinarith

/-- The decay profile of (13.35) is at most `3(1 + log Y)⁶e^{−.02s}` for `Y ≥ 1`, `s ≥ 0`. -/
private theorem lde_profile_le {Y s : ℝ} (hY : 1 ≤ Y) (hs : 0 ≤ s) :
    Real.exp (-s) * (1 + Real.log Y) ^ 6 + Real.exp (-(0.54 : ℝ) * s) +
        Real.exp (-(0.02 : ℝ) * s) ≤
      3 * ((1 + Real.log Y) ^ 6 * Real.exp (-(0.02 : ℝ) * s)) := by
  have hl : 1 ≤ (1 + Real.log Y) ^ 6 := one_le_pow₀ (by linarith [Real.log_nonneg hY])
  have h1 : Real.exp (-s) ≤ Real.exp (-(0.02 : ℝ) * s) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(0.54 : ℝ) * s) ≤ Real.exp (-(0.02 : ℝ) * s) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e := Real.exp_pos (-(0.02 : ℝ) * s)
  have e' := Real.exp_pos (-s)
  nlinarith

/-- The triangle inequality of the operator bound: `‖A + B‖ ≤ a + b` from `‖A‖ ≤ a`,
`‖B‖ ≤ b`. -/
private theorem lde_op_sum {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : OpNormLe A a) (hB : OpNormLe B b) : OpNormLe (A + B) (a + b) := by
  intro x
  set N := ∑ i, ‖x i‖ ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsa : Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ a * Real.sqrt N := by
    rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hA x)
  have hsb : Real.sqrt (∑ i, ‖(B *ᵥ x) i‖ ^ 2) ≤ b * Real.sqrt N := by
    rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hB x)
  have htri := lde_l2_add (A *ᵥ x) (B *ᵥ x)
  have hsum : Real.sqrt (∑ i, ‖((A + B) *ᵥ x) i‖ ^ 2) ≤ (a + b) * Real.sqrt N := by
    rw [add_mulVec]
    simp only [Pi.add_apply]
    linarith
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.sq_sqrt hN] at h2
  exact h2

/-- A diagonal matrix with entries of modulus at most `S ≥ 0` has norm at most `S`. -/
private theorem lde_op_diag {w : Site l → ℂ} {S : ℝ} (hw : ∀ x, ‖w x‖ ≤ S) :
    OpNormLe (diagonal w) S := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw a) 2) (sq_nonneg _)

/-- Monotonicity of the operator bound in the level. -/
private theorem lde_op_mono {A : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hA : OpNormLe A a) : OpNormLe A b := fun x =>
  (hA x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `Y⁻¹ ≤ Y^{−1/2}` for `Y ≥ 1`. -/
private theorem lde_inv_le_rpow {Y : ℝ} (hY : 1 ≤ Y) : 1 / Y ≤ Y ^ (-(1 / 2 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  rw [Real.rpow_neg hY0.le, one_div]
  refine inv_anti₀ (Real.rpow_pos_of_pos hY0 _) ?_
  calc Y ^ (1 / 2 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ = Y := Real.rpow_one Y

/-- At a state `p`, `0 ≤ s ≤ C_T log 𝔪`, passing the margin test of the claim after (13.7)
with root `ν₀`: the continuation is a branch state with inverse cap `C_a = 4/min(1, c_g)`, size
`𝔪`, `a = 2C_L + 10`, through `ν₀`, and `Y/2 ≤ Im ν₀ ≤ 2Y`. -/
private theorem lde_node (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCL : 4 ≤ CL)
    (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) : ∃ 𝔪₁ : ℝ, 0 < 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    ∃ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)),
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p ∧ ν p = ν₀ ∧
      IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
      (∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 2 * m.im) ∧
      InvBound (clData E (1 / 𝔪) m.im p ν₀) (4 / min 1 cg) ∧
      PolySize (clData E (1 / 𝔪) m.im p ν₀) 𝔪 (2 * CL + 10) := by
  obtain ⟨𝔪₁, h𝔪₁, h⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨𝔪₁, h𝔪₁, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨hst, hνp, -, hy, -, -⟩ := h 𝔪 h𝔪 l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have hY : 0 < m.im := hst.2.1
  have hcl : branchCl E (1 / 𝔪) m.im
      (fun q => (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) q ν₀).getD 0) p =
      clData E (1 / 𝔪) m.im p ν₀ := by
    conv_rhs => rw [← hνp]
    rfl
  refine ⟨_, _, hst, hνp, hmarg.1, fun x => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hy x
    change 1 / 2 ≤ (ν₀ x / (m.im : ℂ)).im at h1
    change (ν₀ x / (m.im : ℂ)).im ≤ 2 at h2
    rw [Complex.div_ofReal_im, le_div_iff₀ hY] at h1
    rw [Complex.div_ofReal_im, div_le_iff₀ hY] at h2
    constructor <;> linarith
  · rw [← hcl]
    exact hst.2.2.2.2.2.1
  · rw [← hcl]
    exact hst.2.2.2.2.2.2

/-! ### The counting form of (13.36) -/

/-- The characters have modulus one. -/
private theorem lde_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

/-- Parseval: `∑_x g_x² = (l²)⁻¹ Σ_k |ĝ_k|²`. -/
private theorem lde_parseval (g : Site l → ℝ) :
    ∑ x, g x ^ 2 = ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖∑ x, (g x : ℂ) * phase l k x‖ ^ 2 := by
  have h := lde_quad (fun _ => 1) g
  rw [lde_circ_one, Matrix.one_mulVec] at h
  simp only [one_mul] at h
  rw [← h, dotProduct]
  exact Finset.sum_congr rfl fun x _ => sq (g x)

/-- `|ĝ_k| ≤ ∑_x |g_x|`. -/
private theorem lde_hat_le (g : Site l → ℝ) (k : Site l) :
    ‖∑ x, (g x : ℂ) * phase l k x‖ ≤ ∑ x, |g x| := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, lde_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- At most `2(R + 1)` residues `j` modulo `l` have `cyclicDist j 0 ≤ R`, for `R ≥ 0`. -/
private theorem lde_count1 {R : ℝ} (hR : 0 ≤ R) :
    (((Finset.univ : Finset (ZMod l)).filter fun j => (cyclicDist j 0 : ℝ) ≤ R).card : ℝ) ≤
      2 * (R + 1) := by
  classical
  set A := (Finset.univ : Finset (ZMod l)).filter fun j => ((j.val : ℕ) : ℝ) ≤ R with hAdef
  have hA : (A.card : ℝ) ≤ R + 1 := by
    have hinj : Set.InjOn (fun j : ZMod l => j.val) A := fun a _ b _ h => ZMod.val_injective l h
    have hsub : A.image (fun j => j.val) ⊆ Finset.range (⌊R⌋₊ + 1) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have h := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor h
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h
    calc (A.card : ℝ) ≤ ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h
      _ ≤ R + 1 := by push_cast; linarith [Nat.floor_le hR]
  have hsub : ((Finset.univ : Finset (ZMod l)).filter fun j => (cyclicDist j 0 : ℝ) ≤ R) ⊆
      A ∪ A.image (fun j => -j) := by
    intro j hj
    have h := (Finset.mem_filter.1 hj).2
    unfold cyclicDist at h
    simp only [sub_zero, zero_sub] at h
    rcases le_total j.val (-j).val with h' | h'
    · rw [min_eq_left h'] at h
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · rw [min_eq_right h'] at h
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-j, ?_, neg_neg j⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A (A.image fun j => -j)
  have h3 : (A.image fun j => -j).card ≤ A.card := Finset.card_image_le
  have h4 : ((((Finset.univ : Finset (ZMod l)).filter fun j =>
      (cyclicDist j 0 : ℝ) ≤ R).card : ℕ) : ℝ) ≤ (A.card : ℝ) + A.card := by
    exact_mod_cast (h1.trans (h2.trans (Nat.add_le_add_left h3 _)))
  linarith

/-- The frequencies with `|ξ| ≤ r` are at most `l²(r² + 8/l²)` in number. -/
private theorem lde_count {r : ℝ} (hr : 0 ≤ r) :
    ((l : ℝ) ^ 2)⁻¹ * (((Finset.univ : Finset (Site l)).filter fun k => freqNorm l k ≤ r).card :
      ℝ) ≤ r ^ 2 + 8 / (l : ℝ) ^ 2 := by
  classical
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hpi := Real.pi_gt_three
  set R := r * l / (2 * Real.pi) with hR
  have hR0 : 0 ≤ R := by positivity
  set S := (Finset.univ : Finset (ZMod l)).filter fun j => (cyclicDist j 0 : ℝ) ≤ R with hS
  have hsub : ((Finset.univ : Finset (Site l)).filter fun k => freqNorm l k ≤ r) ⊆ S ×ˢ S := by
    intro k hk
    have h := (Finset.mem_filter.1 hk).2
    unfold freqNorm at h
    set a : ℝ := (cyclicDist k.1 0 : ℝ)
    set b : ℝ := (cyclicDist k.2 0 : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hb : 0 ≤ b := Nat.cast_nonneg _
    have hq : Real.sqrt (a ^ 2 + b ^ 2) ≤ R := by
      rw [hR, le_div_iff₀ (by positivity)]
      have : 2 * Real.pi / l * Real.sqrt (a ^ 2 + b ^ 2) * l = Real.sqrt (a ^ 2 + b ^ 2) *
          (2 * Real.pi) := by field_simp
      nlinarith
    have ha' : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hb' : b ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'.trans hq⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'.trans hq⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product] at h1
  have hS1 := lde_count1 (l := l) hR0
  have h2 : (((Finset.univ : Finset (Site l)).filter fun k => freqNorm l k ≤ r).card : ℝ) ≤
      (2 * (R + 1)) ^ 2 := by
    calc (((Finset.univ : Finset (Site l)).filter fun k => freqNorm l k ≤ r).card : ℝ)
        ≤ ((S.card * S.card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (S.card : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (2 * (R + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS1 2
  have h3 : (2 * (R + 1)) ^ 2 ≤ 8 * R ^ 2 + 8 := by nlinarith [sq_nonneg (R - 1)]
  have h4 : ((l : ℝ) ^ 2)⁻¹ * (8 * R ^ 2) ≤ r ^ 2 := by
    rw [hR]
    have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith
    rw [show ((l : ℝ) ^ 2)⁻¹ * (8 * (r * l / (2 * Real.pi)) ^ 2) = r ^ 2 * (2 / Real.pi ^ 2) by
      field_simp; ring]
    calc r ^ 2 * (2 / Real.pi ^ 2) ≤ r ^ 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = r ^ 2 := mul_one _
  have hl0 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
  calc ((l : ℝ) ^ 2)⁻¹ * (((Finset.univ : Finset (Site l)).filter fun k => freqNorm l k ≤ r).card :
        ℝ) ≤ ((l : ℝ) ^ 2)⁻¹ * (8 * R ^ 2 + 8) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hl0
    _ = ((l : ℝ) ^ 2)⁻¹ * (8 * R ^ 2) + 8 / (l : ℝ) ^ 2 := by ring
    _ ≤ r ^ 2 + 8 / (l : ℝ) ^ 2 := by linarith

/-- The counting matrix as a form: with `g = f/y`,
`⟨f, 𝒫^♮f⟩ = ∑f² − h⁻¹⟨g, 𝓛g⟩`, `h = β/𝔪`, since `T⁰_ab = h y_a y_b 𝒫^♮_ab`. -/
private theorem lde_form_id (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (f : Site l → ℝ) :
    ∑ i, ∑ j, f i * (pNat d i j).re * f j = (∑ i, f i ^ 2) -
      (d.β / d.m)⁻¹ * ((fun x => f x / d.y x) ⬝ᵥ (d.Lap *ᵥ fun x => f x / d.y x)) := by
  set h := d.β / d.m with hh
  have hh0 : 0 < h := div_pos hβ hm
  set g : Site l → ℝ := fun x => f x / d.y x with hg
  have hT : ∀ i j, g i * d.T0 i j * g j = h * (f i * (pNat d i j).re * f j) := fun i j => by
    have hyi := (hy i).ne'
    have hyj := (hy j).ne'
    simp only [hg, RespData.T0, RespData.C, pNat, of_apply, Complex.ofReal_re, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hy i).le, Real.sq_sqrt (hy j).le, hh]
    field_simp
  have hM : ∀ i, g i * (d.mass i * g i) = h * f i ^ 2 := fun i => by
    have hyi := (hy i).ne'
    simp only [hg, RespData.mass, RespData.h, hh]
    field_simp
  have hL : ∀ i, (d.Lap *ᵥ g) i = d.mass i * g i - ∑ j, d.T0 i j * g j := fun i => by
    simp only [mulVec, dotProduct, RespData.Lap, Matrix.sub_apply, of_apply, sub_mul,
      Finset.sum_sub_distrib, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hq : g ⬝ᵥ (d.Lap *ᵥ g) = h * ((∑ i, f i ^ 2) - ∑ i, ∑ j, f i * (pNat d i j).re * f j) := by
    simp only [dotProduct, hL, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => hM i
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [← hT]; ring
  rw [hq, ← mul_assoc, inv_mul_cancel₀ hh0.ne', one_mul]
  ring

/-- The reference multiplier `λ = TA/(1 + (T − 1)A)` of `e^s c₀⁻¹𝓛̄_s` for `0 < A ≤ 2`, `T ≥ 1`:
`0 ≤ λ ≤ 2`, `(1 + e)² − (1 − e)λ ≤ 1 − λ + 5e` for `0 ≤ e ≤ 1`, and `1 − λ ≤ 1/(cT)` when
`A ≥ c`, `0 < c ≤ 1`. -/
private theorem lde_lam {A T e : ℝ} (hA0 : 0 < A) (hA2 : A ≤ 2) (hT : 1 ≤ T) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) :
    0 ≤ T * A / (1 + (T - 1) * A) ∧ T * A / (1 + (T - 1) * A) ≤ 2 ∧
      (1 + e) ^ 2 - (1 - e) * (T * A / (1 + (T - 1) * A)) ≤
        1 - T * A / (1 + (T - 1) * A) + 5 * e ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ A → 1 - T * A / (1 + (T - 1) * A) ≤ 1 / (c * T) := by
  have hD : 0 < 1 + (T - 1) * A := by nlinarith
  have hl0 : 0 ≤ T * A / (1 + (T - 1) * A) := by positivity
  have hl2 : T * A / (1 + (T - 1) * A) ≤ 2 := by
    rw [div_le_iff₀ hD]; nlinarith
  refine ⟨hl0, hl2, ?_, fun c hc hc1 hcA => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl2 he0]
  · have hcT : 0 < c * T := by positivity
    rw [one_sub_div hD.ne', div_le_div_iff₀ hD hcT]
    nlinarith [mul_nonneg (sub_nonneg.2 hT) (show 0 ≤ A - c + A * c by nlinarith)]

/-- The coefficient of `‖f‖₁²` in the first line of (13.36): with `η w¹⁶ = Y`,
`1 ≤ Y ≤ 16w`, `0 ≤ a ≤ w`, `w¹²⁸ ≤ L`, `w ≥ 2`: `2((ηa)² + 8/L) ≤ η w⁻⁴`. -/
private theorem lde_low_arith {w η Y a L : ℝ} (hw : 2 ≤ w) (hη : η * w ^ 16 = Y) (hY1 : 1 ≤ Y)
    (hY : Y ≤ 16 * w) (ha0 : 0 ≤ a) (ha : a ≤ w) (hL : w ^ 128 ≤ L) :
    2 * ((η * a) ^ 2 + 8 / L) ≤ η * (w ^ 4)⁻¹ := by
  have hw0 : 0 < w := by linarith
  have hw16 : 0 < w ^ 16 := by positivity
  have hη0 : 0 < η := by
    have : 0 < η * w ^ 16 := by linarith
    exact pos_of_mul_pos_left this hw16.le
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  -- `(ηa)² ≤ 16η w⁻¹³`
  have h1 : (η * a) ^ 2 ≤ η * (16 * w ^ 3) / w ^ 16 := by
    rw [le_div_iff₀ hw16]
    have : (η * a) ^ 2 * w ^ 16 ≤ η * w ^ 2 * (η * w ^ 16) := by
      have ha2 : a ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ ha0 ha 2
      nlinarith [mul_le_mul_of_nonneg_left ha2 (by positivity : (0 : ℝ) ≤ η ^ 2 * w ^ 16)]
    rw [hη] at this
    nlinarith [mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ η * w ^ 2)]
  have h2 : 8 / L ≤ 8 / w ^ 128 := by gcongr
  have hw9 : 512 ≤ w ^ 9 := by
    have := pow_le_pow_left₀ (by norm_num) hw 9
    norm_num at this
    linarith
  have hw108 : 1 ≤ w ^ 108 := one_le_pow₀ (by linarith)
  have hηw : 1 ≤ η * w ^ 16 := by linarith
  -- combine
  have e1 : 2 * (η * (16 * w ^ 3) / w ^ 16) ≤ η * (w ^ 4)⁻¹ / 2 := by
    rw [show η * (16 * w ^ 3) / w ^ 16 = η * (w ^ 4)⁻¹ * (16 / w ^ 9) by
      field_simp]
    have : 16 / w ^ 9 ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hp : 0 ≤ η * (w ^ 4)⁻¹ := by positivity
    nlinarith
  have e2 : 2 * (8 / w ^ 128) ≤ η * (w ^ 4)⁻¹ / 2 := by
    have hηi : 1 / w ^ 16 ≤ η := by rw [div_le_iff₀ hw16]; linarith
    have h32 : (32 : ℝ) ≤ w ^ 108 := by
      have h5 : (32 : ℝ) ≤ w ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num) hw 5
        norm_num at this
        linarith
      exact h5.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h8 : 2 * (8 / w ^ 128) ≤ 1 / (2 * w ^ 20) := by
      rw [show 2 * (8 / w ^ 128) = 16 / w ^ 128 by ring,
        div_le_div_iff₀ (by positivity) (by positivity),
        show w ^ 128 = w ^ 20 * w ^ 108 by ring]
      nlinarith [pow_pos hw0 20]
    have h9 : 1 / (2 * w ^ 20) ≤ η * (w ^ 4)⁻¹ / 2 := by
      calc 1 / (2 * w ^ 20) = 1 / w ^ 16 * (w ^ 4)⁻¹ / 2 := by field_simp
        _ ≤ η * (w ^ 4)⁻¹ / 2 := by gcongr
    linarith
  nlinarith

/-- The form bound behind the first line of (13.36): with `g = f/y`, `|y − 1| ≤ e ≤ 1/4`,
`(1 − e)𝓡 ≼ 𝓛` for a circulant `𝓡` of symbol `σ`, and the multiplier bound
`(1 + e)² − (1 − e)h⁻¹σ_k ≤ q + 5e + ι_k`, `ι ≥ 0`:
`⟨f, 𝒫^♮f⟩ ≤ 2(q + 5e)‖f‖₂² + 2(l⁻²Σ_kι_k)‖f‖₁²`. -/
private theorem lde_form_main (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) {e q : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ 1 / 4) (hy : ∀ x, 1 - e ≤ d.y x ∧ d.y x ≤ 1 + e) (hq : 0 ≤ q)
    (σ ι : Site l → ℝ) (hι : ∀ k, 0 ≤ ι k)
    (hL : LoewnerLe ((1 - e) • inverse_circ σ) d.Lap)
    (hpt : ∀ k, (1 + e) ^ 2 - (1 - e) * ((d.β / d.m)⁻¹ * σ k) ≤ q + 5 * e + ι k)
    (f : Site l → ℝ) :
    ∑ i, ∑ j, f i * (pNat d i j).re * f j ≤
      2 * (q + 5 * e) * (∑ i, f i ^ 2) +
        2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ι k) * (∑ i, |f i|) ^ 2 := by
  have hypos : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  set hi := (d.β / d.m)⁻¹ with hhi
  have hhi0 : 0 ≤ hi := by positivity
  set g : Site l → ℝ := fun x => f x / d.y x with hg
  set N := ((l : ℝ) ^ 2)⁻¹ with hN
  set G : Site l → ℝ := fun k => ‖∑ x, (g x : ℂ) * phase l k x‖ ^ 2 with hG
  have hG0 : ∀ k, 0 ≤ G k := fun k => sq_nonneg _
  have hN0 : 0 ≤ N := by positivity
  have hpar : ∑ x, g x ^ 2 = N * ∑ k, G k := lde_parseval g
  have hquad : g ⬝ᵥ (inverse_circ σ *ᵥ g) = N * ∑ k, σ k * G k := lde_quad σ g
  have hid := lde_form_id d hm hβ hypos f
  have hLo : (1 - e) * (g ⬝ᵥ (inverse_circ σ *ᵥ g)) ≤ g ⬝ᵥ (d.Lap *ᵥ g) := by
    have h := hL g
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  have hfg : ∀ x, f x = d.y x * g x := fun x => by
    simp only [hg]
    field_simp [(hypos x).ne']
  have hf2 : ∑ i, f i ^ 2 ≤ (1 + e) ^ 2 * ∑ x, g x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hfg x, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hypos x).le (hy x).2 2) (sq_nonneg _)
  have hGle : ∀ k, G k ≤ (∑ x, |g x|) ^ 2 := fun k =>
    pow_le_pow_left₀ (norm_nonneg _) (lde_hat_le g k) 2
  have hS : ∑ i, ∑ j, f i * (pNat d i j).re * f j ≤
      (q + 5 * e) * (∑ x, g x ^ 2) + N * (∑ k, ι k) * (∑ x, |g x|) ^ 2 := by
    rw [hid]
    have h1 : hi * ((1 - e) * (N * ∑ k, σ k * G k)) ≤ hi * (g ⬝ᵥ (d.Lap *ᵥ g)) := by
      rw [← hquad]
      exact mul_le_mul_of_nonneg_left hLo hhi0
    have h2 : N * ∑ k, ((1 + e) ^ 2 - (1 - e) * (hi * σ k)) * G k =
        (1 + e) ^ 2 * (N * ∑ k, G k) - hi * ((1 - e) * (N * ∑ k, σ k * G k)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 : N * ∑ k, ((1 + e) ^ 2 - (1 - e) * (hi * σ k)) * G k ≤
        N * ∑ k, (q + 5 * e + ι k) * G k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hpt k) (hG0 k)) hN0
    have h4 : N * ∑ k, (q + 5 * e + ι k) * G k =
        (q + 5 * e) * (N * ∑ k, G k) + N * ∑ k, ι k * G k := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h5 : ∑ k, ι k * G k ≤ (∑ k, ι k) * (∑ x, |g x|) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hGle k) (hι k)
    have h6 : N * ∑ k, ι k * G k ≤ N * (∑ k, ι k) * (∑ x, |g x|) ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 hN0
    rw [← hpar] at h2 h4
    have h7 : (∑ i, f i ^ 2) - hi * (g ⬝ᵥ (d.Lap *ᵥ g)) ≤
        (1 + e) ^ 2 * (∑ x, g x ^ 2) - hi * ((1 - e) * (N * ∑ k, σ k * G k)) := by linarith
    linarith
  have hg2 : ∑ x, g x ^ 2 ≤ 2 * ∑ x, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hfg x, mul_pow]
    have h34 : 3 / 4 ≤ d.y x := by linarith [(hy x).1]
    have : (1 / 2 : ℝ) ≤ d.y x ^ 2 := by nlinarith
    have hg0 := sq_nonneg (g x)
    nlinarith
  have hg1 : (∑ x, |g x|) ^ 2 ≤ 2 * (∑ x, |f x|) ^ 2 := by
    have h1 : ∑ x, |g x| ≤ 4 / 3 * ∑ x, |f x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hfg x, abs_mul, abs_of_pos (hypos x)]
      have h34 : 3 / 4 ≤ d.y x := by linarith [(hy x).1]
      have ha := abs_nonneg (g x)
      nlinarith
    have h0 : 0 ≤ ∑ x, |g x| := Finset.sum_nonneg fun x _ => abs_nonneg _
    have h2 := pow_le_pow_left₀ h0 h1 2
    have h3 := sq_nonneg (∑ x, |f x|)
    nlinarith
  have hqe : 0 ≤ q + 5 * e := by positivity
  have hc1 : 0 ≤ N * (∑ k, ι k) := mul_nonneg hN0 (Finset.sum_nonneg fun k _ => hι k)
  calc ∑ i, ∑ j, f i * (pNat d i j).re * f j
      ≤ (q + 5 * e) * (∑ x, g x ^ 2) + N * (∑ k, ι k) * (∑ x, |g x|) ^ 2 := hS
    _ ≤ (q + 5 * e) * (2 * ∑ x, f x ^ 2) + N * (∑ k, ι k) * (2 * (∑ x, |f x|) ^ 2) := by
        gcongr
    _ = _ := by ring

/-! ### Deterministic bounds at a node -/

/-- (13.35): in the window and the low ratio, at a node `k` with `s_k ≤ C_T log 𝔪`
passing the state tests of §13.8 (cap `L₁ ≥ 1` through `T₀ ≥ 1`, the barriers (13.34)
after, `ν_b = Y^{.8}`, `Z_b = Y^{−1/2}(log Y)⁶`),
`‖v‖_∞ ≤ C_d Y^{−1/2}(T^{−1}(1 + log Y)⁶ + T^{−.54} + T^{−.02})`, `T = e^{s_k}`. -/
theorem cl_decay (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ L₁ : ℝ, 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ Cd 𝔪₀ : ℝ, 0 < Cd ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ω : GridSpace (Site l) n Ωs) (T₀ : ℝ) (k : ℕ),
    1 ≤ T₀ → gridTime g k ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω k →
    let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    let s := gridTime g k
    supNorm d.v ≤ Cd * m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + Real.log m.im) ^ 6 +
      Real.exp (-(0.54 : ℝ) * s) + Real.exp (-(0.02 : ℝ) * s)) :=
  by
  intro CL CT aρ L₁ hCL hCT haρ hL₁
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨Cf, 𝔪f, hCf, hf⟩ := cl_feedback aE (4 / min 1 cg) (2 * CL + 10) haE hCa (by linarith)
  obtain ⟨𝔪n, -, hn⟩ := lde_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, -, hYl⟩ := typicalImproveSteps_largeY aE haE 1
  refine ⟨Cf * (2 + L₁ ^ 2), max (max 𝔪f 𝔪n) 𝔪y, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ g ω T₀ k hT₀ hsT ρ htest d s
  have h𝔪f : 𝔪f ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  obtain ⟨⟨⟨-, hmarg⟩, hcol⟩, -, hZ⟩ := htest
  have hs0 : 0 ≤ s := lde_gridTime_nonneg g k
  obtain ⟨ν, U, -, -, hroot, hy, hinv, hsize⟩ :=
    hn 𝔪 h𝔪n l hl hlC E hE m hm hgap _ _ hs0 hsT hmarg
  obtain ⟨-, hY1, -⟩ := hYl 𝔪 h𝔪y l hl E hE m hm
  have hv := hf 𝔪 h𝔪f l hl E hE m hm hlow (gridX g (1 / 𝔪) k ω) s
    ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6)
    (lowBar L₁ T₀ barL s) (lowBar L₁ T₀ barH s) hs0 hroot hy hinv hsize hZ hcol.1 hcol.2.1
  refine hv.trans ?_
  have hP : 0 ≤ m.im ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlog : 0 ≤ Real.log m.im := Real.log_nonneg hY1
  have h6 : Real.log m.im ^ 6 ≤ (1 + Real.log m.im) ^ 6 :=
    pow_le_pow_left₀ hlog (by linarith) 6
  have hA := lde_decay_arith (s := s) hL₁ hT₀ hs0
  have ha := Real.exp_pos (-s)
  have hL2 : 1 ≤ 2 + L₁ ^ 2 := by nlinarith
  have hB : Real.exp (-s) * Real.log m.im ^ 6 ≤
      (2 + L₁ ^ 2) * (Real.exp (-s) * (1 + Real.log m.im) ^ 6) := by
    calc Real.exp (-s) * Real.log m.im ^ 6 ≤ 1 * (Real.exp (-s) * (1 + Real.log m.im) ^ 6) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left h6 ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hL2 (by positivity)
  have key : Real.exp (-s) * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) +
      m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + lowBar L₁ T₀ barH s) +
        Real.sqrt (Real.exp (-s)) * (1 + lowBar L₁ T₀ barL s ^ 2)) ≤
      (2 + L₁ ^ 2) * (m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + Real.log m.im) ^ 6 +
        Real.exp (-(0.54 : ℝ) * s) + Real.exp (-(0.02 : ℝ) * s))) := by
    have e : Real.exp (-s) * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) +
        m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + lowBar L₁ T₀ barH s) +
          Real.sqrt (Real.exp (-s)) * (1 + lowBar L₁ T₀ barL s ^ 2)) =
        m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * Real.log m.im ^ 6 +
          (Real.exp (-s) * (1 + lowBar L₁ T₀ barH s) +
            Real.sqrt (Real.exp (-s)) * (1 + lowBar L₁ T₀ barL s ^ 2))) := by ring
    rw [e]
    have e2 : (2 + L₁ ^ 2) * (m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + Real.log m.im) ^ 6 +
        Real.exp (-(0.54 : ℝ) * s) + Real.exp (-(0.02 : ℝ) * s))) =
        m.im ^ (-(1 / 2 : ℝ)) * ((2 + L₁ ^ 2) * (Real.exp (-s) * (1 + Real.log m.im) ^ 6) +
          (2 + L₁ ^ 2) * (Real.exp (-(0.54 : ℝ) * s) + Real.exp (-(0.02 : ℝ) * s))) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (add_le_add hB hA) hP
  calc Cf * (Real.exp (-s) * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) +
        m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + lowBar L₁ T₀ barH s) +
          Real.sqrt (Real.exp (-s)) * (1 + lowBar L₁ T₀ barL s ^ 2)))
      ≤ Cf * ((2 + L₁ ^ 2) * (m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + Real.log m.im) ^ 6 +
        Real.exp (-(0.54 : ℝ) * s) + Real.exp (-(0.02 : ℝ) * s)))) :=
        mul_le_mul_of_nonneg_left key hCf.le
    _ = _ := by ring

/-- (13.36), first line: in the window and the low ratio, with `T₀ = Y^δ`,
`0 < δ ≤ 1/4`, at a positive root `ν` at a state `(Z, s)` with `log T₀ ≤ s ≤ C_T log 𝔪` where
(13.3) holds with error `C_q Y^{−.15}`, the counting matrix `𝒫^♮ = β|G|^{∘2}`
has `⟨f, 𝒫^♮f⟩_μ ≤ Y^{−δ/2}‖f‖²_{2,μ} + 𝔪^{−1/4}‖f‖²_{1,μ}` for every real `f`. -/
theorem cl_compactForm (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ Cq : ℝ, 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < Cq →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ),
    Real.log (m.im ^ δ) ≤ s → s ≤ CT * Real.log 𝔪 →
    IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν →
    let d := clData E (1 / 𝔪) m.im (Z, s) ν
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let e := Cq * m.im ^ (-(0.15 : ℝ))
    supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
      opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) s) ≤ e →
    LoewnerLe ((1 - e) • refL d0.Lap c₀ s) d.Lap → LoewnerLe d.Lap ((1 + e) • refL d0.Lap c₀ s) →
    ∀ f : Site l → ℝ,
      z.im * ∑ i, ∑ j, f i * (pNat d i j).re * f j ≤
        m.im ^ (-(δ / 2)) * (z.im * ∑ i, f i ^ 2) +
          𝔪 ^ (-(1 / 4 : ℝ)) * (z.im * ∑ i, |f i|) ^ 2 :=
  by
  intro CL CT aρ Cq hCL hCT haρ hCq δ hδ0 hδ
  set c' := min 1 cg with hc'
  have hc'0 : 0 < c' := lt_min one_pos hcg
  have hc'1 : c' ≤ 1 := min_le_left _ _
  have hc'g : c' ≤ cg := min_le_right _ _
  obtain ⟨𝔪y, -, hYl⟩ := typicalImproveSteps_largeY aE haE
    (max ((4 / c') ^ (2 / δ)) ((20 * Cq) ^ (40 : ℝ)))
  refine ⟨max 𝔪y (2 ^ 16), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow Z s ν hs1 hsT hroot d d0 c₀ e herr hL1 hL2 f
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪16 : (2 : ℝ) ^ 16 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (by norm_num) h𝔪16
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY₀, hY1, hYlog, -⟩ := hYl 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hzpos : 0 < z.im := by rw [hzim]; positivity
  -- `s ≥ 0` and `T = e^s ≥ Y^δ`
  have hs0 : 0 ≤ s := by
    rw [Real.log_rpow hY0 δ] at hs1
    nlinarith [Real.log_nonneg hY1]
  set T := Real.exp s with hT
  have hTY : m.im ^ δ ≤ T := by
    rw [hT, ← Real.exp_log (Real.rpow_pos_of_pos hY0 δ)]
    exact Real.exp_le_exp.2 hs1
  have hT1 : 1 ≤ T := Real.one_le_exp hs0
  -- `p = Y^{δ/2}`
  set p := m.im ^ (δ / 2) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hY0 _
  have hpp : m.im ^ δ = p ^ 2 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  have hpinv : m.im ^ (-(δ / 2)) = p⁻¹ := Real.rpow_neg hY0.le _
  have hp4 : 4 / c' ≤ p := by
    have h1 : (4 / c') ^ (2 / δ) ≤ m.im := le_trans (le_max_left _ _) hYY₀
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1
      (by positivity : 0 ≤ δ / 2)
    rwa [← Real.rpow_mul (by positivity), show 2 / δ * (δ / 2) = 1 by field_simp,
      Real.rpow_one] at h2
  have h20 : 20 * Cq ≤ m.im ^ (1 / 40 : ℝ) := by
    have h1 : (20 * Cq) ^ (40 : ℝ) ≤ m.im := le_trans (le_max_right _ _) hYY₀
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1
      (by norm_num : (0 : ℝ) ≤ 1 / 40)
    rwa [← Real.rpow_mul (by positivity), show (40 : ℝ) * (1 / 40) = 1 by norm_num,
      Real.rpow_one] at h2
  have hY40 : 0 < m.im ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hp1 : 1 ≤ p := Real.one_le_rpow hY1 (by positivity)
  -- the error `e = C_qY^{−.15}`
  have he15 : m.im ^ (-(0.15 : ℝ)) ≤ p⁻¹ * (m.im ^ (1 / 40 : ℝ))⁻¹ := by
    rw [← hpinv, ← Real.rpow_neg hY0.le, ← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have he0 : 0 ≤ e := by positivity
  have hCq40 : Cq * (m.im ^ (1 / 40 : ℝ))⁻¹ ≤ 1 / 20 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hY40]
    linarith
  have he20 : e ≤ p⁻¹ / 20 := by
    calc e = Cq * m.im ^ (-(0.15 : ℝ)) := rfl
      _ ≤ Cq * (p⁻¹ * (m.im ^ (1 / 40 : ℝ))⁻¹) := mul_le_mul_of_nonneg_left he15 hCq.le
      _ = p⁻¹ * (Cq * (m.im ^ (1 / 40 : ℝ))⁻¹) := by ring
      _ ≤ p⁻¹ * (1 / 20) := mul_le_mul_of_nonneg_left hCq40 (by positivity)
      _ = p⁻¹ / 20 := by ring
  have hpi1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have he14 : e ≤ 1 / 4 := by linarith
  -- `|y − 1| ≤ e`
  have hsup : supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ e := by
    have h0 : 0 ≤ opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) s) :=
      Real.sInf_nonneg fun _ ht => ht.1
    linarith
  have hy : ∀ x, 1 - e ≤ d.y x ∧ d.y x ≤ 1 + e := fun x => by
    have h1 := lde_le_supNorm (fun x => d.ν x - m / (m.im : ℂ)) x
    have h2 : (d.ν x - m / (m.im : ℂ)).im = d.y x - 1 := by
      rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY0.ne']
      rfl
    have h3 : |d.y x - 1| ≤ e := by
      calc |d.y x - 1| = |(d.ν x - m / (m.im : ℂ)).im| := by rw [h2]
        _ ≤ ‖d.ν x - m / (m.im : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ e := h1.trans hsup
    exact ⟨by linarith [neg_abs_le (d.y x - 1)], by linarith [le_abs_self (d.y x - 1)]⟩
  have hypos : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hdm : 0 < d.m := by
    change 0 < 1 / (1 / 𝔪 * m.im)
    positivity
  have hdβ : 0 < d.β := by
    change 0 < m.im ^ 2 * remVar (1 / 𝔪) s
    unfold remVar
    positivity
  -- the free data and the reference form
  obtain ⟨-, hc₀eq, -, hLap⟩ := lde_free E (1 / 𝔪) hγ m hm
  obtain ⟨hAe, hA0, hApos, hA2⟩ := lde_symbol 𝔪 h𝔪0 E m cg Cg hcg hm hgap
  set A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re
    with hA
  have hc₀ : c₀ = (1 / 𝔪) ^ 2 * m.im ^ 3 := hc₀eq
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  have hh : d.β / d.m = c₀ * Real.exp (-s) := by
    change m.im ^ 2 * remVar (1 / 𝔪) s / (1 / (1 / 𝔪 * m.im)) = c₀ * Real.exp (-s)
    rw [hc₀]
    unfold remVar
    field_simp
  set σ : Site l → ℝ := fun k => if k = 0 then 0 else
    ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ with hσ
  have hRef : refL d0.Lap c₀ s = inverse_circ σ := by
    rw [show d0.Lap = inverse_circ (fun k => c₀ * A k) from hLap]
    exact (lde_ref A hAe hA0 hApos c₀ hc₀0 s hs0).2
  -- the multiplier, pointwise
  set r := z.im * 𝔪 ^ (0.0001 : ℝ) with hr
  set ind : Site l → ℝ := fun k => if freqNorm l k ≤ r then 1 else 0 with hind
  set q₀ := 1 / (c' * T) with hq₀
  have hq0 : 0 ≤ q₀ := by positivity
  have hind0 : ∀ k, 0 ≤ ind k := fun k => by
    simp only [hind]; split_ifs <;> norm_num
  have hpt : ∀ k, (1 + e) ^ 2 - (1 - e) * ((d.β / d.m)⁻¹ * σ k) ≤ q₀ + 5 * e + ind k := by
    intro k
    by_cases hk : k = 0
    · have hσ0 : σ k = 0 := by simp only [hσ, hk, ite_true]
      have hind1 : ind k = 1 := by
        have h0 : freqNorm l k = 0 := by
          rw [hk]; simp [freqNorm, cyclicDist]
        simp only [hind, h0]
        exact ite_eq_left_iff.mpr fun h => absurd (by positivity) h
      rw [hσ0, hind1, mul_zero, mul_zero, sub_zero]
      have hee : e * e ≤ e * (1 / 4) := mul_le_mul_of_nonneg_left he14 he0
      linarith
    · have hAk := hApos k hk
      have hA2k := hA2 k
      have hlam : (d.β / d.m)⁻¹ * σ k = T * A k / (1 + (T - 1) * A k) := by
        have e1 : (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1) =
            (1 + (T - 1) * A k) / (c₀ * A k) := by
          rw [← hT]
          field_simp
        simp only [hσ, hk, ite_false]
        rw [hh, e1, inv_div, Real.exp_neg, ← hT]
        field_simp
      obtain ⟨hl0, -, hle, hc⟩ := lde_lam hAk hA2k hT1 he0 (by linarith)
      rw [hlam]
      by_cases hlo : freqNorm l k ≤ r
      · have hind1 : ind k = 1 := by simp only [hind, hlo, ite_true]
        rw [hind1]
        linarith
      · have hind0' : ind k = 0 := by simp only [hind, hlo, ite_false]
        rw [hind0']
        push Not at hlo
        have hv : 𝔪 ^ (0.0001 : ℝ) < freqNorm l k / z.im := by
          rw [lt_div_iff₀ hzpos]
          linarith [mul_comm z.im (𝔪 ^ (0.0001 : ℝ))]
        have hgk := (hgap k).2.2.2.2 hv
        have := hc c' hc'0 hc'1 (le_trans hc'g hgk)
        linarith
  have hS := lde_form_main d hdm hdβ he0 he14 hy hq0 σ ind hind0 (by rw [← hRef]; exact hL1)
    hpt f
  have hcount : ((l : ℝ) ^ 2)⁻¹ * (∑ k, ind k) ≤ r ^ 2 + 8 / (l : ℝ) ^ 2 := by
    have : ∑ k, ind k = (((Finset.univ : Finset (Site l)).filter fun k => freqNorm l k ≤ r).card :
        ℝ) := by
      simp only [hind]
      rw [Finset.sum_boole]
    rw [this]
    exact lde_count (by positivity)
  -- the coefficient of `‖f‖₂²`
  have hcoef2 : 2 * (q₀ + 5 * e) ≤ m.im ^ (-(δ / 2)) := by
    rw [hpinv]
    have hq : q₀ ≤ 1 / (c' * p ^ 2) := by
      rw [hq₀]
      gcongr
      rw [← hpp]
      exact hTY
    have h4 : 2 * (1 / (c' * p ^ 2)) ≤ p⁻¹ / 2 := by
      rw [show 2 * (1 / (c' * p ^ 2)) = 2 / (c' * p ^ 2) by ring,
        div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hc'0] at hp4
      have : p⁻¹ / 2 * (c' * p ^ 2) = c' * p / 2 := by field_simp
      rw [this]
      linarith
    linarith
  -- the coefficient of `‖f‖₁²`
  set w := 𝔪 ^ (1 / 16 : ℝ) with hw
  have hw16 : w ^ 16 = 𝔪 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hw2 : 2 ≤ w := by
    have h := Real.rpow_le_rpow (by norm_num) h𝔪16 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    have h2 : ((2 : ℝ) ^ 16) ^ (1 / 16 : ℝ) = 2 := by
      rw [show (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [h2] at h
    exact h
  have hw4 : 𝔪 ^ (-(1 / 4 : ℝ)) = (w ^ 4)⁻¹ := by
    rw [Real.rpow_neg h𝔪0.le, hw, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hηw : z.im * w ^ 16 = m.im := by
    rw [hw16, hzim]
    field_simp
  have hYw : m.im ≤ 16 * w := by
    have h := Real.log_le_rpow_div h𝔪0.le (by norm_num : (0 : ℝ) < 1 / 16)
    rw [← hw] at h
    linarith [show w / (1 / 16) = 16 * w by ring]
  have haw : 𝔪 ^ (0.0001 : ℝ) ≤ w := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  have hLw : w ^ 128 ≤ (l : ℝ) ^ 2 := by
    rw [show w ^ 128 = ((w ^ 16) ^ 4) ^ 2 by ring, hw16]
    exact pow_le_pow_left₀ (by positivity) hl 2
  have hcoef1 : 2 * (r ^ 2 + 8 / (l : ℝ) ^ 2) ≤ 𝔪 ^ (-(1 / 4 : ℝ)) * z.im := by
    rw [hw4, mul_comm ((w ^ 4)⁻¹)]
    exact lde_low_arith hw2 hηw hY1 hYw (by positivity) haw hLw
  -- conclusion
  have hA1 : ∑ i, ∑ j, f i * (pNat d i j).re * f j ≤
      m.im ^ (-(δ / 2)) * (∑ i, f i ^ 2) + 𝔪 ^ (-(1 / 4 : ℝ)) * z.im * (∑ i, |f i|) ^ 2 := by
    have hF2 : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hF1 : 0 ≤ (∑ i, |f i|) ^ 2 := sq_nonneg _
    calc ∑ i, ∑ j, f i * (pNat d i j).re * f j
        ≤ 2 * (q₀ + 5 * e) * (∑ i, f i ^ 2) +
          2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ind k) * (∑ i, |f i|) ^ 2 := hS
      _ ≤ m.im ^ (-(δ / 2)) * (∑ i, f i ^ 2) +
          2 * (r ^ 2 + 8 / (l : ℝ) ^ 2) * (∑ i, |f i|) ^ 2 := by
          gcongr
      _ ≤ _ := by gcongr
  calc z.im * ∑ i, ∑ j, f i * (pNat d i j).re * f j
      ≤ z.im * (m.im ^ (-(δ / 2)) * (∑ i, f i ^ 2) +
        𝔪 ^ (-(1 / 4 : ℝ)) * z.im * (∑ i, |f i|) ^ 2) := mul_le_mul_of_nonneg_left hA1 hzpos.le
    _ = _ := by ring

/-- (13.36), second line: in the window and the low ratio, with `T₀ = Y^δ`,
`0 ≤ δ ≤ .65`, at a node `k` with `s_k ≤ C_T log 𝔪` and `s_k ≤ 3 log Y` passing the state tests
of §13.8, `‖𝒵‖ ≤ z_b` with `z_b = C_z Y^{−1/2}(1 + log Y)⁶((1 + H_b)/T + (1 + L_b²)/√T)` at the
column levels of the node, `T = e^{s_k}`, for `𝒵` of (13.21). -/
theorem cl_compactZ (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ L₁ : ℝ, 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ Cz 𝔪₀ : ℝ, 0 < Cz ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ω : GridSpace (Site l) n Ωs) (δ : ℝ) (k : ℕ),
    0 ≤ δ → δ ≤ 0.65 → gridTime g k ≤ CT * Real.log 𝔪 → gridTime g k ≤ 3 * Real.log m.im →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let s := gridTime g k
    lowTests E 𝔪 cg ρ m g L₁ (m.im ^ δ) (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω k →
    OpNormLe (physZ (typData E 𝔪 ρ m g ω k) m.im)
      (Cz * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
        ((1 + lowBar L₁ (m.im ^ δ) barH s) / Real.exp s +
          (1 + lowBar L₁ (m.im ^ δ) barL s ^ 2) / Real.sqrt (Real.exp s))) :=
  by
  intro CL CT aρ L₁ hCL hCT haρ hL₁
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨Cf, 𝔪f, hCf, hf⟩ := cl_feedback aE (4 / min 1 cg) (2 * CL + 10) haE hCa (by linarith)
  obtain ⟨Cp, 𝔪p, hCp, hp⟩ := cl_physical_bound aE (4 / min 1 cg) (2 * CL + 10) haE hCa
    (by linarith)
  obtain ⟨𝔪n, -, hn⟩ := lde_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, h𝔪y2, hYl⟩ := typicalImproveSteps_largeY aE haE (L₁ ^ 4)
  refine ⟨Cp + 4 * Cf, max (max 𝔪f 𝔪p) (max 𝔪n 𝔪y), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ g ω δ k hδ0 hδ hsT hs3 ρ s htest
  have h𝔪f : 𝔪f ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪p : 𝔪p ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨⟨⟨-, hmarg⟩, hcol⟩, -, hZ⟩ := htest
  have hs0 : 0 ≤ s := lde_gridTime_nonneg g k
  obtain ⟨ν, U, hst, hνp, hroot, hy, hinv, hsize⟩ :=
    hn 𝔪 h𝔪n l hl hlC E hE m hm hgap _ _ hs0 hsT hmarg
  obtain ⟨hYL, hY1, -⟩ := hYl 𝔪 h𝔪y l hl E hE m hm
  have hY : 0 < m.im := by linarith
  have hLb4 : lowBar L₁ (m.im ^ δ) barL s ^ 4 ≤ m.im := lde_bar4 hY1 hYL hδ hs3
  have hbd : branchData 𝔪 E (1 / 𝔪) ν (gridX g (1 / 𝔪) k ω, gridTime g k) =
      typData E 𝔪 ρ m g ω k := by
    unfold typData branchData
    rw [hνp]
  have hZ0 := hp 𝔪 h𝔪p l hl E hE m hm 𝔪 ν U (gridX g (1 / 𝔪) k ω) (gridTime g k)
    (lowBar L₁ (m.im ^ δ) barL s) hst (by rw [hνp]; exact hy) hLb4 (by rw [hbd]; exact hcol.1)
  rw [hbd] at hZ0
  have hv := hf 𝔪 h𝔪f l hl E hE m hm hlow (gridX g (1 / 𝔪) k ω) s
    ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6)
    (lowBar L₁ (m.im ^ δ) barL s) (lowBar L₁ (m.im ^ δ) barH s) hs0 hroot hy hinv hsize hZ
    hcol.1 hcol.2.1
  set sv := supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, s)
    ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).v with hsv
  have hvv : (typData E 𝔪 ρ m g ω k).v = (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, s)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).v := by
    have h := (branchCl_unitFree (E := E) (one_div_pos.2 h𝔪0) hY
      (fun _ => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) (gridX g (1 / 𝔪) k ω, s)).2.2.2.2.2.2.1
    rw [one_div_one_div] at h
    exact h.symm
  have hsv0 : 0 ≤ sv := (norm_nonneg _).trans (lde_le_supNorm _ 0)
  have hdiag : OpNormLe (diagonal fun a => (((typData E 𝔪 ρ m g ω k).y a / m.im : ℝ) : ℂ) *
      (typData E 𝔪 ρ m g ω k).v a) (2 * sv) := lde_op_diag fun a => by
    rw [norm_mul, Complex.norm_real, hvv]
    have hya : (typData E 𝔪 ρ m g ω k).y a = ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0 a).im := rfl
    have h1 : ‖(typData E 𝔪 ρ m g ω k).y a / m.im‖ ≤ 2 := by
      rw [hya, Real.norm_eq_abs, abs_div, abs_of_pos hY, div_le_iff₀ hY,
        abs_of_pos (by linarith [(hy a).1])]
      exact (hy a).2
    exact mul_le_mul h1 (lde_le_supNorm _ a) (norm_nonneg _) (by norm_num)
  have hsum := lde_op_sum (by positivity) (by positivity) hZ0 hdiag
  change OpNormLe (physZ0 (typData E 𝔪 ρ m g ω k) m.im + diagonal fun a =>
    (((typData E 𝔪 ρ m g ω k).y a / m.im : ℝ) : ℂ) * (typData E 𝔪 ρ m g ω k).v a) _
  refine lde_op_mono (by positivity) ?_ hsum
  -- the bound `z_b` of (13.36)
  set P := m.im ^ (-(1 / 2 : ℝ)) with hP
  set Λ := (1 + Real.log m.im) ^ 6 with hΛ
  set a := Real.exp (-s) with ha
  set r := Real.sqrt (Real.exp (-s)) with hr
  set Hb := lowBar L₁ (m.im ^ δ) barH s with hHb
  set Lb := lowBar L₁ (m.im ^ δ) barL s with hLb
  have hP0 : 0 ≤ P := Real.rpow_nonneg hY.le _
  have hlog : 0 ≤ Real.log m.im := Real.log_nonneg hY1
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith)
  have h6 : Real.log m.im ^ 6 ≤ Λ := pow_le_pow_left₀ hlog (by linarith) 6
  have ha0 : 0 < a := Real.exp_pos _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hHb0 : 0 ≤ Hb := lde_barH_nonneg (by linarith) (Real.rpow_pos_of_pos hY _)
  have hiY := lde_inv_le_rpow hY1
  have hX : (1 + Hb) / Real.exp s = a * (1 + Hb) := by
    rw [ha, Real.exp_neg]; ring
  have hW : (1 + Lb ^ 2) / Real.sqrt (Real.exp s) = r * (1 + Lb ^ 2) := by
    rw [hr, Real.exp_neg, Real.sqrt_inv]; ring
  rw [hX, hW]
  set X := a * (1 + Hb) with hXd
  set W := r * (1 + Lb ^ 2) with hWd
  have hXa : a ≤ X := by rw [hXd]; nlinarith
  have hWr : r ≤ W := by rw [hWd]; nlinarith [sq_nonneg Lb]
  have hX0 : 0 ≤ X := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hT1 : Cp * Real.sqrt (Real.exp (-s)) / m.im ≤ Cp * (P * Λ * (X + W)) := by
    have e : Cp * Real.sqrt (Real.exp (-s)) / m.im = Cp * (r * (1 / m.im)) := by
      rw [hr]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hCp.le
    calc r * (1 / m.im) ≤ W * P := mul_le_mul hWr hiY (by positivity) hW0
      _ = P * 1 * W := by ring
      _ ≤ P * Λ * W := by gcongr
      _ ≤ P * Λ * (X + W) := by gcongr; linarith
  have hT2 : sv ≤ Cf * (2 * (P * Λ * (X + W))) := by
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ hCf.le)
    have e1 : a * (P * Real.log m.im ^ 6) ≤ P * Λ * X := by
      calc a * (P * Real.log m.im ^ 6) = P * (Real.log m.im ^ 6 * a) := by ring
        _ ≤ P * (Λ * X) := by gcongr
        _ = P * Λ * X := by ring
    have e2 : P * (X + W) ≤ P * Λ * (X + W) := by
      calc P * (X + W) = P * 1 * (X + W) := by ring
        _ ≤ P * Λ * (X + W) := by gcongr
    have e3 : 0 ≤ P * Λ * W := by positivity
    linarith
  nlinarith

/-- (13.4) at a node of §13.8: in the window and the low ratio, with
`T₀ = Y^δ`, `0 ≤ δ ≤ .65`, at a node `k` with `s_k ≤ C_T log 𝔪` and `s_k ≤ 3 log Y` passing the
state tests of §13.8, `ε ≤ C_εe^{−s}/Y²` with `C_ε` depending only on `a_E`, and
`b ≤ C_b Y^{−1/2}(1 + log Y)⁶e^{−.02s}`. -/
theorem low_envelope (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ CL CT aρ L₁ : ℝ, 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ Cb 𝔪₀ : ℝ, 0 < Cb ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ω : GridSpace (Site l) n Ωs) (δ : ℝ) (k : ℕ),
    0 ≤ δ → δ ≤ 0.65 → gridTime g k ≤ CT * Real.log 𝔪 → gridTime g k ≤ 3 * Real.log m.im →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    lowTests E 𝔪 cg ρ m g L₁ (m.im ^ δ) (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω k →
    let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    let s := gridTime g k
    d.J 0 / d.m ≤ Ce * Real.exp (-s) / m.im ^ 2 ∧
      bQty d ≤ Cb * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
        Real.exp (-(0.02 : ℝ) * s) :=
  by
  obtain ⟨Ce, 𝔪s, hCe, hsf⟩ := cl_smallFourth aE haE
  refine ⟨Ce, hCe, ?_⟩
  intro CL CT aρ L₁ hCL hCT haρ hL₁
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨Cd, 𝔪d, hCd, hd⟩ := cl_decay aE cg Cg haE hcg hCg CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨CW, hCW, hW⟩ := warm_inverse (4 / min 1 cg) (2 * CL + 10) hCa (by linarith)
  obtain ⟨𝔪n, -, hn⟩ := lde_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, h𝔪y2, hYl⟩ := typicalImproveSteps_largeY aE haE (L₁ ^ 4)
  refine ⟨(1 + CW) * Real.sqrt Ce + 6 * Cd, max (max 𝔪s 𝔪d) (max 𝔪n 𝔪y), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ g ω δ k hδ0 hδ hsT hs3 ρ htest d s
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪1 : 1 < 𝔪 := by linarith
  have htest' := htest
  obtain ⟨⟨⟨-, hmarg⟩, hcol⟩, -, -⟩ := htest
  have hs0 : 0 ≤ s := lde_gridTime_nonneg g k
  obtain ⟨ν, U, hst, hνp, -, hy, -, -⟩ := hn 𝔪 h𝔪n l hl hlC E hE m hm hgap _ _ hs0 hsT hmarg
  obtain ⟨hYL, hY1, -⟩ := hYl 𝔪 h𝔪y l hl E hE m hm
  have hY : 0 < m.im := by linarith
  have hT₀ : 1 ≤ m.im ^ δ := Real.one_le_rpow hY1 hδ0
  have hLb4 : lowBar L₁ (m.im ^ δ) barL s ^ 4 ≤ m.im := lde_bar4 hY1 hYL hδ hs3
  have hε : d.J 0 / d.m ≤ Ce * Real.exp (-s) / m.im ^ 2 :=
    (hsf 𝔪 h𝔪s l hl E hE m hm (gridX g (1 / 𝔪) k ω) s ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
      (lowBar L₁ (m.im ^ δ) barL s) (fun x => (hy x).1) hLb4 hcol.1).2
  refine ⟨hε, ?_⟩
  have hv : supNorm d.v ≤ Cd * m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-s) * (1 + Real.log m.im) ^ 6 +
      Real.exp (-(0.54 : ℝ) * s) + Real.exp (-(0.02 : ℝ) * s)) :=
    hd 𝔪 h𝔪d l hl hlC E hE m hm hgap hlow n Ωs g ω (m.im ^ δ) k hT₀ hsT htest'
  -- `‖B‖ ≤ C√ε` from the weighted clause of (8.2) at `w ≡ 1`, `p = 2`
  have hdcl : branchCl E (1 / 𝔪) m.im ν (gridX g (1 / 𝔪) k ω, gridTime g k) = d := by
    change _ = clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    conv_rhs => rw [← hνp]
    rfl
  obtain ⟨-, -, -, hbr, hp, hinv, hsize⟩ := hst
  obtain ⟨hH, hHr, hroot, hG⟩ := lde_root hY hbr hp
  rw [hdcl] at hroot hG hinv hsize
  have hm' : 0 < d.m := by
    change 0 < 1 / (1 / 𝔪 * m.im)
    positivity
  have hβ : 0 < d.β := by
    change 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g k)
    exact mul_pos (by positivity) (mul_pos (by positivity) (Real.exp_pos _))
  have Wd := hW l _ _ 𝔪 d hH hHr hβ hm' h𝔪1 hroot hG hinv hsize
  set e := Real.sqrt (d.J 0 / d.m) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hcol1 : ∀ x, ∑ y, ‖(((fun _ : Site l => (1 : ℝ)) y / (fun _ : Site l => (1 : ℝ)) x : ℝ) :
      ℂ) * d.C y x‖ ^ 2 ≤ 1 ^ 2 * (d.m * d.mass x) := fun x => by
    simp only [div_one, Complex.ofReal_one, one_mul, one_pow]
    exact le_of_eq (lde_ward_col hH d hm' hβ hroot hG x)
  have hBop : OpNormLe d.B (CW * e) := by
    intro f
    have h := Wd.2.2.2.2.2.2 (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl one_le_two hcol1 hcol1 f
    simp only [Complex.ofReal_one, one_mul, div_one, mul_one, lde_w2] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at h2
    exact h2
  have hsup0 : 0 ≤ supNorm d.v := (norm_nonneg _).trans (lde_le_supNorm _ 0)
  have hop : opNorm d.Vc ≤ supNorm d.v + CW * e :=
    csInf_le ⟨0, fun t ht => ht.1⟩ ⟨by positivity,
      lde_op_add hsup0 (by positivity) (lde_le_supNorm _) hBop⟩
  have hb : bQty d = e + opNorm d.Vc + supNorm d.v := rfl
  -- the bound on `b` in (13.4)
  have he1 : e ≤ Real.sqrt Ce * (Real.exp (-s / 2) * (1 / m.im)) := by
    rw [he]
    calc Real.sqrt (d.J 0 / d.m) ≤ Real.sqrt (Ce * Real.exp (-s) / m.im ^ 2) :=
          Real.sqrt_le_sqrt hε
      _ = Real.sqrt Ce * (Real.exp (-s / 2) * (1 / m.im)) := by
          rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hY.le, Real.sqrt_mul hCe.le,
            lde_sqrt_exp]
          ring
  set P := m.im ^ (-(1 / 2 : ℝ)) with hP
  set Λ := (1 + Real.log m.im) ^ 6 with hΛ
  set q := Real.exp (-(0.02 : ℝ) * s) with hq
  have hP0 : 0 ≤ P := Real.rpow_nonneg hY.le _
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith [Real.log_nonneg hY1])
  have hq0 : 0 < q := Real.exp_pos _
  have hiY := lde_inv_le_rpow hY1
  have hrq : Real.exp (-s / 2) ≤ q := Real.exp_le_exp.2 (by nlinarith)
  have hpr := lde_profile_le hY1 hs0
  have hA : Real.exp (-s / 2) * (1 / m.im) ≤ P * Λ * q := by
    calc Real.exp (-s / 2) * (1 / m.im) ≤ q * P := mul_le_mul hrq hiY (by positivity) hq0.le
      _ = P * 1 * q := by ring
      _ ≤ P * Λ * q := by gcongr
  have hB : supNorm d.v ≤ Cd * (P * (3 * (Λ * q))) := by
    refine hv.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpr hP0) hCd.le
  have hC : e ≤ Real.sqrt Ce * (P * Λ * q) :=
    he1.trans (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))
  rw [hb]
  have hCe' : 0 ≤ Real.sqrt Ce := Real.sqrt_nonneg _
  have hPLq : 0 ≤ P * Λ * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hC hCW.le]

end Anderson2D.Evol
