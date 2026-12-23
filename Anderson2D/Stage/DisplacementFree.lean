module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Warm.Displace
public import Anderson2D.Stage.FrameSymbol

/-!
# The two consequences of the form comparison for the displacement

§14.4 of Proposition 8 [wa:prop]: the norm of the transition restricted to `ρ ≥ U`, and the
energy of the cutoffs of squares, at a state whose form is comparable with the reference form.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The entrywise restriction of `𝒫` to `ρ_xz ≥ U` (§14.4). -/
def displacementFree_tail (d : RespData l) (U : ℝ) : Matrix (Site l) (Site l) ℝ :=
  of fun x z => if U ≤ d.rho x z then d.P x z else 0

/-- The state premises of §14.4 at the time `s` with the error `Δ`: a reversible Markov kernel
`𝒫` for the positive masses, `h = c₀°e^{−s}`, masses within `(1 ± Δ)²c₀°e^{−s}` (the field line of
(14.2) [wa:ordinary]) and the two form lines of (14.2) [wa:ordinary] against the reference form of
(13.1) at the free root `m`. -/
def displacementFree_Node (l : ℕ) [NeZero l] (𝔪 E : ℝ) (m : ℂ) (s Δ : ℝ) (d : RespData l) :
    Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  (∀ x, 0 < d.mass x) ∧ (∀ x z, 0 ≤ d.P x z) ∧ (∀ x, ∑ z, d.P x z = 1) ∧
    (∀ x z, d.mass x * d.P x z = d.mass z * d.P z x) ∧
    d.h = c₀ * Real.exp (-s) ∧
    (∀ x, (1 - Δ) ^ 2 * (c₀ * Real.exp (-s)) ≤ d.mass x ∧
      d.mass x ≤ (1 + Δ) ^ 2 * (c₀ * Real.exp (-s))) ∧
    LoewnerLe ((1 - Δ) • refL d₀.Lap c₀ s) d.Lap ∧ LoewnerLe d.Lap ((1 + Δ) • refL d₀.Lap c₀ s)

/-! ### Circulant matrices, the free data and the reference flow -/

section Circulant

open Anderson2D.Fourier

private theorem df_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem df_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem df_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem df_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem df_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem df_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem df_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem df_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [df_phase_negk, df_phase_neg]
      _ = phase l x (k + -k') := by
          rw [df_phase_comm k, df_phase_comm (-k'), df_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, df_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem df_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, df_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem df_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, df_phase_add, df_phase_neg]

private theorem df_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    df_phase_neg]

private theorem df_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← df_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, df_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem df_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [df_ker_real σ hσ, df_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem df_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem df_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, df_circ_map σ hσ, df_circ_map τ hτ, df_circ_map _ (df_even_mul hσ hτ)]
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
          rw [df_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem df_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => df_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem df_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem df_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), df_card,
    df_Nc]
  simp only [↓reduceIte, df_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem df_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem df_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem df_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := df_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem df_circ_transpose (σ : Site l → ℝ) : (inverse_circ σ)ᵀ = inverse_circ σ := by
  ext a b
  simp only [transpose_apply, inverse_circ, of_apply]
  rw [← neg_sub, df_ker_neg, Complex.conj_re]

private theorem df_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [df_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (df_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem df_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, df_constProj, ← hδ, ← df_circ_add, df_circ_inv _ hse hs, ← df_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem df_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, df_constProj, ← df_circ_one, ← df_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem df_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem df_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, df_ker_sub, Finset.sum_mul]
    rw [df_sum3]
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

private theorem df_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [df_phase_negk, dispersion_neg]

private theorem df_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← df_F_neg z (a - b)]
  simp [freeKernel]

private theorem df_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← df_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [df_F_neg]

private theorem df_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := df_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, df_phase_negk, df_phase_neg]
  rw [h2, Complex.conj_re]

private theorem df_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← df_phase_add, df_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), df_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem df_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, df_Phat_real, df_Phat_inv, Complex.ofReal_re]
  rw [df_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem df_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, df_circ_smul, df_circ_sub, df_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, df_circ_Phat, RespData.Lap, Matrix.sub_apply,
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
private theorem df_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, df_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), df_offConst, ← df_circ_smul,
      ← df_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, df_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem df_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem df_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases df_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem df_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases df_cd_eq j with e | e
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
private theorem df_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := df_quad (fun _ => (1 : ℝ)) f
  rw [df_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (df_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem df_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (df_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (df_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem df_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [df_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, df_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- The lower bound `cY⁻¹min(1, v²) ≤ a₀` of the Fourier field, `v = |ξ|/η`, `η = Y/𝔪`, at any
constant `c ≤ c_f`. -/
private theorem df_low {cf Cf 𝔪 E c : ℝ} {m : ℂ} (h : FrameSymbol l 𝔪 E m cf Cf) (hY : 0 < m.im)
    (hc : c ≤ cf) (k : Site l) :
    c * min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  have h1 : cf * min 1 ((freqNorm l k / (Anderson2D.PathWarm.freeZ 𝔪 E m).im) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) k).re := (h.1 k).2.2.1
  rw [Anderson2D.PathWarm.Defs_freeZ_im] at h1
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (le_min zero_le_one (sq_nonneg _))) hY.le) h1

/-- `a₀ > 0` off the zero frequency. -/
private theorem df_pos {cf Cf 𝔪 E : ℝ} {m : ℂ} (hcf : 0 < cf) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h : FrameSymbol l 𝔪 E m cf Cf) (k : Site l) (hk : k ≠ 0) :
    0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  refine lt_of_lt_of_le ?_ (df_low h hY le_rfl k)
  have hv : 0 < freqNorm l k / (m.im / 𝔪) := div_pos (df_freqNorm_pos k hk) (by positivity)
  have : 0 < min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) := lt_min one_pos (pow_pos hv 2)
  positivity

/-- The reference flow (13.1) at a free root: `Y > 0`, `c₀° = γ²Y³`, and `𝓛̄_s` is the circulant
of the symbol equal to `0` at `ξ = 0` and to `c₀a₀/(1 + (e^s − 1)a₀)` elsewhere. -/
private theorem df_flow {𝔪 E : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hm : FreeRoot l E (1 / 𝔪) m)
    (hpos : ∀ k : Site l, k ≠ 0 →
      0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re)
    (s : ℝ) (hs : 0 ≤ s) :
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 ∧
      refL d0.Lap (d0.β / d0.m) s = inverse_circ (fun k => if k = 0 then 0 else
        (((1 / 𝔪) ^ 2 * m.im ^ 3 *
            (1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re))⁻¹ +
          ((1 / 𝔪) ^ 2 * m.im ^ 3)⁻¹ * (Real.exp s - 1))⁻¹) := by
  intro d0
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hY, hc₀, -, hLap0⟩ := df_free E (1 / 𝔪) hγ m hm
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℝ,
      A = fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (df_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by rw [hA]; simp only [df_Phat_zero E (1 / 𝔪) hγ m hm, sub_self]
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by rw [hA]; exact hpos k hk
  have hc₀pos : 0 < (1 / 𝔪) ^ 2 * m.im ^ 3 := by positivity
  obtain ⟨-, hL⟩ := df_ref A hAeven hA0 hApos _ hc₀pos s hs
  refine ⟨hY, hc₀, ?_⟩
  have hd0 : d0.Lap = inverse_circ (fun k => (1 / 𝔪) ^ 2 * m.im ^ 3 * A k) := by
    rw [hA, ← hc₀]; exact hLap0
  rw [show d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 from hc₀, hd0, hL, hA]

/-- A circulant has all row sums equal to its symbol at `ξ = 0`. -/
private theorem df_rowSum (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (a : Site l) :
    ∑ b, inverse_circ σ a b = σ 0 := by
  have hδ : ∀ k : Site l, (if -k = 0 then (1 : ℝ) else 0) = if k = 0 then 1 else 0 := fun k => by
    simp only [neg_eq_zero]
  have h : inverse_circ σ * (constProj : Matrix (Site l) (Site l) ℝ) = σ 0 • constProj := by
    rw [df_constProj, df_circ_mul _ _ hσ hδ, ← df_circ_smul]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  have h' := congrFun (congrFun h a) a
  simp only [Matrix.mul_apply, Matrix.smul_apply, constProj, of_apply, smul_eq_mul,
    ← Finset.sum_mul] at h'
  refine mul_right_cancel₀ (inv_ne_zero ?_) h'
  rw [df_card]
  exact df_l2.ne'

/-- Maximum principle: if `P` is Markov, `0 ≤ t < 1` and `(I − tP)K ≥ 0` entrywise, then
`K ≥ 0` entrywise. -/
private theorem df_max (P K : Matrix (Site l) (Site l) ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b = 1)
    (h : ∀ a b, 0 ≤ K a b - t * ∑ z, P a z * K z b) (a b : Site l) : 0 ≤ K a b := by
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ (fun z => K z b)
    ⟨a, Finset.mem_univ _⟩
  have h1 : K x b ≤ ∑ z, P x z * K z b := by
    calc K x b = ∑ z, P x z * K x b := by rw [← Finset.sum_mul, hrow, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hx z (Finset.mem_univ _)) (hP _ _)
  have h2 : 0 ≤ (1 - t) * K x b := by
    have h3 := mul_le_mul_of_nonneg_left h1 ht0
    have h4 := h x b
    linarith
  exact (nonneg_of_mul_nonneg_right h2 (by linarith)).trans (hx a (Finset.mem_univ _))

end Circulant

/-! ### Operator norms of real kernels -/

section Norm

open Anderson2D.Fourier
open scoped Matrix.Norms.L2Operator

/-- A bound on `∑ (Mf)²` bounds the operator norm on `ℓ²`. -/
private theorem df_norm_le (M : Matrix (Site l) (Site l) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : Site l → ℝ, ∑ x, (M *ᵥ f) x ^ 2 ≤ C ^ 2 * ∑ x, f x ^ 2) : ‖M‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Matrix.ofLp_toEuclideanCLM]
  exact h x.ofLp

/-- The operator norm bounds `∑ (Mf)²`. -/
private theorem df_sq_le (M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    ∑ x, (M *ᵥ f) x ^ 2 ≤ ‖M‖ ^ 2 * ∑ x, f x ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 f)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  exact h2

/-- The bilinear form `u·Mv` against the operator norm. -/
private theorem df_bil (M : Matrix (Site l) (Site l) ℝ) (u v : Site l → ℝ) :
    u ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ * (Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2)) := by
  have h1 : (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (∑ x, u x ^ 2) * ∑ x, (M *ᵥ v) x ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (M *ᵥ v)
  have hU : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hV : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h3 : (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤
      (‖M‖ * (Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]
    refine h1.trans ((mul_le_mul_of_nonneg_left (df_sq_le M v) hU).trans_eq ?_)
    ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h3 (by positivity))

/-- A symmetric matrix with `|f·Mf| ≤ C|f|²` has operator norm at most `C`. -/
private theorem df_sym_le (M : Matrix (Site l) (Site l) ℝ) (hM : Mᵀ = M) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : Site l → ℝ, |f ⬝ᵥ (M *ᵥ f)| ≤ C * ∑ x, f x ^ 2) : ‖M‖ ≤ C := by
  refine df_norm_le M C hC fun f => ?_
  have hsym : ∀ u v : Site l → ℝ, u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have hpol : ∀ u v : Site l → ℝ,
      u ⬝ᵥ (M *ᵥ v) ≤ C / 2 * ((∑ x, u x ^ 2) + ∑ x, v x ^ 2) := by
    intro u v
    have h1 := (abs_le.mp (h (u + v))).2
    have h2 := (abs_le.mp (h (u - v))).1
    have e : (u + v) ⬝ᵥ (M *ᵥ (u + v)) - (u - v) ⬝ᵥ (M *ᵥ (u - v)) =
        4 * (u ⬝ᵥ (M *ᵥ v)) := by
      simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
        dotProduct_sub]
      rw [hsym v u]
      ring
    have e2 : (∑ x, (u + v) x ^ 2) + ∑ x, (u - v) x ^ 2 =
        2 * ((∑ x, u x ^ 2) + ∑ x, v x ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h3 := congrArg (fun t => C * t) e2
    simp only [mul_add] at h3
    linarith
  have hF : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hgg : (M *ᵥ f) ⬝ᵥ (M *ᵥ f) = ∑ x, (M *ᵥ f) x ^ 2 :=
    Finset.sum_congr rfl fun x _ => (sq _).symm
  rcases hC.lt_or_eq with hC0 | hC0
  · have h1 := hpol (M *ᵥ f) (C • f)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, hgg] at h1
    have e : ∑ x, (C • f) x ^ 2 = C ^ 2 * ∑ x, f x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [e] at h1
    have h2 : C * (∑ x, (M *ᵥ f) x ^ 2) ≤ C * (C ^ 2 * ∑ x, f x ^ 2) := by linarith
    exact le_of_mul_le_mul_left h2 hC0
  · have h1 := hpol (M *ᵥ f) f
    rw [hgg, ← hC0, zero_div, zero_mul] at h1
    rw [← hC0]
    simpa using h1

/-- The norm of a circulant is at most the supremum of its symbol. -/
private theorem df_circ_norm (σ : Site l → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ k, |σ k| ≤ C) :
    ‖inverse_circ σ‖ ≤ C := by
  refine df_sym_le _ (df_circ_transpose σ) C hC fun f => ?_
  have hN : (0 : ℝ) < (l : ℝ) ^ 2 := df_l2
  rw [df_quad, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  have h1 : |∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2| ≤
      C * ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖∑ x, (f x : ℂ) * phase l k x‖)]
    exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)
  rw [df_parseval] at h1
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN.le)).trans_eq ?_
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

/-- Schur's test for a symmetric nonnegative kernel with row sums at most `c`. -/
private theorem df_schur (M : Matrix (Site l) (Site l) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h0 : ∀ x z, 0 ≤ M x z) (hs : ∀ x z, M x z = M z x) (hrow : ∀ x, ∑ z, M x z ≤ c) :
    ‖M‖ ≤ c := by
  refine df_norm_le M c hc fun f => ?_
  have h1 : ∀ x, (M *ᵥ f) x ^ 2 ≤ c * ∑ z, M x z * f z ^ 2 := fun x => by
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun z => M x z * f z) (f := fun z => M x z) (g := fun z => M x z * f z ^ 2)
      (fun z _ => h0 x z) (fun z _ => mul_nonneg (h0 x z) (sq_nonneg _))
      (fun z _ => le_of_eq (by ring))
    exact h2.trans (mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun z _ => mul_nonneg (h0 x z) (sq_nonneg _)))
  have h3 : ∑ x, ∑ z, M x z * f z ^ 2 = ∑ z, (∑ x, M z x) * f z ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hs]
  calc ∑ x, (M *ᵥ f) x ^ 2 ≤ ∑ x, c * ∑ z, M x z * f z ^ 2 := Finset.sum_le_sum fun x _ => h1 x
    _ = c * ∑ z, (∑ x, M z x) * f z ^ 2 := by rw [← Finset.mul_sum, h3]
    _ ≤ c * ∑ z, c * f z ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hc
        exact mul_le_mul_of_nonneg_right (hrow z) (sq_nonneg _)
    _ = c ^ 2 * ∑ z, f z ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The operator norm is monotone on nonnegative kernels. -/
private theorem df_mono (M M' : Matrix (Site l) (Site l) ℝ) (h0 : ∀ x z, 0 ≤ M x z)
    (h : ∀ x z, M x z ≤ M' x z) : ‖M‖ ≤ ‖M'‖ := by
  refine df_norm_le M _ (norm_nonneg _) fun f => ?_
  have h1 : ∑ x, (M' *ᵥ fun z => |f z|) x ^ 2 ≤ ‖M'‖ ^ 2 * ∑ x, f x ^ 2 := by
    refine (df_sq_le M' _).trans_eq ?_
    simp only [sq_abs]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) h1
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 x z)]
  exact mul_le_mul_of_nonneg_right (h x z) (abs_nonneg _)

/-- A Gram kernel `Σ_j φ_j(x)φ_j(z)` with `Σ_j φ_j(x)² ≤ a` multiplies entrywise with norm at
most `a`. -/
private theorem df_gram {J : Type*} [Fintype J] (M : Matrix (Site l) (Site l) ℝ)
    (φ : J → Site l → ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x, ∑ j, φ j x ^ 2 ≤ a) :
    ‖(of fun x z => M x z * ∑ j, φ j x * φ j z : Matrix (Site l) (Site l) ℝ)‖ ≤ a * ‖M‖ := by
  refine df_norm_le _ _ (mul_nonneg ha (norm_nonneg _)) fun f => ?_
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℝ,
      g = (of fun x z => M x z * ∑ j, φ j x * φ j z : Matrix (Site l) (Site l) ℝ) *ᵥ f :=
    ⟨_, rfl⟩
  rw [← hg]
  have hgx : ∀ x, g x = ∑ z, (M x z * ∑ j, φ j x * φ j z) * f z := fun x => by rw [hg]; rfl
  have e : ∑ x, g x ^ 2 =
      ∑ j, (fun x => φ j x * g x) ⬝ᵥ (M *ᵥ fun z => φ j z * f z) := by
    have h1 : ∀ x, g x ^ 2 = ∑ j, φ j x * g x * ∑ z, M x z * (φ j z * f z) := fun x => by
      have h2 : g x ^ 2 = g x * ∑ z, (M x z * ∑ j, φ j x * φ j z) * f z := by
        rw [← hgx, sq]
      rw [h2]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
    rfl
  have hG : 0 ≤ ∑ x, g x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hF : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hsq : ∀ u : Site l → ℝ, ∑ j, ∑ x, (φ j x * u x) ^ 2 ≤ a * ∑ x, u x ^ 2 := fun u => by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [mul_pow]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
  have h2 : ∑ x, g x ^ 2 ≤ ‖M‖ * (Real.sqrt (a * ∑ x, g x ^ 2) *
      Real.sqrt (a * ∑ x, f x ^ 2)) := by
    calc ∑ x, g x ^ 2 = ∑ j, (fun x => φ j x * g x) ⬝ᵥ (M *ᵥ fun z => φ j z * f z) := e
      _ ≤ ∑ j, ‖M‖ * (Real.sqrt (∑ x, (φ j x * g x) ^ 2) *
            Real.sqrt (∑ x, (φ j x * f x) ^ 2)) :=
          Finset.sum_le_sum fun j _ => df_bil M _ _
      _ = ‖M‖ * ∑ j, Real.sqrt (∑ x, (φ j x * g x) ^ 2) *
            Real.sqrt (∑ x, (φ j x * f x) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ‖M‖ * (Real.sqrt (∑ j, ∑ x, (φ j x * g x) ^ 2) *
            Real.sqrt (∑ j, ∑ x, (φ j x * f x) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Real.sum_sqrt_mul_sqrt_le _ (fun j => Finset.sum_nonneg fun x _ => sq_nonneg _)
            (fun j => Finset.sum_nonneg fun x _ => sq_nonneg _)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul (Real.sqrt_le_sqrt (hsq g)) (Real.sqrt_le_sqrt (hsq f))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 : Real.sqrt (a * ∑ x, g x ^ 2) * Real.sqrt (a * ∑ x, f x ^ 2) =
      a * (Real.sqrt (∑ x, g x ^ 2) * Real.sqrt (∑ x, f x ^ 2)) := by
    rw [Real.sqrt_mul ha, Real.sqrt_mul ha]
    linear_combination (Real.sqrt (∑ x, g x ^ 2) * Real.sqrt (∑ x, f x ^ 2)) *
      Real.mul_self_sqrt ha
  rw [h3] at h2
  have h4 : Real.sqrt (∑ x, g x ^ 2) ≤ a * ‖M‖ * Real.sqrt (∑ x, f x ^ 2) := by
    rcases (Real.sqrt_nonneg (∑ x, g x ^ 2)).lt_or_eq with h0 | h0
    · refine le_of_mul_le_mul_left ?_ h0
      rw [Real.mul_self_sqrt hG]
      exact h2.trans_eq (by ring)
    · rw [← h0]
      exact mul_nonneg (mul_nonneg ha (norm_nonneg _)) (Real.sqrt_nonneg _)
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rwa [Real.sq_sqrt hG, mul_pow, Real.sq_sqrt hF] at h5

/-- A bound of `c^{1/2}Mc^{−1/2}` on `ℓ²` bounds `M` on `L²(c)`. -/
private theorem df_field (M : Matrix (Site l) (Site l) ℝ) (c : Site l → ℝ) (hc : ∀ x, 0 < c x)
    (t : ℝ) (ht : 0 ≤ t)
    (h : ‖(of fun x z => Real.sqrt (c x) * M x z / Real.sqrt (c z) :
      Matrix (Site l) (Site l) ℝ)‖ ≤ t) : FieldOpLe 2 c M t := by
  intro f
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℝ,
      A = of fun x z => Real.sqrt (c x) * M x z / Real.sqrt (c z) := ⟨_, rfl⟩
  rw [← hA] at h
  have hg : ∀ x, (A *ᵥ fun z => Real.sqrt (c z) * f z) x = Real.sqrt (c x) * (M *ᵥ f) x :=
    fun x => by
      simp only [hA, mulVec, dotProduct, of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := (Real.sqrt_pos.mpr (hc z)).ne'
      field_simp
  have e : ∀ u : Site l → ℝ, ∑ x, (Real.sqrt (c x) * u x) ^ 2 = ∑ x, c x * u x ^ 2 :=
    fun u => Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hc x).le]
  have h2 := df_sq_le A (fun z => Real.sqrt (c z) * f z)
  simp only [hg] at h2
  rw [e, e] at h2
  have hn : ∀ u : Site l → ℝ, fieldNorm 2 c u = Real.sqrt (∑ x, c x * u x ^ 2) := fun u => by
    rw [fieldNorm, Real.sqrt_eq_rpow]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs]
  rw [hn, hn]
  have h3 : ∑ x, c x * (M *ᵥ f) x ^ 2 ≤ t ^ 2 * ∑ x, c x * f x ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)))
  refine (Real.sqrt_le_sqrt h3).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]

end Norm

/-! ### Distances on the cyclic group, the tent multiplier and the second moment -/

section Lattice

open scoped Matrix.Norms.L2Operator

omit [NeZero l] in
private theorem df_cd_sub (a b : ZMod l) : cyclicDist a b = cyclicDist (a - b) 0 := by
  simp only [cyclicDist, sub_zero, zero_sub, neg_sub]

omit [NeZero l] in
private theorem df_cd_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  simp only [cyclicDist, min_comm]

omit [NeZero l] in
private theorem df_cd_neg (a : ZMod l) : cyclicDist (-a) 0 = cyclicDist a 0 := by
  simp only [cyclicDist, sub_zero, zero_sub, neg_neg, min_comm]

private theorem df_cd_val (a : ZMod l) : cyclicDist a 0 = a.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · rfl

private theorem df_cd_le_half (a b : ZMod l) : cyclicDist a b ≤ l / 2 := by
  rw [df_cd_sub, df_cd_val]
  exact ZMod.natAbs_valMinAbs_le _

/-- The cyclic distance is at most the absolute value of any integer lift. -/
private theorem df_cd_lift (n : ℤ) : cyclicDist ((n : ℤ) : ZMod l) 0 ≤ n.natAbs := by
  unfold cyclicDist
  rw [sub_zero, zero_sub]
  have key : ∀ k : ℤ, 0 ≤ k → ((k : ℤ) : ZMod l).val ≤ k.natAbs := fun k hk => by
    have h1 := ZMod.val_intCast (n := l) k
    have h2 := Int.emod_add_mul_ediv k (l : ℤ)
    have h3 : 0 ≤ (l : ℤ) * (k / (l : ℤ)) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.ediv_nonneg hk (Int.natCast_nonneg _))
    omega
  rcases le_total 0 n with h | h
  · exact (min_le_left _ _).trans (key n h)
  · refine (min_le_right _ _).trans ?_
    have := key (-n) (by omega)
    rwa [Int.cast_neg, Int.natAbs_neg] at this

private theorem df_cd_add (a b : ZMod l) :
    cyclicDist (a + b) 0 ≤ cyclicDist a 0 + cyclicDist b 0 := by
  have h := df_cd_lift (l := l) (a.valMinAbs + b.valMinAbs)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h
  rw [df_cd_val a, df_cd_val b]
  exact h.trans (Int.natAbs_add_le _ _)

private theorem df_cd_one : cyclicDist (1 : ZMod l) 0 ≤ 1 := by
  have h := df_cd_lift (l := l) 1
  rwa [Int.cast_one] at h

/-- The parallelogram bound for the cyclic distance. -/
private theorem df_par (a b : ZMod l) :
    (cyclicDist (a + b) 0 : ℝ) ^ 2 + (cyclicDist (a - b) 0 : ℝ) ^ 2 ≤
      2 * ((cyclicDist a 0 : ℝ) ^ 2 + (cyclicDist b 0 : ℝ) ^ 2) := by
  have h1 := df_cd_lift (l := l) (a.valMinAbs + b.valMinAbs)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h1
  have h2 := df_cd_lift (l := l) (a.valMinAbs - b.valMinAbs)
  rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h2
  have hsq : ∀ (d : ℕ) (n : ℤ), d ≤ n.natAbs → (d : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := fun d n h => by
    have h3 : (d : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast h
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg d) h3 2
    rwa [Nat.cast_natAbs, Int.cast_abs, sq_abs] at h4
  have e : ∀ x : ZMod l, (cyclicDist x 0 : ℝ) ^ 2 = (x.valMinAbs : ℝ) ^ 2 := fun x => by
    rw [df_cd_val, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have s1 := hsq _ _ h1
  have s2 := hsq _ _ h2
  push_cast at s1 s2
  rw [e a, e b]
  nlinarith

/-- The number of common base points of two intervals of length `a` with `2a ≤ l`. -/
private theorem df_interval (a : ℕ) (ha : 2 * a ≤ l) (x z : ZMod l) :
    ∑ j : ZMod l, (if (x - j).val < a then (1 : ℝ) else 0) *
      (if (z - j).val < a then (1 : ℝ) else 0) = max 0 ((a : ℝ) - cyclicDist x z) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ZMod l, δ = z - x := ⟨_, rfl⟩
  have h1 : ∑ j : ZMod l, (if (x - j).val < a then (1 : ℝ) else 0) *
      (if (z - j).val < a then (1 : ℝ) else 0) =
      ∑ u : ZMod l, if u.val < a then (if (u + δ).val < a then (1 : ℝ) else 0) else 0 := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun j => ?_
    have e : x - j + δ = z - j := by rw [hδ]; ring
    simp only [Equiv.subLeft_apply, e]
    split_ifs <;> simp
  have h2 : (∑ u : ZMod l, if u.val < a then (if (u + δ).val < a then (1 : ℝ) else 0) else 0) =
      ∑ n ∈ Finset.range a, if ((n : ZMod l) + δ).val < a then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun u => u.val) (fun n => (n : ZMod l)) (fun u hu => ?_)
      (fun n hn => ?_) (fun u _ => ZMod.natCast_zmod_val u) (fun n hn => ?_) (fun u _ => ?_)
    · simpa using hu
    · have hn' : n < a := by simpa using hn
      have : n < l := by omega
      simpa [ZMod.val_natCast_of_lt this] using hn'
    · have hn' : n < a := by simpa using hn
      exact ZMod.val_natCast_of_lt (by omega : n < l)
    · rw [ZMod.natCast_zmod_val]
  have hD : δ.val < l := ZMod.val_lt δ
  have h3 : ∀ n ∈ Finset.range a, (if ((n : ZMod l) + δ).val < a then (1 : ℝ) else 0) =
      (if n + δ.val < a then (1 : ℝ) else 0) + (if l ≤ n + δ.val then (1 : ℝ) else 0) := by
    intro n hn
    have hn' : n < a := Finset.mem_range.mp hn
    have hnl : n < l := by omega
    have hv : ((n : ZMod l) + δ).val = (n + δ.val) % l := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hnl]
    rw [hv]
    by_cases h : n + δ.val < l
    · rw [Nat.mod_eq_of_lt h, ite_eq_right (show ¬l ≤ n + δ.val by omega), add_zero]
    · have hm : (n + δ.val) % l = n + δ.val - l := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm, ite_eq_left (show n + δ.val - l < a by omega),
        ite_eq_right (show ¬n + δ.val < a by omega),
        ite_eq_left (show l ≤ n + δ.val by omega), zero_add]
  have hA : (Finset.range a).filter (fun n => n + δ.val < a) = Finset.range (a - δ.val) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hB : (Finset.range a).filter (fun n => l ≤ n + δ.val) = Finset.Ico (l - δ.val) a := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have hsum : (a - δ.val) + (a - (l - δ.val)) = a - cyclicDist x z := by
    have hc : cyclicDist x z = min (-δ).val δ.val := by
      rw [cyclicDist, hδ, neg_sub]
    rw [hc, ZMod.neg_val]
    split_ifs with h
    · have : δ.val = 0 := by rw [h, ZMod.val_zero]
      omega
    · omega
  rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole, hA, hB, Finset.card_range, Nat.card_Ico, ← Nat.cast_add, hsum]
  rcases le_total (cyclicDist x z) a with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]

/-- The product of two tents of widths `b, c` (`2b, 2c ≤ l`) multiplies entrywise with norm at
most `bc`. -/
private theorem df_tent (M : Matrix (Site l) (Site l) ℝ) (b c : ℕ) (hb : 2 * b ≤ l)
    (hc : 2 * c ≤ l) :
    ‖(of fun x z : Site l => M x z * (max 0 ((b : ℝ) - cyclicDist x.1 z.1) *
      max 0 ((c : ℝ) - cyclicDist x.2 z.2)) : Matrix (Site l) (Site l) ℝ)‖ ≤
      (b : ℝ) * c * ‖M‖ := by
  have hself : ∀ (d : ℕ) (y : ZMod l), max 0 ((d : ℝ) - cyclicDist y y) = d := fun d y => by
    have : cyclicDist y y = 0 := by simp [cyclicDist]
    rw [this, Nat.cast_zero, sub_zero, max_eq_right (Nat.cast_nonneg d)]
  have hsplit : ∀ x z : Site l,
      ∑ j : ZMod l × ZMod l,
        ((if (x.1 - j.1).val < b then (1 : ℝ) else 0) * (if (x.2 - j.2).val < c then 1 else 0)) *
        ((if (z.1 - j.1).val < b then (1 : ℝ) else 0) * (if (z.2 - j.2).val < c then 1 else 0)) =
      max 0 ((b : ℝ) - cyclicDist x.1 z.1) * max 0 ((c : ℝ) - cyclicDist x.2 z.2) := by
    intro x z
    rw [← df_interval b hb, ← df_interval c hc, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hg := df_gram M (J := ZMod l × ZMod l) (fun j x =>
      (if (x.1 - j.1).val < b then (1 : ℝ) else 0) * (if (x.2 - j.2).val < c then 1 else 0))
    ((b : ℝ) * c) (by positivity) (fun x => by
      simp only [sq]
      rw [hsplit, hself, hself])
  refine le_of_eq_of_le (congrArg norm ?_) hg
  ext x z
  simp only [of_apply]
  rw [hsplit]

/-- The trapezoid cutoff: `χ = 1` for coordinate distances at most `a`, `χ = 0` at distance at
least `2a`, and `χ` multiplies entrywise with norm at most `9` (`4a ≤ l`). -/
private theorem df_chi (a : ℕ) (ha : 1 ≤ a) (hal : 4 * a ≤ l) :
    ∃ χ : Site l → Site l → ℝ, (∀ x z, 0 ≤ χ x z) ∧ (∀ x z, χ x z ≤ 1) ∧
      (∀ x z, χ x z = χ z x) ∧ (∀ x z, 2 * a ≤ torusDist x z → χ x z = 0) ∧
      (∀ x z : Site l, cyclicDist x.1 z.1 ≤ a → cyclicDist x.2 z.2 ≤ a → χ x z = 1) ∧
      ∀ M : Matrix (Site l) (Site l) ℝ,
        ‖(of fun x z => M x z * χ x z : Matrix (Site l) (Site l) ℝ)‖ ≤ 9 * ‖M‖ := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ,
      T = fun d : ℕ => (max 0 (((2 * a : ℕ) : ℝ) - (d : ℝ)) - max 0 ((a : ℝ) - (d : ℝ))) / a :=
    ⟨_, rfl⟩
  have hT1 : ∀ d : ℕ, d ≤ a → T d = 1 := fun d hd => by
    have h1 : (d : ℝ) ≤ a := Nat.cast_le.mpr hd
    rw [hT]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [max_eq_right (by linarith), max_eq_right (by linarith), div_eq_one_iff_eq haR.ne']
    ring
  have hT0 : ∀ d : ℕ, 2 * a ≤ d → T d = 0 := fun d hd => by
    have h1 : 2 * (a : ℝ) ≤ d := by exact_mod_cast hd
    rw [hT]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, zero_div]
  have hTr : ∀ d : ℕ, 0 ≤ T d ∧ T d ≤ 1 := fun d => by
    rcases le_total d a with h | h
    · rw [hT1 d h]; exact ⟨zero_le_one, le_rfl⟩
    rcases le_total (2 * a) d with h' | h'
    · rw [hT0 d h']; exact ⟨le_rfl, zero_le_one⟩
    have h1 : (a : ℝ) ≤ d := Nat.cast_le.mpr h
    have h2 : (d : ℝ) ≤ 2 * a := by exact_mod_cast h'
    have e : T d = (2 * a - d) / a := by
      rw [hT]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [max_eq_right (by linarith), max_eq_left (by linarith), sub_zero]
    rw [e]
    exact ⟨div_nonneg (by linarith) haR.le, by rw [div_le_one haR]; linarith⟩
  refine ⟨fun x z => T (cyclicDist x.1 z.1) * T (cyclicDist x.2 z.2),
    fun x z => mul_nonneg (hTr _).1 (hTr _).1, fun x z => ?_, fun x z => ?_, fun x z h => ?_,
    fun x z h1 h2 => ?_, fun M => ?_⟩
  · exact (mul_le_mul (hTr _).2 (hTr _).2 (hTr _).1 zero_le_one).trans_eq (one_mul _)
  · beta_reduce
    rw [df_cd_comm x.1, df_cd_comm x.2]
  · beta_reduce
    rcases le_max_iff.mp h with h' | h'
    · rw [hT0 _ h', zero_mul]
    · rw [hT0 _ h', mul_zero]
  · beta_reduce
    rw [hT1 _ h1, hT1 _ h2, mul_one]
  · obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ → Matrix (Site l) (Site l) ℝ,
        N = fun b c : ℕ => of fun x z => M x z * (max 0 ((b : ℝ) - cyclicDist x.1 z.1) *
          max 0 ((c : ℝ) - cyclicDist x.2 z.2)) := ⟨_, rfl⟩
    have hb : ∀ b c : ℕ, 2 * b ≤ l → 2 * c ≤ l → ‖N b c‖ ≤ (b : ℝ) * c * ‖M‖ := fun b c h h' => by
      rw [hN]; exact df_tent M b c h h'
    have h2a : 2 * (2 * a) ≤ l := by omega
    have h1a : 2 * a ≤ l := by omega
    have e : (of fun x z => M x z * (T (cyclicDist x.1 z.1) * T (cyclicDist x.2 z.2)) :
        Matrix (Site l) (Site l) ℝ) =
        ((a : ℝ) ^ 2)⁻¹ • (N (2 * a) (2 * a) - N (2 * a) a - N a (2 * a) + N a a) := by
      ext x z
      simp only [hN, hT, of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        smul_eq_mul]
      field_simp
      ring
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h4 := hb _ _ h2a h2a
    have h5 := hb _ _ h2a h1a
    have h6 := hb _ _ h1a h2a
    have h7 := hb _ _ h1a h1a
    have h8 : ‖N (2 * a) (2 * a) - N (2 * a) a - N a (2 * a) + N a a‖ ≤
        (a : ℝ) ^ 2 * (9 * ‖M‖) := by
      refine (norm_add_le _ _).trans ?_
      have h9 := norm_sub_le (N (2 * a) (2 * a) - N (2 * a) a) (N a (2 * a))
      have h10 := norm_sub_le (N (2 * a) (2 * a)) (N (2 * a) a)
      push_cast at h4 h5 h6
      nlinarith
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans_eq ?_
    have := haR.ne'
    field_simp

/-- The second moment of a kernel with `k = (1 − q)p + q p∗k` is at most `(1 − q)⁻¹` times that of
`p` (`k, p` probability profiles, `k` even). -/
private theorem df_moment (k p : Site l → ℝ) (q : ℝ) (hk0 : ∀ u, 0 ≤ k u) (hp0 : ∀ u, 0 ≤ p u)
    (hke : ∀ u, k (-u) = k u) (hks : ∑ u, k u = 1) (hps : ∑ u, p u = 1) (hq0 : 0 ≤ q)
    (hrec : ∀ z, k z = (1 - q) * p z + q * ∑ y, p y * k (z - y)) (w : Site l → ℝ)
    (hw : w = fun u => (cyclicDist u.1 0 : ℝ) ^ 2 + (cyclicDist u.2 0 : ℝ) ^ 2) :
    (1 - q) * ∑ u, k u * w u ≤ ∑ u, p u * w u := by
  have hwneg : ∀ u : Site l, w (-u) = w u := fun u => by
    simp only [hw, Prod.fst_neg, Prod.snd_neg, df_cd_neg]
  have hpar : ∀ u y : Site l, w (u + y) + w (u - y) ≤ 2 * (w u + w y) := fun u y => by
    have h1 := df_par u.1 y.1
    have h2 := df_par u.2 y.2
    simp only [hw, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ u, k u * w u := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ u, p u * w u := ⟨_, rfl⟩
  have hshift : ∀ y : Site l, ∑ z, k (z - y) * w z ≤ m + w y := by
    intro y
    have h1 : ∑ z, k (z - y) * w z = ∑ u, k u * w (u + y) :=
      (Fintype.sum_equiv (Equiv.addRight y) _ _ fun u => by simp).symm
    have h2 : ∑ u, k u * w (u + y) = ∑ u, k u * w (u - y) := by
      refine Fintype.sum_equiv (Equiv.neg _) _ _ fun u => ?_
      rw [Equiv.neg_apply, hke, show -u - y = -(u + y) by abel, hwneg]
    have h3 : (∑ u, k u * w (u + y)) + ∑ u, k u * w (u - y) ≤ 2 * (m + w y) := by
      rw [← Finset.sum_add_distrib]
      have h4 : ∑ u, k u * (2 * (w u + w y)) = 2 * (m + w y) := by
        have h5 : ∑ u, k u * (2 * (w u + w y)) =
            2 * (∑ u, k u * w u) + 2 * w y * ∑ u, k u := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [h5, hks, ← hm]
        ring
      rw [← h4]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpar u y) (hk0 u)
    rw [h1]
    linarith
  have hm1 : m = (1 - q) * V + q * ∑ y, p y * ∑ z, k (z - y) * w z := by
    have e1 : ∑ z, k z * w z = (1 - q) * (∑ z, p z * w z) +
        q * ∑ z, ∑ y, p y * k (z - y) * w z := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hrec z, ← Finset.sum_mul]
      ring
    rw [hm, e1, ← hV, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hbound : ∑ y, p y * ∑ z, k (z - y) * w z ≤ m + V := by
    have h1 : ∑ y, p y * ∑ z, k (z - y) * w z ≤ ∑ y, p y * (m + w y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hshift y) (hp0 y)
    have h2 : ∑ y, p y * (m + w y) = m + V := by
      have h3 : ∑ y, p y * (m + w y) = m * (∑ y, p y) + ∑ y, p y * w y := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [h3, hps, ← hV, mul_one]
    exact h1.trans_eq h2
  have h := mul_le_mul_of_nonneg_left hbound hq0
  rw [← hm, ← hV]
  linarith

end Lattice

/-! ### The reference flow at a free root -/

section Data

open Anderson2D.Fourier

/-- `Y² ≤ 𝔪` at a free root, from the Ward identity. -/
private theorem df_Ysq {𝔪 E : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hm : FreeRoot l E (1 / 𝔪) m)
    (hY : 0 < m.im) : m.im ^ 2 ≤ 𝔪 := by
  have hz : (Anderson2D.PathWarm.freeZ 𝔪 E m).im = m.im / 𝔪 :=
    Anderson2D.PathWarm.Defs_freeZ_im 𝔪 E m
  have hm2 : m = freeGreenAvg l (Anderson2D.PathWarm.freeZ 𝔪 E m) := hm.2
  have hW := freeKernel_ward (L := l) (Anderson2D.PathWarm.freeZ 𝔪 E m) 0
  rw [freeKernel_diag, ← hm2] at hW
  have h1 : ‖m‖ ^ 2 ≤ ∑ x, ‖freeKernel l (Anderson2D.PathWarm.freeZ 𝔪 E m) x 0‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun x => ‖freeKernel l (Anderson2D.PathWarm.freeZ 𝔪 E m) x 0‖ ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ (0 : Site l)))
    rw [freeKernel_diag, ← hm2]
  have h2 : m.im ^ 2 ≤ ‖m‖ ^ 2 :=
    pow_le_pow_left₀ hY.le ((le_abs_self _).trans (Complex.abs_im_le_norm m)) 2
  have h3 : (Anderson2D.PathWarm.freeZ 𝔪 E m).im * m.im ^ 2 ≤ m.im :=
    (mul_le_mul_of_nonneg_left (h2.trans h1) (by rw [hz]; positivity)).trans_eq hW
  rw [hz, div_mul_eq_mul_div, div_le_iff₀ h𝔪] at h3
  exact le_of_mul_le_mul_left h3 hY

/-- The reference flow (13.1) at a free root under the Fourier field: `c₀° = γ²Y³`, the symbol `λ`
of `𝓛̄_s` with `0 ≤ λ ≤ (4/3)c_s°` and `λ ≤ C_f|ξ|²`, and the profile `k` of the Markov kernel
`I − 𝓛̄_s/c_s°`, with second moment at most `C_f/c_s°`. -/
private theorem df_data {cf Cf 𝔪 E : ℝ} {m : ℂ} (hcf : 0 < cf) (hCf : 0 < Cf) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (hm : FreeRoot l E (1 / 𝔪) m) (hsym : FrameSymbol l 𝔪 E m cf Cf) (s : ℝ)
    (hs2 : 2 ≤ Real.exp s) :
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    c₀ = (1 / 𝔪) ^ 2 * m.im ^ 3 ∧
    ∃ (lam k : Site l → ℝ), refL d0.Lap c₀ s = inverse_circ lam ∧
      (∀ j, 0 ≤ lam j ∧ lam j ≤ 4 / 3 * (c₀ * Real.exp (-s)) ∧
        lam j ≤ Cf * freqNorm l j ^ 2) ∧
      (∀ x z, (1 - (c₀ * Real.exp (-s))⁻¹ • inverse_circ lam : Matrix (Site l) (Site l) ℝ) x z =
        k (x - z)) ∧
      (∀ u, 0 ≤ k u) ∧ (∀ u, k (-u) = k u) ∧ (∑ u, k u = 1) ∧
      ∑ u, k u * ((cyclicDist u.1 0 : ℝ) ^ 2 + (cyclicDist u.2 0 : ℝ) ^ 2) ≤
        Cf / (c₀ * Real.exp (-s)) := by
  intro d0 c₀
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hs0 : 0 ≤ s := Real.one_le_exp_iff.mp (by linarith)
  have hes : 0 ≤ Real.exp s - 1 := by linarith
  have hpos : ∀ k : Site l, k ≠ 0 →
      0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re :=
    fun k hk => df_pos hcf h𝔪 hY hsym k hk
  obtain ⟨-, hc₀, hL⟩ := df_flow h𝔪 hm hpos s hs0
  have hc₀' : c₀ = (1 / 𝔪) ^ 2 * m.im ^ 3 := hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀']; positivity
  obtain ⟨p, hp⟩ : ∃ p : Site l → ℝ,
      p = fun k => (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hpe : ∀ k, p (-k) = p k := fun k => by rw [hp]; exact df_Phat_even _ _ _
  have hp0 : p 0 = 1 := by rw [hp]; exact df_Phat_zero E (1 / 𝔪) hγ m hm
  have hbound : ∀ j, 0 ≤ 1 - p j ∧ 1 - p j ≤ 2 ∧
      1 - p j ≤ Cf * (freqNorm l j / (m.im / 𝔪)) ^ 2 / m.im := fun j => by
    have h1 : cf ≤ 1 + (freePhat l (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) j).re :=
      (hsym.1 j).2.1
    have h2 : cf * min 1 ((freqNorm l j / (Anderson2D.PathWarm.freeZ 𝔪 E m).im) ^ 2) / m.im ≤
        1 - (freePhat l (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) j).re := (hsym.1 j).2.2.1
    have h3 : 1 - (freePhat l (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) j).re ≤
        Cf * (freqNorm l j / (Anderson2D.PathWarm.freeZ 𝔪 E m).im) ^ 2 / m.im :=
      (hsym.1 j).2.2.2.1
    have ez : Anderson2D.PathWarm.freeZ 𝔪 E m = (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m := rfl
    rw [Anderson2D.PathWarm.Defs_freeZ_im] at h2 h3
    rw [ez] at h1 h2 h3
    rw [hp]
    refine ⟨?_, by linarith, h3⟩
    exact le_trans (div_nonneg (mul_nonneg hcf.le (le_min zero_le_one (sq_nonneg _))) hY.le) h2
  have hD : ∀ k, 1 ≤ 1 + (Real.exp s - 1) * (1 - p k) := fun k => by
    have := mul_nonneg hes (hbound k).1
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : Site l → ℝ,
      lam = fun k => c₀ * (1 - p k) / (1 + (Real.exp s - 1) * (1 - p k)) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Site l → ℝ,
      κ = fun k => p k / (1 + (Real.exp s - 1) * (1 - p k)) := ⟨_, rfl⟩
  have hLc : refL d0.Lap c₀ s = inverse_circ lam := by
    have h1 : refL d0.Lap c₀ s = inverse_circ (fun k => if k = 0 then 0 else
        ((c₀ * (1 - p k))⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
      rw [hp, hc₀']
      exact (congrArg (fun x => refL d0.Lap x s) hc₀'.symm).trans hL
    rw [h1]
    congr 1
    funext k
    by_cases hk : k = 0
    · subst hk; simp [hlam, hp0]
    · have ha : 0 < 1 - p k := by rw [hp]; exact hpos k hk
      simp only [hlam, hk, ↓reduceIte]
      have := ha.ne'
      have := hc₀pos.ne'
      have := (lt_of_lt_of_le one_pos (hD k)).ne'
      field_simp
  have hKc : (1 - (c₀ * Real.exp (-s))⁻¹ • inverse_circ lam : Matrix (Site l) (Site l) ℝ) =
      inverse_circ κ := by
    have e : κ = (fun _ => (1 : ℝ)) - (c₀ * Real.exp (-s))⁻¹ • lam := by
      funext k
      have hD' := (lt_of_lt_of_le one_pos (hD k)).ne'
      have := hc₀pos.ne'
      have := (Real.exp_pos s).ne'
      simp only [hκ, hlam, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.exp_neg]
      field_simp
      ring
    rw [e, df_circ_sub, df_circ_one, df_circ_smul]
  have hκe : ∀ k, κ (-k) = κ k := fun k => by simp [hκ, hpe]
  obtain ⟨k, hk⟩ : ∃ k : Site l → ℝ, k = fun u => (inverse_ker κ u).re := ⟨_, rfl⟩
  have hKk : ∀ a b, inverse_circ κ a b = k (a - b) := fun _ _ => by rw [hk]; rfl
  have hke : ∀ u, k (-u) = k u := fun u => by
    rw [hk]
    simp only [df_ker_neg, Complex.conj_re]
  have hks : ∑ u, k u = 1 := by
    have h1 : ∑ b, inverse_circ κ 0 b = 1 := by
      rw [df_rowSum κ hκe, hκ]
      simp [hp0]
    rw [← h1]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun u => ?_
    rw [hKk, Equiv.neg_apply, zero_sub, neg_neg]
  have hPnn : ∀ a b, 0 ≤ inverse_circ p a b := fun a b => by
    rw [hp, df_circ_Phat]
    positivity
  have hProw : ∀ a, ∑ b, inverse_circ p a b = 1 := fun a => by rw [df_rowSum p hpe, hp0]
  have hsymb : κ - (1 - Real.exp (-s)) • (p * κ) = Real.exp (-s) • p := by
    funext j
    have hD' := (lt_of_lt_of_le one_pos (hD j)).ne'
    have := (Real.exp_pos s).ne'
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hκ, Real.exp_neg]
    field_simp
    ring
  have hres : inverse_circ κ - (1 - Real.exp (-s)) • (inverse_circ p * inverse_circ κ) =
      Real.exp (-s) • inverse_circ p := by
    rw [df_circ_mul p κ hpe hκe, ← df_circ_smul, ← df_circ_sub, hsymb, df_circ_smul]
  have hKnn : ∀ a b, 0 ≤ inverse_circ κ a b := by
    refine df_max (inverse_circ p) (inverse_circ κ) (1 - Real.exp (-s)) ?_ ?_ hPnn hProw
      fun a b => ?_
    · have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    · linarith [Real.exp_pos (-s)]
    · have h := congrFun (congrFun hres a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [← Matrix.mul_apply, h]
      exact mul_nonneg (Real.exp_pos _).le (hPnn a b)
  have hk0 : ∀ u, 0 ≤ k u := fun u => by
    have := hKnn u 0
    rwa [hKk, sub_zero] at this
  obtain ⟨q, hq⟩ : ∃ q : Site l → ℝ, q = fun u => (inverse_ker p u).re := ⟨_, rfl⟩
  have hPq : ∀ a b, inverse_circ p a b = q (a - b) := fun _ _ => by rw [hq]; rfl
  have hqv : ∀ u, q u = 1 / 𝔪 * ‖freeKernel l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) 0 u‖ ^ 2 := fun u => by
    have h1 := hPq u 0
    rw [sub_zero, hp, df_circ_Phat, df_F_apply, sub_zero] at h1
    exact h1.symm
  have hq0 : ∀ u, 0 ≤ q u := fun u => by rw [hqv]; positivity
  have hqs : ∑ u, q u = 1 := by
    rw [← hProw 0]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun u => ?_
    rw [hPq, Equiv.neg_apply, zero_sub, neg_neg]
  have hrec : ∀ z, k z = (1 - (1 - Real.exp (-s))) * q z +
      (1 - Real.exp (-s)) * ∑ y, q y * k (z - y) := fun z => by
    have h := congrFun (congrFun hres z) 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hKk, hPq,
      sub_zero] at h
    have h3 : ∑ y, q (z - y) * k y = ∑ y, q y * k (z - y) :=
      Fintype.sum_equiv (Equiv.subLeft z) _ _ fun y => by simp
    rw [h3] at h
    have e : 1 - (1 - Real.exp (-s)) = Real.exp (-s) := by ring
    rw [e]
    linarith
  have hmom : ∑ u, k u * ((cyclicDist u.1 0 : ℝ) ^ 2 + (cyclicDist u.2 0 : ℝ) ^ 2) ≤
      Cf / (c₀ * Real.exp (-s)) := by
    obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ,
        w = fun u => (cyclicDist u.1 0 : ℝ) ^ 2 + (cyclicDist u.2 0 : ℝ) ^ 2 := ⟨_, rfl⟩
    have h1 := df_moment k q (1 - Real.exp (-s)) hk0 hq0 hke hks hqs
      (by
        have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith) hrec w hw
    have e : 1 - (1 - Real.exp (-s)) = Real.exp (-s) := by ring
    rw [e] at h1
    have h2 : ∑ u, q u * w u =
        Anderson2D.PathWarm.freeStepVar l (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) := by
      unfold Anderson2D.PathWarm.freeStepVar
      exact Finset.sum_congr rfl fun u _ => by rw [hqv, hw]; rfl
    have h3 := hsym.2
    rw [Anderson2D.PathWarm.Defs_freeZ_im] at h3
    have h4 : Real.exp (-s) * ∑ u, k u * w u ≤ Cf / (m.im * (m.im / 𝔪) ^ 2) :=
      h1.trans (h2.trans_le h3)
    have e2 : ∑ u, k u * ((cyclicDist u.1 0 : ℝ) ^ 2 + (cyclicDist u.2 0 : ℝ) ^ 2) =
        ∑ u, k u * w u := by rw [hw]
    rw [e2, le_div_iff₀ (mul_pos hc₀pos (Real.exp_pos _))]
    calc (∑ u, k u * w u) * (c₀ * Real.exp (-s)) = c₀ * (Real.exp (-s) * ∑ u, k u * w u) := by
          ring
      _ ≤ c₀ * (Cf / (m.im * (m.im / 𝔪) ^ 2)) := mul_le_mul_of_nonneg_left h4 hc₀pos.le
      _ = Cf := by
          rw [hc₀']
          have := h𝔪.ne'
          have := hY.ne'
          field_simp
  refine ⟨hc₀', lam, k, hLc, fun j => ?_, fun a b => by rw [hKc, hKk], hk0, hke, hks, hmom⟩
  obtain ⟨ha0, ha2, haC⟩ := hbound j
  have hD' : 0 < 1 + (Real.exp s - 1) * (1 - p j) := lt_of_lt_of_le one_pos (hD j)
  rw [hlam]
  refine ⟨div_nonneg (mul_nonneg hc₀pos.le ha0) hD'.le, ?_, ?_⟩
  · have hkey : Real.exp s * (1 - p j) ≤ 4 / 3 * (1 + (Real.exp s - 1) * (1 - p j)) := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hs2)]
    change c₀ * (1 - p j) / (1 + (Real.exp s - 1) * (1 - p j)) ≤ 4 / 3 * (c₀ * Real.exp (-s))
    rw [div_le_iff₀ hD', Real.exp_neg]
    have e : c₀ * (1 - p j) = c₀ * (Real.exp s)⁻¹ * (Real.exp s * (1 - p j)) := by
      have := (Real.exp_pos s).ne'
      field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left hkey
      (mul_nonneg hc₀pos.le (inv_nonneg.mpr (Real.exp_pos _).le))).trans_eq ?_
    ring
  · refine (div_le_self (mul_nonneg hc₀pos.le ha0) (hD j)).trans ?_
    refine (mul_le_mul_of_nonneg_left haC hc₀pos.le).trans_eq ?_
    rw [hc₀']
    have := h𝔪.ne'
    have := hY.ne'
    field_simp

/-- `c_s° = c₀°e^{−s} ≤ 1/4` at a free root with `𝔪 ≥ 4` and `Y ≤ e^s`, so that `ℓ_s ≥ 2`. -/
private theorem df_small {𝔪 E : ℝ} {m : ℂ} (h𝔪 : 4 ≤ 𝔪) (hm : FreeRoot l E (1 / 𝔪) m)
    (hY : 0 < m.im) (s : ℝ) (hYs : m.im ≤ Real.exp s) :
    (1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s) ≤ 1 / 4 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY2 := df_Ysq h𝔪0 hm hY
  have h1 : m.im * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hYs
  have h2 : (1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s) =
      (1 / 𝔪) ^ 2 * m.im ^ 2 * (m.im * Real.exp (-s)) := by ring
  have h3 : (1 / 𝔪) ^ 2 * m.im ^ 2 ≤ (1 / 𝔪) ^ 2 * 𝔪 :=
    mul_le_mul_of_nonneg_left hY2 (sq_nonneg _)
  have h4 : (1 / 𝔪) ^ 2 * 𝔪 = 1 / 𝔪 := by field_simp
  have h5 : 1 / 𝔪 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h𝔪
  rw [h2]
  calc (1 / 𝔪) ^ 2 * m.im ^ 2 * (m.im * Real.exp (-s)) ≤ (1 / 𝔪) ^ 2 * m.im ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ 1 / 4 := by rw [mul_one]; linarith

end Data

/-! ### The free tail -/

section Tail

open scoped Matrix.Norms.L2Operator

/-- §14.4 of Proposition 8 [wa:prop]: the entrywise restriction of `𝒫` to `ρ ≥ U` has norm at
most `C_t(U^{−2} + Δ)` on `L²(c)` for every `U ≥ 1`, at a state with the premises
`displacementFree_Node`; `C_t` depends only on the lower bound `c₀ ≤ Y` and the constants
`c_f, C_f` of the Fourier field. -/
theorem displacementFree_freeTail (c₀ cf Cf : ℝ) (hc₀ : 0 < c₀) (hcf : 0 < cf) (hCf : 0 < Cf) :
    ∃ Ct 𝔪₀ : ℝ, 0 < Ct ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ (E : ℝ) (m : ℂ), FreeRoot l E (1 / 𝔪) m → c₀ ≤ m.im → FrameSymbol l 𝔪 E m cf Cf →
    ∀ (s Δ : ℝ) (d : RespData l), m.im ≤ Real.exp s → 2 ≤ Real.exp s → 0 ≤ Δ → Δ ≤ 1 / 2 →
      displacementFree_Node l 𝔪 E m s Δ d →
    ∀ U : ℝ, 1 ≤ U →
      FieldOpLe 2 d.mass (displacementFree_tail d U) (Ct * (U ^ (-(2 : ℝ)) + Δ)) := by
  refine ⟨140 + 16 * Cf, 4, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ _ E m hm hcY hsym s Δ d hYs hs2 hΔ0 hΔ2 hN U hU
  obtain ⟨hmass, hPnn, hProw, hrev, hh, hfield, hlo, hup⟩ := hN
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hcY
  obtain ⟨hc₀eq, lam, k, hL, hlam, hKk, hk0, hke, hks, hmom⟩ :=
    df_data hcf hCf h𝔪0 hY0 hm hsym s hs2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m := ⟨_, rfl⟩
  rw [← hc] at hc₀eq hL hlam hKk hmom hh hfield hlo hup
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = c * Real.exp (-s) := ⟨_, rfl⟩
  rw [← hcs] at hlam hKk hmom hh hfield
  have hcs0 : 0 < cs := by rw [hcs, hc₀eq]; positivity
  have hcs4 : cs ≤ 1 / 4 := by rw [hcs, hc₀eq]; exact df_small h𝔪 hm hY0 s hYs
  rw [hL] at hlo hup
  have hsqrt : Real.sqrt cs ≤ 1 / 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, hcs4.trans (by norm_num)⟩
  have hsqrt0 : 0 < Real.sqrt cs := Real.sqrt_pos.mpr hcs0
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℝ,
      A = of fun x z => Real.sqrt (d.mass x) * d.P x z / Real.sqrt (d.mass z) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Site l) (Site l) ℝ, B = cs⁻¹ • d.Lap := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb : Matrix (Site l) (Site l) ℝ, Bb = cs⁻¹ • inverse_circ lam := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu : Site l → ℝ, mu = fun x => Real.sqrt (cs / d.mass x) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℝ, M = diagonal mu := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Site l) (Site l) ℝ, K = 1 - Bb := ⟨_, rfl⟩
  have hT : ∀ x z, d.mass x * d.P x z = d.T0 x z := fun x z => by
    by_cases hm0 : d.m = 0
    · simp [RespData.P, RespData.D, RespData.T0, hm0]
    · have := (hmass x).ne'
      have := (hmass z).ne'
      simp only [RespData.P, RespData.D, RespData.T0]
      field_simp
  have hAM : A = 1 - M * B * M := by
    ext x z
    have h1 : ∀ x, mu x * mu x * d.mass x / cs = 1 := fun x => by
      rw [hmu]
      simp only
      rw [Real.mul_self_sqrt (div_nonneg hcs0.le (hmass x).le)]
      have := (hmass x).ne'
      have := hcs0.ne'
      field_simp
    have h2 : mu x * mu z * (d.mass x * d.P x z) / cs = A x z := by
      obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ cs = r ^ 2 :=
        ⟨_, hsqrt0, (Real.sq_sqrt hcs0.le).symm⟩
      obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 < a ∧ d.mass x = a ^ 2 :=
        ⟨_, Real.sqrt_pos.mpr (hmass x), (Real.sq_sqrt (hmass x).le).symm⟩
      obtain ⟨b, hb, hb2⟩ : ∃ b : ℝ, 0 < b ∧ d.mass z = b ^ 2 :=
        ⟨_, Real.sqrt_pos.mpr (hmass z), (Real.sq_sqrt (hmass z).le).symm⟩
      rw [hA, hmu]
      simp only [of_apply]
      rw [hr2, ha2, hb2, ← div_pow, ← div_pow, Real.sqrt_sq (div_nonneg hr.le ha.le),
        Real.sqrt_sq (div_nonneg hr.le hb.le), Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
      field_simp
    have h3 : (M * B * M) x z = mu x * (cs⁻¹ * (diagonal d.mass x z - d.T0 x z)) * mu z := by
      rw [hM, Matrix.mul_diagonal, Matrix.diagonal_mul, hB, Matrix.smul_apply, RespData.Lap,
        Matrix.sub_apply, of_apply, smul_eq_mul]
    rw [Matrix.sub_apply, h3, ← hT]
    by_cases hxz : x = z
    · subst hxz
      rw [diagonal_apply_eq, one_apply_eq]
      have e : mu x * (cs⁻¹ * (d.mass x - d.mass x * d.P x x)) * mu x =
          mu x * mu x * d.mass x / cs - mu x * mu x * (d.mass x * d.P x x) / cs := by ring
      rw [e, h1, h2]
      ring
    · rw [diagonal_apply_ne _ hxz, one_apply_ne hxz]
      have e : mu x * (cs⁻¹ * (0 - d.mass x * d.P x z)) * mu z =
          -(mu x * mu z * (d.mass x * d.P x z) / cs) := by ring
      rw [e, h2]
      ring
  have hLsymm : d.Lapᵀ = d.Lap := by
    have hTs : (of d.T0 : Matrix (Site l) (Site l) ℝ)ᵀ = of d.T0 := by
      ext x z
      simp only [transpose_apply, of_apply, ← hT]
      exact (hrev x z).symm
    rw [RespData.Lap, transpose_sub, diagonal_transpose, hTs]
  have hLbsymm : (inverse_circ lam)ᵀ = inverse_circ lam := df_circ_transpose lam
  have hLbn : ‖inverse_circ lam‖ ≤ 4 / 3 * cs :=
    df_circ_norm lam _ (by positivity) fun j => by
      rw [abs_of_nonneg (hlam j).1]; exact (hlam j).2.1
  have hLbform : ∀ f : Site l → ℝ, f ⬝ᵥ (inverse_circ lam *ᵥ f) ≤ 4 / 3 * cs * ∑ x, f x ^ 2 :=
    fun f => by
      refine (df_bil _ f f).trans ?_
      rw [Real.mul_self_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg (f x))]
      exact mul_le_mul_of_nonneg_right hLbn (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hdiff : ‖d.Lap - inverse_circ lam‖ ≤ Δ * (4 / 3 * cs) := by
    refine df_sym_le _ (by rw [transpose_sub, hLsymm, hLbsymm]) _ (by positivity) fun f => ?_
    have h1 := hlo f
    have h2 := hup f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
    rw [sub_mulVec, dotProduct_sub]
    have h3 := mul_le_mul_of_nonneg_left (hLbform f) hΔ0
    have h4 : |f ⬝ᵥ (d.Lap *ᵥ f) - f ⬝ᵥ (inverse_circ lam *ᵥ f)| ≤
        Δ * (f ⬝ᵥ (inverse_circ lam *ᵥ f)) := abs_le.2 ⟨by linarith, by linarith⟩
    exact h4.trans (h3.trans_eq (by ring))
  have hBbn : ‖Bb‖ ≤ 4 / 3 := by
    rw [hBb, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcs0.le)]
    refine (mul_le_mul_of_nonneg_left hLbn (inv_nonneg.mpr hcs0.le)).trans_eq ?_
    field_simp
  have hBd : ‖B - Bb‖ ≤ 4 / 3 * Δ := by
    rw [hB, hBb, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcs0.le)]
    refine (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hcs0.le)).trans_eq ?_
    field_simp
  have hBn : ‖B‖ ≤ 2 := by
    have h1 := norm_add_le Bb (B - Bb)
    rw [add_sub_cancel] at h1
    linarith
  have hmu_b : ∀ x, 0 ≤ mu x ∧ mu x ≤ 2 ∧ |1 - mu x| ≤ 2 * Δ := fun x => by
    have hr0 : 0 ≤ mu x := by rw [hmu]; exact Real.sqrt_nonneg _
    have hr2 : mu x ^ 2 = cs / d.mass x := by
      rw [hmu]; exact Real.sq_sqrt (div_nonneg hcs0.le (hmass x).le)
    have h1 : 1 ≤ (mu x * (1 + Δ)) ^ 2 := by
      rw [mul_pow, hr2, div_mul_eq_mul_div, le_div_iff₀ (hmass x), one_mul, mul_comm]
      exact (hfield x).2
    have h2 : (mu x * (1 - Δ)) ^ 2 ≤ 1 := by
      rw [mul_pow, hr2, div_mul_eq_mul_div, div_le_one (hmass x), mul_comm]
      exact (hfield x).1
    have h3 : 1 ≤ mu x * (1 + Δ) := by
      have := abs_le_abs_of_nonneg zero_le_one (show (1 : ℝ) ≤ mu x * (1 + Δ) from
        (one_le_sq_iff₀ (mul_nonneg hr0 (by linarith))).1 h1)
      exact (one_le_sq_iff₀ (mul_nonneg hr0 (by linarith))).1 h1
    have h4 : mu x * (1 - Δ) ≤ 1 :=
      (sq_le_one_iff₀ (mul_nonneg hr0 (by linarith))).1 h2
    have h5 : mu x ≤ 2 := by nlinarith
    refine ⟨hr0, h5, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have h1M : ‖1 - M‖ ≤ 2 * Δ := by
    rw [hM, ← diagonal_one, diagonal_sub, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun x => ?_
    exact (hmu_b x).2.2
  have hMn : ‖M‖ ≤ 2 := by
    rw [hM, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun x => ?_
    rw [Real.norm_of_nonneg (hmu_b x).1]
    exact (hmu_b x).2.1
  have hAK : ‖A - K‖ ≤ 14 * Δ := by
    have e : A - K = (Bb - B) + (1 - M) * B + M * B * (1 - M) := by
      rw [hAM, hK]
      noncomm_ring
    rw [e]
    have e1 : ‖Bb - B‖ ≤ 4 / 3 * Δ := by rw [norm_sub_rev]; exact hBd
    have e2 : ‖(1 - M) * B‖ ≤ 2 * Δ * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul h1M hBn (norm_nonneg _) (by linarith))
    have e3 : ‖M * B * (1 - M)‖ ≤ 2 * 2 * (2 * Δ) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hMn hBn (norm_nonneg _) (by norm_num))) h1M (norm_nonneg _) (by norm_num))
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (Bb - B) ((1 - M) * B)
    linarith
  have hKxz : ∀ x z, K x z = k (x - z) := fun x z => by rw [hK, hBb]; exact hKk x z
  have hKnn : ∀ x z, 0 ≤ K x z := fun x z => by rw [hKxz]; exact hk0 _
  have hKsym : ∀ x z, K x z = K z x := fun x z => by
    rw [hKxz, hKxz, ← hke, neg_sub]
  refine df_field _ _ hmass _ (mul_nonneg (by positivity)
    (add_nonneg (Real.rpow_nonneg (by linarith) _) hΔ0)) ?_
  have hAU : (of fun x z => Real.sqrt (d.mass x) * displacementFree_tail d U x z /
      Real.sqrt (d.mass z) : Matrix (Site l) (Site l) ℝ) =
      of fun x z => if U ≤ d.rho x z then A x z else 0 := by
    ext x z
    simp only [of_apply, displacementFree_tail, hA]
    split_ifs <;> simp
  rw [hAU]
  have hU0 : 0 ≤ U := by linarith
  have hAnn : ∀ x z, 0 ≤ A x z := fun x z => by
    rw [hA]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hPnn x z)) (Real.sqrt_nonneg _)
  have hrho : ∀ x z, U ≤ d.rho x z ↔ U / Real.sqrt cs ≤ (torusDist x z : ℝ) := fun x z => by
    rw [RespData.rho, hh, div_le_iff₀ hsqrt0]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = U / Real.sqrt cs := ⟨_, rfl⟩
  have hU2 : (0 : ℝ) ≤ U ^ (-(2 : ℝ)) := Real.rpow_nonneg hU0 _
  have htail0 : 0 ≤ (140 + 16 * Cf) * (U ^ (-(2 : ℝ)) + Δ) :=
    mul_nonneg (by positivity) (add_nonneg hU2 hΔ0)
  rcases lt_or_ge ((l : ℝ) / 2) r with hfar | hnear
  · have h0 : (of fun x z => if U ≤ d.rho x z then A x z else 0 :
        Matrix (Site l) (Site l) ℝ) = 0 := by
      ext x z
      rw [of_apply, Matrix.zero_apply, ite_eq_right]
      rw [hrho, ← hr, not_le]
      have h1 : torusDist x z ≤ l / 2 := max_le (df_cd_le_half _ _) (df_cd_le_half _ _)
      have h2 : (torusDist x z : ℝ) ≤ (l : ℝ) / 2 := by
        exact le_trans (Nat.cast_le.mpr h1) Nat.cast_div_le
      exact h2.trans_lt hfar
    rw [h0, norm_zero]
    exact htail0
  have hr2 : 2 ≤ r := by
    rw [hr, le_div_iff₀ hsqrt0]
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌊r / 2⌋₊ := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    rw [ha]; exact Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have haf : (a : ℝ) ≤ r / 2 := by rw [ha]; exact Nat.floor_le (by linarith)
  have hag : r / 2 < a + 1 := by rw [ha]; exact Nat.lt_floor_add_one _
  have ha1R : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hra : r ≤ 4 * a := by linarith
  have h4a : 4 * a ≤ l := by
    have : (4 : ℝ) * a ≤ l := by linarith
    exact_mod_cast this
  obtain ⟨χ, hχ0, hχ1, hχs, hχfar, hχnear, hχn⟩ := df_chi (l := l) a ha1 h4a
  have h1 : ‖(of fun x z => if U ≤ d.rho x z then A x z else 0 : Matrix (Site l) (Site l) ℝ)‖ ≤
      ‖(of fun x z => A x z * (1 - χ x z) : Matrix (Site l) (Site l) ℝ)‖ := by
    refine df_mono _ _ (fun x z => ?_) (fun x z => ?_)
    · rw [of_apply]
      split_ifs
      exacts [hAnn x z, le_rfl]
    · rw [of_apply, of_apply]
      split_ifs with h
      · have h2 : 2 * a ≤ torusDist x z := by
          have h3 : (r : ℝ) ≤ torusDist x z := by rw [hr]; exact (hrho x z).1 h
          have : (2 : ℝ) * a ≤ torusDist x z := by linarith
          exact_mod_cast this
        rw [hχfar x z h2, sub_zero, mul_one]
      · exact mul_nonneg (hAnn x z) (sub_nonneg.mpr (hχ1 x z))
  have h2 : ‖(of fun x z => (A - K) x z * (1 - χ x z) : Matrix (Site l) (Site l) ℝ)‖ ≤
      140 * Δ := by
    have e : (of fun x z => (A - K) x z * (1 - χ x z) : Matrix (Site l) (Site l) ℝ) =
        (A - K) - of fun x z => (A - K) x z * χ x z := by
      ext x z
      simp only [of_apply, Matrix.sub_apply]
      ring
    rw [e]
    have := hχn (A - K)
    have := norm_sub_le (A - K) (of fun x z => (A - K) x z * χ x z)
    linarith
  have h3 : ‖(of fun x z => K x z * (1 - χ x z) : Matrix (Site l) (Site l) ℝ)‖ ≤
      16 * Cf * U ^ (-(2 : ℝ)) := by
    refine df_schur _ _ (mul_nonneg (by positivity) hU2) (fun x z => ?_) (fun x z => ?_)
      (fun x => ?_)
    · exact mul_nonneg (hKnn x z) (sub_nonneg.mpr (hχ1 x z))
    · rw [of_apply, of_apply, hKsym, hχs]
    · have haR : (0 : ℝ) < a := by linarith
      have hpt : ∀ z, K x z * (1 - χ x z) ≤ k (x - z) *
          ((cyclicDist (x - z).1 0 : ℝ) ^ 2 + (cyclicDist (x - z).2 0 : ℝ) ^ 2) /
            (a : ℝ) ^ 2 := fun z => by
        rw [hKxz, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hk0 _)
        by_cases hc : cyclicDist x.1 z.1 ≤ a ∧ cyclicDist x.2 z.2 ≤ a
        · rw [hχnear x z hc.1 hc.2, sub_self]
          positivity
        refine (sub_le_self 1 (hχ0 x z)).trans ?_
        rw [one_le_div (pow_pos haR 2), Prod.fst_sub, Prod.snd_sub, ← df_cd_sub, ← df_cd_sub]
        have key : ∀ n : ℕ, ¬n ≤ a → (a : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := fun n hn =>
          pow_le_pow_left₀ haR.le (Nat.cast_le.mpr (by omega)) 2
        rcases not_and_or.mp hc with h | h
        · exact (key _ h).trans (le_add_of_nonneg_right (sq_nonneg _))
        · exact (key _ h).trans (le_add_of_nonneg_left (sq_nonneg _))
      have hsum : ∑ z, k (x - z) *
          ((cyclicDist (x - z).1 0 : ℝ) ^ 2 + (cyclicDist (x - z).2 0 : ℝ) ^ 2) =
          ∑ u, k u * ((cyclicDist u.1 0 : ℝ) ^ 2 + (cyclicDist u.2 0 : ℝ) ^ 2) :=
        Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z => rfl
      have h5 : ∑ z, K x z * (1 - χ x z) ≤ Cf / cs / (a : ℝ) ^ 2 := by
        refine (Finset.sum_le_sum fun z _ => hpt z).trans ?_
        rw [← Finset.sum_div, hsum]
        exact div_le_div_of_nonneg_right hmom (sq_nonneg _)
      refine h5.trans ?_
      have h6 : U ≤ 4 * a * Real.sqrt cs := by
        have := hra
        rw [hr, div_le_iff₀ hsqrt0] at this
        linarith
      have h7 : U ^ 2 ≤ 16 * (a : ℝ) ^ 2 * cs := by
        have := pow_le_pow_left₀ hU0 h6 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hcs0.le] at this
        linarith
      have hUp : 0 < U := by linarith
      rw [Real.rpow_neg hU0, Real.rpow_two, div_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (mul_pos hcs0 (pow_pos haR 2)) (pow_pos hUp 2)]
      have := mul_le_mul_of_nonneg_left h7 hCf.le
      linarith
  have h4 : (of fun x z => A x z * (1 - χ x z) : Matrix (Site l) (Site l) ℝ) =
      (of fun x z => (A - K) x z * (1 - χ x z)) + of fun x z => K x z * (1 - χ x z) := by
    ext x z
    simp only [of_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  refine h1.trans ?_
  rw [h4]
  refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
  have h5 : 0 ≤ Cf * Δ := mul_nonneg hCf.le hΔ0
  nlinarith

end Tail

/-! ### The energy of the cutoffs of squares -/

section Energy

open Anderson2D.Fourier

/-- The chord `|e^{2πia/l} − 1|` is at least `4 dist(a, 0)/l`. -/
private theorem df_chord (a : ZMod l) :
    4 * (cyclicDist a 0 : ℝ) / l ≤ ‖ZMod.stdAddChar a - 1‖ := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  rw [df_cd_val]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = a.valMinAbs := ⟨_, rfl⟩
  have ha : a = ((n : ℤ) : ZMod l) := by rw [hn]; exact (ZMod.coe_valMinAbs a).symm
  have h2 : 2 * n.natAbs ≤ l := by
    have := ZMod.natAbs_valMinAbs_le a
    rw [hn]
    omega
  have e : ZMod.stdAddChar a = Complex.exp (Complex.I * ((2 * Real.pi * n / l : ℝ) : ℂ)) := by
    rw [ha, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [← hn, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have e2 : 2 * Real.pi * n / l / 2 = Real.pi * n / l := by ring
  rw [e2, abs_mul, abs_two]
  have h3 : 2 / Real.pi * (Real.pi * n.natAbs / l) ≤ Real.sin (Real.pi * n.natAbs / l) := by
    refine Real.mul_le_sin (by positivity) ?_
    rw [div_le_div_iff₀ hl two_pos]
    have : (2 : ℝ) * n.natAbs ≤ l := by exact_mod_cast h2
    nlinarith [Real.pi_pos]
  have h4 : (n.natAbs : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h5 : |Real.sin (Real.pi * n / l)| = |Real.sin (Real.pi * n.natAbs / l)| := by
    rw [h4]
    rcases abs_choice (n : ℝ) with h | h
    · rw [h]
    · rw [h, mul_neg, neg_div, Real.sin_neg, abs_neg]
  rw [h5]
  have h6 : 2 / Real.pi * (Real.pi * n.natAbs / l) = 2 * n.natAbs / l := by
    have := Real.pi_ne_zero
    field_simp
  rw [h6] at h3
  have h7 := h3.trans (le_abs_self _)
  have h8 : 4 * (n.natAbs : ℝ) / l = 2 * (2 * n.natAbs / l) := by ring
  rw [h8]
  linarith

/-- `|ξ|² ≤ (π²/4)(|e^{iξ₁} − 1|² + |e^{iξ₂} − 1|²)` on the grid frequencies. -/
private theorem df_freq (j : Site l) :
    freqNorm l j ^ 2 ≤ Real.pi ^ 2 / 4 *
      (‖phase l j (1, 0) - 1‖ ^ 2 + ‖phase l j (0, 1) - 1‖ ^ 2) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have h1 : phase l j (1, 0) = ZMod.stdAddChar j.1 := by simp [phase]
  have h2 : phase l j (0, 1) = ZMod.stdAddChar j.2 := by simp [phase]
  rw [h1, h2]
  have key : ∀ a : ZMod l, (cyclicDist a 0 : ℝ) ^ 2 ≤
      (l : ℝ) ^ 2 / 16 * ‖ZMod.stdAddChar a - 1‖ ^ 2 := fun a => by
    have h := df_chord a
    have h3 := pow_le_pow_left₀ (by positivity) h 2
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity)] at h3
    linarith
  have h3 := add_le_add (key j.1) (key j.2)
  unfold freqNorm
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (2 * Real.pi / (l : ℝ)))
  refine h4.trans_eq ?_
  have := hl.ne'
  field_simp
  ring

/-- `Σ_ξ |e^{iξ·e} − 1|²|f̂_ξ|² = l² Σ_x (f(x − e) − f(x))²`. -/
private theorem df_shift (φ : Site l → ℝ) (e : Site l) :
    ∑ j, ‖phase l j e - 1‖ ^ 2 * ‖∑ x, (φ x : ℂ) * phase l j x‖ ^ 2 =
      (l : ℝ) ^ 2 * ∑ x, (φ (x - e) - φ x) ^ 2 := by
  rw [← df_parseval (fun x => φ (x - e) - φ x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_pow, ← norm_mul]
  congr 2
  have h1 : ∑ x, (φ (x - e) : ℂ) * phase l j x = phase l j e * ∑ x, (φ x : ℂ) * phase l j x := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight e) _ _ fun y => ?_).symm
    rw [Equiv.coe_addRight, add_sub_cancel_right, df_phase_add]
    ring
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h1]
  ring

/-- A symbol at most `C|ξ|²` gives a form at most `C(π²/4)` times the sum of the squared
nearest-neighbour differences. -/
private theorem df_dirichlet (σ φ : Site l → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j, σ j ≤ C * freqNorm l j ^ 2) :
    φ ⬝ᵥ (inverse_circ σ *ᵥ φ) ≤ C * (Real.pi ^ 2 / 4) *
      ((∑ x, (φ (x - (1, 0)) - φ x) ^ 2) + ∑ x, (φ (x - (0, 1)) - φ x) ^ 2) := by
  have hN : (0 : ℝ) < (l : ℝ) ^ 2 := df_l2
  rw [df_quad]
  have h1 : ∑ j, σ j * ‖∑ x, (φ x : ℂ) * phase l j x‖ ^ 2 ≤
      C * (Real.pi ^ 2 / 4) * ∑ j, (‖phase l j (1, 0) - 1‖ ^ 2 *
          ‖∑ x, (φ x : ℂ) * phase l j x‖ ^ 2 +
        ‖phase l j (0, 1) - 1‖ ^ 2 * ‖∑ x, (φ x : ℂ) * phase l j x‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := (h j).trans (mul_le_mul_of_nonneg_left (df_freq j) hC)
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
    ring
  rw [Finset.sum_add_distrib, df_shift, df_shift, ← mul_add] at h1
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN.le)).trans_eq ?_
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

/-- The sum of the squared differences of the cutoff of side `b` in units `a` with `ab ≥ 2` in a
unit direction is at most `25`. -/
private theorem df_grad (ar b : ℝ) (har : 0 < ar) (hb : 0 < b) (hab : 2 ≤ ar * b) (o e : Site l)
    (he1 : cyclicDist e.1 0 ≤ 1) (he2 : cyclicDist e.2 0 ≤ 1) :
    ∑ x, (cutoff ar b o (x - e) - cutoff ar b o x) ^ 2 ≤ 25 := by
  have hab0 : 0 < ar * b := by linarith
  have hlip : ∀ s t : ℝ, |min 1 (max 0 s) - min 1 (max 0 t)| ≤ |s - t| := fun s t => by
    have h1 := le_abs_self (s - t)
    have h2 := neg_le_abs (s - t)
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      (simp only [min_def, max_def]; split_ifs <;> linarith)
  have hd1 : ∀ u v w : ZMod l, cyclicDist w 0 ≤ 1 →
      cyclicDist (u - w) v ≤ cyclicDist u v + 1 ∧ cyclicDist u v ≤ cyclicDist (u - w) v + 1 := by
    intro u v w hw
    have h1 := df_cd_add (u - v) (-w)
    have h2 := df_cd_add (u - w - v) w
    rw [df_cd_neg] at h1
    rw [show u - v + -w = u - w - v by abel] at h1
    rw [show u - w - v + w = u - v by abel] at h2
    rw [df_cd_sub (u - w) v, df_cd_sub u v]
    omega
  have hdist : ∀ x : Site l, torusDist (x - e) o ≤ torusDist x o + 1 ∧
      torusDist x o ≤ torusDist (x - e) o + 1 := fun x => by
    have h1 := hd1 x.1 o.1 e.1 he1
    have h2 := hd1 x.2 o.2 e.2 he2
    simp only [torusDist, Prod.fst_sub, Prod.snd_sub]
    omega
  have hzero : ∀ y : Site l, 3 * ar * b / 2 ≤ (torusDist y o : ℝ) → cutoff ar b o y = 0 := by
    intro y hy
    have h1 : (3 * b / 2 - (torusDist y o : ℝ) / ar) / b ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hb.le
      rw [sub_nonpos, le_div_iff₀ har]
      linarith
    unfold cutoff
    rw [max_eq_left h1, min_eq_right zero_le_one]
  have hpt : ∀ x : Site l, (cutoff ar b o (x - e) - cutoff ar b o x) ^ 2 ≤
      (if (torusDist x o : ℝ) ≤ 3 * ar * b / 2 + 1 then 1 else 0) / (ar * b) ^ 2 := by
    intro x
    obtain ⟨h1, h2⟩ := hdist x
    have h1' : (torusDist (x - e) o : ℝ) ≤ torusDist x o + 1 := by exact_mod_cast h1
    have h2' : (torusDist x o : ℝ) ≤ torusDist (x - e) o + 1 := by exact_mod_cast h2
    by_cases hR : (torusDist x o : ℝ) ≤ 3 * ar * b / 2 + 1
    · rw [ite_eq_left hR]
      have h3 : |cutoff ar b o (x - e) - cutoff ar b o x| ≤ 1 / (ar * b) := by
        unfold cutoff
        refine (hlip _ _).trans ?_
        have e1 : (3 * b / 2 - (torusDist (x - e) o : ℝ) / ar) / b -
            (3 * b / 2 - (torusDist x o : ℝ) / ar) / b =
            ((torusDist x o : ℝ) - torusDist (x - e) o) / (ar * b) := by
          have := har.ne'
          have := hb.ne'
          field_simp
          ring
        rw [e1, abs_div, abs_of_pos hab0]
        refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hab0.le
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rwa [sq_abs, div_pow, one_pow] at h4
    · rw [ite_eq_right hR, zero_div, hzero _ (by linarith), hzero _ (by linarith)]
      norm_num
  have hR0 : (0 : ℝ) ≤ 3 * ar * b / 2 + 1 := by linarith
  have hcount : ∑ x : Site l, (if (torusDist x o : ℝ) ≤ 3 * ar * b / 2 + 1 then (1 : ℝ) else 0) ≤
      (2 * (3 * ar * b / 2 + 1 + 1)) ^ 2 := by
    have h1 : ∀ x : Site l,
        (if (torusDist x o : ℝ) ≤ 3 * ar * b / 2 + 1 then (1 : ℝ) else 0) =
        (if (cyclicDist (x - o).1 0 : ℝ) ≤ 3 * ar * b / 2 + 1 then (1 : ℝ) else 0) *
          (if (cyclicDist (x - o).2 0 : ℝ) ≤ 3 * ar * b / 2 + 1 then (1 : ℝ) else 0) := by
      intro x
      have h2 : (torusDist x o : ℝ) =
          max (cyclicDist (x - o).1 0 : ℝ) (cyclicDist (x - o).2 0 : ℝ) := by
        rw [torusDist, Nat.cast_max, Prod.fst_sub, Prod.snd_sub, ← df_cd_sub, ← df_cd_sub]
      rw [h2]
      simp only [max_le_iff, ite_zero_mul_ite_zero, mul_one]
    have h3 : ∑ x : Site l,
        (if (cyclicDist (x - o).1 0 : ℝ) ≤ 3 * ar * b / 2 + 1 then (1 : ℝ) else 0) *
          (if (cyclicDist (x - o).2 0 : ℝ) ≤ 3 * ar * b / 2 + 1 then (1 : ℝ) else 0) =
        (∑ j : ZMod l,
          (if (cyclicDist j 0 : ℝ) ≤ 3 * ar * b / 2 + 1 then (1 : ℝ) else 0)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.subRight o) _ _ fun x => rfl
    rw [Finset.sum_congr rfl fun x _ => h1 x, h3]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
      (df_count_cd _ hR0) 2
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.sum_div, div_le_iff₀ (pow_pos hab0 2)]
  refine hcount.trans ?_
  have h4 : 2 * (3 * ar * b / 2 + 1 + 1) ≤ 5 * (ar * b) := by linarith
  refine (pow_le_pow_left₀ (by linarith) h4 2).trans_eq ?_
  ring

/-- §14.4 of Proposition 8 [wa:prop]: the cutoffs `Warm.cutoff` of squares of side `b ≥ 1` in
units `a ≥ ℓ_s = h^{−1/2}` have energy at most `K_e`, at a state with the premises
`displacementFree_Node`. -/
theorem displacementFree_cutoffEnergy (c₀ cf Cf : ℝ) (hc₀ : 0 < c₀) (hcf : 0 < cf)
    (hCf : 0 < Cf) :
    ∃ Ke 𝔪₀ : ℝ, 0 < Ke ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ (E : ℝ) (m : ℂ), FreeRoot l E (1 / 𝔪) m → c₀ ≤ m.im → FrameSymbol l 𝔪 E m cf Cf →
    ∀ (s Δ : ℝ) (d : RespData l), m.im ≤ Real.exp s → 2 ≤ Real.exp s → 0 ≤ Δ → Δ ≤ 1 / 2 →
      displacementFree_Node l 𝔪 E m s Δ d →
    ∀ ar : ℝ, 1 / Real.sqrt d.h ≤ ar → ∀ (o : Site l) (b : ℝ), 1 ≤ b →
      pEnergy d (cutoff ar b o) ≤ Ke := by
  refine ⟨27 * Real.pi ^ 2 * Cf, 4, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ _ E m hm hcY hsym s Δ d hYs hs2 hΔ0 hΔ2 hN ar har o b hb
  obtain ⟨hmass, hPnn, hProw, hrev, hh, hfield, hlo, hup⟩ := hN
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hcY
  obtain ⟨hc₀eq, lam, k, hL, hlam, -, -, -, -, -⟩ := df_data hcf hCf h𝔪0 hY0 hm hsym s hs2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m := ⟨_, rfl⟩
  rw [← hc] at hc₀eq hL hlam hh hup
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = c * Real.exp (-s) := ⟨_, rfl⟩
  rw [← hcs] at hlam hh
  have hcs0 : 0 < cs := by rw [hcs, hc₀eq]; positivity
  have hcs4 : cs ≤ 1 / 4 := by rw [hcs, hc₀eq]; exact df_small h𝔪 hm hY0 s hYs
  rw [hL] at hup
  have hsqrt : Real.sqrt cs ≤ 1 / 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, hcs4.trans (by norm_num)⟩
  have hsqrt0 : 0 < Real.sqrt cs := Real.sqrt_pos.mpr hcs0
  have har2 : 2 ≤ ar := by
    refine le_trans ?_ har
    rw [hh, le_div_iff₀ hsqrt0]
    linarith
  have har0 : 0 < ar := by linarith
  have hab : 2 ≤ ar * b := har2.trans (le_mul_of_one_le_right har0.le hb)
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℝ, φ = cutoff ar b o := ⟨_, rfl⟩
  rw [← hφ]
  have hT : ∀ x z, d.mass x * d.P x z = d.T0 x z := fun x z => by
    by_cases hm0 : d.m = 0
    · simp [RespData.P, RespData.D, RespData.T0, hm0]
    · have := (hmass x).ne'
      have := (hmass z).ne'
      simp only [RespData.P, RespData.D, RespData.T0]
      field_simp
  have hE : pEnergy d φ = φ ⬝ᵥ (d.Lap *ᵥ φ) := by
    have h1 : φ ⬝ᵥ (d.Lap *ᵥ φ) =
        (∑ x, d.mass x * φ x ^ 2) - ∑ x, ∑ z, d.mass x * d.P x z * (φ x * φ z) := by
      simp only [dotProduct, mulVec, RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply,
        sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, mul_sub, Finset.mul_sum, ← hT]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by ring
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    have h2 : ∑ x, ∑ z, d.mass x * d.P x z * φ x ^ 2 = ∑ x, d.mass x * φ x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hProw, mul_one]
    have h3 : ∑ x, ∑ z, d.mass x * d.P x z * φ z ^ 2 = ∑ x, d.mass x * φ x ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h4 : ∀ x, d.mass x * d.P x z = d.mass z * d.P z x := fun x => hrev x z
      simp only [h4]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hProw, mul_one]
    have h5 : ∑ x, ∑ z, d.mass x * d.P x z * (φ x - φ z) ^ 2 =
        (∑ x, ∑ z, d.mass x * d.P x z * φ x ^ 2) +
          (∑ x, ∑ z, d.mass x * d.P x z * φ z ^ 2) -
          2 * ∑ x, ∑ z, d.mass x * d.P x z * (φ x * φ z) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    rw [pEnergy, h5, h2, h3, h1]
    ring
  have hPSD : 0 ≤ φ ⬝ᵥ (inverse_circ lam *ᵥ φ) := by
    rw [df_quad]
    exact mul_nonneg (inv_nonneg.mpr df_l2.le)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hlam j).1 (sq_nonneg _))
  have hdir := df_dirichlet lam φ Cf hCf.le fun j => (hlam j).2.2
  have h1 : cyclicDist ((1, 0) : Site l).1 0 ≤ 1 := df_cd_one
  have h1' : cyclicDist ((1, 0) : Site l).2 0 ≤ 1 := by simp [cyclicDist]
  have h2 : cyclicDist ((0, 1) : Site l).1 0 ≤ 1 := by simp [cyclicDist]
  have h2' : cyclicDist ((0, 1) : Site l).2 0 ≤ 1 := df_cd_one
  have hg1 := df_grad ar b har0 (by linarith) hab o (1, 0) h1 h1'
  have hg2 := df_grad ar b har0 (by linarith) hab o (0, 1) h2 h2'
  rw [← hφ] at hg1 hg2
  have h3 := hup φ
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h3
  have h4 : φ ⬝ᵥ (inverse_circ lam *ᵥ φ) ≤ Cf * (Real.pi ^ 2 / 4) * 50 :=
    hdir.trans (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hCf.le (by positivity)))
  have h5 : (1 + Δ) * (φ ⬝ᵥ (inverse_circ lam *ᵥ φ)) ≤
      3 / 2 * (Cf * (Real.pi ^ 2 / 4) * 50) :=
    mul_le_mul (by linarith) h4 hPSD (by norm_num)
  rw [hE]
  have h6 : 0 ≤ Cf * Real.pi ^ 2 := mul_nonneg hCf.le (sq_nonneg _)
  linarith

end Energy

end Anderson2D.Stage
