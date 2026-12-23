module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.RowClean
public import Anderson2D.Stage.Window
public import Anderson2D.Free.Central
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.Smooth

/-!
# Consequences of the Fourier field of a frame

The two-sided form (20.4) [tw:form] and the bound (13.15) [cl:inj] over the frame record.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- (20.4) [tw:form] at time `s`: `â₀/(e^{−s} + (1 − e^{−s})â₀) ≍ min(1, ℓ_s²|ξ|²)` with
`â₀ = 1 − Re P̂₀`, `ℓ_s² = e^s/(Yη²)`, `η = Im z`, constants `c_f, C_f`. -/
def FormSymbol (l : ℕ) [NeZero l] (𝔪 E : ℝ) (m : ℂ) (cf Cf s : ℝ) : Prop :=
  ∀ ξ : Site l,
    let z := Anderson2D.PathWarm.freeZ 𝔪 E m
    let a₀ := 1 - (freePhat l (1 / 𝔪) z ξ).re
    let r := a₀ / (Real.exp (-s) + (1 - Real.exp (-s)) * a₀)
    let u := min 1 (Real.exp s / (m.im * z.im ^ 2) * freqNorm l ξ ^ 2)
    cf * u ≤ r ∧ r ≤ Cf * u

/-! ### The two-sided form -/

/-- The scalar bounds of (20.4) [tw:form]: if `c_f min(1, v²)/Y ≤ a ≤ C_f v²/Y`, `0 < Y ≤ e^s`
and `2 ≤ e^s`, then `a/(e^{−s} + (1 − e^{−s})a)` lies between `(min(1, c_f)/2) min(1, e^sv²/Y)`
and `max(C_f, 2) min(1, e^sv²/Y)`. -/
private theorem fs_form (cf Cf Y s a v : ℝ) (hcf : 0 < cf) (hY : 0 < Y) (hYs : Y ≤ Real.exp s)
    (hs2 : 2 ≤ Real.exp s) (hlow : cf * min 1 (v ^ 2) / Y ≤ a) (hup : a ≤ Cf * v ^ 2 / Y) :
    min 1 cf / 2 * min 1 (Real.exp s * v ^ 2 / Y) ≤
        a / (Real.exp (-s) + (1 - Real.exp (-s)) * a) ∧
      a / (Real.exp (-s) + (1 - Real.exp (-s)) * a) ≤
        max Cf 2 * min 1 (Real.exp s * v ^ 2 / Y) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp s * v ^ 2 / Y := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp s * a := ⟨_, rfl⟩
  rw [← hx]
  have ha : 0 ≤ a :=
    le_trans (div_nonneg (mul_nonneg hcf.le (le_min zero_le_one (sq_nonneg _))) hY.le) hlow
  have he : 0 < Real.exp s := Real.exp_pos _
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hD : 1 ≤ 1 + (Real.exp s - 1) * a := by
    have := mul_nonneg (show 0 ≤ Real.exp s - 1 by linarith) ha
    linarith
  have hr : a / (Real.exp (-s) + (1 - Real.exp (-s)) * a) = t / (1 + (Real.exp s - 1) * a) := by
    have e : Real.exp (-s) + (1 - Real.exp (-s)) * a =
        (1 + (Real.exp s - 1) * a) / Real.exp s := by
      rw [Real.exp_neg]; field_simp
    rw [e, div_div_eq_mul_div, ht, mul_comm]
  rw [hr]
  have hmin : min 1 cf * min 1 x ≤ min 1 t := by
    have hmx : 0 ≤ min 1 x := le_min zero_le_one hx0
    refine le_min ((mul_le_of_le_one_left hmx (min_le_left 1 cf)).trans (min_le_left 1 x)) ?_
    have hea : Real.exp s * (cf * min 1 (v ^ 2) / Y) ≤ t := by
      rw [ht]; exact mul_le_mul_of_nonneg_left hlow he.le
    rcases le_total (v ^ 2) 1 with hv | hv
    · rw [min_eq_right hv] at hea
      have h1 : cf * x ≤ t := by
        refine le_trans (le_of_eq ?_) hea
        rw [hx]; ring
      exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) hmx hcf.le).trans h1
    · rw [min_eq_left hv, mul_one] at hea
      have h1 : cf ≤ t := by
        refine le_trans ?_ hea
        rw [← mul_div_assoc, le_div_iff₀ hY, mul_comm (Real.exp s)]
        exact mul_le_mul_of_nonneg_left hYs hcf.le
      exact ((mul_le_mul (min_le_right _ _) (min_le_left _ _) hmx hcf.le).trans_eq
        (mul_one cf)).trans h1
  have hfrac : min 1 t / 2 ≤ t / (1 + (Real.exp s - 1) * a) := by
    have hle : 1 + (Real.exp s - 1) * a ≤ 1 + t := by rw [ht]; nlinarith
    refine le_trans ?_ (div_le_div_of_nonneg_left ht0 (by linarith) hle)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    rcases le_total t 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; linarith
  have hupt : t ≤ Cf * x := by
    rw [ht, hx]
    refine (mul_le_mul_of_nonneg_left hup he.le).trans_eq ?_
    ring
  constructor
  · calc min 1 cf / 2 * min 1 x = min 1 cf * min 1 x / 2 := by ring
      _ ≤ min 1 t / 2 := by gcongr
      _ ≤ _ := hfrac
  · rcases le_total x 1 with h | h
    · rw [min_eq_right h]
      calc t / (1 + (Real.exp s - 1) * a) ≤ t := div_le_self ht0 hD
        _ ≤ Cf * x := hupt
        _ ≤ max Cf 2 * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
    · rw [min_eq_left h, mul_one]
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ (by linarith), ht]
      nlinarith [mul_nonneg (show 0 ≤ Real.exp s - 2 by linarith) ha]

/-- `FormSymbol` is a consequence of the Fourier field R3 once `e^s ≥ max(2, Y)`, with
`c_f′ = min(1, c_f)/2` and `C_f′ = max(C_f, 2)`. -/
theorem formSymbol_of_frameSymbol (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (cf Cf s : ℝ)
    (hcf : 0 < cf) (hCf : 0 < Cf) (hY : 0 < m.im) (hs : m.im ≤ Real.exp s)
    (hs2 : 2 ≤ Real.exp s) (h : FrameSymbol L 𝔪 E m cf Cf) :
    FormSymbol L 𝔪 E m (min 1 cf / 2) (max Cf 2) s := by
  intro ξ z a₀ r u
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = freqNorm L ξ / z.im := ⟨_, rfl⟩
  have hlow : cf * min 1 (v ^ 2) / m.im ≤ a₀ := by rw [hv]; exact (h.1 ξ).2.2.1
  have hup : a₀ ≤ Cf * v ^ 2 / m.im := by rw [hv]; exact (h.1 ξ).2.2.2.1
  have hu : u = min 1 (Real.exp s * v ^ 2 / m.im) := by
    change min 1 (Real.exp s / (m.im * z.im ^ 2) * freqNorm L ξ ^ 2) = _
    rw [hv]; congr 1; ring
  rw [hu]
  exact fs_form cf Cf m.im s a₀ v hcf hY hs hs2 hlow hup

/-! ### Circulant matrices, the free data and the reference flow -/

section Circulant

open Anderson2D.Fourier

private theorem fs_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem fs_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem fs_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem fs_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem fs_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem fs_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem fs_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem fs_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters in the form used below. -/
private theorem fs_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [fs_phase_negk, fs_phase_neg]
      _ = phase l x (k + -k') := by
          rw [fs_phase_comm k, fs_phase_comm (-k'), fs_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, fs_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem fs_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, fs_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem fs_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, fs_phase_add, fs_phase_neg]

private theorem fs_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    fs_phase_neg]

private theorem fs_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← fs_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, fs_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem fs_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [fs_ker_real σ hσ, fs_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem fs_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem fs_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, fs_circ_map σ hσ, fs_circ_map τ hτ, fs_circ_map _ (fs_even_mul hσ hτ)]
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
          rw [fs_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem fs_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => fs_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem fs_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem fs_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), fs_card,
    fs_Nc]
  simp only [↓reduceIte, fs_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem fs_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem fs_circ_smul (c : ℝ) (σ : Site l → ℝ) :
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

private theorem fs_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := fs_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem fs_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [fs_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (fs_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem fs_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, fs_constProj, ← hδ, ← fs_circ_add, fs_circ_inv _ hse hs, ← fs_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem fs_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, fs_constProj, ← fs_circ_one, ← fs_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem fs_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem fs_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, fs_ker_sub, Finset.sum_mul]
    rw [fs_sum3]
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

private theorem fs_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [fs_phase_negk, dispersion_neg]

private theorem fs_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← fs_F_neg z (a - b)]
  simp [freeKernel]

private theorem fs_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← fs_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [fs_F_neg]

private theorem fs_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := fs_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, fs_phase_negk, fs_phase_neg]
  rw [h2, Complex.conj_re]

private theorem fs_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← fs_phase_add, fs_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), fs_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem fs_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, fs_Phat_real, fs_Phat_inv, Complex.ofReal_re]
  rw [fs_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem fs_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  rw [hsplit, fs_circ_smul, fs_circ_sub, fs_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, fs_circ_Phat, RespData.Lap, Matrix.sub_apply,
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
private theorem fs_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, fs_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), fs_offConst, ← fs_circ_smul,
      ← fs_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, fs_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem fs_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem fs_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases fs_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem fs_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases fs_cd_eq j with e | e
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
private theorem fs_count (w : ℝ) :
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
      exact hk (Prod.ext (fs_cd_zero _ h.1) (fs_cd_zero _ h.2))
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
  have h1 := fs_count_cd (l := l) R (by linarith)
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
private theorem fs_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := fs_quad (fun _ => (1 : ℝ)) f
  rw [fs_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (fs_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem fs_hat_le (f : Site l → ℝ) (k : Site l) :
    ‖∑ x, (f x : ℂ) * phase l k x‖ ≤ ∑ x, |f x| := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, fs_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem fs_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (fs_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (fs_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem fs_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [fs_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, fs_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]


/-! ### The free symbol under the Fourier field -/

/-- The lower bound `cY⁻¹min(1, v²) ≤ a₀` of the Fourier field R3, `v = |ξ|/η`, `η = Y/𝔪`, at any
constant `c ≤ c_f`. -/
private theorem fs_low {cf Cf 𝔪 E c : ℝ} {m : ℂ} (h : FrameSymbol l 𝔪 E m cf Cf) (hY : 0 < m.im)
    (hc : c ≤ cf) (k : Site l) :
    c * min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  have h1 : cf * min 1 ((freqNorm l k / (Anderson2D.PathWarm.freeZ 𝔪 E m).im) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) k).re := (h.1 k).2.2.1
  rw [Anderson2D.PathWarm.Defs_freeZ_im] at h1
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (le_min zero_le_one (sq_nonneg _))) hY.le) h1

/-- `a₀ > 0` off the zero frequency. -/
private theorem fs_pos {cf Cf 𝔪 E : ℝ} {m : ℂ} (hcf : 0 < cf) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h : FrameSymbol l 𝔪 E m cf Cf) (k : Site l) (hk : k ≠ 0) :
    0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  refine lt_of_lt_of_le ?_ (fs_low h hY le_rfl k)
  have hv : 0 < freqNorm l k / (m.im / 𝔪) := div_pos (fs_freqNorm_pos k hk) (by positivity)
  have : 0 < min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) := lt_min one_pos (pow_pos hv 2)
  positivity

/-- The reference flow (13.1) at a free root: `Y > 0`, `c₀° = γ²Y³`, and `𝓛̄_s` is the circulant
of the symbol equal to `0` at `ξ = 0` and to `c₀a₀/(1 + (e^s − 1)a₀)` elsewhere. -/
private theorem fs_flow {𝔪 E : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hm : FreeRoot l E (1 / 𝔪) m)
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
  obtain ⟨hY, hc₀, -, hLap0⟩ := fs_free E (1 / 𝔪) hγ m hm
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℝ,
      A = fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (fs_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by rw [hA]; simp only [fs_Phat_zero E (1 / 𝔪) hγ m hm, sub_self]
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by rw [hA]; exact hpos k hk
  have hc₀pos : 0 < (1 / 𝔪) ^ 2 * m.im ^ 3 := by positivity
  obtain ⟨-, hL⟩ := fs_ref A hAeven hA0 hApos _ hc₀pos s hs
  refine ⟨hY, hc₀, ?_⟩
  have hd0 : d0.Lap = inverse_circ (fun k => (1 / 𝔪) ^ 2 * m.im ^ 3 * A k) := by
    rw [hA, ← hc₀]; exact hLap0
  rw [show d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 from hc₀, hd0, hL, hA]

/-! ### The injection bound -/

/-- The core of (13.15): with masses within `(1 ± δ)c` and `𝓛 ≽ (1 − δ)𝓛̄`, where `c − ℓ̄_k ≤
c(θ/4 + 1_B(k))` for the ball `B = {0} ∪ {|ξ| < w}`, the form `⟨f, 𝒫f⟩_c` is at most
`θ‖f‖²_{L²(c)} + 4(l⁻² + w²)c⁻¹‖f‖²_{L¹(c)}`. -/
private theorem fs_inj_core (cs δ θ w : ℝ) (lsym : Site l → ℝ) (d : RespData l)
    (f : Site l → ℝ) (hcs : 0 < cs) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hδθ : δ ≤ θ / 16)
    (hθ : 0 < θ) (hmass : ∀ x, (1 - δ) * cs ≤ d.mass x ∧ d.mass x ≤ (1 + δ) * cs)
    (hLap : LoewnerLe ((1 - δ) • inverse_circ lsym) d.Lap)
    (hsym : ∀ k, cs - lsym k ≤ cs * (θ / 4 + if k = 0 ∨ freqNorm l k < w then 1 else 0)) :
    ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤ θ * (∑ x, d.mass x * f x ^ 2) +
      (4 / ((l : ℝ) ^ 2 * cs) + 4 * w ^ 2 / cs) * (∑ x, d.mass x * |f x|) ^ 2 := by
  have hm0 : ∀ x, 0 < d.mass x := fun x => lt_of_lt_of_le (by nlinarith) (hmass x).1
  set N : ℝ := (l : ℝ) ^ 2 with hN
  have hN0 : 0 < N := fs_l2
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => sq_nonneg _
  set S2 := ∑ x, f x ^ 2 with hS2
  set S1 := ∑ x, |f x| with hS1
  set L2 := ∑ x, d.mass x * f x ^ 2 with hL2
  set L1 := ∑ x, d.mass x * |f x| with hL1
  have hpars : ∑ k, F k = N * S2 := fs_parseval f
  -- the form of `𝒫` is `c|f|² − f·𝓛f`
  have hPT : ∀ x b, d.mass x * d.P x b = d.T0 x b := fun x b => by
    by_cases hm : d.m = 0
    · simp [RespData.P, RespData.D, RespData.T0, hm]
    · have := (hm0 x).ne'
      have := (hm0 b).ne'
      simp only [RespData.P, RespData.D, RespData.T0]
      field_simp
  have hLHS : ∑ x, d.mass x * f x * ∑ b, d.P x b * f b = L2 - f ⬝ᵥ (d.Lap *ᵥ f) := by
    simp only [hL2, dotProduct, mulVec, RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_sub, Finset.mul_sum]
    rw [show ∑ x, f x * (d.mass x * f x) = ∑ x, d.mass x * f x ^ 2 from
      Finset.sum_congr rfl fun x _ => by ring, sub_sub_cancel]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hPT x b]
    ring
  have hform := hLap f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, fs_quad] at hform
  have hL2up : L2 ≤ (1 + δ) * cs * S2 := by
    rw [hL2, hS2, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmass x).2 (sq_nonneg _)
  have hL2low : (1 - δ) * cs * S2 ≤ L2 := by
    rw [hL2, hS2, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmass x).1 (sq_nonneg _)
  have hL1low : (1 - δ) * cs * S1 ≤ L1 := by
    rw [hL1, hS1, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmass x).1 (abs_nonneg _)
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun x _ => abs_nonneg _
  -- the pointwise symbol bound
  set B : Site l → ℝ := fun k => if k = 0 ∨ freqNorm l k < w then 1 else 0 with hB
  have hptw : ∀ k, ((1 + δ) * cs - (1 - δ) * lsym k) * F k ≤
      ((2 * δ + θ / 4) * cs + cs * B k) * F k := by
    intro k
    apply mul_le_mul_of_nonneg_right _ (hF0 k)
    have h1 : cs - lsym k ≤ cs * (θ / 4 + B k) := hsym k
    have hB0 : 0 ≤ B k := by simp only [hB]; split_ifs <;> norm_num
    have h2 : (1 - δ) * (cs - lsym k) ≤ (1 - δ) * (cs * (θ / 4 + B k)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 0 ≤ cs * (θ / 4 + B k) := by positivity
    nlinarith
  have hsum : L2 - f ⬝ᵥ (d.Lap *ᵥ f) ≤ N⁻¹ * ∑ k, ((2 * δ + θ / 4) * cs + cs * B k) * F k := by
    have e : L2 - (1 - δ) * (N⁻¹ * ∑ k, lsym k * F k) ≤
        N⁻¹ * ∑ k, ((1 + δ) * cs - (1 - δ) * lsym k) * F k := by
      have : (1 + δ) * cs * S2 = N⁻¹ * ∑ k, (1 + δ) * cs * F k := by
        rw [← Finset.mul_sum, hpars]
        field_simp
      have e2 : N⁻¹ * ∑ k, ((1 + δ) * cs - (1 - δ) * lsym k) * F k =
          N⁻¹ * (∑ k, (1 + δ) * cs * F k) - (1 - δ) * (N⁻¹ * ∑ k, lsym k * F k) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e2]
      linarith
    calc L2 - f ⬝ᵥ (d.Lap *ᵥ f) ≤ L2 - (1 - δ) * (N⁻¹ * ∑ k, lsym k * F k) := by linarith
      _ ≤ _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hptw k)
          (inv_nonneg.mpr hN0.le)
  have hball : ∑ k, B k * F k ≤ (1 + N * w ^ 2) * S1 ^ 2 := by
    have hcnt : ∑ k, B k ≤ 1 + N * w ^ 2 := by
      have h1 : ∀ k, B k ≤ (if k = 0 then 1 else 0) +
          (if k ≠ 0 ∧ freqNorm l k < w then (1 : ℝ) else 0) := by
        intro k
        simp only [hB]
        by_cases hk : k = 0 <;> by_cases hw : freqNorm l k < w <;> simp [hk, hw]
      calc ∑ k, B k ≤ ∑ k, ((if k = 0 then (1 : ℝ) else 0) +
            (if k ≠ 0 ∧ freqNorm l k < w then (1 : ℝ) else 0)) := Finset.sum_le_sum fun k _ => h1 k
        _ ≤ 1 + N * w ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Site l)]
            simp only [Finset.mem_univ, ↓reduceIte]
            linarith [fs_count (l := l) w]
    calc ∑ k, B k * F k ≤ ∑ k, B k * S1 ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hB0 : 0 ≤ B k := by simp only [hB]; split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (fs_hat_le f k) 2) hB0
      _ = (∑ k, B k) * S1 ^ 2 := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)
  have hsplit : N⁻¹ * ∑ k, ((2 * δ + θ / 4) * cs + cs * B k) * F k =
      (2 * δ + θ / 4) * cs * S2 + cs * N⁻¹ * ∑ k, B k * F k := by
    rw [show ∑ k, ((2 * δ + θ / 4) * cs + cs * B k) * F k =
        (2 * δ + θ / 4) * cs * (∑ k, F k) + cs * ∑ k, B k * F k by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring, hpars]
    field_simp
  have h1δ : 1 / 2 ≤ 1 - δ := by linarith
  have hfirst : (2 * δ + θ / 4) * cs * S2 ≤ θ * L2 := by
    have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have : (2 * δ + θ / 4) ≤ θ * (1 - δ) := by nlinarith
    calc (2 * δ + θ / 4) * cs * S2 ≤ θ * (1 - δ) * cs * S2 := by gcongr
      _ = θ * ((1 - δ) * cs * S2) := by ring
      _ ≤ θ * L2 := by gcongr
  have hsecond : cs * N⁻¹ * ∑ k, B k * F k ≤
      (4 / (N * cs) + 4 * w ^ 2 / cs) * L1 ^ 2 := by
    have hcs1 : cs * S1 ^ 2 ≤ 4 * L1 ^ 2 / cs := by
      rw [le_div_iff₀ hcs]
      have h2 : (1 / 2) * cs * S1 ≤ L1 := by
        calc (1 / 2) * cs * S1 ≤ (1 - δ) * cs * S1 := by gcongr
          _ ≤ L1 := hL1low
      have h3 : 0 ≤ (1 / 2) * cs * S1 := by positivity
      nlinarith
    calc cs * N⁻¹ * ∑ k, B k * F k ≤ cs * N⁻¹ * ((1 + N * w ^ 2) * S1 ^ 2) := by gcongr
      _ = (N⁻¹ + w ^ 2) * (cs * S1 ^ 2) := by field_simp
      _ ≤ (N⁻¹ + w ^ 2) * (4 * L1 ^ 2 / cs) := by gcongr
      _ = (4 / (N * cs) + 4 * w ^ 2 / cs) * L1 ^ 2 := by field_simp
  rw [hLHS]
  linarith [hsum, hsplit, hfirst, hsecond]

/-- The symbol bound used for (13.15): `c − ℓ̄_k ≤ c(θ/4 + 1_B(k))` once
`(e^s − 1)a₀ ≥ 4/θ` outside the ball. -/
private theorem fs_hsym (c₀ s θ w : ℝ) (A : Site l → ℝ) (hc₀ : 0 < c₀) (hs : 0 ≤ s)
    (hθ : 0 < θ) (hA : ∀ k, k ≠ 0 → 0 < A k)
    (hout : ∀ k, k ≠ 0 → w ≤ freqNorm l k → 4 / θ ≤ (Real.exp s - 1) * A k) (k : Site l) :
    c₀ * Real.exp (-s) - (if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) ≤
      c₀ * Real.exp (-s) * (θ / 4 + if k = 0 ∨ freqNorm l k < w then 1 else 0) := by
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, true_or, sub_zero]
    nlinarith [mul_pos hc₀ he]
  have hAk := hA k hk
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hD : 1 ≤ 1 + (Real.exp s - 1) * A k := by nlinarith
  have hinv : ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ =
      c₀ * A k / (1 + (Real.exp s - 1) * A k) := by
    field_simp
  have hee : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have key : c₀ * Real.exp (-s) - c₀ * A k / (1 + (Real.exp s - 1) * A k) ≤
      c₀ * Real.exp (-s) / (1 + (Real.exp s - 1) * A k) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by linarith)]
    have e : c₀ * Real.exp (-s) * (1 + (Real.exp s - 1) * A k) =
        c₀ * Real.exp (-s) + c₀ * A k - c₀ * A k * Real.exp (-s) := by
      linear_combination (c₀ * A k) * hee
    rw [e]
    nlinarith [mul_pos (mul_pos hc₀ hAk) he]
  simp only [hk, ↓reduceIte, false_or, hinv]
  refine key.trans ?_
  by_cases hw : freqNorm l k < w
  · simp only [hw, ↓reduceIte]
    rw [div_le_iff₀ (by linarith)]
    have h5 : 1 ≤ (θ / 4 + 1) * (1 + (Real.exp s - 1) * A k) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_pos hc₀ he).le
    linarith
  · simp only [hw, ↓reduceIte, add_zero]
    have h4 := hout k hk (not_lt.mp hw)
    rw [div_le_iff₀ (by linarith)]
    have : 4 / θ * θ = 4 := by field_simp
    nlinarith [mul_pos hc₀ he, mul_pos (mul_pos hc₀ he) hθ]

/-! ### The three radii of (13.15) -/

/-- `ℓ_s ≤ l` gives `l²c_s° ≥ 1`. -/
private theorem fs_lcs (𝔪 Y s L : ℝ) (h𝔪 : 0 < 𝔪) (hY : 0 < Y)
    (hℓ : 𝔪 * Real.exp (s / 2) / Y ^ (3 / 2 : ℝ) ≤ L) :
    1 ≤ L ^ 2 * ((1 / 𝔪) ^ 2 * Y ^ 3 * Real.exp (-s)) := by
  have hY32 : (Y ^ (3 / 2 : ℝ)) ^ 2 = Y ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
  have hes : Real.exp (s / 2) ^ 2 = Real.exp s := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hsq := pow_le_pow_left₀ (by positivity) hℓ 2
  rw [div_pow, mul_pow, hY32, hes, div_le_iff₀ (by positivity)] at hsq
  have hee : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have e : L ^ 2 * ((1 / 𝔪) ^ 2 * Y ^ 3 * Real.exp (-s)) =
      L ^ 2 * Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 := by field_simp
  rw [e, le_div_iff₀ (by positivity), one_mul]
  have h2 := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-s)).le
  calc 𝔪 ^ 2 = 𝔪 ^ 2 * (Real.exp s * Real.exp (-s)) := by rw [hee, mul_one]
    _ = 𝔪 ^ 2 * Real.exp s * Real.exp (-s) := by ring
    _ ≤ _ := h2

/-- The bound of (13.15) at a radius `w` outside which `(e^s − 1)a₀ ≥ 4/θ`. -/
private theorem fs_inj_w (c₀ s δ θ w : ℝ) (A : Site l → ℝ) (d : RespData l) (f : Site l → ℝ)
    (hc₀ : 0 < c₀) (hs : 0 ≤ s) (hθ : 0 < θ) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hδθ : δ ≤ θ / 16) (hA : ∀ k, k ≠ 0 → 0 < A k)
    (hmass : ∀ x, (1 - δ) * (c₀ * Real.exp (-s)) ≤ d.mass x ∧
      d.mass x ≤ (1 + δ) * (c₀ * Real.exp (-s)))
    (hLlo : LoewnerLe ((1 - δ) • inverse_circ (fun k => if k = 0 then 0 else
      ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹)) d.Lap)
    (hlcs : 1 ≤ (l : ℝ) ^ 2 * (c₀ * Real.exp (-s)))
    (hout : ∀ k, k ≠ 0 → w ≤ freqNorm l k → 4 / θ ≤ (Real.exp s - 1) * A k) :
    ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤ θ * (∑ x, d.mass x * f x ^ 2) +
      (4 + 4 * w ^ 2 / (c₀ * Real.exp (-s))) * (∑ x, d.mass x * |f x|) ^ 2 := by
  have hcs : 0 < c₀ * Real.exp (-s) := mul_pos hc₀ (Real.exp_pos _)
  refine (fs_inj_core _ δ θ w _ d f hcs hδ0 hδ2 hδθ hθ hmass hLlo
    (fs_hsym c₀ s θ w A hc₀ hs hθ hA hout)).trans ?_
  have h4 : 4 / ((l : ℝ) ^ 2 * (c₀ * Real.exp (-s))) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have := sq_nonneg (∑ x, d.mass x * |f x|)
  nlinarith


/-- The record-level first bound of (13.15) [cl:inj] for every fixed `θ`: on the comparison
event with error `δ_θ`, once `e^s/Y ≥ R_θ` and `ℓ_s ≤ L`, from `c₀ ≤ Y` and the Fourier field R3
(the root enters only through `c₀ ≤ Y`). -/
theorem frame_inj (c₀ cf Cf θ : ℝ) (hc₀ : 0 < c₀) (hcf : 0 < cf) (hCf : 0 < Cf) (hθ : 0 < θ) :
    ∃ δ Rθ Cθ 𝔪₀ : ℝ, 0 < δ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → c₀ ≤ m.im → FrameSymbol L 𝔪 E m cf Cf →
    ∀ (s : ℝ) (d : RespData L),
    let Y := m.im
    let d0 := clData E (1 / 𝔪) Y (0, 0) (fun _ => m)
    let c₀' := d0.β / d0.m
    (∀ x, 0 < d.mass x) → (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) →
    (∀ a b, 0 ≤ d.P a b) → (∀ a, ∑ b, d.P a b = 1) →
    (∀ x, (1 - δ) * (c₀' * Real.exp (-s)) ≤ d.mass x ∧
      d.mass x ≤ (1 + δ) * (c₀' * Real.exp (-s))) →
    LoewnerLe ((1 - δ) • refL d0.Lap c₀' s) d.Lap → LoewnerLe d.Lap ((1 + δ) • refL d0.Lap c₀' s) →
    Rθ * Y ≤ Real.exp s → 𝔪 * Real.exp (s / 2) / Y ^ (3 / 2 : ℝ) ≤ L →
    ∀ f : Site L → ℝ,
      ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤ θ * (∑ x, d.mass x * f x ^ 2) +
        Cθ * (∑ x, d.mass x * |f x|) ^ 2 := by
  obtain ⟨c, hc, hcc₀, hccf⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c ≤ cf :=
    ⟨min c₀ cf, lt_min hc₀ hcf, min_le_left _ _, min_le_right _ _⟩
  have hθc : 0 < θ * c := mul_pos hθ hc
  refine ⟨min (1 / 2) (θ / 16), max 2 (8 / θ) / c, 4 + 32 / (θ * c), 1,
    lt_min (by norm_num) (by positivity), ?_⟩
  intro 𝔪 h𝔪 L _ _ E m hm hc₀Y hsym s d Y d0 cr _ _ _ _ hmass hLlo _ hR hℓ f
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hcY : c ≤ Y := hcc₀.trans hc₀Y
  have hY0 : 0 < Y := hc.trans_le hcY
  have hes : max 2 (8 / θ) ≤ Real.exp s := by
    refine le_trans ?_ hR
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hcY (le_trans zero_le_two (le_max_left _ _))
  have hes2 : 2 ≤ Real.exp s := (le_max_left _ _).trans hes
  have hs0 : 0 ≤ s := Real.one_le_exp_iff.mp (by linarith)
  have hApos' : ∀ k : Site L, k ≠ 0 →
      0 < 1 - (freePhat L (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re :=
    fun k hk => fs_pos hcf h𝔪0 hY0 hsym k hk
  obtain ⟨-, hcr, hL⟩ := fs_flow h𝔪0 hm hApos' s hs0
  have hcr' : cr = (1 / 𝔪) ^ 2 * Y ^ 3 := hcr
  have hcrpos : 0 < cr := by rw [hcr']; positivity
  obtain ⟨A, hA⟩ : ∃ A : Site L → ℝ,
      A = fun k => 1 - (freePhat L (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by rw [hA]; exact hApos' k hk
  have hbar : refL d0.Lap cr s = inverse_circ (fun k => if k = 0 then 0 else
      ((cr * A k)⁻¹ + cr⁻¹ * (Real.exp s - 1))⁻¹) := by
    rw [hA, hcr']
    exact (congrArg (fun x => refL d0.Lap x s) hcr'.symm).trans hL
  rw [hbar] at hLlo
  have hlcs : 1 ≤ (L : ℝ) ^ 2 * (cr * Real.exp (-s)) := by
    rw [hcr']; exact fs_lcs 𝔪 Y s L h𝔪0 hY0 hℓ
  have hcs0 : 0 < cr * Real.exp (-s) := mul_pos hcrpos (Real.exp_pos _)
  refine (fs_inj_w cr s _ θ (Real.sqrt (8 / (θ * c) * (cr * Real.exp (-s)))) A d f hcrpos hs0 hθ
    (lt_min (by norm_num) (by positivity)) (min_le_left _ _) (min_le_right _ _) hApos hmass hLlo
    hlcs fun k hk hfn => ?_).trans_eq ?_
  · have hAk := hApos k hk
    have hW : 8 / (θ * c) * (cr * Real.exp (-s)) ≤ freqNorm L k ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfn 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hv : 8 / (θ * c) * (Y * Real.exp (-s)) ≤ (freqNorm L k / (Y / 𝔪)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) hW
      rw [hcr']; ring
    have h1 : 8 / (θ * c) * (Y * Real.exp (-s)) ≤ 1 := by
      have : 8 / (θ * c) * Y ≤ Real.exp s := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hY0.le) hR
        rw [← div_div]
        exact div_le_div_of_nonneg_right (le_max_right _ _) hc.le
      rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact this
    have h2 : c * (8 / (θ * c) * (Y * Real.exp (-s))) / Y ≤ A k := by
      refine le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_min h1 hv) hc.le) hY0.le) ?_
      rw [hA]
      exact fs_low hsym hY0 hccf k
    have h3 : 8 / θ ≤ Real.exp s * A k := by
      have e : c * (8 / (θ * c) * (Y * Real.exp (-s))) / Y = 8 / θ * Real.exp (-s) := by
        field_simp
      rw [e] at h2
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (Real.exp_pos s).le)
      rw [Real.exp_neg]; field_simp
    have h4 : Real.exp s * A k / 2 ≤ (Real.exp s - 1) * A k := by
      have := mul_le_mul_of_nonneg_right hes2 hAk.le
      linarith
    have e : 4 / θ = 8 / θ / 2 := by ring
    linarith
  · rw [Real.sq_sqrt (by positivity), ← mul_assoc, mul_div_cancel_right₀ _ hcs0.ne']
    ring

end Circulant

end Anderson2D.Stage
