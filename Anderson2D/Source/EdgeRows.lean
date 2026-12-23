module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.Source.Slice

/-!
# Uniform control of the free rows

The rows of the free kernel on edge inputs outside few dimensions, §16.1 of Proposition 12
[pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The quadratic form of an orthogonal projection matrix is nonnegative. -/
private lemma edge_proj_nonneg {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hs : Pᵀ = P)
    (hi : P * P = P) (f : ι → ℝ) : 0 ≤ f ⬝ᵥ P *ᵥ f := by
  have h : f ⬝ᵥ P *ᵥ f = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by
    conv_lhs => rw [← hi, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs]
  rw [h]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Squared modulus of a complex combination with real weights, by real and imaginary parts. -/
private lemma edge_normsq {ι : Type*} [Fintype ι] (w : ι → ℝ) (F : ι → ℂ) :
    ‖∑ i, (w i : ℂ) * F i‖ ^ 2 = (w ⬝ᵥ fun i => (F i).re) ^ 2 + (w ⬝ᵥ fun i => (F i).im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp [dotProduct, sq]

/-- The energy of a family of complex rows on the range of a projection is nonnegative. -/
private lemma edge_energy_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Matrix ι ι ℝ}
    (hs : Pᵀ = P) (hi : P * P = P) (F : κ → ι → ℂ) :
    0 ≤ ∑ k, ((fun i => (F k i).re) ⬝ᵥ P *ᵥ (fun i => (F k i).re) +
      (fun i => (F k i).im) ⬝ᵥ P *ᵥ (fun i => (F k i).im)) :=
  Finset.sum_nonneg fun _ _ => add_nonneg (edge_proj_nonneg hs hi _) (edge_proj_nonneg hs hi _)

/-- Deleting one direction `w` of the range lowers the quadratic form by the squared pairing. -/
private lemma edge_delete_form {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (w f : ι → ℝ) (c : ℝ) :
    f ⬝ᵥ (P - c • vecMulVec w w) *ᵥ f = f ⬝ᵥ P *ᵥ f - c * (w ⬝ᵥ f) ^ 2 := by
  rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul]
  simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm f w]
  ring

/-- Deletion of directions: from the range of a projection `P` remove the directions on which the
squared image exceeds `θ`. Each removal lowers the energy by more than `θ`. -/
private lemma edge_cut {ι κ : Type*} [Fintype ι] [Fintype κ] (F : κ → ι → ℂ)
    {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : ∀ P : Matrix ι ι ℝ, Pᵀ = P → P * P = P →
    ∑ k, ((fun i => (F k i).re) ⬝ᵥ P *ᵥ (fun i => (F k i).re) +
      (fun i => (F k i).im) ⬝ᵥ P *ᵥ (fun i => (F k i).im)) ≤ n * θ →
    ∃ P' : Matrix ι ι ℝ, P'ᵀ = P' ∧ P' * P' = P' ∧ P * P' = P' ∧
      (∀ w, P' *ᵥ w = w → ∑ k, ‖∑ i, (w i : ℂ) * F k i‖ ^ 2 ≤ θ * ∑ i, w i ^ 2) ∧
      θ * (P.trace - P'.trace) +
        ∑ k, ((fun i => (F k i).re) ⬝ᵥ P' *ᵥ (fun i => (F k i).re) +
          (fun i => (F k i).im) ⬝ᵥ P' *ᵥ (fun i => (F k i).im)) ≤
        ∑ k, ((fun i => (F k i).re) ⬝ᵥ P *ᵥ (fun i => (F k i).re) +
          (fun i => (F k i).im) ⬝ᵥ P *ᵥ (fun i => (F k i).im)) := by
  classical
  have key : ∀ P : Matrix ι ι ℝ, Pᵀ = P → P * P = P → ∀ w : ι → ℝ, P *ᵥ w = w →
      θ * ∑ i, w i ^ 2 < ∑ k, ‖∑ i, (w i : ℂ) * F k i‖ ^ 2 →
      ∃ P₁ : Matrix ι ι ℝ, P₁ᵀ = P₁ ∧ P₁ * P₁ = P₁ ∧ P * P₁ = P₁ ∧ P₁.trace = P.trace - 1 ∧
        ∑ k, ((fun i => (F k i).re) ⬝ᵥ P₁ *ᵥ (fun i => (F k i).re) +
          (fun i => (F k i).im) ⬝ᵥ P₁ *ᵥ (fun i => (F k i).im)) ≤
        (∑ k, ((fun i => (F k i).re) ⬝ᵥ P *ᵥ (fun i => (F k i).re) +
          (fun i => (F k i).im) ⬝ᵥ P *ᵥ (fun i => (F k i).im))) - θ := by
    intro P hs hi w hw hlt
    set c : ℝ := w ⬝ᵥ w with hc
    have hcs : ∑ i, w i ^ 2 = c := by simp [hc, dotProduct, sq]
    have hc0 : 0 < c := by
      have hw2 : (0 : ℝ) ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
      rcases hw2.lt_or_eq with h | h
      · rwa [hcs] at h
      · exfalso
        have h0 : ∀ i, w i = 0 := fun i => by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 h.symm i
            (Finset.mem_univ i)
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
        simp [h0] at hlt
    have hwP : w ᵥ* P = w := by rw [← mulVec_transpose, hs, hw]
    have h1 : P * vecMulVec w w = vecMulVec w w := by rw [mul_vecMulVec, hw]
    have h2 : vecMulVec w w * P = vecMulVec w w := by rw [vecMulVec_mul, hwP]
    have h3 : vecMulVec w w * vecMulVec w w = c • vecMulVec w w := by
      rw [vecMulVec_mul_vecMulVec, ← hc]
      ext i j
      simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
      ring
    refine ⟨P - c⁻¹ • vecMulVec w w, ?_, ?_, ?_, ?_, ?_⟩
    · rw [transpose_sub, transpose_smul, hs, transpose_vecMulVec]
    · rw [sub_mul, mul_sub, mul_sub, hi, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, h1, h2,
        Matrix.mul_smul, h3,
        smul_smul c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_smul, sub_self, sub_zero]
    · rw [mul_sub, hi, Matrix.mul_smul, h1]
    · rw [trace_sub, trace_smul, trace_vecMulVec, ← hc, smul_eq_mul, inv_mul_cancel₀ hc0.ne']
    · simp only [edge_delete_form]
      simp only [edge_normsq] at hlt
      have : ∑ k, (((fun i => (F k i).re) ⬝ᵥ P *ᵥ (fun i => (F k i).re) -
            c⁻¹ * (w ⬝ᵥ fun i => (F k i).re) ^ 2) +
          ((fun i => (F k i).im) ⬝ᵥ P *ᵥ (fun i => (F k i).im) -
            c⁻¹ * (w ⬝ᵥ fun i => (F k i).im) ^ 2)) =
          (∑ k, ((fun i => (F k i).re) ⬝ᵥ P *ᵥ (fun i => (F k i).re) +
            (fun i => (F k i).im) ⬝ᵥ P *ᵥ (fun i => (F k i).im))) -
          c⁻¹ * ∑ k, ((w ⬝ᵥ fun i => (F k i).re) ^ 2 + (w ⬝ᵥ fun i => (F k i).im) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      rw [hcs] at hlt
      have : θ ≤ c⁻¹ * ∑ k, ((w ⬝ᵥ fun i => (F k i).re) ^ 2 + (w ⬝ᵥ fun i => (F k i).im) ^ 2) := by
        rw [inv_mul_eq_div, le_div_iff₀ hc0]
        exact hlt.le
      linarith
  induction n with
  | zero =>
    intro P hs hi hE
    refine ⟨P, hs, hi, hi, fun w hw => ?_, by simp⟩
    by_contra h
    obtain ⟨P₁, hs₁, hi₁, -, -, hle⟩ := key P hs hi w hw (not_le.1 h)
    have := edge_energy_nonneg hs₁ hi₁ F
    simp only [Nat.cast_zero, zero_mul] at hE
    linarith
  | succ n ih =>
    intro P hs hi hE
    by_cases h : ∀ w, P *ᵥ w = w → ∑ k, ‖∑ i, (w i : ℂ) * F k i‖ ^ 2 ≤ θ * ∑ i, w i ^ 2
    · exact ⟨P, hs, hi, hi, h, by simp⟩
    · push Not at h
      obtain ⟨w, hw, hlt⟩ := h
      obtain ⟨P₁, hs₁, hi₁, hPP, htr, hle⟩ := key P hs hi w hw hlt
      obtain ⟨P', hs', hi', hP', hb, hacc⟩ := ih P₁ hs₁ hi₁ (by push_cast at hE; linarith)
      refine ⟨P', hs', hi', ?_, hb, ?_⟩
      · rw [← hP', ← Matrix.mul_assoc, hPP]
      · rw [htr] at hacc
        linarith

/-- Multiplication of a complex row by a scalar of modulus at most one lowers its energy. -/
private lemma edge_contract {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hs : Pᵀ = P)
    (hi : P * P = P) (f : ι → ℂ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    (fun i => (c * f i).re) ⬝ᵥ P *ᵥ (fun i => (c * f i).re) +
      (fun i => (c * f i).im) ⬝ᵥ P *ᵥ (fun i => (c * f i).im) ≤
    (fun i => (f i).re) ⬝ᵥ P *ᵥ (fun i => (f i).re) +
      (fun i => (f i).im) ⬝ᵥ P *ᵥ (fun i => (f i).im) := by
  have h1 : (fun i => (c * f i).re) = c.re • (fun i => (f i).re) - c.im • (fun i => (f i).im) := by
    ext i; simp
  have h2 : (fun i => (c * f i).im) = c.re • (fun i => (f i).im) + c.im • (fun i => (f i).re) := by
    ext i; simp
  have hsym : (fun i => (f i).im) ⬝ᵥ P *ᵥ (fun i => (f i).re) =
      (fun i => (f i).re) ⬝ᵥ P *ᵥ (fun i => (f i).im) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have hn : c.re ^ 2 + c.im ^ 2 ≤ 1 := by
    have : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have h3 := edge_proj_nonneg hs hi (fun i => (f i).re)
  have h4 := edge_proj_nonneg hs hi (fun i => (f i).im)
  rw [h1, h2]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
  nlinarith [mul_nonneg (sub_nonneg.2 hn) (add_nonneg h3 h4)]

/-- The finite form of the trace argument of §16.1, by appending the indices in the order of
`b`: the state is multiplied by a contraction between two consecutive indices. -/
private lemma edge_prefix_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (b : ι → ℤ)
    (r : κ → ℂ) (hr : ∀ k, ‖r k‖ ≤ 1) (φ : κ → ι → ℂ) {N θ : ℝ} (hθ : 0 < θ)
    (hφ : ∀ i, ∑ k, ‖φ k i‖ ^ 2 ≤ N) (s : Finset ι) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ (∀ i, i ∉ s → ∀ j, P i j = 0) ∧
      (∀ w, P *ᵥ w = w → ∀ t : ℤ, ∑ k, ‖∑ i, (w i : ℂ) *
        (if i ∈ s ∧ b i ≤ t then r k ^ (t - b i).toNat * φ k i else 0)‖ ^ 2 ≤
          θ * ∑ i, w i ^ 2) ∧
      ∀ T : ℤ, (∀ i ∈ s, b i ≤ T) → θ * (s.card - P.trace) +
        ∑ k, ((fun i => (if i ∈ s ∧ b i ≤ T then r k ^ (T - b i).toNat * φ k i else 0).re) ⬝ᵥ
            P *ᵥ (fun i => (if i ∈ s ∧ b i ≤ T then r k ^ (T - b i).toNat * φ k i else 0).re) +
          (fun i => (if i ∈ s ∧ b i ≤ T then r k ^ (T - b i).toNat * φ k i else 0).im) ⬝ᵥ
            P *ᵥ (fun i => (if i ∈ s ∧ b i ≤ T then r k ^ (T - b i).toNat * φ k i else 0).im)) ≤
        N * s.card := by
  induction s using Finset.induction_on_max_value b with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, fun w hw t => ?_, by simp⟩
    simpa using mul_nonneg hθ.le (Finset.sum_nonneg fun i _ => sq_nonneg (w i))
  | insert i s his hmax ih =>
    obtain ⟨P, hs, hi, h0, hb, hacc⟩ := ih
    have h0' : ∀ j, j ∉ s → ∀ i, P i j = 0 := fun j hj i => by
      rw [← hs, transpose_apply]; exact h0 j hj i
    set G : κ → ι → ℂ := fun k j =>
      if j ∈ insert i s ∧ b j ≤ b i then r k ^ (b i - b j).toNat * φ k j else 0 with hG
    set E : Matrix ι ι ℝ := single i i 1 with hE
    have hPE : P * E = 0 := by
      ext a c
      by_cases hc : c = i
      · subst hc; simp [hE, h0' c his]
      · simp [hE, hc]
    have hEP : E * P = 0 := by
      have := congrArg transpose hPE
      simpa [transpose_mul, hs, hE] using this
    have hEE : E * E = E := by simp [hE]
    have hs₀ : (P + E)ᵀ = P + E := by simp [hs, hE]
    have hi₀ : (P + E) * (P + E) = P + E := by
      rw [add_mul, mul_add, mul_add, hi, hPE, hEP, hEE]; simp
    have hmv : ∀ f : ι → ℝ, ∀ j, (E *ᵥ f) j = if j = i then f i else 0 := fun f j => by
      by_cases hj : j = i
      · subst hj; simp [hE, mulVec, dotProduct, single_apply]
      · simp [hE, mulVec, dotProduct, hj, Ne.symm hj]
    have hEf : ∀ f : ι → ℝ, f ⬝ᵥ E *ᵥ f = f i ^ 2 := fun f => by
      simp [dotProduct, hmv, sq]
    have hcg : ∀ f g : ι → ℝ, (∀ j ∈ s, f j = g j) → f ⬝ᵥ P *ᵥ f = g ⬝ᵥ P *ᵥ g := by
      intro f g hfg
      have h1 : P *ᵥ f = P *ᵥ g := by
        ext a
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c ∈ s
        · dsimp only; rw [hfg c hc]
        · simp [h0' c hc]
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ s
      · rw [hfg a ha]
      · have : (P *ᵥ g) a = 0 := by simp [mulVec, dotProduct, h0 a ha]
        rw [this]; simp
    have hGi : ∀ k, G k i = φ k i := fun k => by simp [hG]
    have hEn : ∑ k, ((fun j => (G k j).re) ⬝ᵥ (P + E) *ᵥ (fun j => (G k j).re) +
        (fun j => (G k j).im) ⬝ᵥ (P + E) *ᵥ (fun j => (G k j).im)) ≤
        N * s.card - θ * (s.card - P.trace) + N := by
      have h1 := hacc (b i) hmax
      have h2 : ∀ k, ((fun j => (G k j).re) ⬝ᵥ (P + E) *ᵥ (fun j => (G k j).re) +
          (fun j => (G k j).im) ⬝ᵥ (P + E) *ᵥ (fun j => (G k j).im)) =
        ((fun j => (if j ∈ s ∧ b j ≤ b i then r k ^ (b i - b j).toNat * φ k j else 0).re) ⬝ᵥ
            P *ᵥ (fun j => (if j ∈ s ∧ b j ≤ b i then r k ^ (b i - b j).toNat * φ k j else 0).re) +
          (fun j => (if j ∈ s ∧ b j ≤ b i then r k ^ (b i - b j).toNat * φ k j else 0).im) ⬝ᵥ
            P *ᵥ (fun j => (if j ∈ s ∧ b j ≤ b i then r k ^ (b i - b j).toNat * φ k j else 0).im))
          + ‖φ k i‖ ^ 2 := by
        intro k
        rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hEf, hEf, hGi,
          Complex.sq_norm, Complex.normSq_apply]
        rw [hcg (fun j => (G k j).re) (fun j =>
            (if j ∈ s ∧ b j ≤ b i then r k ^ (b i - b j).toNat * φ k j else 0).re)
            (fun j hj => by simp [hG, hj]),
          hcg (fun j => (G k j).im) (fun j =>
            (if j ∈ s ∧ b j ≤ b i then r k ^ (b i - b j).toNat * φ k j else 0).im)
            (fun j hj => by simp [hG, hj])]
        ring
      simp only [h2]
      rw [Finset.sum_add_distrib]
      linarith [hφ i]
    obtain ⟨n, hn⟩ := exists_nat_ge ((∑ k, ((fun j => (G k j).re) ⬝ᵥ (P + E) *ᵥ
      (fun j => (G k j).re) + (fun j => (G k j).im) ⬝ᵥ (P + E) *ᵥ (fun j => (G k j).im))) / θ)
    obtain ⟨P', hs', hi', hP', hb', hacc'⟩ := edge_cut G hθ n (P + E) hs₀ hi₀
      ((div_le_iff₀ hθ).1 hn)
    have hGt : ∀ t, b i ≤ t → ∀ k j,
        (if j ∈ insert i s ∧ b j ≤ t then r k ^ (t - b j).toNat * φ k j else 0) =
          r k ^ (t - b i).toNat * G k j := by
      intro t ht k j
      by_cases hj : j ∈ insert i s
      · have hji : b j ≤ b i := by
          rcases Finset.mem_insert.1 hj with rfl | h
          · exact le_rfl
          · exact hmax j h
        have hexp : (t - b j).toNat = (t - b i).toNat + (b i - b j).toNat := by omega
        simp only [hG, hj, hji, hji.trans ht, and_self, ite_true, hexp, pow_add]
        ring
      · simp only [hG, hj, false_and, ite_false, mul_zero]
    have hpow : ∀ k (n : ℕ), ‖r k ^ n‖ ≤ 1 := fun k n => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hr k)
    refine ⟨P', hs', hi', ?_, ?_, ?_⟩
    · intro a ha c
      have ha1 : a ≠ i := fun h => ha (h ▸ Finset.mem_insert_self _ _)
      have ha2 : a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
      rw [← hP', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun e _ => ?_
      simp [h0 a ha2, hE, Ne.symm ha1]
    · intro w hw t
      have hw₀ : (P + E) *ᵥ w = w := by
        conv_lhs => rw [← hw, mulVec_mulVec, hP', hw]
      rcases lt_or_ge t (b i) with ht | ht
      · set w₀ := P *ᵥ w with hw₀def
        have hPw₀ : P *ᵥ w₀ = w₀ := by rw [hw₀def, mulVec_mulVec, hi]
        have hj : ∀ j, w j = w₀ j + if j = i then w i else 0 := fun j => by
          conv_lhs => rw [← hw₀, add_mulVec]
          rw [Pi.add_apply, hmv]
        have hw₀i : w₀ i = 0 := by simp [hw₀def, mulVec, dotProduct, h0 i his]
        have h1 := hb w₀ hPw₀ t
        have h2 : ∑ j, w₀ j ^ 2 ≤ ∑ j, w j ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hji : j = i
          · subst hji; rw [hw₀i]; simpa using sq_nonneg (w j)
          · rw [hj j]; simp [hji]
        refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_left h2 hθ.le))
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [ht.not_ge, his]
        · have : w j = w₀ j := by rw [hj j]; simp [hji]
          simp [this, hji]
      · refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hb' w hw)
        have : ∑ j, (w j : ℂ) * (if j ∈ insert i s ∧ b j ≤ t then
            r k ^ (t - b j).toNat * φ k j else 0) =
            r k ^ (t - b i).toNat * ∑ j, (w j : ℂ) * G k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hGt t ht]; ring
        rw [this, norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hpow k _))
    · intro T hT
      have hTi : b i ≤ T := hT i (Finset.mem_insert_self _ _)
      have h1 : ∑ k, ((fun j => (r k ^ (T - b i).toNat * G k j).re) ⬝ᵥ P' *ᵥ
            (fun j => (r k ^ (T - b i).toNat * G k j).re) +
          (fun j => (r k ^ (T - b i).toNat * G k j).im) ⬝ᵥ P' *ᵥ
            (fun j => (r k ^ (T - b i).toNat * G k j).im)) ≤
          ∑ k, ((fun j => (G k j).re) ⬝ᵥ P' *ᵥ (fun j => (G k j).re) +
            (fun j => (G k j).im) ⬝ᵥ P' *ᵥ (fun j => (G k j).im)) :=
        Finset.sum_le_sum fun k _ => edge_contract hs' hi' (G k) (hpow k _)
      simp only [hGt T hTi]
      have htr : (P + E).trace = P.trace + 1 := by rw [trace_add]; simp [hE]
      rw [Finset.card_insert_of_notMem his]
      rw [htr] at hacc'
      push_cast
      linarith

/-- §16.1, the dimension count for one of the four maps: all prefix norms are at most `D` times
the norm of the weights outside at most `n/D²` dimensions. -/
private lemma edge_prefix {n : ℕ} {κ : Type*} [Fintype κ] (b : Fin n → ℤ)
    (r : κ → ℂ) (hr : ∀ k, ‖r k‖ ≤ 1) (φ : κ → Fin n → ℂ) {N D : ℝ} (hN : 0 < N) (hD : 0 < D)
    (hφ : ∀ i, ∑ k, ‖φ k i‖ ^ 2 ≤ N) :
    ∃ W : Submodule ℝ (Fin n → ℝ), (n : ℝ) - n / D ^ 2 ≤ Module.finrank ℝ W ∧
      ∀ w ∈ W, ∀ t : ℤ, ∑ k, ‖∑ i, (w i : ℂ) *
        (if b i ≤ t then r k ^ (t - b i).toNat * φ k i else 0)‖ ^ 2 ≤
          N * D ^ 2 * ∑ i, w i ^ 2 := by
  obtain ⟨P, hs, hi, -, hb, hacc⟩ := edge_prefix_aux b r hr φ (θ := N * D ^ 2) (by positivity)
    hφ Finset.univ
  obtain ⟨T, hT⟩ : ∃ T : ℤ, ∀ i, b i ≤ T := by
    obtain ⟨T, hT⟩ := (Set.finite_range b).bddAbove
    exact ⟨T, fun i => hT ⟨i, rfl⟩⟩
  have h1 := hacc T fun i _ => hT i
  have h2 := edge_energy_nonneg hs hi fun k i =>
    (if i ∈ Finset.univ ∧ b i ≤ T then r k ^ (T - b i).toNat * φ k i else 0)
  have h3 : N * D ^ 2 * ((n : ℝ) - P.trace) ≤ N * n := by
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    linarith
  have hproj : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp [mulVec_mulVec, hi]
  have htr : P.trace = Module.finrank ℝ (LinearMap.range P.mulVecLin) := by
    rw [← hproj.trace, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  refine ⟨LinearMap.range P.mulVecLin, ?_, fun w hw t => ?_⟩
  · rw [← htr]
    have : (n : ℝ) - P.trace ≤ n / D ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : N * (((n : ℝ) - P.trace) * D ^ 2) ≤ N * n := by linarith
      exact le_of_mul_le_mul_left this hN
    linarith
  · have := hb w (hproj.map_id w hw) t
    simpa using this

/-- The square of a non-real number minus a real square: lower bound by the imaginary part. -/
private lemma edge_den {z : ℂ} (hz : 0 < z.im) (q : ℝ) :
    z.im ^ 2 ≤ ‖(q : ℂ) ^ 2 - z ^ 2‖ := by
  have h1 : z.im ≤ ‖(q : ℂ) - z‖ := by
    have := Complex.abs_im_le_norm ((q : ℂ) - z)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at this
    exact this
  have h2 : z.im ≤ ‖(q : ℂ) + z‖ := by
    have := Complex.abs_im_le_norm ((q : ℂ) + z)
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, abs_of_pos hz] at this
    exact this
  rw [sq_sub_sq, norm_mul, sq]
  exact mul_le_mul h2 h1 hz.le (norm_nonneg _)

/-- The data of the slice kernel of §16.1: `q(r + r⁻¹) = 2z`, `|r| < 1`,
`|A| = |q² − z²|^{−1/2}`, in a form without division by `q`, with the decay of `|r|`. -/
private lemma edge_root {z : ℂ} (hz : 0 < z.im) {q : ℝ} (hq : |q| ≤ 4) :
    ∃ r A : ℂ, ‖r‖ * (1 + z.im / 4) ≤ 1 ∧ A * (1 - r ^ 2) * q = -2 * r ∧
      A * (1 - r ^ 2) * z = -(1 + r ^ 2) ∧ ‖A‖ ^ 2 = 1 / ‖(q : ℂ) ^ 2 - z ^ 2‖ := by
  have hd : 0 < ‖(q : ℂ) ^ 2 - z ^ 2‖ := lt_of_lt_of_le (by positivity) (edge_den hz q)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - (q : ℂ) ^ 2) (n := 2) two_pos
  obtain ⟨s, hs, hle⟩ : ∃ s : ℂ, s ^ 2 = z ^ 2 - (q : ℂ) ^ 2 ∧ ‖z - s‖ ≤ ‖z + s‖ := by
    rcases le_total ‖z - s₀‖ ‖z + s₀‖ with h | h
    · exact ⟨s₀, hs₀, h⟩
    · exact ⟨-s₀, by rw [neg_sq, hs₀], by simpa [sub_eq_add_neg] using h⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : (q : ℂ) ^ 2 - z ^ 2 = 0 := by linear_combination hs
    simp [this] at hd
  have hzs : z + s ≠ 0 := by
    intro h
    rw [h, norm_zero, norm_le_zero_iff] at hle
    exact hz0 (by linear_combination (h + hle) / 2)
  set r : ℂ := q / (z + s) with hr
  have hrq : r * (z + s) = q := div_mul_cancel₀ _ hzs
  have hrq2 : r ^ 2 * (z + s) = z - s := by
    have : r ^ 2 * (z + s) * (z + s) = (z - s) * (z + s) := by
      linear_combination (r * (z + s) + q) * hrq + hs
    exact mul_right_cancel₀ hzs this
  have hs' : (z + s) * (1 - r ^ 2) = 2 * s := by linear_combination -hrq2
  have hAz : z * (1 - r ^ 2) = s * (1 + r ^ 2) := by linear_combination -hrq2
  have hAq : (q : ℂ) * (1 - r ^ 2) = 2 * r * s := by rw [← hrq]; linear_combination r * hs'
  have hr1 : ‖r‖ ≤ 1 := by
    have h1 : ‖r‖ ^ 2 * ‖z + s‖ = ‖z - s‖ := by rw [← norm_pow, ← norm_mul, hrq2]
    have h2 : 0 < ‖z + s‖ := norm_pos_iff.2 hzs
    have h3 : ‖r‖ ^ 2 ≤ 1 := by
      by_contra h
      nlinarith [not_le.1 h]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3
  refine ⟨r, -s⁻¹, ?_, ?_, ?_, ?_⟩
  · have h1 : 2 * z * r = q * (1 + r ^ 2) := by
      rw [← hrq]; linear_combination -r * hrq2
    have h2 : 2 * z * (Complex.normSq r : ℂ) =
        q * ((starRingEnd ℂ) r + r * (Complex.normSq r : ℂ)) := by
      rw [Complex.normSq_eq_conj_mul_self]
      linear_combination (starRingEnd ℂ) r * h1
    have h3 := congrArg Complex.im h2
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, Complex.add_im, Complex.conj_im, add_zero,
      zero_add] at h3
    rw [Complex.normSq_eq_norm_sq] at h3
    set ρ := ‖r‖ with hρ
    have h4 : |q * r.im| ≤ 4 * ρ := by
      rw [abs_mul]
      exact mul_le_mul hq (Complex.abs_im_le_norm r) (abs_nonneg _) (by norm_num)
    have h5 : 2 * z.im * ρ ^ 2 ≤ 4 * ρ * (1 - ρ ^ 2) := by
      have h6 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [norm_nonneg r]
      have h7 := mul_le_mul_of_nonneg_right (neg_le_of_abs_le h4) h6
      nlinarith
    rcases (norm_nonneg r).eq_or_lt with h0 | h0
    · rw [← hρ] at h0; rw [← h0]; simp
    · have h8 : z.im * ρ ≤ 2 * (1 - ρ ^ 2) := by
        rw [← hρ] at h0
        have : ρ * (z.im * ρ) ≤ ρ * (2 * (1 - ρ ^ 2)) := by nlinarith
        exact le_of_mul_le_mul_left this h0
      nlinarith [norm_nonneg r]
  · rw [mul_assoc, mul_comm (1 - r ^ 2) (q : ℂ), hAq]; field_simp
  · rw [mul_assoc, mul_comm (1 - r ^ 2) z, hAz]; field_simp
  · rw [norm_neg, norm_inv, inv_pow, ← norm_pow, hs, one_div, norm_sub_rev]

/-- Lipschitz bound for the integrand of (16.6) [pa:slice]. -/
private lemma edge_lip {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (u v : ℝ) :
    4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ ≤
      4 * Real.cos v ^ 2 / ‖((4 * Real.cos v : ℝ) : ℂ) ^ 2 - z ^ 2‖ +
        136 / z.im ^ 4 * |u - v| := by
  set c := Real.cos u
  set d := Real.cos v
  have hcd : |c - d| ≤ |u - v| := Real.abs_cos_sub_cos_le u v
  have hη : 0 < z.im ^ 2 := by positivity
  have hP := edge_den hz (4 * c)
  have hQ := edge_den hz (4 * d)
  set P := ‖((4 * c : ℝ) : ℂ) ^ 2 - z ^ 2‖
  set Q := ‖((4 * d : ℝ) : ℂ) ^ 2 - z ^ 2‖
  have hP0 : 0 < P := hη.trans_le hP
  have hQ0 : 0 < Q := hη.trans_le hQ
  have hc := abs_le.1 (Real.abs_cos_le_one u)
  have hd := abs_le.1 (Real.abs_cos_le_one v)
  have hd2 : d ^ 2 ≤ 1 := by nlinarith [hd.1, hd.2]
  have hsq : |c ^ 2 - d ^ 2| ≤ 2 * |c - d| := by
    rw [sq_sub_sq, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2, hd.1, hd.2]
  have hPQ : |P - Q| ≤ 32 * |c - d| := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have : ((4 * c : ℝ) : ℂ) ^ 2 - z ^ 2 - (((4 * d : ℝ) : ℂ) ^ 2 - z ^ 2) =
        ((16 * (c ^ 2 - d ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
    linarith
  have h1 : 4 * c ^ 2 / P - 4 * d ^ 2 / Q =
      4 * (c ^ 2 - d ^ 2) / P + 4 * d ^ 2 * (Q - P) / (P * Q) := by
    field_simp
    ring
  have h2 : 4 * (c ^ 2 - d ^ 2) / P ≤ 8 * |u - v| / z.im ^ 4 := by
    have hP4 : z.im ^ 4 ≤ P := le_trans (by nlinarith [pow_le_one₀ (n := 2) hz.le hz1]) hP
    refine div_le_div₀ (by positivity) ?_ (by positivity) hP4
    linarith [le_abs_self (c ^ 2 - d ^ 2)]
  have h3 : 4 * d ^ 2 * (Q - P) / (P * Q) ≤ 128 * |u - v| / z.im ^ 4 := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · have h4 : Q - P ≤ 32 * |u - v| := by
        have := (abs_le.1 hPQ).1; linarith
      have h5 : d ^ 2 * (Q - P) ≤ 32 * |u - v| := by
        rcases le_total 0 (Q - P) with h | h
        · nlinarith
        · nlinarith [sq_nonneg d, abs_nonneg (u - v), mul_nonneg (sq_nonneg d) (neg_nonneg.2 h)]
      linarith
    · calc z.im ^ 4 = z.im ^ 2 * z.im ^ 2 := by ring
        _ ≤ P * Q := mul_le_mul hP hQ hη.le hP0.le
  have h4 : 136 / z.im ^ 4 * |u - v| = 8 * |u - v| / z.im ^ 4 + 128 * |u - v| / z.im ^ 4 := by
    ring
  linarith

/-- The Riemann sum of (16.6) [pa:slice] on the grid `πn/l`, `0 ≤ n < l`. -/
private lemma edge_quad {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (l : ℕ) [NeZero l] :
    ∑ n : ZMod l, 4 * Real.cos (Real.pi * n.val / l) ^ 2 /
        ‖((4 * Real.cos (Real.pi * n.val / l) : ℝ) : ℂ) ^ 2 - z ^ 2‖ ≤
      l / Real.pi * (∫ u in (-Real.pi)..Real.pi,
        4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖) +
        136 * Real.pi / z.im ^ 4 := by
  set F : ℝ → ℝ := fun u => 4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖
    with hF
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hpi := Real.pi_pos
  have hc : Continuous F := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
    exact (lt_of_lt_of_le (by positivity) (edge_den hz (4 * Real.cos u))).ne'
  have hF0 : ∀ u, 0 ≤ F u := fun u => by positivity
  have h1 : ∑ n : ZMod l, F (Real.pi * n.val / l) = ∑ n ∈ Finset.range l, F (Real.pi * n / l) := by
    refine Finset.sum_bij' (fun n _ => n.val) (fun n _ => (n : ZMod l)) ?_ ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.2 (ZMod.val_lt n)
    · intro n _; exact Finset.mem_univ _
    · intro n _; exact ZMod.natCast_zmod_val n
    · intro n hn; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hn)
    · intro n _; rfl
  have h2 : ∀ n : ℕ, Real.pi / l * F (Real.pi * n / l) ≤
      (∫ u in (Real.pi * n / l)..(Real.pi * (n + 1 : ℕ) / l), F u) +
        136 / z.im ^ 4 * (Real.pi / l) ^ 2 := by
    intro n
    have hlen : Real.pi * (n + 1 : ℕ) / l - Real.pi * n / l = Real.pi / l := by
      push_cast; ring
    have hle : Real.pi * n / l ≤ Real.pi * (n + 1 : ℕ) / l := by
      have : 0 < Real.pi / l := by positivity
      linarith
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      (intervalIntegrable_const (c := F (Real.pi * n / l) - 136 / z.im ^ 4 * (Real.pi / l)))
      (hc.intervalIntegrable _ _) fun u hu => by
        have h := edge_lip hz hz1 (Real.pi * n / l) u
        have h' : |Real.pi * n / l - u| ≤ Real.pi / l := by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        have h'' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 136 / z.im ^ 4)
        change _ ≤ F u
        change F _ ≤ F u + _ at h
        linarith
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at this
    linarith
  have h3 := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := F)
    (a := fun n : ℕ => Real.pi * n / l) (n := l) fun k _ => hc.intervalIntegrable _ _
  have h4 : (∫ u in (0 : ℝ)..Real.pi, F u) ≤ ∫ u in (-Real.pi)..Real.pi, F u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (by linarith : -Real.pi ≤ 0) fun u _ => hF0 u
    linarith
  have h5 := Finset.sum_le_sum fun n (_ : n ∈ Finset.range l) => h2 n
  rw [Finset.sum_add_distrib, h3, ← Finset.mul_sum] at h5
  simp only [Nat.cast_zero, mul_zero, zero_div, mul_div_cancel_right₀ _ hl.ne', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h5
  change ∑ n : ZMod l, F (Real.pi * n.val / l) ≤ _
  rw [h1]
  have h6 : l / Real.pi * (Real.pi / l * ∑ n ∈ Finset.range l, F (Real.pi * n / l)) ≤
      l / Real.pi * ((∫ u in (-Real.pi)..Real.pi, F u) +
        l * (136 / z.im ^ 4 * (Real.pi / l) ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ = l / Real.pi * (Real.pi / l * ∑ n ∈ Finset.range l, F (Real.pi * n / l)) := by
        field_simp
    _ ≤ _ := h6
    _ = _ := by field_simp

/-- Half frequencies: `U n = exp(iπn/l)`, a square root of the character of `ℤ/l`. -/
private lemma edge_half (l : ℕ) [NeZero l] : ∃ U : ZMod l → ℂ, (∀ n, ‖U n‖ = 1) ∧
    (∀ n, U n ^ 2 = ZMod.stdAddChar n) ∧ (∀ n, (U n ^ l) ^ 2 = 1) ∧
    ∀ n, U n + (U n)⁻¹ = ((2 * Real.cos (Real.pi * n.val / l) : ℝ) : ℂ) := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  refine ⟨fun n => Complex.exp (((Real.pi * n.val / l : ℝ) : ℂ) * Complex.I), fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I _
  · rw [← Complex.exp_natCast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  · rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    have : ((2 : ℕ) : ℂ) * ((l : ℂ) * (((Real.pi * n.val / l : ℝ) : ℂ) * Complex.I)) =
        (n.val : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  · rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      Complex.two_cos, neg_mul]

/-- The symbol at a grid frequency as a sum of characters. -/
private lemma edge_disp {l : ℕ} [NeZero l] (k : Site l) :
    (Fourier.dispersion l k : ℂ) = ZMod.stdAddChar k.1 + ZMod.stdAddChar (-k.1) +
      (ZMod.stdAddChar k.2 + ZMod.stdAddChar (-k.2)) := by
  have h : ∀ j : ZMod l, (ZMod.stdAddChar j : ℂ) + ZMod.stdAddChar (-j) =
      ((2 * Real.cos (Fourier.freq l j) : ℝ) : ℂ) := by
    intro j
    have h : (ZMod.stdAddChar j : ℂ) = Complex.exp ((Fourier.freq l j : ℂ) * Complex.I) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      congr 1
      simp only [Fourier.freq]
      push_cast
      ring
    rw [AddChar.map_neg_eq_conj, Complex.add_conj, h, Complex.exp_ofReal_mul_I_re]
  rw [h, h, Fourier.dispersion, Fourier.symbol]
  push_cast
  ring

/-- The free kernel is invariant under reflections of the two coordinates of the displacement. -/
private lemma edge_reflect {l : ℕ} [NeZero l] (z : ℂ) {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) {x y x' y' : Site l} (h1 : x.1 - y.1 = σ * (x'.1 - y'.1))
    (h2 : x.2 - y.2 = τ * (x'.2 - y'.2)) :
    freeKernel l z x y = freeKernel l z x' y' := by
  have hs : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∃ e : ZMod l ≃ ZMod l, (∀ k, e k = s * k) ∧
      ∀ k, (ZMod.stdAddChar (e k) : ℂ) + ZMod.stdAddChar (-e k) =
        ZMod.stdAddChar k + ZMod.stdAddChar (-k) := by
    rintro s (rfl | rfl)
    · exact ⟨Equiv.refl _, fun k => by simp, fun k => by simp⟩
    · exact ⟨Equiv.neg _, fun k => by simp, fun k => by simp [add_comm]⟩
  obtain ⟨e₁, he₁, hd₁⟩ := hs σ hσ
  obtain ⟨e₂, he₂, hd₂⟩ := hs τ hτ
  simp only [freeKernel, of_apply]
  congr 1
  refine Fintype.sum_equiv (e₁.prodCongr e₂) _ _ fun k => ?_
  have hd : (Fourier.dispersion l (e₁.prodCongr e₂ k) : ℂ) = Fourier.dispersion l k := by
    rw [edge_disp, edge_disp]
    simp only [Equiv.prodCongr_apply, Prod.map]
    rw [hd₁, hd₂]
  rw [hd]
  congr 1
  simp only [Fourier.phase, Prod.fst_sub, Prod.snd_sub, Equiv.prodCongr_apply, Prod.map, h1, h2,
    he₁, he₂]
  congr 2 <;> ring

/-- The free kernel in the characteristic frequencies `u = πn/l` and `v = 2πk/l − u`. -/
private lemma edge_kernel {l : ℕ} [NeZero l] (z : ℂ) {U : ZMod l → ℂ} (hU : ∀ n, ‖U n‖ = 1)
    (hU2 : ∀ n, U n ^ 2 = ZMod.stdAddChar n) (X : ℤ × ℤ) {a b : ℤ} (hab : Even (a - b)) :
    freeKernel l z (toSite l X) (toSite l ((a + b) / 2, (a - b) / 2)) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ n, U n ^ (X.1 + X.2 - a) * ∑ k : ZMod l,
        (ZMod.stdAddChar k * (U n)⁻¹) ^ (X.1 - X.2 - b) *
          ((U n + (U n)⁻¹) * (ZMod.stdAddChar k * (U n)⁻¹ + (ZMod.stdAddChar k * (U n)⁻¹)⁻¹) -
            z)⁻¹ := by
  obtain ⟨c, hc⟩ := hab
  have hc1 : (a + b) / 2 = b + c := by omega
  have hc2 : (a - b) / 2 = c := by omega
  have hz : ∀ (k : ZMod l) (m : ℤ), (ZMod.stdAddChar (k * (m : ZMod l)) : ℂ) =
      ZMod.stdAddChar k ^ m := by
    intro k m
    rw [mul_comm, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]
  simp only [freeKernel, of_apply]
  congr 1
  have hre : ∀ g : ZMod l → ZMod l → ℂ, ∑ x, ∑ y, g x y = ∑ n, ∑ k, g k (n - k) := by
    intro g
    rw [Finset.sum_comm (f := fun n k => g k (n - k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Fintype.sum_equiv (Equiv.subRight k) _ _ fun n => rfl).symm
  rw [Fintype.sum_prod_type, hre]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hU0 : U n ≠ 0 := norm_pos_iff.1 (by rw [hU n]; exact one_pos)
  have hk0 : (ZMod.stdAddChar k : ℂ) ≠ 0 := by
    rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _
  set ζ : ℂ := ZMod.stdAddChar k with hζ
  have hneg : ∀ j : ZMod l, (ZMod.stdAddChar (-j) : ℂ) = (ZMod.stdAddChar j)⁻¹ := fun j =>
    AddChar.map_neg_eq_inv _ _
  have hnk : (ZMod.stdAddChar (n - k) : ℂ) = U n ^ 2 * ζ⁻¹ := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hneg, hU2]
  have hdisp : (Fourier.dispersion l (k, n - k) : ℂ) =
      (U n + (U n)⁻¹) * (ζ * (U n)⁻¹ + (ζ * (U n)⁻¹)⁻¹) := by
    rw [edge_disp]
    simp only [hneg, hnk, ← hζ]
    field_simp
    ring
  rw [hdisp, ← mul_assoc]
  congr 1
  have h1 : (toSite l X - toSite l ((a + b) / 2, (a - b) / 2)) =
      (((X.1 - (b + c) : ℤ) : ZMod l), ((X.2 - c : ℤ) : ZMod l)) := by
    rw [hc1, hc2]; simp [toSite]
  rw [h1, Fourier.phase]
  simp only [hz, hnk, ← hζ]
  have ha : a = b + c + c := by omega
  rw [ha, mul_zpow, mul_zpow, _root_.inv_zpow', _root_.inv_zpow']
  have e1 : (U n ^ 2) ^ (X.2 - c) = U n ^ (2 * (X.2 - c)) := by
    rw [_root_.zpow_mul]; norm_cast
  rw [e1]
  have e2 : ζ ^ (X.1 - (b + c)) * ζ ^ (-(X.2 - c)) = ζ ^ (X.1 - X.2 - b) := by
    rw [← zpow_add₀ hk0]; congr 1; ring
  have e3 : U n ^ (X.1 + X.2 - (b + c + c)) * U n ^ (-(X.1 - X.2 - b)) =
      U n ^ (2 * (X.2 - c)) := by
    rw [← zpow_add₀ hU0]; congr 1; ring
  rw [← e2, ← e3]
  ring

/-- The exact sum over one frequency of §16.1 on the grid: the geometric kernel `A r^{|m|}` and
its periodization. -/
private lemma edge_fourier {l : ℕ} [NeZero l] {z q r A U : ℂ} (hU : ‖U‖ = 1)
    (hUl : (U ^ l) ^ 2 = 1) (hr : ‖r‖ < 1) (hq : A * (1 - r ^ 2) * q = -2 * r)
    (hz : A * (1 - r ^ 2) * z = -(1 + r ^ 2)) {m : ℤ} (hm : |m| < l) :
    ∑ k : ZMod l, (ZMod.stdAddChar k * U⁻¹) ^ m *
      (q / 2 * (ZMod.stdAddChar k * U⁻¹ + (ZMod.stdAddChar k * U⁻¹)⁻¹) - z)⁻¹ =
      l * (A * (r ^ m.natAbs + U ^ l / (1 - U ^ l * r ^ l) *
        (r ^ (l + m).toNat + r ^ (l - m).toNat))) := by
  have hl : 0 < l := NeZero.pos l
  have hU0 : U ≠ 0 := norm_pos_iff.1 (by rw [hU]; exact one_pos)
  set ε := U ^ l with hε
  have hε1 : ε * ε = 1 := by rw [← sq]; exact hUl
  have hεi : ε⁻¹ = ε := inv_eq_of_mul_eq_one_left hε1
  have hεn : ‖ε‖ = 1 := by rw [hε, norm_pow, hU, one_pow]
  have hlt : ∀ c : ℂ, ‖c‖ < 1 → 1 - c ≠ 0 := fun c hc h => by
    have : c = 1 := (sub_eq_zero.1 h).symm
    rw [this, norm_one] at hc
    exact lt_irrefl _ hc
  have hrl : 1 - ε * r ^ l ≠ 0 := hlt _ (by
    rw [norm_mul, hεn, one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr hl.ne')
  have hr2 : 1 - r ^ 2 ≠ 0 := hlt _ (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr two_ne_zero)
  set ω : ZMod l → ℂ := fun k => ZMod.stdAddChar k * U⁻¹ with hω
  have hωn : ∀ k, ‖ω k‖ = 1 := fun k => by
    simp only [hω, norm_mul, norm_inv, hU, inv_one, mul_one, ZMod.stdAddChar_apply,
      Circle.norm_coe]
  have hω0 : ∀ k, ω k ≠ 0 := fun k => norm_pos_iff.1 (by rw [hωn k]; exact one_pos)
  have hωl : ∀ k, ω k ^ l = ε := fun k => by
    have h1 : (ZMod.stdAddChar k : ℂ) ^ l = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]; simp
    simp only [hω, mul_pow, h1, one_mul, inv_pow, ← hε, hεi]
  -- the inverse symbol as a finite sum
  have hinv : ∀ k, (q / 2 * (ω k + (ω k)⁻¹) - z)⁻¹ = (1 - ε * r ^ l)⁻¹ *
      (A * ∑ j ∈ Finset.range l, (r ^ j + ε * r ^ (l - j)) * (ω k)⁻¹ ^ j) := by
    intro k
    set w := ω k with hw
    have hw0 : w ≠ 0 := hω0 k
    have hD : A * (1 - r ^ 2) * (q / 2 * (w + w⁻¹) - z) = (1 - r * w) * (1 - r * w⁻¹) := by
      have : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
      linear_combination (w + w⁻¹) / 2 * hq - hz - r ^ 2 * this
    have h1 : 1 - r * w ≠ 0 := hlt _ (by rw [norm_mul, hw, hωn, mul_one]; exact hr)
    have h2 : 1 - r * w⁻¹ ≠ 0 := hlt _ (by
      rw [norm_mul, norm_inv, hw, hωn, inv_one, mul_one]; exact hr)
    have hD0 : q / 2 * (w + w⁻¹) - z ≠ 0 := by
      intro h
      rw [h, mul_zero] at hD
      exact mul_ne_zero h1 h2 hD.symm
    have hS1 : (∑ j ∈ Finset.range l, r ^ j * w⁻¹ ^ j) * (1 - r * w⁻¹) = 1 - ε * r ^ l := by
      have := geom_sum_mul_neg (r * w⁻¹) l
      simp only [mul_pow] at this
      rw [this, inv_pow, hωl, hεi]; ring
    have hS2 : (∑ j ∈ Finset.range l, ε * r ^ (l - j) * w⁻¹ ^ j) * (1 - r * w) =
        r * w * (1 - ε * r ^ l) := by
      have h3 : ∑ j ∈ Finset.range l, ε * r ^ (l - j) * w⁻¹ ^ j =
          r * w * ∑ j ∈ Finset.range l, (r * w) ^ j := by
        rw [← Finset.sum_range_reflect (fun j => (r * w) ^ j), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        have h4 : r * w * (r * w) ^ (l - 1 - j) = (r * w) ^ (l - j) := by
          rw [← pow_succ']; congr 1; omega
        rw [h4, mul_pow, ← hωl k, ← hw]
        have h5 : w ^ l = w ^ (l - j) * w ^ j := by rw [← pow_add]; congr 1; omega
        rw [h5, inv_pow]
        field_simp
      rw [h3, mul_assoc, geom_sum_mul_neg, mul_pow, hωl]; ring
    have hS : (∑ j ∈ Finset.range l, (r ^ j + ε * r ^ (l - j)) * w⁻¹ ^ j) =
        (∑ j ∈ Finset.range l, r ^ j * w⁻¹ ^ j) +
          ∑ j ∈ Finset.range l, ε * r ^ (l - j) * w⁻¹ ^ j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hS]
    set S1 := ∑ j ∈ Finset.range l, r ^ j * w⁻¹ ^ j
    set S2 := ∑ j ∈ Finset.range l, ε * r ^ (l - j) * w⁻¹ ^ j
    have h6 : A * (S1 + S2) * (q / 2 * (w + w⁻¹) - z) = 1 - ε * r ^ l := by
      have h7 : (1 - r ^ 2) * (A * (S1 + S2) * (q / 2 * (w + w⁻¹) - z)) =
          (1 - r ^ 2) * (1 - ε * r ^ l) := by
        have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
        linear_combination (S1 + S2) * hD + (1 - r * w) * hS1 + (1 - r * w⁻¹) * hS2 -
          r ^ 2 * (1 - ε * r ^ l) * hww
      exact mul_left_cancel₀ hr2 h7
    rw [inv_mul_eq_div, eq_div_iff hrl, ← h6, mul_comm (A * (S1 + S2)),
      inv_mul_cancel_left₀ hD0]
  -- orthogonality
  have horth : ∀ p : ℤ, |p| < l → ∑ k, ω k ^ p = if p = 0 then (l : ℂ) else 0 := by
    intro p hp
    have h1 := AddChar.sum_mulShift (R' := ℂ) (p : ZMod l) (ZMod.isPrimitive_stdAddChar l)
    have h2 : ((p : ℤ) : ZMod l) = 0 ↔ p = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun h => Int.eq_zero_of_abs_lt_dvd h hp, fun h => h ▸ dvd_zero _⟩
    simp only [h2, ZMod.card] at h1
    have h3 : ∀ k, ω k ^ p = ZMod.stdAddChar (k * (p : ZMod l)) * U⁻¹ ^ p := fun k => by
      simp only [hω]
      rw [mul_zpow, mul_comm k, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]
    simp only [h3]
    rw [← Finset.sum_mul, h1]
    by_cases h : p = 0 <;> simp [h]
  -- nonnegative exponents
  have hpos : ∀ j : ℕ, j < l → ∑ k, ω k ^ (j : ℤ) * (q / 2 * (ω k + (ω k)⁻¹) - z)⁻¹ =
      l * ((1 - ε * r ^ l)⁻¹ * (A * (r ^ j + ε * r ^ (l - j)))) := by
    intro j hj
    have h1 : ∀ k, ω k ^ (j : ℤ) * (q / 2 * (ω k + (ω k)⁻¹) - z)⁻¹ =
        ∑ i ∈ Finset.range l, (1 - ε * r ^ l)⁻¹ * (A * (r ^ i + ε * r ^ (l - i))) *
          ω k ^ ((j : ℤ) - i) := by
      intro k
      rw [hinv k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (hω0 k), zpow_natCast, zpow_natCast, inv_pow]
      field_simp
    simp only [h1]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
    · rw [← Finset.mul_sum, horth _ (by simpa using hl)]
      simp only [sub_self, ite_true]; ring
    · intro i hi hij
      have hi' := Finset.mem_range.1 hi
      rw [← Finset.mul_sum, horth _ (by rw [abs_lt]; constructor <;> omega),
        ite_eq_right (by omega), mul_zero]
  have hfin : ∀ j : ℕ, j < l → (1 - ε * r ^ l)⁻¹ * (A * (r ^ j + ε * r ^ (l - j))) =
      A * (r ^ j + ε / (1 - ε * r ^ l) * (r ^ (l + j) + r ^ (l - j))) := by
    intro j hj
    rw [pow_add]
    field_simp
    ring
  change ∑ k, ω k ^ m * (q / 2 * (ω k + (ω k)⁻¹) - z)⁻¹ = _
  rcases le_or_gt 0 m with h0 | h0
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hj : j < l := by rw [abs_lt] at hm; omega
    rw [hpos j hj, hfin j hj]
    have h1 : ((l : ℤ) + (j : ℤ)).toNat = l + j := by omega
    have h2 : ((l : ℤ) - (j : ℤ)).toNat = l - j := by omega
    rw [h1, h2, Int.natAbs_natCast]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, m = -(j : ℤ) := ⟨m.natAbs, by omega⟩
    subst hj
    have hj : j < l := by rw [abs_lt] at hm; omega
    have hj0 : 0 < j := by omega
    have h1 : ∀ k, ω k ^ (-(j : ℤ)) = ε * ω k ^ ((l - j : ℕ) : ℤ) := fun k => by
      have : (-(j : ℤ)) = ((l - j : ℕ) : ℤ) - (l : ℕ) := by omega
      rw [this, zpow_sub₀ (hω0 k), zpow_natCast, zpow_natCast, hωl, div_eq_mul_inv, hεi,
        mul_comm]
    simp only [h1, mul_assoc]
    rw [← Finset.mul_sum]
    have h2 := hpos (l - j) (by omega)
    rw [h2]
    have h3 : l - (l - j) = j := by omega
    have h4 : (1 - ε * r ^ l)⁻¹ * (A * (r ^ j + ε * r ^ (l - j))) = _ := hfin j hj
    have h5 : (-(j : ℤ)).natAbs = j := by omega
    have h6 : ((l : ℤ) + -(j : ℤ)).toNat = l - j := by omega
    have h7 : ((l : ℤ) - -(j : ℤ)).toNat = l + j := by omega
    rw [h3, h5, h6, h7, add_comm (r ^ (l - j)) (r ^ (l + j)), ← h4]
    linear_combination (l : ℂ) * (1 - ε * r ^ l)⁻¹ * A * r ^ j * hε1

/-- The row bound of §16.1 for the edges along one characteristic coordinate, selected by `sel`:
two of the four restrictions, chosen before the output `x`. -/
private lemma edge_family {l : ℕ} [NeZero l] {z : ℂ} (hz : 0 < z.im) (hlz : 4 ≤ l * z.im) {B : ℝ}
    (hB : ∑ n : ZMod l, 4 * Real.cos (Real.pi * n.val / l) ^ 2 /
        ‖((4 * Real.cos (Real.pi * n.val / l) : ℝ) : ℂ) ^ 2 - z ^ 2‖ ≤ l * B)
    {n : ℕ} (a b : Fin n → ℤ) (sel : Fin n → Bool) (hab : ∀ i, Even (a i - b i))
    (hb : ∀ i, 2 * |b i| < l) (root : ℤ × ℤ) {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) {D : ℝ} (hD : 0 < D) :
    ∃ W : Submodule ℝ (Fin n → ℝ), (n : ℝ) - 2 * (n / D ^ 2) ≤ Module.finrank ℝ W ∧
      ∀ w ∈ W, ∀ x : Site l,
        ‖∑ i, (w i : ℂ) * (if sel i then freeKernel l z x (abSite l root σ τ (a i, b i)) +
          freeKernel l z x (abSite l root σ τ (a i + 2, b i)) else 0)‖ ^ 2 ≤
          40 * B * D ^ 2 * ∑ i, w i ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hlC : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  obtain ⟨U, hU, hU2, hUl, hUc⟩ := edge_half l
  have hU0 : ∀ k, U k ≠ 0 := fun k => norm_pos_iff.1 (by rw [hU k]; exact one_pos)
  have hq4 : ∀ k : ZMod l, |4 * Real.cos (Real.pi * k.val / l)| ≤ 4 := fun k => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [Real.abs_cos_le_one (Real.pi * k.val / l)]
  choose r A hr hAq hAz hA using fun k : ZMod l => edge_root hz (hq4 k)
  have hr1 : ∀ k, ‖r k‖ < 1 := fun k => by nlinarith [hr k, norm_nonneg (r k)]
  have hrl : ∀ k, ‖r k‖ ^ l ≤ 1 / 2 := by
    intro k
    have h1 : ‖r k‖ ^ l * (1 + z.im / 4) ^ l ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) (hr k)
    have h2 : 1 + (l : ℝ) * (z.im / 4) ≤ (1 + z.im / 4) ^ l :=
      one_add_mul_le_pow (by linarith) l
    nlinarith [pow_nonneg (norm_nonneg (r k)) l]
  set κ : ZMod l → ℂ := fun k => U k ^ l / (1 - U k ^ l * r k ^ l) with hκ
  have hκ2 : ∀ k, ‖κ k‖ ≤ 2 := by
    intro k
    have h1 : ‖U k ^ l * r k ^ l‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow, hU, one_pow, one_mul, norm_pow]; exact hrl k
    have h2 : 1 / 2 ≤ ‖1 - U k ^ l * r k ^ l‖ := by
      have := norm_sub_norm_le (1 : ℂ) (U k ^ l * r k ^ l)
      rw [norm_one] at this
      linarith
    simp only [hκ]
    rw [norm_div, norm_pow, hU, one_pow, div_le_iff₀ (by linarith)]
    linarith
  set φ : ZMod l → Fin n → ℂ := fun k i => if sel i then U k ^ (-a i - 1) else 0 with hφ
  have hφ1 : ∀ i, ∑ k, ‖φ k i‖ ^ 2 ≤ (l : ℝ) := by
    intro i
    have : ∀ k ∈ (Finset.univ : Finset (ZMod l)), ‖φ k i‖ ^ 2 ≤ 1 := by
      intro k _
      by_cases h : sel i <;> simp [hφ, h, hU]
    refine (Finset.sum_le_sum this).trans (by simp [ZMod.card])
  obtain ⟨W₁, hd₁, hW₁⟩ := edge_prefix b r (fun k => (hr1 k).le) φ hl hD hφ1
  obtain ⟨W₂, hd₂, hW₂⟩ := edge_prefix (fun i => -b i) r (fun k => (hr1 k).le) φ hl hD hφ1
  refine ⟨W₁ ⊓ W₂, ?_, fun w hw x => ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    have h2 : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ n := by
      simpa using Submodule.finrank_le (W₁ ⊔ W₂)
    have h3 : (Module.finrank ℝ W₁ : ℝ) + Module.finrank ℝ W₂ ≤
        n + Module.finrank ℝ ↥(W₁ ⊓ W₂) := by
      exact_mod_cast h1 ▸ Nat.add_le_add_right h2 _
    linarith
  -- the lift of the output
  obtain ⟨X₁', hX₁'⟩ := ZMod.intCast_surjective ((σ : ZMod l) * (x.1 - (root.1 : ZMod l)))
  obtain ⟨X₂, hX₂⟩ := ZMod.intCast_surjective ((τ : ZMod l) * (x.2 - (root.2 : ZMod l)))
  obtain ⟨X₁, hX₁, hbx⟩ : ∃ X₁ : ℤ, ((X₁ : ℤ) : ZMod l) = X₁' ∧ 2 * |X₁ - X₂| ≤ l := by
    refine ⟨X₂ + Int.bmod (X₁' - X₂) l, ?_, ?_⟩
    · have h : ((Int.bmod (X₁' - X₂) l : ℤ) : ZMod l) = ((X₁' - X₂ : ℤ) : ZMod l) := by
        rw [ZMod.intCast_eq_intCast_iff]
        exact Int.bmod_emod
      push_cast [h]
      ring
    · have h1 := Int.le_bmod (x := X₁' - X₂) (m := l) (NeZero.pos l)
      have h2 := Int.bmod_lt (x := X₁' - X₂) (m := l) (NeZero.pos l)
      rw [add_sub_cancel_left]
      have h3 : |Int.bmod (X₁' - X₂) l| ≤ (l : ℤ) / 2 := by
        rw [abs_le]; constructor <;> omega
      omega
  set bx := X₁ - X₂ with hbxdef
  have hsq : ∀ s : ℤ, (s = 1 ∨ s = -1) → (s : ZMod l) * s = 1 := by
    rintro s (rfl | rfl) <;> simp
  have hrefl : ∀ p : ℤ × ℤ, freeKernel l z x (abSite l root σ τ p) =
      freeKernel l z (toSite l (X₁, X₂)) (toSite l ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) := by
    intro p
    refine edge_reflect z hσ hτ ?_ ?_
    · simp only [abSite, toSite, hX₁, hX₁']
      push_cast
      linear_combination (-(x.1 - (root.1 : ZMod l))) * hsq σ hσ
    · simp only [abSite, toSite, hX₂]
      push_cast
      linear_combination (-(x.2 - (root.2 : ZMod l))) * hsq τ hτ
  have hUq : ∀ k : ZMod l, U k + (U k)⁻¹ =
      ((4 * Real.cos (Real.pi * k.val / l) : ℝ) : ℂ) / 2 := fun k => by
    rw [hUc]; push_cast; ring
  have hm : ∀ i, |bx - b i| < l := by
    intro i
    have h1 := abs_sub bx (b i)
    have h2 := hb i
    omega
  set ker : ZMod l → Fin n → ℂ := fun k i => r k ^ (bx - b i).natAbs +
    κ k * (r k ^ (l + (bx - b i)).toNat + r k ^ (l - (bx - b i)).toNat) with hker
  have hedge : ∀ i, (if sel i then freeKernel l z x (abSite l root σ τ (a i, b i)) +
      freeKernel l z x (abSite l root σ τ (a i + 2, b i)) else 0) =
      (l : ℂ)⁻¹ * ∑ k, (U k + (U k)⁻¹) * A k * U k ^ (X₁ + X₂) * (φ k i * ker k i) := by
    intro i
    by_cases hs : sel i
    · have hpar : Even (a i + 2 - b i) := by
        have := (hab i).add (even_two)
        rwa [show a i - b i + 2 = a i + 2 - b i by ring] at this
      rw [ite_eq_left hs, hrefl, hrefl]
      dsimp only
      rw [edge_kernel z hU hU2 (X₁, X₂) (hab i), edge_kernel z hU hU2 (X₁, X₂) hpar, ← mul_add,
        ← Finset.sum_add_distrib, sq, mul_inv, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [hUq k, edge_fourier (hU k) (hUl k) (hr1 k) (hAq k) (hAz k) (hm i), ← hUq k]
      have e1 : U k ^ (X₁ + X₂ - a i) = U k ^ (X₁ + X₂) * U k ^ (-a i - 1) * U k := by
        rw [← zpow_add₀ (hU0 k), ← zpow_add_one₀ (hU0 k)]; congr 1; ring
      have e2 : U k ^ (X₁ + X₂ - (a i + 2)) = U k ^ (X₁ + X₂) * U k ^ (-a i - 1) * (U k)⁻¹ := by
        rw [← zpow_add₀ (hU0 k), ← zpow_sub_one₀ (hU0 k)]; congr 1; ring
      rw [e1, e2]
      simp only [hφ, hs, ite_true, hker, hκ]
      field_simp
    · simp [hφ, hs]
  set P : ZMod l → ℤ → ℂ := fun k t => ∑ i, (w i : ℂ) *
    (if b i ≤ t then r k ^ (t - b i).toNat * φ k i else 0) with hP
  set Q : ZMod l → ℤ → ℂ := fun k t => ∑ i, (w i : ℂ) *
    (if -b i ≤ t then r k ^ (t - -b i).toNat * φ k i else 0) with hQ
  set S := ∑ i, w i ^ 2 with hS
  have hPb : ∀ t, ∑ k, ‖P k t‖ ^ 2 ≤ l * D ^ 2 * S := hW₁ w hw.1
  have hQb : ∀ t, ∑ k, ‖Q k t‖ ^ 2 ≤ l * D ^ 2 * S := hW₂ w hw.2
  set T : ZMod l → ℂ := fun k => P k bx + r k * Q k (-(bx + 1)) +
    κ k * (P k (bx + l) + Q k (-(bx - l))) with hT
  have hTker : ∀ k, ∑ i, (w i : ℂ) * (φ k i * ker k i) = T k := by
    intro k
    simp only [hT, hP, hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hm i
    rw [abs_lt] at h1
    have h2 : b i ≤ bx + l := by omega
    have h3 : -b i ≤ -(bx - l) := by omega
    have h4 : (bx + l - b i).toNat = (l + (bx - b i)).toNat := by congr 1; ring
    have h5 : (-(bx - l) - -b i).toNat = (l - (bx - b i)).toNat := by congr 1; ring
    rw [ite_eq_left h2, ite_eq_left h3, h4, h5]
    simp only [hker]
    by_cases h : b i ≤ bx
    · have h6 : ¬ (-b i ≤ -(bx + 1)) := by omega
      have h7 : (bx - b i).natAbs = (bx - b i).toNat := by omega
      rw [ite_eq_left h, ite_eq_right h6, h7]
      ring
    · have h6 : -b i ≤ -(bx + 1) := by omega
      have h7 : (bx - b i).natAbs = (-(bx + 1) - -b i).toNat + 1 := by omega
      rw [ite_eq_right h, ite_eq_left h6, h7, pow_succ]
      ring
  have hrow : ∑ i, (w i : ℂ) * (if sel i then freeKernel l z x (abSite l root σ τ (a i, b i)) +
      freeKernel l z x (abSite l root σ τ (a i + 2, b i)) else 0) =
      (l : ℂ)⁻¹ * ∑ k, (U k + (U k)⁻¹) * A k * U k ^ (X₁ + X₂) * T k := by
    simp only [hedge, ← hTker, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hTb : ∑ k, ‖T k‖ ^ 2 ≤ 40 * (l * D ^ 2 * S) := by
    have h1 : ∀ k, ‖T k‖ ^ 2 ≤ 4 * ‖P k bx‖ ^ 2 + 4 * ‖Q k (-(bx + 1))‖ ^ 2 +
        16 * ‖P k (bx + l)‖ ^ 2 + 16 * ‖Q k (-(bx - l))‖ ^ 2 := by
      intro k
      have h2 : ‖T k‖ ≤ ‖P k bx‖ + ‖Q k (-(bx + 1))‖ +
          2 * (‖P k (bx + l)‖ + ‖Q k (-(bx - l))‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hr1 k).le)
        · rw [norm_mul]
          exact mul_le_mul (hκ2 k) (norm_add_le _ _) (norm_nonneg _) (by norm_num)
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      set p := ‖P k bx‖
      set q := ‖Q k (-(bx + 1))‖
      set p' := ‖P k (bx + l)‖
      set q' := ‖Q k (-(bx - l))‖
      nlinarith [sq_nonneg (p - q), sq_nonneg (p - 2 * p'), sq_nonneg (p - 2 * q'),
        sq_nonneg (q - 2 * p'), sq_nonneg (q - 2 * q'), sq_nonneg (p' - q')]
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hPb bx, hQb (-(bx + 1)), hPb (bx + l), hQb (-(bx - l))]
  have hc : ∑ k, (‖(U k + (U k)⁻¹) * A k * U k ^ (X₁ + X₂)‖) ^ 2 ≤ l * B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hB
    rw [norm_mul, norm_zpow, hU, _root_.one_zpow, mul_one, norm_mul, mul_pow, hA, hUc,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hrow, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ k, (U k + (U k)⁻¹) * A k * U k ^ (X₁ + X₂) * T k‖ ^ 2 ≤
      (l * B) * (40 * (l * D ^ 2 * S)) := by
    have h2 : ‖∑ k, (U k + (U k)⁻¹) * A k * U k ^ (X₁ + X₂) * T k‖ ≤
        ∑ k, ‖(U k + (U k)⁻¹) * A k * U k ^ (X₁ + X₂)‖ * ‖T k‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    exact mul_le_mul hc hTb (Finset.sum_nonneg fun k _ => sq_nonneg _)
      ((Finset.sum_nonneg fun k _ => sq_nonneg _).trans hc)
  calc ((l : ℝ)⁻¹) ^ 2 * ‖∑ k, (U k + (U k)⁻¹) * A k * U k ^ (X₁ + X₂) * T k‖ ^ 2 ≤
        ((l : ℝ)⁻¹) ^ 2 * ((l * B) * (40 * (l * D ^ 2 * S))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 40 * B * D ^ 2 * S := by field_simp

/-- Interchange of the two characteristic coordinates by the sign `τ`. -/
private lemma edge_swap (l : ℕ) (root : ℤ × ℤ) (σ τ : ℤ) {a b : ℤ} (h : Even (a - b)) :
    abSite l root σ τ (a, b) = abSite l root σ (-τ) (b, a) := by
  obtain ⟨c, hc⟩ := h
  have h1 : (a - b) / 2 = c := by omega
  have h2 : (b - a) / 2 = -c := by omega
  simp only [abSite, h1, h2, add_comm b a, neg_mul_neg]

/-- The logarithmic condition of (16.6) [pa:slice] for large base. -/
private lemma edge_small (Ab : ℝ) : ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟, 𝔟₀ ≤ 𝔟 →
    4 * 𝔟 ^ (-(0.003 : ℝ)) ≤ 1 ∧ 4 * 𝔟 ^ (-(0.003 : ℝ)) * (3 * (Ab * Real.log 𝔟)) ≤ 1 := by
  have h1 : Filter.Tendsto (fun x : ℝ => 4 * x ^ (-(0.003 : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.003)).const_mul 4
  have h2 : Filter.Tendsto (fun x : ℝ => 4 * x ^ (-(0.003 : ℝ)) * (3 * (Ab * Real.log x)))
      Filter.atTop (nhds 0) := by
    have h3 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.003)).tendsto_div_nhds_zero
    have h4 := h3.const_mul (12 * Ab)
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le]
    ring
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 ((h1.eventually_le_const one_pos).and
    (h2.eventually_le_const one_pos))
  exact ⟨max c 1, le_max_right _ _, fun x hx => hc x ((le_max_left _ _).trans hx)⟩

/-- Uniform control of the free rows: outside `4n_e/D²` dimensions of the edge space every row of
the free kernel on the edges is at most `CD` times the norm of the weights. -/
theorem edge_rows : ∃ C : ℝ, 1 ≤ C ∧ ∀ Ab : ℝ, 1 ≤ Ab → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) →
    ∀ z : ℂ, |z.re| ≤ 4 * 𝔟 ^ (-(0.003 : ℝ)) → 1 / 𝔪 ^ 2 ≤ z.im → z.im ≤ 𝔟 ^ (-(0.003 : ℝ)) →
    ∀ (ne : ℕ) (e : Fin ne → (ℤ × ℤ) × Bool) (root : ℤ × ℤ) (σ τ : ℤ) (Dc : ℝ),
      (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → 1 ≤ Dc → (ne : ℝ) ≤ 𝔪 ^ 2 →
      (∀ i, Even ((e i).1.1 - (e i).1.2) ∧ |((e i).1.1 : ℝ)| ≤ 𝔪 ^ 3 ∧
        |((e i).1.2 : ℝ)| ≤ 𝔪 ^ 3) →
      ∃ W : Submodule ℝ (Fin ne → ℝ), (ne : ℝ) - 4 * (ne / Dc ^ 2) ≤ Module.finrank ℝ W ∧
        ∀ w ∈ W, ∀ x : Site l,
          ‖∑ i, (w i : ℂ) * (freeKernel l z x (abSite l root σ τ (e i).1) +
            freeKernel l z x (abSite l root σ τ (edgeEnd (e i))))‖ ^ 2 ≤
          C * Dc ^ 2 * ∑ i, w i ^ 2 := by
  obtain ⟨Cs, hCs⟩ := slice_bound
  set B : ℝ := max Cs 0 + 1 with hBdef
  have hB1 : 1 ≤ B := by linarith [le_max_right Cs 0]
  refine ⟨160 * B, by linarith, fun Ab hAb => ?_⟩
  obtain ⟨𝔟₀, h𝔟₀, hsmall⟩ := edge_small Ab
  refine ⟨max 2 (𝔟₀ ^ Ab), fun 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 l _ _ hl z hre him him' ne e root σ τ Dc hσ hτ hDc _
    he => ?_⟩
  have h2 : 2 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟𝔟 : 𝔟₀ ≤ 𝔟 := by
    have h1 : 𝔟₀ ^ Ab ≤ 𝔟 ^ Ab := ((le_max_right _ _).trans h𝔪).trans h𝔪𝔟
    exact (Real.rpow_le_rpow_iff (by linarith) h𝔟.le (by linarith)).1 h1
  obtain ⟨hs1, hs2⟩ := hsmall 𝔟 h𝔟𝔟
  have hη : 0 < z.im := lt_of_lt_of_le (by positivity) him
  have hη1 : z.im ≤ 1 := by
    have := Real.rpow_nonneg h𝔟.le (-(0.003 : ℝ))
    linarith
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl
  have hηinv : 1 / z.im ≤ 𝔪 ^ 2 := by
    rw [div_le_iff₀ hη]
    rwa [div_le_iff₀' (by positivity)] at him
  -- the hypotheses of the slice bound
  have hlog : |z.re| * Real.log (1 + |z.re| / z.im) ≤ 1 := by
    have h1 : 1 + |z.re| / z.im ≤ 𝔪 ^ 3 := by
      have h3 : |z.re| / z.im ≤ 𝔪 ^ 2 := by
        rw [div_eq_mul_one_div]
        calc |z.re| * (1 / z.im) ≤ 1 * 𝔪 ^ 2 :=
              mul_le_mul (hre.trans hs1) hηinv (by positivity) zero_le_one
          _ = 𝔪 ^ 2 := one_mul _
      nlinarith [sq_nonneg 𝔪]
    have h3 : Real.log (1 + |z.re| / z.im) ≤ 3 * (Ab * Real.log 𝔟) := by
      calc Real.log (1 + |z.re| / z.im) ≤ Real.log (𝔪 ^ 3) :=
            Real.log_le_log (by positivity) h1
        _ = 3 * Real.log 𝔪 := by rw [Real.log_pow]; norm_num
        _ ≤ 3 * Real.log (𝔟 ^ Ab) := by
            have := Real.log_le_log h𝔪0 h𝔪𝔟
            linarith
        _ = 3 * (Ab * Real.log 𝔟) := by rw [Real.log_rpow h𝔟]
    refine (mul_le_mul hre h3 (Real.log_nonneg ?_) (by positivity)).trans hs2
    have : 0 ≤ |z.re| / z.im := by positivity
    linarith
  have hint := hCs z hη hη1 (hre.trans hs1) hlog
  have hpow : ∀ j : ℕ, j ≤ 32 → 𝔪 ^ (32 - j) * 𝔪 ^ j ≤ l := fun j hj => by
    rw [← pow_add, Nat.sub_add_cancel hj]; exact hl
  -- the quadrature
  have hquad : ∑ n : ZMod l, 4 * Real.cos (Real.pi * n.val / l) ^ 2 /
      ‖((4 * Real.cos (Real.pi * n.val / l) : ℝ) : ℂ) ^ 2 - z ^ 2‖ ≤ l * B := by
    refine (edge_quad hη hη1 l).trans ?_
    have h1 : l / Real.pi * (∫ u in (-Real.pi)..Real.pi,
        4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖) ≤ l * max Cs 0 := by
      calc _ ≤ l / Real.pi * max Cs 0 :=
            mul_le_mul_of_nonneg_left (hint.trans (le_max_left _ _)) (by positivity)
        _ ≤ l * max Cs 0 := by
            refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
            exact div_le_self hl0.le (by linarith [Real.pi_gt_three])
    have h3 : 136 * Real.pi / z.im ^ 4 ≤ l := by
      have h4 : 1 / z.im ^ 4 ≤ 𝔪 ^ 8 := by
        calc 1 / z.im ^ 4 = (1 / z.im) ^ 4 := by rw [div_pow, one_pow]
          _ ≤ (𝔪 ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hηinv 4
          _ = 𝔪 ^ 8 := by ring
      have h5 : (2 : ℝ) ^ 24 ≤ 𝔪 ^ 24 := pow_le_pow_left₀ (by norm_num) h2 24
      calc 136 * Real.pi / z.im ^ 4 = 136 * Real.pi * (1 / z.im ^ 4) := by ring
        _ ≤ 𝔪 ^ 24 * 𝔪 ^ 8 := by
            refine mul_le_mul ?_ h4 (by positivity) (by positivity)
            linarith [Real.pi_lt_four]
        _ ≤ l := hpow 8 (by norm_num)
    rw [hBdef]
    linarith
  have hlz : 4 ≤ l * z.im := by
    have h1 : (2 : ℝ) ^ 30 ≤ 𝔪 ^ 30 := pow_le_pow_left₀ (by norm_num) h2 30
    have h3 := hpow 2 (by norm_num)
    calc (4 : ℝ) ≤ 𝔪 ^ 30 := by linarith
      _ = 𝔪 ^ 30 * 𝔪 ^ 2 * (1 / 𝔪 ^ 2) := by field_simp
      _ ≤ l * z.im := mul_le_mul h3 him (by positivity) hl0.le
  have hcoord : ∀ c : ℤ, |(c : ℝ)| ≤ 𝔪 ^ 3 → 2 * |c| < l := by
    intro c hc
    have h1 : (2 : ℝ) ^ 29 ≤ 𝔪 ^ 29 := pow_le_pow_left₀ (by norm_num) h2 29
    have h3 := hpow 3 (by norm_num)
    have h4 : (0 : ℝ) < 𝔪 ^ 3 := by positivity
    have : (2 : ℝ) * |(c : ℝ)| < l := by nlinarith
    exact_mod_cast this
  have hD0 : 0 < Dc := by linarith
  have hτ' : -τ = 1 ∨ -τ = -1 := by rcases hτ with h | h <;> simp [h]
  obtain ⟨W₁, hd₁, hW₁⟩ := edge_family hη hlz hquad (fun i => (e i).1.1) (fun i => (e i).1.2)
    (fun i => (e i).2) (fun i => (he i).1) (fun i => hcoord _ (he i).2.2) root hσ hτ hD0
  obtain ⟨W₂, hd₂, hW₂⟩ := edge_family hη hlz hquad (fun i => (e i).1.2) (fun i => (e i).1.1)
    (fun i => !(e i).2) (fun i => by simpa using (he i).1.neg) (fun i => hcoord _ (he i).2.1)
    root hσ hτ' hD0
  refine ⟨W₁ ⊓ W₂, ?_, fun w hw x => ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    have h3 : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ ne := by
      simpa using Submodule.finrank_le (W₁ ⊔ W₂)
    have h4 : (Module.finrank ℝ W₁ : ℝ) + Module.finrank ℝ W₂ ≤
        ne + Module.finrank ℝ ↥(W₁ ⊓ W₂) := by
      exact_mod_cast h1 ▸ Nat.add_le_add_right h3 _
    linarith
  · have h1 := hW₁ w hw.1 x
    have h3 := hW₂ w hw.2 x
    set R₁ := ∑ i, (w i : ℂ) * (if (e i).2 = true then
      freeKernel l z x (abSite l root σ τ ((e i).1.1, (e i).1.2)) +
        freeKernel l z x (abSite l root σ τ ((e i).1.1 + 2, (e i).1.2)) else 0)
    set R₂ := ∑ i, (w i : ℂ) * (if (!(e i).2) = true then
      freeKernel l z x (abSite l root σ (-τ) ((e i).1.2, (e i).1.1)) +
        freeKernel l z x (abSite l root σ (-τ) ((e i).1.2 + 2, (e i).1.1)) else 0)
    have h4 : ∑ i, (w i : ℂ) * (freeKernel l z x (abSite l root σ τ (e i).1) +
        freeKernel l z x (abSite l root σ τ (edgeEnd (e i)))) = R₁ + R₂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add]
      congr 1
      have hpar : Even ((e i).1.1 - ((e i).1.2 + 2)) := by
        have := (he i).1.sub even_two
        rwa [sub_sub] at this
      cases h : (e i).2
      · simp [edgeEnd, h, ← edge_swap l root σ τ (he i).1, ← edge_swap l root σ τ hpar]
      · simp [edgeEnd, h]
    rw [h4]
    have h5 : ‖R₁ + R₂‖ ^ 2 ≤ 2 * ‖R₁‖ ^ 2 + 2 * ‖R₂‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le R₁ R₂) 2).trans ?_
      nlinarith [sq_nonneg (‖R₁‖ - ‖R₂‖)]
    linarith

end Anderson2D.Stage
