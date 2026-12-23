module

public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.RowCoeff
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Stage.ScalarOrd

/-!
# The clean triangular system on the last clean half

The analytic powers `u_j = 𝒬^j1` of (14.6) [wa:triangular], solved from `s₀/2` along the clean
path: on the start event with the clean tests, `‖u_j‖_∞ ≤ 𝔟^{−d/150}` at the state before the
first join, for every `j ≥ 1`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The state before the first join is the clean state at the node `k₀`: no correction has been
installed, so the base is the hopping matrix. -/
theorem stagePreE_zero {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 =
      clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
        ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) := by
  have h : stageBaseE m.im ℰ ω 0 = hopping l := by
    simp [stageBaseE]
  simp only [stagePreE, stagePreOfE, stagePreRootE, h]
  rfl

/-! ### The discrete triangular system -/

/-- One level of the triangular system (14.6) [wa:triangular] on a grid window, after the noise
is removed by its partial sums: if `u` moves by `Δ·j(−u + v)` plus a noise with partial sums
at most `η` plus an error `r`, and `v ≤ A e^{−(t − t₀)/2} + F`, then
`u ≤ 2A e^{−(t − t₀)/2} + F + 2η + ∑ r`. -/
private theorem rc_level {j : ℕ} (hj : 1 ≤ j) {i₀ K : ℕ} (t : ℕ → ℝ) (u v nn : ℕ → ℂ)
    (r : ℕ → ℝ) {A F η : ℝ} (hA : 1 / 2 ≤ A)
    (hΔ : ∀ i, i₀ ≤ i → i < K → 0 ≤ t (i + 1) - t i ∧ (j : ℝ) * (t (i + 1) - t i) ≤ 1)
    (hstep : ∀ i, i₀ ≤ i → i < K →
      ‖u (i + 1) - u i - (((t (i + 1) - t i) * j : ℝ) : ℂ) * (-u i + v i) - nn i‖ ≤ r i)
    (hN : ∀ i, i₀ ≤ i → i ≤ K → ‖∑ k ∈ Finset.Ico i₀ i, nn k‖ ≤ η)
    (hv : ∀ i, i₀ ≤ i → i ≤ K → ‖v i‖ ≤ A * Real.exp (-(t i - t i₀) / 2) + F)
    (h0 : ‖u i₀‖ ≤ 1) (hF : 0 ≤ F) (hK : i₀ ≤ K) :
    ∀ i, i₀ ≤ i → i ≤ K →
      ‖u i‖ ≤ 2 * A * Real.exp (-(t i - t i₀) / 2) + F + 2 * η + ∑ k ∈ Finset.Ico i₀ i, r k := by
  set N : ℕ → ℂ := fun i => ∑ k ∈ Finset.Ico i₀ i, nn k with hNdef
  set S : ℕ → ℝ := fun i => ∑ k ∈ Finset.Ico i₀ i, r k with hSdef
  set e : ℕ → ℝ := fun i => Real.exp (-(t i - t i₀) / 2) with hedef
  have hr0 : ∀ i, i₀ ≤ i → i < K → 0 ≤ r i := fun i h1 h2 => (norm_nonneg _).trans (hstep i h1 h2)
  have hS0 : ∀ i, i ≤ K → 0 ≤ S i := fun i hiK => Finset.sum_nonneg fun k hk => by
    have hk' := Finset.mem_Ico.1 hk
    exact hr0 k hk'.1 (by omega)
  have hη : 0 ≤ η := (norm_nonneg _).trans (hN i₀ le_rfl hK)
  have key : ∀ i, i₀ ≤ i → i ≤ K → ‖u i - N i‖ ≤ 2 * A * e i + (F + η) + S i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      simp only [hNdef, hSdef, hedef, Finset.Ico_self, Finset.sum_empty, sub_zero, sub_self,
        neg_zero, zero_div, Real.exp_zero, mul_one, add_zero]
      linarith
    | succ i hi ih =>
      intro hiK
      have ih := ih (by omega)
      obtain ⟨hΔ0, hjΔ⟩ := hΔ i hi (by omega)
      set Δ := t (i + 1) - t i with hΔdef
      have hid : u (i + 1) - N (i + 1) = ((1 - j * Δ : ℝ) : ℂ) * (u i - N i) +
          ((j * Δ : ℝ) : ℂ) * (v i - N i) +
          (u (i + 1) - u i - ((Δ * j : ℝ) : ℂ) * (-u i + v i) - nn i) := by
        simp only [hNdef, Finset.sum_Ico_succ_top hi]
        push_cast
        ring
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h1 : 0 ≤ 1 - j * Δ := by linarith
      have h2 : 0 ≤ (j : ℝ) * Δ := by positivity
      have hvN : ‖v i - N i‖ ≤ A * e i + F + η :=
        (norm_sub_le _ _).trans (add_le_add (hv i hi (by omega)) (hN i hi (by omega)))
      have hnorm : ‖u (i + 1) - N (i + 1)‖ ≤ (1 - j * Δ) * ‖u i - N i‖ +
          (j * Δ) * ‖v i - N i‖ + r i := by
        rw [hid]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (hstep i hi (by omega)))
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
      have he : e (i + 1) = e i * Real.exp (-Δ / 2) := by
        simp only [hedef, hΔdef, ← Real.exp_add]
        congr 1
        ring
      have he1 : 1 - Δ / 2 ≤ Real.exp (-Δ / 2) := by
        have := Real.add_one_le_exp (-Δ / 2)
        linarith
      have he0 : 0 ≤ e i := (Real.exp_pos _).le
      have hS1 : S (i + 1) = S i + r i := by
        simp only [hSdef, Finset.sum_Ico_succ_top hi]
      have hSi := hS0 i (by omega)
      have hA0 : 0 ≤ A := by linarith
      have hm1 := mul_le_mul_of_nonneg_left ih h1
      have hm2 := mul_le_mul_of_nonneg_left hvN h2
      have hAe : 0 ≤ A * e i := mul_nonneg hA0 he0
      have h3 : (j : ℝ) * Δ * (A * e i) ≥ Δ * (A * e i) := by
        have := mul_le_mul_of_nonneg_right hj1 (mul_nonneg hΔ0 hAe)
        linarith
      have h4 : 2 * A * e i * (1 - Δ / 2) ≤ 2 * A * e (i + 1) := by
        rw [he, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left he1 (by positivity)
      have h5 : 0 ≤ (j : ℝ) * Δ * S i := mul_nonneg h2 hSi
      rw [hS1]
      nlinarith
  intro i hi hiK
  have h1 := key i hi hiK
  have h2 := hN i hi hiK
  calc ‖u i‖ = ‖(u i - N i) + N i‖ := by rw [sub_add_cancel]
    _ ≤ ‖u i - N i‖ + ‖N i‖ := norm_add_le _ _
    _ ≤ _ := by simp only [hedef, hSdef] at h1; linarith

/-- The discrete triangular Duhamel bound for (14.6) [wa:triangular] on a grid window
`[t_{i₀}, t_K]` with steps `jΔ ≤ 1`: if `u_j` moves by `Δ·j(−u_j + u_{j+1})` plus a noise whose
partial sums from `i₀` are at most `η` plus errors summing to at most `R`, `|u_j(i₀)| ≤ 1` for
`1 ≤ j < J` and `|u_J| ≤ b` on the window, then
`|u_j(K)| ≤ 2^J e^{−(t_K − t_{i₀})/2} + b + J(2η + R)` for `1 ≤ j ≤ J`. -/
theorem rowClean_duhamel (J i₀ K : ℕ) (hK : i₀ ≤ K) (t : ℕ → ℝ) (a nn : ℕ → ℕ → ℂ)
    (r : ℕ → ℕ → ℝ) (η b R : ℝ)
    (hΔ : ∀ i, i₀ ≤ i → i < K → 0 ≤ t (i + 1) - t i ∧ (J : ℝ) * (t (i + 1) - t i) ≤ 1)
    (hstep : ∀ j, 1 ≤ j → j < J → ∀ i, i₀ ≤ i → i < K →
      ‖a j (i + 1) - a j i - (((t (i + 1) - t i) * j : ℝ) : ℂ) * (-a j i + a (j + 1) i) -
        nn j i‖ ≤ r j i)
    (hN : ∀ j, 1 ≤ j → j < J → ∀ i, i₀ ≤ i → i ≤ K → ‖∑ k ∈ Finset.Ico i₀ i, nn j k‖ ≤ η)
    (hR : ∀ j, 1 ≤ j → j < J → ∑ k ∈ Finset.Ico i₀ K, r j k ≤ R)
    (h0 : ∀ j, 1 ≤ j → j < J → ‖a j i₀‖ ≤ 1)
    (hb : ∀ i, i₀ ≤ i → i ≤ K → ‖a J i‖ ≤ b) (hη : 0 ≤ η) (hR0 : 0 ≤ R) :
    ∀ j, 1 ≤ j → j ≤ J →
      ‖a j K‖ ≤ 2 ^ J * Real.exp (-(t K - t i₀) / 2) + b + J * (2 * η + R) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb i₀ le_rfl hK)
  have main : ∀ d j : ℕ, j + d = J → 1 ≤ j → ∀ i, i₀ ≤ i → i ≤ K →
      ‖a j i‖ ≤ 2 ^ d * Real.exp (-(t i - t i₀) / 2) + b + d * (2 * η + R) := by
    intro d
    induction d with
    | zero =>
      intro j hj _ i hi hiK
      rw [add_zero] at hj
      subst hj
      have := hb i hi hiK
      have : 0 ≤ Real.exp (-(t i - t i₀) / 2) := (Real.exp_pos _).le
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      linarith
    | succ d ih =>
      intro j hjd hj1 i hi hiK
      have hjJ : j < J := by omega
      have hv := ih (j + 1) (by omega) (by omega)
      have hlev := rc_level hj1 t (a j) (a (j + 1)) (nn j) (r j)
        (A := 2 ^ d) (F := b + d * (2 * η + R)) (η := η) (K := K)
        (by have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num); linarith)
        (fun i h1 h2 => ⟨(hΔ i h1 h2).1, le_trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hjJ.le) (hΔ i h1 h2).1) (hΔ i h1 h2).2⟩)
        (hstep j hj1 hjJ) (hN j hj1 hjJ) (fun i h1 h2 => (hv i h1 h2).trans (le_of_eq (by ring)))
        (h0 j hj1 hjJ)
        (by positivity) hK i hi hiK
      have hr : ∑ k ∈ Finset.Ico i₀ i, r j k ≤ R := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right hiK) fun k hk _ => ?_) (hR j hj1 hjJ)
        have hk' := Finset.mem_Ico.1 hk
        exact (norm_nonneg _).trans (hstep j hj1 hjJ k hk'.1 hk'.2)
      push_cast
      rw [pow_succ]
      linarith
  intro j hj1 hjJ
  have h := main (J - j) j (by omega) hj1 K hK le_rfl
  have hJj : ((J - j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.sub_le J j
  have hpow : (2 : ℝ) ^ (J - j) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (Nat.sub_le J j)
  have he : 0 ≤ Real.exp (-(t K - t i₀) / 2) := (Real.exp_pos _).le
  have h2 : 0 ≤ 2 * η + R := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hpow he, mul_le_mul_of_nonneg_right hJj h2]

/-! ### Bounds of `𝒬^j1` at a node -/

/-- `|𝒬_ab| = P_ab`: the entries of `𝒬` have the moduli of the stochastic matrix `P` of (5.9). -/
private theorem rc_Qd_norm (d : RespData l) (hβ : 0 < d.β) (hm : 0 < d.m)
    (hy : ∀ a, 0 < d.y a) (a b : Site l) : ‖d.Qd a b‖ = d.P a b := by
  have hya := hy a
  have hyb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := Real.sq_sqrt hya.le
    have h2 := Real.sq_sqrt hyb.le
    calc (d.β * Real.sqrt (d.y a) * ‖d.G a b‖ * Real.sqrt (d.y b)) ^ 2 =
        d.β ^ 2 * Real.sqrt (d.y a) ^ 2 * Real.sqrt (d.y b) ^ 2 * ‖d.G a b‖ ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  have hma : 0 < d.mass a := by
    simp only [RespData.mass, RespData.h]
    positivity
  have hmb : 0 < d.mass b := by
    simp only [RespData.mass, RespData.h]
    positivity
  simp only [RespData.P, RespData.D, hC]
  simp only [RespData.Qd, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hβ, abs_of_pos (div_pos hyb hya)]
  simp only [RespData.mass, RespData.h] at hma hmb ⊢
  field_simp

/-- `‖𝒬^j1‖_∞ ≤ 1` at data with a stochastic `P`: the Ward identity bound `|𝒬| ≤ 𝒫` entrywise of
§14.1. -/
theorem rowClean_pow_le_one (d : RespData l) (hβ : 0 < d.β) (hm : 0 < d.m) (hy : ∀ a, 0 < d.y a)
    (hrow : ∀ a, ∑ b, d.P a b = 1) (j : ℕ) (x : Site l) :
    ‖(d.Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 1 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec]
    calc ‖(d.Qd *ᵥ (d.Qd ^ j *ᵥ fun _ => 1)) x‖ ≤
        ∑ b, ‖d.Qd x b‖ * ‖(d.Qd ^ j *ᵥ fun _ => 1) b‖ := by
          simp only [mulVec, dotProduct]
          exact (norm_sum_le _ _).trans (le_of_eq (by simp))
      _ ≤ ∑ b, d.P x b * 1 := Finset.sum_le_sum fun b _ => by
          rw [rc_Qd_norm d hβ hm hy]
          exact mul_le_mul_of_nonneg_left (ih b) (by rw [← rc_Qd_norm d hβ hm hy]; positivity)
      _ = 1 := by simp [hrow x]

/-- `OpNormLe` is submultiplicative on powers. -/
private theorem rc_opNormLe_pow {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : OpNormLe M t) (j : ℕ) : OpNormLe (M ^ j) (t ^ j) := by
  induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x
    rw [pow_succ', ← mulVec_mulVec]
    calc ∑ a, ‖(M *ᵥ (M ^ j *ᵥ x)) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖(M ^ j *ᵥ x) a‖ ^ 2 := h _
      _ ≤ t ^ 2 * ((t ^ j) ^ 2 * ∑ a, ‖x a‖ ^ 2) := mul_le_mul_of_nonneg_left (ih x) (by positivity)
      _ = (t ^ (j + 1)) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by ring

/-- The dimension bound `‖𝒬^j1‖_∞ ≤ 3l‖Q‖^j` for `1/2 ≤ y ≤ 3/2`: `𝒬^j = diag(y)⁻¹Q^j diag(y)`. -/
theorem rowClean_pow_dim (d : RespData l) {t : ℝ} (ht : 0 ≤ t)
    (hQ : OpNormLe (analyticQ d.G d.β) t) (hy : ∀ a, 1 / 2 ≤ d.y a ∧ d.y a ≤ 3 / 2) (j : ℕ)
    (x : Site l) : ‖(d.Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 3 * l * t ^ j := by
  set Q := analyticQ d.G d.β with hQdef
  set Dy : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.y a : ℝ) : ℂ) with hDy
  set Di : Matrix (Site l) (Site l) ℂ := diagonal fun a => (((d.y a)⁻¹ : ℝ) : ℂ) with hDi
  have hy0 : ∀ a, d.y a ≠ 0 := fun a => by linarith [(hy a).1]
  have hDD : Dy * Di = 1 := by
    rw [hDy, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hy0 a), Complex.ofReal_one]
  have hconj : d.Qd = Di * Q * Dy := by
    ext a b
    simp only [hDi, hDy, hQdef, diagonal_mul, mul_diagonal, RespData.Qd, analyticQ, of_apply]
    push_cast
    field_simp
  have hpow : ∀ k, d.Qd ^ (k + 1) = Di * Q ^ (k + 1) * Dy := by
    intro k
    induction k with
    | zero => simp [hconj]
    | succ k ih =>
      rw [pow_succ, ih, hconj, pow_succ Q (k + 1)]
      calc Di * Q ^ (k + 1) * Dy * (Di * Q * Dy) = Di * Q ^ (k + 1) * (Dy * Di) * Q * Dy := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rcases j with _ | k
  · simp only [pow_zero, one_mulVec, norm_one, mul_one]
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    linarith
  set yv : Site l → ℂ := fun a => ((d.y a : ℝ) : ℂ) with hyv
  have hv : (d.Qd ^ (k + 1) *ᵥ fun _ => 1) x = (((d.y x)⁻¹ : ℝ) : ℂ) * (Q ^ (k + 1) *ᵥ yv) x := by
    have hD1 : (Dy *ᵥ fun _ => (1 : ℂ)) = yv := by
      funext a
      simp [hDy, hyv, mulVec_diagonal]
    rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec, hD1]
    simp only [hDi, mulVec_diagonal]
  rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2
    (by linarith [(hy x).1]))]
  have hP := rc_opNormLe_pow hQ (k + 1) yv
  have hy2 : ∑ a, ‖yv a‖ ^ 2 ≤ (3 / 2) ^ 2 * (l : ℝ) ^ 2 := by
    have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Fintype.card_prod, ZMod.card, sq]
    calc ∑ a, ‖yv a‖ ^ 2 ≤ ∑ _a : Site l, (3 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun a _ => by
          simp only [hyv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          nlinarith [(hy a).1, (hy a).2]
      _ = (3 / 2) ^ 2 * (l : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]; ring
  have hx : ‖(Q ^ (k + 1) *ᵥ yv) x‖ ^ 2 ≤ (t ^ (k + 1) * (3 / 2 * l)) ^ 2 := by
    calc ‖(Q ^ (k + 1) *ᵥ yv) x‖ ^ 2 ≤ ∑ a, ‖(Q ^ (k + 1) *ᵥ yv) a‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ‖(Q ^ (k + 1) *ᵥ yv) a‖ ^ 2)
            (fun a _ => sq_nonneg _) (Finset.mem_univ x)
      _ ≤ (t ^ (k + 1)) ^ 2 * ∑ a, ‖yv a‖ ^ 2 := hP
      _ ≤ (t ^ (k + 1)) ^ 2 * ((3 / 2) ^ 2 * (l : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = (t ^ (k + 1) * (3 / 2 * l)) ^ 2 := by ring
  have hx' : ‖(Q ^ (k + 1) *ᵥ yv) x‖ ≤ t ^ (k + 1) * (3 / 2 * l) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hx
  have hyi : (d.y x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [(hy x).1]) (by norm_num)]
    linarith [(hy x).1]
  calc (d.y x)⁻¹ * ‖(Q ^ (k + 1) *ᵥ yv) x‖ ≤ 2 * (t ^ (k + 1) * (3 / 2 * l)) :=
        mul_le_mul hyi hx' (norm_nonneg _) (by norm_num)
    _ = 3 * l * t ^ (k + 1) := by ring

/-! ### One clean step of `𝒬^j1` -/

section Node

open Filter Topology

/-- The continuation step is the unique positive root within `ρ` of `ν₀`. -/
private theorem rc_contStep_unique {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ ν ν' : Site l → ℂ}
    (h : contStep E γ ρ p ν₀ = some ν) (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν')
    (hd : ∀ x, ‖ν' x - ν₀ x‖ ≤ ρ) : ν' = ν := by
  unfold contStep at h
  split_ifs at h with hu
  simp only [Option.some.injEq] at h
  subst h
  exact hu.unique ⟨hr, hd⟩ hu.exists.choose_spec

omit [NeZero l] in
/-- The analytic matrix is invariant under the scaling `(G, β) ↦ (Y⁻¹G, Y²β)`. -/
private theorem rc_analyticQ_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ)
    (β : ℝ) : analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- `ε = J₀/K ≥ 0` at the data of §13. -/
private theorem rc_eps_nonneg {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} : 0 ≤ (clData E γ Y p ν).J 0 / (clData E γ Y p ν).m := by
  refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) ?_
  · simp only [RespData.mass, RespData.h, RespData.rho, clData, remVar, mul_zero, pow_zero,
      mul_one]
    positivity
  · simp only [clData]
    positivity

/-- The one-step expansion of the analytic powers `u_j = 𝒬^j1` (14.6) [wa:triangular] at a node
of the clean path, for `1 ≤ j < J`: with the base step of the hopping matrix at a radius
`ρ' ≤ ρ` and the node bounds of `baseStep_expand`, `u_j` moves by `Δs·j(−u_j + u_{j+1})`, the
first-order noise and the second-order chaos term of the clean continuation of radius `ρ`, up to
`Δs·C_w(1 + log l)ε^{1/3} + C₁V^{A₁}(‖ΔZ‖³ + Δs^{3/2})`. -/
def rowClean_nodeStep (C₀ C₁ A₁ Cw : ℝ) (J l : ℕ) [NeZero l] : Prop :=
  ∀ (E γ Y V ρ ρ' : ℝ) (p p' : (Site l → ℝ) × ℝ) (ν₀ ν₁ : Site l → ℂ),
    0 < γ → 0 < Y → V⁻¹ ≤ γ → γ ≤ V → V⁻¹ ≤ Y → Y ≤ V → (l : ℝ) ^ 2 ≤ V →
    (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ →
    IsUnit (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β).det →
    OpNormLe (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β)⁻¹ C₀ →
    (∀ a, ‖ν₀ a‖ + 1 / (ν₀ a).im ≤ V) →
    (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
      f ⬝ᵥ ((clData E γ Y p ν₀).Lap *ᵥ f)) →
    0 < ρ' → ρ' ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) → ρ' ≤ ρ → p.2 ≤ p'.2 →
    ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ' →
    ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ' →
    (∀ᶠ Z in 𝓝 p.1, (contStep E γ ρ (Z, p.2) ν₀).isSome) →
    contStep E γ ρ p' ν₀ = some ν₁ →
    OpNormLe (analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β) (1 / 4) →
    (∀ x, 1 / 2 ≤ (clData E γ Y p ν₀).y x ∧ (clData E γ Y p ν₀).y x ≤ 3 / 2) →
    (clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m ≤ 1 →
    ∀ j : ℕ, 1 ≤ j → j < J → ∀ x : Site l,
      let F := comparisonNode_fn E γ Y ρ (fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)) ν₀
      let H := comparisonStep_quad F p x x
      let dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)
      ‖((clData E γ Y p' ν₁).Qd ^ j *ᵥ fun _ => 1) x -
          ((clData E γ Y p ν₀).Qd ^ j *ᵥ fun _ => 1) x -
          (((p'.2 - p.2) * j : ℝ) : ℂ) * (-((clData E γ Y p ν₀).Qd ^ j *ᵥ fun _ => 1) x +
            ((clData E γ Y p ν₀).Qd ^ (j + 1) *ᵥ fun _ => 1) x) -
          (∑ y, dZ y * fderiv ℝ (fun Z => F (Z, p.2) x x) p.1 (Pi.single y 1)) -
          ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
            (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
        (p'.2 - p.2) * (Cw * (1 + Real.log l) *
          ((clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m) ^ (1 / 3 : ℝ)) +
        C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ))

/-- The constants of `rowClean_nodeStep`. -/
private theorem rc_node (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (J : ℕ) : ∃ C₁ A₁ Cw : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    0 < Cw ∧ ∀ (l : ℕ) [NeZero l], rowClean_nodeStep C₀ C₁ A₁ Cw J l := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := baseStep_expand C₀ hC₀ J
  obtain ⟨Cd, A, -, -, hbr⟩ := baseStep_branch C₀ hC₀
  obtain ⟨Cj, hCj, hwa⟩ := wa_triangular_coeff'
  refine ⟨C₁, A₁, ∑ i ∈ Finset.range (J + 1), Cj i, hC₁, hA₁,
    Finset.sum_pos (fun i _ => hCj i) ⟨0, by simp⟩, ?_⟩
  intro l _
  unfold rowClean_nodeStep
  intro E γ Y V ρ ρ' p p' ν₀ ν₁ hγ hY hVγ hγV hVY hYV hlV hβV hroot hdet hinvop hcap hgap
    hρ' hρ'le hρρ hs hball hball' hloc hnext hQ4 hy hε j hj hjJ x F H dZ
  have hRS : RealSym (hopping l) := Anderson2D.Probe.realSym_hopping
  -- the node hypotheses of the base step at `H₀ = A`
  have hroot' : IsPositiveRoot (respHam' (hopping l) p.1) E (remVar γ p.2) ν₀ := hroot
  have hinv : InvBound (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p) C₀ := by
    refine (invBound_iff_opNormLe _ C₀ ?_ ?_).mpr ?_
    · simp only [RespData.h, branchData', remVar]
      positivity
    · intro a
      exact hroot.2.2 a
    · have e : analyticQ (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p).G
          (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p).β =
          analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β := by
        change _ = analyticQ (((Y⁻¹ : ℝ) : ℂ) • _) (Y ^ 2 * remVar γ p.2)
        rw [rc_analyticQ_scale hY.ne']
        rfl
      rw [e]
      exact ⟨hdet, hinvop⟩
  have hcap' : FieldCap (branchData' (hopping l) (1 / γ) E γ (fun _ => ν₀) p) V := fun a => hcap a
  -- the branch at radius `ρ'`
  obtain ⟨⟨hUo, -, hUr⟩, hpU, hνp, hstepU, -, -⟩ :=
    hbr l (hopping l) E γ V ρ' p ν₀ hRS hγ hlV hβV hroot' hinv hcap' hρ' hρ'le
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ'} with hUdef
  set ν' : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep (hopping l) E γ ρ' q ν₀).getD 0
    with hν'def
  -- the base branch is the clean continuation where the latter exists
  have hagree : ∀ q ∈ U, ∀ ν : Site l → ℂ, contStep E γ ρ q ν₀ = some ν → ν' q = ν := by
    intro q hq ν hν
    have h1 := hUr q hq
    have h2 := (hstepU q hq).2
    exact rc_contStep_unique hν h1 fun z => (h2 z).trans (by linarith)
  have hp'U : p' ∈ U := by
    change ‖p'.1 - p.1‖ + |p'.2 - p.2| < _
    rw [abs_of_nonneg (sub_nonneg.2 hs)]
    exact hball'
  have hν'1 : ν' p' = ν₁ := hagree p' hp'U ν₁ hnext
  -- the local agreement of the two continuations in the `Z`-slice
  set X : RespData l → Matrix (Site l) (Site l) ℂ := fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)
    with hXdef
  set F' := baseObsFn (hopping l) E γ Y ρ' X ν₀ with hF'def
  have hev : (fun Z => F' (Z, p.2) x x) =ᶠ[𝓝 p.1] (fun Z => F (Z, p.2) x x) := by
    have hc : Continuous fun Z : Site l → ℝ => (Z, p.2) := continuous_id.prodMk continuous_const
    have hU : ∀ᶠ Z in 𝓝 p.1, (Z, p.2) ∈ U :=
      hc.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by simpa using hpU))
    filter_upwards [hU, hloc] with Z hZU hZs
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hZs
    have h1 := hagree (Z, p.2) hZU ν hν
    change X (clData E γ Y (Z, p.2) (ν' (Z, p.2))) x x =
      X (clData E γ Y (Z, p.2) ((contStep E γ ρ (Z, p.2) ν₀).getD 0)) x x
    rw [h1, hν]
    rfl
  have hlin : ∀ y, comparisonStep_lin F' p y x x =
      fderiv ℝ (fun Z => F (Z, p.2) x x) p.1 (Pi.single y 1) := by
    intro y
    simp only [comparisonStep_lin, of_apply]
    rw [hev.fderiv_eq]
  have hquad : comparisonStep_quad F' p x x = H := by
    ext y y'
    simp only [H, comparisonStep_quad, of_apply]
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
  -- the expansion of the base step
  have hX : X ∈ baseObs (l := l) J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hjJ.le, rfl⟩))))
  have hE := hexp l (hopping l) E γ Y V ρ' p p' ν₀ hRS hγ hY hVγ hγV hVY hYV hlV hβV hroot' hinv
    hcap' hgap hρ' hρ'le hs hball X hX x x
  simp only at hE
  rw [← hF'def, hquad] at hE
  have e1 : F' p' x x = ((clData E γ Y p' ν₁).Qd ^ j *ᵥ fun _ => 1) x := by
    change X (clData E γ Y p' (ν' p')) x x = _
    rw [hν'1]
    simp [hXdef]
  have e0j : F' p x x = ((clData E γ Y p ν₀).Qd ^ j *ᵥ fun _ => 1) x := by
    change X (clData E γ Y p (ν' p)) x x = _
    rw [hνp]
    simp [hXdef]
  rw [e1, e0j] at hE
  simp only [hlin] at hE
  -- the drift of `wa_triangular_coeff'` along the base branch
  have hD : baseData (hopping l) E γ Y p (ν' p) = clData E γ Y p ν₀ := by rw [hνp]; rfl
  have hW := hwa l (hopping l) E γ Y ν' U p hRS hγ hY hUo (by
      obtain ⟨⟨-, h, -⟩, -⟩ := hbr l (hopping l) E γ V ρ' p ν₀ hRS hγ hlV hβV hroot' hinv hcap'
        hρ' hρ'le
      exact h) hUr hpU
  simp only [hD] at hW
  obtain ⟨hWd, -⟩ := hW hQ4 hy hε j hj
  have hWdx := hWd x
  simp only [diagonal_apply_eq] at hWdx
  have hgenM : genM γ (fun p' => diagonal ((baseData (hopping l) E γ Y p' (ν' p')).Qd ^ j *ᵥ
      fun _ => 1)) p x x = genM γ F' p x x := rfl
  rw [hgenM] at hWdx
  have hCj : Cj j ≤ ∑ i ∈ Finset.range (J + 1), Cj i :=
    Finset.single_le_sum (fun i _ => (hCj i).le) (Finset.mem_range.2 (by omega))
  have hΔ : 0 ≤ p'.2 - p.2 := sub_nonneg.2 hs
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlog : 0 ≤ 1 + Real.log l := by have := Real.log_nonneg hl1; linarith
  have hεr : 0 ≤ ((clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (rc_eps_nonneg hγ hY) _
  have hsplit : ∀ (A B B' G L Qt : ℂ), A - B - (((p'.2 - p.2) * j : ℝ) : ℂ) * (-B + B') - L - Qt =
      (A - B - ((p'.2 - p.2 : ℝ) : ℂ) * G - L - Qt) +
        ((p'.2 - p.2 : ℝ) : ℂ) * (G - (j : ℂ) * (-B + B')) := by
    intros
    push_cast
    ring
  rw [hsplit _ _ _ (genM γ F' p x x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ]
  have h1 := mul_le_mul_of_nonneg_left hWdx hΔ
  have h2 : Cj j * (1 + Real.log l) * ((clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m) ^
      (1 / 3 : ℝ) ≤ (∑ i ∈ Finset.range (J + 1), Cj i) * (1 + Real.log l) *
      ((clData E γ Y p ν₀).J 0 / (clData E γ Y p ν₀).m) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCj hlog) hεr
  have h3 := mul_le_mul_of_nonneg_left h2 hΔ
  linarith

end Node

/-! ### The triangular system along the clean path -/

section Window

open Filter Topology

section Entry

open scoped Matrix.Norms.L2Operator

/-- `opNorm` is an operator bound. -/
private theorem rc_entry' (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) : ‖M a b‖ ≤ opNorm M := by
  rw [lateSmoothSteps_opNorm_eq]
  exact lateSmoothSteps_entry_le M a b

end Entry

omit [NeZero l] in
/-- A step of the grid is at most its mesh: `s_{i+1} − s_i ≤ δ_g` for `i < n`. -/
private theorem rc_step_le_mesh {n : ℕ} (g : GridNodes n) {i : ℕ} (hi : i < n) :
    gridTime g (i + 1) - gridTime g i ≤ g.mesh := by
  have h := le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
    (Set.finite_range _).bddAbove ⟨i, hi⟩
  simp only [gridTime]
  have e1 : (⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
      (⟨i, hi⟩ : Fin n).succ := by ext; simp; omega
  have e2 : (⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
      (⟨i, hi⟩ : Fin n).castSucc := by ext; simp; omega
  rw [e1, e2]
  exact h

omit [NeZero l] in
/-- The step variance is the drop of the remaining variance: `v_i = γe^{−s_i} − γe^{−s_{i+1}}`. -/
private theorem rc_stepVar {n : ℕ} (g : GridNodes n) (γ : ℝ) {i : ℕ} (hi : i < n) :
    g.stepVarN γ i = remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) := by
  simp only [GridNodes.stepVarN, dite_eq_left hi, GridNodes.stepVar, gridTime]
  congr 3 <;> ext <;> simp <;> omega

/-- `OpNormLe` is monotone in the bound. -/
private theorem rc_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `opNorm ≥ 0`. -/
private theorem rc_opNorm_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ hs => hs.1

/-- `Π₀ ≽ 0`: `f·Π₀f = ∑f² − (∑f)²/N ≥ 0`. -/
private theorem rc_off_nonneg (f : Site l → ℝ) : 0 ≤ f ⬝ᵥ (offConst *ᵥ f) := by
  have hN : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have h1 : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f =
      fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b := by
    funext a
    simp [constProj, mulVec, dotProduct, Finset.mul_sum]
  have e : f ⬝ᵥ (offConst *ᵥ f) = (∑ a, f a ^ 2) - (∑ a, f a) ^ 2 / Fintype.card (Site l) := by
    rw [offConst, sub_mulVec, one_mulVec, dotProduct_sub, h1]
    simp only [dotProduct, ← Finset.sum_mul, sq]
    ring
  rw [e, sub_nonneg, div_le_iff₀ hN]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  rw [Finset.card_univ] at this
  linarith

set_option hygiene false
/-- The data of §13 at node `k` along the grid path. -/
local notation "§D[" k "]" => clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
  ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)

/-- The root at node `k`. -/
local notation "§ν[" k "]" => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0

/-- The state at node `k`. -/
local notation "§P[" k "]" => ((gridX g (1 / 𝔪) k ω, gridTime g k) : (Site l → ℝ) × ℝ)
set_option hygiene true

/-- The node facts on the clean half `[s₀/2, s₀]` of a clean history: the root continues, the node
is good, `P` is stochastic, `1/2 ≤ y ≤ 3/2`, `𝓛 ≽ 𝓛̄_s/2`, `‖ν/Y − m/Y‖_∞ ≤ 1/8`, the inverse
bound, `‖Q‖ ≤ 𝔟^{−d/4000}` and `ε ≤ ε_m`. -/
private theorem rc_nodeFacts {E 𝔪 𝔟 cg Ca Cs Bc ρ C₀ εm : ℝ} {m : ℂ} {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs}
    (hω1 : ω ∈ ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc m g)
    (hT : gridTime g n = dExp * Real.log 𝔟) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (hCs : 0 < Cs)
    (hΔ : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8) (hCa : 0 < Ca) (hCaC : Ca ≤ C₀)
    (hε1 : ∀ s, dExp * Real.log 𝔟 / 2 ≤ s → s ≤ dExp * Real.log 𝔟 →
      Ca * Real.exp (-s) / m.im ^ 2 ≤ εm)
    (hε2 : ∀ s, dExp * Real.log 𝔟 / 2 ≤ s → s ≤ dExp * Real.log 𝔟 →
      envPlus Bc (1 / (1 / 𝔪 * m.im)) m.im (3 * Real.log m.im) s ≤ εm) :
    ∀ i, i ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g i →
      rootPath E (1 / 𝔪) ρ m g ω i = some §ν[i] ∧ comparisonStep_good E 𝔪 cg ρ m g ω i ∧
      0 < §D[i].m ∧ 0 < §D[i].β ∧ (∀ a, 0 < §D[i].y a) ∧ (∀ a, ∑ b, §D[i].P a b = 1) ∧
      (∀ a, 1 / 2 ≤ §D[i].y a ∧ §D[i].y a ≤ 3 / 2) ∧
      LoewnerLe ((1 / 2 : ℝ) • refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) (gridTime g i))
        §D[i].Lap ∧
      (∀ a, ‖§D[i].ν a - m / (m.im : ℂ)‖ ≤ 1 / 8) ∧
      IsUnit (1 - analyticQ §D[i].G §D[i].β).det ∧
      OpNormLe (1 - analyticQ §D[i].G §D[i].β)⁻¹ C₀ ∧
      OpNormLe (analyticQ §D[i].G §D[i].β) (𝔟 ^ (-(dExp / 4000))) ∧
      §D[i].J 0 / §D[i].m ≤ εm := by
  intro i hi hti
  have hdE : (dExp : ℝ) = 1e-10 := rfl
  have htle : gridTime g i ≤ dExp * Real.log 𝔟 := by
    rw [← hT]
    simp only [gridTime]
    exact g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))
  obtain ⟨hLG, hSS, -, -⟩ := hω1
  obtain ⟨hLGn, -, -⟩ := hLG
  have hΔ0 : 0 < Cs * m.im ^ (-(0.15 : ℝ)) := mul_pos hCs (Real.rpow_pos_of_pos hY _)
  have hΔ8 : Cs * m.im ^ (-(0.15 : ℝ)) ≤ 1 / 8 :=
    hΔ.trans (by have := min_le_left 1 cg; linarith only [this])
  obtain ⟨hsome, hsup, hdet, hinv, hlo, hhi, hearly, hlate⟩ := hLGn i hi
  have hL : LateNode E 𝔪 ρ (Cs * m.im ^ (-(0.15 : ℝ))) Bc m g ω i :=
    ⟨hsome, hsup, hlo, hhi, fun h => (hlate h).1⟩
  obtain ⟨hgood, hm0, hβ0, hy0, -, -, hrow, hy1, -, -, -, hLap⟩ :=
    lsm_nodeLate h𝔪 hY hΔ0 hΔ hL
  have hroot : rootPath E (1 / 𝔪) ρ m g ω i = some §ν[i] := by
    obtain ⟨ν', hν'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hν']
    rfl
  have hsup' : ∀ a, ‖§D[i].ν a - m / (m.im : ℂ)‖ ≤ 1 / 8 := by
    intro a
    have h1 : ‖§D[i].ν a - m / (m.im : ℂ)‖ ≤ supNorm (fun x => §D[i].ν x - m / (m.im : ℂ)) :=
      le_ciSup (f := fun x => ‖§D[i].ν x - m / (m.im : ℂ)‖) (Set.finite_range _).bddAbove a
    have h2 := rc_opNorm_nonneg (analyticQ §D[i].G §D[i].β -
      refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) (gridTime g i))
    linarith only [h1, h2, hsup, hΔ8]
  have hti' : (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g i := by rw [← hdE]; exact hti
  obtain ⟨-, -, e, -, -, -, -, -, -, he0, heQ⟩ := hSS i hi hti'
  have hQ : OpNormLe (analyticQ §D[i].G §D[i].β) (𝔟 ^ (-(dExp / 4000))) := by
    refine rc_op_mono (rc_opNorm_nonneg _) ?_ (opNormLe_opNorm _)
    rw [hdE]
    linarith only [he0, heQ]
  have hεi : §D[i].J 0 / §D[i].m ≤ εm := by
    by_cases hs1 : gridTime g i ≤ 3 * Real.log m.im
    · exact (hearly hs1).1.trans (hε1 _ hti htle)
    · exact (hlate (le_of_lt (not_le.mp hs1))).1.trans (hε2 _ hti htle)
  refine ⟨hroot, hgood, hm0, hβ0, hy0, hrow, fun a => ?_, hLap, hsup', hdet,
    rc_op_mono hCa.le hCaC hinv, hQ, hεi⟩
  have := abs_le.1 ((hy1 a).trans hΔ8)
  constructor <;> linarith only [this.1, this.2]

/-- The increments of a step: `0 < v_i ≤ s_{i+1} − s_i` for `γ ≤ 1`, and
`‖X_{i+1} − X_i‖_∞ ≤ v_i^{5/12}` when the draw is at most `v_i^{−1/12}`. -/
private theorem rc_incr {n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {i : ℕ} (hi : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) :
    0 < g.stepVarN γ i ∧ g.stepVarN γ i ≤ gridTime g (i + 1) - gridTime g i ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ g.stepVarN γ i ^ (5 / 12 : ℝ) := by
  have hlt : gridTime g i < gridTime g (i + 1) := by
    simp only [gridTime]
    exact g.strictMono (Fin.mk_lt_mk.2 (by omega))
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have he : Real.exp (-gridTime g (i + 1)) < Real.exp (-gridTime g i) :=
    Real.exp_lt_exp.2 (by linarith only [hlt])
  have hv0 : 0 < g.stepVarN γ i := by
    rw [rc_stepVar g γ hi]
    simp only [remVar]
    nlinarith
  refine ⟨hv0, ?_, ?_⟩
  · rw [rc_stepVar g γ hi]
    simp only [remVar]
    set Δ := gridTime g (i + 1) - gridTime g i with hΔ
    have h2 : 1 - Real.exp (-Δ) ≤ Δ := by
      have := Real.add_one_le_exp (-Δ)
      linarith only [this]
    have h3 : Real.exp (-gridTime g i) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ht0])
    have h4 : 0 ≤ 1 - Real.exp (-Δ) := by
      have := Real.exp_le_one_iff.2 (show -Δ ≤ 0 by linarith only [hlt, hΔ])
      linarith only [this]
    have e : Real.exp (-gridTime g i) * (1 - Real.exp (-Δ)) =
        Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, hΔ]
      ring_nf
    have h1 : Real.exp (-gridTime g i) * (1 - Real.exp (-Δ)) ≤ Δ := by nlinarith
    have h5 : 0 ≤ Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)) := by
      linarith only [he]
    calc γ * Real.exp (-gridTime g i) - γ * Real.exp (-gridTime g (i + 1)) =
        γ * (Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1))) := by ring
      _ ≤ 1 * (Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1))) :=
          mul_le_mul_of_nonneg_right hγ1 h5
      _ ≤ _ := by rw [one_mul, ← e]; exact h1
  · rw [gridX_succ_sub g γ i hi ω]
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have e : g.stepVarN γ i ^ (5 / 12 : ℝ) =
        Real.sqrt (g.stepVarN γ i) * g.stepVarN γ i ^ (-(1 / 12 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)

/-- The node expansion of `rowClean_nodeStep` at a step `i → i + 1` of the clean half, from the
node facts. -/
private theorem rc_stepAt {C₀ C₁ A₁ Cw : ℝ} {J : ℕ} (hN : rowClean_nodeStep C₀ C₁ A₁ Cw J l)
    {E 𝔪 𝔟 cg Cg ρ V ρ' : ℝ} {m : ℂ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n} {ω : GridSpace (Site l) n Ωs}
    (hT : gridTime g n = dExp * Real.log 𝔟)
    (h𝔪1 : 1 ≤ 𝔪) (hY1 : 1 ≤ m.im) (hYV : m.im ≤ V) (h𝔪V : 𝔪 ≤ V)
    (hlV : (l : ℝ) ^ 2 ≤ V) (hβV : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ V)
    (hmV : ‖m‖ + m.im + 2 ≤ V) (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hfg : FreeGapHyp l 𝔪 E m cg Cg)
    (hU0 : LoewnerLe (refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) 0)
      ((((l : ℝ) ^ 2) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)))
    (hgapV : 2 * (((l : ℝ) ^ 2) ^ 2 +
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m)⁻¹ *
        (Real.exp (dExp * Real.log 𝔟) - 1)) ≤ V)
    (hρ' : 0 < ρ') (hρ'1 : ρ' ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ)) (hρ'2 : ρ' ≤ ρ)
    (hmesh1 : g.mesh ≤ 1)
    (hball : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / C₁ * V ^ (-A₁) * ρ')
    (hball' : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ')
    (hbr : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
      comparisonNode_margin E 𝔪 cg m p ν₀ →
      ∀ᶠ Z in 𝓝 p.1, (contStep E (1 / 𝔪) ρ (Z, p.2) ν₀).isSome)
    (h𝔟 : 1 < 𝔟) (hQt : 𝔟 ^ (-(dExp / 4000)) ≤ 1 / 4) {εm : ℝ} (hεm : εm ≤ 1) {i : ℕ}
    (hin : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (hroot : rootPath E (1 / 𝔪) ρ m g ω i = some §ν[i])
    (hgood : comparisonStep_good E 𝔪 cg ρ m g ω i)
    (hy : ∀ a, 1 / 2 ≤ §D[i].y a ∧ §D[i].y a ≤ 3 / 2)
    (hLap : LoewnerLe ((1 / 2 : ℝ) • refL
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) (gridTime g i)) §D[i].Lap)
    (hsup : ∀ a, ‖§D[i].ν a - m / (m.im : ℂ)‖ ≤ 1 / 8)
    (hdet : IsUnit (1 - analyticQ §D[i].G §D[i].β).det)
    (hinv : OpNormLe (1 - analyticQ §D[i].G §D[i].β)⁻¹ C₀)
    (hQ : OpNormLe (analyticQ §D[i].G §D[i].β) (𝔟 ^ (-(dExp / 4000))))
    (hεi : §D[i].J 0 / §D[i].m ≤ εm)
    (hroot1 : rootPath E (1 / 𝔪) ρ m g ω (i + 1) = some §ν[i + 1]) :
    ∀ j : ℕ, 1 ≤ j → j < J → ∀ x : Site l,
      let F := comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1))
        §ν[i]
      let H := comparisonStep_quad F §P[i] x x
      let dZ : Site l → ℂ := fun y => ((§P[i + 1].1 y - §P[i].1 y : ℝ) : ℂ)
      ‖(§D[i + 1].Qd ^ j *ᵥ fun _ => 1) x - (§D[i].Qd ^ j *ᵥ fun _ => 1) x -
          (((§P[i + 1].2 - §P[i].2) * j : ℝ) : ℂ) * (-(§D[i].Qd ^ j *ᵥ fun _ => 1) x +
            (§D[i].Qd ^ (j + 1) *ᵥ fun _ => 1) x) -
          (∑ y, dZ y * fderiv ℝ (fun Z => F (Z, §P[i].2) x x) §P[i].1 (Pi.single y 1)) -
          ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
            (((remVar (1 / 𝔪) §P[i].2 - remVar (1 / 𝔪) §P[i + 1].2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
        (§P[i + 1].2 - §P[i].2) * (Cw * (1 + Real.log l) * (§D[i].J 0 / §D[i].m) ^ (1 / 3 : ℝ)) +
        C₁ * V ^ A₁ * (‖§P[i + 1].1 - §P[i].1‖ ^ 3 + (§P[i + 1].2 - §P[i].2) ^ (3 / 2 : ℝ)) := by
  have h𝔪 : 0 < 𝔪 := by linarith only [h𝔪1]
  have hY : 0 < m.im := by linarith only [hY1]
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪]; exact h𝔪1
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have htle : gridTime g i ≤ dExp * Real.log 𝔟 := by
    rw [← hT]
    simp only [gridTime]
    exact g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))
  have hnext : contStep E (1 / 𝔪) ρ §P[i + 1] §ν[i] = some §ν[i + 1] := by
    have h1 : rootPath E (1 / 𝔪) ρ m g ω (i + 1) =
        (rootPath E (1 / 𝔪) ρ m g ω i).bind (contStep E (1 / 𝔪) ρ §P[i + 1]) := rfl
    rw [hroot, Option.bind_some] at h1
    rw [← h1]
    exact hroot1
  have hmarg := hgood.2
  have hrt : IsPositiveRoot (respHam §P[i].1) E (remVar (1 / 𝔪) §P[i].2) §ν[i] := hmarg.1
  -- the field cap
  have hcap : ∀ a, ‖§ν[i] a‖ + 1 / (§ν[i] a).im ≤ V := by
    intro a
    have h1 : ‖§ν[i] a / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 := hsup a
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h3 : ‖§ν[i] a‖ ≤ ‖m‖ + m.im / 8 := by
      have := norm_le_norm_add_norm_sub' (§ν[i] a) m
      linarith only [this, h1]
    have h4 : 7 * m.im / 8 ≤ (§ν[i] a).im := by
      have h5 : |(§ν[i] a - m).im| ≤ ‖§ν[i] a - m‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im] at h5
      have := (abs_le.1 h5).1
      linarith only [this, h1]
    have h6 : 1 / (§ν[i] a).im ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [h4, hY])]
      linarith only [h4, hY1]
    linarith only [h3, h6, hmV, hY]
  -- the gap of the Laplacian
  have hgap : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
      f ⬝ᵥ ((clData E (1 / 𝔪) m.im §P[i] §ν[i]).Lap *ᵥ f) := by
    have hL0 : (0 : ℝ) < ((l : ℝ) ^ 2) ^ 2 := by
      have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
      positivity
    have hG := refL_gap 𝔪 E m cg Cg (((l : ℝ) ^ 2) ^ 2) (gridTime g i) h𝔪 hY hcg hm hfg hL0
      ht0 hU0
    set c₀ := (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m with hc₀
    have hc₀0 : 0 < c₀ := by
      simp only [hc₀, clData, remVar]
      positivity
    set W := ((l : ℝ) ^ 2) ^ 2 + c₀⁻¹ * (Real.exp (gridTime g i) - 1) with hW
    have hW0 : 0 < W := by
      have : 0 ≤ c₀⁻¹ * (Real.exp (gridTime g i) - 1) :=
        mul_nonneg (inv_pos.2 hc₀0).le (by linarith only [Real.one_le_exp ht0])
      linarith only [this, hL0]
    have hWV : 2 * W ≤ V := by
      refine le_trans ?_ hgapV
      have h1 : Real.exp (gridTime g i) ≤ Real.exp (dExp * Real.log 𝔟) := Real.exp_le_exp.2 htle
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc₀0).le
      have e : c₀⁻¹ * (Real.exp (gridTime g i) - 1) =
          c₀⁻¹ * Real.exp (gridTime g i) - c₀⁻¹ := by ring
      have e' : c₀⁻¹ * (Real.exp (dExp * Real.log 𝔟) - 1) =
          c₀⁻¹ * Real.exp (dExp * Real.log 𝔟) - c₀⁻¹ := by ring
      rw [hW, e, e']
      linarith only [h2]
    intro f
    have h1 := hLap f
    have h2 := hG f
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
    have hq := rc_off_nonneg f
    set q := f ⬝ᵥ (offConst *ᵥ f)
    have hr : 0 ≤ f ⬝ᵥ (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap c₀
        (gridTime g i) *ᵥ f) := le_trans (mul_nonneg (inv_pos.2 hW0).le hq) h2
    have h3 : V⁻¹ * q ≤ (2 * W)⁻¹ * q :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith only [hW0]) hWV) hq
    have h4 : (2 * W)⁻¹ * q = 1 / 2 * (W⁻¹ * q) := by rw [mul_inv]; ring
    linarith only [h1, h2, h3, h4, hr]
  -- the step ball
  obtain ⟨hv0, hvs, hdZ⟩ := rc_incr g ω hγ hγ1 hin hdraw
  have hΔs := rc_step_le_mesh g hin
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hballs : ‖§P[i + 1].1 - §P[i].1‖ + (§P[i + 1].2 - §P[i].2) ≤
      2 * g.mesh ^ (5 / 12 : ℝ) := by
    have h2 : g.stepVarN (1 / 𝔪) i ^ (5 / 12 : ℝ) ≤ g.mesh ^ (5 / 12 : ℝ) :=
      Real.rpow_le_rpow hv0.le (hvs.trans hΔs) (by norm_num)
    have h3 : gridTime g (i + 1) - gridTime g i ≤ g.mesh ^ (5 / 12 : ℝ) := by
      refine hΔs.trans ?_
      calc g.mesh = g.mesh ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ g.mesh ^ (5 / 12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hmesh0 hmesh1 (by norm_num) (by norm_num)
    change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) ≤ _
    linarith only [hdZ, h2, h3]
  have hβV' : (remVar (1 / 𝔪) §P[i].2)⁻¹ ≤ V := by
    change (1 / 𝔪 * Real.exp (-gridTime g i))⁻¹ ≤ V
    rw [mul_inv, Real.exp_neg, inv_inv, one_div, inv_inv]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 htle) h𝔪.le) hβV
  have hVγ : V⁻¹ ≤ 1 / 𝔪 := by
    rw [one_div]
    exact inv_anti₀ h𝔪 h𝔪V
  have hγV : 1 / 𝔪 ≤ V := by linarith only [hγ1, h𝔪1, h𝔪V]
  have hVY : V⁻¹ ≤ m.im := (inv_le_one_of_one_le₀ hV1).trans hY1
  have hstp : §P[i].2 ≤ §P[i + 1].2 := stb_time_mono g (Nat.le_succ i)
  exact hN E (1 / 𝔪) m.im V ρ ρ' §P[i] §P[i + 1] §ν[i] §ν[i + 1] hγ hY hVγ hγV hVY hYV hlV
    hβV' hrt hdet hinv hcap hgap hρ' hρ'1 hρ'2 hstp
    (lt_of_le_of_lt hballs hball) (lt_of_le_of_lt hballs hball')
    (hbr §P[i] §ν[i] ht0 htle hmarg) hnext
    (rc_op_mono (Real.rpow_nonneg (by linarith only [h𝔟]) _) hQt hQ) hy
    (hεi.trans hεm)

/-- The noise of one step: the summand at `(x, x)` of the primitive test of `diag(𝒬^j1)` and of
its chaos test is the first- and second-order part of the expansion of (14.6) [wa:triangular]
along the step `i → i + 1`, at a node that is good for both tests. -/
private theorem rc_noise {E 𝔪 cg ρ : ℝ} {m : ℂ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {g : GridNodes n} {ω : GridSpace (Site l) n Ωs} (h𝔪 : 0 < 𝔪) {i : ℕ} (hin : i < n) (j : ℕ)
    (x : Site l) (goodS : ℕ → Prop) (hgS : goodS i) (hgood : comparisonStep_good E 𝔪 cg ρ m g ω i) :
    let X : RespData l → Matrix (Site l) (Site l) ℂ := fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)
    let F := comparisonNode_fn E (1 / 𝔪) m.im ρ X §ν[i]
    let H := comparisonStep_quad F §P[i] x x
    let dZ : Site l → ℂ := fun y => ((§P[i + 1].1 y - §P[i].1 y : ℝ) : ℂ)
    let w : Site l → ℂ := fun y => ((drawAt ω i y : ℝ) : ℂ)
    regPrimitive g (1 / 𝔪) goodS (fun k Z => diagonal ((clData E (1 / 𝔪) m.im (Z, gridTime g k)
        (localRoot E (1 / 𝔪) ρ (gridTime g k) §ν[k] Z)).Qd ^ j *ᵥ fun _ => 1)) ω i (i + 1) x x +
      ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        (w ⬝ᵥ (comparisonStep_quadProc E 𝔪 cg ρ m g X i x x ω *ᵥ w) -
          (comparisonStep_quadProc E 𝔪 cg ρ m g X i x x ω).trace) =
      (∑ y, dZ y * fderiv ℝ (fun Z => F (Z, §P[i].2) x x) §P[i].1 (Pi.single y 1)) +
        ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
          (((remVar (1 / 𝔪) §P[i].2 - remVar (1 / 𝔪) §P[i + 1].2) / 2 : ℝ) : ℂ) * H.trace) := by
  intro X F H dZ w
  set v := g.stepVarN (1 / 𝔪) i with hv
  have hv0 : 0 ≤ v := by
    rw [hv, rc_stepVar g _ hin]
    simp only [remVar]
    have : Real.exp (-gridTime g (i + 1)) ≤ Real.exp (-gridTime g i) :=
      Real.exp_le_exp.2 (neg_le_neg (stb_time_mono g (Nat.le_succ i)))
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / 𝔪 by positivity)
    linarith only [this]
  have hdZ : dZ = ((Real.sqrt v : ℝ) : ℂ) • w := by
    funext y
    have h := congrFun (gridX_succ_sub g (1 / 𝔪) i hin ω) y
    simp only [Pi.sub_apply] at h
    simp only [dZ, w, Pi.smul_apply, smul_eq_mul]
    change ((gridX g (1 / 𝔪) (i + 1) ω y - gridX g (1 / 𝔪) i ω y : ℝ) : ℂ) = _
    rw [h]
    push_cast
    ring
  have hrem : remVar (1 / 𝔪) §P[i].2 - remVar (1 / 𝔪) §P[i + 1].2 = v := by
    rw [hv, rc_stepVar g _ hin]
  have hQ : comparisonStep_quadProc E 𝔪 cg ρ m g X i x x ω = H := by
    simp only [comparisonStep_quadProc, ite_eq_left hgood]
    rfl
  have hR : regPrimitive g (1 / 𝔪) goodS (fun k Z => diagonal ((clData E (1 / 𝔪) m.im
      (Z, gridTime g k) (localRoot E (1 / 𝔪) ρ (gridTime g k) §ν[k] Z)).Qd ^ j *ᵥ
        fun _ => 1)) ω i (i + 1) x x =
      ((Real.sqrt v : ℝ) : ℂ) * ∑ y, w y * fderiv ℝ (fun Z => F (Z, §P[i].2) x x) §P[i].1
        (Pi.single y 1) := by
    simp only [regPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, ite_eq_left hgS]
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rfl
  rw [hR, hQ, hrem, hdZ]
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_smul, dotProduct_smul, smul_dotProduct]
  have hs : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = ((v : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  rw [← mul_assoc ((Real.sqrt v : ℝ) : ℂ) ((Real.sqrt v : ℝ) : ℂ), hs]
  push_cast
  ring

/-- The remainder of a step: for `0 < v ≤ Δ ≤ M ≤ 1` and `0 ≤ z ≤ v^{5/12}`,
`z³ + Δ^{3/2} ≤ 2ΔM^{1/4}`. -/
private theorem rc_rem {v Δ M z : ℝ} (hv : 0 < v) (hvΔ : v ≤ Δ) (hΔM : Δ ≤ M) (hM : M ≤ 1)
    (hz0 : 0 ≤ z) (hz : z ≤ v ^ (5 / 12 : ℝ)) :
    z ^ 3 + Δ ^ (3 / 2 : ℝ) ≤ 2 * Δ * M ^ (1 / 4 : ℝ) := by
  have hΔ : 0 < Δ := hv.trans_le hvΔ
  have hM0 : 0 < M := hΔ.trans_le hΔM
  have h1 : z ^ 3 ≤ v * v ^ (1 / 4 : ℝ) := by
    calc z ^ 3 ≤ (v ^ (5 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ hz0 hz 3
      _ = v * v ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
        have e : v * v ^ (1 / 4 : ℝ) = v ^ ((1 : ℝ) + 1 / 4) := by
          rw [Real.rpow_add hv, Real.rpow_one]
        rw [e]
        norm_num
  have h2 : v * v ^ (1 / 4 : ℝ) ≤ Δ * M ^ (1 / 4 : ℝ) :=
    mul_le_mul hvΔ (Real.rpow_le_rpow hv.le (hvΔ.trans hΔM) (by norm_num))
      (Real.rpow_nonneg hv.le _) hΔ.le
  have h3 : Δ ^ (3 / 2 : ℝ) ≤ Δ * M ^ (1 / 4 : ℝ) := by
    have e : Δ ^ (3 / 2 : ℝ) = Δ * Δ ^ (1 / 2 : ℝ) := by
      have e' : Δ * Δ ^ (1 / 2 : ℝ) = Δ ^ ((1 : ℝ) + 1 / 2) := by
        rw [Real.rpow_add hΔ, Real.rpow_one]
      rw [e']
      norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hΔ.le
    calc Δ ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hΔ.le hΔM (by norm_num)
      _ ≤ M ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hM0.le hM (by norm_num) (by norm_num)
  linarith only [h1, h2, h3]

/-- The clean triangular system of §14.1 along the clean path of a grid that ends at `s₀`, with
the node bounds as hypotheses: on the clean event with the start and clean tests, solving
(14.6) [wa:triangular] from `s₀/2` gives `‖𝒬^j1‖_∞ ≤ 𝔟^{−d/150}` at the last node. -/
private theorem rc_window {C₀ C₁ A₁ Cw : ℝ} {J jmax : ℕ}
    (hN : rowClean_nodeStep C₀ C₁ A₁ Cw J l)
    {E 𝔪 𝔟 cg Cg Ca Cs Bc ρ V ρ' εm : ℝ} {m : ℂ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n} {ω : GridSpace (Site l) n Ωs}
    (hω1 : ω ∈ ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc m g)
    (hω2 : ω ∈ startTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ jmax m g)
    (hω3 : ω ∈ cleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ jmax m g)
    (hT : gridTime g n = dExp * Real.log 𝔟)
    (h𝔪1 : 1 ≤ 𝔪) (h𝔟 : 1 < 𝔟) (hY1 : 1 ≤ m.im) (hYV : m.im ≤ V) (h𝔪V : 𝔪 ≤ V)
    (hlV : (l : ℝ) ^ 2 ≤ V) (hβV : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ V)
    (hmV : ‖m‖ + m.im + 2 ≤ V) (hCs : 0 < Cs) (hcg : 0 < cg)
    (hΔ : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8)
    (hm : FreeRoot l E (1 / 𝔪) m) (hfg : FreeGapHyp l 𝔪 E m cg Cg)
    (hU0 : LoewnerLe (refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) 0)
      ((((l : ℝ) ^ 2) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)))
    (hgapV : 2 * (((l : ℝ) ^ 2) ^ 2 +
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m)⁻¹ *
        (Real.exp (dExp * Real.log 𝔟) - 1)) ≤ V)
    (hC₁ : 1 ≤ C₁) (hCw : 0 < Cw) (hCa : 0 < Ca) (hCaC : Ca ≤ C₀)
    (hρ' : 0 < ρ') (hρ'1 : ρ' ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ)) (hρ'2 : ρ' ≤ ρ)
    (hmesh1 : g.mesh ≤ 1)
    (hball : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / C₁ * V ^ (-A₁) * ρ')
    (hball' : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ')
    (hbr : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
      comparisonNode_margin E 𝔪 cg m p ν₀ →
      ∀ᶠ Z in 𝓝 p.1, (contStep E (1 / 𝔪) ρ (Z, p.2) ν₀).isSome)
    (hQt : 𝔟 ^ (-(dExp / 4000)) ≤ 1 / 4)
    (hε1 : ∀ s, dExp * Real.log 𝔟 / 2 ≤ s → s ≤ dExp * Real.log 𝔟 →
      Ca * Real.exp (-s) / m.im ^ 2 ≤ εm)
    (hε2 : ∀ s, dExp * Real.log 𝔟 / 2 ≤ s → s ≤ dExp * Real.log 𝔟 →
      envPlus Bc (1 / (1 / 𝔪 * m.im)) m.im (3 * Real.log m.im) s ≤ εm)
    (hεm : εm ≤ 1) (hJm : J ≤ jmax) (hJmesh : (J : ℝ) * g.mesh ≤ 1)
    (hexpm : Real.exp (g.mesh / 2) ≤ 2)
    (hfin : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) + 3 * l * (𝔟 ^ (-(dExp / 4000))) ^ J +
      J * (2 * (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) +
        (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ)) +
          2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟))) ≤
        𝔟 ^ (-(dExp / 150))) :
    ∀ j : ℕ, 1 ≤ j → ∀ x : Site l, ‖(§D[n].Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)) := by
  intro j hj x
  have h𝔪 : 0 < 𝔪 := by linarith only [h𝔪1]
  have hY : 0 < m.im := by linarith only [hY1]
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟
  have hs₀0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) hlog𝔟
  have hNF := rc_nodeFacts (C₀ := C₀) (εm := εm) hω1 hT h𝔪 hY hCs hΔ hCa hCaC hε1 hε2
  obtain ⟨-, hst⟩ := hω2
  obtain ⟨hdraw, hchaos⟩ := hω3
  have htmono : ∀ a b : ℕ, a ≤ b → gridTime g a ≤ gridTime g b := fun a b h => stb_time_mono g h
  have ht0 : ∀ i, 0 ≤ gridTime g i := fun i => stb_time_nonneg g i
  -- the start of the clean half
  classical
  have hex : ∃ i, dExp * Real.log 𝔟 / 2 ≤ gridTime g i :=
    ⟨n, by rw [hT]; linarith only [hs₀0]⟩
  set i₀ := Nat.find hex with hi₀def
  have hi₀ : dExp * Real.log 𝔟 / 2 ≤ gridTime g i₀ := Nat.find_spec hex
  have hi₀n : i₀ ≤ n := Nat.find_min' hex (by rw [hT]; linarith only [hs₀0])
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hti₀ : gridTime g i₀ ≤ dExp * Real.log 𝔟 / 2 + g.mesh := by
    rcases Nat.eq_zero_or_pos i₀ with h0 | h0
    · rw [h0]
      have : gridTime g 0 = 0 := by simp [gridTime, g.time_zero]
      rw [this]
      linarith only [hs₀0, hmesh0]
    · have hlt : i₀ - 1 < i₀ := by omega
      have h1 : ¬ dExp * Real.log 𝔟 / 2 ≤ gridTime g (i₀ - 1) := Nat.find_min hex hlt
      have h2 := rc_step_le_mesh g (i := i₀ - 1) (by omega)
      rw [show i₀ - 1 + 1 = i₀ by omega] at h2
      linarith only [h1, h2]
  have hwin : ∀ i, i₀ ≤ i → dExp * Real.log 𝔟 / 2 ≤ gridTime g i :=
    fun i hi => hi₀.trans (htmono _ _ hi)
  -- the dimension bound
  set t := 𝔟 ^ (-(dExp / 4000)) with htdef
  have ht0' : 0 ≤ t := Real.rpow_nonneg (by linarith only [h𝔟]) _
  have hdim : ∀ i, i ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g i → ∀ k, J ≤ k →
      ‖(§D[i].Qd ^ k *ᵥ fun _ => 1) x‖ ≤ 3 * l * t ^ J := by
    intro i hi hti k hk
    obtain ⟨-, -, -, -, -, -, hy, -, -, -, -, hQ, -⟩ := hNF i hi hti
    refine (rowClean_pow_dim _ ht0' hQ hy k x).trans ?_
    have : t ^ k ≤ t ^ J := pow_le_pow_of_le_one ht0' (by linarith only [hQt]) hk
    have hl0 : (0 : ℝ) ≤ 3 * l := by positivity
    exact mul_le_mul_of_nonneg_left this hl0
  -- the nonnegative pieces of the final bound
  set η := 𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hηdef
  have hη : 0 ≤ η := add_nonneg (Real.rpow_nonneg (by linarith only [h𝔟]) _)
    (Real.rpow_nonneg (by positivity) _)
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hεm0 : 0 ≤ εm := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
      hNF n le_rfl (by rw [hT]; linarith only [hs₀0])
    exact (rc_eps_nonneg (by positivity) hY).trans h
  set K₀ := Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ) + 2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)
    with hK₀
  have hV0 : 0 < V := by linarith only [h𝔪1, h𝔪V]
  have hK₀0 : 0 ≤ K₀ := by
    have := Real.rpow_nonneg hεm0 (1 / 3 : ℝ)
    have := Real.rpow_nonneg hmesh0 (1 / 4 : ℝ)
    have := Real.rpow_nonneg hV0.le A₁
    positivity
  set R := dExp * Real.log 𝔟 * K₀ with hRdef
  have hR0 : 0 ≤ R := mul_nonneg hs₀0.le hK₀0
  have hfin' : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) + 3 * l * t ^ J + J * (2 * η + R) ≤
      𝔟 ^ (-(dExp / 150)) := by
    convert hfin using 3
    rw [hRdef, hK₀]
    ring
  have hp1 : 0 ≤ 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
  have hp3 : 0 ≤ (J : ℝ) * (2 * η + R) := by positivity
  by_cases hjJ : J ≤ j
  · have := hdim n le_rfl (by rw [hT]; linarith only [hs₀0]) j hjJ
    linarith only [this, hfin', hp1, hp3]
  push Not at hjJ
  -- the good set of the primitive tests
  set goodS : ℕ → Prop := fun i => (rootPath E (1 / 𝔪) ρ m g ω i).isSome ∧
    opNorm (analyticQ §D[i].G §D[i].β) < 1 with hgoodS
  set Fj : ℕ → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun j k Z =>
    diagonal ((clData E (1 / 𝔪) m.im (Z, gridTime g k)
      (localRoot E (1 / 𝔪) ρ (gridTime g k) §ν[k] Z)).Qd ^ j *ᵥ fun _ => 1) with hFj
  set Xj : ℕ → RespData l → Matrix (Site l) (Site l) ℂ := fun j d =>
    diagonal (d.Qd ^ j *ᵥ fun _ => 1) with hXj
  set nn : ℕ → ℕ → ℂ := fun j k =>
    regPrimitive g (1 / 𝔪) goodS (Fj j) ω k (k + 1) x x +
      ((g.stepVarN (1 / 𝔪) k / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω k y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω *ᵥ
            fun y => ((drawAt ω k y : ℝ) : ℂ)) -
          (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω).trace) with hnn
  have hgS : ∀ i, i ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g i → goodS i := by
    intro i hi hti
    obtain ⟨hroot, -, -, -, -, -, -, -, -, -, -, hQ, -⟩ := hNF i hi hti
    refine ⟨by rw [hroot]; rfl, ?_⟩
    have : opNorm (analyticQ §D[i].G §D[i].β) ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0', hQ⟩
    linarith only [this, hQt]
  -- the partial sums of the noise
  have hNs : ∀ j, 1 ≤ j → j < J → ∀ i, i₀ ≤ i → i ≤ n →
      ‖∑ k ∈ Finset.Ico i₀ i, nn j k‖ ≤ η := by
    intro j hj hjJ i hi hin
    have hsplit : ∀ k₁ k₂, regPrimitive g (1 / 𝔪) goodS (Fj j) ω k₁ k₂ =
        ∑ k ∈ Finset.Ico k₁ k₂, regPrimitive g (1 / 𝔪) goodS (Fj j) ω k (k + 1) := by
      intro k₁ k₂
      simp only [regPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton]
    have e : ∑ k ∈ Finset.Ico i₀ i, nn j k =
        regPrimitive g (1 / 𝔪) goodS (Fj j) ω i₀ i x x +
          ∑ k ∈ Finset.Ico i₀ i, ((g.stepVarN (1 / 𝔪) k / 2 : ℝ) : ℂ) *
            ((fun y => ((drawAt ω k y : ℝ) : ℂ)) ⬝ᵥ
              (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω *ᵥ
                fun y => ((drawAt ω k y : ℝ) : ℂ)) -
              (comparisonStep_quadProc E 𝔪 cg ρ m g (Xj j) k x x ω).trace) := by
      rw [hsplit, Matrix.sum_apply, ← Finset.sum_add_distrib]
    rw [e]
    have h1 : opNorm (regPrimitive g (1 / 𝔪) goodS (Fj j) ω i₀ i) ≤ 𝔟 ^ (-(dExp / 100)) :=
      hst j hj (by omega) i₀ i hi hin hi₀
    have hX : Xj j ∈ cleanObs (l := l) jmax := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine List.mem_append_right _ (List.mem_map.2 ⟨j', List.mem_range.2 (by omega), rfl⟩)
    have h2 := hchaos (Xj j) hX i₀ i hi hin hi₀ x x
    have h3 := rc_entry' (regPrimitive g (1 / 𝔪) goodS (Fj j) ω i₀ i) x x
    exact (norm_add_le _ _).trans (by rw [hηdef]; linarith only [h1, h2, h3])
  -- one step
  have hstep : ∀ j, 1 ≤ j → j < J → ∀ i, i₀ ≤ i → i < n →
      ‖(§D[i + 1].Qd ^ j *ᵥ fun _ => 1) x - (§D[i].Qd ^ j *ᵥ fun _ => 1) x -
        (((gridTime g (i + 1) - gridTime g i) * j : ℝ) : ℂ) *
          (-(§D[i].Qd ^ j *ᵥ fun _ => 1) x + (§D[i].Qd ^ (j + 1) *ᵥ fun _ => 1) x) - nn j i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * K₀ := by
    intro j hj hjJ i hi hin
    obtain ⟨hroot, hgood, -, -, -, -, hy, hLap, hsup, hdet, hinv, hQ, hεi⟩ :=
      hNF i hin.le (hwin i hi)
    obtain ⟨hroot1, -⟩ := hNF (i + 1) hin (hwin (i + 1) (by omega))
    have hE := rc_stepAt hN hT h𝔪1 hY1 hYV h𝔪V hlV hβV hmV hcg hm hfg hU0 hgapV hρ' hρ'1 hρ'2
      hmesh1 hball hball' hbr h𝔟 hQt hεm hin (hdraw i hin) hroot hgood hy hLap hsup hdet hinv hQ
      hεi hroot1 j hj hjJ x
    have hn := rc_noise (E := E) (cg := cg) (ρ := ρ) (m := m) (ω := ω) h𝔪 hin j x goodS
      (hgS i hin.le (hwin i hi)) hgood
    simp only at hE hn
    have hn' : nn j i = _ := hn
    rw [hn', ← sub_sub]
    refine hE.trans ?_
    -- the remainder
    obtain ⟨hv0, hvs, hdZ⟩ := rc_incr g ω (by positivity) (by rw [div_le_one h𝔪]; exact h𝔪1) hin
      (hdraw i hin)
    have hΔs := rc_step_le_mesh g hin
    have hrem := rc_rem hv0 hvs hΔs hmesh1 (norm_nonneg _) hdZ
    have hε3 : ((clData E (1 / 𝔪) m.im §P[i] §ν[i]).J 0 /
        (clData E (1 / 𝔪) m.im §P[i] §ν[i]).m) ^ (1 / 3 : ℝ) ≤ εm ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (rc_eps_nonneg (by positivity) hY) hεi (by norm_num)
    have hstep0 : 0 ≤ gridTime g (i + 1) - gridTime g i := by
      linarith only [htmono i (i + 1) (by omega)]
    have hCV : 0 ≤ C₁ * V ^ A₁ := mul_nonneg (by linarith only [hC₁]) (Real.rpow_nonneg hV0.le _)
    have hcw : 0 ≤ Cw * (1 + Real.log l) := mul_nonneg hCw.le (by linarith only [hlogl])
    have h1 := mul_le_mul_of_nonneg_left hε3 hcw
    have h2 := mul_le_mul_of_nonneg_left h1 hstep0
    have h3 := mul_le_mul_of_nonneg_left hrem hCV
    change _ ≤ (gridTime g (i + 1) - gridTime g i) *
      (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ) + 2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ))
    change (gridTime g (i + 1) - gridTime g i) * (Cw * (1 + Real.log l) * _) +
      C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤ _
    nlinarith only [h2, h3]
  -- the Duhamel bound
  have hΔ' : ∀ i, i₀ ≤ i → i < n → 0 ≤ gridTime g (i + 1) - gridTime g i ∧
      (J : ℝ) * (gridTime g (i + 1) - gridTime g i) ≤ 1 := by
    intro i _ hin
    have h1 := rc_step_le_mesh g hin
    have h0 : 0 ≤ gridTime g (i + 1) - gridTime g i := by
      linarith only [htmono i (i + 1) (by omega)]
    refine ⟨h0, le_trans ?_ hJmesh⟩
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J)
  have hRs : ∀ j, 1 ≤ j → j < J →
      ∑ k ∈ Finset.Ico i₀ n, (gridTime g (k + 1) - gridTime g k) * K₀ ≤ R := by
    intro _ _ _
    have e := Finset.sum_range_sub (fun k => gridTime g (i₀ + k)) (n - i₀)
    simp only [← add_assoc] at e
    rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range, e]
    rw [show i₀ + (n - i₀) = n by omega, add_zero, hT, hRdef]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht0 i₀]) hK₀0
  have h0 : ∀ j, 1 ≤ j → j < J → ‖(§D[i₀].Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 1 := by
    intro j _ _
    obtain ⟨-, -, hm0, hβ0, hy0, hrow, -⟩ := hNF i₀ hi₀n hi₀
    exact rowClean_pow_le_one _ hβ0 hm0 hy0 hrow j x
  have hb : ∀ i, i₀ ≤ i → i ≤ n → ‖(§D[i].Qd ^ J *ᵥ fun _ => 1) x‖ ≤ 3 * l * t ^ J :=
    fun i hi hin => hdim i hin (hwin i hi) J le_rfl
  have key := rowClean_duhamel J i₀ n hi₀n (gridTime g) (fun j i => (§D[i].Qd ^ j *ᵥ fun _ => 1) x)
    nn (fun _ i => (gridTime g (i + 1) - gridTime g i) * K₀) η (3 * l * t ^ J) R hΔ' hstep hNs
    hRs h0 hb hη hR0 j hj hjJ.le
  -- the decay from `s₀/2`
  have hexp : Real.exp (-(gridTime g n - gridTime g i₀) / 2) ≤ 2 * 𝔟 ^ (-(dExp / 4)) := by
    have e : 𝔟 ^ (-(dExp / 4)) = Real.exp (-(dExp * Real.log 𝔟) / 4) := by
      rw [Real.rpow_def_of_pos (by linarith only [h𝔟])]
      ring_nf
    rw [e, hT]
    calc Real.exp (-(dExp * Real.log 𝔟 - gridTime g i₀) / 2) ≤
        Real.exp (-(dExp * Real.log 𝔟) / 4 + g.mesh / 2) :=
          Real.exp_le_exp.2 (by linarith only [hti₀])
      _ = Real.exp (g.mesh / 2) * Real.exp (-(dExp * Real.log 𝔟) / 4) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 2 * Real.exp (-(dExp * Real.log 𝔟) / 4) :=
          mul_le_mul_of_nonneg_right hexpm (Real.exp_pos _).le
  have h2J : (0 : ℝ) ≤ 2 ^ J := by positivity
  have := mul_le_mul_of_nonneg_left hexp h2J
  linarith only [key, this, hfin']

end Window

/-! ### Large `𝔟` -/

section Large

open Filter Topology

/-- `K(1 + log b)³b^{−δ} ≤ 1` for large `b`. -/
private theorem rc_ev {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, K * (1 + Real.log b) ^ 3 * b ^ (-δ) ≤ 1 := by
  set c := (1 + 6 / δ) ^ 3 * K + 1 with hc
  have hc0 : 0 < c := by positivity
  have h1 := (tendsto_rpow_neg_atTop (show 0 < δ / 2 by linarith)).eventually
    (ge_mem_nhds (show (0 : ℝ) < c⁻¹ by positivity))
  filter_upwards [h1, eventually_ge_atTop 1] with b hb hb1
  have hb0 : 0 < b := by linarith
  have hlog : Real.log b ≤ b ^ (δ / 6) / (δ / 6) := Real.log_le_rpow_div hb0.le (by positivity)
  have hp : 1 ≤ b ^ (δ / 6) := Real.one_le_rpow hb1 (by positivity)
  have hl0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  have e6 : b ^ (δ / 6) / (δ / 6) = 6 / δ * b ^ (δ / 6) := by field_simp
  have h2 : 1 + Real.log b ≤ (1 + 6 / δ) * b ^ (δ / 6) := by
    rw [e6] at hlog
    nlinarith
  have h3 : (1 + Real.log b) ^ 3 ≤ (1 + 6 / δ) ^ 3 * b ^ (δ / 2) := by
    calc (1 + Real.log b) ^ 3 ≤ ((1 + 6 / δ) * b ^ (δ / 6)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) h2 3
      _ = (1 + 6 / δ) ^ 3 * (b ^ (δ / 6)) ^ 3 := mul_pow _ _ _
      _ = _ := by
          rw [← Real.rpow_natCast (b ^ (δ / 6)), ← Real.rpow_mul hb0.le]
          congr 2
          push_cast
          ring
  have e : b ^ (δ / 2) * b ^ (-δ) = b ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hb0]
    ring_nf
  have hK3 : 0 ≤ (1 + 6 / δ) ^ 3 * K := by positivity
  calc K * (1 + Real.log b) ^ 3 * b ^ (-δ) ≤ K * ((1 + 6 / δ) ^ 3 * b ^ (δ / 2)) * b ^ (-δ) := by
        gcongr
    _ = (1 + 6 / δ) ^ 3 * K * b ^ (-(δ / 2)) := by rw [← e]; ring
    _ ≤ (1 + 6 / δ) ^ 3 * K * c⁻¹ := mul_le_mul_of_nonneg_left hb hK3
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hc0]
        linarith

/-- From `6K(1 + log b)³b^{−(γ−β)} ≤ 1`: `K(1 + log b)³b^{−γ} ≤ b^{−β}/6`. -/
private theorem rc_piece {K γ β b : ℝ} (hb : 0 < b)
    (h : 6 * K * (1 + Real.log b) ^ 3 * b ^ (-(γ - β)) ≤ 1) :
    K * (1 + Real.log b) ^ 3 * b ^ (-γ) ≤ b ^ (-β) / 6 := by
  have e : b ^ (-γ) = b ^ (-β) * b ^ (-(γ - β)) := by
    rw [← Real.rpow_add hb]
    ring_nf
  have hp : 0 ≤ b ^ (-β) := (Real.rpow_pos_of_pos hb _).le
  rw [e]
  have : b ^ (-β) * (6 * K * (1 + Real.log b) ^ 3 * b ^ (-(γ - β))) ≤ b ^ (-β) * 1 :=
    mul_le_mul_of_nonneg_left h hp
  linarith

/-- `2L^{−e} < K⁻¹L^{−f}` for `L > 2K`, `L ≥ 1` and `e ≥ f + 1`. -/
private theorem rc_small {L K e f : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hKL : 2 * K < L)
    (hef : f + 1 ≤ e) : 2 * L ^ (-e) < K⁻¹ * L ^ (-f) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (-e) ≤ L ^ (-(f + 1)) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e1 : L ^ (-(f + 1)) = L ^ (-f) * L⁻¹ := by
    rw [neg_add, Real.rpow_add hL0, Real.rpow_neg_one]
  have hp : 0 < L ^ (-f) := Real.rpow_pos_of_pos hL0 _
  have h2 : 2 * L⁻¹ < K⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hL0, inv_mul_eq_div, lt_div_iff₀ hK]
    linarith
  calc 2 * L ^ (-e) ≤ 2 * (L ^ (-f) * L⁻¹) := by rw [← e1]; linarith
    _ = L ^ (-f) * (2 * L⁻¹) := by ring
    _ < L ^ (-f) * K⁻¹ := mul_lt_mul_of_pos_left h2 hp
    _ = _ := by ring

end Large

/-! ### The clean half on a grid that ends at `s₀` -/

/-- The clean triangular integration on a grid whose last node is `s₀ = d log 𝔟`: on the clean
event with the start tests and the clean tests, `‖𝒬^j1‖_∞ ≤ 𝔟^{−d/150}` at the last node for every
`j ≥ 1` (§14.1, after (14.6) [wa:triangular]). -/
private theorem rc_core (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (_hCg : 0 < Cg) :
    ∀ B₀ Ab aρ : ℝ, 31 ≤ B₀ → 1 ≤ Ab → 19 ≤ aρ →
    ∃ jstar : ℕ, ∀ Ca Cs Bc : ℝ, 0 < Ca → 0 < Cs → 0 < Bc → ∀ jmax : ℕ, jstar ≤ jmax →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag → gridTime g n = dExp * Real.log 𝔟 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ ω : GridSpace (Site l) n Ωs,
      ω ∈ ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc m g →
      ω ∈ startTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ jmax m g →
      ω ∈ cleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ jmax m g →
      ∀ j : ℕ, 1 ≤ j → ∀ x : Site l,
        ‖((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) n ω, gridTime g n)
          ((rootPath E (1 / 𝔪) ρ m g ω n).getD 0)).Qd ^ j *ᵥ fun _ => 1) x‖ ≤
          𝔟 ^ (-(dExp / 150)) := by
  intro B₀ Ab aρ hB₀ hAb haρ
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hd1 : (dExp : ℝ) ≤ 1 := by norm_num [dExp]
  set AB := Ab * (B₀ + 1) with hABdef
  have hAB : 1 ≤ AB := by nlinarith
  set J : ℕ := ⌈4000 * (AB + 1) / dExp⌉₊ + 2 with hJdef
  refine ⟨J, ?_⟩
  intro Ca Cs Bc hCa hCs hBc jmax hJm
  set C₀ := max Ca 1 with hC₀def
  have hC₀ : 1 ≤ C₀ := le_max_right _ _
  obtain ⟨C₁, A₁, Cw, hC₁, hA₁, hCw, hNode⟩ := rc_node C₀ hC₀ J
  set Ag := 12 * (2 * A₁ + aρ + 40) with hAgdef
  set β : ℝ := dExp / 150 with hβdef
  set Kε := Ca + 2 * Bc * Ab + 4 with hKε
  have hKε0 : 0 < Kε := by positivity
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  -- the conditions for large `𝔟`
  have hE := (rc_ev (K := 6 * 2 ^ (J + 1)) (δ := dExp / 4 - β) (by positivity)
      (by rw [hβdef]; linarith)).and <|
    (rc_ev (K := 6 * 3) (δ := 1 - β) (by norm_num) (by rw [hβdef]; linarith)).and <|
    (rc_ev (K := 6 * (2 * J)) (δ := dExp / 100 - β) (by positivity)
      (by rw [hβdef]; linarith)).and <|
    (rc_ev (K := 6 * (4 * J)) (δ := 1 - β) (by positivity) (by rw [hβdef]; linarith)).and <|
    (rc_ev (K := 6 * (J * Cw * AB * Kε ^ (1 / 3 : ℝ))) (δ := dExp / 24 - β)
      (by have := Real.rpow_nonneg hKε0.le (1 / 3 : ℝ); positivity)
      (by rw [hβdef]; linarith)).and <|
    (rc_ev (K := 6 * (4 * J * C₁)) (δ := 1 - β) (by positivity) (by rw [hβdef]; linarith)).and <|
    (rc_ev (K := 4) (δ := dExp / 4000) (by norm_num) (by positivity)).and <|
    (rc_ev (K := Kε) (δ := dExp / 8) hKε0.le (by positivity)).and <|
    Filter.eventually_ge_atTop 2
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.1 hE
  -- the conditions for large `𝔪`
  have hYt : Filter.Tendsto (fun Y : ℝ => Cs * Y ^ (-(0.15 : ℝ))) Filter.atTop
      (nhds (Cs * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num)).const_mul Cs
  rw [mul_zero] at hYt
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1
    (hYt.eventually (ge_mem_nhds (show (0 : ℝ) < min 1 cg / 8 by
      have := lt_min one_pos hcg; positivity)))
  obtain ⟨𝔪Y, h𝔪Y, hYw⟩ := typicalImproveSteps_largeY aE haE Y₀
  obtain ⟨𝔪R, -, hRw⟩ := refU_window aE cg Cg 7 haE hcg (by norm_num)
  obtain ⟨𝔪B, -, hBr⟩ := comparisonNode_branch aE cg Cg (B₀ + 1) 7 aρ haE hcg (by linarith)
    (by norm_num) haρ
  refine ⟨Ag, max (max (max 𝔪Y 𝔪R) (max 𝔪B (b₁ ^ Ab)))
    (max (max 4 (J : ℝ)) (max (2000 * C₀ * C₁ + 1) (2 * (1000 * C₀) ^ 2 + 1))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl1 hl2 E hE m hm hgr n Ωs _ g hmesh hT ρ ω hω1 hω2 hω3
  have h𝔪Y' : 𝔪Y ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪R' : 𝔪R ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪B' : 𝔪B ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪b₁ : b₁ ^ Ab ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪4 : 4 ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪J : (J : ℝ) ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪C1 : 2000 * C₀ * C₁ + 1 ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪C2 : 2 * (1000 * C₀) ^ 2 + 1 ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  -- `𝔟 ≥ b₁`
  have hAb0 : 0 < Ab := by linarith
  have hb₁2 : 2 ≤ b₁ := (hb₁ b₁ le_rfl).2.2.2.2.2.2.2.2
  have h𝔟b : b₁ ≤ 𝔟 := by
    have h1 : (b₁ ^ Ab) ^ (1 / Ab) ≤ 𝔪 ^ (1 / Ab) :=
      Real.rpow_le_rpow (by positivity) h𝔪b₁ (by positivity)
    have h2 : 𝔪 ^ (1 / Ab) ≤ (𝔟 ^ Ab) ^ (1 / Ab) :=
      Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by positivity)
    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hAb0.ne', Real.rpow_one] at h1
    rw [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel hAb0.ne', Real.rpow_one] at h2
    linarith
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6, hQ7, hε8, h𝔟2'⟩ := hb₁ 𝔟 h𝔟b
  have h𝔟1 : 1 < 𝔟 := by linarith
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟1
  -- the sizes
  have h𝔪32 : 𝔪 ≤ 𝔪 ^ 32 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔪l : 𝔪 ≤ (l : ℝ) := h𝔪32.trans hl1
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl1
  set L : ℝ := (l : ℝ) ^ 2 with hLdef
  have hl1' : (1 : ℝ) ≤ l := by linarith
  have hlL : (l : ℝ) ≤ L := by
    have := mul_le_mul_of_nonneg_left hl1' (show (0 : ℝ) ≤ l by linarith)
    rw [hLdef, sq]
    linarith only [this]
  have h𝔪L : 𝔪 ≤ L := h𝔪l.trans hlL
  have hL4 : 4 ≤ L := by linarith
  set V : ℝ := 4 * L ^ 2 with hVdef
  have hLL : L ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith) (show (0 : ℝ) ≤ L by linarith)
    rw [sq]
    linarith only [this]
  have hLV : L ≤ V := by rw [hVdef]; linarith only [hLL, hL4]
  have hV0 : 0 < V := by linarith only [hLV, hL4]
  have hVL3 : V ≤ L ^ 3 := by
    have := mul_le_mul_of_nonneg_right hL4 (sq_nonneg L)
    rw [hVdef, show L ^ 3 = L * L ^ 2 by ring]
    linarith only [this]
  -- the free root
  obtain ⟨hYY₀, hY1, hYlog, -, hre⟩ := hYw 𝔪 h𝔪Y' l hl4 E hE m hm
  have hfg : FreeGapHyp l 𝔪 E m cg Cg := by
    refine hgr 𝔪 ?_ le_rfl m hm
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hU0 := (hRw 𝔪 h𝔪R' l hl4 E hE m hm hfg 0 le_rfl (by positivity)).2
  have hs₀7 : dExp * Real.log 𝔟 ≤ 7 * Real.log 𝔪 := by
    have h1 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
      rw [← Real.log_mul (by norm_num) h𝔪0.ne']
      exact Real.log_le_log h𝔟0 h𝔟2
    have h2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) (by linarith)
    have h3 : dExp * Real.log 𝔟 ≤ 1 * Real.log 𝔟 := mul_le_mul_of_nonneg_right hd1 hlog𝔟.le
    linarith only [h1, h2, h3, hlog𝔪]
  have hbr : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 →
      p.2 ≤ dExp * Real.log 𝔟 → comparisonNode_margin E 𝔪 cg m p ν₀ →
      ∀ᶠ Z in nhds p.1, (contStep E (1 / 𝔪) ρ (Z, p.2) ν₀).isSome := by
    intro p ν₀ hp0 hpT hmarg
    obtain ⟨-, -, hU, -⟩ := hBr 𝔪 h𝔪B' l hl4 hl2 E hE m hm hfg p ν₀ hp0 (hpT.trans hs₀7) hmarg
    have hc : 0 < min 1 cg := lt_min one_pos hcg
    have hr : 0 < 1 / (1000 * (4 / min 1 cg)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) *
        ((l : ℝ) ^ 2) ^ (-aρ) := by
      have : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
      have := Real.rpow_pos_of_pos this (-18 : ℝ)
      have := Real.rpow_pos_of_pos this (-aρ)
      positivity
    filter_upwards [Metric.ball_mem_nhds p.1 hr] with Z hZ
    refine hU (Z, p.2) ?_
    rw [Metric.mem_ball, dist_eq_norm] at hZ
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, add_zero]
    exact hZ
  -- the radius
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hL0 : (0 : ℝ) < L := by linarith only [hL4]
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [haρ])
  have hV18 : 0 < V ^ (-18 : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hV18' : V ^ (-18 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hLV, hL4]) (by norm_num)
  have hC₀0 : 0 < C₀ := by linarith only [hC₀]
  have hc : 0 < 1 / (1000 * C₀) * V ^ (-18 : ℝ) := by positivity
  have hc1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 := by
    have : 1 / (1000 * C₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hC₀]
    calc 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 * 1 :=
          mul_le_mul this hV18' hV18.le (by norm_num)
      _ = 1 := one_mul 1
  set ρ' : ℝ := ρ * (1 / (1000 * C₀) * V ^ (-18 : ℝ)) with hρ'def
  have hρ' : 0 < ρ' := mul_pos hρ0 hc
  have hρ'1 : ρ' ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) := by
    calc ρ' ≤ 1 * (1 / (1000 * C₀) * V ^ (-18 : ℝ)) := mul_le_mul_of_nonneg_right hρ1 hc.le
      _ = _ := one_mul _
  have hρ'2 : ρ' ≤ ρ := mul_le_of_le_one_right hρ0.le hc1
  -- the mesh
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hmeshL : g.mesh ≤ L ^ (-Ag) := hmesh
  have hAg1 : 1 ≤ Ag := by rw [hAgdef]; linarith only [hA₁, haρ]
  have hmL : g.mesh ≤ L⁻¹ := by
    refine hmeshL.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hAg1])
  have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hmesh1 : g.mesh ≤ 1 := hmL.trans hLinv
  have hJmesh : (J : ℝ) * g.mesh ≤ 1 := by
    calc (J : ℝ) * g.mesh ≤ L * L⁻¹ :=
          mul_le_mul (h𝔪J.trans h𝔪L) hmL hmesh0 hL0.le
      _ = 1 := mul_inv_cancel₀ hL0.ne'
  have hexpm : Real.exp (g.mesh / 2) ≤ 2 := by
    have h1 : g.mesh / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith only [this, hmesh1]
    calc Real.exp (g.mesh / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 := Real.exp_log (by norm_num)
  have hm512 : g.mesh ^ (5 / 12 : ℝ) ≤ L ^ (-(Ag * (5 / 12))) := by
    calc g.mesh ^ (5 / 12 : ℝ) ≤ (L ^ (-Ag)) ^ (5 / 12 : ℝ) :=
          Real.rpow_le_rpow hmesh0 hmeshL (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hL0.le]; ring_nf
  have hVL : ∀ z : ℝ, z ≤ 0 → (L ^ 3) ^ z ≤ V ^ z := fun z hz =>
    Real.rpow_le_rpow_of_nonpos hV0 hVL3 hz
  have hL3 : ∀ z : ℝ, (L ^ 3) ^ z = L ^ (3 * z) := fun z => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hball : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / C₁ * V ^ (-A₁) * ρ' := by
    have hK : 0 < C₁ * (1000 * C₀) := by positivity
    have h1 := rc_small (e := Ag * (5 / 12)) (f := 3 * A₁ + aρ + 54) hL1 hK
      (by linarith only [h𝔪C1, h𝔪L]) (by rw [hAgdef]; linarith only [hA₁, haρ])
    have e1 : L ^ (-(3 * A₁ + aρ + 54)) = (L ^ 3) ^ (-A₁) * ρ * (L ^ 3) ^ (-18 : ℝ) := by
      rw [hL3, hL3]
      change _ = L ^ (3 * -A₁) * L ^ (-aρ) * L ^ (3 * (-18 : ℝ))
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h2 : (L ^ 3) ^ (-A₁) * ρ * (L ^ 3) ^ (-18 : ℝ) ≤ V ^ (-A₁) * ρ * V ^ (-18 : ℝ) := by
      have a1 := hVL (-A₁) (by linarith only [hA₁])
      have a2 := hVL (-18) (by norm_num)
      have p1 : 0 ≤ (L ^ 3) ^ (-A₁) := Real.rpow_nonneg (by positivity) _
      have p2 : 0 ≤ (L ^ 3) ^ (-18 : ℝ) := Real.rpow_nonneg (by positivity) _
      have p3 : 0 ≤ V ^ (-A₁) := Real.rpow_nonneg hV0.le _
      gcongr
    have e2 : 1 / C₁ * V ^ (-A₁) * ρ' =
        (C₁ * (1000 * C₀))⁻¹ * (V ^ (-A₁) * ρ * V ^ (-18 : ℝ)) := by
      rw [hρ'def]
      field_simp
    rw [e2]
    calc 2 * g.mesh ^ (5 / 12 : ℝ) ≤ 2 * L ^ (-(Ag * (5 / 12))) := by linarith only [hm512]
      _ < (C₁ * (1000 * C₀))⁻¹ * L ^ (-(3 * A₁ + aρ + 54)) := h1
      _ ≤ _ := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hball' : 2 * g.mesh ^ (5 / 12 : ℝ) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ' := by
    have hK : 0 < (1000 * C₀) ^ 2 := by positivity
    have h1 := rc_small (e := Ag * (5 / 12)) (f := aρ + 108) hL1 hK
      (by linarith only [h𝔪C2, h𝔪L]) (by rw [hAgdef]; linarith only [hA₁, haρ])
    have e1 : L ^ (-(aρ + 108)) = (L ^ 3) ^ (-18 : ℝ) * ρ * (L ^ 3) ^ (-18 : ℝ) := by
      rw [hL3]
      change _ = L ^ (3 * (-18 : ℝ)) * L ^ (-aρ) * L ^ (3 * (-18 : ℝ))
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h2 : (L ^ 3) ^ (-18 : ℝ) * ρ * (L ^ 3) ^ (-18 : ℝ) ≤
        V ^ (-18 : ℝ) * ρ * V ^ (-18 : ℝ) := by
      have a2 := hVL (-18) (by norm_num)
      have p2 : 0 ≤ (L ^ 3) ^ (-18 : ℝ) := Real.rpow_nonneg (by positivity) _
      gcongr
    have e2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ' =
        ((1000 * C₀) ^ 2)⁻¹ * (V ^ (-18 : ℝ) * ρ * V ^ (-18 : ℝ)) := by
      rw [hρ'def]
      field_simp
    rw [e2]
    calc 2 * g.mesh ^ (5 / 12 : ℝ) ≤ 2 * L ^ (-(Ag * (5 / 12))) := by linarith only [hm512]
      _ < ((1000 * C₀) ^ 2)⁻¹ * L ^ (-(aρ + 108)) := h1
      _ ≤ _ := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  -- the sizes at the nodes
  have hY0 : 0 < m.im := by linarith only [hY1]
  have hlog𝔪𝔪 : Real.log 𝔪 ≤ 𝔪 := by
    have := Real.log_le_sub_one_of_pos h𝔪0
    linarith only [this]
  have hYV : m.im ≤ V := by linarith only [hYlog, hlog𝔪𝔪, h𝔪L, hLV]
  have h𝔪V : 𝔪 ≤ V := by linarith only [h𝔪L, hLV]
  have hexps₀ : Real.exp (dExp * Real.log 𝔟) ≤ 𝔟 := by
    calc Real.exp (dExp * Real.log 𝔟) ≤ Real.exp (Real.log 𝔟) :=
          Real.exp_le_exp.2 (by
            have := mul_le_mul_of_nonneg_right hd1 hlog𝔟.le
            linarith only [this])
      _ = 𝔟 := Real.exp_log h𝔟0
  have hβV : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ V := by
    have h1 : 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ 𝔪 * (2 * 𝔪) :=
      mul_le_mul_of_nonneg_left (hexps₀.trans h𝔟2) h𝔪0.le
    have h2 : 𝔪 * 𝔪 ≤ L * L := mul_le_mul h𝔪L h𝔪L h𝔪0.le hL0.le
    calc 𝔪 * Real.exp (dExp * Real.log 𝔟) ≤ 𝔪 * (2 * 𝔪) := h1
      _ = 2 * (𝔪 * 𝔪) := by ring
      _ ≤ 2 * (L * L) := by linarith only [h2]
      _ ≤ V := by rw [hVdef, sq]; linarith only [h2, hL0, mul_pos hL0 hL0]
  have hmV : ‖m‖ + m.im + 2 ≤ V := by
    have h1 := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY0] at h1
    have h2 : L ≤ L ^ 2 := hLL
    rw [hVdef]
    linarith only [h1, hre, hYlog, hlog𝔪𝔪, h𝔪L, h2, h𝔪4]
  have hΔ : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8 := hY₀ _ hYY₀
  have hgapV : 2 * (((l : ℝ) ^ 2) ^ 2 +
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m)⁻¹ *
        (Real.exp (dExp * Real.log 𝔟) - 1)) ≤ V := by
    have e : ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m)⁻¹ = 𝔪 ^ 2 / m.im ^ 3 := by
      simp only [clData, remVar, neg_zero, Real.exp_zero, mul_one]
      field_simp
    rw [e]
    have h1 : 𝔪 ^ 2 / m.im ^ 3 ≤ 𝔪 ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ hY1)
    have h2 : 0 ≤ Real.exp (dExp * Real.log 𝔟) - 1 := by
      have := Real.one_le_exp (mul_nonneg hd.le hlog𝔟.le)
      linarith only [this]
    have h3 : 𝔪 ^ 2 / m.im ^ 3 * (Real.exp (dExp * Real.log 𝔟) - 1) ≤ 𝔪 ^ 2 * (2 * 𝔪) :=
      mul_le_mul h1 (by linarith only [hexps₀, h𝔟2]) h2 (by positivity)
    have h4 : 𝔪 ^ 2 * (2 * 𝔪) ≤ 𝔪 ^ 4 := by
      have : 2 * 𝔪 ^ 3 ≤ 𝔪 * 𝔪 ^ 3 := mul_le_mul_of_nonneg_right (by linarith only [h𝔪4])
        (by positivity)
      nlinarith only [this]
    rw [← hLdef, hVdef]
    linarith only [h3, h4, hl4, hlL, hLL]
  -- powers of `𝔟`
  have hrp : ∀ z : ℝ, 𝔟 ^ z = Real.exp (Real.log 𝔟 * z) := fun z => Real.rpow_def_of_pos h𝔟0 z
  have hpow0 : ∀ z : ℝ, 0 ≤ 𝔟 ^ z := fun z => Real.rpow_nonneg h𝔟0.le z
  have hmono : ∀ y z : ℝ, y ≤ z → 𝔟 ^ y ≤ 𝔟 ^ z := fun y z h =>
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le h
  set lb := 1 + Real.log 𝔟 with hlb
  have hlb1 : 1 ≤ lb := by linarith only [hlog𝔟]
  have hlb3 : 1 ≤ lb ^ 3 := one_le_pow₀ hlb1
  have hlog𝔪𝔟 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have hinv𝔟 : 𝔪⁻¹ ≤ 2 * 𝔟 ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ h𝔟0, ← div_eq_inv_mul,
      div_le_iff₀ h𝔪0]
    linarith only [h𝔟2]
  -- the error level
  set εm : ℝ := Ca * 𝔟 ^ (-(dExp / 2)) + 2 * Bc * Ab * Real.log 𝔟 * 𝔟 ^ (-1 : ℝ) +
    4 * 𝔟 ^ (-(dExp / 8)) with hεmdef
  have hεw : εm ≤ Kε * lb * 𝔟 ^ (-(dExp / 8)) := by
    have h1 : 𝔟 ^ (-(dExp / 2)) ≤ 𝔟 ^ (-(dExp / 8)) := hmono _ _ (by linarith only [hd])
    have h2 : 𝔟 ^ (-1 : ℝ) ≤ 𝔟 ^ (-(dExp / 8)) := hmono _ _ (by linarith only [hd1])
    have h3 : Real.log 𝔟 * 𝔟 ^ (-1 : ℝ) ≤ lb * 𝔟 ^ (-(dExp / 8)) :=
      mul_le_mul (by linarith only [hlb]) h2 (hpow0 _) (by linarith only [hlb1])
    have h4 : 𝔟 ^ (-(dExp / 8)) ≤ lb * 𝔟 ^ (-(dExp / 8)) :=
      le_mul_of_one_le_left (hpow0 _) hlb1
    have h5 := mul_le_mul_of_nonneg_left h1 hCa.le
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * Bc * Ab by positivity)
    rw [hεmdef, hKε]
    nlinarith only [h4, h5, h6, hCa, hpow0 (-(dExp / 8))]
  have hεm : εm ≤ 1 := by
    refine hεw.trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hlb1 (by norm_num : (3 : ℕ) ≠ 0)) (hpow0 (-(dExp / 8)))) hKε0.le
    linarith only [this, hε8]
  have hε1 : ∀ s, dExp * Real.log 𝔟 / 2 ≤ s → s ≤ dExp * Real.log 𝔟 →
      Ca * Real.exp (-s) / m.im ^ 2 ≤ εm := by
    intro s hs _
    have h1 : Real.exp (-s) ≤ 𝔟 ^ (-(dExp / 2)) := by
      rw [hrp]
      exact Real.exp_le_exp.2 (by linarith only [hs])
    have h2 : Ca * Real.exp (-s) / m.im ^ 2 ≤ Ca * Real.exp (-s) :=
      div_le_self (by positivity) (one_le_pow₀ hY1)
    have h3 := mul_le_mul_of_nonneg_left h1 hCa.le
    have h4 : 0 ≤ 2 * Bc * Ab * Real.log 𝔟 * 𝔟 ^ (-1 : ℝ) := by
      have := hpow0 (-1)
      positivity
    have h5 := hpow0 (-(dExp / 8))
    rw [hεmdef]
    linarith only [h2, h3, h4, h5]
  have hε2 : ∀ s, dExp * Real.log 𝔟 / 2 ≤ s → s ≤ dExp * Real.log 𝔟 →
      envPlus Bc (1 / (1 / 𝔪 * m.im)) m.im (3 * Real.log m.im) s ≤ εm := by
    intro s hs _
    have hlY : 0 ≤ Real.log m.im := Real.log_nonneg hY1
    have h1 : Bc / (1 / (1 / 𝔪 * m.im)) ≤ 2 * Bc * Ab * Real.log 𝔟 * 𝔟 ^ (-1 : ℝ) := by
      rw [div_div_eq_mul_div, div_one, one_div]
      have a1 : m.im ≤ Ab * Real.log 𝔟 := hYlog.trans hlog𝔪𝔟
      have a2 := mul_le_mul a1 hinv𝔟 (inv_nonneg.2 h𝔪0.le) (by positivity)
      have a3 := mul_le_mul_of_nonneg_left a2 hBc.le
      calc Bc * (𝔪⁻¹ * m.im) = Bc * (m.im * 𝔪⁻¹) := by ring
        _ ≤ Bc * (Ab * Real.log 𝔟 * (2 * 𝔟 ^ (-1 : ℝ))) := a3
        _ = _ := by ring
    have h2 : 4 * m.im ^ (-4 : ℝ) * Real.exp (-(s - 3 * Real.log m.im) / 4) ≤
        4 * 𝔟 ^ (-(dExp / 8)) := by
      rw [Real.rpow_def_of_pos hY0, mul_assoc, ← Real.exp_add, hrp]
      have : Real.exp (Real.log m.im * -4 + -(s - 3 * Real.log m.im) / 4) ≤
          Real.exp (Real.log 𝔟 * -(dExp / 8)) :=
        Real.exp_le_exp.2 (by linarith only [hs, hlY])
      linarith only [this]
    simp only [envPlus]
    rw [hεmdef]
    have h3 : 0 ≤ Ca * 𝔟 ^ (-(dExp / 2)) := mul_nonneg hCa.le (hpow0 _)
    linarith only [h1, h2, h3]
  have hQt : 𝔟 ^ (-(dExp / 4000)) ≤ 1 / 4 := by
    have := le_mul_of_one_le_left (hpow0 (-(dExp / 4000))) hlb3
    linarith only [this, hQ7]
  -- the final bound, piece by piece
  set u := 𝔟 ^ (-β) with hu
  have hm1 : ∀ x : ℝ, 0 ≤ x → x ≤ lb ^ 3 * x := fun x hx => le_mul_of_one_le_left hx hlb3
  have hq1 : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) ≤ u / 6 := by
    have h := rc_piece (K := 2 ^ (J + 1)) (γ := dExp / 4) (β := β) h𝔟0 hP1
    have := hm1 _ (hpow0 (-(dExp / 4)))
    have e : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) = 2 ^ (J + 1) * 𝔟 ^ (-(dExp / 4)) := by ring
    rw [e]
    calc 2 ^ (J + 1) * 𝔟 ^ (-(dExp / 4)) ≤ 2 ^ (J + 1) * (lb ^ 3 * 𝔟 ^ (-(dExp / 4))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ (J + 1) * lb ^ 3 * 𝔟 ^ (-(dExp / 4)) := by ring
      _ ≤ _ := h
  have hq2 : 3 * l * (𝔟 ^ (-(dExp / 4000))) ^ J ≤ u / 6 := by
    have h := rc_piece (K := 3) (γ := 1) (β := β) h𝔟0 hP2
    have hJc : (4000 * (AB + 1) / dExp : ℝ) ≤ J := by
      have := Nat.le_ceil (4000 * (AB + 1) / dExp)
      rw [hJdef]
      push_cast
      linarith only [this]
    have hJ4 : AB + 1 ≤ dExp / 4000 * J := by
      have := mul_le_mul_of_nonneg_left hJc (show 0 ≤ dExp / 4000 by positivity)
      have e : dExp / 4000 * (4000 * (AB + 1) / dExp) = AB + 1 := by field_simp
      linarith only [this, e]
    have hl𝔟 : (l : ℝ) ≤ 𝔟 ^ AB := by
      refine hl2.trans ?_
      calc 𝔪 ^ (B₀ + 1) ≤ (𝔟 ^ Ab) ^ (B₀ + 1) :=
            Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith only [hB₀])
        _ = 𝔟 ^ AB := by rw [← Real.rpow_mul h𝔟0.le]
    have e : (𝔟 ^ (-(dExp / 4000))) ^ J = 𝔟 ^ (-(dExp / 4000 * J)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
      ring_nf
    rw [e]
    have h1 : (l : ℝ) * 𝔟 ^ (-(dExp / 4000 * J)) ≤ 𝔟 ^ (-1 : ℝ) := by
      calc (l : ℝ) * 𝔟 ^ (-(dExp / 4000 * J)) ≤ 𝔟 ^ AB * 𝔟 ^ (-(dExp / 4000 * J)) :=
            mul_le_mul_of_nonneg_right hl𝔟 (hpow0 _)
        _ = 𝔟 ^ (AB + -(dExp / 4000 * J)) := (Real.rpow_add h𝔟0 _ _).symm
        _ ≤ 𝔟 ^ (-1 : ℝ) := hmono _ _ (by linarith only [hJ4])
    have := hm1 _ (hpow0 (-1 : ℝ))
    calc 3 * l * 𝔟 ^ (-(dExp / 4000 * J)) = 3 * ((l : ℝ) * 𝔟 ^ (-(dExp / 4000 * J))) := by ring
      _ ≤ 3 * (lb ^ 3 * 𝔟 ^ (-1 : ℝ)) := by linarith only [h1, this]
      _ = 3 * lb ^ 3 * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ _ := h
  have hq3 : J * (2 * 𝔟 ^ (-(dExp / 100))) ≤ u / 6 := by
    have h := rc_piece (K := 2 * J) (γ := dExp / 100) (β := β) h𝔟0 hP3
    have := mul_le_mul_of_nonneg_left (hm1 _ (hpow0 (-(dExp / 100)))) (show 0 ≤ 2 * (J : ℝ) by
      positivity)
    calc (J : ℝ) * (2 * 𝔟 ^ (-(dExp / 100))) = 2 * J * 𝔟 ^ (-(dExp / 100)) := by ring
      _ ≤ 2 * J * (lb ^ 3 * 𝔟 ^ (-(dExp / 100))) := this
      _ = 2 * J * lb ^ 3 * 𝔟 ^ (-(dExp / 100)) := by ring
      _ ≤ _ := h
  have hL𝔟 : L⁻¹ ≤ 2 * 𝔟 ^ (-1 : ℝ) := (inv_anti₀ h𝔪0 h𝔪L).trans hinv𝔟
  have hq4 : J * (2 * L ^ (-(4 : ℝ))) ≤ u / 6 := by
    have h := rc_piece (K := 4 * J) (γ := 1) (β := β) h𝔟0 hP4
    have h1 : L ^ (-(4 : ℝ)) ≤ L⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hL𝔟) (show 0 ≤ 2 * (J : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hm1 _ (hpow0 (-1 : ℝ))) (show 0 ≤ 4 * (J : ℝ) by
      positivity)
    calc (J : ℝ) * (2 * L ^ (-(4 : ℝ))) = 2 * J * L ^ (-(4 : ℝ)) := by ring
      _ ≤ 2 * J * (2 * 𝔟 ^ (-1 : ℝ)) := h2
      _ = 4 * J * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ 4 * J * (lb ^ 3 * 𝔟 ^ (-1 : ℝ)) := h3
      _ = 4 * J * lb ^ 3 * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ _ := h
  have hs₀lb : dExp * Real.log 𝔟 ≤ lb := by
    have := mul_le_mul_of_nonneg_right hd1 hlog𝔟.le
    linarith only [this, hlb]
  have hs₀0 : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg hd.le hlog𝔟.le
  have hq5 : J * (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ))) ≤ u / 6 := by
    have h := rc_piece (K := J * Cw * AB * Kε ^ (1 / 3 : ℝ)) (γ := dExp / 24) (β := β) h𝔟0 hP5
    have hlogl : 1 + Real.log l ≤ AB * lb := by
      have hl0 : (0 : ℝ) < l := by linarith only [hl1', hlL]
      have a1 : Real.log l ≤ AB * Real.log 𝔟 := by
        rw [← Real.log_rpow h𝔟0]
        refine Real.log_le_log hl0 (hl2.trans ?_)
        calc 𝔪 ^ (B₀ + 1) ≤ (𝔟 ^ Ab) ^ (B₀ + 1) :=
              Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith only [hB₀])
          _ = 𝔟 ^ AB := by rw [← Real.rpow_mul h𝔟0.le]
      rw [hlb, mul_add, mul_one]
      linarith only [a1, hAB]
    have hεm0 : 0 ≤ εm := by
      rw [hεmdef]
      have := hpow0 (-(dExp / 2))
      have := hpow0 (-1 : ℝ)
      have := hpow0 (-(dExp / 8))
      positivity
    have hw : (𝔟 ^ (-(dExp / 8))) ^ (1 / 3 : ℝ) = 𝔟 ^ (-(dExp / 24)) := by
      rw [← Real.rpow_mul h𝔟0.le]
      ring_nf
    have hε3 : εm ^ (1 / 3 : ℝ) ≤ Kε ^ (1 / 3 : ℝ) * lb * 𝔟 ^ (-(dExp / 24)) := by
      calc εm ^ (1 / 3 : ℝ) ≤ (Kε * lb * 𝔟 ^ (-(dExp / 8))) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hεm0 hεw (by norm_num)
        _ = Kε ^ (1 / 3 : ℝ) * lb ^ (1 / 3 : ℝ) * (𝔟 ^ (-(dExp / 8))) ^ (1 / 3 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (hpow0 _), Real.mul_rpow hKε0.le (by positivity)]
        _ ≤ Kε ^ (1 / 3 : ℝ) * lb * 𝔟 ^ (-(dExp / 24)) := by
            rw [hw]
            have a1 : lb ^ (1 / 3 : ℝ) ≤ lb := by
              calc lb ^ (1 / 3 : ℝ) ≤ lb ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hlb1 (by norm_num)
                _ = lb := Real.rpow_one lb
            have a2 := Real.rpow_nonneg hKε0.le (1 / 3 : ℝ)
            have a3 := hpow0 (-(dExp / 24))
            gcongr
    have a0 := Real.rpow_nonneg hKε0.le (1 / 3 : ℝ)
    have a3 := hpow0 (-(dExp / 24))
    have a4 := Real.rpow_nonneg hεm0 (1 / 3 : ℝ)
    have hlogl0 : 0 ≤ 1 + Real.log l := by
      have := Real.log_natCast_nonneg l
      linarith only [this]
    have hAB0 : 0 ≤ AB := by linarith only [hAB]
    calc (J : ℝ) * (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ))) ≤
        J * (lb * (Cw * (AB * lb) * (Kε ^ (1 / 3 : ℝ) * lb * 𝔟 ^ (-(dExp / 24))))) := by
          gcongr
      _ = J * Cw * AB * Kε ^ (1 / 3 : ℝ) * lb ^ 3 * 𝔟 ^ (-(dExp / 24)) := by ring
      _ ≤ _ := h
  have hq6 : J * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) ≤ u / 6 := by
    have h := rc_piece (K := 4 * J * C₁) (γ := 1) (β := β) h𝔟0 hP6
    have h1 : V ^ A₁ ≤ L ^ (3 * A₁) := by
      rw [← hL3]
      exact Real.rpow_le_rpow hV0.le hVL3 hA₁
    have h2 : g.mesh ^ (1 / 4 : ℝ) ≤ L ^ (-(Ag * (1 / 4))) := by
      calc g.mesh ^ (1 / 4 : ℝ) ≤ (L ^ (-Ag)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hmesh0 hmeshL (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hL0.le]; ring_nf
    have h3 : V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) ≤ L⁻¹ := by
      calc V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) ≤ L ^ (3 * A₁) * L ^ (-(Ag * (1 / 4))) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hmesh0 _) (Real.rpow_nonneg hL0.le _)
        _ = L ^ (3 * A₁ + -(Ag * (1 / 4))) := (Real.rpow_add hL0 _ _).symm
        _ ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1
            (by rw [hAgdef]; linarith only [hA₁, haρ])
        _ = L⁻¹ := Real.rpow_neg_one L
    have hVm0 : 0 ≤ V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hV0.le _) (Real.rpow_nonneg hmesh0 _)
    have h4 : V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟) ≤
        2 * 𝔟 ^ (-1 : ℝ) * lb :=
      mul_le_mul (h3.trans hL𝔟) hs₀lb hs₀0 (by have := hpow0 (-1 : ℝ); positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * C₁ * (J : ℝ) by positivity)
    have h6 : lb ≤ lb ^ 3 := le_self_pow₀ hlb1 (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6
      (show 0 ≤ 4 * J * C₁ * 𝔟 ^ (-1 : ℝ) by have := hpow0 (-1 : ℝ); positivity)
    calc (J : ℝ) * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) =
        2 * C₁ * J * (V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) := by ring
      _ ≤ 2 * C₁ * J * (2 * 𝔟 ^ (-1 : ℝ) * lb) := h5
      _ = 4 * J * C₁ * 𝔟 ^ (-1 : ℝ) * lb := by ring
      _ ≤ 4 * J * C₁ * 𝔟 ^ (-1 : ℝ) * lb ^ 3 := h7
      _ = 4 * J * C₁ * lb ^ 3 * 𝔟 ^ (-1 : ℝ) := by ring
      _ ≤ _ := h
  have hfin : 2 ^ J * (2 * 𝔟 ^ (-(dExp / 4))) + 3 * l * (𝔟 ^ (-(dExp / 4000))) ^ J +
      J * (2 * (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) +
        (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ)) +
          2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟))) ≤
        𝔟 ^ (-(dExp / 150)) := by
    change _ ≤ u
    rw [← hLdef]
    have e : (J : ℝ) * (2 * (𝔟 ^ (-(dExp / 100)) + L ^ (-(4 : ℝ))) +
        (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ)) +
          2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟))) =
        J * (2 * 𝔟 ^ (-(dExp / 100))) + J * (2 * L ^ (-(4 : ℝ))) +
          J * (dExp * Real.log 𝔟 * (Cw * (1 + Real.log l) * εm ^ (1 / 3 : ℝ))) +
          J * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) * (dExp * Real.log 𝔟)) := by ring
    rw [e]
    linarith only [hq1, hq2, hq3, hq4, hq5, hq6]
  exact rc_window (V := V) (ρ' := ρ') (εm := εm) (hNode l) hω1 hω2 hω3 hT h𝔪1 h𝔟1 hY1 hYV
    h𝔪V hLV hβV hmV hCs hcg hΔ hm hfg hU0 hgapV hC₁ hCw hCa (le_max_left _ _) hρ' hρ'1
    hρ'2 hmesh1 hball hball' hbr hQt hε1 hε2 hεm hJm hJmesh hexpm hfin

omit [NeZero l] in
/-- The mesh of `g|k₀` is at most the mesh of `g`. -/
private theorem rc_trunc_mesh {n : ℕ} (g : GridNodes n) (k₀ : ℕ) :
    (truncNodes g k₀).mesh ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  rcases isEmpty_or_nonempty (Fin (min k₀ n)) with hK | hK
  · rw [GridNodes.mesh, Real.iSup_of_isEmpty]
    exact hnn
  · refine ciSup_le fun k => ?_
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove (Fin.castLE (Nat.min_le_right k₀ n) k)

/-- The clean triangular integration of §14.1: on `startEvent'`, solving
(14.6) [wa:triangular] from `s₀/2` with the clean primitive and chaos tests, the analytic powers
`u_j = 𝒬^j1` satisfy `‖u_j‖_∞ ≤ 𝔟^{−d/150}` at the state before the first join, for every
`j ≥ 1`; for `j ≥ j_*` by dimension from `‖Q‖ ≤ 𝔟^{−d/4000}`. -/
theorem rowClean_pre (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ B₀ Ab aρ : ℝ, 31 ≤ B₀ → 1 ≤ Ab → 19 ≤ aρ →
    ∃ jstar : ℕ, ∀ Ca Cs Bc : ℝ, 0 < Ca → 0 < Cs → 0 < Bc → ∀ jmax : ℕ, jstar ≤ jmax →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ k : ℕ → ℕ, k 0 ≤ n → gridTime g (k 0) = dExp * Real.log 𝔟 →
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ ω : GridSpace (Site l) n Ωs,
      ω ∈ startEvent' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) →
      ∀ j : ℕ, 1 ≤ j → ∀ x : Site l,
        ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Qd ^ j *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)) := by
  intro B₀ Ab aρ hB₀ hAb haρ
  obtain ⟨jstar, hj⟩ := rc_core aE cg Cg haE hcg hCg B₀ Ab aρ hB₀ hAb haρ
  refine ⟨jstar, fun Ca Cs Bc hCa hCs hBc jmax hjmax => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := hj Ca Cs Bc hCa hCs hBc jmax hjmax
  refine ⟨Ag, 𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l _ hl hlB E hE m hm hfg n Ωs _ g hmesh k hk0 hks ℰ ρ ω hω j hj x
  rw [stagePreE_zero]
  obtain ⟨⟨hcl, hst⟩, hct⟩ := hω
  have hmin : min (k 0) n = k 0 := Nat.min_eq_left hk0
  have hle : min (k 0) n ≤ min (k 0) n := le_rfl
  have hT : gridTime (truncNodes g (k 0)) (min (k 0) n) = dExp * Real.log 𝔟 := by
    rw [trunc_time g (k 0) _ hle, hmin, hks]
  have hres := h 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l hl hlB E hE m hm hfg (min (k 0) n) (truncΩ Ωs (k 0))
    (truncNodes g (k 0)) ((rc_trunc_mesh g (k 0)).trans hmesh) hT (truncSpace (k 0) ω) hcl hst hct
    j hj x
  rw [trunc_X g (k 0) _ ω _ hle, trunc_time g (k 0) _ hle, trunc_root E _ ρ m g (k 0) ω _ hle,
    hmin] at hres
  exact hres

end Anderson2D.Stage
