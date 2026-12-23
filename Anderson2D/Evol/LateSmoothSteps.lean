module

public import Anderson2D.Evol.LateBarrier
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# Steps of (13.5) of §13.9

The Hilbert operator norm of complex matrices, the reference flow of (13.1) started at a
contraction, the flow comparison on a window, and the decomposition (13.5) at a node from the
flow comparison and the lazy heat-kernel bounds (13.41).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

section Norm

open scoped Matrix.Norms.L2Operator

/-! ### The Hilbert operator norm -/

/-- `∑‖(Ax)_i‖² ≤ ‖A‖²∑‖x_i‖²` for the Hilbert operator norm. -/
theorem lateSmoothSteps_sum_le (A : Matrix (Site l) (Site l) ℂ) (x : Site l → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := (toEuclideanCLM (n := Site l) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  rw [toEuclideanCLM_toLp, l2_opNorm_toEuclideanCLM] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- The Hilbert operator norm from the quadratic bound. -/
theorem lateSmoothSteps_norm_le {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : OpNormLe A c) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- The quadratic bound at the Hilbert operator norm. -/
theorem lateSmoothSteps_opNormLe (A : Matrix (Site l) (Site l) ℂ) : OpNormLe A ‖A‖ :=
  fun x => lateSmoothSteps_sum_le A x

/-- `OpNormLe A t ↔ ‖A‖ ≤ t` for `t ≥ 0`. -/
theorem lateSmoothSteps_opNormLe_iff {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe A t ↔ ‖A‖ ≤ t :=
  ⟨lateSmoothSteps_norm_le ht, fun h x => (lateSmoothSteps_sum_le A x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

/-- The counting operator norm `opNorm` is the Hilbert operator norm. -/
theorem lateSmoothSteps_opNorm_eq (A : Matrix (Site l) (Site l) ℂ) : opNorm A = ‖A‖ := by
  refine IsLeast.csInf_eq ⟨⟨norm_nonneg _, lateSmoothSteps_opNormLe A⟩, fun t ht =>
      lateSmoothSteps_norm_le ht.1 ht.2⟩

/-- An entry is at most the Hilbert operator norm. -/
theorem lateSmoothSteps_entry_le (A : Matrix (Site l) (Site l) ℂ) (a b : Site l) : ‖A a b‖ ≤ ‖A‖ :=
    by
  have h := lateSmoothSteps_sum_le A (Pi.single b 1)
  have hs : ∑ i, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have he : (A *ᵥ Pi.single b 1) a = A a b := by simp [mulVec_single]
  rw [hs, mul_one] at h
  have h1 : ‖A a b‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [← he]
    exact (Finset.single_le_sum (f := fun i => ‖(A *ᵥ Pi.single b 1) i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- Entries at most `K` give Hilbert operator norm at most `VK`, `V` the number of sites. -/
theorem lateSmoothSteps_norm_le_entries {A : Matrix (Site l) (Site l) ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a b, ‖A a b‖ ≤ K) : ‖A‖ ≤ Fintype.card (Site l) * K := by
  refine lateSmoothSteps_norm_le (by positivity) fun x => ?_
  have hrow : ∀ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ (Fintype.card (Site l) * K ^ 2) * ∑ b, ‖x b‖ ^ 2 := by
    intro a
    have h1 : ‖(A *ᵥ x) a‖ ≤ ∑ b, ‖A a b‖ * ‖x b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
    have h2 : (∑ b, ‖A a b‖ * ‖x b‖) ^ 2 ≤ (∑ b, ‖A a b‖ ^ 2) * ∑ b, ‖x b‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ∑ b, ‖A a b‖ ^ 2 ≤ Fintype.card (Site l) * K ^ 2 := by
      calc ∑ b, ‖A a b‖ ^ 2 ≤ ∑ _b : Site l, K ^ 2 :=
            Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h a b) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ‖(A *ᵥ x) a‖ ^ 2 ≤ (∑ b, ‖A a b‖ * ‖x b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ b, ‖A a b‖ ^ 2) * ∑ b, ‖x b‖ ^ 2 := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ∑ _a : Site l, (Fintype.card (Site l) * K ^ 2) * ∑ b, ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- `‖1‖ = 1` for the Hilbert operator norm. -/
private theorem lss_norm_one : ‖(1 : Matrix (Site l) (Site l) ℂ)‖ = 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact norm_one

/-- The Neumann series: for `‖T‖ < 1`, `I − T` is invertible and `‖(I − T)⁻¹‖ ≤ (1 − ‖T‖)⁻¹`. -/
private theorem lss_unit {T : Matrix (Site l) (Site l) ℂ} (hT : ‖T‖ < 1) :
    IsUnit (1 - T).det ∧ ‖(1 - T)⁻¹‖ ≤ (1 - ‖T‖)⁻¹ := by
  have hU : IsUnit (1 - T) := IsUnit.one_sub_of_norm_lt_one hT
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp hU, ?_⟩
  rw [Matrix.nonsing_inv_eq_ringInverse, NormedRing.inverse_one_sub T hT]
  have h := tsum_geometric_le_of_norm_lt_one T hT
  rw [lss_norm_one, sub_self, zero_add] at h
  exact h

/-- The reference flow (13.1) started at `X` with `‖X‖ ≤ 1`: `I − (1 − e^{−t})X` is invertible
and, with `a = γ'/(2 − γ')`, `γ' = e^{−t}`, `ρ = 1 − a` and the lazy matrix `𝖯 = (I + X)/2`,
`X̄_t = aX(I − ρ𝖯)⁻¹`, `‖(I − ρ𝖯)⁻¹‖ ≤ 1/a`, `𝖯` commutes with `(I − ρ𝖯)⁻¹`, and
`‖X̄_t‖ ≤ ‖X‖`. -/
private theorem lss_refQ {X : Matrix (Site l) (Site l) ℂ} (hX : ‖X‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let γ' := Real.exp (-t)
    let a := γ' / (2 - γ')
    let Pz : Matrix (Site l) (Site l) ℂ := (1 / 2 : ℂ) • (1 + X)
    let W := (1 - ((1 - a : ℝ) : ℂ) • Pz)⁻¹
    IsUnit (1 - ((1 - γ' : ℝ) : ℂ) • X).det ∧ IsUnit (1 - ((1 - a : ℝ) : ℂ) • Pz).det ∧
      ‖W‖ ≤ 1 / a ∧ refQ X t = (a : ℂ) • X * W ∧ Pz * W = W * Pz ∧ ‖Pz‖ ≤ 1 ∧
      ‖refQ X t‖ ≤ ‖X‖ := by
  intro γ' a Pz W
  have hγ0 : 0 < γ' := Real.exp_pos _
  have hγ1 : γ' ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2γ : 0 < 2 - γ' := by linarith
  have ha0 : 0 < a := div_pos hγ0 h2γ
  have ha1 : a ≤ 1 := by rw [div_le_one h2γ]; linarith
  have hPz : ‖Pz‖ ≤ 1 := by
    calc ‖Pz‖ = ‖(1 / 2 : ℂ)‖ * ‖1 + X‖ := norm_smul _ _
      _ ≤ 1 / 2 * (1 + 1) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add (le_of_eq lss_norm_one) hX)) (by norm_num)
      _ = 1 := by norm_num
  -- the two invertibilities
  have hT1 : ‖((1 - γ' : ℝ) : ℂ) • X‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc (1 - γ') * ‖X‖ ≤ (1 - γ') * 1 := mul_le_mul_of_nonneg_left hX (by linarith)
      _ < 1 := by linarith
  have hρn : ‖((1 - a : ℝ) : ℂ) • Pz‖ ≤ 1 - a := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc (1 - a) * ‖Pz‖ ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left hPz (by linarith)
      _ = 1 - a := mul_one _
  have hT2 : ‖((1 - a : ℝ) : ℂ) • Pz‖ < 1 := by linarith
  obtain ⟨hU1, -⟩ := lss_unit hT1
  obtain ⟨hU2, hW⟩ := lss_unit hT2
  have hWa : ‖W‖ ≤ 1 / a := by
    refine hW.trans ?_
    rw [one_div]
    exact inv_anti₀ ha0 (by linarith)
  -- `X̄_t (I − ρ𝖯) = aX`
  set M := 1 - ((1 - γ' : ℝ) : ℂ) • X with hM
  set N := 1 - ((1 - a : ℝ) : ℂ) • Pz with hN
  have hMN : M = ((2 - γ' : ℝ) : ℂ) • N := by
    have hc : (2 - γ') * (1 - a) = 2 * (1 - γ') := by
      simp only [a]
      field_simp
      ring
    have hc' : ((2 - γ' : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ) = 2 * ((1 - γ' : ℝ) : ℂ) := by
      exact_mod_cast hc
    push_cast at hc'
    ext i j
    simp only [hM, hN, Pz, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul]
    push_cast
    split_ifs
    · linear_combination ((1 + X i j) / 2) * hc'
    · linear_combination (X i j / 2) * hc'
  have hMi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hU1
  have hMi' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hU1
  have hNi : N * W = 1 := Matrix.mul_nonsing_inv _ hU2
  have hNi' : W * N = 1 := Matrix.nonsing_inv_mul _ hU2
  have hRN : refQ X t * N = (a : ℂ) • X := by
    have h1 : refQ X t * M = ((γ' : ℝ) : ℂ) • X := by
      simp only [refQ]
      rw [Matrix.mul_assoc, hMi', Matrix.mul_one]
    rw [hMN, Matrix.mul_smul] at h1
    have h2 : ((2 - γ' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2γ.ne'
    have e : (a : ℂ) = ((γ' : ℝ) : ℂ) / ((2 - γ' : ℝ) : ℂ) := by
      simp only [a]; push_cast; ring
    rw [e, div_eq_mul_inv, mul_comm, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hR : refQ X t = (a : ℂ) • X * W := by
    calc refQ X t = refQ X t * (N * W) := by rw [hNi, Matrix.mul_one]
      _ = (a : ℂ) • X * W := by rw [← Matrix.mul_assoc, hRN]
  have hPW : Pz * W = W * Pz := by
    have key : ∀ (A : Matrix (Site l) (Site l) ℂ) (c : ℂ), A * (1 - c • A) = (1 - c • A) * A :=
      fun A c => by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
          Matrix.smul_mul]
    have hPN : Pz * N = N * Pz := key Pz _
    calc Pz * W = W * N * (Pz * W) := by rw [hNi', Matrix.one_mul]
      _ = W * (N * Pz) * W := by simp only [Matrix.mul_assoc]
      _ = W * (Pz * N) * W := by rw [hPN]
      _ = W * Pz * (N * W) := by simp only [Matrix.mul_assoc]
      _ = W * Pz := by rw [hNi, Matrix.mul_one]
  refine ⟨hU1, hU2, hWa, hR, hPW, hPz, ?_⟩
  rw [hR]
  calc ‖(a : ℂ) • X * W‖ ≤ ‖(a : ℂ) • X‖ * ‖W‖ := norm_mul_le _ _
    _ ≤ (a * ‖X‖) * (1 / a) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
        exact mul_le_mul_of_nonneg_left hWa (by positivity)
    _ = ‖X‖ := by field_simp

/-- The reference flow at time `0` is the identity. -/
private theorem lss_refQ_zero (X : Matrix (Site l) (Site l) ℂ) : refQ X 0 = X := by
  simp [refQ]

/-- `X ↦ −X + X²` is `3`-Lipschitz on contractions. -/
private theorem lss_lip {X Y : Matrix (Site l) (Site l) ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖(-X + X * X) - (-Y + Y * Y)‖ ≤ 3 * ‖X - Y‖ := by
  have e : (-X + X * X) - (-Y + Y * Y) = -(X - Y) + X * (X - Y) + (X - Y) * Y := by
    noncomm_ring
  rw [e]
  calc ‖-(X - Y) + X * (X - Y) + (X - Y) * Y‖
      ≤ ‖X - Y‖ + ‖X‖ * ‖X - Y‖ + ‖X - Y‖ * ‖Y‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (le_of_eq (norm_neg _)) (norm_mul_le _ _))) (norm_mul_le _ _))
    _ ≤ ‖X - Y‖ + 1 * ‖X - Y‖ + ‖X - Y‖ * 1 := by gcongr
    _ = 3 * ‖X - Y‖ := by ring

/-- One step of the reference flow started at a contraction:
`‖X̄_{t+Δ} − X̄_t − Δ(−X̄_t + X̄_t²)‖ ≤ 6V²Δ²` for `t, Δ ≥ 0`, `V` the number of sites. -/
private theorem lss_refQ_step {X : Matrix (Site l) (Site l) ℂ} (hX : ‖X‖ ≤ 1) {t Δ : ℝ}
    (ht : 0 ≤ t) (hΔ : 0 ≤ Δ) :
    ‖refQ X (t + Δ) - refQ X t - (Δ : ℂ) • (-refQ X t + refQ X t * refQ X t)‖ ≤
      6 * (Fintype.card (Site l) : ℝ) ^ 2 * Δ ^ 2 := by
  set V : ℝ := (Fintype.card (Site l) : ℝ) with hV
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  set Ψ : ℝ → Matrix (Site l) (Site l) ℂ := fun u => refQ X u with hΨ
  set f : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℂ := fun Y => -Y + Y * Y
    with hf
  have hΨn : ∀ u, 0 ≤ u → ‖Ψ u‖ ≤ 1 := fun u hu => ((lss_refQ hX hu).2.2.2.2.2.2).trans hX
  have hfn : ∀ u, 0 ≤ u → ‖f (Ψ u)‖ ≤ 2 := fun u hu => by
    have h := hΨn u hu
    calc ‖f (Ψ u)‖ ≤ ‖Ψ u‖ + ‖Ψ u‖ * ‖Ψ u‖ :=
          (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_neg _)) (norm_mul_le _ _))
      _ ≤ 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have hder : ∀ u, 0 ≤ u → ∀ a b, HasDerivAt (fun u => Ψ u a b) (f (Ψ u) a b) u := by
    intro u hu a b
    exact refQ_hasDerivAt X u (lss_refQ hX hu).1 a b
  -- the entries move at speed at most `2`
  have hmove : ∀ u ∈ Set.Icc t (t + Δ), ‖Ψ u - Ψ t‖ ≤ V * (2 * (u - t)) := by
    intro u hu
    refine lateSmoothSteps_norm_le_entries (by nlinarith [hu.1]) fun a b => ?_
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => Ψ u a b)
      (f' := fun u => f (Ψ u) a b) (C := 2) (a := t) (b := t + Δ)
      (fun x hx => (hder x (ht.trans hx.1) a b).hasDerivWithinAt)
      (fun x hx => (lateSmoothSteps_entry_le _ a b).trans (hfn x (ht.trans hx.1))) u hu
    simpa [Matrix.sub_apply] using h
  -- the remainder, entrywise
  have hent : ∀ a b, ‖(refQ X (t + Δ) - refQ X t -
      (Δ : ℂ) • (-refQ X t + refQ X t * refQ X t)) a b‖ ≤ 6 * V * Δ ^ 2 := by
    intro a b
    set g : ℝ → ℂ := fun u => Ψ u a b - ((u - t : ℝ) : ℂ) * f (Ψ t) a b with hg
    have hgd : ∀ x ∈ Set.Icc t (t + Δ), HasDerivWithinAt g (f (Ψ x) a b - f (Ψ t) a b)
        (Set.Icc t (t + Δ)) x := by
      intro x hx
      have h1 := hder x (ht.trans hx.1) a b
      have h2 : HasDerivAt (fun u : ℝ => ((u - t : ℝ) : ℂ) * f (Ψ t) a b) (f (Ψ t) a b) x := by
        have h3 : HasDerivAt (fun u : ℝ => ((u - t : ℝ) : ℂ)) 1 x := by
          have := ((hasDerivAt_id x).sub_const t).ofReal_comp
          simpa using this
        simpa using h3.mul_const (f (Ψ t) a b)
      exact (h1.sub h2).hasDerivWithinAt
    have hgb : ∀ x ∈ Set.Ico t (t + Δ), ‖f (Ψ x) a b - f (Ψ t) a b‖ ≤ 6 * V * Δ := by
      intro x hx
      have hxt : 0 ≤ x := ht.trans hx.1
      have h1 : ‖f (Ψ x) - f (Ψ t)‖ ≤ 3 * ‖Ψ x - Ψ t‖ := lss_lip (hΨn x hxt) (hΨn t ht)
      have h2 := hmove x (Set.Ico_subset_Icc_self hx)
      have h3 : x - t ≤ Δ := by linarith [hx.2]
      calc ‖f (Ψ x) a b - f (Ψ t) a b‖ = ‖(f (Ψ x) - f (Ψ t)) a b‖ := by rw [Matrix.sub_apply]
        _ ≤ ‖f (Ψ x) - f (Ψ t)‖ := lateSmoothSteps_entry_le _ a b
        _ ≤ 3 * (V * (2 * (x - t))) := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ ≤ 6 * V * Δ := by nlinarith
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hgd hgb (t + Δ)
      (Set.right_mem_Icc.mpr (by linarith))
    have e : g (t + Δ) - g t = (refQ X (t + Δ) - refQ X t -
        (Δ : ℂ) • (-refQ X t + refQ X t * refQ X t)) a b := by
      simp only [hg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hΨ, hf, sub_self,
        Complex.ofReal_zero, zero_mul, sub_zero, add_sub_cancel_left]
      ring
    rw [e] at h
    calc _ ≤ 6 * V * Δ * (t + Δ - t) := h
      _ = 6 * V * Δ ^ 2 := by ring
  calc _ ≤ V * (6 * V * Δ ^ 2) := lateSmoothSteps_norm_le_entries (by positivity) hent
    _ = 6 * V ^ 2 * Δ ^ 2 := by ring

/-! ### The lazy series -/

/-- `(i + 1)^{−1/2} ≤ 2(√(i + 1) − √i)`. -/
private theorem lss_rsqrt_le (i : ℕ) :
    ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i) := by
  have hj0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h1 : ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((i : ℝ) + 1) := by
    rw [Real.rpow_neg hj0.le, Real.sqrt_eq_rpow, inv_eq_one_div]
  rw [h1]
  set u := Real.sqrt (i : ℝ) with hu
  set w := Real.sqrt ((i : ℝ) + 1) with hw
  have hs : 0 < w := Real.sqrt_pos.mpr hj0
  have hs1 : u ≤ w := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 ≤ u := Real.sqrt_nonneg _
  have hsq : w ^ 2 - u ^ 2 = 1 := by
    rw [hw, hu, Real.sq_sqrt hj0.le, Real.sq_sqrt (Nat.cast_nonneg i)]; ring
  rw [div_le_iff₀ hs]
  have h2 := mul_le_mul_of_nonneg_left (by linarith : w + u ≤ 2 * w) (sub_nonneg.2 hs1)
  nlinarith

/-- `∑_{i<M}(i + 1)^{−1/2} ≤ 2√M`. -/
private theorem lss_rsqrt_sum (M : ℕ) :
    ∑ i ∈ Finset.range M, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt M := by
  calc ∑ i ∈ Finset.range M, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))
      ≤ ∑ i ∈ Finset.range M, 2 * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i) :=
        Finset.sum_le_sum fun i _ => lss_rsqrt_le i
    _ = 2 * Real.sqrt M := by
        rw [← Finset.mul_sum]
        have := Finset.sum_range_sub (fun i : ℕ => Real.sqrt (i : ℝ)) M
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, sub_zero] at this
        rw [this]

/-- The lazy series: `∑_{i<N}ρ^i(i + 1)^{−1/2} ≤ 3/√a` for `ρ = 1 − a`, `0 < a ≤ 1`. -/
private theorem lss_series {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 - a) ^ i * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 3 / Real.sqrt a := by
  set M := ⌊1 / a⌋₊ with hM
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hρ0 : 0 ≤ 1 - a := by linarith
  have hρ1 : 1 - a < 1 := by linarith
  have hterm : ∀ i ∈ Finset.range N, (1 - a) ^ i * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
      (if i < M then ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0) + (1 - a) ^ i * Real.sqrt a := by
    intro i _
    have hp1 : (1 - a) ^ i ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have hp0 : 0 ≤ (1 - a) ^ i := pow_nonneg hρ0 i
    have hr0 : 0 ≤ ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    split_ifs with hi
    · nlinarith [mul_nonneg hp0 hsa.le]
    · -- `i + 1 > 1/a`
      have hiM : M ≤ i := not_lt.mp hi
      have hlt : 1 / a < (i : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (1 / a)
        have h2 : ((M : ℕ) : ℝ) ≤ i := by exact_mod_cast hiM
        linarith
      have hj0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hle : ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt a := by
        rw [Real.rpow_neg hj0.le, ← Real.sqrt_eq_rpow]
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr hj0) hsa, ← Real.sqrt_inv]
        refine Real.sqrt_le_sqrt ?_
        rw [inv_eq_one_div]
        exact hlt.le
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left hle hp0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
  have h1 : ∑ i ∈ (Finset.range N).filter (fun i => i < M), ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
      ∑ i ∈ Finset.range M, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      fun i _ _ => Real.rpow_nonneg (by positivity) _
    simp only [Finset.mem_filter] at hi
    exact Finset.mem_range.mpr hi.2
  have h2 : Real.sqrt M ≤ 1 / Real.sqrt a := by
    calc Real.sqrt M ≤ Real.sqrt (1 / a) := Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
      _ = 1 / Real.sqrt a := by rw [one_div, Real.sqrt_inv, one_div]
  have h3 : ∑ i ∈ Finset.range N, (1 - a) ^ i ≤ 1 / a := by
    have e := geom_sum_mul (1 - a) N
    have hp := pow_nonneg hρ0 N
    rw [le_div_iff₀ ha]
    nlinarith
  have h4 : (∑ i ∈ Finset.range N, (1 - a) ^ i) * Real.sqrt a ≤ 1 / a * Real.sqrt a :=
    mul_le_mul_of_nonneg_right h3 hsa.le
  have h5 : 1 / a * Real.sqrt a = 1 / Real.sqrt a := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff ha.ne' hsa.ne', Real.mul_self_sqrt ha.le]
    ring
  have h6 := lss_rsqrt_sum M
  have e : 3 / Real.sqrt a = 2 * (1 / Real.sqrt a) + 1 / Real.sqrt a := by ring
  rw [e]
  linarith

/-! ### The decomposition (13.5) at a node -/

/-- Minkowski for two real vectors. -/
private theorem lss_mink2 (u w : Site l → ℝ) :
    Real.sqrt (∑ x, (u x + w x) ^ 2) ≤ Real.sqrt (∑ x, u x ^ 2) + Real.sqrt (∑ x, w x ^ 2) := by
  have hu := Real.sqrt_nonneg (∑ x, u x ^ 2)
  have hw := Real.sqrt_nonneg (∑ x, w x ^ 2)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u w
  have e1 := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (u x))
  have e2 := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (w x))
  have hexp : ∑ x, (u x + w x) ^ 2 = (∑ x, u x ^ 2) + 2 * (∑ x, u x * w x) + ∑ x, w x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [← Real.sqrt_sq (add_nonneg hu hw)]
  refine Real.sqrt_le_sqrt ?_
  rw [hexp]
  nlinarith

/-- Minkowski for a finite combination of real vectors. -/
private theorem lss_mink (s : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → Site l → ℝ) :
    Real.sqrt (∑ x, (∑ i ∈ s, c i * v i x) ^ 2) ≤
      ∑ i ∈ s, |c i| * Real.sqrt (∑ x, v i x ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have e : ∀ x, ∑ i ∈ insert j s, c i * v i x = c j * v j x + ∑ i ∈ s, c i * v i x :=
      fun x => Finset.sum_insert hj
    simp only [e]
    refine (lss_mink2 (fun x => c j * v j x) (fun x => ∑ i ∈ s, c i * v i x)).trans ?_
    refine add_le_add (le_of_eq ?_) ih
    rw [show (fun x => (c j * v j x) ^ 2) = fun x => c j ^ 2 * v j x ^ 2 from
      funext fun x => by ring, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Entrywise nonnegative matrices have entrywise nonnegative powers. -/
private theorem lss_pow_nonneg {A : Matrix (Site l) (Site l) ℝ} (hA : ∀ a b, 0 ≤ A a b) (j : ℕ) :
    ∀ a b, 0 ≤ (A ^ j) a b := by
  induction j with
  | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih a x) (hA x b)

/-- At a positive root the field-coordinate Markov matrix is `𝒫_ab = 𝒫^♮_ab y_b/y_a`. -/
theorem lateSmoothSteps_P_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (a b : Site l) : d.P a b = d.β * ‖d.G a b‖ ^ 2 * d.y b / d.y a := by
  have hCn : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
    ring
  have hya := hy a
  have hyb := hy b
  simp only [RespData.P, RespData.D, RespData.mass, RespData.h, hCn]
  field_simp

/-- A reversible field-coordinate Markov matrix has a symmetric counting matrix `𝒫^♮`. -/
theorem lateSmoothSteps_pnat_symm (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (a b : Site l) :
    d.β * ‖d.G a b‖ ^ 2 = d.β * ‖d.G b a‖ ^ 2 := by
  have h := hrev a b
  rw [lateSmoothSteps_P_eq d hm hβ hy, lateSmoothSteps_P_eq d hm hβ hy] at h
  simp only [RespData.mass, RespData.h] at h
  have hya := hy a
  have hyb := hy b
  have hh : 0 < d.β / d.m := div_pos hβ hm
  have e1 : d.β / d.m * d.y a ^ 2 * (d.β * ‖d.G a b‖ ^ 2 * d.y b / d.y a) =
      (d.β / d.m * d.y a * d.y b) * (d.β * ‖d.G a b‖ ^ 2) := by field_simp
  have e2 : d.β / d.m * d.y b ^ 2 * (d.β * ‖d.G b a‖ ^ 2 * d.y a / d.y b) =
      (d.β / d.m * d.y a * d.y b) * (d.β * ‖d.G b a‖ ^ 2) := by field_simp
  rw [e1, e2] at h
  exact mul_left_cancel₀ (by positivity) h

/-- A real matrix acts on real vectors within the Hilbert norm of its complexification. -/
private theorem lss_real_quad (M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    ∑ a, (M *ᵥ f) a ^ 2 ≤ ‖M.map (fun r : ℝ => (r : ℂ))‖ ^ 2 * ∑ a, f a ^ 2 := by
  have h := lateSmoothSteps_sum_le (M.map (fun r : ℝ => (r : ℂ))) (fun a => (f a : ℂ))
  have e1 : ∀ a, (M.map (fun r : ℝ => (r : ℂ)) *ᵥ fun a => (f a : ℂ)) a = ((M *ᵥ f) a : ℂ) := by
    intro a
    simp [mulVec, dotProduct]
  simp only [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- The counting lazy matrix `𝖯^♮ = (I + 𝒫^♮)/2` as a real matrix. -/
def lateSmoothSteps_lazyN (d : RespData l) : Matrix (Site l) (Site l) ℝ :=
  (1 / 2 : ℝ) • (1 + of fun a b => d.β * ‖d.G a b‖ ^ 2)

/-- The lazy matrix in field coordinates is the conjugate of the counting lazy matrix:
`(𝖯^j)_ab = ((𝖯^♮)^j)_ab y_b/y_a`. -/
private theorem lss_lazy_pow (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (j : ℕ) (a b : Site l) :
    (lazyP (of d.P) ^ j) a b = (lateSmoothSteps_lazyN d ^ j) a b * d.y b / d.y a := by
  set D : Matrix (Site l) (Site l) ℝ := diagonal d.y with hD
  set Di : Matrix (Site l) (Site l) ℝ := diagonal fun a => (d.y a)⁻¹ with hDi
  have hDD : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hy a).ne'
  have hDiD : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hy a).ne'
  have hconj : lazyP (of d.P) = Di * lateSmoothSteps_lazyN d * D := by
    ext a b
    simp only [lazyP, lateSmoothSteps_lazyN, Matrix.smul_apply, Matrix.add_apply, of_apply,
        smul_eq_mul, hDi,
      hD, diagonal_mul, mul_diagonal, Matrix.one_apply, lateSmoothSteps_P_eq d hm hβ hy]
    have hya := hy a
    split_ifs with h
    · subst h
      field_simp
    · field_simp
      ring
  have hpow : ∀ j, lazyP (of d.P) ^ j = Di * lateSmoothSteps_lazyN d ^ j * D := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hDiD]
    | succ j ih =>
      rw [pow_succ, ih, hconj, pow_succ]
      calc Di * lateSmoothSteps_lazyN d ^ j * D * (Di * lateSmoothSteps_lazyN d * D) =
          Di * lateSmoothSteps_lazyN d ^ j * (D * Di) * lateSmoothSteps_lazyN d * D := by simp only
              [Matrix.mul_assoc]
        _ = Di * (lateSmoothSteps_lazyN d ^ j * lateSmoothSteps_lazyN d) * D := by
          rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow j]
  simp only [hDi, hD, diagonal_mul, mul_diagonal]
  have hya := hy a
  field_simp

/-- The rows of the counting lazy iterates from the `L¹(c) → L²(c)` bound of (13.41) [cl:heat]
by duality: `∑_x((𝖯^♮)^j)_ax² ≤ K²c_a`. -/
private theorem lss_row (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) {j : ℕ} {K : ℝ}
    (hheat : ∀ f : Site l → ℝ, ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
      K ^ 2 * (∑ x, d.mass x * |f x|) ^ 2) (a : Site l) :
    ∑ x, (lateSmoothSteps_lazyN d ^ j) a x ^ 2 ≤ K ^ 2 * d.mass a := by
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ x, d.mass x = d.h * d.y x ^ 2 := fun x => rfl
  have hma : 0 < d.mass a := by rw [hmass]; have := hy a; positivity
  -- symmetry of the counting lazy iterates
  have hsym : (lateSmoothSteps_lazyN d)ᵀ = lateSmoothSteps_lazyN d := by
    ext x z
    simp only [lateSmoothSteps_lazyN, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, of_apply, lateSmoothSteps_pnat_symm d hm hβ hy hrev z x]
    by_cases h : z = x
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hsymj : ∀ x, (lateSmoothSteps_lazyN d ^ j) a x = (lateSmoothSteps_lazyN d ^ j) x a := fun x
      => by
    rw [← Matrix.transpose_apply (lateSmoothSteps_lazyN d ^ j) x a, Matrix.transpose_pow, hsym]
  have h := hheat (Pi.single a 1)
  have e1 : ∀ x, ((lazyP (of d.P) ^ j) *ᵥ Pi.single a 1) x =
      (lateSmoothSteps_lazyN d ^ j) x a * d.y a / d.y x := fun x => by
    have e0 : ((lazyP (of d.P) ^ j) *ᵥ Pi.single a 1) x = (lazyP (of d.P) ^ j) x a := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [e0, lss_lazy_pow d hm hβ hy]
  have e2 : ∑ x, d.mass x * |(Pi.single a (1 : ℝ) : Site l → ℝ) x| = d.mass a := by
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have e3 : ∀ x, d.mass x * ((lateSmoothSteps_lazyN d ^ j) x a * d.y a / d.y x) ^ 2 =
      d.mass a * (lateSmoothSteps_lazyN d ^ j) a x ^ 2 := fun x => by
    rw [hmass, hmass, hsymj x]
    have := hy x
    field_simp
  simp only [e1, e2, e3, ← Finset.mul_sum] at h
  have h2 : d.mass a * ∑ x, (lateSmoothSteps_lazyN d ^ j) a x ^ 2 ≤ d.mass a * (K ^ 2 * d.mass
      a) := by
    nlinarith
  exact le_of_mul_le_mul_left h2 hma

/-- The reference flow (13.1) from `‖X‖ ≤ 1/2` is at most `e^{−t}`. -/
private theorem lss_refQ_small {X : Matrix (Site l) (Site l) ℂ} (hX : ‖X‖ ≤ 1 / 2) {t : ℝ}
    (ht : 0 ≤ t) : ‖refQ X t‖ ≤ Real.exp (-t) := by
  set γ' := Real.exp (-t) with hγ'
  have hγ0 : 0 < γ' := Real.exp_pos _
  have hγ1 : γ' ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hT : ‖((1 - γ' : ℝ) : ℂ) • X‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc (1 - γ') * ‖X‖ ≤ 1 * (1 / 2) :=
          mul_le_mul (by linarith) hX (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  obtain ⟨-, hinv⟩ := lss_unit (lt_of_le_of_lt hT (by norm_num))
  have hinv2 : ‖(1 - ((1 - γ' : ℝ) : ℂ) • X)⁻¹‖ ≤ 2 := by
    refine hinv.trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  simp only [refQ]
  calc ‖((γ' : ℝ) : ℂ) • X * (1 - ((1 - γ' : ℝ) : ℂ) • X)⁻¹‖
      ≤ ‖((γ' : ℝ) : ℂ) • X‖ * ‖(1 - ((1 - γ' : ℝ) : ℂ) • X)⁻¹‖ := norm_mul_le _ _
    _ ≤ (γ' * (1 / 2)) * 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ0.le]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hX hγ0.le) hinv2 (norm_nonneg _)
          (by positivity)
    _ = γ' := by ring

/-- The lazy expansion of the reference flow (13.1) started at a contraction `X`: with
`a = γ'/(2 − γ')`, `γ' = e^{−t}`, `ρ = 1 − a` and `𝖯 = (I + X)/2`, for `J ≤ N`,
`‖X̄_t − a(1 + a)∑_{J ≤ i < N}ρ^i𝖯^{i+1}‖ ≤ a(1 + 2J) + 2ρ^N`. -/
private theorem lss_lazy_expand {X : Matrix (Site l) (Site l) ℂ} (hX : ‖X‖ ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) {J N : ℕ} (hJN : J ≤ N) :
    let γ' := Real.exp (-t)
    let a := γ' / (2 - γ')
    let Pz : Matrix (Site l) (Site l) ℂ := (1 / 2 : ℂ) • (1 + X)
    ‖refQ X t - ∑ i ∈ Finset.Ico J N, ((a * (1 + a) * (1 - a) ^ i : ℝ) : ℂ) • Pz ^ (i + 1)‖ ≤
      a * (1 + 2 * J) + 2 * (1 - a) ^ N := by
  intro γ' a Pz
  have hPzdef : Pz = (1 / 2 : ℂ) • (1 + X) := rfl
  obtain ⟨-, hU2, hWa, hR, -, hPz, -⟩ := lss_refQ hX ht
  rw [← hPzdef] at hU2 hWa hR hPz
  clear_value Pz
  set W := (1 - ((1 - a : ℝ) : ℂ) • Pz)⁻¹ with hW
  set ρ : ℝ := 1 - a with hρ
  have hγ0 : 0 < γ' := Real.exp_pos _
  have hγ1 : γ' ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2γ : 0 < 2 - γ' := by linarith
  have ha0 : 0 < a := div_pos hγ0 h2γ
  have ha1 : a ≤ 1 := by rw [div_le_one h2γ]; linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hNW : (1 - (ρ : ℂ) • Pz) * W = 1 := Matrix.mul_nonsing_inv _ hU2
  have hW0 : W - (ρ : ℂ) • (Pz * W) = 1 := by
    rw [← hNW, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hW1 : W = 1 + (ρ : ℂ) • (Pz * W) := by
    rw [← hW0]; abel
  have hWn : ∀ n : ℕ, W = (∑ i ∈ Finset.range n, ((ρ ^ i : ℝ) : ℂ) • Pz ^ i) +
      ((ρ ^ n : ℝ) : ℂ) • (Pz ^ n * W) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc W = (∑ i ∈ Finset.range n, ((ρ ^ i : ℝ) : ℂ) • Pz ^ i) +
            ((ρ ^ n : ℝ) : ℂ) • (Pz ^ n * W) := ih
        _ = (∑ i ∈ Finset.range n, ((ρ ^ i : ℝ) : ℂ) • Pz ^ i) +
            ((ρ ^ n : ℝ) : ℂ) • (Pz ^ n * (1 + (ρ : ℂ) • (Pz * W))) := by rw [← hW1]
        _ = _ := by
          rw [Finset.sum_range_succ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
            ← Matrix.mul_assoc, ← pow_succ, smul_add, smul_smul]
          push_cast
          rw [← pow_succ]
          abel
  -- `XW = (1 + a)𝖯W − I`
  have hX2 : X = (2 : ℂ) • Pz - 1 := by
    rw [hPzdef, smul_smul]
    norm_num
  have hXW : X * W = ((1 + a : ℝ) : ℂ) • (Pz * W) - 1 := by
    have hc : (2 : ℂ) = ((1 + a : ℝ) : ℂ) + (ρ : ℂ) := by push_cast [hρ]; ring
    calc X * W = ((2 : ℂ) • Pz - 1) * W := by rw [← hX2]
      _ = ((1 + a : ℝ) : ℂ) • (Pz * W) - (W - (ρ : ℂ) • (Pz * W)) := by
          rw [hc, Matrix.sub_mul, Matrix.one_mul, add_smul, Matrix.add_mul, Matrix.smul_mul,
            Matrix.smul_mul]
          abel
      _ = _ := by rw [hW0]
  -- `𝖯W` expanded to order `N`
  have hPWn : Pz * W = (∑ i ∈ Finset.range N, ((ρ ^ i : ℝ) : ℂ) • Pz ^ (i + 1)) +
      ((ρ ^ N : ℝ) : ℂ) • (Pz ^ (N + 1) * W) := by
    conv_lhs => rw [hWn N]
    rw [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_succ']
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, ← pow_succ']
  set SJ := ∑ i ∈ Finset.range J, ((ρ ^ i : ℝ) : ℂ) • Pz ^ (i + 1) with hSJ
  set SJN := ∑ i ∈ Finset.Ico J N, ((ρ ^ i : ℝ) : ℂ) • Pz ^ (i + 1) with hSJN
  set R' := ((ρ ^ N : ℝ) : ℂ) • (Pz ^ (N + 1) * W) with hR'
  have hT : ∑ i ∈ Finset.Ico J N, ((a * (1 + a) * (1 - a) ^ i : ℝ) : ℂ) • Pz ^ (i + 1) =
      (a : ℂ) • (((1 + a : ℝ) : ℂ) • SJN) := by
    rw [hSJN, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul]
    simp only [hρ]
    push_cast
    ring_nf
  have hkey : refQ X t - ∑ i ∈ Finset.Ico J N, ((a * (1 + a) * (1 - a) ^ i : ℝ) : ℂ) •
      Pz ^ (i + 1) = (a : ℂ) • (((1 + a : ℝ) : ℂ) • SJ) + (a : ℂ) • (((1 + a : ℝ) : ℂ) • R') -
        (a : ℂ) • 1 := by
    rw [hT, hR, Matrix.smul_mul, hXW, hPWn, ← Finset.sum_range_add_sum_Ico _ hJN]
    simp only [smul_sub, smul_add]
    abel
  rw [hkey]
  have hpow : ∀ k : ℕ, ‖Pz ^ (k + 1)‖ ≤ 1 := fun k =>
    (norm_pow_le' Pz (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg _) hPz)
  have hSJb : ‖SJ‖ ≤ J := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range J, ‖((ρ ^ i : ℝ) : ℂ) • Pz ^ (i + 1)‖ ≤ ∑ _i ∈ Finset.range J, (1 :
        ℝ) :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ0 i)]
            exact (mul_le_mul (pow_le_one₀ hρ0 hρ1) (hpow i) (norm_nonneg _)
              zero_le_one).trans (le_of_eq (one_mul 1))
      _ = J := by simp
  have hR'b : ‖R'‖ ≤ ρ ^ N * (1 / a) := by
    rw [hR', norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ0 N)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 N)
    calc ‖Pz ^ (N + 1) * W‖ ≤ ‖Pz ^ (N + 1)‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ 1 * (1 / a) := mul_le_mul (hpow N) hWa (norm_nonneg _) zero_le_one
      _ = 1 / a := one_mul _
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hn1a : ‖((1 + a : ℝ) : ℂ)‖ = 1 + a := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc ‖(a : ℂ) • (((1 + a : ℝ) : ℂ) • SJ) + (a : ℂ) • (((1 + a : ℝ) : ℂ) • R') - (a : ℂ) • 1‖
      ≤ a * ((1 + a) * ‖SJ‖) + a * ((1 + a) * ‖R'‖) + a * 1 := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_smul, norm_smul, hna, hn1a]
        · rw [norm_smul, norm_smul, hna, hn1a]
        · rw [norm_smul, hna, lss_norm_one]
    _ ≤ a * ((1 + a) * J) + a * ((1 + a) * (ρ ^ N * (1 / a))) + a * 1 := by gcongr
    _ = a * (1 + a) * J + (1 + a) * ρ ^ N + a := by field_simp
    _ ≤ a * (1 + 2 * J) + 2 * (1 - a) ^ N := by
        have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        have hρN : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
        have : a * (1 + a) * J ≤ a * 2 * J := by gcongr; linarith
        have : (1 + a) * ρ ^ N ≤ 2 * ρ ^ N := by gcongr; linarith
        nlinarith

/-- The geometric sum `∑_{i<N}(1 − a)^i ≤ 1/a` for `0 < a ≤ 1`. -/
private theorem lss_geom {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 - a) ^ i ≤ 1 / a := by
  have e := geom_sum_mul (1 - a) N
  have hp := pow_nonneg (show (0 : ℝ) ≤ 1 - a by linarith) N
  rw [le_div_iff₀ ha]
  nlinarith

/-- `|∑_z u_z g_z| ≤ (∑u²)^{1/2}(∑g²)^{1/2}`. -/
private theorem lss_abs_cs (u g : Site l → ℝ) :
    |∑ z, u z * g z| ≤ Real.sqrt (∑ z, u z ^ 2) * Real.sqrt (∑ z, g z ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u g
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => -u z) g
  simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

set_option maxHeartbeats 1000000 in
/-- The decomposition (13.5) at the data `d` of a node from the data `d_r` of an earlier node at
flow distance `t ≥ 0` (§13.9, the proof of (13.5) [cl:smooth]): if `𝒫^♮` and `Q` at `d` are
within `η` of the reference flows (13.1) from `d_r`, `‖𝒫^♮_r‖ ≤ 1`, `‖Q_r‖ ≤ 1/2`,
`c_r ≤ 4e^tc`, and the lazy iterates at `d_r` obey (13.41) [cl:heat] for `j > J` with
`ℓ_r/L ≤ e^{−t/2}`, then `𝒫 = 𝒯 + ℰ` with `‖𝒯‖_{L²(c)→∞} ≤ 16C` and
`‖ℰ‖ + ‖Q‖ ≤ 2η + e^{−t}(4 + 2J)`. -/
theorem lateSmoothSteps_split (d dr : RespData l) {t η C L0 : ℝ} (J : ℕ)
    (ht : 0 ≤ t) (hC : 0 < C) (hL0 : 0 ≤ L0) (hL0t : L0 ≤ Real.sqrt (Real.exp (-t)))
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a)
    (hmr : 0 < dr.m) (hβr : 0 < dr.β) (hyr : ∀ a, 0 < dr.y a)
    (hrevr : ∀ a b, dr.mass a * dr.P a b = dr.mass b * dr.P b a)
    (hPr1 : ‖pNat dr‖ ≤ 1) (hQr : ‖analyticQ dr.G dr.β‖ ≤ 1 / 2)
    (hθ : ∀ a, dr.mass a ≤ 4 * Real.exp t * d.mass a)
    (hheat : ∀ j : ℕ, J < j → ∀ f : Site l → ℝ,
      ∑ x, dr.mass x * ((lazyP (of dr.P) ^ j) *ᵥ f) x ^ 2 ≤
        (C * (j : ℝ) ^ (-(1 / 2 : ℝ)) + C * L0) ^ 2 * (∑ x, dr.mass x * |f x|) ^ 2)
    (hPk : ‖pNat d - refQ (pNat dr) t‖ ≤ η)
    (hQk : ‖analyticQ d.G d.β - refQ (analyticQ dr.G dr.β) t‖ ≤ η) :
    ∃ (T R : Matrix (Site l) (Site l) ℝ) (e : ℝ),
      (∀ a b, d.P a b = T a b + R a b) ∧ (∀ a b, 0 ≤ T a b) ∧
      (∀ a b, d.mass a * T a b = d.mass b * T b a) ∧
      (∀ a b, d.mass a * R a b = d.mass b * R b a) ∧
      (∀ (f : Site l → ℝ) a, |(T *ᵥ f) a| ≤ 16 * C * Real.sqrt (∑ b, d.mass b * f b ^ 2)) ∧
      (∀ f : Site l → ℝ, ∑ a, d.mass a * (R *ᵥ f) a ^ 2 ≤ e ^ 2 * ∑ a, d.mass a * f a ^ 2) ∧
      0 ≤ e ∧ e + opNorm (analyticQ d.G d.β) ≤ 2 * η + Real.exp (-t) * (4 + 2 * J) := by
  set γ' := Real.exp (-t) with hγ'
  set a := γ' / (2 - γ') with ha
  have hγ0 : 0 < γ' := Real.exp_pos _
  have hγ1 : γ' ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2γ : 0 < 2 - γ' := by linarith
  have ha0 : 0 < a := div_pos hγ0 h2γ
  have haγ : a ≤ γ' := by rw [ha, div_le_iff₀ h2γ]; nlinarith
  have ha1 : a ≤ 1 := haγ.trans hγ1
  have hρ0 : 0 ≤ 1 - a := by linarith
  have hρ1 : 1 - a < 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hγ0 hρ1
  set N := max N₀ J with hN
  have hJN : J ≤ N := le_max_right _ _
  have hρN : (1 - a) ^ N ≤ γ' :=
    (pow_le_pow_of_le_one hρ0 hρ1.le (le_max_left _ _)).trans hN₀.le
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hPk
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ x, d.mass x = d.h * d.y x ^ 2 := fun x => rfl
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.mpr hh
  have hsm : ∀ x, Real.sqrt (d.mass x) = Real.sqrt d.h * d.y x := fun x => by
    rw [hmass, Real.sqrt_mul hh.le, Real.sqrt_sq (hy x).le]
  -- the counting lazy matrix at `r` and the tail of the lazy expansion
  set Pn := lateSmoothSteps_lazyN dr with hPn
  have hPn0 : ∀ x z, 0 ≤ Pn x z := fun x z => by
    simp only [hPn, lateSmoothSteps_lazyN, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        of_apply,
      smul_eq_mul]
    split_ifs <;> positivity
  have hPnsym : Pnᵀ = Pn := by
    ext x z
    simp only [hPn, lateSmoothSteps_lazyN, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.add_apply,
      Matrix.one_apply, of_apply, lateSmoothSteps_pnat_symm dr hmr hβr hyr hrevr z x]
    by_cases h : z = x
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hPnC : (1 / 2 : ℂ) • (1 + pNat dr) = Pn.map (fun r : ℝ => (r : ℂ)) := by
    ext x z
    simp only [hPn, lateSmoothSteps_lazyN, pNat, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply,
      of_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hpowmap : ∀ k : ℕ, (Pn ^ k).map (fun r : ℝ => (r : ℂ)) =
      (Pn.map (fun r : ℝ => (r : ℂ))) ^ k := fun k => by
    have := map_pow (Complex.ofRealHom.mapMatrix (m := Site l)) Pn k
    simp only [RingHom.mapMatrix_apply] at this
    exact this
  set c : ℕ → ℝ := fun i => a * (1 + a) * (1 - a) ^ i with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by simp only [hc]; positivity
  set Tt : Matrix (Site l) (Site l) ℝ := ∑ i ∈ Finset.Ico J N, c i • Pn ^ (i + 1) with hTt
  have hTtapp : ∀ x z, Tt x z = ∑ i ∈ Finset.Ico J N, c i * (Pn ^ (i + 1)) x z := fun x z => by
    simp only [hTt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hTtC : Tt.map (fun r : ℝ => (r : ℂ)) = ∑ i ∈ Finset.Ico J N,
      ((a * (1 + a) * (1 - a) ^ i : ℝ) : ℂ) • ((1 / 2 : ℂ) • (1 + pNat dr)) ^ (i + 1) := by
    rw [hPnC]
    ext x z
    simp only [Matrix.map_apply, hTtapp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpowmap]
    simp only [Matrix.map_apply, hc]
    push_cast
    ring
  have hTt0 : ∀ x z, 0 ≤ Tt x z := fun x z => by
    rw [hTtapp]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (lss_pow_nonneg hPn0 _ x z)
  have hTtsym : ∀ x z, Tt x z = Tt z x := fun x z => by
    rw [hTtapp, hTtapp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.transpose_apply (Pn ^ (i + 1)) z x, Matrix.transpose_pow, hPnsym]
  -- the rows of the tail from (13.41) [cl:heat]
  have hrow : ∀ x, Real.sqrt (∑ z, Tt x z ^ 2) ≤ 16 * C * Real.sqrt (d.mass x) := by
    intro x
    set K : ℕ → ℝ := fun j => C * (j : ℝ) ^ (-(1 / 2 : ℝ)) + C * L0 with hK
    have hK0 : ∀ j, 0 ≤ K j := fun j => by simp only [hK]; positivity
    have hrj : ∀ i ∈ Finset.Ico J N, Real.sqrt (∑ z, (Pn ^ (i + 1)) x z ^ 2) ≤
        K (i + 1) * Real.sqrt (dr.mass x) := by
      intro i hi
      have hJi : J < i + 1 := by have := (Finset.mem_Ico.mp hi).1; omega
      have h := lss_row dr hmr hβr hyr hrevr (hheat (i + 1) hJi) x
      calc Real.sqrt (∑ z, (Pn ^ (i + 1)) x z ^ 2) ≤ Real.sqrt (K (i + 1) ^ 2 * dr.mass x) :=
            Real.sqrt_le_sqrt h
        _ = K (i + 1) * Real.sqrt (dr.mass x) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hK0 _)]
    have h1 : Real.sqrt (∑ z, Tt x z ^ 2) ≤
        ∑ i ∈ Finset.Ico J N, c i * (K (i + 1) * Real.sqrt (dr.mass x)) := by
      have hm' := lss_mink (Finset.Ico J N) c (fun i z => (Pn ^ (i + 1)) x z)
      simp only [← hTtapp] at hm'
      refine hm'.trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_of_nonneg (hc0 i)]
      exact mul_le_mul_of_nonneg_left (hrj i hi) (hc0 i)
    have h2 : ∑ i ∈ Finset.Ico J N, c i * (K (i + 1) * Real.sqrt (dr.mass x)) ≤
        ∑ i ∈ Finset.range N, c i * (K (i + 1) * Real.sqrt (dr.mass x)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr
        (Finset.mem_Ico.mp hi).2) fun i _ _ =>
          mul_nonneg (hc0 i) (mul_nonneg (hK0 _) (Real.sqrt_nonneg _))
    have hser := lss_series ha0 ha1 N
    have hgeo := lss_geom ha0 ha1 N
    have h3 : ∑ i ∈ Finset.range N, c i * K (i + 1) ≤ a * (1 + a) * (C * (3 / Real.sqrt a) +
        C * L0 * (1 / a)) := by
      have e : ∀ i ∈ Finset.range N, c i * K (i + 1) = a * (1 + a) * (C * ((1 - a) ^ i *
          ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) + C * L0 * (1 - a) ^ i) := fun i _ => by
        simp only [hc, hK]
        push_cast
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hCL : 0 ≤ C * L0 := by positivity
      gcongr
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hsaγ : Real.sqrt a ≤ Real.sqrt γ' := Real.sqrt_le_sqrt haγ
    have hu : Real.sqrt γ' * Real.sqrt (Real.exp t) = 1 := by
      rw [← Real.sqrt_mul hγ0.le, hγ', ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Real.sqrt_one]
    have hsr : Real.sqrt (dr.mass x) ≤ 2 * Real.sqrt (Real.exp t) * Real.sqrt (d.mass x) := by
      calc Real.sqrt (dr.mass x) ≤ Real.sqrt (4 * Real.exp t * d.mass x) := Real.sqrt_le_sqrt (hθ x)
        _ = 2 * Real.sqrt (Real.exp t) * Real.sqrt (d.mass x) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have e4 : a * (1 + a) * (C * (3 / Real.sqrt a) + C * L0 * (1 / a)) =
        (1 + a) * (3 * C * Real.sqrt a + C * L0) := by
      field_simp
      linear_combination (-3 : ℝ) * Real.mul_self_sqrt ha0.le
    have hS0 : 0 ≤ Real.sqrt (Real.exp t) := Real.sqrt_nonneg _
    have hmx : 0 ≤ Real.sqrt (d.mass x) := Real.sqrt_nonneg _
    calc Real.sqrt (∑ z, Tt x z ^ 2)
        ≤ (∑ i ∈ Finset.range N, c i * K (i + 1)) * Real.sqrt (dr.mass x) := by
          refine (h1.trans h2).trans (le_of_eq ?_)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ((1 + a) * (3 * C * Real.sqrt a + C * L0)) *
          (2 * Real.sqrt (Real.exp t) * Real.sqrt (d.mass x)) := by
          rw [← e4]
          exact mul_le_mul h3 hsr (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (2 * (3 * C * Real.sqrt γ' + C * Real.sqrt γ')) *
          (2 * Real.sqrt (Real.exp t) * Real.sqrt (d.mass x)) := by
          gcongr
          · linarith
      _ = 16 * C * (Real.sqrt γ' * Real.sqrt (Real.exp t)) * Real.sqrt (d.mass x) := by ring
      _ = 16 * C * Real.sqrt (d.mass x) := by rw [hu, mul_one]
  -- the error part in counting coordinates
  set Pk : Matrix (Site l) (Site l) ℝ := of fun x z => d.β * ‖d.G x z‖ ^ 2 with hPk'
  have hPkC : Pk.map (fun r : ℝ => (r : ℂ)) = pNat d := by
    ext x z
    simp [hPk', pNat]
  set e := η + (a * (1 + 2 * J) + 2 * (1 - a) ^ N) with he
  have hRt : ‖(Pk - Tt).map (fun r : ℝ => (r : ℂ))‖ ≤ e := by
    have hsub : (Pk - Tt).map (fun r : ℝ => (r : ℂ)) =
        Pk.map (fun r : ℝ => (r : ℂ)) - Tt.map (fun r : ℝ => (r : ℂ)) := by
      ext x z
      simp
    rw [hsub, hPkC, hTtC]
    have hexp := lss_lazy_expand hPr1 ht hJN
    calc _ ≤ ‖pNat d - refQ (pNat dr) t‖ + ‖refQ (pNat dr) t - ∑ i ∈ Finset.Ico J N,
          ((a * (1 + a) * (1 - a) ^ i : ℝ) : ℂ) • ((1 / 2 : ℂ) • (1 + pNat dr)) ^ (i + 1)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ e := add_le_add hPk hexp
  -- the two parts in field coordinates
  set T : Matrix (Site l) (Site l) ℝ := of fun x z => Tt x z * d.y z / d.y x with hT
  set R : Matrix (Site l) (Site l) ℝ := of fun x z => d.P x z - T x z with hR
  have hPeq : ∀ x z, d.P x z = Pk x z * d.y z / d.y x := fun x z => by
    rw [lateSmoothSteps_P_eq d hm hβ hy, hPk', of_apply]
  have hTsym : ∀ x z, d.mass x * T x z = d.mass z * T z x := fun x z => by
    simp only [hT, of_apply, hmass]
    rw [hTtsym x z]
    have := hy x
    have := hy z
    field_simp
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨T, R, e, fun x z => by simp only [hR, of_apply]; ring, fun x z => ?_, hTsym,
    fun x z => ?_, fun f x => ?_, fun f => ?_, by positivity, ?_⟩
  · simp only [hT, of_apply]
    have := hy x
    have := hy z
    have := hTt0 x z
    positivity
  · simp only [hR, of_apply, mul_sub]
    rw [hrev x z, hTsym x z]
  · -- `‖𝒯‖_{L²(c)→∞}`
    set g : Site l → ℝ := fun z => Real.sqrt d.h * d.y z * f z with hg
    have hg2 : ∑ z, g z ^ 2 = ∑ b, d.mass b * f b ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hg, hmass, mul_pow, Real.sq_sqrt hh.le]
    have e1 : (T *ᵥ f) x = (∑ z, Tt x z * g z) / (Real.sqrt d.h * d.y x) := by
      simp only [mulVec, dotProduct, hT, of_apply, hg]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hy x
      field_simp
    rw [e1, abs_div, abs_of_pos (mul_pos hsh (hy x)), div_le_iff₀ (mul_pos hsh (hy x))]
    have hcs := lss_abs_cs (Tt x) g
    rw [hg2] at hcs
    have hr := hrow x
    rw [hsm x] at hr
    calc |∑ z, Tt x z * g z| ≤ Real.sqrt (∑ z, Tt x z ^ 2) * Real.sqrt (∑ b, d.mass b * f b ^ 2) :=
          hcs
      _ ≤ 16 * C * (Real.sqrt d.h * d.y x) * Real.sqrt (∑ b, d.mass b * f b ^ 2) :=
          mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
      _ = _ := by ring
  · -- `‖ℰ‖_{L²(c)→L²(c)} ≤ e`
    set g : Site l → ℝ := fun z => Real.sqrt d.h * d.y z * f z with hg
    have hg2 : ∑ z, g z ^ 2 = ∑ b, d.mass b * f b ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hg, hmass, mul_pow, Real.sq_sqrt hh.le]
    have e1 : ∀ x, d.mass x * (R *ᵥ f) x ^ 2 = ((Pk - Tt) *ᵥ g) x ^ 2 := fun x => by
      have hx : (R *ᵥ f) x = ((Pk - Tt) *ᵥ g) x / (Real.sqrt d.h * d.y x) := by
        simp only [mulVec, dotProduct, hR, hT, of_apply, hg, Matrix.sub_apply, hPeq]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        have := hy x
        field_simp
      rw [hx, hmass, div_pow, mul_pow, Real.sq_sqrt hh.le]
      have := hy x
      field_simp
    rw [Finset.sum_congr rfl fun x _ => e1 x, ← hg2]
    refine (lss_real_quad (Pk - Tt) g).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hRt 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · -- `‖ℰ‖ + ‖Q‖`
    rw [lateSmoothSteps_opNorm_eq]
    have hQ : ‖analyticQ d.G d.β‖ ≤ η + γ' := by
      calc ‖analyticQ d.G d.β‖ ≤ ‖analyticQ d.G d.β - refQ (analyticQ dr.G dr.β) t‖ +
            ‖refQ (analyticQ dr.G dr.β) t‖ := norm_le_norm_sub_add _ _
        _ ≤ η + γ' := add_le_add hQk (lss_refQ_small hQr ht)
    have : a * (1 + 2 * J) ≤ γ' * (1 + 2 * J) := by gcongr
    rw [he]
    nlinarith

/-- The flow comparison on a window of nodes `[r, r + K]` (§13.9, the proof of (13.5)
[cl:smooth]): if `‖X_j‖ ≤ 1` there, the increments of `X` are those of `dX = (−X + X²)ds + dS`
up to `ε_i`, and `S` moves by at most `σ` from node `r`, then `X_{r+K}` is within
`σ + (∑_i(3σΔs_i + ε_i + 6V²Δs_i²))e^{3(s_{r+K} − s_r)}` of the reference flow (13.1)
`X̄_{s_{r+K} − s_r}` started at `X_r`, `V` the number of sites. -/
theorem lateSmoothSteps_window {X S : ℕ → Matrix (Site l) (Site l) ℂ} {s ε : ℕ → ℝ} {r K : ℕ}
    {σ : ℝ} (hs : ∀ j, s j ≤ s (j + 1)) (hX : ∀ i ≤ K, ‖X (r + i)‖ ≤ 1)
    (hS : ∀ i ≤ K, ‖S (r + i) - S r‖ ≤ σ)
    (hstep : ∀ i < K, ‖X (r + i + 1) - X (r + i) - ((s (r + i + 1) - s (r + i) : ℝ) : ℂ) •
        (-X (r + i) + X (r + i) * X (r + i)) - (S (r + i + 1) - S (r + i))‖ ≤ ε i) :
    ‖X (r + K) - refQ (X r) (s (r + K) - s r)‖ ≤
      σ + (∑ i ∈ Finset.range K, (3 * σ * (s (r + i + 1) - s (r + i)) + ε i +
        6 * (Fintype.card (Site l) : ℝ) ^ 2 * (s (r + i + 1) - s (r + i)) ^ 2)) *
        Real.exp (3 * (s (r + K) - s r)) := by
  have hX0 : ‖X r‖ ≤ 1 := by simpa using hX 0 (Nat.zero_le _)
  have hmono : ∀ i, s r ≤ s (r + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact ih.trans (by rw [← add_assoc]; exact hs _)
  set Ψ : ℕ → Matrix (Site l) (Site l) ℂ := fun i => refQ (X r) (s (r + i) - s r) with hΨ
  set E : ℕ → Matrix (Site l) (Site l) ℂ := fun i => X (r + i) - Ψ i - (S (r + i) - S r) with hE
  set Δ : ℕ → ℝ := fun i => s (r + i + 1) - s (r + i) with hΔ
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => sub_nonneg.mpr (hs _)
  set e : ℕ → ℝ := fun i => 3 * σ * Δ i + ε i + 6 * (Fintype.card (Site l) : ℝ) ^ 2 * Δ i ^ 2
    with he
  have hσ : 0 ≤ σ := (norm_nonneg _).trans (hS 0 (Nat.zero_le _))
  have hε : ∀ i < K, 0 ≤ ε i := fun i hi => (norm_nonneg _).trans (hstep i hi)
  have hΨn : ∀ i, ‖Ψ i‖ ≤ 1 := fun i =>
    ((lss_refQ hX0 (sub_nonneg.mpr (hmono i))).2.2.2.2.2.2).trans hX0
  have hE0 : ‖E 0‖ = 0 := by
    simp only [hE, hΨ, add_zero, sub_self, lss_refQ_zero, norm_zero]
  have hrec : ∀ i < K, ‖E (i + 1)‖ ≤ (1 + 3 * Δ i) * ‖E i‖ + e i := by
    intro i hi
    have hstep' := hstep i hi
    have hlip := lss_lip (hX i hi.le) (hΨn i)
    have hrs := lss_refQ_step hX0 (sub_nonneg.mpr (hmono i)) (hΔ0 i)
    have ht : s (r + i) - s r + Δ i = s (r + (i + 1)) - s r := by
      simp only [hΔ, ← add_assoc]; ring
    rw [ht] at hrs
    have hdec : E (i + 1) = (X (r + i + 1) - X (r + i) - ((Δ i : ℝ) : ℂ) •
        (-X (r + i) + X (r + i) * X (r + i)) - (S (r + i + 1) - S (r + i))) + E i +
        ((Δ i : ℝ) : ℂ) • ((-X (r + i) + X (r + i) * X (r + i)) - (-Ψ i + Ψ i * Ψ i)) -
        (Ψ (i + 1) - Ψ i - ((Δ i : ℝ) : ℂ) • (-Ψ i + Ψ i * Ψ i)) := by
      simp only [hE, ← add_assoc]
      rw [smul_sub]
      abel
    have hXΨ : ‖X (r + i) - Ψ i‖ ≤ ‖E i‖ + σ := by
      have : X (r + i) - Ψ i = E i + (S (r + i) - S r) := by simp only [hE]; abel
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hS i hi.le))
    rw [hdec]
    have hΔn : ‖((Δ i : ℝ) : ℂ)‖ = Δ i := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hΔ0 i)]
    calc _ ≤ ε i + ‖E i‖ + Δ i * (3 * (‖E i‖ + σ)) +
          6 * (Fintype.card (Site l) : ℝ) ^ 2 * Δ i ^ 2 := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add hstep' le_rfl)) ?_)) hrs)
          rw [norm_smul, hΔn]
          exact mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hXΨ
            (by norm_num))) (hΔ0 i)
      _ = (1 + 3 * Δ i) * ‖E i‖ + e i := by simp only [he]; ring
  have hgr := typicalImproveSteps_gronwall (fun i => ‖E i‖) Δ (fun i => if i < K then e i else 0)
    (x := 3) (by norm_num) hΔ0 (fun i => by
      split_ifs with h
      · simp only [he]; have := hε i h; have := hΔ0 i; positivity
      · exact le_rfl) (norm_nonneg _) K (fun i hi => by simpa [hi] using hrec i hi)
  have hsumΔ : ∑ i ∈ Finset.range K, Δ i = s (r + K) - s r := by
    have := Finset.sum_range_sub (fun i => s (r + i)) K
    simp only [add_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp only [hΔ, add_assoc]
  have hsume : ∑ i ∈ Finset.range K, (if i < K then e i else 0) = ∑ i ∈ Finset.range K, e i :=
    Finset.sum_congr rfl fun i hi => by simp only [Finset.mem_range.mp hi, ite_true]
  rw [hE0, zero_add, hsume, hsumΔ] at hgr
  have hfin : X (r + K) - refQ (X r) (s (r + K) - s r) = E K + (S (r + K) - S r) := by
    simp only [hE, hΨ]; abel
  rw [hfin]
  calc ‖E K + (S (r + K) - S r)‖ ≤ ‖E K‖ + σ := (norm_add_le _ _).trans
        (add_le_add le_rfl (hS K le_rfl))
    _ ≤ _ := by
        rw [add_comm]
        refine add_le_add le_rfl (le_trans hgr (le_of_eq ?_))
        simp only [he, hΔ]

/-- At a positive root with reversible stochastic `𝒫`, the counting matrix `𝒫^♮ = β|G|^{∘2}`
has Hilbert operator norm at most `1` (§13.1: `𝒫^♮` is conjugate to `𝒫`; Schur test with the
weights `y`). -/
theorem lateSmoothSteps_pnat_le (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a)
    (hrow : ∀ a, ∑ b, d.P a b = 1) : ‖pNat d‖ ≤ 1 := by
  set S : Site l → Site l → ℝ := fun a b => d.β * ‖d.G a b‖ ^ 2 with hSdef
  have hS0 : ∀ a b, 0 ≤ S a b := fun a b => by simp only [hSdef]; positivity
  have hSs : ∀ a b, S a b = S b a := lateSmoothSteps_pnat_symm d hm hβ hy hrev
  have hSy : ∀ a, ∑ b, S a b * d.y b = d.y a := by
    intro a
    have h := hrow a
    simp only [lateSmoothSteps_P_eq d hm hβ hy] at h
    rw [← Finset.sum_div, div_eq_one_iff_eq (hy a).ne'] at h
    exact h
  refine lateSmoothSteps_norm_le zero_le_one fun x => ?_
  have hrowb : ∀ a, ‖(pNat d *ᵥ x) a‖ ^ 2 ≤ d.y a * ∑ b, S a b * ‖x b‖ ^ 2 / d.y b := by
    intro a
    have h1 : ‖(pNat d *ᵥ x) a‖ ≤ ∑ b, S a b * ‖x b‖ := by
      simp only [mulVec, dotProduct, pNat, of_apply]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS0 a b)]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b => Real.sqrt (S a b * d.y b)) (fun b => Real.sqrt (S a b / d.y b) * ‖x b‖)
    have e1 : ∀ b, Real.sqrt (S a b * d.y b) * (Real.sqrt (S a b / d.y b) * ‖x b‖) =
        S a b * ‖x b‖ := fun b => by
      rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hS0 a b) (hy b).le)]
      have : S a b * d.y b * (S a b / d.y b) = S a b ^ 2 := by
        have := (hy b).ne'
        field_simp
      rw [this, Real.sqrt_sq (hS0 a b)]
    have e2 : ∀ b, Real.sqrt (S a b * d.y b) ^ 2 = S a b * d.y b := fun b =>
      Real.sq_sqrt (mul_nonneg (hS0 a b) (hy b).le)
    have e3 : ∀ b, (Real.sqrt (S a b / d.y b) * ‖x b‖) ^ 2 = S a b * ‖x b‖ ^ 2 / d.y b :=
      fun b => by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (hS0 a b) (hy b).le)]
        ring
    simp only [e1, e2, e3, hSy a] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc ∑ a, ‖(pNat d *ᵥ x) a‖ ^ 2 ≤ ∑ a, d.y a * ∑ b, S a b * ‖x b‖ ^ 2 / d.y b :=
        Finset.sum_le_sum fun a _ => hrowb a
    _ = ∑ b, ‖x b‖ ^ 2 / d.y b * ∑ a, S b a * d.y a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [hSs a b]
        ring
    _ = 1 ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
        rw [one_pow, one_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hSy b]
        have := (hy b).ne'
        field_simp

end Norm

set_option maxHeartbeats 1000000 in
/-- The derivative caps of `𝒫^♮ = β|G|^{∘2}` on a step ball (§13.9, the noise of (13.12)
[cl:analytic] for `X = 𝒫^♮`): at a state of the prefix `0 ≤ s ≤ C_T log 𝔪` where the node
conditions hold, along the continuation step from `ν₀` the entries of `𝒫^♮` are `C³` on the ball
`‖Z' − Z‖_∞ + |s' − s| < V^{−A₁}/C₁`, `V = l²`, with derivatives of order `1` to `3` at most
`C₁V^{A₁}`; the continuation step succeeds on the ball. -/
private theorem lss_pNatCaps (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    (∀ q ∈ W, (contStep E (1 / 𝔪) ρ q ν₀).isSome) ∧ ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => pNat d) ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j
        (fun q' => comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => pNat d) ν₀ q' a b) q‖ ≤
          C₁ * V ^ A₁ := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪w, -, hwin⟩ := typicalImproveSteps_window aE haE
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  set Ca := 4 / min 1 cg with hCadef
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch Ca hCa
  obtain ⟨Cf, hCf, hXc⟩ := fourthX_caps
  set cY := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  set C₁ := max (1000 * Ca) (9 * Cf * (Cd + 36) ^ 6) with hC₁
  set A₁ := max (6 * A + 14) (18 + aρ) with hA₁
  refine ⟨C₁, A₁, max (max 𝔪b 𝔪w) (max (1000 * Ca) (max 64 (Real.exp (2 / cY)))),
    le_trans (by linarith) (le_max_left _ _), le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg V ρ W
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪w : 𝔪w ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪r := le_trans (le_max_right _ _) h𝔪
  have h𝔪Ca : 1000 * Ca ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪r
  have h𝔪64 : 64 ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪r
  have h𝔪e : Real.exp (2 / cY) ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪r
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hYlo, hYhi, hre⟩ := hwin 𝔪 h𝔪w l hl E hE m hm
  have hlog2 : 2 / cY ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (2 / cY)]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  have hY2 : 2 ≤ m.im := by
    have := mul_le_mul_of_nonneg_left hlog2 hcY0.le
    rw [mul_div_cancel₀ _ hcY0.ne'] at this
    linarith
  have hY0 : 0 < m.im := by linarith
  have hlog𝔪 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have h𝔪8 : 𝔪 ^ 8 ≤ V := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  have h𝔪78 : 𝔪 ^ 7 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have h𝔪2 : 𝔪 ^ 2 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) h𝔪8
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hes : Real.exp p.2 ≤ 𝔪 ^ 7 := by
    calc Real.exp p.2 ≤ Real.exp (CT * Real.log 𝔪) := Real.exp_le_exp.mpr hsT
      _ = 𝔪 ^ CT := by rw [Real.rpow_def_of_pos h𝔪0, mul_comm]
      _ ≤ 𝔪 ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 hCT
      _ = 𝔪 ^ 7 := by norm_cast
  have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hS3 : Real.exp (p.2 + 1) ≤ 3 * 𝔪 ^ 7 := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos p.2, Real.exp_pos 1]
  -- the branch at the node
  obtain ⟨hst, hνp, hsomeU, hy, -, -⟩ :=
    hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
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
    have hmn : ‖m‖ ≤ 1 / 2 + m.im := (Complex.norm_le_abs_re_add_abs_im m).trans
      (by rw [abs_of_pos hY0]; linarith)
    have hna : ‖ν₀ a‖ ≤ 1 / 2 + m.im + m.im / 8 := by
      have := norm_le_norm_add_norm_sub' (ν₀ a) m
      linarith
    have hia : 1 / (ν₀ a).im ≤ 1 := by
      rw [div_le_one (by linarith [(hyν a).1])]
      linarith [(hyν a).1]
    change ‖ν₀ a‖ + 1 / (ν₀ a).im ≤ V
    nlinarith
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

/-- The step ball `{‖Z' − Z‖_∞ + |s' − s| < r}` is open and convex. -/
private theorem lss_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
    simp only [Prod.fst_add, Prod.smul_fst]; module
  have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
    rw [e2]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases le_total (‖x.1 - p.1‖ + |x.2 - p.2|) (‖y.1 - p.1‖ + |y.2 - p.2|) with h | h
  · nlinarith
  · nlinarith

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem lss_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

set_option maxHeartbeats 1000000 in
/-- One grid step of `𝒫^♮` from a good node `k < n` whose step lies in the ball of radius
`V^{−A₁}/C₁`, `V = l²` (§13.9, the grid form of (13.12) [cl:analytic] for `X = 𝒫^♮`): the
positive solution continues through the continuation step, and each entry of `𝒫^♮` moves by
`Δs·𝓛X + ∑_y ΔZ_y∂_yX + (v/2)(wᵀHw − tr H)` plus a remainder at most
`C₁V^{A₁}(‖ΔZ‖_∞³ + Δs^{3/2})`, `H = (∂²_{yy'}X)`, `ΔZ = √v w`. -/
theorem lateSmoothSteps_pNatExpand (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (ω : GridSpace (Site l) n Ωs) (k : ℕ), k < n → comparisonStep_good E 𝔪 cg ρ m g ω k →
    let ν₀ := (rootPath E γ ρ m g ω k).getD 0
    let p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k)
    let ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω
    let Δs := gridTime g (k + 1) - gridTime g k
    let w : Site l → ℂ := fun y => (drawAt ω k y : ℂ)
    ‖ΔZ‖ + Δs < 1 / C₁ * V ^ (-A₁) →
    rootPath E γ ρ m g ω (k + 1) =
        some ((contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν₀).getD 0) ∧
      ∀ a b : Site l,
        let F := comparisonNode_fn E γ m.im ρ (fun d => pNat d) ν₀
        let H := comparisonStep_quad F p a b
        ‖pNat (clData E γ m.im (gridX g γ (k + 1) ω, gridTime g (k + 1))
              ((rootPath E γ ρ m g ω (k + 1)).getD 0)) a b -
            pNat (clData E γ m.im p ν₀) a b - (Δs : ℂ) * genM γ F p a b -
            (∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b) -
            ((g.stepVarN γ k / 2 : ℝ) : ℂ) * (w ⬝ᵥ (H *ᵥ w) - H.trace)‖ ≤
          C₁ * V ^ A₁ * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ := lss_pNatCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨3 * C₁, A₁ + 1, max (max 𝔪c 𝔪b) 1, by linarith, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT γ V ρ ω k hk hgood ν₀ p ΔZ Δs w hball
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hγ0 : 0 ≤ γ := by positivity
  have hs0 : 0 ≤ p.2 := (typicalImproveSteps_time g k).1
  have hsT : p.2 ≤ CT * Real.log 𝔪 := (typicalImproveSteps_time g k).2.1.trans hT
  have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
  obtain ⟨hsome, hc⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, hνp, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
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
  obtain ⟨hWo, hWc⟩ := lss_W p r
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
  intro a b F H
  obtain ⟨hFd, hFb⟩ := hc a b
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
  have e1 : pNat (clData E γ m.im (gridX g γ (k + 1) ω, gridTime g (k + 1))
      ((rootPath E γ ρ m g ω (k + 1)).getD 0)) a b = F q a b := by
    rw [hsucc]
    rfl
  have e2 : pNat (clData E γ m.im p ν₀) a b = F p a b := by
    change _ = pNat (clData E γ m.im p ((contStep E γ ρ p ν₀).getD 0)) a b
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
    rw [iteratedFDeriv_two_apply, lss_bilin, hZ]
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

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
private theorem lss_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u : E')
    (hf : ∀ t : ℝ, Measurable fun ω => f ω (x ω + t • u))
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (f ω) (x ω)) :
    Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) u) := by
  have h0 : Measurable fun ω => f ω (x ω) := by simpa using hf 0
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => S.indicator fun ω =>
    ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω))) (fun N => ?_) ?_
  · exact (((hf _).sub h0).const_smul ((N : ℝ) + 1)).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact ((hd ω hω).hasFDerivAt.lim_real u).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

/-- A second directional derivative, taken where the function is differentiable near the
point and its derivative is differentiable at the point, and `0` elsewhere, is measurable
when every translate along the two directions is. -/
private theorem lss_meas_fderiv2 {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u v : E') {r : ℝ} (hr : 0 < r)
    (hf : ∀ t t' : ℝ, Measurable fun ω => f ω (x ω + t • u + t' • v))
    (hd : ∀ ω ∈ S, ∀ z, ‖z - x ω‖ < r → DifferentiableAt ℝ (f ω) z)
    (hd2 : ∀ ω ∈ S, DifferentiableAt ℝ (fderiv ℝ (f ω)) (x ω)) :
    Measurable (S.indicator fun ω => iteratedFDeriv ℝ 2 (f ω) (x ω) ![u, v]) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖u‖ / r)
  have hc : ∀ N : ℕ, ‖((N : ℝ) + N₀ + 1)⁻¹ • u‖ < r := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + N₀ + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at hN₀
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmeas : ∀ c : ℝ, ‖c • u‖ < r →
      Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω + c • u) v) := fun c hcu =>
    lss_meas_fderiv hS v (fun t => hf c t) fun ω hω => hd ω hω _ (by simpa using hcu)
  have h0 : Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) v) := by
    simpa using hmeas 0 (by simpa using hr)
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => fun ω =>
    ((N : ℝ) + N₀ + 1) • (S.indicator (fun ω => fderiv ℝ (f ω)
      (x ω + ((N : ℝ) + N₀ + 1)⁻¹ • u) v) ω - S.indicator (fun ω => fderiv ℝ (f ω) (x ω) v) ω))
    (fun N => ((hmeas _ (hc N)).sub h0).const_smul ((N : ℝ) + N₀ + 1)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω]
    rw [iteratedFDeriv_two_apply]
    have hlim := ((hd2 ω hω).hasFDerivAt.lim_real u).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ)
        (tendsto_atTop_add_const_right _ (N₀ : ℝ) tendsto_natCast_atTop_atTop))
    have happ := ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp hlim
    refine happ.congr fun N => ?_
    simp [Function.comp_def]
  · simp only [Set.indicator_of_notMem hω, sub_zero, smul_zero]
    exact tendsto_const_nhds

end Limits

/-- Complex matrix inversion is Borel. -/
private theorem lss_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

/-- `𝒫^♮` along the continuation step is a Borel function of the state and the previous
root. -/
private theorem lss_pNat_fn_meas (E γ Y ρ : ℝ) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ (fun d => pNat d) q.2 q.1 := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).G := by
    simp only [clData]
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (lss_meas_inv hP.measurable)
  have hβ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).β := by
    simp only [clData, remVar]
    fun_prop
  have hX : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => pNat (clData E γ Y q.1 q.2) :=
      by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [pNat, of_apply]
    have := hG.eval_matrix (i := a) (j := b)
    fun_prop
  exact hX.comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2)

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem lss_gridX_meas {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- A function of the state that is `C³` on a step ball is `C³` in `Z` at fixed `s` inside it. -/
private theorem lss_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} {r : ℝ}
    (hF : ContDiffOn ℝ 3 F {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}) {Z : Site l → ℝ}
    (hZ : ‖Z - p.1‖ < r) : ContDiffAt ℝ 3 (fun Z' => F (Z', p.2)) Z := by
  have hW := (lss_W p r).1
  have hmem : (Z, p.2) ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
    simpa using hZ
  exact (hF.contDiffAt (hW.mem_nhds hmem)).comp Z (contDiffAt_id.prodMk contDiffAt_const)

set_option maxHeartbeats 1000000 in
/-- The stopped first- and second-order coefficients of `𝒫^♮` at node `j` are measurable for
the past at `j` (§13.9, the noise of (13.12) [cl:analytic] for `X = 𝒫^♮`). -/
theorem lateSmoothSteps_pNatMeas (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ j : ℕ,
      (∀ y, Measurable[gridPast j]
        (comparisonStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g (fun d : RespData l => pNat d) j y)) ∧
      ∀ a b, Measurable[gridPast j]
        (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 cg ρ m g (fun d : RespData l => pNat d) j a b) :=
  by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ := lss_pNatCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hmeas⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨max 𝔪c 𝔪s, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT ρ j
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    lss_gridX_meas g _ le_rfl
  obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
  have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
  have hS : MeasurableSet[gridPast j] S :=
    (hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT j).1
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  have hcs : ∀ ω ∈ S, ∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ
      (fun d => pNat d) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b)
      {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
        |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁)} :=
    fun ω hω a b => ((hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (typicalImproveSteps_time g j).1
      ((typicalImproveSteps_time g j).2.1.trans hT) hω.2).2 a b).1
  have hfm : ∀ a b, ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => pNat d)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
    fun a b z hz => ((lss_pNat_fn_meas E (1 / 𝔪) m.im ρ).comp (hpν z hz)).eval_matrix
  refine ⟨fun y => ?_, fun a b => ?_⟩
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    have e : (fun ω => comparisonStep_linProc E 𝔪 cg ρ m g (fun d => pNat d) j y ω a b) =
        S.indicator (fun ω => fderiv ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ
          (fun d => pNat d) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [comparisonStep_linProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [comparisonStep_linProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine lss_meas_fderiv hS _ (fun t => hfm a b _ (hZ.add measurable_const)) fun ω hω => ?_
    exact (lss_slice (hcs ω hω a b) (by simpa using hr0)).differentiableAt (by norm_num)
  · refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => pNat d) j a b ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ
          (fun d => pNat d) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine lss_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm a b _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (lss_slice (hcs ω hω a b) hz).differentiableAt (by norm_num))
      fun ω hω => ?_
    exact ((lss_slice (hcs ω hω a b) (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)

/-- The square-root form of an operator bound. -/
private theorem lss_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

/-- Cauchy–Schwarz for the counting pairing. -/
private theorem lss_dot_cs (x y : Site l → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  calc ‖star x ⬝ᵥ y‖ ≤ ∑ a, ‖x a‖ * ‖y a‖ := by
        simp only [dotProduct, Pi.star_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A form bounded by an operator bound. -/
private theorem lss_form_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) : ‖star x ⬝ᵥ (M *ᵥ x)‖ ≤ t * ∑ a, ‖x a‖ ^ 2 := by
  have h0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) := lss_dot_cs _ _
    _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * (t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (lss_op_sqrt ht h x) (Real.sqrt_nonneg _)
    _ = t * (Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖x a‖ ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt h0]

/-- `v*v = ∑_p |v_p|²`. -/
private theorem lss_star_dot_self (v : Site l → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- A bracket bound from an operator bound of `v ∑_y B_y*B_y`, `v ≥ 0`. -/
private theorem lss_bracket {ι : Type*} [Fintype ι] (B : ι → Matrix (Site l) (Site l) ℂ) {v t : ℝ}
    (_hv : 0 ≤ v) (ht : 0 ≤ t) (h : OpNormLe ((v : ℂ) • ∑ y, (B y)ᴴ * B y) t)
    (w : Site l → ℂ) : v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  have e : star w ⬝ᵥ (((v : ℂ) • ∑ y, (B y)ᴴ * B y) *ᵥ w) =
      ((v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum]
    have : ∀ y, star w ⬝ᵥ (((B y)ᴴ * B y) *ᵥ w) = ((∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) :=
      fun y => by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, lss_star_dot_self]
    simp only [this, smul_eq_mul]
    push_cast
    ring
  have h2 := lss_form_op ht h w
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

/-- A real multiple of an operator bound. -/
private theorem lss_op_smul {M : Matrix (Site l) (Site l) ℂ} {t c : ℝ} (h : OpNormLe M t)
    (hc : 0 ≤ c) : OpNormLe (((c : ℝ) : ℂ) • M) (c * t) := by
  intro x
  have e : ∀ a, ‖((((c : ℝ) : ℂ) • M) *ᵥ x) a‖ ^ 2 = c ^ 2 * ‖(M *ᵥ x) a‖ ^ 2 := fun a => by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc]
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum]
  calc c ^ 2 * _ ≤ c ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h x) (sq_nonneg c)
    _ = _ := by ring

/-- An operator bound can be raised. -/
private theorem lss_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))

/-- The bracket of `B_y` against that of `cB_y`, `c ≠ 0` real. -/
private theorem lss_bracket_scale {c v : ℝ} (hc : c ≠ 0) (B : Site l → Matrix (Site l) (Site l) ℂ) :
    (v : ℂ) • ∑ y, (B y)ᴴ * B y =
        ((v / c ^ 2 : ℝ) : ℂ) • ∑ y, ((c : ℂ) • B y)ᴴ * ((c : ℂ) • B y) ∧
      (v : ℂ) • ∑ y, B y * (B y)ᴴ =
        ((v / c ^ 2 : ℝ) : ℂ) • ∑ y, ((c : ℂ) • B y) * ((c : ℂ) • B y)ᴴ := by
  have hs : star (c : ℂ) = c := Complex.conj_ofReal c
  have hk : ((v / c ^ 2 : ℝ) : ℂ) * ((c : ℂ) * (c : ℂ)) = v := by
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    push_cast
    field_simp
  refine ⟨?_, ?_⟩ <;> simp only [conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Finset.smul_sum, hk]

set_option maxHeartbeats 1000000 in
/-- The node caps of `Q` and `𝒫^♮` along the grid (§13.9, (13.12) [cl:analytic] for
`X ∈ {Q, 𝒫^♮}`): the stopped second-order coefficients are at most `C₁V^{A₁}`, both
brackets of the stopped first-order coefficients at node `j` are at most `C₂Δs_jb₂`,
`b₂ = ε^{2/3} + ε`, and at a good node with `ε ≤ 1`, `‖𝓛X − (−X + X²)‖ ≤ C₃(1 + log 𝔪)√ε`. -/
theorem lateSmoothSteps_nodeCaps (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ C₂ C₃ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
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
      let B := comparisonStep_linProc E 𝔪 cg ρ m g X j
      let F := comparisonNode_fn E γ m.im ρ X ((rootPath E γ ρ m g ω j).getD 0)
      let p : (Site l → ℝ) × ℝ := (gridX g γ j ω, gridTime g j)
      (∀ a b y y' : Site l, ‖comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω y y'‖ ≤
        C₁ * V ^ A₁) ∧
      (∀ w : Site l → ℂ, g.stepVarN γ j * ∑ y, ∑ q, ‖(B y ω *ᵥ w) q‖ ^ 2 ≤
        C₂ * Δs * b₂ * ∑ q, ‖w q‖ ^ 2) ∧
      (∀ w : Site l → ℂ, g.stepVarN γ j * ∑ y, ∑ q, ‖((B y ω)ᴴ *ᵥ w) q‖ ^ 2 ≤
        C₂ * Δs * b₂ * ∑ q, ‖w q‖ ^ 2) ∧
      (comparisonStep_good E 𝔪 cg ρ m g ω j → ε ≤ 1 →
        OpNormLe (genM γ F p - (-F p + F p * F p)) (C₃ * (1 + Real.log 𝔪) * Real.sqrt ε)) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁q, A₁q, C₂q, 𝔪q, hC1q, hA1q, hC2q, hpc⟩ :=
    comparisonStep_procCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C₂d, 𝔪d, hC2d, hdrift⟩ := comparisonNode_drift aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C₁p, A₁p, 𝔪p, hC1p, hA1p, hcaps⟩ := lss_pNatCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  have ha : (0 : ℝ) < 2 * CL + 10 := by linarith
  obtain ⟨Can, hCan, hanal⟩ := cl_analytic (4 / min 1 cg) (2 * CL + 10) hCa ha
  obtain ⟨Cb, hCb, hbq⟩ := bQty_le (4 / min 1 cg) (2 * CL + 10) hCa ha
  refine ⟨max C₁q C₁p, max A₁q A₁p, C₂q + C₂d + Can, (C₂d + Can) * (Cb + 2),
    max (max 𝔪q 𝔪d) (max (max 𝔪p 𝔪b) 1),
    le_trans hC1q (le_max_left _ _), le_trans hA1q (le_max_left _ _), by positivity,
    by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT γ V ρ ω j d ε b₂ Δs X hX B F p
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
    have h := hm.1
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
    have h' := lss_op_mono (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htC hΔs) hb₂) h
    exact lss_bracket B' hv0 (by positivity) h' w
  have hstar : ∀ (B' : Site l → Matrix (Site l) (Site l) ℂ),
      ∑ y, ((B' y)ᴴ)ᴴ * (B' y)ᴴ = ∑ y, B' y * (B' y)ᴴ := fun B' => by
    simp only [conjTranspose_conjTranspose]
  have hdr : comparisonStep_good E 𝔪 cg ρ m g ω j → ε ≤ 1 → ∀ {K : ℝ}, 0 < K → K ≤ C₂d + Can →
      ∀ {M : Matrix (Site l) (Site l) ℂ}, OpNormLe M (K * (supNorm d.v + Real.sqrt ε + ε)) →
      OpNormLe M ((C₂d + Can) * (Cb + 2) * (1 + Real.log 𝔪) * Real.sqrt ε) := by
    intro hgood hε1 K hK hKC M hM
    obtain ⟨hst, hνp, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p _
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
    refine lss_op_mono (by positivity) ?_ hM
    have h3 : supNorm d.v + Real.sqrt ε + ε ≤ (Cb + 2) * (1 + Real.log 𝔪) * Real.sqrt ε := by
      nlinarith
    calc K * (supNorm d.v + Real.sqrt ε + ε) ≤ (C₂d + Can) * ((Cb + 2) * (1 + Real.log 𝔪) *
          Real.sqrt ε) := mul_le_mul hKC h3 (by positivity) (by positivity)
      _ = _ := by ring
  rcases hX with rfl | rfl
  · obtain ⟨hq, -, hQ1, hQ2, -⟩ := hpc 𝔪 h𝔪q l hl hlC E hE m hm hgap n Ωs g hT ω j
    have hmem : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) := by
      simp [comparisonNode_obs]
    refine ⟨fun a b y y' => (hq _ hmem a b y y').trans (hcapmono (le_max_left _ _)
      (le_max_left _ _) (by linarith)), hbr2 hC2q.le (by linarith) _ hQ1, fun w => ?_,
      fun hgood => ?_⟩
    · have h := hbr2 hC2q.le (by linarith) (fun y => (B y ω)ᴴ) (by rw [hstar]; exact hQ2) w
      exact h
    · intro hε1
      obtain ⟨-, -, hQd, -⟩ := hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap p
        ((rootPath E γ ρ m g ω j).getD 0) (typicalImproveSteps_time g j).1
        ((typicalImproveSteps_time g j).2.1.trans hT) hgood.2
      exact hdr hgood hε1 hC2d (by linarith) hQd
  · by_cases hgood : comparisonStep_good E 𝔪 cg ρ m g ω j
    swap
    · have hB0 : ∀ y, B y ω = 0 := fun y => by
        simp only [B, comparisonStep_linProc, hgood, ↓reduceIte]
      have hQ0 : ∀ a b, comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => pNat d) j a b ω = 0 :=
        fun a b => by simp only [comparisonStep_quadProc, hgood, ↓reduceIte]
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
    have hsT : p.2 ≤ CT * Real.log 𝔪 := (typicalImproveSteps_time g j).2.1.trans hT
    have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
    obtain ⟨-, hc⟩ := hcaps 𝔪 h𝔪p l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
    obtain ⟨hst, hνp, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
    have hcl : branchCl E γ m.im (fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0) p = d :=
      congrArg (clData E γ m.im p) hνp
    obtain ⟨hP1, hP2, hP3⟩ := hanal l E γ m.im 𝔪 _ _ p hst F (Or.inr rfl)
    rw [hcl] at hP1 hP2 hP3
    set β := remVar γ p.2 with hβdef
    have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
    set c := Real.sqrt β with hcdef
    have hc0 : 0 < c := Real.sqrt_pos.mpr hβ
    have hcc : c ^ 2 = β := Real.sq_sqrt hβ.le
    have hBN : ∀ y, noiseM γ F p y = ((c : ℝ) : ℂ) • B y ω := by
      intro y
      ext a b
      simp only [B, comparisonStep_linProc, hgood, ↓reduceIte, noiseM, noiseCoef,
        comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    have hvβ : 0 ≤ g.stepVarN γ j / c ^ 2 := by
      rw [hcc]
      exact div_nonneg hv0 hβ.le
    have hvβΔ : g.stepVarN γ j / c ^ 2 ≤ Δs := by
      rw [hcc, div_le_iff₀ hβ]
      linarith
    have hfin : ∀ {M : Matrix (Site l) (Site l) ℂ}, OpNormLe M (Can * b₂) →
        OpNormLe (((g.stepVarN γ j / c ^ 2 : ℝ) : ℂ) • M) (Can * Δs * b₂) := by
      intro M h
      refine lss_op_mono (mul_nonneg hvβ (by positivity)) ?_ (lss_op_smul h hvβ)
      have := mul_le_mul_of_nonneg_right hvβΔ (show 0 ≤ Can * b₂ by positivity)
      linarith
    refine ⟨fun a b y y' => ?_, fun w => ?_, fun w => ?_, fun _ => ?_⟩
    · have hW := lss_W p (1 / C₁p * V ^ (-A₁p))
      have hpW : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
          1 / C₁p * V ^ (-A₁p)} := by
        simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
        have : 0 < C₁p := by linarith
        positivity
      obtain ⟨hFd, hFb⟩ := hc a b
      have e : comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => pNat d) j a b ω y y' =
          iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E γ m.im ρ (fun d => pNat d) ν₀
            (Z, p.2) a b) p.1 ![Pi.single y 1, Pi.single y' 1] := by
        simp only [comparisonStep_quadProc, hgood, ↓reduceIte, comparisonStep_quad, of_apply]
        rfl
      rw [e]
      refine (typicalImproveSteps_quad_le hW.1 hFd hpW y y').trans
        ((hFb p hpW 2 (by simp)).trans ?_)
      exact hcapmono (le_max_right _ _) (le_max_right _ _) (by linarith)
    · refine hbr2 hCan.le (by linarith) _ ?_ w
      rw [(lss_bracket_scale hc0.ne' _).1]
      simp only [← hBN]
      exact hfin hP2
    · refine hbr2 hCan.le (by linarith) (fun y => (B y ω)ᴴ) ?_ w
      rw [hstar, (lss_bracket_scale hc0.ne' _).2]
      simp only [← hBN]
      exact hfin hP3
    · intro hε1
      exact hdr hgood hε1 hCan (by linarith) hP1

end Anderson2D.Evol
