module

public import Anderson2D.Growth.Schedule
public import Anderson2D.Return.AfterJump
public import Anderson2D.Return.Locality

/-!
# The locality of a restoration

(32.4) [growth:jump] for an ordinary return and for a segment of matrices.

After a diagonal restoration the resolvent is compared through the argument of §10.2.5: the
averaged derivative identity along the segment of roots, the exponential decay of the resolvents
and a Neumann expansion with crude volume factors.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

section Operators

variable {l : ℕ} [NeZero l]

/-- `‖AB‖ ≤ ‖A‖‖B‖`. -/
private theorem jump_op_mul {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) := by
  refine rootFixed_op_of_nrm fun v => ?_
  rw [← mulVec_mulVec]
  calc Real.sqrt (l2sq (A *ᵥ (B *ᵥ v))) ≤ s * Real.sqrt (l2sq (B *ᵥ v)) :=
        transferSquares_op_nrm hA hs _
    _ ≤ s * (t * Real.sqrt (l2sq v)) :=
        mul_le_mul_of_nonneg_left (transferSquares_op_nrm hB ht v) hs
    _ = s * t * Real.sqrt (l2sq v) := by ring

/-- A diagonal matrix with entries of modulus `≤ t` has norm `≤ t`. -/
private theorem jump_op_diag (w : Site l → ℂ) {t : ℝ} (h : ∀ a, ‖w a‖ ≤ t) :
    OpNormLe (diagonal w) t := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (h a) 2) (sq_nonneg _)

/-- `‖P_U‖ ≤ 1`. -/
private theorem jump_op_proj (U : Finset (Site l)) : OpNormLe (projOn U) 1 :=
  jump_op_diag _ fun a => by split_ifs <;> simp

/-- `‖∑ A_i‖ ≤ ∑ ‖A_i‖`. -/
private theorem jump_op_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hA : ∀ i ∈ s, OpNormLe (A i) (t i)) :
    OpNormLe (∑ i ∈ s, A i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rootFixed_op_zero (l := l) 0
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact rootFixed_op_add (ht i) (Finset.sum_nonneg fun j _ => ht j)
        (hA i (Finset.mem_insert_self i s))
        (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- An entry is bounded by the Euclidean norm. -/
private theorem jump_entry_le (v : Site l → ℂ) (a : Site l) :
    ‖v a‖ ≤ Real.sqrt (l2sq v) := by
  rw [← Real.sqrt_sq (norm_nonneg (v a))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b => ‖v b‖ ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a))

/-- Entries of modulus `≤ t` give `‖v‖₂ ≤ √|Λ| t`. -/
private theorem jump_l2_le (v : Site l → ℂ) {t : ℝ} (ht : 0 ≤ t) (h : ∀ a, ‖v a‖ ≤ t) :
    Real.sqrt (l2sq v) ≤ Real.sqrt (Fintype.card (Site l)) * t := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc l2sq v = ∑ a, ‖v a‖ ^ 2 := rfl
    _ ≤ ∑ _a : Site l, t ^ 2 := Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    _ = _ := by simp

/-- `‖Q^M v‖₂ ≤ λ^M‖v‖₂`. -/
private theorem jump_pow_nrm {Q : Matrix (Site l) (Site l) ℂ} {lam : ℝ} (hl : 0 ≤ lam)
    (hQ : OpNormLe Q lam) (v : Site l → ℂ) (M : ℕ) :
    Real.sqrt (l2sq ((Q ^ M) *ᵥ v)) ≤ lam ^ M * Real.sqrt (l2sq v) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [pow_succ', ← mulVec_mulVec]
      calc Real.sqrt (l2sq (Q *ᵥ ((Q ^ M) *ᵥ v))) ≤ lam * Real.sqrt (l2sq ((Q ^ M) *ᵥ v)) :=
            transferSquares_op_nrm hQ hl _
        _ ≤ lam * (lam ^ M * Real.sqrt (l2sq v)) := mul_le_mul_of_nonneg_left ih hl
        _ = lam ^ (M + 1) * Real.sqrt (l2sq v) := by ring

/-- The Neumann expansion of `u = f + Qu`: `u = ∑_{n<M} Qⁿf + Q^M u`. -/
private theorem jump_neumann (Q : Matrix (Site l) (Site l) ℂ) (u f : Site l → ℂ)
    (h : u = f + Q *ᵥ u) (M : ℕ) :
    u = (∑ n ∈ Finset.range M, (Q ^ n) *ᵥ f) + (Q ^ M) *ᵥ u := by
  induction M with
  | zero => simp
  | succ M ih =>
      have e : (Q ^ M) *ᵥ u = (Q ^ M) *ᵥ f + (Q ^ (M + 1)) *ᵥ u := by
        conv_lhs => rw [h]
        rw [mulVec_add, mulVec_mulVec, pow_succ]
      rw [Finset.sum_range_succ, add_assoc, ← e]
      exact ih

/-- The decay of the powers: `|Q_ab| ≤ Ce^{−σ dist(a,b)}` gives
`|(Qⁿ)_xz| ≤ (|Λ|C)ⁿ e^{−σ dist(x,z)}`. -/
private theorem jump_pow_entry (Q : Matrix (Site l) (Site l) ℂ) {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hQ : ∀ a b, ‖Q a b‖ ≤ C * Real.exp (-(σ * torusDist a b))) (n : ℕ)
    (x z : Site l) :
    ‖(Q ^ n) x z‖ ≤ ((Fintype.card (Site l) : ℝ) * C) ^ n *
      Real.exp (-(σ * torusDist x z)) := by
  induction n generalizing z with
  | zero =>
      rw [pow_zero, pow_zero, one_mul, Matrix.one_apply]
      split_ifs with h
      · subst h
        simp [torusDist, cyclicDist]
      · simp only [norm_zero]
        positivity
  | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b, ‖(Q ^ n) x b * Q b z‖
          ≤ ∑ _b : Site l, ((Fintype.card (Site l) : ℝ) * C) ^ n * C *
              Real.exp (-(σ * torusDist x z)) := Finset.sum_le_sum fun b _ => by
            rw [norm_mul]
            have htri : (torusDist x z : ℝ) ≤ torusDist x b + torusDist b z := by
              exact_mod_cast transferSquares_torusDist_triangle x b z
            have he : Real.exp (-(σ * torusDist x b)) * Real.exp (-(σ * torusDist b z)) ≤
                Real.exp (-(σ * torusDist x z)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by nlinarith)
            calc ‖(Q ^ n) x b‖ * ‖Q b z‖ ≤ (((Fintype.card (Site l) : ℝ) * C) ^ n *
                  Real.exp (-(σ * torusDist x b))) * (C * Real.exp (-(σ * torusDist b z))) :=
                  mul_le_mul (ih b) (hQ b z) (norm_nonneg _) (by positivity)
              _ = ((Fintype.card (Site l) : ℝ) * C) ^ n * C *
                  (Real.exp (-(σ * torusDist x b)) * Real.exp (-(σ * torusDist b z))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
            ring

end Operators

section Resolvent

variable {l : ℕ} [NeZero l]

/-- The Combes–Thomas bound of §10.2.3 at rate `e^{−2T}`: for real symmetric `H`, `Δ` of range and
off-diagonal row sums `≤ K` and `Im w ≥ y₀`,
`|(H + Δ − E − β[w])⁻¹_ab| ≤ 2(βy₀)⁻¹e^{−e^{−2T} dist(a,b)}`. -/
private theorem jump_ct {H Δ : Matrix (Site l) (Site l) ℂ} {E β y₀ K T : ℝ} {w : Site l → ℂ}
    (hH : RealSym H) (hΔ : RealSym Δ) (hβ : 0 < β) (hy₀ : 0 < y₀)
    (hw : ∀ x, y₀ ≤ (w x).im) (hK : 0 < K) (hβy : β * y₀ ≤ 8 * K)
    (hσ : Real.exp (-(2 * T)) ≤ β * y₀ / (8 * K ^ 2)) (hHr : HopRange H K) (hΔr : HopRange Δ K)
    (a b : Site l) :
    ‖(fieldPencil (H + Δ) E β w)⁻¹ a b‖ ≤
      2 / (β * y₀) * Real.exp (-(Real.exp (-(2 * T)) * torusDist a b)) := by
  have h := afterJump_decay (E := E) hH hΔ hβ hy₀ hw hK hβy hHr hΔr a b
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _))) (norm_nonneg _)).trans h

/-- `jump_ct` for the pencil of `H` alone. -/
private theorem jump_ct0 {H : Matrix (Site l) (Site l) ℂ} {E β y₀ K T : ℝ} {w : Site l → ℂ}
    (hH : RealSym H) (hβ : 0 < β) (hy₀ : 0 < y₀) (hw : ∀ x, y₀ ≤ (w x).im) (hK : 0 < K)
    (hβy : β * y₀ ≤ 8 * K) (hσ : Real.exp (-(2 * T)) ≤ β * y₀ / (8 * K ^ 2))
    (hHr : HopRange H K) (a b : Site l) :
    ‖(fieldPencil H E β w)⁻¹ a b‖ ≤
      2 / (β * y₀) * Real.exp (-(Real.exp (-(2 * T)) * torusDist a b)) := by
  have h0 : RealSym (0 : Matrix (Site l) (Site l) ℂ) :=
    ⟨Matrix.isHermitian_zero, fun x z => by simp⟩
  have h0r : HopRange (0 : Matrix (Site l) (Site l) ℂ) K :=
    ⟨fun x z _ => rfl, fun x => by simpa using hK.le⟩
  have h := jump_ct (E := E) (T := T) hH h0 hβ hy₀ hw hK hβy hσ hHr h0r a b
  rwa [add_zero] at h

omit [NeZero l] in
/-- The difference of two pencils on the segment `ν + t(ν' − ν)`. -/
private theorem jump_pencil_sub (H : Matrix (Site l) (Site l) ℂ) (E β t₀ t₁ : ℝ)
    (ν ν' : Site l → ℂ) :
    fieldPencil H E β (fun x => ν x + (t₀ : ℂ) * (ν' x - ν x)) -
        fieldPencil H E β (fun x => ν x + (t₁ : ℂ) * (ν' x - ν x)) =
      diagonal fun a => ((β * (t₁ - t₀) : ℝ) : ℂ) * (ν' a - ν a) := by
  ext a b
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- The exact first-order identity of §10.2.5 along the segment `ν_t = ν + t(ν' − ν)`, as a
Riemann sum: for the positive root `ν'` of `H + Δ` there is `Q̄` with
`ν' − ν = (diag G^b − ν) + Q̄(ν' − ν)`, `‖Q̄‖ ≤ q' + ε'` when every `β G_t∘G_t` has norm `≤ q'`,
and `|Q̄_ab| ≤ β B_ab²` when every `|(G_t)_ab| ≤ B_ab`. -/
private theorem jump_riemann {H Δ : Matrix (Site l) (Site l) ℂ} {E β y₀ q' ε' W : ℝ}
    {ν ν' : Site l → ℂ} (hHΔ : RealSym (H + Δ)) (hβ : 0 < β) (hy₀ : 0 < y₀)
    (hy : ∀ x, y₀ ≤ (ν x).im) (hy' : ∀ x, y₀ ≤ (ν' x).im)
    (hroot' : ∀ x, ν' x = (fieldPencil (H + Δ) E β ν')⁻¹ x x)
    (hW : ∀ x, ‖ν' x - ν x‖ ≤ W) (hq' : 0 ≤ q') (hε' : 0 < ε')
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe (analyticQ
      (fieldPencil (H + Δ) E β (fun x => ν x + (t : ℂ) * (ν' x - ν x)))⁻¹ β) q')
    (Bd : Site l → Site l → ℝ)
    (hBd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b,
      ‖(fieldPencil (H + Δ) E β (fun x => ν x + (t : ℂ) * (ν' x - ν x)))⁻¹ a b‖ ≤ Bd a b) :
    ∃ Q : Matrix (Site l) (Site l) ℂ,
      (fun x => ν' x - ν x) = (fun x => (fieldPencil (H + Δ) E β ν)⁻¹ x x - ν x) +
        Q *ᵥ (fun x => ν' x - ν x) ∧
      OpNormLe Q (q' + ε') ∧ ∀ a b, ‖Q a b‖ ≤ β * Bd a b ^ 2 := by
  classical
  set P : ℝ → Matrix (Site l) (Site l) ℂ := fun t =>
    fieldPencil (H + Δ) E β (fun x => ν x + (t : ℂ) * (ν' x - ν x)) with hPdef
  have hg : 0 < β * y₀ := mul_pos hβ hy₀
  have hPt : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (P t).det ∧ OpNormLe (P t)⁻¹ (1 / (β * y₀)) := by
    intro t ht
    refine pencil_inv_le hHΔ hβ hy₀ fun x => ?_
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.sub_im]
    nlinarith [hy x, hy' x, ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hy x)),
      mul_nonneg ht.1 (sub_nonneg.2 (hy' x))]
  have hsym : ∀ t a b, (P t)⁻¹ a b = (P t)⁻¹ b a := fun t a b => by
    have := congrFun (congrFun (transferSquares_G_symm (E := E) (β := β)
      (ν := fun x => ν x + (t : ℂ) * (ν' x - ν x)) hHΔ) b) a
    rw [transpose_apply] at this
    exact this
  have hent : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b, ‖(P t)⁻¹ a b‖ ≤ 1 / (β * y₀) := fun t ht a b =>
    rootCorrect_entry (hPt t ht).2 (by positivity) a b
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW (Classical.arbitrary _))
  -- the number of steps
  set c : ℝ := (Fintype.card (Site l) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set Kerr : ℝ := c * (c * β ^ 2 * W / (β * y₀) ^ 3) with hKerr
  have hKerr0 : 0 ≤ Kerr := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Kerr / ε')
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hKerr0 hε'.le) hN
  have hN1 : 1 ≤ N := by exact_mod_cast hNpos
  set tt : ℕ → ℝ := fun j => (j : ℝ) / N with htt
  have htt_mem : ∀ j, j ≤ N → tt j ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, by
      rw [htt, div_le_one hNpos]
      exact_mod_cast hj⟩
  set Gj : ℕ → Matrix (Site l) (Site l) ℂ := fun j => (P (tt j))⁻¹ with hGj
  have hstep : ∀ j, tt (j + 1) - tt j = 1 / N := fun j => by
    simp only [htt]
    push_cast
    field_simp
    ring
  -- the difference of consecutive resolvents
  have hdiff : ∀ j, j < N → Gj (j + 1) - Gj j =
      Gj (j + 1) * diagonal (fun a => ((β * (1 / N) : ℝ) : ℂ) * (ν' a - ν a)) * Gj j := by
    intro j hj
    have h1 := (hPt _ (htt_mem (j + 1) hj)).1
    have h0 := (hPt _ (htt_mem j hj.le)).1
    rw [hGj, transferSquares_resolvent _ _ h1 h0]
    simp only [hPdef]
    rw [jump_pencil_sub, hstep]
  have hdiff_entry : ∀ j, j < N → ∀ x a, (Gj (j + 1) - Gj j) x a =
      ∑ b, Gj (j + 1) x b * (((β * (1 / N) : ℝ) : ℂ) * (ν' b - ν b)) * Gj j b a := by
    intro j hj x a
    rw [hdiff j hj, Matrix.mul_apply]
    simp only [mul_diagonal]
  set Q : Matrix (Site l) (Site l) ℂ := of fun x a =>
    ∑ j ∈ Finset.range N, ((β / N : ℝ) : ℂ) * Gj (j + 1) x a * Gj j x a with hQdef
  refine ⟨Q, ?_, ?_, ?_⟩
  · -- the identity
    funext x
    have hN' : Gj N = (fieldPencil (H + Δ) E β ν')⁻¹ := by
      simp only [hGj, htt, hPdef, div_self hNpos.ne']
      congr 2
      funext y
      push_cast
      ring
    have h0' : Gj 0 = (fieldPencil (H + Δ) E β ν)⁻¹ := by
      simp only [hGj, htt, hPdef, Nat.cast_zero, zero_div]
      congr 2
      funext y
      push_cast
      ring
    have htel := Finset.sum_range_sub (fun j => Gj j x x) N
    have e1 : ∀ j ∈ Finset.range N, Gj (j + 1) x x - Gj j x x =
        ∑ a, ((β / N : ℝ) : ℂ) * Gj (j + 1) x a * Gj j x a * (ν' a - ν a) := by
      intro j hj
      rw [← Matrix.sub_apply, hdiff_entry j (Finset.mem_range.1 hj)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show Gj j a x = Gj j x a from hsym (tt j) a x]
      push_cast
      ring
    have hQu : (Q *ᵥ (fun x => ν' x - ν x)) x = Gj N x x - Gj 0 x x := by
      rw [← htel, Finset.sum_congr rfl e1, Finset.sum_comm]
      simp only [mulVec, dotProduct, hQdef, of_apply, Finset.sum_mul]
    rw [Pi.add_apply, hQu, hroot' x, ← hN', ← h0']
    ring
  · -- the norm
    set S : Matrix (Site l) (Site l) ℂ :=
      ∑ j ∈ Finset.range N, ((1 / N : ℝ) : ℂ) • analyticQ (Gj j) β with hS
    set Er : Matrix (Site l) (Site l) ℂ := of fun x a =>
      ∑ j ∈ Finset.range N, ((β / N : ℝ) : ℂ) * (Gj (j + 1) x a - Gj j x a) * Gj j x a
      with hEr
    have hsplit : Q = S + Er := by
      ext x a
      simp only [hQdef, hS, hEr, of_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, analyticQ, smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    have hSn : OpNormLe S q' := by
      have h := jump_op_sum (Finset.range N) (fun j => ((1 / N : ℝ) : ℂ) • analyticQ (Gj j) β)
        (fun _ => 1 / N * q') (fun _ => by positivity) fun j hj =>
          (by
            have h1 := rootFixed_op_smul hq' (hseg _ (htt_mem j (Finset.mem_range.1 hj).le))
              ((1 / N : ℝ) : ℂ)
            rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      have e : (N : ℝ) * (1 / N * q') = q' := by field_simp
      rwa [e] at h
    have hErn : OpNormLe Er ε' := by
      have hEe : ∀ x a, ‖Er x a‖ ≤ c * β ^ 2 * W / (β * y₀) ^ 3 / N := by
        intro x a
        simp only [hEr, of_apply]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range N,
            ‖((β / N : ℝ) : ℂ) * (Gj (j + 1) x a - Gj j x a) * Gj j x a‖ ≤
              β / N * (c * (1 / (β * y₀) * (β * (1 / N) * W) * (1 / (β * y₀)))) *
                (1 / (β * y₀)) := by
          intro j hj
          have hjN := Finset.mem_range.1 hj
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ← Matrix.sub_apply, hdiff_entry j hjN]
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (hent _ (htt_mem j hjN.le) x a) (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans ?_
          calc ∑ b, ‖Gj (j + 1) x b * (((β * (1 / N) : ℝ) : ℂ) * (ν' b - ν b)) * Gj j b a‖
              ≤ ∑ _b : Site l, 1 / (β * y₀) * (β * (1 / N) * W) * (1 / (β * y₀)) :=
                Finset.sum_le_sum fun b _ => by
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (by positivity)]
                  refine mul_le_mul (mul_le_mul (hent _ (htt_mem _ hjN) x b)
                    (mul_le_mul_of_nonneg_left (hW b) (by positivity)) (by positivity)
                    (by positivity)) (hent _ (htt_mem j hjN.le) b a) (norm_nonneg _)
                    (by positivity)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc ∑ j ∈ Finset.range N, ‖((β / N : ℝ) : ℂ) * (Gj (j + 1) x a - Gj j x a) * Gj j x a‖
            ≤ ∑ _j ∈ Finset.range N, β / N * (c * (1 / (β * y₀) * (β * (1 / N) * W) *
                (1 / (β * y₀)))) * (1 / (β * y₀)) := Finset.sum_le_sum hterm
          _ = _ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp
      have h := rootCorrect_op_crude (by positivity) hEe
      refine rootFixed_op_mono (by positivity) ?_ h
      rw [← hc, show c * (c * β ^ 2 * W / (β * y₀) ^ 3 / N) = Kerr / N by rw [hKerr]; ring,
        div_le_iff₀ hNpos]
      rw [div_lt_iff₀ hε'] at hN
      linarith
    rw [hsplit]
    exact rootFixed_op_add hq' hε'.le hSn hErn
  · -- the entries
    intro x a
    simp only [hQdef, of_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range N, ‖((β / N : ℝ) : ℂ) * Gj (j + 1) x a * Gj j x a‖
        ≤ ∑ _j ∈ Finset.range N, β / N * Bd x a * Bd x a :=
          Finset.sum_le_sum fun j hj => by
            have hjN := Finset.mem_range.1 hj
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hb1 := hBd _ (htt_mem _ hjN) x a
            exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity))
              (hBd _ (htt_mem j hjN.le) x a) (norm_nonneg _)
              (mul_nonneg (by positivity) ((norm_nonneg _).trans hb1))
      _ = β * Bd x a ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

/-- The pointwise bound behind the first clause of §10.2.5: for `u = f + Qu` with `‖Q‖ ≤ λ`,
`|Q_ab| ≤ Ce^{−σ dist(a,b)}`, `C ≥ 1`, `e^{−σ dist(x,z)}|f_z| ≤ ε₁` and `|u| ≤ W_u`,
`|u_x| ≤ M|Λ|(|Λ|C)^M ε₁ + λ^M √|Λ| W_u` for every `M`. -/
private theorem jump_neumann_entry (Q : Matrix (Site l) (Site l) ℂ) (u f : Site l → ℂ)
    (hu : u = f + Q *ᵥ u) {lam C σ ε₁ Wu : ℝ} (hl : 0 ≤ lam) (hQn : OpNormLe Q lam)
    (hC : 1 ≤ C) (hσ : 0 ≤ σ) (hQ : ∀ a b, ‖Q a b‖ ≤ C * Real.exp (-(σ * torusDist a b)))
    (x : Site l) (hf : ∀ z, Real.exp (-(σ * torusDist x z)) * ‖f z‖ ≤ ε₁)
    (hWu0 : 0 ≤ Wu) (hWu : ∀ z, ‖u z‖ ≤ Wu) (M : ℕ) :
    ‖u x‖ ≤ M * ((Fintype.card (Site l) : ℝ) *
        (((Fintype.card (Site l) : ℝ) * C) ^ M * ε₁)) +
      lam ^ M * (Real.sqrt (Fintype.card (Site l)) * Wu) := by
  set c : ℝ := (Fintype.card (Site l) : ℝ) with hc
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact_mod_cast Fintype.card_pos
  have hA : 1 ≤ c * C := by nlinarith
  have hε₁ : 0 ≤ ε₁ := le_trans (by positivity) (hf x)
  have hN := congrFun (jump_neumann Q u f hu M) x
  rw [hN, Pi.add_apply, Finset.sum_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.range M, ‖((Q ^ n) *ᵥ f) x‖ ≤ c * ((c * C) ^ M * ε₁) := by
      intro n hn
      have hnM : n ≤ M := (Finset.mem_range.1 hn).le
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ z, ‖(Q ^ n) x z * f z‖ ≤ ∑ _z : Site l, (c * C) ^ M * ε₁ :=
            Finset.sum_le_sum fun z _ => by
              rw [norm_mul]
              have h1 := jump_pow_entry Q (by linarith) hσ hQ n x z
              have h2 : (c * C) ^ n ≤ (c * C) ^ M := pow_le_pow_right₀ hA hnM
              calc ‖(Q ^ n) x z‖ * ‖f z‖ ≤ ((c * C) ^ n *
                    Real.exp (-(σ * torusDist x z))) * ‖f z‖ :=
                    mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
                _ = (c * C) ^ n * (Real.exp (-(σ * torusDist x z)) * ‖f z‖) := by ring
                _ ≤ (c * C) ^ M * ε₁ :=
                    mul_le_mul h2 (hf z) (by positivity) (by positivity)
        _ = c * ((c * C) ^ M * ε₁) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∑ n ∈ Finset.range M, ‖((Q ^ n) *ᵥ f) x‖
        ≤ ∑ _n ∈ Finset.range M, c * ((c * C) ^ M * ε₁) := Finset.sum_le_sum hterm
      _ = M * (c * ((c * C) ^ M * ε₁)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · calc ‖((Q ^ M) *ᵥ u) x‖ ≤ Real.sqrt (l2sq ((Q ^ M) *ᵥ u)) := jump_entry_le _ x
      _ ≤ lam ^ M * Real.sqrt (l2sq u) := jump_pow_nrm hl hQn u M
      _ ≤ lam ^ M * (Real.sqrt c * Wu) :=
          mul_le_mul_of_nonneg_left (jump_l2_le u hWu0 hWu) (by positivity)

end Resolvent

section Budget

/-- `e^{−1} ≤ 1/2`. -/
private theorem jump_exp_neg_one : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have := Real.exp_one_gt_d9
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- `e^{−2} ≤ 1/4`. -/
private theorem jump_exp_neg_two : Real.exp (-2) ≤ 1 / 4 := by
  have h : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [h]
  have h1 := jump_exp_neg_one
  have h2 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  nlinarith

/-- The scales at a return time `T ≥ 14` with `1 ≤ 𝔪 ≤ e^{T/8}`, `β = e^{−T}/𝔪`,
`1 ≤ K ≤ e^{T/8}` and `y₀ = e^{−T/8}`: `0 < β ≤ e^{−T}`, `(βy₀)⁻¹ ≤ e^{5T/4}`, `βy₀ ≤ 8K` and
`e^{−2T} ≤ βy₀/(8K²)`. -/
private theorem jump_scale {m β K T : ℝ} (hT : 14 ≤ T) (hm1 : 1 ≤ m)
    (hmT : m ≤ Real.exp (T / 8)) (hβ : β = Real.exp (-T) / m) (hK1 : 1 ≤ K)
    (hK : K ≤ Real.exp (T / 8)) :
    0 < β ∧ β ≤ Real.exp (-T) ∧ 1 / (β * Real.exp (-(T / 8))) ≤ Real.exp (5 * T / 4) ∧
      β * Real.exp (-(T / 8)) ≤ 8 * K ∧
      Real.exp (-(2 * T)) ≤ β * Real.exp (-(T / 8)) / (8 * K ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ Real.exp (-T) := by
    rw [hβ]
    exact div_le_self (Real.exp_pos _).le hm1
  have hβl : Real.exp (-(9 * T / 8)) ≤ β := by
    rw [hβ, le_div_iff₀ hm0]
    calc Real.exp (-(9 * T / 8)) * m ≤ Real.exp (-(9 * T / 8)) * Real.exp (T / 8) :=
          mul_le_mul_of_nonneg_left hmT (Real.exp_pos _).le
      _ = Real.exp (-T) := by rw [← Real.exp_add]; ring_nf
  have hg : Real.exp (-(5 * T / 4)) ≤ β * Real.exp (-(T / 8)) := by
    calc Real.exp (-(5 * T / 4)) = Real.exp (-(9 * T / 8)) * Real.exp (-(T / 8)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ β * Real.exp (-(T / 8)) := mul_le_mul_of_nonneg_right hβl (Real.exp_pos _).le
  refine ⟨hβ0, hβ1, ?_, ?_, ?_⟩
  · calc 1 / (β * Real.exp (-(T / 8))) ≤ 1 / Real.exp (-(5 * T / 4)) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hg
      _ = Real.exp (5 * T / 4) := by rw [Real.exp_neg, one_div, inv_inv]
  · have h1 : β ≤ 1 := hβ1.trans (Real.exp_le_one_iff.2 (by linarith))
    have h2 : Real.exp (-(T / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have hK2 : K ^ 2 ≤ Real.exp (T / 4) := by
      calc K ^ 2 ≤ Real.exp (T / 8) ^ 2 := pow_le_pow_left₀ (by linarith) hK 2
        _ = Real.exp (T / 4) := by rw [← Real.exp_natCast_mul]; ring_nf
    have h8 : 8 ≤ Real.exp (T / 2) := by
      have := Real.add_one_le_exp (T / 2)
      linarith
    calc Real.exp (-(2 * T)) * (8 * K ^ 2) ≤
          Real.exp (-(2 * T)) * (Real.exp (T / 2) * Real.exp (T / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h8 hK2 (sq_nonneg _) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (-(5 * T / 4)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := hg

/-- The head of the first clause: for `T ≥ 300 + 100B`, `X = e^T` and `M ≤ 2XB + 1`,
`exp(M + X + 4XM + 5X − X⁶/4) ≤ e^{−X/6}/2`. -/
private theorem jump_num_head {T B Mr : ℝ} (hT : 300 + 100 * B ≤ T) (hB : 0 ≤ B)
    (hM : Mr ≤ 2 * Real.exp T * B + 1) :
    Real.exp (Mr + Real.exp T + 4 * Real.exp T * Mr + 5 * Real.exp T - Real.exp T ^ 6 / 4) ≤
      Real.exp (-(Real.exp T / 6)) / 2 := by
  set X := Real.exp T with hX
  have hX1 : T + 1 ≤ X := Real.add_one_le_exp T
  have hXB : 40 * B + 56 ≤ X := by linarith
  have hXp : 1 ≤ X := by linarith
  have hX3 : 1 ≤ X ^ 3 := one_le_pow₀ hXp
  have hX4 : X ≤ X ^ 4 := by nlinarith
  have hX6 : X ^ 2 * (40 * B + 56) ≤ X ^ 6 := by
    have : X ^ 6 = X ^ 2 * X ^ 4 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hXB.trans hX4) (by positivity)
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hexp : Mr + X + 4 * X * Mr + 5 * X - X ^ 6 / 4 ≤ -(X / 6) + -1 := by
    have h1 : Mr * (1 + 4 * X) ≤ (2 * X * B + 1) * (1 + 4 * X) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    nlinarith
  calc Real.exp (Mr + X + 4 * X * Mr + 5 * X - X ^ 6 / 4) ≤ Real.exp (-(X / 6) + -1) :=
        Real.exp_le_exp.2 hexp
    _ = Real.exp (-(X / 6)) * Real.exp (-1) := Real.exp_add _ _
    _ ≤ Real.exp (-(X / 6)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left jump_exp_neg_one (Real.exp_pos _).le
    _ = _ := by ring

/-- The tail of the first clause: `e^{−2X}e^{X/2}·2e^{T/8} ≤ e^{−X/6}/2` for `T ≥ 1`. -/
private theorem jump_num_tail {T : ℝ} (hT : 1 ≤ T) :
    Real.exp (-(2 * Real.exp T)) * (Real.exp (Real.exp T / 2) * (2 * Real.exp (T / 8))) ≤
      Real.exp (-(Real.exp T / 6)) / 2 := by
  set X := Real.exp T with hX
  have hX1 : T + 1 ≤ X := Real.add_one_le_exp T
  have e : Real.exp (-(2 * X)) * (Real.exp (X / 2) * (2 * Real.exp (T / 8))) =
      2 * Real.exp (-(2 * X) + X / 2 + T / 8) := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [e]
  have h : -(2 * X) + X / 2 + T / 8 ≤ -(X / 6) + -2 := by linarith
  calc 2 * Real.exp (-(2 * X) + X / 2 + T / 8) ≤ 2 * Real.exp (-(X / 6) + -2) := by
        gcongr
    _ = 2 * (Real.exp (-(X / 6)) * Real.exp (-2)) := by rw [Real.exp_add]
    _ ≤ 2 * (Real.exp (-(X / 6)) * (1 / 4)) := by
        gcongr
        exact jump_exp_neg_two
    _ = _ := by ring

/-- `β(2/g)² ≤ e^{3T}` for `β ≤ e^{−T}`, `1/g ≤ e^{5T/4}`, `T ≥ 2`. -/
private theorem jump_num_C {β g T : ℝ} (hg0 : 0 < g) (hT : 2 ≤ T)
    (hβ1 : β ≤ Real.exp (-T)) (hgT : 1 / g ≤ Real.exp (5 * T / 4)) :
    β * (2 / g) ^ 2 ≤ Real.exp (3 * T) := by
  have h1 : (2 / g) ^ 2 ≤ 4 * Real.exp (5 * T / 4) ^ 2 := by
    rw [show 2 / g = 2 * (1 / g) by ring, mul_pow]
    have := pow_le_pow_left₀ (by positivity) hgT 2
    nlinarith
  have h4 : 4 ≤ Real.exp (3 * T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * T / 2)
    nlinarith
  have e : Real.exp (3 * T / 2) * (Real.exp (-T) * Real.exp (5 * T / 4) ^ 2) =
      Real.exp (3 * T) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  calc β * (2 / g) ^ 2 ≤ Real.exp (-T) * (4 * Real.exp (5 * T / 4) ^ 2) :=
        mul_le_mul hβ1 h1 (by positivity) (Real.exp_pos _).le
    _ = 4 * (Real.exp (-T) * Real.exp (5 * T / 4) ^ 2) := by ring
    _ ≤ Real.exp (3 * T / 2) * (Real.exp (-T) * Real.exp (5 * T / 4) ^ 2) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := e

/-- The source scale: `2/g + (2/g)(1/g)|Λ|R ≤ e^{5X}` for `R ≤ 2e^{T/2}`, `|Λ| ≤ e^X`,
`1/g ≤ e^{5T/4}`, `X = e^T`, `T ≥ 1`. -/
private theorem jump_num_eps {g T c R : ℝ} (hg0 : 0 < g) (hT : 1 ≤ T) (hc0 : 0 ≤ c)
    (hR0 : 0 ≤ R) (hgT : 1 / g ≤ Real.exp (5 * T / 4)) (hcX : c ≤ Real.exp (Real.exp T))
    (hR : R ≤ 2 * Real.exp (T / 2)) :
    2 / g + 2 / g * (1 / g) * (c * R) ≤ Real.exp (5 * Real.exp T) := by
  set X := Real.exp T with hX
  have hX1 : T + 1 ≤ X := Real.add_one_le_exp T
  have h1 : 2 / g ≤ 2 * Real.exp (5 * T / 4) := by
    rw [show 2 / g = 2 * (1 / g) by ring]; linarith
  have h2 : 2 / g * (1 / g) * (c * R) ≤
      2 * Real.exp (5 * T / 4) * Real.exp (5 * T / 4) * (Real.exp X * (2 * Real.exp (T / 2))) :=
    mul_le_mul (mul_le_mul h1 hgT (by positivity) (by positivity))
      (mul_le_mul hcX hR hR0 (Real.exp_pos _).le) (by positivity) (by positivity)
  have h3 : 2 * Real.exp (5 * T / 4) ≤ Real.exp (4 * X) := by
    have h4 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    calc 2 * Real.exp (5 * T / 4) ≤ Real.exp 1 * Real.exp (5 * T / 4) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (1 + 5 * T / 4) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h5 : 2 * Real.exp (5 * T / 4) * Real.exp (5 * T / 4) *
      (Real.exp X * (2 * Real.exp (T / 2))) ≤ Real.exp (4 * X) := by
    have h4 : 4 ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    calc 2 * Real.exp (5 * T / 4) * Real.exp (5 * T / 4) *
          (Real.exp X * (2 * Real.exp (T / 2))) =
          4 * Real.exp (5 * T / 4 + 5 * T / 4 + X + T / 2) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp 2 * Real.exp (5 * T / 4 + 5 * T / 4 + X + T / 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (2 + (5 * T / 4 + 5 * T / 4 + X + T / 2)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp (4 * X) + Real.exp (4 * X) ≤ Real.exp (5 * X) := by
    have h4 : 2 ≤ Real.exp X := by have := Real.add_one_le_exp X; linarith
    calc Real.exp (4 * X) + Real.exp (4 * X) = 2 * Real.exp (4 * X) := by ring
      _ ≤ Real.exp X * Real.exp (4 * X) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (5 * X) := by rw [← Real.exp_add]; ring_nf
  linarith

/-- The Neumann budget of the first clause: with `λ = (1+q)/2 + (1−q)/8`,
`M = ⌈2X·8/(3(1−q))⌉`, `X = e^T`, `|Λ| ≤ e^X`, `ε₁ ≤ e^{5X}e^{−X⁶/4}` and
`T ≥ 300 + 300/(1−q)`: `M|Λ|(|Λ|e^{3T})^M ε₁ + λ^M √|Λ| 2e^{T/8} ≤ e^{−X/6}`. -/
private theorem jump_num_clause1 {T q c ε₁ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hT : 300 + 100 * (3 / (1 - q)) ≤ T) (hc0 : 0 ≤ c) (hcX : c ≤ Real.exp (Real.exp T))
    (hε₁0 : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ Real.exp (5 * Real.exp T) * Real.exp (-(Real.exp T ^ 6 / 4))) :
    (⌈2 * Real.exp T * (8 / (3 * (1 - q)))⌉₊ : ℝ) * (c * ((c * Real.exp (3 * T)) ^
        ⌈2 * Real.exp T * (8 / (3 * (1 - q)))⌉₊ * ε₁)) +
      ((1 + q) / 2 + (1 - q) / 8) ^ ⌈2 * Real.exp T * (8 / (3 * (1 - q)))⌉₊ *
        (Real.sqrt c * (2 * Real.exp (T / 8))) ≤ Real.exp (-(Real.exp T / 6)) := by
  set X := Real.exp T with hX
  set M : ℕ := ⌈2 * X * (8 / (3 * (1 - q)))⌉₊ with hMdef
  set lam : ℝ := (1 + q) / 2 + (1 - q) / 8 with hlam
  have hB0 : 0 ≤ 3 / (1 - q) := div_nonneg (by norm_num) (by linarith)
  have hX1 : T + 1 ≤ X := Real.add_one_le_exp T
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hq0 : 0 < 1 - q := by linarith
  have hlam0 : 0 ≤ lam := by positivity
  have hMlo : 2 * X * (8 / (3 * (1 - q))) ≤ M := Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ 2 * X * (3 / (1 - q)) + 1 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * X * (8 / (3 * (1 - q))))
    have h2 : 8 / (3 * (1 - q)) ≤ 3 / (1 - q) := by
      rw [div_le_div_iff₀ (by positivity) hq0]
      nlinarith
    have h3 : 2 * X * (8 / (3 * (1 - q))) ≤ 2 * X * (3 / (1 - q)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hlamM : lam ^ M ≤ Real.exp (-(2 * X)) := by
    have h1 : lam ≤ Real.exp (-(3 * (1 - q) / 8)) := by
      have := Real.add_one_le_exp (-(3 * (1 - q) / 8))
      rw [hlam]
      linarith
    have h3 : 2 * X * (8 / (3 * (1 - q))) * (3 * (1 - q) / 8) = 2 * X := by
      field_simp
    have h2 : 2 * X ≤ M * (3 * (1 - q) / 8) := by
      calc 2 * X = 2 * X * (8 / (3 * (1 - q))) * (3 * (1 - q) / 8) := h3.symm
        _ ≤ M * (3 * (1 - q) / 8) := mul_le_mul_of_nonneg_right hMlo (by positivity)
    calc lam ^ M ≤ Real.exp (-(3 * (1 - q) / 8)) ^ M := pow_le_pow_left₀ hlam0 h1 M
      _ = Real.exp (M * (-(3 * (1 - q) / 8))) := by rw [Real.exp_natCast_mul]
      _ ≤ Real.exp (-(2 * X)) := Real.exp_le_exp.2 (by linarith)
  have hsq : Real.sqrt c ≤ Real.exp (X / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hcX
  have htail : lam ^ M * (Real.sqrt c * (2 * Real.exp (T / 8))) ≤
      Real.exp (-(X / 6)) / 2 := by
    calc lam ^ M * (Real.sqrt c * (2 * Real.exp (T / 8))) ≤
          Real.exp (-(2 * X)) * (Real.exp (X / 2) * (2 * Real.exp (T / 8))) :=
          mul_le_mul hlamM (mul_le_mul_of_nonneg_right hsq (by positivity)) (by positivity)
            (Real.exp_pos _).le
      _ ≤ _ := jump_num_tail (by linarith)
  have hcC : c * Real.exp (3 * T) ≤ Real.exp (4 * X) := by
    calc c * Real.exp (3 * T) ≤ Real.exp X * Real.exp (3 * T) :=
          mul_le_mul_of_nonneg_right hcX (Real.exp_pos _).le
      _ = Real.exp (X + 3 * T) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (4 * X) := Real.exp_le_exp.2 (by linarith)
  have hMe : (M : ℝ) ≤ Real.exp M := by have := Real.add_one_le_exp (M : ℝ); linarith
  have hpow : (c * Real.exp (3 * T)) ^ M ≤ Real.exp (4 * X * M) := by
    calc (c * Real.exp (3 * T)) ^ M ≤ Real.exp (4 * X) ^ M :=
          pow_le_pow_left₀ (by positivity) hcC M
      _ = Real.exp (4 * X * M) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hhead : (M : ℝ) * (c * ((c * Real.exp (3 * T)) ^ M * ε₁)) ≤
      Real.exp (-(X / 6)) / 2 := by
    calc (M : ℝ) * (c * ((c * Real.exp (3 * T)) ^ M * ε₁)) ≤
          Real.exp M * (Real.exp X * (Real.exp (4 * X * M) *
            (Real.exp (5 * X) * Real.exp (-(X ^ 6 / 4))))) := by
          gcongr
      _ = Real.exp (M + X + 4 * X * M + 5 * X - X ^ 6 / 4) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := jump_num_head hT hB0 hMhi
  linarith

/-- The budget of the second clause: `(1/g)²βe^{−X/6} + (1/g)|Λ|(2βe^{T/8} + 2e^{T/2})(2/g)
e^{−X⁶/8} ≤ e^{−X/10}` for `X = e^T`, `T ≥ 300`. -/
private theorem jump_num_clause2 {T β g c : ℝ} (hT : 300 ≤ T) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ Real.exp (-T)) (hg0 : 0 < g) (hgT : 1 / g ≤ Real.exp (5 * T / 4)) (hc0 : 0 ≤ c)
    (hcX : c ≤ Real.exp (Real.exp T)) :
    1 / g * (β * Real.exp (-(Real.exp T / 6))) * (1 / g) * 1 +
      1 / g * (c * ((β * (2 * Real.exp (T / 8)) + 2 * Real.exp (T / 2)) *
        (2 / g * Real.exp (-(Real.exp T ^ 6 / 8))))) ≤ Real.exp (-(Real.exp T / 10)) := by
  set X := Real.exp T with hX
  have hX1 : T + 1 ≤ X := Real.add_one_le_exp T
  have hXq : T ^ 2 / 2 ≤ X := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ T)
    linarith
  have hβ1' : β ≤ 1 := hβ1.trans (Real.exp_le_one_iff.2 (by linarith))
  -- part A
  have hA : 1 / g * (β * Real.exp (-(X / 6))) * (1 / g) * 1 ≤ Real.exp (-(X / 10)) / 2 := by
    have h1 : 1 / g * (β * Real.exp (-(X / 6))) * (1 / g) * 1 ≤
        Real.exp (5 * T / 4) * (Real.exp (-T) * Real.exp (-(X / 6))) * Real.exp (5 * T / 4) :=
      by
        rw [mul_one]
        exact mul_le_mul (mul_le_mul hgT (mul_le_mul_of_nonneg_right hβ1 (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le) hgT (by positivity) (by positivity)
    have e : Real.exp (5 * T / 4) * (Real.exp (-T) * Real.exp (-(X / 6))) *
        Real.exp (5 * T / 4) = Real.exp (3 * T / 2 - X / 6) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : 3 * T / 2 - X / 6 ≤ -(X / 10) + -1 := by nlinarith
    calc _ ≤ _ := h1
      _ = _ := e
      _ ≤ Real.exp (-(X / 10) + -1) := Real.exp_le_exp.2 h2
      _ = Real.exp (-(X / 10)) * Real.exp (-1) := Real.exp_add _ _
      _ ≤ Real.exp (-(X / 10)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left jump_exp_neg_one (Real.exp_pos _).le
      _ = _ := by ring
  -- part B
  have hB : 1 / g * (c * ((β * (2 * Real.exp (T / 8)) + 2 * Real.exp (T / 2)) *
      (2 / g * Real.exp (-(X ^ 6 / 8))))) ≤ Real.exp (-(X / 10)) / 2 := by
    have hs : β * (2 * Real.exp (T / 8)) + 2 * Real.exp (T / 2) ≤ 4 * Real.exp (T / 2) := by
      have h1 : β * (2 * Real.exp (T / 8)) ≤ 1 * (2 * Real.exp (T / 8)) :=
        mul_le_mul_of_nonneg_right hβ1' (by positivity)
      have h2 : Real.exp (T / 8) ≤ Real.exp (T / 2) := Real.exp_le_exp.2 (by linarith)
      linarith
    have h2g : 2 / g ≤ 2 * Real.exp (5 * T / 4) := by
      rw [show 2 / g = 2 * (1 / g) by ring]; linarith
    have h1 : 1 / g * (c * ((β * (2 * Real.exp (T / 8)) + 2 * Real.exp (T / 2)) *
        (2 / g * Real.exp (-(X ^ 6 / 8))))) ≤
        Real.exp (5 * T / 4) * (Real.exp X * (4 * Real.exp (T / 2) *
          (2 * Real.exp (5 * T / 4) * Real.exp (-(X ^ 6 / 8))))) := by
      gcongr
    have h8 : 8 ≤ Real.exp 3 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    have e : Real.exp (5 * T / 4) * (Real.exp X * (4 * Real.exp (T / 2) *
        (2 * Real.exp (5 * T / 4) * Real.exp (-(X ^ 6 / 8))))) =
        8 * Real.exp (5 * T / 4 + X + T / 2 + 5 * T / 4 - X ^ 6 / 8) := by
      rw [show 5 * T / 4 + X + T / 2 + 5 * T / 4 - X ^ 6 / 8 =
        5 * T / 4 + X + T / 2 + 5 * T / 4 + -(X ^ 6 / 8) by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    have hX6 : 100 * X ≤ X ^ 6 := by
      have h1' : 1 ≤ X := by linarith
      have h4 : 1 ≤ X ^ 4 := one_le_pow₀ h1'
      have h5 : X ≤ X ^ 5 := by nlinarith
      have h6 : 100 ≤ X ^ 5 := by linarith
      nlinarith
    have h3 : 3 + (5 * T / 4 + X + T / 2 + 5 * T / 4 - X ^ 6 / 8) ≤ -(X / 10) + -1 := by
      linarith
    calc _ ≤ _ := h1
      _ = _ := e
      _ ≤ Real.exp 3 * Real.exp (5 * T / 4 + X + T / 2 + 5 * T / 4 - X ^ 6 / 8) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (3 + (5 * T / 4 + X + T / 2 + 5 * T / 4 - X ^ 6 / 8)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(X / 10) + -1) := Real.exp_le_exp.2 h3
      _ = Real.exp (-(X / 10)) * Real.exp (-1) := Real.exp_add _ _
      _ ≤ Real.exp (-(X / 10)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left jump_exp_neg_one (Real.exp_pos _).le
      _ = _ := by ring
  linarith

/-- The scales from `T ≥ C_log log(e𝔪)` and `𝔪 ≥ 1`: `𝔪 ≤ e^{T/8}`, `𝔪^{c_H} ≤ e^{T/8}` and
`650 ≤ T`, for `C_log = max(8c_H + 8, 650)`. -/
private theorem jump_params {m T cH : ℝ} (hm1 : 1 ≤ m) (hcH : 0 < cH)
    (hT : max (8 * cH + 8) 650 * Real.log (Real.exp 1 * m) ≤ T) :
    m ≤ Real.exp (T / 8) ∧ m ^ cH ≤ Real.exp (T / 8) ∧ 650 ≤ T := by
  have hm0 : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hL : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
  rw [hL] at hT
  have h1 : 8 * cH + 8 ≤ max (8 * cH + 8) 650 := le_max_left _ _
  have h2 : (650 : ℝ) ≤ max (8 * cH + 8) 650 := le_max_right _ _
  have hC0 : 0 ≤ max (8 * cH + 8) 650 := by linarith
  have hT1 : (8 * cH + 8) * (1 + Real.log m) ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right h1 (by linarith)) hT
  have hTB : 650 ≤ T := by
    have : max (8 * cH + 8) 650 ≤ max (8 * cH + 8) 650 * (1 + Real.log m) :=
      le_mul_of_one_le_right hC0 (by linarith)
    linarith
  have hCL : 0 ≤ cH * (1 + Real.log m) := by positivity
  have hlog8 : Real.log m ≤ T / 8 := by nlinarith
  refine ⟨?_, ?_, hTB⟩
  · calc m = Real.exp (Real.log m) := (Real.exp_log hm0).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog8
  · rw [Real.rpow_def_of_pos hm0]
    refine Real.exp_le_exp.2 ?_
    have : Real.log m * cH ≤ (1 + Real.log m) * cH :=
      mul_le_mul_of_nonneg_right (by linarith) hcH.le
    nlinarith

end Budget

section Clauses

variable {l : ℕ} [NeZero l]

/-- `|Λ| = l² ≤ e^{e^T}` from `p = 1 + log l² ≤ 𝔪 ≤ e^{T/8}`. -/
private theorem jump_card {T m : ℝ} (hT : 0 ≤ T) (hp : pVol l ≤ m)
    (hmT : m ≤ Real.exp (T / 8)) :
    (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T) := by
  have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp only [Site, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  have h1 : Real.log ((l : ℝ) ^ 2) ≤ Real.exp T := by
    have h3 : Real.exp (T / 8) ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
    unfold pVol at hp
    linarith
  rw [hc]
  calc (l : ℝ) ^ 2 = Real.exp (Real.log ((l : ℝ) ^ 2)) := (Real.exp_log hl).symm
    _ ≤ _ := Real.exp_le_exp.2 h1

/-- The diagonal of the pencil of a positive root: from `(PG)_xx = 1`, `G_xx = ν_x`,
`1/Im ν_x ≤ Z`, `|G_zx| ≤ Z` and off-diagonal row sum `≤ k`, `|P_xx| ≤ Z(1 + kZ)`. -/
private theorem jump_pencil_diag {A : Matrix (Site l) (Site l) ℂ} {E β k Z : ℝ}
    {ν : Site l → ℂ} (hroot : IsPositiveRoot A E β ν) (x : Site l) (hZ : 1 / (ν x).im ≤ Z)
    (hG : ∀ z, ‖(fieldPencil A E β ν)⁻¹ z x‖ ≤ Z)
    (hk : ∑ z ∈ Finset.univ.erase x, ‖A x z‖ ≤ k) :
    ‖fieldPencil A E β ν x x‖ ≤ Z * (1 + k * Z) := by
  set P := fieldPencil A E β ν with hP
  have h2 : ∑ z, P x z * P⁻¹ z x = 1 := by
    have := congrFun (congrFun (mul_nonsing_inv P hroot.1) x) x
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have hν : P⁻¹ x x = ν x := (hroot.2.1 x).symm
  have hpos := hroot.2.2 x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hν] at h2
  have hoff : ∀ z ∈ Finset.univ.erase x, P x z = A x z := by
    intro z hz
    have hxz : x ≠ z := (Finset.ne_of_mem_erase hz).symm
    simp [hP, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hxz,
      diagonal_apply_ne _ hxz]
  have hZ0 : 0 ≤ Z := (one_div_pos.2 hpos).le.trans hZ
  have hS : ‖∑ z ∈ Finset.univ.erase x, P x z * P⁻¹ z x‖ ≤ k * Z := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ Finset.univ.erase x, ‖P x z * P⁻¹ z x‖
        ≤ ∑ z ∈ Finset.univ.erase x, ‖A x z‖ * Z := Finset.sum_le_sum fun z hz => by
          rw [norm_mul, hoff z hz]
          exact mul_le_mul_of_nonneg_left (hG z) (norm_nonneg _)
      _ = (∑ z ∈ Finset.univ.erase x, ‖A x z‖) * Z := (Finset.sum_mul _ _ _).symm
      _ ≤ k * Z := mul_le_mul_of_nonneg_right hk hZ0
  have hmul : ‖P x x‖ * ‖ν x‖ ≤ 1 + k * Z := by
    rw [← norm_mul, eq_sub_of_add_eq h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have h3 : ‖P x x‖ * (ν x).im ≤ 1 + k * Z :=
    (mul_le_mul_of_nonneg_left (Complex.im_le_norm _) (norm_nonneg _)).trans hmul
  have h4 : 1 ≤ Z * (ν x).im := by rwa [div_le_iff₀ hpos] at hZ
  calc ‖P x x‖ = ‖P x x‖ * 1 := (mul_one _).symm
    _ ≤ ‖P x x‖ * (Z * (ν x).im) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = Z * (‖P x x‖ * (ν x).im) := by ring
    _ ≤ Z * (1 + k * Z) := mul_le_mul_of_nonneg_left h3 hZ0

/-- The diagonal of `Δ` from the entry bounds `e^{T/8}` at both roots:
`Δ_xx = P'_xx − P_xx + β(ν'_x − ν_x)`, hence `|Δ_xx| ≤ e^{T/2}` for `T ≥ 16`. -/
private theorem jump_diag {H Δ : Matrix (Site l) (Site l) ℂ} {E β K T : ℝ} {ν ν' : Site l → ℂ}
    (hroot : IsPositiveRoot H E β ν) (hroot' : IsPositiveRoot (H + Δ) E β ν') (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hT : 16 ≤ T) (hHr : HopRange H K) (hΔr : HopRange Δ K)
    (hK : K ≤ Real.exp (T / 8))
    (hν : ∀ x, ‖ν x‖ + 1 / (ν x).im ≤ Real.exp (T / 8))
    (hν' : ∀ x, ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (T / 8))
    (hG : ∀ a b, ‖(fieldPencil H E β ν)⁻¹ a b‖ ≤ Real.exp (T / 8))
    (hG' : ∀ a b, ‖(fieldPencil (H + Δ) E β ν')⁻¹ a b‖ ≤ Real.exp (T / 8))
    (x : Site l) : ‖Δ x x‖ ≤ Real.exp (T / 2) := by
  set Z := Real.exp (T / 8) with hZ
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hHr.2 x)
  have hZ7 : 7 ≤ Z := by
    have h2 : (7 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]
      nlinarith
    exact h2.trans (Real.exp_le_exp.2 (by linarith))
  have hi : 0 < 1 / (ν x).im := one_div_pos.2 (hroot.2.2 x)
  have hi' : 0 < 1 / (ν' x).im := one_div_pos.2 (hroot'.2.2 x)
  have hn : ‖ν x‖ ≤ Z := by linarith [hν x]
  have hn' : ‖ν' x‖ ≤ Z := by linarith [hν' x]
  have h1 := jump_pencil_diag hroot x (Z := Z) (by linarith [hν x, norm_nonneg (ν x)])
    (fun z => hG z x) (hHr.2 x)
  have h2 := jump_pencil_diag hroot' x (Z := Z) (k := 2 * K)
    (by linarith [hν' x, norm_nonneg (ν' x)]) (fun z => hG' z x) (by
      calc ∑ z ∈ Finset.univ.erase x, ‖(H + Δ) x z‖
          ≤ ∑ z ∈ Finset.univ.erase x, (‖H x z‖ + ‖Δ x z‖) :=
            Finset.sum_le_sum fun z _ => by
              rw [Matrix.add_apply]
              exact norm_add_le _ _
        _ = _ := Finset.sum_add_distrib
        _ ≤ 2 * K := by linarith [hHr.2 x, hΔr.2 x])
  have e : Δ x x = fieldPencil (H + Δ) E β ν' x x - fieldPencil H E β ν x x +
      (β : ℂ) * (ν' x - ν x) := by
    simp only [fieldPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply_eq, smul_eq_mul]
    ring
  have h3 : ‖(β : ℂ) * (ν' x - ν x)‖ ≤ 2 * Z := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0]
    calc β * ‖ν' x - ν x‖ ≤ 1 * (Z + Z) :=
          mul_le_mul hβ1 ((norm_sub_le _ _).trans (add_le_add hn' hn)) (norm_nonneg _)
            zero_le_one
      _ = 2 * Z := by ring
  have hsum : ‖Δ x x‖ ≤ Z * (1 + 2 * K * Z) + Z * (1 + K * Z) + 2 * Z := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h2 h1)) h3)
  have hZ0 : 0 ≤ Z := by linarith
  have hKZ : K * Z ≤ Z * Z := mul_le_mul_of_nonneg_right hK hZ0
  have hZ3 : Z ≤ Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h4 : Z * (1 + 2 * K * Z) + Z * (1 + K * Z) + 2 * Z ≤ 7 * Z ^ 3 := by
    have := mul_le_mul_of_nonneg_left hKZ hZ0
    nlinarith
  have h5 : 7 * Z ^ 3 ≤ Z ^ 4 := by
    calc 7 * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right hZ7 (by positivity)
      _ = Z ^ 4 := by ring
  have h6 : Z ^ 4 = Real.exp (T / 2) := by
    rw [hZ, ← Real.exp_natCast_mul]
    ring_nf
  linarith

/-- `G^b − G = −G^bΔG` on the diagonal: `diag G^b − ν = −diag(G^bΔG)` at a positive root `ν`
of `H`. -/
private theorem jump_f_eq {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hroot : IsPositiveRoot H E d.β d.ν) (hGb : IsUnit (fieldPencil (H + Δ) E d.β d.ν).det)
    (z : Site l) :
    (fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z =
      -∑ a, ∑ b, (fieldPencil (H + Δ) E d.β d.ν)⁻¹ z a * Δ a b *
        (fieldPencil H E d.β d.ν)⁻¹ b z := by
  set A := fieldPencil (H + Δ) E d.β d.ν with hA
  set B := fieldPencil H E d.β d.ν with hB
  have hBA : B - A = -Δ := by
    rw [hA, ← transferSquares_pencil_add]
    abel
  have h := transferSquares_resolvent A B hGb hroot.1
  rw [hBA] at h
  rw [hroot.2.1 z, ← Matrix.sub_apply, h]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The source bound of the first clause: for `x ∈ U_{1/4}` and every `z`,
`e^{−σ dist(x,z)}|G^b_zz − ν_z| ≤ e^{−σD/4}(2/g + (2/g)(1/g)|Λ|R)`, from the separation of
the restored support at distance `D`, row sums `≤ R` of `Δ` and Combes–Thomas for `G^b`. -/
private theorem jump_source {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (Un : Finset (Site l)) {R g σ D : ℝ} (hg0 : 0 < g) (hσ0 : 0 ≤ σ) (hR0 : 0 ≤ R)
    (hΔrow : ∀ a, ∑ b, ‖Δ a b‖ ≤ R)
    (hroot : IsPositiveRoot H E d.β d.ν) (hPb : IsUnit (fieldPencil (H + Δ) E d.β d.ν).det)
    (hGbe : ∀ a b, ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ a b‖ ≤ 1 / g)
    (hGe : ∀ a b, ‖(fieldPencil H E d.β d.ν)⁻¹ a b‖ ≤ 1 / g)
    (hCTb : ∀ a b, ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ a b‖ ≤
      2 / g * Real.exp (-(σ * torusDist a b)))
    (hsep : ∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ Un → D ≤ torusDist x u)
    (x u₀ : Site l) (hu₀ : u₀ ∈ Un) (hxu₀ : (torusDist x u₀ : ℝ) ≤ D / 4) (z : Site l) :
    Real.exp (-(σ * torusDist x z)) * ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖ ≤
      Real.exp (-(σ * D / 4)) * (2 / g + 2 / g * (1 / g) *
        ((Fintype.card (Site l) : ℝ) * R)) := by
  set c : ℝ := (Fintype.card (Site l) : ℝ) with hc
  by_cases hz : (torusDist x z : ℝ) ≤ D / 4
  · have hzu : (torusDist z u₀ : ℝ) ≤ D / 2 := by
      have := transferSquares_torusDist_triangle z x u₀
      rw [transferSquares_torusDist_comm z x] at this
      have h' : (torusDist z u₀ : ℝ) ≤ torusDist x z + torusDist x u₀ := by exact_mod_cast this
      linarith
    have hfar : ∀ a b, Δ a b ≠ 0 → D / 2 ≤ (torusDist z a : ℝ) := by
      intro a b hab
      have h1 := hsep a b u₀ (Or.inl hab) hu₀
      have h2 := transferSquares_torusDist_triangle a z u₀
      rw [transferSquares_torusDist_comm a z] at h2
      have h2' : (torusDist a u₀ : ℝ) ≤ torusDist z a + torusDist z u₀ := by exact_mod_cast h2
      linarith
    have hterm : ∀ a b, ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z a * Δ a b *
        (fieldPencil H E d.β d.ν)⁻¹ b z‖ ≤
        2 / g * Real.exp (-(σ * D / 4)) * ‖Δ a b‖ * (1 / g) := by
      intro a b
      rw [norm_mul, norm_mul]
      by_cases hab : Δ a b = 0
      · rw [hab, norm_zero, mul_zero, zero_mul, mul_zero, zero_mul]
      · have h1 : ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z a‖ ≤
            2 / g * Real.exp (-(σ * D / 4)) := by
          refine (hCTb z a).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            (by positivity))
          have := hfar a b hab
          nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (hGe b z)
          (norm_nonneg _) (by positivity)
    have hsum : ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖ ≤
        2 / g * Real.exp (-(σ * D / 4)) * (c * R) * (1 / g) := by
      rw [jump_f_eq d hroot hPb z, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a, ‖∑ b, (fieldPencil (H + Δ) E d.β d.ν)⁻¹ z a * Δ a b *
            (fieldPencil H E d.β d.ν)⁻¹ b z‖
          ≤ ∑ a, ∑ b, 2 / g * Real.exp (-(σ * D / 4)) * ‖Δ a b‖ * (1 / g) :=
            Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun b _ => hterm a b)
        _ ≤ ∑ _a : Site l, 2 / g * Real.exp (-(σ * D / 4)) * R * (1 / g) :=
            Finset.sum_le_sum fun a _ => by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (hΔrow a) (by positivity)) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have he : Real.exp (-(σ * torusDist x z)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have := mul_nonneg hσ0 (Nat.cast_nonneg (torusDist x z)); linarith)
    have h0 : 0 ≤ Real.exp (-(σ * D / 4)) * (2 / g) := by positivity
    calc Real.exp (-(σ * torusDist x z)) * ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖
        ≤ 1 * (2 / g * Real.exp (-(σ * D / 4)) * (c * R) * (1 / g)) :=
          mul_le_mul he hsum (norm_nonneg _) zero_le_one
      _ = Real.exp (-(σ * D / 4)) * (2 / g * (1 / g) * (c * R)) := by ring
      _ ≤ _ := by
          rw [mul_add]
          linarith
  · push Not at hz
    have he : Real.exp (-(σ * torusDist x z)) ≤ Real.exp (-(σ * D / 4)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hfz : ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖ ≤ 2 / g := by
      refine (norm_sub_le _ _).trans ?_
      rw [hroot.2.1 z]
      have : 2 / g = 1 / g + 1 / g := by ring
      linarith [hGbe z z, hGe z z]
    have h0 : 0 ≤ 2 / g * (1 / g) * (c * R) := by positivity
    calc Real.exp (-(σ * torusDist x z)) * ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖
        ≤ Real.exp (-(σ * D / 4)) * (2 / g) :=
          mul_le_mul he hfz (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- The first clause of §10.2.5, (10.20), with gap `9/16` along the segment and row sums
`≤ 2e^{T/2}` of `Δ`: on `U_{1/4}`, `|ν' − ν| ≤ e^{−e^T/6}`. -/
private theorem jump_clause1 {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (ν' : Site l → ℂ) (Un : Finset (Site l)) {T K : ℝ}
    (hH : RealSym H) (hΔ : RealSym Δ) (hHr : HopRange H K) (hΔr : HopRange Δ K)
    (hΔrow : ∀ a, ∑ b, ‖Δ a b‖ ≤ 2 * Real.exp (T / 2))
    (hroot : IsPositiveRoot H E d.β d.ν) (hroot' : IsPositiveRoot (H + Δ) E d.β ν')
    (hm1 : 1 ≤ d.m) (hmT : d.m ≤ Real.exp (T / 8)) (hβ : d.β = Real.exp (-T) / d.m)
    (hK1 : 1 ≤ K) (hK : K ≤ Real.exp (T / 8))
    (hy : ∀ x, Real.exp (-(T / 8)) ≤ (d.ν x).im) (hy' : ∀ x, Real.exp (-(T / 8)) ≤ (ν' x).im)
    (hW : ∀ x, ‖d.ν x‖ ≤ Real.exp (T / 8)) (hW' : ∀ x, ‖ν' x‖ ≤ Real.exp (T / 8))
    (hcard : (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T))
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe (analyticQ
      (fieldPencil (H + Δ) E d.β (fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x)))⁻¹ d.β) (9 / 16))
    (hT : 650 ≤ T)
    (hsep : ∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ Un →
      Real.exp (8 * T) ≤ torusDist x u)
    (x : Site l) (hx : ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 4) :
    ‖ν' x - d.ν x‖ ≤ Real.exp (-(Real.exp T / 6)) := by
  obtain ⟨u₀, hu₀, hxu₀⟩ := hx
  have hK0 : 0 < K := by linarith
  obtain ⟨hβ0, hβ1, hg, hβy, hσ⟩ := jump_scale (by linarith) hm1 hmT hβ hK1 hK
  set y₀ := Real.exp (-(T / 8)) with hy₀def
  have hy₀0 : 0 < y₀ := Real.exp_pos _
  have hg0 : 0 < d.β * y₀ := mul_pos hβ0 hy₀0
  have hσ0 : 0 ≤ Real.exp (-(2 * T)) := (Real.exp_pos _).le
  have hHΔ : RealSym (H + Δ) := transferSquares_rs_add hH hΔ
  have hyt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      y₀ ≤ (d.ν z + (t : ℂ) * (ν' z - d.ν z)).im := fun t ht z => by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.sub_im]
    nlinarith [hy z, hy' z, ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hy z)),
      mul_nonneg ht.1 (sub_nonneg.2 (hy' z))]
  have hCTt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b,
      ‖(fieldPencil (H + Δ) E d.β (fun z => d.ν z + (t : ℂ) * (ν' z - d.ν z)))⁻¹ a b‖ ≤
        2 / (d.β * y₀) * Real.exp (-(Real.exp (-(2 * T)) * torusDist a b)) :=
    fun t ht a b => jump_ct hH hΔ hβ0 hy₀0 (hyt t ht) hK0 hβy hσ hHr hΔr a b
  have hWd : ∀ z, ‖ν' z - d.ν z‖ ≤ 2 * Real.exp (T / 8) := fun z =>
    (norm_sub_le _ _).trans (by linarith [hW z, hW' z])
  obtain ⟨Q, hid, hQn, hQe⟩ := jump_riemann (E := E) (q' := 9 / 16) (ε' := (1 - 1 / 8) / 8)
    hHΔ hβ0 hy₀0 hy hy' hroot'.2.1 hWd (by norm_num) (by norm_num) hseg _ hCTt
  have hC := jump_num_C hg0 (by linarith) hβ1 hg
  have hQent : ∀ a b, ‖Q a b‖ ≤ Real.exp (3 * T) *
      Real.exp (-(Real.exp (-(2 * T)) * torusDist a b)) := by
    intro a b
    have he1 : Real.exp (-(Real.exp (-(2 * T)) * torusDist a b)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have := mul_nonneg hσ0 (Nat.cast_nonneg (torusDist a b)); linarith)
    calc ‖Q a b‖ ≤ d.β * (2 / (d.β * y₀) *
          Real.exp (-(Real.exp (-(2 * T)) * torusDist a b))) ^ 2 := hQe a b
      _ = d.β * (2 / (d.β * y₀)) ^ 2 * (Real.exp (-(Real.exp (-(2 * T)) * torusDist a b)) *
          Real.exp (-(Real.exp (-(2 * T)) * torusDist a b))) := by ring
      _ ≤ Real.exp (3 * T) * (1 * Real.exp (-(Real.exp (-(2 * T)) * torusDist a b))) :=
          mul_le_mul hC (mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨hPb, hPbi⟩ := pencil_inv_le (E := E) hHΔ hβ0 hy₀0 hy
  obtain ⟨-, hPi⟩ := pencil_inv_le (E := E) hH hβ0 hy₀0 hy
  have hR0 : (0 : ℝ) ≤ 2 * Real.exp (T / 2) := by positivity
  have hf := jump_source d Un hg0 hσ0 hR0 hΔrow hroot hPb
    (fun a b => rootCorrect_entry hPbi (by positivity) a b)
    (fun a b => rootCorrect_entry hPi (by positivity) a b)
    (fun a b => jump_ct hH hΔ hβ0 hy₀0 hy hK0 hβy hσ hHr hΔr a b) hsep x u₀ hu₀ hxu₀
  have hbound := jump_neumann_entry Q _ _ hid (by norm_num) hQn
    (Real.one_le_exp (by linarith)) hσ0 hQent x hf (by positivity) hWd
    ⌈2 * Real.exp T * (8 / (3 * (1 - 1 / 8)))⌉₊
  have hσD : Real.exp (-(2 * T)) * Real.exp (8 * T) / 4 = Real.exp T ^ 6 / 4 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    ring_nf
  have hε := jump_num_eps hg0 (by linarith) (Nat.cast_nonneg _) hR0 hg hcard le_rfl
  have hε₁ : Real.exp (-(Real.exp (-(2 * T)) * Real.exp (8 * T) / 4)) *
      (2 / (d.β * y₀) + 2 / (d.β * y₀) * (1 / (d.β * y₀)) *
        ((Fintype.card (Site l) : ℝ) * (2 * Real.exp (T / 2)))) ≤
      Real.exp (5 * Real.exp T) * Real.exp (-(Real.exp T ^ 6 / 4)) := by
    rw [hσD, mul_comm]
    exact mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le
  have hlam : (9 / 16 + (1 - 1 / 8) / 8 : ℝ) = (1 + 1 / 8) / 2 + (1 - 1 / 8) / 8 := by norm_num
  rw [hlam] at hbound
  exact hbound.trans (jump_num_clause1 (by norm_num) (by norm_num) (by norm_num; linarith)
    (Nat.cast_nonneg _) hcard (by positivity) hε₁)

/-- The second clause of §10.2.5, (10.20): `‖(G' − G)1_{U_{1/8}}‖ ≤ e^{−e^T/10}`. -/
private theorem jump_clause2 {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (ν' : Site l → ℂ) (Un : Finset (Site l)) {T K : ℝ}
    (hH : RealSym H) (hΔ : RealSym Δ) (hHr : HopRange H K)
    (hΔrow : ∀ a, ∑ b, ‖Δ a b‖ ≤ 2 * Real.exp (T / 2))
    (hroot : IsPositiveRoot H E d.β d.ν) (hroot' : IsPositiveRoot (H + Δ) E d.β ν')
    (hm1 : 1 ≤ d.m) (hmT : d.m ≤ Real.exp (T / 8)) (hβ : d.β = Real.exp (-T) / d.m)
    (hK1 : 1 ≤ K) (hK : K ≤ Real.exp (T / 8))
    (hy : ∀ x, Real.exp (-(T / 8)) ≤ (d.ν x).im) (hy' : ∀ x, Real.exp (-(T / 8)) ≤ (ν' x).im)
    (hW : ∀ x, ‖d.ν x‖ ≤ Real.exp (T / 8)) (hW' : ∀ x, ‖ν' x‖ ≤ Real.exp (T / 8))
    (hcard : (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T)) (hT : 300 ≤ T)
    (hsep : ∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ Un →
      Real.exp (8 * T) ≤ torusDist x u)
    (h1 : ∀ x, (∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 4) →
      ‖ν' x - d.ν x‖ ≤ Real.exp (-(Real.exp T / 6))) :
    OpNormLe (((fieldPencil (H + Δ) E d.β ν')⁻¹ - (fieldPencil H E d.β d.ν)⁻¹) *
      projOn (Finset.univ.filter fun x => ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 8))
      (Real.exp (-(Real.exp T / 10))) := by
  classical
  have hK0 : 0 < K := by linarith
  obtain ⟨hβ0, hβ1, hg, hβy, hσ⟩ := jump_scale (by linarith) hm1 hmT hβ hK1 hK
  set y₀ := Real.exp (-(T / 8)) with hy₀def
  have hy₀0 : 0 < y₀ := Real.exp_pos _
  have hg0 : 0 < d.β * y₀ := mul_pos hβ0 hy₀0
  have hσ0 : 0 ≤ Real.exp (-(2 * T)) := (Real.exp_pos _).le
  have hHΔ : RealSym (H + Δ) := transferSquares_rs_add hH hΔ
  set D := Real.exp (8 * T) with hDdef
  set σ := Real.exp (-(2 * T)) with hσdef
  set g := d.β * y₀ with hgdef
  set U := Finset.univ.filter fun x => ∃ u ∈ Un, (torusDist x u : ℝ) ≤ D / 8 with hU
  set V := Finset.univ.filter fun x => ∃ u ∈ Un, (torusDist x u : ℝ) ≤ D / 4 with hV
  set P := fieldPencil H E d.β d.ν with hP
  set P' := fieldPencil (H + Δ) E d.β ν' with hP'
  obtain ⟨-, hPi⟩ := pencil_inv_le (E := E) hH hβ0 hy₀0 hy
  obtain ⟨-, hP'i⟩ := pencil_inv_le (E := E) hHΔ hβ0 hy₀0 hy'
  set D₁ : Matrix (Site l) (Site l) ℂ :=
    diagonal fun a => if a ∈ V then (d.β : ℂ) * (ν' a - d.ν a) else 0 with hD₁
  set D₂ : Matrix (Site l) (Site l) ℂ :=
    diagonal (fun a => if a ∈ V then 0 else (d.β : ℂ) * (ν' a - d.ν a)) - Δ with hD₂
  have hPP : P - P' = D₁ + D₂ := by
    ext a b
    simp only [hP, hP', hD₁, hD₂, fieldPencil, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdec : (P'⁻¹ - P⁻¹) * projOn U = P'⁻¹ * D₁ * P⁻¹ * projOn U +
      P'⁻¹ * (D₂ * P⁻¹ * projOn U) := by
    rw [transferSquares_resolvent _ _ hroot'.1 hroot.1, hPP]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rfl
  -- part A
  have hD₁n : OpNormLe D₁ (d.β * Real.exp (-(Real.exp T / 6))) := by
    refine jump_op_diag _ fun a => ?_
    split_ifs with ha
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
      exact mul_le_mul_of_nonneg_left (h1 a (Finset.mem_filter.1 ha).2) hβ0.le
    · simp only [norm_zero]
      positivity
  have hA := jump_op_mul (by positivity) zero_le_one
    (jump_op_mul (by positivity) (by positivity)
      (jump_op_mul (by positivity) (by positivity) hP'i hD₁n) hPi) (jump_op_proj U)
  -- part B
  have hCT0 : ∀ a b, ‖P⁻¹ a b‖ ≤ 2 / g * Real.exp (-(σ * torusDist a b)) := fun a b =>
    jump_ct0 hH hβ0 hy₀0 hy hK0 hβy hσ hHr a b
  have hent : ∀ a b, ‖(D₂ * P⁻¹ * projOn U) a b‖ ≤
      (d.β * (2 * Real.exp (T / 8)) + 2 * Real.exp (T / 2)) *
        (2 / g * Real.exp (-(σ * D / 8))) := by
    intro a b
    rw [projOn, mul_diagonal, Matrix.mul_apply]
    by_cases hb : b ∈ U
    · simp only [hb, ↓reduceIte, mul_one]
      obtain ⟨u₁, hu₁, hbu₁⟩ := (Finset.mem_filter.1 hb).2
      have hfar : ∀ c, D₂ a c ≠ 0 → ‖P⁻¹ c b‖ ≤ 2 / g * Real.exp (-(σ * D / 8)) := by
        intro c hc
        have hcb : D / 8 ≤ (torusDist c b : ℝ) := by
          have htri := transferSquares_torusDist_triangle c b u₁
          have htri' : (torusDist c u₁ : ℝ) ≤ torusDist c b + torusDist b u₁ := by
            exact_mod_cast htri
          by_cases hΔac : Δ a c = 0
          · -- the diagonal part: `c = a ∉ V`
            have hac : a = c ∧ a ∉ V := by
              by_contra hcon
              apply hc
              simp only [hD₂, Matrix.sub_apply, diagonal_apply, hΔac, sub_zero]
              by_cases h' : a = c
              · have : a ∈ V := by tauto
                subst h'
                simp [this]
              · simp [h']
            obtain ⟨rfl, haV⟩ := hac
            have hnot : ¬ (torusDist a u₁ : ℝ) ≤ D / 4 := fun h =>
              haV (Finset.mem_filter.2 ⟨Finset.mem_univ _, u₁, hu₁, h⟩)
            push Not at hnot
            linarith
          · have hD := hsep c a u₁ (Or.inr hΔac) hu₁
            have hD0 : 0 ≤ D := (Real.exp_pos _).le
            linarith
        refine (hCT0 c b).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (by positivity))
        nlinarith
      have hrow : ∑ c, ‖D₂ a c‖ ≤ d.β * (2 * Real.exp (T / 8)) + 2 * Real.exp (T / 2) := by
        have hd : ∀ c, ‖D₂ a c‖ ≤ ‖(diagonal (fun a => if a ∈ V then 0 else
            (d.β : ℂ) * (ν' a - d.ν a))) a c‖ + ‖Δ a c‖ := fun c => by
          rw [hD₂, Matrix.sub_apply]
          exact norm_sub_le _ _
        have hdiag : ∑ c, ‖(diagonal (fun a => if a ∈ V then 0 else
            (d.β : ℂ) * (ν' a - d.ν a))) a c‖ ≤ d.β * (2 * Real.exp (T / 8)) := by
          rw [Finset.sum_eq_single a (fun c _ hc => by rw [diagonal_apply_ne _ (Ne.symm hc),
            norm_zero]) (by simp), diagonal_apply_eq]
          split_ifs
          · simp only [norm_zero]; positivity
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (by linarith [hW a, hW' a])) hβ0.le
        calc ∑ c, ‖D₂ a c‖ ≤ ∑ c, (‖(diagonal (fun a => if a ∈ V then 0 else
              (d.β : ℂ) * (ν' a - d.ν a))) a c‖ + ‖Δ a c‖) := Finset.sum_le_sum fun c _ => hd c
          _ = _ := Finset.sum_add_distrib
          _ ≤ _ := add_le_add hdiag (hΔrow a)
      refine (norm_sum_le _ _).trans ?_
      calc ∑ c, ‖D₂ a c * P⁻¹ c b‖ ≤ ∑ c, ‖D₂ a c‖ * (2 / g * Real.exp (-(σ * D / 8))) :=
            Finset.sum_le_sum fun c _ => by
              rw [norm_mul]
              by_cases hc : D₂ a c = 0
              · rw [hc, norm_zero, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (hfar c hc) (norm_nonneg _)
        _ = (∑ c, ‖D₂ a c‖) * (2 / g * Real.exp (-(σ * D / 8))) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hrow (by positivity)
    · simp only [hb, ↓reduceIte, mul_zero, norm_zero]
      positivity
  have hB := jump_op_mul (by positivity) (by positivity) hP'i
    (rootCorrect_op_crude (by positivity) hent)
  rw [hdec]
  have hsum := rootFixed_op_add (by positivity) (by positivity) hA hB
  refine rootFixed_op_mono (by positivity) ?_ hsum
  have hσD : σ * D / 8 = Real.exp T ^ 6 / 8 := by
    rw [hσdef, hDdef, ← Real.exp_add, ← Real.exp_natCast_mul]
    ring_nf
  rw [hσD]
  exact jump_num_clause2 hT hβ0.le hβ1 hg0 hg (Nat.cast_nonneg _) hcard

end Clauses

/-- The second conclusion of `transfer_locality` at an ordinary return, for every set of sites, is
`JumpLocal`. -/
theorem jumpLocal_of_transfer {l : ℕ} [NeZero l] (dm dp : RespData l)
    (Δ : Matrix (Site l) (Site l) ℂ) (T : ℝ)
    (h : ∀ Un : Finset (Site l),
      (∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ Un → Real.exp (8 * T) ≤ torusDist x u) →
      OpNormLe ((dp.G - dm.G) * projOn (Finset.univ.filter fun x =>
        ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 8)) (Real.exp (-(Real.exp T / 10)))) :
    JumpLocal dm dp Δ T := by
  intro Un hsep v
  have h1 := h Un hsep (projOn Un *ᵥ v)
  have hP : projOn (Finset.univ.filter fun x =>
      ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 8) * projOn Un = projOn Un := by
    unfold projOn
    rw [diagonal_mul_diagonal]
    congr 1
    funext a
    by_cases ha : a ∈ Un
    · have h0 : torusDist a a = 0 := by simp [torusDist, cyclicDist]
      have : ∃ u ∈ Un, (torusDist a u : ℝ) ≤ Real.exp (8 * T) / 8 :=
        ⟨a, ha, by rw [h0]; push_cast; positivity⟩
      have hin : a ∈ Finset.univ.filter fun x : Site l =>
          ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 8 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
      rw [ite_eq_left hin, one_mul]
    · simp [ha]
  rw [mulVec_mulVec, Matrix.mul_assoc, hP] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (sq_nonneg _))
  unfold projOn
  rw [mulVec_diagonal]
  by_cases ha : a ∈ Un <;> simp [ha]

/-- (32.4) from the segment derivative estimate: two positive roots `ν`, `ν'` of `H` and `H + Δ`
at the same width, with entry logarithms at most `T/8`, and `‖β G_t∘G_t‖ ≤ 9/16` for the
resolvents `G_t` of `H + Δ` along the segment `ν + t(ν' - ν)`. -/
theorem jumpLocal_of_segGap (cH : ℝ) (hcH : 0 < cH) :
    ∃ Clog : ℝ, 0 < Clog ∧ ∀ (l : ℕ) [NeZero l] (H Δ : Matrix (Site l) (Site l) ℂ) (E T : ℝ)
      (dm : RespData l) (ν' : Site l → ℂ), RealSym H → RealSym Δ → 1 ≤ dm.m →
      dm.β = Real.exp (-T) / dm.m → HopRange H (dm.m ^ cH) → HopRange Δ (dm.m ^ cH) →
      IsPositiveRoot H E dm.β dm.ν → dm.G = (fieldPencil H E dm.β dm.ν)⁻¹ →
      IsPositiveRoot (H + Δ) E dm.β ν' → Clog * Real.log (Real.exp 1 * dm.m) ≤ T →
      pVol l ≤ dm.m → LogCapLe dm (T / 8) → LogCapLe (restored H Δ E dm ν') (T / 8) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe (analyticQ
        (fieldPencil (H + Δ) E dm.β (fun x => dm.ν x + (t : ℂ) * (ν' x - dm.ν x)))⁻¹ dm.β)
        (9 / 16)) →
      JumpLocal dm (restored H Δ E dm ν') Δ T := by
  refine ⟨max (8 * cH + 8) 650, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro l _ H Δ E T dm ν' hH hΔ hm1 hβ hHr hΔr hroot hG hroot' hClog hpv hcap hcap' hseg
  obtain ⟨hmT, hK, hT⟩ := jump_params hm1 hcH hClog
  refine jumpLocal_of_transfer _ _ _ _ fun Un hsep => ?_
  have hK1 : 1 ≤ dm.m ^ cH := Real.one_le_rpow hm1 hcH.le
  have hm0 : 0 < dm.m := by linarith
  have hβ0 : 0 ≤ dm.β := by rw [hβ]; positivity
  have hβ1 : dm.β ≤ 1 := by
    rw [hβ]
    exact (div_le_self (Real.exp_pos _).le hm1).trans (Real.exp_le_one_iff.2 (by linarith))
  -- the entry bounds at the two roots
  have hν : ∀ x, ‖dm.ν x‖ + 1 / (dm.ν x).im ≤ Real.exp (T / 8) := fun x =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
  have hν' : ∀ x, ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (T / 8) := fun x =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (hcap' x x x))
  have hGc : ∀ a b, ‖(fieldPencil H E dm.β dm.ν)⁻¹ a b‖ ≤ Real.exp (T / 8) := fun a b => by
    rw [← hG]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (hcap a a b))
  have hGc' : ∀ a b, ‖(fieldPencil (H + Δ) E dm.β ν')⁻¹ a b‖ ≤ Real.exp (T / 8) := fun a b =>
    (le_max_right _ _).trans ((le_max_right _ _).trans (hcap' a a b))
  have hlow : ∀ (w : Site l → ℂ), (∀ x, 0 < (w x).im) →
      (∀ x, ‖w x‖ + 1 / (w x).im ≤ Real.exp (T / 8)) → ∀ x, Real.exp (-(T / 8)) ≤ (w x).im := by
    intro w hpos hw x
    have h1 : 1 / (w x).im ≤ Real.exp (T / 8) := by linarith [hw x, norm_nonneg (w x)]
    rw [one_div] at h1
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (hpos x) h1
  have hy := hlow dm.ν hroot.2.2 hν
  have hy' := hlow ν' hroot'.2.2 hν'
  have hW : ∀ x, ‖dm.ν x‖ ≤ Real.exp (T / 8) := fun x => by
    have : 0 ≤ 1 / (dm.ν x).im := (one_div_pos.2 (hroot.2.2 x)).le
    linarith [hν x]
  have hW' : ∀ x, ‖ν' x‖ ≤ Real.exp (T / 8) := fun x => by
    have : 0 ≤ 1 / (ν' x).im := (one_div_pos.2 (hroot'.2.2 x)).le
    linarith [hν' x]
  have hcard := jump_card (by linarith : (0 : ℝ) ≤ T) hpv hmT
  -- the row sums of `Δ`, diagonal included
  have hrow : ∀ a, ∑ b, ‖Δ a b‖ ≤ 2 * Real.exp (T / 2) := by
    intro a
    have hd := jump_diag hroot hroot' hβ0 hβ1 (by linarith) hHr hΔr hK hν hν' hGc hGc' a
    have h2 : Real.exp (T / 8) ≤ Real.exp (T / 2) := Real.exp_le_exp.2 (by linarith)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    linarith [hΔr.2 a]
  have c1 : ∀ x, (∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 4) →
      ‖ν' x - dm.ν x‖ ≤ Real.exp (-(Real.exp T / 6)) := fun x hx =>
    jump_clause1 dm ν' Un hH hΔ hHr hΔr hrow hroot hroot' hm1 hmT hβ hK1 hK hy hy' hW hW' hcard
      hseg hT hsep x hx
  have c2 := jump_clause2 dm ν' Un hH hΔ hHr hrow hroot hroot' hm1 hmT hβ hK1 hK hy hy' hW
    hW' hcard (by linarith) hsep c1
  rw [hG]
  exact c2

end Anderson2D.Growth
