module

public import Anderson2D.Return.RootCorrect
public import Anderson2D.Return.PathDet

/-!
# Locality of a return, §10.2.5

Away from the restored support the restored root, resolvent and read-out maps are
exponentially close to the unrestored ones, and the kept-space bound passes across a return.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

section KeptJump

/-- `e^5 ≥ 100`. -/
private theorem locality_exp_five : (100 : ℝ) ≤ Real.exp 5 := by
  have h := Real.exp_one_gt_d9
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow 5]
  have h1 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
    pow_le_pow_left₀ (by norm_num) h.le 5
  nlinarith

/-- `(x^{1/4})⁴ = x` for `x ≥ 0`. -/
private theorem locality_root4_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  have h := Real.rpow_inv_natCast_pow hx (n := 4) (by norm_num)
  rwa [show ((4 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at h

/-- `Fq ≥ 0` for positive masses. -/
private theorem locality_Fq_nonneg {l : ℕ} [NeZero l] (d : RespData l) (hd : ∀ a, 0 < d.mass a)
    (v : Site l → ℂ) : 0 ≤ Fq d v :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hd a).le

/-- The arithmetic of (10.23) ⟹ (10.24) at one vector: from `R ≥ λL`, `F ≤ (2H/5)R²`,
`|R^# − R| ≤ ηL`, `|F^{#1/4} − F^{1/4}| ≤ η√L`, `ηe^{εT} ≤ 1/100` and
`η ≤ e^{−εT/2} − e^{−εT}` follow `R^# ≥ e^{−εT}L` and `F^# ≤ (H/2)R^{#2}`. -/
private theorem locality_kept_step (H L R Rs F Fs η E : ℝ) (hH : 1 ≤ H) (hL : 0 ≤ L)
    (hF0 : 0 ≤ F) (hFs0 : 0 ≤ Fs) (hE : 1 ≤ E) (hη : 0 ≤ η)
    (hρ : η * E ≤ 1 / 100) (hRlo : L ≤ E * Rs) (hRs : 0 ≤ Rs) (hR0 : 0 ≤ R)
    (hRR : R ≤ Rs + η * L) (hFF : F ≤ 2 * H / 5 * R ^ 2)
    (hFq : Fs ^ (1 / 4 : ℝ) ≤ F ^ (1 / 4 : ℝ) + η * Real.sqrt L) :
    Fs ≤ H / 2 * Rs ^ 2 := by
  set s := Real.sqrt Rs with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Rs := Real.sq_sqrt hRs
  have hρ' : η * E * Rs ≤ Rs / 100 := by nlinarith
  have hR1 : R ≤ 101 / 100 * Rs := by nlinarith
  set B := 2 * H / 5 * (101 / 100) ^ 2 * s ^ 4 with hB
  have hB0 : 0 ≤ B := by positivity
  set b := Real.sqrt (Real.sqrt B) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb4 : b ^ 4 = B := by
    rw [hb, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hB0]
  set a := F ^ (1 / 4 : ℝ) with ha
  set a' := Fs ^ (1 / 4 : ℝ) with ha'
  have ha0 : 0 ≤ a := Real.rpow_nonneg hF0 _
  have ha'0 : 0 ≤ a' := Real.rpow_nonneg hFs0 _
  have ha4 : a ^ 4 = F := locality_root4_pow hF0
  have ha'4 : a' ^ 4 = Fs := locality_root4_pow hFs0
  -- `a ≤ b`
  have hab : a ≤ b := by
    have h1 : a ^ 4 ≤ b ^ 4 := by
      rw [ha4, hb4, hB]
      have h2 : R ^ 2 ≤ (101 / 100 * Rs) ^ 2 := pow_le_pow_left₀ hR0 hR1 2
      have h3 : s ^ 4 = Rs ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
      rw [h3]
      have h4 : 0 ≤ 2 * H / 5 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ ha0 hb0 (by norm_num)).1 h1
  -- `η√L ≤ s/100`
  have hsL : η * Real.sqrt L ≤ s / 100 := by
    have h1 : Real.sqrt L ≤ Real.sqrt E * s := by
      rw [hs, ← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt hRlo
    have h2 : Real.sqrt E ≤ E := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    calc η * Real.sqrt L ≤ η * (E * s) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hs0)) hη
      _ = η * E * s := by ring
      _ ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right hρ hs0
      _ = s / 100 := by ring
  -- `s/100 ≤ (13/1000) b`
  have hsb : s / 100 ≤ 13 / 1000 * b := by
    have h1 : (s / 100) ^ 4 ≤ (13 / 1000 * b) ^ 4 := by
      rw [mul_pow, hb4, hB, div_pow]
      have h4 : 0 ≤ s ^ 4 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
  have ha'b : a' ≤ 1013 / 1000 * b := by linarith
  have h5 : a' ^ 4 ≤ (1013 / 1000 * b) ^ 4 := pow_le_pow_left₀ ha'0 ha'b 4
  rw [mul_pow, hb4, hB] at h5
  have h3 : s ^ 4 = Rs ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  rw [h3, ha'4] at h5
  have h6 : 0 ≤ H * Rs ^ 2 := by positivity
  nlinarith

end KeptJump

section Operators

variable {l : ℕ} [NeZero l]

/-- `‖AB‖ ≤ ‖A‖‖B‖`. -/
private theorem locality_op_mul {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) := by
  refine rootFixed_op_of_nrm fun v => ?_
  rw [← mulVec_mulVec]
  calc Real.sqrt (l2sq (A *ᵥ (B *ᵥ v))) ≤ s * Real.sqrt (l2sq (B *ᵥ v)) :=
        transferSquares_op_nrm hA hs _
    _ ≤ s * (t * Real.sqrt (l2sq v)) :=
        mul_le_mul_of_nonneg_left (transferSquares_op_nrm hB ht v) hs
    _ = s * t * Real.sqrt (l2sq v) := by ring

/-- A diagonal matrix with entries of modulus `≤ t` has norm `≤ t`. -/
private theorem locality_op_diag (w : Site l → ℂ) {t : ℝ} (h : ∀ a, ‖w a‖ ≤ t) :
    OpNormLe (diagonal w) t := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (h a) 2) (sq_nonneg _)

/-- `‖P_U‖ ≤ 1`. -/
private theorem locality_op_proj (U : Finset (Site l)) : OpNormLe (projOn U) 1 :=
  locality_op_diag _ fun a => by split_ifs <;> simp

/-- `‖∑ A_i‖ ≤ ∑ ‖A_i‖`. -/
private theorem locality_op_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ)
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
private theorem locality_entry_le (v : Site l → ℂ) (a : Site l) :
    ‖v a‖ ≤ Real.sqrt (l2sq v) := by
  rw [← Real.sqrt_sq (norm_nonneg (v a))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b => ‖v b‖ ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a))

/-- Entries of modulus `≤ t` give `‖v‖₂ ≤ √|Λ| t`. -/
private theorem locality_l2_le (v : Site l → ℂ) {t : ℝ} (ht : 0 ≤ t) (h : ∀ a, ‖v a‖ ≤ t) :
    Real.sqrt (l2sq v) ≤ Real.sqrt (Fintype.card (Site l)) * t := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc l2sq v = ∑ a, ‖v a‖ ^ 2 := rfl
    _ ≤ ∑ _a : Site l, t ^ 2 := Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    _ = _ := by simp

/-- `‖Q^M v‖₂ ≤ λ^M‖v‖₂`. -/
private theorem locality_pow_nrm {Q : Matrix (Site l) (Site l) ℂ} {lam : ℝ} (hl : 0 ≤ lam)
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
private theorem locality_neumann (Q : Matrix (Site l) (Site l) ℂ) (u f : Site l → ℂ)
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
private theorem locality_pow_entry (Q : Matrix (Site l) (Site l) ℂ) {C σ : ℝ} (hC : 0 ≤ C)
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

section Riemann

variable {l : ℕ} [NeZero l]

/-- The Combes–Thomas bound of §10.2.3 at rate `σ`: for real symmetric `H`, `Δ` of range and
row sums `K`, `Im w ≥ y₀ > 0`, `σK ≤ 1` and `8σK² ≤ βy₀`,
`|(H + Δ − E − β[w])⁻¹_ab| ≤ 2(βy₀)⁻¹e^{−σ dist(a,b)}`. -/
private theorem locality_ct {H Δ : Matrix (Site l) (Site l) ℂ} {E β y₀ K σ : ℝ}
    {w : Site l → ℂ} (hH : RealSym H) (hΔ : RealSym Δ) (hβ : 0 < β) (hy₀ : 0 < y₀)
    (hw : ∀ x, y₀ ≤ (w x).im) (hσ : 0 ≤ σ) (hσK : σ * K ≤ 1)
    (hct : 8 * σ * K ^ 2 ≤ β * y₀) (hHr : HopRange H K) (hΔr : HopRange Δ K) (a b : Site l) :
    ‖(fieldPencil (H + Δ) E β w)⁻¹ a b‖ ≤ 2 / (β * y₀) * Real.exp (-(σ * torusDist a b)) := by
  have hc : 0 < β * y₀ := mul_pos hβ hy₀
  obtain ⟨hP, hinv⟩ := pencil_inv_le (E := E) (transferSquares_rs_add hH hΔ) hβ hy₀ hw
  have hQ := transferSquares_ct_pencil E β w hH hΔ hσ hσK hHr hΔr a
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hHr.2 a)
  have hQ' := rootFixed_op_mono (by positivity)
    (show 4 * σ * K ^ 2 ≤ β * y₀ / 2 by linarith) hQ
  have hφ : ∀ x, 0 < Real.exp (σ * torusDist a x) := fun x => Real.exp_pos _
  have h := transferSquares_ct _ hP hc hinv _ hφ hQ' a b
  have haa : torusDist a a = 0 := by simp [torusDist, cyclicDist]
  rw [haa, Nat.cast_zero, mul_zero, Real.exp_zero, div_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

omit [NeZero l] in
/-- The difference of two pencils on the segment `ν + t(ν' − ν)`. -/
private theorem locality_pencil_sub (H : Matrix (Site l) (Site l) ℂ) (E β t₀ t₁ : ℝ)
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
private theorem locality_riemann {H Δ : Matrix (Site l) (Site l) ℂ} {E β y₀ q' ε' W : ℝ}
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
    rw [locality_pencil_sub, hstep]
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
      have h := locality_op_sum (Finset.range N) (fun j => ((1 / N : ℝ) : ℂ) • analyticQ (Gj j) β)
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
private theorem locality_neumann_entry (Q : Matrix (Site l) (Site l) ℂ) (u f : Site l → ℂ)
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
  have hN := congrFun (locality_neumann Q u f hu M) x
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
              have h1 := locality_pow_entry Q (by linarith) hσ hQ n x z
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
  · calc ‖((Q ^ M) *ᵥ u) x‖ ≤ Real.sqrt (l2sq ((Q ^ M) *ᵥ u)) := locality_entry_le _ x
      _ ≤ lam ^ M * Real.sqrt (l2sq u) := locality_pow_nrm hl hQn u M
      _ ≤ lam ^ M * (Real.sqrt c * Wu) :=
          mul_le_mul_of_nonneg_left (locality_l2_le u hWu0 hWu) (by positivity)

end Riemann

section Budget

/-- `e^{−1} ≤ 1/2`. -/
private theorem locality_exp_neg_one : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have := Real.exp_one_gt_d9
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- `e^{−2} ≤ 1/4`. -/
private theorem locality_exp_neg_two : Real.exp (-2) ≤ 1 / 4 := by
  have h : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [h]
  have h1 := locality_exp_neg_one
  have h2 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  nlinarith

/-- The scales at a return time `T ≥ 14` with `1 ≤ 𝔪 ≤ e^{T/8}`, `β = e^{−T}/𝔪`,
`0 ≤ K ≤ e^{T/8}` and `y₀ ≥ e^{−T/8}`: `0 < β ≤ e^{−T}`, `(βy₀)⁻¹ ≤ e^{5T/4}`, and the
Combes–Thomas conditions at `σ = e^{−2T}`. -/
private theorem locality_scale {m β K y₀ T : ℝ} (hT : 14 ≤ T) (hm1 : 1 ≤ m)
    (hmT : m ≤ Real.exp (T / 8)) (hβ : β = Real.exp (-T) / m) (hK0 : 0 ≤ K)
    (hK : K ≤ Real.exp (T / 8)) (hy₀ : Real.exp (-(T / 8)) ≤ y₀) :
    0 < β ∧ β ≤ Real.exp (-T) ∧ 0 < y₀ ∧ 1 / (β * y₀) ≤ Real.exp (5 * T / 4) ∧
      Real.exp (-(2 * T)) * K ≤ 1 ∧ 8 * Real.exp (-(2 * T)) * K ^ 2 ≤ β * y₀ := by
  have hm0 : 0 < m := by linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ Real.exp (-T) := by
    rw [hβ]
    exact div_le_self (Real.exp_pos _).le hm1
  have hy0 : 0 < y₀ := lt_of_lt_of_le (Real.exp_pos _) hy₀
  have hβl : Real.exp (-(9 * T / 8)) ≤ β := by
    rw [hβ, le_div_iff₀ hm0]
    calc Real.exp (-(9 * T / 8)) * m ≤ Real.exp (-(9 * T / 8)) * Real.exp (T / 8) :=
          mul_le_mul_of_nonneg_left hmT (Real.exp_pos _).le
      _ = Real.exp (-T) := by rw [← Real.exp_add]; ring_nf
  have hg : Real.exp (-(5 * T / 4)) ≤ β * y₀ := by
    calc Real.exp (-(5 * T / 4)) = Real.exp (-(9 * T / 8)) * Real.exp (-(T / 8)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ β * y₀ := mul_le_mul hβl hy₀ (Real.exp_pos _).le hβ0.le
  refine ⟨hβ0, hβ1, hy0, ?_, ?_, ?_⟩
  · calc 1 / (β * y₀) ≤ 1 / Real.exp (-(5 * T / 4)) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hg
      _ = Real.exp (5 * T / 4) := by rw [Real.exp_neg, one_div, inv_inv]
  · calc Real.exp (-(2 * T)) * K ≤ Real.exp (-(2 * T)) * Real.exp (T / 8) :=
          mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
      _ = Real.exp (-(15 * T / 8)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  · have hK2 : K ^ 2 ≤ Real.exp (T / 4) := by
      calc K ^ 2 ≤ Real.exp (T / 8) ^ 2 := pow_le_pow_left₀ hK0 hK 2
        _ = Real.exp (T / 4) := by rw [← Real.exp_natCast_mul]; ring_nf
    have h8 : 8 ≤ Real.exp (T / 2) := by
      have := Real.add_one_le_exp (T / 2)
      linarith
    calc 8 * Real.exp (-(2 * T)) * K ^ 2 ≤ 8 * Real.exp (-(2 * T)) * Real.exp (T / 4) :=
          mul_le_mul_of_nonneg_left hK2 (by positivity)
      _ ≤ Real.exp (T / 2) * Real.exp (-(2 * T)) * Real.exp (T / 4) := by gcongr
      _ = Real.exp (-(5 * T / 4)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ β * y₀ := hg

/-- The head of the first clause: for `T ≥ 300 + 100B`, `X = e^T` and `M ≤ 2XB + 1`,
`exp(M + X + 4XM + 5X − X⁶/4) ≤ e^{−X/6}/2`. -/
private theorem locality_num_head {T B Mr : ℝ} (hT : 300 + 100 * B ≤ T) (hB : 0 ≤ B)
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
        mul_le_mul_of_nonneg_left locality_exp_neg_one (Real.exp_pos _).le
    _ = _ := by ring

/-- The tail of the first clause: `e^{−2X}e^{X/2}·2e^{T/8} ≤ e^{−X/6}/2` for `T ≥ 1`. -/
private theorem locality_num_tail {T : ℝ} (hT : 1 ≤ T) :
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
        exact locality_exp_neg_two
    _ = _ := by ring

end Budget

section Numbers

/-- `β(2/g)² ≤ e^{3T}` for `β ≤ e^{−T}`, `1/g ≤ e^{5T/4}`, `T ≥ 2`. -/
private theorem locality_num_C {β g T : ℝ} (hg0 : 0 < g) (hT : 2 ≤ T)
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

/-- The source scale `ε₁ = e^{−X⁶/4}(2/g + (2/g)(1/g)|Λ|2K) ≤ e^{5X}e^{−X⁶/4}`. -/
private theorem locality_num_eps {g T c K : ℝ} (hg0 : 0 < g) (hT : 1 ≤ T) (hc0 : 0 ≤ c)
    (hK0 : 0 ≤ K) (hgT : 1 / g ≤ Real.exp (5 * T / 4)) (hcX : c ≤ Real.exp (Real.exp T))
    (hK : K ≤ Real.exp (T / 8)) :
    2 / g + 2 / g * (1 / g) * (c * (2 * K)) ≤ Real.exp (5 * Real.exp T) := by
  set X := Real.exp T with hX
  have hX1 : T + 1 ≤ X := Real.add_one_le_exp T
  have h1 : 2 / g ≤ 2 * Real.exp (5 * T / 4) := by
    rw [show 2 / g = 2 * (1 / g) by ring]; linarith
  have h2 : 2 / g * (1 / g) * (c * (2 * K)) ≤
      2 * Real.exp (5 * T / 4) * Real.exp (5 * T / 4) * (Real.exp X * (2 * Real.exp (T / 8))) :=
    mul_le_mul (mul_le_mul h1 hgT (by positivity) (by positivity))
      (mul_le_mul hcX (by linarith) (by positivity) (Real.exp_pos _).le) (by positivity)
      (by positivity)
  have h3 : 2 * Real.exp (5 * T / 4) ≤ Real.exp (4 * X) := by
    have h4 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    calc 2 * Real.exp (5 * T / 4) ≤ Real.exp 1 * Real.exp (5 * T / 4) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (1 + 5 * T / 4) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h5 : 2 * Real.exp (5 * T / 4) * Real.exp (5 * T / 4) *
      (Real.exp X * (2 * Real.exp (T / 8))) ≤ Real.exp (4 * X) := by
    have h4 : 4 ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    calc 2 * Real.exp (5 * T / 4) * Real.exp (5 * T / 4) *
          (Real.exp X * (2 * Real.exp (T / 8))) =
          4 * Real.exp (5 * T / 4 + 5 * T / 4 + X + T / 8) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp 2 * Real.exp (5 * T / 4 + 5 * T / 4 + X + T / 8) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (2 + (5 * T / 4 + 5 * T / 4 + X + T / 8)) := (Real.exp_add _ _).symm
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
private theorem locality_num_clause1 {T q c ε₁ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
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
      _ ≤ _ := locality_num_tail (by linarith)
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
      _ ≤ _ := locality_num_head hT hB0 hMhi
  linarith

/-- The budget of the second clause: `(1/g)²βe^{−X/6} + (1/g)|Λ|(2βe^{T/8} + 2K)(2/g)e^{−X⁶/8}
≤ e^{−X/10}` for `X = e^T`, `T ≥ 300`. -/
private theorem locality_num_clause2 {T β g c K : ℝ} (hT : 300 ≤ T) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ Real.exp (-T)) (hg0 : 0 < g) (hgT : 1 / g ≤ Real.exp (5 * T / 4)) (hc0 : 0 ≤ c)
    (hcX : c ≤ Real.exp (Real.exp T)) (hK0 : 0 ≤ K) (hK : K ≤ Real.exp (T / 8)) :
    1 / g * (β * Real.exp (-(Real.exp T / 6))) * (1 / g) * 1 +
      1 / g * (c * ((β * (2 * Real.exp (T / 8)) + 2 * K) *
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
          mul_le_mul_of_nonneg_left locality_exp_neg_one (Real.exp_pos _).le
      _ = _ := by ring
  -- part B
  have hB : 1 / g * (c * ((β * (2 * Real.exp (T / 8)) + 2 * K) *
      (2 / g * Real.exp (-(X ^ 6 / 8))))) ≤ Real.exp (-(X / 10)) / 2 := by
    have hs : β * (2 * Real.exp (T / 8)) + 2 * K ≤ 4 * Real.exp (T / 8) := by
      have : β * (2 * Real.exp (T / 8)) ≤ 1 * (2 * Real.exp (T / 8)) :=
        mul_le_mul_of_nonneg_right hβ1' (by positivity)
      linarith
    have h2g : 2 / g ≤ 2 * Real.exp (5 * T / 4) := by
      rw [show 2 / g = 2 * (1 / g) by ring]; linarith
    have h1 : 1 / g * (c * ((β * (2 * Real.exp (T / 8)) + 2 * K) *
        (2 / g * Real.exp (-(X ^ 6 / 8))))) ≤
        Real.exp (5 * T / 4) * (Real.exp X * (4 * Real.exp (T / 8) *
          (2 * Real.exp (5 * T / 4) * Real.exp (-(X ^ 6 / 8))))) := by
      gcongr
    have h8 : 8 ≤ Real.exp 3 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    have e : Real.exp (5 * T / 4) * (Real.exp X * (4 * Real.exp (T / 8) *
        (2 * Real.exp (5 * T / 4) * Real.exp (-(X ^ 6 / 8))))) =
        8 * Real.exp (5 * T / 4 + X + T / 8 + 5 * T / 4 - X ^ 6 / 8) := by
      rw [show 5 * T / 4 + X + T / 8 + 5 * T / 4 - X ^ 6 / 8 =
        5 * T / 4 + X + T / 8 + 5 * T / 4 + -(X ^ 6 / 8) by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    have hX6 : 100 * X ≤ X ^ 6 := by
      have h1' : 1 ≤ X := by linarith
      have h4 : 1 ≤ X ^ 4 := one_le_pow₀ h1'
      have h5 : X ≤ X ^ 5 := by nlinarith
      have h6 : 100 ≤ X ^ 5 := by linarith
      nlinarith
    have h3 : 3 + (5 * T / 4 + X + T / 8 + 5 * T / 4 - X ^ 6 / 8) ≤ -(X / 10) + -1 := by
      linarith
    calc _ ≤ _ := h1
      _ = _ := e
      _ ≤ Real.exp 3 * Real.exp (5 * T / 4 + X + T / 8 + 5 * T / 4 - X ^ 6 / 8) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (3 + (5 * T / 4 + X + T / 8 + 5 * T / 4 - X ^ 6 / 8)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(X / 10) + -1) := Real.exp_le_exp.2 h3
      _ = Real.exp (-(X / 10)) * Real.exp (-1) := Real.exp_add _ _
      _ ≤ Real.exp (-(X / 10)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left locality_exp_neg_one (Real.exp_pos _).le
      _ = _ := by ring
  linarith

/-- `6e^a ≤ e^b` once `a + 3 ≤ b`. -/
private theorem locality_six_exp {a b : ℝ} (h : a + 3 ≤ b) : 6 * Real.exp a ≤ Real.exp b := by
  have h8 : 8 ≤ Real.exp 3 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  calc 6 * Real.exp a ≤ Real.exp 3 * Real.exp a :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (a + 3) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

/-- The budget of the third clause: `κ(2/g) ≤ e^{−X/20}` for
`κ = e^{−X/10} + e^{−X/12}/g + |Λ|·2(2/g)e^{−X⁶/8}`, `X = e^T`, `T ≥ 300`. -/
private theorem locality_num_clause3 {T g c : ℝ} (hT : 300 ≤ T) (hg0 : 0 < g)
    (hgT : 1 / g ≤ Real.exp (5 * T / 4)) (hcX : c ≤ Real.exp (Real.exp T)) :
    (Real.exp (-(Real.exp T / 10)) + Real.exp (-(Real.exp T / 12)) * (1 / g) +
      c * (2 * (2 / g * Real.exp (-(Real.exp T ^ 6 / 8))))) * (2 / g) ≤
      Real.exp (-(1 / 20 * Real.exp T)) := by
  set X := Real.exp T with hX
  have hX1 : T + 1 ≤ X := Real.add_one_le_exp T
  have hXq : T ^ 2 / 2 ≤ X := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ T)
    linarith
  have hX6 : 100 * X ≤ X ^ 6 := by
    have h1' : 1 ≤ X := by linarith
    have h4 : 1 ≤ X ^ 4 := one_le_pow₀ h1'
    have h5 : X ≤ X ^ 5 := by nlinarith
    have h6 : 100 ≤ X ^ 5 := by linarith
    nlinarith
  set Y := Real.exp (5 * T / 4) with hY
  have h2g : 2 / g ≤ 2 * Y := by rw [show 2 / g = 2 * (1 / g) by ring]; linarith
  have hY0 : 0 < Y := Real.exp_pos _
  have hb1 : 6 * (Real.exp (-(X / 10)) * (2 * Y)) ≤ Real.exp (-(1 / 20 * X)) := by
    have e : Real.exp (-(X / 10)) * (2 * Y) = 2 * Real.exp (-(X / 10) + 5 * T / 4) := by
      rw [Real.exp_add]; ring
    rw [e]
    have := locality_six_exp (a := -(X / 10) + 5 * T / 4 + Real.log 2)
      (b := -(1 / 20 * X)) (by
        have hl : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        nlinarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at this
    linarith
  have hb2 : 6 * (Real.exp (-(X / 12)) * Y * (2 * Y)) ≤ Real.exp (-(1 / 20 * X)) := by
    have e : Real.exp (-(X / 12)) * Y * (2 * Y) =
        2 * Real.exp (-(X / 12) + 5 * T / 4 + 5 * T / 4) := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e]
    have := locality_six_exp (a := -(X / 12) + 5 * T / 4 + 5 * T / 4 + Real.log 2)
      (b := -(1 / 20 * X)) (by
        have hl : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        nlinarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at this
    linarith
  have hb3 : 6 * (Real.exp X * (2 * (2 * Y * Real.exp (-(X ^ 6 / 8)))) * (2 * Y)) ≤
      Real.exp (-(1 / 20 * X)) := by
    have e : Real.exp X * (2 * (2 * Y * Real.exp (-(X ^ 6 / 8)))) * (2 * Y) =
        8 * Real.exp (X + 5 * T / 4 + 5 * T / 4 + -(X ^ 6 / 8)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [e]
    have := locality_six_exp (a := X + 5 * T / 4 + 5 * T / 4 + -(X ^ 6 / 8) + 3)
      (b := -(1 / 20 * X)) (by nlinarith)
    have h8 : 8 ≤ Real.exp 3 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    rw [Real.exp_add] at this
    nlinarith [Real.exp_pos (X + 5 * T / 4 + 5 * T / 4 + -(X ^ 6 / 8))]
  have hge : 1 / g ≤ Y := hgT
  calc (Real.exp (-(X / 10)) + Real.exp (-(X / 12)) * (1 / g) +
        c * (2 * (2 / g * Real.exp (-(X ^ 6 / 8))))) * (2 / g)
      ≤ (Real.exp (-(X / 10)) + Real.exp (-(X / 12)) * Y +
        Real.exp X * (2 * (2 * Y * Real.exp (-(X ^ 6 / 8))))) * (2 * Y) := by
        gcongr
    _ = Real.exp (-(X / 10)) * (2 * Y) + Real.exp (-(X / 12)) * Y * (2 * Y) +
        Real.exp X * (2 * (2 * Y * Real.exp (-(X ^ 6 / 8)))) * (2 * Y) := by ring
    _ ≤ _ := by linarith [Real.exp_pos (-(1 / 20 * X))]

end Numbers

section Clauses

variable {l : ℕ} [NeZero l]

/-- `G^b − G = −G^bΔG` on the diagonal: `diag G^b − ν = −diag(G^bΔG)` at a positive root `ν`
of `H`. -/
private theorem locality_f_eq {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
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
`e^{−σ dist(x,z)}|G^b_zz − ν_z| ≤ e^{−σD/4}(2/g + (2/g)(1/g)|Λ|2K)`, from the separation of
the restored support at distance `D` and Combes–Thomas for `G^b`. -/
private theorem locality_source {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (Un : Finset (Site l)) {K g σ D : ℝ} (hg0 : 0 < g) (hσ0 : 0 ≤ σ)
    (hΔr : HopRange Δ K) (hΔd : ∀ x, ‖Δ x x‖ ≤ K)
    (hroot : IsPositiveRoot H E d.β d.ν) (hPb : IsUnit (fieldPencil (H + Δ) E d.β d.ν).det)
    (hGbe : ∀ a b, ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ a b‖ ≤ 1 / g)
    (hGe : ∀ a b, ‖(fieldPencil H E d.β d.ν)⁻¹ a b‖ ≤ 1 / g)
    (hCTb : ∀ a b, ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ a b‖ ≤
      2 / g * Real.exp (-(σ * torusDist a b)))
    (hsep : ∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ Un → D ≤ torusDist x u)
    (x u₀ : Site l) (hu₀ : u₀ ∈ Un) (hxu₀ : (torusDist x u₀ : ℝ) ≤ D / 4) (z : Site l) :
    Real.exp (-(σ * torusDist x z)) * ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖ ≤
      Real.exp (-(σ * D / 4)) * (2 / g + 2 / g * (1 / g) *
        ((Fintype.card (Site l) : ℝ) * (2 * K))) := by
  set c : ℝ := (Fintype.card (Site l) : ℝ) with hc
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hΔd x)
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
        2 / g * Real.exp (-(σ * D / 4)) * (c * (2 * K)) * (1 / g) := by
      rw [locality_f_eq d hroot hPb z, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a, ‖∑ b, (fieldPencil (H + Δ) E d.β d.ν)⁻¹ z a * Δ a b *
            (fieldPencil H E d.β d.ν)⁻¹ b z‖
          ≤ ∑ a, ∑ b, 2 / g * Real.exp (-(σ * D / 4)) * ‖Δ a b‖ * (1 / g) :=
            Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun b _ => hterm a b)
        _ ≤ ∑ _a : Site l, 2 / g * Real.exp (-(σ * D / 4)) * (2 * K) * (1 / g) :=
            Finset.sum_le_sum fun a _ => by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (transferSquares_row Δ hΔr hΔd a) (by positivity)) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have he : Real.exp (-(σ * torusDist x z)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have := mul_nonneg hσ0 (Nat.cast_nonneg (torusDist x z)); linarith)
    have h0 : 0 ≤ Real.exp (-(σ * D / 4)) * (2 / g) := by positivity
    calc Real.exp (-(σ * torusDist x z)) * ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖
        ≤ 1 * (2 / g * Real.exp (-(σ * D / 4)) * (c * (2 * K)) * (1 / g)) :=
          mul_le_mul he hsum (norm_nonneg _) zero_le_one
      _ = Real.exp (-(σ * D / 4)) * (2 / g * (1 / g) * (c * (2 * K))) := by ring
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
    have h0 : 0 ≤ 2 / g * (1 / g) * (c * (2 * K)) := by positivity
    calc Real.exp (-(σ * torusDist x z)) * ‖(fieldPencil (H + Δ) E d.β d.ν)⁻¹ z z - d.ν z‖
        ≤ Real.exp (-(σ * D / 4)) * (2 / g) :=
          mul_le_mul he hfz (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- The first clause of §10.2.5, (10.20): on `U_{1/4}`, `|ν^# − ν| ≤ e^{−e^T/6}`. -/
private theorem locality_clause1 {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (ν' : Site l → ℂ) (Un : Finset (Site l)) {T K q y₀ : ℝ}
    (hH : RealSym H) (hΔ : RealSym Δ) (hHr : HopRange H K) (hΔr : HopRange Δ K)
    (hΔd : ∀ x, ‖Δ x x‖ ≤ K)
    (hroot : IsPositiveRoot H E d.β d.ν) (hroot' : IsPositiveRoot (H + Δ) E d.β ν')
    (hm1 : 1 ≤ d.m) (hmT : d.m ≤ Real.exp (T / 8)) (hβ : d.β = Real.exp (-T) / d.m)
    (hK : K ≤ Real.exp (T / 8))
    (hy₀ : Real.exp (-(T / 8)) ≤ y₀) (hy : ∀ x, y₀ ≤ (d.ν x).im) (hy' : ∀ x, y₀ ≤ (ν' x).im)
    (hW : ∀ x, ‖d.ν x‖ ≤ Real.exp (T / 8)) (hW' : ∀ x, ‖ν' x‖ ≤ Real.exp (T / 8))
    (hcard : (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T))
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe (analyticQ
      (fieldPencil (H + Δ) E d.β (fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x)))⁻¹ d.β)
        ((1 + q) / 2))
    (hT : 300 + 100 * (3 / (1 - q)) ≤ T)
    (hsep : ∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ Un →
      Real.exp (8 * T) ≤ torusDist x u)
    (x : Site l) (hx : ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 4) :
    ‖ν' x - d.ν x‖ ≤ Real.exp (-(Real.exp T / 6)) := by
  obtain ⟨u₀, hu₀, hxu₀⟩ := hx
  have hB0 : 0 ≤ 3 / (1 - q) := div_nonneg (by norm_num) (by linarith)
  have hT14 : 14 ≤ T := by linarith
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hHr.2 x)
  obtain ⟨hβ0, hβ1, hy₀0, hg, hσK, hct⟩ := locality_scale hT14 hm1 hmT hβ hK0 hK hy₀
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
    fun t ht a b => locality_ct hH hΔ hβ0 hy₀0 (hyt t ht) hσ0 hσK hct hHr hΔr a b
  have hWd : ∀ z, ‖ν' z - d.ν z‖ ≤ 2 * Real.exp (T / 8) := fun z =>
    (norm_sub_le _ _).trans (by linarith [hW z, hW' z])
  obtain ⟨Q, hid, hQn, hQe⟩ := locality_riemann (E := E) hHΔ hβ0 hy₀0 hy hy'
    hroot'.2.1 hWd (by positivity : (0 : ℝ) ≤ (1 + q) / 2)
    (by linarith : (0 : ℝ) < (1 - q) / 8) hseg _ hCTt
  have hC := locality_num_C hg0 (by linarith) hβ1 hg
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
  have hf := locality_source d Un hg0 hσ0 hΔr hΔd hroot hPb
    (fun a b => rootCorrect_entry hPbi (by positivity) a b)
    (fun a b => rootCorrect_entry hPi (by positivity) a b)
    (fun a b => locality_ct hH hΔ hβ0 hy₀0 hy hσ0 hσK hct hHr hΔr a b) hsep x u₀ hu₀ hxu₀
  have hbound := locality_neumann_entry Q _ _ hid (by positivity) hQn
    (Real.one_le_exp (by linarith)) hσ0 hQent x hf (by positivity) hWd
    ⌈2 * Real.exp T * (8 / (3 * (1 - q)))⌉₊
  have hσD : Real.exp (-(2 * T)) * Real.exp (8 * T) / 4 = Real.exp T ^ 6 / 4 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    ring_nf
  have hε := locality_num_eps hg0 (by linarith) (Nat.cast_nonneg _) hK0 hg hcard hK
  have hε₁ : Real.exp (-(Real.exp (-(2 * T)) * Real.exp (8 * T) / 4)) *
      (2 / (d.β * y₀) + 2 / (d.β * y₀) * (1 / (d.β * y₀)) *
        ((Fintype.card (Site l) : ℝ) * (2 * K))) ≤
      Real.exp (5 * Real.exp T) * Real.exp (-(Real.exp T ^ 6 / 4)) := by
    rw [hσD, mul_comm]
    exact mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le
  exact hbound.trans (locality_num_clause1 hq hq1 hT (Nat.cast_nonneg _) hcard (by positivity)
    hε₁)

/-- Combes–Thomas for `G = (H − E − β[ν])⁻¹` alone. -/
private theorem locality_ct0 {H : Matrix (Site l) (Site l) ℂ} {E β y₀ K σ : ℝ}
    {w : Site l → ℂ} (hH : RealSym H) (hβ : 0 < β) (hy₀ : 0 < y₀)
    (hw : ∀ x, y₀ ≤ (w x).im) (hσ : 0 ≤ σ) (hσK : σ * K ≤ 1)
    (hct : 8 * σ * K ^ 2 ≤ β * y₀) (hHr : HopRange H K) (a b : Site l) :
    ‖(fieldPencil H E β w)⁻¹ a b‖ ≤ 2 / (β * y₀) * Real.exp (-(σ * torusDist a b)) := by
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hHr.2 a)
  have h0 : RealSym (0 : Matrix (Site l) (Site l) ℂ) :=
    ⟨Matrix.isHermitian_zero, fun x z => by simp⟩
  have h0r : HopRange (0 : Matrix (Site l) (Site l) ℂ) K :=
    ⟨fun x z _ => rfl, fun x => by simpa using hK0⟩
  have h := locality_ct (E := E) hH h0 hβ hy₀ hw hσ hσK hct hHr h0r a b
  rwa [add_zero] at h

/-- The second clause of §10.2.5, (10.20): `‖(G^# − G)1_{U_{1/8}}‖ ≤ e^{−e^T/10}`. -/
private theorem locality_clause2 {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (ν' : Site l → ℂ) (Un : Finset (Site l)) {T K y₀ : ℝ}
    (hH : RealSym H) (hΔ : RealSym Δ) (hHr : HopRange H K) (hΔr : HopRange Δ K)
    (hΔd : ∀ x, ‖Δ x x‖ ≤ K)
    (hroot : IsPositiveRoot H E d.β d.ν) (hroot' : IsPositiveRoot (H + Δ) E d.β ν')
    (hm1 : 1 ≤ d.m) (hmT : d.m ≤ Real.exp (T / 8)) (hβ : d.β = Real.exp (-T) / d.m)
    (hK : K ≤ Real.exp (T / 8))
    (hy₀ : Real.exp (-(T / 8)) ≤ y₀) (hy : ∀ x, y₀ ≤ (d.ν x).im) (hy' : ∀ x, y₀ ≤ (ν' x).im)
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
  have hT14 : 14 ≤ T := by linarith
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hΔd (Classical.arbitrary _))
  obtain ⟨hβ0, hβ1, hy₀0, hg, hσK, hct⟩ := locality_scale hT14 hm1 hmT hβ hK0 hK hy₀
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
    refine locality_op_diag _ fun a => ?_
    split_ifs with ha
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
      exact mul_le_mul_of_nonneg_left (h1 a (Finset.mem_filter.1 ha).2) hβ0.le
    · simp only [norm_zero]
      positivity
  have hA := locality_op_mul (by positivity) zero_le_one
    (locality_op_mul (by positivity) (by positivity)
      (locality_op_mul (by positivity) (by positivity) hP'i hD₁n) hPi) (locality_op_proj U)
  -- part B
  have hCT0 : ∀ a b, ‖P⁻¹ a b‖ ≤ 2 / g * Real.exp (-(σ * torusDist a b)) := fun a b =>
    locality_ct0 hH hβ0 hy₀0 hy hσ0 hσK hct hHr a b
  have hfarB : ∀ c b, b ∈ U → D₂ c b ≠ 0 → True := fun _ _ _ _ => trivial
  have hent : ∀ a b, ‖(D₂ * P⁻¹ * projOn U) a b‖ ≤
      (d.β * (2 * Real.exp (T / 8)) + 2 * K) * (2 / g * Real.exp (-(σ * D / 8))) := by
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
      have hrow : ∑ c, ‖D₂ a c‖ ≤ d.β * (2 * Real.exp (T / 8)) + 2 * K := by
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
          _ ≤ _ := add_le_add hdiag (transferSquares_row Δ hΔr hΔd a)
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
      have : 0 ≤ d.β * (2 * Real.exp (T / 8)) + 2 * K := by positivity
      positivity
  clear hfarB
  have hB := locality_op_mul (by positivity) (by positivity) hP'i
    (rootCorrect_op_crude (by positivity) hent)
  rw [hdec]
  have hsum := rootFixed_op_add (by positivity) (by positivity) hA hB
  refine rootFixed_op_mono (by positivity) ?_ hsum
  have hσD : σ * D / 8 = Real.exp T ^ 6 / 8 := by
    rw [hσdef, hDdef, ← Real.exp_add, ← Real.exp_natCast_mul]
    ring_nf
  rw [hσD]
  exact locality_num_clause2 hT hβ0.le hβ1 hg0 hg (Nat.cast_nonneg _) hcard hK0 hK

/-- `|√a − √b| ≤ √|a − b|` for `a, b ≥ 0`. -/
private theorem locality_sqrt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  refine Real.abs_le_sqrt ?_
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  have e : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by nlinarith
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  have h3 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.sqrt a - Real.sqrt b) ^ 2 = |Real.sqrt a - Real.sqrt b| *
        |Real.sqrt a - Real.sqrt b| := by rw [sq]; exact (abs_mul_abs_self _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- The read-out of (10.22) in counting coordinates: `(RXv)_a/c_a^{1/4} = (β𝔪)^{1/4}(Xv)_a`
in the form `√β/h^{1/4}`, for `β, 𝔪 > 0` and `y_a > 0`. -/
private theorem locality_readout (e : RespData l) (hβ : 0 < e.β) (hm : 0 < e.m)
    (X : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) (a : Site l) (hy : 0 < e.y a) :
    ((Rmat e * X) *ᵥ v) a / ((e.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt e.β / e.h ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (X *ᵥ v) a := by
  have hh : 0 < e.h := div_pos hβ hm
  rw [← mulVec_mulVec, Rmat, mulVec_diagonal]
  have hy2 : (e.y a ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (e.y a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have hmass : e.mass a ^ (1 / 4 : ℝ) = e.h ^ (1 / 4 : ℝ) * Real.sqrt (e.y a) := by
    rw [RespData.mass, Real.mul_rpow hh.le (by positivity), hy2]
  have hs : Real.sqrt (e.β * e.y a) = Real.sqrt e.β * Real.sqrt (e.y a) :=
    Real.sqrt_mul hβ.le _
  have hsy : 0 < Real.sqrt (e.y a) := Real.sqrt_pos.2 hy
  have hh4 : 0 < e.h ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hh _
  rw [hmass, hs]
  have hne1 : ((Real.sqrt (e.y a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsy.ne'
  have hne2 : ((e.h ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh4.ne'
  push_cast
  field_simp

/-- The third clause of §10.2.5, (10.22): on inputs supported in `U_{1/8}`,
`|‖X^#v‖² − ‖Xv‖²| ≤ e^{−e^T/20}‖v‖²` and
`‖c^{#,−1/4}X^#v − c^{−1/4}Xv‖₄⁴ ≤ e^{−4e^T/20}‖v‖⁴`. -/
private theorem locality_clause3 {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (ν' : Site l → ℂ) (Un : Finset (Site l)) {T K y₀ : ℝ}
    (hH : RealSym H) (hΔ : RealSym Δ) (hHr : HopRange H K) (hΔd : ∀ x, ‖Δ x x‖ ≤ K)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hm1 : 1 ≤ d.m) (hmT : d.m ≤ Real.exp (T / 8)) (hβ : d.β = Real.exp (-T) / d.m)
    (hK : K ≤ Real.exp (T / 8))
    (hy₀ : Real.exp (-(T / 8)) ≤ y₀) (hy : ∀ x, y₀ ≤ (d.ν x).im) (hy' : ∀ x, y₀ ≤ (ν' x).im)
    (hW : ∀ x, ‖d.ν x‖ ≤ Real.exp (T / 8)) (hW' : ∀ x, ‖ν' x‖ ≤ Real.exp (T / 8))
    (hcard : (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T)) (hT : 300 ≤ T)
    (h1 : ∀ x, (∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 4) →
      ‖ν' x - d.ν x‖ ≤ Real.exp (-(Real.exp T / 6)))
    (h2 : OpNormLe (((fieldPencil (H + Δ) E d.β ν')⁻¹ - (fieldPencil H E d.β d.ν)⁻¹) *
      projOn (Finset.univ.filter fun x => ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 8))
      (Real.exp (-(Real.exp T / 10))))
    (v : Site l → ℂ)
    (hv : ∀ a, (∀ u ∈ Un, Real.exp (8 * T) / 8 < (torusDist a u : ℝ)) → v a = 0) :
    |l2sq ((Rmat (restored H Δ E d ν') * (restored H Δ E d ν').G) *ᵥ v) -
        l2sq ((Rmat d * d.G) *ᵥ v)| ≤ Real.exp (-(1 / 20 * Real.exp T)) * l2sq v ∧
      (∑ a, ‖((Rmat (restored H Δ E d ν') * (restored H Δ E d ν').G) *ᵥ v) a /
            (((restored H Δ E d ν').mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
          ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤
        (Real.exp (-(1 / 20 * Real.exp T))) ^ 4 * l2sq v ^ 2 := by
  classical
  have hT14 : 14 ≤ T := by linarith
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hΔd (Classical.arbitrary _))
  obtain ⟨hβ0, hβ1, hy₀0, hg, hσK, hct⟩ := locality_scale hT14 hm1 hmT hβ hK0 hK hy₀
  have hg0 : 0 < d.β * y₀ := mul_pos hβ0 hy₀0
  have hσ0 : 0 ≤ Real.exp (-(2 * T)) := (Real.exp_pos _).le
  have hHΔ : RealSym (H + Δ) := transferSquares_rs_add hH hΔ
  have hm0 : 0 < d.m := by linarith
  have hβle1 : d.β ≤ 1 := hβ1.trans (Real.exp_le_one_iff.2 (by linarith))
  set D := Real.exp (8 * T) with hDdef
  set σ := Real.exp (-(2 * T)) with hσdef
  set g := d.β * y₀ with hgdef
  set U := Finset.univ.filter fun x => ∃ u ∈ Un, (torusDist x u : ℝ) ≤ D / 8 with hU
  set V := Finset.univ.filter fun x => ∃ u ∈ Un, (torusDist x u : ℝ) ≤ D / 4 with hV
  set ds := restored H Δ E d ν' with hds
  set G' := (fieldPencil (H + Δ) E d.β ν')⁻¹ with hG'
  set G := (fieldPencil H E d.β d.ν)⁻¹ with hGdef
  have hdsG : ds.G = G' := rfl
  have hdsβ : ds.β = d.β := rfl
  have hdsy : ∀ a, ds.y a = (ν' a).im := fun a => rfl
  obtain ⟨-, hPi⟩ := pencil_inv_le (E := E) hH hβ0 hy₀0 hy
  obtain ⟨-, hP'i⟩ := pencil_inv_le (E := E) hHΔ hβ0 hy₀0 hy'
  -- `v` is supported in `U`
  have hPv : projOn U *ᵥ v = v := by
    funext a
    rw [transferSquares_proj_apply]
    split_ifs with ha
    · rfl
    · refine (hv a fun u hu => ?_).symm
      by_contra hcon
      push Not at hcon
      exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hu, hcon⟩)
  set w := (G' - G) *ᵥ v with hw
  have hw2 : l2sq w ≤ Real.exp (-(Real.exp T / 10)) ^ 2 * l2sq v := by
    have := h2 v
    rw [← mulVec_mulVec, hPv] at this
    exact this
  have hwn : Real.sqrt (l2sq w) ≤ Real.exp (-(Real.exp T / 10)) * Real.sqrt (l2sq v) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hw2
  refine ⟨?_, ?_⟩
  · -- the quadratic form
    set r : Site l → ℂ := fun a =>
      ((Real.sqrt (d.β * (ν' a).im) - Real.sqrt (d.β * d.y a) : ℝ) : ℂ) with hr
    have hRs : OpNormLe (Rmat ds) 1 := by
      refine locality_op_diag _ fun a => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      rw [hdsβ, hdsy]
      have h1' : (ν' a).im ≤ Real.exp (T / 8) :=
        (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hW' a))
      calc d.β * (ν' a).im ≤ Real.exp (-T) * Real.exp (T / 8) :=
            mul_le_mul hβ1 h1' (hy₀0.le.trans (hy' a)) (Real.exp_pos _).le
        _ = Real.exp (-(7 * T / 8)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hRd : OpNormLe (Rmat d) 1 := by
      refine locality_op_diag _ fun a => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      have h1' : d.y a ≤ Real.exp (T / 8) :=
        (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hW a))
      calc d.β * d.y a ≤ Real.exp (-T) * Real.exp (T / 8) :=
            mul_le_mul hβ1 h1' (hy₀0.le.trans (hy a)) (Real.exp_pos _).le
        _ = Real.exp (-(7 * T / 8)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hrV : ∀ a ∈ V, ‖r a‖ ≤ Real.exp (-(Real.exp T / 12)) := by
      intro a ha
      rw [hr, Complex.norm_real, Real.norm_eq_abs]
      refine (locality_sqrt_sub (mul_nonneg hβ0.le (hy₀0.le.trans (hy' a)))
        (mul_nonneg hβ0.le (hy₀0.le.trans (hy a)))).trans ?_
      have hd := h1 a (Finset.mem_filter.1 ha).2
      have him : |(ν' a).im - d.y a| ≤ Real.exp (-(Real.exp T / 6)) := by
        have := Complex.abs_im_le_norm (ν' a - d.ν a)
        rw [Complex.sub_im] at this
        exact this.trans hd
      rw [← mul_sub, abs_mul, abs_of_pos hβ0]
      calc Real.sqrt (d.β * |(ν' a).im - d.y a|) ≤
            Real.sqrt (1 * Real.exp (-(Real.exp T / 6))) :=
            Real.sqrt_le_sqrt (mul_le_mul hβle1 him (abs_nonneg _) zero_le_one)
        _ = Real.exp (-(Real.exp T / 12)) := by
            rw [one_mul, ← Real.exp_half]; ring_nf
    have hr2 : ∀ a, ‖r a‖ ≤ 2 := by
      intro a
      rw [hr, Complex.norm_real, Real.norm_eq_abs]
      have e1 : Real.sqrt (d.β * (ν' a).im) ≤ 1 := by
        have := rootCorrect_entry hRs zero_le_one a a
        rw [Rmat, diagonal_apply_eq, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
        exact this
      have e2 : Real.sqrt (d.β * d.y a) ≤ 1 := by
        have := rootCorrect_entry hRd zero_le_one a a
        rw [Rmat, diagonal_apply_eq, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
        exact this
      rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg (d.β * (ν' a).im),
        Real.sqrt_nonneg (d.β * d.y a)]
    set rV : Site l → ℂ := fun a => if a ∈ V then r a else 0 with hrVdef
    set rW : Site l → ℂ := fun a => if a ∈ V then 0 else r a with hrWdef
    -- the difference of the read-outs
    have hsplit : (Rmat ds * ds.G) *ᵥ v - (Rmat d * d.G) *ᵥ v =
        Rmat ds *ᵥ w + (diagonal rV * G) *ᵥ v + (diagonal rW * G * projOn U) *ᵥ v := by
      rw [← mulVec_mulVec v (diagonal rW * G) (projOn U), hPv, hdsG, hG]
      funext a
      simp only [hw, Pi.add_apply, Pi.sub_apply, ← mulVec_mulVec, Rmat, mulVec_diagonal,
        sub_mulVec, hrVdef, hrWdef, hr, hdsβ, hdsy]
      split_ifs <;> push_cast <;> ring
    have hCT0 : ∀ a b, ‖G a b‖ ≤ 2 / g * Real.exp (-(σ * torusDist a b)) := fun a b =>
      locality_ct0 hH hβ0 hy₀0 hy hσ0 hσK hct hHr a b
    have hT3 : ∀ a b, ‖(diagonal rW * G * projOn U) a b‖ ≤
        2 * (2 / g * Real.exp (-(σ * D / 8))) := by
      intro a b
      rw [projOn, mul_diagonal, diagonal_mul]
      by_cases hb : b ∈ U
      · simp only [hb, ↓reduceIte, mul_one, hrWdef]
        split_ifs with ha
        · simp only [zero_mul, norm_zero]; positivity
        · obtain ⟨u₁, hu₁, hbu₁⟩ := (Finset.mem_filter.1 hb).2
          have hnot : ¬ (torusDist a u₁ : ℝ) ≤ D / 4 := fun h =>
            ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, u₁, hu₁, h⟩)
          push Not at hnot
          have htri := transferSquares_torusDist_triangle a b u₁
          have htri' : (torusDist a u₁ : ℝ) ≤ torusDist a b + torusDist b u₁ := by
            exact_mod_cast htri
          have hab : D / 8 ≤ (torusDist a b : ℝ) := by linarith
          rw [norm_mul]
          refine mul_le_mul (hr2 a) ((hCT0 a b).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith)) (by positivity))) (norm_nonneg _) (by norm_num)
      · simp only [hb, ↓reduceIte, mul_zero, norm_zero]; positivity
    have hT3n := rootCorrect_op_crude (by positivity) hT3
    have hrVn : OpNormLe (diagonal rV) (Real.exp (-(Real.exp T / 12))) := by
      refine locality_op_diag _ fun a => ?_
      simp only [hrVdef]
      split_ifs with ha
      · exact hrV a ha
      · simp only [norm_zero]; positivity
    have hT2n := locality_op_mul (by positivity) (by positivity) hrVn hPi
    set κ : ℝ := Real.exp (-(Real.exp T / 10)) + Real.exp (-(Real.exp T / 12)) * (1 / g) +
      (Fintype.card (Site l) : ℝ) * (2 * (2 / g * Real.exp (-(σ * D / 8)))) with hκ
    have hdiff : Real.sqrt (l2sq ((Rmat ds * ds.G) *ᵥ v - (Rmat d * d.G) *ᵥ v)) ≤
        κ * Real.sqrt (l2sq v) := by
      rw [hsplit]
      refine (transferSquares_nrm_add _ _).trans ?_
      refine (add_le_add (transferSquares_nrm_add _ _) le_rfl).trans ?_
      have t1 : Real.sqrt (l2sq (Rmat ds *ᵥ w)) ≤
          Real.exp (-(Real.exp T / 10)) * Real.sqrt (l2sq v) := by
        refine (transferSquares_op_nrm hRs zero_le_one w).trans ?_
        linarith
      have t2 := transferSquares_op_nrm hT2n (by positivity) v
      have t3 := transferSquares_op_nrm hT3n (by positivity) v
      rw [hκ]
      nlinarith [Real.sqrt_nonneg (l2sq v)]
    have hx' : Real.sqrt (l2sq ((Rmat ds * ds.G) *ᵥ v)) ≤ 1 / g * Real.sqrt (l2sq v) := by
      have := transferSquares_op_nrm (locality_op_mul zero_le_one (by positivity) hRs hP'i)
        (by positivity) v
      rw [one_mul] at this
      rwa [hdsG]
    have hx : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ v)) ≤ 1 / g * Real.sqrt (l2sq v) := by
      have := transferSquares_op_nrm (locality_op_mul zero_le_one (by positivity) hRd hPi)
        (by positivity) v
      rw [one_mul] at this
      rwa [hG]
    -- `|‖x'‖² − ‖x‖²| ≤ ‖x' − x‖(‖x'‖ + ‖x‖)`
    set a1 := Real.sqrt (l2sq ((Rmat ds * ds.G) *ᵥ v))
    set a2 := Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ v))
    set a3 := Real.sqrt (l2sq ((Rmat ds * ds.G) *ᵥ v - (Rmat d * d.G) *ᵥ v))
    have hrev : |a1 - a2| ≤ a3 := by
      rw [abs_le]
      constructor
      · have := transferSquares_nrm_add ((Rmat d * d.G) *ᵥ v - (Rmat ds * ds.G) *ᵥ v)
          ((Rmat ds * ds.G) *ᵥ v)
        rw [sub_add_cancel] at this
        have e : l2sq ((Rmat d * d.G) *ᵥ v - (Rmat ds * ds.G) *ᵥ v) =
            l2sq ((Rmat ds * ds.G) *ᵥ v - (Rmat d * d.G) *ᵥ v) := by
          rw [← neg_sub, l2sq, l2sq]
          simp only [Pi.neg_apply, norm_neg]
        rw [e] at this
        linarith
      · have := transferSquares_nrm_add ((Rmat ds * ds.G) *ᵥ v - (Rmat d * d.G) *ᵥ v)
          ((Rmat d * d.G) *ᵥ v)
        rw [sub_add_cancel] at this
        linarith
    have hsq1 : a1 ^ 2 = l2sq ((Rmat ds * ds.G) *ᵥ v) :=
      Real.sq_sqrt (transferSquares_l2_nonneg _)
    have hsq2 : a2 ^ 2 = l2sq ((Rmat d * d.G) *ᵥ v) :=
      Real.sq_sqrt (transferSquares_l2_nonneg _)
    have hv2 : Real.sqrt (l2sq v) ^ 2 = l2sq v := Real.sq_sqrt (transferSquares_l2_nonneg _)
    have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
    have ha2 : 0 ≤ a2 := Real.sqrt_nonneg _
    have hκ0 : 0 ≤ κ := by positivity
    rw [← hsq1, ← hsq2, show a1 ^ 2 - a2 ^ 2 = (a1 - a2) * (a1 + a2) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ a1 + a2)]
    have hfin := locality_num_clause3 hT hg0 hg hcard
    have hσD : σ * D / 8 = Real.exp T ^ 6 / 8 := by
      rw [hσdef, hDdef, ← Real.exp_add, ← Real.exp_natCast_mul]
      ring_nf
    rw [← hσD] at hfin
    calc |a1 - a2| * (a1 + a2) ≤ (κ * Real.sqrt (l2sq v)) * (2 / g * Real.sqrt (l2sq v)) := by
          refine mul_le_mul (hrev.trans hdiff) ?_ (by positivity) (by positivity)
          have : 2 / g * Real.sqrt (l2sq v) = 1 / g * Real.sqrt (l2sq v) +
            1 / g * Real.sqrt (l2sq v) := by ring
          linarith
      _ = κ * (2 / g) * Real.sqrt (l2sq v) ^ 2 := by ring
      _ ≤ Real.exp (-(1 / 20 * Real.exp T)) * l2sq v := by
          rw [hv2]
          exact mul_le_mul_of_nonneg_right hfin (transferSquares_l2_nonneg _)
  · -- the `ℓ⁴` part
    set k : ℝ := Real.sqrt d.β / d.h ^ (1 / 4 : ℝ) with hk
    have hh : 0 < d.h := div_pos hβ0 hm0
    have hk0 : 0 ≤ k := by positivity
    have hk4 : k ^ 4 ≤ 1 := by
      have e1 : Real.sqrt d.β ^ 4 = d.β ^ 2 := by
        rw [show Real.sqrt d.β ^ 4 = (Real.sqrt d.β ^ 2) ^ 2 by ring, Real.sq_sqrt hβ0.le]
      have e2 : (d.h ^ (1 / 4 : ℝ)) ^ 4 = d.h := locality_root4_pow hh.le
      rw [hk, div_pow, e1, e2, div_le_one hh, RespData.h, le_div_iff₀ hm0]
      have hX : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hbm : d.β * d.m = Real.exp (-T) := by rw [hβ]; field_simp
      calc d.β ^ 2 * d.m = d.β * (d.β * d.m) := by ring
        _ = d.β * Real.exp (-T) := by rw [hbm]
        _ ≤ d.β * 1 := mul_le_mul_of_nonneg_left hX hβ0.le
        _ = d.β := mul_one _
    have hterm : ∀ a, ((Rmat ds * ds.G) *ᵥ v) a / ((ds.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
        ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) = (k : ℂ) * w a := by
      intro a
      have hya : 0 < d.y a := lt_of_lt_of_le hy₀0 (hy a)
      have hya' : 0 < ds.y a := lt_of_lt_of_le hy₀0 (hy' a)
      rw [locality_readout ds hβ0 hm0 ds.G v a hya', locality_readout d hβ0 hm0 d.G v a hya]
      have hdsh : ds.h = d.h := rfl
      rw [hdsh, hdsβ, ← mul_sub, hw, sub_mulVec, hdsG, hG]
      rfl
    calc ∑ a, ‖((Rmat ds * ds.G) *ᵥ v) a / ((ds.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
          ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4
        = ∑ a, k ^ 4 * (‖w a‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hterm a, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0]
          ring
      _ ≤ ∑ a, (‖w a‖ ^ 2) ^ 2 := Finset.sum_le_sum fun a _ =>
          mul_le_of_le_one_left (by positivity) hk4
      _ ≤ (∑ a, ‖w a‖ ^ 2) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => sq_nonneg _
      _ = l2sq w ^ 2 := rfl
      _ ≤ (Real.exp (-(Real.exp T / 10)) ^ 2 * l2sq v) ^ 2 :=
          pow_le_pow_left₀ (transferSquares_l2_nonneg _) hw2 2
      _ = (Real.exp (-(Real.exp T / 10))) ^ 4 * l2sq v ^ 2 := by ring
      _ ≤ (Real.exp (-(1 / 20 * Real.exp T))) ^ 4 * l2sq v ^ 2 := by
          gcongr
          linarith [Real.exp_pos T]

end Clauses

section Main

variable {l : ℕ} [NeZero l]

/-- `y ≥ e^{−c}` from `1/y ≤ e^c` and `y > 0`. -/
private theorem locality_y_low {y c : ℝ} (hy : 0 < y) (h : 1 / y ≤ Real.exp c) :
    Real.exp (-c) ≤ y := by
  rw [Real.exp_neg]
  rw [one_div] at h
  exact inv_le_of_inv_le₀ hy h

/-- The scales of §10.2.5 from `T ≥ C_log log(e𝔪)` and `𝔪 ≥ 1`: `𝔪 ≤ e^{T/8}`,
`𝔪^{C_pol} ≤ e^{T/8}` and `T ≥ B`, once `C_log ≥ max(8C_pol + 8, B)`. -/
private theorem locality_params {m T Clog Cpol B : ℝ} (hm1 : 1 ≤ m) (hCpol : 0 < Cpol)
    (hClog : max (8 * Cpol + 8) B ≤ Clog) (hT : Clog * Real.log (Real.exp 1 * m) ≤ T) :
    m ≤ Real.exp (T / 8) ∧ m ^ Cpol ≤ Real.exp (T / 8) ∧ B ≤ T := by
  have hm0 : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hL : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
  rw [hL] at hT
  have h1 := le_trans (le_max_left _ _) hClog
  have h2 := le_trans (le_max_right _ _) hClog
  have hC0 : 0 ≤ Clog := by linarith
  have hT1 : (8 * Cpol + 8) * (1 + Real.log m) ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right h1 (by linarith)) hT
  have hTB : B ≤ T := by
    have : Clog ≤ Clog * (1 + Real.log m) := le_mul_of_one_le_right hC0 (by linarith)
    linarith
  have hCL : 0 ≤ Cpol * (1 + Real.log m) := by positivity
  have hlog8 : Real.log m ≤ T / 8 := by nlinarith
  refine ⟨?_, ?_, hTB⟩
  · calc m = Real.exp (Real.log m) := (Real.exp_log hm0).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog8
  · rw [Real.rpow_def_of_pos hm0]
    refine Real.exp_le_exp.2 ?_
    have : Real.log m * Cpol ≤ (1 + Real.log m) * Cpol :=
      mul_le_mul_of_nonneg_right (by linarith) hCpol.le
    nlinarith

/-- `|Λ| = l² ≤ e^{e^T}` from `p = 1 + log l² ≤ c_vol𝔪 ≤ 𝔪 ≤ e^{T/8}`. -/
private theorem locality_card {T cvol m : ℝ} (hcvol : cvol ≤ 1) (hm : 0 ≤ m)
    (hp : pVol l ≤ cvol * m) (hmT : m ≤ Real.exp (T / 8)) :
    (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T) := by
  have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp only [Site, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  have h1 : Real.log ((l : ℝ) ^ 2) ≤ Real.exp T := by
    have h2 : cvol * m ≤ m := mul_le_of_le_one_left hm hcvol
    have h3 : Real.exp (T / 8) ≤ Real.exp T + 1 := by
      have : Real.exp (T / 8) ≤ Real.exp T ∨ Real.exp T < Real.exp (T / 8) := le_or_gt _ _
      rcases this with h | h
      · linarith
      · have hT : T < 0 := by
          by_contra hcon
          push Not at hcon
          have := Real.exp_le_exp.2 (show T / 8 ≤ T by linarith)
          linarith
        have := Real.exp_le_one_iff.2 (show T / 8 ≤ 0 by linarith)
        linarith [Real.exp_pos T]
    unfold pVol at hp
    linarith
  rw [hc]
  calc (l : ℝ) ^ 2 = Real.exp (Real.log ((l : ℝ) ^ 2)) := (Real.exp_log hl).symm
    _ ≤ _ := Real.exp_le_exp.2 h1

end Main

/-- (10.20), the locality of §10.2.5 and (10.22): with the
unreturned supports `Un` at distance `≥ e^{8T}` from the restored support and `U_v` the
`ve^{8T}` neighbourhood of `Un`, `sup_{U_{1/4}}|ν^# − ν| ≤ e^{−e^T/6}`,
`‖(G^# − G)1_{U_{1/8}}‖ ≤ e^{−e^T/10}`, and on every input supported in `U_{1/8}`:
`‖Y^# − Y‖ + ‖c^{#,−1/4}X^# − c^{−1/4}X‖_{ℓ²→ℓ⁴} ≤ e^{−δe^T}`, on a grid whose arcs are labelled
in cyclic order. -/
theorem transfer_locality (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn An b τ α Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < An → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ δ s Clog m₀ : ℝ, 0 < δ ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ) (Un : Finset (Site l))
      (ν' : Site l → ℂ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      (∀ x z u, (Δall x z ≠ 0 ∨ Δall z x ≠ 0) → u ∈ Un → Real.exp (8 * T) ≤ torusDist x u) →
      IsPositiveRoot (H + Δall) E d.β ν' →
      (∀ x, (∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 4) →
        ‖ν' x - d.ν x‖ ≤ Real.exp (-(Real.exp T / 6))) ∧
      OpNormLe (((restored H Δall E d ν').G - d.G) *
          projOn (Finset.univ.filter fun x => ∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 8))
        (Real.exp (-(Real.exp T / 10))) ∧
      ∀ v : Site l → ℂ, (∀ a, (∀ u ∈ Un, Real.exp (8 * T) / 8 < (torusDist a u : ℝ)) → v a = 0) →
        |l2sq ((Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v) -
            l2sq ((Rmat d * d.G) *ᵥ v)| ≤ Real.exp (-(δ * Real.exp T)) * l2sq v ∧
        (∑ a, ‖((Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v) a /
              (((restored H Δall E d ν').mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
            ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤
          (Real.exp (-(δ * Real.exp T))) ^ 4 * l2sq v ^ 2 := by
  intro k S hk hSm hS1 q Hn An b τ α Cpol cvol hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol
    hcvol hcvol1
  obtain ⟨C, s, Clog₀, m₁, -, hs, hRC⟩ := root_correct κm κp clo chi hκ hc k S hk hSm hS1 1 q
    Hn An b τ α Cpol cvol one_pos hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  refine ⟨1 / 20, s, max Clog₀ (max (8 * Cpol + 8) (300 + 100 * (3 / (1 - q)))), max m₁ 1,
    by norm_num, hs, ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ Un ν' hm₀ hClog hTp hpv hTH hcx hcy hκ01 hκs hsep hroot'
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hL0 : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp 1])
  have hall := (hRC l H Δall E d cg Δc Sc T κ (le_trans (le_max_left _ _) hm₀)
    (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0) hClog) hTp hpv hTH hcx hcy
    hκ01 hκs).2 ν' hroot'
  obtain ⟨-, hseg0, -, -, -, -, -, -, hcap', -⟩ := hall
  obtain ⟨hH, hroot, hG, hm0, hβ, -, -, hPR, hΔ, hHr, hΔr, hpatch, hloc, -⟩ := hTH
  obtain ⟨hmT, hK, hT⟩ := locality_params hm1 hCpol (le_max_right _ _) hClog
  have hT0 : 0 ≤ T := by
    have : 0 ≤ 3 / (1 - q) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hτb).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  have hα8 : α * T ≤ T / 8 := by nlinarith
  have hτ8 : 7 * τ * T ≤ T / 8 := by nlinarith
  have hβ0 : 0 < d.β := by rw [hβ]; exact div_pos (Real.exp_pos _) hm0
  set y₀ := Real.exp (-(T / 8)) with hy₀def
  have hy₀0 : 0 < y₀ := Real.exp_pos _
  have hcap : ∀ x, ‖d.ν x‖ + 1 / (d.ν x).im ≤ Real.exp (α * T) := fun x => by
    have : ‖d.ν x‖ + 1 / (d.ν x).im + ‖d.G x x‖ ≤ Real.exp (α * T) := hPR.2.1 x x x
    have h0 := norm_nonneg (d.G x x)
    exact le_trans (by linarith) this
  have hy : ∀ x, y₀ ≤ (d.ν x).im := fun x => by
    have hpos := hroot.2.2 x
    have h1 : 1 / (d.ν x).im ≤ Real.exp (α * T) := by linarith [hcap x, norm_nonneg (d.ν x)]
    exact le_trans (Real.exp_le_exp.2 (by linarith)) (locality_y_low hpos h1)
  have hy' : ∀ x, y₀ ≤ (ν' x).im := fun x => by
    have hpos := hroot'.2.2 x
    have h1 : 1 / (ν' x).im ≤ Real.exp (7 * τ * T) := by
      have : ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * T) := hcap' x
      linarith [norm_nonneg (ν' x)]
    exact le_trans (Real.exp_le_exp.2 (by linarith)) (locality_y_low hpos h1)
  have hW : ∀ x, ‖d.ν x‖ ≤ Real.exp (T / 8) := fun x => by
    have : 0 ≤ 1 / (d.ν x).im := (one_div_pos.2 (hroot.2.2 x)).le
    exact le_trans (by linarith [hcap x]) (Real.exp_le_exp.2 hα8)
  have hW' : ∀ x, ‖ν' x‖ ≤ Real.exp (T / 8) := fun x => by
    have : 0 ≤ 1 / (ν' x).im := (one_div_pos.2 (hroot'.2.2 x)).le
    have h : ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * T) := hcap' x
    exact le_trans (by linarith) (Real.exp_le_exp.2 hτ8)
  have hcard := locality_card hcvol1 hm0.le hpv hmT
  have hΔd : ∀ x, ‖Δall x x‖ ≤ d.m ^ Cpol := by
    intro x
    have hx : x ∈ Probe.cellSet cg (cg.cell x) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hxx : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    rw [hloc (cg.cell x) x x ⟨x, hx, by rw [hxx, Nat.cast_zero]; positivity⟩]
    obtain ⟨t, ht0, hop, hle⟩ := (hpatch (cg.cell x)).1.2.2
    have := rootCorrect_entry hop ht0 x x
    have hc : (0 : ℝ) ≤ ((Sc (cg.cell x)).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔ
  have hPb : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    (pencil_inv_le (E := E) hHΔ hβ0 hy₀0 hy).1
  have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
    exact_mod_cast rootCorrect_sqrt_hs d hm0 hβ0
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe (analyticQ
      (fieldPencil (H + Δall) E d.β (fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x)))⁻¹ d.β)
        ((1 + q) / 2) := by
    intro t ht
    have e : gField d (gB d Δall)
        (fun x => (t : ℂ) * ((Real.sqrt d.h : ℂ) * (ν' x - d.ν x))) =
        (fieldPencil (H + Δall) E d.β (fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x)))⁻¹ := by
      rw [gField, rootCorrect_gB_eq hroot.1 hG, nonsing_inv_nonsing_inv _ hPb,
        rootCorrect_pencil_shift]
      congr 2
      ext a c
      simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← hk']; ring
      · simp
    rw [← e]
    exact hseg0 t ht
  have c1 : ∀ x, (∃ u ∈ Un, (torusDist x u : ℝ) ≤ Real.exp (8 * T) / 4) →
      ‖ν' x - d.ν x‖ ≤ Real.exp (-(Real.exp T / 6)) := fun x hx =>
    locality_clause1 d ν' Un hH hΔ hHr hΔr hΔd hroot hroot' hm1 hmT hβ hK le_rfl hy hy' hW hW'
      hcard hq hq1 hseg hT hsep x hx
  have hT300 : 300 ≤ T := by
    have : 0 ≤ 3 / (1 - q) := div_nonneg (by norm_num) (by linarith)
    linarith
  have c2 := locality_clause2 d ν' Un hH hΔ hHr hΔr hΔd hroot hroot' hm1 hmT hβ hK le_rfl hy hy'
    hW hW' hcard hT300 hsep c1
  refine ⟨c1, ?_, fun v hv => locality_clause3 d ν' Un hH hΔ hHr hΔd hG hm1 hmT hβ
    hK le_rfl hy hy' hW hW' hcard hT300 c1 c2 v hv⟩
  rw [hG]
  exact c2

/-- (10.23) ⟹ (10.24) across a return, given the (10.22)
 closeness on the list: for fixed `H ≥ 1`, `ε, δ > 0`, eventually in `T`. -/
theorem keptSpace_jump (H ε δ : ℝ) (hH : 1 ≤ H) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (l : ℕ) [NeZero l] (d ds : RespData l) {md : ℕ}
      (Pm : Matrix (Site l) (Fin md) ℝ),
      (∀ a, 0 < d.mass a) → (∀ a, 0 < ds.mass a) →
      (∀ θ, |Rq ds (colVec Pm θ) - Rq d (colVec Pm θ)| ≤
        Real.exp (-(δ * Real.exp T)) * l2sq (colVec Pm θ)) →
      (∀ θ, |Fq ds (colVec Pm θ) ^ (1 / 4 : ℝ) - Fq d (colVec Pm θ) ^ (1 / 4 : ℝ)| ≤
        Real.exp (-(δ * Real.exp T)) * Real.sqrt (l2sq (colVec Pm θ))) →
      KeptBound d Pm (Real.exp (-(ε * T / 2))) (2 * H / 5) →
      KeptBound ds Pm (Real.exp (-(ε * T))) (H / 2) := by
  refine ⟨max 1 (max (1 / ε) (2 * (ε + 5) / δ)),
    fun T hT l _ d ds md Pm hd hds hR hF hK θ => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTε : 1 / ε ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTδ : 2 * (ε + 5) / δ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  set v := colVec Pm θ with hv
  set L := l2sq v with hLdef
  set η := Real.exp (-(δ * Real.exp T)) with hηdef
  set E := Real.exp (ε * T) with hEdef
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hη : 0 ≤ η := (Real.exp_pos _).le
  have hεT : 1 ≤ ε * T := by
    have := (div_le_iff₀ hε).1 hTε
    linarith [mul_comm T ε]
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hρ : η * E ≤ 1 / 100 := by
    have hX : T ^ 2 / 2 ≤ Real.exp T := by
      have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ T)
      linarith
    have hδT : 2 * (ε + 5) ≤ δ * T := by
      have := (div_le_iff₀ hδ).1 hTδ
      linarith [mul_comm T δ]
    have h1 : ε * T + 5 ≤ δ * Real.exp T := by nlinarith
    rw [hηdef, hEdef, ← Real.exp_add]
    calc Real.exp (-(δ * Real.exp T) + ε * T) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 100 := by
          rw [Real.exp_neg]
          exact inv_le_of_inv_le₀ (by norm_num) (by simpa using locality_exp_five)
  have hEinv : Real.exp (-(ε * T)) * E = 1 := by
    rw [hEdef, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hEi0 : 0 < Real.exp (-(ε * T)) := Real.exp_pos _
  have hηE : η ≤ Real.exp (-(ε * T)) / 100 := by
    have : η * E * Real.exp (-(ε * T)) ≤ 1 / 100 * Real.exp (-(ε * T)) :=
      mul_le_mul_of_nonneg_right hρ hEi0.le
    calc η = η * (Real.exp (-(ε * T)) * E) := by rw [hEinv, mul_one]
      _ = η * E * Real.exp (-(ε * T)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hhalf : 3 / 2 * Real.exp (-(ε * T)) ≤ Real.exp (-(ε * T / 2)) := by
    have h1 : Real.exp (-(ε * T / 2)) = Real.exp (ε * T / 2) * Real.exp (-(ε * T)) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 := Real.add_one_le_exp (ε * T / 2)
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) hEi0.le
  obtain ⟨hKlo, hKF⟩ := hK θ
  have hR' := abs_le.1 (hR θ)
  have hF' := abs_le.1 (hF θ)
  have hR0 : 0 ≤ Rq d v := le_trans (mul_nonneg (Real.exp_pos _).le hL) hKlo
  have hlow : Real.exp (-(ε * T)) * L ≤ Rq ds v := by
    have h1 : 3 / 2 * Real.exp (-(ε * T)) * L ≤ Rq d v :=
      le_trans (mul_le_mul_of_nonneg_right hhalf hL) hKlo
    have h2 : η * L ≤ Real.exp (-(ε * T)) / 100 * L := mul_le_mul_of_nonneg_right hηE hL
    nlinarith
  refine ⟨hlow, ?_⟩
  have hRs : 0 ≤ Rq ds v := le_trans (mul_nonneg hEi0.le hL) hlow
  have hRlo : L ≤ E * Rq ds v := by
    have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ E)
    calc L = E * Real.exp (-(ε * T)) * L := by rw [mul_comm E, hEinv, one_mul]
      _ = E * (Real.exp (-(ε * T)) * L) := by ring
      _ ≤ _ := this
  exact locality_kept_step H L (Rq d v) (Rq ds v) (Fq d v) (Fq ds v) η E hH hL
    (locality_Fq_nonneg d hd v) (locality_Fq_nonneg ds hds v) hE1 hη hρ hRlo hRs hR0
    (by linarith) hKF (by linarith)

end Anderson2D.Return
