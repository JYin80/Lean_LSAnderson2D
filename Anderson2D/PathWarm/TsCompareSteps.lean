module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps
public import Anderson2D.Evol.HighRatioSteps
public import Anderson2D.Evol.Fourth
public import Anderson2D.Grid.Chaos
public import Anderson2D.Grid.Dilation
public import Anderson2D.Grid.Scalar

/-!
# The stopped comparison of the trials

The trials of §19.2 for Proposition 15 [ts:clean] at every size on the transition window: the
stop of a trial is not reached, outside a small probability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- `‖M‖ ≤ t` in the square-root form. -/
private theorem tcs_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

/-- The square-root form gives `‖M‖ ≤ t`. -/
private theorem tcs_op_of_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (_ht : 0 ≤ t)
    (h : ∀ x : Site l → ℂ,
      Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :
    OpNormLe M t := by
  intro x
  have h0 : 0 ≤ ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
  rwa [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1] at h2

open scoped Matrix.Norms.L2Operator in
/-- Operator bounds multiply. -/
private theorem tcs_op_mul {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) :=
  (lateSmoothSteps_opNormLe_iff (mul_nonneg hs ht)).2 ((norm_mul_le A B).trans
    (mul_le_mul (lateSmoothSteps_norm_le hs hA) (lateSmoothSteps_norm_le ht hB)
      (norm_nonneg _) hs))

private theorem tcs_op_zero : OpNormLe (0 : Matrix (Site l) (Site l) ℂ) 0 := by
  intro x
  simp

open scoped Matrix.Norms.L2Operator in
private theorem tcs_op_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (s + t) :=
  (lateSmoothSteps_opNormLe_iff (add_nonneg hs ht)).2 ((norm_add_le A B).trans
    (add_le_add (lateSmoothSteps_norm_le hs hA) (lateSmoothSteps_norm_le ht hB)))

private theorem tcs_op_smul {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (c : ℂ)
    (hA : OpNormLe A t) : OpNormLe (c • A) (‖c‖ * t) := by
  intro x
  rw [smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  calc ‖c‖ ^ 2 * ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ‖c‖ ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hA x) (sq_nonneg _)
    _ = _ := by ring

private theorem tcs_op_neg {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hA : OpNormLe A t) :
    OpNormLe (-A) t := by
  intro x
  simpa [neg_mulVec] using hA x

private theorem tcs_op_sub {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A - B) (s + t) := by
  rw [sub_eq_add_neg]
  exact tcs_op_add hs ht hA (tcs_op_neg hB)

open scoped Matrix.Norms.L2Operator in
private theorem tcs_op_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (hA : ∀ i ∈ s, OpNormLe (A i) (t i)) :
    OpNormLe (∑ i ∈ s, A i) (∑ i ∈ s, t i) :=
  (lateSmoothSteps_opNormLe_iff (Finset.sum_nonneg ht)).2 ((norm_sum_le s A).trans
    (Finset.sum_le_sum fun i hi => lateSmoothSteps_norm_le (ht i hi) (hA i hi)))

/-- Entrywise bounds give a Hilbert operator bound with the factor `|Site l| = l²`. -/
private theorem tcs_op_entry {M : Matrix (Site l) (Site l) ℂ} {η : ℝ}
    (h : ∀ a b, ‖M a b‖ ≤ η) : OpNormLe M ((l : ℝ) ^ 2 * η) := by
  intro x
  have hcard : ∑ _b : Site l, (1 : ℝ) = (l : ℝ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, tsEvent_card]
  have hrow : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ((l : ℝ) ^ 2 * η ^ 2) * ∑ b, ‖x b‖ ^ 2 := by
    intro a
    have h1 : ‖(M *ᵥ x) a‖ ≤ ∑ b, ‖M a b‖ * ‖x b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => ‖M a b‖) (fun b => ‖x b‖)
    have h3 : ∑ b, ‖M a b‖ ^ 2 ≤ (l : ℝ) ^ 2 * η ^ 2 := by
      calc ∑ b, ‖M a b‖ ^ 2 ≤ ∑ _b : Site l, η ^ 2 :=
            Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h a b) 2
        _ = (∑ _b : Site l, (1 : ℝ)) * η ^ 2 := by rw [Finset.sum_mul, one_mul]
        _ = _ := by rw [hcard]
    calc ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ b, ‖M a b‖ * ‖x b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (Real.sqrt (∑ b, ‖M a b‖ ^ 2) * Real.sqrt (∑ b, ‖x b‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 2
      _ = (∑ b, ‖M a b‖ ^ 2) * ∑ b, ‖x b‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ _a : Site l, ((l : ℝ) ^ 2 * η ^ 2) * ∑ b, ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = (∑ _a : Site l, (1 : ℝ)) * (((l : ℝ) ^ 2 * η ^ 2) * ∑ b, ‖x b‖ ^ 2) := by
        rw [Finset.sum_mul, one_mul]
    _ = _ := by rw [hcard]; ring

/-- The entries of `M` are at most a Hilbert operator bound. -/
private theorem tcs_entry_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site l) : ‖M a b‖ ≤ t :=
  (lateSmoothSteps_entry_le M a b).trans (lateSmoothSteps_norm_le ht h)

/-- Cauchy–Schwarz for the counting pairing. -/
private theorem tcs_dot_cs (x y : Site l → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  calc ‖star x ⬝ᵥ y‖ ≤ ∑ a, ‖x a‖ * ‖y a‖ := by
        simp only [dotProduct, Pi.star_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A form bounded by an operator bound. -/
private theorem tcs_form_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) : ‖star x ⬝ᵥ (M *ᵥ x)‖ ≤ t * ∑ a, ‖x a‖ ^ 2 := by
  have h0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) := tcs_dot_cs _ _
    _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * (t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (tcs_op_sqrt ht h x) (Real.sqrt_nonneg _)
    _ = t * (Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖x a‖ ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt h0]

private theorem tcs_star_dot_self (v : Site l → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- A bracket bound from an operator bound of `v ∑_y B_y*B_y`, `v ≥ 0`. -/
private theorem tcs_bracket {ι : Type*} [Fintype ι] (B : ι → Matrix (Site l) (Site l) ℂ) {v t : ℝ}
    (ht : 0 ≤ t) (h : OpNormLe ((v : ℂ) • ∑ y, (B y)ᴴ * B y) t)
    (w : Site l → ℂ) : v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  have e : star w ⬝ᵥ (((v : ℂ) • ∑ y, (B y)ᴴ * B y) *ᵥ w) =
      ((v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum]
    have : ∀ y, star w ⬝ᵥ (((B y)ᴴ * B y) *ᵥ w) = ((∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) :=
      fun y => by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, tcs_star_dot_self]
    simp only [this, smul_eq_mul]
    push_cast
    ring
  have h2 := tcs_form_op ht h w
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

omit [NeZero l] in
/-- Discrete Duhamel for a matrix sequence with `D₀ = 0`. -/
private theorem tcs_duhamelM (Δ : ℕ → ℝ) (D : ℕ → Matrix (Site l) (Site l) ℂ) (hD0 : D 0 = 0)
    (m : ℕ) :
    D m = ∑ k ∈ Finset.range m, ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) •
      (D (k + 1) - ((1 - Δ k : ℝ) : ℂ) • D k) := by
  ext a b
  have h := (grid_duhamel).1 ℂ Δ (fun k => D k a b)
    (fun k => D (k + 1) a b - ((1 - Δ k : ℝ) : ℂ) * D k a b)
    (fun k => by rw [Complex.real_smul]; ring) m
  rw [hD0] at h
  simp only [Matrix.zero_apply, smul_zero, zero_add] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]

/-- The damping weights `π_k = ∏_{k<i<m}(1 − Δ_i)` lie in `[0, 1]` and increase in `k`. -/
private theorem tcs_pi_facts {Δ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ 1) (m : ℕ) :
    (∀ k, 0 ≤ ∏ i ∈ Finset.Ioo k m, (1 - Δ i)) ∧ (∀ k, ∏ i ∈ Finset.Ioo k m, (1 - Δ i) ≤ 1) ∧
      Monotone fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i) := by
  have hf0 : ∀ i, 0 ≤ 1 - Δ i := fun i => by linarith [h1 i]
  have hf1 : ∀ i, 1 - Δ i ≤ 1 := fun i => by linarith [h0 i]
  refine ⟨fun k => Finset.prod_nonneg fun i _ => hf0 i,
    fun k => Finset.prod_le_one₀ (fun i _ => hf0 i) fun i _ => hf1 i, ?_⟩
  intro k k' hkk'
  have hsub : Finset.Ioo k' m ⊆ Finset.Ioo k m := Finset.Ioo_subset_Ioo_left hkk'
  change ∏ i ∈ Finset.Ioo k m, (1 - Δ i) ≤ ∏ i ∈ Finset.Ioo k' m, (1 - Δ i)
  rw [← Finset.prod_sdiff hsub]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => hf0 i)
    (Finset.prod_le_one₀ (fun i _ => hf0 i) fun i _ => hf1 i)

/-- `∑_{k<m} π_kΔ_k = 1 − ∏_{k<m}(1 − Δ_k) ≤ 1`. -/
private theorem tcs_sum_pi {Δ : ℕ → ℝ} (h1 : ∀ k, Δ k ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, (∏ i ∈ Finset.Ioo k m, (1 - Δ i)) * Δ k ≤ 1 := by
  have h := (grid_duhamel).1 ℝ Δ (fun k => 1 - ∏ i ∈ Finset.range k, (1 - Δ i)) Δ
    (fun k => by rw [Finset.prod_range_succ]; simp only [smul_eq_mul]; ring) m
  simp only [Finset.range_zero, Finset.prod_empty, sub_self, smul_eq_mul, mul_zero,
    zero_add] at h
  have hp : 0 ≤ ∏ i ∈ Finset.range m, (1 - Δ i) :=
    Finset.prod_nonneg fun i _ => by linarith [h1 i]
  linarith

private theorem tcs_Ioo_last (m : ℕ) (hm : 0 < m) : Finset.Ioo (m - 1) m = ∅ := by
  ext i
  simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and, not_lt]
  omega

/-- Abel summation of a damped matrix primitive in operator norm. -/
private theorem tcs_abel_op {Δ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ 1)
    (N : ℕ → Matrix (Site l) (Site l) ℂ) (hN0 : N 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ)
    (hN : ∀ k ≤ m, OpNormLe (N k) lam) :
    OpNormLe (∑ k ∈ Finset.range m, ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) •
      (N (k + 1) - N k)) (2 * lam) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using tsEvent_op_mono le_rfl (by linarith) tcs_op_zero (l := l)
  obtain ⟨hπ0, -, hπm⟩ := tcs_pi_facts h0 h1 m
  refine tcs_op_of_sqrt (by linarith) fun x => ?_
  let N' : ℕ → EuclideanSpace ℂ (Site l) := fun k => WithLp.toLp 2 (N k *ᵥ x)
  have hN'0 : N' 0 = 0 := by simp [N', hN0]
  have hN'C : ∀ k ≤ m, ‖N' k‖ ≤ lam * Real.sqrt (∑ a, ‖x a‖ ^ 2) := fun k hk => by
    simpa [N', EuclideanSpace.norm_eq] using tcs_op_sqrt hlam (hN k hk) x
  have hab := (grid_duhamel).2 (EuclideanSpace ℂ (Site l))
    (fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i)) N' m _ hm hN'0 hπ0 hπm hN'C
  simp only [tcs_Ioo_last m hm, Finset.prod_empty, mul_one] at hab
  have e : ∑ k ∈ Finset.range m, (∏ i ∈ Finset.Ioo k m, (1 - Δ i)) • (N' (k + 1) - N' k) =
      WithLp.toLp 2 ((∑ k ∈ Finset.range m, ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) •
        (N (k + 1) - N k)) *ᵥ x) := by
    rw [sum_mulVec, WithLp.toLp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [N', smul_mulVec, sub_mulVec, WithLp.toLp_smul, WithLp.toLp_sub, Complex.coe_smul]
  rw [e] at hab
  simpa [EuclideanSpace.norm_eq, mul_assoc] using hab

/-- The Gronwall profile `Ψ_m = (8/7)a∏_{i<m}(1 + (8/7)b_i)` solves
`(7/8)Ψ_m = a + ∑_{k<m} b_kΨ_k`. -/
private theorem tcs_gron_id (a : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    7 / 8 * (8 / 7 * a * ∏ i ∈ Finset.range m, (1 + 8 / 7 * b i)) =
      a + ∑ k ∈ Finset.range m, b k * (8 / 7 * a * ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i)) := by
  induction m with
  | zero => simp only [Finset.prod_range_zero, Finset.sum_range_zero, mul_one, add_zero]; ring
  | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ← add_assoc, ← ih]; ring

private theorem tcs_gron_mono {a : ℝ} (ha : 0 ≤ a) {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) :
    Monotone fun k => 8 / 7 * a * ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hp : 0 ≤ ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) :=
    Finset.prod_nonneg fun i _ => by linarith [hb i]
  simp only [Finset.prod_range_succ]
  have := hb k
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) ha) hp]

/-- One step of the Riccati subtraction for `D = Q − Q̄` (§13.2, after (13.14)
[cl:primitive]): from the damped recursion
`D_{k+1} = (1 − Δ_k)D_k + Δ_k((D_k + Q̄_k)D_k + D_kQ̄_k) + (N_{k+1} − N_k) + R_k`, the damped
martingale and error bounds `2λ`, `ε`, `‖Q̄_k‖ ≤ q_k` and the Gronwall profile at the earlier
nodes, the profile holds at node `m`. -/
private theorem tcs_Qstep {D Qb N Er : ℕ → Matrix (Site l) (Site l) ℂ} {Δ q : ℕ → ℝ} {m : ℕ}
    {lam ε : ℝ} (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔ1 : ∀ k, Δ k ≤ 1) (hq : ∀ k, 0 ≤ q k) (hlam : 0 ≤ lam)
    (hε : 0 ≤ ε) (hD0 : D 0 = 0)
    (hrec : ∀ k < m, D (k + 1) = ((1 - Δ k : ℝ) : ℂ) • D k +
      ((Δ k : ℝ) : ℂ) • ((D k + Qb k) * D k + D k * Qb k) + (N (k + 1) - N k) + Er k)
    (hQb : ∀ k < m, OpNormLe (Qb k) (q k))
    (hN : OpNormLe (∑ k ∈ Finset.range m,
      ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) • (N (k + 1) - N k)) (2 * lam))
    (hEr : OpNormLe (∑ k ∈ Finset.range m,
      ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) • Er k) ε)
    (hIH : ∀ k < m, OpNormLe (D k)
      (8 / 7 * (2 * lam + ε) * ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * Δ i * q i))))
    (hsmall : 8 / 7 * (2 * lam + ε) * ∏ i ∈ Finset.range m, (1 + 8 / 7 * (2 * Δ i * q i)) ≤
      1 / 8) :
    OpNormLe (D m) (8 / 7 * (2 * lam + ε) * ∏ i ∈ Finset.range m, (1 + 8 / 7 * (2 * Δ i * q i))) :=
    by
  set a : ℝ := 2 * lam + ε with ha
  have ha0 : 0 ≤ a := by positivity
  set b : ℕ → ℝ := fun i => 2 * Δ i * q i with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => by have := hΔ0 i; have := hq i; simp only [hb]; positivity
  set Ψ : ℕ → ℝ := fun k => 8 / 7 * a * ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) with hΨ
  have hIH' : ∀ k < m, OpNormLe (D k) (Ψ k) := fun k hk => hIH k hk
  have hΨm : Ψ m ≤ 1 / 8 := hsmall
  have hΨmono : Monotone Ψ := tcs_gron_mono ha0 hb0
  have hΨ0 : ∀ k, 0 ≤ Ψ k := fun k => by
    have : 0 ≤ ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) :=
      Finset.prod_nonneg fun i _ => by linarith [hb0 i]
    simp only [hΨ]
    positivity
  have hid : 7 / 8 * Ψ m = a + ∑ k ∈ Finset.range m, b k * Ψ k := tcs_gron_id a b m
  set π : ℕ → ℝ := fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i) with hπ
  obtain ⟨hπ0, hπ1, -⟩ := tcs_pi_facts hΔ0 hΔ1 m
  have hpi : ∑ k ∈ Finset.range m, π k * Δ k ≤ 1 := tcs_sum_pi hΔ1 m
  set G : ℕ → Matrix (Site l) (Site l) ℂ := fun k => (D k + Qb k) * D k + D k * Qb k with hG
  have hDm : D m = ∑ k ∈ Finset.range m, ((π k : ℝ) : ℂ) •
      (D (k + 1) - ((1 - Δ k : ℝ) : ℂ) • D k) := tcs_duhamelM Δ D hD0 m
  have hF : ∀ k ∈ Finset.range m, ((π k : ℝ) : ℂ) • (D (k + 1) - ((1 - Δ k : ℝ) : ℂ) • D k) =
      ((π k * Δ k : ℝ) : ℂ) • G k + (((π k : ℝ) : ℂ) • (N (k + 1) - N k) +
        ((π k : ℝ) : ℂ) • Er k) := by
    intro k hk
    rw [hrec k (Finset.mem_range.1 hk)]
    simp only [hG, Complex.ofReal_mul, ← smul_smul, ← smul_add]
    congr 1
    abel
  rw [Finset.sum_congr rfl hF, Finset.sum_add_distrib, Finset.sum_add_distrib] at hDm
  have hc0 : ∀ k, 0 ≤ π k * Δ k * ((Ψ k + q k) * Ψ k + Ψ k * q k) := fun k => by
    have := hΨ0 k; have := hq k; have := hπ0 k; have := hΔ0 k; positivity
  have hGb : ∀ k ∈ Finset.range m, OpNormLe (((π k * Δ k : ℝ) : ℂ) • G k)
      (π k * Δ k * ((Ψ k + q k) * Ψ k + Ψ k * q k)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have h1 := tcs_op_add (hΨ0 k) (hq k) (hIH' k hk') (hQb k hk')
    have h2 := tcs_op_add (mul_nonneg (add_nonneg (hΨ0 k) (hq k)) (hΨ0 k))
      (mul_nonneg (hΨ0 k) (hq k)) (tcs_op_mul (add_nonneg (hΨ0 k) (hq k)) (hΨ0 k) h1 (hIH' k hk'))
      (tcs_op_mul (hΨ0 k) (hq k) (hIH' k hk') (hQb k hk'))
    have h3 := tcs_op_smul ((π k * Δ k : ℝ) : ℂ) h2
    have e : ‖((π k * Δ k : ℝ) : ℂ)‖ = π k * Δ k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hπ0 k) (hΔ0 k))]
    rw [e] at h3
    exact h3
  have hsum := tcs_op_sum _ _ _ (fun k _ => hc0 k) hGb
  have htot := tcs_op_add (Finset.sum_nonneg fun k _ => hc0 k)
    (by positivity : (0 : ℝ) ≤ 2 * lam + ε) hsum (tcs_op_add (by positivity) hε hN hEr)
  rw [← hDm] at htot
  refine tsEvent_op_mono (add_nonneg (Finset.sum_nonneg fun k _ => hc0 k) (by positivity)) ?_ htot
  -- the numerical closing of the Gronwall step
  have hterm : ∀ k ∈ Finset.range m, π k * Δ k * ((Ψ k + q k) * Ψ k + Ψ k * q k) ≤
      1 / 8 * Ψ m * (π k * Δ k) + b k * Ψ k := by
    intro k hk
    have hkm : Ψ k ≤ Ψ m := hΨmono (Finset.mem_range.1 hk).le
    have hπΔ : 0 ≤ π k * Δ k := mul_nonneg (hπ0 k) (hΔ0 k)
    have e1 : π k * Δ k * (Ψ k * Ψ k) ≤ π k * Δ k * (1 / 8 * Ψ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hkm.trans hΨm) hkm (hΨ0 k) (by norm_num)) hπΔ
    have e2 : π k * (Δ k * (2 * q k * Ψ k)) ≤ 1 * (Δ k * (2 * q k * Ψ k)) :=
      mul_le_mul_of_nonneg_right (hπ1 k)
        (by have := hq k; have := hΨ0 k; have := hΔ0 k; positivity)
    have e3 : b k = 2 * Δ k * q k := rfl
    rw [e3]
    nlinarith
  have hsum2 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum2
  have h18 : 1 / 8 * Ψ m * ∑ k ∈ Finset.range m, π k * Δ k ≤ 1 / 8 * Ψ m := by
    have := hΨ0 m
    nlinarith
  change (∑ i ∈ Finset.range m, π i * Δ i * ((Ψ i + q i) * Ψ i + Ψ i * q i)) + (2 * lam + ε) ≤
    Ψ m
  rw [← ha]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- An operator bound from the bound on unit vectors. -/
private theorem tcs_op_of_unit {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 → Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) ≤ t) :
    OpNormLe M t := by
  rw [lateSmoothSteps_opNormLe_iff ht, ← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm ht fun x hx => ?_
  have h1 : ∑ p, ‖x p‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  simpa [EuclideanSpace.norm_eq] using h (WithLp.ofLp x) h1

/-- The real part of a complex quadratic chaos term at a real vector. -/
private theorem tcs_re_quad (H : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).re =
      w ⬝ᵥ (H.map Complex.re *ᵥ w) - (H.map Complex.re).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_re,
    Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_mul_ofReal]

/-- The imaginary part of a complex quadratic chaos term at a real vector. -/
private theorem tcs_im_quad (H : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).im =
      w ⬝ᵥ (H.map Complex.im *ᵥ w) - (H.map Complex.im).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_im,
    Complex.im_sum, Complex.im_ofReal_mul, Finset.mul_sum, Complex.im_mul_ofReal]

private theorem tcs_exp_neg_step {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.exp (-s) ≤ 3 * (Real.exp (-s) - Real.exp (-(s + x))) := by
  have e : Real.exp (-(s + x)) = Real.exp (-s) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hes := Real.exp_pos (-s)
  have h1 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.add_one_le_exp x
    nlinarith [Real.exp_pos (-x)]
  have h3 : 0 ≤ 3 * (1 - Real.exp (-x)) - x := by nlinarith [Real.exp_pos (-x)]
  nlinarith [mul_nonneg hes.le h3]

/-- The left-point discretization of the reference flow `Ẋ = −X + X²` of (13.12): for a
matrix flow with `‖X_u‖ ≤ q` for `u ≥ 0`, the error of one step `h ≥ 0` from `s ≥ 0` is at
most `V²(1 + 2q)(q + q²)h²`, `V = l²`. -/
private theorem tcs_disc {f : ℝ → Matrix (Site l) (Site l) ℂ} {q s h : ℝ} (hq : 0 ≤ q)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hf : ∀ u, 0 ≤ u → OpNormLe (f u) q)
    (hd : ∀ u, 0 ≤ u → ∀ a b, HasDerivAt (fun r => f r a b) ((-f u + f u * f u) a b) u) :
    OpNormLe (f (s + h) - f s - ((h : ℝ) : ℂ) • (-f s + f s * f s))
      ((l : ℝ) ^ 2 * ((1 + 2 * q) * ((l : ℝ) ^ 2 * (q + q ^ 2)) * h * h)) := by
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hq2 : 0 ≤ q + q ^ 2 := by positivity
  have hder : ∀ u, 0 ≤ u → OpNormLe (-f u + f u * f u) (q + q ^ 2) := fun u hu => by
    have := tcs_op_add hq (mul_nonneg hq hq) (tcs_op_neg (hf u hu))
      (tcs_op_mul hq hq (hf u hu) (hf u hu))
    simpa [sq] using this
  -- the flow moves by at most `V(q + q²)(u − s)`
  have hmove : ∀ u ∈ Set.Icc s (s + h), OpNormLe (f u - f s) (V * ((q + q ^ 2) * (u - s))) := by
    intro u hu
    refine tcs_op_entry fun a b => ?_
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => f r a b)
      (f' := fun r => (-f r + f r * f r) a b) (C := q + q ^ 2) (a := s) (b := s + h)
      (fun x hx => (hd x (hs.trans hx.1) a b).hasDerivWithinAt)
      (fun x hx => tcs_entry_op hq2 (hder x (hs.trans hx.1)) a b) u hu
    simpa [Matrix.sub_apply] using hmvt
  have hdiff : ∀ u ∈ Set.Icc s (s + h), OpNormLe ((-f u + f u * f u) - (-f s + f s * f s))
      ((1 + 2 * q) * (V * (q + q ^ 2)) * h) := by
    intro u hu
    have hus : 0 ≤ u - s := sub_nonneg.2 hu.1
    have hush : u - s ≤ h := by linarith [hu.2]
    have hm := tsEvent_op_mono (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hush hq2) hV0) (hmove u hu)
    set t := V * ((q + q ^ 2) * h) with ht
    have ht0 : 0 ≤ t := by positivity
    have e : (-f u + f u * f u) - (-f s + f s * f s) =
        -(f u - f s) + (f u * (f u - f s) + (f u - f s) * f s) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [e]
    have h1 := tcs_op_add ht0 (add_nonneg (mul_nonneg hq ht0) (mul_nonneg ht0 hq)) (tcs_op_neg hm)
      (tcs_op_add (mul_nonneg hq ht0) (mul_nonneg ht0 hq)
        (tcs_op_mul hq ht0 (hf u (hs.trans hu.1)) hm) (tcs_op_mul ht0 hq hm (hf s hs)))
    refine tsEvent_op_mono (by positivity) (le_of_eq ?_) h1
    rw [ht]; ring
  refine tcs_op_entry fun a b => ?_
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r => f r a b - (r : ℂ) * (-f s + f s * f s) a b)
    (f' := fun r => (-f r + f r * f r) a b - (-f s + f s * f s) a b)
    (C := (1 + 2 * q) * (V * (q + q ^ 2)) * h) (a := s) (b := s + h)
    (fun x hx => by
      have h1 := (hd x (hs.trans hx.1) a b).hasDerivWithinAt (s := Set.Icc s (s + h))
      have h2 := ((hasDerivAt_id x).ofReal_comp.mul_const
        ((-f s + f s * f s) a b)).hasDerivWithinAt (s := Set.Icc s (s + h))
      convert h1.sub h2 using 1
      · rfl
      · simp)
    (fun x hx => by
      have := tcs_entry_op (by positivity) (hdiff x (Set.Ico_subset_Icc_self hx)) a b
      simpa [Matrix.sub_apply] using this)
    (s + h) ⟨by linarith, le_rfl⟩
  have e : f (s + h) a b - ((s + h : ℝ) : ℂ) * (-f s + f s * f s) a b -
      (f s a b - (s : ℂ) * (-f s + f s * f s) a b) =
      (f (s + h) - f s - ((h : ℝ) : ℂ) • (-f s + f s * f s)) a b := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add]
    ring
  rw [e] at hmvt
  refine hmvt.trans (le_of_eq ?_)
  ring

open scoped Matrix.Norms.L2Operator in
/-- The reference `Q̄` at the free root solves the flow `Ẋ = −X + X²` for `s ≥ 0`. -/
private theorem tcs_refQ_deriv {Q₀ : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q₀ 1) (u : ℝ)
    (hu : 0 ≤ u) (a b : Site l) :
    HasDerivAt (fun r => refQ Q₀ r a b) ((-refQ Q₀ u + refQ Q₀ u * refQ Q₀ u) a b) u := by
  have ht0 : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hu))
  have h := lateSmoothSteps_norm_le (mul_nonneg (norm_nonneg _) zero_le_one)
    (tcs_op_smul (((1 - Real.exp (-u) : ℝ) : ℂ)) hQ)
  rw [mul_one, Complex.norm_real, Real.norm_of_nonneg ht0] at h
  exact refQ_hasDerivAt Q₀ u ((Matrix.isUnit_iff_isUnit_det _).1
    (isUnit_one_sub_of_norm_lt_one (h.trans_lt (by linarith [Real.exp_pos (-u)])))) a b

/-- The recursion of `D = Q − Q̄` (§13.2, after (13.14) [cl:primitive]): from the step
`Q_{k+1} = Q_k + Δ_k(−Q_k + Q_k²) + (N_{k+1} − N_k) + R_k` and the step
`Q̄_{k+1} = Q̄_k + Δ_k(−Q̄_k + Q̄_k²) + R̄_k`. -/
private theorem tcs_Drec {Q Qb N Q' Qb' N' R Rb : Matrix (Site l) (Site l) ℂ}
    (Δ : ℝ) (hQ : Q' = Q + ((Δ : ℝ) : ℂ) • (-Q + Q * Q) + (N' - N) + R)
    (hQb : Qb' = Qb + ((Δ : ℝ) : ℂ) • (-Qb + Qb * Qb) + Rb) :
    Q' - Qb' = ((1 - Δ : ℝ) : ℂ) • (Q - Qb) +
      ((Δ : ℝ) : ℂ) • ((Q - Qb + Qb) * (Q - Qb) + (Q - Qb) * Qb) + (N' - N) + (R - Rb) := by
  rw [hQ, hQb]
  simp only [sub_add_cancel, Matrix.mul_sub, Matrix.sub_mul, Complex.ofReal_sub,
    Complex.ofReal_one, sub_smul, one_smul, smul_add, smul_sub, smul_neg]
  abel

omit [NeZero l] in
/-- The node times of a grid: `s_0 = 0`, nondecreasing, bounded by the last node, steps at
most the mesh, `∑_{j<k} Δs_j = s_k`, and `0 ≤ v_j ≤ γΔs_j`. -/
private theorem tcs_grid {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) :
    gridTime g 0 = 0 ∧ 0 ≤ g.mesh ∧
      (∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j) ∧
      (∀ j, gridTime g (j + 1) - gridTime g j ≤ g.mesh) ∧
      (∀ j, 0 ≤ gridTime g j ∧ gridTime g j ≤ g.time (Fin.last n)) ∧
      (∀ j k, j ≤ k → gridTime g j ≤ gridTime g k) ∧
      (∀ k, ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) = gridTime g k) ∧
      (∀ j, 0 ≤ g.stepVarN γ j ∧ g.stepVarN γ j ≤ γ * (gridTime g (j + 1) - gridTime g j)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := lateSteps_grid g
  refine ⟨h0, h1, h2, h3, h6, fun j k hjk => h5 hjk, h4, fun j => ?_⟩
  obtain ⟨hv0, hv1, -⟩ := highRatioSteps_stepVar g hγ j
  refine ⟨hv0, hv1.trans (mul_le_mul_of_nonneg_right ?_ (h2 j))⟩
  exact mul_le_of_le_one_right hγ (Real.exp_le_one_iff.2 (neg_nonpos.2 (h6 j).1))

/-! ### The one-step expansion and the failure events of a gated observable -/

section Split

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One grid step of an entry of a matrix function of the state that is `C³` on the step ball
with derivatives at most `K`: drift, first-order term and second-order chaos term, up to
`3VK(‖ΔZ‖³ + Δs^{3/2})`, `V = l²` (the grid form of the differentials of §13.2). -/
private theorem tcs_taylor (g : GridNodes n) {γ r K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hr1 : r ≤ 1)
    (hK : 0 ≤ K) {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k < n)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {a b : Site l}
    (hF : ContDiffOn ℝ 3 (fun q => F q a b)
      {q | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r})
    (hFb : ∀ q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r},
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q => F q a b) q‖ ≤ K)
    (hball : ‖gridX g γ (k + 1) ω - gridX g γ k ω‖ + (gridTime g (k + 1) - gridTime g k) < r) :
    ‖F (gridX g γ (k + 1) ω, gridTime g (k + 1)) a b - F (gridX g γ k ω, gridTime g k) a b -
        ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
          genM γ F (gridX g γ k ω, gridTime g k) a b -
        (∑ y, ((gridX g γ (k + 1) ω - gridX g γ k ω) y : ℂ) *
          comparisonStep_lin F (gridX g γ k ω, gridTime g k) y a b) -
        ((g.stepVarN γ k / 2 : ℝ) : ℂ) * ((fun y => (drawAt ω k y : ℂ)) ⬝ᵥ
          (comparisonStep_quad F (gridX g γ k ω, gridTime g k) a b *ᵥ
            fun y => (drawAt ω k y : ℂ)) -
          (comparisonStep_quad F (gridX g γ k ω, gridTime g k) a b).trace)‖ ≤
      3 * (l : ℝ) ^ 2 * K * (‖gridX g γ (k + 1) ω - gridX g γ k ω‖ ^ 3 +
        (gridTime g (k + 1) - gridTime g k) ^ (3 / 2 : ℝ)) := by
  set p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k) with hp
  set q : (Site l → ℝ) × ℝ := (gridX g γ (k + 1) ω, gridTime g (k + 1)) with hq
  set ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω with hΔZ
  set Δs := gridTime g (k + 1) - gridTime g k with hΔs
  set w : Site l → ℂ := fun y => (drawAt ω k y : ℂ) with hw
  set H := comparisonStep_quad F p a b with hH
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  obtain ⟨hWo, hWc⟩ := tsEvent_W p r
  obtain ⟨hv0, hvle, hvsub⟩ := tsEvent_stepVar g hγ0 k
  have hs0 : 0 ≤ p.2 := tsEvent_time_nonneg g k
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := tsEvent_V1
  have hΔs0 : 0 ≤ Δs := sub_nonneg.mpr (tsEvent_time_mono g (Nat.le_succ k))
  have hr0 : 0 < r := lt_of_le_of_lt (add_nonneg (norm_nonneg _) hΔs0) hball
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqW : q ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |q.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact hball
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    have := norm_nonneg ΔZ
    change Δs ≤ 1
    linarith
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤ remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := q) (γ := γ)
    (K := K) (v := g.stepVarN γ k) hWo hWc hF hpW hqW
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hγ0 hΔs0 hΔs1 hv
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
    rw [iteratedFDeriv_two_apply, tsEvent_bilin, hZ]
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
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have hcard := tsEvent_card (l := l)
  have hβ1 : remVar γ p.2 ≤ 1 := by
    simp only [remVar]
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-p.2)]
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0 (Real.exp_pos _).le
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) := by positivity
  have hKK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ 3 * (l : ℝ) ^ 2 * K := by
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ hK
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
    _ ≤ _ := mul_le_mul_of_nonneg_right hKK hR

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The box indicator of the maximal inequality is one at every step inside the step ball, for
the box size `∑_i r/√v_i`. -/
private theorem tcs_box (g : GridNodes n) {γ r : ℝ} {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hj : j < n) (h1 : ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < r) :
    boxInd (∑ i ∈ Finset.range n, r * (Real.sqrt (g.stepVarN γ i))⁻¹) (drawAt ω j) *
      Real.sqrt (g.stepVarN γ j) = Real.sqrt (g.stepVarN γ j) := by
  by_cases hv : Real.sqrt (g.stepVarN γ j) = 0
  · rw [hv, mul_zero]
  have hv0 : 0 < Real.sqrt (g.stepVarN γ j) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
  have hb : boxInd (∑ i ∈ Finset.range n, r * (Real.sqrt (g.stepVarN γ i))⁻¹) (drawAt ω j) =
      1 := by
    simp only [boxInd]
    rw [ite_eq_left]
    intro y
    have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.mpr (tsEvent_time_mono g (Nat.le_succ j))
    have hZ := gridX_succ_sub g γ j hj ω
    have hy : |Real.sqrt (g.stepVarN γ j) * drawAt ω j y| < r := by
      have := norm_le_pi_norm (gridX g γ (j + 1) ω - gridX g γ j ω) y
      rw [hZ, Real.norm_eq_abs] at this
      rw [hZ] at h1
      linarith
    rw [abs_mul, abs_of_pos hv0] at hy
    have hy' : |drawAt ω j y| ≤ r * (Real.sqrt (g.stepVarN γ j))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hv0]
      linarith
    refine hy'.trans ?_
    have hr : 0 ≤ r := (mul_nonneg hv0.le (abs_nonneg _)).trans hy.le
    exact Finset.single_le_sum (f := fun i => r * (Real.sqrt (g.stepVarN γ i))⁻¹)
      (fun i _ => mul_nonneg hr (inv_nonneg.2 (Real.sqrt_nonneg _))) (Finset.mem_range.2 hj)
  rw [hb, one_mul]

/-- The failure budget of one observable: the step ball, two second-order chaos families and the
cubic sum have total probability at most `300C₁⁴V^{−(D+1)}` for the mesh `V^{−(8A+2D+40)}`. -/
private theorem tcs_budget {V γ mesh C₁ A DS S2 S32 : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hm0 : 0 ≤ mesh)
    (hmesh : mesh ≤ V ^ (-(8 * A + 2 * DS + 40))) (hC₁ : 1 ≤ C₁) (hA : 0 ≤ A) (hDS : 0 ≤ DS)
    (hV1 : 1 ≤ V) (hS2 : S2 ≤ γ ^ 2 * mesh) (hS32 : S32 ≤ γ ^ (3 / 2 : ℝ) * Real.sqrt mesh)
    (hS320 : 0 ≤ S32) :
    256 * V * S2 / (1 / C₁ * V ^ (-A)) ^ 4 +
      2 * (V ^ 2 * (12 * V ^ 4 * (C₁ * V ^ A) ^ 2 * S2 / (V ^ (-4 : ℝ)) ^ 2)) +
      2 * Real.sqrt (2 / Real.pi) * V * S32 / (V ^ (-A - 5) / (6 * C₁)) ≤
      300 * C₁ ^ 4 * V ^ (-(DS + 1)) := by
  have hV0 : 0 < V := by linarith
  set Ag := 8 * A + 2 * DS + 40 with hAg
  set W : ℝ := V ^ (-(DS + 1)) with hW
  have hrp : ∀ a b : ℝ, V ^ a * V ^ b = V ^ (a + b) := fun a b => (Real.rpow_add hV0 a b).symm
  have hle : ∀ a : ℝ, a ≤ -(DS + 1) → V ^ a ≤ W := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hV1 ha
  have hnat : ∀ k : ℕ, V ^ k = V ^ (k : ℝ) := fun k => (Real.rpow_natCast V k).symm
  have hpos : ∀ a : ℝ, 0 < V ^ a := fun a => Real.rpow_pos_of_pos hV0 a
  have hC0 : 0 < C₁ := by linarith
  have hsq : Real.sqrt mesh ≤ V ^ (-Ag / 2) := by
    rw [show -Ag / 2 = (-Ag) * (1 / 2) by ring, Real.rpow_mul hV0.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hmesh
  have hS2' : S2 ≤ V ^ (-Ag) := hS2.trans ((mul_le_of_le_one_left hm0
    (pow_le_one₀ hγ.le hγ1)).trans hmesh)
  have hT1 : 256 * V * S2 / (1 / C₁ * V ^ (-A)) ^ 4 ≤ 256 * C₁ ^ 4 * W := by
    have e : (1 / C₁ * V ^ (-A)) ^ 4 = V ^ (-A * 4) / C₁ ^ 4 := by
      rw [Real.rpow_mul hV0.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e, div_div_eq_mul_div]
    have hk : V * V ^ (-Ag) / V ^ (-A * 4) ≤ W := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le, show V * V ^ (-Ag) = V ^ (1 : ℝ) * V ^ (-Ag) by
        rw [Real.rpow_one], hrp, hrp]
      exact hle _ (by rw [hAg]; linarith)
    calc 256 * V * S2 * C₁ ^ 4 / V ^ (-A * 4)
        ≤ 256 * V * V ^ (-Ag) * C₁ ^ 4 / V ^ (-A * 4) := by gcongr
      _ = 256 * C₁ ^ 4 * (V * V ^ (-Ag) / V ^ (-A * 4)) := by ring
      _ ≤ 256 * C₁ ^ 4 * W := by gcongr
  have hT2 : 2 * (V ^ 2 * (12 * V ^ 4 * (C₁ * V ^ A) ^ 2 * S2 / (V ^ (-4 : ℝ)) ^ 2)) ≤
      24 * C₁ ^ 2 * W := by
    have e : V ^ 2 * (12 * V ^ 4 * (C₁ * V ^ A) ^ 2 * S2 / (V ^ (-4 : ℝ)) ^ 2) =
        12 * C₁ ^ 2 * (V ^ (14 : ℝ) * V ^ (2 * A) * S2) := by
      have e1 : (V ^ (-4 : ℝ)) ^ 2 = (V ^ (8 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le, ← Real.rpow_neg hV0.le]; norm_num
      have e2 : (V ^ A) ^ 2 = V ^ (2 * A) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]; ring_nf
      have e3 : V ^ (14 : ℝ) = V ^ 2 * V ^ 4 * V ^ (8 : ℝ) := by
        rw [hnat 2, hnat 4, hrp, hrp]; norm_num
      rw [e1, mul_pow, e2, e3]
      field_simp
    rw [e]
    have hk : V ^ (14 : ℝ) * V ^ (2 * A) * S2 ≤ W := by
      calc V ^ (14 : ℝ) * V ^ (2 * A) * S2 ≤ V ^ (14 : ℝ) * V ^ (2 * A) * V ^ (-Ag) := by gcongr
        _ ≤ W := by rw [hrp, hrp]; exact hle _ (by rw [hAg]; linarith)
    have := mul_le_mul_of_nonneg_left hk (show 0 ≤ 24 * C₁ ^ 2 by positivity)
    linarith
  have hT3 : 2 * Real.sqrt (2 / Real.pi) * V * S32 / (V ^ (-A - 5) / (6 * C₁)) ≤ 12 * C₁ * W := by
    have hpi : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hγ32 : γ ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by norm_num)
    have hS32' : S32 ≤ V ^ (-Ag / 2) := hS32.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _)
      hγ32).trans hsq)
    have hk : V * V ^ (-Ag / 2) / V ^ (-A - 5) ≤ W := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le, show V * V ^ (-Ag / 2) =
        V ^ (1 : ℝ) * V ^ (-Ag / 2) by rw [Real.rpow_one], hrp, hrp]
      exact hle _ (by rw [hAg]; linarith)
    calc 2 * Real.sqrt (2 / Real.pi) * V * S32 / (V ^ (-A - 5) / (6 * C₁))
        ≤ 2 * 1 * V * V ^ (-Ag / 2) / (V ^ (-A - 5) / (6 * C₁)) := by gcongr
      _ = 12 * C₁ * (V * V ^ (-Ag / 2) / V ^ (-A - 5)) := by field_simp; norm_num
      _ ≤ 12 * C₁ * W := by gcongr
  have hW0 : 0 < W := hpos _
  have h2 : C₁ ^ 2 ≤ C₁ ^ 4 := pow_le_pow_right₀ hC₁ (by norm_num)
  have h1 : C₁ ≤ C₁ ^ 4 := le_self_pow₀ hC₁ (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 hW0.le
  have h4 := mul_le_mul_of_nonneg_right h1 hW0.le
  have h5 : 0 ≤ C₁ ^ 4 * W := by positivity
  linarith

/-- The stopped-run expansion of a matrix observable of a grid run (§13.2, the grid form of
(13.14) [cl:primitive]). Along the run the observable at node `j` is a function `F_j` of the
state, `C³` on the step ball of radius `V^{−A}/C₁` with derivatives at most `C₁V^A` at the
nodes of a predictable gate `G_j`, with predictable coefficients and with brackets at most
`b_j`, `∑_jb_j ≤ σ²`, on the gate. Outside an event of probability at most
`300C₁⁴V^{−(D+1)} + 2Ve^{−λ²/(2σ²)}` every step lies in the step ball, and at every gated node
the increment of the observable is `Δs_j` times its generator plus the increment of a primitive
`N`, `‖N_k‖ ≤ λ + V^{−3}`, up to remainders whose sum is at most `V^{−3}`. -/
theorem tsCompareSteps_split (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ C₁ A DS σ lam : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hC₁ : 1 ≤ C₁)
    (hA : 0 ≤ A) (hDS : 0 ≤ DS) (hV : 6 * C₁ ≤ (l : ℝ) ^ 2)
    (hmesh : g.MeshCond ((l : ℝ) ^ 2) (8 * A + 2 * DS + 40))
    (hT : g.time (Fin.last n) ≤ (l : ℝ) ^ 2) (hσ : 0 < σ) (hlam : 0 ≤ lam)
    (G : ℕ → Set (GridSpace (Site l) n Ωs))
    (F : ℕ → GridSpace (Site l) n Ωs → (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (hF : ∀ j, ∀ ω ∈ G j, ∀ a b, ContDiffOn ℝ 3 (fun q => F j ω q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)} ∧
      ∀ q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| <
          1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)},
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q => F j ω q a b) q‖ ≤
          C₁ * ((l : ℝ) ^ 2) ^ A)
    (hlin : ∀ j y, Measurable[gridPast j] ((G j).indicator fun ω =>
      comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y))
    (hquad : ∀ j a b, Measurable[gridPast j] ((G j).indicator fun ω =>
      comparisonStep_quad (F j ω) (gridX g γ j ω, gridTime g j) a b))
    (br : ℕ → ℝ) (hbr0 : ∀ j, 0 ≤ br j) (hbrs : ∑ j ∈ Finset.range n, br j ≤ σ ^ 2)
    (hbr : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y,
        (comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y)ᴴ *
          comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y) (br j) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y,
        comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y *
          (comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y)ᴴ) (br j)) :
    ∃ Bad : Set (GridSpace (Site l) n Ωs),
      (gridMeasure P).real Bad ≤ 300 * C₁ ^ 4 * ((l : ℝ) ^ 2) ^ (-(DS + 1)) +
        2 * (l : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) ∧
      ∀ ω ∉ Bad, (∀ j < n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ +
          (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)) ∧
        ∃ (N : ℕ → Matrix (Site l) (Site l) ℂ) (R : ℕ → ℝ), N 0 = 0 ∧
          (∀ k ≤ n, OpNormLe (N k) (lam + ((l : ℝ) ^ 2) ^ (-3 : ℝ))) ∧ (∀ j, 0 ≤ R j) ∧
          ∑ j ∈ Finset.range n, R j ≤ ((l : ℝ) ^ 2) ^ (-3 : ℝ) ∧
          ∀ j < n, ω ∈ G j →
            OpNormLe (F j ω (gridX g γ (j + 1) ω, gridTime g (j + 1)) -
              F j ω (gridX g γ j ω, gridTime g j) -
              ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
                genM γ (F j ω) (gridX g γ j ω, gridTime g j) - (N (j + 1) - N j)) (R j) := by
  classical
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) = V := tsEvent_card
  set r₁ : ℝ := 1 / C₁ * V ^ (-A) with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁1 : r₁ ≤ 1 := by
    have h1 : 1 / C₁ ≤ 1 := by rw [div_le_one hC0]; exact hC₁
    have h2 : V ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  set K : ℝ := C₁ * V ^ A with hK
  have hK0 : 0 ≤ K := by positivity
  set tc : ℝ := V ^ (-A - 5) / (6 * C₁) with htc
  have htc0 : 0 < tc := by positivity
  set x₀ : ℝ := ∑ i ∈ Finset.range n, r₁ * (Real.sqrt (g.stepVarN γ i))⁻¹ with hx₀
  -- the gated coefficients
  set B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun j y =>
    (G j).indicator fun ω => comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y with hB
  set Hq : ℕ → Site l → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ :=
    fun j a b => (G j).indicator fun ω =>
      comparisonStep_quad (F j ω) (gridX g γ j ω, gridTime g j) a b with hHq
  have hBin : ∀ j y, ∀ ω ∈ G j, B j y ω =
      comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y :=
    fun j y ω hω => Set.indicator_of_mem hω _
  have hHin : ∀ j a b, ∀ ω ∈ G j, Hq j a b ω =
      comparisonStep_quad (F j ω) (gridX g γ j ω, gridTime g j) a b :=
    fun j a b ω hω => Set.indicator_of_mem hω _
  obtain ⟨-, hmesh0, hΔ0, hΔmesh, hsb, -, hssum, hv⟩ := tcs_grid g hγ.le
  obtain ⟨hS2, hS32⟩ := stepVar_sum_pow_le g hγ
  have hS20 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS320 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN γ j ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hv j).1 _
  have hmesh' : g.mesh ≤ V ^ (-(8 * A + 2 * DS + 40)) := hmesh
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  -- the failure events
  set Eball : Set (GridSpace (Site l) n Ωs) := {ω | ∃ k : Fin n,
    r₁ ≤ ‖gridX g γ ((k : ℕ) + 1) ω - gridX g γ k ω‖ + (g.time k.succ - g.time k.castSucc)}
    with hEball
  set Ech : (ℂ → ℝ) → Set (GridSpace (Site l) n Ωs) := fun pt => ⋃ a : Site l, ⋃ b : Site l,
    {ω | ∃ k ≤ n, V ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
      (drawAt ω j ⬝ᵥ ((Hq j a b ω).map pt *ᵥ drawAt ω j) - Matrix.trace ((Hq j a b ω).map pt))|}
    with hEch
  set Ecube : Set (GridSpace (Site l) n Ωs) := {ω | tc ≤ ∑ j ∈ Finset.range n,
    ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3} with hEcube
  set Dl : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun k ω =>
    ∑ j ∈ Finset.range k, ((boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω with hDl
  set Edil : Set (GridSpace (Site l) n Ωs) := {ω | ∃ k ≤ n, ∃ w : Site l → ℂ,
    ∑ p, ‖w p‖ ^ 2 = 1 ∧ lam ≤ Real.sqrt (∑ p, ‖(Dl k ω *ᵥ w) p‖ ^ 2)} with hEdil
  have hPball : (gridMeasure P).real Eball ≤
      256 * V * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r₁ ^ 4 := by
    have hmr : g.mesh ≤ r₁ / 2 := by
      have h1 : V ^ (-(8 * A + 2 * DS + 40)) ≤ V ^ (-A) * V ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hV0]
        exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      have h2 : V ^ (-1 : ℝ) ≤ 1 / (2 * C₁) := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hV0.le (-A))
      calc g.mesh ≤ _ := hmesh'
        _ ≤ _ := h1.trans h3
        _ = r₁ / 2 := by rw [hr₁]; field_simp
    have h := grid_stepBall (ι := Site l) P g γ hr₁0 hmr
    rwa [hcard] at h
  have hPch : ∀ pt : ℂ → ℝ, Continuous pt → (∀ z, |pt z| ≤ ‖z‖) → (gridMeasure P).real (Ech pt) ≤
      V ^ 2 * (12 * V ^ 4 * K ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) /
        (V ^ (-4 : ℝ)) ^ 2) := by
    intro pt hpt hpt1
    have hp0 : pt 0 = 0 := by simpa using hpt1 0
    set B0 : ℝ := 12 * V ^ 4 * K ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) /
      (V ^ (-4 : ℝ)) ^ 2
    have hb : ∀ a b, (gridMeasure P).real {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n,
        V ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
          (drawAt ω j ⬝ᵥ ((Hq j a b ω).map pt *ᵥ drawAt ω j) -
            Matrix.trace ((Hq j a b ω).map pt))|} ≤ B0 := fun a b => by
      have h := grid_quadChaos P g (γ := γ) (h := K) (r := V ^ (-4 : ℝ))
        (Real.rpow_pos_of_pos hV0 _) (fun j ω => (Hq j a b ω).map pt)
        (fun j => (continuous_id.matrix_map hpt).measurable.comp (hquad j a b))
        (fun j ω y y' => by
          by_cases hω : ω ∈ G j
          · rw [hHin j a b ω hω, map_apply]
            refine (hpt1 _).trans ?_
            obtain ⟨hs, hc⟩ := hF j ω hω a b
            have hmem : (gridX g γ j ω, gridTime g j) ∈ {q : (Site l → ℝ) × ℝ |
                ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r₁} := by
              simpa using hr₁0
            exact (tsEvent_quad_le (tsEvent_W (gridX g γ j ω, gridTime g j) r₁).1 hs hmem
              y y').trans (hc _ hmem 2 (by simp))
          · have : Hq j a b ω = 0 := Set.indicator_of_notMem hω _
            rw [this, map_apply, Matrix.zero_apply, hp0, abs_zero]
            exact hK0)
      rw [hcard] at h
      exact h
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc _ ≤ ∑ _a : Site l, ∑ _b : Site l, B0 := Finset.sum_le_sum fun a _ =>
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ => hb a b)
      _ = V ^ 2 * B0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          ring
  have hPcube : (gridMeasure P).real Ecube ≤ 2 * Real.sqrt (2 / Real.pi) * V *
      (∑ j ∈ Finset.range n, g.stepVarN γ j ^ (3 / 2 : ℝ)) / tc := by
    have h := grid_cubeSum (ι := Site l) P g γ htc0
    rwa [hcard] at h
  have hbrB : ∀ (T : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      (∀ j ω, ω ∉ G j → ∀ y, T j y ω = 0) →
      (∀ j, ∀ ω ∈ G j, OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (T j y ω)ᴴ * T j y ω) (br j)) →
      ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
        ∑ y, ∑ p, ‖(T j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro T hT0 hT1 ω w
    have hw0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hbrs hw0)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hω : ω ∈ G j
    · exact tcs_bracket (fun y => T j y ω) (hbr0 j) (hT1 j ω hω) w
    · simp only [hT0 j ω hω, zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (hbr0 j) hw0
  have hB0 : ∀ j ω, ω ∉ G j → ∀ y, B j y ω = 0 := fun j ω hω y => Set.indicator_of_notMem hω _
  have hPdil : (gridMeasure P).real Edil ≤ 2 * V * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) := by
    have h := grid_dilation (Site l) n Ωs P g γ x₀ σ lam (Site l) B hγ hσ hlam
      (fun j y => hlin j y)
      (hbrB B hB0 fun j ω hω => by simp only [hBin j _ ω hω]; exact (hbr j ω hω).1)
      (hbrB (fun j y ω => (B j y ω)ᴴ) (fun j ω hω y => by rw [hB0 j ω hω, conjTranspose_zero])
        fun j ω hω => by
          simp only [hBin j _ ω hω, conjTranspose_conjTranspose]; exact (hbr j ω hω).2)
    rwa [hcard] at h
  refine ⟨Eball ∪ (Ech Complex.re ∪ Ech Complex.im) ∪ Ecube ∪ Edil, ?_, ?_⟩
  · have hU : ∀ s t : Set (GridSpace (Site l) n Ωs), (gridMeasure P).real (s ∪ t) ≤
        (gridMeasure P).real s + (gridMeasure P).real t := fun s t => measureReal_union_le s t
    have c1 := hPch _ Complex.continuous_re Complex.abs_re_le_norm
    have c2 := hPch _ Complex.continuous_im Complex.abs_im_le_norm
    have hb := tcs_budget hγ hγ1 hmesh0 hmesh' hC₁ hA hDS hV1 hS2 hS32 hS320
    rw [← hr₁, ← hK, ← htc] at hb
    have u1 := hU (Eball ∪ (Ech Complex.re ∪ Ech Complex.im) ∪ Ecube) Edil
    have u2 := hU (Eball ∪ (Ech Complex.re ∪ Ech Complex.im)) Ecube
    have u3 := hU Eball (Ech Complex.re ∪ Ech Complex.im)
    have u4 := hU (Ech Complex.re) (Ech Complex.im)
    linarith
  intro ω hω
  simp only [Set.mem_union, not_or] at hω
  obtain ⟨⟨⟨hb, hre, him⟩, hc⟩, hd⟩ := hω
  have hball : ∀ j < n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < r₁ := fun j hj => by
    simp only [hEball, Set.mem_ofPred_eq, not_exists, not_le] at hb
    have h := hb ⟨j, hj⟩
    rw [← gridTime_succ_sub g ⟨j, hj⟩] at h
    exact h
  refine ⟨hball, ?_⟩
  set q2 : ℕ → Site l → Site l → ℂ := fun j a b => ((g.stepVarN γ j / 2 : ℝ) : ℂ) *
    ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ (Hq j a b ω *ᵥ fun y => (drawAt ω j y : ℂ)) -
      (Hq j a b ω).trace) with hq2
  set Ch : ℕ → Matrix (Site l) (Site l) ℂ := fun k => of fun a b =>
    ∑ j ∈ Finset.range k, q2 j a b with hCh
  set R : ℕ → ℝ := fun j => V * (3 * V * K * (‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 +
    (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))) with hR
  have hVn : V * V ^ (-4 : ℝ) = V ^ (-3 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one V, ← Real.rpow_mul hV0.le, ← Real.rpow_add hV0]
    norm_num
  refine ⟨fun k => Dl k ω + Ch k, R, ?_, fun k hk => ?_, fun j => ?_, ?_, fun j hj hω => ?_⟩
  · ext a b
    simp [hDl, hCh]
  · refine tcs_op_add hlam (Real.rpow_nonneg hV0.le _) ?_ ?_
    · refine tcs_op_of_unit hlam fun w hw => ?_
      simp only [hEdil, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hd
      exact (hd k hk w hw).le
    · rw [← hVn]
      refine tcs_op_entry fun a b => ?_
      have hbp : ∀ pt : ℂ → ℝ, ω ∉ Ech pt → |∑ j ∈ Finset.range k, g.stepVarN γ j *
          (drawAt ω j ⬝ᵥ ((Hq j a b ω).map pt *ᵥ drawAt ω j) -
            Matrix.trace ((Hq j a b ω).map pt))| < V ^ (-4 : ℝ) := fun pt hω => by
        simp only [hEch, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
        exact hω a b k hk
      have h1 := hbp _ hre
      have h2 := hbp _ him
      simp only [hCh, of_apply]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.re_sum, Complex.im_sum]
      simp only [hq2, Complex.re_ofReal_mul, Complex.im_ofReal_mul, tcs_re_quad, tcs_im_quad]
      have e : ∀ pt : ℂ → ℝ, ∑ j ∈ Finset.range k, g.stepVarN γ j / 2 *
          (drawAt ω j ⬝ᵥ ((Hq j a b ω).map pt *ᵥ drawAt ω j) -
            Matrix.trace ((Hq j a b ω).map pt)) =
          (∑ j ∈ Finset.range k, g.stepVarN γ j *
          (drawAt ω j ⬝ᵥ ((Hq j a b ω).map pt *ᵥ drawAt ω j) -
            Matrix.trace ((Hq j a b ω).map pt))) / 2 := fun pt => by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, e, abs_div, abs_div, abs_two]
      linarith
  · have := Real.rpow_nonneg (hΔ0 j) (3 / 2)
    simp only [hR]
    positivity
  · -- the cubic budget
    have h32 : ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤ tc := by
      have h1 : ∀ j, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
          (gridTime g (j + 1) - gridTime g j) * Real.sqrt g.mesh := fun j => by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (hΔ0 j) (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hΔmesh j)) (hΔ0 j)
      have h2 : ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
          gridTime g n * Real.sqrt g.mesh := by
        rw [← hssum, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => h1 j
      have hsq : Real.sqrt g.mesh ≤ V ^ (-(4 * A + DS + 20)) := by
        rw [show -(4 * A + DS + 20) = (-(8 * A + 2 * DS + 40)) * (1 / 2) by ring,
          Real.rpow_mul hV0.le, ← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt hmesh'
      have h4 : gridTime g n * Real.sqrt g.mesh ≤ V * V ^ (-(4 * A + DS + 20)) :=
        mul_le_mul ((hsb n).2.trans hT) hsq (Real.sqrt_nonneg _) hV0.le
      refine h2.trans (h4.trans ?_)
      rw [htc, le_div_iff₀ (by positivity)]
      calc V * V ^ (-(4 * A + DS + 20)) * (6 * C₁) ≤ V * V ^ (-(4 * A + DS + 20)) * V :=
            mul_le_mul_of_nonneg_left hV (by positivity)
        _ = V ^ ((1 : ℝ) + -(4 * A + DS + 20) + 1) := by
            rw [Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_one]
        _ ≤ V ^ (-A - 5) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have hcu : ∑ j ∈ Finset.range n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 ≤ tc := by
      simp only [hEcube, Set.mem_ofPred_eq, not_le] at hc
      exact hc.le
    simp only [hR]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have e : V * (3 * V * K * (tc + tc)) = V ^ (-3 : ℝ) := by
      have e1 : V ^ (-3 : ℝ) = V * V * (V ^ A * V ^ (-A - 5)) := by
        rw [← Real.rpow_add hV0]
        conv_rhs => rw [← Real.rpow_one V, ← Real.rpow_mul hV0.le, ← Real.rpow_add hV0,
          ← Real.rpow_add hV0]
        ring_nf
      rw [e1, hK, htc]
      field_simp
      ring
    rw [← e]
    gcongr
  · -- the expansion at a gated node
    refine tcs_op_entry fun a b => ?_
    obtain ⟨hs, hcp⟩ := hF j ω hω a b
    have ht := tcs_taylor g hγ.le hγ1 hr₁1 hK0 hj hs hcp (hball j hj)
    refine le_trans (le_of_eq ?_) ht
    congr 1
    have hbx := tcs_box g hj (hball j hj)
    have hZ : ∀ y, (gridX g γ (j + 1) ω - gridX g γ j ω) y =
        Real.sqrt (g.stepVarN γ j) * drawAt ω j y := fun y => by
      rw [gridX_succ_sub g γ j hj ω]
    have eD : (Dl (j + 1) ω + Ch (j + 1) - (Dl j ω + Ch j)) a b =
        (∑ y, ((gridX g γ (j + 1) ω - gridX g γ j ω) y : ℂ) *
          comparisonStep_lin (F j ω) (gridX g γ j ω, gridTime g j) y a b) + q2 j a b := by
      simp only [hDl, hCh, Finset.sum_range_succ, Matrix.sub_apply, Matrix.add_apply, of_apply]
      rw [← hx₀] at hbx
      rw [hbx]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, hBin j _ ω hω]
      have : ∀ y, ((gridX g γ (j + 1) ω - gridX g γ j ω) y : ℂ) =
          (Real.sqrt (g.stepVarN γ j) : ℂ) * (drawAt ω j y : ℂ) := fun y => by
        rw [hZ y]; push_cast; ring
      simp only [this, mul_assoc]
      ring
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, eD, smul_eq_mul,
      hq2]
    simp only [hHin j a b ω hω]
    ring

end Split

/-! ### The reference at the free root -/

private theorem tcs_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem tcs_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem tcs_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem tcs_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem tcs_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∑ x : Site l, ‖freeKernel l ((E : ℂ) + γ * m) x 0‖ ^ 2 =
      ∑ x : Site l, ‖freeKernel l ((E : ℂ) + γ * m) 0 x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [freeKernel]
  rw [hsym] at hW
  simp only [freePhat, tcs_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

private theorem tcs_inversion (x : Site l → ℂ) (a : Site l) :
    x a = ∑ k, ((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * phase l k a := by
  have horth : ∀ b, ∑ k : Site l, phase l k (-b) * phase l k a =
      if b = a then (l : ℂ) ^ 2 else 0 := by
    intro b
    have h := phase_sum (L := l) (a - b)
    simp only [sub_eq_zero] at h
    rw [if_congr eq_comm rfl rfl, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← tcs_phase_add, tcs_phase_comm, neg_add_eq_sub]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  calc x a = ((l : ℂ) ^ 2)⁻¹ * ∑ b, x b * ∑ k : Site l, phase l k (-b) * phase l k a := by
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        field_simp
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
        ring

/-- Inversion of a matrix with nonzero multipliers on all characters. -/
private theorem tcs_eigen_inv (A : Matrix (Site l) (Site l) ℂ) (μ : Site l → ℂ)
    (hA : ∀ ξ, A *ᵥ phase l ξ = μ ξ • phase l ξ) (hμ : ∀ ξ, μ ξ ≠ 0) :
    IsUnit A.det ∧ ∀ ξ, A⁻¹ *ᵥ phase l ξ = (μ ξ)⁻¹ • phase l ξ := by
  have hsurj : Function.Surjective A.mulVec := by
    intro x
    refine ⟨∑ k, (((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * (μ k)⁻¹) • phase l k, ?_⟩
    rw [Matrix.mulVec_sum]
    funext a
    rw [Finset.sum_apply, tcs_inversion x a]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA k, smul_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_right₀ (hμ k)]
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  refine ⟨hdet, fun ξ => ?_⟩
  have h : A *ᵥ ((μ ξ)⁻¹ • phase l ξ) = phase l ξ := by
    rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ (hμ ξ), one_smul]
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, h]

private theorem tcs_qhat_le (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (ξ : Site l) : ‖freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ‖ ≤ 1 := by
  have h0 := tcs_Phat_zero E γ hγ m hm
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m
  have hS : γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 = 1 := by
    rw [← h0]
    simp only [freePhat, tcs_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re,
      Finset.mul_sum]
  calc ‖freeQhat l γ z ξ‖ ≤ ∑ x : Site l, ‖(γ : ℂ) * freeKernel l z 0 x ^ 2 * phase l ξ x‖ :=
        norm_sum_le _ _
    _ = γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_mul, tcs_phase_norm, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hγ.le, mul_one]
    _ = 1 := hS

private theorem tcs_Q0_eigen (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (hY : 0 < m.im) (ξ : Site l) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    analyticQ d0.G d0.β *ᵥ phase l ξ = freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ • phase l ξ := by
  intro d0
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m with hz
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E γ (fun _ => m))⁻¹ = freeKernel l z := by
    have h := (typicalImproveSteps_freePencil E γ hγ m hm).1
    rwa [show remVar γ 0 = γ by simp [remVar]] at h
  have hQ : analyticQ d0.G d0.β = of fun x y => (γ : ℂ) * freeKernel l z x y ^ 2 := by
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    ext x y
    simp only [d0, clData, analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul, hinv, remVar,
      neg_zero, Real.exp_zero, mul_one]
    push_cast
    field_simp
  rw [hQ]
  funext a
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, freeQhat, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun y => ?_
  have hF : freeKernel l z a y = freeKernel l z 0 (y - a) := by
    simp only [freeKernel, of_apply, zero_sub, neg_sub]
  rw [Equiv.subRight_apply, hF, show phase l ξ y = phase l ξ (y - a) * phase l ξ a by
    rw [← tcs_phase_add, sub_add_cancel]]
  ring

/-- The multiplier facts of the reference `Q̄` of (13.1) [cl:reference] at the free root with
`1 − Re q̂ ≥ c`: `‖Q̄_0‖ ≤ 1` and `‖Q̄_s‖ ≤ e^{−s}/min(1, c)`. -/
private theorem tcs_refQ (E γ c : ℝ) (hγ : 0 < γ) (hc : 0 < c) (m : ℂ)
    (hm : FreeRoot l E γ m) (hY : 0 < m.im)
    (hgap : ∀ ξ : Site l, c ≤ 1 - (freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ).re) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    OpNormLe (analyticQ d0.G d0.β) 1 ∧
      ∀ s : ℝ, 0 ≤ s → OpNormLe (refQ (analyticQ d0.G d0.β) s) (Real.exp (-s) / min 1 c) := by
  intro d0
  set Q0 := analyticQ d0.G d0.β with hQ0
  set q : Site l → ℂ := fun ξ => freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ with hq
  have hQe : ∀ ξ, Q0 *ᵥ phase l ξ = q ξ • phase l ξ := fun ξ =>
    tcs_Q0_eigen E γ hγ m hm hY ξ
  refine ⟨opNormLe_of_phase_eigen _ _ _ hQe fun ξ => tcs_qhat_le E γ hγ m hm ξ, fun s hs => ?_⟩
  set e : ℂ := ((Real.exp (-s) : ℝ) : ℂ) with he
  set t : ℂ := ((1 - Real.exp (-s) : ℝ) : ℂ) with ht
  have hsc := fun ξ => refQ_scalar (min 1 c) (lt_min one_pos hc) (min_le_left _ _) (q ξ)
    (tcs_qhat_le E γ hγ m hm ξ) ((min_le_right _ _).trans (hgap ξ)) s hs
  have hA : ∀ ξ, (1 - t • Q0) *ᵥ phase l ξ = (1 - t * q ξ) • phase l ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, smul_mulVec, hQe, smul_smul, sub_smul, one_smul]
  obtain ⟨-, hAi⟩ := tcs_eigen_inv _ _ hA fun ξ => (hsc ξ).1
  have hR : ∀ ξ, refQ Q0 s *ᵥ phase l ξ = (e * q ξ / (1 - t * q ξ)) • phase l ξ := fun ξ => by
    rw [refQ, ← mulVec_mulVec, hAi ξ, mulVec_smul, smul_mulVec, hQe, smul_smul, smul_smul]
    congr 1
    rw [he, div_eq_mul_inv]
    ring
  exact opNormLe_of_phase_eigen _ _ _ hR fun ξ => (hsc ξ).2.2.1

/-! ### The deterministic comparison along the run -/

/-- Telescoping of a matrix sequence whose increments are drift, increment of a primitive and
remainder. -/
private theorem tcs_tel {U D N : ℕ → Matrix (Site l) (Site l) ℂ} {Δ dr R : ℕ → ℝ} {lam : ℝ} {k : ℕ}
    (hΔ : ∀ j, 0 ≤ Δ j) (hdr : ∀ j < k, 0 ≤ dr j) (hR : ∀ j, 0 ≤ R j) (hN0 : N 0 = 0)
    (hlam : 0 ≤ lam) (hN : OpNormLe (N k) lam) (hD : ∀ j < k, OpNormLe (D j) (dr j))
    (hstep : ∀ j < k, OpNormLe (U (j + 1) - U j - ((Δ j : ℝ) : ℂ) • D j - (N (j + 1) - N j))
      (R j)) :
    OpNormLe (U k - U 0)
      ((∑ j ∈ Finset.range k, Δ j * dr j) + lam + ∑ j ∈ Finset.range k, R j) := by
  have e : U k - U 0 = (∑ j ∈ Finset.range k, ((Δ j : ℝ) : ℂ) • D j) + N k +
      ∑ j ∈ Finset.range k, (U (j + 1) - U j - ((Δ j : ℝ) : ℂ) • D j - (N (j + 1) - N j)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub,
      Finset.sum_range_sub, hN0]
    abel
  have h0 : ∀ j ∈ Finset.range k, 0 ≤ Δ j * dr j := fun j hj =>
    mul_nonneg (hΔ j) (hdr j (Finset.mem_range.1 hj))
  rw [e]
  refine tcs_op_add (add_nonneg (Finset.sum_nonneg h0) hlam) (Finset.sum_nonneg fun j _ => hR j)
    (tcs_op_add (Finset.sum_nonneg h0) hlam (tcs_op_sum _ _ _ h0 fun j hj => ?_) hN)
    (tcs_op_sum _ _ _ (fun j _ => hR j) fun j hj => hstep j (Finset.mem_range.1 hj))
  have h := tcs_op_smul ((Δ j : ℝ) : ℂ) (hD j (Finset.mem_range.1 hj))
  rwa [Complex.norm_real, Real.norm_of_nonneg (hΔ j)] at h

/-- The comparison of `Q` with the reference `Q̄` of (13.1) [cl:reference] along a grid: if
`‖Q̄_s‖ ≤ e^{−s}/c`, `Q_0 = Q̄_0`, and the increments of `Q` follow (13.12) [cl:analytic] up to
the increment of a primitive bounded by `λ` and errors `e_j`, then
`‖Q_i − Q̄_{s_i}‖ ≤ (8/7)(2λ + ε)e^{48/(7c)}` at every node `i ≤ k`, `ε` the sum of the errors and
of the discretization error of `Q̄`, as long as this value is at most `1/8`. -/
theorem tsCompareSteps_analytic {n : ℕ} (g : GridNodes n) {Q₀ : Matrix (Site l) (Site l) ℂ}
    {cs lam ε : ℝ} (hcs : 0 < cs) (hQ₀ : OpNormLe Q₀ 1)
    (hmult : ∀ s : ℝ, 0 ≤ s → OpNormLe (refQ Q₀ s) (Real.exp (-s) / cs)) (hmesh : g.mesh ≤ 1)
    (hlam : 0 ≤ lam) {Q N : ℕ → Matrix (Site l) (Site l) ℂ} {e : ℕ → ℝ} {k : ℕ} (hQ0 : Q 0 = Q₀)
    (hN0 : N 0 = 0) (hN : ∀ j ≤ k, OpNormLe (N j) lam) (he0 : ∀ j < k, 0 ≤ e j)
    (hstep : ∀ j < k, OpNormLe (Q (j + 1) - Q j -
      ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) • (-Q j + Q j * Q j) - (N (j + 1) - N j))
      (e j))
    (hε : (∑ j ∈ Finset.range k, e j) + ((l : ℝ) ^ 2) ^ 2 * ((1 + 2 * (1 / cs)) *
      (1 / cs + (1 / cs) ^ 2)) * (g.mesh * gridTime g k) ≤ ε)
    (hsmall : 8 / 7 * (2 * lam + ε) * Real.exp (48 / (7 * cs)) ≤ 1 / 8) :
    ∀ i ≤ k, OpNormLe (Q i - refQ Q₀ (gridTime g i))
      (8 / 7 * (2 * lam + ε) * Real.exp (48 / (7 * cs))) := by
  obtain ⟨hs0, hmesh0, hΔ0, hΔmesh, hsb, hmono, hssum, -⟩ := tcs_grid g (γ := 0) le_rfl
  have hΔ1 : ∀ j, gridTime g (j + 1) - gridTime g j ≤ 1 := fun j => (hΔmesh j).trans hmesh
  set q : ℝ := 1 / cs with hq
  have hq0 : 0 ≤ q := by positivity
  set L : ℝ := ((l : ℝ) ^ 2) ^ 2 * ((1 + 2 * q) * (q + q ^ 2)) with hL
  have hL0 : 0 ≤ L := by positivity
  set Δ : ℕ → ℝ := fun j => gridTime g (j + 1) - gridTime g j with hΔ
  have hf : ∀ u : ℝ, 0 ≤ u → OpNormLe (refQ Q₀ u) q := fun u hu => by
    refine tsEvent_op_mono (by positivity) ?_ (hmult u hu)
    rw [hq, div_le_div_iff_of_pos_right hcs]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hd := tcs_refQ_deriv hQ₀
  have hdisc : ∀ j, OpNormLe (refQ Q₀ (gridTime g (j + 1)) - refQ Q₀ (gridTime g j) -
      ((Δ j : ℝ) : ℂ) • (-refQ Q₀ (gridTime g j) + refQ Q₀ (gridTime g j) *
        refQ Q₀ (gridTime g j))) (L * g.mesh * Δ j) := fun j => by
    have h := tcs_disc hq0 (hsb j).1 (hΔ0 j) hf hd
    rw [add_sub_cancel] at h
    refine tsEvent_op_mono ?_ ?_ h
    · have := hΔ0 j
      positivity
    · have h1 : L * (Δ j * Δ j) ≤ L * (g.mesh * Δ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hΔmesh j) (hΔ0 j)) hL0
      calc _ = L * (Δ j * Δ j) := by simp only [hL, hΔ]; ring
        _ ≤ _ := h1
        _ = _ := by ring
  set b : ℕ → ℝ := fun i => 8 / 7 * (2 * Δ i * (Real.exp (-gridTime g i) / cs)) with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => by have := hΔ0 i; simp only [hb, hΔ]; positivity
  have hprod : ∀ i, ∏ j ∈ Finset.range i, (1 + b j) ≤ Real.exp (48 / (7 * cs)) := fun i => by
    refine (Real.prod_one_add_le_exp_sum _ hb0).trans (Real.exp_le_exp.2 ?_)
    have h1 : ∑ j ∈ Finset.range i, Δ j * Real.exp (-gridTime g j) ≤ 3 := by
      calc _ ≤ ∑ j ∈ Finset.range i, 3 * (Real.exp (-gridTime g j) -
            Real.exp (-gridTime g (j + 1))) := Finset.sum_le_sum fun j _ => by
              have := tcs_exp_neg_step (s := gridTime g j) (hΔ0 j) (hΔ1 j)
              rwa [add_sub_cancel] at this
        _ = 3 * (1 - Real.exp (-gridTime g i)) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => Real.exp (-gridTime g j)), hs0]
            simp
        _ ≤ 3 := by linarith [Real.exp_pos (-gridTime g i)]
    calc ∑ j ∈ Finset.range i, b j = 16 / (7 * cs) *
          ∑ j ∈ Finset.range i, Δ j * Real.exp (-gridTime g j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [hb]; field_simp; ring
      _ ≤ 16 / (7 * cs) * 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 48 / (7 * cs) := by ring
  have hεk : 0 ≤ ε := le_trans (add_nonneg (Finset.sum_nonneg fun j hj =>
    he0 j (Finset.mem_range.1 hj)) (mul_nonneg hL0 (mul_nonneg hmesh0 (hsb k).1))) hε
  have ha0 : 0 ≤ 8 / 7 * (2 * lam + ε) := by positivity
  have key : ∀ i ≤ k, OpNormLe (Q i - refQ Q₀ (gridTime g i))
      (8 / 7 * (2 * lam + ε) * ∏ j ∈ Finset.range i, (1 + b j)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi
    set R : ℕ → Matrix (Site l) (Site l) ℂ := fun j => Q (j + 1) - Q j -
      ((Δ j : ℝ) : ℂ) • (-Q j + Q j * Q j) - (N (j + 1) - N j) with hR
    set Rb : ℕ → Matrix (Site l) (Site l) ℂ := fun j => refQ Q₀ (gridTime g (j + 1)) -
      refQ Q₀ (gridTime g j) - ((Δ j : ℝ) : ℂ) • (-refQ Q₀ (gridTime g j) +
        refQ Q₀ (gridTime g j) * refQ Q₀ (gridTime g j)) with hRb
    refine tcs_Qstep (D := fun j => Q j - refQ Q₀ (gridTime g j))
      (Qb := fun j => refQ Q₀ (gridTime g j)) (N := N) (Er := fun j => R j - Rb j) (Δ := Δ)
      (q := fun j => Real.exp (-gridTime g j) / cs) hΔ0 hΔ1 (fun j => by positivity) hlam hεk
      ?_ ?_ ?_ ?_ ?_ (fun j hj => ih j hj (hj.le.trans hi)) ?_
    · rw [hQ0, hs0]
      simp [refQ]
    · intro j _
      exact tcs_Drec (Δ j) (by simp only [hR]; abel) (by simp only [hRb]; abel)
    · intro j _
      exact hmult _ (hsb j).1
    · exact tcs_abel_op hΔ0 hΔ1 N hN0 hlam i fun j hj => hN j (hj.trans hi)
    · obtain ⟨hπ0, hπ1, -⟩ := tcs_pi_facts hΔ0 hΔ1 i
      have ht0 : ∀ j ∈ Finset.range i, 0 ≤ e j + L * g.mesh * Δ j := fun j hj =>
        add_nonneg (he0 j ((Finset.mem_range.1 hj).trans_le hi))
          (mul_nonneg (mul_nonneg hL0 hmesh0) (hΔ0 j))
      refine tsEvent_op_mono (Finset.sum_nonneg ht0) ?_ (tcs_op_sum (Finset.range i) _
        (fun j => e j + L * g.mesh * Δ j) ht0 fun j hj => ?_)
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi)
          fun j hj _ => add_nonneg (he0 j (Finset.mem_range.1 hj))
            (mul_nonneg (mul_nonneg hL0 hmesh0) (hΔ0 j))) ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hssum, mul_assoc]
        exact hε
      · have hjk := (Finset.mem_range.1 hj).trans_le hi
        have h1 := tcs_op_sub (he0 j hjk) (mul_nonneg (mul_nonneg hL0 hmesh0) (hΔ0 j))
          (hstep j hjk) (hdisc j)
        have h2 := tcs_op_smul (((∏ i' ∈ Finset.Ioo j i, (1 - Δ i') : ℝ) : ℂ)) h1
        rw [Complex.norm_real, Real.norm_of_nonneg (hπ0 j)] at h2
        exact tsEvent_op_mono (mul_nonneg (hπ0 j) (ht0 j hj))
          (mul_le_of_le_one_left (ht0 j hj) (hπ1 j)) h2
    · exact (mul_le_mul_of_nonneg_left (hprod i) ha0).trans hsmall
  exact fun i hi => tsEvent_op_mono (mul_nonneg ha0 (Finset.prod_nonneg fun j _ => by
    linarith [hb0 j])) (mul_le_mul_of_nonneg_left (hprod i) ha0) (key i hi)

/-! ### The coefficients of an observable along the continuation step -/

section Coef

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The first- and second-order coefficients at node `j` of an observable `Φ(ν_j, ·)` of the
state and of the root at node `j`, taken on a set of the past at `j` where the observable is
`C³` on a step ball and `0` elsewhere, are measurable for the past at `j`. -/
theorem tsCompareSteps_coef_measurable (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ)
    {Φ : (Site l → ℂ) → (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    (hΦ : ∀ (s : ℝ) (a b : Site l),
      Measurable fun r : (Site l → ℝ) × (Site l → ℂ) => Φ r.2 (r.1, s) a b)
    {S : Set (GridSpace (Site l) n Ωs)} (hS : MeasurableSet[gridPast j] S) {r : ℝ} (hr : 0 < r)
    (hcs : ∀ ω ∈ S, ∀ a b, ContDiffOn ℝ 3 (fun q => Φ ((rootPath E γ ρ m g ω j).getD 0) q a b)
      {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r}) :
    (∀ y, Measurable[gridPast j] (S.indicator fun ω => comparisonStep_lin
      (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y)) ∧
    ∀ a b, Measurable[gridPast j] (S.indicator fun ω => comparisonStep_quad
      (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) a b) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g γ j ω) :=
    tsEvent_gridX_measurable g _ le_rfl
  obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E γ ρ m g j
  have hfm : ∀ (a b : Site l) (z : GridSpace (Site l) n Ωs → Site l → ℝ),
      Measurable[gridPast j] z → Measurable[gridPast j]
        (fun ω => Φ ((rootPath E γ ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
    fun a b z hz => (hΦ (gridTime g j) a b).comp (hz.prodMk hν)
  have hsl : ∀ ω ∈ S, ∀ (a b : Site l) (Z : Site l → ℝ), ‖Z - gridX g γ j ω‖ < r →
      ContDiffAt ℝ 3 (fun Z' => Φ ((rootPath E γ ρ m g ω j).getD 0) (Z', gridTime g j) a b) Z :=
    fun ω hω a b Z hZr => tsEvent_slice (p := (gridX g γ j ω, gridTime g j)) (hcs ω hω a b) hZr
  refine ⟨fun y => Measurable.of_eval_matrix _ fun a b => ?_,
    fun a b => Measurable.of_eval_matrix _ fun y y' => ?_⟩
  · have e : (fun ω => (S.indicator (fun ω => comparisonStep_lin
        (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y) ω) a b) =
        S.indicator (fun ω => fderiv ℝ (fun Z => Φ ((rootPath E γ ρ m g ω j).getD 0)
          (Z, gridTime g j) a b) (gridX g γ j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : ω ∈ S
      · simp only [Set.indicator_of_mem h, comparisonStep_lin, of_apply]
      · simp only [Set.indicator_of_notMem h, Matrix.zero_apply]
    rw [e]
    exact tsEvent_meas_fderiv hS _ (fun t => hfm a b _ (hZ.add measurable_const)) fun ω hω =>
      (hsl ω hω a b _ (by simpa using hr)).differentiableAt (by norm_num)
  · have e : (fun ω => (S.indicator (fun ω => comparisonStep_quad
        (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) a b) ω) y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => Φ ((rootPath E γ ρ m g ω j).getD 0)
          (Z, gridTime g j) a b) (gridX g γ j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : ω ∈ S
      · simp only [Set.indicator_of_mem h, comparisonStep_quad, of_apply]
      · simp only [Set.indicator_of_notMem h, Matrix.zero_apply]
    rw [e]
    refine tsEvent_meas_fderiv2 hS _ _ hr
      (fun t t' => hfm a b _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (hsl ω hω a b z hz).differentiableAt (by norm_num)) fun ω hω => ?_
    exact ((hsl ω hω a b _ (by simpa using hr)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)

end Coef

/-! ### The fourth-moment ratio along the continuation step -/

/-- The diagonal matrix of the ratios `X_x` of (13.17) [cl:fourth] against the barrier `B`, along
the continuation step from the root `ν₀`. -/
def tsCompareSteps_ratio (E γ Y ρ : ℝ) (B : ℝ → ℝ) (ν₀ : Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  diagonal fun x => (fourthX E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) B x q : ℂ)

/-- The ratio in the entries of `ν/Y` and `Q` along the continuation step. -/
private theorem tcs_ratio_eq {E γ Y ρ : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (B : ℝ → ℝ) (ν₀ : Site l → ℂ)
    (x : Site l) (q : (Site l → ℝ) × ℝ) :
    fourthX E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) B x q =
      1 / (γ ^ 2 * Y ^ 3) * (Real.exp q.2 *
        (∑ j, ‖comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ q j x‖ ^ 2) /
        (B q.2 * (comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ q x x).im ^ 2)) := by
  rw [fourthX_eq E γ Y hγ hY _ B x q]
  have e1 : ∀ j, analyticQ (branchCl E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) q).G
      (branchCl E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) q).β j x =
        comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ q j x := fun j => rfl
  have e2 : (branchCl E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) q).y x =
      (comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ q x x).im := by
    simp only [comparisonNode_fn, diagonal_apply_eq]
    rfl
  simp only [e1, e2]
  ring

/-- The ratio matrix at a fixed time is a Borel function of the diagonal and of the root. -/
private theorem tcs_ratio_meas {E γ Y ρ : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (B : ℝ → ℝ) (s : ℝ)
    (a b : Site l) : Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
      tsCompareSteps_ratio E γ Y ρ B r.2 (r.1, s) a b := by
  by_cases hab : a = b
  · subst hab
    have hp : Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
        (((r.1, s), r.2) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have hQ := fun j => (((tsEvent_fn_measurable (l := l) E γ Y ρ
      (X := fun d => analyticQ d.G d.β) (by simp [comparisonNode_obs])).comp hp).eval_matrix
        (i := j) (j := a))
    have hν := (((tsEvent_fn_measurable (l := l) E γ Y ρ
      (X := fun d => diagonal d.ν) (by simp [comparisonNode_obs])).comp hp).eval_matrix
        (i := a) (j := a))
    simp only [tsCompareSteps_ratio, diagonal_apply_eq, tcs_ratio_eq hγ hY]
    refine Complex.measurable_ofReal.comp (measurable_const.mul (Measurable.div
      (measurable_const.mul (Finset.measurable_sum _ fun j _ => ((hQ j).norm.pow_const 2)))
      (measurable_const.mul ((Complex.measurable_im.comp hν).pow_const 2))))
  · simp only [tsCompareSteps_ratio, diagonal_apply_ne _ hab]
    exact measurable_const

/-- Under the node conditions of a trial the ratio of (13.17) [cl:fourth] is `C³` on
the step ball of radius `V^{−A₁}/C₁`, `V = L²`, with derivatives of order `1` to `3` at most
`C₁V^{A₁}`, for every `C³` barrier `B ≥ b₋` with `|B^{(j)}| ≤ C_BB`. -/
theorem tsCompareSteps_ratioCaps (c C CL aρ bm CB : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ → 0 < bm → 0 ≤ CB →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C →
    ∀ B : ℝ → ℝ, ContDiff ℝ 3 B → (∀ s, bm ≤ B s) →
    (∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j B s| ≤ CB * B s) →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪' c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    ∀ a b : Site L,
      ContDiffOn ℝ 3 (fun q => tsCompareSteps_ratio E (1 / 𝔪') m.im ρ B ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j
        (fun q' => tsCompareSteps_ratio E (1 / 𝔪') m.im ρ B ν₀ q' a b) q‖ ≤ C₁ * V ^ A₁ := by
  intro hc0 hCpos hCL haρ hbm hCB
  obtain ⟨C₀, A₀, 𝔪c, hC0, hA0, hcaps⟩ := tsNode_caps c C CL aρ hc0 hCpos hCL haρ
  obtain ⟨𝔪b, -, hbranch⟩ := tsNode_branch c C CL aρ hc0 hCpos hCL haρ
  obtain ⟨Cf, hCf, hXc⟩ := fourthX_caps
  have hC00 : 0 < C₀ := by linarith
  set K₀ : ℝ := 3 * Cf * (1 + CB) ^ 3 / (bm * c ^ 3) * (C₀ + C + 5) ^ 6 with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨max (4 * C₀) K₀, 6 * A₀ + 3, max (max 𝔪c 𝔪b) 1,
    (by linarith : (1 : ℝ) ≤ 4 * C₀).trans (le_max_left _ _), by linarith, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ hev hl hlC E m hfr B hB hBlo hBd p ν₀ hs0 hsT hmarg V ρ W a b
  set C₁ := max (4 * C₀) K₀ with hC₁
  have hC₁a : 4 * C₀ ≤ C₁ := le_max_left _ _
  have hC₁b : K₀ ≤ C₁ := le_max_right _ _
  have hC₁0 : 0 < C₁ := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪'0 : 0 < 𝔪' := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) hfr.1
  have hV1 : 1 ≤ V := tsEvent_V1
  have hV0 : 0 < V := by linarith
  have hVA0 : 0 ≤ C₁ * V ^ (6 * A₀ + 3) := by positivity
  by_cases hab : a = b
  swap
  · have e : (fun q => tsCompareSteps_ratio E (1 / 𝔪') m.im ρ B ν₀ q a b) = fun _ => 0 := by
      funext q
      simp only [tsCompareSteps_ratio, diagonal_apply_ne _ hab]
    rw [e]
    refine ⟨contDiffOn_const, fun q _ j hj => ?_⟩
    rw [iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.1 hj).1; omega), Pi.zero_apply,
      norm_zero]
    exact hVA0
  subst hab
  have hYc : c ≤ m.im := by
    refine le_trans ?_ hfr.2.2.2.2.1.2.1
    exact le_mul_of_one_le_right hc0.le (Defs_one_le_heightFn 𝔪' E)
  have hY0 : 0 < m.im := by linarith
  have hγ0 : 0 < 1 / 𝔪' := by positivity
  obtain ⟨hsome, hcp⟩ := hcaps 𝔪 h𝔪c 𝔪' L hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  obtain ⟨-, hνp, -, hyb, -⟩ := hbranch 𝔪 h𝔪b 𝔪' L hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  set P := V ^ A₀ with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hV1 hA0
  set r := 1 / C₁ * V ^ (-(6 * A₀ + 3)) with hr
  set r₀ := 1 / C₀ * V ^ (-A₀) with hr₀
  have hVn : V ^ (-(6 * A₀ + 3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hVn0 : 0 < V ^ (-(6 * A₀ + 3)) := Real.rpow_pos_of_pos hV0 _
  have hr0 : 0 < r := by positivity
  have hrr₀ : r ≤ r₀ := by
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)) hVn0.le
      (by positivity)
    exact one_div_le_one_div_of_le hC00 (by linarith)
  have hPr : P * V ^ (-(6 * A₀ + 3)) ≤ 1 := by
    rw [hP, ← Real.rpow_add hV0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hrC : C₀ * P * r ≤ 1 / 4 := by
    calc C₀ * P * r = C₀ / C₁ * (P * V ^ (-(6 * A₀ + 3))) := by rw [hr]; ring
      _ ≤ C₀ / C₁ * 1 := mul_le_mul_of_nonneg_left hPr (by positivity)
      _ ≤ 1 / 4 := by
        rw [mul_one, div_le_iff₀ hC₁0]
        linarith
  have hr1 : r ≤ 1 := by
    have h1 : 1 / C₁ ≤ 1 := by rw [div_le_one hC₁0]; linarith
    calc r ≤ 1 * 1 := mul_le_mul h1 hVn hVn0.le zero_le_one
      _ = 1 := one_mul 1
  set W₀ : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₀ * V ^ (-A₀)}
    with hW₀
  have hWW : W ⊆ W₀ := fun q hq => lt_of_lt_of_le hq hrr₀
  obtain ⟨hWo, hWc⟩ := tsEvent_W p r
  have hpW : p ∈ W := by
    simp only [W, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqp : ∀ q ∈ W, ‖q - p‖ ≤ r := fun q hq => by
    have h1 : ‖q - p‖ ≤ ‖q.1 - p.1‖ + |q.2 - p.2| := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le_add_of_nonneg (norm_nonneg _) (abs_nonneg _)
    exact h1.trans (le_of_lt hq)
  set yf : (Site L → ℝ) × ℝ → ℂ := fun q =>
    comparisonNode_fn E (1 / 𝔪') m.im ρ (fun d => diagonal d.ν) ν₀ q a a with hyf
  set wf : (Site L → ℝ) × ℝ → Site L → ℂ := fun q k' =>
    comparisonNode_fn E (1 / 𝔪') m.im ρ (fun d => analyticQ d.G d.β) ν₀ q k' a with hwf
  have hyd := hcp (fun d => diagonal d.ν) (by simp [comparisonNode_obs])
    (Or.inl (by simp [tsNodeObs])) a a
  have hwd := fun k' => hcp (fun d => analyticQ d.G d.β) (by simp [comparisonNode_obs])
    (Or.inl (by simp [tsNodeObs])) k' a
  set d := clData E (1 / 𝔪') m.im p ν₀ with hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hQb⟩ := highRatioSteps_node (E := E) hγ0 hY0 hmarg.1
  have hνp' : (contStep E (1 / 𝔪') ρ p ν₀).getD 0 = ν₀ := hνp
  have hyp : yf p = d.ν a := by
    simp only [hyf, comparisonNode_fn, diagonal_apply_eq, hνp', hd]
  have hsup : ‖d.ν a - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
    (le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Finite.bddAbove_range _) a).trans
      hmarg.2.1
  have hyp1 : ‖yf p‖ ≤ C + 1 / 8 := by
    rw [hyp]
    have h1 : ‖m / (m.im : ℂ)‖ ≤ C := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le, div_le_iff₀ hY0]
      exact hfr.2.2.2.2.1.2.2.2.1
    have := norm_le_norm_add_norm_sub' (d.ν a) (m / (m.im : ℂ))
    linarith
  have hyp2 : 7 / 8 ≤ (yf p).im := by
    rw [hyp]
    have h2 := Complex.abs_im_le_norm (d.ν a - m / (m.im : ℂ))
    have h3 : (m / (m.im : ℂ)).im = 1 := by
      rw [Complex.div_ofReal_im, div_self hY0.ne']
    rw [Complex.sub_im, h3] at h2
    have := neg_abs_le ((d.ν a).im - 1)
    linarith
  have hwp : ∀ k', ‖wf p k'‖ ≤ 4 := fun k' => by
    have e : wf p k' = analyticQ d.G d.β k' a := by
      simp only [hwf, comparisonNode_fn, hνp', hd]
    rw [e]
    refine (hQb k' a).trans ?_
    obtain ⟨h1, h2⟩ := hyb a
    obtain ⟨h3, -⟩ := hyb k'
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmv : ∀ (f : (Site L → ℝ) × ℝ → ℂ), ContDiffOn ℝ 3 f W₀ →
      (∀ q ∈ W₀, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ C₀ * P) →
      ∀ q ∈ W, ‖f q - f p‖ ≤ 1 / 4 := fun f hf hb q hq => by
    have hfW := hf.mono hWW
    have hdiff : ∀ z ∈ W, DifferentiableAt ℝ f z := fun z hz =>
      (hfW.differentiableOn (by norm_num) z hz).differentiableAt (hWo.mem_nhds hz)
    have hbd : ∀ z ∈ W, ‖fderiv ℝ f z‖ ≤ C₀ * P := fun z hz => by
      rw [← norm_iteratedFDeriv_one]
      exact hb z (hWW hz) 1 (by simp)
    calc ‖f q - f p‖ ≤ C₀ * P * ‖q - p‖ := hWc.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hpW hq
      _ ≤ C₀ * P * r := mul_le_mul_of_nonneg_left (hqp q hq) (by positivity)
      _ ≤ 1 / 4 := hrC
  set T : ℝ := C₀ * P + C + 5 with hTdef
  set S : ℝ := Real.log 𝔪 + 1 with hS
  have hCP : 0 ≤ C₀ * P := by positivity
  have hT1 : 1 ≤ T := by linarith
  have hbounds : ∀ q ∈ W, 1 / 2 ≤ (yf q).im ∧ ‖yf q‖ ≤ T ∧ q.2 ≤ S ∧ (∀ k', ‖wf q k'‖ ≤ T) ∧
      ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j yf q‖ ≤ T ∧
        ∀ k', ‖iteratedFDeriv ℝ j (fun q' => wf q' k') q‖ ≤ T := fun q hq => by
    have hy := hmv yf hyd.1 hyd.2 q hq
    refine ⟨?_, ?_, ?_, fun k' => ?_, fun j hj => ⟨?_, fun k' => ?_⟩⟩
    · have h1 := Complex.abs_im_le_norm (yf q - yf p)
      rw [Complex.sub_im] at h1
      have := neg_abs_le ((yf q).im - (yf p).im)
      linarith
    · have := norm_le_norm_add_norm_sub' (yf q) (yf p)
      linarith
    · have h1 : |q.2 - p.2| < r := by
        have := norm_nonneg (q.1 - p.1)
        have h2 : ‖q.1 - p.1‖ + |q.2 - p.2| < r := hq
        linarith
      have := (abs_lt.mp h1).2
      simp only [hS]
      linarith
    · have hw := hmv (fun q' => wf q' k') (hwd k').1 (hwd k').2 q hq
      have := norm_le_norm_add_norm_sub' (wf q k') (wf p k')
      have := hwp k'
      linarith
    · have := hyd.2 q (hWW hq) j hj
      linarith
    · have := (hwd k').2 q (hWW hq) j hj
      linarith
  obtain ⟨hXcd, hXcb⟩ := hXc L W wf yf B T S bm CB hWo hT1 hbm hCB hB hBlo hBd
    (hyd.1.mono hWW) (fun k' => (hwd k').1.mono hWW) hbounds
  set Xc : (Site L → ℝ) × ℝ → ℂ := fun q =>
    ((Real.exp q.2 * (∑ k', ‖wf q k'‖ ^ 2) / (B q.2 * (yf q).im ^ 2) : ℝ) : ℂ) with hXcdef
  set cX : ℝ := 1 / ((1 / 𝔪') ^ 2 * m.im ^ 3) with hcX
  have hFeq : (fun q => tsCompareSteps_ratio E (1 / 𝔪') m.im ρ B ν₀ q a a) = cX • Xc := by
    funext q
    simp only [tsCompareSteps_ratio, diagonal_apply_eq, tcs_ratio_eq hγ0 hY0, Pi.smul_apply,
      hXcdef, Complex.real_smul]
    exact Complex.ofReal_mul _ _
  have hcX0 : 0 ≤ cX := by positivity
  have hV2 : 𝔪 ^ 2 ≤ V := by
    have h1 := pow_le_pow_left₀ (by positivity) hl 2
    refine le_trans ?_ h1
    rw [← pow_mul]
    exact pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hcXV : cX ≤ V / c ^ 3 := by
    have e : cX = 𝔪' ^ 2 / m.im ^ 3 := by
      simp only [hcX]
      field_simp
    rw [e]
    have h1 : 𝔪' ^ 2 ≤ V := (pow_le_pow_left₀ h𝔪'0.le hfr.2.1 2).trans hV2
    gcongr
  rw [hFeq]
  refine ⟨hXcd.const_smul cX, fun q hq j hj => ?_⟩
  have hj3 : j ≤ 3 := (Finset.mem_Icc.mp hj).2
  have hca : ContDiffAt ℝ j Xc q :=
    (hXcd.contDiffAt (hWo.mem_nhds hq)).of_le (by exact_mod_cast hj3)
  rw [iteratedFDeriv_const_smul_apply hca, norm_smul, Real.norm_of_nonneg hcX0]
  refine (mul_le_mul_of_nonneg_left (hXcb q hq j hj) hcX0).trans ?_
  -- the size of the caps
  rw [show (Fintype.card (Site L) : ℝ) = V from tsEvent_card]
  have hS3 : Real.exp S ≤ 3 * V := by
    have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have h4 : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hV2
    rw [hS, Real.exp_add, Real.exp_log h𝔪0]
    calc 𝔪 * Real.exp 1 ≤ V * 3 := mul_le_mul h4 h3 (Real.exp_pos _).le hV0.le
      _ = 3 * V := by ring
  have hTb : T ≤ (C₀ + C + 5) * P := by
    have : C + 5 ≤ (C + 5) * P := le_mul_of_one_le_right (by linarith) hP1
    simp only [hTdef]
    linarith
  have hVA : V ^ (6 * A₀ + 3) = P ^ 6 * V ^ 3 := by
    rw [Real.rpow_add hV0, hP, mul_comm 6 A₀, Real.rpow_mul hV0.le]
    norm_cast
  have hT6 : T ^ 6 ≤ (C₀ + C + 5) ^ 6 * P ^ 6 := by
    calc T ^ 6 ≤ ((C₀ + C + 5) * P) ^ 6 := pow_le_pow_left₀ (by linarith) hTb 6
      _ = _ := by ring
  calc cX * (Cf * (1 + CB) ^ 3 * Real.exp S / bm * V * T ^ 6) ≤
        V / c ^ 3 * (Cf * (1 + CB) ^ 3 * (3 * V) / bm * V * ((C₀ + C + 5) ^ 6 * P ^ 6)) := by
        gcongr
    _ = K₀ * V ^ (6 * A₀ + 3) := by rw [hVA, hK₀]; field_simp
    _ ≤ C₁ * V ^ (6 * A₀ + 3) := mul_le_mul_of_nonneg_right hC₁b (by positivity)

/-! ### The barrier and the ratio at a good node -/

/-- The barrier `a(e^{7s} + 1/10)`, above the cap `ae^{7s}` of §19.2 and bounded
below at every real `s`. -/
def tsCompareSteps_barrier (a s : ℝ) : ℝ := a * (Real.exp (7 * s) + 1 / 10)

/-- The barrier is smooth, at least `1/10`, with `|B^{(j)}| ≤ 343B` for `j = 1, 2, 3`; for
`s ≥ 0` its logarithmic derivative is at least `70/11` and it is at most `(11/10)ae^{7s}`. -/
private theorem tcs_barrier {a : ℝ} (ha : 1 ≤ a) :
    ContDiff ℝ 3 (tsCompareSteps_barrier a) ∧ (∀ s, 1 / 10 ≤ tsCompareSteps_barrier a s) ∧
      (∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j (tsCompareSteps_barrier a) s| ≤
        343 * tsCompareSteps_barrier a s) ∧
      (∀ s, 0 ≤ s → 70 / 11 ≤
        deriv (tsCompareSteps_barrier a) s / tsCompareSteps_barrier a s) ∧
      ∀ s, a * Real.exp (7 * s) ≤ tsCompareSteps_barrier a s ∧
        (0 ≤ s → tsCompareSteps_barrier a s ≤ 11 / 10 * (a * Real.exp (7 * s))) := by
  have hlow : ∀ s, 1 / 10 ≤ tsCompareSteps_barrier a s := fun s => by
    have := Real.exp_pos (7 * s)
    simp only [tsCompareSteps_barrier]
    nlinarith
  have hd : ∀ (c s : ℝ), HasDerivAt (fun s => c * Real.exp (7 * s)) (7 * c * Real.exp (7 * s)) s :=
    fun c s => by
      have h := (((hasDerivAt_id s).const_mul 7).exp).const_mul c
      simp only [id] at h
      convert h using 1
      ring
  have h1 : deriv (tsCompareSteps_barrier a) = fun s => 7 * a * Real.exp (7 * s) := by
    funext s
    have e : tsCompareSteps_barrier a = fun s => a * Real.exp (7 * s) + a * (1 / 10) := by
      funext s
      simp only [tsCompareSteps_barrier]
      ring
    rw [e]
    exact ((hd a s).add_const _).deriv
  have h2 : deriv (fun s => 7 * a * Real.exp (7 * s)) = fun s => 49 * a * Real.exp (7 * s) := by
    funext s
    rw [(hd (7 * a) s).deriv]
    ring
  have h3 : deriv (fun s => 49 * a * Real.exp (7 * s)) = fun s => 343 * a * Real.exp (7 * s) := by
    funext s
    rw [(hd (49 * a) s).deriv]
    ring
  have hbase : ∀ s, a * Real.exp (7 * s) ≤ tsCompareSteps_barrier a s := fun s => by
    simp only [tsCompareSteps_barrier]
    linarith
  refine ⟨?_, hlow, fun s j hj => ?_, fun s hs => ?_, fun s => ⟨hbase s, fun hs => ?_⟩⟩
  · unfold tsCompareSteps_barrier
    fun_prop
  · have hp : 0 < a * Real.exp (7 * s) := mul_pos (by linarith) (Real.exp_pos _)
    have hb := hbase s
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.1 hj
    interval_cases j
    · rw [iteratedDeriv_one, h1, abs_of_nonneg (by linarith)]
      linarith
    · rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2, abs_of_nonneg (by linarith)]
      linarith
    · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3,
        abs_of_nonneg (by linarith)]
      linarith
  · have hl := hlow s
    have he : 1 ≤ Real.exp (7 * s) := Real.one_le_exp (by linarith)
    rw [h1, le_div_iff₀ (by linarith)]
    simp only [tsCompareSteps_barrier]
    nlinarith
  · have he : 1 ≤ Real.exp (7 * s) := Real.one_le_exp (by linarith)
    simp only [tsCompareSteps_barrier]
    nlinarith

/-- The noise of a real function along the native diagonal: `∑_y (∂_{Z_y}F)² = ∑_y |n_yF|²/β`. -/
private theorem tcs_lin_sq (γ : ℝ) (F : (Site l → ℝ) × ℝ → ℝ) (p : (Site l → ℝ) × ℝ)
    (hβ : 0 < remVar γ p.2) :
    ∑ y, (fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1)) ^ 2 =
      (∑ y, ‖noiseCoef γ (fun q => (F q : ℂ)) p y‖ ^ 2) / remVar γ p.2 := by
  rw [eq_div_iff hβ.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [noiseCoef]
  rw [highRatioSteps_ofReal_fderiv (fun Z => F (Z, p.2)) p.1]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hβ.le]
  ring

/-- `J₀ = sup_x B X_x` at a positive root (§13.3): `J₀ ≤ B/2` once every `X_x ≤ 1/2`, and
`X_x ≤ J₀/B`. -/
private theorem tcs_JX {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) (B : ℝ → ℝ)
    (hB : 0 < B q.2) :
    ((∀ x, fourthX E γ Y (fun _ => ν) B x q ≤ 1 / 2) → (clData E γ Y q ν).J 0 ≤ B q.2 / 2) ∧
      (∀ x, fourthX E γ Y (fun _ => ν) B x q ≤ (clData E γ Y q ν).J 0 / B q.2) ∧
      ∀ x, 0 ≤ fourthX E γ Y (fun _ => ν) B x q := by
  obtain ⟨-, hmass, -, -, -, -, -, hBX, hJ, -⟩ := highRatioSteps_node (q := q) hγ hY hr
  have hterm : ∀ x, (∑ b, (clData E γ Y q ν).mass b * (clData E γ Y q ν).rho x b ^ (2 * 0) *
      (clData E γ Y q ν).D x b ^ 2) = B q.2 * fourthX E γ Y (fun _ => ν) B x q := fun x => by
    rw [hJ x, hBX B x hB.ne']
  constructor
  · intro hX
    refine ciSup_le fun x => ?_
    rw [hterm x]
    have := mul_le_mul_of_nonneg_left (hX x) hB.le
    linarith
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [le_div_iff₀ hB, mul_comm, ← hterm x]
    exact le_ciSup (f := fun a => ∑ b, (clData E γ Y q ν).mass b *
      (clData E γ Y q ν).rho a b ^ (2 * 0) * (clData E γ Y q ν).D a b ^ 2)
      (Set.finite_range _).bddAbove x
  · have h0 : 0 ≤ ∑ i, (clData E γ Y q ν).mass i * (clData E γ Y q ν).D i x ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hmass i).le (sq_nonneg _)
    rw [hBX B x hB.ne'] at h0
    exact nonneg_of_mul_nonneg_right (by linarith) hB

/-- The ratio (13.17) [cl:fourth] at a node of a trial, for the barrier `a(e^{7s} + 1/10)`,
`a ≥ 1`: under the node conditions, `J₀ ≤ B` and `(1 + log 𝔪)(B/K)^{1/3} ≤ δ`, the generator of
`X_x` is at most `−(15/11)X_x + 1/8` and the sum over the sites of the squares of the
first-order coefficients is at most `C(B/K)^{1/3}/β`, `β = γe^{−s}`. -/
theorem tsCompareSteps_ratioNode (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₄ δ 𝔪₁ : ℝ, 0 < C₄ ∧ 0 < δ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C → ∀ a : ℝ, 1 ≤ a →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪' c m p ν₀ →
    let γ := 1 / 𝔪'
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d := clData E γ m.im p ν₀
    let B := tsCompareSteps_barrier a
    let F := tsCompareSteps_ratio E γ m.im ρ B ν₀
    d.J 0 ≤ B p.2 → (1 + Real.log 𝔪) * (B p.2 / d.m) ^ (1 / 3 : ℝ) ≤ δ →
    ∀ x : Site L,
      F p x x = (fourthX E γ m.im (fun _ => ν₀) B x p : ℂ) ∧
      (genM γ F p x x).re ≤ -(15 / 11) * fourthX E γ m.im (fun _ => ν₀) B x p + 1 / 8 ∧
      remVar γ p.2 * ∑ y, ‖comparisonStep_lin F p y x x‖ ^ 2 ≤
        C₄ * (B p.2 / d.m) ^ (1 / 3 : ℝ) := by
  intro hc hC hCL haρ
  obtain ⟨𝔪b, h𝔪b0, hbranch⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]
    linarith [min_le_left 1 c]
  obtain ⟨C₄, hC₄, hfour⟩ := cl_fourth (4 / min 1 c) (2 * CL + 10) hCa (by linarith)
  obtain ⟨δ, hδ, hfour⟩ := hfour (1 / 8) (by norm_num)
  refine ⟨C₄, δ, 𝔪b, hC₄, hδ, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ hev hl hlC E m hfr a ha p ν₀ hs0 hsT hmarg γ ρ d B F hJ hδp x
  obtain ⟨hbs, hνp, -, -, -⟩ := hbranch 𝔪 h𝔪 𝔪' L hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hν
  have hνp' : ν p = ν₀ := hνp
  have hγ : 0 < γ := hbs.1
  have hY : 0 < m.im := hbs.2.1
  obtain ⟨hBc, hBlo, -, hBr, -⟩ := tcs_barrier ha
  have hBp : 0 < B p.2 := lt_of_lt_of_le (by norm_num) (hBlo p.2)
  have hbc : branchCl E γ m.im ν p = d := by simp only [branchCl, hνp', d]
  have hXeq : fourthX E γ m.im ν B x p = fourthX E γ m.im (fun _ => ν₀) B x p := by
    simp only [fourthX, branchCl, hνp']
  obtain ⟨hdr, hno⟩ := hfour L E γ m.im 𝔪 ν _ p B x hbs hBp
    ((hBc.differentiable (by norm_num)) p.2) (by rw [hbc]; exact hJ) (by rw [hbc]; exact hδp)
  have hFf : (fun q => F q x x) = fun q => (fourthX E γ m.im ν B x q : ℂ) := by
    funext q
    simp only [F, tsCompareSteps_ratio, diagonal_apply_eq, hν]
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  refine ⟨by rw [congrFun hFf p, hXeq], ?_, ?_⟩
  · have eg : genM γ F p x x = gen γ (fun q => (fourthX E γ m.im ν B x q : ℂ)) p := by
      rw [← hFf]
      rfl
    rw [eg]
    rw [hXeq, hbc] at hdr
    obtain ⟨-, hmass, -, -, hP0, hrev, hrow, hBX, -⟩ := highRatioSteps_node hγ hY hmarg.1
    have hsq := hBX B x hBp.ne'
    have hM : ∑ i, d.mass i * d.D i x * ∑ k, d.P i k * d.D k x ≤
        B p.2 * fourthX E γ m.im (fun _ => ν₀) B x p := by
      rw [← hsq]
      exact highRatioSteps_markov d.mass d.P hmass hP0 hrev hrow (fun i => d.D i x)
    have hX0 := (tcs_JX hγ hY hmarg.1 B hBp).2.2 x
    have h6 : 6 * (∑ i, d.mass i * d.D i x * ∑ k, d.P i k * d.D k x) / B p.2 ≤
        6 * fourthX E γ m.im (fun _ => ν₀) B x p := by
      rw [div_le_iff₀ hBp]
      linarith
    have hr := hBr p.2 hs0
    have hr2 := mul_le_mul_of_nonneg_right hr hX0
    refine hdr.trans ?_
    linarith
  · have e : ∑ y, ‖comparisonStep_lin F p y x x‖ ^ 2 =
        ∑ y, (fderiv ℝ (fun Z => fourthX E γ m.im ν B x (Z, p.2)) p.1 (Pi.single y 1)) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have e1 : comparisonStep_lin F p y x x = ((fderiv ℝ
          (fun Z => fourthX E γ m.im ν B x (Z, p.2)) p.1 (Pi.single y 1) : ℝ) : ℂ) := by
        have e2 : (fun Z => F (Z, p.2) x x) = fun Z => (fourthX E γ m.im ν B x (Z, p.2) : ℂ) := by
          funext Z
          exact congrFun hFf (Z, p.2)
        simp only [comparisonStep_lin, of_apply, e2]
        rw [highRatioSteps_ofReal_fderiv]
        rfl
      rw [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e, tcs_lin_sq γ _ p hβ, mul_div_cancel₀ _ hβ.ne']
    rw [hbc] at hno
    exact hno

/-! ### Large `𝔪` -/

omit [NeZero l] in
/-- The size of the rate `b₀ = 2𝔟^{.0032}e^{7s_n}Y/𝔪'` on the window `𝔪 ≤ 𝔟^{A_b}`, `𝔟 ≤ 2𝔪`,
at every trial size `𝔪' ≥ 𝔪^{1/3}` with `Y ≤ C log 𝔪`: `K(log 𝔪)²b₀^{1/3} ≤ 1`, with `𝔟`
large and `s_n = 10⁻¹⁰ log 𝔟 ≤ log 𝔪`. -/
theorem tsCompareSteps_large (C Ab K : ℝ) (hC : 0 < C) (hAb : 1 ≤ Ab) (hK : 0 < K) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
      K ≤ 𝔪 ∧ 2 ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧ 1 ≤ 𝔟 ∧ 0 ≤ dExp * Real.log 𝔟 ∧
        dExp * Real.log 𝔟 ≤ Real.log 𝔪 ∧ 𝔟 ^ (-(0.0001 : ℝ)) ≤ 1 / 10 ∧
        ∀ Y 𝔪' : ℝ, 0 < Y → Y ≤ C * Real.log 𝔪 → 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' →
          K * (Real.log 𝔪 ^ 2 * (2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) *
            (Y / 𝔪')) ^ (1 / 3 : ℝ)) ≤ 1 := by
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1
    (highRatioSteps_logPow (K * (1 + 2 * C)) 3 0.1 1 (by norm_num) one_pos)
  obtain ⟨B₀, hB₀1, hB₀⟩ : ∃ B₀ : ℝ, 1 ≤ B₀ ∧ B₀ ^ (-(0.0001 : ℝ)) = 1 / 10 := by
    refine ⟨(10 : ℝ) ^ (10000 : ℝ), Real.one_le_rpow (by norm_num) (by norm_num), ?_⟩
    rw [← Real.rpow_mul (by norm_num), show (10000 : ℝ) * -(0.0001 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
  refine ⟨max (max M₁ K) (max (Real.exp 1) (max 2 (B₀ ^ Ab))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟
  have h1 : M₁ ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h2 : K ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
  have h3 : Real.exp 1 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
  have h4 : 2 ≤ 𝔪 := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    h𝔪
  have h5 : B₀ ^ Ab ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h3
  have hB : B₀ ≤ 𝔟 := by
    by_contra hlt
    have := Real.rpow_lt_rpow h𝔟.le (not_le.1 hlt) (by linarith : 0 < Ab)
    linarith
  have h𝔟1 : 1 ≤ 𝔟 := hB₀1.trans hB
  have hl0 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hl2 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    rw [← Real.log_rpow h𝔪0]
    exact Real.log_le_log h𝔟 h𝔟𝔪
  have hd : dExp = 1e-10 := rfl
  refine ⟨h2, h4, hΛ, h𝔟1, by rw [hd]; positivity, by rw [hd]; linarith, ?_, ?_⟩
  · calc 𝔟 ^ (-(0.0001 : ℝ)) ≤ B₀ ^ (-(0.0001 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hB (by norm_num)
      _ = 1 / 10 := hB₀
  intro Y 𝔪' hY hYC h𝔪'
  have h13 : 0 < 𝔪 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have h𝔪'0 : 0 < 𝔪' := lt_of_lt_of_le h13 h𝔪'
  have he : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) ≤ 𝔪 ^ (0.01 : ℝ) := by
    have e1 : Real.exp (7 * (dExp * Real.log 𝔟)) = 𝔟 ^ (7 * dExp) := by
      rw [Real.rpow_def_of_pos h𝔟]
      ring_nf
    rw [e1, ← Real.rpow_add h𝔟]
    calc 𝔟 ^ ((0.0032 : ℝ) + 7 * dExp) ≤ 𝔟 ^ (0.005 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1 (by rw [hd]; norm_num)
      _ ≤ (𝔪 ^ (2 : ℝ)) ^ (0.005 : ℝ) := Real.rpow_le_rpow h𝔟.le h𝔟𝔪 (by norm_num)
      _ = 𝔪 ^ (0.01 : ℝ) := by rw [← Real.rpow_mul h𝔪0.le]; norm_num
  have hq : Y / 𝔪' ≤ C * Real.log 𝔪 * 𝔪 ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv]
    gcongr
  have hx : 0 ≤ 2 * C * Real.log 𝔪 := by positivity
  have hb : 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (Y / 𝔪') ≤
      2 * C * Real.log 𝔪 * 𝔪 ^ (-(0.3 : ℝ)) := by
    calc _ ≤ 2 * 𝔪 ^ (0.01 : ℝ) * (C * Real.log 𝔪 * 𝔪 ^ (-(1 / 3 : ℝ))) := by gcongr
      _ = 2 * C * Real.log 𝔪 * 𝔪 ^ ((0.01 : ℝ) + -(1 / 3)) := by rw [Real.rpow_add h𝔪0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num)) hx
  have hr : (2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (Y / 𝔪')) ^
      (1 / 3 : ℝ) ≤ (1 + 2 * C) * Real.log 𝔪 / 𝔪 ^ (0.1 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hb (by norm_num)).trans ?_
    rw [Real.mul_rpow hx (by positivity), ← Real.rpow_mul h𝔪0.le,
      show -(0.3 : ℝ) * (1 / 3) = -(0.1 : ℝ) by norm_num, Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h6 : (2 * C * Real.log 𝔪) ^ (1 / 3 : ℝ) ≤ (1 + 2 * C * Real.log 𝔪) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hx (by linarith) (by norm_num)
    have h7 : (1 + 2 * C * Real.log 𝔪) ^ (1 / 3 : ℝ) ≤ 1 + 2 * C * Real.log 𝔪 := by
      conv_rhs => rw [← Real.rpow_one (1 + 2 * C * Real.log 𝔪)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    nlinarith
  refine le_trans ?_ (hM₁ 𝔪 h1)
  have hΛ2 : 0 ≤ Real.log 𝔪 ^ 2 := sq_nonneg _
  calc _ ≤ K * (Real.log 𝔪 ^ 2 * ((1 + 2 * C) * Real.log 𝔪 / 𝔪 ^ (0.1 : ℝ))) := by gcongr
    _ = _ := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring

omit [NeZero l] in
/-- `1 ≤ h ≤ 1 + log 𝔪'` for the height of §1 at size `𝔪'`. -/
private theorem tcs_height {𝔪 E : ℝ} (h𝔪 : 1 ≤ 𝔪) : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
  unfold heightFn
  have h0 : 0 < 𝔪 := by linarith
  have h1 : 0 < |E| + 1 / 𝔪 := by positivity
  have h2 : 1 / (|E| + 1 / 𝔪) ≤ 𝔪 := by
    rw [div_le_iff₀ h1]
    have : 𝔪 * (|E| + 1 / 𝔪) = 𝔪 * |E| + 1 := by field_simp
    rw [this]
    have := mul_nonneg h0.le (abs_nonneg E)
    linarith
  have h3 := Real.log_le_log (by positivity) h2
  have h4 := Real.log_nonneg h𝔪
  linarith [max_le h4 h3]

/-! ### The continued root along the run -/

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*}

/-- A continuation step from a positive root at the same state returns that root. -/
private theorem tcs_contStep_self {E γ ρ : ℝ} (hρ : 0 ≤ ρ) {p : (Site l → ℝ) × ℝ}
    {ν₀ ν : Site l → ℂ} (h0 : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (h : contStep E γ ρ p ν₀ = some ν) : ν = ν₀ := by
  unfold contStep at h
  split_ifs at h with hu
  have e := Option.some.inj h
  rw [← e]
  exact hu.unique hu.exists.choose_spec ⟨h0, fun x => by simp [hρ]⟩

end Path

/-! ### Observables that are diagonal, and gated observables of the root -/

/-- The first-order coefficients and the generator of a function with diagonal values are
diagonal. -/
private theorem tcs_offdiag {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    (hF : ∀ q a b, a ≠ b → F q a b = 0) (γ : ℝ) (p : (Site l → ℝ) × ℝ) {a b : Site l}
    (hab : a ≠ b) : (∀ y, comparisonStep_lin F p y a b = 0) ∧ genM γ F p a b = 0 := by
  have e : ∀ q, F q a b = 0 := fun q => hF q a b hab
  refine ⟨fun y => ?_, ?_⟩
  · simp [comparisonStep_lin, e]
  · simp [genM, gen, e, iteratedFDeriv_two_apply]

/-- A diagonal matrix commutes with its adjoint. -/
private theorem tcs_diag_comm {M : Matrix (Site l) (Site l) ℂ} (hM : ∀ a b, a ≠ b → M a b = 0) :
    M * Mᴴ = Mᴴ * M := by
  have e : M = diagonal fun a => M a a := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · rw [hM a b h, diagonal_apply_ne _ h]
  rw [e, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext a
  exact mul_comm _ _

/-- For a function with diagonal values the two orders of the bracket have the same bound. -/
private theorem tcs_diag_bracket {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    (hF : ∀ q a b, a ≠ b → F q a b = 0) (p : (Site l → ℝ) × ℝ) {v t : ℝ}
    (h : OpNormLe ((v : ℂ) • ∑ y, (comparisonStep_lin F p y)ᴴ * comparisonStep_lin F p y) t) :
    OpNormLe ((v : ℂ) • ∑ y, comparisonStep_lin F p y * (comparisonStep_lin F p y)ᴴ) t := by
  simpa only [fun y => tcs_diag_comm fun a b hab => (tcs_offdiag hF 0 p hab).1 y] using h

section Observable

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The stopped-run expansion (`tsCompareSteps_split`) of an observable `Φ(ν_j, ·)` of the state
and of the continued root `ν_j`, on a predictable gate where it is `C³` on the step ball. -/
theorem tsCompareSteps_observable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (E ρ : ℝ) (m : ℂ) {γ C₁ A DS σ lam : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₁ : 1 ≤ C₁) (hA : 0 ≤ A) (hDS : 0 ≤ DS) (hV : 6 * C₁ ≤ (l : ℝ) ^ 2)
    (hmesh : g.MeshCond ((l : ℝ) ^ 2) (8 * A + 2 * DS + 40))
    (hT : g.time (Fin.last n) ≤ (l : ℝ) ^ 2) (hσ : 0 < σ) (hlam : 0 ≤ lam)
    (G : ℕ → Set (GridSpace (Site l) n Ωs)) (hG : ∀ j, MeasurableSet[gridPast j] (G j))
    {Φ : (Site l → ℂ) → (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    (hΦ : ∀ (s : ℝ) (a b : Site l),
      Measurable fun r : (Site l → ℝ) × (Site l → ℂ) => Φ r.2 (r.1, s) a b)
    (hF : ∀ j, ∀ ω ∈ G j, ∀ a b,
      ContDiffOn ℝ 3 (fun q => Φ ((rootPath E γ ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)} ∧
      ∀ q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| <
          1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)},
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
          (fun q => Φ ((rootPath E γ ρ m g ω j).getD 0) q a b) q‖ ≤ C₁ * ((l : ℝ) ^ 2) ^ A)
    (br : ℕ → ℝ) (hbr0 : ∀ j, 0 ≤ br j) (hbrs : ∑ j ∈ Finset.range n, br j ≤ σ ^ 2)
    (hbr : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y)ᴴ *
        comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y) (br j) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y *
        (comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y)ᴴ) (br j)) :
    ∃ Bad : Set (GridSpace (Site l) n Ωs),
      (gridMeasure P).real Bad ≤ 300 * C₁ ^ 4 * ((l : ℝ) ^ 2) ^ (-(DS + 1)) +
        2 * (l : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) ∧
      ∀ ω ∉ Bad, (∀ j < n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ +
          (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)) ∧
        ∃ (N : ℕ → Matrix (Site l) (Site l) ℂ) (R : ℕ → ℝ), N 0 = 0 ∧
          (∀ k ≤ n, OpNormLe (N k) (lam + ((l : ℝ) ^ 2) ^ (-3 : ℝ))) ∧ (∀ j, 0 ≤ R j) ∧
          ∑ j ∈ Finset.range n, R j ≤ ((l : ℝ) ^ 2) ^ (-3 : ℝ) ∧
          ∀ j < n, ω ∈ G j →
            OpNormLe (Φ ((rootPath E γ ρ m g ω j).getD 0)
                (gridX g γ (j + 1) ω, gridTime g (j + 1)) -
              Φ ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ j ω, gridTime g j) -
              ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
                genM γ (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) -
              (N (j + 1) - N j)) (R j) := by
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A) := by
    have h1 : 0 < C₁ := by linarith
    have h2 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
    positivity
  have hco := fun j => tsCompareSteps_coef_measurable E γ ρ m g j hΦ (hG j) hr0
    fun ω hω a b => (hF j ω hω a b).1
  exact tsCompareSteps_split P g hγ hγ1 hC₁ hA hDS hV hmesh hT hσ hlam G
    (fun j ω => Φ ((rootPath E γ ρ m g ω j).getD 0)) hF (fun j y => (hco j).1 y)
    (fun j a b => (hco j).2 a b) br hbr0 hbrs hbr

end Observable

/-! ### Constants and rates of the stopped run -/

omit [NeZero l] in
/-- The rate `b₀ = 2ae_TY/𝔪'` and its cube root `t` when `K(log 𝔪)²t ≤ 1`, `K ≥ 1`, and `V`
is at least `𝔪¹⁴`. -/
private theorem tcs_rates {𝔪 𝔪' V c Y a eT K Λ b t : ℝ} (h𝔪2 : 2 ≤ 𝔪) (hV : 𝔪 ^ 14 ≤ V) (hc : 0 < c)
    (hc𝔪 : 1 / c ≤ 𝔪) (hYc : c ≤ Y) (h𝔪'0 : 0 < 𝔪') (h𝔪' : 𝔪' ≤ 𝔪) (ha : 1 ≤ a) (heT : 1 ≤ eT)
    (hb : b = 2 * (a * eT) * (Y / 𝔪')) (ht : t = b ^ (1 / 3 : ℝ)) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)
    (hKt : K * (Λ ^ 2 * t) ≤ 1) :
    0 < b ∧ 0 < t ∧ t ≤ 1 ∧ b = t ^ 3 ∧ Real.sqrt b ≤ t ∧ b ≤ Real.sqrt b ∧
      b ^ (2 / 3 : ℝ) = t ^ 2 ∧ V ^ (-3 : ℝ) ≤ b ∧ V ^ (-3 : ℝ) ≤ 1 / 100 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  have hV2 : 𝔪 ^ 2 ≤ V := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hV
  have hV1 : 1 ≤ V := le_trans (one_le_pow₀ (by linarith)) hV
  have hV0 : 0 < V := by linarith
  have hYm : 0 < Y / 𝔪' := by positivity
  have h5 : 1 ≤ 2 * (a * eT) := by nlinarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hb0 _
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have ht1 : t ≤ 1 := by
    have h1 : t ≤ Λ ^ 2 * t := le_mul_of_one_le_left ht0.le hΛ2
    have h2 : Λ ^ 2 * t ≤ K * (Λ ^ 2 * t) := le_mul_of_one_le_left (by positivity) hK
    linarith
  have hbt : b = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  have hb1 : b ≤ 1 := by rw [hbt]; exact pow_le_one₀ ht0.le ht1
  have hst : Real.sqrt b ≤ t := by
    rw [Real.sqrt_eq_rpow, ht]
    exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (by norm_num)
  have h1 : V ^ (-3 : ℝ) ≤ V ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  refine ⟨hb0, ht0, ht1, hbt, hst, ?_, ?_, ?_, ?_⟩
  · calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb0.le).symm
      _ ≤ Real.sqrt b * 1 := mul_le_mul_of_nonneg_left (hst.trans ht1) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  · rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  · have h2 : V ^ (-1 : ℝ) ≤ c / 𝔪 := by
      rw [Real.rpow_neg_one, inv_eq_one_div, div_le_div_iff₀ hV0 h𝔪0]
      rw [div_le_iff₀ hc] at hc𝔪
      nlinarith
    have h4 : c / 𝔪 ≤ Y / 𝔪' := div_le_div₀ hY0.le hYc h𝔪'0 h𝔪'
    calc _ ≤ Y / 𝔪' := h1.trans (h2.trans h4)
      _ ≤ _ := by rw [hb]; exact le_mul_of_one_le_left hYm.le h5
  · have h2 : (2 : ℝ) ^ 14 ≤ V := (pow_le_pow_left₀ (by norm_num) h𝔪2 14).trans hV
    refine h1.trans ?_
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h2; linarith)

omit [NeZero l] in
/-- The constants of the stopped run. -/
private theorem tcs_consts {Cb C₂ C₂' C₄ δ Ca Cr cs c H Cq Eg : ℝ} (hCb : 0 < Cb) (hC₂ : 0 < C₂)
    (hC₂' : 0 < C₂') (hC₄ : 0 < C₄) (hδ : 0 < δ) (hCa : 0 < Ca) (hCr : 0 < Cr) (hcs : 0 < cs)
    (hc : 0 < c) (hH : 0 < H) (hCq : 0 ≤ Cq) (hEg : 0 < Eg) :
    ∃ C₃ K sν sQ : ℝ, 0 < C₃ ∧ 1 ≤ K ∧ 0 ≤ sν ∧ 0 ≤ sQ ∧ sν ^ 2 = 2 * C₂ * H ∧
      sQ ^ 2 = 4 * C₂ * H ∧ 4 * Cb + sν + 2 ≤ C₃ ∧ 2 * Cb ≤ C₃ ∧
      8 / 7 * (2 * (sQ + 1) + (C₂' * (2 * Cb + 2) + 1 + Cq)) * Eg ≤ C₃ ∧ 8 * C₃ / cs ≤ K ∧
      512 * C₄ * H ≤ K ∧ 2 / δ ≤ K ∧ 1 / c ≤ K ∧ 6 * Ca ≤ K ∧ 6 * Cr ≤ K ∧
      600 * Ca ^ 4 + 300 * Cr ^ 4 + 6 ≤ K := by
  obtain ⟨sν, hsν0, hsν⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 2 * C₂ * H :=
    ⟨Real.sqrt (2 * C₂ * H), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨sQ, hsQ0, hsQ⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 4 * C₂ * H :=
    ⟨Real.sqrt (4 * C₂ * H), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have h1 : 0 < 8 / 7 * (2 * (sQ + 1) + (C₂' * (2 * Cb + 2) + 1 + Cq)) * Eg := by positivity
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = (4 * Cb + sν + 2) +
      8 / 7 * (2 * (sQ + 1) + (C₂' * (2 * Cb + 2) + 1 + Cq)) * Eg := ⟨_, rfl⟩
  have h2 : 0 < C₃ := by rw [hC₃]; positivity
  have h3 : 0 < 8 * C₃ / cs := by positivity
  have h4 : 0 < 512 * C₄ * H := by positivity
  have h5 : 0 < 2 / δ := by positivity
  have h6 : 0 < 1 / c := by positivity
  have h7 : 0 < 600 * Ca ^ 4 + 300 * Cr ^ 4 + 6 := by positivity
  refine ⟨C₃, 8 * C₃ / cs + 512 * C₄ * H + 2 / δ + 1 / c + 6 * Ca + 6 * Cr +
    (600 * Ca ^ 4 + 300 * Cr ^ 4 + 6) + 1, sν, sQ, h2, ?_, hsν0, hsQ0, hsν, hsQ, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### The stopped run of a trial -/

/-- The stopped comparison of §19.2 at one size `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪` in the size frame, on any
grid up to a time at most `10⁻¹⁰ log 𝔟`. With `b₀ = 2𝔟^{.0032}e^{7·10⁻¹⁰ log 𝔟}Y/𝔪'`: at a node
where the conditions of a trial hold, `J₀/K ≤ b₀` and (13.9) [cl:basic] is at most
`C₃ log 𝔪 √b₀`; and outside probability `𝔪^{−D_*}`, at every node all of whose predecessors
satisfy the conditions, the positive solution continues,
`‖ν − m/Y‖_∞ ≤ C₃(log 𝔪)²√b₀`, `‖Q − Q̄‖ ≤ C₃(log 𝔪)²b₀^{1/3}` and `J₀ ≤ .55·𝔟^{.0032}e^{7s}`.
Both tolerances are below the margins `1/8` and `min(1, c)/8`. -/
theorem tsCompareSteps_run (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ C₃ Ag 𝔪₀ : ℝ, 0 < C₃ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (𝔪' : ℝ) (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C → freeJ0 L 𝔪' E m ≤ 𝔟 ^ (0.0031 : ℝ) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / 𝔪')
    let d0 := clData (l := L) E (1 / 𝔪') m.im (0, 0) (fun _ => m)
    C₃ * Real.log 𝔪 ^ 2 * Real.sqrt b₀ ≤ 1 / 8 ∧
    C₃ * Real.log 𝔪 ^ 2 * b₀ ^ (1 / 3 : ℝ) ≤ min 1 c / 8 ∧
    (∀ (ω : GridSpace (Site L) n Ωs) (j : ℕ), TsNode false E 𝔪' 𝔟 c ρ m g ω j →
      (tsDk E 𝔪' ρ m g ω j).J 0 / (tsDk E 𝔪' ρ m g ω j).m ≤ b₀ ∧
        bQty (tsDk E 𝔪' ρ m g ω j) ≤ C₃ * Real.log 𝔪 * Real.sqrt b₀) ∧
    ∃ Bad : Set (GridSpace (Site L) n Ωs), (gridMeasure P).real Bad ≤ 𝔪 ^ (-DS) ∧
      ∀ ω ∉ Bad, ∀ k ≤ n, (∀ j < k, TsNode false E 𝔪' 𝔟 c ρ m g ω j) →
        let d := tsDk E 𝔪' ρ m g ω k
        (rootPath E (1 / 𝔪') ρ m g ω k).isSome = true ∧
        IsPositiveRoot (respHam (gridX g (1 / 𝔪') k ω)) E (remVar (1 / 𝔪') (gridTime g k))
          ((rootPath E (1 / 𝔪') ρ m g ω k).getD 0) ∧
        supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ C₃ * Real.log 𝔪 ^ 2 * Real.sqrt b₀ ∧
        OpNormLe (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) (gridTime g k))
          (C₃ * Real.log 𝔪 ^ 2 * b₀ ^ (1 / 3 : ℝ)) ∧
        d.J 0 ≤ 0.55 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k)) := by
  intro CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨𝔪b, -, hbranch⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  obtain ⟨Ca, Aa, 𝔪c, hCa1, hAa0, hcaps⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  obtain ⟨_, _, C₂, 𝔪p, -, -, hC₂, hproc⟩ := tsStep_procCaps c C CL aρ hc hC hCL haρ
  obtain ⟨C₂', 𝔪d, hC₂', hdrift⟩ := tsNode_drift c C CL aρ hc hC hCL haρ
  obtain ⟨Cr, Ar, 𝔪r, hCr1, hAr0, hratio⟩ := tsCompareSteps_ratioCaps c C CL aρ (1 / 10) 343
    hc hC hCL haρ (by norm_num) (by norm_num)
  obtain ⟨C₄, δ, 𝔪f, hC₄, hδ, hfour⟩ := tsCompareSteps_ratioNode c C CL aρ hc hC hCL haρ
  set cs : ℝ := min 1 c with hcs
  have hcs0 : 0 < cs := lt_min one_pos hc
  have hcs1 : cs ≤ 1 := min_le_left _ _
  have h4cs : 1 ≤ 4 / cs := by rw [le_div_iff₀ hcs0]; linarith
  obtain ⟨Cb, hCb, hbQ⟩ := bQty_le (4 / cs) (2 * CL + 10) h4cs (by linarith)
  -- the constants
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 2 * CL + DS + 3 := ⟨_, rfl⟩
  have hH0 : 0 < H := by linarith
  obtain ⟨Eg, hEg⟩ : ∃ Eg : ℝ, Eg = Real.exp (48 / (7 * cs)) := ⟨_, rfl⟩
  have hEg0 : 0 < Eg := hEg ▸ Real.exp_pos _
  obtain ⟨Cq, hCq⟩ : ∃ Cq : ℝ, Cq = (1 + 2 * (1 / cs)) * (1 / cs + (1 / cs) ^ 2) := ⟨_, rfl⟩
  have hCq0 : 0 ≤ Cq := by rw [hCq]; positivity
  have hCa0 : 0 < Ca := by linarith
  have hCr0 : 0 < Cr := by linarith
  obtain ⟨C₃, K₂, sν, sQ, hC₃0, hK₂1, hsν0, hsQ0, hsν, hsQ, hcν, hCbC, hcQ, hKa, hKb, hKc, hKd,
    hKCa, hKCr, hK₁⟩ := tcs_consts hCb hC₂ hC₂' hC₄ hδ hCa0 hCr0 hcs0 hc hH0 hCq0 hEg0
  obtain ⟨𝔪l, hlarge⟩ := tsCompareSteps_large (2 * C) Ab K₂ (by positivity) hAb (by linarith)
  refine ⟨C₃, 8 * (Aa + Ar) + 2 * DS + 40,
    max 𝔪l (max 𝔪b (max 𝔪c (max 𝔪p (max 𝔪d (max 𝔪r 𝔪f))))), hC₃0, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 𝔪' L _ hev hl hlC E m hfr hJ0 n Ωs _ P _ g hT hmesh ρ b₀ d0
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪l, h𝔪b, h𝔪c, h𝔪p, h𝔪d, h𝔪r, h𝔪f⟩ := h𝔪
  obtain ⟨hK𝔪, h𝔪2, hΛ1, h𝔟1, hT0, hTΛ, h𝔟s, hbsm⟩ := hlarge 𝔪 𝔟 h𝔪l h𝔟 h𝔟2 h𝔪𝔟
  set Λ : ℝ := Real.log 𝔪 with hΛ
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'1 : 1 ≤ 𝔪' := (Real.one_le_rpow h𝔪1 (by norm_num)).trans hfr.1
  have h𝔪'0 : 0 < 𝔪' := by linarith
  set γ : ℝ := 1 / 𝔪' with hγdef
  have hγ : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγdef, div_le_one h𝔪'0]; exact h𝔪'1
  set Y : ℝ := m.im with hYdef
  have hYc : c ≤ Y := (le_mul_of_one_le_right hc.le (Defs_one_le_heightFn 𝔪' E)).trans
    hfr.2.2.2.2.1.2.1
  have hY0 : 0 < Y := by linarith
  have hYC : Y ≤ 2 * C * Λ := by
    have h1 := hfr.2.2.2.2.1.2.2.1
    have h2 := tcs_height (E := E) h𝔪'1
    have h3 : Real.log 𝔪' ≤ Λ := Real.log_le_log h𝔪'0 hfr.2.1
    refine h1.trans ?_
    calc C * heightFn 𝔪' E ≤ C * (2 * Λ) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = 2 * C * Λ := by ring
  set V : ℝ := (L : ℝ) ^ 2 with hVdef
  have hV14 : 𝔪 ^ 14 ≤ V := by
    have h1 := pow_le_pow_left₀ (by positivity) hl 2
    rw [← pow_mul] at h1
    exact h1
  have hV2 : 𝔪 ^ 2 ≤ V := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hV14
  have hV𝔪 : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hV2
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hVC : V ≤ 𝔪 ^ (2 * CL) := by
    calc V ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlC 2
      _ = 𝔪 ^ (2 * CL) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; ring_nf
  -- the rate `b₀`
  set a : ℝ := 𝔟 ^ (0.0032 : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow h𝔟1 (by norm_num)
  have ha0 : 0 < a := by linarith
  set T : ℝ := dExp * Real.log 𝔟 with hTdef
  have heT : 1 ≤ Real.exp (7 * T) := Real.one_le_exp (by linarith)
  have hb₀ : b₀ = 2 * (a * Real.exp (7 * T)) * (Y / 𝔪') := rfl
  have hYm : 0 < Y / 𝔪' := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b₀ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hKt : K₂ * (Λ ^ 2 * t) ≤ 1 := by rw [ht]; exact hbsm Y 𝔪' hY0 hYC hfr.1
  obtain ⟨hb0, ht0, ht1, hbt, hst, hbs, hb23, hV3, hV32⟩ := tcs_rates h𝔪2 hV14 hc
    (hKd.trans hK𝔪) hYc h𝔪'0 hfr.2.1 ha1 heT hb₀ ht hΛ1 hK₂1 hKt
  have hs0 : 0 < Real.sqrt b₀ := Real.sqrt_pos.2 hb0
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
  have hΛt0 : 0 < Λ ^ 2 * t := by positivity
  rw [← ht]
  -- the two tolerances
  have hKsub : ∀ x : ℝ, x ≤ K₂ → x * (Λ ^ 2 * t) ≤ 1 := fun x hx =>
    (mul_le_mul_of_nonneg_right hx hΛt0.le).trans hKt
  have htolQ : C₃ * Λ ^ 2 * t ≤ cs / 8 := by
    have h1 := hKsub (8 * C₃ / cs) hKa
    rw [div_mul_eq_mul_div, div_le_one hcs0] at h1
    linarith only [h1]
  have htolν : C₃ * Λ ^ 2 * Real.sqrt b₀ ≤ 1 / 8 := by
    have h1 : C₃ * Λ ^ 2 * Real.sqrt b₀ ≤ C₃ * Λ ^ 2 * t :=
      mul_le_mul_of_nonneg_left hst (by positivity)
    linarith only [h1, htolQ, hcs1]
  -- the grid
  obtain ⟨hg0, hmesh0, hΔ0, hΔmesh, hsb, -, hssum, hv⟩ := tcs_grid g hγ.le
  have hsT : ∀ j, gridTime g j ≤ T := fun j => (hsb j).2.trans hT
  have hsΛ : ∀ j, gridTime g j ≤ Real.log 𝔪 := fun j => (hsT j).trans hTΛ
  have hTlog : g.time (Fin.last n) ≤ Real.log 𝔪 := hT.trans hTΛ
  have hTV : g.time (Fin.last n) ≤ V := by
    have := Real.log_le_sub_one_of_pos h𝔪0
    linarith only [this, hTlog, h𝔪0, hV𝔪]
  -- the data at the nodes
  set νr : GridSpace (Site L) n Ωs → ℕ → Site L → ℂ := fun ω j =>
    (rootPath E γ ρ m g ω j).getD 0 with hνr
  set pt : GridSpace (Site L) n Ωs → ℕ → (Site L → ℝ) × ℝ := fun ω j =>
    (gridX g γ j ω, gridTime g j) with hpt
  set dd : GridSpace (Site L) n Ωs → ℕ → RespData L := fun ω j =>
    clData E γ Y (pt ω j) (νr ω j) with hdd
  set B : ℝ → ℝ := tsCompareSteps_barrier a with hB
  obtain ⟨hBc, hBlo, hBd, -, hBle⟩ := tcs_barrier ha1
  have hm : ∀ ω j, (dd ω j).m = 1 / (γ * Y) := fun ω j => rfl
  have hdiv : ∀ ω j (x : ℝ), x / (dd ω j).m = x * (Y / 𝔪') := fun ω j x => by
    rw [hm, hγdef]
    field_simp
  have hBb : ∀ ω j, B (gridTime g j) / (dd ω j).m ≤ b₀ := fun ω j => by
    rw [hdiv, hb₀]
    refine mul_le_mul_of_nonneg_right ?_ hYm.le
    have h1 := (hBle (gridTime g j)).2 (hsb j).1
    have hsj := hsT j
    have h2 : a * Real.exp (7 * gridTime g j) ≤ a * Real.exp (7 * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hsj])) ha0.le
    have h3 : 0 < a * Real.exp (7 * T) := by positivity
    linarith only [h1, h2, h3]
  have hBb0 : ∀ ω j, 0 ≤ B (gridTime g j) / (dd ω j).m := fun ω j => by
    rw [hdiv]
    have := hBlo (gridTime g j)
    exact mul_nonneg (by linarith only [this]) hYm.le
  have hBt : ∀ ω j, (B (gridTime g j) / (dd ω j).m) ^ (1 / 3 : ℝ) ≤ t := fun ω j =>
    (Real.rpow_le_rpow (hBb0 ω j) (hBb ω j) (by norm_num)).trans_eq ht.symm
  -- the gate
  set G : ℕ → Set (GridSpace (Site L) n Ωs) := fun j =>
    {ω | TsNode false E 𝔪' 𝔟 c ρ m g ω j} with hG
  have hGm : ∀ j, MeasurableSet[gridPast j] (G j) := fun j =>
    tsEvent_tsNode_meas false E 𝔪' 𝔟 c ρ m g j
  have hmarg : ∀ j, ∀ ω ∈ G j, tsMargin E 𝔪' c m (pt ω j) (νr ω j) := fun j ω hω => hω.2.1
  have hJB : ∀ j, ∀ ω ∈ G j, (dd ω j).J 0 ≤ B (gridTime g j) := fun j ω hω =>
    hω.2.2.1.trans (hBle _).1
  have hε0 : ∀ ω j, 0 ≤ (dd ω j).J 0 / (dd ω j).m := fun ω j =>
    tsEvent_eps_nonneg hγ.le hY0.le _ _
  have hεb : ∀ j, ∀ ω ∈ G j, (dd ω j).J 0 / (dd ω j).m ≤ b₀ := fun j ω hω => by
    refine le_trans ?_ (hBb ω j)
    have : 0 < (dd ω j).m := by rw [hm]; positivity
    exact div_le_div_of_nonneg_right (hJB j ω hω) this.le
  have hbr := fun j ω (hω : ω ∈ G j) => hbranch 𝔪 h𝔪b 𝔪' L hev hl hlC E m hfr (pt ω j) (νr ω j)
    (hsb j).1 (hsΛ j) (hmarg j ω hω)
  have hcp := fun j ω (hω : ω ∈ G j) => hcaps 𝔪 h𝔪c 𝔪' L hev hl hlC E m hfr (pt ω j) (νr ω j)
    (hsb j).1 (hsΛ j) (hmarg j ω hω)
  have hdr := fun j ω (hω : ω ∈ G j) => hdrift 𝔪 h𝔪d 𝔪' L hev hl hlC E m hfr (pt ω j) (νr ω j)
    (hsb j).1 (hsΛ j) (hmarg j ω hω)
  have hrt := fun j ω (hω : ω ∈ G j) => hratio 𝔪 h𝔪r 𝔪' L hev hl hlC E m hfr B hBc hBlo hBd
    (pt ω j) (νr ω j) (hsb j).1 (hsΛ j) (hmarg j ω hω)
  have hfix : ∀ j, ∀ ω ∈ G j, (contStep E γ ρ (pt ω j) (νr ω j)).getD 0 = νr ω j :=
    fun j ω hω => (hbr j ω hω).2.1
  -- (13.9) at the gated nodes
  have hbQb : ∀ j, ∀ ω ∈ G j, bQty (dd ω j) ≤ 2 * Cb * Λ * Real.sqrt b₀ := fun j ω hω => by
    have h := hbQ L E γ Y 𝔪 _ _ (pt ω j) (hbr j ω hω).1
    have e : branchCl E γ Y (fun q => (contStep E γ ρ q (νr ω j)).getD 0) (pt ω j) = dd ω j := by
      simp only [branchCl, hfix j ω hω, hdd]
    rw [e] at h
    refine h.trans ?_
    have h1 := Real.sqrt_le_sqrt (hεb j ω hω)
    calc Cb * (1 + Real.log 𝔪) * Real.sqrt ((dd ω j).J 0 / (dd ω j).m) ≤
          Cb * (2 * Λ) * Real.sqrt b₀ := by gcongr; linarith only [hΛ1]
      _ = _ := by ring
  have hvb : ∀ j, ∀ ω ∈ G j, supNorm (dd ω j).v ≤ 2 * Cb * Λ * Real.sqrt b₀ := fun j ω hω => by
    refine le_trans ?_ (hbQb j ω hω)
    simp only [bQty]
    linarith only [Real.sqrt_nonneg ((dd ω j).J 0 / (dd ω j).m), tsEvent_opNorm_nonneg (dd ω j).Vc]
  refine ⟨htolν, htolQ, fun ω j hω => ⟨hεb j ω hω, (hbQb j ω hω).trans ?_⟩, ?_⟩
  · gcongr
  -- the observables
  set Xν : RespData L → Matrix (Site L) (Site L) ℂ := fun d => diagonal d.ν with hXν
  set XQ : RespData L → Matrix (Site L) (Site L) ℂ := fun d => analyticQ d.G d.β with hXQ
  have hXνm : Xν ∈ tsNodeObs (l := L) := by simp [tsNodeObs, hXν]
  have hXQm : XQ ∈ tsNodeObs (l := L) := by simp [tsNodeObs, hXQ]
  have hΦ : ∀ X ∈ tsNodeObs (l := L), ∀ (s : ℝ) (a b : Site L),
      Measurable fun r : (Site L → ℝ) × (Site L → ℂ) =>
        comparisonNode_fn E γ Y ρ X r.2 (r.1, s) a b := fun X hX s a b =>
    ((tsEvent_fn_measurable (l := L) E γ Y ρ (tsEvent_obs_sub hX)).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).eval_matrix
  have hcapX : ∀ X ∈ tsNodeObs (l := L), ∀ j, ∀ ω ∈ G j, ∀ a b,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ X (νr ω j) q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < 1 / Ca * V ^ (-Aa)} ∧
      ∀ q ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| <
          1 / Ca * V ^ (-Aa)}, ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (fun q => comparisonNode_fn E γ Y ρ X (νr ω j) q a b) q‖ ≤
          Ca * V ^ Aa :=
    fun X hX j ω hω a b => (hcp j ω hω).2 X (tsEvent_obs_sub hX) (Or.inl hX) a b
  have hmeshA : g.MeshCond V (8 * Aa + 2 * DS + 40) :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hAa0, hAr0]))
  have hmeshR : g.MeshCond V (8 * Ar + 2 * DS + 40) :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hAa0, hAr0]))
  have hsumΔ : ∀ x : ℝ, 0 ≤ x → ∑ j ∈ Finset.range n, x * (gridTime g (j + 1) - gridTime g j) ≤
      x * Λ := fun x hx => by
    rw [← Finset.mul_sum, hssum]
    exact mul_le_mul_of_nonneg_left (hsΛ n) hx
  -- the brackets of the field and of `Q`
  have hpc := fun ω j => hproc 𝔪 h𝔪p 𝔪' L hev hl hlC E m hfr n Ωs g hTlog ω j
  have hlinP : ∀ j, ∀ ω ∈ G j, ∀ X y, tsStep_linProc E 𝔪' c ρ m g X j y ω =
      comparisonStep_lin (comparisonNode_fn E γ Y ρ X (νr ω j)) (gridX g γ j ω, gridTime g j) y :=
    fun j ω hω X y => by
      have hgood : tsStep_good E 𝔪' c ρ m g ω j := ⟨hω.1, hω.2.1⟩
      simp only [tsStep_linProc, hgood, ↓reduceIte]
      rfl
  have hoffν : ∀ ω j q a b, a ≠ b → comparisonNode_fn E γ Y ρ Xν (νr ω j) q a b = 0 :=
    fun ω j q a b hab => by simp only [comparisonNode_fn, hXν, diagonal_apply_ne _ hab]
  have hbrν : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (comparisonNode_fn E γ Y ρ Xν (νr ω j)) (gridX g γ j ω, gridTime g j) y)ᴴ *
        comparisonStep_lin (comparisonNode_fn E γ Y ρ Xν (νr ω j))
          (gridX g γ j ω, gridTime g j) y) (C₂ * b₀ * (gridTime g (j + 1) - gridTime g j)) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (comparisonNode_fn E γ Y ρ Xν (νr ω j)) (gridX g γ j ω, gridTime g j) y *
        (comparisonStep_lin (comparisonNode_fn E γ Y ρ Xν (νr ω j))
          (gridX g γ j ω, gridTime g j) y)ᴴ) (C₂ * b₀ * (gridTime g (j + 1) - gridTime g j)) :=
    fun j ω hω => by
      have h : OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (tsStep_linProc E 𝔪' c ρ m g Xν j y ω)ᴴ *
          tsStep_linProc E 𝔪' c ρ m g Xν j y ω) (C₂ * (gridTime g (j + 1) - gridTime g j) *
            ((dd ω j).J 0 / (dd ω j).m)) := (hpc ω j).2.1
      simp only [hlinP j ω hω] at h
      have h1 := tsEvent_op_mono (mul_nonneg (mul_nonneg hC₂.le (hΔ0 j)) (hε0 ω j))
        (show C₂ * (gridTime g (j + 1) - gridTime g j) * ((dd ω j).J 0 / (dd ω j).m) ≤
          C₂ * b₀ * (gridTime g (j + 1) - gridTime g j) by
            have := mul_le_mul_of_nonneg_left (hεb j ω hω) (mul_nonneg hC₂.le (hΔ0 j))
            linarith only [this]) h
      exact ⟨h1, tcs_diag_bracket (hoffν ω j) _ h1⟩
  have hb₂ : ∀ j, ∀ ω ∈ G j, C₂ * (gridTime g (j + 1) - gridTime g j) *
      (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) + (dd ω j).J 0 / (dd ω j).m) ≤
        2 * C₂ * t ^ 2 * (gridTime g (j + 1) - gridTime g j) := fun j ω hω => by
    have h1 : ((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) ≤ t ^ 2 := by
      rw [← hb23]
      exact Real.rpow_le_rpow (hε0 ω j) (hεb j ω hω) (by norm_num)
    have h2 : (dd ω j).J 0 / (dd ω j).m ≤ t ^ 2 := by
      refine (hεb j ω hω).trans ?_
      rw [hbt]
      exact pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    calc _ ≤ C₂ * (gridTime g (j + 1) - gridTime g j) * (t ^ 2 + t ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hC₂.le (hΔ0 j))
      _ = _ := by ring
  have hbrQ : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (comparisonNode_fn E γ Y ρ XQ (νr ω j)) (gridX g γ j ω, gridTime g j) y)ᴴ *
        comparisonStep_lin (comparisonNode_fn E γ Y ρ XQ (νr ω j))
          (gridX g γ j ω, gridTime g j) y)
          (2 * C₂ * t ^ 2 * (gridTime g (j + 1) - gridTime g j)) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (comparisonNode_fn E γ Y ρ XQ (νr ω j)) (gridX g γ j ω, gridTime g j) y *
        (comparisonStep_lin (comparisonNode_fn E γ Y ρ XQ (νr ω j))
          (gridX g γ j ω, gridTime g j) y)ᴴ)
          (2 * C₂ * t ^ 2 * (gridTime g (j + 1) - gridTime g j)) := fun j ω hω => by
    have h1 : OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (tsStep_linProc E 𝔪' c ρ m g XQ j y ω)ᴴ *
        tsStep_linProc E 𝔪' c ρ m g XQ j y ω) (C₂ * (gridTime g (j + 1) - gridTime g j) *
          (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) + (dd ω j).J 0 / (dd ω j).m)) :=
      (hpc ω j).2.2.1
    have h2 : OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, tsStep_linProc E 𝔪' c ρ m g XQ j y ω *
        (tsStep_linProc E 𝔪' c ρ m g XQ j y ω)ᴴ) (C₂ * (gridTime g (j + 1) - gridTime g j) *
          (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) + (dd ω j).J 0 / (dd ω j).m)) :=
      (hpc ω j).2.2.2.1
    simp only [hlinP j ω hω] at h1 h2
    have h0 : 0 ≤ C₂ * (gridTime g (j + 1) - gridTime g j) *
        (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) + (dd ω j).J 0 / (dd ω j).m) :=
      mul_nonneg (mul_nonneg hC₂.le (hΔ0 j))
        (add_nonneg (Real.rpow_nonneg (hε0 ω j) _) (hε0 ω j))
    exact ⟨tsEvent_op_mono h0 (hb₂ j ω hω) h1, tsEvent_op_mono h0 (hb₂ j ω hω) h2⟩
  -- the ratio at the gated nodes
  have hnd : ∀ j, ∀ ω ∈ G j, ∀ x : Site L, _ := fun j ω hω x =>
    hfour 𝔪 h𝔪f 𝔪' L hev hl hlC E m hfr a ha1 (pt ω j) (νr ω j) (hsb j).1 (hsΛ j)
      (hmarg j ω hω) (hJB j ω hω) (by
        have h1 := hKsub (2 / δ) hKc
        rw [div_mul_eq_mul_div, div_le_one hδ] at h1
        have h2 : (1 + Λ) * (B (gridTime g j) / (dd ω j).m) ^ (1 / 3 : ℝ) ≤ 2 * Λ ^ 2 * t := by
          refine mul_le_mul (by nlinarith only [hΛ1]) (hBt ω j) (Real.rpow_nonneg (hBb0 ω j) _)
            (by positivity)
        exact h2.trans (by linarith only [h1])) x
  have hoffX : ∀ ω j q a b, a ≠ b → tsCompareSteps_ratio E γ Y ρ B (νr ω j) q a b = 0 :=
    fun ω j q a b hab => by simp only [tsCompareSteps_ratio, diagonal_apply_ne _ hab]
  have hbrX : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (tsCompareSteps_ratio E γ Y ρ B (νr ω j)) (gridX g γ j ω, gridTime g j) y)ᴴ *
        comparisonStep_lin (tsCompareSteps_ratio E γ Y ρ B (νr ω j))
          (gridX g γ j ω, gridTime g j) y) (C₄ * t * (gridTime g (j + 1) - gridTime g j)) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (tsCompareSteps_ratio E γ Y ρ B (νr ω j)) (gridX g γ j ω, gridTime g j) y *
        (comparisonStep_lin (tsCompareSteps_ratio E γ Y ρ B (νr ω j))
          (gridX g γ j ω, gridTime g j) y)ᴴ) (C₄ * t * (gridTime g (j + 1) - gridTime g j)) :=
    fun j ω hω => by
      have hβ : 0 < remVar γ (gridTime g j) := mul_pos hγ (Real.exp_pos _)
      have hbd : ∀ x, ∑ y, ‖comparisonStep_lin (tsCompareSteps_ratio E γ Y ρ B (νr ω j))
          (gridX g γ j ω, gridTime g j) y x x‖ ^ 2 ≤ C₄ * t / remVar γ (gridTime g j) :=
        fun x => by
          rw [le_div_iff₀ hβ, mul_comm]
          exact (hnd j ω hω x).2.2.trans (mul_le_mul_of_nonneg_left (hBt ω j) hC₄.le)
      have h := tsEvent_op_smul (tsEvent_diag_bracket
        (fun y a b hab => (tcs_offdiag (hoffX ω j) γ (gridX g γ j ω, gridTime g j) hab).1 y)
        hbd) (hv j).1
      have h1 := tsEvent_op_mono (mul_nonneg (hv j).1 (by positivity))
        (show g.stepVarN γ j * (C₄ * t / remVar γ (gridTime g j)) ≤
          C₄ * t * (gridTime g (j + 1) - gridTime g j) by
            have hv2 := (tsEvent_stepVar g hγ.le j).2.1
            calc _ ≤ remVar γ (gridTime g j) * (gridTime g (j + 1) - gridTime g j) *
                  (C₄ * t / remVar γ (gridTime g j)) :=
                  mul_le_mul_of_nonneg_right hv2 (by positivity)
              _ = _ := by field_simp) h
      exact ⟨h1, tcs_diag_bracket (hoffX ω j) _ h1⟩
  -- the three expansions
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hσν : 0 < Real.sqrt (C₂ * b₀ * Λ) := Real.sqrt_pos.2 (by positivity)
  have hσQ : 0 < Real.sqrt (2 * C₂ * t ^ 2 * Λ) := Real.sqrt_pos.2 (by positivity)
  have hσX : 0 < Real.sqrt (C₄ * t * Λ) := Real.sqrt_pos.2 (by positivity)
  have hlν0 : 0 ≤ sν * (Λ * Real.sqrt b₀) := by positivity
  have hlQ0 : 0 ≤ sQ * (Λ * t) := by positivity
  obtain ⟨Bν, hPν, hBν⟩ := tsCompareSteps_observable P g E ρ m hγ hγ1 hCa1 hAa0 hDS.le
    (by linarith only [hKCa, hK𝔪, hV𝔪]) hmeshA hTV hσν hlν0 G hGm (hΦ Xν hXνm) (hcapX Xν hXνm)
    (fun j => C₂ * b₀ * (gridTime g (j + 1) - gridTime g j))
    (fun j => mul_nonneg (by positivity) (hΔ0 j))
    ((hsumΔ _ (by positivity)).trans_eq (Real.sq_sqrt (by positivity)).symm) hbrν
  obtain ⟨BQ, hPQ, hBQ⟩ := tsCompareSteps_observable P g E ρ m hγ hγ1 hCa1 hAa0 hDS.le
    (by linarith only [hKCa, hK𝔪, hV𝔪]) hmeshA hTV hσQ hlQ0 G hGm (hΦ XQ hXQm) (hcapX XQ hXQm)
    (fun j => 2 * C₂ * t ^ 2 * (gridTime g (j + 1) - gridTime g j))
    (fun j => mul_nonneg (by positivity) (hΔ0 j))
    ((hsumΔ _ (by positivity)).trans_eq (Real.sq_sqrt (by positivity)).symm) hbrQ
  obtain ⟨BX, hPX, hBX⟩ := tsCompareSteps_observable P g E ρ m hγ hγ1 hCr1 hAr0 hDS.le
    (by linarith only [hKCr, hK𝔪, hV𝔪]) hmeshR hTV hσX (show (0 : ℝ) ≤ 1 / 16 by norm_num) G hGm
    (Φ := tsCompareSteps_ratio E γ Y ρ B) (tcs_ratio_meas hγ hY0 B) (fun j ω hω => hrt j ω hω)
    (fun j => C₄ * t * (gridTime g (j + 1) - gridTime g j))
    (fun j => mul_nonneg (by positivity) (hΔ0 j))
    ((hsumΔ _ (by positivity)).trans_eq (Real.sq_sqrt (by positivity)).symm) hbrX
  refine ⟨Bν ∪ BQ ∪ BX, ?_, ?_⟩
  · -- the failure probability
    have hexp : ∀ x : ℝ, x ≤ -(H * Λ) → 2 * V * Real.exp x ≤ 2 * 𝔪 ^ (-(DS + 1)) := fun x hx => by
      have h1 : Real.exp x ≤ 𝔪 ^ (-H) := by
        rw [Real.rpow_def_of_pos h𝔪0]
        exact Real.exp_le_exp.2 (by rw [← hΛ]; linarith only [hx])
      calc 2 * V * Real.exp x ≤ 2 * 𝔪 ^ (2 * CL) * 𝔪 ^ (-H) := by gcongr
        _ = 2 * 𝔪 ^ (2 * CL + -H) := by rw [Real.rpow_add h𝔪0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by rw [hH]; linarith only [hDS])) (by norm_num)
    have hVD : V ^ (-(DS + 1)) ≤ 𝔪 ^ (-(DS + 1)) :=
      Real.rpow_le_rpow_of_nonpos h𝔪0 hV𝔪 (by linarith only [hDS])
    have e1 := hexp (-(sν * (Λ * Real.sqrt b₀)) ^ 2 / (2 * Real.sqrt (C₂ * b₀ * Λ) ^ 2)) (by
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hsν, Real.sq_sqrt hb0.le]
      refine le_of_eq ?_
      field_simp)
    have e2 := hexp (-(sQ * (Λ * t)) ^ 2 / (2 * Real.sqrt (2 * C₂ * t ^ 2 * Λ) ^ 2)) (by
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hsQ]
      refine le_of_eq ?_
      field_simp
      norm_num)
    have e3 := hexp (-(1 / 16) ^ 2 / (2 * Real.sqrt (C₄ * t * Λ) ^ 2)) (by
      rw [Real.sq_sqrt (by positivity), neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have h1 := hKsub (512 * C₄ * H) hKb
      nlinarith only [h1, hΛ1])
    have hU : ∀ s t : Set (GridSpace (Site L) n Ωs), (gridMeasure P).real (s ∪ t) ≤
        (gridMeasure P).real s + (gridMeasure P).real t := fun s t => measureReal_union_le s t
    have u1 := hU (Bν ∪ BQ) BX
    have u2 := hU Bν BQ
    have hCaV := mul_le_mul_of_nonneg_left hVD (show 0 ≤ 300 * Ca ^ 4 by positivity)
    have hCrV := mul_le_mul_of_nonneg_left hVD (show 0 ≤ 300 * Cr ^ 4 by positivity)
    have htot : (gridMeasure P).real (Bν ∪ BQ ∪ BX) ≤
        (600 * Ca ^ 4 + 300 * Cr ^ 4 + 6) * 𝔪 ^ (-(DS + 1)) := by
      linarith only [u1, u2, hPν, hPQ, hPX, e1, e2, e3, hCaV, hCrV]
    refine htot.trans ?_
    have hK₁𝔪 := hK₁.trans hK𝔪
    calc (600 * Ca ^ 4 + 300 * Cr ^ 4 + 6) * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 * 𝔪 ^ (-(DS + 1)) := by gcongr
      _ = 𝔪 ^ (1 + -(DS + 1)) := by rw [Real.rpow_add h𝔪0, Real.rpow_one]
      _ = 𝔪 ^ (-DS) := by ring_nf
  -- the comparison off the failure events
  intro ω hω k hk hnode
  simp only [Set.mem_union, not_or] at hω
  obtain ⟨⟨hων, hωQ⟩, hωX⟩ := hω
  obtain ⟨hball, Nν, Rν, hNν0, hNν, hRν0, hRν, hsν⟩ := hBν ω hων
  obtain ⟨-, NQ, RQ, hNQ0, hNQ, hRQ0, hRQ, hsQs⟩ := hBQ ω hωQ
  obtain ⟨-, NX, RX, hNX0, hNX, hRX0, hRX, hsX⟩ := hBX ω hωX
  -- the root continues
  have hstep : ∀ j < k, rootPath E γ ρ m g ω (j + 1) =
      some ((contStep E γ ρ (pt ω (j + 1)) (νr ω j)).getD 0) := fun j hj => by
    have hG' : ω ∈ G j := hnode j hj
    have hroot : rootPath E γ ρ m g ω j = some (νr ω j) := by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hG'.1
      simp only [hνr]
      rw [hv]
      rfl
    refine rootPath_succ_eq E γ ρ m g ω j _ hroot ((hcp j ω hG').1 _ ?_)
    simp only [Set.mem_ofPred_eq, hpt]
    rw [abs_of_nonneg (hΔ0 j)]
    exact hball j (hj.trans_le hk)
  have hnext : ∀ j < k, (contStep E γ ρ (pt ω (j + 1)) (νr ω j)).getD 0 = νr ω (j + 1) :=
    fun j hj => by
      simp only [hνr]
      rw [hstep j hj, Option.getD_some]
  obtain ⟨hZ0, -⟩ := lateSteps_node0 g γ ω
  have hpt0 : pt ω 0 = (0, 0) := by simp only [hpt, hZ0, hg0]
  have hsome0 : (rootPath E γ ρ m g ω 0).isSome = true := by
    have hM : tsMargin E 𝔪' c m ((0 : Site L → ℝ), 0) (fun _ => m) := by
      refine ⟨(typicalImproveSteps_freePencil E γ hγ m hfr.2.2.2.1).2, ?_, ?_⟩
      · simp only [clData, sub_self]
        simp only [supNorm, norm_zero, ciSup_const]
        norm_num
      · simp only [refQ, neg_zero, Real.exp_zero, sub_self, Complex.ofReal_one,
          Complex.ofReal_zero, one_smul, zero_smul, sub_zero, inv_one, mul_one]
        exact tsEvent_op_mono le_rfl (by positivity) tcs_op_zero
    have h := (hcaps 𝔪 h𝔪c 𝔪' L hev hl hlC E m hfr (0, 0) (fun _ => m) le_rfl hΛ0.le hM).1
      (0, 0) (by simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]; positivity)
    change (contStep E γ ρ (pt ω 0) (fun _ => m)).isSome = true
    rw [hpt0]
    exact h
  have hsomek : (rootPath E γ ρ m g ω k).isSome = true := by
    cases k with
    | zero => exact hsome0
    | succ j => rw [hstep j (Nat.lt_succ_self j)]; rfl
  have hrootk : IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) (νr ω k) :=
    tsEventMeas_root E γ ρ m g ω k hsomek
  have hroot0 : IsPositiveRoot (respHam (pt ω 0).1) E (remVar γ (pt ω 0).2) (fun _ => m) := by
    rw [hpt0]
    exact (typicalImproveSteps_freePencil E γ hγ m hfr.2.2.2.1).2
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hV0.le _
  have hν0 : νr ω 0 = fun _ => m := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome0
    simp only [hνr]
    rw [hv, Option.getD_some]
    exact tcs_contStep_self hρ0 hroot0 hv
  have hd0 : dd ω 0 = d0 := by
    simp only [hdd, hpt0, hν0]
    rfl
  -- the observables at the two ends of a step
  have hXj : ∀ (X : RespData L → Matrix (Site L) (Site L) ℂ), ∀ j < k,
      comparisonNode_fn E γ Y ρ X (νr ω j) (gridX g γ j ω, gridTime g j) = X (dd ω j) :=
    fun X j hj => by
      change X (clData E γ Y (pt ω j) ((contStep E γ ρ (pt ω j) (νr ω j)).getD 0)) = _
      rw [hfix j ω (hnode j hj)]
  have hXj1 : ∀ (X : RespData L → Matrix (Site L) (Site L) ℂ), ∀ j < k,
      comparisonNode_fn E γ Y ρ X (νr ω j) (gridX g γ (j + 1) ω, gridTime g (j + 1)) =
        X (dd ω (j + 1)) := fun X j hj => by
    change X (clData E γ Y (pt ω (j + 1)) ((contStep E γ ρ (pt ω (j + 1)) (νr ω j)).getD 0)) = _
    rw [hnext j hj]
  have hsum_sub : ∀ R : ℕ → ℝ, (∀ j, 0 ≤ R j) →
      ∑ j ∈ Finset.range k, R j ≤ ∑ j ∈ Finset.range n, R j := fun R hR =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk) fun j _ _ => hR j
  have hsumk : ∀ x : ℝ, 0 ≤ x → ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * x ≤
      Λ * x := fun x hx => by
    rw [← Finset.sum_mul, hssum]
    exact mul_le_mul_of_nonneg_right (hsΛ k) hx
  refine ⟨hsomek, hrootk, ?_, ?_, ?_⟩
  · -- the field
    set wv : ℝ := 2 * (2 * Cb * Λ * Real.sqrt b₀) with hwv
    have hwv0 : 0 ≤ wv := by positivity
    have h := tcs_tel (U := fun j => Xν (dd ω j)) (N := Nν) (R := Rν) (dr := fun _ => wv)
      (D := fun j => genM γ (comparisonNode_fn E γ Y ρ Xν (νr ω j)) (gridX g γ j ω, gridTime g j))
      hΔ0 (fun _ _ => hwv0) hRν0 hNν0 (by positivity) (hNν k hk)
      (fun j hj => tsEvent_op_diag
        (fun a b hab => (tcs_offdiag (hoffν ω j) γ _ hab).2)
        fun x => ((hdr j ω (hnode j hj)).1 x).trans
          (mul_le_mul_of_nonneg_left (hvb j ω (hnode j hj)) zero_le_two))
      (fun j hj => by
        have h1 := hsν j (hj.trans_le hk) (hnode j hj)
        rw [hXj Xν j hj, hXj1 Xν j hj] at h1
        exact h1)
    have htot : (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * wv) +
        (sν * (Λ * Real.sqrt b₀) + V ^ (-3 : ℝ)) + ∑ j ∈ Finset.range k, Rν j ≤
          C₃ * Λ ^ 2 * Real.sqrt b₀ := by
      have h1 := hsumk wv hwv0
      have h2 := (hsum_sub Rν hRν0).trans hRν
      have h3 : V ^ (-3 : ℝ) ≤ Λ ^ 2 * Real.sqrt b₀ :=
        (hV3.trans hbs).trans (le_mul_of_one_le_left hs0.le hΛ2)
      have h4 : sν * (Λ * Real.sqrt b₀) ≤ sν * (Λ ^ 2 * Real.sqrt b₀) := by
        gcongr
        nlinarith only [hΛ1]
      have h5 := mul_le_mul_of_nonneg_right hcν (show 0 ≤ Λ ^ 2 * Real.sqrt b₀ by positivity)
      have h6 : Λ * wv = 4 * Cb * (Λ ^ 2 * Real.sqrt b₀) := by rw [hwv]; ring
      rw [h6] at h1
      linarith only [h1, h2, h3, h4, h5]
    refine ciSup_le fun x => ?_
    have hx := (tcs_entry_op (le_trans (add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hΔ0 j) hwv0) (by positivity)) (Finset.sum_nonneg fun j _ => hRν0 j)) le_rfl)
        h x x).trans htot
    have e : (Xν (dd ω k) - Xν (dd ω 0)) x x = (dd ω k).ν x - m / (Y : ℂ) := by
      simp only [hXν, Matrix.sub_apply, diagonal_apply_eq]
      rw [hd0]
      rfl
    rw [e] at hx
    exact hx
  · -- the analytic matrix
    have hmu := tcs_refQ E γ c hγ hc m hfr.2.2.2.1 hY0 fun ξ => (hfr.2.2.2.2.2 ξ).1
    set wQ : ℝ := C₂' * ((2 * Cb + 2) * (Λ * Real.sqrt b₀)) with hwQ
    have hwQ0 : 0 ≤ wQ := by positivity
    have hQd : ∀ j < k, OpNormLe (genM γ (comparisonNode_fn E γ Y ρ XQ (νr ω j))
        (gridX g γ j ω, gridTime g j) - (-XQ (dd ω j) + XQ (dd ω j) * XQ (dd ω j))) wQ :=
      fun j hj => by
        have h2 : OpNormLe (genM γ (comparisonNode_fn E γ Y ρ XQ (νr ω j))
            (gridX g γ j ω, gridTime g j) - (-XQ (dd ω j) + XQ (dd ω j) * XQ (dd ω j)))
            (C₂' * (supNorm (dd ω j).v + Real.sqrt ((dd ω j).J 0 / (dd ω j).m) +
              (dd ω j).J 0 / (dd ω j).m)) := by
          rw [← hXj XQ j hj]
          exact (hdr j ω (hnode j hj)).2.2.1
        have hv0 := tsEvent_supNorm_nonneg (dd ω j).v
        refine tsEvent_op_mono (mul_nonneg hC₂'.le (add_nonneg (add_nonneg hv0
          (Real.sqrt_nonneg _)) (hε0 ω j))) ?_ h2
        rw [hwQ]
        refine mul_le_mul_of_nonneg_left ?_ hC₂'.le
        have h3 := hvb j ω (hnode j hj)
        have h4 := Real.sqrt_le_sqrt (hεb j ω (hnode j hj))
        have h5 := (hεb j ω (hnode j hj)).trans hbs
        have h6 : Real.sqrt b₀ ≤ Λ * Real.sqrt b₀ := le_mul_of_one_le_left hs0.le hΛ1
        linarith only [h3, h4, h5, h6]
    set lamQ : ℝ := sQ * (Λ * t) + V ^ (-3 : ℝ) with hlamQ
    set εQ : ℝ := (C₂' * (2 * Cb + 2) + 1 + Cq) * (Λ ^ 2 * t) with hεQ
    have hV3t : V ^ (-3 : ℝ) ≤ Λ ^ 2 * t :=
      (hV3.trans (hbs.trans hst)).trans (le_mul_of_one_le_left ht0.le hΛ2)
    have hfin : 8 / 7 * (2 * lamQ + εQ) * Eg ≤ C₃ * Λ ^ 2 * t := by
      have h1 : lamQ ≤ (sQ + 1) * (Λ ^ 2 * t) := by
        have : sQ * (Λ * t) ≤ sQ * (Λ ^ 2 * t) := by gcongr; nlinarith only [hΛ1]
        rw [hlamQ]
        linarith only [this, hV3t]
      calc 8 / 7 * (2 * lamQ + εQ) * Eg ≤
            8 / 7 * (2 * ((sQ + 1) * (Λ ^ 2 * t)) + εQ) * Eg := by gcongr
        _ = 8 / 7 * (2 * (sQ + 1) + (C₂' * (2 * Cb + 2) + 1 + Cq)) * Eg * (Λ ^ 2 * t) := by
            rw [hεQ]; ring
        _ ≤ C₃ * (Λ ^ 2 * t) := mul_le_mul_of_nonneg_right hcQ hΛt0.le
        _ = _ := by ring
    have hmesh1 : g.mesh ≤ V ^ (-(40 : ℝ)) :=
      le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hDS, hAa0, hAr0]))
    have h := tsCompareSteps_analytic g (Q₀ := XQ d0) (cs := cs) (lam := lamQ) (ε := εQ) hcs0
      hmu.1 hmu.2 (hmesh1.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)))
      (by positivity) (Q := fun j => XQ (dd ω j)) (N := NQ)
      (e := fun j => (gridTime g (j + 1) - gridTime g j) * wQ + RQ j) (k := k)
      (by simp only [hd0]) hNQ0 (fun j hj => hNQ j (hj.trans hk))
      (fun j _ => add_nonneg (mul_nonneg (hΔ0 j) hwQ0) (hRQ0 j))
      (fun j hj => by
        have h1 := hsQs j (hj.trans_le hk) (hnode j hj)
        rw [hXj XQ j hj, hXj1 XQ j hj] at h1
        have h2 := tcs_op_smul ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) (hQd j hj)
        rw [Complex.norm_real, Real.norm_of_nonneg (hΔ0 j)] at h2
        have h3 := tcs_op_add (mul_nonneg (hΔ0 j) hwQ0) (hRQ0 j) h2 h1
        convert h3 using 1
        rw [smul_sub]
        abel)
      (by
        have h1 := hsumk wQ hwQ0
        have h2 : ∑ j ∈ Finset.range k, RQ j ≤ V ^ (-3 : ℝ) := (hsum_sub RQ hRQ0).trans hRQ
        have h3 : V ^ 2 * Cq * (g.mesh * gridTime g k) ≤ Cq * V ^ (-3 : ℝ) := by
          have h4 : g.mesh * gridTime g k ≤ V ^ (-(40 : ℝ)) * V :=
            mul_le_mul hmesh1 ((hsb k).2.trans hTV) (hsb k).1 (by positivity)
          have h5 : V ^ 2 * (V ^ (-(40 : ℝ)) * V) ≤ V ^ (-3 : ℝ) := by
            calc V ^ 2 * (V ^ (-(40 : ℝ)) * V) = V ^ ((2 : ℕ) : ℝ) * (V ^ (-(40 : ℝ)) *
                  V ^ (1 : ℝ)) := by rw [Real.rpow_natCast, Real.rpow_one]
              _ = V ^ (((2 : ℕ) : ℝ) + (-(40 : ℝ) + 1)) := by
                  rw [← Real.rpow_add hV0, ← Real.rpow_add hV0]
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
          calc _ ≤ V ^ 2 * Cq * (V ^ (-(40 : ℝ)) * V) := by gcongr
            _ = Cq * (V ^ 2 * (V ^ (-(40 : ℝ)) * V)) := by ring
            _ ≤ _ := by gcongr
        rw [Finset.sum_add_distrib]
        have h6 : Λ * wQ ≤ C₂' * (2 * Cb + 2) * (Λ ^ 2 * t) := by
          have : Λ * wQ = C₂' * (2 * Cb + 2) * (Λ ^ 2 * Real.sqrt b₀) := by rw [hwQ]; ring
          rw [this]
          gcongr
        have h7 := mul_le_mul_of_nonneg_left hV3t hCq0
        rw [hεQ, ← hCq]
        change _ + V ^ 2 * Cq * (g.mesh * gridTime g k) ≤ _
        linarith only [h1, h2, h3, h6, h7, hV3t])
      (by
        rw [← hEg]
        refine hfin.trans (htolQ.trans ?_)
        linarith only [hcs1]) k le_rfl
    rw [← hEg] at h
    exact tsEvent_op_mono (by positivity) hfin h
  · -- the fourth moment
    have hBk : 0 < B (gridTime g k) := lt_of_lt_of_le (by norm_num) (hBlo _)
    obtain ⟨hJX, -, -⟩ := tcs_JX hγ hY0 (q := (gridX g γ k ω, gridTime g k)) hrootk B hBk
    have hX12 : ∀ x, fourthX E γ Y (fun _ => νr ω k) B x (gridX g γ k ω, gridTime g k) ≤ 1 / 2 := by
      intro x
      set X : ℕ → ℝ := fun j => fourthX E γ Y (fun _ => νr ω j) B x (pt ω j) with hXdef
      have hX0 : |X 0| ≤ 1 / 10 := by
        have hB0 : 0 < B (pt ω 0).2 := lt_of_lt_of_le (by norm_num) (hBlo _)
        obtain ⟨-, h1, h2⟩ := tcs_JX hγ hY0 hroot0 B hB0
        have e : X 0 = fourthX E γ Y (fun _ => fun _ => m) B x (pt ω 0) := by
          simp only [hXdef, hν0]
        rw [e, abs_of_nonneg (h2 x)]
        refine (h1 x).trans ?_
        have h3 : (clData E γ Y (pt ω 0) fun _ => m).J 0 ≤ 𝔟 ^ (0.0031 : ℝ) := by
          rw [hpt0]
          exact hJ0
        have h4 : a ≤ B (pt ω 0).2 := by
          rw [hpt0]
          refine le_trans ?_ (hBle 0).1
          simp
        calc _ ≤ 𝔟 ^ (0.0031 : ℝ) / a :=
              div_le_div₀ (Real.rpow_nonneg h𝔟.le _) h3 ha0 h4
          _ = 𝔟 ^ (-(0.0001 : ℝ)) := by
              rw [ha, ← Real.rpow_sub h𝔟]
              norm_num
          _ ≤ 1 / 10 := h𝔟s
      have hΔa : ∀ j, 15 / 11 * (gridTime g (j + 1) - gridTime g j) ≤ 1 := fun j => by
        have h1 : g.mesh ≤ V ^ (-(3 : ℝ)) :=
          le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hDS, hAa0, hAr0]))
        have := hΔmesh j
        linarith only [h1, this, hV32]
      have h := highRatioSteps_damp (a := 15 / 11) (b := 1 / 8) (cL := 1 / 16 + V ^ (-3 : ℝ))
        (cQ := 0) (by norm_num) (by norm_num) hΔ0 hΔa X (fun j => (NX j x x).re) (fun _ => 0) RX k
        (by simp [hNX0]) rfl
        (fun i hi => (Complex.abs_re_le_norm _).trans
          (tcs_entry_op (by positivity) (hNX i (hi.trans hk)) x x))
        (fun _ _ => by simp) (fun j _ => hRX0 j) (fun j hj => by
          have h1 : ‖(tsCompareSteps_ratio E γ Y ρ B (νr ω j)
                (gridX g γ (j + 1) ω, gridTime g (j + 1)) -
              tsCompareSteps_ratio E γ Y ρ B (νr ω j) (gridX g γ j ω, gridTime g j) -
              ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
                genM γ (tsCompareSteps_ratio E γ Y ρ B (νr ω j)) (gridX g γ j ω, gridTime g j) -
              (NX (j + 1) - NX j)) x x‖ ≤ RX j :=
            tcs_entry_op (hRX0 j) (hsX j (hj.trans_le hk) (hnode j hj)) x x
          obtain ⟨n1, n2, -⟩ := hnd j ω (hnode j hj) x
          have e1 : tsCompareSteps_ratio E γ Y ρ B (νr ω j) (gridX g γ j ω, gridTime g j) x x =
              (X j : ℂ) := n1
          have e2 : tsCompareSteps_ratio E γ Y ρ B (νr ω j)
              (gridX g γ (j + 1) ω, gridTime g (j + 1)) x x = (X (j + 1) : ℂ) := by
            simp only [tsCompareSteps_ratio, diagonal_apply_eq, hXdef, fourthX, branchCl]
            have := hnext j hj
            simp only [hpt] at this
            rw [this]
          have h2 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1)
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
            Complex.re_ofReal_mul, e1, e2, Complex.ofReal_re] at h2
          have n3 := mul_le_mul_of_nonneg_left n2 (hΔ0 j)
          have n4 : (gridTime g (j + 1) - gridTime g j) *
              (genM γ (tsCompareSteps_ratio E γ Y ρ B (νr ω j))
                (gridX g γ j ω, gridTime g j) x x).re ≤
              (gridTime g (j + 1) - gridTime g j) * (-(15 / 11) * X j + 1 / 8) := n3
          linarith only [h2, n4])
      have h1 : ∑ j ∈ Finset.range k, RX j ≤ V ^ (-3 : ℝ) := (hsum_sub RX hRX0).trans hRX
      have h2 : X k ≤ 1 / 2 := by
        rw [show (1 / 8 : ℝ) / (15 / 11) = 11 / 120 by norm_num] at h
        linarith only [h, h1, hV32, hX0]
      exact h2
    refine (hJX hX12).trans ?_
    have := (hBle (gridTime g k)).2 (hsb k).1
    change B (gridTime g k) / 2 ≤ _
    linarith only [this]

/-- The trials of §19.2 at every size `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪` with their own free root `m'`, on the
trial grid `g'` with `γ'(1 − e^{−s'_k}) = γ(1 − e^{−s_k})` (the same sample, §19.4): outside
probability `𝔪^{−D_*}` the stop of a trial (continuation, `‖ν − m'/Y'‖_∞ ≤ 1/8`,
`‖Q − Q̄‖ ≤ c/8`, `J ≤ 𝔟^{.0032}e^{7s'}`) is not reached at any node. -/
theorem ts_compareTrial (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → ∀ m' : ℂ, FreeRoot L E (1 / 𝔪') m' →
    ∀ g' : GridNodes n, (∀ k : Fin (n + 1),
      (1 / 𝔪') * (1 - Real.exp (-g'.time k)) = (1 / 𝔪) * (1 - Real.exp (-g.time k))) →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | tsNodeStop false E 𝔪' 𝔟 c ρ m' g' ω ≤ n} ≤
      𝔪 ^ (-DS) := by
  intro CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨C₃, Ag, 𝔪₀, hC₃, hrun⟩ := tsCompareSteps_run c C hc hC CL DS Ab aρ hCL hDS hAb haρ
  refine ⟨Ag, max 𝔪₀ 1, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 L _ hev hl hlC E hE m _ hfree n Ωs _ P _ g hT hmesh ρ 𝔪' h1 h2 m' hm'
    g' hg'
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪'0 : 0 < 𝔪' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) h1
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγγ : 1 / 𝔪 ≤ 1 / 𝔪' := one_div_le_one_div_of_le h𝔪'0 h2
  obtain ⟨hR, hA, hJ⟩ := hfree.2 𝔪' h1 h2 m' hm'
  have hfr : TsNodeFrame L 𝔪 𝔪' E m' c C :=
    ⟨h1, h2, hE.2.trans (by linarith [hκ.1]), hm', hR, hA⟩
  -- the trial grid is not longer and not coarser than `g`
  obtain ⟨g₁, hg₁, -, hg₁m⟩ := trialGrid_exists g (1 / 𝔪) (1 / 𝔪') hγ hγγ
  have htime : g'.time = g₁.time := by
    funext k
    have e := mul_left_cancel₀ (one_div_pos.2 h𝔪'0).ne' ((hg' k).trans (hg₁ k).symm)
    have e1 := Real.exp_injective (show Real.exp (-g'.time k) = Real.exp (-g₁.time k) by linarith)
    linarith
  have hmesh' : g'.MeshCond ((L : ℝ) ^ 2) Ag := by
    refine le_trans (le_of_eq ?_) (hg₁m.trans hmesh)
    simp only [GridNodes.mesh, htime]
  have hT' : g'.time (Fin.last n) ≤ dExp * Real.log 𝔟 := by
    rw [← hT]
    have h0 : 0 ≤ g.time (Fin.last n) := by
      rw [← g.time_zero]
      exact g.strictMono.monotone (Fin.zero_le _)
    have h3 : 0 ≤ 1 - Real.exp (-g.time (Fin.last n)) := by
      linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 h0)]
    have h4 := (hg' (Fin.last n)).trans_le (mul_le_mul_of_nonneg_right hγγ h3)
    have h5 := le_of_mul_le_mul_left h4 (one_div_pos.2 h𝔪'0)
    have h6 := Real.exp_le_exp.1 (show Real.exp (-g.time (Fin.last n)) ≤
      Real.exp (-g'.time (Fin.last n)) by linarith)
    linarith
  obtain ⟨htν, htQ, -, Bad, hP, hBad⟩ := hrun 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 𝔪' L
    hev hl hlC E m' hfr hJ n Ωs P g' hT' hmesh'
  have hG : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  have hY : 0 ≤ m'.im := (mul_nonneg hc.le
    (zero_le_one.trans (Defs_one_le_heightFn 𝔪' E))).trans hR.2.1
  refine le_trans (measureReal_mono ?_) hP
  intro ω hω
  by_contra hnot
  have hall : ∀ k, k ≤ n → TsNode false E 𝔪' 𝔟 c ρ m' g' ω k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨a1, a2, a3, a4, a5⟩ := hBad ω hnot k hk fun j hj => ih j hj (hj.le.trans hk)
      refine ⟨a1, ⟨a2, a3.trans htν, tsEvent_op_mono ?_ htQ a4⟩, a5.trans ?_, fun h => by cases h⟩
      · positivity
      · have : 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g' k) := by positivity
        linarith
  have hstop := ((tsNodeStop_isStopIdx false E 𝔪' 𝔟 c ρ m' g').2 ω).2 hall
  have hω' : tsNodeStop false E 𝔪' 𝔟 c ρ m' g' ω ≤ n := hω
  omega

end Anderson2D.PathWarm
