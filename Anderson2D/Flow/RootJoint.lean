module

public import Anderson2D.Flow.RootAlong
public import Anderson2D.Flow.SourceObjects
public import Anderson2D.Grid.Param

/-!
# Joint derivative caps along the run for `H₀ + diag Z`

Joint derivative bounds of the root field and the resolvent for a real symmetric base matrix,
joint caps of functionals of the state, their one-step and grid forms, and the derivative caps
of the frozen run.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

/-! ### Bounds on iterated derivatives within an open set -/

section Calculus

open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On `U`, `g` is smooth and its iterated derivatives of orders `≤ n` are at most `K^m`. -/
def rootJoint_bnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set X) (K : ℝ)
    (g : X → E) (n m : ℕ) : Prop :=
  ContDiffOn ℝ ∞ g U ∧ ∀ p ∈ U, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g U p‖ ≤ K ^ m

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set X} {K : ℝ}

private theorem rjb_mono {g : X → E} {n m m' : ℕ} (hK : 1 ≤ K) (h : rootJoint_bnd U K g n m)
    (hm : m ≤ m') : rootJoint_bnd U K g n m' :=
  ⟨h.1, fun p hp i hi => (h.2 p hp i hi).trans (pow_le_pow_right₀ hK hm)⟩

private theorem rjb_le {g : X → E} {n n' m : ℕ} (h : rootJoint_bnd U K g n m) (hn : n' ≤ n) :
    rootJoint_bnd U K g n' m :=
  ⟨h.1, fun p hp i hi => h.2 p hp i (hi.trans hn)⟩

private theorem rjb_bil (hU : IsOpen U) (hK : 8 ≤ K) (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ K)
    {a : X → E} {b : X → F} {n ma mb : ℕ} (hn : n ≤ 3) (ha : rootJoint_bnd U K a n ma)
    (hb : rootJoint_bnd U K b n mb) :
    rootJoint_bnd U K (fun p => B (a p) (b p)) n (ma + mb + 2) := by
  refine ⟨(B.contDiff.comp_contDiffOn ha.1).clm_apply hb.1, fun p hp i hi => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear ha.1 hb.1 hU.uniqueDiffOn hp
    (by exact_mod_cast le_top)).trans ?_
  have hsum : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j a U p‖ *
        ‖iteratedFDerivWithin ℝ (i - j) b U p‖ ≤ 8 * (K ^ ma * K ^ mb) := by
    calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j a U p‖ *
          ‖iteratedFDerivWithin ℝ (i - j) b U p‖ ≤
          ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * K ^ ma * K ^ mb := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          gcongr
          · exact ha.2 p hp j (hj'.trans hi)
          · exact hb.2 p hp (i - j) ((Nat.sub_le i j).trans hi)
      _ = 2 ^ i * (K ^ ma * K ^ mb) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
          congr 1
          exact_mod_cast Nat.sum_range_choose i
      _ ≤ 8 * (K ^ ma * K ^ mb) := by
          gcongr
          calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (hi.trans hn)
            _ = 8 := by norm_num
  calc ‖B‖ * _ ≤ K * (8 * (K ^ ma * K ^ mb)) :=
        mul_le_mul hB hsum (Finset.sum_nonneg fun j _ => by positivity) hK0
    _ ≤ K * (K * (K ^ ma * K ^ mb)) := by gcongr
    _ = K ^ (ma + mb + 2) := by ring

private theorem rjb_clm (hU : IsOpen U) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {a : X → E} {n m : ℕ}
    (ha : rootJoint_bnd U K a n m) : rootJoint_bnd U K (fun p => L (a p)) n m := by
  refine ⟨L.contDiff.comp_contDiffOn ha.1, fun p hp i hi => ?_⟩
  have h := L.norm_iteratedFDerivWithin_comp_left (ha.1 p hp) hU.uniqueDiffOn hp
    (n := i) (by exact_mod_cast le_top)
  refine h.trans ?_
  calc ‖L‖ * ‖iteratedFDerivWithin ℝ i a U p‖ ≤ 1 * K ^ m :=
        mul_le_mul hL (ha.2 p hp i hi) (norm_nonneg _) zero_le_one
    _ = K ^ m := one_mul _

private theorem rjb_neg (hU : IsOpen U) {a : X → E} {n m : ℕ} (ha : rootJoint_bnd U K a n m) :
    rootJoint_bnd U K (fun p => -a p) n m := by
  have h := rjb_clm hU (-ContinuousLinearMap.id ℝ E)
    (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le) ha
  simpa using h

private theorem rjb_add (hU : IsOpen U) (hK : 2 ≤ K) {a b : X → E} {n m : ℕ}
    (ha : rootJoint_bnd U K a n m) (hb : rootJoint_bnd U K b n m) :
    rootJoint_bnd U K (fun p => a p + b p) n (m + 1) := by
  refine ⟨ha.1.add hb.1, fun p hp i hi => ?_⟩
  have e := iteratedFDerivWithin_add_apply (ha.1.contDiffWithinAt hp |>.of_le
    (by exact_mod_cast le_top)) (hb.1.contDiffWithinAt hp |>.of_le (by exact_mod_cast le_top))
    hU.uniqueDiffOn hp (i := i)
  have e' : iteratedFDerivWithin ℝ i (fun p => a p + b p) U p =
      iteratedFDerivWithin ℝ i a U p + iteratedFDerivWithin ℝ i b U p := e
  rw [e']
  refine (norm_add_le _ _).trans ?_
  have hKm : 0 ≤ K ^ m := pow_nonneg (by linarith) m
  calc _ ≤ K ^ m + K ^ m := add_le_add (ha.2 p hp i hi) (hb.2 p hp i hi)
    _ ≤ K * K ^ m := by nlinarith
    _ = K ^ (m + 1) := by ring

private theorem rjb_sub (hU : IsOpen U) (hK : 2 ≤ K) {a b : X → E} {n m : ℕ}
    (ha : rootJoint_bnd U K a n m) (hb : rootJoint_bnd U K b n m) :
    rootJoint_bnd U K (fun p => a p - b p) n (m + 1) := by
  have h := rjb_add hU hK ha (rjb_neg hU hb)
  simpa [sub_eq_add_neg] using h

private theorem rjb_const (c : E) {n m : ℕ} (hc : ‖c‖ ≤ K ^ m) (hKm : 0 ≤ K ^ m) :
    rootJoint_bnd U K (fun _ : X => c) n m := by
  refine ⟨contDiffOn_const, fun p _ i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDerivWithin_zero]
    exact hc
  · rw [iteratedFDerivWithin_const_of_ne h.ne' c U]
    simpa using hKm

private theorem rjb_succ (hU : IsOpen U) {g : X → E} {Φ : X → (X →L[ℝ] E)} {n m : ℕ}
    (hg : rootJoint_bnd U K g 0 m) (hg' : ContDiffOn ℝ ∞ g U) (hΦ : rootJoint_bnd U K Φ n m)
    (hD : ∀ p ∈ U, fderiv ℝ g p = Φ p) : rootJoint_bnd U K g (n + 1) m := by
  refine ⟨hg', fun p hp i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    exact hg.2 p hp 0 le_rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp]
    have heq : Set.EqOn (fderivWithin ℝ g U) Φ U := fun p' hp' => by
      rw [fderivWithin_of_isOpen hU hp', hD p' hp']
    rw [iteratedFDerivWithin_congr heq hp]
    exact hΦ.2 p hp j (by omega)

private theorem rjb_fderiv (hU : IsOpen U) {g : X → E} {n m : ℕ}
    (hg : rootJoint_bnd U K g (n + 1) m) :
    rootJoint_bnd U K (fderivWithin ℝ g U) n m := by
  refine ⟨hg.1.fderivWithin hU.uniqueDiffOn (by simp), fun p hp i hi => ?_⟩
  rw [norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp]
  exact hg.2 p hp (i + 1) (by omega)

end Calculus

/-! ### Matrices with the operator norm -/

section Joint

open scoped ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

variable {l : ℕ} [NeZero l]

local notation "l2n " v:max => ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖

private theorem rj_l2_sq (v : Site l → ℂ) : (l2n v) ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private theorem rj_mulVec_le (A : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    l2n (A *ᵥ v) ≤ ‖A‖ * l2n v := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

/-- The gap bound `∑ |A v|² ≤ c² ∑ |v|²` gives `‖A‖ ≤ c`. -/
private theorem rj_norm_of_gap {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : AnalyticGap A c) : ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  have e1 : Matrix.toEuclideanCLM (n := Site l) (𝕜 := ℂ) A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  have e2 : (WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ (Site l)) = x := rfl
  rw [← rj_l2_sq, ← rj_l2_sq, e2] at h1
  rw [e1]
  have h2 : (l2n (A *ᵥ x.ofLp)) ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp h2

/-- Column sums of squares are at most the squared operator norm. -/
private theorem rj_col_sq (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, ‖A z x‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := rj_mulVec_le A (Pi.single x 1)
  have h1 : l2n (Pi.single x (1 : ℂ)) = 1 := by simp
  rw [h1, mul_one] at h
  have e : A *ᵥ Pi.single x 1 = fun z => A z x := by
    funext z
    simp [mulVec_single]
  rw [e] at h
  rw [← rj_l2_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- An entry is at most the operator norm. -/
private theorem rj_entry_le (A : Matrix (Site l) (Site l) ℂ) (a b : Site l) : ‖A a b‖ ≤ ‖A‖ := by
  have h1 : ‖A a b‖ ^ 2 ≤ ∑ z, ‖A z b‖ ^ 2 :=
    Finset.single_le_sum (f := fun z => ‖A z b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (h1.trans (rj_col_sq A b))

/-- The identity has operator norm at most `1`. -/
private theorem rj_one_le : ‖(1 : Matrix (Site l) (Site l) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by simp

/-- `‖Q‖ ≤ t < 1` gives that `1 − Q` is a unit with `‖(1 − Q)⁻¹‖ ≤ 1/(1 − t)`. -/
private theorem rj_inv_le {Q : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hQ : ‖Q‖ ≤ t) (ht : t < 1) :
    IsUnit (1 - Q) ∧ ‖Ring.inverse (1 - Q)‖ ≤ 1 / (1 - t) := by
  have hQ1 : ‖Q‖ < 1 := hQ.trans_lt ht
  refine ⟨IsUnit.one_sub_of_norm_lt_one hQ1, ?_⟩
  have e : Ring.inverse (1 - Q) = ∑' n : ℕ, Q ^ n := by
    rw [NormedRing.inverse_one_sub Q hQ1]
    rfl
  rw [e]
  refine (tsum_geometric_le_of_norm_lt_one Q hQ1).trans ?_
  have h1 : 0 < 1 - t := by linarith
  have h2 : (1 - ‖Q‖)⁻¹ ≤ 1 / (1 - t) := by
    rw [one_div]
    exact inv_anti₀ h1 (by linarith)
  linarith [rj_one_le (l := l)]

/-! ### Matrices as operators on `ℂ^Λ` with the sup norm -/

/-- A matrix as a real-linear operator on `ℂ^Λ`. -/
def rootJoint_op (M : Matrix (Site l) (Site l) ℂ) : (Site l → ℂ) →L[ℝ] (Site l → ℂ) :=
  LinearMap.toContinuousLinearMap ((Matrix.mulVecLin M).restrictScalars ℝ)

private theorem rj_op_apply (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    rootJoint_op M v = M *ᵥ v := rfl

private theorem rj_op_mul (M N : Matrix (Site l) (Site l) ℂ) :
    rootJoint_op (M * N) = rootJoint_op M * rootJoint_op N := by
  ext1 v
  change (M * N) *ᵥ v = M *ᵥ (N *ᵥ v)
  rw [mulVec_mulVec]

private theorem rj_op_one : rootJoint_op (1 : Matrix (Site l) (Site l) ℂ) = 1 := by
  ext1 v
  rw [rj_op_apply, one_mulVec]
  rfl

private theorem rj_op_sub (M N : Matrix (Site l) (Site l) ℂ) :
    rootJoint_op (M - N) = rootJoint_op M - rootJoint_op N := by
  ext1 v
  change (M - N) *ᵥ v = M *ᵥ v - N *ᵥ v
  rw [sub_mulVec]

/-- A unit matrix gives a unit operator, with the inverse matrix as inverse. -/
private theorem rj_op_unit {M : Matrix (Site l) (Site l) ℂ} (h : IsUnit M.det) :
    IsUnit (rootJoint_op M) ∧ Ring.inverse (rootJoint_op M) = rootJoint_op M⁻¹ := by
  have h1 : rootJoint_op M * rootJoint_op M⁻¹ = 1 := by
    rw [← rj_op_mul, mul_nonsing_inv _ h, rj_op_one]
  have h2 : rootJoint_op M⁻¹ * rootJoint_op M = 1 := by
    rw [← rj_op_mul, nonsing_inv_mul _ h, rj_op_one]
  let u : ((Site l → ℂ) →L[ℝ] (Site l → ℂ))ˣ := ⟨rootJoint_op M, rootJoint_op M⁻¹, h1, h2⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [show rootJoint_op M = (u : (Site l → ℂ) →L[ℝ] (Site l → ℂ)) from rfl, Ring.inverse_unit]
  rfl

/-- Entries at most `B` give sup-norm operator norm at most `L² B`. -/
private theorem rj_op_le (M : Matrix (Site l) (Site l) ℂ) {B : ℝ} (hM : ∀ a b, ‖M a b‖ ≤ B) :
    ‖rootJoint_op M‖ ≤ Fintype.card (Site l) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hM 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  rw [rj_op_apply]
  simp only [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y, ‖M x y * w y‖ ≤ ∑ _y : Site l, B * ‖w‖ := Finset.sum_le_sum fun y _ => by
        rw [norm_mul]
        exact mul_le_mul (hM x y) (norm_le_pi_norm w y) (norm_nonneg _) hB
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- `v ↦ diag v`, acting by pointwise multiplication. -/
def rootJoint_dg : (Site l → ℂ) →L[ℝ] ((Site l → ℂ) →L[ℝ] (Site l → ℂ)) :=
  ContinuousLinearMap.mul ℝ (Site l → ℂ)

private theorem rj_Dg_apply (v w : Site l → ℂ) : rootJoint_dg v w = v * w := rfl

private theorem rj_Dg_norm : ‖(rootJoint_dg : (Site l → ℂ) →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_mul_le _ _

private theorem rj_op_diag (v : Site l → ℂ) : rootJoint_op (diagonal v) = rootJoint_dg v := by
  ext1 w
  funext x
  rw [rj_op_apply, mulVec_diagonal, rj_Dg_apply, Pi.mul_apply]

private theorem rj_single_norm (x : Site l) : ‖(Pi.single x (1 : ℂ) : Site l → ℂ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => by
    by_cases h : y = x
    · subst h
      simp
    · simp [h]

/-- The diagonal `A ↦ (A e_x)_x` of an operator. -/
def rootJoint_diag : ((Site l → ℂ) →L[ℝ] (Site l → ℂ)) →L[ℝ] (Site l → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun A x => A (Pi.single x 1) x
      map_add' := fun A B => rfl
      map_smul' := fun c A => rfl } 1
    (fun A => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => by
      rw [one_mul]
      change ‖A (Pi.single x 1) x‖ ≤ ‖A‖
      refine (norm_le_pi_norm _ x).trans ?_
      calc ‖A (Pi.single x 1)‖ ≤ ‖A‖ * ‖(Pi.single x (1 : ℂ) : Site l → ℂ)‖ := A.le_opNorm _
        _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (rj_single_norm x) (norm_nonneg _)
        _ = ‖A‖ := mul_one _)

private theorem rj_dE_apply (A : (Site l → ℂ) →L[ℝ] (Site l → ℂ)) (x : Site l) :
    rootJoint_diag A x = A (Pi.single x 1) x := rfl

private theorem rj_dE_norm : ‖(rootJoint_diag : ((Site l → ℂ) →L[ℝ] (Site l → ℂ)) →L[ℝ] _)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem rj_dE_op (M : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    rootJoint_diag (rootJoint_op M) x = M x x := by
  rw [rj_dE_apply, rj_op_apply, mulVec_single_one]
  rfl

/-- The entry `A ↦ (A e_b)_a` of an operator. -/
def rootJoint_entry (a b : Site l) : ((Site l → ℂ) →L[ℝ] (Site l → ℂ)) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.apply ℝ (Site l → ℂ) (Pi.single b 1))

private theorem rj_ent_op (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    rootJoint_entry a b (rootJoint_op M) = M a b := by
  simp [rootJoint_entry, rj_op_apply, mulVec_single]

private theorem rj_ent_norm (a b : Site l) : ‖rootJoint_entry a b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  change ‖A (Pi.single b 1) a‖ ≤ 1 * ‖A‖
  refine (norm_le_pi_norm _ a).trans ?_
  calc ‖A (Pi.single b 1)‖ ≤ ‖A‖ * ‖(Pi.single b (1 : ℂ) : Site l → ℂ)‖ := A.le_opNorm _
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (rj_single_norm b) (norm_nonneg _)
    _ = 1 * ‖A‖ := by ring

/-! ### Bilinear maps on operators -/

set_option hygiene false in
local notation "𝔸" => (Site l → ℂ) →L[ℝ] (Site l → ℂ)

set_option hygiene false in
local notation "𝕏" => (Site l → ℝ) × ℝ

/-- `(T, A) ↦ (h ↦ T h * A)`. -/
def rootJoint_mulRight : (𝕏 →L[ℝ] 𝔸) →L[ℝ] 𝔸 →L[ℝ] (𝕏 →L[ℝ] 𝔸) :=
  ((ContinuousLinearMap.compL ℝ 𝕏 𝔸 𝔸).comp (ContinuousLinearMap.mul ℝ 𝔸).flip).flip

/-- `(A, T) ↦ (h ↦ A * T h)`. -/
def rootJoint_mulLeft : 𝔸 →L[ℝ] (𝕏 →L[ℝ] 𝔸) →L[ℝ] (𝕏 →L[ℝ] 𝔸) :=
  (ContinuousLinearMap.compL ℝ 𝕏 𝔸 𝔸).comp (ContinuousLinearMap.mul ℝ 𝔸)

/-- `(A, T) ↦ (h ↦ A (T h))`. -/
def rootJoint_comp : 𝔸 →L[ℝ] (𝕏 →L[ℝ] (Site l → ℂ)) →L[ℝ] (𝕏 →L[ℝ] (Site l → ℂ)) :=
  ContinuousLinearMap.compL ℝ 𝕏 (Site l → ℂ) (Site l → ℂ)

/-- `T ↦ (h ↦ diag (T h))`. -/
def rootJoint_compDg : (𝕏 →L[ℝ] (Site l → ℂ)) →L[ℝ] (𝕏 →L[ℝ] 𝔸) :=
  ContinuousLinearMap.compL ℝ 𝕏 (Site l → ℂ) 𝔸 rootJoint_dg

/-- `T ↦ (v ↦ diagonal of T(diag v))`. -/
def rootJoint_sandOp : (𝔸 →L[ℝ] 𝔸) →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.compL ℝ (Site l → ℂ) 𝔸 (Site l → ℂ) rootJoint_diag).comp
    ((ContinuousLinearMap.compL ℝ (Site l → ℂ) 𝔸 𝔸).flip rootJoint_dg)

/-- `(A, B) ↦ (v ↦ diagonal of A diag(v) B)`. -/
def rootJoint_sand : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.compL ℝ 𝔸 (𝔸 →L[ℝ] 𝔸) 𝔸 rootJoint_sandOp).comp
    (ContinuousLinearMap.mulLeftRight ℝ 𝔸)

/-- The potential part `(Z, s) ↦ Z`, read as a complex vector. -/
def rootJoint_incl : 𝕏 →L[ℝ] (Site l → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h x => ((h.1 x : ℝ) : ℂ)
      map_add' := fun h k => by
        funext x
        simp
      map_smul' := fun c h => by
        funext x
        simp [Complex.real_smul] } 1
    (fun h => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => by
      rw [one_mul]
      change ‖((h.1 x : ℝ) : ℂ)‖ ≤ ‖h‖
      rw [Complex.norm_real]
      exact (norm_le_pi_norm h.1 x).trans (norm_fst_le h))

/-- `w ↦ (h ↦ h_s w)`. -/
def rootJoint_timeSmul : (Site l → ℂ) →L[ℝ] (𝕏 →L[ℝ] (Site l → ℂ)) :=
  StrongDual.smulRightL ℝ 𝕏 (Site l → ℂ) (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ)

/-- `c ↦ (h ↦ −c h_s)`. -/
def rootJoint_dBeta : ℝ →L[ℝ] (𝕏 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip (-ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ)

private theorem rj_jz_apply (h : 𝕏) (x : Site l) : rootJoint_incl h x = ((h.1 x : ℝ) : ℂ) := rfl

private theorem rj_Sb_apply (c : ℝ) (h : 𝕏) : rootJoint_dBeta (l := l) c h = -(c * h.2) := by
  simp [rootJoint_dBeta]

private theorem rj_le_one_mul {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hb0 : 0 ≤ b) : a * b ≤ 1 := by
  nlinarith

private theorem rj_mulA_norm : ‖ContinuousLinearMap.mul ℝ 𝔸‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_mul_le _ _

private theorem rj_B1_norm : ‖rootJoint_mulRight (l := l)‖ ≤ 1 := by
  rw [rootJoint_mulRight, ContinuousLinearMap.opNorm_flip]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact rj_le_one_mul (ContinuousLinearMap.norm_compL_le _ _ _ _) rj_mulA_norm (norm_nonneg _)

private theorem rj_B2_norm : ‖rootJoint_mulLeft (l := l)‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (rj_le_one_mul (ContinuousLinearMap.norm_compL_le _ _ _ _) rj_mulA_norm (norm_nonneg _))

private theorem rj_Bc_norm : ‖rootJoint_comp (l := l)‖ ≤ 1 :=
  ContinuousLinearMap.norm_compL_le _ _ _ _

private theorem rj_Cd_norm : ‖rootJoint_compDg (l := l)‖ ≤ 1 :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (rj_le_one_mul (ContinuousLinearMap.norm_compL_le _ _ _ _) rj_Dg_norm (norm_nonneg _))

private theorem rj_compL_apply_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) : ‖ContinuousLinearMap.compL ℝ E F G L‖ ≤ ‖L‖ := by
  have h1 := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.compL ℝ E F G) L
  have h2 := ContinuousLinearMap.norm_compL_le ℝ E F G
  nlinarith [norm_nonneg L]

private theorem rj_Φ_norm : ‖rootJoint_sandOp (l := l)‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (rj_le_one_mul
    ((rj_compL_apply_le _).trans rj_dE_norm) ?_ (norm_nonneg _))
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact rj_le_one_mul (ContinuousLinearMap.norm_compL_le _ _ _ _) rj_Dg_norm (norm_nonneg _)

private theorem rj_Sand_norm : ‖rootJoint_sand (l := l)‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (rj_le_one_mul
    ((rj_compL_apply_le _).trans rj_Φ_norm) (ContinuousLinearMap.opNorm_mulLeftRight_le _ _)
    (norm_nonneg _))

private theorem rj_jz_norm : ‖rootJoint_incl (l := l)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem rj_sR_norm : ‖rootJoint_timeSmul (l := l)‖ ≤ 1 := by
  rw [rootJoint_timeSmul, ContinuousLinearMap.norm_smulRightL]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    rw [one_mul]
    exact norm_snd_le h

private theorem rj_Sb_norm : ‖rootJoint_dBeta (l := l)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [rj_Sb_apply, norm_neg, norm_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_snd_le h) (norm_nonneg _)

private theorem rj_lsmul_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_lsmul_le

/-- For symmetric `G`, `Q = β G ∘ G` acts as `β` times the sandwich `v ↦ diag (G diag(v) G)`. -/
private theorem rj_Sand_sym {G : Matrix (Site l) (Site l) ℂ} (hsym : ∀ x z, G z x = G x z)
    (β : ℝ) :
    rootJoint_op (analyticQ G β) = β • rootJoint_sand (rootJoint_op G) (rootJoint_op G) := by
  ext1 v
  funext x
  change (analyticQ G β *ᵥ v) x = β • (G *ᵥ (v * (G *ᵥ Pi.single x 1))) x
  rw [mulVec_single_one]
  simp only [mulVec, dotProduct, analyticQ, of_apply, Pi.mul_apply, col_apply, Finset.smul_sum,
    Complex.real_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hsym x z]
  ring

/-! ### One level of the derivative bounds -/

/-- The sandwich `S = diag (G diag(·) G)`. -/
def rootJoint_S (G : 𝕏 → 𝔸) (p : 𝕏) : 𝔸 := rootJoint_sand (G p) (G p)

/-- `Q = β S`. -/
def rootJoint_Q (βf : 𝕏 → ℝ) (G : 𝕏 → 𝔸) (p : 𝕏) : 𝔸 := βf p • rootJoint_S G p

/-- `u(h) = h_Z + h_s β ν`. -/
def rootJoint_u (βf : 𝕏 → ℝ) (f : 𝕏 → (Site l → ℂ)) (p : 𝕏) : 𝕏 →L[ℝ] (Site l → ℂ) :=
  rootJoint_incl + rootJoint_timeSmul (βf p • f p)

/-- The derivative `−R S u` of the root field. -/
def rootJoint_Dnu (βf : 𝕏 → ℝ) (f : 𝕏 → (Site l → ℂ)) (G Rf : 𝕏 → 𝔸) (p : 𝕏) :
    𝕏 →L[ℝ] (Site l → ℂ) :=
  -(rootJoint_comp (Rf p * rootJoint_S G p) (rootJoint_u βf f p))

/-- The derivative `−G diag(u − β Dν) G` of the resolvent. -/
def rootJoint_DG (βf : 𝕏 → ℝ) (f : 𝕏 → (Site l → ℂ)) (G Rf : 𝕏 → 𝔸) (p : 𝕏) : 𝕏 →L[ℝ] 𝔸 :=
  -(rootJoint_mulLeft (G p) (rootJoint_mulRight
    (rootJoint_compDg (rootJoint_u βf f p - βf p • rootJoint_Dnu βf f G Rf p)) (G p)))

/-- The derivative `R (DQ) R` of `R = (1 − Q)⁻¹`. -/
def rootJoint_DR (U : Set 𝕏) (βf : 𝕏 → ℝ) (G Rf : 𝕏 → 𝔸) (p : 𝕏) : 𝕏 →L[ℝ] 𝔸 :=
  rootJoint_mulLeft (Rf p) (rootJoint_mulRight (fderivWithin ℝ (rootJoint_Q βf G) U p) (Rf p))

/-- From bounds of orders `≤ n` with exponent `e` to bounds of orders `≤ n + 1` with exponent
`26 e + 56`, for `β`, the root field, the resolvent and `R`. -/
private theorem rj_level {U : Set 𝕏} {K : ℝ} (hU : IsOpen U) (hK : 8 ≤ K) {βf : 𝕏 → ℝ}
    {f : 𝕏 → (Site l → ℂ)} {G Rf : 𝕏 → 𝔸}
    (hβD : ∀ p ∈ U, fderiv ℝ βf p = rootJoint_dBeta (βf p))
    (hfD : ∀ p ∈ U, fderiv ℝ f p = rootJoint_Dnu βf f G Rf p)
    (hGD : ∀ p ∈ U, fderiv ℝ G p = rootJoint_DG βf f G Rf p)
    (hRD : ∀ p ∈ U, fderiv ℝ Rf p = rootJoint_DR U βf G Rf p) {n e : ℕ} (hn : n ≤ 2)
    (hβ : rootJoint_bnd U K βf n e) (hf : rootJoint_bnd U K f n e) (hG : rootJoint_bnd U K G n e)
    (hR : rootJoint_bnd U K Rf n e) :
    rootJoint_bnd U K βf (n + 1) (26 * e + 56) ∧ rootJoint_bnd U K f (n + 1) (26 * e + 56) ∧
      rootJoint_bnd U K G (n + 1) (26 * e + 56) ∧ rootJoint_bnd U K Rf (n + 1) (26 * e + 56) := by
  have hK1 : 1 ≤ K := by linarith
  have hK2 : 2 ≤ K := by linarith
  have hn3 : n ≤ 3 := by omega
  have hn13 : n + 1 ≤ 3 := by omega
  have hKp : ∀ m : ℕ, (1 : ℝ) ≤ K ^ m := fun m => one_le_pow₀ hK1
  have hS : rootJoint_bnd U K (rootJoint_S G) n (2 * e + 2) :=
    rjb_mono hK1 (rjb_bil (E := 𝔸) (F := 𝔸) (G := 𝔸) hU hK rootJoint_sand
      (rj_Sand_norm.trans hK1) hn3
      hG hG) (by omega)
  have hRS : rootJoint_bnd U K (fun p => Rf p * rootJoint_S G p) n (3 * e + 4) :=
    rjb_mono hK1 (rjb_bil (E := 𝔸) (F := 𝔸) (G := 𝔸) hU hK (ContinuousLinearMap.mul ℝ 𝔸)
      (rj_mulA_norm.trans hK1) hn3 hR hS) (by omega)
  have hbf : rootJoint_bnd U K (fun p => βf p • f p) n (2 * e + 2) :=
    rjb_mono hK1 (rjb_bil (E := ℝ) (F := (Site l → ℂ)) (G := (Site l → ℂ)) hU hK
      (ContinuousLinearMap.lsmul ℝ ℝ) (rj_lsmul_norm.trans hK1) hn3 hβ hf) (by omega)
  have hsR := rjb_clm (E := (Site l → ℂ)) (F := (𝕏 →L[ℝ] (Site l → ℂ))) hU rootJoint_timeSmul
    rj_sR_norm hbf
  have hjz : rootJoint_bnd U K (fun _ => (rootJoint_incl : 𝕏 →L[ℝ] (Site l → ℂ))) n (2 * e + 2) :=
    rjb_const _ (rj_jz_norm.trans (hKp _)) (by linarith [hKp (2 * e + 2)])
  have hu : rootJoint_bnd U K (rootJoint_u βf f) n (2 * e + 3) := rjb_add hU hK2 hjz hsR
  have hDf : rootJoint_bnd U K (rootJoint_Dnu βf f G Rf) n (5 * e + 9) :=
    rjb_mono hK1 (rjb_neg hU (rjb_bil (E := 𝔸) (F := (𝕏 →L[ℝ] (Site l → ℂ)))
      (G := (𝕏 →L[ℝ] (Site l → ℂ))) hU hK rootJoint_comp (rj_Bc_norm.trans hK1) hn3 hRS hu))
      (by omega)
  have hf' : rootJoint_bnd U K f (n + 1) (5 * e + 9) :=
    rjb_succ hU (rjb_le (rjb_mono hK1 hf (by omega)) (Nat.zero_le _)) hf.1 hDf hfD
  have hbD : rootJoint_bnd U K (fun p => βf p • rootJoint_Dnu βf f G Rf p) n (6 * e + 11) :=
    rjb_mono hK1 (rjb_bil (E := ℝ) (F := (𝕏 →L[ℝ] (Site l → ℂ)))
      (G := (𝕏 →L[ℝ] (Site l → ℂ))) hU hK (ContinuousLinearMap.lsmul ℝ ℝ)
      (rj_lsmul_norm.trans hK1) hn3 hβ hDf) (by omega)
  have hsub := rjb_sub hU hK2 (rjb_mono hK1 hu (by omega : 2 * e + 3 ≤ 6 * e + 11)) hbD
  have hDP := rjb_clm (E := (𝕏 →L[ℝ] (Site l → ℂ))) (F := (𝕏 →L[ℝ] 𝔸)) hU rootJoint_compDg
    rj_Cd_norm hsub
  have hB1 := rjb_bil (E := (𝕏 →L[ℝ] 𝔸)) (F := 𝔸) (G := (𝕏 →L[ℝ] 𝔸)) hU hK rootJoint_mulRight
    (rj_B1_norm.trans hK1) hn3 hDP hG
  have hDG : rootJoint_bnd U K (rootJoint_DG βf f G Rf) n (8 * e + 16) :=
    rjb_mono hK1 (rjb_neg hU (rjb_bil (E := 𝔸) (F := (𝕏 →L[ℝ] 𝔸)) (G := (𝕏 →L[ℝ] 𝔸)) hU hK
      rootJoint_mulLeft (rj_B2_norm.trans hK1) hn3 hG hB1)) (by omega)
  have hG' : rootJoint_bnd U K G (n + 1) (8 * e + 16) :=
    rjb_succ hU (rjb_le (rjb_mono hK1 hG (by omega)) (Nat.zero_le _)) hG.1 hDG hGD
  have hβ' : rootJoint_bnd U K βf (n + 1) e :=
    rjb_succ hU (rjb_le hβ (Nat.zero_le _)) hβ.1
      (rjb_clm (E := ℝ) (F := (𝕏 →L[ℝ] ℝ)) hU rootJoint_dBeta rj_Sb_norm hβ) hβD
  have hS' : rootJoint_bnd U K (rootJoint_S G) (n + 1) (16 * e + 34) :=
    rjb_mono hK1 (rjb_bil (E := 𝔸) (F := 𝔸) (G := 𝔸) hU hK rootJoint_sand
      (rj_Sand_norm.trans hK1) hn13
      hG' hG') (by omega)
  have hQ' : rootJoint_bnd U K (rootJoint_Q βf G) (n + 1) (24 * e + 52) :=
    rjb_mono hK1 (rjb_bil (E := ℝ) (F := 𝔸) (G := 𝔸) hU hK (ContinuousLinearMap.lsmul ℝ ℝ)
      (rj_lsmul_norm.trans hK1) hn13 (rjb_mono hK1 hβ' (by omega : e ≤ 8 * e + 16)) hS')
      (by omega)
  have hDQ := rjb_fderiv hU hQ'
  have hB1' := rjb_bil (E := (𝕏 →L[ℝ] 𝔸)) (F := 𝔸) (G := (𝕏 →L[ℝ] 𝔸)) hU hK rootJoint_mulRight
    (rj_B1_norm.trans hK1) hn3 hDQ hR
  have hDR : rootJoint_bnd U K (rootJoint_DR U βf G Rf) n (26 * e + 56) :=
    rjb_mono hK1 (rjb_bil (E := 𝔸) (F := (𝕏 →L[ℝ] 𝔸)) (G := (𝕏 →L[ℝ] 𝔸)) hU hK rootJoint_mulLeft
      (rj_B2_norm.trans hK1) hn3 hR hB1') (by omega)
  have hR' : rootJoint_bnd U K Rf (n + 1) (26 * e + 56) :=
    rjb_succ hU (rjb_le (rjb_mono hK1 hR (by omega)) (Nat.zero_le _)) hR.1 hDR hRD
  exact ⟨rjb_mono hK1 hβ' (by omega), rjb_mono hK1 hf' (by omega), rjb_mono hK1 hG' (by omega),
    hR'⟩

/-! ### The state near a capped gapped point -/

omit [NeZero l] in
private theorem rj_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
private theorem rj_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

private theorem rj_op_add (M N : Matrix (Site l) (Site l) ℂ) :
    rootJoint_op (M + N) = rootJoint_op M + rootJoint_op N := by
  ext1 v
  change (M + N) *ᵥ v = M *ᵥ v + N *ᵥ v
  rw [add_mulVec]

/-- The pencil as an operator: `H₀ − E + diag (Z − β w)`. -/
private theorem rj_pencil_op (H0 : Matrix (Site l) (Site l) ℂ) (p : 𝕏) (E b : ℝ)
    (w : Site l → ℂ) :
    rootJoint_op (fieldPencil (respHam' H0 p.1) E b w) =
      rootJoint_op (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        rootJoint_dg (rootJoint_incl p - b • w) := by
  have e : fieldPencil (respHam' H0 p.1) E b w = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (rootJoint_incl p - b • w) := by
    ext i j
    simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply]
    split_ifs with hij
    · subst hij
      simp [rj_jz_apply, Complex.real_smul]
      ring
    · simp
  rw [e, rj_op_add, rj_op_diag]

/-- `exp 2 ≤ 9`. -/
private theorem rj_exp_two : Real.exp 2 ≤ 9 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_pos 1]

/-- At a point of the domain with gap `(1 + q)/2` and `−1/2 ≤ s ≤ 2 + log V`: the root field is the
diagonal of the symmetric resolvent, the pencil is invertible, `0 < β ≤ 3`, `|G_ab| ≤ 3V`, and
`1 − Q` is invertible with entries of the inverse at most `2/(1 − q)`. -/
private theorem rj_pt {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ V q : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hV : 1 ≤ V) (hγV : 1 / γ ≤ V) (hq0 : 0 ≤ q) (hq : q < 1) {p : 𝕏}
    (hp1 : -1 / 2 ≤ p.2) (hp2 : p.2 ≤ 2 + Real.log V) (hmem : p ∈ rootDomain' H0 E γ)
    (hgap : AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) ((1 + q) / 2)) :
    (∀ x, rootField' H0 E γ p x = stateG' H0 E γ p x x) ∧
      IsUnit (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)).det ∧
      (∀ x z, stateG' H0 E γ p z x = stateG' H0 E γ p x z) ∧
      0 < remVar γ p.2 ∧ remVar γ p.2 ≤ 3 ∧ (∀ a b, ‖stateG' H0 E γ p a b‖ ≤ 3 * V) ∧
      IsUnit (1 - analyticQ (stateG' H0 E γ p) (remVar γ p.2)).det ∧
      ∀ a b, ‖(1 - analyticQ (stateG' H0 E γ p) (remVar γ p.2))⁻¹ a b‖ ≤ 2 / (1 - q) := by
  obtain ⟨ν', q', hroot⟩ := hmem
  have hfe := (rootField_eq' hH hroot hγ).2
  have hGe : stateG' H0 E γ p =
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p))⁻¹ := rfl
  have hdet :
      IsUnit (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)).det := by
    rw [hfe]
    exact hroot.1.1
  have hdiag : ∀ x, rootField' H0 E γ p x = stateG' H0 E γ p x x := by
    intro x
    rw [hGe, hfe]
    exact hroot.1.2.1 x
  have hsym : ∀ x z, stateG' H0 E γ p z x = stateG' H0 E γ p x z := by
    intro x z
    rw [hGe]
    exact root_resolvent_symm (rj_herm hH p.1) (rj_real hH p.1) hdet x z
  set β := remVar γ p.2 with hβdef
  set G := stateG' H0 E γ p with hGdef
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hβ3 : β ≤ 3 := by
    have h1 : Real.exp (-p.2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.exp_one_lt_d9
    have h3 : β = γ * Real.exp (-p.2) := rfl
    rw [h3]
    calc γ * Real.exp (-p.2) ≤ 1 * Real.exp 1 :=
          mul_le_mul hγ1 h1 (Real.exp_pos _).le zero_le_one
      _ ≤ 3 := by linarith
  have hq2 : 0 ≤ (1 + q) / 2 := by linarith
  have hQn : ‖analyticQ G β‖ ≤ (1 + q) / 2 := rj_norm_of_gap hq2 hgap
  have hinvβ : 1 / β ≤ 9 * V ^ 2 := by
    have h3 : β = γ * Real.exp (-p.2) := rfl
    have h4 : 1 / β = (1 / γ) * Real.exp p.2 := by
      rw [h3, one_div, mul_inv, ← Real.exp_neg, neg_neg, one_div]
    have h5 : Real.exp p.2 ≤ 9 * V := by
      calc Real.exp p.2 ≤ Real.exp (2 + Real.log V) := Real.exp_le_exp.2 hp2
        _ = Real.exp 2 * V := by rw [Real.exp_add, Real.exp_log (by linarith)]
        _ ≤ 9 * V := by gcongr; exact rj_exp_two
    rw [h4]
    calc 1 / γ * Real.exp p.2 ≤ V * (9 * V) :=
          mul_le_mul hγV h5 (Real.exp_pos _).le (by linarith)
      _ = 9 * V ^ 2 := by ring
  have hGab : ∀ a b, ‖G a b‖ ≤ 3 * V := by
    intro a b
    have h1 : ‖analyticQ G β a b‖ ≤ 1 := (rj_entry_le _ a b).trans (hQn.trans (by linarith))
    have h2 : ‖analyticQ G β a b‖ = β * ‖G a b‖ ^ 2 := by
      simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ0]
    rw [h2] at h1
    have h3 : ‖G a b‖ ^ 2 ≤ (3 * V) ^ 2 := by
      have h4 : ‖G a b‖ ^ 2 ≤ 1 / β := by
        rw [le_div_iff₀ hβ0]
        linarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp h3
  obtain ⟨hu, hRn⟩ := rj_inv_le hQn (by linarith : (1 + q) / 2 < 1)
  have hdetQ : IsUnit (1 - analyticQ G β).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨hdiag, hdet, hsym, hβ0, hβ3, hGab, hdetQ, fun a b => ?_⟩
  rw [Matrix.nonsing_inv_eq_ringInverse]
  refine (rj_entry_le _ a b).trans (hRn.trans (le_of_eq ?_))
  have h1 : 1 - q ≠ 0 := by linarith
  have h2 : (2 : ℝ) - (1 + q) = 1 - q := by ring
  field_simp
  rw [h2, div_self h1]

/-! ### Derivatives of the root field, the resolvent and `R` -/

omit [NeZero l] in
/-- Solving `w = −S (y − β w)` when `R (1 − β S) = 1`. -/
private theorem rj_solve {S R : 𝔸} {β : ℝ} (hR : R * (1 - β • S) = 1) {w y : Site l → ℂ}
    (hw : w = -S (y - β • w)) : w = -((R * S) y) := by
  have h1 : (1 - β • S) w = -S y := by
    change w - β • S w = -S y
    nth_rewrite 1 [hw]
    rw [map_sub, map_smul]
    abel
  calc w = (R * (1 - β • S)) w := by rw [hR]; rfl
    _ = R ((1 - β • S) w) := rfl
    _ = -((R * S) y) := by rw [h1, map_neg]; rfl

omit [NeZero l] in
private theorem rj_vec (z w f : Site l → ℂ) (β t : ℝ) :
    z - (β • w + (-(β * t)) • f) = (z + t • (β • f)) - β • w := by
  module

/-- Smoothness on `U` and the derivative identities of `β`, the root field `ν`, the resolvent
`G` (as an operator) and `R = (1 − β S)⁻¹`, where the pencil and `1 − β S` are invertible and
`ν = diag G` on `U`. -/
private theorem rj_derivs {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {U : Set 𝕏} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (rootField' H0 E γ) U)
    (hdet : ∀ p ∈ U,
      IsUnit (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)).det)
    (hdiag : ∀ p ∈ U, ∀ x, rootField' H0 E γ p x = stateG' H0 E γ p x x)
    (hRu : ∀ p ∈ U, IsUnit (1 - rootJoint_Q (fun p : 𝕏 => remVar γ p.2)
      (fun p => rootJoint_op (stateG' H0 E γ p)) p)) :
    ContDiffOn ℝ ∞ (fun p => rootJoint_op (stateG' H0 E γ p)) U ∧
      ContDiffOn ℝ ∞ (fun p => Ring.inverse (1 - rootJoint_Q (fun p : 𝕏 => remVar γ p.2)
        (fun p => rootJoint_op (stateG' H0 E γ p)) p)) U ∧
      (∀ p ∈ U, fderiv ℝ (fun p : 𝕏 => remVar γ p.2) p = rootJoint_dBeta (remVar γ p.2)) ∧
      (∀ p ∈ U, fderiv ℝ (rootField' H0 E γ) p = rootJoint_Dnu (fun p : 𝕏 => remVar γ p.2)
        (rootField' H0 E γ) (fun p => rootJoint_op (stateG' H0 E γ p))
        (fun p => Ring.inverse (1 - rootJoint_Q (fun p : 𝕏 => remVar γ p.2)
          (fun p => rootJoint_op (stateG' H0 E γ p)) p)) p) ∧
      (∀ p ∈ U, fderiv ℝ (fun p => rootJoint_op (stateG' H0 E γ p)) p =
        rootJoint_DG (fun p : 𝕏 => remVar γ p.2)
        (rootField' H0 E γ) (fun p => rootJoint_op (stateG' H0 E γ p))
        (fun p => Ring.inverse (1 - rootJoint_Q (fun p : 𝕏 => remVar γ p.2)
          (fun p => rootJoint_op (stateG' H0 E γ p)) p)) p) ∧
      (∀ p ∈ U, fderiv ℝ (fun p => Ring.inverse (1 - rootJoint_Q (fun p : 𝕏 => remVar γ p.2)
          (fun p => rootJoint_op (stateG' H0 E γ p)) p)) p =
        rootJoint_DR U (fun p : 𝕏 => remVar γ p.2)
        (fun p => rootJoint_op (stateG' H0 E γ p))
        (fun p => Ring.inverse (1 - rootJoint_Q (fun p : 𝕏 => remVar γ p.2)
          (fun p => rootJoint_op (stateG' H0 E γ p)) p)) p) := by
  set βf : 𝕏 → ℝ := fun p => remVar γ p.2 with hβfdef
  set f := rootField' H0 E γ with hfdef
  set Gop : 𝕏 → 𝔸 := fun p => rootJoint_op (stateG' H0 E γ p) with hGopdef
  set Rf : 𝕏 → 𝔸 := fun p => Ring.inverse (1 - rootJoint_Q βf Gop p) with hRfdef
  set C0 : 𝔸 := rootJoint_op (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) with hC0
  set Pop : 𝕏 → 𝔸 := fun p => C0 + rootJoint_dg (rootJoint_incl p - βf p • f p) with hPopdef
  have hβs : ContDiff ℝ ∞ βf :=
    show ContDiff ℝ ∞ (fun p : 𝕏 => γ * Real.exp (-p.2)) from
      contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hPs : ContDiffOn ℝ ∞ Pop U := by
    have h1 : ContDiffOn ℝ ∞ (fun p => rootJoint_incl p - βf p • f p) U :=
      (rootJoint_incl.contDiff.contDiffOn.sub (hβs.contDiffOn.smul hf))
    have h2 := h1.continuousLinearMap_comp (rootJoint_dg (l := l))
    exact contDiffOn_const.add h2
  have hPu : ∀ p ∈ U, IsUnit (Pop p) ∧ Gop p = Ring.inverse (Pop p) := by
    intro p hp
    obtain ⟨h1, h2⟩ := rj_op_unit (hdet p hp)
    rw [rj_pencil_op] at h1 h2
    exact ⟨h1, h2.symm⟩
  have hGs : ContDiffOn ℝ ∞ Gop U := by
    intro p hp
    obtain ⟨hu, he⟩ := hPu p hp
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (Pop p) := by
      have := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
      rwa [IsUnit.unit_spec] at this
    exact (h1.comp_contDiffWithinAt p (hPs p hp)).congr (fun y hy => (hPu y hy).2) he
  have hQs : ContDiffOn ℝ ∞ (rootJoint_Q βf Gop) U := by
    have h2 := (hGs.continuousLinearMap_comp (rootJoint_sand (l := l))).clm_apply hGs
    exact hβs.contDiffOn.smul h2
  have hRs : ContDiffOn ℝ ∞ Rf U := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (1 - rootJoint_Q βf Gop p) := by
      have := contDiffAt_ringInverse ℝ (n := ∞) (hRu p hp).unit
      rwa [IsUnit.unit_spec] at this
    exact h1.comp_contDiffWithinAt p ((contDiffOn_const.sub hQs) p hp)
  have hβD : ∀ p, HasFDerivAt βf (rootJoint_dBeta (βf p)) p := by
    intro p
    have h1 := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    have h2 := h1.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h => ?_
    rw [rj_Sb_apply]
    simp [βf, remVar]
  have hfd : ∀ p ∈ U, HasFDerivAt f (fderiv ℝ f p) p := fun p hp =>
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hPD : ∀ p ∈ U, HasFDerivAt Pop (rootJoint_dg.comp (rootJoint_incl - (βf p • fderiv ℝ f p +
      (rootJoint_dBeta (βf p)).smulRight (f p)))) p := fun p hp =>
    (rootJoint_dg.hasFDerivAt.comp p
      (rootJoint_incl.hasFDerivAt.sub ((hβD p).smul (hfd p hp)))).const_add C0
  have hGD : ∀ p ∈ U, HasFDerivAt Gop ((-ContinuousLinearMap.mulLeftRight ℝ 𝔸 (Gop p) (Gop p)).comp
      (rootJoint_dg.comp (rootJoint_incl -
        (βf p • fderiv ℝ f p + (rootJoint_dBeta (βf p)).smulRight (f p))))) p := by
    intro p hp
    obtain ⟨hu, he⟩ := hPu p hp
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
    have e : ((hu.unit⁻¹ : 𝔸ˣ) : 𝔸) = Gop p := by rw [← Ring.inverse_unit, IsUnit.unit_spec, he]
    rw [e, IsUnit.unit_spec] at h0
    exact (h0.comp p (hPD p hp)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun y hy => (hPu y hy).2)
  have hfD : ∀ p ∈ U, fderiv ℝ f p = rootJoint_Dnu βf f Gop Rf p := by
    intro p hp
    have h1 := (rootJoint_diag.hasFDerivAt.comp p (hGD p hp)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun y hy =>
        funext fun x => (hdiag y hy x).trans (rj_dE_op _ x).symm)
    have hD := (hfd p hp).unique h1
    have hR : Rf p * (1 - βf p • rootJoint_S Gop p) = 1 := Ring.inverse_mul_cancel _ (hRu p hp)
    refine ContinuousLinearMap.ext fun h => ?_
    refine rj_solve hR ?_
    conv_lhs => rw [hD]
    change rootJoint_diag (-(Gop p * rootJoint_dg (rootJoint_incl h -
        (βf p • fderiv ℝ f p h + rootJoint_dBeta (βf p) h • f p)) * Gop p)) =
      -rootJoint_diag (Gop p * rootJoint_dg (rootJoint_u βf f p h - βf p • fderiv ℝ f p h) *
        Gop p)
    rw [map_neg, rj_Sb_apply, rj_vec]
    rfl
  have hGD' : ∀ p ∈ U, fderiv ℝ Gop p = rootJoint_DG βf f Gop Rf p := by
    intro p hp
    rw [(hGD p hp).fderiv]
    refine ContinuousLinearMap.ext fun h => ?_
    change -(Gop p * rootJoint_dg (rootJoint_incl h -
        (βf p • fderiv ℝ f p h + rootJoint_dBeta (βf p) h • f p)) * Gop p) =
      -(Gop p * (rootJoint_dg (rootJoint_u βf f p h - βf p • rootJoint_Dnu βf f Gop Rf p h) *
        Gop p))
    rw [← hfD p hp, rj_Sb_apply, rj_vec, mul_assoc]
    rfl
  have hRD : ∀ p ∈ U, fderiv ℝ Rf p = rootJoint_DR U βf Gop Rf p := by
    intro p hp
    have hQd : HasFDerivAt (rootJoint_Q βf Gop) (fderiv ℝ (rootJoint_Q βf Gop) p) p :=
      ((hQs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hu := hRu p hp
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
    have e : ((hu.unit⁻¹ : 𝔸ˣ) : 𝔸) = Rf p := by rw [← Ring.inverse_unit, IsUnit.unit_spec]
    rw [e, IsUnit.unit_spec] at h0
    have h1 := h0.comp p (hQd.const_sub (1 : 𝔸))
    have h1' : HasFDerivAt Rf ((-ContinuousLinearMap.mulLeftRight ℝ 𝔸 (Rf p) (Rf p)).comp
        (-fderiv ℝ (rootJoint_Q βf Gop) p)) p := h1
    rw [h1'.fderiv, rootJoint_DR, fderivWithin_of_isOpen hU hp]
    refine ContinuousLinearMap.ext fun h => ?_
    change -(Rf p * (-fderiv ℝ (rootJoint_Q βf Gop) p h) * Rf p) =
      Rf p * (fderiv ℝ (rootJoint_Q βf Gop) p h * Rf p)
    rw [mul_neg, neg_mul, neg_neg, mul_assoc]
  exact ⟨hGs, hRs, fun p _ => (hβD p).fderiv, hfD, hGD', hRD⟩

/-! ### Assembly -/

/-- On the open product ball of radius `2c V^{−a₀}` around a capped gapped point, the root field
and the resolvent (as an operator) are smooth with derivatives of orders `≤ 3` at most
`(16 V²/(1 − q))^{56944}`. -/
private theorem rj_main (q : ℝ) (hq : q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ →
      γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V →
      IsGappedRoot (respHam' H0 Z) E (remVar γ s) q ν →
      (∀ a, ‖ν a‖ + 1 / (ν a).im ≤ V) → ∀ (Z' : Site l → ℝ) (s' : ℝ),
      ‖Z' - Z‖ ≤ c * V ^ (-a₀) → |s' - s| ≤ c * V ^ (-a₀) →
      ∃ U : Set ((Site l → ℝ) × ℝ), IsOpen U ∧ (Z', s') ∈ U ∧
        rootJoint_bnd U (16 * V ^ 2 / (1 - q)) (rootField' H0 E γ) 3 56944 ∧
        rootJoint_bnd U (16 * V ^ 2 / (1 - q)) (fun p => rootJoint_op (stateG' H0 E γ p)) 3
          56944 := by
  obtain ⟨c₁, hc₁, a₁, hcont⟩ := rootField_continuation' q hq aH
  refine ⟨min c₁ 1 / 4, by positivity, max a₁ 0, ?_⟩
  intro l _ H0 E γ V s Z ν hB hE hγ hγ1 hV hγV hl hs hsV hroot hcap Z' s' hZ' hs'
  have hq0 : 0 ≤ q := hroot.2.1
  have h1q : 0 < 1 - q := by linarith
  have hVa : V ^ (-max a₁ 0) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hV (neg_nonpos.2 (le_max_right _ _))
  have hVa' : V ^ (-max a₁ 0) ≤ V ^ (-a₁) :=
    Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg (le_max_left _ _))
  have hVp : 0 < V ^ (-max a₁ 0) := Real.rpow_pos_of_pos (by linarith) _
  set r := min c₁ 1 / 4 * V ^ (-max a₁ 0) with hr
  have hr0 : 0 < r := by positivity
  have hmin1 : min c₁ 1 ≤ 1 := min_le_right _ _
  have hminc : min c₁ 1 ≤ c₁ := min_le_left _ _
  have hr4 : r ≤ 1 / 4 := by
    rw [hr]
    have := mul_le_mul (div_le_div_of_nonneg_right hmin1 (by norm_num : (0 : ℝ) ≤ 4)) hVa hVp.le
      (by norm_num)
    linarith
  have hr2 : 2 * r ≤ c₁ * V ^ (-a₁) := by
    rw [hr]
    have h1 : min c₁ 1 / 4 * V ^ (-max a₁ 0) ≤ c₁ / 4 * V ^ (-a₁) :=
      mul_le_mul (div_le_div_of_nonneg_right hminc (by norm_num)) hVa' hVp.le (by positivity)
    have h2 : 0 ≤ c₁ * V ^ (-a₁) := by positivity
    linarith
  set U : Set ((Site l → ℝ) × ℝ) := Metric.ball (Z, s) (2 * r) with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hpU : ∀ p ∈ U, ‖p.1 - Z‖ < 2 * r ∧ |p.2 - s| < 2 * r := by
    intro p hp
    rw [hUdef, Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hp
    exact hp
  have hmemU : (Z', s') ∈ U := by
    rw [hUdef, Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]
    exact ⟨by linarith, by linarith⟩
  have hfacts : ∀ p ∈ U, p ∈ rootDomain' H0 E γ ∧
      ((∀ x, rootField' H0 E γ p x = stateG' H0 E γ p x x) ∧
      IsUnit (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)).det ∧
      (∀ x z, stateG' H0 E γ p z x = stateG' H0 E γ p x z) ∧
      0 < remVar γ p.2 ∧ remVar γ p.2 ≤ 3 ∧ (∀ a b, ‖stateG' H0 E γ p a b‖ ≤ 3 * V) ∧
      IsUnit (1 - analyticQ (stateG' H0 E γ p) (remVar γ p.2)).det ∧
      ∀ a b, ‖(1 - analyticQ (stateG' H0 E γ p) (remVar γ p.2))⁻¹ a b‖ ≤ 2 / (1 - q)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hpU p hp
    obtain ⟨hm, hg⟩ := hcont l H0 E γ V s Z ν hB hE hγ hγ1 hV hγV hl hs hsV hroot hcap p.1 p.2
      (by linarith) (by linarith)
    have hp1 : -1 / 2 ≤ p.2 := by
      have := (abs_lt.mp h2).1
      linarith
    have hp2 : p.2 ≤ 2 + Real.log V := by
      have := (abs_lt.mp h2).2
      linarith
    exact ⟨hm, rj_pt hB.1 hγ hγ1 hV hγV hq0 hq hp1 hp2 hm hg⟩
  have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
    have e : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
    rw [e]
    exact hl
  set K := 16 * V ^ 2 / (1 - q) with hKdef
  have hK16 : 16 * V ^ 2 ≤ K := by
    rw [hKdef, le_div_iff₀ h1q]
    nlinarith [sq_nonneg V]
  have hV2 : V ≤ V ^ 2 := by nlinarith
  have hK8 : 8 ≤ K := by nlinarith
  have hKR : V * (2 / (1 - q)) ≤ K := by
    rw [hKdef, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) h1q.le
  set βf : (Site l → ℝ) × ℝ → ℝ := fun p => remVar γ p.2 with hβfdef
  set Gop : (Site l → ℝ) × ℝ → ((Site l → ℂ) →L[ℝ] (Site l → ℂ)) :=
    fun p => rootJoint_op (stateG' H0 E γ p) with hGopdef
  have hQop : ∀ p ∈ U, 1 - rootJoint_Q βf Gop p =
      rootJoint_op (1 - analyticQ (stateG' H0 E γ p) (remVar γ p.2)) := by
    intro p hp
    have hsym := (hfacts p hp).2.2.2.1
    rw [rj_op_sub, rj_op_one, rj_Sand_sym hsym]
    rfl
  have hRu : ∀ p ∈ U, IsUnit (1 - rootJoint_Q βf Gop p) ∧ Ring.inverse (1 - rootJoint_Q βf Gop p) =
      rootJoint_op (1 - analyticQ (stateG' H0 E γ p) (remVar γ p.2))⁻¹ := by
    intro p hp
    rw [hQop p hp]
    exact rj_op_unit (hfacts p hp).2.2.2.2.2.2.2.1
  have hfs : ContDiffOn ℝ ∞ (rootField' H0 E γ) U :=
    ((rootField_smooth' E γ hγ).1 H0 hB.1).2.mono fun p hp => (hfacts p hp).1
  obtain ⟨hGs, hRs, hβD, hfD, hGD, hRD⟩ := rj_derivs hU hfs (fun p hp => (hfacts p hp).2.2.1)
    (fun p hp => (hfacts p hp).2.1) (fun p hp => (hRu p hp).1)
  have hβs : ContDiff ℝ ∞ βf :=
    show ContDiff ℝ ∞ (fun p : (Site l → ℝ) × ℝ => γ * Real.exp (-p.2)) from
      contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hz : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (Site l → ℝ) × ℝ → F},
      ContDiffOn ℝ ∞ g U → (∀ p ∈ U, ‖g p‖ ≤ K) → rootJoint_bnd U K g 0 1 := by
    intro F _ _ g hg hb
    refine ⟨hg, fun p hp i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [norm_iteratedFDerivWithin_zero, pow_one]
    exact hb p hp
  have h0β : rootJoint_bnd U K βf 0 1 := hz hβs.contDiffOn fun p hp => by
    have h := (hfacts p hp).2.2.2.2
    rw [Real.norm_eq_abs, abs_of_pos h.1]
    linarith
  have h0f : rootJoint_bnd U K (rootField' H0 E γ) 0 1 := hz hfs fun p hp => by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun x => ?_
    rw [(hfacts p hp).2.1 x]
    exact ((hfacts p hp).2.2.2.2.2.2.1 x x).trans (by nlinarith)
  have h0G : rootJoint_bnd U K Gop 0 1 := hz hGs fun p hp => by
    refine (rj_op_le _ (hfacts p hp).2.2.2.2.2.2.1).trans ?_
    calc (Fintype.card (Site l) : ℝ) * (3 * V) ≤ V * (3 * V) := by gcongr
      _ ≤ K := by nlinarith
  have h0R : rootJoint_bnd U K (fun p => Ring.inverse (1 - rootJoint_Q βf Gop p)) 0 1 := by
    refine hz hRs fun p hp => ?_
    rw [(hRu p hp).2]
    refine (rj_op_le _ (hfacts p hp).2.2.2.2.2.2.2.2).trans ?_
    calc (Fintype.card (Site l) : ℝ) * (2 / (1 - q)) ≤ V * (2 / (1 - q)) := by gcongr
      _ ≤ K := hKR
  obtain ⟨b1, f1, g1, r1⟩ := rj_level hU hK8 hβD hfD hGD hRD (by norm_num) h0β h0f h0G h0R
  obtain ⟨b2, f2, g2, r2⟩ := rj_level hU hK8 hβD hfD hGD hRD (by norm_num) b1 f1 g1 r1
  obtain ⟨-, f3, g3, -⟩ := rj_level hU hK8 hβD hfD hGD hRD (by norm_num) b2 f2 g2 r2
  exact ⟨U, hU, hmemU, f3, g3⟩

/-- From the bounds on an open set to the conclusion of the joint derivative bounds. -/
private theorem rj_final {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set 𝕏}
    {g : 𝕏 → F} {x : 𝕏} (hU : IsOpen U) (hx : x ∈ U) {V q : ℝ}
    (hg : rootJoint_bnd U (16 * V ^ 2 / (1 - q)) g 3 56944) :
    ContDiffAt ℝ 3 g x ∧ ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i g x‖ ≤ (16 / (1 - q)) ^ 56944 * V ^ (113888 : ℝ) := by
  refine ⟨(hg.1.contDiffAt (hU.mem_nhds hx)).of_le (by simp), fun i hi => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hU hx]
  refine (hg.2 x hx i (Finset.mem_Icc.mp hi).2).trans (le_of_eq ?_)
  rw [show (113888 : ℝ) = ((113888 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show 16 * V ^ 2 / (1 - q) = 16 / (1 - q) * V ^ 2 by ring, mul_pow, ← pow_mul]

end Joint

/-- Joint derivative bounds of the root field for `H₀ + diag Z` (§9.1.3): at a
capped gapped state, on the product ball of radius `c V^{−a₀}` the root field is `C³` in
`(Z, s)` and its derivatives of orders 1–3 are at most `C V^{a₂}`. -/
theorem rootField_jointDeriv_le' (q : ℝ) (hq : q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ →
      γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V →
      IsGappedRoot (respHam' H0 Z) E (remVar γ s) q ν →
      (∀ a, ‖ν a‖ + 1 / (ν a).im ≤ V) → ∀ (Z' : Site l → ℝ) (s' : ℝ),
      ‖Z' - Z‖ ≤ c * V ^ (-a₀) → |s' - s| ≤ c * V ^ (-a₀) →
      ContDiffAt ℝ 3 (rootField' H0 E γ) (Z', s') ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (rootField' H0 E γ) (Z', s')‖ ≤ C * V ^ a₂ := by
  obtain ⟨c, hc, a₀, h⟩ := rj_main q hq aH
  refine ⟨c, hc, a₀, 113888, (16 / (1 - q)) ^ 56944, ?_⟩
  intro l _ H0 E γ V s Z ν hB hE hγ hγ1 hV hγV hl hs hsV hroot hcap Z' s' hZ' hs'
  obtain ⟨U, hU, hmem, hf, -⟩ :=
    h l H0 E γ V s Z ν hB hE hγ hγ1 hV hγV hl hs hsV hroot hcap Z' s' hZ' hs'
  exact rj_final hU hmem hf

/-- Joint derivative bounds of the resolvent entries for `H₀ + diag Z` (§9.1.3): at
a capped gapped state, on the product ball of radius `c V^{−a₀}` every entry `G_ab` is `C³` in
`(Z, s)` and its derivatives of orders 1–3 are at most `C V^{a₂}`. -/
theorem stateG_jointDeriv_le' (q : ℝ) (hq : q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ →
      γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V →
      IsGappedRoot (respHam' H0 Z) E (remVar γ s) q ν →
      (∀ a, ‖ν a‖ + 1 / (ν a).im ≤ V) → ∀ (Z' : Site l → ℝ) (s' : ℝ),
      ‖Z' - Z‖ ≤ c * V ^ (-a₀) → |s' - s| ≤ c * V ^ (-a₀) → ∀ a b : Site l,
      ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p a b) (Z', s') ∧
        ∀ i ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ i (fun p => stateG' H0 E γ p a b) (Z', s')‖ ≤ C * V ^ a₂ := by
  obtain ⟨c, hc, a₀, h⟩ := rj_main q hq aH
  refine ⟨c, hc, a₀, 113888, (16 / (1 - q)) ^ 56944, ?_⟩
  intro l _ H0 E γ V s Z ν hB hE hγ hγ1 hV hγV hl hs hsV hroot hcap Z' s' hZ' hs' a b
  obtain ⟨U, hU, hmem, -, hG⟩ :=
    h l H0 E γ V s Z ν hB hE hγ hγ1 hV hγV hl hs hsV hroot hcap Z' s' hZ' hs'
  have hab := rjb_clm (E := (Site l → ℂ) →L[ℝ] (Site l → ℂ)) (F := ℂ) hU (rootJoint_entry a b)
    (rj_ent_norm a b) hG
  have e : (fun p => rootJoint_entry a b (rootJoint_op (stateG' H0 E γ p))) =
      fun p => stateG' H0 E γ p a b :=
    funext fun p => rj_ent_op _ a b
  rw [e] at hab
  exact rj_final hU hmem hab

variable {l : ℕ} [NeZero l]

/-- A joint cap of a functional of the state on the product ball of radius `r` around `(Z, s)`:
`C³` at every `(Z', s')` with `‖Z' − Z‖ ≤ r`, `|s' − s| ≤ r`, derivatives of orders 1–3 at
most `K`. -/
def JointCap (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ) (s r K : ℝ) : Prop :=
  ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ r → |s' - s| ≤ r →
    ContDiffAt ℝ 3 F (Z', s') ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F (Z', s')‖ ≤ K

/-- A capped gapped point at time `s` (§9.1.3): `(Z, s)` lies in the root domain of
`H₀ + diag Z`, `‖Q‖ ≤ q` and the field cap `V` holds. Every guard set of §5 for `H₀` lies inside
this set. -/
def CappedPt (H0 : Matrix (Site l) (Site l) ℂ) (E γ q V : ℝ) (Z : Site l → ℝ) (s : ℝ) : Prop :=
  (Z, s) ∈ rootDomain' H0 E γ ∧ OpNormLe (analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s)) q ∧
    FieldCap (stateData' H0 E γ (Z, s)) V

/-! ### Slices and the mean value theorem along time -/

omit [NeZero l] in
/-- The iterated derivatives of `F` along an affine map `y ↦ L y + c` are those of `F` composed
with `L`. -/
private theorem rj_iter_affine {Y X E' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F : X → E') (L : Y →L[ℝ] X) (c : X) (y : Y) (hF : ContDiffAt ℝ 3 F (L y + c)) {i : ℕ}
    (hi : i ≤ 3) :
    iteratedFDeriv ℝ i (fun y => F (L y + c)) y =
      (iteratedFDeriv ℝ i F (L y + c)).compContinuousLinearMap fun _ => L := by
  set Fc : X → E' := fun x => F (x + c) with hFcdef
  have hFc : ContDiffAt ℝ 3 Fc (L y) := hF.comp (L y) (contDiffAt_id.add contDiffAt_const)
  obtain ⟨u, hu, hFu⟩ := hFc.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hvo, hyv⟩ := mem_nhds_iff.mp hu
  have hFv : ContDiffOn ℝ 3 Fc v := hFu.mono hvu
  have hpre : IsOpen (L ⁻¹' v) := hvo.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hFv hvo.uniqueDiffOn hpre.uniqueDiffOn hyv
    (i := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hpre (show y ∈ L ⁻¹' v from hyv),
    iteratedFDerivWithin_of_isOpen i hvo hyv] at h1
  have h2 : iteratedFDeriv ℝ i Fc (L y) = iteratedFDeriv ℝ i F (L y + c) :=
    iteratedFDeriv_comp_add_right i c (L y)
  rw [← h2]
  exact h1

omit [NeZero l] in
/-- Along an affine map with a linear part of norm at most `1`, the iterated derivatives of
order at most `3` are bounded by those of `F`, and the composition is `C³`. -/
private theorem rj_affine_le {Y X E' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F : X → E') (L : Y →L[ℝ] X) (hL : ‖L‖ ≤ 1) (c : X) (y : Y)
    (hF : ContDiffAt ℝ 3 F (L y + c)) :
    ContDiffAt ℝ 3 (fun y => F (L y + c)) y ∧ ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i (fun y => F (L y + c)) y‖ ≤ ‖iteratedFDeriv ℝ i F (L y + c)‖ := by
  refine ⟨hF.comp y (L.contDiff.contDiffAt.add contDiffAt_const), fun i hi => ?_⟩
  rw [rj_iter_affine F L c y hF hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _j : Fin i, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc _ ≤ ‖iteratedFDeriv ℝ i F (L y + c)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _

omit [NeZero l] in
/-- The mean value theorem along time: if `Φ` is differentiable at `(Z, t)` with
`‖DΦ(Z, t)‖ ≤ K` for `t ∈ [s, s + Δ]`, then `‖Φ(Z, s + Δ) − Φ(Z, s)‖ ≤ KΔ`. -/
private theorem rj_time_mvt {Y E' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (Φ : Y × ℝ → E') (Z : Y) (s Δ K : ℝ)
    (hΔ : 0 ≤ Δ) (hd : ∀ t ∈ Set.Icc s (s + Δ), DifferentiableAt ℝ Φ (Z, t))
    (hK : ∀ t ∈ Set.Icc s (s + Δ), ‖fderiv ℝ Φ (Z, t)‖ ≤ K) :
    ‖Φ (Z, s + Δ) - Φ (Z, s)‖ ≤ K * Δ := by
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((Z, t) : Y × ℝ)) ((0, 1) : Y × ℝ) t :=
    fun t => (hasDerivAt_const t Z).prodMk (hasDerivAt_id t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => Φ (Z, t))
    (f' := fun t => fderiv ℝ Φ (Z, t) ((0, 1) : Y × ℝ)) (C := K)
    (fun t ht => ((hd t ht).hasFDerivAt.comp_hasDerivAt t (hpath t)).hasDerivWithinAt)
    (fun t ht => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖((0, 1) : Y × ℝ)‖ = 1 := by simp
      rw [h1, mul_one]
      exact hK t (Set.Ico_subset_Icc_self ht)) (s + Δ) ⟨by linarith, le_rfl⟩
  simpa using h

open scoped Classical in
/-- The unit vector `e_y` (classical decidable equality) has sup norm at most `1`. -/
private theorem rj_single_le_cl {ι : Type*} [Fintype ι] (y : ι) :
    ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  by_cases h : x = y
  · subst h
    simp
  · simp [h]

/-- The unit vector `e_y` has sup norm at most `1`. -/
private theorem rj_single_le (y : Site l) : ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  by_cases h : x = y
  · subst h
    simp
  · simp [h]

/-- One step from a joint cap of radius `r` at `(Z, s)`: for `0 ≤ Δ ≤ r` and `ρ ≤ r`, the caps of
orders 1–3 in `Z` on `closedBall Z ρ` at time `s + Δ`, the time Taylor bound, the Laplacian and
gradient increments over `[s, s + Δ]`, and the caps at `Z` at time `s`. -/
theorem jointCap_step (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ) (s r K Δ ρ : ℝ)
    (hF : JointCap F Z s r K) (hΔ : 0 ≤ Δ) (hΔr : Δ ≤ r) (hρ : ρ ≤ r) :
    Anderson2D.Grid.DerivCap (fun Z' => F (Z', s + Δ)) Z ρ K ∧
      |F (Z, s + Δ) - F (Z, s) - Δ * deriv (fun t => F (Z, t)) s| ≤ K * Δ ^ 2 ∧
      |laplacianAt (fun Z' => F (Z', s + Δ)) Z - laplacianAt (fun Z' => F (Z', s)) Z| ≤
        (Fintype.card (Site l) : ℝ) * K * Δ ∧
      (∀ y, |fderiv ℝ (fun Z' => F (Z', s + Δ)) Z (Pi.single y 1) -
          fderiv ℝ (fun Z' => F (Z', s)) Z (Pi.single y 1)| ≤ K * Δ) ∧
      Anderson2D.Grid.DerivCap (fun Z' => F (Z', s)) Z 0 K := by
  have hr0 : 0 ≤ r := hΔ.trans hΔr
  set inl := ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ with hinldef
  have hinl : ‖inl‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ
  have eZ : ∀ t : ℝ, (fun Z' : Site l → ℝ => F (Z', t)) =
      fun Z' => F (inl Z' + ((0 : Site l → ℝ), t)) := fun t => by
    funext Z'
    simp [inl]
  have ept : ∀ (Z' : Site l → ℝ) (t : ℝ), inl Z' + ((0 : Site l → ℝ), t) = (Z', t) :=
    fun Z' t => by simp [inl]
  -- the slices of the cap at time `t`
  have hsl : ∀ (Z' : Site l → ℝ) (t : ℝ), ‖Z' - Z‖ ≤ r → |t - s| ≤ r →
      ContDiffAt ℝ 3 (fun Z'' => F (Z'', t)) Z' ∧ ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (fun Z'' => F (Z'', t)) Z'‖ ≤ K := by
    intro Z' t h1 h2
    obtain ⟨hc, hb⟩ := hF Z' t h1 h2
    rw [← ept Z' t] at hc hb
    obtain ⟨h3, h4⟩ := rj_affine_le F inl hinl ((0 : Site l → ℝ), t) Z' hc
    rw [eZ t]
    exact ⟨h3, fun i hi => (h4 i (Finset.mem_Icc.mp hi).2).trans (hb i hi)⟩
  -- the cap along the time segment at `Z`
  have hcen : ∀ t ∈ Set.Icc s (s + Δ), ContDiffAt ℝ 3 F (Z, t) ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F (Z, t)‖ ≤ K := fun t ht =>
    hF Z t (by rw [sub_self, norm_zero]; exact hr0)
      (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  have hK2 : ∀ t ∈ Set.Icc s (s + Δ), ‖fderiv ℝ (fderiv ℝ F) (Z, t)‖ ≤ K := fun t ht => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hcen t ht).2 2 (by simp)
  have hK3 : ∀ t ∈ Set.Icc s (s + Δ), ‖fderiv ℝ (iteratedFDeriv ℝ 2 F) (Z, t)‖ ≤ K :=
    fun t ht => by
      rw [norm_fderiv_iteratedFDeriv]
      exact (hcen t ht).2 3 (by simp)
  have hd1 : ∀ t ∈ Set.Icc s (s + Δ), DifferentiableAt ℝ (fderiv ℝ F) (Z, t) := fun t ht =>
    ((hcen t ht).1.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hd2 : ∀ t ∈ Set.Icc s (s + Δ), DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) (Z, t) :=
    fun t ht =>
      ((hcen t ht).1.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt
        (by norm_num)
  -- increments of the first and second derivatives along the segment
  have hinc1 : ∀ t ∈ Set.Icc s (s + Δ),
      ‖fderiv ℝ F (Z, t) - fderiv ℝ F (Z, s)‖ ≤ K * (t - s) := fun t ht => by
    have hsub : Set.Icc s (s + (t - s)) ⊆ Set.Icc s (s + Δ) := fun u hu =>
      ⟨hu.1, by linarith [hu.2, ht.2]⟩
    have h := rj_time_mvt (fderiv ℝ F) Z s (t - s) K (by linarith [ht.1])
      (fun u hu => hd1 u (hsub hu)) (fun u hu => hK2 u (hsub hu))
    rwa [add_sub_cancel] at h
  have hinc2 : ‖iteratedFDeriv ℝ 2 F (Z, s + Δ) - iteratedFDeriv ℝ 2 F (Z, s)‖ ≤ K * Δ :=
    rj_time_mvt (iteratedFDeriv ℝ 2 F) Z s Δ K hΔ hd2 hK3
  have hs0 : s ∈ Set.Icc s (s + Δ) := ⟨le_rfl, by linarith⟩
  have hs1 : s + Δ ∈ Set.Icc s (s + Δ) := ⟨by linarith, le_rfl⟩
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((Z, t) : (Site l → ℝ) × ℝ))
      (((0 : Site l → ℝ), (1 : ℝ))) t :=
    fun t => (hasDerivAt_const t Z).prodMk (hasDerivAt_id t)
  have hderF : ∀ t ∈ Set.Icc s (s + Δ), HasDerivAt (fun t => F (Z, t))
      (fderiv ℝ F (Z, t) ((0 : Site l → ℝ), (1 : ℝ))) t := fun t ht =>
    ((hcen t ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hgradZ : ∀ t ∈ Set.Icc s (s + Δ), ∀ y : Site l,
      fderiv ℝ (fun Z' => F (Z', t)) Z (Pi.single y 1) =
        fderiv ℝ F (Z, t) (inl (Pi.single y 1)) := fun t ht y => by
    have hdF : HasFDerivAt F (fderiv ℝ F (Z, t)) (inl Z + ((0 : Site l → ℝ), t)) := by
      rw [ept Z t]
      exact ((hcen t ht).1.differentiableAt (by norm_num)).hasFDerivAt
    have h := hdF.comp Z (inl.hasFDerivAt.add_const ((0 : Site l → ℝ), t))
    rw [eZ t]
    exact congrArg (fun L => L (Pi.single y 1)) h.fderiv
  have hlap : ∀ t ∈ Set.Icc s (s + Δ), ∀ v : Site l → ℝ,
      iteratedFDeriv ℝ 2 (fun Z' => F (Z', t)) Z (fun _ => v) =
        iteratedFDeriv ℝ 2 F (Z, t) (fun _ => inl v) := fun t ht v => by
    have hc := (hcen t ht).1
    rw [← ept Z t] at hc
    rw [eZ t, rj_iter_affine F inl ((0 : Site l → ℝ), t) Z hc (by norm_num), ept Z t,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hinl1 : ∀ v : Site l → ℝ, ‖v‖ ≤ 1 → ‖inl v‖ ≤ 1 := fun v hv =>
    (inl.le_opNorm _).trans (by
      calc ‖inl‖ * ‖v‖ ≤ 1 * 1 := mul_le_mul hinl hv (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hterm : ∀ v : Site l → ℝ, ‖v‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 (fun Z' => F (Z', s + Δ)) Z (fun _ => v) -
        iteratedFDeriv ℝ 2 (fun Z' => F (Z', s)) Z (fun _ => v)| ≤ K * Δ := fun v hv => by
    rw [hlap (s + Δ) hs1 v, hlap s hs0 v, ← sub_apply,
      ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hp : ∏ _j : Fin 2, ‖inl v‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (hinl1 v hv)
    calc _ ≤ K * Δ * 1 := mul_le_mul hinc2 hp (by positivity) (by
          linarith [(norm_nonneg _).trans hinc2])
      _ = K * Δ := mul_one _
  refine ⟨fun Z' hZ' => ?_, ?_, ?_, fun y => ?_, fun Z' hZ' => ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hZ'
    exact hsl Z' (s + Δ) (hZ'.trans hρ) (by rw [add_sub_cancel_left, abs_of_nonneg hΔ]; exact hΔr)
  · rw [(hderF s hs0).deriv]
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t => F (Z, t) - t * fderiv ℝ F (Z, s) ((0 : Site l → ℝ), (1 : ℝ)))
      (f' := fun t => fderiv ℝ F (Z, t) ((0 : Site l → ℝ), (1 : ℝ)) -
        fderiv ℝ F (Z, s) ((0 : Site l → ℝ), (1 : ℝ))) (C := K * Δ)
      (fun t ht => by
        have := (hderF t ht).sub ((hasDerivAt_id t).mul_const
          (fderiv ℝ F (Z, s) ((0 : Site l → ℝ), (1 : ℝ))))
        simp only [one_mul] at this
        exact this.hasDerivWithinAt)
      (fun t ht => by
        have ht' : t ∈ Set.Icc s (s + Δ) := Set.Ico_subset_Icc_self ht
        rw [← sub_apply]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have h1 : ‖(((0 : Site l → ℝ), (1 : ℝ)) : (Site l → ℝ) × ℝ)‖ = 1 := by simp
        rw [h1, mul_one]
        refine (hinc1 t ht').trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith [ht'.2]) ((norm_nonneg _).trans
          ((hcen s hs0).2 1 (by simp)))) (s + Δ) hs1
    rw [Real.norm_eq_abs] at h
    calc _ = |F (Z, s + Δ) - (s + Δ) * fderiv ℝ F (Z, s) ((0 : Site l → ℝ), (1 : ℝ)) -
          (F (Z, s) - s * fderiv ℝ F (Z, s) ((0 : Site l → ℝ), (1 : ℝ)))| := by ring_nf
      _ ≤ K * Δ * (s + Δ - s) := h
      _ = K * Δ ^ 2 := by ring
  · unfold laplacianAt
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _y : Site l, K * Δ := Finset.sum_le_sum fun y _ => hterm _ (rj_single_le_cl y)
      _ = (Fintype.card (Site l) : ℝ) * K * Δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · rw [hgradZ (s + Δ) hs1 y, hgradZ s hs0 y, ← sub_apply,
      ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h := hinc1 (s + Δ) hs1
    rw [add_sub_cancel_left] at h
    calc _ ≤ K * Δ * 1 := mul_le_mul h (hinl1 _ (rj_single_le y)) (norm_nonneg _) (by
          linarith [(norm_nonneg _).trans h])
      _ = K * Δ := mul_one _
  · rw [Metric.mem_closedBall, dist_eq_norm] at hZ'
    exact hsl Z' s (hZ'.trans hr0) (by rw [sub_self, abs_zero]; exact hr0)

/-! ### Grid steps -/

omit [NeZero l] in
/-- Grid times are nonnegative. -/
private theorem rj_time_nonneg {n : ℕ} (g : GridNodes n) (i : Fin (n + 1)) : 0 ≤ g.time i := by
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le i)

omit [NeZero l] in
/-- One grid step: `0 ≤ s_{k+1} − s_k ≤ δ_g` and `v_k ≤ s_{k+1} − s_k` for `0 < γ ≤ 1`. -/
private theorem rj_step {n : ℕ} (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ g.mesh ∧
      g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := by
  have hmesh0 : 0 ≤ g.mesh := Real.iSup_nonneg fun j =>
    sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ j))
  by_cases hk : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left hk.le]
      rfl
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      rfl
    have hsv : g.stepVarN γ k = remVar γ (g.time (Fin.castSucc ⟨k, hk⟩)) -
        remVar γ (g.time (Fin.succ ⟨k, hk⟩)) := by
      simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
    rw [e1, e2, hsv]
    set a := g.time (Fin.castSucc ⟨k, hk⟩)
    set b := g.time (Fin.succ ⟨k, hk⟩)
    have hab : a ≤ b := g.strictMono.monotone (Fin.castSucc_le_succ _)
    have ha : 0 ≤ a := rj_time_nonneg g _
    refine ⟨sub_nonneg.2 hab, ?_, ?_⟩
    · unfold GridNodes.mesh
      exact le_ciSup (f := fun j : Fin n => g.time j.succ - g.time j.castSucc)
        (Set.finite_range _).bddAbove ⟨k, hk⟩
    have hu1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hu0 : 0 < Real.exp (-a) := Real.exp_pos _
    have hw : 1 - Real.exp (-(b - a)) ≤ b - a := by
      have := Real.add_one_le_exp (-(b - a))
      linarith
    have hw0 : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hexp : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    unfold remVar
    rw [hexp]
    have h1 : γ * Real.exp (-a) ≤ 1 := by nlinarith
    have h2 : γ * Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 - Real.exp (-(b - a)) := by
      nlinarith
    nlinarith
  · have hk' : n ≤ k := not_lt.1 hk
    have e : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime, Nat.min_eq_right hk', Nat.min_eq_right (hk'.trans (Nat.le_succ k))]
    rw [e, sub_self]
    refine ⟨le_rfl, hmesh0, ?_⟩
    simp [GridNodes.stepVarN, hk]

/-- The grid form of joint caps (§9.1.3): if `F` has joint caps of radius `c V^{−a₀}`
and size `C V^{a₂}` (`V = L²`) at every guard point, then on a grid with mesh `N_g^{−(2A_F+10)}`
and `x² ≤ N_g`, at every node `k` and guard point `Z`: caps `N_g^{A_F}` of orders 1–3 on the step
ball at the next node, the time Taylor bound, the Laplacian and gradient increments, and the caps
at `Z` at the same node. -/
theorem derivCaps_grid (c a₀ a₂ C : ℝ) (hc : 0 < c) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (g : GridNodes n)
      (γ Ng x : ℝ) (guard : ℕ → Set (Site l → ℝ)) (F : ℝ → (Site l → ℝ) → ℝ),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → x ^ 2 ≤ Ng →
      (∀ k, ∀ Z ∈ guard k, JointCap (fun p => F p.2 p.1) Z (gridTime g k)
        (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂)) →
      ∀ k, ∀ Z ∈ guard k,
        Anderson2D.Grid.DerivCap (F (gridTime g (k + 1))) Z (Real.sqrt (g.stepVarN γ k) * x)
          (Ng ^ AF) ∧
        |F (gridTime g (k + 1)) Z - F (gridTime g k) Z -
            (gridTime g (k + 1) - gridTime g k) * deriv (fun s => F s Z) (gridTime g k)| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (F (gridTime g (k + 1))) Z - laplacianAt (F (gridTime g k)) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        (∀ y, |fderiv ℝ (F (gridTime g (k + 1))) Z (Pi.single y 1) -
            fderiv ℝ (F (gridTime g k)) Z (Pi.single y 1)| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) ∧
        Anderson2D.Grid.DerivCap (F (gridTime g k)) Z 0 (Ng ^ AF) := by
  refine ⟨max a₀ 0 + max a₂ 0 + 2, fun AF hAF => ⟨max 1 (max (1 / c) C), ?_⟩⟩
  intro l _ n g γ Ng x guard F hγ hγ1 hN0 hlN hmesh hx hcap k Z hZ
  set A0 := max a₀ 0 with hA0def
  set A2 := max a₂ 0 with hA2def
  have hA0 : 0 ≤ A0 := le_max_right _ _
  have hA2 : 0 ≤ A2 := le_max_right _ _
  have ha0 : a₀ ≤ A0 := le_max_left _ _
  have ha2 : a₂ ≤ A2 := le_max_left _ _
  have hNg1 : 1 ≤ Ng := (le_max_left _ _).trans hN0
  have hNg0 : 0 < Ng := by linarith
  have hcN : 1 / c ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0
  have hCN : C ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN0
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := by nlinarith
  have hV0 : 0 < V := by linarith
  have hexp : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → Ng ^ e₁ ≤ Ng ^ e₂ := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le hNg1 h
  obtain ⟨hΔ0, hΔm, hv⟩ := rj_step g γ hγ hγ1 k
  have hΔN : gridTime g (k + 1) - gridTime g k ≤ Ng ^ (-(2 * AF + 10)) := hΔm.trans hmesh
  -- the radius `c V^{−a₀}` is at least `N_g^{−(a₀⁺ + 1)}`
  have hr : Ng ^ (-(A0 + 1)) ≤ c * V ^ (-a₀) := by
    have h1 : Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := by
      rw [neg_add, Real.rpow_add hNg0, Real.rpow_neg_one]
    have h2 : Ng ^ (-A0) ≤ V ^ (-A0) := Real.rpow_le_rpow_of_nonpos hV0 hlN (by linarith)
    have h3 : V ^ (-A0) ≤ V ^ (-a₀) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h4 : Ng⁻¹ ≤ c := by
      rw [div_le_iff₀ hc] at hcN
      rw [inv_le_iff_one_le_mul₀ hNg0]
      linarith
    calc Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := h1
      _ ≤ V ^ (-a₀) * c := mul_le_mul (h2.trans h3) h4 (by positivity) (by positivity)
      _ = c * V ^ (-a₀) := mul_comm _ _
  have hΔr : gridTime g (k + 1) - gridTime g k ≤ c * V ^ (-a₀) :=
    hΔN.trans ((hexp _ _ (by linarith)).trans hr)
  have hρr : Real.sqrt (g.stepVarN γ k) * x ≤ c * V ^ (-a₀) := by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hx0).trans (by positivity)
    · have hxs : x ≤ Ng ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le hx
      have hvs : Real.sqrt (g.stepVarN γ k) ≤ Ng ^ (-(AF + 5)) := by
        calc Real.sqrt (g.stepVarN γ k) ≤ Real.sqrt (Ng ^ (-(2 * AF + 10))) :=
              Real.sqrt_le_sqrt (hv.trans hΔN)
          _ = Ng ^ (-(AF + 5)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNg0.le]
              ring_nf
      calc Real.sqrt (g.stepVarN γ k) * x ≤ Ng ^ (-(AF + 5)) * Ng ^ (1 / 2 : ℝ) :=
            mul_le_mul hvs hxs hx0.le (by positivity)
        _ = Ng ^ (-(AF + 5) + 1 / 2) := (Real.rpow_add hNg0 _ _).symm
        _ ≤ Ng ^ (-(A0 + 1)) := hexp _ _ (by linarith)
        _ ≤ c * V ^ (-a₀) := hr
  -- the cap `C V^{a₂}` is at most `N_g^{A_F}`, and `L² C V^{a₂} ≤ N_g^{A_F}`
  set K : ℝ := C * V ^ a₂ with hKdef
  have hVa : V ^ a₂ ≤ Ng ^ A2 :=
    (Real.rpow_le_rpow_of_exponent_le hV1 ha2).trans (Real.rpow_le_rpow hV0.le hlN hA2)
  have hK : K ≤ Ng ^ (A2 + 1) := by
    rcases le_or_gt C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)).trans (by positivity)
    · calc K ≤ Ng * Ng ^ A2 := mul_le_mul hCN hVa (by positivity) hNg0.le
        _ = Ng ^ (A2 + 1) := by rw [Real.rpow_add hNg0, Real.rpow_one, mul_comm]
  have hKAF : K ≤ Ng ^ AF := hK.trans (hexp _ _ (by linarith))
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    simp [Site, ZMod.card, hVdef]
    ring
  have hcK : (Fintype.card (Site l) : ℝ) * K ≤ Ng ^ AF := by
    rw [hcard]
    rcases le_or_gt K 0 with hK0 | hK0
    · exact (mul_nonpos_of_nonneg_of_nonpos hV0.le hK0).trans (by positivity)
    · calc V * K ≤ Ng * Ng ^ (A2 + 1) := mul_le_mul hlN hK hK0.le hNg0.le
        _ = Ng ^ (A2 + 2) := by
            rw [show A2 + 2 = 1 + (A2 + 1) by ring, Real.rpow_add hNg0 1 (A2 + 1),
              Real.rpow_one]
        _ ≤ Ng ^ AF := hexp _ _ (by linarith)
  obtain ⟨h1, h2, h3, h4, h5⟩ := jointCap_step (fun p => F p.2 p.1) Z (gridTime g k) _ K
    (gridTime g (k + 1) - gridTime g k) _ (hcap k Z hZ) hΔ0 hΔr hρr
  have es : gridTime g k + (gridTime g (k + 1) - gridTime g k) = gridTime g (k + 1) := by ring
  rw [es] at h1 h2 h3 h4
  refine ⟨fun Z' hZ' => ⟨(h1 Z' hZ').1, fun i hi => ((h1 Z' hZ').2 i hi).trans hKAF⟩, ?_, ?_,
    fun y => ?_, fun Z' hZ' => ⟨(h5 Z' hZ').1, fun i hi => ((h5 Z' hZ').2 i hi).trans hKAF⟩⟩
  · exact h2.trans (mul_le_mul_of_nonneg_right hKAF (sq_nonneg _))
  · exact h3.trans (mul_le_mul_of_nonneg_right hcK hΔ0)
  · exact (h4 y).trans (mul_le_mul_of_nonneg_right hKAF hΔ0)

/-- The derivative caps of a functional along the frozen run (§9.1.3): if
`F(H₀, s, Z)` has joint caps of radius `c V^{−a₀}` and size `C V^{a₂}` (`V = L²`) at every capped
gapped point with gap `q` of every base matrix with `‖H₀‖ ≤ V^{a_H}` at times `0 ≤ s ≤ p`, then
`F` has the derivative caps `N_g^{A_F}` of the run, for `A_F ≥ A_F⁰` and `N_g ≥ N₀`. -/
theorem flow_derivCap (gp : GuardPar) (aH c a₀ a₂ C : ℝ) (hc : 0 < c) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ)
      (F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ),
      GridSizes l r.γ r.g Ng r.x N0 AF D → r.gp = gp →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      (∀ (H0 : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ),
        BaseMat H0 aH ((l : ℝ) ^ 2) → 0 ≤ s → s ≤ pVol l →
        CappedPt H0 r.E r.γ gp.q ((l : ℝ) ^ 2) Z s →
        JointCap (fun p => F H0 p.2 p.1) Z s (c * ((l : ℝ) ^ 2) ^ (-a₀))
          (C * ((l : ℝ) ^ 2) ^ a₂)) →
      r.DerivCap Ng AF F := by
  obtain ⟨AF0, H⟩ := derivCaps_grid c a₀ a₂ C hc
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ r Ng D F hsz hgp hB hT hF => ?_⟩
  obtain ⟨hγ, hγ1, hγV, hN0, hlN, hmesh, -, -, hxN⟩ := hsz
  intro ω k Z hZ
  have hγ1' : 1 ≤ 1 / r.γ := by rw [le_div_iff₀ hγ]; linarith
  have hNg1 : 1 ≤ Ng := hγ1'.trans (hγV.trans hlN)
  have hmesh' : r.g.MeshCond Ng (2 * AF + 10) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have hcap : ∀ k, ∀ Z ∈ r.guard ω k, JointCap (fun p => F (r.H0 ω) p.2 p.1) Z (gridTime r.g k)
      (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂) := fun k Z hZ => by
    have hcp : CappedPt (r.H0 ω) r.E r.γ r.gp.q ((l : ℝ) ^ 2) Z (gridTime r.g k) :=
      ⟨hZ.1, hZ.2.1.1, hZ.2.2⟩
    rw [hgp] at hcp
    have h0 : 0 ≤ gridTime r.g k := rj_time_nonneg r.g _
    have hkn : gridTime r.g k ≤ gridTime r.g n :=
      r.g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right k n).trans (min_self n).ge))
    exact hF (r.H0 ω) (gridTime r.g k) Z (hB ω) h0 (hkn.trans hT) hcp
  obtain ⟨h1, h2, h3, -, -⟩ := H l n r.g r.γ Ng r.x (r.guard ω) (F (r.H0 ω)) hγ hγ1 hN0 hlN
    hmesh' hxN hcap k Z hZ
  exact ⟨h1, h2, h3⟩

/-- Every guard point of the run lies in the capped gapped set at its node. -/
theorem derivCaps_guard_capped {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (k : ℕ) (Z : Site l → ℝ)
    (hZ : Z ∈ r.guard ω k) :
    CappedPt (r.H0 ω) r.E r.γ r.gp.q ((l : ℝ) ^ 2) Z (gridTime r.g k) :=
  ⟨hZ.1, hZ.2.1.1, hZ.2.2⟩

end Anderson2D.Flow
