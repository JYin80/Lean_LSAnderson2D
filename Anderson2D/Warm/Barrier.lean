module

public import Anderson2D.Warm.Diagonal
public import Anderson2D.Grid.Param
public import Anderson2D.Grid.Frozen
public import Anderson2D.Grid.Trunc
public import Anderson2D.Grid.Taylor
public import Anderson2D.Grid.Dilation
public import Anderson2D.Grid.Azuma
public import Anderson2D.Flow.Generator
public import Anderson2D.Flow.GridStep
public import Anderson2D.Warm.HighTrace
public import Anderson2D.Grid.PolyStep
public import Anderson2D.Grid.CondMax

/-!
# The barrier for a Hermitian matrix field

The generic barrier theorem (8.13) on the node grid: a Hermitian matrix field with quadratic
noise and drift, pair noise and column bounds stays below `4L₁e^{H₀(t−i)}` up to the stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Warm

/-! ### Operator norms of matrices -/

section Norms
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
private theorem bar_matOpLe_iff (M : Matrix n n ℂ) (t : ℝ) : MatOpLe M t ↔ ‖M‖ ≤ |t| := by
  constructor
  · intro h; rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg t) fun u => ?_
    have h1 := h (WithLp.ofLp u); rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_abs,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa using h1
  · intro h u; have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 u)
    have h2 : ‖M‖ * ‖WithLp.toLp 2 u‖ ≤ |t| * ‖WithLp.toLp 2 u‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg _)
    have h3 := (h1.trans h2); have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h4; simpa using h4
private theorem bar_matOpLe_iff' (M : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) : MatOpLe M t ↔ ‖M‖ ≤ t := by
  rw [bar_matOpLe_iff, abs_of_nonneg ht]
private theorem bar_opLe2_iff {l : ℕ} [NeZero l] (M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
    {t : ℝ} (ht : 0 ≤ t) : OpLe2 M t ↔ ‖M‖ ≤ t := bar_matOpLe_iff' M ht
private theorem bar_entry_le (M : Matrix n n ℂ) (a c : n) : ‖M a c‖ ≤ ‖M‖ := by
  have h := (bar_matOpLe_iff M ‖M‖).2 (le_of_eq (abs_norm _).symm) (Pi.single c 1)
  have e : M *ᵥ Pi.single c 1 = fun a => M a c := by
    funext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [e] at h; have h1 : ∑ b, ‖(Pi.single c (1 : ℂ) : n → ℂ) b‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h1, mul_one] at h; have h2 : ‖M a c‖ ^ 2 ≤ ‖M‖ ^ 2 := (Finset.single_le_sum (f :=
    fun b => ‖M b c‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
private theorem bar_norm_le_entry (M : Matrix n n ℂ) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ a c, ‖M a c‖ ≤ m) : ‖M‖ ≤ Fintype.card n * m := by
  have hM : MatOpLe M (Fintype.card n * m) := by
    intro u; have h1 : ∀ a, ‖(M *ᵥ u) a‖ ≤ m * ∑ c, ‖u c‖ := by
      intro a; simp only [Matrix.mulVec, dotProduct]; refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h a c) (norm_nonneg _)
    have h2 : (∑ c, ‖u c‖) ^ 2 ≤ Fintype.card n * ∑ c, ‖u c‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun c => ‖u c‖)
      simpa using this
    calc ∑ a, ‖(M *ᵥ u) a‖ ^ 2 ≤ ∑ _a : n, (m * ∑ c, ‖u c‖) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h1 a) 2
      _ = Fintype.card n * m ^ 2 * (∑ c, ‖u c‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ Fintype.card n * m ^ 2 * (Fintype.card n * ∑ c, ‖u c‖ ^ 2) := by gcongr
      _ = (Fintype.card n * m) ^ 2 * ∑ c, ‖u c‖ ^ 2 := by ring
  rw [bar_matOpLe_iff] at hM
  exact hM.trans (le_of_eq (abs_of_nonneg (by positivity)))
private theorem bar_norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]; exact ContinuousLinearMap.norm_id_le
private theorem bar_norm_pow_le (A : Matrix n n ℂ) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero => simpa using bar_norm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
private theorem bar_norm_pow_le' (A : Matrix n n ℂ) {R : ℝ} (hA : ‖A‖ ≤ R) (k : ℕ) : ‖A ^ k‖ ≤ R ^ k :=
  (bar_norm_pow_le A k).trans (pow_le_pow_left₀ (norm_nonneg _) hA k)
private theorem bar_diag_le (M : Matrix n n ℂ) (v : n) : |(M v v).re| ≤ ‖M‖ :=
  (Complex.abs_re_le_norm _).trans (bar_entry_le M v v)
private theorem bar_trace_le (M : Matrix n n ℂ) : |M.trace.re| ≤ Fintype.card n * ‖M‖ := by
  rw [Matrix.trace, Complex.re_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ v, |(M.diag v).re| ≤ ∑ _v : n, ‖M‖ :=
        Finset.sum_le_sum fun v _ => bar_diag_le M v
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
private theorem bar_word_norm (Z H : Matrix n n ℂ) {R : ℝ} (hZ : ‖Z‖ ≤ R) (a b : ℕ) :
    ‖Z ^ a * H * Z ^ b‖ ≤ R ^ (a + b) * ‖H‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hZ
  calc ‖Z ^ a * H * Z ^ b‖ ≤ ‖Z ^ a‖ * ‖H‖ * ‖Z ^ b‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ R ^ a * ‖H‖ * R ^ b := by
        gcongr
        · exact bar_norm_pow_le' Z hZ a
        · exact bar_norm_pow_le' Z hZ b
    _ = R ^ (a + b) * ‖H‖ := by rw [pow_add]; ring
private theorem bar_powD1_norm (Z H : Matrix n n ℂ) {R : ℝ} (hZ : ‖Z‖ ≤ R) (q : ℕ) :
    ‖powD1 Z H q‖ ≤ q * R ^ (q - 1) * ‖H‖ := by
  unfold powD1
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Finset.range q, ‖Z ^ a * H * Z ^ (q - 1 - a)‖
      ≤ ∑ _a ∈ Finset.range q, R ^ (q - 1) * ‖H‖ := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.mem_range] at ha; refine (bar_word_norm Z H hZ a (q - 1 - a)).trans (le_of_eq ?_)
        congr 2; omega
    _ = q * R ^ (q - 1) * ‖H‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
private theorem bar_word2_norm (Z H K : Matrix n n ℂ) {R : ℝ} (hZ : ‖Z‖ ≤ R) (a b c : ℕ) :
    ‖Z ^ a * H * Z ^ b * K * Z ^ c‖ ≤ R ^ (a + b + c) * ‖H‖ * ‖K‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hZ
  have e : Z ^ a * H * Z ^ b * K * Z ^ c = (Z ^ a * H * Z ^ b) * (K * Z ^ c) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  have h1 := bar_word_norm Z H hZ a b
  have h2 : ‖K * Z ^ c‖ ≤ ‖K‖ * R ^ c :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (bar_norm_pow_le' Z hZ c) (norm_nonneg _))
  calc ‖Z ^ a * H * Z ^ b‖ * ‖K * Z ^ c‖ ≤ (R ^ (a + b) * ‖H‖) * (‖K‖ * R ^ c) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add R (a + b) c]; ring
/-- `‖D²(Z^q)[H, K]‖ ≤ 2q²R^{q−2}‖H‖‖K‖` for `‖Z‖ ≤ R`. -/
private theorem bar_powD2_norm (Z H K : Matrix n n ℂ) {R : ℝ} (hZ : ‖Z‖ ≤ R) (q : ℕ) :
    ‖powD2 Z H K q‖ ≤ 2 * q ^ 2 * R ^ (q - 2) * ‖H‖ * ‖K‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hZ
  unfold powD2
  have hterm : ∀ a ∈ Finset.range (q - 1), ∀ b ∈ Finset.range (q - 1 - a),
      ‖Z ^ a * H * Z ^ b * K * Z ^ (q - 2 - a - b) + Z ^ a * K * Z ^ b * H * Z ^ (q - 2 - a - b)‖
        ≤ 2 * (R ^ (q - 2) * ‖H‖ * ‖K‖) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    have e : a + b + (q - 2 - a - b) = q - 2 := by omega
    refine (norm_add_le _ _).trans ?_
    have h1 := bar_word2_norm Z H K hZ a b (q - 2 - a - b)
    have h2 := bar_word2_norm Z K H hZ a b (q - 2 - a - b)
    rw [e] at h1 h2
    linarith
  have h0 : 0 ≤ R ^ (q - 2) * ‖H‖ * ‖K‖ := by positivity
  have hq1 : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le _ _
  calc ‖∑ a ∈ Finset.range (q - 1), ∑ b ∈ Finset.range (q - 1 - a),
        (Z ^ a * H * Z ^ b * K * Z ^ (q - 2 - a - b) + Z ^ a * K * Z ^ b * H * Z ^ (q - 2 - a - b))‖
      ≤ ∑ a ∈ Finset.range (q - 1), ∑ _b ∈ Finset.range (q - 1 - a),
          2 * (R ^ (q - 2) * ‖H‖ * ‖K‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => hterm a ha b hb)
    _ ≤ ∑ _a ∈ Finset.range (q - 1), (q : ℝ) * (2 * (R ^ (q - 2) * ‖H‖ * ‖K‖)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Nat.sub_le _ _).trans ((Nat.sub_le _ _))
    _ = ((q - 1 : ℕ) : ℝ) * q * (2 * (R ^ (q - 2) * ‖H‖ * ‖K‖)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (q : ℝ) * q * (2 * (R ^ (q - 2) * ‖H‖ * ‖K‖)) := by gcongr
    _ = 2 * q ^ 2 * R ^ (q - 2) * ‖H‖ * ‖K‖ := by ring
private theorem bar_powD1_add (Z H K : Matrix n n ℂ) (q : ℕ) :
    powD1 Z (H + K) q = powD1 Z H q + powD1 Z K q := by
  unfold powD1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul]
private theorem bar_powD1_smul (Z H : Matrix n n ℂ) (c : ℂ) (q : ℕ) :
    powD1 Z (c • H) q = c • powD1 Z H q := by
  unfold powD1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
private theorem bar_powD1_sum {κ : Type*} (s : Finset κ) (Z : Matrix n n ℂ) (H : κ → Matrix n n ℂ)
    (q : ℕ) : powD1 Z (∑ y ∈ s, H y) q = ∑ y ∈ s, powD1 Z (H y) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [powD1]
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, bar_powD1_add, ih]
private theorem bar_powD2_add_left (Z H H' K : Matrix n n ℂ) (q : ℕ) :
    powD2 Z (H + H') K q = powD2 Z H K q + powD2 Z H' K q := by
  unfold powD2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel
private theorem bar_powD2_add_right (Z H K K' : Matrix n n ℂ) (q : ℕ) :
    powD2 Z H (K + K') q = powD2 Z H K q + powD2 Z H K' q := by
  unfold powD2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel
private theorem bar_powD2_smul (Z H : Matrix n n ℂ) (c : ℂ) (q : ℕ) :
    powD2 Z (c • H) (c • H) q = (c * c) • powD2 Z H H q := by
  unfold powD2
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
end Norms


/-! ### Spectral bounds and pair-noise matrices -/

section Spectral
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
private theorem bar_norm_le_of_eig [Nonempty n] {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) {R : ℝ}
    (h : ∀ i, |hZ.eigenvalues i| ≤ R) : ‖Z‖ ≤ R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (h (Classical.arbitrary n))
  have hs := hZ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU : ‖(hZ.eigenvectorUnitary : Matrix n n ℂ)‖ = 1 :=
    CStarRing.norm_of_mem_unitary hZ.eigenvectorUnitary.2
  have hU' : ‖(star hZ.eigenvectorUnitary : Matrix n n ℂ)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (star hZ.eigenvectorUnitary).2
  have hD : ‖(diagonal (RCLike.ofReal ∘ hZ.eigenvalues) : Matrix n n ℂ)‖ ≤ R := by
    rw [Matrix.l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
    simp only [Function.comp_apply]; rw [RCLike.norm_ofReal]; exact h i
  rw [hs]
  calc ‖(hZ.eigenvectorUnitary : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ hZ.eigenvalues) *
        (star hZ.eigenvectorUnitary : Matrix n n ℂ)‖
      ≤ ‖(hZ.eigenvectorUnitary : Matrix n n ℂ)‖ * ‖(diagonal (RCLike.ofReal ∘ hZ.eigenvalues) :
          Matrix n n ℂ)‖ * ‖(star hZ.eigenvectorUnitary : Matrix n n ℂ)‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ R := by rw [hU, hU', one_mul, mul_one]; exact hD
private theorem bar_pow_eq {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (k : ℕ) : Z ^ k =
    (hZ.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((hZ.eigenvalues i ^ k : ℝ) :
    ℂ)) * star (hZ.eigenvectorUnitary : Matrix n n ℂ) := by
  have h := hZ.spectral_theorem
  calc Z ^ k = (Unitary.conjStarAlgAut ℂ _ hZ.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hZ.eigenvalues))) ^ k := congrArg (· ^ k) h
    _ = _ := by
        have hd : (diagonal (RCLike.ofReal ∘ hZ.eigenvalues) : Matrix n n ℂ) ^ k =
            diagonal (fun i => ((hZ.eigenvalues i ^ k : ℝ) : ℂ)) := by
          rw [diagonal_pow]
          congr 1
          funext i
          simp
        rw [← map_pow, hd, Unitary.conjStarAlgAut_apply]
private theorem bar_col_one {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (i : n) :
    ∑ v, ‖(hZ.eigenvectorUnitary : Matrix n n ℂ) v i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hZ.eigenvectorUnitary) i) i
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h2 : ∑ v, ((‖(hZ.eigenvectorUnitary : Matrix n n ℂ) v i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    refine (Finset.sum_congr rfl fun v _ => ?_).trans h
    rw [star_apply, Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
  exact_mod_cast h2
private theorem bar_re_pow {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (k : ℕ) (v : n) :
    ((Z ^ k) v v).re = ∑ i, hZ.eigenvalues i ^ k *
      ‖(hZ.eigenvectorUnitary : Matrix n n ℂ) v i‖ ^ 2 := by
  rw [bar_pow_eq hZ k, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, star_apply, mul_right_comm, Complex.star_def, Complex.mul_conj']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring
private theorem bar_trace_pow {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (k : ℕ) :
    (Z ^ k).trace.re = ∑ i, hZ.eigenvalues i ^ k := by
  rw [trace, Complex.re_sum]
  simp only [diag_apply, bar_re_pow hZ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, bar_col_one hZ, mul_one]
private theorem bar_norm_pow_le_trace [Nonempty n] {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (p : ℕ) :
    ‖Z‖ ^ (2 * p) ≤ (Z ^ (2 * p)).trace.re := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |hZ.eigenvalues i|)
    Finset.univ_nonempty
  have hn : ‖Z‖ ≤ |hZ.eigenvalues i| := bar_norm_le_of_eig hZ fun j => hi j (Finset.mem_univ j)
  rw [bar_trace_pow hZ]
  have hsum : hZ.eigenvalues i ^ (2 * p) ≤ ∑ j, hZ.eigenvalues j ^ (2 * p) :=
    Finset.single_le_sum (f := fun j => hZ.eigenvalues j ^ (2 * p))
      (fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i)
  calc ‖Z‖ ^ (2 * p) ≤ |hZ.eigenvalues i| ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) hn _
    _ = hZ.eigenvalues i ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
    _ ≤ _ := hsum
private theorem bar_re_sq {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (k : ℕ) (v : n) :
    ((Z ^ (2 * k)) v v).re = ∑ u, ‖(Z ^ k) u v‖ ^ 2 := by
  rw [two_mul, pow_add, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (hZ.pow k).apply v u, Complex.star_def, Complex.conj_mul']
  norm_cast
private theorem bar_diag_pow_le {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) {j : ℕ} (hj : 1 ≤ j) (v : n) :
    ((Z ^ (2 * j)) v v).re ≤ ‖Z‖ ^ (2 * j - 2) * ∑ u, ‖Z u v‖ ^ 2 := by
  rw [bar_re_sq hZ]
  have e : Z ^ j = Z ^ (j - 1) * Z := by rw [← pow_succ]; congr 1; omega
  have hcol : (fun u => (Z ^ j) u v) = Z ^ (j - 1) *ᵥ fun u => Z u v := by
    funext u; rw [e, Matrix.mul_apply]; rfl
  have h := (bar_matOpLe_iff (Z ^ (j - 1)) ‖Z ^ (j - 1)‖).2 (le_of_eq (abs_norm _).symm)
    (fun u => Z u v)
  have h2 : ∑ u, ‖(Z ^ j) u v‖ ^ 2 = ∑ u, ‖(Z ^ (j - 1) *ᵥ fun u => Z u v) u‖ ^ 2 := by rw [← hcol]
  rw [h2]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [show 2 * j - 2 = 2 * (j - 1) by omega, pow_mul]
  rw [sq]
  have := bar_norm_pow_le Z (j - 1)
  rw [← pow_two, ← pow_mul, mul_comm 2 (j - 1), pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) this 2
end Spectral

section Pair
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
private theorem bar_pair_mulVec {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hM : ∀ v v',
    M v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v') (u : Site l ⊕ Site l → ℂ) (x : Site l) :
    (M *ᵥ u) (Sum.inl x) = M (Sum.inl x) (Sum.inr x) * u (Sum.inr x) ∧ (M *ᵥ u) (Sum.inr x) =
    M (Sum.inr x) (Sum.inl x) * u (Sum.inl x) := by
  constructor
  · simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single (Sum.inr x) (fun v' _ hv' => ?_) (by simp)
    by_contra hne; obtain ⟨h1, h2⟩ := hM _ _ (left_ne_zero_of_mul hne); rcases v' with y | y
    · simp [pairOf] at h1; exact h2 (by rw [h1])
    · simp [pairOf] at h1; exact hv' (by rw [h1])
  · simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single (Sum.inl x) (fun v' _ hv' => ?_) (by simp)
    by_contra hne; obtain ⟨h1, h2⟩ := hM _ _ (left_ne_zero_of_mul hne); rcases v' with y | y
    · simp [pairOf] at h1; exact hv' (by rw [h1])
    · simp [pairOf] at h1; exact h2 (by rw [h1])
private theorem bar_pair_norm_le {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hM : ∀ v v',
    M v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v') {t : ℝ} (ht : 0 ≤ t) (hb : ∀ x, ‖M
    (Sum.inl x) (Sum.inr x)‖ ≤ t ∧ ‖M (Sum.inr x) (Sum.inl x)‖ ≤ t) : ‖M‖ ≤ t := by
  refine (bar_matOpLe_iff' M ht).1 fun u => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨e1, e2⟩ := bar_pair_mulVec hM u x
  rw [e1, e2, norm_mul, norm_mul, mul_pow, mul_pow]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hb x).1 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hb x).2 2
  nlinarith [sq_nonneg ‖u (Sum.inr x)‖, sq_nonneg ‖u (Sum.inl x)‖]
/-- The noise directions combined with real weights `c`: `‖∑_y c_yB_y‖² ≤ 2C_qN_g∑_y c_y²`
when every weight `w_x ≥ N_g⁻¹`. -/
private theorem bar_noise_norm {w : Site l → ℝ} {Cq Ng : ℝ} (hNg : 0 < Ng) (hw : ∀ x, 0 < w x ∧
    Ng⁻¹ ≤ w x) (hCq : 0 ≤ Cq) {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hB : PairNoise w Cq B) (c : Site l → ℝ) : ‖∑ y, ((c y : ℝ) : ℂ) • B y‖ ^ 2 ≤ 2 * Cq * Ng *
    ∑ y, c y ^ 2 := by
  classical
  set M := ∑ y, ((c y : ℝ) : ℂ) • B y with hMdef
  have hS : 0 ≤ ∑ y, c y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsupp : ∀ v v', M v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v' := by
    intro v v' h; simp only [hMdef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hB.2.1 y v v' (right_ne_zero_of_mul hy)
  have hent : ∀ x, ‖M (Sum.inr x) (Sum.inl x)‖ ^ 2 ≤ 2 * Cq * Ng * ∑ y, c y ^ 2 := by
    intro x; have hwx := hw x; have hinv : (w x)⁻¹ ≤ Ng := by
      rw [inv_le_comm₀ hwx.1 hNg]; exact hwx.2
    set θ : Site l → ℝ := Pi.single x 1 with hθ
    have hθsum : ∀ f : Site l → ℝ, ∑ x', θ x' * f x' = f x := fun f => by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hθ, hb]) (by simp)]
      simp [hθ]
    have hθw : ∑ x', θ x' ^ 2 / w x' = (w x)⁻¹ := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hθ, hb]) (by simp)]
      simp [hθ]
    have hre := hB.2.2.1 θ; have him := hB.2.2.2 θ; simp only [hθsum, hθw] at hre him
    have e : M (Sum.inr x) (Sum.inl x) = ∑ y, ((c y : ℝ) : ℂ) * B y (Sum.inr x) (Sum.inl x) := by
      simp [hMdef, Matrix.sum_apply]
    have hre2 : (M (Sum.inr x) (Sum.inl x)).re ^ 2 ≤ (∑ y, c y ^ 2) * (Cq * (w x)⁻¹) := by
      rw [e, Complex.re_sum]; simp only [Complex.re_ofReal_mul]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left hre hS)
    have him2 : (M (Sum.inr x) (Sum.inl x)).im ^ 2 ≤ (∑ y, c y ^ 2) * (Cq * (w x)⁻¹) := by
      rw [e, Complex.im_sum]; simp only [Complex.im_ofReal_mul]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left him hS)
    have hnorm : ‖M (Sum.inr x) (Sum.inl x)‖ ^ 2 =
        (M (Sum.inr x) (Sum.inl x)).re ^ 2 + (M (Sum.inr x) (Sum.inl x)).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h3 : (∑ y, c y ^ 2) * (Cq * (w x)⁻¹) ≤ (∑ y, c y ^ 2) * (Cq * Ng) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hCq) hS
    nlinarith
  have hherm : ∀ x, M (Sum.inl x) (Sum.inr x) = star (M (Sum.inr x) (Sum.inl x)) := by
    intro x
    simp only [hMdef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← (hB.1 y).apply (Sum.inl x) (Sum.inr x)]; rfl
  have hbound := bar_pair_norm_le hsupp (Real.sqrt_nonneg (2 * Cq * Ng * ∑ y, c y ^ 2)) (fun x => by
      have h := hent x; refine ⟨?_, ?_⟩
      · rw [hherm x, norm_star]; exact Real.le_sqrt_of_sq_le h
      · exact Real.le_sqrt_of_sq_le h)
  have hT : 0 ≤ 2 * Cq * Ng * ∑ y, c y ^ 2 := by positivity
  calc ‖M‖ ^ 2 ≤ Real.sqrt (2 * Cq * Ng * ∑ y, c y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = _ := Real.sq_sqrt hT
private theorem bar_noise_norm_one {w : Site l → ℝ} {Cq Ng : ℝ} (hNg : 0 < Ng) (hw : ∀ x, 0 <
    w x ∧ Ng⁻¹ ≤ w x) (hCq : 0 ≤ Cq) {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hB : PairNoise w Cq B) (y : Site l) : ‖B y‖ ^ 2 ≤ 2 * Cq * Ng := by
  classical
  have h := bar_noise_norm hNg hw hCq hB (Pi.single y 1)
  have e1 : ∑ y', (((Pi.single y (1 : ℝ) : Site l → ℝ) y' : ℝ) : ℂ) • B y' = B y := by
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e2 : ∑ y', (Pi.single y (1 : ℝ) : Site l → ℝ) y' ^ 2 = 1 := by
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e1, e2, mul_one] at h
  exact h
end Pair


/-! ### Node times and step variances -/

section GridFacts
variable {n : ℕ} (g : GridNodes n)
private theorem bar_gridTime_of_le {k : ℕ} (hk : k ≤ n) : gridTime g k = g.time ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [gridTime, Nat.min_eq_left hk]
private theorem bar_gridTime_mono : Monotone (gridTime g) := by
  intro a b hab; unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))
private theorem bar_gridTime_nonneg (k : ℕ) : 0 ≤ gridTime g k := by
  have h := bar_gridTime_mono g (Nat.zero_le k); rw [bar_gridTime_of_le g (Nat.zero_le n)] at h
  have e : (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 := rfl
  rw [e, g.time_zero] at h; exact h
private theorem bar_gridTime_le_n (k : ℕ) : gridTime g k ≤ gridTime g n := by
  unfold gridTime; exact g.strictMono.monotone (Fin.mk_le_mk.2 (by simp))
private theorem bar_stepVarN_eq (γ : ℝ) (k : ℕ) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  by_cases hk : k < n
  · rw [GridNodes.stepVarN, dite_eq_left hk, GridNodes.stepVar, bar_gridTime_of_le g hk.le,
      bar_gridTime_of_le g hk]
    rfl
  · have h1 : gridTime g (k + 1) = gridTime g k := by
      unfold gridTime; congr 1; ext; simp only; omega
    rw [GridNodes.stepVarN, dite_eq_right hk, h1, sub_self]
private theorem bar_stepVarN_eq' (γ : ℝ) (k : ℕ) : g.stepVarN γ k = remVar γ (gridTime g (k +
    1)) * (Real.exp (gridTime g (k + 1) - gridTime g k) - 1) := by
  rw [bar_stepVarN_eq, remVar, remVar, mul_sub, mul_one, mul_assoc, ← Real.exp_add]
  ring_nf
private theorem bar_stepVarN_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) : 0 ≤ g.stepVarN γ k := by
  rw [bar_stepVarN_eq' g γ k]; have h1 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (bar_gridTime_mono g (Nat.le_succ k))
  have h2 : 1 ≤ Real.exp (gridTime g (k + 1) - gridTime g k) := Real.one_le_exp h1; unfold remVar
  have := Real.exp_pos (-gridTime g (k + 1)); exact mul_nonneg (mul_nonneg hγ this.le) (by linarith)
private theorem bar_stepVarN_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := by
  rw [bar_stepVarN_eq, remVar, remVar]
  set a := gridTime g k
  set b := gridTime g (k + 1)
  have hab : a ≤ b := bar_gridTime_mono g (Nat.le_succ k)
  have ha : 0 ≤ a := bar_gridTime_nonneg g k
  have e : γ * Real.exp (-a) - γ * Real.exp (-b) = γ * Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]; ring_nf
  rw [e]
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by have := Real.add_one_le_exp (-(b - a)); linarith
  have h2 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith); linarith
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : γ * Real.exp (-a) ≤ 1 := by have := Real.exp_pos (-a); nlinarith
  have h5 : 0 ≤ γ * Real.exp (-a) := mul_nonneg hγ (Real.exp_pos _).le
  nlinarith
/-- `|v_k − β_{s_k}Δs_k| ≤ Δs_k²` for `0 ≤ γ ≤ 1`. -/
private theorem bar_stepVarN_sub {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    |g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k)| ≤
      (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  rw [bar_stepVarN_eq, remVar, remVar]
  set a := gridTime g k
  set b := gridTime g (k + 1)
  have hab : a ≤ b := bar_gridTime_mono g (Nat.le_succ k)
  have ha : 0 ≤ a := bar_gridTime_nonneg g k
  set Δ := b - a with hΔ
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
  have e : γ * Real.exp (-a) - γ * Real.exp (-b) - γ * Real.exp (-a) * Δ =
      γ * Real.exp (-a) * ((1 - Real.exp (-Δ)) - Δ) := by
    rw [hΔ]
    have : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; ring_nf
    rw [this]
    ring
  rw [e]
  have h1 : 1 - Real.exp (-Δ) ≤ Δ := by have := Real.add_one_le_exp (-Δ); linarith
  have h2 : Δ - Δ ^ 2 ≤ 1 - Real.exp (-Δ) := by
    have h := Real.add_one_le_exp Δ; have hpos := Real.exp_pos Δ
    have hinv : Real.exp (-Δ) = (Real.exp Δ)⁻¹ := Real.exp_neg Δ; rw [hinv]
    rw [show (1 : ℝ) - (Real.exp Δ)⁻¹ = (Real.exp Δ - 1) / Real.exp Δ by field_simp]
    rw [le_div_iff₀ hpos]
    nlinarith [Real.exp_pos Δ, sq_nonneg Δ, mul_nonneg hΔ0 hΔ0, mul_nonneg (mul_nonneg hΔ0 hΔ0) hΔ0]
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 ≤ γ * Real.exp (-a) := mul_nonneg hγ (Real.exp_pos _).le
  have h4 : γ * Real.exp (-a) ≤ 1 := by have := Real.exp_pos (-a); nlinarith
  rw [abs_mul, abs_of_nonneg h5]
  have h6 : |1 - Real.exp (-Δ) - Δ| ≤ Δ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  calc γ * Real.exp (-a) * |1 - Real.exp (-Δ) - Δ| ≤ 1 * Δ ^ 2 :=
        mul_le_mul h4 h6 (abs_nonneg _) zero_le_one
    _ = Δ ^ 2 := one_mul _
private theorem bar_exp_sub_one_le {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) : Real.exp Δ - 1 ≤ 2 * Δ := by
  have h := Real.abs_exp_sub_one_le (x := Δ) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h; exact (le_abs_self _).trans h
private theorem bar_remVar_pos {γ : ℝ} (hγ : 0 < γ) (s : ℝ) : 0 < remVar γ s :=
  mul_pos hγ (Real.exp_pos _)
private theorem bar_remVar_le_one {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    remVar γ s ≤ 1 := by
  unfold remVar
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := Real.exp_pos (-s)
  nlinarith
end GridFacts


/-! ### Linear functionals of the diagonal -/

section Functional
variable {m : Type*} [Fintype m]
/-- The weighted real diagonal `ℓ_c(M) = ∑_v c_v Re M_vv` (the diagonal entry for `c = e_v`,
the real trace for `c = 1`). -/
def barrier_L (c : m → ℝ) (M : Matrix m m ℂ) : ℝ := ∑ v, c v * (M v v).re
private theorem barrier_L_add (c : m → ℝ) (M N : Matrix m m ℂ) : barrier_L c (M + N) = barrier_L c M + barrier_L c N := by
  simp only [barrier_L, Matrix.add_apply, Complex.add_re, mul_add, Finset.sum_add_distrib]
private theorem barrier_L_sub (c : m → ℝ) (M N : Matrix m m ℂ) : barrier_L c (M - N) = barrier_L c M - barrier_L c N := by
  simp only [barrier_L, Matrix.sub_apply, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
private theorem barrier_L_smul (c : m → ℝ) (r : ℝ) (M : Matrix m m ℂ) :
    barrier_L c (((r : ℝ) : ℂ) • M) = r * barrier_L c M := by
  simp only [barrier_L, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring
private theorem barrier_L_sum {κ : Type*} (s : Finset κ) (c : m → ℝ) (M : κ → Matrix m m ℂ) :
    barrier_L c (∑ y ∈ s, M y) = ∑ y ∈ s, barrier_L c (M y) := by
  simp only [barrier_L, Matrix.sum_apply, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
private theorem barrier_L_single [DecidableEq m] (v : m) (M : Matrix m m ℂ) :
    barrier_L (Pi.single v 1) M = (M v v).re := by
  rw [barrier_L, Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem barrier_L_one (M : Matrix m m ℂ) : barrier_L (fun _ => 1) M = M.trace.re := by
  simp [barrier_L, Matrix.trace, Complex.re_sum]

section NormBound
open scoped Matrix.Norms.L2Operator
variable [DecidableEq m]
private theorem barrier_L_le (c : m → ℝ) (M : Matrix m m ℂ) : |barrier_L c M| ≤ (∑ v, |c v|) * ‖M‖ := by
  unfold barrier_L; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bar_diag_le M v) (abs_nonneg _)
end NormBound

end Functional

/-! ### Borel versions of the field -/

section Proxy
variable {E m : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [Fintype m]
open scoped Classical in
/-- The field where all its entries are continuous, `0` elsewhere: a Borel version of `F` that
agrees with `F` at its points of continuity. -/
def barrier_Proxy (F : E → Matrix m m ℂ) (X : E) : Matrix m m ℂ :=
  if ∀ a c, ContinuousAt (fun X' => F X' a c) X then F X else 0
omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem barrier_Proxy_eq {F : E → Matrix m m ℂ} {X : E}
    (h : ∀ a c, ContinuousAt (fun X' => F X' a c) X) : barrier_Proxy F X = F X := by
  unfold barrier_Proxy
  simp only [h, implies_true, ite_true]
private theorem barrier_Proxy_measurable (F : E → Matrix m m ℂ) : Measurable (barrier_Proxy F) := by
  classical
  set S : Set E := {X | ∀ a c, ContinuousAt (fun X' => F X' a c) X} with hS
  have hSm : MeasurableSet S := by
    have e : S = ⋂ a, ⋂ c, {X | ContinuousAt (fun X' => F X' a c) X} := by ext X; simp [hS]
    rw [e]; exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun c =>
      (IsGδ.setOfPred_continuousAt _).measurableSet
  refine Matrix.measurable_iff.2 fun a c => ?_
  have e : (fun X => barrier_Proxy F X a c) = S.piecewise (fun X => F X a c) (fun _ => 0) := by
    funext X; unfold barrier_Proxy Set.piecewise; by_cases h : X ∈ S
    · have h' : ∀ a c, ContinuousAt (fun X' => F X' a c) X := h
      simp only [h', h, implies_true, ite_true]
    · have h' : ¬ ∀ a c, ContinuousAt (fun X' => F X' a c) X := h
      simp only [h', h, ite_false]; rfl
  rw [e]; exact ContinuousOn.measurable_piecewise (fun X hX => (hX a c).continuousWithinAt)
    continuousOn_const hSm
end Proxy

/-! ### The box indicator -/

section BoxInd
variable {ι : Type*} [Fintype ι]
private theorem bar_box_measurableSet (x : ℝ) : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
  have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by ext w; simp [gaussFreezeSet]
  rw [e]; exact MeasurableSet.iInter fun y =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
private theorem bar_boxInd_measurable (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := bar_box_measurableSet x; unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const
private theorem bar_boxInd_neg (x : ℝ) (w : ι → ℝ) : boxInd x (-w) = boxInd x w := by
  simp [boxInd, abs_neg]
private theorem bar_integral_boxInd_mul (x : ℝ) (y : ι) :
    ∫ w, boxInd x w * w y ∂stdGauss ι = 0 := by
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have h := hneg.integral_comp hemb (fun w => boxInd x w * w y)
  simp only [bar_boxInd_neg, Pi.neg_apply, mul_neg, integral_neg] at h
  linarith
private theorem bar_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance
end BoxInd


/-! ### Calculus on the derivative balls -/

section Calculus
variable {ι : Type*} [Fintype ι]
private theorem bar_cd_cplx {φ : (ι → ℝ) → ℂ} {z : ι → ℝ} (hre : ContDiffAt ℝ 3 (fun z =>
    (φ z).re) z) (him : ContDiffAt ℝ 3 (fun z => (φ z).im) z) : ContDiffAt ℝ 3 φ z := by
  have h : φ = fun z => (((φ z).re : ℝ) : ℂ) + (((φ z).im : ℝ) : ℂ) * Complex.I := by
    funext z; exact (Complex.re_add_im (φ z)).symm
  rw [h]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hre).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z him).mul contDiffAt_const)
private theorem bar_iter_re {φ : (ι → ℝ) → ℂ} {z : ι → ℝ} (hφ : ContDiffAt ℝ 3 φ z)
    (i : ℕ) (hi : i ≤ 3) (m : Fin i → ι → ℝ) :
    iteratedFDeriv ℝ i (fun z => (φ z).re) z m = (iteratedFDeriv ℝ i φ z m).re := by
  have h := Complex.reCLM.iteratedFDeriv_comp_left hφ (i := i) (by exact_mod_cast hi)
  have e : (fun z => (φ z).re) = Complex.reCLM ∘ φ := rfl
  rw [e, h]
  rfl
private theorem bar_iter_im {φ : (ι → ℝ) → ℂ} {z : ι → ℝ} (hφ : ContDiffAt ℝ 3 φ z)
    (i : ℕ) (hi : i ≤ 3) (m : Fin i → ι → ℝ) :
    iteratedFDeriv ℝ i (fun z => (φ z).im) z m = (iteratedFDeriv ℝ i φ z m).im := by
  have h := Complex.imCLM.iteratedFDeriv_comp_left hφ (i := i) (by exact_mod_cast hi)
  have e : (fun z => (φ z).im) = Complex.imCLM ∘ φ := rfl
  rw [e, h]
  rfl
private theorem bar_norm_cplx (c : ℂ) {t : ℝ} (hre : |c.re| ≤ t) (him : |c.im| ≤ t) : ‖c‖ ≤ 2 * t := by
  have := Complex.norm_le_abs_re_add_abs_im c; linarith
private theorem bar_mvt_real {F : (ι → ℝ) → ℝ} {b : ι → ℝ} {r K : ℝ} (hF : DerivCap F b r K)
    {z : ι → ℝ} (hz : z ∈ Metric.closedBall b r) : |F z - F b| ≤ K * ‖z - b‖ := by
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self (dist_nonneg.trans hz)
  rw [← Real.norm_eq_abs]
  refine (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hF y hy).1.differentiableAt (by norm_num)) (fun y hy => ?_) hb hz
  rw [← norm_iteratedFDeriv_one]
  exact (hF y hy).2 1 (by simp)
private theorem bar_mvt_grad {F : (ι → ℝ) → ℝ} {b : ι → ℝ} {r K : ℝ} (hF : DerivCap F b r K) {z :
    ι → ℝ} (hz : z ∈ Metric.closedBall b r) : ‖fderiv ℝ F z - fderiv ℝ F b‖ ≤ K * ‖z - b‖ := by
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self (dist_nonneg.trans hz)
  refine (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => ((hF y hy).1.fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)) (fun y hy => ?_) hb hz
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact (hF y hy).2 2 (by simp)
private theorem bar_mvt_cplx {φ : (ι → ℝ) → ℂ} {b : ι → ℝ} {r K : ℝ}
    (hre : DerivCap (fun z => (φ z).re) b r K) (him : DerivCap (fun z => (φ z).im) b r K)
    {z : ι → ℝ} (hz : z ∈ Metric.closedBall b r) : ‖φ z - φ b‖ ≤ 2 * (K * ‖z - b‖) := by
  refine bar_norm_cplx _ ?_ ?_
  · rw [Complex.sub_re]; exact bar_mvt_real hre hz
  · rw [Complex.sub_im]; exact bar_mvt_real him hz
private theorem bar_fderiv_re_im {φ : (ι → ℝ) → ℂ} {z : ι → ℝ} (hre : ContDiffAt ℝ 3 (fun z =>
    (φ z).re) z) (him : ContDiffAt ℝ 3 (fun z => (φ z).im) z) (u : ι → ℝ) : (fderiv ℝ φ z u).re =
    fderiv ℝ (fun z => (φ z).re) z u ∧ (fderiv ℝ φ z u).im = fderiv ℝ (fun z => (φ z).im) z u := by
  have hφ := bar_cd_cplx hre him
  have h1 := bar_iter_re hφ 1 (by norm_num) (fun _ => u)
  have h2 := bar_iter_im hφ 1 (by norm_num) (fun _ => u)
  simp only [iteratedFDeriv_one_apply] at h1 h2
  exact ⟨h1.symm, h2.symm⟩
private theorem bar_mvt_cplx_grad {φ : (ι → ℝ) → ℂ} {b : ι → ℝ} {r K : ℝ}
    (hre : DerivCap (fun z => (φ z).re) b r K) (him : DerivCap (fun z => (φ z).im) b r K)
    {z : ι → ℝ} (hz : z ∈ Metric.closedBall b r) (u : ι → ℝ) :
    ‖fderiv ℝ φ z u - fderiv ℝ φ b u‖ ≤ 2 * (K * ‖z - b‖ * ‖u‖) := by
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self (dist_nonneg.trans hz)
  obtain ⟨hz1, hz2⟩ := bar_fderiv_re_im (hre z hz).1 (him z hz).1 u
  obtain ⟨hb1, hb2⟩ := bar_fderiv_re_im (hre b hb).1 (him b hb).1 u
  have k : ∀ F : (ι → ℝ) → ℝ, DerivCap F b r K →
      |fderiv ℝ F z u - fderiv ℝ F b u| ≤ K * ‖z - b‖ * ‖u‖ := by
    intro F hF
    rw [← Real.norm_eq_abs, ← ContinuousLinearMap.sub_apply]
    refine ((fderiv ℝ F z - fderiv ℝ F b).le_opNorm u).trans ?_
    exact mul_le_mul_of_nonneg_right (bar_mvt_grad hF hz) (norm_nonneg _)
  refine bar_norm_cplx _ ?_ ?_
  · rw [Complex.sub_re, hz1, hb1]; exact k _ hre
  · rw [Complex.sub_im, hz2, hb2]; exact k _ him
variable [DecidableEq ι]
private theorem bar_laplacianAt_eq (F : (ι → ℝ) → ℝ) (z : ι → ℝ) :
    laplacianAt F z = ∑ y, iteratedFDeriv ℝ 2 F z (fun _ => Pi.single y 1) := by
  unfold laplacianAt
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2
  funext _
  congr
  exact Subsingleton.elim _ _
private theorem bar_lap_cplx {φ : (ι → ℝ) → ℂ} {z : ι → ℝ} (hre : ContDiffAt ℝ 3 (fun z =>
    (φ z).re) z) (him : ContDiffAt ℝ 3 (fun z => (φ z).im) z) : ∑ y, iteratedFDeriv ℝ 2 φ z
    (fun _ => Pi.single y 1) = ((laplacianAt (fun z => (φ z).re) z : ℝ) : ℂ) + ((laplacianAt
    (fun z => (φ z).im) z : ℝ) : ℂ) * Complex.I := by
  have hφ := bar_cd_cplx hre him
  rw [bar_laplacianAt_eq, bar_laplacianAt_eq]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bar_iter_re hφ 2 (by norm_num), bar_iter_im hφ 2 (by norm_num)]
  exact (Complex.re_add_im _).symm
private theorem bar_iter2_single_le (F : (ι → ℝ) → ℝ) (z : ι → ℝ) (y : ι) :
    |iteratedFDeriv ℝ 2 F z (fun _ => Pi.single y 1)| ≤ ‖iteratedFDeriv ℝ 2 F z‖ := by
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 F z).le_opNorm _).trans (le_of_eq ?_)
  have h1 : ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  simp [h1]
private theorem bar_lap_le {F : (ι → ℝ) → ℝ} {z : ι → ℝ} {K : ℝ}
    (hK : ‖iteratedFDeriv ℝ 2 F z‖ ≤ K) : |laplacianAt F z| ≤ Fintype.card ι * K := by
  rw [bar_laplacianAt_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y, |iteratedFDeriv ℝ 2 F z (fun _ => Pi.single y 1)| ≤ ∑ _y : ι, K :=
        Finset.sum_le_sum fun y _ => (bar_iter2_single_le F z y).trans hK
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Calculus

/-! ### One step of the field: the first-order bracket -/

section FirstOrder
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
private theorem bar_norm_re_im (a b : ℝ) : ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
/-- The first-order bracket of one step (the drift identity at the start node, the time pair and
the Laplacian increments): `T + (v/2)ΔΦ₁ = ΔYJ'Y + O(KΔ²)` and `‖T‖ = O(Δ)`, `T = Φ₁(b) − Y`. -/
private theorem bar_first_order {Φ₀ Φ₁ : (Site l → ℝ) → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} {b : Site l → ℝ} {Y J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {d : Site l ⊕ Site l → Site l ⊕ Site l → ℂ} {K Δ v β₀ r : ℝ} (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hv0 :
    0 ≤ v) (hv : v ≤ Δ) (hvβ : |v - β₀ * Δ| ≤ Δ ^ 2) (hβ₀ : 0 ≤ β₀) (hβ₁ : β₀ ≤ 1) (hr : 0 ≤ r)
    (hY : Φ₀ b = Y) (hcap0 : ∀ a c, DerivCap (fun z => (Φ₀ z a c).re) b 0 K ∧ DerivCap (fun z =>
    (Φ₀ z a c).im) b 0 K) (hcap1 : ∀ a c, DerivCap (fun z => (Φ₁ z a c).re) b r K ∧ DerivCap
    (fun z => (Φ₁ z a c).im) b r K) (htime : ∀ a c, ‖Φ₁ b a c - Φ₀ b a c - (Δ : ℂ) * d a c‖ ≤ K *
    Δ ^ 2) (hlapRe : ∀ a c, |laplacianAt (fun z => (Φ₁ z a c).re) b - laplacianAt (fun z =>
    (Φ₀ z a c).re) b| ≤ K * Δ) (hlapIm : ∀ a c, |laplacianAt (fun z => (Φ₁ z a c).im) b -
    laplacianAt (fun z => (Φ₀ z a c).im) b| ≤ K * Δ) (hdrift : ∀ a c, d a c + ((β₀ / 2 : ℝ) : ℂ) *
    ∑ y, iteratedFDeriv ℝ 2 (fun z => Φ₀ z a c) b (fun _ => Pi.single y 1) = (Y * J * Y) a c) :
    ‖Φ₁ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ₁ b - ((Δ : ℝ) : ℂ) • (Y * J * Y)‖ ≤ Fintype.card
    (Site l ⊕ Site l) * (K * Δ ^ 2 * (2 + Fintype.card (Site l))) ∧ ‖Φ₁ b - Y‖ ≤ Fintype.card
    (Site l ⊕ Site l) * (Δ * (‖Y * J * Y‖ + Fintype.card (Site l) * K) + K * Δ ^ 2) := by
  have hb0 : b ∈ Metric.closedBall b 0 := Metric.mem_closedBall_self le_rfl
  have hbr : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self hr
  set dd : ℝ := (Fintype.card (Site l) : ℝ) with hdd_def
  set L0 : Site l ⊕ Site l → Site l ⊕ Site l → ℂ := fun a c =>
    ∑ y, iteratedFDeriv ℝ 2 (fun z => Φ₀ z a c) b (fun _ => Pi.single y 1) with hL0
  have hL0e : ∀ a c, L0 a c = ((laplacianAt (fun z => (Φ₀ z a c).re) b : ℝ) : ℂ) +
      ((laplacianAt (fun z => (Φ₀ z a c).im) b : ℝ) : ℂ) * Complex.I := fun a c =>
    bar_lap_cplx ((hcap0 a c).1 b hb0).1 ((hcap0 a c).2 b hb0).1
  have hL1e : ∀ a c, matLap Φ₁ b a c = ((laplacianAt (fun z => (Φ₁ z a c).re) b : ℝ) : ℂ) +
      ((laplacianAt (fun z => (Φ₁ z a c).im) b : ℝ) : ℂ) * Complex.I := fun a c =>
    bar_lap_cplx ((hcap1 a c).1 b hbr).1 ((hcap1 a c).2 b hbr).1
  have hL0le : ∀ a c, ‖L0 a c‖ ≤ 2 * (dd * K) := by
    intro a c; rw [hL0e]; refine (bar_norm_re_im _ _).trans ?_
    have h1 := bar_lap_le ((hcap0 a c).1 b hb0 |>.2 2 (by simp))
    have h2 := bar_lap_le ((hcap0 a c).2 b hb0 |>.2 2 (by simp)); linarith
  have hL10 : ∀ a c, ‖matLap Φ₁ b a c - L0 a c‖ ≤ 2 * (K * Δ) := by
    intro a c; rw [hL0e, hL1e]; have e : ((laplacianAt (fun z => (Φ₁ z a c).re) b : ℝ) :
        ℂ) + ((laplacianAt (fun z => (Φ₁ z a c).im) b : ℝ) : ℂ) * Complex.I - (((laplacianAt
        (fun z => (Φ₀ z a c).re) b : ℝ) : ℂ) + ((laplacianAt (fun z => (Φ₀ z a c).im) b : ℝ) :
        ℂ) * Complex.I) = ((laplacianAt (fun z => (Φ₁ z a c).re) b - laplacianAt (fun z =>
        (Φ₀ z a c).re) b : ℝ) : ℂ) + ((laplacianAt (fun z => (Φ₁ z a c).im) b - laplacianAt
        (fun z => (Φ₀ z a c).im) b : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e]; refine (bar_norm_re_im _ _).trans ?_; linarith [hlapRe a c, hlapIm a c]
  have hdd : 0 ≤ dd := by positivity
  constructor
  · refine bar_norm_le_entry _ (by positivity) fun a c => ?_
    have hd := hdrift a c; have hYac : Y a c = Φ₀ b a c := by rw [hY]
    have e : (Φ₁ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ₁ b - ((Δ : ℝ) : ℂ) • (Y * J * Y)) a c =
        (Φ₁ b a c - Φ₀ b a c - (Δ : ℂ) * d a c) + ((v / 2 : ℝ) : ℂ) * (matLap Φ₁ b a c - L0 a c) +
          (((v - β₀ * Δ) / 2 : ℝ) : ℂ) * L0 a c := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hd, hYac]
      simp only [hL0]
      push_cast
      ring
    rw [e]; refine (norm_add_le _ _).trans ?_; refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div, abs_div, abs_two, abs_of_nonneg (by positivity : 0 ≤ v)]
    have h1 := htime a c; have h2 := hL10 a c; have h3 := hL0le a c
    have h4 : v / 2 * ‖matLap Φ₁ b a c - L0 a c‖ ≤ Δ / 2 * (2 * (K * Δ)) :=
      mul_le_mul (by linarith) h2 (norm_nonneg _) (by linarith)
    have h5 : |v - β₀ * Δ| / 2 * ‖L0 a c‖ ≤ Δ ^ 2 / 2 * (2 * (dd * K)) :=
      mul_le_mul (by linarith) h3 (norm_nonneg _) (by positivity)
    nlinarith
  · refine bar_norm_le_entry _ (by positivity) fun a c => ?_
    have hd := hdrift a c; have hYac : Y a c = Φ₀ b a c := by rw [hY]
    have e : (Φ₁ b - Y) a c = (Φ₁ b a c - Φ₀ b a c - (Δ : ℂ) * d a c) +
        (Δ : ℂ) * ((Y * J * Y) a c - ((β₀ / 2 : ℝ) : ℂ) * L0 a c) := by
      rw [Matrix.sub_apply, ← hd, hYac]
      simp only [hL0]
      ring
    rw [e]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ]; have h1 := htime a c
    have h2 : ‖(Y * J * Y) a c - ((β₀ / 2 : ℝ) : ℂ) * L0 a c‖ ≤ ‖Y * J * Y‖ + dd * K := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := bar_entry_le (Y * J * Y) a c; have h3 := hL0le a c
      have : β₀ / 2 * ‖L0 a c‖ ≤ 1 / 2 * (2 * (dd * K)) :=
        mul_le_mul (by linarith) h3 (norm_nonneg _) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left h2 hΔ; linarith
/-- The gradients of the field at the end of the step: at the moved point they are given by the
noise identity, and at the start point they differ by at most `|n|·2K‖b' − b‖`. -/
private theorem bar_grad_step {Φ₁ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b b' : Site l → ℝ} {Y' : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B' : Site l →
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {K r β₁ : ℝ} (hcap1 : ∀ a c, DerivCap
    (fun z => (Φ₁ z a c).re) b r K ∧ DerivCap (fun z => (Φ₁ z a c).im) b r K) (hb' :
    b' ∈ Metric.closedBall b r) (hβ₁ : 0 < β₁) (hY' : Φ₁ b' = Y') (hnoise : ∀ y a c,
    ((Real.sqrt β₁ : ℝ) : ℂ) * fderiv ℝ (fun z => Φ₁ z a c) b' (Pi.single y 1) = (Y' * B' y *
    Y') a c) : (∀ y, matD1 Φ₁ b' y = (((Real.sqrt β₁)⁻¹ : ℝ) : ℂ) • (Y' * B' y * Y')) ∧ (∀ y,
    ‖matD1 Φ₁ b y - matD1 Φ₁ b' y‖ ≤ Fintype.card (Site l ⊕ Site l) * (2 * (K * ‖b' - b‖))) ∧
    ‖Y' - Φ₁ b‖ ≤ Fintype.card (Site l ⊕ Site l) * (2 * (K * ‖b' - b‖)) := by
  have hK : 0 ≤ K := by
    have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self (dist_nonneg.trans hb')
    have := ((hcap1 (Sum.inl 0) (Sum.inl 0)).1 b hb).2 1 (by simp); exact (norm_nonneg _).trans this
  have hs : 0 < Real.sqrt β₁ := Real.sqrt_pos.2 hβ₁
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · ext a c; simp only [matD1, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hnoise y a c, ← mul_assoc]; push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast hs.ne'), one_mul]
  · refine bar_norm_le_entry _ (by positivity) fun a c => ?_
    simp only [matD1, Matrix.sub_apply, Matrix.of_apply]; rw [← norm_neg, neg_sub]
    have h := bar_mvt_cplx_grad (hcap1 a c).1 (hcap1 a c).2 hb' (Pi.single y 1)
    have h1 : ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
    rw [h1, mul_one] at h; exact h
  · rw [← hY']; refine bar_norm_le_entry _ (by positivity) fun a c => ?_
    rw [Matrix.sub_apply]; exact bar_mvt_cplx (hcap1 a c).1 (hcap1 a c).2 hb'
/-- The combined gradient in a weighted direction, through the noise identity at the moved point:
`‖∑_y c_yG_y‖ ≤ β₁^{−1/2}‖Y'‖²‖∑_y c_yB'_y‖ + (∑_y|c_y|)ε`. -/
private theorem bar_dir_le {G H : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {Y' : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B' : Site l → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} {κ ε : ℝ} (hκ : 0 ≤ κ) (hH : ∀ y, H y = ((κ : ℝ) : ℂ) • (Y' * B' y *
    Y')) (hGH : ∀ y, ‖G y - H y‖ ≤ ε) (c : Site l → ℝ) : ‖∑ y, ((c y : ℝ) : ℂ) • G y‖ ≤ κ *
    ‖Y'‖ ^ 2 * ‖∑ y, ((c y : ℝ) : ℂ) • B' y‖ + (∑ y, |c y|) * ε := by
  have e : ∑ y, ((c y : ℝ) : ℂ) • G y = ((κ : ℝ) : ℂ) • (Y' * (∑ y, ((c y : ℝ) : ℂ) • B' y) * Y') +
      ∑ y, ((c y : ℝ) : ℂ) • (G y - H y) := by
    simp only [hH, smul_sub, Finset.sum_sub_distrib, Matrix.mul_sum, Matrix.sum_mul,
      Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have : ∑ x, (((c x : ℝ) : ℂ) * (κ : ℂ)) • (Y' * B' x * Y') =
        ∑ x, ((κ : ℂ) * ((c x : ℝ) : ℂ)) • (Y' * B' x * Y') :=
      Finset.sum_congr rfl fun y _ => by rw [mul_comm]
    rw [this, add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    have h1 : ‖Y' * (∑ y, ((c y : ℝ) : ℂ) • B' y) * Y'‖ ≤
        ‖Y'‖ * ‖∑ y, ((c y : ℝ) : ℂ) • B' y‖ * ‖Y'‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    calc κ * ‖Y' * (∑ y, ((c y : ℝ) : ℂ) • B' y) * Y'‖
        ≤ κ * (‖Y'‖ * ‖∑ y, ((c y : ℝ) : ℂ) • B' y‖ * ‖Y'‖) := mul_le_mul_of_nonneg_left h1 hκ
      _ = κ * ‖Y'‖ ^ 2 * ‖∑ y, ((c y : ℝ) : ℂ) • B' y‖ := by ring
  · refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun y _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hGH y) (abs_nonneg _)
private theorem bar_powD1_conj_smul (Z B : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (κ : ℂ)
    (q : ℕ) : powD1 Z (κ • (Z * B * Z)) q =
      κ • ∑ a ∈ Finset.Icc 1 q, Z ^ a * B * Z ^ (q + 1 - a) := by
  rw [bar_powD1_smul, powD1_conj]
private theorem bar_powD2_conj_sum (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (B :
    Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (κ : ℂ) (q : ℕ) : ∑ y, powD2 Z (κ •
    (Z * B y * Z)) (κ • (Z * B y * Z)) q = ((2 : ℂ) * (κ * κ)) • ∑ a ∈ Finset.Icc 1 q,
    ∑ d ∈ Finset.Icc 1 (q - a), Z ^ a * (∑ y, B y * Z ^ (q + 2 - a - d) * B y) * Z ^ d := by
  simp only [bar_powD2_smul, powD2_conj, smul_smul, ← Finset.smul_sum]
  rw [mul_comm (κ * κ) 2]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.mul_assoc]
/-- The Itô term is stable: replacing the directions `G_y` by `H_y` changes
`∑_y ℓ(D²(Y^q)[G_y, G_y])` by at most `(∑|c|)2q²R^{q−2}∑_y‖G_y − H_y‖(‖G_y‖ + ‖H_y‖)`. -/
private theorem bar_ito_replace {m : Type*} [Fintype m] [DecidableEq m] {Y : Matrix m m ℂ}
    {G H : Site l → Matrix m m ℂ} {R : ℝ} (hY : ‖Y‖ ≤ R) (c : m → ℝ) (q : ℕ) :
    |(∑ y, barrier_L c (powD2 Y (G y) (G y) q)) - ∑ y, barrier_L c (powD2 Y (H y) (H y) q)| ≤
      (∑ v, |c v|) * (2 * q ^ 2 * R ^ (q - 2)) * ∑ y, ‖G y - H y‖ * (‖G y‖ + ‖H y‖) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have e : powD2 Y (G y) (G y) q - powD2 Y (H y) (H y) q =
      powD2 Y (G y - H y) (G y) q + powD2 Y (H y) (G y - H y) q := by
    have h1 := bar_powD2_add_left Y (G y - H y) (H y) (G y) q
    have h2 := bar_powD2_add_right Y (H y) (G y - H y) (H y) q
    rw [sub_add_cancel] at h1 h2
    rw [h1, h2]
    abel
  rw [← barrier_L_sub, e, barrier_L_add]
  have hc : 0 ≤ ∑ v, |c v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ R := (norm_nonneg _).trans hY
  refine (abs_add_le _ _).trans ?_
  have h1 := (barrier_L_le c (powD2 Y (G y - H y) (G y) q)).trans
    (mul_le_mul_of_nonneg_left (bar_powD2_norm Y _ _ hY q) hc)
  have h2 := (barrier_L_le c (powD2 Y (H y) (G y - H y) q)).trans
    (mul_le_mul_of_nonneg_left (bar_powD2_norm Y _ _ hY q) hc)
  have : (∑ v, |c v|) * (2 * (q : ℝ) ^ 2 * R ^ (q - 2) * ‖G y - H y‖ * ‖G y‖) +
      (∑ v, |c v|) * (2 * (q : ℝ) ^ 2 * R ^ (q - 2) * ‖H y‖ * ‖G y - H y‖) =
      (∑ v, |c v|) * (2 * q ^ 2 * R ^ (q - 2)) * (‖G y - H y‖ * (‖G y‖ + ‖H y‖)) := by ring
  linarith
end FirstOrder

/-! ### The mean of one step -/
/-- The constant of `polyStep_mean`. -/
def barrier_Cpm : ℝ := Classical.choose polyStep_mean
/-- The constant of `polyStep_point`. -/
def barrier_Cpt : ℝ := Classical.choose polyStep_point
/-- The error bracket of `polyStep_mean`, with `SG = ∑_y gG_y²`. -/
def barrier_PM (q : ℕ) (R τ Λ K v x dι dn SG : ℝ) : ℝ :=
  q * R ^ (q - 1) * (dn * K * (Real.sqrt v * x) ^ 3 + v * dι * dn * K * gaussTail dι x) +
    q ^ 2 * R ^ (q - 2) * (v * SG * gaussTail dι x + Λ * dn * K * (Real.sqrt v * x) ^ 3 +
      (τ + dn * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2) +
    q ^ 3 * R ^ (q - 3) * Λ ^ 2 * (τ + dn * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) +
    q ^ 4 * R ^ (q - 4) * (τ + Λ + dn * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 4
/-- The error bracket of `polyStep_point`. -/
def barrier_PP (q : ℕ) (R τ Λ K v x dn : ℝ) : ℝ :=
  q * R ^ (q - 1) * (τ + dn * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) +
    q ^ 2 * R ^ (q - 2) * (τ + Λ + dn * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2

section Drift
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
/-- The drift of one frozen step of `ℓ(Z^q)`: the mean change is the ordinary drift
`Δ ℓ(∑_a Y^aJ'Y^{q+1−a})` plus the Itô drift `(v/β₁)ℓ(∑_{a,d}Y^a(∑_yB'_yY^{q+2−a−d}B'_y)Y^d)`
(with the noise `B'` of the node at the end of the step), up to explicit errors. -/
private theorem bar_drift_step {Φ₀ Φ₁ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b : Site l → ℝ} {Y J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B' : Site l →
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {d : Site l ⊕ Site l → Site l ⊕ Site l → ℂ}
    {K Δ v β₀ β₁ x R Λ : ℝ} (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hv0 : 0 ≤ v) (hv : v ≤ Δ) (hvβ : |v - β₀ *
    Δ| ≤ Δ ^ 2) (hβ₀ : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) (hβ₁ : 0 < β₁) (hx : 1 ≤ x) (hR : 0 < R) (hYR :
    ‖Y‖ ≤ R) (hΛ0 : 0 ≤ Λ) (hY : Φ₀ b = Y) (hcap0 : ∀ a c, DerivCap (fun z => (Φ₀ z a c).re) b 0 K ∧
    DerivCap (fun z => (Φ₀ z a c).im) b 0 K) (hcap1 : ∀ a c, DerivCap (fun z => (Φ₁ z a c).re) b
    (Real.sqrt v * x) K ∧ DerivCap (fun z => (Φ₁ z a c).im) b (Real.sqrt v * x) K) (htime :
    ∀ a c, ‖Φ₁ b a c - Φ₀ b a c - (Δ : ℂ) * d a c‖ ≤ K * Δ ^ 2) (hlapRe : ∀ a c, |laplacianAt
    (fun z => (Φ₁ z a c).re) b - laplacianAt (fun z => (Φ₀ z a c).re) b| ≤ K * Δ) (hlapIm :
    ∀ a c, |laplacianAt (fun z => (Φ₁ z a c).im) b - laplacianAt (fun z => (Φ₀ z a c).im) b| ≤
    K * Δ) (hdrift : ∀ a c, d a c + ((β₀ / 2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
    (fun z => Φ₀ z a c) b (fun _ => Pi.single y 1) = (Y * J * Y) a c) (hΛ : ∀ w ∈ gaussFreezeSet x,
    ‖∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ₁ b y‖ ≤ Λ) (c : Site l ⊕ Site l → ℝ) (q :
    ℕ) (hsmall : 2 * q * (‖Φ₁ b - Y‖ + Λ + Fintype.card (Site l ⊕ Site l) * K * (v *
    x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R) : barrier_L c (polyMean x b v Φ₁ q) - barrier_L c
    (Y ^ q) ≤ Δ * barrier_L c (∑ a ∈ Finset.Icc 1 q, Y ^ a * J * Y ^ (q + 1 - a)) +
    v / β₁ * barrier_L c (∑ a ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 (q - a), Y ^ a * (∑ y, B' y *
    Y ^ (q + 2 - a - d) * B' y) * Y ^ d) + (∑ u, |c u|) * (barrier_Cpm * barrier_PM q R ‖Φ₁ b -
    Y‖ Λ K v x (Fintype.card (Site l)) (Fintype.card (Site l ⊕ Site l)) (∑ y, ‖matD1 Φ₁ b y‖ ^ 2) +
    q * R ^ (q - 1) * (Fintype.card (Site l ⊕ Site l) * (K * Δ ^ 2 * (2 + Fintype.card
    (Site l)))) + q ^ 2 * R ^ (q - 2) * (v * ∑ y, ‖matD1 Φ₁ b y - (((Real.sqrt β₁)⁻¹ : ℝ) : ℂ) •
    (Y * B' y * Y)‖ * (‖matD1 Φ₁ b y‖ + ‖(((Real.sqrt β₁)⁻¹ : ℝ) : ℂ) • (Y * B' y * Y)‖))) := by
  set G : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun y => matD1 Φ₁ b y with hG
  set κ : ℝ := (Real.sqrt β₁)⁻¹ with hκ
  set H : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
    fun y => ((κ : ℝ) : ℂ) • (Y * B' y * Y) with hH
  set cl : ℝ := ∑ u, |c u| with hcl
  have hcl0 : 0 ≤ cl := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr0 : 0 ≤ Real.sqrt v * x := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  obtain ⟨hFO, -⟩ := bar_first_order hK hΔ hv0 hv hvβ hβ₀ hβ₀1 hr0 hY hcap0 hcap1 htime hlapRe
    hlapIm hdrift
  obtain ⟨hCpm, hmean⟩ := Classical.choose_spec polyStep_mean
  have hM := hmean (Site l) (Site l ⊕ Site l) Φ₁ b Y (fun y => ‖G y‖) q R ‖Φ₁ b -
    Y‖ Λ K v x hR (norm_nonneg _) hΛ0 hK hv0 hx hcap1 ((bar_matOpLe_iff' Y hR.le).2 hYR)
    ((bar_matOpLe_iff' _ (norm_nonneg _)).2 le_rfl) (fun y => (bar_matOpLe_iff' _
    (norm_nonneg _)).2 le_rfl) (fun w hw => (bar_matOpLe_iff' _ hΛ0).2 (hΛ w hw)) hsmall
  set PMv := barrier_PM q R ‖Φ₁ b - Y‖ Λ K v x (Fintype.card (Site l))
    (Fintype.card (Site l ⊕ Site l)) (∑ y, ‖G y‖ ^ 2) with hPMv
  have hPM0 : 0 ≤ PMv := by
    simp only [hPMv, barrier_PM, gaussTail]; have := Real.sqrt_nonneg v
    have hx0 : 0 ≤ x := (by linarith); positivity
  have hMn : ‖polyMean x b v Φ₁ q - Y ^ q -
      powD1 Y (Φ₁ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ₁ b) q -
      ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ₁ b y) (matD1 Φ₁ b y) q‖ ≤ barrier_Cpm * PMv := by
    have h := (bar_matOpLe_iff _ _).1 hM
    have h0 : 0 ≤ barrier_Cpm * PMv := mul_nonneg hCpm.le hPM0
    exact h.trans (le_of_eq (abs_of_nonneg h0))
  set E := Φ₁ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ₁ b - ((Δ : ℝ) : ℂ) • (Y * J * Y) with hE
  have hsplit : barrier_L c (polyMean x b v Φ₁ q) - barrier_L c (Y ^ q) = barrier_L c
      (polyMean x b v Φ₁ q - Y ^ q - powD1 Y (Φ₁ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ₁ b) q -
      ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ₁ b y) (matD1 Φ₁ b y) q) + Δ * barrier_L c
      (∑ a ∈ Finset.Icc 1 q, Y ^ a * J * Y ^ (q + 1 - a)) + barrier_L c (powD1 Y E q) + v / 2 *
      ∑ y, barrier_L c (powD2 Y (G y) (G y) q) := by
    have e1 : Φ₁ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ₁ b = ((Δ : ℝ) : ℂ) • (Y * J * Y) + E := by
      rw [hE]; abel
    rw [e1, bar_powD1_add, bar_powD1_smul, powD1_conj]
    simp only [barrier_L_sub, barrier_L_add, barrier_L_smul, barrier_L_sum, hG]
    ring
  rw [hsplit]
  have hHsum : ∑ y, barrier_L c (powD2 Y (H y) (H y) q) = 2 * (κ * κ) *
      barrier_L c (∑ a ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 (q - a),
        Y ^ a * (∑ y, B' y * Y ^ (q + 2 - a - d) * B' y) * Y ^ d) := by
    rw [← barrier_L_sum, hH]
    simp only
    rw [bar_powD2_conj_sum]
    have e : ((2 : ℂ) * ((κ : ℂ) * (κ : ℂ))) = ((2 * (κ * κ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, barrier_L_smul]
  have hκκ : κ * κ = β₁⁻¹ := by rw [hκ, ← mul_inv, Real.mul_self_sqrt hβ₁.le]
  have hrep := bar_ito_replace (G := G) (H := H) hYR c q
  have hIto : v / 2 * ∑ y, barrier_L c (powD2 Y (G y) (G y) q) ≤
      v / β₁ * barrier_L c (∑ a ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 (q - a),
          Y ^ a * (∑ y, B' y * Y ^ (q + 2 - a - d) * B' y) * Y ^ d) +
        cl * (q ^ 2 * R ^ (q - 2) * (v * ∑ y, ‖G y - H y‖ * (‖G y‖ + ‖H y‖))) := by
    rw [hHsum, hκκ] at hrep
    have h1 := (abs_le.1 hrep).2
    have hv2 : 0 ≤ v / 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hv2
    have e : v / 2 * (2 * β₁⁻¹ * barrier_L c (∑ a ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 (q - a),
          Y ^ a * (∑ y, B' y * Y ^ (q + 2 - a - d) * B' y) * Y ^ d)) =
        v / β₁ * barrier_L c (∑ a ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 (q - a),
          Y ^ a * (∑ y, B' y * Y ^ (q + 2 - a - d) * B' y) * Y ^ d) := by
      field_simp
    have e2 : v / 2 * (cl * (2 * q ^ 2 * R ^ (q - 2)) * ∑ y, ‖G y - H y‖ * (‖G y‖ + ‖H y‖)) =
        cl * (q ^ 2 * R ^ (q - 2) * (v * ∑ y, ‖G y - H y‖ * (‖G y‖ + ‖H y‖))) := by ring
    nlinarith
  have hE1 : barrier_L c (polyMean x b v Φ₁ q - Y ^ q -
        powD1 Y (Φ₁ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ₁ b) q -
        ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ₁ b y) (matD1 Φ₁ b y) q) ≤ cl * (barrier_Cpm * PMv) :=
    (le_abs_self _).trans ((barrier_L_le c _).trans (mul_le_mul_of_nonneg_left hMn hcl0))
  have hE2 : barrier_L c (powD1 Y E q) ≤ cl * (q * R ^ (q - 1) *
      (Fintype.card (Site l ⊕ Site l) * (K * Δ ^ 2 * (2 + Fintype.card (Site l))))) := by
    refine (le_abs_self _).trans ((barrier_L_le c _).trans (mul_le_mul_of_nonneg_left ?_ hcl0))
    refine (bar_powD1_norm Y E hYR q).trans ?_
    exact mul_le_mul_of_nonneg_left hFO (by positivity)
  have : cl * (barrier_Cpm * PMv) + cl * (q * R ^ (q - 1) *
      (Fintype.card (Site l ⊕ Site l) * (K * Δ ^ 2 * (2 + Fintype.card (Site l))))) +
      cl * (q ^ 2 * R ^ (q - 2) * (v * ∑ y, ‖G y - H y‖ * (‖G y‖ + ‖H y‖))) =
      cl * (barrier_Cpm * PMv + q * R ^ (q - 1) * (Fintype.card (Site l ⊕ Site l) *
        (K * Δ ^ 2 * (2 + Fintype.card (Site l)))) +
        q ^ 2 * R ^ (q - 2) * (v * ∑ y, ‖G y - H y‖ * (‖G y‖ + ‖H y‖))) := by ring
  linarith
/-- The linear coefficients of one step: with `G_y = κYB'_yY + F_y`,
`∑_y ℓ(D(Y^q)[G_y])² ≤ 2κ²∑_y ℓ(∑_a Y^aB'_yY^{q+1−a})² + 2(|c|_1qR^{q−1})²∑_y‖F_y‖²`. -/
private theorem bar_lin_step {Y : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {G : Site l →
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B' : Site l → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} {κ R : ℝ} (hYR : ‖Y‖ ≤ R) (c : Site l ⊕ Site l → ℝ) (q : ℕ) :
    ∑ y, barrier_L c (powD1 Y (G y) q) ^ 2 ≤ 2 * κ ^ 2 * (∑ y, barrier_L c (∑ a ∈ Finset.Icc 1 q,
    Y ^ a * B' y * Y ^ (q + 1 - a)) ^ 2) + 2 * ((∑ u, |c u|) * (q * R ^ (q - 1))) ^ 2 * ∑ y,
    ‖G y - ((κ : ℝ) : ℂ) • (Y * B' y * Y)‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  set F := G y - ((κ : ℝ) : ℂ) • (Y * B' y * Y) with hF
  have e : G y = ((κ : ℝ) : ℂ) • (Y * B' y * Y) + F := by rw [hF]; abel
  have hcl0 : 0 ≤ ∑ u, |c u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : |barrier_L c (powD1 Y F q)| ≤ (∑ u, |c u|) * (q * R ^ (q - 1)) * ‖F‖ := by
    calc |barrier_L c (powD1 Y F q)| ≤ (∑ u, |c u|) * ‖powD1 Y F q‖ := barrier_L_le c _
      _ ≤ (∑ u, |c u|) * (q * R ^ (q - 1) * ‖F‖) :=
          mul_le_mul_of_nonneg_left (bar_powD1_norm Y _ hYR q) hcl0
      _ = _ := by ring
  have e1 : powD1 Y (G y) q = powD1 Y (((κ : ℝ) : ℂ) • (Y * B' y * Y)) q + powD1 Y F q := by
    conv_lhs => rw [e]
    exact bar_powD1_add Y _ _ q
  rw [e1, barrier_L_add, bar_powD1_conj_smul]
  have e2 : barrier_L c ((((κ : ℝ) : ℂ)) • ∑ a ∈ Finset.Icc 1 q, Y ^ a * B' y * Y ^ (q + 1 - a)) =
      κ * barrier_L c (∑ a ∈ Finset.Icc 1 q, Y ^ a * B' y * Y ^ (q + 1 - a)) := barrier_L_smul _ _ _
  rw [e2]
  set A := barrier_L c (∑ a ∈ Finset.Icc 1 q, Y ^ a * B' y * Y ^ (q + 1 - a))
  set Bv := barrier_L c (powD1 Y F q)
  have h2 : Bv ^ 2 ≤ ((∑ u, |c u|) * (q * R ^ (q - 1))) ^ 2 * ‖F‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs Bv]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [sq_nonneg (κ * A - Bv)]
end Drift

section Prob
variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
/-- The centred frozen increment `F(S, g_k) − ∫F(S, ·)dγ` of step `k₀ + i` (zero after the last
step). -/
def barrier_Qinc {β : Type} (k₀ : ℕ) (S : ℕ → GridSpace ι n Ωs → β)
    (F : ℕ → β → (ι → ℝ) → ℝ) (i : ℕ) (ω : GridSpace ι n Ωs) : ℝ :=
  if k₀ + i < n then F i (S i ω) (drawAt ω (k₀ + i)) - ∫ w, F i (S i ω) w ∂stdGauss ι else 0
/-- The sum of the centred frozen increments. -/
def barrier_SQ {β : Type} (k₀ : ℕ) (S : ℕ → GridSpace ι n Ωs → β)
    (F : ℕ → β → (ι → ℝ) → ℝ) (j : ℕ) (ω : GridSpace ι n Ωs) : ℝ :=
  ∑ i ∈ Finset.range j, barrier_Qinc k₀ S F i ω
omit [Fintype ι] [∀ k, MeasurableSpace (Ωs k)] in
private theorem bar_drawAt_eq {k : ℕ} (hk : k < n) (ω : GridSpace ι n Ωs) :
    drawAt ω k = ω.2.1 ⟨k, hk⟩ := by
  simp only [drawAt, dite_eq_left hk]
/-- Azuma for the centred frozen increments, conditional on an event of the past at `k₀`. -/
private theorem bar_azuma {β : Type} [MeasurableSpace β] (k₀ K : ℕ) (S : ℕ → GridSpace ι n Ωs →
    β) (hS : ∀ i, Measurable[gridPast (k₀ + i)] (S i)) (F : ℕ → β → (ι → ℝ) → ℝ) (hF :
    ∀ i, Measurable (Function.uncurry (F i))) (Bq : ℕ → ℝ) (hB : ∀ i s w, |F i s w| ≤ Bq i) (A :
    Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A) (r : ℝ) (hr : 0 < r) :
    (gridMeasure P).real (A ∩ {ω | ∃ j ≤ K, r ≤ |barrier_SQ k₀ S F j ω|}) ≤ 2 * Real.exp
    (-r ^ 2 / (2 * ∑ i ∈ Finset.range K, (2 * Bq i) ^ 2)) * (gridMeasure P).real A := by
  have : IsProbabilityMeasure (stdGauss ι) := bar_stdGauss_prob
  have hP : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hint_meas : ∀ i, Measurable fun s => ∫ w, F i s w ∂stdGauss ι := fun i =>
    ((hF i).stronglyMeasurable.integral_prod_right' (ν := stdGauss ι)).measurable
  have hIm : ∀ i, Measurable[gridPast (k₀ + i)] fun ω => ∫ w, F i (S i ω) w ∂stdGauss ι :=
    fun i => (hint_meas i).comp (hS i)
  have hdraw : ∀ i, Measurable[gridPast (k₀ + i + 1)] fun ω : GridSpace ι n Ωs =>
      drawAt ω (k₀ + i) := by
    intro i
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + i + 1)
    by_cases h : k₀ + i < n
    · simp only [drawAt, dite_eq_left h]; exact Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le (⟨k₀ + i, h⟩ : Fin n) (Nat.lt_succ_self _) le_rfl))
    · simp only [drawAt, dite_eq_right h]; exact measurable_const
  have hQm : ∀ i, Measurable[gridPast (k₀ + (i + 1))] (barrier_Qinc k₀ S F i) := by
    intro i; let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (i + 1))
    unfold barrier_Qinc; by_cases h : k₀ + i < n
    · simp only [h, ite_true]
      have h1 : Measurable fun ω : GridSpace ι n Ωs => (S i ω, drawAt ω (k₀ + i)) :=
        ((hS i).mono (gridPast_mono (by omega)) le_rfl).prodMk (hdraw i)
      exact ((hF i).comp h1).sub ((hIm i).mono (gridPast_mono (by omega)) le_rfl)
    · simp only [h, ite_false]; exact measurable_const
  have hY : ∀ j, Measurable[gridPast (k₀ + j)] (barrier_SQ k₀ S F j) := by
    intro j; let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j); unfold barrier_SQ
    refine Finset.measurable_sum _ fun i hi => ?_
    rw [Finset.mem_range] at hi; exact (hQm i).mono (gridPast_mono (by omega)) le_rfl
  have hinc : ∀ j ω, |barrier_SQ k₀ S F (j + 1) ω - barrier_SQ k₀ S F j ω| ≤ 2 * Bq j := by
    intro j ω; simp only [barrier_SQ, Finset.sum_range_succ, add_sub_cancel_left, barrier_Qinc]
    split_ifs
    · refine (abs_sub _ _).trans ?_; have h1 := hB j (S j ω) (drawAt ω (k₀ + j))
      have h2 : |∫ w, F j (S j ω) w ∂stdGauss ι| ≤ Bq j := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := Bq j) (Filter.Eventually.of_forall
          fun w => ?_)).trans (by simp)
        rw [Real.norm_eq_abs]; exact hB j _ w
      linarith
    · simp only [abs_zero]; have := (abs_nonneg _).trans (hB j (S j ω) 0); linarith
  have hmean : ∀ j, (gridMeasure P)[fun ω => barrier_SQ k₀ S F (j + 1) ω - barrier_SQ k₀ S F j ω |
      gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0 := by
    intro j
    have e : (fun ω => barrier_SQ k₀ S F (j + 1) ω - barrier_SQ k₀ S F j ω) = barrier_Qinc k₀ S F j := by
      funext ω; simp only [barrier_SQ, Finset.sum_range_succ, add_sub_cancel_left]
    rw [e]
    by_cases h : k₀ + j < n
    · have e2 : barrier_Qinc k₀ S F j = fun ω => F j (S j ω) (ω.2.1 ⟨k₀ + j, h⟩) -
          ∫ w, F j (S j ω) w ∂stdGauss ι := by
        funext ω
        simp only [barrier_Qinc, h, ite_true, bar_drawAt_eq h]
      rw [e2]; have hm := gridPast_le (ι := ι) (n := n) (Ωs := Ωs) (k₀ + j)
      have hbd : ∀ ω, |F j (S j ω) (ω.2.1 ⟨k₀ + j, h⟩)| ≤ Bq j := fun ω => hB j _ _
      have hmeas1 : Measurable fun ω : GridSpace ι n Ωs => F j (S j ω) (ω.2.1 ⟨k₀ + j, h⟩) :=
        (hF j).comp (((hS j).mono hm le_rfl).prodMk
          ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)))
      have hint1 : Integrable (fun ω => F j (S j ω) (ω.2.1 ⟨k₀ + j, h⟩)) (gridMeasure P) :=
        Integrable.of_bound hmeas1.aestronglyMeasurable (Bq j)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbd ω)
      have hint2 : Integrable (fun ω => ∫ w, F j (S j ω) w ∂stdGauss ι) (gridMeasure P) := by
        refine Integrable.of_bound ((hIm j).mono hm le_rfl).aestronglyMeasurable (Bq j)
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := Bq j) (Filter.Eventually.of_forall
          fun w => ?_)).trans (by simp)
        rw [Real.norm_eq_abs]; exact hB j _ w
      have hfr := grid_freeze P (ι := ι) ⟨k₀ + j, h⟩ (S j) (hS j) (F j) (hF j) hint1
      have hc2 : (gridMeasure P)[fun ω => ∫ w, F j (S j ω) w ∂stdGauss ι | gridPast (k₀ + j)] =
          fun ω => ∫ w, F j (S j ω) w ∂stdGauss ι :=
        condExp_of_stronglyMeasurable hm (hIm j).stronglyMeasurable hint2
      refine (condExp_sub hint1 hint2 _).trans ?_; rw [hc2]; filter_upwards [hfr] with ω hω
      simp only [Pi.sub_apply, Pi.zero_apply]; rw [hω]; simp
    · have e2 : barrier_Qinc k₀ S F j = fun _ => (0 : ℝ) := by
        funext ω; simp only [barrier_Qinc, h, ite_false]
      rw [e2]; rw [condExp_const (gridPast_le _) (0 : ℝ)]; rfl
  have hY0 : ∀ ω, barrier_SQ k₀ S F 0 ω = 0 := fun ω => by simp [barrier_SQ]
  exact grid_condAzuma ι n Ωs P k₀ K (barrier_SQ k₀ S F) (fun i => 2 * Bq i) A hY hY0 hinc hmean hA r hr
/-- The cut-off linear coefficients: `a` where `v∑_y a_y² ≤ c`, zero elsewhere. -/
def barrier_Cut (v c : ℝ) (a : ι → ℝ) : ι → ℝ := if v * ∑ y, a y ^ 2 ≤ c then a else 0
omit [Fintype ι] in private theorem bar_cut_sq {v c : ℝ} (hc : 0 ≤ c) (a : ι → ℝ) [Fintype ι] :
    v * ∑ y, barrier_Cut v c a y ^ 2 ≤ c := by
  unfold barrier_Cut
  split_ifs with h
  · exact h
  · simp [hc]
omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem bar_cut_measurable {m : MeasurableSpace (GridSpace ι n Ωs)} (v c : ℝ)
    {a : GridSpace ι n Ωs → ι → ℝ} (ha : ∀ y, Measurable fun ω => a ω y) (y : ι) :
    Measurable fun ω => barrier_Cut v c (a ω) y := by
  unfold barrier_Cut
  have hs : MeasurableSet {ω | v * ∑ y, a ω y ^ 2 ≤ c} := measurableSet_le ((Finset.measurable_sum _
    fun y _ => (ha y).pow_const 2).const_mul v) measurable_const
  have e : (fun ω => (if v * ∑ y, a ω y ^ 2 ≤ c then a ω else 0) y) =
      fun ω => if v * ∑ y, a ω y ^ 2 ≤ c then a ω y else 0 := by
    funext ω; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite hs (ha y) measurable_const
/-- The linear chaos `∑_{i<k} 1_box √v ∑_y a_{i,y}g_{i,y}` of the steps after `k₀`. -/
def barrier_SL (g : GridNodes n) (γ x : ℝ) (k₀ : ℕ) (a : ℕ → GridSpace ι n Ωs → ι → ℝ) (k : ℕ)
    (ω : GridSpace ι n Ωs) : ℝ := ∑ i ∈ Finset.range k, boxInd x (drawAt ω (k₀ + i)) *
    Real.sqrt (g.stepVarN γ (k₀ + i)) * ∑ y, a i ω y * drawAt ω (k₀ + i) y
/-- The maximal inequality for the cut-off linear chaos, conditional on an event of the past. -/
private theorem bar_linMax (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) (k₀ K : ℕ)
    (a : ℕ → GridSpace ι n Ωs → ι → ℝ) (ha : ∀ i y, Measurable[gridPast (k₀ + i)] fun ω => a i ω y)
    (cL : ℕ → ℝ) (hcL : ∀ i, 0 ≤ cL i) (hσ : 0 < ∑ i ∈ Finset.range K, cL i)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A) (r : ℝ) (hr : 0 ≤ r) :
    (gridMeasure P).real (A ∩ {ω | ∃ k ≤ K, r ≤ |barrier_SL g γ x k₀
        (fun i ω => barrier_Cut (g.stepVarN γ (k₀ + i)) (cL i) (a i ω)) k ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * ∑ i ∈ Finset.range K, cL i)) * (gridMeasure P).real A := by
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := bar_stepVarN_nonneg g hγ.le
  set σ := Real.sqrt (∑ i ∈ Finset.range K, cL i) with hσdef
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσ
  have hσ2 : σ ^ 2 = ∑ i ∈ Finset.range K, cL i := Real.sq_sqrt hσ.le
  let aa : ℕ → GridSpace ι n Ωs → ι → ℝ := fun j ω =>
    if k₀ ≤ j then barrier_Cut (g.stepVarN γ j) (cL (j - k₀)) (a (j - k₀) ω) else 0
  have haa : ∀ j y, Measurable[gridPast j] fun ω => aa j ω y := by
    intro j y; by_cases hj : k₀ ≤ j
    · simp only [aa, hj, ite_true]
      have := bar_cut_measurable (m := gridPast (k₀ + (j - k₀))) (g.stepVarN γ j) (cL (j - k₀))
        (a := a (j - k₀)) (fun y => ha (j - k₀) y) y
      rwa [show k₀ + (j - k₀) = j by omega] at this
    · simp only [aa, hj, ite_false]; exact @measurable_const _ _ _ (gridPast j) _
  have hbr : ∀ i < (1 : ℕ), ∀ ω, ∑ j ∈ Finset.Ico (k₀ + i * K) (k₀ + (i + 1) * K),
      g.stepVarN γ j * ∑ y, aa j ω y ^ 2 ≤ σ ^ 2 := by
    intro i hi ω
    obtain rfl : i = 0 := by omega
    rw [hσ2, Finset.sum_Ico_eq_sum_range]
    simp only [zero_mul, add_zero, zero_add, one_mul, add_tsub_cancel_left]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [aa, show k₀ ≤ k₀ + i by omega, ite_true, add_tsub_cancel_left]
    exact bar_cut_sq (hcL i) _
  have hu : Monotone fun i : ℕ => k₀ + i * K := fun i j h => by
    simp only; exact Nat.add_le_add_left (Nat.mul_le_mul_right K h) k₀
  have hA' : MeasurableSet[gridPast (k₀ + 0 * K)] A := by rw [zero_mul, add_zero]; exact hA
  have h := grid_condUnitMax ι n Ωs P g γ x σ r 1 (fun i => k₀ + i * K) aa A hγ hσ0 hr hu haa hbr
    hA'
  rw [hσ2] at h
  have : IsProbabilityMeasure (stdGauss ι) := bar_stdGauss_prob
  have hP : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (h.trans (le_of_eq (by ring)))
  rintro ω ⟨hωA, k, hk, hkr⟩
  refine ⟨hωA, 0, Nat.one_pos, k₀ + k, by simp, by simp; omega, ?_⟩
  refine hkr.trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [zero_mul, add_zero, add_tsub_cancel_left, barrier_SL]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [aa, show k₀ ≤ k₀ + i by omega, ite_true, add_tsub_cancel_left]
end Prob

/-! ### The ratio recursion -/
/-- Weighted martingale sums: `|∑_{i<m} w_i(N_{i+1} − N_i)| ≤ 2r` for increasing weights in
`[0, 1]` and `|N_k| ≤ r` (`N_0 = 0`). -/
private theorem bar_abel (w N : ℕ → ℝ) (m : ℕ) (r : ℝ) (hN0 : N 0 = 0) (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1) (hwm : Monotone w) (hN : ∀ k ≤ m, |N k| ≤ r) :
    ∑ i ∈ Finset.range m, w i * (N (i + 1) - N i) ≤ 2 * r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.range_zero, Finset.sum_empty]; have := (abs_nonneg _).trans (hN 0 le_rfl)
    linarith
  have h := (grid_duhamel.2 ℝ w N m r hm hN0 hw0 hwm (fun k hk => by
    rw [Real.norm_eq_abs]; exact hN k hk))
  simp only [smul_eq_mul, Real.norm_eq_abs] at h
  have hr : 0 ≤ r := (abs_nonneg _).trans (hN 0 (Nat.zero_le _))
  have := mul_le_mul_of_nonneg_left (hw1 (m - 1)) (show (0 : ℝ) ≤ 2 * r by positivity)
  linarith [le_abs_self (∑ i ∈ Finset.range m, w i * (N (i + 1) - N i))]
/-- The ratio recursion `X_{i+1} = e^{−λΔ_i}(X_i + L_i + Q_i + D_i)` with `D_i ≤ λΔ_i/8 + e_i` and
both martingales at most `r` up to `m`: `X_m ≤ max(X_0, 0) + 1/8 + 4r + ∑_{i<m} e_i`. -/
private theorem bar_ratio (X Δ L Q D e : ℕ → ℝ) (lam r : ℝ) (hlam : 0 ≤ lam) (hΔ : ∀ i, 0 ≤ Δ i)
    (he : ∀ i, 0 ≤ e i) (m : ℕ) (hrec : ∀ i < m, X (i + 1) = Real.exp (-(lam * Δ i)) * (X i +
    L i + Q i + D i)) (hD : ∀ i < m, D i ≤ lam * Δ i / 8 + e i) (hL : ∀ k ≤ m, |∑ i ∈ Finset.range
    k, L i| ≤ r) (hQ : ∀ k ≤ m, |∑ i ∈ Finset.range k, Q i| ≤ r) : X m ≤ max (X 0) 0 + 1 / 8 + 4 *
    r + ∑ i ∈ Finset.range m, e i := by
  set T : ℕ → ℝ := fun i => ∑ j ∈ Finset.range i, Δ j with hT
  set W : ℕ → ℝ := fun i => Real.exp (-(lam * (T m - T i))) with hW
  have hTmono : Monotone T := by
    intro a b hab; simp only [hT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun j _ _ => hΔ j
  have hW0 : ∀ i, 0 ≤ W i := fun i => (Real.exp_pos _).le
  have hWle : ∀ i ≤ m, W i ≤ 1 := by
    intro i hi; refine Real.exp_le_one_iff.2 ?_; have := hTmono hi; nlinarith
  have hWsucc : ∀ i, W (i + 1) = W i * Real.exp (lam * Δ i) := by
    intro i; simp only [hW, hT, Finset.sum_range_succ, ← Real.exp_add]; ring_nf
  have key : ∀ k, k ≤ m → X k * Real.exp (lam * T k) =
      X 0 + ∑ i ∈ Finset.range k, Real.exp (lam * T i) * (L i + Q i + D i) := by
    intro k
    induction k with
    | zero => intro _; simp [hT]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega), hrec k (by omega)]
      have e1 : T (k + 1) = T k + Δ k := by simp [hT, Finset.sum_range_succ]
      rw [e1, mul_add lam, Real.exp_add]
      have : Real.exp (-(lam * Δ k)) * Real.exp (lam * Δ k) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (-(lam * Δ k)) * (X k + L k + Q k + D k) *
            (Real.exp (lam * T k) * Real.exp (lam * Δ k))
          = (Real.exp (-(lam * Δ k)) * Real.exp (lam * Δ k)) *
              ((X k + L k + Q k + D k) * Real.exp (lam * T k)) := by ring
        _ = _ := by rw [this]; ring
  have hXm : X m = W 0 * X 0 + ∑ i ∈ Finset.range m, W i * (L i + Q i + D i) := by
    have h := key m le_rfl; have hE : Real.exp (lam * T m) ≠ 0 := (Real.exp_pos _).ne'
    have hWi : ∀ i, W i = Real.exp (lam * T i) / Real.exp (lam * T m) := by
      intro i; simp only [hW]; rw [← Real.exp_sub]; ring_nf
    have hT0 : T 0 = 0 := (by simp [hT]); have e3 : ∑ i ∈ Finset.range m, W i * (L i + Q i + D i) =
        (∑ i ∈ Finset.range m, Real.exp (lam * T i) * (L i + Q i + D i)) /
          Real.exp (lam * T m) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hWi]; ring
    rw [e3, hWi 0, hT0, mul_zero, Real.exp_zero]; field_simp; linarith
  have hX0 : W 0 * X 0 ≤ max (X 0) 0 := by
    rcases le_total 0 (X 0) with h | h
    · exact (mul_le_of_le_one_left h (hWle 0 (Nat.zero_le _))).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos (hW0 0) h).trans (le_max_right _ _)
  have hWm : Monotone W := by
    intro a b hab; simp only [hW]; refine Real.exp_le_exp.2 ?_; have := hTmono hab; nlinarith
  set W' : ℕ → ℝ := fun i => min (W i) 1 with hW'
  have hW'eq : ∀ i < m, W' i = W i := fun i hi => min_eq_left (hWle i hi.le)
  have hW'0 : ∀ i, 0 ≤ W' i := fun i => le_min (hW0 i) zero_le_one
  have hW'1 : ∀ i, W' i ≤ 1 := fun i => min_le_right _ _
  have hW'm : Monotone W' := fun a b hab => min_le_min_right 1 (hWm hab)
  have hLs : ∑ i ∈ Finset.range m, W i * L i ≤ 2 * r := by
    have h := bar_abel W' (fun k => ∑ i ∈ Finset.range k, L i) m r (by simp) hW'0 hW'1 hW'm hL
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) h
    rw [Finset.mem_range] at hi; simp only [Finset.sum_range_succ, add_sub_cancel_left, hW'eq i hi]
  have hQs : ∑ i ∈ Finset.range m, W i * Q i ≤ 2 * r := by
    have h := bar_abel W' (fun k => ∑ i ∈ Finset.range k, Q i) m r (by simp) hW'0 hW'1 hW'm hQ
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) h
    rw [Finset.mem_range] at hi; simp only [Finset.sum_range_succ, add_sub_cancel_left, hW'eq i hi]
  have hDs : ∑ i ∈ Finset.range m, W i * D i ≤ 1 / 8 + ∑ i ∈ Finset.range m, e i := by
    have h1 : ∀ i ∈ Finset.range m, W i * D i ≤ (W (i + 1) - W i) / 8 + e i := by
      intro i hi; rw [Finset.mem_range] at hi
      have hD' := mul_le_mul_of_nonneg_left (hD i hi) (hW0 i)
      have hexp : lam * Δ i ≤ Real.exp (lam * Δ i) - 1 := by
        linarith [Real.add_one_le_exp (lam * Δ i)]
      have h2 : W i * (lam * Δ i) ≤ W (i + 1) - W i := by
        rw [hWsucc]; have := mul_le_mul_of_nonneg_left hexp (hW0 i); linarith
      have h3 : W i * e i ≤ e i := mul_le_of_le_one_left (he i) (hWle i hi.le); nlinarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub (f := W)]
    have := hWle m le_rfl; have := hW0 0; linarith
  rw [hXm]
  have e2 : ∑ i ∈ Finset.range m, W i * (L i + Q i + D i) = (∑ i ∈ Finset.range m, W i * L i) +
      (∑ i ∈ Finset.range m, W i * Q i) + ∑ i ∈ Finset.range m, W i * D i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  linarith

/-! ### The barrier constants -/
/-- The constant of the ordinary drift bound. -/
def barrier_Cord : ℝ := Classical.choose highTrace_ordDrift
/-- The constant of the Itô drift bound. -/
def barrier_Cito (Cq : ℝ) : ℝ := if h : 0 < Cq then Classical.choose (highTrace_itoDrift Cq h) else 0
/-- The constant of the trace Itô drift bound. -/
def barrier_Ctr (Cq : ℝ) : ℝ :=
  if h : 0 < Cq then Classical.choose (highTrace_traceDrift Cq h) else 0
/-- The constant of the diagonal noise bound. -/
def barrier_CN (Cq K1 Cs L1 : ℝ) : ℝ :=
  if h : 0 < Cq ∧ 0 < L1 then Classical.choose (warm_diagNoise Cq K1 Cs L1 h.1 h.2) else 0
/-- The constant of the trace noise bound. -/
def barrier_CTN (Cq K1 Cs L1 : ℝ) : ℝ :=
  if h : 0 < Cq ∧ 0 < L1 then Classical.choose (highTrace_traceNoise Cq K1 Cs L1 h.1 h.2) else 0
private theorem barrier_Cord_pos : 0 < barrier_Cord := (Classical.choose_spec highTrace_ordDrift).1
private theorem barrier_Cito_pos {Cq : ℝ} (hCq : 0 < Cq) : 0 < barrier_Cito Cq := by
  rw [barrier_Cito, dif_pos hCq]; exact (Classical.choose_spec (highTrace_itoDrift Cq hCq)).1
private theorem barrier_Ctr_pos {Cq : ℝ} (hCq : 0 < Cq) : 0 < barrier_Ctr Cq := by
  rw [barrier_Ctr, dif_pos hCq]; exact (Classical.choose_spec (highTrace_traceDrift Cq hCq)).1
private theorem barrier_CN_pos {Cq K1 Cs L1 : ℝ} (hCq : 0 < Cq) (hL1 : 0 < L1) : 0 < barrier_CN Cq K1 Cs L1 := by
  rw [barrier_CN, dif_pos ⟨hCq, hL1⟩]
  exact (Classical.choose_spec (warm_diagNoise Cq K1 Cs L1 hCq hL1)).1
private theorem barrier_CTN_pos {Cq K1 Cs L1 : ℝ} (hCq : 0 < Cq) (hL1 : 0 < L1) :
    0 < barrier_CTN Cq K1 Cs L1 := by
  rw [barrier_CTN, dif_pos ⟨hCq, hL1⟩]
  exact (Classical.choose_spec (highTrace_traceNoise Cq K1 Cs L1 hCq hL1)).1

section Tests
variable {l : ℕ} [NeZero l]
/-- The barriers with `≤`. -/
def Barrier_Le (K1 : ℝ) (w : Site l → ℝ) (R : ℝ) (p : ℕ) (Z : Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ) : Prop := (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤
    Aj K1 w R j v) ∧ (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p)
private theorem barrier_Le_of_barriers {K1 : ℝ} {w : Site l → ℝ} {R : ℝ} {p : ℕ} {Z : Matrix
    (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (h : Barriers K1 w R p Z) : Barrier_Le K1 w R p Z :=
    ⟨fun v j hj => (h.1 v j hj).le, h.2.le⟩
omit [NeZero l] in
private theorem bar_Aj_pos (K1 : ℝ) {w : Site l → ℝ} (hw : ∀ x, 0 < w x) {R : ℝ} (hR : 0 < R) {j : ℕ}
    (hj : 1 ≤ j) (v : Site l ⊕ Site l) : 0 < Aj K1 w R j v := by
  unfold Aj
  have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have := hw (pairOf v)
  have : 0 < (j : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast hj) _
  positivity
omit [NeZero l] in
private theorem bar_entry_sum_apply (s : Finset ℕ) (M : ℕ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
    (v : Site l ⊕ Site l) : (∑ a ∈ s, M a) v v = ∑ a ∈ s, M a v v := by
  rw [Matrix.sum_apply]
/-- The drift of a diagonal test: `Δℓ(∑_aY^aJY^{2j+1−a}) + κ₂ℓ(Itô) ≤ Δj(C_o + 2C_iK_*)A_j(v)`
for `κ₂ ≤ 2Δ` (§8.4.2). -/
private theorem bar_test_diag_drift {Cq K1 R : ℝ} (hCq : 0 < Cq) {p : ℕ} {w : Site l → ℝ}
    {Y J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B : Site l → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian) (hR : 0 < R) (hw : ∀ x, 0 < w x) (hp : 1 ≤ p)
    (hJ : OpLe2 J (1 / R)) (hB : PairNoise w Cq B) (hbar : Barrier_Le K1 w R p Y) (v :
    Site l ⊕ Site l) {j : ℕ} (hj : j ∈ Finset.Icc 1 p) {Δ κ₂ : ℝ} (hΔ : 0 ≤ Δ) (hκ0 : 0 ≤ κ₂)
    (hκ : κ₂ ≤ 2 * Δ) : Δ * barrier_L (Pi.single v 1) (∑ a ∈ Finset.Icc 1 (2 * j), Y ^ a * J *
    Y ^ (2 * j + 1 - a)) + κ₂ * barrier_L (Pi.single v 1) (∑ a ∈ Finset.Icc 1 (2 * j),
    ∑ d ∈ Finset.Icc 1 (2 * j - a), Y ^ a * (∑ y, B y * Y ^ (2 * j + 2 - a - d) * B y) * Y ^ d) ≤
    Δ * (j * (barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1))) * Aj K1 w R j v := by
  obtain ⟨-, hord⟩ := Classical.choose_spec highTrace_ordDrift
  have hito := (Classical.choose_spec (highTrace_itoDrift Cq hCq)).2
  have h1 := hord l K1 R (1 / R) p w Y J hY hR (by positivity) hw hp hJ hbar.1 hbar.2 v j hj
  have h2 := hito l K1 R p w Y B hY hR hw hp hB hbar.1 hbar.2 v j hj
  rw [barrier_L_single, barrier_L_single]
  have hA : 0 ≤ Aj K1 w R j v := (bar_Aj_pos K1 hw hR (Finset.mem_Icc.1 hj).1 v).le
  have hRR : R * (1 / R) = 1 := by field_simp
  have e1 : ((∑ a ∈ Finset.Icc 1 (2 * j), Y ^ a * J * Y ^ (2 * j + 1 - a)) v v).re ≤
      barrier_Cord * j * Aj K1 w R j v := by
    rw [bar_entry_sum_apply]
    refine (Complex.re_le_norm _).trans (h1.trans (le_of_eq ?_))
    rw [barrier_Cord]
    rw [mul_assoc (Classical.choose highTrace_ordDrift) R, hRR, mul_one]
  have e2 : ((∑ a ∈ Finset.Icc 1 (2 * j), ∑ d ∈ Finset.Icc 1 (2 * j - a),
        Y ^ a * (∑ y, B y * Y ^ (2 * j + 2 - a - d) * B y) * Y ^ d) v v).re ≤
      barrier_Cito Cq * (32 * max 1 K1) * j * Aj K1 w R j v := by
    rw [bar_entry_sum_apply]
    simp only [Matrix.sum_apply] at h2 ⊢
    refine (Complex.re_le_norm _).trans (h2.trans (le_of_eq ?_))
    rw [barrier_Cito, dif_pos hCq]
  have hK : 0 ≤ 32 * max 1 K1 := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hc0 : 0 ≤ barrier_Cito Cq := (barrier_Cito_pos hCq).le
  have e1' := mul_le_mul_of_nonneg_left e1 hΔ
  have e2' := mul_le_mul_of_nonneg_left e2 hκ0
  have e3 : κ₂ * (barrier_Cito Cq * (32 * max 1 K1) * j * Aj K1 w R j v) ≤
      2 * Δ * (barrier_Cito Cq * (32 * max 1 K1) * j * Aj K1 w R j v) :=
    mul_le_mul_of_nonneg_right hκ (by positivity)
  nlinarith
/-- The drift of the trace test: `Δℓ(∑_aY^aJY^{2p+1−a}) + κ₂ℓ(Itô) ≤ Δp(2 + 2C_tK_*)R^{2p}`
for `κ₂ ≤ 2Δ` (§8.4.2). -/
private theorem bar_test_trace_drift {Cq K1 R : ℝ} (hCq : 0 < Cq) {p : ℕ} {w : Site l → ℝ}
    {Y J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B : Site l → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian) (hR : 0 < R) (hw : ∀ x, 0 < w x) (hp : (1 +
    Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ p) (hJ : OpLe2 J (1 / R)) (hB :
    PairNoise w Cq B) (hbar : Barrier_Le K1 w R p Y) {Δ κ₂ : ℝ} (hΔ : 0 ≤ Δ) (hκ0 : 0 ≤ κ₂) (hκ :
    κ₂ ≤ 2 * Δ) : Δ * barrier_L (fun _ => 1) (∑ a ∈ Finset.Icc 1 (2 * p), Y ^ a * J * Y ^ (2 * p +
    1 - a)) + κ₂ * barrier_L (fun _ => 1) (∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 *
    p - a), Y ^ a * (∑ y, B y * Y ^ (2 * p + 2 - a - d) * B y) * Y ^ d) ≤ Δ * (p * (2 +
    2 * barrier_Ctr Cq * (32 * max 1 K1))) * R ^ (2 * p) := by
  have htr := (Classical.choose_spec (highTrace_traceDrift Cq hCq)).2
  have h1 := highTrace_traceOrd l R (1 / R) p Y J hY hR (by positivity) hJ hbar.2
  have h2 := htr l K1 R p w Y B hY hR hw hp hB hbar.1 hbar.2
  rw [barrier_L_one, barrier_L_one]
  have hRp : 0 ≤ R ^ (2 * p) := by positivity
  have e1 : (∑ a ∈ Finset.Icc 1 (2 * p), Y ^ a * J * Y ^ (2 * p + 1 - a)).trace.re ≤
      2 * p * R ^ (2 * p) := by
    rw [Matrix.trace_sum]
    refine (Complex.re_le_norm _).trans (h1.trans (le_of_eq ?_))
    rw [pow_succ]
    field_simp
  have e2 : (∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 * p - a),
        Y ^ a * (∑ y, B y * Y ^ (2 * p + 2 - a - d) * B y) * Y ^ d).trace.re ≤
      barrier_Ctr Cq * (32 * max 1 K1) * p * R ^ (2 * p) := by
    simp only [Matrix.trace_sum]
    refine (Complex.re_le_norm _).trans (h2.trans (le_of_eq ?_))
    rw [barrier_Ctr, dif_pos hCq]
  have hc0 : 0 ≤ barrier_Ctr Cq := (barrier_Ctr_pos hCq).le
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have e1' := mul_le_mul_of_nonneg_left e1 hΔ
  have e2' := mul_le_mul_of_nonneg_left e2 hκ0
  have e3 : κ₂ * (barrier_Ctr Cq * (32 * max 1 K1) * p * R ^ (2 * p)) ≤ 2 * Δ * (barrier_Ctr Cq *
      (32 * max 1 K1) * p * R ^ (2 * p)) := mul_le_mul_of_nonneg_right hκ (by positivity)
  nlinarith
private theorem bar_test_diag_noise {Cq K1 Cs L1 R σ : ℝ} (hCq : 0 < Cq) (hL1 : 0 < L1) {p : ℕ}
    {w : Site l → ℝ} {Y : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B : Site l → Matrix
    (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian) (hR : 4 * L1 ≤ R) (hσ : 0 < σ)
    (hw : ∀ x, 0 < w x) (hp : 1 ≤ p) (hB : PairNoise w Cq B) (hC : PairCols K1 Cs σ w Y)
    (hbar : Barrier_Le K1 w R p Y) (v : Site l ⊕ Site l) {j : ℕ} (hj : j ∈ Finset.Icc 1 p) :
    ∑ y, barrier_L (Pi.single v 1) (∑ a ∈ Finset.Icc 1 (2 * j), Y ^ a * B y * Y ^ (2 * j + 1 -
    a)) ^ 2 ≤ (barrier_CN Cq K1 Cs L1 * σ ^ 2 * j * Aj K1 w R j v) ^ 2 := by
  have h := (Classical.choose_spec (warm_diagNoise Cq K1 Cs L1 hCq hL1)).2 l R σ p w Y B hY hR hσ
    hw hp hB hC hbar.1 hbar.2 v j hj
  rw [barrier_CN, dif_pos ⟨hCq, hL1⟩]
  have h0 : 0 ≤ ∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * j), (Y ^ a * B i * Y ^ (2 * j + 1 - a)) v v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := Real.sqrt_le_sqrt (le_refl _) |>.trans h
  have h3 : ∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * j), (Y ^ a * B i * Y ^ (2 * j + 1 - a)) v v‖ ^ 2 ≤
      (Classical.choose (warm_diagNoise Cq K1 Cs L1 hCq hL1) * σ ^ 2 * j * Aj K1 w R j v) ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) h3
  rw [barrier_L_single, bar_entry_sum_apply, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
private theorem bar_test_trace_noise {Cq K1 Cs L1 R σ : ℝ} (hCq : 0 < Cq) (hL1 : 0 < L1) {p : ℕ}
    {w : Site l → ℝ} {Y : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B : Site l → Matrix
    (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian) (hR : 4 * L1 ≤ R) (hσ : 0 < σ)
    (hw : ∀ x, 0 < w x) (hp : (1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ p)
    (hB : PairNoise w Cq B) (hC : PairCols K1 Cs σ w Y) (hbar : Barrier_Le K1 w R p Y) :
    ∑ y, barrier_L (fun _ => 1) (∑ a ∈ Finset.Icc 1 (2 * p), Y ^ a * B y * Y ^ (2 * p + 1 -
    a)) ^ 2 ≤ (barrier_CTN Cq K1 Cs L1 * σ ^ 2 * p * R ^ (2 * p)) ^ 2 := by
  have h := (Classical.choose_spec (highTrace_traceNoise Cq K1 Cs L1 hCq hL1)).2 l R σ p w Y B hY
    hR hσ hw hp hB hC hbar.1 hbar.2
  rw [barrier_CTN, dif_pos ⟨hCq, hL1⟩]
  have h0 : 0 ≤ ∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * p), (Y ^ a * B i * Y ^ (2 * p + 1 - a)).trace‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * p), (Y ^ a * B i * Y ^ (2 * p + 1 - a)).trace‖ ^ 2 ≤
      (Classical.choose (highTrace_traceNoise Cq K1 Cs L1 hCq hL1) * σ ^ 2 * p *
        R ^ (2 * p)) ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) h3
  rw [barrier_L_one, Matrix.trace_sum, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
end Tests

/-! ### The step quantities -/
/-- `ε₁ = |n|·2K√v x`: the change of the field and of its gradients over one step. -/
def barrier_E1 (dn K v x : ℝ) : ℝ := dn * (2 * (K * (Real.sqrt v * x)))
/-- `τ̄ = |n|(Δ(R + dK) + KΔ²)`: the first-order change of the field at the start point. -/
def barrier_Tau (dn dd K Δ R : ℝ) : ℝ := dn * (Δ * (R + dd * K) + K * Δ ^ 2)
/-- `ε₂ = (τ̄ + ε₁)ν(2R + τ̄ + ε₁)`: the change of `ZB'Z` over one step, `ν ≥ ‖B'_y‖`. -/
def barrier_E2 (τ ε₁ ν R : ℝ) : ℝ := (τ + ε₁) * ν * (2 * R + τ + ε₁)
/-- `λ̄ = κ(R + τ̄ + ε₁)²ν + √d ε₁`: the Euclidean-to-operator bound of the gradients. -/
def barrier_Lam (κ R τ ε₁ ν dd : ℝ) : ℝ := κ * (R + τ + ε₁) ^ 2 * ν + Real.sqrt dd * ε₁

section Core
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
private theorem bar_sum_abs_le (c : Site l → ℝ) :
    ∑ y, |c y| ≤ Real.sqrt (Fintype.card (Site l)) * Real.sqrt (∑ y, c y ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun y => |c y|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le h
/-- One good step (the start node with its drift identity, the end node with its noise identity):
the first-order change, the gradients against the noise at the end node, and the
Euclidean-to-operator bound of the gradients. -/
private theorem bar_step_core {Φ₀ Φ₁ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b b' : Site l → ℝ} {J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B' : Site l →
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {d : Site l ⊕ Site l → Site l ⊕ Site l → ℂ}
    {K Δ v β₀ β₁ x R Ng Cq : ℝ} {w : Site l → ℝ} (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hv0 : 0 ≤ v) (hv :
    v ≤ Δ) (hvβ : |v - β₀ * Δ| ≤ Δ ^ 2) (hβ₀ : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) (hβ₁ : 0 < β₁) (hx : 1 ≤
    x) (hR : 0 < R) (hYR : ‖Φ₀ b‖ ≤ R) (hJ : ‖J‖ ≤ 1 / R) (hNg : 0 < Ng) (hw : ∀ x, 0 < w x ∧
    Ng⁻¹ ≤ w x) (hCq : 0 ≤ Cq) (hB : PairNoise w Cq B') (hcap0 : ∀ a c, DerivCap (fun z =>
    (Φ₀ z a c).re) b 0 K ∧ DerivCap (fun z => (Φ₀ z a c).im) b 0 K) (hcap1 : ∀ a c, DerivCap
    (fun z => (Φ₁ z a c).re) b (Real.sqrt v * x) K ∧ DerivCap (fun z => (Φ₁ z a c).im) b
    (Real.sqrt v * x) K) (htime : ∀ a c, ‖Φ₁ b a c - Φ₀ b a c - (Δ : ℂ) * d a c‖ ≤ K *
    Δ ^ 2) (hlapRe : ∀ a c, |laplacianAt (fun z => (Φ₁ z a c).re) b - laplacianAt (fun z =>
    (Φ₀ z a c).re) b| ≤ K * Δ) (hlapIm : ∀ a c, |laplacianAt (fun z => (Φ₁ z a c).im) b -
    laplacianAt (fun z => (Φ₀ z a c).im) b| ≤ K * Δ) (hdrift : ∀ a c, d a c + ((β₀ / 2 : ℝ) : ℂ) *
    ∑ y, iteratedFDeriv ℝ 2 (fun z => Φ₀ z a c) b (fun _ => Pi.single y 1) = (Φ₀ b * J *
    Φ₀ b) a c) (hb' : b' ∈ Metric.closedBall b (Real.sqrt v * x)) (hnoise : ∀ y a c,
    ((Real.sqrt β₁ : ℝ) : ℂ) * fderiv ℝ (fun z => Φ₁ z a c) b' (Pi.single y 1) = (Φ₁ b' * B' y *
    Φ₁ b') a c) : ‖Φ₁ b - Φ₀ b‖ ≤ barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card
    (Site l)) K Δ R ∧ ‖Φ₁ b' - Φ₁ b‖ ≤ barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x ∧
    (∀ y, ‖matD1 Φ₁ b y - (((Real.sqrt β₁)⁻¹ : ℝ) : ℂ) • (Φ₀ b * B' y * Φ₀ b)‖ ≤
    barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x + (Real.sqrt β₁)⁻¹ * barrier_E2
    (barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card (Site l)) K Δ R)
    (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x) (Real.sqrt (2 * Cq * Ng)) R) ∧ (∀ c :
    Site l → ℝ, ‖∑ y, ((c y : ℝ) : ℂ) • matD1 Φ₁ b y‖ ≤ barrier_Lam (Real.sqrt β₁)⁻¹ R
    (barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card (Site l)) K Δ R)
    (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x) (Real.sqrt (2 * Cq * Ng))
    (Fintype.card (Site l)) * Real.sqrt (∑ y, c y ^ 2)) := by
  set dn : ℝ := (Fintype.card (Site l ⊕ Site l) : ℝ) with hdn
  set dd : ℝ := (Fintype.card (Site l) : ℝ) with hdd
  set Y := Φ₀ b with hYdef
  set Y' := Φ₁ b' with hY'def
  set τ := barrier_Tau dn dd K Δ R with hτ
  set ε₁ := barrier_E1 dn K v x with hε₁
  set ν := Real.sqrt (2 * Cq * Ng) with hν
  set κ := (Real.sqrt β₁)⁻¹ with hκ
  have hr0 : 0 ≤ Real.sqrt v * x := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hYJY : ‖Y * J * Y‖ ≤ R := by
    calc ‖Y * J * Y‖ ≤ ‖Y‖ * ‖J‖ * ‖Y‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ R * (1 / R) * R := by gcongr
      _ = R := by field_simp
  obtain ⟨-, hT⟩ := bar_first_order hK hΔ hv0 hv hvβ hβ₀ hβ₀1 hr0 rfl hcap0 hcap1 htime hlapRe
    hlapIm hdrift
  have hτb : ‖Φ₁ b - Y‖ ≤ τ := by refine hT.trans ?_; simp only [hτ, barrier_Tau]; gcongr
  obtain ⟨hG', hGG, hY'⟩ := bar_grad_step hcap1 hb' hβ₁ rfl hnoise
  have hbb : ‖b' - b‖ ≤ Real.sqrt v * x := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hb'; exact hb'
  have hE1 : dn * (2 * (K * ‖b' - b‖)) ≤ ε₁ := by simp only [hε₁, barrier_E1]; gcongr
  have hY'b : ‖Y' - Φ₁ b‖ ≤ ε₁ := hY'.trans hE1
  have hGy : ∀ y, ‖matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y' * B' y * Y')‖ ≤ ε₁ := by
    intro y; rw [← hG' y]; exact (hGG y).trans hE1
  have hBn : ∀ y, ‖B' y‖ ≤ ν := fun y => by
    rw [hν]; exact Real.le_sqrt_of_sq_le (bar_noise_norm_one hNg hw hCq hB y)
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hκ0 : 0 ≤ κ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hε₁0 : 0 ≤ ε₁ := (norm_nonneg _).trans hY'b
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτb
  have hY'Y : ‖Y' - Y‖ ≤ τ + ε₁ := by
    have : Y' - Y = (Y' - Φ₁ b) + (Φ₁ b - Y) := (by abel); rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hY'n : ‖Y'‖ ≤ R + τ + ε₁ := by
    have : Y' = Y + (Y' - Y) := (by abel); rw [this]; exact (norm_add_le _ _).trans (by linarith)
  refine ⟨hτb, hY'b, fun y => ?_, fun c => ?_⟩
  · -- `G_y − κYB'Y = (G_y − κY'B'Y') + κ(Y'B'Y' − YB'Y)`
    have e : matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y * B' y * Y) = (matD1 Φ₁ b y - ((κ : ℝ) : ℂ) •
        (Y' * B' y * Y')) + ((κ : ℝ) : ℂ) • (Y' * B' y * Y' - Y * B' y * Y) := by
      rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (hGy y) ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    refine mul_le_mul_of_nonneg_left ?_ hκ0
    have e2 : Y' * B' y * Y' - Y * B' y * Y = (Y' - Y) * B' y * Y' + Y * B' y * (Y' - Y) := by
      simp only [sub_mul, mul_sub]; abel
    rw [e2]
    have h1 : ‖(Y' - Y) * B' y * Y'‖ ≤ (τ + ε₁) * ν * (R + τ + ε₁) := by
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hY'Y (hBn y) (norm_nonneg _)
        (by positivity))) hY'n (norm_nonneg _) (by positivity)
    have h2 : ‖Y * B' y * (Y' - Y)‖ ≤ R * ν * (τ + ε₁) := by
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hYR (hBn y) (norm_nonneg _)
        hR.le)) hY'Y (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    simp only [barrier_E2]
    nlinarith
  · -- the weighted gradient
    have h := bar_dir_le (G := matD1 Φ₁ b) (H := fun y => ((κ : ℝ) : ℂ) • (Y' * B' y * Y'))
      (Y' := Y') (B' := B') hκ0 (fun y => rfl) hGy c
    refine h.trans ?_
    have hBc : ‖∑ y, ((c y : ℝ) : ℂ) • B' y‖ ≤ ν * Real.sqrt (∑ y, c y ^ 2) := by
      rw [hν, ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (bar_noise_norm hNg hw hCq hB c)
    have hsum := bar_sum_abs_le c
    have hS0 : 0 ≤ Real.sqrt (∑ y, c y ^ 2) := Real.sqrt_nonneg _
    have h1 : κ * ‖Y'‖ ^ 2 * ‖∑ y, ((c y : ℝ) : ℂ) • B' y‖ ≤
        κ * (R + τ + ε₁) ^ 2 * (ν * Real.sqrt (∑ y, c y ^ 2)) := by
      gcongr
    have h2 : (∑ y, |c y|) * ε₁ ≤ Real.sqrt dd * Real.sqrt (∑ y, c y ^ 2) * ε₁ :=
      mul_le_mul_of_nonneg_right hsum hε₁0
    simp only [barrier_Lam]
    nlinarith
end Core

private theorem barrier_PM_mono {q : ℕ} {R τ τ' Λ K v x dι dn SG SG' : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ)
    (hττ : τ ≤ τ') (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hv : 0 ≤ v) (hx : 0 ≤ x) (hdι : 0 ≤ dι)
    (hdn : 0 ≤ dn) (hSS : SG ≤ SG') :
    barrier_PM q R τ Λ K v x dι dn SG ≤ barrier_PM q R τ' Λ K v x dι dn SG' := by
  unfold barrier_PM
  have hg : 0 ≤ gaussTail dι x := by unfold gaussTail; positivity
  have hs := Real.sqrt_nonneg v
  gcongr
/-- The drift error of one good step: the `polyStep_mean` bracket, the first-order bracket and
the replacement of the gradients by the noise of the end node. -/
def barrier_ErrD (q : ℕ) (R τ Λ K v x dd dn Δ κ ν e : ℝ) : ℝ := barrier_Cpm * barrier_PM q R τ Λ K v
  x dd dn (dd * (κ * R ^ 2 * ν + e) ^ 2) + q * R ^ (q - 1) * (dn * (K * Δ ^ 2 * (2 + dd))) +
  q ^ 2 * R ^ (q - 2) * (dd * (v * e * (2 * (κ * R ^ 2 * ν) + e)))

section Full
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
/-- One good step of a test `ℓ_c(Z^q)`: the frozen mean of the change is the drift
`Δℓ(∑_aY^aJY^{q+1−a}) + (v/β')ℓ(Itô of B')` up to `|c|₁·errD`, the linear coefficients have
`v∑_yℓ(D(Y^q)[∂_yΦ'])² ≤ 2(v/β')∑_yℓ(∑_aY^aB'_yY^{q+1−a})² + 2(|c|₁qR^{q−1})²d·ve²`, and the
frozen step has the operator bounds `τ̄` and `Λ̄ = √v λ̄√d x`. -/
private theorem bar_step_full {Φ₀ Φ₁ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b b' : Site l → ℝ} {J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B' : Site l →
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {d : Site l ⊕ Site l → Site l ⊕ Site l → ℂ}
    {K Δ v β₀ β₁ x R Ng Cq : ℝ} {w : Site l → ℝ} (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hv0 : 0 ≤ v) (hv :
    v ≤ Δ) (hvβ : |v - β₀ * Δ| ≤ Δ ^ 2) (hβ₀ : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) (hβ₁ : 0 < β₁) (hx : 1 ≤
    x) (hR : 0 < R) (hYR : ‖Φ₀ b‖ ≤ R) (hJ : ‖J‖ ≤ 1 / R) (hNg : 0 < Ng) (hw : ∀ x, 0 < w x ∧
    Ng⁻¹ ≤ w x) (hCq : 0 ≤ Cq) (hB : PairNoise w Cq B') (hcap0 : ∀ a c, DerivCap (fun z =>
    (Φ₀ z a c).re) b 0 K ∧ DerivCap (fun z => (Φ₀ z a c).im) b 0 K) (hcap1 : ∀ a c, DerivCap
    (fun z => (Φ₁ z a c).re) b (Real.sqrt v * x) K ∧ DerivCap (fun z => (Φ₁ z a c).im) b
    (Real.sqrt v * x) K) (htime : ∀ a c, ‖Φ₁ b a c - Φ₀ b a c - (Δ : ℂ) * d a c‖ ≤ K *
    Δ ^ 2) (hlapRe : ∀ a c, |laplacianAt (fun z => (Φ₁ z a c).re) b - laplacianAt (fun z =>
    (Φ₀ z a c).re) b| ≤ K * Δ) (hlapIm : ∀ a c, |laplacianAt (fun z => (Φ₁ z a c).im) b -
    laplacianAt (fun z => (Φ₀ z a c).im) b| ≤ K * Δ) (hdrift : ∀ a c, d a c + ((β₀ / 2 : ℝ) : ℂ) *
    ∑ y, iteratedFDeriv ℝ 2 (fun z => Φ₀ z a c) b (fun _ => Pi.single y 1) = (Φ₀ b * J *
    Φ₀ b) a c) (hb' : b' ∈ Metric.closedBall b (Real.sqrt v * x)) (hnoise : ∀ y a c,
    ((Real.sqrt β₁ : ℝ) : ℂ) * fderiv ℝ (fun z => Φ₁ z a c) b' (Pi.single y 1) = (Φ₁ b' * B' y *
    Φ₁ b') a c) (c : Site l ⊕ Site l → ℝ) (q : ℕ) (hsmall : 2 * q * (barrier_Tau (Fintype.card
    (Site l ⊕ Site l)) (Fintype.card (Site l)) K Δ R + Real.sqrt v * barrier_Lam
    (Real.sqrt β₁)⁻¹ R (barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card
    (Site l)) K Δ R) (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x) (Real.sqrt (2 * Cq *
    Ng)) (Fintype.card (Site l)) * (Real.sqrt (Fintype.card (Site l)) * x) + Fintype.card
    (Site l ⊕ Site l) * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R) : barrier_L c
    (polyMean x b v Φ₁ q) - barrier_L c (Φ₀ b ^ q) ≤ Δ * barrier_L c (∑ a ∈ Finset.Icc 1 q,
    Φ₀ b ^ a * J * Φ₀ b ^ (q + 1 - a)) + v / β₁ * barrier_L c (∑ a ∈ Finset.Icc 1 q,
    ∑ d ∈ Finset.Icc 1 (q - a), Φ₀ b ^ a * (∑ y, B' y * Φ₀ b ^ (q + 2 - a - d) * B' y) *
    Φ₀ b ^ d) + (∑ u, |c u|) * barrier_ErrD q R (barrier_Tau (Fintype.card (Site l ⊕ Site l))
    (Fintype.card (Site l)) K Δ R) (Real.sqrt v * barrier_Lam (Real.sqrt β₁)⁻¹ R
    (barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card (Site l)) K Δ R)
    (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x) (Real.sqrt (2 * Cq * Ng))
    (Fintype.card (Site l)) * (Real.sqrt (Fintype.card (Site l)) * x)) K v x (Fintype.card
    (Site l)) (Fintype.card (Site l ⊕ Site l)) Δ (Real.sqrt β₁)⁻¹ (Real.sqrt (2 * Cq *
    Ng)) (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x + (Real.sqrt β₁)⁻¹ *
    barrier_E2 (barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card (Site l)) K Δ R)
    (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x) (Real.sqrt (2 * Cq * Ng)) R) ∧ v *
    ∑ y, barrier_L c (powD1 (Φ₀ b) (matD1 Φ₁ b y) q) ^ 2 ≤ 2 * (v / β₁) * (∑ y, barrier_L c
    (∑ a ∈ Finset.Icc 1 q, Φ₀ b ^ a * B' y * Φ₀ b ^ (q + 1 - a)) ^ 2) + 2 * ((∑ u, |c u|) * (q *
    R ^ (q - 1))) ^ 2 * (Fintype.card (Site l) * (v * (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K
    v x + (Real.sqrt β₁)⁻¹ * barrier_E2 (barrier_Tau (Fintype.card (Site l ⊕ Site l))
    (Fintype.card (Site l)) K Δ R) (barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x) (Real.sqrt
    (2 * Cq * Ng)) R) ^ 2)) := by
  set dn : ℝ := (Fintype.card (Site l ⊕ Site l) : ℝ) with hdn
  set dd : ℝ := (Fintype.card (Site l) : ℝ) with hdd
  set Y := Φ₀ b with hYdef
  set τ := barrier_Tau dn dd K Δ R with hτ
  set ε₁ := barrier_E1 dn K v x with hε₁
  set ν := Real.sqrt (2 * Cq * Ng) with hν
  set κ := (Real.sqrt β₁)⁻¹ with hκ
  set e := ε₁ + κ * barrier_E2 τ ε₁ ν R with he
  set lb := barrier_Lam κ R τ ε₁ ν dd with hlb
  obtain ⟨hτb, -, hGH, hlam⟩ := bar_step_core hK hΔ hv0 hv hvβ hβ₀ hβ₀1 hβ₁ hx hR hYR hJ hNg hw
    hCq hB hcap0 hcap1 htime hlapRe hlapIm hdrift hb' hnoise
  have hκ0 : 0 ≤ κ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hcl0 : 0 ≤ ∑ u, |c u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he0 : 0 ≤ e := (norm_nonneg _).trans (hGH (Classical.arbitrary _))
  have hBn : ∀ y, ‖B' y‖ ≤ ν := fun y => by
    rw [hν]; exact Real.le_sqrt_of_sq_le (bar_noise_norm_one hNg hw hCq hB y)
  have hH : ∀ y, ‖((κ : ℝ) : ℂ) • (Y * B' y * Y)‖ ≤ κ * R ^ 2 * ν := by
    intro y; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    have : ‖Y * B' y * Y‖ ≤ R * ν * R := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _
      _).trans (mul_le_mul hYR (hBn y) (norm_nonneg _) hR.le)) hYR (norm_nonneg _) (by positivity))
    calc κ * ‖Y * B' y * Y‖ ≤ κ * (R * ν * R) := mul_le_mul_of_nonneg_left this hκ0
      _ = κ * R ^ 2 * ν := by ring
  have hGn : ∀ y, ‖matD1 Φ₁ b y‖ ≤ κ * R ^ 2 * ν + e := by
    intro y; have : matD1 Φ₁ b y = ((κ : ℝ) : ℂ) • (Y * B' y * Y) +
        (matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y * B' y * Y)) := by abel
    rw [this]; exact (norm_add_le _ _).trans (add_le_add (hH y) (hGH y))
  have hlb0 : 0 ≤ lb := by
    have := (norm_nonneg _).trans (hlam (fun _ => 1))
    have h1 : (0 : ℝ) < Real.sqrt (∑ _y : Site l, (1 : ℝ) ^ 2) := by
      rw [Real.sqrt_pos]
      simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast Fintype.card_pos
    exact nonneg_of_mul_nonneg_left this h1
  set Λ := Real.sqrt v * lb * (Real.sqrt dd * x) with hΛ
  have hΛ0 : 0 ≤ Λ := by have := Real.sqrt_nonneg v; have := Real.sqrt_nonneg dd; positivity
  have hΛb : ∀ w ∈ gaussFreezeSet x, ‖∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ₁ b y‖ ≤ Λ := by
    intro w hw'; refine (hlam (fun y => Real.sqrt v * w y)).trans ?_
    have h1 : Real.sqrt (∑ y, (Real.sqrt v * w y) ^ 2) ≤ Real.sqrt v * (Real.sqrt dd * x) := by
      have e1 : ∑ y, (Real.sqrt v * w y) ^ 2 = v * ∑ y, w y ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt hv0]
      have e2 : ∑ y, w y ^ 2 ≤ dd * x ^ 2 := by
        calc ∑ y, w y ^ 2 ≤ ∑ _y : Site l, x ^ 2 := Finset.sum_le_sum fun y _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw' y) 2
          _ = dd * x ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [e1, Real.sqrt_mul hv0]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq (show 0 ≤ x by linarith), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt e2
    calc lb * Real.sqrt (∑ y, (Real.sqrt v * w y) ^ 2) ≤ lb * (Real.sqrt v * (Real.sqrt dd * x)) :=
          mul_le_mul_of_nonneg_left h1 hlb0
      _ = Λ := by rw [hΛ]; ring
  have hτ0 : 0 ≤ ‖Φ₁ b - Y‖ := norm_nonneg _
  have hsmall' : 2 * q * (‖Φ₁ b - Y‖ + Λ + dn * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R := by
    refine le_trans ?_ hsmall; have : 0 ≤ (2 * q : ℝ) := (by positivity); gcongr
  have hD := bar_drift_step (B' := B') hK hΔ hv0 hv hvβ hβ₀ hβ₀1 hβ₁ hx hR hYR hΛ0 rfl hcap0
    hcap1 htime hlapRe hlapIm hdrift hΛb c q hsmall'
  constructor
  · refine hD.trans ?_
    have hfin : barrier_Cpm * barrier_PM q R ‖Φ₁ b - Y‖ Λ K v x dd dn (∑ y, ‖matD1 Φ₁ b y‖ ^ 2) +
        q * R ^ (q - 1) * (dn * (K * Δ ^ 2 * (2 + dd))) + q ^ 2 * R ^ (q - 2) * (v * ∑ y,
        ‖matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y * B' y * Y)‖ * (‖matD1 Φ₁ b y‖ + ‖((κ : ℝ) : ℂ) • (Y *
        B' y * Y)‖)) ≤ barrier_ErrD q R τ Λ K v x dd dn Δ κ ν e := ?_
    · have := mul_le_mul_of_nonneg_left hfin hcl0; linarith
    simp only [barrier_ErrD]
    have hPM : barrier_PM q R ‖Φ₁ b - Y‖ Λ K v x dd dn (∑ y, ‖matD1 Φ₁ b y‖ ^ 2) ≤
        barrier_PM q R τ Λ K v x dd dn (dd * (κ * R ^ 2 * ν + e) ^ 2) := by
      refine barrier_PM_mono hR hτ0 hτb hΛ0 hK hv0 (by linarith) (by positivity) (by positivity) ?_
      calc ∑ y, ‖matD1 Φ₁ b y‖ ^ 2 ≤ ∑ _y : Site l, (κ * R ^ 2 * ν + e) ^ 2 :=
            Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hGn y) 2
        _ = dd * (κ * R ^ 2 * ν + e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hCpm : 0 ≤ barrier_Cpm := (Classical.choose_spec polyStep_mean).1.le
    have hIto : v * ∑ y, ‖matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y * B' y * Y)‖ * (‖matD1 Φ₁ b y‖ +
        ‖((κ : ℝ) : ℂ) • (Y * B' y * Y)‖) ≤ dd * (v * e * (2 * (κ * R ^ 2 * ν) + e)) := by
      rw [Finset.mul_sum]
      calc ∑ y, v * (‖matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y * B' y * Y)‖ *
            (‖matD1 Φ₁ b y‖ + ‖((κ : ℝ) : ℂ) • (Y * B' y * Y)‖))
          ≤ ∑ _y : Site l, v * e * (2 * (κ * R ^ 2 * ν) + e) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [mul_assoc v e]; refine mul_le_mul_of_nonneg_left ?_ hv0
            refine mul_le_mul (hGH y) ?_ (by positivity) he0; linarith [hGn y, hH y]
        _ = dd * (v * e * (2 * (κ * R ^ 2 * ν) + e)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hq0 : (0 : ℝ) ≤ q ^ 2 * R ^ (q - 2) := by positivity
    have := mul_le_mul_of_nonneg_left hPM hCpm; have := mul_le_mul_of_nonneg_left hIto hq0; linarith
  · have hL := bar_lin_step (G := matD1 Φ₁ b) (B' := B') (κ := κ) hYR c q
    have hκ2 : κ ^ 2 = 1 / β₁ := by rw [hκ, inv_pow, Real.sq_sqrt hβ₁.le, one_div]
    have hsum : ∑ y, ‖matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y * B' y * Y)‖ ^ 2 ≤ dd * e ^ 2 := by
      calc ∑ y, ‖matD1 Φ₁ b y - ((κ : ℝ) : ℂ) • (Y * B' y * Y)‖ ^ 2 ≤ ∑ _y : Site l, e ^ 2 :=
            Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hGH y) 2
        _ = dd * e ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hL hv0; rw [hκ2] at h1
    have h2 : 0 ≤ 2 * ((∑ u, |c u|) * (q * R ^ (q - 1))) ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hv0) h2
    have e1 : v * (2 * (1 / β₁) * ∑ y, barrier_L c (∑ a ∈ Finset.Icc 1 q, Y ^ a * B' y *
        Y ^ (q + 1 - a)) ^ 2) = 2 * (v / β₁) * ∑ y, barrier_L c (∑ a ∈ Finset.Icc 1 q, Y ^ a * B' y *
        Y ^ (q + 1 - a)) ^ 2 := by ring
    have e2 : v * (dd * e ^ 2) = dd * (v * e ^ 2) := (by ring); rw [mul_add, e1] at h1
    rw [e2] at h3; nlinarith
end Full

section MeasNorm
variable {m : Type} [Fintype m] [DecidableEq m]
private theorem bar_opNorm_continuous :
    Continuous (fun M : Matrix m m ℂ => ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M‖) := by
  have h : Continuous (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)) :=
    LinearMap.continuous_of_finiteDimensional
      ((Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap)
  exact continuous_norm.comp h
private theorem bar_opNorm_measurable {β : Type*} [MeasurableSpace β] {f : β → Matrix m m ℂ}
    (hf : Measurable f) : Measurable fun b => ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)
    (f b)‖ := bar_opNorm_continuous.measurable.comp hf
omit [Fintype m] [DecidableEq m] in
private theorem bar_mat_sub_measurable {β : Type*} [MeasurableSpace β] {f g : β → Matrix m m ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun b => f b - g b :=
  Matrix.measurable_iff.2 fun a c => by
    simp only [Matrix.sub_apply]; exact hf.eval_matrix.sub hg.eval_matrix
omit [DecidableEq m] in
private theorem bar_mat_mul_measurable {β : Type*} [MeasurableSpace β] {f g : β → Matrix m m ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun b => f b * g b :=
  Matrix.measurable_iff.2 fun a c => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => hf.eval_matrix.mul hg.eval_matrix
private theorem bar_mat_pow_measurable {β : Type*} [MeasurableSpace β] {f : β → Matrix m m ℂ}
    (hf : Measurable f) (q : ℕ) : Measurable fun b => f b ^ q := by
  induction q with
  | zero => simp only [pow_zero]; exact measurable_const
  | succ q ih => simp only [pow_succ]; exact bar_mat_mul_measurable ih hf
omit [Fintype m] [DecidableEq m] in
private theorem bar_mat_sum_measurable {β ι' : Type*} [MeasurableSpace β] (s : Finset ι') {f :
    ι' → β → Matrix m m ℂ} (hf : ∀ i, Measurable (f i)) : Measurable fun b => ∑ i ∈ s,
    f i b := Matrix.measurable_iff.2 fun a c => by
    simp only [Matrix.sum_apply]; exact Finset.measurable_sum _ fun i _ => (hf i).eval_matrix
omit [Fintype m] [DecidableEq m] in
private theorem bar_mat_smul_measurable {β : Type*} [MeasurableSpace β] {f : β → Matrix m m ℂ}
    {r : β → ℂ} (hr : Measurable r) (hf : Measurable f) : Measurable fun b => r b • f b :=
  Matrix.measurable_iff.2 fun a c => by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact hr.mul hf.eval_matrix
omit [DecidableEq m] in
private theorem bar_barL_measurable {β : Type*} [MeasurableSpace β] {f : β → Matrix m m ℂ}
    (hf : Measurable f) (c : m → ℝ) : Measurable fun b => barrier_L c (f b) := by
  unfold barrier_L
  exact Finset.measurable_sum _ fun v _ => measurable_const.mul
    (Complex.measurable_re.comp hf.eval_matrix)
private theorem bar_powD1_measurable {β : Type*} [MeasurableSpace β] {f g : β → Matrix m m ℂ}
    (hf : Measurable f) (hg : Measurable g) (q : ℕ) : Measurable fun b => powD1 (f b) (g b) q := by
  unfold powD1
  exact bar_mat_sum_measurable _ fun a => bar_mat_mul_measurable
    (bar_mat_mul_measurable (bar_mat_pow_measurable hf _) hg) (bar_mat_pow_measurable hf _)
end MeasNorm

section PathDefs
variable {l : ℕ} [NeZero l]
/-- The field at time `s`. -/
def barrier_Fld (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (s : ℝ) :
    (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun z => Zf (z, s)
private theorem bar_matD1_measurable (Φ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
    (y : Site l) : Measurable fun b => matD1 Φ b y := by
  refine Matrix.measurable_iff.2 fun a c => ?_
  simp only [matD1, Matrix.of_apply]
  exact measurable_fderiv_apply_const ℝ (fun z => Φ z a c) _
open scoped Matrix.Norms.L2Operator in
/-- The good start points of a step from time `s` to time `s'`: inside the guard `G`, the field
at most `R`, the first-order change at most `τ̄`, and the gradients at most `λ̄` against rational
Euclidean weights. -/
def barrier_Good (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (G :
    Set (Site l → ℝ)) (s s' R τb lb : ℝ) : Set (Site l → ℝ) := {b | b ∈ G ∧ ‖barrier_Proxy
    (barrier_Fld Zf s) b‖ ≤ R ∧ ‖barrier_Proxy (barrier_Fld Zf s') b - barrier_Proxy
    (barrier_Fld Zf s) b‖ ≤ τb ∧ ∀ w : Site l → ℚ, ‖∑ y, (((w y : ℝ) : ℝ) : ℂ) • matD1
    (barrier_Fld Zf s') b y‖ ≤ lb * Real.sqrt (∑ y, ((w y : ℝ)) ^ 2)}
private theorem barrier_Good_measurable (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ) {G : Set (Site l → ℝ)} (hG : MeasurableSet G) (s s' R τb lb :
    ℝ) : MeasurableSet (barrier_Good Zf G s s' R τb lb) := by
  have h1 : MeasurableSet {b : Site l → ℝ |
      ‖Matrix.toEuclideanCLM (n := Site l ⊕ Site l) (𝕜 := ℂ) (barrier_Proxy (barrier_Fld Zf s) b)‖ ≤ R} :=
    measurableSet_le (bar_opNorm_measurable (barrier_Proxy_measurable _)) measurable_const
  have h2 : MeasurableSet {b : Site l → ℝ | ‖Matrix.toEuclideanCLM (n := Site l ⊕ Site l) (𝕜 :=
      ℂ) (barrier_Proxy (barrier_Fld Zf s') b - barrier_Proxy (barrier_Fld Zf s) b)‖ ≤
      τb} := measurableSet_le (bar_opNorm_measurable (bar_mat_sub_measurable
      (barrier_Proxy_measurable _) (barrier_Proxy_measurable _))) measurable_const
  have h3 : ∀ w : Site l → ℚ, MeasurableSet {b : Site l → ℝ | ‖Matrix.toEuclideanCLM (n :=
      Site l ⊕ Site l) (𝕜 := ℂ) (∑ y, (((w y : ℝ) : ℝ) : ℂ) • matD1 (barrier_Fld Zf s') b y)‖ ≤
      lb * Real.sqrt (∑ y, ((w y : ℝ)) ^ 2)} := by
    intro w
    refine measurableSet_le (bar_opNorm_measurable ?_) measurable_const
    exact bar_mat_sum_measurable _ fun y =>
      bar_mat_smul_measurable measurable_const (bar_matD1_measurable _ y)
  have e : barrier_Good Zf G s s' R τb lb = G ∩ ({b | ‖Matrix.toEuclideanCLM (n :=
      Site l ⊕ Site l) (𝕜 := ℂ) (barrier_Proxy (barrier_Fld Zf s) b)‖ ≤ R} ∩ ({b |
      ‖Matrix.toEuclideanCLM (n := Site l ⊕ Site l) (𝕜 := ℂ) (barrier_Proxy (barrier_Fld Zf s') b -
      barrier_Proxy (barrier_Fld Zf s) b)‖ ≤ τb} ∩ ⋂ w : Site l → ℚ, {b | ‖Matrix.toEuclideanCLM
      (n := Site l ⊕ Site l) (𝕜 := ℂ) (∑ y, (((w y : ℝ) : ℝ) : ℂ) • matD1 (barrier_Fld Zf s') b y)‖
      ≤ lb * Real.sqrt (∑ y, ((w y : ℝ)) ^ 2)})) := by
    ext b
    simp only [barrier_Good, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [e]
  exact hG.inter (h1.inter (h2.inter (MeasurableSet.iInter h3)))
/-- The normalized linear coefficient `ℓ_c(D(Y^q)[∂_yΦ'])/A` of a step. -/
def barrier_Coef (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
    (s s' : ℝ) (c : Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℝ) (b : Site l → ℝ) (y : Site l) : ℝ :=
  barrier_L c (powD1 (barrier_Proxy (barrier_Fld Zf s) b) (matD1 (barrier_Fld Zf s') b y) q) / A
private theorem barrier_Coef_measurable (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ) (s s' : ℝ) (c : Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℝ) (y :
    Site l) : Measurable fun b => barrier_Coef Zf s s' c q A b y := by
  unfold barrier_Coef
  exact (bar_barL_measurable (bar_powD1_measurable (barrier_Proxy_measurable _)
    (bar_matD1_measurable _ y) q) c).div_const _
/-- The frozen remainder of a step: on the good start points, the normalized change of `ℓ_c(Z^q)`
minus its linear chaos; zero elsewhere. -/
def barrier_Rem (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (Gd :
    Set (Site l → ℝ)) (x v s s' : ℝ) (c : Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℝ) (b : Site l → ℝ)
    (w : Site l → ℝ) : ℝ := Gd.indicator (fun _ => (1 : ℝ)) b * ((barrier_L c (polyNext x b v
    (barrier_Proxy (barrier_Fld Zf s')) w ^ q) - barrier_L c (barrier_Proxy (barrier_Fld Zf s) b ^
    q)) / A - boxInd x w * Real.sqrt v * ∑ y, w y * barrier_Coef Zf s s' c q A b y)
private theorem barrier_Rem_measurable (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ) {Gd : Set (Site l → ℝ)} (hGd : MeasurableSet Gd) (x v s s' : ℝ) (c :
    Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℝ) : Measurable (Function.uncurry (barrier_Rem Zf Gd x v s s'
    c q A)) := by
  classical
  unfold barrier_Rem
  have hI : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) => Gd.indicator (fun _ => (1 : ℝ)) p.1 :=
    (measurable_const.indicator hGd).comp measurable_fst
  have hN : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) =>
      polyNext x p.1 v (barrier_Proxy (barrier_Fld Zf s')) p.2 := by
    unfold polyNext
    have hS : MeasurableSet {p : (Site l → ℝ) × (Site l → ℝ) | p.2 ∈ gaussFreezeSet x} :=
      measurable_snd (bar_box_measurableSet x)
    have hlin : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) => p.1 + Real.sqrt v • p.2 := by
      fun_prop
    exact Measurable.ite hS ((barrier_Proxy_measurable _).comp hlin)
      ((barrier_Proxy_measurable _).comp measurable_fst)
  have h1 : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) =>
      barrier_L c (polyNext x p.1 v (barrier_Proxy (barrier_Fld Zf s')) p.2 ^ q) :=
    bar_barL_measurable (bar_mat_pow_measurable hN q) c
  have h2 : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) =>
      barrier_L c (barrier_Proxy (barrier_Fld Zf s) p.1 ^ q) :=
    bar_barL_measurable (bar_mat_pow_measurable ((barrier_Proxy_measurable _).comp measurable_fst) q) c
  have h3 : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) =>
      boxInd x p.2 * Real.sqrt v * ∑ y, p.2 y * barrier_Coef Zf s s' c q A p.1 y :=
    (((bar_boxInd_measurable x).comp measurable_snd).mul_const _).mul
      (Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp measurable_snd).mul
        ((barrier_Coef_measurable Zf s s' c q A y).comp measurable_fst))
  exact hI.mul (((h1.sub h2).div_const _).sub h3)
private theorem bar_proxy_eq_of_cap {Φ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b : Site l → ℝ} {r K : ℝ}
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b r K ∧ DerivCap (fun z => (Φ z a c).im) b r K)
    {z : Site l → ℝ} (hz : z ∈ Metric.closedBall b r) : barrier_Proxy Φ z = Φ z := by
  refine barrier_Proxy_eq fun a c => ?_
  exact (bar_cd_cplx ((hcap a c).1 z hz).1 ((hcap a c).2 z hz).1).continuousAt
private theorem bar_polyNext_proxy {Φ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b : Site l → ℝ} {v x K : ℝ} (hx : 0 ≤ x) (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b
    (Real.sqrt v * x) K ∧ DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K) (w : Site l →
    ℝ) : polyNext x b v (barrier_Proxy Φ) w = polyNext x b v Φ w := by
  have hr : 0 ≤ Real.sqrt v * x := mul_nonneg (Real.sqrt_nonneg _) hx
  unfold polyNext
  split_ifs with h
  · refine bar_proxy_eq_of_cap hcap ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
      (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs]; exact h y
  · exact bar_proxy_eq_of_cap hcap (Metric.mem_closedBall_self hr)
private theorem bar_polyMean_proxy {Φ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b : Site l → ℝ} {v x K : ℝ} (hx : 0 ≤ x) (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b
    (Real.sqrt v * x) K ∧ DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K) (q : ℕ) :
    polyMean x b v (barrier_Proxy Φ) q = polyMean x b v Φ q := by
  unfold polyMean
  simp only [bar_polyNext_proxy hx hcap]
open scoped Matrix.Norms.L2Operator in
private theorem bar_rat_extend {G : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {lb : ℝ}
    (h : ∀ w : Site l → ℚ, ‖∑ y, (((w y : ℝ) : ℝ) : ℂ) • G y‖ ≤ lb * Real.sqrt (∑ y, ((w y : ℝ)) ^ 2))
    (c : Site l → ℝ) : ‖∑ y, ((c y : ℝ) : ℂ) • G y‖ ≤ lb * Real.sqrt (∑ y, c y ^ 2) := by
  have hd : DenseRange (fun w : Site l → ℚ => fun y => ((w y : ℚ) : ℝ)) :=
    DenseRange.piMap (f := fun _ => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun c : Site l → ℝ =>
    ‖∑ y, ((c y : ℝ) : ℂ) • G y‖ ≤ lb * Real.sqrt (∑ y, c y ^ 2)) c ?_ h
  refine isClosed_le ?_ ?_
  · have h1 : Continuous fun c : Site l → ℝ => ∑ y, ((c y : ℝ) : ℂ) • G y :=
      continuous_finsetSum _ fun y _ =>
        (Complex.continuous_ofReal.comp (continuous_apply y)).smul continuous_const
    exact (bar_opNorm_continuous (m := Site l ⊕ Site l)).comp h1
  · exact continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun y _ => (continuous_apply y).pow 2))
private theorem bar_barL_lin (c : Site l ⊕ Site l → ℝ) (Y : Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ) (G : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (v : ℝ)
    (w : Site l → ℝ) (q : ℕ) : barrier_L c (powD1 Y (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) •
    G y) q) = Real.sqrt v * ∑ y, w y * barrier_L c (powD1 Y (G y) q) := by
  rw [bar_powD1_sum, barrier_L_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bar_powD1_smul, barrier_L_smul]
  ring
open scoped Matrix.Norms.L2Operator in
/-- The frozen remainder is bounded by the `polyStep_point` bracket:
`|F(b, w)| ≤ |c|₁ C_P barrier_PP/A`. -/
private theorem bar_rem_bound
    {Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {G : Set (Site l → ℝ)} {x v s s' R τb lb K A : ℝ} (hx : 1 ≤ x) (hv : 0 ≤ v) (hR : 0 < R)
    (hK : 0 ≤ K) (hA : 0 < A) (hτb : 0 ≤ τb) (hlb : 0 ≤ lb)
    (hcap : ∀ b ∈ G, ∀ a c, DerivCap (fun z => (Zf (z, s') a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Zf (z, s') a c).im) b (Real.sqrt v * x) K)
    (c : Site l ⊕ Site l → ℝ) (q : ℕ)
    (hsmall : 2 * q * (τb + Real.sqrt v * lb * (Real.sqrt (Fintype.card (Site l)) * x) +
      Fintype.card (Site l ⊕ Site l) * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R)
    (b w : Site l → ℝ) :
    |barrier_Rem Zf (barrier_Good Zf G s s' R τb lb) x v s s' c q A b w| ≤
      (∑ u, |c u|) * (barrier_Cpt * barrier_PP q R τb (Real.sqrt v * lb *
        (Real.sqrt (Fintype.card (Site l)) * x)) K v x (Fintype.card (Site l ⊕ Site l))) / A := by
  classical
  have hCpt := (Classical.choose_spec polyStep_point).1
  have hcl0 : 0 ≤ ∑ u, |c u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Λ := Real.sqrt v * lb * (Real.sqrt (Fintype.card (Site l)) * x) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := Real.sqrt_nonneg v; have := Real.sqrt_nonneg (Fintype.card (Site l) : ℝ)
    have : 0 ≤ x := (by linarith); positivity
  have hPP0 : 0 ≤ barrier_PP q R τb Λ K v x (Fintype.card (Site l ⊕ Site l)) := by
    unfold barrier_PP; have := Real.sqrt_nonneg v; have : 0 ≤ x := (by linarith); positivity
  have hB0 : 0 ≤ (∑ u, |c u|) * (barrier_Cpt * barrier_PP q R τb Λ K v x
      (Fintype.card (Site l ⊕ Site l))) / A := by
    have : 0 ≤ barrier_Cpt := hCpt.le
    positivity
  unfold barrier_Rem
  by_cases hb : b ∈ barrier_Good Zf G s s' R τb lb
  swap
  · rw [Set.indicator_of_notMem hb, zero_mul, abs_zero]; exact hB0
  rw [Set.indicator_of_mem hb, one_mul]
  obtain ⟨hbG, hYR, hτ, hrat⟩ := hb
  set Φ₁ := barrier_Fld Zf s' with hΦ₁
  set Y := barrier_Proxy (barrier_Fld Zf s) b with hY
  have hcapb := hcap b hbG
  have hx0 : 0 ≤ x := by linarith
  have hr0 : 0 ≤ Real.sqrt v * x := mul_nonneg (Real.sqrt_nonneg _) hx0
  have hΦb : barrier_Proxy Φ₁ b = Φ₁ b := bar_proxy_eq_of_cap hcapb (Metric.mem_closedBall_self hr0)
  have hall := bar_rat_extend hrat
  have hΛb : ∀ w ∈ gaussFreezeSet x,
      MatOpLe (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ₁ b y) Λ := by
    intro w hw
    rw [bar_matOpLe_iff' _ hΛ0]
    refine (hall (fun y => Real.sqrt v * w y)).trans ?_
    have h1 : Real.sqrt (∑ y, (Real.sqrt v * w y) ^ 2) ≤
        Real.sqrt v * (Real.sqrt (Fintype.card (Site l)) * x) := by
      have e1 : ∑ y, (Real.sqrt v * w y) ^ 2 = v * ∑ y, w y ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt hv]
      have e2 : ∑ y, w y ^ 2 ≤ Fintype.card (Site l) * x ^ 2 := by
        calc ∑ y, w y ^ 2 ≤ ∑ _y : Site l, x ^ 2 := Finset.sum_le_sum fun y _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw y) 2
          _ = Fintype.card (Site l) * x ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [e1, Real.sqrt_mul hv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hx0, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt e2
    calc lb * Real.sqrt (∑ y, (Real.sqrt v * w y) ^ 2) ≤
        lb * (Real.sqrt v * (Real.sqrt (Fintype.card (Site l)) * x)) :=
          mul_le_mul_of_nonneg_left h1 hlb
      _ = Λ := by rw [hΛ]; ring
  have hpt := (Classical.choose_spec polyStep_point).2 (Site l) (Site l ⊕ Site l) Φ₁ b Y q R τb Λ
    K v x hR hτb hΛ0 hK hv hx hcapb ((bar_matOpLe_iff' _ hR.le).2 hYR)
    ((bar_matOpLe_iff' _ hτb).2 (by rw [← hΦb]; exact hτ)) hΛb hsmall w
  rw [bar_matOpLe_iff] at hpt
  have hpt' : ‖polyNext x b v Φ₁ w ^ q - Y ^ q - ((boxInd x w : ℝ) : ℂ) •
      powD1 Y (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ₁ b y) q‖ ≤
      barrier_Cpt * barrier_PP q R τb Λ K v x (Fintype.card (Site l ⊕ Site l)) := by
    refine hpt.trans (le_of_eq ?_)
    exact abs_of_nonneg (mul_nonneg hCpt.le hPP0)
  rw [bar_polyNext_proxy (Φ := Φ₁) hx0 hcapb]
  have key : (barrier_L c (polyNext x b v Φ₁ w ^ q) - barrier_L c (Y ^ q)) / A -
      boxInd x w * Real.sqrt v * ∑ y, w y * barrier_Coef Zf s s' c q A b y =
      barrier_L c (polyNext x b v Φ₁ w ^ q - Y ^ q - ((boxInd x w : ℝ) : ℂ) •
        powD1 Y (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ₁ b y) q) / A := by
    rw [barrier_L_sub, barrier_L_sub, barrier_L_smul, bar_barL_lin]
    simp only [barrier_Coef, hY, hΦ₁]
    have hA0 : A ≠ 0 := hA.ne'
    have e : ∑ y, w y * (barrier_L c (powD1 (barrier_Proxy (barrier_Fld Zf s) b) (matD1 (barrier_Fld Zf s') b y) q) / A)
        = (∑ y, w y * barrier_L c (powD1 (barrier_Proxy (barrier_Fld Zf s) b) (matD1 (barrier_Fld Zf s') b y) q)) / A := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    field_simp
  rw [key, abs_div, abs_of_pos hA]
  refine div_le_div_of_nonneg_right ?_ hA.le
  exact (barrier_L_le c _).trans (mul_le_mul_of_nonneg_left hpt' hcl0)
end PathDefs

section Integrals
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
/-- The frozen step stays within `|n|·2K√v x` of the field at the start point. -/
private theorem bar_polyNext_norm {Φ : (Site l → ℝ) → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {b : Site l → ℝ} {v x K : ℝ} (hx : 0 ≤ x) (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b
    (Real.sqrt v * x) K ∧ DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K) (w : Site l →
    ℝ) : ‖polyNext x b v Φ w‖ ≤ ‖Φ b‖ + barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x := by
  classical
  have hK : 0 ≤ K := by
    have hb : b ∈ Metric.closedBall b (Real.sqrt v * x) :=
      Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) hx)
    exact (norm_nonneg _).trans (((hcap (Sum.inl 0) (Sum.inl 0)).1 b hb).2 1 (by simp))
  have hE : 0 ≤ barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x := by
    unfold barrier_E1; have := Real.sqrt_nonneg v; positivity
  unfold polyNext
  split_ifs with h
  · have hz : b + Real.sqrt v • w ∈ Metric.closedBall b (Real.sqrt v * x) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
        (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs]; exact h y
    have hd : ‖Φ (b + Real.sqrt v • w) - Φ b‖ ≤ barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x := by
      have hm0 : 0 ≤ 2 * (K * (Real.sqrt v * x)) := by have := Real.sqrt_nonneg v; positivity
      refine (bar_norm_le_entry _ hm0 fun a c => ?_).trans (le_of_eq rfl)
      rw [Matrix.sub_apply]; refine (bar_mvt_cplx (hcap a c).1 (hcap a c).2 hz).trans ?_
      have : ‖b + Real.sqrt v • w - b‖ ≤ Real.sqrt v * x := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz; exact hz
      gcongr
    have : Φ (b + Real.sqrt v • w) = Φ b + (Φ (b + Real.sqrt v • w) - Φ b) := (by abel); rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  · linarith [norm_nonneg (Φ b)]
private theorem bar_integral_barL {m : Type} [Fintype m] {f : (Site l → ℝ) → Matrix m m ℂ}
    (hf : ∀ a c, Integrable (fun w => f w a c) (stdGauss (Site l))) (c : m → ℝ) :
    ∫ w, barrier_L c (f w) ∂stdGauss (Site l) =
      barrier_L c (Matrix.of fun a c => ∫ w, f w a c ∂stdGauss (Site l)) := by
  unfold barrier_L
  have hi : ∀ v ∈ (Finset.univ : Finset m), Integrable (fun w => c v * (f w v v).re)
      (stdGauss (Site l)) := fun v _ => (hf v v).re.const_mul (c v)
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_const_mul, Matrix.of_apply]
  congr 1
  exact integral_re (hf v v)
private theorem bar_integral_lin (x r : ℝ) (a : Site l → ℝ) :
    ∫ w, boxInd x w * r * ∑ y, w y * a y ∂stdGauss (Site l) = 0 := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := bar_stdGauss_prob
  have hint : ∀ y, Integrable (fun w : Site l → ℝ => boxInd x w * w y) (stdGauss (Site l)) := by
    intro y; refine Integrable.of_bound (((bar_boxInd_measurable x).mul
      (measurable_pi_apply y)).aestronglyMeasurable) (max x 0) (ae_of_all _ fun w => ?_)
    unfold boxInd; split_ifs with h
    · rw [one_mul, Real.norm_eq_abs]; exact (h y).trans (le_max_left _ _)
    · simp
  have e : (fun w : Site l → ℝ => boxInd x w * r * ∑ y, w y * a y) =
      fun w => ∑ y, (r * a y) * (boxInd x w * w y) := by
    funext w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, integral_finsetSum _ fun y _ => (hint y).const_mul _]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [integral_const_mul, bar_integral_boxInd_mul, mul_zero]
/-- The frozen Gaussian mean of the remainder at a good start point:
`∫F(b, ·)dγ = (ℓ_c(polyMean) − ℓ_c(Y^q))/A`. -/
private theorem bar_integral_rem {Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} {Gd : Set (Site l → ℝ)} {x v s s' K A : ℝ} (hx : 0 ≤ x) {b : Site l →
    ℝ} (hb : b ∈ Gd) (hcap : ∀ a c, DerivCap (fun z => (Zf (z, s') a c).re) b (Real.sqrt v *
    x) K ∧ DerivCap (fun z => (Zf (z, s') a c).im) b (Real.sqrt v * x) K) (c : Site l ⊕ Site l →
    ℝ) (q : ℕ) : ∫ w, barrier_Rem Zf Gd x v s s' c q A b w ∂stdGauss (Site l) = (barrier_L c
    (polyMean x b v (barrier_Fld Zf s') q) - barrier_L c (barrier_Proxy (barrier_Fld Zf s) b ^ q)) /
    A := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := bar_stdGauss_prob
  have hcap' : ∀ a c, DerivCap (fun z => (barrier_Fld Zf s' z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (barrier_Fld Zf s' z a c).im) b (Real.sqrt v * x) K := hcap
  have hNm : Measurable fun w => polyNext x b v (barrier_Proxy (barrier_Fld Zf s')) w := by
    unfold polyNext; have hlin : Measurable fun w : Site l → ℝ => b + Real.sqrt v • w := by fun_prop
    exact Measurable.ite (bar_box_measurableSet x)
      ((barrier_Proxy_measurable _).comp hlin) measurable_const
  have hPm : Measurable fun w => polyNext x b v (barrier_Proxy (barrier_Fld Zf s')) w ^ q :=
    bar_mat_pow_measurable hNm q
  set B := ‖barrier_Fld Zf s' b‖ + barrier_E1 (Fintype.card (Site l ⊕ Site l)) K v x with hB
  have hPb : ∀ w, ‖polyNext x b v (barrier_Proxy (barrier_Fld Zf s')) w ^ q‖ ≤ B ^ q := by
    intro w; rw [bar_polyNext_proxy hx hcap']
    exact bar_norm_pow_le' _ (bar_polyNext_norm hx hcap' w) q
  have hent : ∀ a c, Integrable (fun w => (polyNext x b v (barrier_Proxy (barrier_Fld Zf s')) w ^ q) a c)
      (stdGauss (Site l)) := fun a c =>
    Integrable.of_bound hPm.eval_matrix.aestronglyMeasurable (B ^ q)
      (ae_of_all _ fun w => (bar_entry_le _ a c).trans (hPb w))
  have hL : Integrable (fun w => barrier_L c (polyNext x b v (barrier_Proxy (barrier_Fld Zf s')) w ^ q))
      (stdGauss (Site l)) := by
    refine Integrable.of_bound (bar_barL_measurable hPm c).aestronglyMeasurable
      ((∑ u, |c u|) * B ^ q) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (barrier_L_le c _).trans (mul_le_mul_of_nonneg_left (hPb w)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hlin : Integrable (fun w : Site l → ℝ => boxInd x w * Real.sqrt v *
      ∑ y, w y * barrier_Coef Zf s s' c q A b y) (stdGauss (Site l)) := by
    have e : (fun w : Site l → ℝ => boxInd x w * Real.sqrt v * ∑ y, w y * barrier_Coef Zf s s' c q A b y)
        = fun w => ∑ y, (Real.sqrt v * barrier_Coef Zf s s' c q A b y) * (boxInd x w * w y) := by
      funext w
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    refine integrable_finsetSum _ fun y _ => Integrable.const_mul ?_ _
    refine Integrable.of_bound (((bar_boxInd_measurable x).mul
      (measurable_pi_apply y)).aestronglyMeasurable) (max x 0) (ae_of_all _ fun w => ?_)
    unfold boxInd
    split_ifs with h
    · rw [one_mul, Real.norm_eq_abs]; exact (h y).trans (le_max_left _ _)
    · simp
  unfold barrier_Rem
  simp only [Set.indicator_of_mem hb, one_mul]
  have hL' : Integrable (fun w => (barrier_L c (polyNext x b v (barrier_Proxy (barrier_Fld Zf s')) w ^ q) -
      barrier_L c (barrier_Proxy (barrier_Fld Zf s) b ^ q)) / A) (stdGauss (Site l)) :=
    (hL.sub (integrable_const _)).div_const A
  rw [integral_sub hL' hlin, bar_integral_lin, sub_zero, integral_div, integral_sub hL
    (integrable_const _), integral_const, bar_integral_barL hent, ← bar_polyMean_proxy hx hcap' q]
  simp [polyMean]
end Integrals

/-- The data of the barrier argument on the node grid. -/
structure Barrier_Ctx (l n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The node grid. -/
  g : GridNodes n
  /-- The variance scale. -/
  γ : ℝ
  /-- The truncation level. -/
  x : ℝ
  /-- The grid size `N_g`. -/
  Ng : ℝ
  /-- The derivative exponent. -/
  AF : ℝ
  /-- The start node. -/
  k₀ : ℕ
  /-- The start state. -/
  z₀ : GridSpace (Site l) n Ωs → Site l → ℝ
  /-- The guard sets. -/
  guard : ℕ → Set (Site l → ℝ)
  /-- The matrix field. -/
  Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ
  /-- The noise covariance constant. -/
  Cq : ℝ
  /-- The start bound. -/
  L1 : ℝ
  /-- The growth rate. -/
  H0 : ℝ
  /-- The column constant `K₁`. -/
  K1 : ℝ
  /-- The column constant `C_s`. -/
  Cs : ℝ
  /-- The column scale `σ`. -/
  σ : ℝ
  /-- The weights `w`. -/
  w : Site l → ℝ
  /-- The number `p` of diagonal barriers. -/
  p : ℕ

section
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
/-- The node time `s_k`. -/
def Barrier_Ctx.s (k : ℕ) : ℝ := gridTime C.g k
/-- The step length `Δ_k = s_{k+1} − s_k`. -/
def Barrier_Ctx.Δ (k : ℕ) : ℝ := C.s (k + 1) - C.s k
/-- The step variance `v_k`. -/
def Barrier_Ctx.v (k : ℕ) : ℝ := C.g.stepVarN C.γ k
/-- The remaining variance `β(s_k)`. -/
def Barrier_Ctx.β (k : ℕ) : ℝ := remVar C.γ (C.s k)
/-- The derivative cap `N_g^{A_F}`. -/
def Barrier_Ctx.K : ℝ := C.Ng ^ C.AF
/-- The number of sites. -/
def Barrier_Ctx.dd (_C : Barrier_Ctx l n Ωs) : ℝ := Fintype.card (Site l)
/-- The dimension of the paired coordinates. -/
def Barrier_Ctx.dn (_C : Barrier_Ctx l n Ωs) : ℝ := Fintype.card (Site l ⊕ Site l)
/-- The noise bound `ν = √(2C_qN_g)`. -/
def Barrier_Ctx.ν : ℝ := Real.sqrt (2 * C.Cq * C.Ng)
/-- The radius `R_*(s_k) = 4L₁e^{H₀(s_k − s_{k₀})}`. -/
def Barrier_Ctx.R (k : ℕ) : ℝ := 4 * C.L1 * Real.exp (C.H0 * (C.s k - C.s C.k₀))
/-- The first-order bound `τ̄` of step `k`. -/
def Barrier_Ctx.tau (k : ℕ) : ℝ := barrier_Tau C.dn C.dd C.K (C.Δ k) (C.R k)
/-- The bound `ε₁` of step `k`. -/
def Barrier_Ctx.e1 (k : ℕ) : ℝ := barrier_E1 C.dn C.K (C.v k) C.x
/-- `κ = β(s_{k+1})^{−1/2}`. -/
def Barrier_Ctx.κ (k : ℕ) : ℝ := (Real.sqrt (C.β (k + 1)))⁻¹
/-- The gradient bound `λ̄` of step `k`. -/
def Barrier_Ctx.lb (k : ℕ) : ℝ := barrier_Lam (C.κ k) (C.R k) (C.tau k) (C.e1 k) C.ν C.dd
/-- The linear chaos bound `Λ̄` of step `k`. -/
def Barrier_Ctx.Λb (k : ℕ) : ℝ := Real.sqrt (C.v k) * C.lb k * (Real.sqrt C.dd * C.x)
/-- The gradient replacement bound `e` of step `k`. -/
def Barrier_Ctx.ee (k : ℕ) : ℝ := C.e1 k + C.κ k * barrier_E2 (C.tau k) (C.e1 k) C.ν (C.R k)
/-- The good start points of step `k`. -/
def Barrier_Ctx.good (k : ℕ) : Set (Site l → ℝ) :=
  barrier_Good C.Zf (C.guard k) (C.s k) (C.s (k + 1)) (C.R k) (C.tau k) (C.lb k)
/-- The frozen state at relative node `i`. -/
def Barrier_Ctx.st (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Bool × (Site l → ℝ) :=
  frozenSeq C.g C.γ C.guard C.x C.k₀ C.z₀ ω i
/-- The frozen point at relative node `i`. -/
def Barrier_Ctx.X (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Site l → ℝ := (C.st ω i).2
/-- The field along the frozen path at relative node `i`. -/
def Barrier_Ctx.Z (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
  C.Zf (C.X ω i, C.s (C.k₀ + i))
/-- The frozen remainder of step `k` for the test `(c, q, A)`. -/
def Barrier_Ctx.F (c : Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℕ → ℝ) (k : ℕ) :
    (Site l → ℝ) → (Site l → ℝ) → ℝ :=
  barrier_Rem C.Zf (C.good k) C.x (C.v k) (C.s k) (C.s (k + 1)) c q (A k)
/-- The linear coefficient of step `k` for the test `(c, q, A)`. -/
def Barrier_Ctx.coef (c : Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℕ → ℝ) (k : ℕ)
    (b : Site l → ℝ) (y : Site l) : ℝ := barrier_Coef C.Zf (C.s k) (C.s (k + 1)) c q (A k) b y
/-- The frozen step: alive and in the guard, the next point is the box-truncated Gaussian
step, and the field at the next node is the frozen step of the field. -/
private theorem Barrier_Ctx.Z_succ {ω : GridSpace (Site l) n Ωs} {i : ℕ} (ha : (C.st ω i).1 = true) (hg :
    C.X ω i ∈ C.guard (C.k₀ + i)) : C.Z ω (i + 1) = polyNext C.x (C.X ω i) (C.v (C.k₀ +
    i)) (barrier_Fld C.Zf (C.s (C.k₀ + i + 1))) (drawAt ω (C.k₀ + i)) := by
  classical
  have hZ : C.Z ω (i + 1) = C.Zf ((C.st ω (i + 1)).2, C.s (C.k₀ + i + 1)) := by
    unfold Z X; rw [show C.k₀ + (i + 1) = C.k₀ + i + 1 by omega]
  rw [hZ]
  unfold polyNext
  by_cases hb : ∀ y, |drawAt ω (C.k₀ + i) y| ≤ C.x
  · have hm : drawAt ω (C.k₀ + i) ∈ gaussFreezeSet C.x := hb
    have e : C.st ω (i + 1) = (true, C.X ω i + Real.sqrt (C.v (C.k₀ + i)) • drawAt ω (C.k₀ + i)) := by
      show frozenSeq C.g C.γ C.guard C.x C.k₀ C.z₀ ω (i + 1) = _; simp only [frozenSeq]
      split_ifs with h
      · rfl
      · exact absurd ⟨ha, hg, hb⟩ h
    rw [e, if_pos hm]; rfl
  · have hm : drawAt ω (C.k₀ + i) ∉ gaussFreezeSet C.x := hb
    have e : C.st ω (i + 1) = (false, C.X ω i) := by
      show frozenSeq C.g C.γ C.guard C.x C.k₀ C.z₀ ω (i + 1) = _; simp only [frozenSeq]
      split_ifs with h
      · exact absurd h.2.2 hb
      · rfl
    rw [e, if_neg hm]; rfl
/-- The gated node facts of (8.13) at relative node `j`: alive and in the guard, Hermitian, the
noise and drift identities, pair noise, the column bounds and `R_*‖J'‖ ≤ 1`. -/
def Barrier_Ctx.NodeOK (Bf : (Site l → ℝ) × ℝ → Site l → Matrix
    (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ) (w : Site l → ℝ) (K1 Cs σ : ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    Prop := (C.st ω j).1 = true ∧ C.X ω j ∈ C.guard (C.k₀ + j) ∧ (C.Zf (C.X ω j, C.s
    (C.k₀ + j))).IsHermitian ∧ (∀ i v v', noiseCoef C.γ (fun q => C.Zf q v v') (C.X ω j, C.s
    (C.k₀ + j)) i = (C.Zf (C.X ω j, C.s (C.k₀ + j)) * Bf (C.X ω j, C.s (C.k₀ + j)) i * C.Zf
    (C.X ω j, C.s (C.k₀ + j))) v v') ∧ (∀ v v', gen C.γ (fun q => C.Zf q v v') (C.X ω j, C.s
    (C.k₀ + j)) = (C.Zf (C.X ω j, C.s (C.k₀ + j)) * Jf (C.X ω j, C.s (C.k₀ + j)) * C.Zf
    (C.X ω j, C.s (C.k₀ + j))) v v') ∧ PairNoise w C.Cq (Bf (C.X ω j, C.s (C.k₀ + j))) ∧
    PairCols K1 Cs σ w (C.Zf (C.X ω j, C.s (C.k₀ + j))) ∧ OpLe2 (Jf (C.X ω j, C.s (C.k₀ + j)))
    (1 / C.R (C.k₀ + j))
end

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
omit [NeZero l] in private theorem Barrier_Ctx.K_nonneg (hNg : 0 < C.Ng) : 0 ≤ C.K := Real.rpow_nonneg hNg.le _
/-- One good step of the frozen path (nodes `i` and `i + 1` gated, the start cap at node `i`):
the start point is good, the change of `ℓ_c(Z^q)` is `A` times the linear chaos plus the frozen
remainder, the frozen mean is the drift up to `|c|₁ errD`, and the linear coefficients are
controlled by the noise of node `i + 1`. -/
private theorem Barrier_Ctx.step_good [∀ k, MeasurableSpace (Ωs k)]
    {Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {w : Site l → ℝ}
    {K1 Cs σ : ℝ} {ω : GridSpace (Site l) n Ωs} {i : ℕ}
    (hN0 : C.NodeOK Bf Jf w K1 Cs σ ω i) (hN1 : C.NodeOK Bf Jf w K1 Cs σ ω (i + 1))
    (hcap0 : ∀ a c, DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).re) (C.X ω i) 0 C.K ∧
      DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).im) (C.X ω i) 0 C.K)
    (hcap : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z (Real.sqrt (C.v k) * C.x) C.K ∧
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z (Real.sqrt (C.v k) * C.x) C.K)
    (htl : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      ‖C.Zf (Z, C.s (k + 1)) v v' - C.Zf (Z, C.s k) v v' - ((C.s (k + 1) - C.s k : ℝ) : ℂ) *
          deriv (fun s => C.Zf (Z, s) v v') (C.s k)‖ ≤ C.K * (C.s (k + 1) - C.s k) ^ 2 ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').re) Z| ≤ C.K * (C.s (k + 1) - C.s k) ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').im) Z| ≤ C.K * (C.s (k + 1) - C.s k))
    (hγ0 : 0 < C.γ) (hγ1 : C.γ ≤ 1) (hx : 1 ≤ C.x) (hNg : 0 < C.Ng)
    (hw : ∀ y, 0 < w y ∧ C.Ng⁻¹ ≤ w y) (hCq : 0 ≤ C.Cq) (hR : 0 < C.R (C.k₀ + i))
    (hZR : ‖C.Z ω i‖ ≤ C.R (C.k₀ + i))
    (c : Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℕ → ℝ) (hA : 0 < A (C.k₀ + i))
    (hsmall : 2 * q * (C.tau (C.k₀ + i) + C.Λb (C.k₀ + i) + C.dn * C.K *
      (C.v (C.k₀ + i) * C.x ^ 2 + (Real.sqrt (C.v (C.k₀ + i)) * C.x) ^ 3)) ≤ C.R (C.k₀ + i)) :
    C.X ω i ∈ C.good (C.k₀ + i) ∧
    barrier_L c (C.Z ω (i + 1) ^ q) - barrier_L c (C.Z ω i ^ q) = A (C.k₀ + i) * (boxInd C.x
      (drawAt ω (C.k₀ + i)) * Real.sqrt (C.v (C.k₀ + i)) * (∑ y, drawAt ω (C.k₀ + i) y *
      C.coef c q A (C.k₀ + i) (C.X ω i) y) + C.F c q A (C.k₀ + i) (C.X ω i) (drawAt ω (C.k₀ + i))) ∧
    A (C.k₀ + i) * ∫ u, C.F c q A (C.k₀ + i) (C.X ω i) u ∂stdGauss (Site l) ≤
      C.Δ (C.k₀ + i) * barrier_L c (∑ a ∈ Finset.Icc 1 q, C.Z ω i ^ a *
          Jf (C.X ω i, C.s (C.k₀ + i)) * C.Z ω i ^ (q + 1 - a)) +
        C.v (C.k₀ + i) / C.β (C.k₀ + i + 1) * barrier_L c (∑ a ∈ Finset.Icc 1 q,
          ∑ d ∈ Finset.Icc 1 (q - a), C.Z ω i ^ a * (∑ y, Bf (C.X ω (i + 1), C.s (C.k₀ + i + 1)) y *
            C.Z ω i ^ (q + 2 - a - d) * Bf (C.X ω (i + 1), C.s (C.k₀ + i + 1)) y) * C.Z ω i ^ d) +
        (∑ u, |c u|) * barrier_ErrD q (C.R (C.k₀ + i)) (C.tau (C.k₀ + i)) (C.Λb (C.k₀ + i)) C.K
          (C.v (C.k₀ + i)) C.x C.dd C.dn (C.Δ (C.k₀ + i)) (C.κ (C.k₀ + i)) C.ν (C.ee (C.k₀ + i)) ∧
    C.v (C.k₀ + i) * ∑ y, (A (C.k₀ + i) * C.coef c q A (C.k₀ + i) (C.X ω i) y) ^ 2 ≤
      2 * (C.v (C.k₀ + i) / C.β (C.k₀ + i + 1)) * (∑ y, barrier_L c (∑ a ∈ Finset.Icc 1 q,
        C.Z ω i ^ a * Bf (C.X ω (i + 1), C.s (C.k₀ + i + 1)) y * C.Z ω i ^ (q + 1 - a)) ^ 2) +
        2 * ((∑ u, |c u|) * (q * C.R (C.k₀ + i) ^ (q - 1))) ^ 2 *
          (C.dd * (C.v (C.k₀ + i) * C.ee (C.k₀ + i) ^ 2)) := by
  set k := C.k₀ + i with hk
  obtain ⟨ha, hg, -, -, hdr, -, -, hJ⟩ := hN0
  obtain ⟨-, -, -, hno, -, hPN, -, -⟩ := hN1
  set b := C.X ω i with hb
  set b' := C.X ω (i + 1) with hb'
  have hs0 : 0 ≤ C.s k := bar_gridTime_nonneg C.g k
  have hΔ0 : 0 ≤ C.Δ k := sub_nonneg.2 (bar_gridTime_mono C.g (Nat.le_succ k))
  have hv0 : 0 ≤ C.v k := bar_stepVarN_nonneg C.g hγ0.le k
  have hvΔ : C.v k ≤ C.Δ k := bar_stepVarN_le C.g hγ0.le hγ1 k
  have hvβ : |C.v k - C.β k * C.Δ k| ≤ C.Δ k ^ 2 := bar_stepVarN_sub C.g hγ0.le hγ1 k
  have hβ0 : 0 ≤ C.β k := (bar_remVar_pos hγ0 _).le
  have hβ01 : C.β k ≤ 1 := bar_remVar_le_one hγ0.le hγ1 hs0
  have hβ1 : 0 < C.β (k + 1) := bar_remVar_pos hγ0 _
  have hK : 0 ≤ C.K := C.K_nonneg hNg
  have hx0 : 0 ≤ C.x := by linarith
  have hcap1 := hcap k b hg
  have hbb' : b' ∈ Metric.closedBall b (Real.sqrt (C.v k) * C.x) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact frozenSeq_step_le C.g C.γ C.guard hx0 C.k₀ C.z₀ ω i
  have hJn : ‖Jf (b, C.s k)‖ ≤ 1 / C.R k := (bar_opLe2_iff _ (by positivity)).1 hJ
  have hdrift : ∀ a c, deriv (fun s => C.Zf (b, s) a c) (C.s k) + ((C.β k / 2 : ℝ) : ℂ) *
      ∑ y, iteratedFDeriv ℝ 2 (fun z => barrier_Fld C.Zf (C.s k) z a c) b (fun _ => Pi.single y 1) =
        (barrier_Fld C.Zf (C.s k) b * Jf (b, C.s k) * barrier_Fld C.Zf (C.s k) b) a c := fun a c => hdr a c
  have hnoise : ∀ y a c, ((Real.sqrt (C.β (k + 1)) : ℝ) : ℂ) * fderiv ℝ (fun z => barrier_Fld C.Zf
      (C.s (k + 1)) z a c) b' (Pi.single y 1) = (barrier_Fld C.Zf (C.s (k + 1)) b' * Bf (b', C.s
      (k + 1)) y * barrier_Fld C.Zf (C.s (k + 1)) b') a c := fun y a c => hno y a c
  have htime : ∀ a c, ‖barrier_Fld C.Zf (C.s (k + 1)) b a c - barrier_Fld C.Zf (C.s k) b a c -
      ((C.Δ k : ℝ) : ℂ) * deriv (fun s => C.Zf (b, s) a c) (C.s k)‖ ≤ C.K * C.Δ k ^ 2 :=
    fun a c => (htl k b hg a c).1
  have hlapRe := fun a c => (htl k b hg a c).2.1
  have hlapIm := fun a c => (htl k b hg a c).2.2
  have hYR : ‖barrier_Fld C.Zf (C.s k) b‖ ≤ C.R k := hZR
  have hsm : 2 * q * (barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card (Site l)) C.K (C.Δ k)
      (C.R k) + Real.sqrt (C.v k) * barrier_Lam (Real.sqrt (C.β (k + 1)))⁻¹ (C.R k)
        (barrier_Tau (Fintype.card (Site l ⊕ Site l)) (Fintype.card (Site l)) C.K (C.Δ k) (C.R k))
        (barrier_E1 (Fintype.card (Site l ⊕ Site l)) C.K (C.v k) C.x) (Real.sqrt (2 * C.Cq * C.Ng))
        (Fintype.card (Site l)) * (Real.sqrt (Fintype.card (Site l)) * C.x) +
      Fintype.card (Site l ⊕ Site l) * C.K * (C.v k * C.x ^ 2 + (Real.sqrt (C.v k) * C.x) ^ 3))
      ≤ C.R k := hsmall
  obtain ⟨hD, hLin⟩ := bar_step_full (Φ₀ := barrier_Fld C.Zf (C.s k)) (Φ₁ := barrier_Fld C.Zf (C.s (k + 1)))
    hK hΔ0 hv0 hvΔ hvβ hβ0 hβ01 hβ1 hx hR hYR hJn hNg hw hCq hPN hcap0 hcap1 htime hlapRe hlapIm
    hdrift hbb' hnoise c q hsm
  obtain ⟨hτb, -, -, hlam⟩ := bar_step_core (Φ₀ := barrier_Fld C.Zf (C.s k))
    (Φ₁ := barrier_Fld C.Zf (C.s (k + 1))) hK hΔ0 hv0 hvΔ hvβ hβ0 hβ01 hβ1 hx hR hYR hJn hNg hw hCq
    hPN hcap0 hcap1 htime hlapRe hlapIm hdrift hbb' hnoise
  have hP0 : barrier_Proxy (barrier_Fld C.Zf (C.s k)) b = barrier_Fld C.Zf (C.s k) b :=
    bar_proxy_eq_of_cap hcap0 (Metric.mem_closedBall_self le_rfl)
  have hP1 : barrier_Proxy (barrier_Fld C.Zf (C.s (k + 1))) b = barrier_Fld C.Zf (C.s (k + 1)) b :=
    bar_proxy_eq_of_cap hcap1 (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) hx0))
  have hgood : b ∈ C.good k := by
    refine ⟨hg, ?_, ?_, fun u => ?_⟩
    · rw [hP0]; exact hYR
    · rw [hP0, hP1]; exact hτb
    · exact hlam (fun y => (u y : ℝ))
  have hcoef : ∀ y, A k * C.coef c q A k b y =
      barrier_L c (powD1 (barrier_Fld C.Zf (C.s k) b) (matD1 (barrier_Fld C.Zf (C.s (k + 1))) b y) q) := by
    intro y
    simp only [coef, barrier_Coef, hP0]
    field_simp
  refine ⟨hgood, ?_, ?_, ?_⟩
  · -- the change along the path
    have hZ1 : C.Z ω (i + 1) = polyNext C.x b (C.v k) (barrier_Fld C.Zf (C.s (k + 1)))
        (drawAt ω k) := C.Z_succ ha hg
    rw [hZ1]
    simp only [F, barrier_Rem, Set.indicator_of_mem hgood, one_mul]
    rw [bar_polyNext_proxy (Φ := barrier_Fld C.Zf (C.s (k + 1))) hx0 hcap1, hP0]
    have e1 : C.Z ω i = barrier_Fld C.Zf (C.s k) b := rfl
    rw [e1]
    have e2 : ∀ y, barrier_Coef C.Zf (C.s k) (C.s (k + 1)) c q (A k) b y = C.coef c q A k b y :=
      fun y => rfl
    simp only [e2]
    field_simp
    ring
  · have hI : ∫ u, C.F c q A k b u ∂stdGauss (Site l) =
        (barrier_L c (polyMean C.x b (C.v k) (barrier_Fld C.Zf (C.s (k + 1))) q) -
          barrier_L c (barrier_Proxy (barrier_Fld C.Zf (C.s k)) b ^ q)) / A k :=
      bar_integral_rem hx0 hgood hcap1 c q
    rw [hI, hP0]
    have e : A k * ((barrier_L c (polyMean C.x b (C.v k) (barrier_Fld C.Zf (C.s (k + 1))) q) -
        barrier_L c (barrier_Fld C.Zf (C.s k) b ^ q)) / A k) =
        barrier_L c (polyMean C.x b (C.v k) (barrier_Fld C.Zf (C.s (k + 1))) q) -
          barrier_L c (barrier_Fld C.Zf (C.s k) b ^ q) := by field_simp
    rw [e]; exact hD
  · simp only [hcoef]; exact hLin
end

section NormBar
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
private theorem bar_norm_le_of_barLe {K1 R : ℝ} {w : Site l → ℝ} {p : ℕ} (hp : 1 ≤ p) (hR : 0 ≤ R)
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hZ : Z.IsHermitian)
    (hb : Barrier_Le K1 w R p Z) : ‖Z‖ ≤ R := by
  have h := (bar_norm_pow_le_trace hZ p).trans hb.2
  exact le_of_pow_le_pow_left₀ (by omega) hR h
end NormBar

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
omit [NeZero l] in
private theorem Barrier_Ctx.v_div_le (hγ : 0 < C.γ) {k : ℕ} (hΔ1 : C.Δ k ≤ 1) :
    0 ≤ C.v k / C.β (k + 1) ∧ C.v k / C.β (k + 1) ≤ 2 * C.Δ k := by
  have hβ := bar_remVar_pos hγ (C.s (k + 1))
  have e : C.v k / C.β (k + 1) = Real.exp (C.Δ k) - 1 := by
    rw [v, bar_stepVarN_eq', β]; field_simp; rfl
  have hΔ0 : 0 ≤ C.Δ k := sub_nonneg.2 (bar_gridTime_mono C.g (Nat.le_succ k))
  rw [e]
  exact ⟨by linarith [Real.add_one_le_exp (C.Δ k)], bar_exp_sub_one_le hΔ0 hΔ1⟩
/-- The ratio bound of one test `(c, q, A, λ)` along a path (§8.4.2): with all nodes up to `m`
gated, the barriers below `m`, and both martingales at most `r` up to `m`,
`ℓ_c(Z_m^q)/A_m ≤ max(ℓ_c(Z_0^q)/A_0, 0) + 1/8 + 4r + ∑_{i<m} eD_i`. -/
private theorem Barrier_Ctx.ratio [∀ k, MeasurableSpace (Ωs k)]
    {Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {w : Site l → ℝ}
    {K1 Cs σ : ℝ} {p : ℕ} (hp : 1 ≤ p) (ω : GridSpace (Site l) n Ωs) (m : ℕ)
    (c : Site l ⊕ Site l → ℝ) (q : ℕ) (A : ℕ → ℝ) (lam Vn r : ℝ) (cL eD : ℕ → ℝ)
    (hA : ∀ k, 0 < A k) (hAs : ∀ k, A (k + 1) = A k * Real.exp (lam * C.Δ k)) (hlam : 0 ≤ lam)
    (hTd : ∀ i (Y J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (B' : Site l → Matrix
      (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Y.IsHermitian → Barrier_Le K1 w (C.R (C.k₀ +
      i)) p Y → OpLe2 J (1 / C.R (C.k₀ + i)) → PairNoise w C.Cq B' → ∀ κ₂ : ℝ, 0 ≤ κ₂ → κ₂ ≤ 2 *
      C.Δ (C.k₀ + i) → C.Δ (C.k₀ + i) * barrier_L c (∑ a ∈ Finset.Icc 1 q, Y ^ a * J * Y ^ (q +
      1 - a)) + κ₂ * barrier_L c (∑ a ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 (q - a), Y ^ a * (∑ y,
      B' y * Y ^ (q + 2 - a - d) * B' y) * Y ^ d) ≤ lam / 8 * C.Δ (C.k₀ + i) * A (C.k₀ + i))
    (hTn : ∀ i (Y : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (B' : Site l → Matrix
      (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Y.IsHermitian → Barrier_Le K1 w (C.R (C.k₀ +
      i)) p Y → PairNoise w C.Cq B' → PairCols K1 Cs σ w Y → ∑ y, barrier_L c (∑ a ∈ Finset.Icc 1 q,
      Y ^ a * B' y * Y ^ (q + 1 - a)) ^ 2 ≤ (Vn * A (C.k₀ + i)) ^ 2)
    (hcL : ∀ k, C.k₀ ≤ k → k < n → 4 * C.Δ k * Vn ^ 2 + 2 * ((∑ u, |c u|) * (q * C.R k ^ (q - 1)) / A k) ^ 2 *
      (C.dd * (C.v k * C.ee k ^ 2)) ≤ cL k)
    (heD : ∀ k, C.k₀ ≤ k → k < n → (∑ u, |c u|) * barrier_ErrD q (C.R k) (C.tau k) (C.Λb k) C.K (C.v k) C.x C.dd C.dn
      (C.Δ k) (C.κ k) C.ν (C.ee k) / A k ≤ eD k) (heD0 : ∀ k, 0 ≤ eD k)
    (hcap : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z (Real.sqrt (C.v k) * C.x) C.K ∧
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z (Real.sqrt (C.v k) * C.x) C.K)
    (htl : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      ‖C.Zf (Z, C.s (k + 1)) v v' - C.Zf (Z, C.s k) v v' - ((C.s (k + 1) - C.s k : ℝ) : ℂ) *
          deriv (fun s => C.Zf (Z, s) v v') (C.s k)‖ ≤ C.K * (C.s (k + 1) - C.s k) ^ 2 ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').re) Z| ≤ C.K * (C.s (k + 1) - C.s k) ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').im) Z| ≤ C.K * (C.s (k + 1) - C.s k))
    (hγ0 : 0 < C.γ) (hγ1 : C.γ ≤ 1) (hΔ1 : ∀ k, C.Δ k ≤ 1) (hx : 1 ≤ C.x) (hNg : 0 < C.Ng)
    (hw : ∀ y, 0 < w y ∧ C.Ng⁻¹ ≤ w y) (hCq : 0 ≤ C.Cq) (hR : ∀ k, 0 < C.R k)
    (hsmall : ∀ k, C.k₀ ≤ k → k < n → 2 * q * (C.tau k + C.Λb k + C.dn * C.K *
      (C.v k * C.x ^ 2 + (Real.sqrt (C.v k) * C.x) ^ 3)) ≤ C.R k)
    (hN : ∀ i ≤ m, C.NodeOK Bf Jf w K1 Cs σ ω i)
    (hB : ∀ i < m, Barrier_Le K1 w (C.R (C.k₀ + i)) p (C.Z ω i))
    (hc0 : ∀ i < m, ∀ a c, DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).re) (C.X ω i) 0 C.K ∧
      DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).im) (C.X ω i) 0 C.K)
    (hn : C.k₀ + m ≤ n)
    (hL : ∀ k ≤ m, |barrier_SL C.g C.γ C.x C.k₀ (fun i ω' => barrier_Cut (C.v (C.k₀ + i)) (cL (C.k₀ + i))
      (C.coef c q A (C.k₀ + i) (C.X ω' i))) k ω| ≤ r)
    (hQ : ∀ j ≤ m, |barrier_SQ C.k₀ (fun i ω' => C.X ω' i) (fun i => C.F c q A (C.k₀ + i)) j ω| ≤ r) :
    barrier_L c (C.Z ω m ^ q) / A (C.k₀ + m) ≤ max (barrier_L c (C.Z ω 0 ^ q) / A (C.k₀ + 0)) 0 + 1 / 8 +
      4 * r + ∑ i ∈ Finset.range m, eD (C.k₀ + i) := by
  set Xs : ℕ → ℝ := fun i => barrier_L c (C.Z ω i ^ q) / A (C.k₀ + i) with hXs
  set L : ℕ → ℝ := fun i => boxInd C.x (drawAt ω (C.k₀ + i)) * Real.sqrt (C.v (C.k₀ + i)) *
    ∑ y, barrier_Cut (C.v (C.k₀ + i)) (cL (C.k₀ + i)) (C.coef c q A (C.k₀ + i) (C.X ω i)) y *
      drawAt ω (C.k₀ + i) y with hLdef
  set Q : ℕ → ℝ := fun i => barrier_Qinc C.k₀ (fun i ω' => C.X ω' i)
    (fun i => C.F c q A (C.k₀ + i)) i ω with hQdef
  set D : ℕ → ℝ := fun i => ∫ u, C.F c q A (C.k₀ + i) (C.X ω i) u ∂stdGauss (Site l) with hDdef
  have key : ∀ i < m, Xs (i + 1) = Real.exp (-(lam * C.Δ (C.k₀ + i))) * (Xs i + L i + Q i + D i) ∧
      D i ≤ lam * C.Δ (C.k₀ + i) / 8 + eD (C.k₀ + i) := by
    intro i hi
    have hin : C.k₀ + i < n := by omega
    have hN0 := hN i hi.le
    have hN1 := hN (i + 1) hi
    have hYh : (C.Z ω i).IsHermitian := hN0.2.2.1
    have hZR : ‖C.Z ω i‖ ≤ C.R (C.k₀ + i) := bar_norm_le_of_barLe hp (hR _).le hYh (hB i hi)
    obtain ⟨-, hinc, hdr, hlin⟩ := C.step_good hN0 hN1 (hc0 i hi) hcap htl hγ0 hγ1 hx hNg hw hCq
      (hR _) hZR c q A (hA _) (hsmall _ (Nat.le_add_right _ _) hin)
    obtain ⟨hκ0, hκ2⟩ := C.v_div_le hγ0 (hΔ1 (C.k₀ + i))
    have hAk := hA (C.k₀ + i)
    have hΔk : 0 ≤ C.Δ (C.k₀ + i) := sub_nonneg.2 (bar_gridTime_mono C.g (Nat.le_succ _))
    have hTd' := hTd i (C.Z ω i) (Jf (C.X ω i, C.s (C.k₀ + i))) (Bf (C.X ω (i + 1), C.s (C.k₀ +
      i + 1))) hYh (hB i hi) hN0.2.2.2.2.2.2.2 hN1.2.2.2.2.2.1 _ hκ0 hκ2
    have hTn' := hTn i (C.Z ω i) (Bf (C.X ω (i + 1), C.s (C.k₀ + i + 1))) hYh (hB i hi)
      hN1.2.2.2.2.2.1 hN0.2.2.2.2.2.2.1
    have hcut : C.v (C.k₀ + i) * ∑ y, C.coef c q A (C.k₀ + i) (C.X ω i) y ^ 2 ≤ cL (C.k₀ + i) := by
      refine le_trans ?_ (hcL _ (Nat.le_add_right _ _) hin)
      have h1 : C.v (C.k₀ + i) * ∑ y, (A (C.k₀ + i) * C.coef c q A (C.k₀ + i) (C.X ω i) y) ^ 2 =
          A (C.k₀ + i) ^ 2 * (C.v (C.k₀ + i) * ∑ y, C.coef c q A (C.k₀ + i) (C.X ω i) y ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [h1] at hlin
      have h2 : 2 * (C.v (C.k₀ + i) / C.β (C.k₀ + i + 1)) * ∑ y, barrier_L c (∑ a ∈ Finset.Icc 1 q,
          C.Z ω i ^ a * Bf (C.X ω (i + 1), C.s (C.k₀ + i + 1)) y * C.Z ω i ^ (q + 1 - a)) ^ 2 ≤
          2 * (2 * C.Δ (C.k₀ + i)) * (Vn * A (C.k₀ + i)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hκ2 (by norm_num)) hTn'
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have hA2 : 0 < A (C.k₀ + i) ^ 2 := (by positivity); rw [← mul_le_mul_iff_of_pos_left hA2]
      have e3 : A (C.k₀ + i) ^ 2 * (4 * C.Δ (C.k₀ + i) * Vn ^ 2 + 2 * ((∑ u, |c u|) * (q * C.R
          (C.k₀ + i) ^ (q - 1)) / A (C.k₀ + i)) ^ 2 * (C.dd * (C.v (C.k₀ + i) * C.ee (C.k₀ +
          i) ^ 2))) = 2 * (2 * C.Δ (C.k₀ + i)) * (Vn * A (C.k₀ + i)) ^ 2 + 2 * ((∑ u, |c u|) *
          (q * C.R (C.k₀ + i) ^ (q - 1))) ^ 2 * (C.dd * (C.v (C.k₀ + i) * C.ee (C.k₀ +
          i) ^ 2)) := by
        field_simp
        ring
      rw [e3]; linarith
    have hcutE : barrier_Cut (C.v (C.k₀ + i)) (cL (C.k₀ + i)) (C.coef c q A (C.k₀ + i) (C.X ω i)) =
        C.coef c q A (C.k₀ + i) (C.X ω i) := by
      unfold barrier_Cut
      rw [if_pos hcut]
    have hQi : Q i = C.F c q A (C.k₀ + i) (C.X ω i) (drawAt ω (C.k₀ + i)) - D i := by
      simp only [hQdef, hDdef, barrier_Qinc, if_pos hin]
    have hLi : L i = boxInd C.x (drawAt ω (C.k₀ + i)) * Real.sqrt (C.v (C.k₀ + i)) *
        ∑ y, drawAt ω (C.k₀ + i) y * C.coef c q A (C.k₀ + i) (C.X ω i) y := by
      simp only [hLdef, hcutE]
      congr 1
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    constructor
    · -- the recursion
      have hS : barrier_L c (C.Z ω (i + 1) ^ q) =
          barrier_L c (C.Z ω i ^ q) + A (C.k₀ + i) * (L i + Q i + D i) := by
        rw [hLi, hQi]
        linarith
      simp only [hXs]
      rw [show C.k₀ + (i + 1) = C.k₀ + i + 1 by omega, hAs, hS, Real.exp_neg]
      field_simp
      ring
    · -- the drift
      have h1 : A (C.k₀ + i) * D i ≤ lam / 8 * C.Δ (C.k₀ + i) * A (C.k₀ + i) + (∑ u, |c u|) *
          barrier_ErrD q (C.R (C.k₀ + i)) (C.tau (C.k₀ + i)) (C.Λb (C.k₀ + i)) C.K (C.v (C.k₀ +
          i)) C.x C.dd C.dn (C.Δ (C.k₀ + i)) (C.κ (C.k₀ + i)) C.ν (C.ee (C.k₀ + i)) := by
        refine hdr.trans ?_
        linarith
      have h2 := heD (C.k₀ + i) (Nat.le_add_right _ _) hin
      rw [div_le_iff₀ hAk] at h2
      have h3 : A (C.k₀ + i) * D i ≤ A (C.k₀ + i) * (lam * C.Δ (C.k₀ + i) / 8 +
          eD (C.k₀ + i)) := by nlinarith
      exact le_of_mul_le_mul_left h3 hAk
  have hΔ0 : ∀ i, 0 ≤ C.Δ (C.k₀ + i) := fun i => sub_nonneg.2 (bar_gridTime_mono C.g (Nat.le_succ _))
  have h := bar_ratio Xs (fun i => C.Δ (C.k₀ + i)) L Q D (fun i => eD (C.k₀ + i)) lam r hlam hΔ0
    (fun i => heD0 _) m (fun i hi => (key i hi).1) (fun i hi => (key i hi).2)
    (fun k hk => hL k hk) (fun k hk => hQ k hk)
  exact h
end

/-- The growth rate `H₀ = 8(C_o + 2C_iK_* + 2 + 2C_tK_*)`, `K_* = 32max(1, K₁)`; it depends only
on `K₁` and `C_q`. -/
def barrier_H0 (K1 Cq : ℝ) : ℝ :=
  8 * (barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1) + 2 + 2 * barrier_Ctr Cq * (32 * max 1 K1))
private theorem barrier_H0_pos {K1 Cq : ℝ} (hCq : 0 < Cq) : 0 < barrier_H0 K1 Cq := by
  unfold barrier_H0
  have := barrier_Cord_pos; have := barrier_Cito_pos hCq; have := barrier_Ctr_pos hCq
  have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _); positivity

section
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
omit [NeZero l] in
private theorem Barrier_Ctx.R_succ (k : ℕ) : C.R (k + 1) = C.R k * Real.exp (C.H0 * C.Δ k) := by
  unfold R Δ; rw [mul_assoc (4 * C.L1), ← Real.exp_add]; congr 2; ring
omit [NeZero l] in
private theorem Barrier_Ctx.R_pos (hL1 : 0 < C.L1) (k : ℕ) : 0 < C.R k := by unfold R; positivity
omit [NeZero l] in
private theorem Barrier_Ctx.R_ge (hL1 : 0 < C.L1) (hH : 0 ≤ C.H0) {k : ℕ} (hk : C.k₀ ≤ k) : 4 * C.L1 ≤ C.R k := by
  unfold R; have h1 : C.s C.k₀ ≤ C.s k := bar_gridTime_mono C.g hk
  have : 1 ≤ Real.exp (C.H0 * (C.s k - C.s C.k₀)) := Real.one_le_exp (mul_nonneg hH (by linarith))
  nlinarith
omit [NeZero l] in
private theorem Barrier_Ctx.R_le (hL1 : 0 < C.L1) (hH : 0 ≤ C.H0) {k : ℕ} (hk : C.s k - C.s C.k₀ ≤ 2) :
    C.R k ≤ 4 * C.L1 * Real.exp (2 * C.H0) := by
  unfold R
  have : C.H0 * (C.s k - C.s C.k₀) ≤ 2 * C.H0 := by nlinarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (by positivity)
omit [NeZero l] in
private theorem Barrier_Ctx.Aj_succ (K1 : ℝ) (w : Site l → ℝ) (j : ℕ) (v : Site l ⊕ Site l) (k : ℕ) :
    Aj K1 w (C.R (k + 1)) j v =
      Aj K1 w (C.R k) j v * Real.exp (((2 * j - 2 : ℕ) : ℝ) * C.H0 * C.Δ k) := by
  unfold Aj
  rw [C.R_succ, mul_pow, ← Real.exp_natCast_mul]
  ring_nf
omit [NeZero l] in
private theorem Barrier_Ctx.Rpow_succ (p k : ℕ) :
    C.R (k + 1) ^ (2 * p) = C.R k ^ (2 * p) * Real.exp (((2 * p : ℕ) : ℝ) * C.H0 * C.Δ k) := by
  rw [C.R_succ, mul_pow, ← Real.exp_natCast_mul]
  ring_nf
end

section TestInst
variable {l : ℕ} [NeZero l]
/-- The drift of a diagonal test with `j ≥ 2` is at most `(2j − 2)H₀Δ/8` times `A_j(v)`. -/
private theorem bar_diag_td {Cq K1 R : ℝ} (hCq : 0 < Cq) {p : ℕ} {w : Site l → ℝ} {Y J :
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B : Site l → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian) (hR : 0 < R) (hw : ∀ x, 0 < w x) (hp : 1 ≤ p)
    (hJ : OpLe2 J (1 / R)) (hB : PairNoise w Cq B) (hbar : Barrier_Le K1 w R p Y) (v :
    Site l ⊕ Site l) {j : ℕ} (hj : j ∈ Finset.Icc 2 p) {Δ κ₂ : ℝ} (hΔ : 0 ≤ Δ) (hκ0 : 0 ≤ κ₂)
    (hκ : κ₂ ≤ 2 * Δ) : Δ * barrier_L (Pi.single v 1) (∑ a ∈ Finset.Icc 1 (2 * j), Y ^ a * J *
    Y ^ (2 * j + 1 - a)) + κ₂ * barrier_L (Pi.single v 1) (∑ a ∈ Finset.Icc 1 (2 * j),
    ∑ d ∈ Finset.Icc 1 (2 * j - a), Y ^ a * (∑ y, B y * Y ^ (2 * j + 2 - a - d) * B y) *
    Y ^ d) ≤ ((2 * j - 2 : ℕ) : ℝ) * barrier_H0 K1 Cq / 8 * Δ * Aj K1 w R j v := by
  obtain ⟨hj2, hjp⟩ := Finset.mem_Icc.1 hj
  have h := bar_test_diag_drift hCq hY hR hw hp hJ hB hbar v (Finset.mem_Icc.2 ⟨by omega, hjp⟩)
    hΔ hκ0 hκ
  refine h.trans ?_
  have hA : 0 ≤ Aj K1 w R j v := (bar_Aj_pos K1 hw hR (by omega) v).le
  have hc1 : 0 ≤ barrier_Cord := barrier_Cord_pos.le
  have hc2 : 0 ≤ barrier_Cito Cq := (barrier_Cito_pos hCq).le
  have hc3 : 0 ≤ barrier_Ctr Cq := (barrier_Ctr_pos hCq).le
  have hK : 0 ≤ 32 * max 1 K1 := by positivity
  have hjj : (j : ℝ) ≤ ((2 * j - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    linarith
  have hb : (j : ℝ) * (barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1)) ≤
      ((2 * j - 2 : ℕ) : ℝ) * barrier_H0 K1 Cq / 8 := by
    unfold barrier_H0
    have h0 : 0 ≤ barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1) := by positivity
    have h1 : barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1) ≤
        barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1) + 2 + 2 * barrier_Ctr Cq * (32 * max 1 K1) := by
      have : 0 ≤ 2 * barrier_Ctr Cq * (32 * max 1 K1) := by positivity
      linarith
    have := mul_le_mul hjj h1 h0 (Nat.cast_nonneg _)
    linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hA) hΔ
  nlinarith
/-- The drift of the trace test is at most `2pH₀Δ/8` times `R^{2p}`. -/
private theorem bar_trace_td {Cq K1 R : ℝ} (hCq : 0 < Cq) {p : ℕ} {w : Site l → ℝ} {Y J :
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {B : Site l → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian) (hR : 0 < R) (hw : ∀ x, 0 < w x) (hp : (1 +
    Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ p) (hJ : OpLe2 J (1 / R)) (hB :
    PairNoise w Cq B) (hbar : Barrier_Le K1 w R p Y) {Δ κ₂ : ℝ} (hΔ : 0 ≤ Δ) (hκ0 : 0 ≤ κ₂) (hκ :
    κ₂ ≤ 2 * Δ) : Δ * barrier_L (fun _ => 1) (∑ a ∈ Finset.Icc 1 (2 * p), Y ^ a * J * Y ^ (2 * p +
    1 - a)) + κ₂ * barrier_L (fun _ => 1) (∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 *
    p - a), Y ^ a * (∑ y, B y * Y ^ (2 * p + 2 - a - d) * B y) * Y ^ d) ≤ ((2 * p : ℕ) :
    ℝ) * barrier_H0 K1 Cq / 8 * Δ * R ^ (2 * p) := by
  have h := bar_test_trace_drift hCq hY hR hw hp hJ hB hbar hΔ hκ0 hκ
  refine h.trans ?_
  have hA : 0 ≤ R ^ (2 * p) := by positivity
  have hc1 : 0 ≤ barrier_Cord := barrier_Cord_pos.le
  have hc2 : 0 ≤ barrier_Cito Cq := (barrier_Cito_pos hCq).le
  have hc3 : 0 ≤ barrier_Ctr Cq := (barrier_Ctr_pos hCq).le
  have hK : 0 ≤ 32 * max 1 K1 := by positivity
  have hb : (p : ℝ) * (2 + 2 * barrier_Ctr Cq * (32 * max 1 K1)) ≤
      ((2 * p : ℕ) : ℝ) * barrier_H0 K1 Cq / 8 := by
    unfold barrier_H0
    push_cast
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have h1 : 0 ≤ barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1) := by positivity
    have h2 : 0 ≤ barrier_Ctr Cq * (32 * max 1 K1) := by positivity
    have e : 2 * (p : ℝ) * (8 * (barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1) + 2 +
        2 * barrier_Ctr Cq * (32 * max 1 K1))) / 8 - p * (2 + 2 * barrier_Ctr Cq * (32 * max 1 K1)) =
        2 * p * (barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1)) + 2 * p +
          2 * p * (barrier_Ctr Cq * (32 * max 1 K1)) := by ring
    have : 0 ≤ 2 * (p : ℝ) * (barrier_Cord + 2 * barrier_Cito Cq * (32 * max 1 K1)) + 2 * p +
        2 * p * (barrier_Ctr Cq * (32 * max 1 K1)) := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hA) hΔ
  nlinarith
/-- The noise of a diagonal test with `j ≤ p`, against `V_n = (C_N + C_T)σ²p`. -/
private theorem bar_diag_tn {Cq K1 Cs L1 R σ : ℝ} (hCq : 0 < Cq) (hL1 : 0 < L1) {p : ℕ}
    {w : Site l → ℝ} {Y : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian)
    (hR : 4 * L1 ≤ R) (hσ : 0 < σ) (hw : ∀ x, 0 < w x) (hp : 1 ≤ p) (hB : PairNoise w Cq B)
    (hC : PairCols K1 Cs σ w Y) (hbar : Barrier_Le K1 w R p Y) (v : Site l ⊕ Site l) {j : ℕ}
    (hj : j ∈ Finset.Icc 2 p) :
    ∑ y, barrier_L (Pi.single v 1) (∑ a ∈ Finset.Icc 1 (2 * j), Y ^ a * B y * Y ^ (2 * j + 1 - a)) ^ 2
      ≤ ((barrier_CN Cq K1 Cs L1 + barrier_CTN Cq K1 Cs L1) * σ ^ 2 * p * Aj K1 w R j v) ^ 2 := by
  obtain ⟨hj2, hjp⟩ := Finset.mem_Icc.1 hj
  have h := bar_test_diag_noise hCq hL1 hY hR hσ hw hp hB hC hbar v
    (Finset.mem_Icc.2 ⟨by omega, hjp⟩)
  refine h.trans (pow_le_pow_left₀ ?_ ?_ 2)
  · have := (barrier_CN_pos (K1 := K1) (Cs := Cs) hCq hL1).le
    have := (bar_Aj_pos K1 hw (show 0 < R by linarith) (show 1 ≤ j by omega) v).le
    positivity
  · have h1 := (barrier_CN_pos (K1 := K1) (Cs := Cs) hCq hL1).le
    have h2 := (barrier_CTN_pos (K1 := K1) (Cs := Cs) hCq hL1).le
    have hA := (bar_Aj_pos K1 hw (show 0 < R by linarith) (show 1 ≤ j by omega) v).le
    have hjp' : (j : ℝ) ≤ p := (by exact_mod_cast hjp); have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    have : barrier_CN Cq K1 Cs L1 * σ ^ 2 ≤ (barrier_CN Cq K1 Cs L1 + barrier_CTN Cq K1 Cs L1) * σ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hσ2
    have h3 : barrier_CN Cq K1 Cs L1 * σ ^ 2 * j ≤ (barrier_CN Cq K1 Cs L1 + barrier_CTN Cq K1 Cs
        L1) * σ ^ 2 * p := mul_le_mul this hjp' (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right h3 hA
private theorem bar_trace_tn {Cq K1 Cs L1 R σ : ℝ} (hCq : 0 < Cq) (hL1 : 0 < L1) {p : ℕ}
    {w : Site l → ℝ} {Y : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hY : Y.IsHermitian)
    (hR : 4 * L1 ≤ R) (hσ : 0 < σ) (hw : ∀ x, 0 < w x)
    (hp : (1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ p) (hB : PairNoise w Cq B)
    (hC : PairCols K1 Cs σ w Y) (hbar : Barrier_Le K1 w R p Y) :
    ∑ y, barrier_L (fun _ => 1) (∑ a ∈ Finset.Icc 1 (2 * p), Y ^ a * B y * Y ^ (2 * p + 1 - a)) ^ 2
      ≤ ((barrier_CN Cq K1 Cs L1 + barrier_CTN Cq K1 Cs L1) * σ ^ 2 * p * R ^ (2 * p)) ^ 2 := by
  have h := bar_test_trace_noise hCq hL1 hY hR hσ hw hp hB hC hbar
  have hR0 : 0 ≤ R := by linarith
  refine h.trans (pow_le_pow_left₀ ?_ ?_ 2)
  · have := (barrier_CTN_pos (K1 := K1) (Cs := Cs) hCq hL1).le; positivity
  · have h1 := (barrier_CN_pos (K1 := K1) (Cs := Cs) hCq hL1).le
    have h2 := (barrier_CTN_pos (K1 := K1) (Cs := Cs) hCq hL1).le
    have : 0 ≤ σ ^ 2 * p * R ^ (2 * p) := by positivity
    have e : (barrier_CN Cq K1 Cs L1 + barrier_CTN Cq K1 Cs L1) * σ ^ 2 * p * R ^ (2 * p) =
        barrier_CTN Cq K1 Cs L1 * σ ^ 2 * p * R ^ (2 * p) +
          barrier_CN Cq K1 Cs L1 * (σ ^ 2 * p * R ^ (2 * p)) := by ring
    rw [e]; have := mul_nonneg h1 this; linarith
end TestInst

private theorem bar_cap_zero {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {b z : ι → ℝ} {r K : ℝ}
    (h : DerivCap F b r K) (hz : z ∈ Metric.closedBall b r) : DerivCap F z 0 K := by
  intro Z' hZ'
  have : Z' = z := by rw [Metric.mem_closedBall] at hZ'; exact dist_le_zero.1 hZ'
  rw [this]
  exact h z hz

section Spec
open scoped Matrix.Norms.L2Operator
variable {l : ℕ} [NeZero l]
private theorem bar_norm_of_trace_half {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hZ : Z.IsHermitian) {R : ℝ} (hR : 0 < R) {p : ℕ} (hp : 1 ≤ p)
    (h : (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p) / 2) : ‖Z‖ ≤ R * (1 - 1 / (4 * p)) := by
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hc : 0 ≤ 1 - 1 / (4 * (p : ℝ)) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
  by_contra hlt
  push_neg at hlt
  have h1 := bar_norm_pow_le_trace hZ p
  have hpos : 0 ≤ R * (1 - 1 / (4 * p)) := mul_nonneg hR.le hc
  have h2 : (R * (1 - 1 / (4 * p))) ^ (2 * p) < ‖Z‖ ^ (2 * p) :=
    pow_lt_pow_left₀ hlt hpos (by omega)
  have hb := one_add_mul_le_pow (a := -(1 / (4 * (p : ℝ)))) (by
    have : 1 / (4 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith) (2 * p)
  have e : (2 * p : ℕ) * (-(1 / (4 * (p : ℝ)))) = -(1 / 2) := by push_cast; field_simp; ring
  rw [e, ← sub_eq_add_neg] at hb
  have h3 : R ^ (2 * p) / 2 ≤ (R * (1 - 1 / (4 * p))) ^ (2 * p) := by
    rw [mul_pow]; have hR2 : 0 < R ^ (2 * p) := by positivity
    have : (1 + -(1 / (4 * (p : ℝ)))) = 1 - 1 / (4 * p) := (by ring); rw [this] at hb; nlinarith
  linarith
/-- The initial diagonal ratio: `m_j(v) ≤ A_j(v)/8` at `R = 4L₁` when `‖Z‖ ≤ L₁` and the column
bound holds. -/
private theorem bar_diag_init {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hZ : Z.IsHermitian)
    {K1 Cs σ L1 : ℝ} {w : Site l → ℝ} (hw : ∀ x, 0 < w x) (hL1 : 0 < L1) (hZL : ‖Z‖ ≤ L1)
    (hC : PairCols K1 Cs σ w Z) (v : Site l ⊕ Site l) {j : ℕ} (hj : 1 ≤ j) :
    ((Z ^ (2 * j)) v v).re / Aj K1 w (4 * L1) j v ≤ 1 / 8 := by
  have hA := bar_Aj_pos K1 hw (by positivity : 0 < 4 * L1) hj v
  rw [div_le_iff₀ hA]
  have h1 := bar_diag_pow_le hZ hj v
  have h2 := hC.1 v
  have hwv := hw (pairOf v)
  have hK : 0 ≤ ‖Z‖ ^ (2 * j - 2) := by positivity
  have h3 : ((Z ^ (2 * j)) v v).re ≤ L1 ^ (2 * j - 2) * (K1 * w (pairOf v)) :=
    h1.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hZL _) h2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  unfold Aj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjr : (j : ℝ) ^ (-(3 / 2 : ℝ)) ≥ 1 / (j : ℝ) ^ 2 := by
    rw [Real.rpow_neg (by positivity), ge_iff_le, one_div]; refine inv_anti₀ (by positivity) ?_
    rw [show ((j : ℝ) ^ 2) = (j : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num)
  have hjj : (j : ℝ) ^ 2 ≤ 4 * 16 ^ (j - 1) := by
    have key : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * 16 ^ m := by
      intro m; induction m with
      | zero => norm_num
      | succ m ih =>
        push_cast at ih ⊢
        rw [pow_succ (16 : ℝ)]
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h16 : ((m : ℝ) + 1 + 1) ^ 2 ≤ 16 * ((m : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
    have := key (j - 1); rwa [Nat.sub_add_cancel hj] at this
  have e : (4 * L1) ^ (2 * j - 2) = 16 ^ (j - 1) * L1 ^ (2 * j - 2) := by
    rw [mul_pow, show 2 * j - 2 = 2 * (j - 1) by omega, pow_mul]; norm_num
  rw [e]
  have hK1 : K1 ≤ max 1 K1 := le_max_right _ _
  have hm : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hL : 0 < L1 ^ (2 * j - 2) := by positivity
  have h16 : (0 : ℝ) < 16 ^ (j - 1) := by positivity
  have hjpos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
  have hk : K1 ≤ 32 * max 1 K1 * 16 ^ (j - 1) * (1 / (j : ℝ) ^ 2) / 8 := by
    rw [mul_one_div, div_div, le_div_iff₀ (by positivity)]
    have : max 1 K1 * (j : ℝ) ^ 2 ≤ max 1 K1 * (4 * 16 ^ (j - 1)) :=
      mul_le_mul_of_nonneg_left hjj hm.le
    have h0 : K1 * ((j : ℝ) ^ 2 * 8) ≤ max 1 K1 * ((j : ℝ) ^ 2 * 8) :=
      mul_le_mul_of_nonneg_right hK1 (by positivity)
    nlinarith
  have hk' : K1 ≤ 32 * max 1 K1 * 16 ^ (j - 1) * (j : ℝ) ^ (-(3 / 2 : ℝ)) / 8 := by
    refine hk.trans ?_; have := mul_le_mul_of_nonneg_left hjr.le (by positivity :
      (0 : ℝ) ≤ 32 * max 1 K1 * 16 ^ (j - 1))
    linarith
  calc ((Z ^ (2 * j)) v v).re ≤ L1 ^ (2 * j - 2) * (K1 * w (pairOf v)) := h3
    _ ≤ L1 ^ (2 * j - 2) * ((32 * max 1 K1 * 16 ^ (j - 1) * (j : ℝ) ^ (-(3 / 2 : ℝ)) / 8) *
        w (pairOf v)) := by gcongr
    _ = 1 / 8 * (32 * max 1 K1 * w (pairOf v) * (16 ^ (j - 1) * L1 ^ (2 * j - 2)) *
        (j : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
private theorem bar_trace_init {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {L1 : ℝ} (hL1 : 0 < L1)
    (hZL : ‖Z‖ ≤ L1) {p : ℕ} (hp : 1 ≤ p) (h8 : 8 * (Fintype.card (Site l ⊕ Site l) : ℝ) ≤ 16 ^ p) :
    (Z ^ (2 * p)).trace.re / (4 * L1) ^ (2 * p) ≤ 1 / 8 := by
  have hR : 0 < (4 * L1) ^ (2 * p) := by positivity
  rw [div_le_iff₀ hR]
  have h1 := (le_abs_self _).trans (bar_trace_le (Z ^ (2 * p)))
  have h2 : ‖Z ^ (2 * p)‖ ≤ L1 ^ (2 * p) :=
    (norm_pow_le' _ (by omega : 0 < 2 * p) |>.trans (pow_le_pow_left₀ (norm_nonneg _) hZL _)).trans_eq rfl
  have e : (4 * L1) ^ (2 * p) = 16 ^ p * L1 ^ (2 * p) := by rw [mul_pow, pow_mul]; norm_num
  rw [e]
  have hL : 0 < L1 ^ (2 * p) := by positivity
  have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Fintype.card (Site l ⊕ Site l)) : (0 : ℝ) ≤ _)
  nlinarith
end Spec

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
private theorem Barrier_Ctx.X_zero (ω : GridSpace (Site l) n Ωs) : C.X ω 0 = C.z₀ ω := rfl
private theorem Barrier_Ctx.X_step_le [∀ k, MeasurableSpace (Ωs k)] (hx : 0 ≤ C.x) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    C.X ω (i + 1) ∈ Metric.closedBall (C.X ω i) (Real.sqrt (C.v (C.k₀ + i)) * C.x) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact frozenSeq_step_le C.g C.γ C.guard hx C.k₀ C.z₀ ω i
/-- The derivative cap at a node of the path with radius `0`: at the start from the start cap,
later from the cap of the previous step. -/
private theorem Barrier_Ctx.cap_node [∀ k, MeasurableSpace (Ωs k)] (hx : 0 ≤ C.x) {ω : GridSpace
    (Site l) n Ωs} (hstart : ∀ a c, DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).re)
    (C.z₀ ω) 0 C.K ∧ DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).im) (C.z₀ ω) 0 C.K) (hcap : ∀ k,
    ∀ Z ∈ C.guard k, ∀ v v', DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z (Real.sqrt
    (C.v k) * C.x) C.K ∧ DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z (Real.sqrt
    (C.v k) * C.x) C.K) {i : ℕ} (hg : ∀ i' < i, C.X ω i' ∈ C.guard (C.k₀ + i')) : ∀ a c,
    DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).re) (C.X ω i) 0 C.K ∧ DerivCap (fun z =>
    (C.Zf (z, C.s (C.k₀ + i)) a c).im) (C.X ω i) 0 C.K := by
  intro a c
  cases i with
  | zero => simpa only [add_zero, X_zero] using hstart a c
  | succ i =>
    have h := hcap (C.k₀ + i) (C.X ω i) (hg i (Nat.lt_succ_self i)) a c
    have hb := C.X_step_le hx ω i
    rw [show C.k₀ + (i + 1) = C.k₀ + i + 1 by omega]
    exact ⟨bar_cap_zero h.1 hb, bar_cap_zero h.2 hb⟩
/-- The last step to the stop: `‖Z_{i+1} − Z_i‖ ≤ τ̄ + ε₁` from the caps, the time regularity
and the drift identity at node `i` alone. -/
private theorem Barrier_Ctx.last_step [∀ k, MeasurableSpace (Ωs k)]
    {Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {ω : GridSpace (Site l) n Ωs} {i : ℕ}
    (hg : C.X ω i ∈ C.guard (C.k₀ + i))
    (hdr : ∀ v v', gen C.γ (fun q => C.Zf q v v') (C.X ω i, C.s (C.k₀ + i)) = (C.Zf (C.X ω i,
      C.s (C.k₀ + i)) * Jf (C.X ω i, C.s (C.k₀ + i)) * C.Zf (C.X ω i, C.s (C.k₀ + i))) v v')
    (hJ : OpLe2 (Jf (C.X ω i, C.s (C.k₀ + i))) (1 / C.R (C.k₀ + i)))
    (hcap0 : ∀ a c, DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).re) (C.X ω i) 0 C.K ∧
      DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).im) (C.X ω i) 0 C.K)
    (hcap : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z (Real.sqrt (C.v k) * C.x) C.K ∧
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z (Real.sqrt (C.v k) * C.x) C.K)
    (htl : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      ‖C.Zf (Z, C.s (k + 1)) v v' - C.Zf (Z, C.s k) v v' - ((C.s (k + 1) - C.s k : ℝ) : ℂ) *
          deriv (fun s => C.Zf (Z, s) v v') (C.s k)‖ ≤ C.K * (C.s (k + 1) - C.s k) ^ 2 ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').re) Z| ≤ C.K * (C.s (k + 1) - C.s k) ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').im) Z| ≤ C.K * (C.s (k + 1) - C.s k))
    (hγ0 : 0 < C.γ) (hγ1 : C.γ ≤ 1) (hx : 1 ≤ C.x) (hNg : 0 < C.Ng) (hR : 0 < C.R (C.k₀ + i))
    (hZR : ‖C.Z ω i‖ ≤ C.R (C.k₀ + i)) :
    ‖C.Z ω (i + 1) - C.Z ω i‖ ≤ C.tau (C.k₀ + i) + C.e1 (C.k₀ + i) := by
  set k := C.k₀ + i with hk
  set b := C.X ω i with hb
  have hs0 : 0 ≤ C.s k := bar_gridTime_nonneg C.g k
  have hΔ0 : 0 ≤ C.Δ k := sub_nonneg.2 (bar_gridTime_mono C.g (Nat.le_succ k))
  have hv0 : 0 ≤ C.v k := bar_stepVarN_nonneg C.g hγ0.le k
  have hvΔ : C.v k ≤ C.Δ k := bar_stepVarN_le C.g hγ0.le hγ1 k
  have hvβ : |C.v k - C.β k * C.Δ k| ≤ C.Δ k ^ 2 := bar_stepVarN_sub C.g hγ0.le hγ1 k
  have hβ0 : 0 ≤ C.β k := (bar_remVar_pos hγ0 _).le
  have hβ01 : C.β k ≤ 1 := bar_remVar_le_one hγ0.le hγ1 hs0
  have hK : 0 ≤ C.K := Real.rpow_nonneg hNg.le _
  have hx0 : 0 ≤ C.x := by linarith
  have hr0 : 0 ≤ Real.sqrt (C.v k) * C.x := mul_nonneg (Real.sqrt_nonneg _) hx0
  have hcap1 := hcap k b hg
  have hJn : ‖Jf (b, C.s k)‖ ≤ 1 / C.R k := (bar_opLe2_iff _ (by positivity)).1 hJ
  have hdrift : ∀ a c, deriv (fun s => C.Zf (b, s) a c) (C.s k) + ((C.β k / 2 : ℝ) : ℂ) *
      ∑ y, iteratedFDeriv ℝ 2 (fun z => barrier_Fld C.Zf (C.s k) z a c) b (fun _ => Pi.single y 1) =
        (barrier_Fld C.Zf (C.s k) b * Jf (b, C.s k) * barrier_Fld C.Zf (C.s k) b) a c := fun a c => hdr a c
  have htime : ∀ a c, ‖barrier_Fld C.Zf (C.s (k + 1)) b a c - barrier_Fld C.Zf (C.s k) b a c -
      ((C.Δ k : ℝ) : ℂ) * deriv (fun s => C.Zf (b, s) a c) (C.s k)‖ ≤ C.K * C.Δ k ^ 2 :=
    fun a c => (htl k b hg a c).1
  obtain ⟨-, hT⟩ := bar_first_order (Φ₀ := barrier_Fld C.Zf (C.s k)) (Φ₁ := barrier_Fld C.Zf (C.s (k + 1)))
    hK hΔ0 hv0 hvΔ hvβ hβ0 hβ01 hr0 rfl hcap0 hcap1 htime (fun a c => (htl k b hg a c).2.1)
    (fun a c => (htl k b hg a c).2.2) hdrift
  have hYR : ‖barrier_Fld C.Zf (C.s k) b‖ ≤ C.R k := hZR
  have hYJY : ‖barrier_Fld C.Zf (C.s k) b * Jf (b, C.s k) * barrier_Fld C.Zf (C.s k) b‖ ≤ C.R k := by
    calc _ ≤ ‖barrier_Fld C.Zf (C.s k) b‖ * ‖Jf (b, C.s k)‖ * ‖barrier_Fld C.Zf (C.s k) b‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ C.R k * (1 / C.R k) * C.R k := by gcongr
      _ = C.R k := by field_simp
  have hτb : ‖barrier_Fld C.Zf (C.s (k + 1)) b - barrier_Fld C.Zf (C.s k) b‖ ≤ C.tau k := by
    refine hT.trans ?_; simp only [tau, barrier_Tau, dn, dd]; gcongr
  have hbb := C.X_step_le hx0 ω i
  have hbn : ‖C.X ω (i + 1) - b‖ ≤ Real.sqrt (C.v k) * C.x := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hbb; exact hbb
  have hε : ‖barrier_Fld C.Zf (C.s (k + 1)) (C.X ω (i + 1)) - barrier_Fld C.Zf (C.s (k + 1)) b‖ ≤
      C.e1 k := by
    have h : ‖barrier_Fld C.Zf (C.s (k + 1)) (C.X ω (i + 1)) - barrier_Fld C.Zf (C.s (k + 1)) b‖ ≤
        Fintype.card (Site l ⊕ Site l) * (2 * (C.K * (Real.sqrt (C.v k) * C.x))) :=
      bar_norm_le_entry _ (by positivity) fun a c => by
        rw [Matrix.sub_apply]; refine (bar_mvt_cplx (hcap1 a c).1 (hcap1 a c).2 hbb).trans ?_
        gcongr
    exact h
  have e : C.Z ω (i + 1) - C.Z ω i = (barrier_Fld C.Zf (C.s (k + 1)) (C.X ω (i + 1)) -
      barrier_Fld C.Zf (C.s (k + 1)) b) + (barrier_Fld C.Zf (C.s (k + 1)) b - barrier_Fld C.Zf (C.s k) b) := by
    simp only [Z, barrier_Fld, hk]
    rw [show C.k₀ + (i + 1) = C.k₀ + i + 1 by omega]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith
end

/-- The tests of the barriers (8.14): `some (v, j)` is `m_j(v)`, `none` is `Tr Z^{2p}`. -/
abbrev Barrier_Test (l : ℕ) := Option ((Site l ⊕ Site l) × ℕ)

section
variable {l : ℕ}
/-- The weights of the test functional. -/
def Barrier_Test.c : Barrier_Test l → Site l ⊕ Site l → ℝ
  | none => fun _ => 1
  | some vj => Pi.single vj.1 1
/-- The power of the test. -/
def Barrier_Test.q (p : ℕ) : Barrier_Test l → ℕ
  | none => 2 * p
  | some vj => 2 * vj.2
/-- The growth multiplier of the normalizer (in units of `H₀`). -/
def Barrier_Test.rate (p : ℕ) : Barrier_Test l → ℕ
  | none => 2 * p
  | some vj => 2 * vj.2 - 2
/-- The normalizer at radius `R`. -/
def Barrier_Test.A (K1 : ℝ) (w : Site l → ℝ) (p : ℕ) (R : ℝ) : Barrier_Test l → ℝ
  | none => R ^ (2 * p)
  | some vj => Aj K1 w R vj.2 vj.1
end

/-- The tests `m_j(v)`, `2 ≤ j ≤ p`, and `Tr Z^{2p}`. -/
def barrier_Tests (l p : ℕ) [NeZero l] : Finset (Barrier_Test l) :=
  Finset.insertNone (Finset.univ ×ˢ Finset.Icc 2 p)

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
/-- The normalizer of a test at node `k`. -/
def Barrier_Ctx.tA (T : Barrier_Test l) (k : ℕ) : ℝ := T.A C.K1 C.w C.p (C.R k)
/-- The noise constant `V_n = (C_N + C_T)σ²p` of the tests. -/
def Barrier_Ctx.Vn : ℝ := (barrier_CN C.Cq C.K1 C.Cs C.L1 + barrier_CTN C.Cq C.K1 C.Cs C.L1) * C.σ ^ 2 * C.p
/-- The variance budget of the linear chaos of a test at step `k`. -/
def Barrier_Ctx.cL (T : Barrier_Test l) (k : ℕ) : ℝ :=
  4 * C.Δ k * C.Vn ^ 2 + 2 * ((∑ u, |T.c u|) * ((T.q C.p : ℕ) * C.R k ^ (T.q C.p - 1)) /
    C.tA T k) ^ 2 * (C.dd * (C.v k * C.ee k ^ 2))
/-- The drift error of a test at step `k`. -/
def Barrier_Ctx.eD (T : Barrier_Test l) (k : ℕ) : ℝ :=
  max ((∑ u, |T.c u|) * barrier_ErrD (T.q C.p) (C.R k) (C.tau k) (C.Λb k) C.K (C.v k) C.x C.dd C.dn
    (C.Δ k) (C.κ k) C.ν (C.ee k) / C.tA T k) 0
/-- The bound of the frozen remainder of a test at step `k`. -/
def Barrier_Ctx.Bq (T : Barrier_Test l) (k : ℕ) : ℝ := (∑ u, |T.c u|) *
  (barrier_Cpt * barrier_PP (T.q C.p) (C.R k) (C.tau k) (C.Λb k) C.K (C.v k) C.x C.dn) / C.tA T k
/-- The cut-off linear chaos of a test. -/
def Barrier_Ctx.SL (T : Barrier_Test l) (k : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  barrier_SL C.g C.γ C.x C.k₀ (fun i ω' => barrier_Cut (C.v (C.k₀ + i)) (C.cL T (C.k₀ + i))
    (C.coef T.c (T.q C.p) (C.tA T) (C.k₀ + i) (C.X ω' i))) k ω
/-- The centred frozen remainders of a test. -/
def Barrier_Ctx.SQ (T : Barrier_Test l) (j : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  barrier_SQ C.k₀ (fun i ω' => C.X ω' i) (fun i => C.F T.c (T.q C.p) (C.tA T) (C.k₀ + i)) j ω
/-- The bad event: one of the martingales of one of the tests reaches `1/32` before `n`. -/
def Barrier_Ctx.bad : Set (GridSpace (Site l) n Ωs) :=
  {ω | ∃ T ∈ barrier_Tests l C.p, (∃ k ≤ n - C.k₀, 1 / 32 ≤ |C.SL T k ω|) ∨
    (∃ j ≤ n - C.k₀, 1 / 32 ≤ |C.SQ T j ω|)}
/-- The deterministic hypotheses of the barrier argument. -/
structure Barrier_Ctx.Hyp (C : Barrier_Ctx l n Ωs) : Prop where
  hK1 : 0 < C.K1
  hCq : 0 < C.Cq
  hL1 : 0 < C.L1
  hσ : 0 < C.σ
  hH : C.H0 = barrier_H0 C.K1 C.Cq
  hp : 1 ≤ C.p
  hptr : (1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ C.p
  h8 : 8 * (Fintype.card (Site l ⊕ Site l) : ℝ) ≤ 16 ^ C.p
  hcap : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
    DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z (Real.sqrt (C.v k) * C.x) C.K ∧
    DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z (Real.sqrt (C.v k) * C.x) C.K
  htl : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
    ‖C.Zf (Z, C.s (k + 1)) v v' - C.Zf (Z, C.s k) v v' - ((C.s (k + 1) - C.s k : ℝ) : ℂ) *
        deriv (fun s => C.Zf (Z, s) v v') (C.s k)‖ ≤ C.K * (C.s (k + 1) - C.s k) ^ 2 ∧
    |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z -
        laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').re) Z| ≤ C.K * (C.s (k + 1) - C.s k) ∧
    |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z -
        laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').im) Z| ≤ C.K * (C.s (k + 1) - C.s k)
  hγ0 : 0 < C.γ
  hγ1 : C.γ ≤ 1
  hΔ1 : ∀ k, C.Δ k ≤ 1
  hx : 1 ≤ C.x
  hNg : 0 < C.Ng
  hw : ∀ y, 0 < C.w y ∧ C.Ng⁻¹ ≤ C.w y
  hsmall : ∀ k, C.k₀ ≤ k → k < n → 2 * (2 * (C.p : ℝ)) * (C.tau k + C.Λb k + C.dn * C.K *
    (C.v k * C.x ^ 2 + (Real.sqrt (C.v k) * C.x) ^ 3)) ≤ C.R k
  hlast : ∀ k, C.k₀ ≤ k → k < n → 4 * (C.p : ℝ) * (C.tau k + C.e1 k) ≤ C.R k
  heD : ∀ T ∈ barrier_Tests l C.p, ∑ i ∈ Finset.range (n - C.k₀), C.eD T (C.k₀ + i) ≤ 1 / 16

section
variable {C}
private theorem Barrier_Ctx.Hyp.K_nonneg (H : C.Hyp) : 0 ≤ C.K := Real.rpow_nonneg H.hNg.le _
omit [NeZero l] in
private theorem Barrier_Ctx.Hyp.Δ_nonneg (k : ℕ) : 0 ≤ C.Δ k := sub_nonneg.2 (bar_gridTime_mono C.g (Nat.le_succ k))
private theorem Barrier_Ctx.Hyp.v_nonneg (H : C.Hyp) (k : ℕ) : 0 ≤ C.v k := bar_stepVarN_nonneg C.g H.hγ0.le k
private theorem Barrier_Ctx.Hyp.R_pos (H : C.Hyp) (k : ℕ) : 0 < C.R k := C.R_pos H.hL1 k
private theorem Barrier_Ctx.Hyp.H0_nonneg (H : C.Hyp) : 0 ≤ C.H0 := by rw [H.hH]; exact (barrier_H0_pos H.hCq).le
private theorem Barrier_Ctx.Hyp.tau_nonneg (H : C.Hyp) (k : ℕ) : 0 ≤ C.tau k := by
  have := H.K_nonneg; have := Δ_nonneg (C := C) k; have := (H.R_pos k).le
  unfold tau barrier_Tau dn dd; positivity
private theorem Barrier_Ctx.Hyp.e1_nonneg (H : C.Hyp) (k : ℕ) : 0 ≤ C.e1 k := by
  have := H.K_nonneg; have : 0 ≤ C.x := (by linarith [H.hx]); unfold e1 barrier_E1 dn; positivity
private theorem Barrier_Ctx.Hyp.Λb_nonneg (H : C.Hyp) (k : ℕ) : 0 ≤ C.Λb k := by
  have := H.K_nonneg; have : 0 ≤ C.x := by linarith [H.hx]
  have h1 := H.tau_nonneg k; have h2 := H.e1_nonneg k; have h3 := (H.R_pos k).le
  unfold Λb lb barrier_Lam
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg
    (inv_nonneg.2 (Real.sqrt_nonneg _)) (sq_nonneg _)) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) h2))) (mul_nonneg (Real.sqrt_nonneg _) (by assumption))
private theorem Barrier_Ctx.Hyp.bracket_nonneg (H : C.Hyp) (k : ℕ) : 0 ≤ C.tau k + C.Λb k + C.dn * C.K *
    (C.v k * C.x ^ 2 + (Real.sqrt (C.v k) * C.x) ^ 3) := by
  have := H.K_nonneg; have : 0 ≤ C.x := by linarith [H.hx]
  have := H.tau_nonneg k; have := H.Λb_nonneg k; have := H.v_nonneg k
  unfold dn; positivity
end

omit [NeZero l] in private theorem Barrier_Ctx.R_start : C.R C.k₀ = 4 * C.L1 := by simp [R]
private theorem Barrier_Ctx.tA_pos (H : C.Hyp) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) (k : ℕ) : 0 < C.tA T k := by
  cases T with
  | none => exact pow_pos (H.R_pos k) _
  | some vj =>
    obtain ⟨-, hj⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hT)
    exact bar_Aj_pos _ (fun y => (H.hw y).1) (H.R_pos k) (by linarith [(Finset.mem_Icc.1 hj).1]) _
omit [NeZero l] in private theorem Barrier_Ctx.tA_succ (T : Barrier_Test l) (k : ℕ) :
    C.tA T (k + 1) = C.tA T k * Real.exp (((T.rate C.p : ℕ) : ℝ) * C.H0 * C.Δ k) := by
  cases T with
  | none => exact C.Rpow_succ C.p k
  | some vj => exact C.Aj_succ C.K1 C.w vj.2 vj.1 k
private theorem Barrier_Ctx.q_le {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) : (T.q C.p : ℝ) ≤ 2 * C.p := by
  cases T with
  | none => simp [Barrier_Test.q]
  | some vj =>
    obtain ⟨-, hj⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hT)
    have := (Finset.mem_Icc.1 hj).2
    simp only [Barrier_Test.q]; push_cast
    have : (vj.2 : ℝ) ≤ C.p := by exact_mod_cast this
    linarith
private theorem Barrier_Ctx.test_td (H : C.Hyp) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) (k : ℕ)
    (Y J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (B' : Site l → Matrix (Site l ⊕ Site l)
    (Site l ⊕ Site l) ℂ) (hY : Y.IsHermitian) (hb : Barrier_Le C.K1 C.w (C.R k) C.p Y) (hJ :
    OpLe2 J (1 / C.R k)) (hB : PairNoise C.w C.Cq B') (κ₂ : ℝ) (hκ0 : 0 ≤ κ₂) (hκ : κ₂ ≤ 2 *
    C.Δ k) : C.Δ k * barrier_L T.c (∑ a ∈ Finset.Icc 1 (T.q C.p), Y ^ a * J * Y ^ (T.q C.p + 1 -
    a)) + κ₂ * barrier_L T.c (∑ a ∈ Finset.Icc 1 (T.q C.p), ∑ d ∈ Finset.Icc 1 (T.q C.p - a),
    Y ^ a * (∑ y, B' y * Y ^ (T.q C.p + 2 - a - d) * B' y) * Y ^ d) ≤ ((T.rate C.p : ℕ) : ℝ) *
    C.H0 / 8 * C.Δ k * C.tA T k := by
  have hw : ∀ y, 0 < C.w y := fun y => (H.hw y).1
  rw [H.hH]
  cases T with
  | none =>
    exact bar_trace_td H.hCq hY (H.R_pos k) hw H.hptr hJ hB hb (Hyp.Δ_nonneg (C := C) k) hκ0 hκ
  | some vj =>
    obtain ⟨-, hj⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hT)
    exact bar_diag_td H.hCq hY (H.R_pos k) hw H.hp hJ hB hb vj.1 hj (Hyp.Δ_nonneg (C := C) k) hκ0 hκ
private theorem Barrier_Ctx.test_tn (H : C.Hyp) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) {k : ℕ}
    (hk : C.k₀ ≤ k) (Y : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (B' : Site l → Matrix
    (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (hY : Y.IsHermitian) (hb : Barrier_Le C.K1 C.w
    (C.R k) C.p Y) (hB : PairNoise C.w C.Cq B') (hC : PairCols C.K1 C.Cs C.σ C.w Y) : ∑ y,
    barrier_L T.c (∑ a ∈ Finset.Icc 1 (T.q C.p), Y ^ a * B' y * Y ^ (T.q C.p + 1 - a)) ^ 2 ≤
    (C.Vn * C.tA T k) ^ 2 := by
  have hw : ∀ y, 0 < C.w y := fun y => (H.hw y).1
  have hR := C.R_ge H.hL1 H.H0_nonneg hk
  cases T with
  | none => exact bar_trace_tn H.hCq H.hL1 hY hR H.hσ hw H.hptr hB hC hb
  | some vj =>
    obtain ⟨-, hj⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hT)
    exact bar_diag_tn H.hCq H.hL1 hY hR H.hσ hw H.hp hB hC hb vj.1 hj
private theorem Barrier_Ctx.test_init (H : C.Hyp) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p)
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hZ : Z.IsHermitian) (hZL : ‖Z‖ ≤ C.L1)
    (hC : PairCols C.K1 C.Cs C.σ C.w Z) : barrier_L T.c (Z ^ T.q C.p) / C.tA T C.k₀ ≤ 1 / 8 := by
  unfold tA
  rw [C.R_start]
  cases T with
  | none =>
    simp only [Barrier_Test.c, Barrier_Test.q, Barrier_Test.A, barrier_L_one]
    exact bar_trace_init H.hL1 hZL H.hp H.h8
  | some vj =>
    obtain ⟨-, hj⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hT)
    simp only [Barrier_Test.c, Barrier_Test.q, Barrier_Test.A, barrier_L_single]
    exact bar_diag_init hZ (fun y => (H.hw y).1) H.hL1 hZL hC vj.1
      (by linarith [(Finset.mem_Icc.1 hj).1])
end

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
variable {C}
/-- The ratio of each test stays at most `7/16` up to a gated node `m`, off the bad event. -/
private theorem Barrier_Ctx.ratio_test [∀ k, MeasurableSpace (Ωs k)] (H : C.Hyp) {Bf : (Site l → ℝ) × ℝ →
    Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {Jf : (Site l → ℝ) × ℝ → Matrix
    (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {ω : GridSpace (Site l) n Ωs} {m : ℕ} {T :
    Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) (hstart : ∀ a c, DerivCap (fun z => (C.Zf (z,
    C.s C.k₀) a c).re) (C.z₀ ω) 0 C.K ∧ DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).im)
    (C.z₀ ω) 0 C.K) (hN : ∀ i ≤ m, C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω i) (hB : ∀ i < m,
    Barrier_Le C.K1 C.w (C.R (C.k₀ + i)) C.p (C.Z ω i)) (hn : C.k₀ + m ≤ n) (hZ0 : ‖C.Z ω 0‖ ≤
    C.L1) (hgood : ω ∉ C.bad) : barrier_L T.c (C.Z ω m ^ T.q C.p) / C.tA T (C.k₀ + m) ≤ 7 / 16 := by
  have hx0 : 0 ≤ C.x := by linarith [H.hx]
  have hc0 : ∀ i < m, ∀ a c, DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).re) (C.X ω i) 0 C.K ∧
      DerivCap (fun z => (C.Zf (z, C.s (C.k₀ + i)) a c).im) (C.X ω i) 0 C.K := fun i hi =>
    C.cap_node hx0 hstart H.hcap fun i' hi' => (hN i' (by omega)).2.1
  have hgood' : ∀ k ≤ n - C.k₀, |C.SL T k ω| < 1 / 32 ∧ |C.SQ T k ω| < 1 / 32 := by
    intro k hk; by_contra h; rw [not_and_or, not_lt, not_lt] at h
    exact hgood ⟨T, hT, h.elim (fun h => Or.inl ⟨k, hk, h⟩) fun h => Or.inr ⟨k, hk, h⟩⟩
  have hX0 : barrier_L T.c (C.Z ω 0 ^ T.q C.p) / C.tA T (C.k₀ + 0) ≤ 1 / 8 := by
    rw [add_zero]
    exact C.test_init H hT (hN 0 (Nat.zero_le _)).2.2.1 hZ0 (hN 0 (Nat.zero_le _)).2.2.2.2.2.2.1
  have hq := C.q_le hT
  have hR := H.R_pos
  have key := C.ratio (Bf := Bf) (Jf := Jf) H.hp ω m T.c (T.q C.p) (C.tA T)
    (((T.rate C.p : ℕ) : ℝ) * C.H0) C.Vn (1 / 32) (C.cL T) (C.eD T) (C.tA_pos H hT)
    (fun k => by rw [C.tA_succ T k])
    (mul_nonneg (Nat.cast_nonneg _) H.H0_nonneg)
    (fun i Y J B' hY hb hJ hB' κ₂ hκ0 hκ => C.test_td H hT (C.k₀ + i) Y J B' hY hb hJ hB' κ₂ hκ0 hκ)
    (fun i Y B' hY hb hB' hC => C.test_tn H hT (Nat.le_add_right _ _) Y B' hY hb hB' hC)
    (fun k _ _ => le_rfl) (fun k _ _ => le_max_left _ _) (fun k => le_max_right _ _)
    H.hcap H.htl H.hγ0 H.hγ1 H.hΔ1 H.hx H.hNg H.hw H.hCq.le hR
    (fun k hk hk' => by
      have h1 := H.hsmall k hk hk'; have h2 := H.bracket_nonneg k
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)) h2
      linarith)
    hN hB hc0 hn
    (fun k hk => (hgood' k (by omega)).1.le) (fun j hj => (hgood' j (by omega)).2.le)
  have hsum : ∑ i ∈ Finset.range m, C.eD T (C.k₀ + i) ≤ 1 / 16 := by
    refine le_trans ?_ (H.heD T hT)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => le_max_right _ _
  have hmax : max (barrier_L T.c (C.Z ω 0 ^ T.q C.p) / C.tA T (C.k₀ + 0)) 0 ≤ 1 / 8 :=
    max_le hX0 (by norm_num)
  linarith
/-- Off the bad event, the barriers (8.14) hold at every node before the stop. -/
private theorem Barrier_Ctx.barriers_path [∀ k, MeasurableSpace (Ωs k)] (H : C.Hyp) {Bf : (Site l →
    ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {Jf : (Site l → ℝ) × ℝ →
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {ω : GridSpace (Site l) n Ωs} {τ : ℕ} (hτn :
    C.k₀ + τ ≤ n) (hstart : ∀ a c, DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).re)
    (C.z₀ ω) 0 C.K ∧ DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).im) (C.z₀ ω) 0 C.K) (hZ0 :
    ‖C.Z ω 0‖ ≤ C.L1) (hgood : ω ∉ C.bad) (hgate : ∀ j < τ, (∀ j' < j, Barriers C.K1 C.w (C.R
    (C.k₀ + j')) C.p (C.Z ω j')) → C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω j) : ∀ m < τ,
    Barriers C.K1 C.w (C.R (C.k₀ + m)) C.p (C.Z ω m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hBar : ∀ j' < m, Barriers C.K1 C.w (C.R (C.k₀ + j')) C.p (C.Z ω j') :=
    fun j' hj' => ih j' hj' (by omega)
  have hN : ∀ i ≤ m, C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω i :=
    fun i hi => hgate i (by omega) fun j' hj' => hBar j' (by omega)
  have hB : ∀ i < m, Barrier_Le C.K1 C.w (C.R (C.k₀ + i)) C.p (C.Z ω i) :=
    fun i hi => barrier_Le_of_barriers (hBar i hi)
  have hrat : ∀ T ∈ barrier_Tests l C.p, barrier_L T.c (C.Z ω m ^ T.q C.p) / C.tA T (C.k₀ + m) ≤
      7 / 16 := fun T hT => ratio_test H hT hstart hN hB (by omega) hZ0 hgood
  have hRm := H.R_pos (C.k₀ + m)
  refine ⟨fun v j hj => ?_, ?_⟩
  · obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.1 hj; by_cases h1 : j = 1
    · subst h1; have hC := ((hN m le_rfl).2.2.2.2.2.2.1).1 v
      have e := bar_re_sq (Z := C.Z ω m) (hN m le_rfl).2.2.1 1 v; rw [e, pow_one]
      refine lt_of_le_of_lt hC ?_; have hw := (H.hw (pairOf v)).1
      have hK : C.K1 < 32 * max 1 C.K1 := by have := le_max_right 1 C.K1; have := H.hK1; linarith
      simp only [Aj, Nat.cast_one, Real.one_rpow, mul_one, show 2 * 1 - 2 = 0 by rfl, pow_zero]
      exact mul_lt_mul_of_pos_right hK hw
    · have hT : (some (v, j) : Barrier_Test l) ∈ barrier_Tests l C.p :=
        Finset.some_mem_insertNone.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_Icc.2 ⟨by omega, hjp⟩⟩)
      have h := hrat _ hT; have hA := C.tA_pos H hT (C.k₀ + m)
      simp only [Barrier_Test.c, Barrier_Test.q, tA, Barrier_Test.A, barrier_L_single] at h hA
      rw [div_le_iff₀ hA] at h; linarith
  · have hT : (none : Barrier_Test l) ∈ barrier_Tests l C.p := Finset.none_mem_insertNone
    have h := hrat _ hT; have hA := C.tA_pos H hT (C.k₀ + m)
    simp only [Barrier_Test.c, Barrier_Test.q, tA, Barrier_Test.A, barrier_L_one] at h hA
    rw [div_le_iff₀ hA] at h; linarith
/-- Off the bad event, `‖Z(t)‖ ≤ R_*(t)` at every node up to the stop (inclusive). -/
private theorem Barrier_Ctx.good_path [∀ k, MeasurableSpace (Ωs k)] (H : C.Hyp) {Bf : (Site l → ℝ) × ℝ →
    Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {Jf : (Site l → ℝ) × ℝ → Matrix
    (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {ω : GridSpace (Site l) n Ωs} {τ : ℕ} (hτn : C.k₀ +
    τ ≤ n) (hstart : ∀ a c, DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).re) (C.z₀ ω) 0 C.K ∧
    DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).im) (C.z₀ ω) 0 C.K) (hZ0 : OpLe2
    (C.Z ω 0) C.L1) (hgood : ω ∉ C.bad) (hgate : ∀ j < τ, (∀ j' < j, Barriers C.K1 C.w (C.R
    (C.k₀ + j')) C.p (C.Z ω j')) → C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω j) : ∀ t ≤ τ, OpLe2
    (C.Z ω t) (C.R (C.k₀ + t)) := by
  have hZ0' : ‖C.Z ω 0‖ ≤ C.L1 := (bar_opLe2_iff _ H.hL1.le).1 hZ0
  have hBar := barriers_path H hτn hstart hZ0' hgood hgate
  have hN : ∀ i < τ, C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω i :=
    fun i hi => hgate i hi fun j' hj' => hBar j' (by omega)
  have hnorm : ∀ t < τ, ‖C.Z ω t‖ ≤ C.R (C.k₀ + t) := fun t ht =>
    bar_norm_le_of_barLe H.hp (H.R_pos _).le (hN t ht).2.2.1 (barrier_Le_of_barriers (hBar t ht))
  intro t ht
  rw [bar_opLe2_iff _ (H.R_pos _).le]
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact hnorm t ht
  · cases t with
    | zero =>
      rw [add_zero, C.R_start]
      linarith [H.hL1]
    | succ m =>
      have hm : m < m + 1 := Nat.lt_succ_self m
      have hT : (none : Barrier_Test l) ∈ barrier_Tests l C.p := Finset.none_mem_insertNone
      have hNm : ∀ i ≤ m, C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω i := fun i hi => hN i (by omega)
      have h := ratio_test H hT hstart hNm (fun i hi => barrier_Le_of_barriers (hBar i (by omega)))
        (by omega) hZ0' hgood
      have hA := C.tA_pos H hT (C.k₀ + m)
      simp only [Barrier_Test.c, Barrier_Test.q, tA, Barrier_Test.A, barrier_L_one] at h hA
      rw [div_le_iff₀ hA] at h
      have hRm := H.R_pos (C.k₀ + m)
      have h1 := bar_norm_of_trace_half (Z := C.Z ω m) (hN m hm).2.2.1 hRm H.hp (by linarith)
      have hx0 : 0 ≤ C.x := by linarith [H.hx]
      have h2 := C.last_step (Jf := Jf) (hN m hm).2.1 (hN m hm).2.2.2.2.1 (hN m hm).2.2.2.2.2.2.2
        (C.cap_node hx0 hstart H.hcap fun i' hi' => (hN i' (by omega)).2.1) H.hcap H.htl H.hγ0
        H.hγ1 H.hx H.hNg hRm (hnorm m hm)
      have h3 := H.hlast (C.k₀ + m) (Nat.le_add_right _ _) (by omega)
      have hp0 : (0 : ℝ) < C.p := by exact_mod_cast H.hp
      have h4 : C.tau (C.k₀ + m) + C.e1 (C.k₀ + m) ≤ C.R (C.k₀ + m) / (4 * C.p) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h5 : C.R (C.k₀ + m) ≤ C.R (C.k₀ + (m + 1)) := by
        show C.R (C.k₀ + m) ≤ C.R (C.k₀ + m + 1); rw [C.R_succ]
        have := Real.one_le_exp (mul_nonneg H.H0_nonneg (Hyp.Δ_nonneg (C := C) (C.k₀ + m)))
        nlinarith
      have e : C.Z ω (m + 1) = C.Z ω m + (C.Z ω (m + 1) - C.Z ω m) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have e2 : C.R (C.k₀ + m) * (1 - 1 / (4 * C.p)) + C.R (C.k₀ + m) / (4 * C.p) =
          C.R (C.k₀ + m) := by field_simp; ring
      linarith
end

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
omit [NeZero l] in private theorem Barrier_Ctx.Δ_eq_zero {k : ℕ} (hk : n ≤ k) : C.Δ k = 0 := by
  have h1 : min (k + 1) n = n := Nat.min_eq_right (by omega)
  have h2 : min k n = n := Nat.min_eq_right hk; simp only [Δ, s, gridTime, h1, h2, sub_self]
omit [NeZero l] in private theorem Barrier_Ctx.v_eq_zero {k : ℕ} (hk : n ≤ k) : C.v k = 0 := by
  unfold v GridNodes.stepVarN; rw [dif_neg (by omega)]
omit [NeZero l] in private theorem Barrier_Ctx.Δ_pos {k : ℕ} (hk : k < n) : 0 < C.Δ k := by
  unfold Δ s
  rw [bar_gridTime_of_le C.g hk.le, bar_gridTime_of_le C.g (by omega : k + 1 ≤ n), sub_pos]
  exact C.g.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
variable {C}
private theorem Barrier_Ctx.Hyp.hsmall_all (H : C.Hyp) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) {k : ℕ}
    (hk : C.k₀ ≤ k) : 2 * (T.q C.p : ℝ) * (C.tau k + C.Λb k + C.dn * C.K *
      (C.v k * C.x ^ 2 + (Real.sqrt (C.v k) * C.x) ^ 3)) ≤ C.R k := by
  have h2 := H.bracket_nonneg k
  have hq := C.q_le hT
  rcases lt_or_ge k n with hkn | hkn
  · have h1 := H.hsmall k hk hkn
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)) h2
    linarith
  · have e : C.tau k + C.Λb k + C.dn * C.K * (C.v k * C.x ^ 2 + (Real.sqrt (C.v k) * C.x) ^ 3) =
        0 := by
      simp only [tau, barrier_Tau, Λb, C.Δ_eq_zero hkn, C.v_eq_zero hkn, Real.sqrt_zero]
      ring
    rw [e, mul_zero]; exact (H.R_pos k).le
private theorem Barrier_Ctx.Hyp.Vn_pos (H : C.Hyp) : 0 < C.Vn := by
  unfold Vn; have := barrier_CN_pos (K1 := C.K1) (Cs := C.Cs) H.hCq H.hL1
  have := barrier_CTN_pos (K1 := C.K1) (Cs := C.Cs) H.hCq H.hL1; have := H.hσ
  have : (0 : ℝ) < C.p := (by exact_mod_cast H.hp); positivity
private theorem Barrier_Ctx.Hyp.cL_nonneg (H : C.Hyp) (T : Barrier_Test l) (k : ℕ) : 0 ≤ C.cL T k := by
  unfold cL; have := Hyp.Δ_nonneg (C := C) k; have := H.v_nonneg k; unfold dd; positivity
/-- The bad event has probability at most `#tests · (2e^{−r²/(2V_L)} + 2e^{−r²/(2V_Q)})` times
`P(A)`, `r = 1/32`. -/
private theorem Barrier_Ctx.bad_prob [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (H : C.Hyp) (hguard : ∀ k, MeasurableSet (C.guard k))
    (hz₀ : Measurable[gridPast C.k₀] C.z₀) {A : Set (GridSpace (Site l) n Ωs)} (hA :
    MeasurableSet[gridPast C.k₀] A) {VL VQ : ℝ} (hL : ∀ T ∈ barrier_Tests l C.p,
    ∑ i ∈ Finset.range (n - C.k₀), C.cL T (C.k₀ + i) ≤ VL) (hQ : ∀ T ∈ barrier_Tests l C.p,
    ∑ i ∈ Finset.range (n - C.k₀), (2 * C.Bq T (C.k₀ + i)) ^ 2 ≤ VQ) : (gridMeasure P).real
    (A ∩ C.bad) ≤ (barrier_Tests l C.p).card * (2 * Real.exp (-(1 / 32) ^ 2 / (2 * VL)) +
    2 * Real.exp (-(1 / 32) ^ 2 / (2 * VQ))) * (gridMeasure P).real A := by
  set K := n - C.k₀ with hK
  set r : ℝ := 1 / 32 with hr
  have hr0 : 0 < r := by norm_num
  have hX : ∀ i, Measurable[gridPast (C.k₀ + i)] fun ω => C.X ω i := fun i =>
    (frozenSeq_adapted C.g C.γ C.guard hguard C.x C.k₀ C.z₀ hz₀ i).1
  have hPA : 0 ≤ (gridMeasure P).real A := measureReal_nonneg
  have hexp : ∀ {S V : ℝ}, 0 < S → S ≤ V →
      Real.exp (-r ^ 2 / (2 * S)) ≤ Real.exp (-r ^ 2 / (2 * V)) := by
    intro S V hS hSV
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hLT : ∀ T ∈ barrier_Tests l C.p, (gridMeasure P).real (A ∩ {ω | ∃ k ≤ K, r ≤ |C.SL T k ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * VL)) * (gridMeasure P).real A := by
    intro T hT
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · have e : A ∩ {ω | ∃ k ≤ K, r ≤ |C.SL T k ω|} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, k, hk, h⟩; have : k = 0 := (by omega); subst this; simp [SL, barrier_SL] at h
        linarith
      rw [e, measureReal_empty]; positivity
    · have hσ : 0 < ∑ i ∈ Finset.range K, C.cL T (C.k₀ + i) := by
        have h0 : 0 < C.cL T (C.k₀ + 0) := by
          have := C.Δ_pos (k := C.k₀ + 0) (by omega); have := H.Vn_pos
          have h2 : 0 ≤ 2 * ((∑ u, |T.c u|) * ((T.q C.p : ℕ) * C.R (C.k₀ + 0) ^ (T.q C.p - 1)) /
              C.tA T (C.k₀ + 0)) ^ 2 * (C.dd * (C.v (C.k₀ + 0) * C.ee (C.k₀ + 0) ^ 2)) := by
            have := H.v_nonneg (C.k₀ + 0); unfold dd; positivity
          unfold cL; positivity
        exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i => C.cL T (C.k₀ + i))
          (fun i _ => H.cL_nonneg T _) (Finset.mem_range.2 hK0))
      have h := bar_linMax P C.g H.hγ0 C.x C.k₀ K (fun i ω => C.coef T.c (T.q C.p) (C.tA T)
        (C.k₀ + i) (C.X ω i)) (fun i y => (barrier_Coef_measurable C.Zf _ _ T.c _ _ y).comp
        (hX i)) (fun i => C.cL T (C.k₀ + i)) (fun i => H.cL_nonneg T _) hσ A hA r hr0.le
      refine le_trans (le_of_eq_of_le ?_ h) ?_
      · rfl
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp hσ (hL T hT))
          (by norm_num)) hPA
  have hQT : ∀ T ∈ barrier_Tests l C.p, (gridMeasure P).real (A ∩ {ω | ∃ j ≤ K, r ≤ |C.SQ T j ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * VQ)) * (gridMeasure P).real A := by
    intro T hT
    have hB : ∀ i s w, |C.F T.c (T.q C.p) (C.tA T) (C.k₀ + i) s w| ≤ C.Bq T (C.k₀ + i) := by
      intro i s w; have hx0 : 0 ≤ C.x := by linarith [H.hx]
      exact bar_rem_bound H.hx (H.v_nonneg _) (H.R_pos _) H.K_nonneg (C.tA_pos H hT _)
        (H.tau_nonneg _) (by
          have := H.tau_nonneg (C.k₀ + i); have := H.e1_nonneg (C.k₀ + i)
          have := (H.R_pos (C.k₀ + i)).le; unfold lb barrier_Lam κ ν
          refine add_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
            (sq_nonneg _)) (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (by assumption)))
        (fun b hb => H.hcap _ b hb) T.c (T.q C.p) (H.hsmall_all hT (Nat.le_add_right _ _)) s w
    by_cases hS : ∑ i ∈ Finset.range K, (2 * C.Bq T (C.k₀ + i)) ^ 2 = 0
    · have hz : ∀ i < K, C.Bq T (C.k₀ + i) = 0 := by
        intro i hi; have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
          (2 * C.Bq T (C.k₀ + j)))).1 hS i (Finset.mem_range.2 hi)
        nlinarith [sq_nonneg (C.Bq T (C.k₀ + i))]
      have hF0 : ∀ i < K, ∀ s w, C.F T.c (T.q C.p) (C.tA T) (C.k₀ + i) s w = 0 := by
        intro i hi s w; have := hB i s w; rw [hz i hi] at this; exact abs_nonpos_iff.1 this
      have e : A ∩ {ω | ∃ j ≤ K, r ≤ |C.SQ T j ω|} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, j, hj, h⟩; have h0 : C.SQ T j ω = 0 := by
          unfold SQ barrier_SQ; refine Finset.sum_eq_zero fun i hi => ?_
          unfold barrier_Qinc; split_ifs with hin
          · have hiK : i < K := by omega
            simp only [hF0 i hiK, integral_zero, sub_zero]
          · rfl
        rw [h0, abs_zero] at h; linarith
      rw [e, measureReal_empty]; positivity
    · have hpos : 0 < ∑ i ∈ Finset.range K, (2 * C.Bq T (C.k₀ + i)) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS)
      have h := bar_azuma P C.k₀ K (fun i ω => C.X ω i) hX (fun i => C.F T.c (T.q C.p)
        (C.tA T) (C.k₀ + i)) (fun i => barrier_Rem_measurable C.Zf (barrier_Good_measurable C.Zf
        (hguard _) _ _ _ _ _) _ _ _ _ _ _ _) (fun i => C.Bq T (C.k₀ + i)) hB A hA r hr0
      refine le_trans (le_of_eq_of_le ?_ h) ?_
      · rfl
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp hpos (hQ T hT))
          (by norm_num)) hPA
  have hsub : A ∩ C.bad ⊆ ⋃ T ∈ barrier_Tests l C.p,
      ((A ∩ {ω | ∃ k ≤ K, r ≤ |C.SL T k ω|}) ∪ (A ∩ {ω | ∃ j ≤ K, r ≤ |C.SQ T j ω|})) := by
    rintro ω ⟨hωA, T, hT, h⟩
    refine Set.mem_biUnion hT ?_
    rcases h with h | h
    · exact Or.inl ⟨hωA, h⟩
    · exact Or.inr ⟨hωA, h⟩
  have : IsProbabilityMeasure (stdGauss (Site l)) := bar_stdGauss_prob
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc ∑ T ∈ barrier_Tests l C.p, (gridMeasure P).real
        ((A ∩ {ω | ∃ k ≤ K, r ≤ |C.SL T k ω|}) ∪ (A ∩ {ω | ∃ j ≤ K, r ≤ |C.SQ T j ω|}))
      ≤ ∑ T ∈ barrier_Tests l C.p, (2 * Real.exp (-r ^ 2 / (2 * VL)) * (gridMeasure P).real A +
          2 * Real.exp (-r ^ 2 / (2 * VQ)) * (gridMeasure P).real A) :=
        Finset.sum_le_sum fun T hT => (measureReal_union_le _ _).trans (add_le_add (hLT T hT) (hQT T hT))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
end

/-- The elementary bounds of one step on the fine mesh: with `E = Kt`, `Es^{10} ≤ 1`, the
first-order change, the moved-point error and the linear chaos are polynomially small. -/
private theorem bar_prim {s Kc t x dd dn ρ R v κ ν cν : ℝ} (hs : 1 ≤ s) (hK : 1 ≤ Kc) (ht : 0 ≤
    t) (ht1 : t ≤ 1) (hE : Kc * t * s ^ 10 ≤ 1) (hd1 : 1 ≤ dd) (hd : dd ≤ s ^ 2) (hdn : dn = 2 *
    dd) (hx1 : 1 ≤ x) (hx : x ≤ s) (hR0 : 0 < R) (hR : R ≤ ρ) (hρ1 : 1 ≤ ρ) (hv0 : 0 ≤ v) (hv :
    v ≤ t ^ 2) (hκ0 : 0 ≤ κ) (hκ : v * κ ^ 2 ≤ 2 * t ^ 2) (hν0 : 0 ≤ ν) (hν : ν ≤ cν *
    s) : barrier_Tau dn dd Kc (t ^ 2) R ≤ 6 * ρ * s ^ 4 * (Kc * t) * t ∧ barrier_E1 dn Kc v x ≤
    4 * s ^ 3 * (Kc * t) ∧ dn * Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3) ≤ 4 * s ^ 5 * (Kc * t) *
    t ∧ barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x ≤ 10 * ρ * s ^ 3 * (Kc *
    t) ∧ barrier_E2 (barrier_Tau dn dd Kc (t ^ 2) R) (barrier_E1 dn Kc v x) ν R ≤ 120 * ρ ^ 2 *
    cν * s ^ 4 * (Kc * t) ∧ Real.sqrt v * barrier_Lam κ R (barrier_Tau dn dd Kc (t ^ 2) R)
    (barrier_E1 dn Kc v x) ν dd * (Real.sqrt dd * x) ≤ (242 * ρ ^ 2 * cν + 4) * s ^ 3 * t := by
  have hρ : 0 < ρ := hR0.trans_le hR
  have hs0 : 0 < s := by linarith
  have hE0 : 0 ≤ Kc * t := by positivity
  have htE : t ≤ Kc * t := le_mul_of_one_le_left ht hK
  have hs10 : (1 : ℝ) ≤ s ^ 10 := one_le_pow₀ hs
  have hE1 : Kc * t ≤ 1 := le_trans (le_mul_of_one_le_right hE0 hs10) hE
  have hsk : ∀ k ≤ (10 : ℕ), s ^ k * (Kc * t) ≤ 1 := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs hk) hE0) (by linarith)
  have hu : Real.sqrt v ≤ t := Real.sqrt_le_iff.2 ⟨ht, hv⟩
  have hu0 := Real.sqrt_nonneg v
  have hx0 : 0 ≤ x := by linarith
  have hdn0 : 0 ≤ dn := by rw [hdn]; linarith
  have hdns : dn ≤ 2 * s ^ 2 := by rw [hdn]; linarith
  have hcν : 0 ≤ cν := by by_contra h; push_neg at h; nlinarith
  have hs2 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht ht1
  have hT : barrier_Tau dn dd Kc (t ^ 2) R ≤ 6 * ρ * s ^ 4 * (Kc * t) * t := by
    unfold barrier_Tau; have h1 : t ^ 2 * R ≤ t * (Kc * t) * ρ := by
      rw [show t ^ 2 * R = t * t * R by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left htE ht) hR hR0.le (by positivity)
    have h2 : t ^ 2 * (dd * Kc) ≤ t * (Kc * t) * s ^ 2 := by
      rw [show t ^ 2 * (dd * Kc) = t * (Kc * t) * dd by ring]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    have h3 : Kc * (t ^ 2) ^ 2 ≤ t * (Kc * t) * s ^ 2 := by
      rw [show Kc * (t ^ 2) ^ 2 = t * (Kc * t) * t ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (ht2.trans hs2) (by positivity)
    have h4 : ρ + 2 * s ^ 2 ≤ 3 * ρ * s ^ 2 := by nlinarith
    have h5 : t ^ 2 * (R + dd * Kc) + Kc * (t ^ 2) ^ 2 ≤ t * (Kc * t) * (3 * ρ * s ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ t * (Kc * t)); nlinarith
    calc dn * (t ^ 2 * (R + dd * Kc) + Kc * (t ^ 2) ^ 2)
        ≤ 2 * s ^ 2 * (t * (Kc * t) * (3 * ρ * s ^ 2)) := by
          refine mul_le_mul hdns h5 (by positivity) (by positivity)
      _ = 6 * ρ * s ^ 4 * (Kc * t) * t := by ring
  have hE1' : barrier_E1 dn Kc v x ≤ 4 * s ^ 3 * (Kc * t) := by
    unfold barrier_E1
    calc dn * (2 * (Kc * (Real.sqrt v * x))) ≤ 2 * s ^ 2 * (2 * (Kc * (t * s))) := by gcongr
      _ = 4 * s ^ 3 * (Kc * t) := by ring
  have hT1 : dn * Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3) ≤ 4 * s ^ 5 * (Kc * t) * t := by
    have h1 : v * x ^ 2 ≤ t ^ 2 * s ^ 3 := by
      have : x ^ 2 ≤ s ^ 3 := (pow_le_pow_left₀ hx0 hx 2).trans (pow_le_pow_right₀ hs (by norm_num))
      exact mul_le_mul hv this (by positivity) (by positivity)
    have h2 : (Real.sqrt v * x) ^ 3 ≤ t ^ 2 * s ^ 3 := by
      rw [mul_pow]; have : Real.sqrt v ^ 3 ≤ t ^ 2 :=
        (pow_le_pow_left₀ hu0 hu 3).trans (pow_le_pow_of_le_one ht ht1 (by norm_num))
      exact mul_le_mul this (pow_le_pow_left₀ hx0 hx 3) (by positivity) (by positivity)
    calc dn * Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3) ≤ 2 * s ^ 2 * Kc * (t ^ 2 * s ^ 3 + t ^ 2 * s ^ 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hdns (by linarith)) (add_le_add h1 h2)
            (by positivity) (by positivity)
      _ = 4 * s ^ 5 * (Kc * t) * t := by ring
  have hτ0 : 0 ≤ barrier_Tau dn dd Kc (t ^ 2) R := by unfold barrier_Tau; positivity
  have hε0 : 0 ≤ barrier_E1 dn Kc v x := by unfold barrier_E1; positivity
  have hTE : barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x ≤ 10 * ρ * s ^ 3 * (Kc * t) := by
    have : s * t ≤ 1 := le_trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_left htE hs0.le)
      (hsk 1 (by norm_num))
    have h1 : 6 * ρ * s ^ 4 * (Kc * t) * t ≤ 6 * ρ * s ^ 3 * (Kc * t) := by
      have e : 6 * ρ * s ^ 4 * (Kc * t) * t = 6 * ρ * s ^ 3 * (Kc * t) * (s * t) := by ring
      rw [e]; exact mul_le_of_le_one_right (by positivity) this
    have h2 : 4 * s ^ 3 * (Kc * t) ≤ 4 * ρ * s ^ 3 * (Kc * t) := by
      have := mul_nonneg (pow_nonneg hs0.le 3) hE0; nlinarith
    linarith
  have hs3E : s ^ 3 * (Kc * t) ≤ 1 := hsk 3 (by norm_num)
  have hTE' : barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x ≤ 10 * ρ := by
    have := mul_le_mul_of_nonneg_left hs3E (by positivity : (0 : ℝ) ≤ 10 * ρ); nlinarith
  have hE2 : barrier_E2 (barrier_Tau dn dd Kc (t ^ 2) R) (barrier_E1 dn Kc v x) ν R ≤
      120 * ρ ^ 2 * cν * s ^ 4 * (Kc * t) := by
    unfold barrier_E2
    have h3 : 2 * R + barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x ≤ 12 * ρ := by linarith
    calc (barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x) * ν *
          (2 * R + barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x)
        ≤ (10 * ρ * s ^ 3 * (Kc * t)) * (cν * s) * (12 * ρ) := by
          refine mul_le_mul (mul_le_mul hTE hν hν0 (by positivity)) h3 (by positivity)
            (by positivity)
      _ = 120 * ρ ^ 2 * cν * s ^ 4 * (Kc * t) := by ring
  have huκ : Real.sqrt v * κ ≤ 2 * t := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hv0]; nlinarith
  have hdd : Real.sqrt dd ≤ s := Real.sqrt_le_iff.2 ⟨hs0.le, hd⟩
  have hR3 : R + barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x ≤ 11 * ρ := by linarith
  have hlam : Real.sqrt v * barrier_Lam κ R (barrier_Tau dn dd Kc (t ^ 2) R) (barrier_E1 dn Kc v x) ν dd ≤
      (242 * ρ ^ 2 * cν + 4) * s * t := by
    unfold barrier_Lam
    have e : Real.sqrt v * (κ * (R + barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x) ^ 2 * ν +
        Real.sqrt dd * barrier_E1 dn Kc v x) = (Real.sqrt v * κ) *
          (R + barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x) ^ 2 * ν +
        Real.sqrt v * Real.sqrt dd * barrier_E1 dn Kc v x := by ring
    rw [e]
    have h1 : (Real.sqrt v * κ) * (R + barrier_Tau dn dd Kc (t ^ 2) R + barrier_E1 dn Kc v x) ^ 2 * ν ≤
        (2 * t) * (11 * ρ) ^ 2 * (cν * s) := by
      refine mul_le_mul (mul_le_mul huκ (pow_le_pow_left₀ (by positivity) hR3 2) (by positivity)
        (by positivity)) hν hν0 (by positivity)
    have h2 : Real.sqrt v * Real.sqrt dd * barrier_E1 dn Kc v x ≤ t * s * (4 * s ^ 3 * (Kc * t)) :=
      mul_le_mul (mul_le_mul hu hdd (Real.sqrt_nonneg _) ht) hE1' hε0 (by positivity)
    have h3 : t * s * (4 * s ^ 3 * (Kc * t)) ≤ 4 * s * t := by
      have := mul_le_mul_of_nonneg_left hs3E (by positivity : (0 : ℝ) ≤ 4 * s * t); nlinarith
    nlinarith
  have hΛ : Real.sqrt v * barrier_Lam κ R (barrier_Tau dn dd Kc (t ^ 2) R) (barrier_E1 dn Kc v x) ν dd *
      (Real.sqrt dd * x) ≤ (242 * ρ ^ 2 * cν + 4) * s ^ 3 * t := by
    calc _ ≤ (242 * ρ ^ 2 * cν + 4) * s * t * (s * s) := by
          refine mul_le_mul hlam (mul_le_mul hdd hx hx0 hs0.le) (by positivity) (by positivity)
      _ = (242 * ρ ^ 2 * cν + 4) * s ^ 3 * t := by ring
  exact ⟨hT, hE1', hT1, hTE, hE2, hΛ⟩
/-- The monomial bound `p^a s^m E^j ≤ w` from `p⁴ ≤ ws`, `w ≤ 1` and `s^{10}E ≤ 1`. -/
private theorem bar_mono {p s E w : ℝ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hE : 0 ≤ E) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hpw : p ^ 4 ≤ w * s) (hsE : s ^ 10 * E ≤ 1) (a m j b : ℕ) (hb : 1 ≤ b) (ha : a ≤ 4 * b)
    (hm : m + b ≤ 10 * j) : p ^ a * s ^ m * E ^ j ≤ w := by
  have hs0 : 0 < s := by linarith
  have h1 : p ^ a ≤ w * s ^ b := by
    calc p ^ a ≤ p ^ (4 * b) := pow_le_pow_right₀ hp ha
      _ = (p ^ 4) ^ b := by rw [pow_mul]
      _ ≤ (w * s) ^ b := pow_le_pow_left₀ (by positivity) hpw b
      _ = w ^ b * s ^ b := by rw [mul_pow]
      _ ≤ w * s ^ b := by
          gcongr
          calc w ^ b ≤ w ^ 1 := pow_le_pow_of_le_one hw0 hw1 hb
            _ = w := pow_one w
  have h2 : s ^ (m + b) * E ^ j ≤ 1 := by
    calc s ^ (m + b) * E ^ j ≤ s ^ (10 * j) * E ^ j := by gcongr
      _ = (s ^ 10 * E) ^ j := by rw [mul_pow, pow_mul]
      _ ≤ 1 := pow_le_one₀ (by positivity) hsE
  calc p ^ a * s ^ m * E ^ j ≤ w * s ^ b * s ^ m * E ^ j := by gcongr
    _ = w * (s ^ (m + b) * E ^ j) := by rw [pow_add]; ring
    _ ≤ w := mul_le_of_le_one_right hw0 h2
/-- The monomial bound `p^a s^m (Kg) ≤ 3w` from `p⁴ ≤ ws`, `w ≤ 1` and `Kg s⁸ ≤ 3`. -/
private theorem bar_mono' {p s g w : ℝ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hg : 0 ≤ g) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (hpw : p ^ 4 ≤ w * s) (hsg : g * s ^ 8 ≤ 3) (a m b : ℕ) (hb : 1 ≤ b)
    (ha : a ≤ 4 * b) (hm : m + b ≤ 8) : p ^ a * s ^ m * g ≤ 3 * w := by
  have hs0 : 0 < s := by linarith
  have h1 : p ^ a ≤ w * s ^ b := by
    calc p ^ a ≤ p ^ (4 * b) := pow_le_pow_right₀ hp ha
      _ = (p ^ 4) ^ b := by rw [pow_mul]
      _ ≤ (w * s) ^ b := pow_le_pow_left₀ (by positivity) hpw b
      _ = w ^ b * s ^ b := by rw [mul_pow]
      _ ≤ w * s ^ b := by
          gcongr
          calc w ^ b ≤ w ^ 1 := pow_le_pow_of_le_one hw0 hw1 hb
            _ = w := pow_one w
  have h2 : s ^ (m + b) * g ≤ 3 := by
    calc s ^ (m + b) * g ≤ s ^ 8 * g := by gcongr
      _ ≤ 3 := by linarith
  calc p ^ a * s ^ m * g ≤ w * s ^ b * s ^ m * g := by gcongr
    _ = w * (s ^ (m + b) * g) := by rw [pow_add]; ring
    _ ≤ w * 3 := mul_le_mul_of_nonneg_left h2 hw0
    _ = 3 * w := by ring
/-- `c_Λ = 242ρ²c_ν + 4`. -/
def barrier_CL (ρ cν : ℝ) : ℝ := 242 * ρ ^ 2 * cν + 4
/-- `c₂ = 10ρ + c_Λ`. -/
def barrier_C2 (ρ cν : ℝ) : ℝ := 10 * ρ + barrier_CL ρ cν
/-- `c_k = 8 + 240ρ²c_ν`. -/
def barrier_CK (ρ cν : ℝ) : ℝ := 8 + 240 * ρ ^ 2 * cν
/-- `c_e = 32 + 57600ρ⁴c_ν²`. -/
def barrier_CE (ρ cν : ℝ) : ℝ := 32 + 57600 * ρ ^ 4 * cν ^ 2
/-- The drift error constant. -/
def barrier_KD (ρ cν : ℝ) : ℝ :=
  barrier_Cpm * (32 * ρ ^ 4 + 48 * ρ ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) + 16 * ρ ^ 4 * barrier_CL ρ cν +
    800 * ρ ^ 6 + 160 * ρ ^ 5 * barrier_CL ρ cν ^ 2 + 32 * ρ ^ 4 * barrier_C2 ρ cν ^ 4) + 24 * ρ ^ 4 +
    8 * ρ ^ 4 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν + barrier_CE ρ cν)
/-- The linear chaos error constant. -/
def barrier_KC (ρ cν : ℝ) : ℝ := 32 * ρ ^ 8 * barrier_CE ρ cν
/-- The frozen remainder constant. -/
def barrier_KQ (ρ cν : ℝ) : ℝ := 4 * barrier_Cpt ^ 2 * (40 * ρ ^ 5 + 8 * ρ ^ 4 * barrier_C2 ρ cν ^ 2) ^ 2
set_option maxHeartbeats 1000000 in
/-- The errors of one step of a test, in units of `t² = Δ`: drift error, linear chaos error and
frozen remainder at most a constant times `w`, and the step conditions. -/
private theorem bar_errs {s p w t Kc ρ cν R x dd dn v κ ν τ ε₁ ε₂ Λ sc A : ℝ} {q : ℕ} (hs : 1 ≤
    s) (hp : 1 ≤ p) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hpw : p ^ 4 ≤ w * s) (hK : 1 ≤ Kc) (ht : 0 ≤ t)
    (hE : s ^ 10 * (Kc * t) ≤ 1) (hd1 : 1 ≤ dd) (hd : dd ≤ s ^ 2) (hdn : dn = 2 * dd) (hx1 : 1 ≤
    x) (hx : x ≤ s) (hR0 : 0 < R) (hR : R ≤ ρ) (hρ1 : 1 ≤ ρ) (hv0 : 0 ≤ v) (hv : v ≤ t ^ 2) (hκ0 :
    0 ≤ κ) (hκ : v * κ ^ 2 ≤ 2 * t ^ 2) (hν0 : 0 ≤ ν) (hν : ν ≤ cν * s) (hcν : 0 ≤ cν) (hg0 :
    0 ≤ gaussTail dd x) (hg : Kc * gaussTail dd x * s ^ 8 ≤ 3) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 6 * ρ *
    s ^ 4 * (Kc * t) * t) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ 4 * s ^ 3 * (Kc * t)) (hT1 : dn * Kc * (v *
    x ^ 2 + (Real.sqrt v * x) ^ 3) ≤ 4 * s ^ 5 * (Kc * t) * t) (hτε : τ + ε₁ ≤ 10 * ρ * s ^ 3 *
    (Kc * t)) (hε₂0 : 0 ≤ ε₂) (hε₂ : ε₂ ≤ 120 * ρ ^ 2 * cν * s ^ 4 * (Kc * t)) (hΛ0 : 0 ≤ Λ) (hΛ :
    Λ ≤ barrier_CL ρ cν * s ^ 3 * t) (hsc : 0 ≤ sc) (hA : 0 < A) (hq : (q : ℝ) ≤ 2 * p) (hG1 :
    sc * R ^ (q - 1) / A ≤ 2 * s ^ 2 * ρ ^ 4 * p ^ 2) (hG2 : sc * R ^ (q - 2) / A ≤ 2 * s ^ 2 *
    ρ ^ 4 * p ^ 2) (hG3 : sc * R ^ (q - 3) / A ≤ 2 * s ^ 2 * ρ ^ 4 * p ^ 2) (hG4 : sc * R ^ (q -
    4) / A ≤ 2 * s ^ 2 * ρ ^ 4 * p ^ 2) : sc * barrier_ErrD q R τ Λ Kc v x dd dn (t ^ 2) κ ν (ε₁ +
    κ * ε₂) / A ≤ t ^ 2 * (barrier_KD ρ cν * w) ∧ 2 * (sc * (q * R ^ (q - 1)) / A) ^ 2 * (dd *
    (v * (ε₁ + κ * ε₂) ^ 2)) ≤ t ^ 2 * (barrier_KC ρ cν * w) ∧ (2 * (sc * (barrier_Cpt *
    barrier_PP q R τ Λ Kc v x dn) / A)) ^ 2 ≤ t ^ 2 * (barrier_KQ ρ cν * w) ∧ 2 * (2 * p) * (τ +
    Λ + dn * Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ 4 * barrier_C2 ρ cν * w ∧ 4 * p * (τ +
    ε₁) ≤ 40 * ρ * w := by
  have key : sc * barrier_ErrD q R τ Λ Kc v x dd dn (t ^ 2) κ ν (ε₁ + κ * ε₂) / A = barrier_Cpm *
      (q * (sc * R ^ (q - 1) / A) * (dn * Kc * (Real.sqrt v * x) ^ 3 + v * dd * dn * Kc *
      gaussTail dd x) + q ^ 2 * (sc * R ^ (q - 2) / A) * (v * (dd * (κ * R ^ 2 * ν + (ε₁ + κ *
      ε₂)) ^ 2) * gaussTail dd x + Λ * (dn * Kc * (Real.sqrt v * x) ^ 3) + (τ + dn * Kc * (v *
      x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2) + q ^ 3 * (sc * R ^ (q - 3) / A) * Λ ^ 2 * (τ + dn *
      Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) + q ^ 4 * (sc * R ^ (q - 4) / A) * (τ + Λ + dn *
      Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 4) + q * (sc * R ^ (q - 1) / A) * (dn * (Kc *
      (t ^ 2) ^ 2 * (2 + dd))) + q ^ 2 * (sc * R ^ (q - 2) / A) * (dd * (v * (ε₁ + κ * ε₂) * (2 *
      (κ * R ^ 2 * ν) + (ε₁ + κ * ε₂)))) := by
    unfold barrier_ErrD barrier_PM; ring
  have keyQ : sc * (barrier_Cpt * barrier_PP q R τ Λ Kc v x dn) / A =
      barrier_Cpt * (q * (sc * R ^ (q - 1) / A) * (τ + dn * Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) +
        q ^ 2 * (sc * R ^ (q - 2) / A) * (τ + Λ + dn * Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2) := by
    unfold barrier_PP; ring
  have keyC : sc * (q * R ^ (q - 1)) / A = q * (sc * R ^ (q - 1) / A) := by ring
  rw [key, keyQ, keyC]
  clear key keyQ keyC
  set E := Kc * t with hEdef
  have hs0 : 0 < s := by linarith
  have hE0 : 0 ≤ E := by positivity
  have htE : t ≤ E := le_mul_of_one_le_left ht hK
  have hs10 : (1 : ℝ) ≤ s ^ 10 := one_le_pow₀ hs
  have hE1 : E ≤ 1 := le_trans (le_mul_of_one_le_left hE0 hs10) hE
  have hsk : ∀ k ≤ (10 : ℕ), s ^ k * E ≤ 1 := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs hk) hE0) hE
  have hρ0 : 0 < ρ := by linarith
  have hu : Real.sqrt v ≤ t := Real.sqrt_le_iff.2 ⟨ht, hv⟩
  have hu0 := Real.sqrt_nonneg v
  have hx0 : 0 ≤ x := by linarith
  have hdn0 : 0 ≤ dn := by rw [hdn]; linarith
  have hdns : dn ≤ 2 * s ^ 2 := by rw [hdn]; linarith
  have hp0 : 0 ≤ p := by linarith
  set G := 2 * s ^ 2 * ρ ^ 4 * p ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  set G1 := sc * R ^ (q - 1) / A with hG1d
  set G2 := sc * R ^ (q - 2) / A with hG2d
  set G3 := sc * R ^ (q - 3) / A with hG3d
  set G4 := sc * R ^ (q - 4) / A with hG4d
  have hG10 : 0 ≤ G1 := by positivity
  have hG20 : 0 ≤ G2 := by positivity
  have hG30 : 0 ≤ G3 := by positivity
  have hG40 : 0 ≤ G4 := by positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have mono := bar_mono hp hs hE0 hw0 hw1 hpw hE
  have mono' := bar_mono' hp hs (by positivity : 0 ≤ Kc * gaussTail dd x) hw0 hw1 hpw hg
  set T1 := dn * Kc * (v * x ^ 2 + (Real.sqrt v * x) ^ 3) with hT1def
  set Cube := dn * Kc * (Real.sqrt v * x) ^ 3 with hCube
  have hT10 : 0 ≤ T1 := by positivity
  have hCube0 : 0 ≤ Cube := by positivity
  have hCubeb : Cube ≤ 2 * s ^ 5 * E * t ^ 2 := by
    have h1 : (Real.sqrt v * x) ^ 3 ≤ t ^ 3 * s ^ 3 := by
      rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ hu0 hu 3) (pow_le_pow_left₀ hx0 hx 3)
        (by positivity) (by positivity)
    calc Cube ≤ 2 * s ^ 2 * Kc * (t ^ 3 * s ^ 3) := by
          simp only [hCube]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hdns (by linarith)) h1 (by positivity)
            (by positivity)
      _ = 2 * s ^ 5 * E * t ^ 2 := by rw [hEdef]; ring
  have hsE1 : s * E ≤ 1 := by simpa using hsk 1 (by norm_num)
  have hs2E : s ^ 2 * E ≤ 1 := hsk 2 (by norm_num)
  have hst0 : 0 ≤ s ^ 3 * t := by positivity
  have hτs : τ ≤ 6 * ρ * s ^ 3 * t := by
    calc τ ≤ 6 * ρ * s ^ 4 * E * t := hτ
      _ = 6 * ρ * (s ^ 3 * t) * (s * E) := by ring
      _ ≤ 6 * ρ * (s ^ 3 * t) * 1 := by gcongr
      _ = 6 * ρ * s ^ 3 * t := by ring
  have hT1s : T1 ≤ 4 * s ^ 3 * t := by
    calc T1 ≤ 4 * s ^ 5 * E * t := hT1
      _ = 4 * (s ^ 3 * t) * (s ^ 2 * E) := by ring
      _ ≤ 4 * (s ^ 3 * t) * 1 := by gcongr
      _ = 4 * s ^ 3 * t := by ring
  have hτT : τ + T1 ≤ 10 * ρ * s ^ 5 * E * t := by
    have h45 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
    have a : 6 * ρ * s ^ 4 * E * t ≤ 6 * ρ * s ^ 5 * E * t := by gcongr
    have b : 4 * s ^ 5 * E * t ≤ 4 * ρ * s ^ 5 * E * t := by
      have : 0 ≤ s ^ 5 * E * t := by positivity
      calc 4 * s ^ 5 * E * t = 4 * (s ^ 5 * E * t) := by ring
        _ ≤ 4 * ρ * (s ^ 5 * E * t) := by gcongr; linarith
        _ = 4 * ρ * s ^ 5 * E * t := by ring
    have e : 10 * ρ * s ^ 5 * E * t = 6 * ρ * s ^ 5 * E * t + 4 * ρ * s ^ 5 * E * t := by ring
    linarith
  set c₂ := barrier_C2 ρ cν with hc₂
  have hcΛ0 : 0 ≤ barrier_CL ρ cν := by unfold barrier_CL; positivity
  have hc₂0 : 0 ≤ c₂ := by simp only [hc₂, barrier_C2]; positivity
  have hB : τ + Λ + T1 ≤ c₂ * s ^ 3 * t := by
    have b : 4 * s ^ 3 * t ≤ 4 * ρ * s ^ 3 * t := by
      calc 4 * s ^ 3 * t = 4 * (s ^ 3 * t) := by ring
        _ ≤ 4 * ρ * (s ^ 3 * t) := by gcongr; linarith
        _ = 4 * ρ * s ^ 3 * t := by ring
    have e : c₂ * s ^ 3 * t = 6 * ρ * s ^ 3 * t + barrier_CL ρ cν * s ^ 3 * t + 4 * ρ * s ^ 3 * t := by
      simp only [hc₂, barrier_C2]; ring
    linarith
  have hB0 : 0 ≤ τ + Λ + T1 := by positivity
  have huκ : Real.sqrt v * κ ≤ 2 * t := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hv0]; have : 2 * t ^ 2 ≤ (2 * t) ^ 2 := by
      have := sq_nonneg t; linarith [show (2 * t) ^ 2 = 4 * t ^ 2 by ring]
    linarith
  have hvκ : v * κ ≤ 2 * t ^ 2 := by
    calc v * κ = Real.sqrt v * (Real.sqrt v * κ) := by
          rw [← mul_assoc, Real.mul_self_sqrt hv0]
      _ ≤ t * (2 * t) := mul_le_mul hu huκ (by positivity) ht
      _ = 2 * t ^ 2 := by ring
  set ee := ε₁ + κ * ε₂ with hee
  have hee0 : 0 ≤ ee := by positivity
  have hε4 : ε₁ ≤ 4 * s ^ 4 * E := by
    have h34 : s ^ 3 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
    calc ε₁ ≤ 4 * s ^ 3 * E := hε
      _ ≤ 4 * s ^ 4 * E := by gcongr
  have hck : v * κ * ee ≤ t ^ 2 * (barrier_CK ρ cν * s ^ 4 * E) := by
    have e : v * κ * ee = (v * κ) * ε₁ + (v * κ ^ 2) * ε₂ := (by rw [hee]; ring); rw [e]
    have h1 : (v * κ) * ε₁ ≤ (2 * t ^ 2) * (4 * s ^ 4 * E) := mul_le_mul hvκ hε4 hε0 (by positivity)
    have h2 : (v * κ ^ 2) * ε₂ ≤ (2 * t ^ 2) * (120 * ρ ^ 2 * cν * s ^ 4 * E) :=
      mul_le_mul hκ hε₂ hε₂0 (by positivity)
    have e2 : t ^ 2 * (barrier_CK ρ cν * s ^ 4 * E) = (2 * t ^ 2) * (4 * s ^ 4 * E) +
        (2 * t ^ 2) * (120 * ρ ^ 2 * cν * s ^ 4 * E) := by simp only [barrier_CK]; ring
    linarith
  have hce : v * ee ^ 2 ≤ t ^ 2 * (barrier_CE ρ cν * (s ^ 8 * E ^ 2)) := by
    have h0 : v * ee ^ 2 ≤ 2 * v * ε₁ ^ 2 + 2 * (v * κ ^ 2) * ε₂ ^ 2 := by
      have : ee ^ 2 ≤ 2 * ε₁ ^ 2 + 2 * (κ * ε₂) ^ 2 := by
        have h := sq_nonneg (ε₁ - κ * ε₂)
        have e : ee ^ 2 = 2 * ε₁ ^ 2 + 2 * (κ * ε₂) ^ 2 - (ε₁ - κ * ε₂) ^ 2 := by rw [hee]; ring
        rw [e]; linarith
      calc v * ee ^ 2 ≤ v * (2 * ε₁ ^ 2 + 2 * (κ * ε₂) ^ 2) := mul_le_mul_of_nonneg_left this hv0
        _ = 2 * v * ε₁ ^ 2 + 2 * (v * κ ^ 2) * ε₂ ^ 2 := by ring
    have h1 : 2 * v * ε₁ ^ 2 ≤ 2 * t ^ 2 * (4 * s ^ 4 * E) ^ 2 := by
      have := pow_le_pow_left₀ hε0 hε4 2; gcongr
    have h2 : 2 * (v * κ ^ 2) * ε₂ ^ 2 ≤ 2 * (2 * t ^ 2) * (120 * ρ ^ 2 * cν * s ^ 4 * E) ^ 2 := by
      have := pow_le_pow_left₀ hε₂0 hε₂ 2; have := mul_nonneg hv0 (sq_nonneg κ); gcongr
    have e : t ^ 2 * (barrier_CE ρ cν * (s ^ 8 * E ^ 2)) = 2 * t ^ 2 * (4 * s ^ 4 * E) ^ 2 +
        2 * (2 * t ^ 2) * (120 * ρ ^ 2 * cν * s ^ 4 * E) ^ 2 := by simp only [barrier_CE]; ring
    linarith
  have hCpm : 0 ≤ barrier_Cpm := (Classical.choose_spec polyStep_mean).1.le
  have hCpt : 0 ≤ barrier_Cpt := (Classical.choose_spec polyStep_point).1.le
  have hKg : 0 ≤ Kc * gaussTail dd x := by positivity
  have hE2 : E * t ≤ E ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left htE hE0
  have ht2E : t ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ ht htE 2
  have hq2 : (q : ℝ) ^ 2 ≤ (2 * p) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hq3 : (q : ℝ) ^ 3 ≤ (2 * p) ^ 3 := pow_le_pow_left₀ hq0 hq 3
  have hq4 : (q : ℝ) ^ 4 ≤ (2 * p) ^ 4 := pow_le_pow_left₀ hq0 hq 4
  have hs8E : s ^ 8 * E ^ 2 ≤ 1 := by
    calc s ^ 8 * E ^ 2 = (s ^ 8 * E) * E := by ring
      _ ≤ 1 * 1 := mul_le_mul (hsk 8 (by norm_num)) hE1 hE0 zero_le_one
      _ = 1 := by ring
  have t1 : q * G1 * (dn * Kc * (Real.sqrt v * x) ^ 3 + v * dd * dn * Kc * gaussTail dd x) ≤
      t ^ 2 * (32 * ρ ^ 4 * w) := by
    have a : v * dd * dn * Kc * gaussTail dd x ≤ 2 * t ^ 2 * s ^ 4 * (Kc * gaussTail dd x) := by
      calc v * dd * dn * Kc * gaussTail dd x = v * dd * dn * (Kc * gaussTail dd x) := by ring
        _ ≤ t ^ 2 * s ^ 2 * (2 * s ^ 2) * (Kc * gaussTail dd x) := by gcongr
        _ = 2 * t ^ 2 * s ^ 4 * (Kc * gaussTail dd x) := by ring
    have m1 := mono 3 7 1 1 le_rfl (by norm_num) (by norm_num)
    have m2 := mono' 3 6 1 le_rfl (by norm_num) (by norm_num)
    rw [pow_one] at m1
    calc q * G1 * (dn * Kc * (Real.sqrt v * x) ^ 3 + v * dd * dn * Kc * gaussTail dd x)
        ≤ (2 * p) * G * (2 * s ^ 5 * E * t ^ 2 + 2 * t ^ 2 * s ^ 4 * (Kc * gaussTail dd x)) := by
          gcongr
      _ = t ^ 2 * (8 * ρ ^ 4 * (p ^ 3 * s ^ 7 * E) + 8 * ρ ^ 4 * (p ^ 3 * s ^ 6 * (Kc * gaussTail dd x))) := by
          rw [hG]; ring
      _ ≤ t ^ 2 * (8 * ρ ^ 4 * w + 8 * ρ ^ 4 * (3 * w)) := by gcongr
      _ = t ^ 2 * (32 * ρ ^ 4 * w) := by ring
  have hvν : v * κ ^ 2 * R ^ 4 * ν ^ 2 ≤ 2 * t ^ 2 * ρ ^ 4 * cν ^ 2 * s ^ 2 := by
    calc v * κ ^ 2 * R ^ 4 * ν ^ 2 ≤ (2 * t ^ 2) * ρ ^ 4 * (cν * s) ^ 2 := by gcongr
      _ = 2 * t ^ 2 * ρ ^ 4 * cν ^ 2 * s ^ 2 := by ring
  have hce' : v * ee ^ 2 ≤ t ^ 2 * barrier_CE ρ cν := by
    have h0 : 0 ≤ barrier_CE ρ cν := by unfold barrier_CE; positivity
    calc v * ee ^ 2 ≤ t ^ 2 * (barrier_CE ρ cν * (s ^ 8 * E ^ 2)) := hce
      _ ≤ t ^ 2 * (barrier_CE ρ cν * 1) := by gcongr
      _ = t ^ 2 * barrier_CE ρ cν := by ring
  have t2a : q ^ 2 * G2 * (v * (dd * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x) ≤
      t ^ 2 * (48 * ρ ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * w) := by
    have hsq : (κ * R ^ 2 * ν + ee) ^ 2 ≤ 2 * (κ * R ^ 2 * ν) ^ 2 + 2 * ee ^ 2 := by
      have h := sq_nonneg (κ * R ^ 2 * ν - ee)
      have e : (κ * R ^ 2 * ν + ee) ^ 2 = 2 * (κ * R ^ 2 * ν) ^ 2 + 2 * ee ^ 2 -
        (κ * R ^ 2 * ν - ee) ^ 2 := by ring
      rw [e]; linarith
    have a : v * (dd * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x ≤
        2 * t ^ 2 * s ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * (Kc * gaussTail dd x) := by
      have hg' : gaussTail dd x ≤ Kc * gaussTail dd x := le_mul_of_one_le_left hg0 hK
      have b : v * (κ * R ^ 2 * ν + ee) ^ 2 ≤ 2 * t ^ 2 * s ^ 2 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) := by
        have hs2 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs
        have hce0 : 0 ≤ barrier_CE ρ cν := by unfold barrier_CE; positivity
        calc v * (κ * R ^ 2 * ν + ee) ^ 2 ≤ v * (2 * (κ * R ^ 2 * ν) ^ 2 + 2 * ee ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hv0
          _ = 2 * (v * κ ^ 2 * R ^ 4 * ν ^ 2) + 2 * (v * ee ^ 2) := by ring
          _ ≤ 2 * (2 * t ^ 2 * ρ ^ 4 * cν ^ 2 * s ^ 2) + 2 * (t ^ 2 * barrier_CE ρ cν) := by gcongr
          _ ≤ 2 * (2 * t ^ 2 * ρ ^ 4 * cν ^ 2 * s ^ 2) + 2 * (t ^ 2 * barrier_CE ρ cν * s ^ 2) := by
              have := le_mul_of_one_le_right (by positivity : 0 ≤ t ^ 2 * barrier_CE ρ cν) hs2
              linarith
          _ = 2 * t ^ 2 * s ^ 2 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) := by ring
      have hc0 : 0 ≤ 2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν := by unfold barrier_CE; positivity
      calc v * (dd * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x =
            dd * (v * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x := by ring
        _ ≤ s ^ 2 * (2 * t ^ 2 * s ^ 2 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν)) * (Kc *
            gaussTail dd x) := mul_le_mul (mul_le_mul hd b (mul_nonneg hv0 (sq_nonneg _))
            (by positivity)) hg' hg0 (by positivity)
        _ = 2 * t ^ 2 * s ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * (Kc * gaussTail dd x) := by ring
    have m := mono' 4 6 1 le_rfl (by norm_num) (by norm_num)
    have hc0 : 0 ≤ 2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν := by unfold barrier_CE; positivity
    calc q ^ 2 * G2 * (v * (dd * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x)
        ≤ (2 * p) ^ 2 * G * (2 * t ^ 2 * s ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) *
            (Kc * gaussTail dd x)) := by
          gcongr
      _ = t ^ 2 * (16 * ρ ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * (p ^ 4 * s ^ 6 * (Kc * gaussTail dd x))) := by
          rw [hG]; ring
      _ ≤ t ^ 2 * (16 * ρ ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * (3 * w)) := by gcongr
      _ = t ^ 2 * (48 * ρ ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * w) := by ring
  have t2b : q ^ 2 * G2 * (Λ * Cube) ≤ t ^ 2 * (16 * ρ ^ 4 * barrier_CL ρ cν * w) := by
    have a : Λ * Cube ≤ 2 * barrier_CL ρ cν * s ^ 8 * E ^ 2 * t ^ 2 := by
      calc Λ * Cube ≤ (barrier_CL ρ cν * s ^ 3 * t) * (2 * s ^ 5 * E * t ^ 2) :=
            mul_le_mul hΛ hCubeb hCube0 (by positivity)
        _ = 2 * barrier_CL ρ cν * s ^ 8 * (E * t) * t ^ 2 := by ring
        _ ≤ 2 * barrier_CL ρ cν * s ^ 8 * E ^ 2 * t ^ 2 := by gcongr
    have m := mono 4 10 2 1 le_rfl (by norm_num) (by norm_num)
    calc q ^ 2 * G2 * (Λ * Cube) ≤ (2 * p) ^ 2 * G * (2 * barrier_CL ρ cν * s ^ 8 * E ^ 2 * t ^ 2) := by
          gcongr
      _ = t ^ 2 * (16 * ρ ^ 4 * barrier_CL ρ cν * (p ^ 4 * s ^ 10 * E ^ 2)) := by rw [hG]; ring
      _ ≤ t ^ 2 * (16 * ρ ^ 4 * barrier_CL ρ cν * w) := by gcongr
  have t2c : q ^ 2 * G2 * (τ + T1) ^ 2 ≤ t ^ 2 * (800 * ρ ^ 6 * w) := by
    have a : (τ + T1) ^ 2 ≤ 100 * ρ ^ 2 * s ^ 10 * E ^ 2 * t ^ 2 := by
      calc (τ + T1) ^ 2 ≤ (10 * ρ * s ^ 5 * E * t) ^ 2 := pow_le_pow_left₀ (by positivity) hτT 2
        _ = 100 * ρ ^ 2 * s ^ 10 * E ^ 2 * t ^ 2 := by ring
    have m := mono 4 12 2 1 le_rfl (by norm_num) (by norm_num)
    calc q ^ 2 * G2 * (τ + T1) ^ 2 ≤ (2 * p) ^ 2 * G * (100 * ρ ^ 2 * s ^ 10 * E ^ 2 * t ^ 2) := by
          gcongr
      _ = t ^ 2 * (800 * ρ ^ 6 * (p ^ 4 * s ^ 12 * E ^ 2)) := by rw [hG]; ring
      _ ≤ t ^ 2 * (800 * ρ ^ 6 * w) := by gcongr
  have t3 : q ^ 3 * G3 * Λ ^ 2 * (τ + T1) ≤ t ^ 2 * (160 * ρ ^ 5 * barrier_CL ρ cν ^ 2 * w) := by
    have a : Λ ^ 2 * (τ + T1) ≤ 10 * ρ * barrier_CL ρ cν ^ 2 * s ^ 11 * E ^ 2 * t ^ 2 := by
      calc Λ ^ 2 * (τ + T1) ≤ (barrier_CL ρ cν * s ^ 3 * t) ^ 2 * (10 * ρ * s ^ 5 * E * t) :=
            mul_le_mul (pow_le_pow_left₀ hΛ0 hΛ 2) hτT (by positivity) (by positivity)
        _ = 10 * ρ * barrier_CL ρ cν ^ 2 * s ^ 11 * (E * t) * t ^ 2 := by ring
        _ ≤ 10 * ρ * barrier_CL ρ cν ^ 2 * s ^ 11 * E ^ 2 * t ^ 2 := by gcongr
    have m := mono 5 13 2 2 (by norm_num) (by norm_num) (by norm_num)
    calc q ^ 3 * G3 * Λ ^ 2 * (τ + T1) = q ^ 3 * G3 * (Λ ^ 2 * (τ + T1)) := by ring
      _ ≤ (2 * p) ^ 3 * G * (10 * ρ * barrier_CL ρ cν ^ 2 * s ^ 11 * E ^ 2 * t ^ 2) := by gcongr
      _ = t ^ 2 * (160 * ρ ^ 5 * barrier_CL ρ cν ^ 2 * (p ^ 5 * s ^ 13 * E ^ 2)) := by rw [hG]; ring
      _ ≤ t ^ 2 * (160 * ρ ^ 5 * barrier_CL ρ cν ^ 2 * w) := by gcongr
  have t4 : q ^ 4 * G4 * (τ + Λ + T1) ^ 4 ≤ t ^ 2 * (32 * ρ ^ 4 * c₂ ^ 4 * w) := by
    have a : (τ + Λ + T1) ^ 4 ≤ c₂ ^ 4 * s ^ 12 * E ^ 2 * t ^ 2 := by
      calc (τ + Λ + T1) ^ 4 ≤ (c₂ * s ^ 3 * t) ^ 4 := pow_le_pow_left₀ hB0 hB 4
        _ = c₂ ^ 4 * s ^ 12 * t ^ 2 * t ^ 2 := by ring
        _ ≤ c₂ ^ 4 * s ^ 12 * E ^ 2 * t ^ 2 := by gcongr
    have m := mono 6 14 2 2 (by norm_num) (by norm_num) (by norm_num)
    calc q ^ 4 * G4 * (τ + Λ + T1) ^ 4 ≤ (2 * p) ^ 4 * G * (c₂ ^ 4 * s ^ 12 * E ^ 2 * t ^ 2) := by
          gcongr
      _ = t ^ 2 * (32 * ρ ^ 4 * c₂ ^ 4 * (p ^ 6 * s ^ 14 * E ^ 2)) := by rw [hG]; ring
      _ ≤ t ^ 2 * (32 * ρ ^ 4 * c₂ ^ 4 * w) := by gcongr
  have t5 : q * G1 * (dn * (Kc * (t ^ 2) ^ 2 * (2 + dd))) ≤ t ^ 2 * (24 * ρ ^ 4 * w) := by
    have a : dn * (Kc * (t ^ 2) ^ 2 * (2 + dd)) ≤ 6 * s ^ 4 * E ^ 2 * t ^ 2 := by
      have h2 : 2 + dd ≤ 3 * s ^ 2 := by have := one_le_pow₀ (n := 2) hs; linarith
      calc dn * (Kc * (t ^ 2) ^ 2 * (2 + dd)) ≤ (2 * s ^ 2) * (Kc * (t ^ 2) ^ 2 * (3 * s ^ 2)) := by
            gcongr
        _ = 6 * s ^ 4 * (E * t) * t ^ 2 := by rw [hEdef]; ring
        _ ≤ 6 * s ^ 4 * E ^ 2 * t ^ 2 := by gcongr
    have m := mono 3 6 2 1 le_rfl (by norm_num) (by norm_num)
    calc q * G1 * (dn * (Kc * (t ^ 2) ^ 2 * (2 + dd))) ≤ (2 * p) * G * (6 * s ^ 4 * E ^ 2 * t ^ 2) := by
          gcongr
      _ = t ^ 2 * (24 * ρ ^ 4 * (p ^ 3 * s ^ 6 * E ^ 2)) := by rw [hG]; ring
      _ ≤ t ^ 2 * (24 * ρ ^ 4 * w) := by gcongr
  have t6 : q ^ 2 * G2 * (dd * (v * ee * (2 * (κ * R ^ 2 * ν) + ee))) ≤
      t ^ 2 * (8 * ρ ^ 4 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν + barrier_CE ρ cν) * w) := by
    have a : dd * (v * ee * (2 * (κ * R ^ 2 * ν) + ee)) ≤
        t ^ 2 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν * (s ^ 7 * E) + barrier_CE ρ cν * (s ^ 10 * E ^ 2)) := by
      have e : v * ee * (2 * (κ * R ^ 2 * ν) + ee) = 2 * R ^ 2 * ν * (v * κ * ee) + v * ee ^ 2 := by
        ring
      rw [e]
      have hck0 : 0 ≤ barrier_CK ρ cν := by unfold barrier_CK; positivity
      calc dd * (2 * R ^ 2 * ν * (v * κ * ee) + v * ee ^ 2)
          ≤ s ^ 2 * (2 * ρ ^ 2 * (cν * s) * (t ^ 2 * (barrier_CK ρ cν * s ^ 4 * E)) +
              t ^ 2 * (barrier_CE ρ cν * (s ^ 8 * E ^ 2))) := by
            have h1 : 2 * R ^ 2 * ν * (v * κ * ee) ≤ 2 * ρ ^ 2 * (cν * s) *
                (t ^ 2 * (barrier_CK ρ cν * s ^ 4 * E)) := by
              have hR2 : R ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hR0.le hR 2
              have h0 : 0 ≤ v * κ * ee := mul_nonneg (mul_nonneg hv0 hκ0) hee0
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR2 (by norm_num)) hν hν0
                (by positivity)) hck h0 (by positivity)
            exact mul_le_mul hd (add_le_add h1 hce) (by positivity) (by positivity)
        _ = t ^ 2 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν * (s ^ 7 * E) + barrier_CE ρ cν * (s ^ 10 * E ^ 2)) := by
            ring
    have m1 := mono 4 9 1 1 le_rfl (by norm_num) (by norm_num)
    have m2 := mono 4 12 2 1 le_rfl (by norm_num) (by norm_num)
    rw [pow_one] at m1
    have hck0 : 0 ≤ barrier_CK ρ cν := by unfold barrier_CK; positivity
    have hce0 : 0 ≤ barrier_CE ρ cν := by unfold barrier_CE; positivity
    calc q ^ 2 * G2 * (dd * (v * ee * (2 * (κ * R ^ 2 * ν) + ee)))
        ≤ (2 * p) ^ 2 * G * (t ^ 2 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν * (s ^ 7 * E) +
            barrier_CE ρ cν * (s ^ 10 * E ^ 2))) := by
          gcongr
      _ = t ^ 2 * (8 * ρ ^ 4 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν * (p ^ 4 * s ^ 9 * E) +
            barrier_CE ρ cν * (p ^ 4 * s ^ 12 * E ^ 2))) := by rw [hG]; ring
      _ ≤ t ^ 2 * (8 * ρ ^ 4 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν * w + barrier_CE ρ cν * w)) := by gcongr
      _ = t ^ 2 * (8 * ρ ^ 4 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν + barrier_CE ρ cν) * w) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP : 0 ≤ t ^ 2 * (32 * ρ ^ 4 * w) + (t ^ 2 * (48 * ρ ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * w) +
        t ^ 2 * (16 * ρ ^ 4 * barrier_CL ρ cν * w) + t ^ 2 * (800 * ρ ^ 6 * w)) +
        t ^ 2 * (160 * ρ ^ 5 * barrier_CL ρ cν ^ 2 * w) + t ^ 2 * (32 * ρ ^ 4 * c₂ ^ 4 * w) := by
      have : 0 ≤ barrier_CE ρ cν := by unfold barrier_CE; positivity
      positivity
    calc barrier_Cpm * (q * G1 * (Cube + v * dd * dn * Kc * gaussTail dd x) +
          q ^ 2 * G2 * (v * (dd * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x + Λ * Cube +
            (τ + T1) ^ 2) + q ^ 3 * G3 * Λ ^ 2 * (τ + T1) + q ^ 4 * G4 * (τ + Λ + T1) ^ 4) +
          q * G1 * (dn * (Kc * (t ^ 2) ^ 2 * (2 + dd))) +
          q ^ 2 * G2 * (dd * (v * ee * (2 * (κ * R ^ 2 * ν) + ee)))
        ≤ barrier_Cpm * (t ^ 2 * (32 * ρ ^ 4 * w) + (t ^ 2 * (48 * ρ ^ 4 * (2 * ρ ^ 4 * cν ^ 2 + barrier_CE ρ cν) * w) +
            t ^ 2 * (16 * ρ ^ 4 * barrier_CL ρ cν * w) + t ^ 2 * (800 * ρ ^ 6 * w)) +
            t ^ 2 * (160 * ρ ^ 5 * barrier_CL ρ cν ^ 2 * w) + t ^ 2 * (32 * ρ ^ 4 * c₂ ^ 4 * w)) +
          t ^ 2 * (24 * ρ ^ 4 * w) +
          t ^ 2 * (8 * ρ ^ 4 * (2 * ρ ^ 2 * cν * barrier_CK ρ cν + barrier_CE ρ cν) * w) := by
          gcongr ?_ + ?_ + ?_
          · refine mul_le_mul_of_nonneg_left ?_ hCpm
            have e : q ^ 2 * G2 * (v * (dd * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x + Λ * Cube +
                (τ + T1) ^ 2) = q ^ 2 * G2 * (v * (dd * (κ * R ^ 2 * ν + ee) ^ 2) * gaussTail dd x) +
                q ^ 2 * G2 * (Λ * Cube) + q ^ 2 * G2 * (τ + T1) ^ 2 := by ring
            rw [e]; have := add_le_add (add_le_add t2a t2b) t2c; linarith
      _ = t ^ 2 * (barrier_KD ρ cν * w) := by simp only [barrier_KD, hc₂]; ring
  · have m := mono 6 14 2 2 (by norm_num) (by norm_num) (by norm_num)
    have hce0 : 0 ≤ barrier_CE ρ cν := by unfold barrier_CE; positivity
    have a : (q * G1) ^ 2 ≤ (2 * p * G) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul hq hG1 hG10 (by positivity)) 2
    have b : dd * (v * ee ^ 2) ≤ s ^ 2 * (t ^ 2 * (barrier_CE ρ cν * (s ^ 8 * E ^ 2))) :=
      mul_le_mul hd hce (by positivity) (by positivity)
    calc 2 * (q * G1) ^ 2 * (dd * (v * ee ^ 2))
        ≤ 2 * (2 * p * G) ^ 2 * (s ^ 2 * (t ^ 2 * (barrier_CE ρ cν * (s ^ 8 * E ^ 2)))) := by gcongr
      _ = t ^ 2 * (32 * ρ ^ 8 * barrier_CE ρ cν * (p ^ 6 * s ^ 14 * E ^ 2)) := by rw [hG]; ring
      _ ≤ t ^ 2 * (32 * ρ ^ 8 * barrier_CE ρ cν * w) := by gcongr
      _ = t ^ 2 * (barrier_KC ρ cν * w) := by unfold barrier_KC; ring
  · have m := mono 8 16 2 2 (by norm_num) (by norm_num) (by norm_num)
    have hX0 : 0 ≤ q * G1 * (τ + T1) + q ^ 2 * G2 * (τ + Λ + T1) ^ 2 := by positivity
    have hX : q * G1 * (τ + T1) + q ^ 2 * G2 * (τ + Λ + T1) ^ 2 ≤
        t * ((40 * ρ ^ 5 + 8 * ρ ^ 4 * c₂ ^ 2) * (p ^ 4 * s ^ 8 * E)) := by
      have a : q * G1 * (τ + T1) ≤ (2 * p) * G * (10 * ρ * s ^ 5 * E * t) :=
        mul_le_mul (mul_le_mul hq hG1 hG10 (by positivity)) hτT (by positivity) (by positivity)
      have b : q ^ 2 * G2 * (τ + Λ + T1) ^ 2 ≤ (2 * p) ^ 2 * G * (c₂ * s ^ 3 * t) ^ 2 :=
        mul_le_mul (mul_le_mul hq2 hG2 hG20 (by positivity)) (pow_le_pow_left₀ hB0 hB 2)
          (by positivity) (by positivity)
      have hp34 : p ^ 3 ≤ p ^ 4 := pow_le_pow_right₀ hp (by norm_num)
      have hs78 : s ^ 7 ≤ s ^ 8 := pow_le_pow_right₀ hs (by norm_num)
      have c1 : (2 * p) * G * (10 * ρ * s ^ 5 * E * t) ≤ t * (40 * ρ ^ 5 * (p ^ 4 * s ^ 8 * E)) := by
        calc (2 * p) * G * (10 * ρ * s ^ 5 * E * t) = t * (40 * ρ ^ 5 * (p ^ 3 * s ^ 7 * E)) := by
              rw [hG]; ring
          _ ≤ t * (40 * ρ ^ 5 * (p ^ 4 * s ^ 8 * E)) := by gcongr
      have c2 : (2 * p) ^ 2 * G * (c₂ * s ^ 3 * t) ^ 2 ≤ t * (8 * ρ ^ 4 * c₂ ^ 2 * (p ^ 4 * s ^ 8 * E)) := by
        calc (2 * p) ^ 2 * G * (c₂ * s ^ 3 * t) ^ 2 = 8 * ρ ^ 4 * c₂ ^ 2 * p ^ 4 * s ^ 8 * (t * t) := by
              rw [hG]; ring
          _ ≤ 8 * ρ ^ 4 * c₂ ^ 2 * p ^ 4 * s ^ 8 * (t * E) := by gcongr
          _ = t * (8 * ρ ^ 4 * c₂ ^ 2 * (p ^ 4 * s ^ 8 * E)) := by ring
      have e : t * ((40 * ρ ^ 5 + 8 * ρ ^ 4 * c₂ ^ 2) * (p ^ 4 * s ^ 8 * E)) =
          t * (40 * ρ ^ 5 * (p ^ 4 * s ^ 8 * E)) + t * (8 * ρ ^ 4 * c₂ ^ 2 * (p ^ 4 * s ^ 8 * E)) := by
        ring
      linarith
    calc (2 * (barrier_Cpt * (q * G1 * (τ + T1) + q ^ 2 * G2 * (τ + Λ + T1) ^ 2))) ^ 2
        ≤ (2 * (barrier_Cpt * (t * ((40 * ρ ^ 5 + 8 * ρ ^ 4 * c₂ ^ 2) * (p ^ 4 * s ^ 8 * E))))) ^ 2 := by
          gcongr
      _ = t ^ 2 * (4 * barrier_Cpt ^ 2 * (40 * ρ ^ 5 + 8 * ρ ^ 4 * c₂ ^ 2) ^ 2 * (p ^ 8 * s ^ 16 * E ^ 2)) := by
          ring
      _ ≤ t ^ 2 * (4 * barrier_Cpt ^ 2 * (40 * ρ ^ 5 + 8 * ρ ^ 4 * c₂ ^ 2) ^ 2 * w) := by gcongr
      _ = t ^ 2 * (barrier_KQ ρ cν * w) := by unfold barrier_KQ; rw [hc₂]
  · have m := mono 1 3 1 1 le_rfl (by norm_num) (by norm_num)
    rw [pow_one, pow_one] at m
    calc 2 * (2 * p) * (τ + Λ + T1) ≤ 2 * (2 * p) * (c₂ * s ^ 3 * t) := by gcongr
      _ = 4 * c₂ * (p * s ^ 3 * t) := by ring
      _ ≤ 4 * c₂ * (p * s ^ 3 * E) := by gcongr
      _ ≤ 4 * c₂ * w := by gcongr
  · have m := mono 1 3 1 1 le_rfl (by norm_num) (by norm_num)
    rw [pow_one, pow_one] at m
    calc 4 * p * (τ + ε₁) ≤ 4 * p * (10 * ρ * s ^ 3 * E) := by gcongr
      _ = 40 * ρ * (p * s ^ 3 * E) := by ring
      _ ≤ 40 * ρ * w := by gcongr

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)
/-- The radius envelope `ρ = (4L₁e^{2H₀} + 1/(4L₁) + 1)²`. -/
def Barrier_Ctx.rho : ℝ := (4 * C.L1 * Real.exp (2 * C.H0) + 1 / (4 * C.L1) + 1) ^ 2
/-- The grid facts used for the asymptotics. -/
structure Barrier_Ctx.Grd (C : Barrier_Ctx l n Ωs) : Prop where
  hL1 : 0 < C.L1
  hH0 : 0 ≤ C.H0
  hCq : 0 ≤ C.Cq
  hγ0 : 0 < C.γ
  hγ1 : C.γ ≤ 1
  hw : ∀ y, 0 < C.w y ∧ C.Ng⁻¹ ≤ C.w y
  hNg : 1 ≤ C.Ng
  hAF : 0 ≤ C.AF
  hmesh : C.g.MeshCond C.Ng (2 * C.AF + 10)
  hx1 : 1 ≤ C.x
  hx2 : C.x ^ 2 ≤ C.Ng
  hl : (l : ℝ) ^ 2 ≤ C.Ng
  htr : truncCap (Fintype.card (Site l)) n C.Ng (C.AF + 4) ≤ C.x
  hT : gridTime C.g n - gridTime C.g C.k₀ ≤ 2
  hp2 : 2 ≤ C.p

section
variable {C}
omit [NeZero l] in private theorem Barrier_Ctx.Grd.Δ_le_mesh {k : ℕ} (hk : k < n) : C.Δ k ≤ C.g.mesh := by
  unfold Δ s; rw [bar_gridTime_of_le C.g hk.le, bar_gridTime_of_le C.g (by omega : k + 1 ≤ n)]
  unfold GridNodes.mesh
  exact le_ciSup (f := fun k : Fin n => C.g.time k.succ - C.g.time k.castSucc)
    (Set.finite_range _).bddAbove ⟨k, hk⟩
private theorem Barrier_Ctx.Grd.mesh_le_one (G : C.Grd) : C.g.mesh ≤ 1 := by
  refine G.hmesh.trans ?_; exact Real.rpow_le_one_of_one_le_of_nonpos G.hNg (by linarith [G.hAF])
private theorem Barrier_Ctx.Grd.Δ_le_one (G : C.Grd) (k : ℕ) : C.Δ k ≤ 1 := by
  rcases lt_or_ge k n with hk | hk
  · exact (Δ_le_mesh hk).trans G.mesh_le_one
  · rw [C.Δ_eq_zero hk]; norm_num
private theorem Barrier_Ctx.Grd.K_ge (G : C.Grd) : 1 ≤ C.K := Real.one_le_rpow G.hNg G.hAF
private theorem Barrier_Ctx.Grd.mesh_bound (G : C.Grd) {k : ℕ} (hk : k < n) :
    Real.sqrt C.Ng ^ 10 * (C.K * Real.sqrt (C.Δ k)) ≤ 1 := by
  have hN : 0 < C.Ng := by linarith [G.hNg]
  have hΔ0 : 0 ≤ C.Δ k := Hyp.Δ_nonneg (C := C) k
  have hΔ : C.Δ k ≤ C.Ng ^ (-(2 * C.AF + 10)) := (Δ_le_mesh hk).trans G.hmesh
  have h1 : C.Ng ^ 10 * C.K ^ 2 * C.Ng ^ (-(2 * C.AF + 10)) = 1 := by
    unfold K
    rw [← Real.rpow_natCast C.Ng 10, ← Real.rpow_natCast (C.Ng ^ C.AF) 2, ← Real.rpow_mul hN.le,
      ← Real.rpow_add hN, ← Real.rpow_add hN]
    norm_num; ring_nf; exact Real.rpow_zero _
  have h2 : (Real.sqrt C.Ng ^ 10 * (C.K * Real.sqrt (C.Δ k))) ^ 2 ≤ 1 := by
    have e : (Real.sqrt C.Ng ^ 10 * (C.K * Real.sqrt (C.Δ k))) ^ 2 =
        C.Ng ^ 10 * C.K ^ 2 * C.Δ k := by
      rw [mul_pow, mul_pow, ← pow_mul, Real.sq_sqrt hΔ0,
        show 10 * 2 = 2 * 10 by rfl, pow_mul, Real.sq_sqrt hN.le]
      ring
    rw [e, ← h1]; gcongr
  have h0 : 0 ≤ Real.sqrt C.Ng ^ 10 * (C.K * Real.sqrt (C.Δ k)) := by have := G.K_ge; positivity
  nlinarith
private theorem Barrier_Ctx.Grd.dd_eq : C.dd = (l : ℝ) ^ 2 := by
  unfold dd; rw [show Fintype.card (Site l) = l ^ 2 by
    simp [Site, Fintype.card_prod, ZMod.card, sq]]
  push_cast; ring
private theorem Barrier_Ctx.Grd.dn_eq : C.dn = 2 * C.dd := by unfold dn dd; rw [Fintype.card_sum]; push_cast; ring
private theorem Barrier_Ctx.Grd.dd_ge : 1 ≤ C.dd := by
  rw [dd_eq]; have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  nlinarith
private theorem Barrier_Ctx.Grd.dd_le (G : C.Grd) : C.dd ≤ Real.sqrt C.Ng ^ 2 := by
  rw [dd_eq, Real.sq_sqrt (by linarith [G.hNg])]; exact G.hl
private theorem Barrier_Ctx.Grd.x_le (G : C.Grd) : C.x ≤ Real.sqrt C.Ng := Real.le_sqrt_of_sq_le G.hx2
private theorem Barrier_Ctx.Grd.R_le (G : C.Grd) (k : ℕ) : C.R k ≤ C.rho := by
  have h1 : C.R k ≤ 4 * C.L1 * Real.exp (2 * C.H0) :=
    C.R_le G.hL1 G.hH0 (by have := bar_gridTime_le_n C.g k; have := G.hT; simp only [s]; linarith)
  have h0 : 0 ≤ 1 / (4 * C.L1) := by have := G.hL1; positivity
  have hp : 0 ≤ 4 * C.L1 * Real.exp (2 * C.H0) := by have := G.hL1; positivity
  have hb : 1 ≤ 4 * C.L1 * Real.exp (2 * C.H0) + 1 / (4 * C.L1) + 1 := (by linarith); unfold rho
  calc C.R k ≤ 4 * C.L1 * Real.exp (2 * C.H0) + 1 / (4 * C.L1) + 1 := by linarith
    _ ≤ (4 * C.L1 * Real.exp (2 * C.H0) + 1 / (4 * C.L1) + 1) ^ 2 := by nlinarith
private theorem Barrier_Ctx.Grd.rho_ge (G : C.Grd) : 1 ≤ C.rho := by
  unfold rho; have := G.hL1; have : 0 < Real.exp (2 * C.H0) := Real.exp_pos _
  have h : 1 ≤ 4 * C.L1 * Real.exp (2 * C.H0) + 1 / (4 * C.L1) + 1 := by
    have : 0 ≤ 4 * C.L1 * Real.exp (2 * C.H0) := by positivity
    have : 0 ≤ 1 / (4 * C.L1) := (by positivity); linarith
  nlinarith
private theorem Barrier_Ctx.Grd.inv_R_le (G : C.Grd) {k : ℕ} (hk : C.k₀ ≤ k) : 1 / C.R k ≤ Real.sqrt C.rho := by
  have hR := C.R_ge G.hL1 G.hH0 hk; unfold rho; rw [Real.sqrt_sq (by have := G.hL1; positivity)]
  have : 1 / C.R k ≤ 1 / (4 * C.L1) := by gcongr; have := G.hL1; positivity
  have : 0 ≤ 4 * C.L1 * Real.exp (2 * C.H0) := (by have := G.hL1; positivity); linarith
private theorem Barrier_Ctx.Grd.gT_bound (G : C.Grd) : C.K * gaussTail C.dd C.x * Real.sqrt C.Ng ^ 8 ≤ 3 := by
  have hN : 0 < C.Ng := by linarith [G.hNg]
  have hlogN : 0 ≤ Real.log C.Ng := Real.log_nonneg G.hNg
  have hlog2 : 0 ≤ Real.log (2 * (n : ℝ) * (Fintype.card (Site l) : ℝ)) := by
    rw [show (2 * (n : ℝ) * (Fintype.card (Site l) : ℝ)) =
      ((2 * n * Fintype.card (Site l) : ℕ) : ℝ) by push_cast; ring]
    exact Real.log_natCast_nonneg _
  set a := 2 * Real.log (2 * (n : ℝ) * (Fintype.card (Site l) : ℝ)) +
    2 * (C.AF + 4 + 2) * Real.log C.Ng with ha
  have ha0 : 0 ≤ a := (by have := G.hAF; positivity); have hax : a ≤ C.x ^ 2 := by
    have h := G.htr; unfold truncCap at h; have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt ha0] at this
  have hexp : Real.exp (-C.x ^ 2 / 2) ≤ C.Ng ^ (-(C.AF + 6)) := by
    rw [Real.rpow_def_of_pos hN]; refine Real.exp_le_exp.2 ?_
    have : (C.AF + 6) * Real.log C.Ng ≤ C.x ^ 2 / 2 := by
      have : 2 * (C.AF + 4 + 2) * Real.log C.Ng ≤ a := (by linarith); linarith
    linarith
  have hK6 : C.K * C.Ng ^ (-(C.AF + 6)) = (C.Ng ^ 6)⁻¹ := by
    unfold K
    rw [← Real.rpow_add hN, show C.AF + -(C.AF + 6) = -(6 : ℝ) by ring, Real.rpow_neg hN.le]
    norm_cast
  have hdd := G.dd_le; rw [Real.sq_sqrt hN.le] at hdd; have hx := G.x_le
  have hsN : Real.sqrt C.Ng ≤ C.Ng := by rw [Real.sqrt_le_left hN.le]; nlinarith [G.hNg]
  have hdx : C.dd * (C.x + 1 + C.dd) ≤ 3 * C.Ng ^ 2 := by
    have := dd_ge (C := C); have h1 : C.x + 1 + C.dd ≤ 3 * C.Ng := by linarith [G.hNg]
    calc C.dd * (C.x + 1 + C.dd) ≤ C.Ng * (3 * C.Ng) := by
          gcongr
          · linarith [G.hx1]
      _ = 3 * C.Ng ^ 2 := by ring
  have hs8 : Real.sqrt C.Ng ^ 8 = C.Ng ^ 4 := by
    rw [show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hN.le]
  unfold gaussTail; rw [hs8]; have hK0 : 0 ≤ C.K := by have := G.K_ge; linarith
  calc C.K * (C.dd * (C.x + 1 + C.dd) * Real.exp (-C.x ^ 2 / 2)) * C.Ng ^ 4
      ≤ C.K * (3 * C.Ng ^ 2 * C.Ng ^ (-(C.AF + 6))) * C.Ng ^ 4 := by gcongr
    _ = 3 * C.Ng ^ 6 * (C.K * C.Ng ^ (-(C.AF + 6))) := by ring
    _ = 3 := by rw [hK6]; field_simp
private theorem Barrier_Ctx.Grd.κ_bound (G : C.Grd) (k : ℕ) : C.v k * C.κ k ^ 2 ≤ 2 * C.Δ k := by
  have hβ : 0 < C.β (k + 1) := bar_remVar_pos G.hγ0 (C.s (k + 1))
  have h := (C.v_div_le G.hγ0 (G.Δ_le_one k)).2; unfold κ
  rw [inv_pow, Real.sq_sqrt hβ.le, ← div_eq_mul_inv]; exact h
private theorem Barrier_Ctx.Grd.ν_bound (G : C.Grd) : C.ν ≤ Real.sqrt (2 * C.Cq) * Real.sqrt C.Ng := by
  unfold ν; rw [Real.sqrt_mul (by have := G.hCq; positivity)]
private theorem Barrier_Ctx.Grd.G_bound (G : C.Grd) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) {k : ℕ}
    (hk : C.k₀ ≤ k) {m : ℕ} (hm4 : m ≤ 4) : (∑ u, |T.c u|) * C.R k ^ (T.q C.p - m) / C.tA T k ≤
    2 * Real.sqrt C.Ng ^ 2 * C.rho ^ 4 * (C.p : ℝ) ^ 2 := by
  have hN : 0 < C.Ng := by linarith [G.hNg]
  have hR : 0 < C.R k := C.R_pos G.hL1 k
  set b := Real.sqrt C.rho with hb
  have hrho : C.rho = b ^ 2 := by rw [hb, Real.sq_sqrt (by linarith [G.rho_ge])]
  have hb1 : 1 ≤ b := by rw [hb]; exact Real.one_le_sqrt.2 G.rho_ge
  have hRb : C.R k ≤ b := by
    have h1 : C.R k ≤ 4 * C.L1 * Real.exp (2 * C.H0) :=
      C.R_le G.hL1 G.hH0 (by have := bar_gridTime_le_n C.g k; have := G.hT; simp only [s]; linarith)
    rw [hb]; unfold rho; rw [Real.sqrt_sq (by have := G.hL1; positivity)]
    have : 0 ≤ 1 / (4 * C.L1) := (by have := G.hL1; positivity); linarith
  have hRi : (C.R k)⁻¹ ≤ b := by rw [← one_div]; exact G.inv_R_le hk
  have hRim : ((C.R k) ^ m)⁻¹ ≤ b ^ 4 := by
    rw [← inv_pow]
    calc (C.R k)⁻¹ ^ m ≤ b ^ m := pow_le_pow_left₀ (by positivity) hRi m
      _ ≤ b ^ 4 := pow_le_pow_right₀ hb1 hm4
  have hb48 : b ^ 4 ≤ C.rho ^ 4 := by
    rw [hrho, ← pow_mul]; exact pow_le_pow_right₀ hb1 (by norm_num)
  have hsN : Real.sqrt C.Ng ^ 2 = C.Ng := Real.sq_sqrt hN.le
  have hp1 : (1 : ℝ) ≤ C.p := by exact_mod_cast (by linarith [G.hp2] : 1 ≤ C.p)
  have hrho0 : 0 ≤ C.rho := by linarith [G.rho_ge]
  cases T with
  | none =>
    simp only [Barrier_Test.c, Barrier_Test.q, tA, Barrier_Test.A, abs_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hm : m ≤ 2 * C.p := by have := G.hp2; omega
    rw [pow_sub₀ _ hR.ne' hm]
    have e : (Fintype.card (Site l ⊕ Site l) : ℝ) * (C.R k ^ (2 * C.p) * (C.R k ^ m)⁻¹) /
        C.R k ^ (2 * C.p) = C.dn * (C.R k ^ m)⁻¹ := by
      unfold dn; field_simp
    rw [e, dn_eq]
    have hdd := G.dd_le
    have := dd_ge (C := C)
    calc 2 * C.dd * (C.R k ^ m)⁻¹ ≤ 2 * Real.sqrt C.Ng ^ 2 * C.rho ^ 4 := by
          have := hRim.trans hb48; gcongr
      _ ≤ 2 * Real.sqrt C.Ng ^ 2 * C.rho ^ 4 * (C.p : ℝ) ^ 2 := by
          refine le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp1)
  | some vj =>
    obtain ⟨-, hj⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hT)
    obtain ⟨hj2, hjp⟩ := Finset.mem_Icc.1 hj
    simp only [Barrier_Test.c, Barrier_Test.q, tA, Barrier_Test.A]
    have hsum : ∑ u, |(Pi.single vj.1 (1 : ℝ) : Site l ⊕ Site l → ℝ) u| = 1 := by
      rw [Finset.sum_eq_single vj.1 (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [hsum, one_mul]
    unfold Aj
    have hm : m ≤ 2 * vj.2 := by omega
    have hm2 : 2 ≤ 2 * vj.2 := by omega
    have e1 : C.R k ^ (2 * vj.2 - 2) = C.R k ^ (2 * vj.2) * (C.R k ^ 2)⁻¹ := pow_sub₀ _ hR.ne' hm2
    rw [pow_sub₀ _ hR.ne' hm, e1]
    have hw := G.hw (pairOf vj.1)
    have hmx : 1 ≤ max 1 C.K1 := le_max_left _ _
    have hj1 : (1 : ℝ) ≤ vj.2 := by exact_mod_cast (by omega : 1 ≤ vj.2)
    have hjr : 0 < (vj.2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hjr' : ((vj.2 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ ≤ (C.p : ℝ) ^ 2 := by
      rw [← Real.rpow_neg (by linarith), neg_neg]
      calc (vj.2 : ℝ) ^ (3 / 2 : ℝ) ≤ (vj.2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num)
        _ = (vj.2 : ℝ) ^ 2 := by norm_cast
        _ ≤ (C.p : ℝ) ^ 2 := by have : (vj.2 : ℝ) ≤ C.p := (by exact_mod_cast hjp); gcongr
    have hwi : (C.w (pairOf vj.1))⁻¹ ≤ C.Ng := by
      have := hw.2; rw [inv_le_comm₀ hw.1 hN]; exact this
    have e : C.R k ^ (2 * vj.2) * (C.R k ^ m)⁻¹ / (32 * max 1 C.K1 * C.w (pairOf vj.1) *
        (C.R k ^ (2 * vj.2) * (C.R k ^ 2)⁻¹) * (vj.2 : ℝ) ^ (-(3 / 2 : ℝ))) =
        C.R k ^ 2 * (C.R k ^ m)⁻¹ * (C.w (pairOf vj.1))⁻¹ *
          ((vj.2 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ * (32 * max 1 C.K1)⁻¹ := by
      field_simp
    rw [e, hsN]
    have h32 : (32 * max 1 C.K1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hR2 : C.R k ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hR.le hRb 2
    have hb6 : b ^ 2 * b ^ 4 ≤ C.rho ^ 4 := by
      rw [← pow_add, hrho, ← pow_mul]; exact pow_le_pow_right₀ hb1 (by norm_num)
    calc C.R k ^ 2 * (C.R k ^ m)⁻¹ * (C.w (pairOf vj.1))⁻¹ * ((vj.2 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ *
          (32 * max 1 C.K1)⁻¹ ≤ b ^ 2 * b ^ 4 * C.Ng * (C.p : ℝ) ^ 2 * 1 := by
          have := inv_nonneg.2 hw.1.le
          gcongr
      _ ≤ C.rho ^ 4 * C.Ng * (C.p : ℝ) ^ 2 * 1 := by gcongr
      _ ≤ 2 * C.Ng * C.rho ^ 4 * (C.p : ℝ) ^ 2 := by
          have : 0 ≤ C.rho ^ 4 * C.Ng * (C.p : ℝ) ^ 2 := (by positivity); linarith
private theorem Barrier_Ctx.Grd.tA_pos' (G : C.Grd) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) (k : ℕ) : 0 < C.tA T k := by
  have hR := C.R_pos G.hL1 k
  cases T with
  | none => exact pow_pos hR _
  | some vj =>
    obtain ⟨-, hj⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hT)
    exact bar_Aj_pos _ (fun y => (G.hw y).1) hR (by linarith [(Finset.mem_Icc.1 hj).1]) _
set_option maxHeartbeats 1000000 in
/-- The asymptotic bounds of one step `k₀ ≤ k < n` for a test, with `w = 32/p`. -/
private theorem Barrier_Ctx.Grd.asym (G : C.Grd) (hp5 : (C.p : ℝ) ^ 5 ≤ 32 * Real.sqrt C.Ng) (hp32 : 32 ≤ (C.p :
    ℝ)) {T : Barrier_Test l} (hT : T ∈ barrier_Tests l C.p) {k : ℕ} (hk0 : C.k₀ ≤ k) (hkn : k <
    n) : C.eD T k ≤ C.Δ k * (barrier_KD C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) ∧ C.cL T k ≤
    C.Δ k * (4 * C.Vn ^ 2 + barrier_KC C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) ∧ (2 *
    C.Bq T k) ^ 2 ≤ C.Δ k * (barrier_KQ C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) ∧ 2 * (2 *
    (C.p : ℝ)) * (C.tau k + C.Λb k + C.dn * C.K * (C.v k * C.x ^ 2 + (Real.sqrt (C.v k) *
    C.x) ^ 3)) ≤ 4 * barrier_C2 C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p) ∧ 4 * (C.p : ℝ) *
    (C.tau k + C.e1 k) ≤ 40 * C.rho * (32 / C.p) := by
  have hN : 0 < C.Ng := by linarith [G.hNg]
  set sN := Real.sqrt C.Ng with hsN
  have hs : 1 ≤ sN := Real.one_le_sqrt.2 G.hNg
  have hΔ0 : 0 ≤ C.Δ k := Hyp.Δ_nonneg (C := C) k
  set t := Real.sqrt (C.Δ k) with htd
  have ht2 : t ^ 2 = C.Δ k := Real.sq_sqrt hΔ0
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := Real.sqrt_le_one.2 (G.Δ_le_one k) |>.trans_eq' rfl
  have hE := G.mesh_bound hkn
  have hE' : C.K * t * sN ^ 10 ≤ 1 := by linarith [hE, show C.K * t * sN ^ 10 = sN ^ 10 * (C.K * t) by ring]
  have hv0 : 0 ≤ C.v k := bar_stepVarN_nonneg C.g G.hγ0.le k
  have hv : C.v k ≤ t ^ 2 := by rw [ht2]; exact bar_stepVarN_le C.g G.hγ0.le G.hγ1 k
  have hκ0 : 0 ≤ C.κ k := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hκ : C.v k * C.κ k ^ 2 ≤ 2 * t ^ 2 := by rw [ht2]; exact G.κ_bound k
  have hν0 : 0 ≤ C.ν := Real.sqrt_nonneg _
  have hcν : 0 ≤ Real.sqrt (2 * C.Cq) := Real.sqrt_nonneg _
  have hR0 := C.R_pos G.hL1 k
  have hRρ := G.R_le k
  have hρ1 := G.rho_ge
  obtain ⟨hτ, hε, hT1, hτε, hε₂, hΛ⟩ := bar_prim (dn := C.dn) hs G.K_ge ht0 ht1 hE' dd_ge G.dd_le
    dn_eq G.hx1 G.x_le hR0 hRρ hρ1 hv0 hv hκ0 hκ hν0 G.ν_bound
  have htau : C.tau k = barrier_Tau C.dn C.dd C.K (t ^ 2) (C.R k) := by rw [ht2]; rfl
  have he1 : C.e1 k = barrier_E1 C.dn C.K (C.v k) C.x := rfl
  have hΛb : C.Λb k = Real.sqrt (C.v k) * barrier_Lam (C.κ k) (C.R k)
      (barrier_Tau C.dn C.dd C.K (t ^ 2) (C.R k)) (barrier_E1 C.dn C.K (C.v k) C.x) C.ν C.dd *
      (Real.sqrt C.dd * C.x) := by rw [ht2]; rfl
  have hee : C.ee k = barrier_E1 C.dn C.K (C.v k) C.x + C.κ k *
      barrier_E2 (barrier_Tau C.dn C.dd C.K (t ^ 2) (C.R k)) (barrier_E1 C.dn C.K (C.v k) C.x) C.ν (C.R k) := by
    rw [ht2]; rfl
  have hp1 : (1 : ℝ) ≤ C.p := by linarith
  have hp0 : (0 : ℝ) < C.p := by linarith
  have hw0 : (0 : ℝ) ≤ 32 / C.p := by positivity
  have hw1 : 32 / (C.p : ℝ) ≤ 1 := by rw [div_le_one hp0]; exact hp32
  have hpw : (C.p : ℝ) ^ 4 ≤ 32 / C.p * sN := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
    calc (C.p : ℝ) ^ 4 * C.p = (C.p : ℝ) ^ 5 := by ring
      _ ≤ 32 * sN := hp5
  have hA := G.tA_pos' hT k
  have hsc : 0 ≤ ∑ u, |T.c u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hτ0 : 0 ≤ barrier_Tau C.dn C.dd C.K (t ^ 2) (C.R k) := by
    have := G.K_ge; have := dd_ge (C := C); rw [dn_eq]; unfold barrier_Tau; positivity
  have hε0 : 0 ≤ barrier_E1 C.dn C.K (C.v k) C.x := by
    have := G.K_ge; have := dd_ge (C := C); have := G.hx1; rw [dn_eq]; unfold barrier_E1; positivity
  have hε₂0 : 0 ≤ barrier_E2 (barrier_Tau C.dn C.dd C.K (t ^ 2) (C.R k)) (barrier_E1 C.dn C.K (C.v k) C.x) C.ν
      (C.R k) := by unfold barrier_E2; positivity
  have hΛ0 : 0 ≤ Real.sqrt (C.v k) * barrier_Lam (C.κ k) (C.R k) (barrier_Tau C.dn C.dd C.K
      (t ^ 2) (C.R k)) (barrier_E1 C.dn C.K (C.v k) C.x) C.ν C.dd * (Real.sqrt C.dd * C.x) := by
    have := G.hx1
    unfold barrier_Lam
    have : 0 ≤ C.κ k * (C.R k + barrier_Tau C.dn C.dd C.K (t ^ 2) (C.R k) +
      barrier_E1 C.dn C.K (C.v k) C.x) ^ 2 * C.ν := by positivity
    positivity
  have hg0 : 0 ≤ gaussTail C.dd C.x := by
    have := G.hx1; have := dd_ge (C := C); unfold gaussTail; positivity
  have hq : ((T.q C.p : ℕ) : ℝ) ≤ 2 * C.p := C.q_le hT
  obtain ⟨h1, h2, h3, h4, h5⟩ := bar_errs (q := T.q C.p) (sc := ∑ u, |T.c u|) (A := C.tA T k)
    hs hp1 hw0 hw1 hpw G.K_ge ht0 hE dd_ge G.dd_le dn_eq G.hx1 G.x_le hR0 hRρ hρ1 hv0 hv hκ0 hκ
    hν0 G.ν_bound hcν hg0 G.gT_bound hτ0 hτ hε0 hε hT1 hτε hε₂0 hε₂ hΛ0 hΛ hsc hA hq
    (G.G_bound hT hk0 (by norm_num)) (G.G_bound hT hk0 (by norm_num))
    (G.G_bound hT hk0 (by norm_num)) (G.G_bound hT hk0 (by norm_num))
  rw [ht2] at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, h3, h4, h5⟩
  · unfold eD; refine max_le h1 ?_; have : 0 ≤ barrier_KD C.rho (Real.sqrt (2 * C.Cq)) := by
      have h : 0 ≤ barrier_Cpm := (Classical.choose_spec polyStep_mean).1.le
      have h' : 0 ≤ C.rho := by linarith
      unfold barrier_KD barrier_CL barrier_C2 barrier_CK barrier_CE; positivity
    positivity
  · unfold cL
    have e : C.Δ k * (4 * C.Vn ^ 2 + barrier_KC C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) =
        4 * C.Δ k * C.Vn ^ 2 + C.Δ k * (barrier_KC C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) := by ring
    rw [e]; exact add_le_add (le_refl _) h2
end

end

private theorem bar_rpow_y {M χ s : ℝ} (hM : 0 ≤ M) (hχ : 0 < χ) :
    M ^ s = (M ^ (χ / 10)) ^ (10 * s / χ) := by
  rw [← Real.rpow_mul hM]; congr 1; field_simp
open Filter in
/-- The numerical facts for large `M`: `M ≥ 1`, `M^{χ/10} ≥ P_c`, the logarithmic condition of the
trace test, `8M^{C_*} ≤ e^{M^{χ/10}}`, and the union bound against `M^{−D}`. -/
private theorem bar_events {χ Cdim D Pc c : ℝ} (hχ : 0 < χ) (hc : 0 < c) : ∀ᶠ M : ℝ in atTop, 1 ≤
    M ∧ Pc ≤ M ^ (χ / 10) ∧ (2 + |Cdim| * Real.log M) ^ 3 ≤ M ^ (χ / 10) ∧ 8 * M ^ Cdim ≤
    Real.exp (M ^ (χ / 10)) ∧ M ^ D * ((2 * M ^ Cdim * M ^ (χ / 10) + 1) * (4 * Real.exp (-(c *
    M ^ (χ / 10))))) ≤ 1 := by
  have hy : Tendsto (fun M : ℝ => M ^ (χ / 10)) atTop atTop := tendsto_rpow_atTop (by positivity)
  have E1 : ∀ᶠ M : ℝ in atTop, 1 ≤ M := eventually_ge_atTop 1
  have E2 : ∀ᶠ M : ℝ in atTop, Pc ≤ M ^ (χ / 10) := hy.eventually_ge_atTop Pc
  have hε : (0 : ℝ) < 1 / (2 * (|Cdim| + 1)) := by positivity
  have E3a := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < χ / 30)).bound hε
  have E3b : ∀ᶠ M : ℝ in atTop, 4 ≤ M ^ (χ / 30) :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < χ / 30)).eventually_ge_atTop 4
  have T4 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * Cdim / χ) 1 one_pos).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have T5a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * D / χ + 10 * Cdim / χ + 1) c
    hc).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have T5b := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * D / χ) c hc).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have E4 := hy.eventually T4
  have E5a := hy.eventually T5a
  have E5b := hy.eventually T5b
  filter_upwards [E1, E2, E3a, E3b, E4, E5a, E5b] with M h1 h2 h3a h3b h4 h5a h5b
  have hM0 : 0 ≤ M := by linarith
  have hMp : 0 < M := by linarith
  set y := M ^ (χ / 10) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hMp _
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · have hlog : 0 ≤ Real.log M := Real.log_nonneg h1
    have hz0 : 0 ≤ M ^ (χ / 30) := Real.rpow_nonneg hM0 _
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hz0] at h3a
    have hb : 2 + |Cdim| * Real.log M ≤ M ^ (χ / 30) := by
      have : |Cdim| * Real.log M ≤ |Cdim| * (1 / (2 * (|Cdim| + 1)) * M ^ (χ / 30)) :=
        mul_le_mul_of_nonneg_left h3a (abs_nonneg _)
      have h' : |Cdim| * (1 / (2 * (|Cdim| + 1)) * M ^ (χ / 30)) ≤ M ^ (χ / 30) / 2 := by
        rw [← mul_assoc, show |Cdim| * (1 / (2 * (|Cdim| + 1))) = |Cdim| / (2 * (|Cdim| + 1)) by ring]
        have : |Cdim| / (2 * (|Cdim| + 1)) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith [abs_nonneg Cdim]
        calc |Cdim| / (2 * (|Cdim| + 1)) * M ^ (χ / 30) ≤ 1 / 2 * M ^ (χ / 30) := by gcongr
          _ = M ^ (χ / 30) / 2 := by ring
      linarith
    have h0 : 0 ≤ 2 + |Cdim| * Real.log M := by positivity
    calc (2 + |Cdim| * Real.log M) ^ 3 ≤ (M ^ (χ / 30)) ^ 3 := pow_le_pow_left₀ h0 hb 3
      _ = M ^ (χ / 10) := by rw [← Real.rpow_mul_natCast hM0]; congr 1; push_cast; ring
  · rw [← bar_rpow_y hM0 hχ] at h4
    have he : Real.exp (-1 * y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos y
    calc 8 * M ^ Cdim = 8 * (M ^ Cdim * Real.exp (-1 * y)) * Real.exp y := by
          rw [mul_assoc 8, mul_assoc, he, mul_one]
      _ ≤ 8 * (1 / 8) * Real.exp y := by gcongr
      _ = Real.exp y := by ring
  · have eD : M ^ D = y ^ (10 * D / χ) := bar_rpow_y hM0 hχ
    have eC : M ^ Cdim = y ^ (10 * Cdim / χ) := bar_rpow_y hM0 hχ
    have ea : y ^ (10 * D / χ + 10 * Cdim / χ + 1) = M ^ D * M ^ Cdim * y := by
      rw [eD, eC, Real.rpow_add hy0, Real.rpow_add hy0, Real.rpow_one]
    rw [ea] at h5a; rw [← eD] at h5b
    have e : M ^ D * ((2 * M ^ Cdim * y + 1) * (4 * Real.exp (-(c * y)))) =
        8 * (M ^ D * M ^ Cdim * y * Real.exp (-c * y)) + 4 * (M ^ D * Real.exp (-c * y)) := by
      rw [neg_mul]; ring
    rw [e]; linarith

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)

section
variable {C}
private theorem Barrier_Ctx.Grd.sum_Δ (G : C.Grd) : ∑ i ∈ Finset.range (n - C.k₀), C.Δ (C.k₀ + i) ≤ 2 := by
  have h : ∑ i ∈ Finset.range (n - C.k₀), C.Δ (C.k₀ + i) = C.s (C.k₀ + (n - C.k₀)) - C.s C.k₀ := by
    have := Finset.sum_range_sub (fun i => C.s (C.k₀ + i)) (n - C.k₀)
    simp only [add_zero] at this; rw [← this]; rfl
  rw [h]; rcases le_or_gt C.k₀ n with hk | hk
  · rw [Nat.add_sub_cancel' hk]; exact G.hT
  · rw [Nat.sub_eq_zero_of_le hk.le, add_zero, sub_self]; norm_num
private theorem Barrier_Ctx.Grd.consts_nonneg (G : C.Grd) : 0 ≤ barrier_KD C.rho (Real.sqrt (2 * C.Cq)) ∧
    0 ≤ barrier_KC C.rho (Real.sqrt (2 * C.Cq)) ∧ 0 ≤ barrier_KQ C.rho (Real.sqrt (2 * C.Cq)) := by
  have h : 0 ≤ barrier_Cpm := (Classical.choose_spec polyStep_mean).1.le
  have h' : 0 ≤ C.rho := by linarith [G.rho_ge]
  refine ⟨?_, ?_, ?_⟩
  · unfold barrier_KD barrier_CL barrier_C2 barrier_CK barrier_CE; positivity
  · unfold barrier_KC barrier_CE; positivity
  · unfold barrier_KQ; positivity
/-- The barrier bound on the node grid, in real form: the contact event before the stop has
probability at most `#tests · 4e^{−(1/32)²/(2V)}` relative to `P(A)`. -/
private theorem Barrier_Ctx.Grd.main_real [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (G : C.Grd) (hK1 : 0 < C.K1) (hCq : 0 < C.Cq)
    (hσ : 0 < C.σ) (hH : C.H0 = barrier_H0 C.K1 C.Cq)
    (hptr : (1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ C.p)
    (h8 : 8 * (Fintype.card (Site l ⊕ Site l) : ℝ) ≤ 16 ^ C.p)
    (hcap : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z (Real.sqrt (C.v k) * C.x) C.K ∧
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z (Real.sqrt (C.v k) * C.x) C.K)
    (htl : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      ‖C.Zf (Z, C.s (k + 1)) v v' - C.Zf (Z, C.s k) v v' - ((C.s (k + 1) - C.s k : ℝ) : ℂ) *
          deriv (fun s => C.Zf (Z, s) v v') (C.s k)‖ ≤ C.K * (C.s (k + 1) - C.s k) ^ 2 ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').re) Z| ≤ C.K * (C.s (k + 1) - C.s k) ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').im) Z| ≤ C.K * (C.s (k + 1) - C.s k))
    (hp5 : (C.p : ℝ) ^ 5 ≤ 32 * Real.sqrt C.Ng) (hp32 : 32 ≤ (C.p : ℝ))
    (hKD : 2 * (barrier_KD C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) ≤ 1 / 16)
    (hC2 : 4 * barrier_C2 C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p) ≤ 4 * C.L1)
    (hρ : 40 * C.rho * (32 / C.p) ≤ 4 * C.L1)
    {V : ℝ} (hVL : 2 * (4 * C.Vn ^ 2 + barrier_KC C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) ≤ V)
    (hVQ : 2 * (barrier_KQ C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) ≤ V)
    (hguard : ∀ k, MeasurableSet (C.guard k)) (hz₀ : Measurable[gridPast C.k₀] C.z₀)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast C.k₀] A)
    {Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτn : ∀ ω, C.k₀ + τ ω ≤ n)
    (hstart : ∀ ω ∈ A, ∀ a c, DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).re) (C.z₀ ω) 0 C.K ∧
      DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).im) (C.z₀ ω) 0 C.K)
    (hZ0 : ∀ ω ∈ A, OpLe2 (C.Z ω 0) C.L1)
    (hgate : ∀ ω ∈ A, ∀ j < τ ω, (∀ j' < j, Barriers C.K1 C.w (C.R (C.k₀ + j')) C.p
      (C.Z ω j')) → C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω j) :
    (gridMeasure P).real (A ∩ {ω | ∃ t ≤ τ ω, ¬ OpLe2 (C.Z ω t) (C.R (C.k₀ + t))}) ≤
      (barrier_Tests l C.p).card * (4 * Real.exp (-(1 / 32) ^ 2 / (2 * V))) *
        (gridMeasure P).real A := by
  have hnone : (none : Barrier_Test l) ∈ barrier_Tests l C.p := Finset.none_mem_insertNone
  have hRk : ∀ k, C.k₀ ≤ k → 4 * C.L1 ≤ C.R k := fun k hk => C.R_ge G.hL1 G.hH0 hk
  have hsum := G.sum_Δ
  obtain ⟨hKD0, hKC0, hKQ0⟩ := G.consts_nonneg
  have hp0 : (0 : ℝ) < C.p := by linarith
  have hw0 : (0 : ℝ) ≤ 32 / C.p := by positivity
  have hmem : ∀ i ∈ Finset.range (n - C.k₀), C.k₀ ≤ C.k₀ + i ∧ C.k₀ + i < n := fun i hi => by
    have := Finset.mem_range.1 hi; omega
  have hsumc : ∀ {f : ℕ → ℝ} {c : ℝ}, 0 ≤ c → (∀ i ∈ Finset.range (n - C.k₀), f i ≤ C.Δ (C.k₀ +
      i) * c) → ∑ i ∈ Finset.range (n - C.k₀), f i ≤ 2 * c := by
    intro f c hc hf
    calc ∑ i ∈ Finset.range (n - C.k₀), f i
        ≤ ∑ i ∈ Finset.range (n - C.k₀), C.Δ (C.k₀ + i) * c := Finset.sum_le_sum hf
      _ = (∑ i ∈ Finset.range (n - C.k₀), C.Δ (C.k₀ + i)) * c := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * c := mul_le_mul_of_nonneg_right hsum hc
  have H : C.Hyp :=
    { hK1 := hK1, hCq := hCq, hL1 := G.hL1, hσ := hσ, hH := hH
      hp := by exact_mod_cast (by linarith : (1 : ℝ) ≤ C.p)
      hptr := hptr, h8 := h8, hcap := hcap, htl := htl, hγ0 := G.hγ0, hγ1 := G.hγ1
      hΔ1 := G.Δ_le_one, hx := G.hx1, hNg := by linarith [G.hNg], hw := G.hw
      hsmall := fun k h1 h2 => (G.asym hp5 hp32 hnone h1 h2).2.2.2.1.trans (hC2.trans (hRk k h1))
      hlast := fun k h1 h2 => (G.asym hp5 hp32 hnone h1 h2).2.2.2.2.trans (hρ.trans (hRk k h1))
      heD := fun T hT => (hsumc (by positivity) fun i hi =>
        (G.asym hp5 hp32 hT (hmem i hi).1 (hmem i hi).2).1).trans hKD }
  have hL : ∀ T ∈ barrier_Tests l C.p, ∑ i ∈ Finset.range (n - C.k₀), C.cL T (C.k₀ + i) ≤ V :=
    fun T hT => (hsumc (by positivity) fun i hi =>
      (G.asym hp5 hp32 hT (hmem i hi).1 (hmem i hi).2).2.1).trans hVL
  have hQ : ∀ T ∈ barrier_Tests l C.p, ∑ i ∈ Finset.range (n - C.k₀), (2 * C.Bq T (C.k₀ +
      i)) ^ 2 ≤ V := fun T hT => (hsumc (by positivity) fun i hi => (G.asym hp5 hp32 hT
      (hmem i hi).1 (hmem i hi).2).2.2.1).trans hVQ
  have : IsProbabilityMeasure (stdGauss (Site l)) := bar_stdGauss_prob
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hsub : A ∩ {ω | ∃ t ≤ τ ω, ¬ OpLe2 (C.Z ω t) (C.R (C.k₀ + t))} ⊆ A ∩ C.bad := by
    rintro ω ⟨hωA, t, ht, hc⟩; refine ⟨hωA, ?_⟩; by_contra hb
    exact hc (good_path H (hτn ω) (hstart ω hωA) (hZ0 ω hωA) hb (hgate ω hωA) t ht)
  calc (gridMeasure P).real (A ∩ {ω | ∃ t ≤ τ ω, ¬ OpLe2 (C.Z ω t) (C.R (C.k₀ + t))})
      ≤ (gridMeasure P).real (A ∩ C.bad) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := bad_prob P H hguard hz₀ hA hL hQ
    _ = _ := by ring
end

end

/-- The lower threshold for `p` in the smallness conditions. -/
def barrier_Pc (ρ cν L1 : ℝ) : ℝ :=
  32 + 1024 * |barrier_KD ρ cν| + 32 * |barrier_C2 ρ cν| / L1 + 320 * ρ / L1
/-- The variance constant of the tails. -/
def barrier_cV (ρ cν cN : ℝ) : ℝ := 32 * cN ^ 2 + 64 * |barrier_KC ρ cν| + 64 * |barrier_KQ ρ cν| + 1
private theorem barcV_pos (ρ cν cN : ℝ) : 0 < barrier_cV ρ cν cN := by unfold barrier_cV; positivity
/-- The smallness conditions on `p`. -/
private theorem bar_p_conds {ρ cν L1 y : ℝ} {p : ℕ} (hL1 : 0 < L1) (hρ0 : 0 ≤ ρ) (hy :
    barrier_Pc ρ cν L1 ≤ y) (hyp : y ≤ p) : 32 ≤ (p : ℝ) ∧ 2 * (barrier_KD ρ cν * (32 / p)) ≤
    1 / 16 ∧ 4 * barrier_C2 ρ cν * (32 / p) ≤ 4 * L1 ∧ 40 * ρ * (32 / p) ≤ 4 * L1 := by
  unfold barrier_Pc at hy
  have a1 : 0 ≤ 1024 * |barrier_KD ρ cν| := by positivity
  have a2 : 0 ≤ 32 * |barrier_C2 ρ cν| / L1 := by positivity
  have a3 : 0 ≤ 320 * ρ / L1 := by positivity
  have hp32 : (32 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨hp32, ?_, ?_, ?_⟩
  · have h1 : 1024 * |barrier_KD ρ cν| ≤ p := by linarith
    have h2 : barrier_KD ρ cν ≤ |barrier_KD ρ cν| := le_abs_self _
    rw [show 2 * (barrier_KD ρ cν * (32 / p)) = 64 * barrier_KD ρ cν / p by ring, div_le_iff₀ hp0]
    linarith
  · have h1 : 32 * |barrier_C2 ρ cν| / L1 ≤ p := by linarith
    rw [div_le_iff₀ hL1] at h1; have h2 : barrier_C2 ρ cν ≤ |barrier_C2 ρ cν| := le_abs_self _
    rw [show 4 * barrier_C2 ρ cν * (32 / p) = 128 * barrier_C2 ρ cν / p by ring, div_le_iff₀ hp0]
    nlinarith
  · have h1 : 320 * ρ / L1 ≤ p := by linarith
    rw [div_le_iff₀ hL1] at h1; rw [show 40 * ρ * (32 / p) = 1280 * ρ / p by ring, div_le_iff₀ hp0]
    nlinarith
/-- The dimension conditions on `p = ⌈y⌉`, `y = M^{χ/10}`. -/
private theorem bar_dim_conds {M Cdim χ Ng y : ℝ} {l p : ℕ} [NeZero l] (hM1 : 1 ≤ M) (hl2 : 2 *
    (l : ℝ) ^ 2 ≤ M ^ Cdim) (hylog : (2 + |Cdim| * Real.log M) ^ 3 ≤ y) (hy8 : 8 *
    M ^ Cdim ≤ Real.exp y) (hyp : y ≤ p) (hp2y : (p : ℝ) ≤ 2 * y) (hy : y = M ^ (χ / 10)) (hMχ :
    M ^ χ ≤ Ng) : (1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ (p : ℝ) ∧ 8 * (2 * (l :
    ℝ) ^ 2) ≤ 16 ^ p ∧ (p : ℝ) ^ 5 ≤ 32 * Real.sqrt Ng := by
  have hM0 : 0 < M := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hl0 : (0 : ℝ) < 2 * (l : ℝ) ^ 2 := by positivity
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos hM0 _
  refine ⟨?_, ?_, ?_⟩
  · have hlog1 : Real.log (2 * (l : ℝ) ^ 2) ≤ |Cdim| * Real.log M := by
      calc Real.log (2 * (l : ℝ) ^ 2) ≤ Real.log (M ^ Cdim) := Real.log_le_log hl0 hl2
        _ = Cdim * Real.log M := Real.log_rpow hM0 _
        _ ≤ |Cdim| * Real.log M := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hM1)
    have hlog0 : 0 ≤ Real.log (2 * (l : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    rw [Real.log_mul (Real.exp_pos 1).ne' hl0.ne', Real.log_exp]
    calc (1 + (1 + Real.log (2 * (l : ℝ) ^ 2))) ^ 3 ≤ (2 + |Cdim| * Real.log M) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ ≤ y := hylog
      _ ≤ p := hyp
  · have he : Real.exp 1 ≤ 16 := by
      have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
      have e : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e]; have h0 := Real.exp_pos (1 / 2); norm_num at h; nlinarith
    calc 8 * (2 * (l : ℝ) ^ 2) ≤ 8 * M ^ Cdim := by linarith
      _ ≤ Real.exp y := hy8
      _ ≤ Real.exp (p : ℝ) := Real.exp_le_exp.2 hyp
      _ = Real.exp 1 ^ p := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ 16 ^ p := pow_le_pow_left₀ (Real.exp_pos 1).le he p
  · have hy5 : y ^ 5 ≤ Real.sqrt Ng := by
      refine Real.le_sqrt_of_sq_le ?_; rw [← pow_mul, hy, ← Real.rpow_mul_natCast hM0.le]
      calc M ^ (χ / 10 * ((5 * 2 : ℕ) : ℝ)) = M ^ χ := by congr 1; push_cast; ring
        _ ≤ Ng := hMχ
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    calc (p : ℝ) ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ hp0 hp2y 5
      _ = 32 * y ^ 5 := by ring
      _ ≤ 32 * Real.sqrt Ng := mul_le_mul_of_nonneg_left hy5 (by norm_num)
/-- The variance budgets of the tails are at most `c_V/y`. -/
private theorem bar_V_conds {ρ cν cN M χ y : ℝ} {p : ℕ} (hχ : 0 < χ) (hM1 : 1 ≤ M)
    (hy : y = M ^ (χ / 10)) (hyp : y ≤ p) (hp2y : (p : ℝ) ≤ 2 * y) :
    2 * (4 * (cN * (M ^ (-χ)) ^ 2 * p) ^ 2 + barrier_KC ρ cν * (32 / p)) ≤ barrier_cV ρ cν cN / y ∧
      2 * (barrier_KQ ρ cν * (32 / p)) ≤ barrier_cV ρ cν cN / y := by
  have hM0 : 0 < M := by linarith
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos hM0 _
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hy0 hyp
  have hinv : 32 / (p : ℝ) ≤ 32 / y := div_le_div_of_nonneg_left (by norm_num) hy0 hyp
  have hKC : barrier_KC ρ cν * (32 / p) ≤ |barrier_KC ρ cν| * (32 / y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
  have hKQ : barrier_KQ ρ cν * (32 / p) ≤ |barrier_KQ ρ cν| * (32 / y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
  have hσy : ((M ^ (-χ)) ^ 2) ^ 2 * y ^ 3 ≤ 1 := by
    rw [hy, ← pow_mul, ← Real.rpow_mul_natCast hM0.le, ← Real.rpow_mul_natCast hM0.le,
      ← Real.rpow_add hM0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by push_cast; nlinarith)
  have hσ2 : 4 * (cN * (M ^ (-χ)) ^ 2 * p) ^ 2 ≤ 16 * cN ^ 2 / y := by
    rw [le_div_iff₀ hy0]; have hp2 : (p : ℝ) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have hs0 : 0 ≤ ((M ^ (-χ)) ^ 2) ^ 2 := by positivity
    calc 4 * (cN * (M ^ (-χ)) ^ 2 * p) ^ 2 * y = 4 * cN ^ 2 * ((M ^ (-χ)) ^ 2) ^ 2 * (p ^ 2 * y) := by
          ring
      _ ≤ 4 * cN ^ 2 * ((M ^ (-χ)) ^ 2) ^ 2 * (4 * y ^ 2 * y) := by gcongr
      _ = 16 * cN ^ 2 * (((M ^ (-χ)) ^ 2) ^ 2 * y ^ 3) := by ring
      _ ≤ 16 * cN ^ 2 * 1 := by gcongr
      _ = 16 * cN ^ 2 := by ring
  unfold barrier_cV
  have a1 : 0 ≤ |barrier_KC ρ cν| := abs_nonneg _
  have a2 : 0 ≤ |barrier_KQ ρ cν| := abs_nonneg _
  constructor
  · rw [show (32 * cN ^ 2 + 64 * |barrier_KC ρ cν| + 64 * |barrier_KQ ρ cν| + 1) / y =
      2 * (16 * cN ^ 2 / y + |barrier_KC ρ cν| * (32 / y)) + (64 * |barrier_KQ ρ cν| + 1) / y by
        field_simp; ring]
    have : 0 ≤ (64 * |barrier_KQ ρ cν| + 1) / y := (by positivity); linarith
  · rw [show (32 * cN ^ 2 + 64 * |barrier_KC ρ cν| + 64 * |barrier_KQ ρ cν| + 1) / y =
      2 * (|barrier_KQ ρ cν| * (32 / y)) + (32 * cN ^ 2 + 64 * |barrier_KC ρ cν| + 1) / y by
        field_simp; ring]
    have : 0 ≤ (32 * cN ^ 2 + 64 * |barrier_KC ρ cν| + 1) / y := (by positivity); linarith
private theorem bar_card_tests (l p : ℕ) [NeZero l] :
    ((barrier_Tests l p).card : ℝ) ≤ 2 * (l : ℝ) ^ 2 * p + 1 := by
  unfold barrier_Tests
  rw [Finset.card_insertNone, Finset.card_product, Finset.card_univ, Nat.card_Icc, Fintype.card_sum]
  have hS : Fintype.card (Site l) = l ^ 2 := by simp [Site, Fintype.card_prod, ZMod.card, sq]
  rw [hS]
  push_cast
  have : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : p - 1 ≤ p)
  have : (0 : ℝ) ≤ (l : ℝ) ^ 2 := by positivity
  nlinarith
private theorem bar_union {M Cdim D y cV N : ℝ} (hM1 : 1 ≤ M) (hy0 : 0 < y) (hcV : 0 < cV) (hN :
    N ≤ 2 * M ^ Cdim * y + 1) (hyD : M ^ D * ((2 * M ^ Cdim * y + 1) * (4 * Real.exp
    (-((1 / 32) ^ 2 / (2 * cV) * y)))) ≤ 1) : N * (4 * Real.exp (-(1 / 32) ^ 2 / (2 *
    (cV / y)))) ≤ M ^ (-D) := by
  have hM0 : 0 < M := by linarith
  have e : -(1 / 32 : ℝ) ^ 2 / (2 * (cV / y)) = -((1 / 32) ^ 2 / (2 * cV) * y) := by field_simp
  rw [e]
  have hMD : 0 < M ^ D := Real.rpow_pos_of_pos hM0 _
  rw [Real.rpow_neg hM0.le, ← one_div, le_div_iff₀ hMD]
  have h4 : 0 ≤ 4 * Real.exp (-((1 / 32) ^ 2 / (2 * cV) * y)) := by positivity
  calc N * (4 * Real.exp (-((1 / 32) ^ 2 / (2 * cV) * y))) * M ^ D
      ≤ (2 * M ^ Cdim * y + 1) * (4 * Real.exp (-((1 / 32) ^ 2 / (2 * cV) * y))) * M ^ D := by
        gcongr
    _ ≤ 1 := by linarith

section
open scoped Matrix.Norms.L2Operator
variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (C : Barrier_Ctx l n Ωs)

section
variable {C}
/-- The barrier bound on the node grid with `σ = M^{−χ}` and `p = ⌈M^{χ/10}⌉`, for `M` large:
the contact event before the stop has probability at most `M^{−D}P(A)`. -/
private theorem Barrier_Ctx.Grd.main_M [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (G : C.Grd) (hK1 : 0 < C.K1) (hCq : 0 < C.Cq)
    (hH : C.H0 = barrier_H0 C.K1 C.Cq) {M χ Cdim D : ℝ} (hχ : 0 < χ) (hσ : C.σ = M ^ (-χ))
    (hp : C.p = ⌈M ^ (χ / 10)⌉₊) (hM1 : 1 ≤ M) (hMχ : M ^ χ ≤ C.Ng)
    (hl2 : 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim)
    (hyP : barrier_Pc C.rho (Real.sqrt (2 * C.Cq)) C.L1 ≤ M ^ (χ / 10))
    (hylog : (2 + |Cdim| * Real.log M) ^ 3 ≤ M ^ (χ / 10))
    (hy8 : 8 * M ^ Cdim ≤ Real.exp (M ^ (χ / 10)))
    (hyD : M ^ D * ((2 * M ^ Cdim * M ^ (χ / 10) + 1) * (4 * Real.exp (-((1 / 32) ^ 2 /
      (2 * barrier_cV C.rho (Real.sqrt (2 * C.Cq)) (barrier_CN C.Cq C.K1 C.Cs C.L1 +
        barrier_CTN C.Cq C.K1 C.Cs C.L1)) * M ^ (χ / 10))))) ≤ 1)
    (hcap : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z (Real.sqrt (C.v k) * C.x) C.K ∧
      DerivCap (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z (Real.sqrt (C.v k) * C.x) C.K)
    (htl : ∀ k, ∀ Z ∈ C.guard k, ∀ v v',
      ‖C.Zf (Z, C.s (k + 1)) v v' - C.Zf (Z, C.s k) v v' - ((C.s (k + 1) - C.s k : ℝ) : ℂ) *
          deriv (fun s => C.Zf (Z, s) v v') (C.s k)‖ ≤ C.K * (C.s (k + 1) - C.s k) ^ 2 ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').re) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').re) Z| ≤ C.K * (C.s (k + 1) - C.s k) ∧
      |laplacianAt (fun Z' => (C.Zf (Z', C.s (k + 1)) v v').im) Z -
          laplacianAt (fun Z' => (C.Zf (Z', C.s k) v v').im) Z| ≤ C.K * (C.s (k + 1) - C.s k))
    (hguard : ∀ k, MeasurableSet (C.guard k)) (hz₀ : Measurable[gridPast C.k₀] C.z₀)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast C.k₀] A)
    {Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτn : ∀ ω, C.k₀ + τ ω ≤ n)
    (hstart : ∀ ω ∈ A, ∀ a c, DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).re) (C.z₀ ω) 0 C.K ∧
      DerivCap (fun z => (C.Zf (z, C.s C.k₀) a c).im) (C.z₀ ω) 0 C.K)
    (hZ0 : ∀ ω ∈ A, OpLe2 (C.Z ω 0) C.L1)
    (hgate : ∀ ω ∈ A, ∀ j < τ ω, (∀ j' < j, Barriers C.K1 C.w (C.R (C.k₀ + j')) C.p
      (C.Z ω j')) → C.NodeOK Bf Jf C.w C.K1 C.Cs C.σ ω j) :
    (gridMeasure P).real (A ∩ {ω | ∃ t ≤ τ ω, ¬ OpLe2 (C.Z ω t) (C.R (C.k₀ + t))}) ≤
      M ^ (-D) * (gridMeasure P).real A := by
  set y := M ^ (χ / 10) with hy
  have hM0 : 0 < M := by linarith
  have hy0 : 0 < y := Real.rpow_pos_of_pos hM0 _
  have hyp : y ≤ C.p := by rw [hp]; exact Nat.le_ceil y
  have hp2y : (C.p : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one hy0.le; have hy1 : 1 ≤ y := by
      have := G.hL1; have : (32 : ℝ) ≤ barrier_Pc C.rho (Real.sqrt (2 * C.Cq)) C.L1 := by
        unfold barrier_Pc; have := G.rho_ge
        have : 0 ≤ 32 * |barrier_C2 C.rho (Real.sqrt (2 * C.Cq))| / C.L1 := by positivity
        have : 0 ≤ 320 * C.rho / C.L1 := by positivity
        have : 0 ≤ 1024 * |barrier_KD C.rho (Real.sqrt (2 * C.Cq))| := (by positivity); linarith
      linarith
    rw [hp]; linarith
  obtain ⟨hp32, hKD, hC2, hρ⟩ := bar_p_conds G.hL1 (by linarith [G.rho_ge]) hyP hyp
  obtain ⟨hptr, h8', hp5⟩ := bar_dim_conds hM1 hl2 hylog hy8 hyp hp2y hy hMχ
  set cN := barrier_CN C.Cq C.K1 C.Cs C.L1 + barrier_CTN C.Cq C.K1 C.Cs C.L1 with hcN
  obtain ⟨hVL', hVQ⟩ := bar_V_conds (ρ := C.rho) (cν := Real.sqrt (2 * C.Cq)) (cN := cN) hχ hM1 hy
    hyp hp2y
  have hcard : (Fintype.card (Site l ⊕ Site l) : ℝ) = 2 * (l : ℝ) ^ 2 := by
    have h1 : C.dn = 2 * C.dd := dn_eq (C := C); have h2 : C.dd = (l : ℝ) ^ 2 := dd_eq (C := C)
    rw [h2] at h1; exact h1
  have h8 : 8 * (Fintype.card (Site l ⊕ Site l) : ℝ) ≤ 16 ^ C.p := by rw [hcard]; exact h8'
  have hVn : C.Vn = cN * (M ^ (-χ)) ^ 2 * C.p := by unfold Vn; rw [hσ]
  have hVL : 2 * (4 * C.Vn ^ 2 + barrier_KC C.rho (Real.sqrt (2 * C.Cq)) * (32 / C.p)) ≤
      barrier_cV C.rho (Real.sqrt (2 * C.Cq)) cN / y := by rw [hVn]; exact hVL'
  have hσ0 : 0 < C.σ := by rw [hσ]; exact Real.rpow_pos_of_pos hM0 _
  have h := main_real P G hK1 hCq hσ0 hH hptr h8 hcap htl hp5 hp32 hKD hC2 hρ hVL hVQ hguard hz₀
    hA hτn hstart hZ0 hgate
  have hN : ((barrier_Tests l C.p).card : ℝ) ≤ 2 * M ^ Cdim * y + 1 := by
    have h1 := bar_card_tests l C.p; have : 2 * (l : ℝ) ^ 2 * C.p ≤ M ^ Cdim * (2 * y) :=
      mul_le_mul hl2 hp2y (Nat.cast_nonneg _) (Real.rpow_nonneg hM0.le _)
    linarith
  have hu := bar_union hM1 hy0 (barcV_pos _ _ _) hN hyD
  calc _ ≤ _ := h
    _ ≤ M ^ (-D) * (gridMeasure P).real A := mul_le_mul_of_nonneg_right hu measureReal_nonneg
end

end

/-- (8.13) on the node grid (generic barrier theorem): a Hermitian matrix field
`Z` of the state with `n_jZ = ZB_jZ` and `𝓛Z = ZJ'Z` (the S1 form of (8.12)),
pair noise, the column and operator bounds with `σ = M^{−χ}`, `p = ⌈M^{χ/10}⌉`, dimension at most
`M^{C_*}`, `f − i ≤ 2`, `R_*‖J'‖ ≤ 1` and `‖Z(i)‖ ≤ L₁`, all before the stop `τ` and up to
the first contact (inclusive): outside probability `M^{−D}P(A)`,
`‖Z(t)‖ ≤ R_*(t) = 4L₁e^{H₀(t−i)}` at every node
`≤ τ`. The time regularity of the entries of `Z` is second order (the drift `𝓛Z` is a
cancellation between `∂_s` and `(β/2)Δ`). `H₀` depends only on `K₁, C_q`. -/
theorem warm_barrier (K1 Cq : ℝ) (hK1 : 0 < K1) (hCq : 0 < Cq) :
    ∃ H0 : ℝ, 0 < H0 ∧ ∀ (χ L1 Cs Cdim D AF : ℝ), 0 < χ → 0 < L1 → 0 < D → 0 ≤ AF →
    ∃ M0 : ℝ, ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (guard : ℕ → Set (Site l → ℝ)) (w : Site l → ℝ)
      (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      M0 ≤ M → M ≤ Ng → M ^ χ ≤ Ng → 0 < γ → γ ≤ 1 → (2 * (l : ℝ) ^ 2) ≤ M ^ Cdim →
      (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → gridTime g n - gridTime g k₀ ≤ 2 → (∀ y, 0 < w y ∧ Ng⁻¹ ≤ w y) →
      Measurable[gridPast k₀] z₀ → (∀ k, MeasurableSet (guard k)) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, OpLe2 (Zf (z₀ ω, gridTime g k₀)) L1) →
      (∀ ω ∈ A, ∀ v v',
        DerivCap (fun Z' => (Zf (Z', gridTime g k₀) v v').re) (z₀ ω) 0 (Ng ^ AF) ∧
        DerivCap (fun Z' => (Zf (Z', gridTime g k₀) v v').im) (z₀ ω) 0 (Ng ^ AF)) →
      (∀ k, ∀ Z ∈ guard k, ∀ v v',
        DerivCap (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').re) Z
          (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF) ∧
        DerivCap (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').im) Z
          (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF)) →
      (∀ k, ∀ Z ∈ guard k, ∀ v v',
        ‖Zf (Z, gridTime g (k + 1)) v v' - Zf (Z, gridTime g k) v v' -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => Zf (Z, s) v v') (gridTime g k)‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').re) Z -
            laplacianAt (fun Z' => (Zf (Z', gridTime g k) v v').re) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').im) Z -
            laplacianAt (fun Z' => (Zf (Z', gridTime g k) v v').im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      (∀ ω ∈ A, ∀ j < τ ω,
        (∀ j' < j, Barriers K1 w (4 * L1 * Real.exp (H0 * (gridTime g (k₀ + j') -
            gridTime g k₀))) ⌈M ^ (χ / 10)⌉₊
          (Zf ((frozenSeq g γ guard x k₀ z₀ ω j').2, gridTime g (k₀ + j')))) →
        let p' := ((frozenSeq g γ guard x k₀ z₀ ω j).2, gridTime g (k₀ + j))
        (frozenSeq g γ guard x k₀ z₀ ω j).1 = true ∧
          (frozenSeq g γ guard x k₀ z₀ ω j).2 ∈ guard (k₀ + j) ∧ (Zf p').IsHermitian ∧
          (∀ i v v', noiseCoef γ (fun q => Zf q v v') p' i = (Zf p' * Bf p' i * Zf p') v v') ∧
          (∀ v v', gen γ (fun q => Zf q v v') p' = (Zf p' * Jf p' * Zf p') v v') ∧
          PairNoise w Cq (Bf p') ∧ PairCols K1 Cs (M ^ (-χ)) w (Zf p') ∧
          OpLe2 (Jf p') (1 / (4 * L1 * Real.exp (H0 * (gridTime g (k₀ + j) - gridTime g k₀))))) →
      gridMeasure P (A ∩ {ω | ∃ t ≤ τ ω, ¬ OpLe2
          (Zf ((frozenSeq g γ guard x k₀ z₀ ω t).2, gridTime g (k₀ + t)))
          (4 * L1 * Real.exp (H0 * (gridTime g (k₀ + t) - gridTime g k₀)))}) ≤
        ENNReal.ofReal (M ^ (-D)) * gridMeasure P A := by
  refine ⟨barrier_H0 K1 Cq, barrier_H0_pos hCq, ?_⟩
  intro χ L1 Cs Cdim D AF hχ hL1 hD hAF
  have hev := bar_events (Cdim := Cdim) (D := D) (Pc := barrier_Pc ((4 * L1 * Real.exp
    (2 * barrier_H0 K1 Cq) + 1 / (4 * L1) + 1) ^ 2) (Real.sqrt (2 * Cq)) L1) hχ (div_pos
    (by norm_num) (mul_pos two_pos (barcV_pos ((4 * L1 * Real.exp (2 * barrier_H0 K1 Cq) + 1 /
    (4 * L1) + 1) ^ 2) (Real.sqrt (2 * Cq)) (barrier_CN Cq K1 Cs L1 + barrier_CTN Cq K1 Cs L1))) :
    (0 : ℝ) < (1 / 32) ^ 2 / (2 * barrier_cV ((4 * L1 * Real.exp (2 * barrier_H0 K1 Cq) + 1 /
    (4 * L1) + 1) ^ 2) (Real.sqrt (2 * Cq)) (barrier_CN Cq K1 Cs L1 + barrier_CTN Cq K1 Cs L1)))
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M0, ?_⟩
  intro M l _ γ n Ωs _ P _ g Ng x k₀ z₀ guard w Zf Bf Jf τ A hM hMN hMχ hγ0 hγ1 hl2 hlN hmesh hx1
    htr hx2 hT hw hz₀ hguard _ hτn hA hZ0 hstart hcap htl hgate
  obtain ⟨hM1, hyP, hylog, hy8, hyD⟩ := hM0 M hM
  let C : Barrier_Ctx l n Ωs := ⟨g, γ, x, Ng, AF, k₀, z₀, guard, Zf, Cq, L1, barrier_H0 K1 Cq, K1, Cs,
    M ^ (-χ), w, ⌈M ^ (χ / 10)⌉₊⟩
  have hy1 : (2 : ℝ) ≤ M ^ (χ / 10) := by
    refine le_trans ?_ hyP; unfold barrier_Pc
    have : 0 ≤ 32 * |barrier_C2 ((4 * L1 * Real.exp (2 * barrier_H0 K1 Cq) + 1 / (4 * L1) + 1) ^ 2)
      (Real.sqrt (2 * Cq))| / L1 := by positivity
    have : 0 ≤ 320 * (4 * L1 * Real.exp (2 * barrier_H0 K1 Cq) + 1 / (4 * L1) + 1) ^ 2 / L1 := by
      positivity
    have : 0 ≤ 1024 * |barrier_KD ((4 * L1 * Real.exp (2 * barrier_H0 K1 Cq) + 1 / (4 * L1) + 1) ^ 2)
      (Real.sqrt (2 * Cq))| := by positivity
    linarith
  have G : C.Grd :=
    ⟨hL1, (barrier_H0_pos hCq).le, hCq.le, hγ0, hγ1, hw, hM1.trans hMN, hAF, hmesh, hx1, hx2, hlN, htr,
      hT, by exact_mod_cast (hy1.trans (Nat.le_ceil _))⟩
  have key := Barrier_Ctx.Grd.main_M (C := C) P G hK1 hCq rfl hχ rfl rfl hM1 hMχ hl2 hyP hylog hy8 hyD
    hcap htl hguard hz₀ hA (Bf := Bf) (Jf := Jf) hτn (fun ω hω => hstart ω hω) (fun ω hω => hZ0 ω hω)
    (fun ω hω j hj hb => hgate ω hω j hj hb)
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := bar_stdGauss_prob
    unfold gridMeasure; infer_instance
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ A),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  exact ENNReal.ofReal_le_ofReal key

end Anderson2D.Warm
