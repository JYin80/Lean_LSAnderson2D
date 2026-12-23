module

public import Anderson2D.Variation.MixedTerms

/-!
# Signed terms of the frozen-score generator, (41.29)–(41.30)

The identity (41.29) for the change of `ĥ|Ŷ|²` at one closure, the new link weight in that form,
and the one-sided bound (41.30) of the signed first-order terms at admissible physical states.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

section SignedAux

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The real pairing `⟨p, q⟩ = ⟨p₁, q₁⟩ + ⟨p₂, q₂⟩` on `F × F`. -/
def signed_ip (p q : F × F) : ℝ := inner ℝ p.1 q.1 + inner ℝ p.2 q.2

/-- `|p|² = ‖p₁‖² + ‖p₂‖²` on `F × F`. -/
def signed_N (p : F × F) : ℝ := ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

/-- The Hermitian pairing on `F × F` read as `F ⊕ iF`. -/
def signed_H (p q : F × F) : ℂ := ⟨signed_ip p q, inner ℝ p.1 q.2 - inner ℝ p.2 q.1⟩

private theorem sgIp_cmul_right (p q : F × F) (w : ℂ) :
    signed_ip p (cmul w q) = (w * signed_H p q).re := by
  simp only [signed_ip, signed_H, cmul, inner_sub_right, inner_add_right, real_inner_smul_right,
    Complex.mul_re]
  ring

private theorem sgIp_cmul_cmul (p q : F × F) (α β : ℂ) :
    signed_ip (cmul α p) (cmul β q) = (conj α * β * signed_H p q).re := by
  simp only [signed_ip, signed_H, cmul, inner_sub_right, inner_add_right, inner_sub_left,
    inner_add_left, real_inner_smul_right, real_inner_smul_left, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.mul_im]
  ring

private theorem sgN_eq (p : F × F) : signed_N p = signed_ip p p := by
  simp only [signed_N, signed_ip, real_inner_self_eq_norm_sq]

private theorem sgH_self (p : F × F) : signed_H p p = (signed_N p : ℂ) := by
  apply Complex.ext
  · simp [signed_H, sgN_eq]
  · simp [signed_H, real_inner_comm]

omit [InnerProductSpace ℝ F] in
private theorem sgN_nonneg (p : F × F) : 0 ≤ signed_N p := by
  unfold signed_N; positivity

private theorem sgN_cmul (w : ℂ) (p : F × F) : signed_N (cmul w p) = ‖w‖ ^ 2 * signed_N p := by
  rw [sgN_eq, sgIp_cmul_cmul, sgH_self, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem sgIp_comm (p q : F × F) : signed_ip p q = signed_ip q p := by
  simp only [signed_ip, real_inner_comm]

private theorem sgIp_add_right (p q r : F × F) :
    signed_ip p (q + r) = signed_ip p q + signed_ip p r := by
  simp only [signed_ip, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

private theorem sgIp_sub_right (p q r : F × F) :
    signed_ip p (q - r) = signed_ip p q - signed_ip p r := by
  simp only [signed_ip, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring

private theorem sgIp_zero_right (p : F × F) : signed_ip p 0 = 0 := by
  simp [signed_ip]

private theorem sgIp_sum_right {ι : Type*} (s : Finset ι) (p : F × F) (q : ι → F × F) :
    signed_ip p (∑ i ∈ s, q i) = ∑ i ∈ s, signed_ip p (q i) := by
  simp only [signed_ip, Prod.fst_sum, Prod.snd_sum, inner_sum, Finset.sum_add_distrib]

private theorem sgIp_sum_left {ι : Type*} (s : Finset ι) (p : ι → F × F) (q : F × F) :
    signed_ip (∑ i ∈ s, p i) q = ∑ i ∈ s, signed_ip (p i) q := by
  simp only [signed_ip, Prod.fst_sum, Prod.snd_sum, sum_inner, Finset.sum_add_distrib]

private theorem sgIp_abs_le (p q : F × F) :
    |signed_ip p q| ≤ Real.sqrt (signed_N p) * Real.sqrt (signed_N q) := by
  rw [← Real.sqrt_mul (sgN_nonneg p)]
  apply Real.abs_le_sqrt
  have h1 := abs_real_inner_le_norm p.1 q.1
  have h2 := abs_real_inner_le_norm p.2 q.2
  have e : signed_ip p q ^ 2 ≤ (‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖) ^ 2 := by
    rw [sq_le_sq]
    unfold signed_ip
    calc |inner ℝ p.1 q.1 + inner ℝ p.2 q.2| ≤ |inner ℝ p.1 q.1| + |inner ℝ p.2 q.2| :=
          abs_add_le _ _
      _ ≤ ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖ := add_le_add h1 h2
      _ = |‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖| := (abs_of_nonneg (by positivity)).symm
  refine e.trans ?_
  unfold signed_N
  nlinarith [sq_nonneg (‖p.1‖ * ‖q.2‖ - ‖p.2‖ * ‖q.1‖)]

private theorem sgIp_le (p q : F × F) :
    signed_ip p q ≤ Real.sqrt (signed_N p) * Real.sqrt (signed_N q) :=
  (le_abs_self _).trans (sgIp_abs_le p q)

private theorem sgH_norm_le (p q : F × F) :
    ‖signed_H p q‖ ≤ Real.sqrt (signed_N p) * Real.sqrt (signed_N q) := by
  by_cases h0 : signed_H p q = 0
  · rw [h0, norm_zero]; positivity
  set w : ℂ := conj (signed_H p q) / (‖signed_H p q‖ : ℂ) with hw
  have hn : (‖signed_H p q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]
  have e : (w * signed_H p q).re = ‖signed_H p q‖ := by
    rw [hw, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show ((‖signed_H p q‖ ^ 2 : ℝ) : ℂ) / (‖signed_H p q‖ : ℂ) = ((‖signed_H p q‖ : ℝ) : ℂ) by
      push_cast; field_simp]
    simp
  rw [← e, ← sgIp_cmul_right]
  refine (sgIp_le p _).trans ?_
  rw [sgN_cmul, hwn, one_pow, one_mul]

private theorem cmul_add (w : ℂ) (p q : F × F) : cmul w (p + q) = cmul w p + cmul w q := by
  simp only [cmul, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
  congr 1 <;> abel

private theorem cmul_zero (w : ℂ) : cmul w (0 : F × F) = 0 := by
  simp [cmul]

private theorem zero_cmul' (p : F × F) : cmul 0 p = 0 := by
  simp [cmul]

private theorem cmul_add_left (w w' : ℂ) (p : F × F) : cmul (w + w') p = cmul w p + cmul w' p := by
  simp only [cmul, Complex.add_re, Complex.add_im, add_smul, Prod.mk_add_mk]
  congr 1 <;> abel

private theorem cmul_cmul (w w' : ℂ) (p : F × F) : cmul w (cmul w' p) = cmul (w * w') p := by
  simp only [cmul, smul_sub, smul_add, smul_smul, Complex.mul_re, Complex.mul_im, sub_smul,
    add_smul]
  congr 1 <;> abel

omit [InnerProductSpace ℝ F] in
private theorem sgN_zero : signed_N (0 : F × F) = 0 := by simp [signed_N]

omit [InnerProductSpace ℝ F] in
private theorem sgN_sub_le (p q : F × F) : signed_N (p - q) ≤ 2 * signed_N p + 2 * signed_N q := by
  unfold signed_N
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 := norm_sub_le p.1 q.1
  have h2 := norm_sub_le p.2 q.2
  have := norm_nonneg (p.1 - q.1)
  have := norm_nonneg (p.2 - q.2)
  nlinarith [sq_nonneg (‖p.1‖ - ‖q.1‖), sq_nonneg (‖p.2‖ - ‖q.2‖), norm_nonneg p.1,
    norm_nonneg p.2, norm_nonneg q.1, norm_nonneg q.2]

omit [InnerProductSpace ℝ F] in
private theorem sgN_add3_le (p q r : F × F) :
    signed_N (p + q + r) ≤ 3 * signed_N p + 3 * signed_N q + 3 * signed_N r := by
  unfold signed_N
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 : ‖p.1 + q.1 + r.1‖ ≤ ‖p.1‖ + ‖q.1‖ + ‖r.1‖ := norm_add₃_le
  have h2 : ‖p.2 + q.2 + r.2‖ ≤ ‖p.2‖ + ‖q.2‖ + ‖r.2‖ := norm_add₃_le
  have := norm_nonneg (p.1 + q.1 + r.1)
  have := norm_nonneg (p.2 + q.2 + r.2)
  nlinarith [sq_nonneg (‖p.1‖ - ‖q.1‖), sq_nonneg (‖p.2‖ - ‖q.2‖), sq_nonneg (‖p.1‖ - ‖r.1‖),
    sq_nonneg (‖p.2‖ - ‖r.2‖), sq_nonneg (‖r.1‖ - ‖q.1‖), sq_nonneg (‖r.2‖ - ‖q.2‖),
    norm_nonneg p.1, norm_nonneg p.2, norm_nonneg q.1, norm_nonneg q.2, norm_nonneg r.1,
    norm_nonneg r.2]

private theorem cmul_ofReal (r : ℝ) (p : F × F) : cmul (r : ℂ) p = r • p := by
  simp only [cmul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, add_zero]
  rfl

private theorem sgIp_smul_right (r : ℝ) (p q : F × F) :
    signed_ip p (r • q) = r * signed_ip p q := by
  simp only [signed_ip, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right]; ring

/-- Columns of `M` orthonormal: `Σ_k |Σ_b M_kb x_b|² = Σ_b |x_b|²` on `F × F`. -/
private theorem sg_iso {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ)
    (hM : ∀ b b', ∑ k, conj (M k b) * M k b' = if b = b' then 1 else 0) (x : κ → F × F) :
    ∑ k, signed_N (∑ b, cmul (M k b) (x b)) = ∑ b, signed_N (x b) := by
  have key : ∀ b b', ∑ k, (conj (M k b) * M k b' * signed_H (x b) (x b')).re =
      if b = b' then signed_N (x b) else 0 := by
    intro b b'
    rw [← Complex.re_sum, ← Finset.sum_mul, hM]
    split_ifs with h
    · subst h; simp [sgH_self]
    · simp
  simp_rw [sgN_eq, sgIp_sum_left, sgIp_sum_right, sgIp_cmul_cmul]
  rw [Finset.sum_comm]
  simp_rw [fun b => Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := Finset.univ)
    (f := fun k b' => (conj (M k b) * M k b' * signed_H (x b) (x b')).re), key]
  simp [sgN_eq]

/-- A column-orthonormal matrix with its diagonal removed, on the rows `K` and columns `B`:
`Σ_{k ∈ K} |Σ_{b ∈ B, b ≠ k} M_kb x_b|² ≤ 4 Σ_{b ∈ B} |x_b|²`. -/
private theorem sg_offdiag {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ)
    (hM : ∀ b b', ∑ k, conj (M k b) * M k b' = if b = b' then 1 else 0) (B K : Finset κ)
    (x : κ → F × F) :
    ∑ k ∈ K, signed_N (∑ b ∈ B.erase k, cmul (M k b) (x b)) ≤ 4 * ∑ b ∈ B, signed_N (x b) := by
  set y : κ → F × F := fun b => if b ∈ B then x b else 0 with hy
  have hdiag : ∀ k, ‖M k k‖ ^ 2 ≤ 1 := by
    intro k
    have h := congrArg Complex.re (hM k k)
    simp only [↓reduceIte, Complex.one_re, Complex.re_sum] at h
    have e : ∀ j, (conj (M j k) * M j k).re = ‖M j k‖ ^ 2 := fun j => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [e] at h
    rw [← h]
    exact Finset.single_le_sum (f := fun j => ‖M j k‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ k)
  have hsplit : ∀ k, ∑ b ∈ B.erase k, cmul (M k b) (x b) =
      (∑ b, cmul (M k b) (y b)) - (if k ∈ B then cmul (M k k) (x k) else 0) := by
    intro k
    have e1 : ∑ b, cmul (M k b) (y b) = ∑ b ∈ B, cmul (M k b) (x b) := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · exact Finset.sum_congr rfl fun b hb => by simp [hy, hb]
      · intro b _ hb; simp [hy, hb, cmul_zero]
    rw [e1]
    split_ifs with hk
    · rw [← Finset.add_sum_erase B _ hk]; abel
    · rw [Finset.erase_eq_of_notMem hk, sub_zero]
  have h1 : ∑ k ∈ K, signed_N (∑ b, cmul (M k b) (y b)) ≤ ∑ b ∈ B, signed_N (x b) := by
    calc ∑ k ∈ K, signed_N (∑ b, cmul (M k b) (y b)) ≤ ∑ k, signed_N (∑ b, cmul (M k b) (y b)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
            fun _ _ _ => sgN_nonneg _
      _ = ∑ b, signed_N (y b) := sg_iso M hM y
      _ = ∑ b ∈ B, signed_N (x b) := by
          rw [← Finset.sum_subset (Finset.subset_univ B)]
          · exact Finset.sum_congr rfl fun b hb => by simp [hy, hb]
          · intro b _ hb; simp [hy, hb, sgN_zero]
  have h2 : ∑ k ∈ K, signed_N (if k ∈ B then cmul (M k k) (x k) else 0) ≤
      ∑ b ∈ B, signed_N (x b) := by
    calc ∑ k ∈ K, signed_N (if k ∈ B then cmul (M k k) (x k) else 0) ≤
        ∑ k, signed_N (if k ∈ B then cmul (M k k) (x k) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
            fun _ _ _ => sgN_nonneg _
      _ = ∑ k ∈ B, signed_N (cmul (M k k) (x k)) := by
          rw [← Finset.sum_subset (Finset.subset_univ B)]
          · exact Finset.sum_congr rfl fun b hb => by simp [hb]
          · intro b _ hb; simp [hb, sgN_zero]
      _ ≤ ∑ b ∈ B, signed_N (x b) := Finset.sum_le_sum fun k _ => by
          rw [sgN_cmul]
          exact mul_le_of_le_one_left (sgN_nonneg _) (hdiag k)
  calc ∑ k ∈ K, signed_N (∑ b ∈ B.erase k, cmul (M k b) (x b)) ≤
      ∑ k ∈ K, (2 * signed_N (∑ b, cmul (M k b) (y b)) +
          2 * signed_N (if k ∈ B then cmul (M k k) (x k) else 0)) :=
        Finset.sum_le_sum fun k _ => by rw [hsplit]; exact sgN_sub_le _ _
    _ = 2 * (∑ k ∈ K, signed_N (∑ b, cmul (M k b) (y b))) +
          2 * ∑ k ∈ K, signed_N (if k ∈ B then cmul (M k k) (x k) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * ∑ b ∈ B, signed_N (x b) := by linarith

private theorem sgN_sub (p q : F × F) :
    signed_N (p - q) = signed_N p - 2 * signed_ip p q + signed_N q := by
  simp only [signed_N, signed_ip, Prod.fst_sub, Prod.snd_sub, norm_sub_sq_real]; ring

end SignedAux

section SignedUnitary

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem sg_row_sq {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i : κ) :
    ∑ j, ‖M i j‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff.mp hM) i) i)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum, Complex.star_def] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem sg_col_sq {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i : κ) :
    ∑ j, ‖M j i‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff'.mp hM) i) i)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum, Complex.star_def] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem sg_row_off {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) {i j : κ} (hij : i ≠ j) :
    ‖M i j‖ ^ 2 ≤ 1 - ‖M i i‖ ^ 2 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
    (fun k _ _ => sq_nonneg ‖M i k‖)
  rw [Finset.sum_pair hij, sg_row_sq hM i] at h
  linarith

private theorem sg_col_off {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) {i j : κ} (hij : i ≠ j) :
    ‖M j i‖ ^ 2 ≤ 1 - ‖M i i‖ ^ 2 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
    (fun k _ _ => sq_nonneg ‖M k i‖)
  rw [Finset.sum_pair hij, sg_col_sq hM i] at h
  linarith

private theorem sg_cAp_nonneg {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i : κ) :
    0 ≤ cAp M i := by
  have h := Finset.single_le_sum (f := fun j => ‖M i j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [sg_row_sq hM i] at h
  rw [cAp]; linarith

/-- Orthonormal columns of a unitary matrix. -/
private theorem sg_cols {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (b b' : κ) :
    ∑ k, conj (M k b) * M k b' = if b = b' then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hM) b) b'
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply] at h
  exact h

/-- Orthonormal columns of the conjugate of a unitary matrix. -/
private theorem sg_cols_conj {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (b b' : κ) :
    ∑ k, conj (conj (M k b)) * conj (M k b') = if b = b' then 1 else 0 := by
  have h := sg_cols hM b b'
  calc ∑ k, conj (conj (M k b)) * conj (M k b') = conj (∑ k, conj (M k b) * M k b') := by
        rw [map_sum]; simp only [map_mul, Complex.conj_conj]
    _ = if b = b' then 1 else 0 := by rw [h]; split_ifs <;> simp

end SignedUnitary

section SignedMeasure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

@[fun_prop]
private theorem sg_cont_cmul {k : ℂ → ℂ} {p : ℂ → F × F} (hk : Continuous k) (hp : Continuous p) :
    Continuous fun g => cmul (k g) (p g) := by
  unfold cmul
  fun_prop

@[fun_prop]
private theorem sg_cont_ip {p q : ℂ → F × F} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun g => signed_ip (p g) (q g) := by
  unfold signed_ip
  fun_prop

omit [InnerProductSpace ℝ F] in
@[fun_prop]
private theorem sg_cont_N {p : ℂ → F × F} (hp : Continuous p) :
    Continuous fun g => signed_N (p g) := by
  unfold signed_N
  fun_prop

/-- The law `ν` of (37.3) has finite total mass. -/
private theorem sg_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw
  simp only
  set μ := (ProbabilityTheory.cauchyMeasure 0 b).withDensity
    fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

/-- `y ↦ γ(z(y))` is measurable. -/
private theorem sg_gamma_meas (s : ℂ) (β : ℝ) :
    Measurable fun y : ℝ => closeGamma s (closePhase β y) := by
  unfold closeGamma closePhase
  fun_prop

/-- `‖γ(z)‖ ≤ 1/(1 − |s|)` on the unit circle. -/
private theorem sg_gamma_le {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma s z‖ ≤ 1 / (1 - ‖s‖) := by
  have h1 : 1 - ‖s‖ ≤ ‖1 - s * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (s * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le (by linarith) h1

/-- `‖U‖ ≤ 2` on the unit circle. -/
private theorem sg_U_le_two {s z : ℂ} (hs : ‖s‖ ≤ 1) (hz : ‖z‖ = 1) : ‖closeU s z‖ ≤ 2 := by
  rcases hs.lt_or_eq with hs | hs
  · rw [closeU, norm_mul, Complex.norm_real, closeAperture]
    have hg := sg_gamma_le hs hz
    have h0 : 0 ≤ 1 - ‖s‖ ^ 2 := by nlinarith [norm_nonneg s]
    rw [Real.norm_of_nonneg h0]
    calc (1 - ‖s‖ ^ 2) * ‖closeGamma s z‖ ≤ (1 - ‖s‖ ^ 2) * (1 / (1 - ‖s‖)) :=
          mul_le_mul_of_nonneg_left hg h0
      _ = 1 + ‖s‖ := by
          have : 1 - ‖s‖ ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 2 := by linarith
  · rw [closeU, closeAperture, hs]; simp

/-- A continuous function of a bounded measurable `ℂ`-valued map is integrable for a finite
measure. -/
private theorem sg_integrable {E : Type*} [NormedAddCommGroup E] {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] {g : ℝ → ℂ} (hg : Measurable g) {R : ℝ} (hR : ∀ t, ‖g t‖ ≤ R)
    {Φ : ℂ → E} (hΦ : Continuous Φ) : Integrable (fun t => Φ (g t)) ρ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hΦ.continuousOn
  refine Integrable.of_bound (hΦ.comp_aestronglyMeasurable hg.aestronglyMeasurable) C
    (ae_of_all _ fun t => hC _ ?_)
  simpa using hR t

/-- `∫ Re(g k) = Re((∫ g) k)` and `∫ Re(ḡ k) = Re(conj(∫ g) k)`. -/
private theorem sg_int_re {ρ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g ρ) (k : ℂ) :
    ∫ t, (g t * k).re ∂ρ = ((∫ t, g t ∂ρ) * k).re := by
  rw [← integral_mul_const]
  exact integral_re (hg.mul_const k)

private theorem sg_int_re_conj {ρ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g ρ) (k : ℂ) :
    ∫ t, (conj (g t) * k).re ∂ρ = (conj (∫ t, g t ∂ρ) * k).re := by
  have e : ∀ x : ℂ, (conj x * k).re = (x * conj k).re := fun x => by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj]
  simp_rw [e]
  rw [sg_int_re hg]

end SignedMeasure

section SignedTerms

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- (41.29) as an algebraic identity: `A' = A + Φ`, `P' = μ' + |A'|²` with `μ' ≥ 0`,
`C₂ = (A/P) T`:
`(|A'|²/P')|T + ΔT|² − (|A|²/P)|T|² = 2⟨C₂, AΔT + ΦT + ΦΔT⟩ − |C₂|²(P' − P)
  + |A'(T + ΔT) − P'C₂|²/P'`. -/
theorem signed_identity (Ac Φ : ℂ) {P μ' : ℝ} (hP : 0 < P) (hμ : 0 ≤ μ') (T ΔT : F × F) :
    let P' := μ' + ‖Ac + Φ‖ ^ 2
    let C₂ := cmul (Ac / (P : ℂ)) T
    let V := cmul Ac ΔT + cmul Φ T + cmul Φ ΔT
    let Q := cmul (Ac + Φ) (T + ΔT) - cmul (P' : ℂ) C₂
    ‖Ac + Φ‖ ^ 2 / P' * (‖(T + ΔT).1‖ ^ 2 + ‖(T + ΔT).2‖ ^ 2) -
        ‖Ac‖ ^ 2 / P * (‖T.1‖ ^ 2 + ‖T.2‖ ^ 2) =
      2 * (inner ℝ C₂.1 V.1 + inner ℝ C₂.2 V.2) - (‖C₂.1‖ ^ 2 + ‖C₂.2‖ ^ 2) * (P' - P) +
        (‖Q.1‖ ^ 2 + ‖Q.2‖ ^ 2) / P' := by
  intro P' C₂ V Q
  change ‖Ac + Φ‖ ^ 2 / P' * signed_N (T + ΔT) - ‖Ac‖ ^ 2 / P * signed_N T =
    2 * signed_ip C₂ V - signed_N C₂ * (P' - P) + signed_N Q / P'
  have hV : V = cmul (Ac + Φ) (T + ΔT) - cmul Ac T := by
    simp only [V, cmul_add, cmul_add_left]; abel
  have hCT : signed_ip C₂ (cmul Ac T) = ‖Ac‖ ^ 2 / P * signed_N T := by
    simp only [C₂]
    rw [sgIp_cmul_cmul, sgH_self]
    have e : conj (Ac / (P : ℂ)) * Ac = ((‖Ac‖ ^ 2 / P : ℝ) : ℂ) := by
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      push_cast; ring
    rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hNC : signed_N C₂ = ‖Ac‖ ^ 2 / P ^ 2 * signed_N T := by
    simp only [C₂]
    rw [sgN_cmul, norm_div, Complex.norm_real, Real.norm_of_nonneg hP.le, div_pow]
  have hNQ : signed_N Q = ‖Ac + Φ‖ ^ 2 * signed_N (T + ΔT) -
      2 * P' * signed_ip C₂ (cmul (Ac + Φ) (T + ΔT)) + P' ^ 2 * signed_N C₂ := by
    simp only [Q]
    rw [sgN_sub, sgN_cmul, sgN_cmul, cmul_ofReal, sgIp_smul_right, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, sgIp_comm (cmul _ _) C₂]
    ring
  have hP'0 : 0 ≤ P' := by positivity
  rw [hV, sgIp_sub_right, hCT, hNQ, hNC]
  rcases hP'0.eq_or_lt with h0 | hpos
  · have hA : ‖Ac + Φ‖ ^ 2 = 0 := by
      have := sq_nonneg ‖Ac + Φ‖
      simp only [P'] at h0
      linarith
    have hA0 : Ac + Φ = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hA; exact hA
    rw [← h0, hA0, zero_cmul', sgIp_zero_right]
    simp only [norm_zero, div_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    field_simp
    ring
  · field_simp
    ring

/-- The new link weight in the form of (41.29): `ĥ'_ac = |A'|²/P'` with
`A' = A + UF`, `μ' = ϖ'_a ϖ'_c/(ϖ_a ϖ_c)`, for `S` unitary, `a ≠ c`, `a, c ≠ b`. -/
theorem signed_h_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a b c : κ} (hab : a ≠ b)
    (hcb : c ≠ b) (hac : a ≠ c) (ha : 0 < cAp S a) (hc : 0 < cAp S c) (hb : ‖S b b‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    let den : ℂ := (Real.sqrt (cAp S a * cAp S c) : ℂ)
    let A' := S a c / den +
      closeU (S b b) z * (S a b * S b c / ((closeAperture (S b b) : ℂ) * den))
    cH (redheffer S b z) a c =
      ‖A'‖ ^ 2 / (cAp (redheffer S b z) a * cAp (redheffer S b z) c / (cAp S a * cAp S c) +
        ‖A'‖ ^ 2) := by
  intro den A'
  have hm : 0 < cAp S a * cAp S c := mul_pos ha hc
  have hϖ : 0 < closeAperture (S b b) := by
    rw [closeAperture]; nlinarith [norm_nonneg (S b b)]
  have hden : den ≠ 0 := by
    simp only [den, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hm).ne'
  have hϖc : (closeAperture (S b b) : ℂ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have hA' : A' = redheffer S b z a c / den := by
    rw [redheffer_offLabel S b z hab hcb]
    simp only [A', closeU]
    field_simp
  have hAn : ‖A'‖ ^ 2 = ‖redheffer S b z a c‖ ^ 2 / (cAp S a * cAp S c) := by
    rw [hA', norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hm.le]
  have hd : 1 - z * S b b ≠ 0 := by
    intro h
    have h1 : ‖z * S b b‖ < 1 := by rw [norm_mul, hz, one_mul]; exact hb
    rw [show z * S b b = 1 by linear_combination -h, norm_one] at h1
    exact lt_irrefl _ h1
  have hSu := redheffer_mem_unitaryGroup' hS b hz.le hd
  set S' := redheffer S b z with hS'
  have hpa := sg_cAp_nonneg hSu a
  have hpc := sg_cAp_nonneg hSu c
  rw [hAn, cH, cU]
  rcases (mul_nonneg hpa hpc).eq_or_lt with h0 | hpos
  · have hx : ‖S' a c‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · have := sg_row_off hSu hac
        rw [cAp] at h
        nlinarith [sq_nonneg ‖S' a c‖]
      · have := sg_col_off hSu (Ne.symm hac)
        rw [cAp] at h
        nlinarith [sq_nonneg ‖S' a c‖]
    rw [hx, ← h0]
    simp
  · have h1 : cAp S' a ≠ 0 := fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
    have h2 : cAp S' c ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
    field_simp

/-- The integrand of (41.30) [eq:SB24] at the triple `(p, q, r)`: the first line of (41.29). -/
def signed_integrand (S : Matrix κ κ ℂ) (X : κ → F) (β : ℝ) (p q r : κ) (t : ℝ) : ℝ :=
  let z := closePhase β t
  let U := closeU (S q q) z
  let S' := redheffer S q z
  let den : ℂ := (Real.sqrt (cAp S p * cAp S r) : ℂ)
  let Ac := S p r / den
  let Fc := S p q * S q r / ((cAp S q : ℂ) * den)
  let P := 1 + cU S p r
  let P' := (cAp S' p * cAp S' r + ‖S' p r‖ ^ 2) / (cAp S p * cAp S r)
  let T₀ := vecY S X p r
  let ΔT := vecY S' X p r - T₀
  let C₂ := cmul (Ac / (P : ℂ)) T₀
  let V := cmul Ac ΔT + cmul (U * Fc) T₀ + cmul (U * Fc) ΔT
  2 * (inner ℝ C₂.1 V.1 + inner ℝ C₂.2 V.2) - (‖C₂.1‖ ^ 2 + ‖C₂.2‖ ^ 2) * (P' - P)

/-- The window `ℰ` of §41.2.3: the whole line for `w ≤ 1/32`, else `|U| ≤ R/8`. -/
def signed_window (S : Matrix κ κ ℂ) (β : ℝ) (p q r : κ) : Set ℝ :=
  if cU S p q + cU S q r ≤ 1 / 32 then Set.univ else
    {t : ℝ | ‖closeU (S q q) (closePhase β t)‖ ≤ 1 / (8 * (1 + cU S p q + cU S q r))}

/-- The integrand `X⁰|U||F||ΔT₀| + |U|²|F|²|ΔT₀|²` of (41.28) [eq:SB22]. -/
def signed_mix (S : Matrix κ κ ℂ) (X : κ → F) (β : ℝ) (p q r : κ) (t : ℝ) : ℝ :=
  let U := closeU (S q q) (closePhase β t)
  let Δ := vecY (redheffer S q (closePhase β t)) X p r - vecY S X p r
  let dd := ‖Δ.1‖ ^ 2 + ‖Δ.2‖ ^ 2
  Real.sqrt (cH S p r * vecYsq S X p r) * ‖U‖ *
      Real.sqrt (cU S p q * cU S q r) * Real.sqrt dd +
    ‖U‖ ^ 2 * (cU S p q * cU S q r) * dd

/-- `ΔT₀` of (41.26) [eq:SB20] as a function of `γ`. -/
def signed_dT (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) (g : ℂ) : F × F :=
  cmul (g * S a b) (vecY S X b c) + cmul (conj g * conj (S c b)) (vecY S X a b) +
    cmul (((‖g‖ ^ 2 : ℝ) : ℂ) * S a b * conj (S c b)) (vecY S X b b)

/-- `P'` of (41.27) [eq:SB21] as a function of `γ`. -/
def signed_Pf (S : Matrix κ κ ℂ) (a b c : κ) (g : ℂ) : ℝ :=
  ((1 - ‖S a a + g * S a b * S b a‖ ^ 2) * (1 - ‖S c c + g * S c b * S b c‖ ^ 2) +
    ‖S a c + g * S a b * S b c‖ ^ 2) / (cAp S a * cAp S c)

/-- The integrand of (41.30) [eq:SB24] as a function of `γ`. -/
def signed_phi (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) (g : ℂ) : ℝ :=
  let den : ℂ := (Real.sqrt (cAp S a * cAp S c) : ℂ)
  let Ac := S a c / den
  let Fc := S a b * S b c / ((cAp S b : ℂ) * den)
  let P := 1 + cU S a c
  let U := (closeAperture (S b b) : ℂ) * g
  let C₂ := cmul (Ac / (P : ℂ)) (vecY S X a c)
  2 * signed_ip C₂ (cmul Ac (signed_dT S X a b c g) + cmul (U * Fc) (vecY S X a c) +
      cmul (U * Fc) (signed_dT S X a b c g)) - signed_N C₂ * (signed_Pf S a b c g - P)

/-- The integrand of (41.28) [eq:SB22] as a function of `γ`. -/
def signed_phiMix (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) (g : ℂ) : ℝ :=
  let U := (closeAperture (S b b) : ℂ) * g
  Real.sqrt (cH S a c * vecYsq S X a c) * ‖U‖ * Real.sqrt (cU S a b * cU S b c) *
      Real.sqrt (signed_N (signed_dT S X a b c g)) +
    ‖U‖ ^ 2 * (cU S a b * cU S b c) * signed_N (signed_dT S X a b c g)

/-- The full-line mean `2h⟨T₀, 𝖤 ΔT₀⟩` of the `AΔT₀` term of (41.30) [eq:SB24]. -/
def signed_mean (S : Matrix κ κ ℂ) (X : κ → F) (ν : Measure ℝ) (β : ℝ) (a b c : κ) : ℝ :=
  let μ := closeMean ν β (S b b)
  let e := ∫ t, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν
  2 * cH S a c * signed_ip (vecY S X a c) (cmul (μ * S a b) (vecY S X b c) +
    cmul (conj μ * conj (S c b)) (vecY S X a b) + cmul ((e : ℂ) * S a b * conj (S c b))
      (vecY S X b b))

/-- The error terms of one triple in (41.30) [eq:SB24], besides (41.28) [eq:SB22]. -/
def signed_err (S : Matrix κ κ ℂ) (X : κ → F) (ν : Measure ℝ) (β Ct K : ℝ) (a b c : κ) : ℝ :=
  let h := cH S a c
  let n := vecYsq S X a c
  let u := cU S a b
  let v := cU S b c
  let ϖ := cAp S b
  K * h * n * ϖ * (u + v) +
    if u + v ≤ 1 / 32 then
      2 * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n * ‖closeMean ν β (S b b)‖
    else
      2 * Ct * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n +
        4 * Ct * h * Real.sqrt n * (‖S a b‖ * Real.sqrt (vecYsq S X b c) +
          ‖S c b‖ * Real.sqrt (vecYsq S X a b)) +
        4 * h * Real.sqrt n * (‖S a b‖ * ‖S c b‖ * ‖vecD S X b‖) / ϖ

/-- (41.26) [eq:SB20] in terms of `γ`. -/
private theorem sg_dT {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) {a b c : κ}
    (hab : a ≠ b) (hcb : c ≠ b) (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    vecY (redheffer S b z) X a c - vecY S X a c = signed_dT S X a b c (closeGamma (S b b) z) := by
  have hϖ : closeAperture (S b b) ≠ 0 := by
    rw [closeAperture]; nlinarith [norm_nonneg (S b b)]
  have hϖc : (closeAperture (S b b) : ℂ) ≠ 0 := by exact_mod_cast hϖ
  have h1 : closeU (S b b) z / (closeAperture (S b b) : ℂ) = closeGamma (S b b) z := by
    rw [closeU, mul_div_cancel_left₀ _ hϖc]
  have h2 : conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) =
      conj (closeGamma (S b b) z) := by
    rw [closeU, map_mul, Complex.conj_ofReal, mul_div_cancel_left₀ _ hϖc]
  have h3 : ‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 = ‖closeGamma (S b b) z‖ ^ 2 := by
    rw [closeU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hϖ)]
  rw [first_variation' hS X b hb hz hab hcb, h1, h2, h3]
  simp only [signed_dT]
  abel

omit [Fintype κ] in
/-- `P'` in terms of `γ`. -/
private theorem sg_Pf (S : Matrix κ κ ℂ) {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (z : ℂ) :
    (cAp (redheffer S b z) a * cAp (redheffer S b z) c + ‖redheffer S b z a c‖ ^ 2) /
        (cAp S a * cAp S c) = signed_Pf S a b c (closeGamma (S b b) z) := by
  rw [cAp, cAp, redheffer_offLabel S b z hab hab, redheffer_offLabel S b z hcb hcb,
    redheffer_offLabel S b z hab hcb]
  rfl

private theorem sg_F_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (β : ℝ)
    {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hb : ‖S b b‖ < 1) (hβ : 0 < β) (t : ℝ) :
    signed_integrand S X β a b c t =
        signed_phi S X a b c (closeGamma (S b b) (closePhase β t)) := by
  have hz : ‖closePhase β t‖ ≤ 1 := (norm_closePhase hβ t).le
  simp only [signed_integrand, signed_phi]
  rw [sg_dT hS X hab hcb hb hz, sg_Pf S hab hcb]
  rfl

private theorem sg_Mix_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (β : ℝ)
    {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hb : ‖S b b‖ < 1) (hβ : 0 < β) (t : ℝ) :
    signed_mix S X β a b c t = signed_phiMix S X a b c (closeGamma (S b b) (closePhase β t)) := by
  have hz : ‖closePhase β t‖ ≤ 1 := (norm_closePhase hβ t).le
  simp only [signed_mix, signed_phiMix]
  rw [sg_dT hS X hab hcb hb hz]
  rfl

private theorem sg_Phi_cont (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) :
    Continuous (signed_phi S X a b c) := by
  have hc : Continuous fun g : ℂ => conj g := Complex.continuous_conj
  unfold signed_phi signed_dT signed_Pf
  simp only []
  fun_prop

private theorem sg_PhiM_cont (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) :
    Continuous (signed_phiMix S X a b c) := by
  have hc : Continuous fun g : ℂ => conj g := Complex.continuous_conj
  unfold signed_phiMix signed_dT
  simp only []
  fun_prop


omit [Fintype κ] [DecidableEq κ] in
/-- The first line of (41.29) [eq:SB23] at one phase, bounded below: the `UFΔT₀` term by the
integrand of (41.28) [eq:SB22], `ΔP` by (41.27) [eq:SB21] with the phase-free `c₁`. -/
private theorem sg_point {Ac Fc U c₁ : ℂ} {P P' h uv w Ca : ℝ} (T ΔT : F × F) (hP1 : 1 ≤ P)
    (hh : h = ‖Ac‖ ^ 2 / P) (hF : ‖Fc‖ ^ 2 = uv)
    (hAp : |P' - P - (U * c₁).re| ≤ Ca * ‖U‖ ^ 2 * w ^ 2) :
    -2 * (Real.sqrt (h * signed_N T) * ‖U‖ * Real.sqrt uv * Real.sqrt (signed_N ΔT) +
        ‖U‖ ^ 2 * uv * signed_N ΔT) +
      (U * (2 * (signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc -
        (signed_N (cmul (Ac / (P : ℂ)) T) : ℂ) * c₁)).re -
      signed_N (cmul (Ac / (P : ℂ)) T) * (Ca * ‖U‖ ^ 2 * w ^ 2) + 2 * h * signed_ip T ΔT ≤
    2 * signed_ip (cmul (Ac / (P : ℂ)) T) (cmul Ac ΔT + cmul (U * Fc) T + cmul (U * Fc) ΔT) -
      signed_N (cmul (Ac / (P : ℂ)) T) * (P' - P) := by
  set C₂ := cmul (Ac / (P : ℂ)) T with hC₂
  have hP0 : 0 < P := by linarith
  have hNC : signed_N C₂ = ‖Ac‖ ^ 2 / P ^ 2 * signed_N T := by
    rw [hC₂, sgN_cmul, norm_div, Complex.norm_real, Real.norm_of_nonneg hP0.le, div_pow]
  have hNC0 : 0 ≤ signed_N C₂ := sgN_nonneg _
  have hNCh : signed_N C₂ ≤ h * signed_N T := by
    rw [hNC, hh]
    refine mul_le_mul_of_nonneg_right ?_ (sgN_nonneg T)
    rw [div_le_div_iff₀ (by positivity) hP0]
    have := sq_nonneg ‖Ac‖
    nlinarith [mul_nonneg this (show 0 ≤ P ^ 2 - P by nlinarith)]
  have e1 : signed_ip C₂ (cmul Ac ΔT) = h * signed_ip T ΔT := by
    rw [hC₂, sgIp_cmul_cmul]
    have e : conj (Ac / (P : ℂ)) * Ac = ((‖Ac‖ ^ 2 / P : ℝ) : ℂ) := by
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      push_cast; ring
    rw [e, Complex.re_ofReal_mul, ← hh]
    rfl
  have e2 : signed_ip C₂ (cmul (U * Fc) T) =
      (U * ((signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc)).re := by
    rw [hC₂, sgIp_cmul_cmul, sgH_self]
    congr 1
    ring
  have hFn : ‖Fc‖ = Real.sqrt uv := by
    rw [← hF, Real.sqrt_sq (norm_nonneg _)]
  have e3 : -(Real.sqrt (h * signed_N T) * ‖U‖ * Real.sqrt uv * Real.sqrt (signed_N ΔT)) ≤
      signed_ip C₂ (cmul (U * Fc) ΔT) := by
    have h1 := neg_abs_le (signed_ip C₂ (cmul (U * Fc) ΔT))
    have h2 := sgIp_abs_le C₂ (cmul (U * Fc) ΔT)
    rw [sgN_cmul (U * Fc) ΔT, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      norm_mul, hFn] at h2
    have h3 : Real.sqrt (signed_N C₂) ≤ Real.sqrt (h * signed_N T) := Real.sqrt_le_sqrt hNCh
    have h4 : 0 ≤ ‖U‖ * Real.sqrt uv * Real.sqrt (signed_N ΔT) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    nlinarith
  have e4 : P' - P ≤ (U * c₁).re + Ca * ‖U‖ ^ 2 * w ^ 2 := by
    have := (abs_le.mp hAp).2
    linarith
  have e5 : (U * (2 * (signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc - (signed_N C₂ : ℂ) * c₁)).re =
      2 * (U * ((signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc)).re - signed_N C₂ * (U * c₁).re := by
    have : U * (2 * (signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc - (signed_N C₂ : ℂ) * c₁) =
        ((2 : ℝ) : ℂ) * (U * ((signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc)) -
          (signed_N C₂ : ℂ) * (U * c₁) := by push_cast; ring
    rw [this, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [sgIp_add_right, sgIp_add_right, e1, e2, e5]
  have e6 := mul_le_mul_of_nonneg_left e4 hNC0
  have e7 : 0 ≤ ‖U‖ ^ 2 * uv * signed_N ΔT := by
    have : 0 ≤ uv := by rw [← hF]; positivity
    have := sgN_nonneg ΔT
    positivity
  nlinarith

omit [Fintype κ] [DecidableEq κ] in
/-- `|κ| ≤ 2|T₀|²√h|F| + 3h|T₀|²w` for the coefficient of `U` in `sg_point`. -/
private theorem sg_kappa_le {Ac Fc c₁ : ℂ} {P h uv w : ℝ} (T : F × F) (hP1 : 1 ≤ P)
    (hh : h = ‖Ac‖ ^ 2 / P) (hF : ‖Fc‖ ^ 2 = uv)
    (hc₁ : ‖c₁‖ ≤ 3 * Real.sqrt P * w) :
    ‖2 * (signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc -
      (signed_N (cmul (Ac / (P : ℂ)) T) : ℂ) * c₁‖ ≤
      2 * signed_N T * (Real.sqrt h * Real.sqrt uv) + 3 * h * signed_N T * w := by
  have hP0 : 0 < P := by linarith
  have hn := sgN_nonneg T
  have hFn : ‖Fc‖ = Real.sqrt uv := by
    rw [← hF, Real.sqrt_sq (norm_nonneg _)]
  have hAP : ‖Ac‖ / P ≤ Real.sqrt h := by
    rw [hh]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) hP0]
    have := sq_nonneg ‖Ac‖
    nlinarith [mul_nonneg this (show 0 ≤ P ^ 2 - P by nlinarith)]
  have hsP : Real.sqrt P ≤ P := by
    have h1 : 1 ≤ Real.sqrt P := by rw [Real.le_sqrt] <;> linarith
    have h2 := Real.mul_self_sqrt hP0.le
    nlinarith
  refine (norm_sub_le _ _).trans ?_
  have n1 : ‖2 * (signed_N T : ℂ) * conj (Ac / (P : ℂ)) * Fc‖ ≤
      2 * signed_N T * (Real.sqrt h * Real.sqrt uv) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hn, Real.norm_of_nonneg hP0.le, hFn]
    simp only [Complex.norm_ofNat]
    have := mul_le_mul_of_nonneg_right hAP (Real.sqrt_nonneg uv)
    have h2 : 0 ≤ 2 * signed_N T := by positivity
    nlinarith
  have n2 : ‖(signed_N (cmul (Ac / (P : ℂ)) T) : ℂ) * c₁‖ ≤ 3 * h * signed_N T * w := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sgN_nonneg _), sgN_cmul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hP0.le, hh]
    have hw : 0 ≤ w := by
      have := norm_nonneg c₁
      have := Real.sqrt_nonneg P
      by_contra hw
      push Not at hw
      have : 3 * Real.sqrt P * w ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hw.le
      have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
      have : 3 * Real.sqrt P * w < 0 := mul_neg_of_pos_of_neg (by positivity) hw
      linarith
    calc (‖Ac‖ / P) ^ 2 * signed_N T * ‖c₁‖ ≤ (‖Ac‖ / P) ^ 2 * signed_N T * (3 * Real.sqrt P * w) :=
          mul_le_mul_of_nonneg_left hc₁ (by positivity)
      _ = 3 * (‖Ac‖ ^ 2 / P ^ 2 * Real.sqrt P) * signed_N T * w := by ring
      _ ≤ 3 * (‖Ac‖ ^ 2 / P) * signed_N T * w := by
          gcongr
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hP0]
          have h1 := mul_le_mul_of_nonneg_right hsP hP0.le
          nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖Ac‖)]
  linarith

private theorem sg_ip_D (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) (T : F × F) (g : ℂ) :
    signed_ip T (signed_dT S X a b c g) = (g * (S a b * signed_H T (vecY S X b c))).re +
      (conj g * (conj (S c b) * signed_H T (vecY S X a b))).re +
      ‖g‖ ^ 2 * (S a b * conj (S c b) * signed_H T (vecY S X b b)).re := by
  unfold signed_dT
  rw [sgIp_add_right, sgIp_add_right, sgIp_cmul_right, sgIp_cmul_right, sgIp_cmul_right,
    mul_assoc g, mul_assoc (conj g), mul_assoc (((‖g‖ ^ 2 : ℝ) : ℂ) * S a b), mul_assoc,
    Complex.re_ofReal_mul, ← mul_assoc (S a b)]

private theorem sg_G_eq (S : Matrix κ κ ℂ) (X : κ → F) (ν : Measure ℝ) (β : ℝ) (a b c : κ) :
    signed_mean S X ν β a b c = 2 * cH S a c *
      ((closeMean ν β (S b b) * (S a b * signed_H (vecY S X a c) (vecY S X b c))).re +
        (conj (closeMean ν β (S b b)) *
          (conj (S c b) * signed_H (vecY S X a c) (vecY S X a b))).re +
        (∫ t, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν) *
          (S a b * conj (S c b) * signed_H (vecY S X a c) (vecY S X b b)).re) := by
  simp only [signed_mean]
  rw [sgIp_add_right, sgIp_add_right, sgIp_cmul_right, sgIp_cmul_right, sgIp_cmul_right]
  set μ := closeMean ν β (S b b)
  set e := ∫ t, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν
  have e3 : ((e : ℂ) * S a b * conj (S c b) * signed_H (vecY S X a c) (vecY S X b b)).re =
      e * (S a b * conj (S c b) * signed_H (vecY S X a c) (vecY S X b b)).re := by
    rw [show (e : ℂ) * S a b * conj (S c b) * signed_H (vecY S X a c) (vecY S X b b) =
      (e : ℂ) * (S a b * conj (S c b) * signed_H (vecY S X a c) (vecY S X b b)) by ring,
      Complex.re_ofReal_mul]
  rw [e3, mul_assoc μ, mul_assoc (conj μ)]


omit [Fintype κ] [DecidableEq κ] in
private theorem sg_NC_le {Ac : ℂ} {P h : ℝ} (T : F × F) (hP1 : 1 ≤ P) (hh : h = ‖Ac‖ ^ 2 / P) :
    signed_N (cmul (Ac / (P : ℂ)) T) ≤ h * signed_N T := by
  have hP0 : 0 < P := by linarith
  rw [sgN_cmul, norm_div, Complex.norm_real, Real.norm_of_nonneg hP0.le, div_pow, hh]
  refine mul_le_mul_of_nonneg_right ?_ (sgN_nonneg T)
  rw [div_le_div_iff₀ (by positivity) hP0]
  have := sq_nonneg ‖Ac‖
  nlinarith [mul_nonneg this (show 0 ≤ P ^ 2 - P by nlinarith)]

/-- `|D_b|² = |Ŷ_bb|²`. -/
private theorem sg_N_diag (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) :
    signed_N (vecY S X b b) = ‖vecD S X b‖ ^ 2 := by
  have h : (vecY S X b b).2 = 0 := by
    simp only [vecY, Complex.mul_conj, Complex.ofReal_im, zero_smul, Finset.sum_const_zero]
  rw [signed_N, h, norm_zero, vecD]
  ring

/-- The integral of the lower bound of `sg_point`, term by term. -/
private theorem sg_int_lb {ρ : Measure ℝ} {m : ℝ → ℝ} {U γ : ℝ → ℂ} (hm : Integrable m ρ)
    (hU : Integrable U ρ) (hU2 : Integrable (fun t => ‖U t‖ ^ 2) ρ) (hγ : Integrable γ ρ)
    (hγ2 : Integrable (fun t => ‖γ t‖ ^ 2) ρ) (κ' k1 k2 : ℂ) (K h k3 : ℝ) :
    ∫ t, (-2 * m t + (U t * κ').re - K * ‖U t‖ ^ 2 +
        2 * h * ((γ t * k1).re + (conj (γ t) * k2).re + ‖γ t‖ ^ 2 * k3)) ∂ρ =
      -2 * ∫ t, m t ∂ρ + ((∫ t, U t ∂ρ) * κ').re - K * ∫ t, ‖U t‖ ^ 2 ∂ρ +
        2 * h * (((∫ t, γ t ∂ρ) * k1).re + (conj (∫ t, γ t ∂ρ) * k2).re +
          (∫ t, ‖γ t‖ ^ 2 ∂ρ) * k3) := by
  have iUk : Integrable (fun t => (U t * κ').re) ρ := (hU.mul_const κ').re
  have iγ1 : Integrable (fun t => (γ t * k1).re) ρ := (hγ.mul_const k1).re
  have iγ2 : Integrable (fun t => (conj (γ t) * k2).re) ρ := by
    have e : (fun t => (conj (γ t) * k2).re) = fun t => (γ t * conj k2).re := by
      funext t; rw [← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [e]; exact (hγ.mul_const (conj k2)).re
  have iγ3 : Integrable (fun t => ‖γ t‖ ^ 2 * k3) ρ := hγ2.mul_const k3
  have i1 : Integrable (fun t => -2 * m t + (U t * κ').re) ρ := (hm.const_mul (-2)).add iUk
  have i2 : Integrable (fun t => -2 * m t + (U t * κ').re - K * ‖U t‖ ^ 2) ρ :=
    i1.sub (hU2.const_mul K)
  have i3 : Integrable (fun t => (γ t * k1).re + (conj (γ t) * k2).re) ρ := iγ1.add iγ2
  have i4 : Integrable (fun t => (γ t * k1).re + (conj (γ t) * k2).re + ‖γ t‖ ^ 2 * k3) ρ :=
    i3.add iγ3
  have i5 : Integrable (fun t => 2 * h * ((γ t * k1).re + (conj (γ t) * k2).re +
      ‖γ t‖ ^ 2 * k3)) ρ := i4.const_mul (2 * h)
  rw [integral_add i2 i5, integral_sub i1 (hU2.const_mul K),
    integral_add (hm.const_mul (-2)) iUk, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add i3 iγ3, integral_add iγ1 iγ2,
    sg_int_re hU, sg_int_re hγ, sg_int_re_conj hγ, integral_mul_const]


/-- At `ϖ_a ϖ_c = 0` the integrand of (41.30) [eq:SB24] vanishes. -/
private theorem sg_F_zero_ac (S : Matrix κ κ ℂ) (X : κ → F) (β : ℝ) {a b c : κ}
    (h : cAp S a * cAp S c = 0) (t : ℝ) : signed_integrand S X β a b c t = 0 := by
  simp only [signed_integrand, h, Real.sqrt_zero, Complex.ofReal_zero, div_zero, zero_div]
  simp [cmul]

/-- At `ϖ_b = 0` the closure does not change the rows `a, c`, and the integrand of (41.30)
[eq:SB24] vanishes. -/
private theorem sg_F_zero_b {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (β : ℝ)
    {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hpa : 0 < cAp S a) (hpc : 0 < cAp S c)
    (hb : cAp S b = 0) (t : ℝ) : signed_integrand S X β a b c t = 0 := by
  have hbb : ‖S b b‖ ^ 2 = 1 := by rw [cAp] at hb; linarith
  have hcol : ∀ k, k ≠ b → S k b = 0 := fun k hk => by
    have h1 := sg_col_off hS (Ne.symm hk)
    rw [hbb, sub_self] at h1
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S k b)])
  set z := closePhase β t
  have hrow : ∀ k, k ≠ b → ∀ l, redheffer S b z k l = S k l := by
    intro k hk l
    by_cases hl : l = b
    · subst hl; simp [redheffer, hk, hcol k hk]
    · simp [redheffer, hk, hl, hcol k hk]
  have hU : closeU (S b b) z = 0 := by
    rw [closeU, show closeAperture (S b b) = 0 from hb]; simp
  have hY : vecY (redheffer S b z) X a c = vecY S X a c := by
    simp only [vecY, hrow a hab, hrow c hcb]
  have hPa : cAp (redheffer S b z) a = cAp S a := by simp only [cAp, hrow a hab]
  have hPc : cAp (redheffer S b z) c = cAp S c := by simp only [cAp, hrow c hcb]
  have hac' : redheffer S b z a c = S a c := hrow a hab c
  have hPP : (cAp (redheffer S b z) a * cAp (redheffer S b z) c + ‖redheffer S b z a c‖ ^ 2) /
      (cAp S a * cAp S c) - (1 + cU S a c) = 0 := by
    rw [hPa, hPc, hac', cU]
    field_simp
    ring
  simp only [signed_integrand]
  rw [hY, hU, hPP, sub_self]
  simp [cmul]


/-- The lower bound of `sg_point` is integrable. -/
private theorem sg_int_lb_int {ρ : Measure ℝ} {m : ℝ → ℝ} {U γ : ℝ → ℂ} (hm : Integrable m ρ)
    (hU : Integrable U ρ) (hU2 : Integrable (fun t => ‖U t‖ ^ 2) ρ) (hγ : Integrable γ ρ)
    (hγ2 : Integrable (fun t => ‖γ t‖ ^ 2) ρ) (κ' k1 k2 : ℂ) (K h k3 : ℝ) :
    Integrable (fun t => -2 * m t + (U t * κ').re - K * ‖U t‖ ^ 2 +
        2 * h * ((γ t * k1).re + (conj (γ t) * k2).re + ‖γ t‖ ^ 2 * k3)) ρ := by
  have iUk : Integrable (fun t => (U t * κ').re) ρ := (hU.mul_const κ').re
  have iγ1 : Integrable (fun t => (γ t * k1).re) ρ := (hγ.mul_const k1).re
  have iγ2 : Integrable (fun t => (conj (γ t) * k2).re) ρ := by
    have e : (fun t => (conj (γ t) * k2).re) = fun t => (γ t * conj k2).re := by
      funext t; rw [← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [e]; exact (hγ.mul_const (conj k2)).re
  exact ((((hm.const_mul (-2)).add iUk).sub (hU2.const_mul K))).add
    (((iγ1.add iγ2).add (hγ2.mul_const k3)).const_mul (2 * h))

omit [Fintype κ] [DecidableEq κ] in
/-- `|A|² = û_ac`, `h = |A|²/P` and `|F|² = uv` at positive apertures. -/
private theorem sg_AF (S : Matrix κ κ ℂ) {a b c : κ} (hpa : 0 < cAp S a) (hpb : 0 < cAp S b)
    (hpc : 0 < cAp S c) :
    ‖S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ)‖ ^ 2 = cU S a c ∧
      cH S a c = ‖S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ)‖ ^ 2 / (1 + cU S a c) ∧
      ‖S a b * S b c / ((cAp S b : ℂ) * (Real.sqrt (cAp S a * cAp S c) : ℂ))‖ ^ 2 =
        cU S a b * cU S b c := by
  have hm : 0 < cAp S a * cAp S c := mul_pos hpa hpc
  have hA : ‖S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ)‖ ^ 2 = cU S a c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hm.le, cU]
  refine ⟨hA, by rw [hA]; rfl, ?_⟩
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hpb.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), cU, cU, div_pow,
    mul_pow, mul_pow, Real.sq_sqrt hm.le]
  field_simp

/-- The pointwise lower bound of one triple on `‖U‖w ≤ 5`, with `ΔT₀` expanded by (41.26)
[eq:SB20]. -/
private theorem sg_triple_pt {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {β : ℝ} (hβ : 0 < β) {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hb : ‖S b b‖ < 1)
    (hpa : 0 < cAp S a) (hpb : 0 < cAp S b) (hpc : 0 < cAp S c) {c₁ κ' k1 k2 : ℂ}
    {Ca k3 Kq : ℝ}
    (hκ' : κ' = 2 * (signed_N (vecY S X a c) : ℂ) *
          conj (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ)) *
          (S a b * S b c / ((cAp S b : ℂ) * (Real.sqrt (cAp S a * cAp S c) : ℂ))) -
        (signed_N (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ))
          (vecY S X a c)) : ℂ) * c₁)
    (hk1 : k1 = S a b * signed_H (vecY S X a c) (vecY S X b c))
    (hk2 : k2 = conj (S c b) * signed_H (vecY S X a c) (vecY S X a b))
    (hk3 : k3 = (S a b * conj (S c b) * signed_H (vecY S X a c) (vecY S X b b)).re)
    (hKq : Kq = signed_N (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) /
        ((1 + cU S a c : ℝ) : ℂ)) (vecY S X a c)) * (Ca * (cU S a b + cU S b c) ^ 2))
    (t : ℝ)
    (hA : |(cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
        ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) - (1 + cU S a c) -
        (closeU (S b b) (closePhase β t) * c₁).re| ≤
      Ca * ‖closeU (S b b) (closePhase β t)‖ ^ 2 * (cU S a b + cU S b c) ^ 2) :
    -2 * signed_mix S X β a b c t + (closeU (S b b) (closePhase β t) * κ').re -
      Kq * ‖closeU (S b b) (closePhase β t)‖ ^ 2 +
      2 * cH S a c * ((closeGamma (S b b) (closePhase β t) * k1).re +
        (conj (closeGamma (S b b) (closePhase β t)) * k2).re +
        ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 * k3) ≤
    signed_integrand S X β a b c t := by
  subst hκ' hk1 hk2 hk3 hKq
  obtain ⟨-, hh, hF⟩ := sg_AF S hpa hpb hpc
  have hP1 : 1 ≤ 1 + cU S a c := by
    have := div_nonneg (sq_nonneg ‖S a c‖) (mul_pos hpa hpc).le
    rw [cU]; linarith
  have hz := norm_closePhase hβ t
  have key := sg_point (vecY S X a c)
    (vecY (redheffer S b (closePhase β t)) X a c - vecY S X a c) hP1 hh hF hA
  have e := sg_ip_D S X a b c (vecY S X a c) (closeGamma (S b b) (closePhase β t))
  rw [← sg_dT hS X hab hcb hb hz.le] at e
  have hmix : signed_mix S X β a b c t =
      Real.sqrt (cH S a c * signed_N (vecY S X a c)) * ‖closeU (S b b) (closePhase β t)‖ *
        Real.sqrt (cU S a b * cU S b c) *
        Real.sqrt (signed_N (vecY (redheffer S b (closePhase β t)) X a c - vecY S X a c)) +
      ‖closeU (S b b) (closePhase β t)‖ ^ 2 * (cU S a b * cU S b c) *
        signed_N (vecY (redheffer S b (closePhase β t)) X a c - vecY S X a c) := rfl
  have hf : signed_integrand S X β a b c t =
      2 * signed_ip (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ))
          (vecY S X a c))
        (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ))
            (vecY (redheffer S b (closePhase β t)) X a c - vecY S X a c) +
          cmul (closeU (S b b) (closePhase β t) *
            (S a b * S b c / ((cAp S b : ℂ) * (Real.sqrt (cAp S a * cAp S c) : ℂ))))
            (vecY S X a c) +
          cmul (closeU (S b b) (closePhase β t) *
            (S a b * S b c / ((cAp S b : ℂ) * (Real.sqrt (cAp S a * cAp S c) : ℂ))))
            (vecY (redheffer S b (closePhase β t)) X a c - vecY S X a c)) -
      signed_N (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ))
          (vecY S X a c)) *
        ((cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
          ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) - (1 + cU S a c)) :=
    rfl
  rw [hmix, hf, ← e]
  have hq : signed_N (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ))
          (vecY S X a c)) * (Ca * (cU S a b + cU S b c) ^ 2) *
        ‖closeU (S b b) (closePhase β t)‖ ^ 2 =
      signed_N (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ))
          (vecY S X a c)) *
        (Ca * ‖closeU (S b b) (closePhase β t)‖ ^ 2 * (cU S a b + cU S b c) ^ 2) := by ring
  rw [hq]
  exact key

/-- The final arithmetic of one triple when `ℰ` is the whole line. -/
private theorem sg_case1 {G I Fi LB R1 J Kq κn μn ϖ n h s w Cg Ct Ca Cw e k3 : ℝ}
    {μ k1 k2 : ℂ} (hmono : LB ≤ Fi)
    (hcalc : LB = -2 * I + R1 - Kq * J + 2 * h * ((μ * k1).re + (conj μ * k2).re + e * k3))
    (hG : G = 2 * h * ((μ * k1).re + (conj μ * k2).re + e * k3))
    (hre : -(ϖ * μn * κn) ≤ R1) (hκ : κn ≤ 2 * n * s + 3 * h * n * w)
    (hμ : μn ≤ Cg) (hKq : Kq ≤ h * n * (Ca * w ^ 2)) (hJ : J ≤ Cw * ϖ * 2) (hJ0 : 0 ≤ J)
    (hw : w ≤ 1 / 32) (hw0 : 0 ≤ w) (hϖ : 0 ≤ ϖ) (hμ0 : 0 ≤ μn) (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hCt : 0 ≤ Ct) (hCa : 0 ≤ Ca) (hCw : 0 ≤ Cw) :
    G - 2 * I - ((3 * Cg + 3 * Ct + Ca * Cw) * h * n * ϖ * w + 2 * ϖ * s * n * μn) ≤ Fi := by
  have h1 : ϖ * μn * κn ≤ ϖ * μn * (2 * n * s + 3 * h * n * w) :=
    mul_le_mul_of_nonneg_left hκ (mul_nonneg hϖ hμ0)
  have h2 : ϖ * μn * (3 * h * n * w) ≤ ϖ * Cg * (3 * h * n * w) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ hϖ) (by positivity)
  have h3 : Kq * J ≤ h * n * (Ca * w ^ 2) * (Cw * ϖ * 2) :=
    mul_le_mul hKq hJ hJ0 (by positivity)
  have h4 : h * n * (Ca * w ^ 2) * (Cw * ϖ * 2) ≤ Ca * Cw * h * n * ϖ * w := by
    have h5 : w ^ 2 * 2 ≤ w := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ Ca * Cw * h * n * ϖ by positivity)
    nlinarith
  have h7 : 0 ≤ 3 * Ct * h * n * ϖ * w := by positivity
  rw [← hG] at hcalc
  nlinarith

/-- The final arithmetic of one triple when `ℰ = {|U| ≤ R/8}`. -/
private theorem sg_case2 {G I Fi LB R1 J Kq κn ϖ n h s w v₀ Cg Ct Ca Cw e e' k3 B C : ℝ}
    {μ m k1 k2 : ℂ} (hmono : LB ≤ Fi)
    (hcalc : LB = -2 * I + R1 - Kq * J +
      2 * h * (((μ - m) * k1).re + (conj (μ - m) * k2).re + (e - e') * k3))
    (hG : G = 2 * h * ((μ * k1).re + (conj μ * k2).re + e * k3))
    (hre : -(Ct * ϖ * κn) ≤ R1) (hκ : κn ≤ 2 * n * s + 3 * h * n * w)
    (hKq : Kq ≤ h * n * (Ca * w ^ 2)) (hJ : J ≤ Cw * ϖ * v₀) (hJ0 : 0 ≤ J)
    (hv : w ^ 2 * v₀ ≤ w) (htl : 2 * h * ((m * k1).re + (conj m * k2).re + e' * k3) ≤ B + C)
    (hw0 : 0 ≤ w) (hϖ : 0 ≤ ϖ) (hn : 0 ≤ n)
    (hh : 0 ≤ h) (hCg : 0 ≤ Cg) (hCt : 0 ≤ Ct) (hCa : 0 ≤ Ca) (hCw : 0 ≤ Cw) :
    G - 2 * I - ((3 * Cg + 3 * Ct + Ca * Cw) * h * n * ϖ * w +
      (2 * Ct * ϖ * s * n + B + C)) ≤ Fi := by
  have h1 : Ct * ϖ * κn ≤ Ct * ϖ * (2 * n * s + 3 * h * n * w) :=
    mul_le_mul_of_nonneg_left hκ (mul_nonneg hCt hϖ)
  have h3 : Kq * J ≤ h * n * (Ca * w ^ 2) * (Cw * ϖ * v₀) :=
    mul_le_mul hKq hJ hJ0 (by positivity)
  have h4 : h * n * (Ca * w ^ 2) * (Cw * ϖ * v₀) ≤ Ca * Cw * h * n * ϖ * w := by
    have h6 := mul_le_mul_of_nonneg_left hv (show 0 ≤ Ca * Cw * h * n * ϖ by positivity)
    nlinarith
  have h7 : 0 ≤ 3 * Cg * h * n * ϖ * w := by positivity
  have h8 : LB = -2 * I + R1 - Kq * J +
      (G - 2 * h * ((m * k1).re + (conj m * k2).re + e' * k3)) := by
    rw [hcalc, hG]; simp only [map_sub, sub_mul, Complex.sub_re]; ring
  nlinarith

/-- `w² R/8 ≤ w` for `R = 1/(1+w)`. -/
private theorem sg_v0_le {w : ℝ} (hw : 0 ≤ w) : w ^ 2 * (1 / (8 * (1 + w))) ≤ w := by
  rw [mul_one_div, div_le_iff₀ (by linarith)]
  nlinarith

omit [Fintype κ] [DecidableEq κ] in
/-- `t ∈ ℰ` gives `|U| w ≤ 5`. -/
private theorem sg_win_Uw {S : Matrix κ κ ℂ} {β : ℝ} (hβ : 0 < β) {a b c : κ}
    (hb : ‖S b b‖ ≤ 1) (hw0 : 0 ≤ cU S a b + cU S b c) {t : ℝ} (ht : t ∈ signed_window S β a b c) :
    ‖closeU (S b b) (closePhase β t)‖ * (cU S a b + cU S b c) ≤ 5 := by
  have hU2 := sg_U_le_two hb (norm_closePhase hβ t)
  unfold signed_window at ht
  split_ifs at ht with hw
  · nlinarith [norm_nonneg (closeU (S b b) (closePhase β t))]
  · have ht' : ‖closeU (S b b) (closePhase β t)‖ ≤ 1 / (8 * (1 + cU S a b + cU S b c)) := ht
    have h1 := mul_le_mul_of_nonneg_right ht' hw0
    have h2 : 1 / (8 * (1 + cU S a b + cU S b c)) * (cU S a b + cU S b c) ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
    linarith


/-- One triple of (41.30) [eq:SB24]: the integral of the first line of (41.29) [eq:SB23] over
`ℰ` is at least the full-line mean of the `AΔT₀` term, minus twice the integral of (41.28)
[eq:SB22] over `ℰ` and the remaining error terms. -/
private theorem sg_triple {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) {β : ℝ}
    (hβ : 0 < β) {ν : Measure ℝ} [IsFiniteMeasure ν] {Cw Ct Cg Ca : ℝ} (hCw : 0 ≤ Cw)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg) (hCa : 0 ≤ Ca)
    (hW : ∀ s : ℂ, ‖s‖ < 1 → ∀ r : ℝ, 0 < r → ∀ I : Set ℝ, MeasurableSet I →
      I ⊆ {y | ‖closeU s (closePhase β y)‖ ≤ r} →
      ∫ y in I, ‖closeU s (closePhase β y)‖ ^ 2 ∂ν ≤ Cw * closeAperture s * r)
    (hT : ∀ s : ℂ, ‖s‖ < 1 → ∀ v : ℝ, 0 < v →
      ‖∫ y, Set.indicator {y | ‖closeU s (closePhase β y)‖ ≤ v}
          (fun y => closeU s (closePhase β y)) y ∂ν‖ ≤ Ct * closeAperture s ∧
      ‖∫ y, Set.indicator {y | v < ‖closeU s (closePhase β y)‖}
          (fun y => closeU s (closePhase β y)) y ∂ν‖ ≤ 2 * Ct * closeAperture s)
    (hG : ∀ s : ℂ, ‖s‖ < 1 → ‖closeMean ν β s‖ ≤ Cg ∧
      ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s)
    (hAp : ∀ a b c : κ, a ≠ b → b ≠ c → a ≠ c → 0 < cAp S a → 0 < cAp S c → ‖S b b‖ < 1 →
      ∃ c₁ : ℂ, ‖c₁‖ ≤ 3 * Real.sqrt (1 + cU S a c) * (cU S a b + cU S b c) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ‖closeU (S b b) z‖ * (cU S a b + cU S b c) ≤ 5 →
          |(cAp (redheffer S b z) a * cAp (redheffer S b z) c + ‖redheffer S b z a c‖ ^ 2) /
              (cAp S a * cAp S c) - (1 + cU S a c) - (closeU (S b b) z * c₁).re| ≤
            Ca * ‖closeU (S b b) z‖ ^ 2 * (cU S a b + cU S b c) ^ 2)
    {a b c : κ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    signed_mean S X ν β a b c - 2 * ∫ t in signed_window S β a b c, signed_mix S X β a b c t ∂ν -
        signed_err S X ν β Ct (3 * Cg + 3 * Ct + Ca * Cw) a b c ≤
      ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν := by
  have hcb : c ≠ b := Ne.symm hbc
  have hpa0 := sg_cAp_nonneg hS a
  have hpb0 := sg_cAp_nonneg hS b
  have hpc0 := sg_cAp_nonneg hS c
  have hu0 : 0 ≤ cU S a b := div_nonneg (sq_nonneg _) (mul_nonneg hpa0 hpb0)
  have hv0 : 0 ≤ cU S b c := div_nonneg (sq_nonneg _) (mul_nonneg hpb0 hpc0)
  have hz0 : 0 ≤ cU S a c := div_nonneg (sq_nonneg _) (mul_nonneg hpa0 hpc0)
  have hh0 : 0 ≤ cH S a c := div_nonneg hz0 (by linarith)
  have hn0 : 0 ≤ vecYsq S X a c := sgN_nonneg _
  have hmix0 : 0 ≤ ∫ t in signed_window S β a b c, signed_mix S X β a b c t ∂ν := by
    refine integral_nonneg fun t => ?_
    have := sgN_nonneg (vecY (redheffer S b (closePhase β t)) X a c - vecY S X a c)
    unfold signed_N at this
    simp only [signed_mix]
    positivity
  have hErr0 : 0 ≤ signed_err S X ν β Ct (3 * Cg + 3 * Ct + Ca * Cw) a b c := by
    simp only [signed_err]
    split_ifs <;> positivity
  -- `ϖ_a ϖ_c = 0`
  by_cases hd1 : cAp S a * cAp S c = 0
  · have hG0 : signed_mean S X ν β a b c = 0 := by
      have : cH S a c = 0 := by simp [cH, cU, hd1]
      simp only [signed_mean, this]; ring
    have hF0 : ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν = 0 := by
      simp [sg_F_zero_ac S X β hd1]
    linarith
  have hpa : 0 < cAp S a := lt_of_le_of_ne hpa0 (fun h => hd1 (by rw [← h, zero_mul]))
  have hpc : 0 < cAp S c := lt_of_le_of_ne hpc0 (fun h => hd1 (by rw [← h, mul_zero]))
  -- `ϖ_b = 0`
  by_cases hd2 : cAp S b = 0
  · have hbb2 : ‖S b b‖ ^ 2 = 1 := by rw [cAp] at hd2; linarith
    have hbb : ‖S b b‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hbb2
    have hcol : ∀ k, k ≠ b → S k b = 0 := fun k hk => by
      have h1 := sg_col_off hS (Ne.symm hk)
      rw [hbb2, sub_self] at h1
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S k b)])
    have hG0 : signed_mean S X ν β a b c = 0 := by
      have hμ : closeMean ν β (S b b) = 0 := by simp [closeMean, hbb]
      simp only [signed_mean, hμ, hcol a hab, hcol c hcb]
      simp [cmul, signed_ip]
    have hF0 : ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν = 0 := by
      simp [sg_F_zero_b hS X β hab hcb hpa hpc hd2]
    linarith
  have hpb : 0 < cAp S b := lt_of_le_of_ne hpb0 (Ne.symm hd2)
  have hb : ‖S b b‖ < 1 := by
    have : ‖S b b‖ ^ 2 < 1 := by rw [cAp] at hpb; linarith
    nlinarith [norm_nonneg (S b b)]
  -- the main case `ϖ_a, ϖ_b, ϖ_c > 0`
  have hϖ : closeAperture (S b b) = cAp S b := rfl
  have hγm : Measurable fun t => closeGamma (S b b) (closePhase β t) := sg_gamma_meas _ β
  have hγb : ∀ t, ‖closeGamma (S b b) (closePhase β t)‖ ≤ 1 / (1 - ‖S b b‖) :=
    fun t => sg_gamma_le hb (norm_closePhase hβ t)
  have hUm : Measurable fun t => closeU (S b b) (closePhase β t) := measurable_const.mul hγm
  have iγ : Integrable (fun t => closeGamma (S b b) (closePhase β t)) ν :=
    sg_integrable (Φ := fun g => g) hγm hγb continuous_id
  have iγ2 : Integrable (fun t => ‖closeGamma (S b b) (closePhase β t)‖ ^ 2) ν :=
    sg_integrable (Φ := fun g => ‖g‖ ^ 2) hγm hγb (by fun_prop)
  have iU : Integrable (fun t => closeU (S b b) (closePhase β t)) ν :=
    sg_integrable (Φ := fun g => (closeAperture (S b b) : ℂ) * g) hγm hγb (by fun_prop)
  have iU2 : Integrable (fun t => ‖closeU (S b b) (closePhase β t)‖ ^ 2) ν :=
    sg_integrable (Φ := fun g => ‖(closeAperture (S b b) : ℂ) * g‖ ^ 2) hγm hγb (by fun_prop)
  have iF : Integrable (signed_integrand S X β a b c) ν := by
    have e : signed_integrand S X β a b c =
        fun t => signed_phi S X a b c (closeGamma (S b b) (closePhase β t)) :=
      funext (sg_F_eq hS X β hab hcb hb hβ)
    rw [e]; exact sg_integrable hγm hγb (sg_Phi_cont S X a b c)
  have iM : Integrable (signed_mix S X β a b c) ν := by
    have e : signed_mix S X β a b c =
        fun t => signed_phiMix S X a b c (closeGamma (S b b) (closePhase β t)) :=
      funext (sg_Mix_eq hS X β hab hcb hb hβ)
    rw [e]; exact sg_integrable hγm hγb (sg_PhiM_cont S X a b c)
  have hw0 : 0 ≤ cU S a b + cU S b c := add_nonneg hu0 hv0
  have hℰm : MeasurableSet (signed_window S β a b c) := by
    unfold signed_window
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_le hUm.norm measurable_const
  -- the data of the triple
  have hP1 : 1 ≤ 1 + cU S a c := by linarith
  obtain ⟨-, hh, hF⟩ := sg_AF S hpa hpb hpc
  obtain ⟨c₁, hc₁, hAc⟩ := hAp a b c hab hbc hac hpa hpc hb
  obtain ⟨κ', hκ'⟩ : ∃ x : ℂ, x = 2 * (signed_N (vecY S X a c) : ℂ) *
          conj (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ)) *
          (S a b * S b c / ((cAp S b : ℂ) * (Real.sqrt (cAp S a * cAp S c) : ℂ))) -
        (signed_N (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) / ((1 + cU S a c : ℝ) : ℂ))
          (vecY S X a c)) : ℂ) * c₁ := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ x : ℂ, x = S a b * signed_H (vecY S X a c) (vecY S X b c) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ x : ℂ, x = conj (S c b) * signed_H (vecY S X a c) (vecY S X a b) :=
    ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ x : ℝ,
      x = (S a b * conj (S c b) * signed_H (vecY S X a c) (vecY S X b b)).re := ⟨_, rfl⟩
  obtain ⟨Kq, hKq⟩ : ∃ x : ℝ, x = signed_N (cmul (S a c / (Real.sqrt (cAp S a * cAp S c) : ℂ) /
        ((1 + cU S a c : ℝ) : ℂ)) (vecY S X a c)) * (Ca * (cU S a b + cU S b c) ^ 2) :=
    ⟨_, rfl⟩
  have hκ : ‖κ'‖ ≤ 2 * vecYsq S X a c * (Real.sqrt (cH S a c) *
      Real.sqrt (cU S a b * cU S b c)) + 3 * cH S a c * vecYsq S X a c *
        (cU S a b + cU S b c) := by
    rw [hκ']; exact sg_kappa_le (vecY S X a c) hP1 hh hF hc₁
  have hKqle : Kq ≤ cH S a c * vecYsq S X a c * (Ca * (cU S a b + cU S b c) ^ 2) := by
    rw [hKq]
    exact mul_le_mul_of_nonneg_right (sg_NC_le (vecY S X a c) hP1 hh) (by positivity)
  have hpt : ∀ t ∈ signed_window S β a b c,
      -2 * signed_mix S X β a b c t + (closeU (S b b) (closePhase β t) * κ').re -
        Kq * ‖closeU (S b b) (closePhase β t)‖ ^ 2 +
        2 * cH S a c * ((closeGamma (S b b) (closePhase β t) * k1).re +
          (conj (closeGamma (S b b) (closePhase β t)) * k2).re +
          ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 * k3) ≤ signed_integrand S X β a b c t :=
    fun t ht => sg_triple_pt hS X hβ hab hcb hb hpa hpb hpc hκ' hk1 hk2 hk3 hKq t
      (hAc _ (norm_closePhase hβ t) (sg_win_Uw hβ hb.le hw0 ht))
  have ilb := sg_int_lb_int iM iU iU2 iγ iγ2 κ' k1 k2 Kq (cH S a c) k3
  have hmono := setIntegral_mono_on ilb.integrableOn iF.integrableOn hℰm hpt
  have hcalc := sg_int_lb (ρ := ν.restrict (signed_window S β a b c)) iM.restrict iU.restrict
    iU2.restrict iγ.restrict iγ2.restrict κ' k1 k2 Kq (cH S a c) k3
  have hGeq := sg_G_eq S X ν β a b c
  rw [← hk1, ← hk2, ← hk3] at hGeq
  have hμ : ∫ t, closeGamma (S b b) (closePhase β t) ∂ν = closeMean ν β (S b b) := by
    simp only [closeMean, hb.ne, ite_false]
  obtain ⟨hμC, he⟩ := hG (S b b) hb
  rw [hϖ] at he
  have hUγ : ∀ E : Set ℝ, ∫ t in E, closeU (S b b) (closePhase β t) ∂ν =
      (cAp S b : ℂ) * ∫ t in E, closeGamma (S b b) (closePhase β t) ∂ν := fun E => by
    rw [← integral_const_mul]; rfl
  by_cases hw32 : cU S a b + cU S b c ≤ 1 / 32
  · -- `ℰ` is the whole line
    have hwin : signed_window S β a b c = Set.univ := by simp only [signed_window, hw32, ↓reduceIte]
    simp only [signed_err, hw32, ↓reduceIte]
    rw [hwin, Measure.restrict_univ] at hmono hcalc ⊢
    have hJ : ∫ t, ‖closeU (S b b) (closePhase β t)‖ ^ 2 ∂ν ≤ Cw * cAp S b * 2 := by
      have := hW (S b b) hb 2 two_pos Set.univ MeasurableSet.univ
        (fun t _ => sg_U_le_two hb.le (norm_closePhase hβ t))
      rwa [Measure.restrict_univ] at this
    have hU1 := hUγ Set.univ
    rw [Measure.restrict_univ, hμ] at hU1
    have hre : -(cAp S b * ‖closeMean ν β (S b b)‖ * ‖κ'‖) ≤
        ((∫ t, closeU (S b b) (closePhase β t) ∂ν) * κ').re := by
      have := neg_le_of_abs_le (Complex.abs_re_le_norm
        ((cAp S b : ℂ) * closeMean ν β (S b b) * κ'))
      rw [hU1]
      rwa [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpb0] at this
    rw [hμ] at hcalc
    exact sg_case1 hmono hcalc hGeq hre hκ hμC hKqle hJ (integral_nonneg fun t => sq_nonneg _) hw32
      hw0 hpb0 (norm_nonneg _) hn0 hh0 hCt hCa hCw
  · -- `ℰ = {|U| ≤ R/8}`
    have hv₀ : 0 < 1 / (8 * (1 + cU S a b + cU S b c)) := by
      have : 0 < 8 * (1 + cU S a b + cU S b c) := by linarith
      positivity
    have hwin : signed_window S β a b c =
        {t | ‖closeU (S b b) (closePhase β t)‖ ≤ 1 / (8 * (1 + cU S a b + cU S b c))} := by
      simp only [signed_window, hw32, ↓reduceIte]
    simp only [signed_err, hw32, ↓reduceIte]
    rw [hwin] at hmono hcalc hℰm
    rw [hwin]
    have hℰc : {t | ‖closeU (S b b) (closePhase β t)‖ ≤ 1 / (8 * (1 + cU S a b + cU S b c))}ᶜ =
        {t | 1 / (8 * (1 + cU S a b + cU S b c)) < ‖closeU (S b b) (closePhase β t)‖} := by
      ext t; simp
    have hUE : ‖∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}, closeU (S b b) (closePhase β t) ∂ν‖ ≤
          Ct * cAp S b := by
      rw [← integral_indicator hℰm]
      exact (hT (S b b) hb _ hv₀).1
    have hm : ‖∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}ᶜ, closeGamma (S b b) (closePhase β t) ∂ν‖ ≤
          2 * Ct := by
      have h2 := (hT (S b b) hb _ hv₀).2
      rw [integral_indicator (hℰc ▸ hℰm.compl), ← hℰc, hUγ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpb0, hϖ] at h2
      nlinarith [norm_nonneg (∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}ᶜ, closeGamma (S b b) (closePhase β t) ∂ν)]
    have hJ : ∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}, ‖closeU (S b b) (closePhase β t)‖ ^ 2 ∂ν ≤
          Cw * cAp S b * (1 / (8 * (1 + cU S a b + cU S b c))) :=
      hW (S b b) hb _ hv₀ _ hℰm subset_rfl
    have hγE := integral_add_compl hℰm iγ
    have hγ2E := integral_add_compl hℰm iγ2
    have he'0 : 0 ≤ ∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}ᶜ, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν :=
      integral_nonneg fun t => sq_nonneg _
    have he'e := setIntegral_le_integral (s := {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}ᶜ) iγ2 (ae_of_all _ fun t => sq_nonneg _)
    rw [hμ] at hγE
    have hre : -(Ct * cAp S b * ‖κ'‖) ≤ ((∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}, closeU (S b b) (closePhase β t) ∂ν) * κ').re := by
      have := neg_le_of_abs_le (Complex.abs_re_le_norm
        ((∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
          1 / (8 * (1 + cU S a b + cU S b c))}, closeU (S b b) (closePhase β t) ∂ν) * κ'))
      rw [norm_mul] at this
      have h2 := mul_le_mul_of_nonneg_right hUE (norm_nonneg κ')
      linarith
    -- the tail of the `AΔT₀` term
    have hk1n : ‖k1‖ ≤ ‖S a b‖ * Real.sqrt (vecYsq S X a c) * Real.sqrt (vecYsq S X b c) := by
      rw [hk1, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sgH_norm_le _ _) (norm_nonneg _)
    have hk2n : ‖k2‖ ≤ ‖S c b‖ * Real.sqrt (vecYsq S X a c) * Real.sqrt (vecYsq S X a b) := by
      rw [hk2, norm_mul, Complex.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sgH_norm_le _ _) (norm_nonneg _)
    have hk3n : |k3| ≤ ‖S a b‖ * ‖S c b‖ * Real.sqrt (vecYsq S X a c) * ‖vecD S X b‖ := by
      rw [hk3]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have h1 := sgH_norm_le (vecY S X a c) (vecY S X b b)
      rw [sg_N_diag, Real.sqrt_sq (norm_nonneg _)] at h1
      have := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (norm_nonneg (S a b)) (norm_nonneg (S c b)))
      calc ‖S a b‖ * ‖S c b‖ * ‖signed_H (vecY S X a c) (vecY S X b b)‖ ≤
            ‖S a b‖ * ‖S c b‖ * (Real.sqrt (vecYsq S X a c) * ‖vecD S X b‖) := this
        _ = _ := by ring
    obtain ⟨m, hmdef⟩ : ∃ x : ℂ, x = ∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}ᶜ, closeGamma (S b b) (closePhase β t) ∂ν :=
      ⟨_, rfl⟩
    obtain ⟨e', he'def⟩ : ∃ x : ℝ, x = ∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}ᶜ, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν :=
      ⟨_, rfl⟩
    rw [← hmdef] at hm hγE
    rw [← he'def] at hγ2E he'0 he'e
    have htl : 2 * cH S a c * ((m * k1).re + (conj m * k2).re + e' * k3) ≤
        4 * Ct * cH S a c * Real.sqrt (vecYsq S X a c) * (‖S a b‖ *
          Real.sqrt (vecYsq S X b c) + ‖S c b‖ * Real.sqrt (vecYsq S X a b)) +
        4 * cH S a c * Real.sqrt (vecYsq S X a c) * (‖S a b‖ * ‖S c b‖ * ‖vecD S X b‖) /
          cAp S b := by
      have t1 : (m * k1).re ≤ 2 * Ct * (‖S a b‖ * Real.sqrt (vecYsq S X a c) *
          Real.sqrt (vecYsq S X b c)) := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul]
        exact mul_le_mul hm hk1n (norm_nonneg _) (by positivity)
      have t2 : (conj m * k2).re ≤ 2 * Ct * (‖S c b‖ * Real.sqrt (vecYsq S X a c) *
          Real.sqrt (vecYsq S X a b)) := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul hm hk2n (norm_nonneg _) (by positivity)
      have t3 : e' * k3 ≤ 2 / cAp S b * (‖S a b‖ * ‖S c b‖ * Real.sqrt (vecYsq S X a c) *
          ‖vecD S X b‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg he'0]
        exact mul_le_mul (he'e.trans he) hk3n (abs_nonneg _) (by positivity)
      have t4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3)
        (show 0 ≤ 2 * cH S a c by positivity)
      have e : 2 * cH S a c * (2 * Ct * (‖S a b‖ * Real.sqrt (vecYsq S X a c) *
          Real.sqrt (vecYsq S X b c)) + 2 * Ct * (‖S c b‖ * Real.sqrt (vecYsq S X a c) *
          Real.sqrt (vecYsq S X a b)) + 2 / cAp S b * (‖S a b‖ * ‖S c b‖ *
          Real.sqrt (vecYsq S X a c) * ‖vecD S X b‖)) =
          4 * Ct * cH S a c * Real.sqrt (vecYsq S X a c) * (‖S a b‖ *
          Real.sqrt (vecYsq S X b c) + ‖S c b‖ * Real.sqrt (vecYsq S X a b)) +
          4 * cH S a c * Real.sqrt (vecYsq S X a c) * (‖S a b‖ * ‖S c b‖ * ‖vecD S X b‖) /
          cAp S b := by
        field_simp
        ring
      linarith
    have hγE' : ∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}, closeGamma (S b b) (closePhase β t) ∂ν =
          closeMean ν β (S b b) - m := by
      rw [← hγE]; ring
    have hγ2E' : ∫ t in {t | ‖closeU (S b b) (closePhase β t)‖ ≤
        1 / (8 * (1 + cU S a b + cU S b c))}, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν =
          (∫ t, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν) - e' := by
      rw [← hγ2E]; ring
    rw [hγE', hγ2E'] at hcalc
    have hv : (cU S a b + cU S b c) ^ 2 * (1 / (8 * (1 + cU S a b + cU S b c))) ≤
        cU S a b + cU S b c := by
      have := sg_v0_le hw0
      rwa [← add_assoc] at this
    exact sg_case2 hmono hcalc hGeq hre hκ hKqle hJ (integral_nonneg fun t => sq_nonneg _) hv htl
      hw0 hpb0 hn0 hh0 hCg hCt hCa hCw


omit [Fintype κ] in
/-- Swapping two summation indices over the off-diagonal of `s`. -/
private theorem sg_swap_in (s : Finset κ) (f : κ → κ → ℝ) :
    ∑ b ∈ s, ∑ c ∈ s.erase b, f b c = ∑ c ∈ s, ∑ b ∈ s.erase c, f b c :=
  Finset.sum_comm' fun x y => by simp only [Finset.mem_erase]; tauto

omit [Fintype κ] in
/-- Swapping the first two indices of a triple sum over distinct indices. -/
private theorem sg_swap12 (s : Finset κ) (g : κ → κ → κ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, g a b c =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, g b a c := by
  rw [sg_swap_in s (fun a b => ∑ c ∈ (s.erase a).erase b, g a b c)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.erase_right_comm]

omit [Fintype κ] in
/-- Swapping the last two indices of a triple sum over distinct indices. -/
private theorem sg_swap23 (s : Finset κ) (g : κ → κ → κ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, g a b c =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, g a c b :=
  Finset.sum_congr rfl fun a _ => sg_swap_in (s.erase a) (fun b c => g a b c)

omit [Fintype κ] in
/-- Swapping the first and last indices of a triple sum over distinct indices. -/
private theorem sg_swap13 (s : Finset κ) (g : κ → κ → κ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, g a b c =
      ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ (s.erase a).erase b, g c b a := by
  rw [sg_swap23 s g, sg_swap12 s (fun a b c => g a c b), sg_swap23 s (fun a b c => g b c a)]

/-- `2X ≤ εa + b/ε` when `X² ≤ ab`. -/
private theorem sg_amgm {ε a b X : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : X ^ 2 ≤ a * b) : 2 * X ≤ ε * a + b / ε := by
  have h0 : 0 ≤ ε * a + b / ε := by positivity
  have h1 : (2 * X) ^ 2 ≤ (ε * a + b / ε) ^ 2 := by
    have e : (ε * a + b / ε) ^ 2 = (ε * a - b / ε) ^ 2 + 4 * a * b := by
      field_simp; ring
    rw [e]; nlinarith [sq_nonneg (ε * a - b / ε)]
  exact (abs_le_of_sq_le_sq' h1 h0).2

/-- `Z ≤ εX + Y/ε` for all `ε > 0` gives `Z ≤ 2√(XY)`. -/
private theorem sg_eps {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ ε : ℝ, 0 < ε → Z ≤ ε * X + Y / ε) : Z ≤ 2 * Real.sqrt (X * Y) := by
  rcases hX.lt_or_eq with hX | hX
  · rcases hY.lt_or_eq with hY | hY
    · obtain ⟨x, hx0, rfl⟩ : ∃ x, 0 < x ∧ X = x ^ 2 :=
        ⟨Real.sqrt X, Real.sqrt_pos.mpr hX, (Real.sq_sqrt hX.le).symm⟩
      obtain ⟨y, hy0, rfl⟩ : ∃ y, 0 < y ∧ Y = y ^ 2 :=
        ⟨Real.sqrt Y, Real.sqrt_pos.mpr hY, (Real.sq_sqrt hY.le).symm⟩
      have := h (y / x) (by positivity)
      have e : y / x * x ^ 2 + y ^ 2 / (y / x) = 2 * Real.sqrt (x ^ 2 * y ^ 2) := by
        rw [← mul_pow, Real.sqrt_sq (by positivity)]
        field_simp
        ring
      linarith
    · subst hY
      by_contra hZ
      push Not at hZ
      have hZ0 : 0 < Z := lt_of_le_of_lt (by positivity) hZ
      have := h (Z / (2 * X)) (by positivity)
      have e : Z / (2 * X) * X + 0 / (Z / (2 * X)) = Z / 2 := by
        field_simp
        ring
      linarith
  · subst hX
    by_contra hZ
    push Not at hZ
    have hZ0 : 0 < Z := lt_of_le_of_lt (by positivity) hZ
    have := h (2 * (Y + 1) / Z) (by positivity)
    have e : 2 * (Y + 1) / Z * 0 + Y / (2 * (Y + 1) / Z) = Y * Z / (2 * (Y + 1)) := by
      field_simp
      ring
    have e2 : Y * Z / (2 * (Y + 1)) < Z := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith


/-- `|Y_ki|² = |Y_ik|²`. -/
private theorem sg_Ysq_symm (S : Matrix κ κ ℂ) (X : κ → F) (i k : κ) :
    vecYsq S X k i = vecYsq S X i k := by
  have h1 : (vecY S X k i).1 = (vecY S X i k).1 := by
    simp only [vecY]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
    · by_cases h : i = k
      · subst h; rfl
      · simp [h, Ne.symm h]
  have h2 : (vecY S X k i).2 = -(vecY S X i k).2 := by
    simp only [vecY]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← neg_smul]
    congr 1
    rw [← Complex.conj_im, map_mul, Complex.conj_conj, mul_comm]
  rw [vecYsq, vecYsq, h1, h2, norm_neg]

omit [Fintype κ] [DecidableEq κ] in
/-- `Ŝ_ba = Ŝ_ab` for a symmetric matrix. -/
private theorem sg_symm {S : Matrix κ κ ℂ} (hSs : Sᵀ = S) (a b : κ) : S b a = S a b := by
  have := congrFun (congrFun hSs a) b
  rwa [Matrix.transpose_apply] at this

/-- The first `μ` term of (41.30) [eq:SB24], summed over the closing label. -/
private theorem sg_A1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (𝒜 : Finset κ) (μ : κ → ℂ) :
    ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, signed_N (∑ b ∈ (𝒜.erase a).erase c,
        cmul (μ b * S a b) (vecY S X b c)) ≤
      4 * ∑ b ∈ 𝒜, ‖μ b‖ ^ 2 * cRowE S X b := by
  rw [sg_swap_in 𝒜 (fun a c => signed_N (∑ b ∈ (𝒜.erase a).erase c,
    cmul (μ b * S a b) (vecY S X b c)))]
  have h1 : ∀ c ∈ 𝒜, ∑ a ∈ 𝒜.erase c, signed_N (∑ b ∈ (𝒜.erase a).erase c,
      cmul (μ b * S a b) (vecY S X b c)) ≤
        4 * ∑ b ∈ 𝒜.erase c, ‖μ b‖ ^ 2 * vecYsq S X b c := by
    intro c _
    have e : ∀ a, ∑ b ∈ (𝒜.erase a).erase c, cmul (μ b * S a b) (vecY S X b c) =
        ∑ b ∈ (𝒜.erase c).erase a, cmul (S a b) (cmul (μ b) (vecY S X b c)) := fun a => by
      rw [Finset.erase_right_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [cmul_cmul, mul_comm]
    simp_rw [e]
    refine (sg_offdiag S (sg_cols hS) (𝒜.erase c) (𝒜.erase c) _).trans (le_of_eq ?_)
    simp_rw [sgN_cmul]
    rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sg_swap_in 𝒜 (fun c b => ‖μ b‖ ^ 2 * vecYsq S X b c)]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun c _ _ => sgN_nonneg _)

/-- The second `μ` term of (41.30) [eq:SB24], summed over the closing label. -/
private theorem sg_A2 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (𝒜 : Finset κ) (μ : κ → ℂ) :
    ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, signed_N (∑ b ∈ (𝒜.erase a).erase c,
        cmul (conj (μ b) * conj (S c b)) (vecY S X a b)) ≤
      4 * ∑ b ∈ 𝒜, ‖μ b‖ ^ 2 * cRowE S X b := by
  have h1 : ∀ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, signed_N (∑ b ∈ (𝒜.erase a).erase c,
      cmul (conj (μ b) * conj (S c b)) (vecY S X a b)) ≤
        4 * ∑ b ∈ 𝒜.erase a, ‖μ b‖ ^ 2 * vecYsq S X b a := by
    intro a _
    have e : ∀ c, ∑ b ∈ (𝒜.erase a).erase c, cmul (conj (μ b) * conj (S c b)) (vecY S X a b) =
        ∑ b ∈ (𝒜.erase a).erase c,
          cmul ((fun k l => conj (S k l) : Matrix κ κ ℂ) c b)
            (cmul (conj (μ b)) (vecY S X a b)) := fun c =>
      Finset.sum_congr rfl fun b _ => by rw [cmul_cmul, mul_comm]
    simp_rw [e]
    refine (sg_offdiag _ (sg_cols_conj hS) (𝒜.erase a) (𝒜.erase a) _).trans (le_of_eq ?_)
    simp_rw [sgN_cmul, Complex.norm_conj, sg_Ysq_symm]
    rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sg_swap_in 𝒜 (fun a b => ‖μ b‖ ^ 2 * vecYsq S X b a)]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun c _ _ => sgN_nonneg _)

/-- The `ẽ` term of (41.30) [eq:SB24], summed over the closing label. -/
private theorem sg_A3 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hSs : Sᵀ = S)
    (X : κ → F) (𝒜 : Finset κ) (θ : κ → ℝ) (hθ : ∀ a, 0 ≤ θ a) (e : κ → ℝ)
    (he0 : ∀ b, 0 ≤ e b) (he : ∀ b, 0 < cAp S b → e b ≤ 2 / cAp S b) :
    ∑ a ∈ 𝒜, θ a * ∑ c ∈ 𝒜.erase a, signed_N (∑ b ∈ (𝒜.erase a).erase c,
        cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b)) ≤
      16 * scoreVstar 𝒜 S X θ := by
  have h1 : ∀ a ∈ 𝒜, θ a * ∑ c ∈ 𝒜.erase a, signed_N (∑ b ∈ (𝒜.erase a).erase c,
      cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b)) ≤
        16 * ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b := by
    intro a _
    have e1 : ∀ c, ∑ b ∈ (𝒜.erase a).erase c,
        cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b) =
        ∑ b ∈ (𝒜.erase a).erase c,
          cmul ((fun k l => conj (S k l) : Matrix κ κ ℂ) c b)
            (cmul ((e b : ℂ) * S a b) (vecY S X b b)) := fun c =>
      Finset.sum_congr rfl fun b _ => by rw [cmul_cmul, mul_comm]
    simp_rw [e1]
    have h2 := sg_offdiag _ (sg_cols_conj hS) (𝒜.erase a) (𝒜.erase a)
      (fun b => cmul ((e b : ℂ) * S a b) (vecY S X b b))
    have h3 : ∀ b ∈ 𝒜.erase a, signed_N (cmul ((e b : ℂ) * S a b) (vecY S X b b)) ≤
        4 * (cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b) := by
      intro b hb
      have hab : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      rw [sgN_cmul, sg_N_diag, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he0 b), cP,
        sg_symm hSs a b, mul_pow]
      rcases (sg_cAp_nonneg hS b).lt_or_eq with hp | hp
      · have he2 : e b ^ 2 ≤ 4 / cAp S b ^ 2 := by
          have := he b hp
          have h4 : e b ^ 2 ≤ (2 / cAp S b) ^ 2 := pow_le_pow_left₀ (he0 b) this 2
          rw [div_pow] at h4; linarith
        have h5 := mul_le_mul_of_nonneg_right he2
          (mul_nonneg (sq_nonneg ‖S a b‖) (sq_nonneg ‖vecD S X b‖))
        have e2 : 4 * (‖S a b‖ ^ 2 / cAp S b * ‖vecD S X b‖ ^ 2 / cAp S b) =
            4 / cAp S b ^ 2 * (‖S a b‖ ^ 2 * ‖vecD S X b‖ ^ 2) := by
          field_simp
        rw [e2]; nlinarith
      · have hbb2 : ‖S b b‖ ^ 2 = 1 := by rw [cAp] at hp; linarith
        have h1 := sg_row_off hS hab
        have h0 : S a b = 0 := by
          have : ‖S a b‖ ^ 2 ≤ 0 := by
            have := sg_col_off hS hab.symm
            rw [hbb2] at this; linarith
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S a b)])
        rw [h0, ← hp]; simp
    have h4 := Finset.sum_le_sum h3
    rw [← Finset.mul_sum] at h4
    have h5 : θ a * ∑ c ∈ 𝒜.erase a, signed_N (∑ b ∈ (𝒜.erase a).erase c,
        cmul ((fun k l => conj (S k l) : Matrix κ κ ℂ) c b)
          (cmul ((e b : ℂ) * S a b) (vecY S X b b))) ≤
        θ a * (4 * (4 * ∑ b ∈ 𝒜.erase a, cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 (by norm_num)))
        (hθ a)
    refine h5.trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, scoreVstar]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have : 0 ≤ scoreV0 𝒜 S X θ := Finset.sum_nonneg fun a _ =>
    div_nonneg (mul_nonneg (hθ a) (sq_nonneg _)) (sg_cAp_nonneg hS a)
  linarith


/-- The full-line `AΔT₀` term of (41.30) [eq:SB24], summed over the triples. -/
private theorem sg_G_sum {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hSs : Sᵀ = S)
    (X : κ → F) (𝒜 : Finset κ) (θ : κ → ℝ) (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (μ : κ → ℂ)
    (e : κ → ℝ) (he0 : ∀ b, 0 ≤ e b) (he : ∀ b, 0 < cAp S b → e b ≤ 2 / cAp S b) :
    -(scoreV1and 𝒜 S X θ + 24 * (∑ b ∈ 𝒜, ‖μ b‖ ^ 2 * cRowE S X b) +
        48 * scoreVstar 𝒜 S X θ) ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
        (2 * cH S a c * signed_ip (vecY S X a c) (cmul (μ b * S a b) (vecY S X b c) +
          cmul (conj (μ b) * conj (S c b)) (vecY S X a b) +
          cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b))) := by
  rw [sg_swap23 𝒜 (fun a b c => θ a * θ c *
    (2 * cH S a c * signed_ip (vecY S X a c) (cmul (μ b * S a b) (vecY S X b c) +
      cmul (conj (μ b) * conj (S c b)) (vecY S X a b) +
      cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b))))]
  have hpt : ∀ a ∈ 𝒜, ∀ c ∈ 𝒜.erase a,
      -(θ a * θ c * cH S a c * vecYsq S X a c) -
        3 * signed_N (∑ b ∈ (𝒜.erase a).erase c, cmul (μ b * S a b) (vecY S X b c)) -
        3 * signed_N (∑ b ∈ (𝒜.erase a).erase c, cmul (conj (μ b) * conj (S c b)) (vecY S X a b)) -
        3 * (θ a * signed_N (∑ b ∈ (𝒜.erase a).erase c,
          cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b))) ≤
      ∑ b ∈ (𝒜.erase a).erase c, θ a * θ c *
        (2 * cH S a c * signed_ip (vecY S X a c) (cmul (μ b * S a b) (vecY S X b c) +
          cmul (conj (μ b) * conj (S c b)) (vecY S X a b) +
          cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b))) := by
    intro a _ c _
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← sgIp_sum_right, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    set t1 := ∑ b ∈ (𝒜.erase a).erase c, cmul (μ b * S a b) (vecY S X b c)
    set t2 := ∑ b ∈ (𝒜.erase a).erase c, cmul (conj (μ b) * conj (S c b)) (vecY S X a b)
    set t3 := ∑ b ∈ (𝒜.erase a).erase c,
      cmul ((e b : ℂ) * S a b * conj (S c b)) (vecY S X b b)
    have hn : vecYsq S X a c = signed_N (vecY S X a c) := rfl
    rw [hn]
    set T := vecY S X a c
    have hI := sgIp_abs_le T (t1 + t2 + t3)
    have hT0 := sgN_nonneg T
    have hx0 := sgN_nonneg (t1 + t2 + t3)
    have hA : 2 * (Real.sqrt (signed_N T) * Real.sqrt (signed_N (t1 + t2 + t3))) ≤
        signed_N T + signed_N (t1 + t2 + t3) := by
      nlinarith [sq_nonneg (Real.sqrt (signed_N T) - Real.sqrt (signed_N (t1 + t2 + t3))),
        Real.sq_sqrt hT0, Real.sq_sqrt hx0]
    have h2 : -(signed_N T + signed_N (t1 + t2 + t3)) ≤ 2 * signed_ip T (t1 + t2 + t3) := by
      have := neg_abs_le (signed_ip T (t1 + t2 + t3)); linarith
    have hN := sgN_add3_le t1 t2 t3
    have hu0 : 0 ≤ cU S a c :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS a) (sg_cAp_nonneg hS c))
    have hh0 : 0 ≤ cH S a c := div_nonneg hu0 (by linarith)
    have hh1 : cH S a c ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    obtain ⟨ha0, ha1⟩ := hθ a
    obtain ⟨hc0, hc1⟩ := hθ c
    have hk0 : 0 ≤ θ a * θ c * cH S a c := by positivity
    have hk1 : θ a * θ c * cH S a c ≤ θ a := by
      have : θ c * cH S a c ≤ 1 := by nlinarith
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hk0
    have h4 := mul_le_mul_of_nonneg_right hk1 hx0
    have h5 := mul_le_mul_of_nonneg_left hN ha0
    have h6 : θ a * signed_N t1 ≤ signed_N t1 := by nlinarith [sgN_nonneg t1]
    have h7 : θ a * signed_N t2 ≤ signed_N t2 := by nlinarith [sgN_nonneg t2]
    nlinarith
  refine le_trans ?_ (Finset.sum_le_sum fun a ha => Finset.sum_le_sum (hpt a ha))
  have hA1 := sg_A1 hS X 𝒜 μ
  have hA2 := sg_A2 hS X 𝒜 μ
  have hA3 := sg_A3 hS hSs X 𝒜 θ (fun a => (hθ a).1) e he0 he
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hV : ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, θ a * θ c * cH S a c * vecYsq S X a c =
      scoreV1and 𝒜 S X θ := rfl
  rw [hV]
  linarith


/-- The error terms of one triple when `w > 1/32`, by `2X ≤ εa + b/ε`. -/
private theorem sg_err_big {K Ct ε h n ϖ u v sa sc d Ybc Yab θa θc : ℝ}
    (hCt : 0 ≤ Ct) (hε : 0 < ε) (hh : 0 ≤ h) (hn : 0 ≤ n) (hϖ : 0 < ϖ) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hYbc : 0 ≤ Ybc) (hYab : 0 ≤ Yab) (hθa : 0 ≤ θa) (hθc : 0 ≤ θc)
    (hw : 1 / 32 < u + v) :
    θa * θc * (K * h * n * ϖ * (u + v) +
      (2 * Ct * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n +
        4 * Ct * h * Real.sqrt n * (sa * Real.sqrt Ybc + sc * Real.sqrt Yab) +
        4 * h * Real.sqrt n * (sa * sc * d) / ϖ)) ≤
      (K + 1 + 5 * Ct * ε) * (θa * θc * (h * n * ϖ * (u + v))) +
        Ct / ε * (θa * θc * (ϖ * n * (u * v) / (u + v))) +
        2 * Ct / ε * (θa * θc * (h * sa ^ 2 * Ybc / (ϖ * (u + v)))) +
        2 * Ct / ε * (θa * θc * (h * sc ^ 2 * Yab / (ϖ * (u + v)))) +
        θa * θc * (4 * h * sa ^ 2 * sc ^ 2 * d ^ 2 / (ϖ ^ 3 * (u + v))) := by
  have hw0 : 0 < u + v := by linarith
  have hq1 : 0 ≤ h * n * ϖ * (u + v) := by positivity
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have i3 : 2 * (ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n) ≤
      ε * (h * n * ϖ * (u + v)) + ϖ * n * (u * v) / (u + v) / ε := by
    refine sg_amgm hε hq1 (by positivity) (le_of_eq ?_)
    rw [show (ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n) ^ 2 =
      ϖ ^ 2 * Real.sqrt h ^ 2 * Real.sqrt (u * v) ^ 2 * n ^ 2 by ring,
      Real.sq_sqrt hh, Real.sq_sqrt huv]
    field_simp
  have i4a : 2 * (h * Real.sqrt n * (sa * Real.sqrt Ybc)) ≤
      ε * (h * n * ϖ * (u + v)) + h * sa ^ 2 * Ybc / (ϖ * (u + v)) / ε := by
    refine sg_amgm hε hq1 (by positivity) (le_of_eq ?_)
    rw [show (h * Real.sqrt n * (sa * Real.sqrt Ybc)) ^ 2 =
      h ^ 2 * Real.sqrt n ^ 2 * sa ^ 2 * Real.sqrt Ybc ^ 2 by ring,
      Real.sq_sqrt hn, Real.sq_sqrt hYbc]
    field_simp
  have i4b : 2 * (h * Real.sqrt n * (sc * Real.sqrt Yab)) ≤
      ε * (h * n * ϖ * (u + v)) + h * sc ^ 2 * Yab / (ϖ * (u + v)) / ε := by
    refine sg_amgm hε hq1 (by positivity) (le_of_eq ?_)
    rw [show (h * Real.sqrt n * (sc * Real.sqrt Yab)) ^ 2 =
      h ^ 2 * Real.sqrt n ^ 2 * sc ^ 2 * Real.sqrt Yab ^ 2 by ring,
      Real.sq_sqrt hn, Real.sq_sqrt hYab]
    field_simp
  have i6 : 2 * (2 * h * Real.sqrt n * (sa * sc * d) / ϖ) ≤
      1 * (h * n * ϖ * (u + v)) + 4 * h * sa ^ 2 * sc ^ 2 * d ^ 2 / (ϖ ^ 3 * (u + v)) / 1 := by
    refine sg_amgm one_pos hq1 (by positivity) (le_of_eq ?_)
    rw [show (2 * h * Real.sqrt n * (sa * sc * d) / ϖ) ^ 2 =
      4 * h ^ 2 * Real.sqrt n ^ 2 * sa ^ 2 * sc ^ 2 * d ^ 2 / ϖ ^ 2 by ring,
      Real.sq_sqrt hn]
    field_simp
  have E : K * h * n * ϖ * (u + v) +
      (2 * Ct * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n +
        4 * Ct * h * Real.sqrt n * (sa * Real.sqrt Ybc + sc * Real.sqrt Yab) +
        4 * h * Real.sqrt n * (sa * sc * d) / ϖ) ≤
      K * (h * n * ϖ * (u + v)) +
        Ct * (ε * (h * n * ϖ * (u + v)) + ϖ * n * (u * v) / (u + v) / ε) +
        2 * Ct * (ε * (h * n * ϖ * (u + v)) + h * sa ^ 2 * Ybc / (ϖ * (u + v)) / ε) +
        2 * Ct * (ε * (h * n * ϖ * (u + v)) + h * sc ^ 2 * Yab / (ϖ * (u + v)) / ε) +
        (1 * (h * n * ϖ * (u + v)) + 4 * h * sa ^ 2 * sc ^ 2 * d ^ 2 / (ϖ ^ 3 * (u + v)) / 1) := by
    have j3 := mul_le_mul_of_nonneg_left i3 hCt
    have j4a := mul_le_mul_of_nonneg_left i4a (by positivity : (0 : ℝ) ≤ 2 * Ct)
    have j4b := mul_le_mul_of_nonneg_left i4b (by positivity : (0 : ℝ) ≤ 2 * Ct)
    have e : K * h * n * ϖ * (u + v) +
        (2 * Ct * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n +
          4 * Ct * h * Real.sqrt n * (sa * Real.sqrt Ybc + sc * Real.sqrt Yab) +
          4 * h * Real.sqrt n * (sa * sc * d) / ϖ) =
        K * (h * n * ϖ * (u + v)) + Ct * (2 * (ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n)) +
          2 * Ct * (2 * (h * Real.sqrt n * (sa * Real.sqrt Ybc))) +
          2 * Ct * (2 * (h * Real.sqrt n * (sc * Real.sqrt Yab))) +
          2 * (2 * h * Real.sqrt n * (sa * sc * d) / ϖ) := by ring
    rw [e]
    linarith
  have F := mul_le_mul_of_nonneg_left E (mul_nonneg hθa hθc)
  refine F.trans (le_of_eq ?_)
  field_simp
  ring

/-- The error terms of one triple when `w ≤ 1/32`. -/
private theorem sg_err_small {K h n ϖ u v m θa θc : ℝ} (hh : 0 ≤ h) (hn : 0 ≤ n)
    (hϖ : 0 ≤ ϖ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hθa : 0 ≤ θa) (hθa1 : θa ≤ 1)
    (hθc : 0 ≤ θc) (hθc1 : θc ≤ 1) :
    θa * θc * (K * h * n * ϖ * (u + v) + 2 * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n * m) ≤
      (K + 1) * (θa * θc * (h * n * ϖ * (u + v))) +
        ϖ * Real.sqrt (u * v) * m ^ 2 * n := by
  have hs : Real.sqrt (u * v) ≤ (u + v) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (u - v)]
  have hs0 := Real.sqrt_nonneg (u * v)
  have hhm : 2 * Real.sqrt h * m ≤ h + m ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt h - m), Real.sq_sqrt hh]
  have h1 : 2 * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n * m ≤
      ϖ * Real.sqrt (u * v) * n * h + ϖ * Real.sqrt (u * v) * m ^ 2 * n := by
    have := mul_le_mul_of_nonneg_left hhm (by positivity : 0 ≤ ϖ * Real.sqrt (u * v) * n)
    nlinarith
  have h2 : ϖ * Real.sqrt (u * v) * n * h ≤ h * n * ϖ * (u + v) := by
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ϖ * n * h)
    have p1 : 0 ≤ ϖ * n * h * u := by positivity
    have p2 : 0 ≤ ϖ * n * h * v := by positivity
    linarith
  have hθ : θa * θc ≤ 1 := by nlinarith
  have hθ0 : 0 ≤ θa * θc := mul_nonneg hθa hθc
  have h12 : 2 * ϖ * (Real.sqrt h * Real.sqrt (u * v)) * n * m ≤
      h * n * ϖ * (u + v) + ϖ * Real.sqrt (u * v) * m ^ 2 * n := by linarith
  have h3 := mul_le_mul_of_nonneg_left h12 hθ0
  have h4 : θa * θc * (ϖ * Real.sqrt (u * v) * m ^ 2 * n) ≤ ϖ * Real.sqrt (u * v) * m ^ 2 * n :=
    mul_le_of_le_one_left (by positivity) hθ
  have hq : 0 ≤ θa * θc * (h * n * ϖ * (u + v)) := by positivity
  nlinarith

/-- The `V₊` part of `2Ctϖ√h√uv|Ŷ_ac|²`: `uv/w ≤ 33 uv/(1+w)` for `w > 1/32`. -/
private theorem sg_b3 {θa θc θpa θpc ϖ n u v : ℝ} (hϖ : 0 ≤ ϖ) (hn : 0 ≤ n) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hθa : 0 ≤ θa) (hθc : 0 ≤ θc) (ha : θa ≤ θpa) (hc : θc ≤ θpc)
    (hw : 1 / 32 < u + v) :
    θa * θc * (ϖ * n * (u * v) / (u + v)) ≤
      33 * (θpa * θpc * ϖ * (u * v / (1 + u + v)) * n) := by
  have hw0 : 0 < u + v := by linarith
  have h1 : ϖ * n * (u * v) / (u + v) ≤ 33 * (ϖ * (u * v / (1 + u + v)) * n) := by
    rw [div_le_iff₀ hw0]
    have e : 33 * (ϖ * (u * v / (1 + u + v)) * n) * (u + v) =
        ϖ * n * (u * v) * (33 * (u + v) / (1 + u + v)) := by field_simp
    rw [e]
    have h2 : 1 ≤ 33 * (u + v) / (1 + u + v) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ ϖ * n * (u * v) := by positivity
    nlinarith
  have h4 : θa * θc ≤ θpa * θpc := mul_le_mul ha hc hθc (hθa.trans ha)
  have h5 := mul_le_mul h4 h1 (by positivity) ((mul_nonneg hθa hθc).trans h4)
  calc θa * θc * (ϖ * n * (u * v) / (u + v)) ≤
        θpa * θpc * (33 * (ϖ * (u * v / (1 + u + v)) * n)) := h5
    _ = _ := by ring

/-- The `L_*`/`V₊` split of `h|Ŝ_ab|²|Ŷ_bc|²/(ϖ_b w)` for `w > 1/32`. -/
private theorem sg_b4 {θa θc θpb θpc z u w ϖa ϖb sab Y : ℝ} (hθa : 0 ≤ θa) (hθa1 : θa ≤ 1)
    (hθc : 0 ≤ θc) (hθc1 : θc ≤ θpc) (hθpc1 : θpc ≤ 1) (hθpb : 0 ≤ θpb) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (huw : u ≤ w) (hw : 1 / 32 < w) (hϖa : 0 < ϖa) (hϖb : 0 < ϖb)
    (hsab : sab = ϖa * ϖb * u) (hY : 0 ≤ Y) :
    θa * θc * (z / (1 + z) * sab * Y / (ϖb * w)) ≤
      33 * ((if θpb < 1 then θa * (sab / ϖb) * Y else 0) +
        θpb * θpc * ϖa * (u * z / (1 + u + z)) * Y) := by
  have hw0 : 0 < w := by linarith
  have hsb : sab / ϖb = ϖa * u := by rw [hsab]; field_simp
  have hP : z / (1 + z) * sab * Y / (ϖb * w) = z / (1 + z) / w * (ϖa * u * Y) := by
    rw [← hsb]; field_simp
  have hV0 : 0 ≤ θpb * θpc * ϖa * (u * z / (1 + u + z)) * Y := by
    have : 0 ≤ θpc := hθc.trans hθc1
    positivity
  have hzw : z / (1 + z) / w ≤ 32 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have : z ≤ 1 + z := by linarith
    nlinarith
  rw [hP]
  split_ifs with hb
  · have h1 : θa * θc * (z / (1 + z) / w * (ϖa * u * Y)) ≤ θa * (32 * (ϖa * u * Y)) := by
      have hc1 : θc ≤ 1 := hθc1.trans hθpc1
      have h2 : z / (1 + z) / w * (ϖa * u * Y) ≤ 32 * (ϖa * u * Y) :=
        mul_le_mul_of_nonneg_right hzw (by positivity)
      have h3 : θa * θc ≤ θa := mul_le_of_le_one_right hθa hc1
      calc θa * θc * (z / (1 + z) / w * (ϖa * u * Y)) ≤ θa * θc * (32 * (ϖa * u * Y)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hθa hθc)
        _ ≤ θa * (32 * (ϖa * u * Y)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h4 : 0 ≤ θa * (ϖa * u * Y) := by positivity
    rw [hsb]
    nlinarith
  · push Not at hb
    have h1 : z / (1 + z) / w ≤ 33 * (z / (1 + u + z)) := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have e : 33 * (z / (1 + u + z)) * ((1 + z) * w) = z * (33 * (1 + z) * w / (1 + u + z)) := by
        field_simp
      rw [e]
      have h2 : 1 ≤ 33 * (1 + z) * w / (1 + u + z) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      nlinarith
    have h4 : θa * θc ≤ θpb * θpc := mul_le_mul (hθa1.trans hb) hθc1 hθc hθpb
    have h5 : z / (1 + z) / w * (ϖa * u * Y) ≤ 33 * (z / (1 + u + z)) * (ϖa * u * Y) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h6 : 0 ≤ z / (1 + z) / w * (ϖa * u * Y) := by positivity
    calc θa * θc * (z / (1 + z) / w * (ϖa * u * Y)) ≤
          θpb * θpc * (33 * (z / (1 + u + z)) * (ϖa * u * Y)) :=
          mul_le_mul h4 h5 h6 (mul_nonneg hθpb (hθc.trans hθc1))
      _ = 33 * (0 + θpb * θpc * ϖa * (u * z / (1 + u + z)) * Y) := by ring

/-- The `V_*` part of `4h√n|Ŝ_ab||Ŝ_cb||D̂_b|/ϖ_b` for `w > 1/32`. -/
private theorem sg_b6 {θa θc h sa sc d ϖ w : ℝ} (hθa : 0 ≤ θa) (hθc : 0 ≤ θc) (hθc1 : θc ≤ 1)
    (hh1 : h ≤ 1) (hϖ : 0 < ϖ) (hw : 1 / 32 < w) :
    θa * θc * (4 * h * sa ^ 2 * sc ^ 2 * d ^ 2 / (ϖ ^ 3 * w)) ≤
      128 * (θa * (sa ^ 2 / ϖ) * (sc ^ 2 / ϖ) * (d ^ 2 / ϖ)) := by
  have hw0 : 0 < w := by linarith
  have e : θa * (sa ^ 2 / ϖ) * (sc ^ 2 / ϖ) * (d ^ 2 / ϖ) =
      θa * (sa ^ 2 * sc ^ 2 * d ^ 2 / ϖ ^ 3) := by field_simp
  have e2 : θa * θc * (4 * h * sa ^ 2 * sc ^ 2 * d ^ 2 / (ϖ ^ 3 * w)) =
      θa * (sa ^ 2 * sc ^ 2 * d ^ 2 / ϖ ^ 3) * (4 * θc * h / w) := by field_simp
  rw [e, e2]
  have h1 : 4 * θc * h / w ≤ 128 := by
    rw [div_le_iff₀ hw0]
    have : θc * h ≤ 1 := by nlinarith
    nlinarith
  have h2 : 0 ≤ θa * (sa ^ 2 * sc ^ 2 * d ^ 2 / ϖ ^ 3) := by positivity
  nlinarith


/-- `ĥ_ac |Ŷ_ac|² ϖ_b w` of (41.30) [eq:SB24]. -/
def signed_q1 (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) : ℝ :=
  cH S a c * vecYsq S X a c * cAp S b * (cU S a b + cU S b c)

/-- The summand of `small_link_mean` (§41.2.4). -/
def signed_mm (S : Matrix κ κ ℂ) (X : κ → F) (ν : Measure ℝ) (β : ℝ) (a b c : κ) : ℝ :=
  if cU S a b + cU S b c ≤ 1 / 32 then
    cAp S b * Real.sqrt (cU S a b * cU S b c) * ‖closeMean ν β (S b b)‖ ^ 2 * vecYsq S X a c
  else 0

/-- The summand of `V₊`. -/
def signed_vp (S : Matrix κ κ ℂ) (X : κ → F) (θ : κ → ℝ) (a b c : κ) : ℝ :=
  θ a * θ c * cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c

/-- The summand of `L_*` with one row-energy entry. -/
def signed_l (S : Matrix κ κ ℂ) (X : κ → F) (θ θp : κ → ℝ) (a b c : κ) : ℝ :=
  if θp b < 1 then θ a * cP S b a * vecYsq S X b c else 0

/-- The summand of `V_*` with one column weight. -/
def signed_v6 (S : Matrix κ κ ℂ) (X : κ → F) (θ : κ → ℝ) (a b c : κ) : ℝ :=
  θ a * cP S b a * (‖S c b‖ ^ 2 / cAp S b) * (‖vecD S X b‖ ^ 2 / cAp S b)

/-- One triple of the error terms of (41.30) [eq:SB24], for every `ε > 0`. -/
private theorem sg_err_pt {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hSs : Sᵀ = S)
    (X : κ → F) (ν : Measure ℝ) (β : ℝ) {θ θp : κ → ℝ}
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ θp x ∧ θp x ≤ 1) {K Ct ε : ℝ} (hK : 0 ≤ K) (hCt : 0 ≤ Ct)
    (hε : 0 < ε) {a b c : κ} (hab : a ≠ b) (hbc : b ≠ c) :
    θ a * θ c * signed_err S X ν β Ct K a b c ≤
      (K + 2 + 5 * Ct * ε) * (θ a * θ c * signed_q1 S X a b c) + signed_mm S X ν β a b c +
        Ct / ε * (33 * signed_vp S X θp a b c) +
        2 * Ct / ε * (33 * (signed_l S X θ θp a b c + signed_vp S X θp b a c)) +
        2 * Ct / ε * (33 * (signed_l S X θ θp c b a + signed_vp S X θp b c a)) +
        128 * signed_v6 S X θ a b c := by
  have hpa0 := sg_cAp_nonneg hS a
  have hpb0 := sg_cAp_nonneg hS b
  have hpc0 := sg_cAp_nonneg hS c
  have hU0 : ∀ i j, 0 ≤ cU S i j := fun i j =>
    div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS i) (sg_cAp_nonneg hS j))
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => (hθ x).1
  have hθp0 : ∀ x, 0 ≤ θp x := fun x => (hθ x).1.trans (hθ x).2.1
  have hn0 : ∀ i j, 0 ≤ vecYsq S X i j := fun i j => sgN_nonneg _
  have hh0 : 0 ≤ cH S a c := div_nonneg (hU0 a c) (by linarith [hU0 a c])
  have hh1 : cH S a c ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith [hU0 a c])
  have hq0 : 0 ≤ θ a * θ c * signed_q1 S X a b c := by
    unfold signed_q1; have := hU0 a b; have := hU0 b c; have := hn0 a c
    have := hθ0 a; have := hθ0 c; positivity
  have hMm0 : 0 ≤ signed_mm S X ν β a b c := by
    unfold signed_mm; have := hn0 a c; split_ifs <;> positivity
  have hVp0 : ∀ i j k, 0 ≤ signed_vp S X θp i j k := fun i j k => by
    unfold signed_vp
    have := hθp0 i; have := hθp0 k; have := hU0 i j; have := hU0 j k; have := hn0 i k
    have := sg_cAp_nonneg hS j
    positivity
  have hL0 : ∀ i j k, 0 ≤ signed_l S X θ θp i j k := fun i j k => by
    unfold signed_l cP; have := hθ0 i; have := hn0 j k; have := sg_cAp_nonneg hS j
    split_ifs <;> positivity
  have hV60 : 0 ≤ signed_v6 S X θ a b c := by
    unfold signed_v6 cP; have := hθ0 a; positivity
  have hεC : 0 ≤ Ct / ε := by positivity
  have hεC2 : 0 ≤ 2 * Ct / ε := by positivity
  have hR0 : 0 ≤ (K + 2 + 5 * Ct * ε) * (θ a * θ c * signed_q1 S X a b c) +
      signed_mm S X ν β a b c +
      Ct / ε * (33 * signed_vp S X θp a b c) +
      2 * Ct / ε * (33 * (signed_l S X θ θp a b c + signed_vp S X θp b a c)) +
      2 * Ct / ε * (33 * (signed_l S X θ θp c b a + signed_vp S X θp b c a)) +
      128 * signed_v6 S X θ a b c := by
    have := hVp0 a b c; have := hVp0 b a c; have := hVp0 b c a
    have := hL0 a b c; have := hL0 c b a
    have : 0 ≤ K + 2 + 5 * Ct * ε := by positivity
    positivity
  -- degenerate triples
  by_cases hd1 : cAp S a * cAp S c = 0
  · have : signed_err S X ν β Ct K a b c = 0 := by
      have hh : cH S a c = 0 := by simp [cH, cU, hd1]
      simp only [signed_err, hh]
      split_ifs <;> simp
    rw [this, mul_zero]; exact hR0
  by_cases hd2 : cAp S b = 0
  · have hbb2 : ‖S b b‖ ^ 2 = 1 := by rw [cAp] at hd2; linarith
    have hcol : ∀ k, k ≠ b → S k b = 0 := fun k hk => by
      have h1 := sg_col_off hS (Ne.symm hk)
      rw [hbb2, sub_self] at h1
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S k b)])
    have : signed_err S X ν β Ct K a b c = 0 := by
      simp only [signed_err, hd2, hcol a hab, hcol c (Ne.symm hbc), norm_zero]
      split_ifs <;> simp
    rw [this, mul_zero]; exact hR0
  have hpa : 0 < cAp S a := lt_of_le_of_ne hpa0 (fun h => hd1 (by rw [← h, zero_mul]))
  have hpc : 0 < cAp S c := lt_of_le_of_ne hpc0 (fun h => hd1 (by rw [← h, mul_zero]))
  have hpb : 0 < cAp S b := lt_of_le_of_ne hpb0 (Ne.symm hd2)
  obtain ⟨ha0, ha1, ha2⟩ := hθ a
  obtain ⟨hc0, hc1, hc2⟩ := hθ c
  obtain ⟨-, hb1, hb2⟩ := hθ b
  by_cases hw : cU S a b + cU S b c ≤ 1 / 32
  · have hE : signed_err S X ν β Ct K a b c = K * cH S a c * vecYsq S X a c * cAp S b *
        (cU S a b + cU S b c) + 2 * cAp S b * (Real.sqrt (cH S a c) *
          Real.sqrt (cU S a b * cU S b c)) * vecYsq S X a c * ‖closeMean ν β (S b b)‖ := by
      simp only [signed_err, hw, ↓reduceIte]
    have hM : signed_mm S X ν β a b c = cAp S b * Real.sqrt (cU S a b * cU S b c) *
        ‖closeMean ν β (S b b)‖ ^ 2 * vecYsq S X a c := by
      simp only [signed_mm, hw, ↓reduceIte]
    have := sg_err_small (K := K) (m := ‖closeMean ν β (S b b)‖) hh0 (hn0 a c) hpb0
      (hU0 a b) (hU0 b c) ha0 (ha1.trans ha2) hc0 (hc1.trans hc2)
    rw [hE]
    have hQ : signed_q1 S X a b c = cH S a c * vecYsq S X a c * cAp S b * (cU S a b + cU S b c) :=
      rfl
    rw [hQ] at hq0 hR0 ⊢
    rw [hM] at hR0 ⊢
    have hx : 0 ≤ 1 + 5 * Ct * ε := by positivity
    have := mul_le_mul_of_nonneg_right hx hq0
    have := hVp0 a b c; have := hVp0 b a c; have := hVp0 b c a
    have := hL0 a b c; have := hL0 c b a
    have := mul_nonneg hεC (mul_nonneg (by norm_num : (0 : ℝ) ≤ 33) (hVp0 a b c))
    have := mul_nonneg hεC2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 33)
      (add_nonneg (hL0 a b c) (hVp0 b a c)))
    have := mul_nonneg hεC2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 33)
      (add_nonneg (hL0 c b a) (hVp0 b c a)))
    nlinarith
  · have hw' : 1 / 32 < cU S a b + cU S b c := lt_of_not_ge hw
    have hE : signed_err S X ν β Ct K a b c = K * cH S a c * vecYsq S X a c * cAp S b *
        (cU S a b + cU S b c) + (2 * Ct * cAp S b * (Real.sqrt (cH S a c) *
          Real.sqrt (cU S a b * cU S b c)) * vecYsq S X a c +
        4 * Ct * cH S a c * Real.sqrt (vecYsq S X a c) * (‖S a b‖ *
          Real.sqrt (vecYsq S X b c) + ‖S c b‖ * Real.sqrt (vecYsq S X a b)) +
        4 * cH S a c * Real.sqrt (vecYsq S X a c) * (‖S a b‖ * ‖S c b‖ * ‖vecD S X b‖) /
          cAp S b) := by
      simp only [signed_err, hw, ↓reduceIte]
    have hM : signed_mm S X ν β a b c = 0 := by simp only [signed_mm, hw, ↓reduceIte]
    have hbig := sg_err_big (K := K) (Ct := Ct) (ε := ε) (h := cH S a c)
      (n := vecYsq S X a c) (ϖ := cAp S b) (u := cU S a b) (v := cU S b c) (sa := ‖S a b‖)
      (sc := ‖S c b‖) (d := ‖vecD S X b‖) (Ybc := vecYsq S X b c) (Yab := vecYsq S X a b)
      (θa := θ a) (θc := θ c) hCt hε hh0 (hn0 a c) hpb (hU0 a b) (hU0 b c)
      (hn0 b c) (hn0 a b) ha0 hc0 hw'
    have hb3 := sg_b3 (θpa := θp a) (θpc := θp c) hpb0 (hn0 a c) (hU0 a b) (hU0 b c) ha0 hc0
      ha1 hc1 hw'
    have hVab : signed_vp S X θp a b c = θp a * θp c * cAp S b *
        (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c := rfl
    rw [← hVab] at hb3
    have hsym : S b a = S a b := sg_symm hSs a b
    have hsym' : S b c = S c b := sg_symm hSs c b
    have hUba : cU S b a = cU S a b := by rw [cU, cU, hsym, mul_comm]
    have hUca : cU S c a = cU S a c := by rw [cU, cU, sg_symm hSs a c, mul_comm]
    have hb4a := sg_b4 (θa := θ a) (θc := θ c) (θpb := θp b) (θpc := θp c) (z := cU S a c)
      (u := cU S b a) (w := cU S a b + cU S b c) (ϖa := cAp S a) (ϖb := cAp S b)
      (sab := ‖S a b‖ ^ 2) (Y := vecYsq S X b c) ha0 (ha1.trans ha2) hc0 hc1 hc2
      (hθp0 b) (hU0 a c) (hU0 b a) (by rw [hUba]; linarith [hU0 b c]) hw' hpa hpb
      (by rw [cU, hsym]; field_simp) (hn0 b c)
    have hLa : signed_l S X θ θp a b c =
        if θp b < 1 then θ a * (‖S a b‖ ^ 2 / cAp S b) * vecYsq S X b c else 0 := by
      simp only [signed_l, cP, hsym]
    have hVba : signed_vp S X θp b a c = θp b * θp c * cAp S a *
        (cU S b a * cU S a c / (1 + cU S b a + cU S a c)) * vecYsq S X b c := rfl
    rw [← hLa, ← hVba] at hb4a
    have hb4b := sg_b4 (θa := θ c) (θc := θ a) (θpb := θp b) (θpc := θp a) (z := cU S c a)
      (u := cU S b c) (w := cU S a b + cU S b c) (ϖa := cAp S c) (ϖb := cAp S b)
      (sab := ‖S c b‖ ^ 2) (Y := vecYsq S X b a) hc0 (hc1.trans hc2) ha0 ha1 ha2
      (hθp0 b) (hU0 c a) (hU0 b c) (by linarith [hU0 a b]) hw' hpc hpb
      (by rw [cU, hsym']; field_simp) (hn0 b a)
    have hLc : signed_l S X θ θp c b a =
        if θp b < 1 then θ c * (‖S c b‖ ^ 2 / cAp S b) * vecYsq S X b a else 0 := by
      simp only [signed_l, cP, hsym']
    have hVbc : signed_vp S X θp b c a = θp b * θp a * cAp S c *
        (cU S b c * cU S c a / (1 + cU S b c + cU S c a)) * vecYsq S X b a := rfl
    rw [← hLc, ← hVbc, hUca, sg_Ysq_symm S X a b] at hb4b
    have hb6 := sg_b6 (θa := θ a) (θc := θ c) (sa := ‖S a b‖) (sc := ‖S c b‖)
      (d := ‖vecD S X b‖) (w := cU S a b + cU S b c) ha0 hc0 (hc1.trans hc2) hh1 hpb hw'
    have hV6 : signed_v6 S X θ a b c = θ a * (‖S a b‖ ^ 2 / cAp S b) *
        (‖S c b‖ ^ 2 / cAp S b) * (‖vecD S X b‖ ^ 2 / cAp S b) := by
      simp only [signed_v6, cP, hsym]
    rw [← hV6] at hb6
    have hH : cU S a c / (1 + cU S a c) = cH S a c := rfl
    rw [hH] at hb4a hb4b
    rw [hE, hM]
    have hQ : signed_q1 S X a b c = cH S a c * vecYsq S X a c * cAp S b * (cU S a b + cU S b c) :=
      rfl
    rw [hQ] at hq0 ⊢
    have j3 := mul_le_mul_of_nonneg_left hb3 hεC
    have j4a := mul_le_mul_of_nonneg_left hb4a hεC2
    have j4b := mul_le_mul_of_nonneg_left hb4b hεC2
    have e4b : θ c * θ a * (cH S a c * ‖S c b‖ ^ 2 * vecYsq S X a b /
        (cAp S b * (cU S a b + cU S b c))) = θ a * θ c * (cH S a c * ‖S c b‖ ^ 2 *
          vecYsq S X a b / (cAp S b * (cU S a b + cU S b c))) := by ring
    rw [e4b] at j4b
    have hx := mul_le_mul_of_nonneg_right
      (show K + 1 + 5 * Ct * ε ≤ K + 2 + 5 * Ct * ε by linarith) hq0
    linarith


/-- `Σ_{b ≠ a} |Ŝ_ab|² ≤ ϖ_a` and `Σ_{b ≠ c} |Ŝ_bc|² ≤ ϖ_c` on a subset. -/
private theorem sg_row_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) (B : Finset κ)
    (hB : a ∉ B) : ∑ b ∈ B, ‖S a b‖ ^ 2 ≤ cAp S a := by
  have h := Finset.add_sum_erase Finset.univ (fun b => ‖S a b‖ ^ 2) (Finset.mem_univ a)
  rw [sg_row_sq hS a] at h
  have h2 : ∑ b ∈ B, ‖S a b‖ ^ 2 ≤ ∑ b ∈ Finset.univ.erase a, ‖S a b‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_erase.mpr ⟨fun h => hB (h ▸ hb), Finset.mem_univ b⟩)
      (fun b _ _ => sq_nonneg _)
  rw [cAp]; linarith

private theorem sg_col_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) (B : Finset κ)
    (hB : c ∉ B) : ∑ b ∈ B, ‖S b c‖ ^ 2 ≤ cAp S c := by
  have h := Finset.add_sum_erase Finset.univ (fun b => ‖S b c‖ ^ 2) (Finset.mem_univ c)
  rw [sg_col_sq hS c] at h
  have h2 : ∑ b ∈ B, ‖S b c‖ ^ 2 ≤ ∑ b ∈ Finset.univ.erase c, ‖S b c‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_erase.mpr ⟨fun h => hB (h ▸ hb), Finset.mem_univ b⟩)
      (fun b _ _ => sq_nonneg _)
  rw [cAp]; linarith

/-- `Σ_b ϖ_b (û_ab + û_bc) ≤ 2`. -/
private theorem sg_pw {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (hpa : 0 < cAp S a) (hpc : 0 < cAp S c) (B : Finset κ) (ha : a ∉ B) (hc : c ∉ B) :
    ∑ b ∈ B, cAp S b * (cU S a b + cU S b c) ≤ 2 := by
  have h1 : ∀ b ∈ B, cAp S b * (cU S a b + cU S b c) ≤
      ‖S a b‖ ^ 2 / cAp S a + ‖S b c‖ ^ 2 / cAp S c := by
    intro b _
    rcases (sg_cAp_nonneg hS b).lt_or_eq with hb | hb
    · rw [cU, cU]; field_simp; rfl
    · rw [← hb, zero_mul]; positivity
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have := sg_row_le hS a B ha
  have := sg_col_le hS c B hc
  have e1 : (∑ b ∈ B, ‖S a b‖ ^ 2) / cAp S a ≤ 1 := by rw [div_le_one hpa]; linarith
  have e2 : (∑ b ∈ B, ‖S b c‖ ^ 2) / cAp S c ≤ 1 := by rw [div_le_one hpc]; linarith
  linarith

/-- `Σ θ_aθ_c ĥ_ac|Ŷ_ac|² ϖ_b w ≤ 2 V₁^∧`. -/
private theorem sg_Q1_sum {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (𝒜 : Finset κ) {θ : κ → ℝ} (hθ : ∀ x, 0 ≤ θ x) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c * signed_q1 S X a b c ≤
      2 * scoreV1and 𝒜 S X θ := by
  rw [sg_swap23 𝒜 (fun a b c => θ a * θ c * signed_q1 S X a b c), scoreV1and, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hac : c ≠ a := Finset.ne_of_mem_erase hc
  have e : ∑ b ∈ (𝒜.erase a).erase c, θ a * θ c * signed_q1 S X a b c =
      θ a * θ c * cH S a c * vecYsq S X a c *
        ∑ b ∈ (𝒜.erase a).erase c, cAp S b * (cU S a b + cU S b c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by unfold signed_q1; ring
  rw [e]
  have hk : 0 ≤ θ a * θ c * cH S a c * vecYsq S X a c := by
    have := hθ a; have := hθ c
    have : 0 ≤ cU S a c :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS a) (sg_cAp_nonneg hS c))
    have : 0 ≤ cH S a c := div_nonneg this (by linarith)
    have := sgN_nonneg (vecY S X a c)
    unfold vecYsq; positivity
  by_cases hd : cAp S a * cAp S c = 0
  · have : cH S a c = 0 := by simp [cH, cU, hd]
    rw [this]; simp
  have hpa : 0 < cAp S a := lt_of_le_of_ne (sg_cAp_nonneg hS a)
    (fun h => hd (by rw [← h, zero_mul]))
  have hpc : 0 < cAp S c := lt_of_le_of_ne (sg_cAp_nonneg hS c)
    (fun h => hd (by rw [← h, mul_zero]))
  have := sg_pw hS hpa hpc ((𝒜.erase a).erase c)
    (fun h => Finset.notMem_erase a 𝒜 (Finset.mem_of_mem_erase h))
    (Finset.notMem_erase c _)
  have := mul_le_mul_of_nonneg_left this hk
  linarith

/-- `Σ L ≤ L_*`. -/
private theorem sg_L_sum {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (𝒜 : Finset κ) {θ θp : κ → ℝ} (hθ : ∀ x, 0 ≤ θ x) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_l S X θ θp a b c ≤
      scoreLstar 𝒜 S X θ θp := by
  rw [scoreLstar]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun b _ => ?_
  unfold signed_l
  split_ifs
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun c _ _ => sgN_nonneg _)
    · have := hθ a
      have := sg_cAp_nonneg hS b
      unfold cP; positivity
  · simp

/-- `Σ V₆ ≤ V_*`. -/
private theorem sg_V6_sum {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (𝒜 : Finset κ) {θ : κ → ℝ} (hθ : ∀ x, 0 ≤ θ x) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_v6 S X θ a b c ≤
      scoreVstar 𝒜 S X θ := by
  have h1 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_v6 S X θ a b c ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
    have e : ∑ c ∈ (𝒜.erase a).erase b, signed_v6 S X θ a b c =
        θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b *
          ((∑ c ∈ (𝒜.erase a).erase b, ‖S c b‖ ^ 2) / cAp S b) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by unfold signed_v6; ring
    rw [e]
    have hk : 0 ≤ θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b := by
      have := hθ a; have := sg_cAp_nonneg hS b
      unfold cP; positivity
    have h2 : (∑ c ∈ (𝒜.erase a).erase b, ‖S c b‖ ^ 2) / cAp S b ≤ 1 := by
      rcases (sg_cAp_nonneg hS b).lt_or_eq with hp | hp
      · rw [div_le_one hp]
        exact sg_col_le hS b _ (Finset.notMem_erase b _)
      · rw [← hp, div_zero]; norm_num
    nlinarith
  refine h1.trans ?_
  rw [scoreVstar]
  have : 0 ≤ scoreV0 𝒜 S X θ := Finset.sum_nonneg fun a _ =>
    div_nonneg (mul_nonneg (hθ a) (sq_nonneg _)) (sg_cAp_nonneg hS a)
  linarith


/-- The error terms of (41.30) [eq:SB24] summed over the triples, with the Cauchy–Schwarz
term `√(V₁^∧ (V₊(θ⁺) + L_*))`. -/
private theorem sg_err_sum {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hSs : Sᵀ = S)
    (X : κ → F) (ν : Measure ℝ) (β : ℝ) (𝒜 : Finset κ) {θ θp : κ → ℝ}
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ θp x ∧ θp x ≤ 1) {K Ct : ℝ} (hK : 0 ≤ K) (hCt : 0 ≤ Ct) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * signed_err S X ν β Ct K a b c ≤
      (2 * K + 4) * scoreV1and 𝒜 S X θ +
        (∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_mm S X ν β a b c) +
        128 * scoreVstar 𝒜 S X θ +
        2 * Real.sqrt (10 * Ct * scoreV1and 𝒜 S X θ *
          (165 * Ct * (scoreVplus 𝒜 S X θp + scoreLstar 𝒜 S X θ θp))) := by
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => (hθ x).1
  have hV1 : 0 ≤ scoreV1and 𝒜 S X θ := Finset.sum_nonneg fun a _ => Finset.sum_nonneg
    fun c _ => by
      have := hθ0 a; have := hθ0 c
      have : 0 ≤ cU S a c :=
        div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS a) (sg_cAp_nonneg hS c))
      have : 0 ≤ cH S a c := div_nonneg this (by linarith)
      have := sgN_nonneg (vecY S X a c)
      unfold vecYsq; positivity
  have hVp : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_vp S X θp a b c =
      scoreVplus 𝒜 S X θp := rfl
  have hVp0 : 0 ≤ scoreVplus 𝒜 S X θp := by
    rw [← hVp]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg
      fun c _ => ?_
    unfold signed_vp
    have := (hθ a).1.trans (hθ a).2.1; have := (hθ c).1.trans (hθ c).2.1
    have : 0 ≤ cU S a b :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS a) (sg_cAp_nonneg hS b))
    have : 0 ≤ cU S b c :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS b) (sg_cAp_nonneg hS c))
    have := sg_cAp_nonneg hS b
    have := sgN_nonneg (vecY S X a c)
    unfold vecYsq; positivity
  have hL0 : 0 ≤ scoreLstar 𝒜 S X θ θp := Finset.sum_nonneg fun a _ => Finset.sum_nonneg
    fun b _ => by
      have := hθ0 a; have := sg_cAp_nonneg hS b
      have : 0 ≤ cRowE S X b := Finset.sum_nonneg fun c _ => sgN_nonneg _
      unfold cP; positivity
  have hV4 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_vp S X θp b a c =
      scoreVplus 𝒜 S X θp := by
    rw [← hVp, sg_swap12 𝒜 (fun a b c => signed_vp S X θp a b c)]
  have hV5 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_vp S X θp b c a =
      scoreVplus 𝒜 S X θp := by
    rw [← hV4, sg_swap13 𝒜 (fun a b c => signed_vp S X θp b a c)]
  have hL5 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_l S X θ θp c b a =
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_l S X θ θp a b c :=
    (sg_swap13 𝒜 (fun a b c => signed_l S X θ θp a b c)).symm
  have hL := sg_L_sum hS X 𝒜 (θp := θp) hθ0
  have hQ := sg_Q1_sum hS X 𝒜 hθ0
  have hV6 := sg_V6_sum hS X 𝒜 hθ0
  refine (sub_le_iff_le_add'.mp (sg_eps (X := 10 * Ct * scoreV1and 𝒜 S X θ)
    (Y := 165 * Ct * (scoreVplus 𝒜 S X θp + scoreLstar 𝒜 S X θ θp)) (by positivity)
    (by positivity) fun ε hε => ?_))
  have hpt : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      θ a * θ c * signed_err S X ν β Ct K a b c ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        ((K + 2 + 5 * Ct * ε) * (θ a * θ c * signed_q1 S X a b c) + signed_mm S X ν β a b c +
          Ct / ε * (33 * signed_vp S X θp a b c) +
          2 * Ct / ε * (33 * (signed_l S X θ θp a b c + signed_vp S X θp b a c)) +
          2 * Ct / ε * (33 * (signed_l S X θ θp c b a + signed_vp S X θp b c a)) +
          128 * signed_v6 S X θ a b c) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc =>
      sg_err_pt hS hSs X ν β hθ hK hCt hε (Ne.symm (Finset.ne_of_mem_erase hb))
        (Ne.symm (Finset.ne_of_mem_erase hc))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
  rw [hVp, hV4, hV5, hL5] at hpt
  have hx : 0 ≤ K + 2 + 5 * Ct * ε := by positivity
  have j1 := mul_le_mul_of_nonneg_left hQ hx
  have hεC : 0 ≤ Ct / ε := by positivity
  have hεC2 : 0 ≤ 2 * Ct / ε := by positivity
  have j2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show (∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        signed_l S X θ θp a b c) + scoreVplus 𝒜 S X θp ≤
        scoreLstar 𝒜 S X θ θp + scoreVplus 𝒜 S X θp by linarith)
      (by norm_num : (0 : ℝ) ≤ 33)) hεC2
  have e1 : Ct / ε * (33 * scoreVplus 𝒜 S X θp) +
      2 * Ct / ε * (33 * (scoreLstar 𝒜 S X θ θp + scoreVplus 𝒜 S X θp)) +
      2 * Ct / ε * (33 * (scoreLstar 𝒜 S X θ θp + scoreVplus 𝒜 S X θp)) =
      Ct / ε * (165 * scoreVplus 𝒜 S X θp + 132 * scoreLstar 𝒜 S X θ θp) := by ring
  have e2 : 165 * Ct * (scoreVplus 𝒜 S X θp + scoreLstar 𝒜 S X θ θp) / ε =
      Ct / ε * (165 * scoreVplus 𝒜 S X θp + 165 * scoreLstar 𝒜 S X θ θp) := by ring
  have e3 := mul_le_mul_of_nonneg_left (show 165 * scoreVplus 𝒜 S X θp +
    132 * scoreLstar 𝒜 S X θ θp ≤ 165 * scoreVplus 𝒜 S X θp +
      165 * scoreLstar 𝒜 S X θ θp by linarith) hεC
  linarith


/-- (41.30) [eq:SB24] at the copy level: the triple sum of the first line of (41.29)
[eq:SB23] over the windows `ℰ` is bounded below by the scores, the two small-link sums and the
Cauchy–Schwarz term. -/
private theorem sg_core {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hSs : Sᵀ = S)
    (X : κ → F) {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ} [IsFiniteMeasure ν] {Cw Ct Cg Ca Cm : ℝ}
    (hCw : 0 ≤ Cw) (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg) (hCa : 0 ≤ Ca)
    (hW : ∀ s : ℂ, ‖s‖ < 1 → ∀ r : ℝ, 0 < r → ∀ I : Set ℝ, MeasurableSet I →
      I ⊆ {y | ‖closeU s (closePhase β y)‖ ≤ r} →
      ∫ y in I, ‖closeU s (closePhase β y)‖ ^ 2 ∂ν ≤ Cw * closeAperture s * r)
    (hT : ∀ s : ℂ, ‖s‖ < 1 → ∀ v : ℝ, 0 < v →
      ‖∫ y, Set.indicator {y | ‖closeU s (closePhase β y)‖ ≤ v}
          (fun y => closeU s (closePhase β y)) y ∂ν‖ ≤ Ct * closeAperture s ∧
      ‖∫ y, Set.indicator {y | v < ‖closeU s (closePhase β y)‖}
          (fun y => closeU s (closePhase β y)) y ∂ν‖ ≤ 2 * Ct * closeAperture s)
    (hG : ∀ s : ℂ, ‖s‖ < 1 → ‖closeMean ν β s‖ ≤ Cg ∧
      ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s)
    (hAp : ∀ a b c : κ, a ≠ b → b ≠ c → a ≠ c → 0 < cAp S a → 0 < cAp S c → ‖S b b‖ < 1 →
      ∃ c₁ : ℂ, ‖c₁‖ ≤ 3 * Real.sqrt (1 + cU S a c) * (cU S a b + cU S b c) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ‖closeU (S b b) z‖ * (cU S a b + cU S b c) ≤ 5 →
          |(cAp (redheffer S b z) a * cAp (redheffer S b z) c + ‖redheffer S b z a c‖ ^ 2) /
              (cAp S a * cAp S c) - (1 + cU S a c) - (closeU (S b b) z * c₁).re| ≤
            Ca * ‖closeU (S b b) z‖ ^ 2 * (cU S a b + cU S b c) ^ 2)
    (𝒜 : Finset κ) {θ θp : κ → ℝ} (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ θp x ∧ θp x ≤ 1)
    (hMix : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
        ∫ t in signed_window S β a b c, signed_mix S X β a b c t ∂ν ≤
      Cm * (scoreV1or 𝒜 S X θ + scoreVstar 𝒜 S X θ)) :
    -((2 * (3 * Cg + 3 * Ct + Ca * Cw) + 5) * scoreV1and 𝒜 S X θ +
        24 * (∑ b ∈ 𝒜, ‖closeMean ν β (S b b)‖ ^ 2 * cRowE S X b) +
        176 * scoreVstar 𝒜 S X θ + 2 * (Cm * (scoreV1or 𝒜 S X θ + scoreVstar 𝒜 S X θ)) +
        (∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_mm S X ν β a b c) +
        2 * Real.sqrt (10 * Ct * scoreV1and 𝒜 S X θ *
          (165 * Ct * (scoreVplus 𝒜 S X θp + scoreLstar 𝒜 S X θ θp)))) ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
        ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν := by
  have hθ1 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x => ⟨(hθ x).1, (hθ x).2.1.trans (hθ x).2.2⟩
  have hpt : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜.erase a, ∀ c ∈ (𝒜.erase a).erase b,
      θ a * θ c * signed_mean S X ν β a b c -
          2 * (θ a * θ c * ∫ t in signed_window S β a b c, signed_mix S X β a b c t ∂ν) -
          θ a * θ c * signed_err S X ν β Ct (3 * Cg + 3 * Ct + Ca * Cw) a b c ≤
        θ a * θ c * ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν := by
    intro a _ b hb c hc
    have hab : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
    have hbc : b ≠ c := Ne.symm (Finset.ne_of_mem_erase hc)
    have hac : a ≠ c := Ne.symm (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))
    have h := sg_triple hS X hβ hCw hCt hCg hCa hW hT hG hAp hab hbc hac
    have h0 : 0 ≤ θ a * θ c := mul_nonneg (hθ1 a).1 (hθ1 c).1
    have := mul_le_mul_of_nonneg_left h h0
    linarith
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun c hc => hpt a ha b hb c hc
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have he0 : ∀ b, 0 ≤ ∫ t, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν := fun b =>
    integral_nonneg fun t => sq_nonneg _
  have he : ∀ b, 0 < cAp S b →
      ∫ t, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν ≤ 2 / cAp S b := fun b hb => by
    have hb' : ‖S b b‖ < 1 := by
      have : ‖S b b‖ ^ 2 < 1 := by rw [cAp] at hb; linarith
      nlinarith [norm_nonneg (S b b)]
    exact (hG (S b b) hb').2
  have hGs : -(scoreV1and 𝒜 S X θ +
        24 * (∑ b ∈ 𝒜, ‖closeMean ν β (S b b)‖ ^ 2 * cRowE S X b) +
        48 * scoreVstar 𝒜 S X θ) ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c * signed_mean S X ν β a b c :=
    sg_G_sum hS hSs X 𝒜 θ hθ1 (fun b => closeMean ν β (S b b))
      (fun b => ∫ t, ‖closeGamma (S b b) (closePhase β t)‖ ^ 2 ∂ν) he0 he
  have hE := sg_err_sum hS hSs X ν β 𝒜 hθ (K := 3 * Cg + 3 * Ct + Ca * Cw) (by positivity) hCt
  linarith


omit [Fintype κ] [DecidableEq κ] in
/-- `t_i = τ + β n_i > 0`. -/
private theorem sg_copyT_pos {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 < copyT τ A i := by
  unfold copyT copyBeta
  have h1 : 0 ≤ (1 - τ) / (ncp : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have := mul_nonneg h1 (Nat.cast_nonneg (α := ℝ) (openCount A i))
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- The physical state of an admissible point is unitary and symmetric. -/
private theorem sg_phys_unitary {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) :
    physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState (torusHam N v) σ' τ A y E)ᵀ = physCopyState (torusHam N v) σ' τ A y E := by
  have hnn : ∀ x, 0 ≤ physAbsorb σ' τ A x := by
    intro x
    unfold physAbsorb
    rcases hA.marks x with h | h <;> rw [h]
    · simp
    · exact mul_nonneg hA.sigma_pos.le (sg_copyT_pos hA.tau_pos hA.tau_lt A x).le
  exact ⟨scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) hnn E (hA.inv A y),
    scatMatrix_transpose (physHam_symm v σ' A y) _ E 0⟩

omit [Fintype κ] [DecidableEq κ] in
/-- `PhysAdm` is monotone in `c₀`. -/
private theorem sg_adm_mono {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ c₁ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    (h : c₀ ≤ c₁) : PhysAdm c₁ v σ' σ τ E Astar A :=
  { hA with ratio := hA.ratio.trans h }

/-- The window `ℰ` lies in `{|U| ≤ 5/(1 + w)}`. -/
private theorem sg_win_sub {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {β : ℝ} (hβ : 0 < β)
    (a b c : κ) :
    signed_window S β a b c ⊆
      {y | ‖closeU (S b b) (closePhase β y)‖ ≤ 5 / (1 + cU S a b + cU S b c)} := by
  intro t ht
  have hu : 0 ≤ cU S a b :=
    div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS a) (sg_cAp_nonneg hS b))
  have hv : 0 ≤ cU S b c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hS b) (sg_cAp_nonneg hS c))
  have hd : 0 < 1 + cU S a b + cU S b c := by linarith
  simp only [Set.mem_ofPred_eq]
  unfold signed_window at ht
  split_ifs at ht with hw
  · have hbb : ‖S b b‖ ≤ 1 := by
      have := sg_cAp_nonneg hS b
      rw [cAp] at this
      nlinarith [norm_nonneg (S b b)]
    have h2 := sg_U_le_two hbb (norm_closePhase hβ t)
    have h3 : 2 ≤ 5 / (1 + cU S a b + cU S b c) := by
      rw [le_div_iff₀ hd]; linarith
    linarith
  · simp only [Set.mem_ofPred_eq] at ht
    refine ht.trans ?_
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith

omit [Fintype κ] [DecidableEq κ] in
/-- `ℰ` is measurable. -/
private theorem sg_win_meas (S : Matrix κ κ ℂ) (β : ℝ) (a b c : κ) :
    MeasurableSet (signed_window S β a b c) := by
  unfold signed_window
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_le (measurable_const.mul (sg_gamma_meas _ β)).norm measurable_const

/-- (41.30), one-sided: at admissible states, for `ξ ∈ (0, 1]` and scores
`0 ≤ θ ≤ θ⁺ ≤ 1` on the sites, the first line of (41.29) averaged on `ℰ` and summed with
`θ_a θ_c` is at least `−C(V₁^∨ + V_* + 𝓗 + 𝓡 + √(V₁^∧(V₊(θ⁺) + L_*)))`. -/
theorem signed_terms {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ) (σ τ E Astar : ℝ)
      (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (X : Site N → F)
      (θ θp : Site N → ℝ), PhysAdm c₀ v σ' σ τ E Astar A →
      (∀ x, 0 ≤ θ x ∧ θ x ≤ θp x ∧ θp x ≤ 1) →
      let S := physCopyState (torusHam N v) σ' τ A y E
      let a := physAbsorb σ' τ A
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx (Site N) ncp → F := fun c => X c.1
      let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
      let β := copyBeta τ ncp
      let ν := shiftLaw χ (Astar / σ) β.toNNReal
      let th : CopyIdx (Site N) ncp → ℝ := fun c => θ c.1
      let thp : CopyIdx (Site N) ncp → ℝ := fun c => θp c.1
      let HH := markHH S a (ξ * Astar) X
      let RR := markRR S a (ξ * Astar) (copyOmega τ A) X
      ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q, th p * th r *
          ∫ t in (if cU Sh p q + cU Sh q r ≤ 1 / 32 then Set.univ else
              {t : ℝ | ‖closeU (Sh q q) (closePhase β t)‖ ≤
                1 / (8 * (1 + cU Sh p q + cU Sh q r))}),
            (let z := closePhase β t
             let U := closeU (Sh q q) z
             let S' := redheffer Sh q z
             let den : ℂ := (Real.sqrt (cAp Sh p * cAp Sh r) : ℂ)
             let Ac := Sh p r / den
             let Fc := Sh p q * Sh q r / ((cAp Sh q : ℂ) * den)
             let P := 1 + cU Sh p r
             let P' := (cAp S' p * cAp S' r + ‖S' p r‖ ^ 2) / (cAp Sh p * cAp Sh r)
             let T₀ := vecY Sh Xh p r
             let ΔT := vecY S' Xh p r - T₀
             let C₂ := cmul (Ac / (P : ℂ)) T₀
             let V := cmul Ac ΔT + cmul (U * Fc) T₀ + cmul (U * Fc) ΔT
             2 * (inner ℝ C₂.1 V.1 + inner ℝ C₂.2 V.2) -
               (‖C₂.1‖ ^ 2 + ‖C₂.2‖ ^ 2) * (P' - P)) ∂ν ≥
        -C * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th + HH + RR +
          Real.sqrt (scoreV1and 𝒜 Sh Xh th *
            (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp))) := by
  obtain ⟨c₁, Cw, hc₁, hCw, hWM⟩ := window_moments hχ
  obtain ⟨c₂, Ct, hc₂, hCt, hWT⟩ := window_tail hχ
  obtain ⟨c₃, Cg, hc₃, hCg, hAM⟩ := angular_moments hχ
  obtain ⟨c₄, Cm, hc₄, hCm, hMT⟩ := mixed_terms (F := F) hχ
  obtain ⟨c₅, Cs, hc₅, hCs, hSL⟩ := small_link_mean (F := F) hχ
  obtain ⟨c₆, Cr, hc₆, hCr, hSR⟩ := small_link_rowE (F := F) hχ
  obtain ⟨Ca, hCa, hAp⟩ := mixed_aperture.{0}
  refine ⟨min c₁ (min c₂ (min c₃ (min c₄ (min c₅ c₆)))), by positivity, ?_⟩
  intro ξ hξ hξ1
  refine ⟨(2 * (3 * Cg + 3 * Ct + Ca * Cw) + 5) + 2 * Cm + 176 + 24 * Cr + Cs + 82 * Ct + 1,
    by positivity, ?_⟩
  intro N _ ncp v σ' σ τ E Astar A y X θ θp hA hθ S a Sh Xh 𝒜 β ν th thp HH RR
  -- the admissible point
  have hm1 : min c₁ (min c₂ (min c₃ (min c₄ (min c₅ c₆)))) ≤ c₁ := min_le_left _ _
  have hm2 : min c₁ (min c₂ (min c₃ (min c₄ (min c₅ c₆)))) ≤ c₂ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min c₁ (min c₂ (min c₃ (min c₄ (min c₅ c₆)))) ≤ c₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm4 : min c₁ (min c₂ (min c₃ (min c₄ (min c₅ c₆)))) ≤ c₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hm5 : min c₁ (min c₂ (min c₃ (min c₄ (min c₅ c₆)))) ≤ c₅ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hm6 : min c₁ (min c₂ (min c₃ (min c₄ (min c₅ c₆)))) ≤ c₆ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hSu, hSs⟩ := sg_phys_unitary hA y
  have hShu : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hA.tau_pos hA.tau_lt.le hA.ncp_pos A hSu
  have hShs : Shᵀ = Sh := copyMatrix_transpose τ A hSs
  have hβ : 0 < β := div_pos (by linarith [hA.tau_lt]) (by exact_mod_cast hA.ncp_pos)
  have hΛ : 0 < Astar / σ := div_pos hA.astar_pos hA.sigma_pos
  have hr := hA.ratio
  have : IsFiniteMeasure ν := sg_shiftLaw_finite χ _ _
  have hW : ∀ s : ℂ, ‖s‖ < 1 → ∀ r : ℝ, 0 < r → ∀ I : Set ℝ, MeasurableSet I →
      I ⊆ {y | ‖closeU s (closePhase β y)‖ ≤ r} →
      ∫ y in I, ‖closeU s (closePhase β y)‖ ^ 2 ∂ν ≤ Cw * closeAperture s * r := by
    intro s hs r hr' I hI hIsub
    have h := hWM β (Astar / σ) hβ hΛ (hr.trans hm1) s hs r hr' I hI hIsub 2 le_rfl
    norm_num at h
    exact h
  have hT : ∀ s : ℂ, ‖s‖ < 1 → ∀ v : ℝ, 0 < v →
      ‖∫ y, Set.indicator {y | ‖closeU s (closePhase β y)‖ ≤ v}
          (fun y => closeU s (closePhase β y)) y ∂ν‖ ≤ Ct * closeAperture s ∧
      ‖∫ y, Set.indicator {y | v < ‖closeU s (closePhase β y)‖}
          (fun y => closeU s (closePhase β y)) y ∂ν‖ ≤ 2 * Ct * closeAperture s :=
    fun s hs v hv => (hWT β (Astar / σ) hβ hΛ (hr.trans hm2) s hs v hv).2
  have hG : ∀ s : ℂ, ‖s‖ < 1 → ‖closeMean ν β s‖ ≤ Cg ∧
      ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s := fun s hs =>
    ⟨(hAM β (Astar / σ) hβ hΛ (hr.trans hm3) s hs).2.1,
      (hAM β (Astar / σ) hβ hΛ (hr.trans hm3) s hs).2.2.1⟩
  have hAp' : ∀ a b c : CopyIdx (Site N) ncp, a ≠ b → b ≠ c → a ≠ c → 0 < cAp Sh a →
      0 < cAp Sh c → ‖Sh b b‖ < 1 →
      ∃ c₁ : ℂ, ‖c₁‖ ≤ 3 * Real.sqrt (1 + cU Sh a c) * (cU Sh a b + cU Sh b c) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ‖closeU (Sh b b) z‖ * (cU Sh a b + cU Sh b c) ≤ 5 →
          |(cAp (redheffer Sh b z) a * cAp (redheffer Sh b z) c + ‖redheffer Sh b z a c‖ ^ 2) /
              (cAp Sh a * cAp Sh c) - (1 + cU Sh a c) - (closeU (Sh b b) z * c₁).re| ≤
            Ca * ‖closeU (Sh b b) z‖ ^ 2 * (cU Sh a b + cU Sh b c) ^ 2 := by
    intro a b c hab hbc hac ha hc hb
    obtain ⟨c₁, h1, h2⟩ := hAp (CopyIdx (Site N) ncp) Sh hShu hShs a b c hab hbc hac ha hc hb
    exact ⟨c₁, h1, fun z hz h5 => (h2 z hz h5).1⟩
  have hθ' : ∀ x, 0 ≤ th x ∧ th x ≤ thp x ∧ thp x ≤ 1 := fun x => hθ x.1
  have hth1 : ∀ x, 0 ≤ th x ∧ th x ≤ 1 := fun x =>
    ⟨(hθ x.1).1, (hθ x.1).2.1.trans (hθ x.1).2.2⟩
  have hMix : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, th a * th c *
        ∫ t in signed_window Sh β a b c, signed_mix Sh Xh β a b c t ∂ν ≤
      Cm * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th) :=
    hMT (CopyIdx (Site N) ncp) Sh hShu hShs 𝒜 Xh th hth1 β (Astar / σ) hβ hΛ (hr.trans hm4)
      (signed_window Sh β) (sg_win_meas Sh β) (sg_win_sub hShu hβ)
  have key := sg_core hShu hShs Xh hβ hCw.le hCt.le hCg.le hCa.le hW hT hG hAp' 𝒜 hθ' hMix
  have hM : ∑ b ∈ 𝒜, ‖closeMean ν β (Sh b b)‖ ^ 2 * cRowE Sh Xh b ≤ Cr * HH :=
    hSR ξ hξ hξ1 N ncp v σ' σ τ E Astar A y X (sg_adm_mono hA hm6)
  have hMm : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, signed_mm Sh Xh ν β a b c ≤
      Cs * RR :=
    hSL ξ hξ hξ1 N ncp v σ' σ τ E Astar A y X (sg_adm_mono hA hm5)
  -- nonnegativity of the scores
  have hU0 : ∀ i j, 0 ≤ cU Sh i j := fun i j =>
    div_nonneg (sq_nonneg _) (mul_nonneg (sg_cAp_nonneg hShu i) (sg_cAp_nonneg hShu j))
  have hH0 : ∀ i j, 0 ≤ cH Sh i j := fun i j => div_nonneg (hU0 i j) (by linarith [hU0 i j])
  have hV1or : 0 ≤ scoreV1or 𝒜 Sh Xh th := Finset.sum_nonneg fun a _ => Finset.sum_nonneg
    fun c _ => mul_nonneg (mul_nonneg (hth1 a).1 (hH0 a c)) (sgN_nonneg _)
  have hV1and : 0 ≤ scoreV1and 𝒜 Sh Xh th := Finset.sum_nonneg fun a _ => Finset.sum_nonneg
    fun c _ => mul_nonneg (mul_nonneg (mul_nonneg (hth1 a).1 (hth1 c).1) (hH0 a c))
      (sgN_nonneg _)
  have hV1le : scoreV1and 𝒜 Sh Xh th ≤ scoreV1or 𝒜 Sh Xh th :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => by
      have h1 : th a * th c ≤ th a := mul_le_of_le_one_right (hth1 a).1 (hth1 c).2
      have h2 : 0 ≤ cH Sh a c * vecYsq Sh Xh a c := mul_nonneg (hH0 a c) (sgN_nonneg _)
      have := mul_le_mul_of_nonneg_right h1 h2
      calc th a * th c * cH Sh a c * vecYsq Sh Xh a c =
            th a * th c * (cH Sh a c * vecYsq Sh Xh a c) := by ring
        _ ≤ th a * (cH Sh a c * vecYsq Sh Xh a c) := this
        _ = th a * cH Sh a c * vecYsq Sh Xh a c := by ring
  have hVs : 0 ≤ scoreVstar 𝒜 Sh Xh th := by
    unfold scoreVstar scoreV0
    refine add_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => ?_)
    · exact div_nonneg (mul_nonneg (hth1 a).1 (sq_nonneg _)) (sg_cAp_nonneg hShu a)
    · unfold cP
      have := (hth1 a).1; have := sg_cAp_nonneg hShu b
      positivity
  have hM0 : 0 ≤ ∑ b ∈ 𝒜, ‖closeMean ν β (Sh b b)‖ ^ 2 * cRowE Sh Xh b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun c _ => sgN_nonneg _)
  have hMm0 : 0 ≤ ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      signed_mm Sh Xh ν β a b c := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => by
      unfold signed_mm
      have := hU0 a b; have := hU0 b c; have := sg_cAp_nonneg hShu b
      have := sgN_nonneg (vecY Sh Xh a c)
      split_ifs
      · unfold vecYsq; positivity
      · exact le_rfl
  have hHH : 0 ≤ HH := by nlinarith
  have hRR : 0 ≤ RR := by nlinarith
  -- the Cauchy–Schwarz term
  have hsq : Real.sqrt (10 * Ct * scoreV1and 𝒜 Sh Xh th *
      (165 * Ct * (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp))) ≤
      41 * Ct * Real.sqrt (scoreV1and 𝒜 Sh Xh th *
        (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp)) := by
    set W := scoreV1and 𝒜 Sh Xh th * (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp)
    have e : 10 * Ct * scoreV1and 𝒜 Sh Xh th *
        (165 * Ct * (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp)) =
        1650 * Ct ^ 2 * W := by ring
    rw [e]
    rcases le_or_gt 0 W with hW0 | hW0
    · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hW0]
      nlinarith [mul_nonneg (sq_nonneg Ct) hW0]
    · rw [Real.sqrt_eq_zero'.mpr (by nlinarith [sq_nonneg Ct])]
      positivity
  have hsq0 := Real.sqrt_nonneg (scoreV1and 𝒜 Sh Xh th *
    (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp))
  -- the final constants
  have hCaCw : 0 < Ca * Cw := mul_pos hCa hCw
  set C := (2 * (3 * Cg + 3 * Ct + Ca * Cw) + 5) + 2 * Cm + 176 + 24 * Cr + Cs + 82 * Ct + 1
    with hC
  have hk1 := mul_le_mul_of_nonneg_left hV1le
    (show 0 ≤ 2 * (3 * Cg + 3 * Ct + Ca * Cw) + 5 by positivity)
  have hk2 := mul_le_mul_of_nonneg_right
    (show 2 * (3 * Cg + 3 * Ct + Ca * Cw) + 5 + 2 * Cm ≤ C by rw [hC]; linarith) hV1or
  have hk3 := mul_le_mul_of_nonneg_right (show 176 + 2 * Cm ≤ C by rw [hC]; linarith) hVs
  have hk4 := mul_le_mul_of_nonneg_right (show 24 * Cr ≤ C by rw [hC]; linarith) hHH
  have hk5 := mul_le_mul_of_nonneg_right (show Cs ≤ C by rw [hC]; linarith) hRR
  have hk6 := mul_le_mul_of_nonneg_right (show 82 * Ct ≤ C by rw [hC]; linarith) hsq0
  have hfin : -C * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th + HH + RR +
      Real.sqrt (scoreV1and 𝒜 Sh Xh th *
        (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp))) ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, th a * th c *
        ∫ t in signed_window Sh β a b c, signed_integrand Sh Xh β a b c t ∂ν := by
    refine le_trans ?_ key
    linarith
  exact hfin

end SignedTerms

end Anderson2D.Variation
