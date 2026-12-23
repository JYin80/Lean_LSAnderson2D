module

public import Anderson2D.Variation.FirstVariation

/-!
# Passage to aggregate labels, §41.2.5

On the large-count event, with scores one on the selected marks, the copy-level variations `V₀`,
`V₁^∨`, `V₊` dominate, up to an absolute factor, the aggregate variations restricted to a
selected row, a selected endpoint, and two selected outer endpoints.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Anderson2D.Variation

open Anderson2D.Transmission

section CopyPhys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A copy is active iff it is an open ordinary copy over a mark. -/
private theorem mem_activeCopies {Mk : Finset ι} {A : Finset (ι × Fin ncp)}
    {a : CopyIdx ι ncp} :
    a ∈ activeCopies Mk A ↔ ∃ i k, a = (i, some k) ∧ i ∈ Mk ∧ (i, k) ∉ A := by
  obtain ⟨i, o⟩ := a
  cases o with
  | none => simp [activeCopies]
  | some k =>
    simp [activeCopies]

/-- Summing a function of the site over the active copies gives the open counts as weights. -/
private theorem sum_active (Mk : Finset ι) (A : Finset (ι × Fin ncp)) (f : ι → ℝ) :
    ∑ a ∈ activeCopies Mk A, f a.1 = ∑ i ∈ Mk, (openCount A i : ℝ) * f i := by
  rw [activeCopies, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, reduceCtorEq, false_and, exists_false, and_false, ite_false,
    zero_add, Option.some.injEq, exists_eq_left']
  have h : ∀ x : ι, (∑ k : Fin ncp, if x ∈ Mk ∧ (x, k) ∉ A then f x else 0) =
      if x ∈ Mk then (openCount A x : ℝ) * f x else 0 := fun x => by
    by_cases hx : x ∈ Mk
    · simp only [hx, true_and, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- If `n ≥ 4`, `t ≥ 0` and `n t ≤ s`, then `4 t ≤ s`. -/
private theorem four_mul_le {n s t : ℝ} (hn : 4 ≤ n) (ht : 0 ≤ t) (hs : n * t ≤ s) :
    4 * t ≤ s := by
  nlinarith

/-- Counting ordered pairs of distinct active copies: at least the fraction `3/4` of all pairs of
copies over the marks, when every mark has at least four open copies. -/
private theorem pair_count {Mk : Finset ι} {A : Finset (ι × Fin ncp)}
    (hn : ∀ i ∈ Mk, 4 ≤ openCount A i) (m : ι → ι → ℝ)
    (hm : ∀ i ∈ Mk, ∀ k ∈ Mk, 0 ≤ m i k) :
    3 / 4 * ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i k ≤
      ∑ a ∈ activeCopies Mk A, ∑ c ∈ (activeCopies Mk A).erase a, m a.1 c.1 := by
  have hn' : ∀ i ∈ Mk, (4 : ℝ) ≤ openCount A i := fun i hi => by exact_mod_cast hn i hi
  have h1 : ∀ a ∈ activeCopies Mk A, ∑ c ∈ (activeCopies Mk A).erase a, m a.1 c.1 =
      (∑ c ∈ activeCopies Mk A, m a.1 c.1) - m a.1 a.1 := fun a ha => Finset.sum_erase_eq_sub ha
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have h2 : ∀ a ∈ activeCopies Mk A, ∑ c ∈ activeCopies Mk A, m a.1 c.1 =
      ∑ k ∈ Mk, (openCount A k : ℝ) * m a.1 k := fun a _ => sum_active Mk A (m a.1)
  rw [Finset.sum_congr rfl h2, sum_active Mk A (fun i => ∑ k ∈ Mk, (openCount A k : ℝ) * m i k),
    sum_active Mk A (fun i => m i i), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hsum : (openCount A i : ℝ) * m i i ≤ ∑ k ∈ Mk, (openCount A k : ℝ) * m i k :=
    Finset.single_le_sum (f := fun k => (openCount A k : ℝ) * m i k)
      (fun k hk => mul_nonneg (by linarith [hn' k hk]) (hm i hi k hk)) hi
  have hmi := hm i hi i hi
  have hni := hn' i hi
  have h4 : 4 * m i i ≤ ∑ k ∈ Mk, (openCount A k : ℝ) * m i k := by nlinarith
  have h5 : 0 ≤ ∑ k ∈ Mk, (openCount A k : ℝ) * m i k := le_trans (by positivity) h4
  nlinarith

/-- Counting ordered triples of distinct active copies: at least the fraction `1/4` of all triples
of copies over the marks, when every mark has at least four open copies. -/
private theorem triple_count {Mk : Finset ι} {A : Finset (ι × Fin ncp)}
    (hn : ∀ i ∈ Mk, 4 ≤ openCount A i) (m : ι → ι → ι → ℝ)
    (hm : ∀ i ∈ Mk, ∀ j ∈ Mk, ∀ k ∈ Mk, 0 ≤ m i j k) :
    1 / 4 * ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) *
        ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k ≤
      ∑ a ∈ activeCopies Mk A, ∑ b ∈ (activeCopies Mk A).erase a,
        ∑ c ∈ ((activeCopies Mk A).erase a).erase b, m a.1 b.1 c.1 := by
  set 𝒜 := activeCopies Mk A with h𝒜
  have hn' : ∀ i ∈ Mk, (4 : ℝ) ≤ openCount A i := fun i hi => by exact_mod_cast hn i hi
  have hm𝒜 : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ c ∈ 𝒜, 0 ≤ m a.1 b.1 c.1 := fun a ha b hb c hc => by
    obtain ⟨i, k, rfl, hi, -⟩ := mem_activeCopies.1 ha
    obtain ⟨j, l, rfl, hj, -⟩ := mem_activeCopies.1 hb
    obtain ⟨k', l', rfl, hk, -⟩ := mem_activeCopies.1 hc
    exact hm i hi j hj k' hk
  -- the contribution of each first copy
  have hper : ∀ a ∈ 𝒜, (∑ b ∈ 𝒜, ∑ c ∈ 𝒜, m a.1 b.1 c.1) - (∑ c ∈ 𝒜, m a.1 a.1 c.1) -
      (∑ b ∈ 𝒜, m a.1 b.1 a.1) - (∑ b ∈ 𝒜, m a.1 b.1 b.1) ≤
      ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, m a.1 b.1 c.1 := by
    intro a ha
    have h1 : ∀ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, m a.1 b.1 c.1 =
        (∑ c ∈ 𝒜, m a.1 b.1 c.1) - m a.1 b.1 a.1 - m a.1 b.1 b.1 := fun b hb => by
      rw [Finset.sum_erase_eq_sub hb, Finset.sum_erase_eq_sub ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_erase_eq_sub ha]
    have h2 : ∑ b ∈ 𝒜.erase a, m a.1 b.1 a.1 ≤ ∑ b ∈ 𝒜, m a.1 b.1 a.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a 𝒜)
        fun b hb _ => hm𝒜 a ha b hb a ha
    have h3 : ∑ b ∈ 𝒜.erase a, m a.1 b.1 b.1 ≤ ∑ b ∈ 𝒜, m a.1 b.1 b.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a 𝒜)
        fun b hb _ => hm𝒜 a ha b hb b hb
    linarith
  refine le_trans ?_ (Finset.sum_le_sum hper)
  simp only [Finset.sum_sub_distrib]
  -- convert the sums over copies into sums over marks
  have e1 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜, ∑ c ∈ 𝒜, m a.1 b.1 c.1 =
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) *
        ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
    have h3 : ∀ a b : CopyIdx ι ncp, ∑ c ∈ 𝒜, m a.1 b.1 c.1 =
        ∑ k ∈ Mk, (openCount A k : ℝ) * m a.1 b.1 k := fun a b => sum_active Mk A (m a.1 b.1)
    have h2 : ∀ a : CopyIdx ι ncp, ∑ b ∈ 𝒜, ∑ c ∈ 𝒜, m a.1 b.1 c.1 =
        ∑ j ∈ Mk, (openCount A j : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m a.1 j k :=
      fun a => by
        simp only [h3]
        exact sum_active Mk A (fun j => ∑ k ∈ Mk, (openCount A k : ℝ) * m a.1 j k)
    simp only [h2]
    exact sum_active Mk A
      (fun i => ∑ j ∈ Mk, (openCount A j : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k)
  have e2 : ∑ a ∈ 𝒜, ∑ c ∈ 𝒜, m a.1 a.1 c.1 =
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i i k := by
    have h2 : ∀ a : CopyIdx ι ncp, ∑ c ∈ 𝒜, m a.1 a.1 c.1 =
        ∑ k ∈ Mk, (openCount A k : ℝ) * m a.1 a.1 k := fun a => sum_active Mk A (m a.1 a.1)
    simp only [h2]
    exact sum_active Mk A (fun i => ∑ k ∈ Mk, (openCount A k : ℝ) * m i i k)
  have e3 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜, m a.1 b.1 a.1 =
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) * m i j i := by
    have h2 : ∀ a : CopyIdx ι ncp, ∑ b ∈ 𝒜, m a.1 b.1 a.1 =
        ∑ j ∈ Mk, (openCount A j : ℝ) * m a.1 j a.1 :=
      fun a => sum_active Mk A (fun j => m a.1 j a.1)
    simp only [h2]
    exact sum_active Mk A (fun i => ∑ j ∈ Mk, (openCount A j : ℝ) * m i j i)
  have e4 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜, m a.1 b.1 b.1 =
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) * m i j j := by
    have h2 : ∀ a : CopyIdx ι ncp, ∑ b ∈ 𝒜, m a.1 b.1 b.1 =
        ∑ j ∈ Mk, (openCount A j : ℝ) * m a.1 j j := fun a => sum_active Mk A (fun j => m a.1 j j)
    simp only [h2]
    exact sum_active Mk A (fun i => ∑ j ∈ Mk, (openCount A j : ℝ) * m i j j)
  rw [e1, e2, e3, e4]
  -- each of the three diagonal sums is at most a quarter of the full sum
  have hT : ∀ i ∈ Mk, ∀ j ∈ Mk, 0 ≤ ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := fun i hi j hj =>
    Finset.sum_nonneg fun k hk => mul_nonneg (by linarith [hn' k hk]) (hm i hi j hj k hk)
  have hS1 : 4 * ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i i k ≤
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) *
        ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hs : (openCount A i : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i i k ≤
        ∑ j ∈ Mk, (openCount A j : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k :=
      Finset.single_le_sum
        (f := fun j => (openCount A j : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k)
        (fun j hj => mul_nonneg (by linarith [hn' j hj]) (hT i hi j hj)) hi
    have hni := hn' i hi
    have hTi := hT i hi i hi
    have h := four_mul_le hni hTi hs
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ openCount A i)]
  have hS2 : 4 * ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) * m i j j ≤
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) *
        ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hni := hn' i hi
    have hs : 4 * ∑ j ∈ Mk, (openCount A j : ℝ) * m i j j ≤
        ∑ j ∈ Mk, (openCount A j : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hnj := hn' j hj
      have hmj := hm i hi j hj j hj
      have h1 : (openCount A j : ℝ) * m i j j ≤ ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k :=
        Finset.single_le_sum (f := fun k => (openCount A k : ℝ) * m i j k)
          (fun k hk => mul_nonneg (by linarith [hn' k hk]) (hm i hi j hj k hk)) hj
      have h := four_mul_le hnj hmj h1
      nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ openCount A j)]
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ openCount A i)]
  have hS3 : 4 * ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) * m i j i ≤
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) *
        ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hni := hn' i hi
    have hs : 4 * ∑ j ∈ Mk, (openCount A j : ℝ) * m i j i ≤
        ∑ j ∈ Mk, (openCount A j : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hnj := hn' j hj
      have hmj := hm i hi j hj i hi
      have h1 : (openCount A i : ℝ) * m i j i ≤ ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k :=
        Finset.single_le_sum (f := fun k => (openCount A k : ℝ) * m i j k)
          (fun k hk => mul_nonneg (by linarith [hn' k hk]) (hm i hi j hj k hk)) hi
      have h := four_mul_le hni hmj h1
      nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ openCount A j)]
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ openCount A i)]
  linarith

/-- Off the marks the row of `S` is a unit row, so the vector `Y` of a pair with its first
endpoint off the marks vanishes. -/
private theorem vecYsq_zero_left {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {i : ι}
    (hi : ∀ k, (S - 1) i k = 0) (X : ι → F) (k : ι) : vecYsq S X i k = 0 := by
  have hrow : ∀ l, S i l = if i = l then 1 else 0 := fun l => by
    have h := hi l
    rw [Matrix.sub_apply, sub_eq_zero] at h
    rw [h, Matrix.one_apply]
  have hcol : S k i = if i = k then 1 else 0 := by
    have h := congrFun (congrFun hsym i) k
    rw [Matrix.transpose_apply] at h
    rw [h, hrow k]
  have e1 : ∀ l, ((if i = l then (1 : ℂ) else 0) * conj (S k l)).re • X l =
      if i = l then (S k l).re • X l else 0 := fun l => by
    split_ifs <;> simp
  have e2 : ∀ l, ((if i = l then (1 : ℂ) else 0) * conj (S k l)).im • X l =
      if i = l then -(S k l).im • X l else 0 := fun l => by
    split_ifs <;> simp
  have hY : vecY S X i k = (0, 0) := by
    unfold vecY
    simp only [hrow, e1, e2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hcol]
    by_cases h : i = k
    · subst h
      simp
    · simp [h]
  rw [vecYsq, hY]
  simp

/-- `|Y_ik|² = |Y_ki|²`. -/
private theorem vecYsq_comm (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) :
    vecYsq S X i k = vecYsq S X k i := by
  have hre : ∀ l, (S k l * conj (S i l)).re = (S i l * conj (S k l)).re := fun l => by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him : ∀ l, (S k l * conj (S i l)).im = -(S i l * conj (S k l)).im := fun l => by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : (vecY S X k i).1 = (vecY S X i k).1 := by
    unfold vecY
    simp only [hre]
    by_cases h : i = k
    · subst h; rfl
    · simp [h, Ne.symm h]
  have h2 : (vecY S X k i).2 = -(vecY S X i k).2 := by
    unfold vecY
    simp only [him, neg_smul, Finset.sum_neg_distrib]
  rw [vecYsq, vecYsq, h1, h2, norm_neg]

omit [Fintype ι] in
/-- `W_ik = W_ki` for a symmetric matrix. -/
private theorem scatW_comm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  have hT : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, Matrix.transpose_one, hsym]
  have h := congrFun (congrFun hT i) k
  rw [Matrix.transpose_apply] at h
  unfold scatW
  rw [h]

/-- The weights `W`, `α`, `q`, `h` are nonnegative. -/
private theorem scatAlpha_nonneg' (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem wQ_nonneg' (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k := by
  unfold wQ
  have h2 : wAlpha (scatW S) i = scatAlpha S i := rfl
  have h3 : wAlpha (scatW S) k = scatAlpha S k := rfl
  rw [h2, h3]
  have := scatAlpha_nonneg' S i
  have := scatAlpha_nonneg' S k
  have : 0 ≤ scatW S i k := sq_nonneg _
  positivity

private theorem wH_nonneg' (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wH (scatW S) i k := by
  unfold wH
  have := wQ_nonneg' S i k
  positivity

/-- The aggregate pair term is symmetric. -/
private theorem pairTerm_comm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (X : ι → F) (i k : ι) :
    wH (scatW S) i k * vecYsq S X i k = wH (scatW S) k i * vecYsq S X k i := by
  rw [vecYsq_comm S X i k]
  congr 1
  unfold wH wQ wAlpha
  rw [scatW_comm hsym i k, mul_comm (∑ l, scatW S i l)]

/-- Off the marks the row sum `α` vanishes. -/
private theorem scatAlpha_zero {S : Matrix ι ι ℂ} {i : ι} (hi : ∀ k, (S - 1) i k = 0) :
    scatAlpha S i = 0 :=
  Finset.sum_eq_zero fun k _ => by simp [scatW, hi k]

section EventLemmas

variable {S : Matrix ι ι ℂ} {τ : ℝ} {A : Finset (ι × Fin ncp)} {Mk : Finset ι}

/-- The large-count hypotheses on the matrix, the closure set and the marks, in the form used by
the copy identities: `τ < 1`, `p_i ≤ 1/32`, `n_i ≥ 4` and `ω_i ≥ 1/2` on the marks. -/
structure AggregatePassage_Event (S : Matrix ι ι ℂ) (τ : ℝ) (A : Finset (ι × Fin ncp))
    (Mk : Finset ι) : Prop where
  /-- `S` is unitary. -/
  unitary : S ∈ unitaryGroup ι ℂ
  /-- `S` is symmetric. -/
  symm : Sᵀ = S
  /-- The closure parameter is positive. -/
  tau0 : 0 < τ
  /-- The closure parameter is below one. -/
  tau1 : τ < 1
  /-- There is at least one ordinary copy per site. -/
  ncp0 : 0 < ncp
  /-- Every copy probability is at most `1/32`. -/
  small : ∀ i, copyP τ A i ≤ 1 / 32
  /-- Off the marks the rows of `S` are those of the identity. -/
  off : ∀ i ∉ Mk, ∀ k, (S - 1) i k = 0
  /-- Every mark has at least four open copies. -/
  four : ∀ i ∈ Mk, 4 ≤ openCount A i
  /-- Every mark has `ω_i ≥ 1/2`. -/
  omega : ∀ i ∈ Mk, 1 / 2 ≤ copyOmega τ A i

/-- `p_i > 0` on the marks. -/
private theorem AggregatePassage_Event.p_pos
    (E : AggregatePassage_Event S τ A Mk) {i : ι}
    (hi : i ∈ Mk) : 0 < copyP τ A i := by
  have hn : (4 : ℝ) ≤ openCount A i := by exact_mod_cast E.four i hi
  have ho := E.omega i hi
  unfold copyOmega at ho
  by_contra h
  have h' : copyP τ A i ≤ 0 := not_lt.1 h
  nlinarith

/-- For a mark `i` with an open copy `k₁`: the aperture and the vector `D̂` of the copy, and the
bounds on `ρ_i`. -/
private theorem AggregatePassage_Event.single
    (E : AggregatePassage_Event S τ A Mk) (X : ι → F) {i : ι}
    {k₁ : Fin ncp}
    (hi : i ∈ Mk) (h₁ : (i, k₁) ∉ A) :
    cAp (copyMatrix τ A S) (i, some k₁) = copyP τ A i * scatAlpha S i * copyRho τ A S i ∧
    vecD (copyMatrix τ A S) (fun c => X c.1) (i, some k₁) = copyP τ A i • vecD S X i ∧
    7 / 8 ≤ copyRho τ A S i ∧ copyRho τ A S i ≤ 1 := by
  have hcard : 1 < (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).card := by
    have := E.four i hi
    unfold openCount at this
    omega
  obtain ⟨k₂, hk₂, hne⟩ := Finset.exists_mem_ne hcard k₁
  have h₂ : (i, k₂) ∉ A := (Finset.mem_filter.1 hk₂).2
  have hac : ((i, some k₁) : CopyIdx ι ncp) ≠ (i, some k₂) := by
    intro h
    simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
    exact hne h.symm
  obtain ⟨-, hD, -, hAp, -, -, hr1, hr2⟩ :=
    copy_identities E.unitary E.symm E.tau0 E.tau1 E.ncp0 A X h₁ h₂ hac (E.small i)
  exact ⟨hAp, hD, hr1, hr2⟩

/-- For two distinct open copies over marks: the squared norm of `Ŷ` and the lower bound of
`û` by `q`. -/
private theorem AggregatePassage_Event.pair
    (E : AggregatePassage_Event S τ A Mk) (X : ι → F) {i k : ι}
    {k₁ k₂ : Fin ncp}
    (hi : i ∈ Mk) (hk : k ∈ Mk) (h₁ : (i, k₁) ∉ A) (h₂ : (k, k₂) ∉ A)
    (hac : ((i, some k₁) : CopyIdx ι ncp) ≠ (k, some k₂)) :
    vecYsq (copyMatrix τ A S) (fun c => X c.1) (i, some k₁) (k, some k₂) =
        copyP τ A i * copyP τ A k * vecYsq S X i k ∧
      wQ (scatW S) i k ≤ cU (copyMatrix τ A S) (i, some k₁) (k, some k₂) := by
  obtain ⟨hY, -, -, -, -, hU, -, -⟩ :=
    copy_identities E.unitary E.symm E.tau0 E.tau1 E.ncp0 A X h₁ h₂ hac (E.small i)
  obtain ⟨-, -, hi7, hi1⟩ := E.single X hi h₁
  obtain ⟨-, -, hk7, hk1⟩ := E.single X hk h₂
  have hpp : 0 ≤ copyP τ A i * copyP τ A k := mul_nonneg (E.p_pos hi).le (E.p_pos hk).le
  refine ⟨?_, ?_⟩
  · rw [vecYsq, hY]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hpp]
    unfold vecYsq
    ring
  · rw [hU, le_div_iff₀ (by nlinarith)]
    exact mul_le_of_le_one_right (wQ_nonneg' S i k) (by nlinarith)

omit [Fintype ι] in
/-- Summing over the marks with the indicator of a subset of the marks. -/
private theorem sum_sel {Mk sel : Finset ι} (hsel : sel ⊆ Mk) (g : ι → ℝ) :
    ∑ i ∈ Mk, (if i ∈ sel then (1 : ℝ) else 0) * g i = ∑ i ∈ sel, g i := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsel]

/-- The row inequality for one copy: `p |D|²/α ≤ |p D|²/(p α ρ)` for `ρ ∈ (0, 1]`. -/
private theorem real_row {p D2 α ρ : ℝ} (hp : 0 < p) (hD : 0 ≤ D2) (hα : 0 ≤ α) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) : p * (D2 / α) ≤ p ^ 2 * D2 / (p * α * ρ) := by
  rcases hα.eq_or_lt with h | h
  · subst h
    simp
  · rw [← mul_div_assoc, div_le_div_iff₀ h (by positivity)]
    have : 0 ≤ p ^ 2 * D2 * α := by positivity
    nlinarith

/-- First conjunct of §41.2.5: `V₀` dominates `Z₀` with the factor `1/2`. -/
private theorem AggregatePassage_Event.conj0
    (E : AggregatePassage_Event S τ A Mk) (X : ι → F)
    {sel : Finset ι} (hsel : sel ⊆ Mk) :
    (1 / 2 : ℝ) * varZ0 sel S X ≤ scoreV0 (activeCopies Mk A) (copyMatrix τ A S)
      (fun c => X c.1) (fun c => if c.1 ∈ sel then 1 else 0) := by
  have hterm : ∀ a ∈ activeCopies Mk A, (if a.1 ∈ sel then (1 : ℝ) else 0) *
      (copyP τ A a.1 * (‖vecD S X a.1‖ ^ 2 / scatAlpha S a.1)) ≤
      (if a.1 ∈ sel then (1 : ℝ) else 0) * ‖vecD (copyMatrix τ A S) (fun c => X c.1) a‖ ^ 2 /
        cAp (copyMatrix τ A S) a := by
    intro a ha
    obtain ⟨i, k, rfl, hi, h₁⟩ := mem_activeCopies.1 ha
    by_cases hs : i ∈ sel
    · simp only [hs, ite_true, one_mul]
      obtain ⟨hAp, hD, hr7, hr1⟩ := E.single X hi h₁
      rw [hAp, hD, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact real_row (E.p_pos hi) (sq_nonneg _) (scatAlpha_nonneg' S i) (by linarith) hr1
    · simp [hs]
  refine le_trans ?_ (le_trans (Finset.sum_le_sum hterm) ?_)
  · rw [sum_active Mk A (fun i => (if i ∈ sel then (1 : ℝ) else 0) *
      (copyP τ A i * (‖vecD S X i‖ ^ 2 / scatAlpha S i)))]
    have hz : ∑ i ∈ sel, 1 / 2 * (‖vecD S X i‖ ^ 2 / scatAlpha S i) =
        1 / 2 * varZ0 sel S X := by
      unfold varZ0
      rw [Finset.mul_sum]
    rw [← hz, ← sum_sel hsel (fun i => 1 / 2 * (‖vecD S X i‖ ^ 2 / scatAlpha S i))]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hs : i ∈ sel
    · simp only [hs, ite_true, one_mul]
      have hz0 : 0 ≤ ‖vecD S X i‖ ^ 2 / scatAlpha S i :=
        div_nonneg (sq_nonneg _) (scatAlpha_nonneg' S i)
      have ho := E.omega i hi
      unfold copyOmega at ho
      nlinarith
    · simp [hs]
  · exact le_of_eq (Finset.sum_congr rfl fun a _ => rfl)

private theorem vecYsq_nonneg' (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) : 0 ≤ vecYsq S X i k := by
  unfold vecYsq
  positivity

/-- `q/(1 + q)` is monotone in `q ≥ 0`. -/
private theorem real_h {q u : ℝ} (hq : 0 ≤ q) (hqu : q ≤ u) : q / (1 + q) ≤ u / (1 + u) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The pair term vanishes when one endpoint is off the marks. -/
private theorem AggregatePassage_Event.pairTerm_zero
    (E : AggregatePassage_Event S τ A Mk) (X : ι → F)
    {i k : ι}
    (h : i ∉ Mk ∨ k ∉ Mk) : wH (scatW S) i k * vecYsq S X i k = 0 := by
  rcases h with h | h
  · rw [vecYsq_zero_left E.symm (E.off i h) X k, mul_zero]
  · rw [vecYsq_comm, vecYsq_zero_left E.symm (E.off k h) X i, mul_zero]

/-- Second conjunct of §41.2.5: `V₁^∨` dominates `Z₁` over the pairs with a selected endpoint
with the factor `3/32`. -/
private theorem AggregatePassage_Event.conj1
    (E : AggregatePassage_Event S τ A Mk) (X : ι → F)
    {sel : Finset ι} (hsel : sel ⊆ Mk) :
    (3 / 32 : ℝ) * varZ1 (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel) S X ≤
      scoreV1or (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1)
        (fun c => if c.1 ∈ sel then 1 else 0) := by
  set g : ι → ι → ℝ := fun i k => wH (scatW S) i k * vecYsq S X i k with hg
  have hg0 : ∀ i k, 0 ≤ g i k := fun i k =>
    mul_nonneg (wH_nonneg' S i k) (vecYsq_nonneg' S X i k)
  set m : ι → ι → ℝ := fun i k =>
    (if i ∈ sel then (1 : ℝ) else 0) * (copyP τ A i * copyP τ A k * g i k) with hm
  have hm0 : ∀ i ∈ Mk, ∀ k ∈ Mk, 0 ≤ m i k := fun i hi k hk => by
    have := (E.p_pos hi).le
    have := (E.p_pos hk).le
    have := hg0 i k
    simp only [hm]
    split_ifs <;> positivity
  -- termwise comparison
  have hterm : ∀ a ∈ activeCopies Mk A, ∀ c ∈ (activeCopies Mk A).erase a, m a.1 c.1 ≤
      (if a.1 ∈ sel then (1 : ℝ) else 0) * cH (copyMatrix τ A S) a c *
        vecYsq (copyMatrix τ A S) (fun c => X c.1) a c := by
    intro a ha c hc
    obtain ⟨i, k₁, rfl, hi, h₁⟩ := mem_activeCopies.1 ha
    obtain ⟨hca, hc⟩ := Finset.mem_erase.1 hc
    obtain ⟨k, k₂, rfl, hk, h₂⟩ := mem_activeCopies.1 hc
    by_cases hs : i ∈ sel
    · simp only [hm, hg, hs, ite_true, one_mul]
      obtain ⟨hY, hU⟩ := E.pair X hi hk h₁ h₂ hca.symm
      rw [hY]
      have hH : wH (scatW S) i k ≤ cH (copyMatrix τ A S) (i, some k₁) (k, some k₂) :=
        real_h (wQ_nonneg' S i k) hU
      have hpp := mul_nonneg (E.p_pos hi).le (E.p_pos hk).le
      have := mul_nonneg (mul_nonneg hpp (vecYsq_nonneg' S X i k)) (sub_nonneg.2 hH)
      nlinarith
    · simp [hm, hs]
  have h1 : ∑ a ∈ activeCopies Mk A, ∑ c ∈ (activeCopies Mk A).erase a, m a.1 c.1 ≤
      scoreV1or (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1)
        (fun c => if c.1 ∈ sel then 1 else 0) :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => hterm a ha c hc
  have h2 := pair_count E.four m hm0
  have h3 : (1 / 4 : ℝ) * ∑ i ∈ sel, ∑ k ∈ Mk, g i k ≤
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i k := by
    rw [Finset.mul_sum, ← sum_sel hsel (fun i => 1 / 4 * ∑ k ∈ Mk, g i k)]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hs : i ∈ sel
    · simp only [hs, ite_true, one_mul]
      have hk : ∀ k ∈ Mk, copyP τ A i * (1 / 2) * g i k ≤ (openCount A k : ℝ) * m i k :=
        fun k hk => by
        simp only [hm, hs, ite_true, one_mul]
        have ho := E.omega k hk
        unfold copyOmega at ho
        have := mul_nonneg (mul_nonneg (E.p_pos hi).le (hg0 i k)) (sub_nonneg.2 ho)
        nlinarith
      have hsum := Finset.sum_le_sum hk
      rw [← Finset.mul_sum] at hsum
      have ho := E.omega i hi
      unfold copyOmega at ho
      have hG : 0 ≤ ∑ k ∈ Mk, g i k := Finset.sum_nonneg fun k _ => hg0 i k
      have hn0 : (0 : ℝ) ≤ openCount A i := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hsum hn0, mul_le_mul_of_nonneg_right ho hG]
    · simp [hs, hm]
  have h4 : varZ1 (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel) S X ≤
      2 * ∑ i ∈ sel, ∑ k ∈ Mk, g i k := by
    have hzero : ∀ i k, i ∉ Mk ∨ k ∉ Mk → g i k = 0 := fun i k h => E.pairTerm_zero X h
    have hsubset : (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel) ⊆
        sel ×ˢ (Finset.univ : Finset ι) ∪ (Finset.univ : Finset ι) ×ˢ sel := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and]
      exact hp
    have hu : ∑ p ∈ sel ×ˢ (Finset.univ : Finset ι), g p.1 p.2 = ∑ i ∈ sel, ∑ k ∈ Mk, g i k := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Finset.sum_subset (Finset.subset_univ Mk) fun k _ hk => hzero i k (Or.inr hk)).symm
    have hv : ∑ p ∈ (Finset.univ : Finset ι) ×ˢ sel, g p.1 p.2 =
        ∑ i ∈ sel, ∑ k ∈ Mk, g i k := by
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc ∑ i, g i k = ∑ i, g k i :=
            Finset.sum_congr rfl fun i _ => pairTerm_comm E.symm X i k
        _ = ∑ i ∈ Mk, g k i :=
            (Finset.sum_subset (Finset.subset_univ Mk) fun i _ hi => hzero k i (Or.inr hi)).symm
    calc varZ1 (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel) S X
        = ∑ p ∈ (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel), g p.1 p.2 := rfl
      _ ≤ ∑ p ∈ sel ×ˢ (Finset.univ : Finset ι) ∪ (Finset.univ : Finset ι) ×ˢ sel, g p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset fun p _ _ => hg0 _ _
      _ ≤ (∑ p ∈ sel ×ˢ (Finset.univ : Finset ι), g p.1 p.2) +
            ∑ p ∈ (Finset.univ : Finset ι) ×ˢ sel, g p.1 p.2 := by
          have h := Finset.sum_union_inter (s₁ := sel ×ˢ (Finset.univ : Finset ι))
            (s₂ := (Finset.univ : Finset ι) ×ˢ sel) (f := fun p : ι × ι => g p.1 p.2)
          have h0 : 0 ≤ ∑ p ∈ sel ×ˢ (Finset.univ : Finset ι) ∩ (Finset.univ : Finset ι) ×ˢ sel,
              g p.1 p.2 := Finset.sum_nonneg fun p _ => hg0 _ _
          linarith
      _ = 2 * ∑ i ∈ sel, ∑ k ∈ Mk, g i k := by rw [hu, hv]; ring
  have h5 : 0 ≤ ∑ i ∈ sel, ∑ k ∈ Mk, g i k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hg0 i k
  linarith

/-- The aggregate triple term is nonnegative. -/
private theorem tripleTerm_nonneg (S : Matrix ι ι ℂ) (X : ι → F) (i j k : ι) :
    0 ≤ scatAlpha S j * tripleW (scatW S) i j k * vecYsq S X i k := by
  have h1 := scatAlpha_nonneg' S j
  have h2 : 0 ≤ tripleW (scatW S) i j k := by
    unfold tripleW
    have := wQ_nonneg' S i j
    have := wQ_nonneg' S j k
    positivity
  have h3 := vecYsq_nonneg' S X i k
  positivity

/-- `q₁ q₂/(1 + q₁ + q₂)` is monotone in `q₁, q₂ ≥ 0`. -/
private theorem real_t {q₁ q₂ u v : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (h₁ : q₁ ≤ u)
    (h₂ : q₂ ≤ v) : q₁ * q₂ / (1 + q₁ + q₂) ≤ u * v / (1 + u + v) := by
  have hu : 0 ≤ u := le_trans hq₁ h₁
  have hv : 0 ≤ v := le_trans hq₂ h₂
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul h₁ h₂ hq₂ hu, mul_nonneg (mul_nonneg hu hq₁) (sub_nonneg.2 h₂),
    mul_nonneg (mul_nonneg hv hq₂) (sub_nonneg.2 h₁)]

/-- The triple term of `Z₊` vanishes when the middle index is off the marks. -/
private theorem AggregatePassage_Event.tripleTerm_zero
    (E : AggregatePassage_Event S τ A Mk) (X : ι → F)
    {i j k : ι}
    (h : j ∉ Mk) :
    scatAlpha S j * tripleW (scatW S) i j k * vecYsq S X i k = 0 := by
  rw [scatAlpha_zero (E.off j h), zero_mul, zero_mul]

/-- Third conjunct of §41.2.5: `V₊` dominates `Z₊` over the triples with two selected outer
endpoints with the factor `7/256`. -/
private theorem AggregatePassage_Event.conj3
    (E : AggregatePassage_Event S τ A Mk) (X : ι → F)
    {sel : Finset ι} (hsel : sel ⊆ Mk) :
    (7 / 256 : ℝ) *
        varZplus (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X ≤
      scoreVplus (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1)
        (fun c => if c.1 ∈ sel then 1 else 0) := by
  set f : ι → ι → ι → ℝ := fun i j k =>
    scatAlpha S j * tripleW (scatW S) i j k * vecYsq S X i k with hf
  have hf0 : ∀ i j k, 0 ≤ f i j k := fun i j k => tripleTerm_nonneg S X i j k
  set w : ι → ℝ := fun i => if i ∈ sel then 1 else 0 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hw]; split_ifs <;> norm_num
  set m : ι → ι → ι → ℝ := fun i j k =>
    w i * w k * (7 / 8 * (copyP τ A i * copyP τ A j * copyP τ A k) * f i j k) with hm
  have hm0 : ∀ i ∈ Mk, ∀ j ∈ Mk, ∀ k ∈ Mk, 0 ≤ m i j k := fun i hi j hj k hk => by
    have := (E.p_pos hi).le
    have := (E.p_pos hj).le
    have := (E.p_pos hk).le
    have := hf0 i j k
    have := hw0 i
    have := hw0 k
    simp only [hm]
    positivity
  -- termwise comparison
  have hterm : ∀ a ∈ activeCopies Mk A, ∀ b ∈ (activeCopies Mk A).erase a,
      ∀ c ∈ ((activeCopies Mk A).erase a).erase b, m a.1 b.1 c.1 ≤
      (if a.1 ∈ sel then (1 : ℝ) else 0) * (if c.1 ∈ sel then (1 : ℝ) else 0) *
        cAp (copyMatrix τ A S) b * (cU (copyMatrix τ A S) a b * cU (copyMatrix τ A S) b c /
          (1 + cU (copyMatrix τ A S) a b + cU (copyMatrix τ A S) b c)) *
        vecYsq (copyMatrix τ A S) (fun c => X c.1) a c := by
    intro a ha b hb₀ c hc₀
    obtain ⟨hcb, hc₁⟩ := Finset.mem_erase.1 hc₀
    obtain ⟨hca, hc⟩ := Finset.mem_erase.1 hc₁
    obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb₀
    obtain ⟨i, k₁, rfl, hi, h₁⟩ := mem_activeCopies.1 ha
    obtain ⟨j, k₃, rfl, hj, h₃⟩ := mem_activeCopies.1 hb
    obtain ⟨k, k₂, rfl, hk, h₂⟩ := mem_activeCopies.1 hc
    by_cases hs : i ∈ sel
    · by_cases hs' : k ∈ sel
      · simp only [hm, hw, hs, hs', ite_true, one_mul]
        obtain ⟨hY, -⟩ := E.pair X hi hk h₁ h₂ hca.symm
        obtain ⟨-, hU1⟩ := E.pair X hi hj h₁ h₃ hba.symm
        obtain ⟨-, hU2⟩ := E.pair X hj hk h₃ h₂ hcb.symm
        obtain ⟨hAp, -, hr7, hr1⟩ := E.single X hj h₃
        rw [hY, hAp]
        have hpi := (E.p_pos hi).le
        have hpj := (E.p_pos hj).le
        have hpk := (E.p_pos hk).le
        have hαj := scatAlpha_nonneg' S j
        have hq1 := wQ_nonneg' S i j
        have hq2 := wQ_nonneg' S j k
        have hF := real_t hq1 hq2 hU1 hU2
        have hY2 := vecYsq_nonneg' S X i k
        have htw : 0 ≤ tripleW (scatW S) i j k := by
          unfold tripleW
          positivity
        have hpjα : 0 ≤ copyP τ A j * scatAlpha S j := mul_nonneg hpj hαj
        have hcA : 7 / 8 * (copyP τ A j * scatAlpha S j) ≤
            copyP τ A j * scatAlpha S j * copyRho τ A S j := by nlinarith
        have hc0 : 0 ≤ 7 / 8 * (copyP τ A j * scatAlpha S j) := by positivity
        have hYc : 0 ≤ copyP τ A i * copyP τ A k * vecYsq S X i k := by positivity
        have h1 := mul_le_mul hcA hF htw (le_trans hc0 hcA)
        have h2 := mul_le_mul_of_nonneg_right h1 hYc
        simp only [hf, tripleW] at h2 ⊢
        nlinarith [h2]
      · simp [hm, hw, hs, hs']
    · simp [hm, hw, hs]
  have h1 : ∑ a ∈ activeCopies Mk A, ∑ b ∈ (activeCopies Mk A).erase a,
        ∑ c ∈ ((activeCopies Mk A).erase a).erase b, m a.1 b.1 c.1 ≤
      scoreVplus (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1)
        (fun c => if c.1 ∈ sel then 1 else 0) :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc =>
      hterm a ha b hb c hc
  have h2 := triple_count E.four m hm0
  have h3 : (7 / 64 : ℝ) * ∑ i ∈ Mk, w i * ∑ j ∈ Mk, ∑ k ∈ Mk, w k * f i j k ≤
      ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) *
        ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hpi := (E.p_pos hi).le
    have hJ : w i * (7 / 8 * copyP τ A i * (1 / 4)) * ∑ j ∈ Mk, ∑ k ∈ Mk, w k * f i j k ≤
        ∑ j ∈ Mk, (openCount A j : ℝ) * ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hpj := (E.p_pos hj).le
      have hK : w i * (7 / 8 * copyP τ A i * copyP τ A j * (1 / 2)) *
          ∑ k ∈ Mk, w k * f i j k ≤ ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have ho := E.omega k hk
        unfold copyOmega at ho
        have := mul_nonneg (mul_nonneg (hw0 i) (hw0 k))
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) (mul_nonneg hpi hpj))
            (hf0 i j k))
        have := mul_nonneg this (sub_nonneg.2 ho)
        simp only [hm]
        nlinarith [this]
      have hFk : 0 ≤ ∑ k ∈ Mk, w k * f i j k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k) (hf0 i j k)
      have hoj := E.omega j hj
      unfold copyOmega at hoj
      have hn0 : (0 : ℝ) ≤ openCount A j := Nat.cast_nonneg _
      have hnn : 0 ≤ w i * (7 / 8 * copyP τ A i * (1 / 2)) * ∑ k ∈ Mk, w k * f i j k := by
        have := hw0 i
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hK hn0, mul_nonneg (sub_nonneg.2 hoj) hnn]
    have hFj : 0 ≤ ∑ j ∈ Mk, ∑ k ∈ Mk, w k * f i j k :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k) (hf0 i j k)
    have hoi := E.omega i hi
    unfold copyOmega at hoi
    have hn0 : (0 : ℝ) ≤ openCount A i := Nat.cast_nonneg _
    have hnn : 0 ≤ w i * (7 / 8 * (1 / 4)) * ∑ j ∈ Mk, ∑ k ∈ Mk, w k * f i j k := by
      have := hw0 i
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ hn0, mul_nonneg (sub_nonneg.2 hoi) hnn]
  have hZ : varZplus (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X =
      ∑ i ∈ Mk, w i * ∑ j ∈ Mk, ∑ k ∈ Mk, w k * f i j k := by
    have hF : (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) =
        sel ×ˢ ((Finset.univ : Finset ι) ×ˢ sel) := by
      ext ⟨i, j, k⟩
      simp
    have e1 : varZplus (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X =
        ∑ i ∈ sel, ∑ j, ∑ k ∈ sel, f i j k := by
      rw [varZplus, hF, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_product]
    have e3 : ∀ g : ι → ℝ, ∑ i ∈ Mk, w i * g i = ∑ i ∈ sel, g i := fun g => sum_sel hsel g
    rw [e1, e3 (fun i => ∑ j ∈ Mk, ∑ k ∈ Mk, w k * f i j k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : ∀ j, ∑ k ∈ Mk, w k * f i j k = ∑ k ∈ sel, f i j k := fun j => e3 (f i j)
    simp only [e2]
    exact (Finset.sum_subset (Finset.subset_univ Mk) fun j _ hj =>
      Finset.sum_eq_zero fun k _ => E.tripleTerm_zero X hj).symm
  calc (7 / 256 : ℝ) *
        varZplus (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X
      = 1 / 4 * ((7 / 64) * ∑ i ∈ Mk, w i * ∑ j ∈ Mk, ∑ k ∈ Mk, w k * f i j k) := by
        rw [hZ]; ring
    _ ≤ 1 / 4 * ∑ i ∈ Mk, (openCount A i : ℝ) * ∑ j ∈ Mk, (openCount A j : ℝ) *
        ∑ k ∈ Mk, (openCount A k : ℝ) * m i j k := by linarith
    _ ≤ _ := le_trans h2 h1

end EventLemmas

end CopyPhys

/-- §41.2.5 with an absolute constant (chosen before the index type, the copy count and the data
space): on the large-count event, with scores one on the selected marks, `V₀`,
`V₁^∨`, `V₊` dominate the aggregate variations restricted to a selected row, a selected endpoint,
and two selected outer endpoints. -/
theorem aggregate_passage' :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {ncp : ℕ} {F : Type v}
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Matrix ι ι ℂ},
      S ∈ unitaryGroup ι ℂ → Sᵀ = S →
    ∀ {τ T : ℝ}, 0 < τ → τ ≤ Real.exp (-(2 * T)) → Real.log 8 ≤ T → 0 < ncp →
    ∀ (A : Finset (ι × Fin ncp)) (Mk sel : Finset ι), sel ⊆ Mk →
      (∀ i ∉ Mk, ∀ k, (S - 1) i k = 0) → (∀ i, copyP τ A i ≤ 1 / 32) →
      (∀ i ∈ Mk, (ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount A i ∧ 4 ≤ openCount A i) →
      ∀ X : ι → F,
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx ι ncp → F := fun c => X c.1
      let th : CopyIdx ι ncp → ℝ := fun c => if c.1 ∈ sel then 1 else 0
      c₁ * varZ0 sel S X ≤ scoreV0 (activeCopies Mk A) Sh Xh th ∧
      c₁ * varZ1 (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel) S X ≤
        scoreV1or (activeCopies Mk A) Sh Xh th ∧
      c₁ * varZplus (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X ≤
        scoreVplus (activeCopies Mk A) Sh Xh th := by
  refine ⟨1 / 64, by norm_num, ?_⟩
  intro ι _ _ ncp F _ _ S hS hsym τ T hτ0 hτT hT hncp A Mk sel hsel hoff hp hcount X
  dsimp only
  have hT1 : 1 ≤ T := by
    have h1 : (1 : ℝ) ≤ Real.log 8 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    linarith
  have hτ1 : τ < 1 := lt_of_le_of_lt hτT (Real.exp_lt_one_iff.2 (by linarith))
  have hexp : Real.exp (-T) ≤ 1 / 8 := by
    have h1 : Real.exp (-T) ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-Real.log 8) = 1 / 8 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    linarith
  have E : AggregatePassage_Event S τ A Mk :=
    { unitary := hS
      symm := hsym
      tau0 := hτ0
      tau1 := hτ1
      ncp0 := hncp
      small := hp
      off := hoff
      four := fun i hi => (hcount i hi).2
      omega := fun i hi => by
        have h := copyOmega_ge hτ0 hτT hT1 hncp A i (hcount i hi).1
        linarith }
  have h0 := E.conj0 X hsel
  have h1 := E.conj1 X hsel
  have h3 := E.conj3 X hsel
  have z0 : 0 ≤ varZ0 sel S X :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (scatAlpha_nonneg' S i)
  have z1 : 0 ≤ varZ1 (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel) S X :=
    Finset.sum_nonneg fun p _ => mul_nonneg (wH_nonneg' S p.1 p.2) (vecYsq_nonneg' S X p.1 p.2)
  have z3 : 0 ≤ varZplus
      (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X :=
    Finset.sum_nonneg fun t _ => tripleTerm_nonneg S X t.1 t.2.1 t.2.2
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

end Anderson2D.Variation
