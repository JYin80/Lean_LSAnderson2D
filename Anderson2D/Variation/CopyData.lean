module

public import Anderson2D.Variation.VectorData

/-!
# Copy-level data, (41.16) and (41.17)

The apertures, link weights and row energies of the copy matrix, the active copies, the
factors `ρ_i`, the identities relating copy-level and aggregate quantities for open ordinary
copies, and the bound of the copy-level mark sum by the aggregate `𝓡`.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission

section CopyLevel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The copy aperture `ϖ_a = 1 − |Ŝ_aa|²`. -/
def cAp (S : Matrix κ κ ℂ) (a : κ) : ℝ := 1 - ‖S a a‖ ^ 2

/-- `û_ab = Ŵ_ab/(ϖ_a ϖ_b)`, `Ŵ_ab = |Ŝ_ab|²`. -/
def cU (S : Matrix κ κ ℂ) (a b : κ) : ℝ := ‖S a b‖ ^ 2 / (cAp S a * cAp S b)

/-- `ĥ_ab = û_ab/(1 + û_ab)`. -/
def cH (S : Matrix κ κ ℂ) (a b : κ) : ℝ := cU S a b / (1 + cU S a b)

/-- `P̂_ba = Ŵ_ba/ϖ_b`. -/
def cP (S : Matrix κ κ ℂ) (b a : κ) : ℝ := ‖S b a‖ ^ 2 / cAp S b

/-- The full copy row energy `d̂_a = Σ_c |Ŷ_ac|²`. -/
def cRowE (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) : ℝ := ∑ c, vecYsq S X a c

end CopyLevel

section CopyPhys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The active copies: open ordinary copies over the marks `Mk`. -/
def activeCopies (Mk : Finset ι) (A : Finset (ι × Fin ncp)) : Finset (CopyIdx ι ncp) :=
  Finset.univ.filter fun c => c.1 ∈ Mk ∧ ∃ k, c.2 = some k ∧ (c.1, k) ∉ A

/-- `ρ_i = 1 − p_i W_ii/α_i`. -/
def copyRho (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ) (i : ι) : ℝ :=
  1 - copyP τ A i * scatW S i i / scatAlpha S i

omit [Fintype ι] in
/-- The entry of `J` outside the site of the label vanishes. -/
private theorem cIso_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp} {j : ι}
    (h : c.1 ≠ j) : copyIso τ A c j = 0 := by
  simp [copyIso, h]

omit [Fintype ι] in
/-- The entry of `J` on an open ordinary copy at `i` is `√p_i`. -/
private theorem cIso_open {τ : ℝ} {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp}
    (h : (i, k) ∉ A) : copyIso τ A (i, some k) i = Real.sqrt (copyP τ A i) := by
  simp [copyIso, h]

omit [Fintype ι] in
/-- The squares of the entries of `J` in the column of `j` sum to `1`: `τ/t_j + n_j p_j = 1`
(Section 37.2.1). -/
private theorem cIso_col {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (j : ι) :
    ∑ o : Option (Fin ncp), copyIso τ A (j, o) j ^ 2 = 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have ht : 0 < copyT τ A j := by
    unfold copyT
    have := mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) (openCount A j))
    linarith
  have hp : 0 ≤ copyP τ A j := div_nonneg hβ ht.le
  rw [Fintype.sum_option]
  have h1 : ∀ k : Fin ncp, copyIso τ A (j, some k) j ^ 2 =
      if (j, k) ∉ A then copyP τ A j else 0 := by
    intro k
    by_cases hk : (j, k) ∈ A <;> simp [copyIso, hk, Real.sq_sqrt hp]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [copyIso, ite_true, Option.elim_none]
  rw [Real.sq_sqrt (div_nonneg hτ0.le ht.le)]
  have hn : (((Finset.univ.filter fun k : Fin ncp => (j, k) ∉ A).card : ℕ) : ℝ) =
      openCount A j := rfl
  rw [hn]
  unfold copyP
  have hT : copyT τ A j = τ + copyBeta τ ncp * openCount A j := rfl
  field_simp
  rw [hT]
  ring

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}` (Section 37.2.1). -/
private theorem cMat_apply (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ)
    (c c' : CopyIdx ι ncp) :
    copyMatrix τ A S c c' = (1 : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) c c' +
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 c'.1 * (copyIso τ A c' c'.1 : ℂ) := by
  unfold copyMatrix
  rw [Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have h1 : ∀ j, ∑ i, (copyIso τ A c i : ℂ) * (S - 1) i j =
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 j := by
    intro j
    rw [Finset.sum_eq_single c.1]
    · intro i _ hi
      rw [cIso_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [cIso_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Products of two rows of the copy matrix, summed over the copies at the site `j`:
`Σ_o Ŝ_{a(j,o)} conj Ŝ_{c(j,o)} = δ_{ac}δ_{a.1 j} + J_a J_c (S_{a.1 j} conj S_{c.1 j} − δ)`,
`δ = δ_{a.1 c.1}δ_{a.1 j}`. -/
private theorem cMat_coef {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ) (a c : CopyIdx ι ncp) (j : ι) :
    ∑ o : Option (Fin ncp), copyMatrix τ A S a (j, o) * conj (copyMatrix τ A S c (j, o)) =
      (if a = c ∧ a.1 = j then 1 else 0) +
      ((copyIso τ A a a.1 * copyIso τ A c c.1 : ℝ) : ℂ) *
        (S a.1 j * conj (S c.1 j) - if a.1 = c.1 ∧ a.1 = j then 1 else 0) := by
  obtain ⟨i, oa⟩ := a
  obtain ⟨k, oc⟩ := c
  dsimp only
  set Ja := copyIso τ A (i, oa) i with hJa
  set Jc := copyIso τ A (k, oc) k with hJc
  set d1 : Option (Fin ncp) → ℂ :=
    fun o => (1 : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) (i, oa) (j, o) with hd1
  set d2 : Option (Fin ncp) → ℂ :=
    fun o => (1 : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) (k, oc) (j, o) with hd2
  set J : Option (Fin ncp) → ℂ := fun o => ((copyIso τ A (j, o) j : ℝ) : ℂ) with hJ
  have hterm : ∀ o, copyMatrix τ A S (i, oa) (j, o) * conj (copyMatrix τ A S (k, oc) (j, o)) =
      d1 o * conj (d2 o) + (Jc : ℂ) * conj ((S - 1) k j) * (d1 o * J o) +
        (Ja : ℂ) * (S - 1) i j * (J o * conj (d2 o)) +
        (Ja : ℂ) * (Jc : ℂ) * ((S - 1) i j * conj ((S - 1) k j)) * (J o) ^ 2 := by
    intro o
    rw [cMat_apply, cMat_apply]
    simp only [map_add, map_mul, Complex.conj_ofReal, hd1, hd2, hJ, hJa, hJc]
    ring
  have hE1 : ∑ o, d1 o * conj (d2 o) = if (i, oa) = (k, oc) ∧ i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      by_cases hk : (i, oa) = (k, oc)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        simp [hd1, hd2, Matrix.one_apply]
      · have h0 : ∀ o, d1 o * conj (d2 o) = 0 := by
          intro o
          simp only [hd1, hd2, Matrix.one_apply]
          split_ifs with h1 h2 <;> simp_all
        simp [h0, hk]
    · have h0 : ∀ o, d1 o = 0 := fun o => by
        simp [hd1, hij]
      simp [h0, hij]
  have hE2 : ∑ o, d1 o * J o = if i = j then (Ja : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij
      simp [hd1, hJ, hJa, Matrix.one_apply]
    · have h0 : ∀ o, d1 o = 0 := fun o => by
        simp [hd1, hij]
      simp [h0, hij]
  have hE3 : ∑ o, J o * conj (d2 o) = if k = j then (Jc : ℂ) else 0 := by
    by_cases hkj : k = j
    · subst hkj
      simp [hd2, hJ, hJc, Matrix.one_apply]
    · have h0 : ∀ o, d2 o = 0 := fun o => by
        simp [hd2, hkj]
      simp [h0, hkj]
  have hE4 : ∑ o, (J o) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (cIso_col hτ0 hτ1 A j)
    simpa [hJ, Complex.ofReal_sum, Complex.ofReal_pow] using h
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hE1, hE2, hE3, hE4]
  simp only [Matrix.sub_apply, Matrix.one_apply, Complex.ofReal_mul]
  by_cases hij : i = j <;> by_cases hkj : k = j
  · subst hij; subst hkj; simp; ring
  · subst hij
    have hki : ¬ k = i := hkj
    simp [hki, Ne.symm hki]; ring
  · subst hkj
    simp [hij]; ring
  · simp [hij, hkj]

/-- `Σ_j 1_{P ∧ q = j} X_j = 1_P X_q`. -/
private theorem sum_ite_smul (P : Prop) [Decidable P] (q : ι) (X : ι → F) :
    ∑ j, (if P ∧ q = j then (1 : ℝ) else 0) • X j = if P then X q else 0 := by
  by_cases hP : P <;> simp [hP]

/-- `Ŷ = J Y Jᵀ` read on entries: `Ŷ_ac = J_a J_c Y_{a.1 c.1}` for every pair of labels and data
constant on copies (Section 37.2.1). -/
private theorem vecY_copy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ) (X : ι → F) (a c : CopyIdx ι ncp) :
    vecY (copyMatrix τ A S) (fun c => X c.1) a c =
      ((copyIso τ A a a.1 * copyIso τ A c c.1) • (vecY S X a.1 c.1).1,
        (copyIso τ A a a.1 * copyIso τ A c c.1) • (vecY S X a.1 c.1).2) := by
  have hsplit : ∀ g : ℂ → ℝ, (∀ z w, g (z + w) = g z + g w) → g 0 = 0 →
      ∑ c', g (copyMatrix τ A S a c' * conj (copyMatrix τ A S c c')) • X c'.1 =
        ∑ j, g (∑ o : Option (Fin ncp),
          copyMatrix τ A S a (j, o) * conj (copyMatrix τ A S c (j, o))) • X j := by
    intro g hadd h0
    have hsum : ∀ (s : Finset (Option (Fin ncp))) (f : Option (Fin ncp) → ℂ),
        g (∑ o ∈ s, f o) = ∑ o ∈ s, g (f o) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [h0]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, ih]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsum, Finset.sum_smul]
  ext
  · simp only [vecY]
    rw [hsplit Complex.re (fun z w => Complex.add_re z w) Complex.zero_re]
    simp only [cMat_coef hτ0 hτ1 A S a c, Complex.add_re, Complex.re_ofReal_mul,
      Complex.sub_re, apply_ite Complex.re, Complex.one_re, Complex.zero_re]
    rw [← sum_ite_smul (a = c) a.1 X, ← sum_ite_smul (a.1 = c.1) a.1 X,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul, ← sub_smul, smul_smul]
    congr 1
    ring
  · simp only [vecY]
    rw [hsplit Complex.im (fun z w => Complex.add_im z w) Complex.zero_im]
    simp only [cMat_coef hτ0 hτ1 A S a c, Complex.add_im, Complex.im_ofReal_mul,
      Complex.sub_im, apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self, zero_add,
      sub_zero, Finset.smul_sum, smul_smul]

/-- `|Ŷ_ac|² = J_a² J_c² |Y_{a.1 c.1}|²`. -/
private theorem vecYsq_copy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ) (X : ι → F) (a c : CopyIdx ι ncp) :
    vecYsq (copyMatrix τ A S) (fun c => X c.1) a c =
      copyIso τ A a a.1 ^ 2 * copyIso τ A c c.1 ^ 2 * vecYsq S X a.1 c.1 := by
  rw [vecYsq, vecY_copy hτ0 hτ1, vecYsq]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit [Fintype ι] in
/-- `p_i > 0` for `0 < τ < 1` and `n_cp ≥ 1`. -/
private theorem copyP_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 < copyP τ A i := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn
  unfold copyP
  refine div_pos hβ ?_
  unfold copyT
  have := mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) (openCount A i))
  linarith

/-- `d̂_a = p_i d_i` for an open ordinary copy `a` at `i` and unitary `S` (41.16). -/
private theorem cRowE_copy {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp}
    (h : (i, k) ∉ A) (X : ι → F) :
    cRowE (copyMatrix τ A S) (fun c => X c.1) (i, some k) = copyP τ A i * rowEn (scatW S) X i := by
  have hp := copyP_pos hτ0 hτ1 hncp A i
  rw [(variations_le hS X).1 i, cRowE, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vecYsq_copy hτ0 hτ1.le]
  have e : ∀ o : Option (Fin ncp), copyIso τ A (i, some k) i ^ 2 * copyIso τ A (j, o) j ^ 2 *
      vecYsq S X i j = (copyIso τ A (i, some k) i ^ 2 * vecYsq S X i j) *
        copyIso τ A (j, o) j ^ 2 := fun o => by ring
  simp only [e]
  rw [← Finset.mul_sum, cIso_col hτ0 hτ1.le A j, mul_one, cIso_open h, Real.sq_sqrt hp.le]

/-- `α_i = −2 Re B_ii` for unitary `S`. -/
private theorem scatAlpha_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i = -2 * ((S - 1) i i).re := by
  have hrow : ∑ j, S i j * conj (S i j) = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hrow' : ∑ j, ‖S i j‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hrow
    rw [Complex.re_sum, Complex.one_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 + (if i = j then 1 - 2 * (S i i).re else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, ite_true, Complex.sq_norm,
        Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    · simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hij]
  unfold scatAlpha scatW
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, hrow',
    Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
  ring

/-- `W_ii ≤ α_i`. -/
private theorem scatW_le_alpha (S : Matrix ι ι ℂ) (i j : ι) : scatW S i j ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun j => scatW S i j) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- `ϖ_a = p_i α_i ρ_i` for an open ordinary copy `a` at `i` and unitary `S` (41.16). -/
private theorem cAp_copy {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp}
    (h : (i, k) ∉ A) :
    cAp (copyMatrix τ A S) (i, some k) = copyP τ A i * scatAlpha S i * copyRho τ A S i := by
  rw [cAp, copyMatrix_self hτ0 hτ1 hncp h S]
  have hα := scatAlpha_eq hS i
  have hW : scatW S i i = ‖(S - 1) i i‖ ^ 2 := rfl
  have hnorm : ‖1 + (copyP τ A i : ℂ) * (S - 1) i i‖ ^ 2 =
      1 + 2 * copyP τ A i * ((S - 1) i i).re + copyP τ A i ^ 2 * scatW S i i := by
    rw [hW, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  rw [hnorm]
  unfold copyRho
  by_cases h0 : scatAlpha S i = 0
  · have hW0 : scatW S i i = 0 :=
      le_antisymm (h0 ▸ scatW_le_alpha S i i) (sq_nonneg _)
    have hre : ((S - 1) i i).re = 0 := by linarith
    rw [h0, hW0, hre]
    ring
  · have e : copyP τ A i * scatAlpha S i * (copyP τ A i * scatW S i i) / scatAlpha S i =
        copyP τ A i * (copyP τ A i * scatW S i i) := by field_simp
    rw [mul_sub, mul_one, ← mul_div_assoc, e]
    linear_combination (-copyP τ A i) * hα

/-- `Ŵ_ac = p_i p_k W_ik` for distinct open ordinary copies (41.16). -/
private theorem cMat_sq_copy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} (S : Matrix ι ι ℂ) {i k : ι} {k₁ k₂ : Fin ncp}
    (h₁ : (i, k₁) ∉ A) (h₂ : (k, k₂) ∉ A)
    (hac : ((i, some k₁) : CopyIdx ι ncp) ≠ (k, some k₂)) :
    ‖copyMatrix τ A S (i, some k₁) (k, some k₂)‖ ^ 2 = copyP τ A i * copyP τ A k * scatW S i k := by
  rw [cMat_apply, Matrix.one_apply_ne hac, zero_add]
  dsimp only
  rw [cIso_open h₁, cIso_open h₂, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    Real.sq_sqrt (copyP_pos hτ0 hτ1 hncp A i).le, Real.sq_sqrt (copyP_pos hτ0 hτ1 hncp A k).le]
  unfold scatW
  ring

/-- `û_ac = u_ik/(ρ_i ρ_k)` for distinct open ordinary copies and unitary `S` (41.16). -/
private theorem cU_copy {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {i k : ι} {k₁ k₂ : Fin ncp}
    (h₁ : (i, k₁) ∉ A) (h₂ : (k, k₂) ∉ A)
    (hac : ((i, some k₁) : CopyIdx ι ncp) ≠ (k, some k₂)) :
    cU (copyMatrix τ A S) (i, some k₁) (k, some k₂) =
      wQ (scatW S) i k / (copyRho τ A S i * copyRho τ A S k) := by
  rw [cU, cMat_sq_copy hτ0 hτ1 hncp S h₁ h₂ hac, cAp_copy hS hτ0 hτ1.le hncp h₁,
    cAp_copy hS hτ0 hτ1.le hncp h₂]
  have hp : copyP τ A i * copyP τ A k ≠ 0 :=
    mul_ne_zero (copyP_pos hτ0 hτ1 hncp A i).ne' (copyP_pos hτ0 hτ1 hncp A k).ne'
  have e : copyP τ A i * scatAlpha S i * copyRho τ A S i *
      (copyP τ A k * scatAlpha S k * copyRho τ A S k) = (copyP τ A i * copyP τ A k) *
        (scatAlpha S i * scatAlpha S k * (copyRho τ A S i * copyRho τ A S k)) := by ring
  rw [e, mul_div_mul_left _ _ hp, ← div_div]
  rfl

/-- `ρ_i ∈ [7/8, 1]` when `p_i ≤ 1/32`. -/
private theorem copyRho_mem {τ : ℝ} {A : Finset (ι × Fin ncp)} (S : Matrix ι ι ℂ) {i : ι}
    (hp0 : 0 ≤ copyP τ A i) (hp : copyP τ A i ≤ 1 / 32) :
    7 / 8 ≤ copyRho τ A S i ∧ copyRho τ A S i ≤ 1 := by
  have hq0 : 0 ≤ scatW S i i / scatAlpha S i :=
    div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hq1 : scatW S i i / scatAlpha S i ≤ 1 :=
    div_le_one_of_le₀ (scatW_le_alpha S i i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold copyRho
  rw [mul_div_assoc]
  constructor <;> nlinarith

/-- (41.16): the copy identities for open ordinary copies `a` over `i`, `c` over `k`,
with `ρ_i ∈ [7/8, 1]` when `p_i ≤ 1/32`. -/
theorem copy_identities {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (X : ι → F) {i k : ι} {k₁ k₂ : Fin ncp} (h₁ : (i, k₁) ∉ A) (h₂ : (k, k₂) ∉ A)
    (hac : ((i, some k₁) : CopyIdx ι ncp) ≠ (k, some k₂)) (hp : copyP τ A i ≤ 1 / 32) :
    let Sh := copyMatrix τ A S
    let Xh : CopyIdx ι ncp → F := fun c => X c.1
    let a : CopyIdx ι ncp := (i, some k₁)
    let c : CopyIdx ι ncp := (k, some k₂)
    vecY Sh Xh a c = (Real.sqrt (copyP τ A i * copyP τ A k) • (vecY S X i k).1,
        Real.sqrt (copyP τ A i * copyP τ A k) • (vecY S X i k).2) ∧
    vecD Sh Xh a = copyP τ A i • vecD S X i ∧
    cRowE Sh Xh a = copyP τ A i * rowEn (scatW S) X i ∧
    cAp Sh a = copyP τ A i * scatAlpha S i * copyRho τ A S i ∧
    ‖Sh a c‖ ^ 2 = copyP τ A i * copyP τ A k * scatW S i k ∧
    cU Sh a c = wQ (scatW S) i k / (copyRho τ A S i * copyRho τ A S k) ∧
    7 / 8 ≤ copyRho τ A S i ∧ copyRho τ A S i ≤ 1 := by
  intro Sh Xh a c
  have hpi := copyP_pos hτ0 hτ1 hncp A i
  have hpk := copyP_pos hτ0 hτ1 hncp A k
  refine ⟨?_, ?_, cRowE_copy hS hτ0 hτ1 hncp h₁ X, cAp_copy hS hτ0 hτ1.le hncp h₁,
    cMat_sq_copy hτ0 hτ1 hncp S h₁ h₂ hac, cU_copy hS hτ0 hτ1 hncp h₁ h₂ hac,
    copyRho_mem S hpi.le hp⟩
  · rw [vecY_copy hτ0 hτ1.le]
    dsimp only [a, c]
    rw [cIso_open h₁, cIso_open h₂, ← Real.sqrt_mul hpi.le]
  · change (vecY (copyMatrix τ A S) (fun c => X c.1) (i, some k₁) (i, some k₁)).1 = _
    rw [vecY_copy hτ0 hτ1.le]
    dsimp only
    rw [cIso_open h₁, Real.mul_self_sqrt hpi.le]
    rfl

omit [Fintype ι] in
/-- `0 ≤ ω_i ≤ 1` for `0 < τ < 1`. -/
private theorem copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn
  have hc : (0 : ℝ) ≤ openCount A i := Nat.cast_nonneg _
  have ht : 0 < copyT τ A i := by
    unfold copyT
    nlinarith
  refine ⟨mul_nonneg hc (copyP_pos hτ0 hτ1 hncp A i).le, ?_⟩
  unfold copyOmega copyP
  rw [← mul_div_assoc, div_le_one ht]
  unfold copyT
  nlinarith

/-- Summing `p_{c.1} g_{c.1}` over the open ordinary copies gives `Σ_i ω_i g_i`. -/
private theorem sum_open_copies (τ : ℝ) (A : Finset (ι × Fin ncp)) (g : ι → ℝ) :
    ∑ c ∈ activeCopies Finset.univ A, copyP τ A c.1 * g c.1 = ∑ i, copyOmega τ A i * g i := by
  rw [activeCopies, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  simp only [Finset.mem_univ, true_and, reduceCtorEq, false_and, exists_false, ite_false,
    zero_add, Option.some.injEq, exists_eq_left']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold copyOmega openCount
  ring

/-- (41.17): `Σ_{a ≠ b, v_ij φ_j ≤ 1/8} ϖ_b û_ab m_j d̂_a ≤ (8/7) 𝓡`, with `p ≤ 1/32`. -/
theorem copy_R_bound {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) (a : ι → ℝ) (ℓ : ℝ) (X : ι → F) :
    let Sh := copyMatrix τ A S
    let Xh : CopyIdx ι ncp → F := fun c => X c.1
    ∑ u ∈ activeCopies Mk A, ∑ b ∈ (activeCopies Mk A).erase u,
        (if markV S u.1 b.1 * markPhi S a ℓ b.1 ≤ 1 / 8 then
          cAp Sh b * cU Sh u b * markM S a ℓ b.1 * cRowE Sh Xh u else 0) ≤
      8 / 7 * markRR S a ℓ (copyOmega τ A) X := by
  dsimp only
  set G : ι → ι → ℝ := fun i j => if markV S i j * markPhi S a ℓ j ≤ 1 / 8 then
    markM S a ℓ j * scatW S i j * (rowEn (scatW S) X i / scatAlpha S i) else 0 with hGdef
  have hα0 : ∀ i, 0 ≤ scatAlpha S i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW0 : ∀ i j, 0 ≤ scatW S i j := fun _ _ => sq_nonneg _
  have hd0 : ∀ i, 0 ≤ rowEn (scatW S) X i := fun i =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hW0 i l) (sq_nonneg _)
  have hm0 : ∀ j, 0 ≤ markM S a ℓ j := fun _ => sq_nonneg _
  have hp0 : ∀ i, 0 ≤ copyP τ A i := fun i => (copyP_pos hτ0 hτ1 hncp A i).le
  have hG0 : ∀ i j, 0 ≤ G i j := by
    intro i j
    simp only [hGdef]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hm0 j) (hW0 i j)) (div_nonneg (hd0 i) (hα0 i))
    · exact le_rfl
  have hB0 : ∀ u b : CopyIdx ι ncp, 0 ≤ 8 / 7 * (copyP τ A u.1 * (copyP τ A b.1 * G u.1 b.1)) :=
    fun u b => mul_nonneg (by norm_num) (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) (hG0 _ _)))
  have hmem : ∀ u ∈ activeCopies Mk A, ∃ i k, u = (i, some k) ∧ (i, k) ∉ A := by
    intro u hu
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨-, k, hk, hA⟩ := hu
    exact ⟨u.1, k, Prod.ext rfl hk, hA⟩
  have hterm : ∀ u ∈ activeCopies Mk A, ∀ b ∈ (activeCopies Mk A).erase u,
      (if markV S u.1 b.1 * markPhi S a ℓ b.1 ≤ 1 / 8 then
        cAp (copyMatrix τ A S) b * cU (copyMatrix τ A S) u b * markM S a ℓ b.1 *
          cRowE (copyMatrix τ A S) (fun c => X c.1) u else 0) ≤
        8 / 7 * (copyP τ A u.1 * (copyP τ A b.1 * G u.1 b.1)) := by
    intro u hu b hb
    obtain ⟨hbu, hbA⟩ := Finset.mem_erase.mp hb
    obtain ⟨j, k₂, rfl, h₂⟩ := hmem b hbA
    obtain ⟨i, k₁, rfl, h₁⟩ := hmem u hu
    dsimp only
    split_ifs with hc
    · simp only [hGdef, hc, ite_true]
      rw [cAp_copy hS hτ0 hτ1.le hncp h₂, cU_copy hS hτ0 hτ1 hncp h₁ h₂ (Ne.symm hbu),
        cRowE_copy hS hτ0 hτ1 hncp h₁ X]
      obtain ⟨hρi, -⟩ := copyRho_mem S (hp0 i) (hp i)
      obtain ⟨hρj, -⟩ := copyRho_mem S (hp0 j) (hp j)
      have hρi0 : 0 < copyRho τ A S i := by linarith
      have hρj0 : copyRho τ A S j ≠ 0 := by linarith
      have hQ : 0 ≤ copyP τ A i * (copyP τ A j * (markM S a ℓ j * scatW S i j *
          (rowEn (scatW S) X i / scatAlpha S i))) :=
        mul_nonneg (hp0 i) (mul_nonneg (hp0 j) (mul_nonneg (mul_nonneg (hm0 j) (hW0 i j))
          (div_nonneg (hd0 i) (hα0 i))))
      by_cases hαj : scatAlpha S j = 0
      · rw [hαj]
        simp only [mul_zero, zero_mul]
        exact mul_nonneg (by norm_num) hQ
      · have e : copyP τ A j * scatAlpha S j * copyRho τ A S j *
            (wQ (scatW S) i j / (copyRho τ A S i * copyRho τ A S j)) * markM S a ℓ j *
              (copyP τ A i * rowEn (scatW S) X i) =
            copyP τ A i * (copyP τ A j * (markM S a ℓ j * scatW S i j *
              (rowEn (scatW S) X i / scatAlpha S i))) * (copyRho τ A S i)⁻¹ *
              ((scatAlpha S j * (scatAlpha S j)⁻¹) * (copyRho τ A S j * (copyRho τ A S j)⁻¹)) := by
          unfold wQ
          change _ * (scatW S i j / (scatAlpha S i * scatAlpha S j) / _) * _ * _ = _
          ring
        rw [e, mul_inv_cancel₀ hαj, mul_inv_cancel₀ hρj0, mul_one, mul_one, mul_comm (8 / 7 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ hQ
        exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
    · simp only [hGdef, hc, ite_false, mul_zero, le_refl]
  have hsub : activeCopies Mk A ⊆ activeCopies Finset.univ A := by
    intro u hu
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  have hω := copyOmega_mem hτ0 hτ1 hncp A
  calc _ ≤ ∑ u ∈ activeCopies Mk A, ∑ b ∈ (activeCopies Mk A).erase u,
        8 / 7 * (copyP τ A u.1 * (copyP τ A b.1 * G u.1 b.1)) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun b hb => hterm u hu b hb
    _ ≤ ∑ u ∈ activeCopies Mk A, ∑ b ∈ activeCopies Finset.univ A,
        8 / 7 * (copyP τ A u.1 * (copyP τ A b.1 * G u.1 b.1)) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans hsub) fun b _ _ => hB0 u b
    _ ≤ ∑ u ∈ activeCopies Finset.univ A, ∑ b ∈ activeCopies Finset.univ A,
        8 / 7 * (copyP τ A u.1 * (copyP τ A b.1 * G u.1 b.1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
          Finset.sum_nonneg fun b _ => hB0 u b
    _ = 8 / 7 * ∑ i, copyOmega τ A i * ∑ j, copyOmega τ A j * G i j := by
        simp only [← Finset.mul_sum]
        congr 1
        have hin : ∀ u : CopyIdx ι ncp, ∑ b ∈ activeCopies Finset.univ A,
            copyP τ A b.1 * G u.1 b.1 = ∑ j, copyOmega τ A j * G u.1 j :=
          fun u => sum_open_copies τ A (fun j => G u.1 j)
        simp only [hin]
        exact sum_open_copies τ A (fun i => ∑ j, copyOmega τ A j * G i j)
    _ ≤ 8 / 7 * ∑ i, ∑ j, copyOmega τ A i * G i j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hω i).1
        nlinarith [(hω j).1, (hω j).2, hG0 i j]
    _ = 8 / 7 * markRR S a ℓ (copyOmega τ A) X := by
        unfold markRR
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hGdef, mul_ite, mul_zero]
        congr 1
        ring

end CopyPhys

end Anderson2D.Variation
