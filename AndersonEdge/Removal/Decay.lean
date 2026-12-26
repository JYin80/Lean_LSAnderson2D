module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.Inputs
public import AndersonEdge.Removal.Recursion
public import AndersonEdge.Removal.PadBound
public import AndersonEdge.Removal.ReverseBound
public import AndersonEdge.Removal.Halving
public import Anderson2D.Profiles.Halving

/-!
# Proposition 29

The iteration of §§56.4, 56.5 and the choice of the constants, for an arbitrary law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### One closure (§54.1 [sub:clock-1]) -/

section Closure

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem dec_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- The site energies are nonnegative. -/
private theorem dec_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
    (le_trans (by positivity) (chordSq_ge_torusDist i j))

/-- The site energies of the identity vanish. -/
private theorem dec_site_one (i : Site N) : siteEnergy (1 : Matrix (Site N) (Site N) ℂ) i = 0 := by
  simp [siteEnergy, scatW]

/-- Each row of a unitary matrix has unit norm. -/
private theorem dec_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem dec_diag_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) : ‖S i i‖ ≤ 1 := by
  have hrow := dec_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

end Closure

section CopyFrac

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- At most `n_cp` copies are open. -/
private theorem dec_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem dec_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem dec_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (dec_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- With an open copy, `0 < p < 1` and `p(1 − p) ≥ βτ`. -/
private theorem dec_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 ∧
      copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast dec_openCount_le A i
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have ht1 : copyT τ A i ≤ 1 := by
    unfold copyT
    nlinarith
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT
    nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  have hp : copyP τ A i = copyBeta τ ncp / copyT τ A i := rfl
  have h1p : 1 - copyP τ A i = (copyT τ A i - copyBeta τ ncp) / copyT τ A i := by
    rw [hp]; field_simp
  refine ⟨div_pos hβ ht0, ?_, ?_⟩
  · rw [hp, div_lt_one ht0]; linarith
  · have h1 : copyBeta τ ncp ≤ copyP τ A i := by
      rw [hp, le_div_iff₀ ht0]; nlinarith
    have h2 : τ ≤ 1 - copyP τ A i := by
      rw [h1p, le_div_iff₀ ht0]; nlinarith
    exact mul_le_mul h1 h2 hτ0.le (div_pos hβ ht0).le

end CopyFrac

section CloseStep

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The Hamiltonian after closures depends on the shifts of the closed copies only. -/
private theorem dec_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {Y Y' : Site N × Fin ncp → ℝ} (h : ∀ c ∈ A, Y c = Y' c) :
    physHam H σ A Y = physHam H σ A Y' := by
  unfold physHam
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h _ hk]
  · rfl

omit [NeZero N] in
/-- `n_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem dec_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount
  congr 1
  ext k
  simp [h]

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem dec_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  unfold copyT
  rw [dec_openCount_of_ne k₀ h]

omit [NeZero N] in
/-- The shift sum at `x ≠ i` is unchanged by the closure of `(i, k₀)`. -/
private theorem dec_shift_of_ne {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)}
    {i x : Site N} (k₀ : Fin ncp) (hx : x ≠ i) (Y : Site N × Fin ncp → ℝ) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * Y (x, k) else 0) =
      ∑ k, if (x, k) ∈ A then σ x * Y (x, k) else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.mem_insert, hx]

/-- A closure at a site of strength `0` leaves the state unchanged. -/
private theorem dec_state_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} (τ : ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσ : σ i = 0)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) Y E = physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) Y = physHam H σ A Y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · exact dec_shift_of_ne k₀ hx Y
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · rw [dec_copyT_of_ne k₀ hx]
  unfold physCopyState
  rw [h1, h2]

omit [NeZero N] in
/-- The argument after a closure at `i` agrees with the one before it off the entry `(i, i)`. -/
private theorem dec_arg_of_ne {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (Y : Site N × Fin ncp → ℝ)
    (E : ℝ) {x x' : Site N} (h : x ≠ i ∨ x' ≠ i) :
    scatArg (physHam H σ (insert (i, k₀) A) Y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 x x' =
      scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0 x x' := by
  by_cases hxx : x = x'
  · subst hxx
    have hx : x ≠ i := by tauto
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      dec_shift_of_ne k₀ hx Y, dec_copyT_of_ne k₀ hx]
  · simp [scatArg, physHam, hxx]

omit [NeZero N] in
/-- The argument as a real symmetric part plus an imaginary diagonal. -/
private theorem dec_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

/-- The quadratic form of a real symmetric matrix is real. -/
private theorem dec_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
    (v : ι → ℂ) : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : ∑ i, ∑ j, R i j * (star (v i) * v j).im =
      -∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hR i) j
    rw [Matrix.transpose_apply] at this
    rw [h2, ← this]
    ring
  rw [h1]
  linarith

/-- The imaginary part of the quadratic form of a diagonal matrix. -/
private theorem dec_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- A kernel vector of a singular argument vanishes where the strength is positive. -/
private theorem dec_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [dec_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    dec_realForm_im _ hR, dec_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- A singular argument stays singular after a closure at a site of positive strength. -/
private theorem dec_singular_insert {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσi : 0 < σ i)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ)
    (h : ¬ IsUnit (scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ (insert (i, k₀) A) Y)
      (physAbsorb σ τ (insert (i, k₀) A)) E 0).det := by
  have hpt : (physHam H σ A Y)ᵀ = physHam H σ A Y := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (dec_copyT_nonneg hτ0.le hτ1 A x)
  obtain ⟨v, hv, hMv, hva⟩ := dec_kernel hpt ha E h
  have hti : 0 < copyT τ A i := by
    have := mul_nonneg (dec_beta_nonneg (ncp := ncp) hτ1)
      (Nat.cast_nonneg (α := ℝ) (openCount A i))
    unfold copyT; linarith
  have hvi : v i = 0 := hva i (mul_pos hσi hti)
  rw [isUnit_iff_ne_zero, not_not]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  funext x
  have := congrFun hMv x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hx' : x' = i
  · subst hx'; rw [hvi, mul_zero, mul_zero]
  · rw [dec_arg_of_ne k₀ Y E (Or.inr hx')]

/-- The identity has zero transmission energy. -/
private theorem dec_trans_one :
    transEnergy (1 : Matrix (Site N) (Site N) ℂ) = 0 := by
  rw [transEnergy_eq_sum_siteEnergy]
  simp only [dec_site_one, Finset.sum_const_zero]

end CloseStep

section CopyLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem dec_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp}
    {i : ι} (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`. -/
private theorem dec_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp))
    (S : Matrix ι ι ℂ) (c c' : CopyIdx ι ncp) :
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
      rw [dec_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [dec_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The data energy depends only on the off-diagonal moduli. -/
private theorem dec_dataEnergy_congr {X Y : Matrix ι ι ℂ}
    (h : ∀ c c', c ≠ c' → ‖X c c'‖ = ‖Y c c'‖) (x : ι → ℝ) :
    dataEnergy X x = dataEnergy Y x := by
  unfold dataEnergy
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc : c = c'
  · subst hc; simp
  · rw [h c c' hc]

end CopyLevel

section CloseEnergy

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The energy of the updated aggregate is the copy energy of the Redheffer step at a unit
phase. -/
private theorem dec_trans_close {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (S : Matrix (Site N) (Site N) ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    transEnergy (1 + closeAggregate S (copyP τ A i) i
        (closeGamma (copyMatrix τ A S (i, some k₀) (i, some k₀)) z)) =
      copyEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) := by
  rw [transEnergy_eq_sum_dataEnergy, copyEnergy]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← dataEnergy_copyMatrix hτ0 hτ1.le hncp (insert (i, k₀) A)]
  refine dec_dataEnergy_congr (fun c c' hcc => ?_) _
  have hpt : portTrans z = 0 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    simp [portTrans, this]
  have hiso : copyIso τ (insert (i, k₀) A) (i, some k₀) i = 0 := by simp [copyIso]
  by_cases hc : c = (i, some k₀)
  · subst hc
    have hc' : c' ≠ (i, some k₀) := fun h => hcc h.symm
    rw [dec_copyMatrix_apply, Matrix.one_apply_ne hcc]
    simp only [hiso]
    simp [redheffer, hc', hpt]
  · by_cases hc' : c' = (i, some k₀)
    · subst hc'
      rw [dec_copyMatrix_apply, Matrix.one_apply_ne hcc]
      simp only [hiso]
      simp [redheffer, hc, hpt]
    · rw [copyMatrix_close hτ0 hτ1 hncp ha S z hc hc']

/-- `2p(1 − p)(1 − Re s) ≤ 1 − |1 + p(s − 1)|²` for `|s| ≤ 1`. -/
private theorem dec_b_sq {s : ℂ} (hs : ‖s‖ ≤ 1) (p : ℝ) :
    2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖1 + (p : ℂ) * (s - 1)‖ ^ 2 := by
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.sub_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero,
    Complex.add_im, Complex.mul_im, add_zero, zero_add]
  nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hsn)]

/-- The closure denominator `1 − z b` does not vanish at a unit phase `z = (y + iβ)/(y − iβ)`,
`β > 0`, for `b = 1 + p(s − 1)`, `|s| ≤ 1`, `0 < p < 1`. -/
private theorem dec_hd {s : ℂ} (hs : ‖s‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    1 - closePhase β y * (1 + (p : ℂ) * (s - 1)) ≠ 0 := by
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have him : s.im = 0 := by nlinarith
    have hs1 : s = 1 := Complex.ext (by simp [heq]) (by simp [him])
    rw [hs1, sub_self, mul_zero, add_zero, mul_one]
    intro h
    have hden : (y : ℂ) - β * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    have h1 : closePhase β y = 1 := by linear_combination -h
    unfold closePhase at h1
    rw [div_eq_one_iff_eq hden] at h1
    have := congrArg Complex.im h1
    simp at this
    linarith
  · have hb := dec_b_sq hs p
    have hpos : 0 < 2 * p * (1 - p) * (1 - s.re) := by
      have : 0 < 1 - p := by linarith
      have : 0 < 1 - s.re := by linarith
      positivity
    have hb1 : ‖1 + (p : ℂ) * (s - 1)‖ < 1 := by
      have := norm_nonneg (1 + (p : ℂ) * (s - 1))
      nlinarith
    intro h
    have h1 : closePhase β y * (1 + (p : ℂ) * (s - 1)) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_closePhase hβ, one_mul, norm_one] at h2
    linarith

/-- One closure of §54.1 [sub:clock-1]: the mean energy after closing the open copy `(i, k₀)` with a
fresh shift exceeds the energy before it by at most `4|μ_i| p_i d_i`. -/
private theorem dec_close_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ z, transEnergy (physCopyState H σ τ (insert (i, k₀) A) (Function.update Y (i, k₀) z) E)
        ∂ν - transEnergy (physCopyState H σ τ A Y E) ≤
      4 * ‖closeMean ν (copyBeta τ ncp) (1 + (copyP τ A i : ℂ) *
          (physCopyState H σ τ A Y E - 1) i i)‖ * copyP τ A i *
        siteEnergy (physCopyState H σ τ A Y E) i := by
  set S := physCopyState H σ τ A Y E with hSdef
  have hYz : ∀ z, physHam H σ A (Function.update Y (i, k₀) z) = physHam H σ A Y := fun z =>
    dec_physHam_congr H σ fun c hc => by
      rw [Function.update_of_ne (fun h : c = (i, k₀) => ha (h ▸ hc))]
  have hSz : ∀ z, physCopyState H σ τ A (Function.update Y (i, k₀) z) E = S := fun z => by
    simp only [physCopyState, hYz z, hSdef]
  have hn : 0 < openCount A i := by
    unfold openCount
    exact Finset.card_pos.2 ⟨k₀, by simp [ha]⟩
  obtain ⟨hp0, hp1, -⟩ := dec_copyP_bounds hncp hτ0 hτ1 A i hn
  have hRHS : 0 ≤ 4 * ‖closeMean ν (copyBeta τ ncp) (1 + (copyP τ A i : ℂ) * (S - 1) i i)‖ *
      copyP τ A i * siteEnergy S i :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hp0.le)
      (dec_site_nonneg S i)
  have hpt : (physHam H σ A Y)ᵀ = physHam H σ A Y := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have habs : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (dec_copyT_nonneg hτ0.le hτ1.le A x)
  rcases (hσ i).eq_or_lt with h0 | hpos
  · have hc : ∀ z, physCopyState H σ τ (insert (i, k₀) A) (Function.update Y (i, k₀) z) E = S :=
      fun z => by rw [dec_state_zero τ k₀ h0.symm, hSz]
    simp only [hc, integral_const, probReal_univ, one_smul, sub_self]
    exact hRHS
  by_cases hinv : IsUnit (scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0).det
  · have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
    have hS : S ∈ unitaryGroup (Site N) ℂ := scatMatrix_mem_unitaryGroup hpt habs E hinv
    have hsym : Sᵀ = S := scatMatrix_transpose hpt _ _ _
    have hb : copyMatrix τ A S (i, some k₀) (i, some k₀) = 1 + (copyP τ A i : ℂ) * (S - 1) i i :=
      copyMatrix_self hτ0 hτ1.le hncp ha S
    have hd : ∀ z : ℝ, 1 - closePhase (copyBeta τ ncp) z *
        (1 + (copyP τ A i : ℂ) * (S - 1) i i) ≠ 0 := by
      intro z
      have : (S - 1) i i = S i i - 1 := by simp [Matrix.sub_apply]
      rw [this]
      exact dec_hd (dec_diag_le hS i) hp0 hp1 hβ z
    have heq : ∀ z, transEnergy (physCopyState H σ τ (insert (i, k₀) A)
        (Function.update Y (i, k₀) z) E) = copyEnergy (redheffer (copyMatrix τ A S) (i, some k₀)
          (closePhase (copyBeta τ ncp) z)) := by
      intro z
      have hinv' : IsUnit (scatArg (physHam H σ A (Function.update Y (i, k₀) z))
          (physAbsorb σ τ A) E 0).det := by rw [hYz z]; exact hinv
      have hd' : 1 - closePhase (copyBeta τ ncp) (Function.update Y (i, k₀) z (i, k₀)) *
          (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A (Function.update Y (i, k₀) z) E - 1)
            i i) ≠ 0 := by
        rw [Function.update_self, hSz z]; exact hd z
      obtain ⟨-, hst⟩ := physCopyState_insert hτ0 hτ1 hncp hpos ha
        (Function.update Y (i, k₀) z) E hinv' hd'
      rw [hst, hSz z, Function.update_self, ← hb]
      exact dec_trans_close hτ0 hτ1 hncp ha S (norm_closePhase hβ z)
    simp only [heq]
    have := copy_closure_drift hτ0 hτ1 hncp ha hS hsym ν
    rw [hb] at this
    exact this
  · have hS1 : S = 1 := dec_scat_singular _ _ _ hinv
    have hafter : ∀ z, physCopyState H σ τ (insert (i, k₀) A)
        (Function.update Y (i, k₀) z) E = 1 := by
      intro z
      have h' : ¬ IsUnit (scatArg (physHam H σ A (Function.update Y (i, k₀) z))
          (physAbsorb σ τ A) E 0).det := by rw [hYz z]; exact hinv
      exact dec_scat_singular _ _ _
        (dec_singular_insert hH hσ hτ0 hτ1.le k₀ hpos _ E h')
    have hS1' : transEnergy S = 0 := by rw [hS1, dec_trans_one]
    simp only [hafter, dec_trans_one, integral_const, smul_zero, hS1', sub_zero]
    exact hRHS

end CloseEnergy

/-! ### The growth of the energy (§54.1 [sub:clock-1]) -/

section Growth

variable (e : Removal)

/-- The open copy labels counted by site: `Σ_{a ∉ A} f(i(a)) = Σ_i n_i f(i)`. -/
private theorem dec_fiber_sum (A : Finset (Fin e.m)) (f : Site e.N → ℝ) :
    ∑ a ∈ Aᶜ, f (e.lab.symm a).1 = ∑ i, (openCount (e.closed A) i : ℝ) * f i := by
  have hmem : ∀ c : e.Lab, c ∈ e.closed A ↔ e.lab c ∈ A := fun c => by
    simp [Removal.closed, Finset.mem_map_equiv]
  have hc : Aᶜ = Finset.univ.filter fun a => a ∉ A := by ext; simp
  rw [hc, Finset.sum_filter, ← e.lab.sum_comp]
  simp only [Equiv.symm_apply_apply, ← hmem]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun a _ => show f (i, a).1 = f i from rfl),
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The generator of the energy at a sample with nonnegative strengths: summed over the open
copies, the mean energy change of one closure is at most `4 Σ_i |μ_i| d_i`. -/
private theorem dec_gen_pt [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [IsProbabilityMeasure e.shift] {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    ∑ a ∈ Aᶜ, (∫ z, transEnergy (e.state w (insert a A) (Function.update y a z)) ∂e.shift -
        transEnergy (e.state w A y)) ≤
      4 * ∑ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i := by
  set f : Site e.N → ℝ := fun i => 4 * ‖e.copyMean w A y i‖ * copyP e.τ (e.closed A) i *
    siteEnergy (e.state w A y) i with hf
  have hstep : ∀ a ∈ Aᶜ, (∫ z, transEnergy (e.state w (insert a A) (Function.update y a z))
      ∂e.shift - transEnergy (e.state w A y)) ≤ f (e.lab.symm a).1 := by
    intro a ha
    rw [Finset.mem_compl] at ha
    rcases hc : e.lab.symm a with ⟨i, k₀⟩
    have hca : (i, k₀) ∉ e.closed A := by
      simp only [Removal.closed, Finset.mem_map_equiv, Equiv.symm_symm]
      rw [← hc, Equiv.apply_symm_apply]; exact ha
    have hins : e.closed (insert a A) = insert (i, k₀) (e.closed A) := by
      simp only [Removal.closed, Finset.map_insert, Equiv.coe_toEmbedding, hc]
    have hupd : ∀ z, (Function.update y a z) ∘ e.lab =
        Function.update (y ∘ e.lab) (i, k₀) z := fun z => by
      rw [Function.update_comp_equiv, hc]
    have hn : 0 < openCount (e.closed A) i := by
      unfold openCount
      exact Finset.card_pos.2 ⟨k₀, by simp [hca]⟩
    have key := dec_close_le (Removal.IsRegular.symm (e := e) w) hw hτ0 hτ1 hncp hca
      (y ∘ e.lab) e.E e.shift
    have hst : ∀ z, e.state w (insert a A) (Function.update y a z) =
        physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
          (Function.update (y ∘ e.lab) (i, k₀) z) e.E := fun z => by
      rw [Removal.state, hins, hupd]
    simp only [hst]
    have hmean : e.copyMean w A y i = closeMean e.shift (copyBeta e.τ e.ncp)
        (1 + (copyP e.τ (e.closed A) i : ℂ) * (e.state w A y - 1) i i) := by
      simp only [Removal.copyMean, hn, ↓reduceIte]
    simp only [hf, hmean]
    exact key
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [dec_fiber_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [hf]
  have hd := dec_site_nonneg (e.state w A y) i
  have hω : (openCount (e.closed A) i : ℝ) * copyP e.τ (e.closed A) i ≤ 1 := by
    have hβ : 0 ≤ copyBeta e.τ e.ncp := dec_beta_nonneg hτ1.le
    have hn := Nat.cast_nonneg (α := ℝ) (openCount (e.closed A) i)
    have ht : 0 < copyT e.τ (e.closed A) i := by
      have := mul_nonneg hβ hn
      unfold copyT; linarith
    unfold copyP
    rw [mul_div_assoc', div_le_one ht]
    unfold copyT
    linarith
  have h0 : 0 ≤ 4 * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hd
  calc (openCount (e.closed A) i : ℝ) * (4 * ‖e.copyMean w A y i‖ *
        copyP e.τ (e.closed A) i * siteEnergy (e.state w A y) i)
      = ((openCount (e.closed A) i : ℝ) * copyP e.τ (e.closed A) i) *
          (4 * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) := by ring
    _ ≤ 1 * (4 * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) :=
        mul_le_mul_of_nonneg_right hω h0
    _ = 4 * (‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) := by ring

/-- The clock weights are nonnegative at times `s ≥ 0`. -/
private theorem dec_weight_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
    linarith
  positivity

/-- `∫ f ≤ ∫ g` for `f ≤ g` with `g ≥ 0` integrable. -/
private theorem dec_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) (h : ∀ x, f x ≤ g x) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg h
  · rw [integral_undef hf]
    exact integral_nonneg hg0

/-- A combination of the clock weights is differentiable in time. -/
private theorem dec_weight_deriv (m : ℕ) (c : Finset (Fin m) → ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∑ A, clockWeight m t A * c A)
      (∑ A, deriv (fun t => clockWeight m t A) s * c A) s := by
  refine HasDerivAt.fun_sum fun A _ => HasDerivAt.mul_const ?_ (c A)
  refine DifferentiableAt.hasDerivAt ?_
  unfold clockWeight
  fun_prop

/-- The derivative of the clock mixture as a combination of the derivatives of the weights. -/
private theorem dec_mix_unique {m : ℕ} (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Gb : ℝ} (hGm : ∀ A, Measurable (G A))
    (hGb : ∀ A y, |G A y| ≤ Gb) (s : ℝ) :
    ∑ A, deriv (fun t => clockWeight m t A) s * ∫ y, G A y ∂(stateLaw ν A) =
      clockMix ν (fun A y => clockGen ν (fun A y _ => G A y) A y 0) s := by
  have h1 := dec_weight_deriv m (fun A => ∫ y, G A y ∂(stateLaw ν A)) s
  have h2 := hasDerivAt_clockMix ν hGm hGb s
  have h3 : clockMix ν G = fun t => ∑ A, clockWeight m t A * ∫ y, G A y ∂(stateLaw ν A) := by
    funext t
    unfold clockMix
    rfl
  rw [h3] at h2
  exact h1.unique h2

/-- The integrand of the angular input (54.2) [eq:C1] is nonnegative and at least
`Σ_i |μ_i| d_i`. -/
private theorem dec_F_facts (κc q : ℝ) (w : e.Ω) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ∧
      ∑ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
        ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
          siteEnergy (e.state w A y) i :=
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (norm_nonneg _)
      (by split_ifs <;> norm_num)) (dec_site_nonneg _ i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by split_ifs <;> norm_num)) (dec_site_nonneg _ i)⟩

/-- The transmission energy is nonnegative. -/
private theorem dec_trans_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    0 ≤ transEnergy S := by
  rw [transEnergy_eq_sum_siteEnergy]
  exact Finset.sum_nonneg fun i _ => dec_site_nonneg _ i

/-- The transmission energy of a state is bounded at a sample with nonnegative strengths. -/
private theorem dec_trans_le [e.IsRegular] (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |transEnergy (e.state w A y)| ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  rw [abs_of_nonneg (dec_trans_nonneg _)]
  exact transEnergy_le (e.state_unitary hτ0.le hτ1.le hw A y).1

/-- The transmission energy of a state is measurable in the shifts. -/
private theorem dec_trans_meas [e.IsRegular] (w : e.Ω) (A : Finset (Fin e.m)) :
    Measurable fun y : Fin e.m → ℝ => transEnergy (e.state w A y) := by
  have h : Measurable fun y : Fin e.m → ℝ => (w, y) := measurable_const.prodMk measurable_id
  have h2 := (initialSelected_trans_meas e A).comp h
  exact h2

/-- The time derivative of the mean energy at one sample with nonnegative strengths. -/
private theorem dec_mix_deriv [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [hν : IsProbabilityMeasure e.shift] {s : ℝ} (hs : 0 ≤ s) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) {F : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hF0 : ∀ A y, 0 ≤ F A y)
    (hRF : ∀ A y, ∑ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤ F A y)
    (hFi : ∀ A, Integrable (F A) (stateLaw (fun _ : Fin e.m => e.shift) A)) :
    ∑ A, deriv (fun t => clockWeight e.m t A) s *
        ∫ y, transEnergy (e.state w A y) ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ≤
      4 * clockMix (fun _ => e.shift) F s := by
  have hνa : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => hν
  have hDwm := dec_trans_meas e w
  have hDb := dec_trans_le e hτ0 hτ1 hw
  rw [dec_mix_unique (fun _ : Fin e.m => e.shift) hDwm hDb s]
  unfold clockMix
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [mul_left_comm, ← integral_const_mul (4 : ℝ)]
  refine mul_le_mul_of_nonneg_left (dec_integral_le ((hFi A).const_mul 4)
    (fun y => mul_nonneg (by norm_num) (hF0 A y)) fun y => ?_) (dec_weight_nonneg e.m hs A)
  refine le_trans (le_of_eq_of_le ?_ (dec_gen_pt e hncp hτ0 hτ1 hw A y))
    (mul_le_mul_of_nonneg_left (hRF A y) (by norm_num))
  unfold Anderson2D.Clock.clockGen
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : Integrable (fun z => transEnergy (e.state w (insert a A) (Function.update y a z)))
      e.shift :=
    Integrable.of_bound ((hDwm (insert a A)).comp (measurable_update y)).aestronglyMeasurable _
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hDb (insert a A) (Function.update y a z))
  rw [integral_sub hz (integrable_const _), integral_const, probReal_univ, one_smul]

/-- The mean energy is differentiable in time, and its derivative is at most `4 E Σ_i |μ_i| d_i`. -/
private theorem dec_mean_deriv [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [IsProbabilityMeasure e.shift] (κc q : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ d : ℝ, HasDerivAt (fun t => e.mean (fun w A y => transEnergy (e.state w A y)) t) d s ∧
      d ≤ 4 * e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i) s := by
  have hDm := initialSelected_trans_meas e
  have hFm := fun A => spatialInputs_F_meas e A κc q
  have hDb := e.str_nonneg.mono fun w hw => dec_trans_le e hτ0 hτ1 hw
  have hFb := e.str_nonneg.mono fun w hw A y => spatialInputs_F_le e hncp hτ0 hτ1 hw A y κc q
  have hci := fun A => (spatialInputs_wint e hDm hDb A).1
  have hFi := fun A => spatialInputs_wint e hFm hFb A
  have hFi2 := fun A => (hFi A).2
  rw [← ae_all_iff] at hFi2
  refine ⟨∑ A, deriv (fun t => clockWeight e.m t A) s * ∫ w, ∫ y, transEnergy (e.state w A y)
    ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law, ?_, ?_⟩
  · rw [funext (spatialInputs_mean_sum e hDm hDb).1]
    exact dec_weight_deriv e.m (fun A => ∫ w, ∫ y, transEnergy (e.state w A y)
      ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law) s
  · have h1 : ∑ A, deriv (fun t => clockWeight e.m t A) s * ∫ w, ∫ y, transEnergy (e.state w A y)
          ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law =
        ∫ w, ∑ A, deriv (fun t => clockWeight e.m t A) s * ∫ y, transEnergy (e.state w A y)
          ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := by
      rw [integral_finsetSum _ fun A _ => (hci A).const_mul _]
      exact Finset.sum_congr rfl fun A _ => (integral_const_mul _ _).symm
    rw [h1]
    unfold Removal.mean
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun A _ => (hci A).const_mul _)
      (Integrable.const_mul (by
        unfold clockMix
        exact integrable_finsetSum _ fun A _ => (hFi A).1.const_mul _) 4) ?_
    filter_upwards [e.str_nonneg, hFi2] with w hw hwF
    exact dec_mix_deriv e hncp hτ0 hτ1 hs hw (fun A y => (dec_F_facts e κc q w A y).1)
      (fun A y => (dec_F_facts e κc q w A y).2) hwF

/-- The growth of the energy (§54.1 [sub:clock-1]) between two times, from the angular input with
an additive error `b`: `f̄(t) ≤ e^{4κ(t−s)} (f̄(s) + 4(t−s) b/V)`. -/
private theorem dec_growth [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [IsProbabilityMeasure e.shift] {κc q κ b T : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hang : ∀ s ∈ Set.Icc 0 T, e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i) s ≤
      κ * e.mean (fun w A y => transEnergy (e.state w A y)) s + b)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    e.energy t ≤ Real.exp (4 * κ * (t - s)) *
      (e.energy s + 4 * (t - s) * (((e.N : ℝ) ^ 2)⁻¹ * b)) := by
  set V : ℝ := ((e.N : ℝ) ^ 2)⁻¹ with hV
  have hV0 : 0 ≤ V := by positivity
  choose! d hd hdle using fun (v : ℝ) (hv : 0 ≤ v) => dec_mean_deriv e hncp hτ0 hτ1 κc q hv
  have hE : ∀ v, 0 ≤ v → HasDerivAt e.energy (V * d v) v := fun v hv => (hd v hv).const_mul V
  set g : ℝ → ℝ := fun v => Real.exp (-(4 * κ * (v - s))) * e.energy v - 4 * (v - s) * (V * b)
    with hg
  have hgd : ∀ v, 0 ≤ v → HasDerivAt g (Real.exp (-(4 * κ * (v - s))) * (-(4 * κ)) * e.energy v +
      Real.exp (-(4 * κ * (v - s))) * (V * d v) - 4 * (V * b)) v := fun v hv => by
    have h1 : HasDerivAt (fun v : ℝ => v - s) 1 v := (hasDerivAt_id v).sub_const s
    have h2 : HasDerivAt (fun v : ℝ => -(4 * κ * (v - s))) (-(4 * κ)) v := by
      have h := (h1.const_mul (4 * κ)).fun_neg
      rwa [mul_one] at h
    have h3 : HasDerivAt (fun v : ℝ => 4 * (v - s) * (V * b)) (4 * (V * b)) v := by
      simpa using (h1.const_mul 4).mul_const (V * b)
    exact (h2.exp.mul (hE v hv)).sub h3
  have hanti : AntitoneOn g (Set.Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun v hv => (hgd v (hs.trans hv.1)).continuousAt.continuousWithinAt)
      (fun v hv => ?_) fun v hv => ?_
    · rw [interior_Icc] at hv
      exact (hgd v (hs.trans hv.1.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hv
      have hv0 : 0 ≤ v := hs.trans hv.1.le
      rw [(hgd v hv0).deriv]
      have h1 : V * d v ≤ 4 * κ * e.energy v + 4 * (V * b) := by
        have h2 := mul_le_mul_of_nonneg_left ((hdle v hv0).trans (mul_le_mul_of_nonneg_left
          (hang v ⟨hv0, hv.2.le.trans htT⟩) (by norm_num : (0 : ℝ) ≤ 4))) hV0
        refine h2.trans (le_of_eq ?_)
        unfold Removal.energy
        ring
      have hx0 : 0 < Real.exp (-(4 * κ * (v - s))) := Real.exp_pos _
      have hx1 : Real.exp (-(4 * κ * (v - s))) ≤ 1 := by
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
        exact mul_nonneg (by linarith) (by linarith [hv.1])
      have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
      have h4 := mul_le_mul_of_nonneg_right hx1 (show 0 ≤ 4 * (V * b) by positivity)
      linarith
  have h := hanti (Set.left_mem_Icc.2 hst) (Set.right_mem_Icc.2 hst) hst
  simp only [hg, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, zero_mul, sub_zero] at h
  have h5 := mul_le_mul_of_nonneg_left (show Real.exp (-(4 * κ * (t - s))) * e.energy t ≤
    e.energy s + 4 * (t - s) * (V * b) by linarith) (Real.exp_pos (4 * κ * (t - s))).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h5

end Growth

/-! ### The mean against the excess (§56.1 [sub:decay-1]) -/

section Mean

/-- The volume of the box is `V = N²`. -/
private theorem dec_volume_box (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [torusBox, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ico_of_le hN,
    sub_zero, sq]

/-- `⟨A_n(s_j)⟩ ≤ H + ⟨(A_n(s_j) − H)_+⟩` for `H ≥ 0`. -/
private theorem dec_mean_le (e : Removal) [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) {Bs : ℝ} (hBs : 0 < Bs)
    (G₀ : ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    e.retainMean hν gr Bs G₀ n j ≤ H + e.retainExcess hν gr Bs G₀ n j H := by
  have := spatialInputs_grid_fin e hν gr
  have := is_tm_box_finite e.N
  have : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have hAm := apertureTail_retainA_measurable e gr Bs G₀ n j
  have hAi : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => e.retainA gr Bs G₀ n p.1 j p.2)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    refine Integrable.of_bound (hAm.comp measurable_swap).aestronglyMeasurable
      (256 * (e.N : ℝ) ^ 2 * clockTime gr j) ?_
    have h := (Measure.quasiMeasurePreserving_fst (μ := e.gridLaw hν gr)
      (ν := volume.restrict (torusBox e.N))).ae (spatialInputs_guard_ae e hν gr)
    filter_upwards [h] with p hp
    obtain ⟨h0, h1, -⟩ := apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hn hp j p.2
    rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hHi : Integrable (fun _ : e.GridΩ ng × (ℝ × ℝ) => H)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := integrable_const H
  have hEi : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) =>
      max 0 (e.retainA gr Bs G₀ n p.1 j p.2 - H))
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    have h := (hAi.sub hHi).pos_part
    refine h.congr (ae_of_all _ fun p => ?_)
    exact max_comm _ _
  have hu : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ (Set.univ : Set (e.GridΩ ng))} := by
    simp
  have h1 := (spatialInputs_cAvg_lin e hν gr (fun _ => Set.univ) hu
    (fun y ω => e.retainA gr Bs G₀ n ω j y)
    (fun y ω => H + max 0 (e.retainA gr Bs G₀ n ω j y - H)) hAi (hHi.add hEi)).2 fun y ω => by
      linarith [le_max_right 0 (e.retainA gr Bs G₀ n ω j y - H)]
  have h2 := (spatialInputs_cAvg_lin e hν gr (fun _ => Set.univ) hu (fun _ _ => H)
    (fun y ω => max 0 (e.retainA gr Bs G₀ n ω j y - H)) hHi hEi).1
  have h3 : e.cAvg hν gr (fun _ => Set.univ) (fun _ _ => H) ≤ H := by
    have hmass : (e.gridLaw hν gr).real Set.univ ≤ 1 := by
      have hνa : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
      unfold Removal.gridLaw
      rw [← Set.univ_prod_univ, measureReal_prod_prod,
        probReal_univ (μ := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift), mul_one]
      exact e.law_real_le_one
    have hN : (e.N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne e.N
    unfold Removal.cAvg
    simp only [Set.indicator_univ, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      dec_volume_box]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hN), one_mul]
    exact mul_le_of_le_one_left hH hmass
  unfold Removal.retainMean Removal.retainExcess
  linarith

/-- The excess at the first index, from a bound at every index and node. -/
private theorem dec_excess_start (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ}
    (gr : GridNodes ng) {h₀ T Bs G₀ H b : ℝ} (hgr : StageGrid gr h₀ T) {a : ℕ} (hb : 0 ≤ b)
    (h : ∀ k : ℕ, a ≤ k → k ≤ topIndex T → ∀ j ≤ ng, e.retainExcess hν gr Bs G₀ k j H ≤ b) :
    stageExcess (stageObs e gr Bs G₀) (topIndex T) T a H ≤ b := by
  refine stageExcess_le hb fun k hak hk => ?_
  have hnode : ∃ j ≤ ng, clockTime gr j = min T (16 * ((k - a : ℕ) : ℝ)) := by
    by_cases hle : 16 * ((k - a : ℕ) : ℝ) ≤ T
    · obtain ⟨j, hj, hjs⟩ := hgr.2 (k - a) hle
      exact ⟨j, hj, by rw [hjs, min_eq_right hle]⟩
    · exact ⟨ng, le_rfl, by rw [hgr.1.2, min_eq_left (not_le.1 hle).le]⟩
  obtain ⟨j, hj, hjs⟩ := hnode
  simp only [stageObs, hν, dite_true]
  rw [← hjs, gridIdx_clockTime gr hj]
  exact h k hak hk j hj

/-- The excess at the top index and the final time is one term of the excess after the index `a`
when `a + T/16 ≤ n_top`. -/
private theorem dec_excess_end (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ}
    (gr : GridNodes ng) {h₀ T Bs G₀ H : ℝ} (hgr : StageGrid gr h₀ T) (hT : 0 ≤ T) {a : ℕ}
    (ha : (a : ℝ) + T / 16 ≤ topIndex T) :
    e.retainExcess hν gr Bs G₀ (topIndex T) ng H ≤
      stageExcess (stageObs e gr Bs G₀) (topIndex T) T a H := by
  have hak : a ≤ topIndex T := by exact_mod_cast (by linarith : (a : ℝ) ≤ topIndex T)
  have h := le_stageExcess (Exc := stageObs e gr Bs G₀) (T := T) (H := H) hak le_rfl
  have hmin : min T (16 * ((topIndex T - a : ℕ) : ℝ)) = clockTime gr ng := by
    rw [hgr.1.2, min_eq_left]
    rw [Nat.cast_sub hak]
    linarith
  rw [hmin] at h
  simp only [stageObs, hν, dite_true, gridIdx_clockTime gr le_rfl] at h
  exact h

/-- The excess is nonnegative. -/
private theorem dec_excess_nonneg (Exc : ℕ → ℝ → ℝ → ℝ) (ntop : ℕ) (T : ℝ) (a : ℕ) (H : ℝ) :
    0 ≤ stageExcess Exc ntop T a H := by
  unfold stageExcess
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

end Mean

/-! ### The scale rows for large `K` (§§56.4, 56.5) -/

section Rows

/-- Large `K`: `A ≤ log K`, `A (log K)⁶ ≤ K`, and the accumulated factor of §56.5
[sub:decay-5], `(A (log K)⁴)^l (2 + l) ≤ K` when `2^l ≤ 2 log K + 1`. -/
private theorem dec_large {A : ℝ} (hA : 3 ≤ A) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    A ≤ K ∧ A ≤ Real.log K ∧ A * Real.log K ^ 6 ≤ K ∧
      ∀ l : ℕ, (2 : ℝ) ^ l ≤ 2 * Real.log K + 1 →
        (A * Real.log K ^ 4) ^ l * (2 + (l : ℝ)) ≤ K := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 6)).bound (show (0 : ℝ) < 1 / A by positivity)
  have h2 := Real.tendsto_log_atTop.eventually ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < 1 / 19 by norm_num))
  obtain ⟨K₀, h⟩ := eventually_atTop.1 (h1.and (h2.and ((eventually_ge_atTop A).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop A).and
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1)))))
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h K hK
  have hK0 : 0 < K := by linarith
  simp only [Function.comp_apply] at h5
  set ℓ := Real.log K with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  set x := Real.log ℓ with hx
  have hx0 : 0 < x := by linarith
  rw [id, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hK0.le, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by linarith)] at h1
  rw [id, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hℓ0.le] at h2
  refine ⟨h3, h4, by linarith, fun l hl => ?_⟩
  have hlx : (l : ℝ) ≤ 3 * x := by
    have h6 : (2 : ℝ) ^ l ≤ ℓ ^ 2 := hl.trans (by nlinarith)
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_pow, Real.log_pow] at h7
    have h8 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have h9 := mul_le_mul_of_nonneg_left h8.le (Nat.cast_nonneg (α := ℝ) l)
    push_cast at h7
    linarith
  have hℓx : ℓ = Real.exp x := (Real.exp_log hℓ0).symm
  have h10 : A * ℓ ^ 4 ≤ Real.exp (5 * x) := by
    calc A * ℓ ^ 4 ≤ ℓ * ℓ ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = ℓ ^ 5 := by ring
      _ = Real.exp (5 * x) := by rw [hℓx, ← Real.exp_natCast_mul]; norm_num
  have h11 : (A * ℓ ^ 4) ^ l ≤ Real.exp (15 * x ^ 2) := by
    calc (A * ℓ ^ 4) ^ l ≤ Real.exp (5 * x) ^ l := pow_le_pow_left₀ (by positivity) h10 l
      _ = Real.exp (l * (5 * x)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (15 * x ^ 2) := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right hlx (show 0 ≤ 5 * x by linarith)
        linarith [sq x])
  have h12 : 2 + (l : ℝ) ≤ Real.exp (3 * x + 1) := by
    linarith [Real.add_one_le_exp (3 * x + 1)]
  calc (A * ℓ ^ 4) ^ l * (2 + (l : ℝ)) ≤ Real.exp (15 * x ^ 2) * Real.exp (3 * x + 1) :=
        mul_le_mul h11 h12 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (15 * x ^ 2 + (3 * x + 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ℓ := Real.exp_le_exp.2 (by nlinarith)
    _ = K := Real.exp_log hK0

/-- The scales of §56 [sec:decay] at `ℬ = K⁴`, `a_f = 2`, `C_s = 5`, `T = C_T K`. -/
private theorem dec_scales {K CT CN τ : ℝ} {N : ℕ} (hl : 2 ≤ Real.log K)
    (hCT : 1 ≤ CT) (hCTK : CT ≤ K) (hCN : 0 ≤ CN) (hCNK : CN + 2 ≤ K) (hτ0 : 0 < τ)
    (hτ : τ ≤ Real.exp (-(2 * (CT * K)))) (hN0 : 0 < N)
    (hN : (N : ℝ) ≤ 2 * Real.exp (CN * K)) :
    Scales K (K ^ 4) 2 5 (CT * K) τ N ∧ 1 + Real.log N ≤ (CN + 2) * K := by
  have hK0 : 0 < K := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hside : 1 + Real.log N ≤ (CN + 2) * K := by
    have h1 := Real.log_le_log (by exact_mod_cast hN0) hN
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  refine ⟨
    { box_ge := le_rfl
      box_le := ?_
      af_pos := by norm_num
      first := by linarith
      time_ge := le_mul_of_one_le_left hK0.le hCT
      time_le := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hCTK hK0.le
      tau_pos := hτ0
      tau_le := hτ
      side := hside.trans (by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hCNK hK0.le) }, hside⟩
  rw [Real.log_pow]
  have h3 : (4 : ℝ) ≤ Real.log K ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 3)
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Real.log K by linarith)
  push_cast
  linarith [show Real.log K ^ 4 = Real.log K ^ 3 * Real.log K by ring]

/-- `(1 + j)³ ≤ 64 · 2^⌊j/2⌋`. -/
private theorem dec_cube_le (j : ℕ) : (1 + j) ^ 3 ≤ 64 * 2 ^ (j / 2) := by
  have h : ∀ k : ℕ, (k + 1) ^ 3 ≤ 8 * 2 ^ k := by
    intro k
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;> norm_num
    · induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h1 : (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := by nlinarith [sq_nonneg (k : ℤ)]
        rw [pow_succ 2 k]
        omega
  have h1 := h (j / 2)
  have h2 : (1 + j) ^ 3 ≤ (2 * (j / 2 + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [mul_pow] at h2
  omega

/-- The width `D_j = K/(1 + j)³` of §56.5 [sub:decay-5] is admissible at the level
`H_⌊j/2⌋ = 2 C_pad K 2^(−⌊j/2⌋)`, for `1 + j ≤ 2 log K`. -/
private theorem dec_width {K Cpad : ℝ} (hK : 0 < K) (hl : 1 ≤ Real.log K)
    (hlK : 128 * Real.log K ^ 6 ≤ K) (hC : 0 < Cpad) {j : ℕ}
    (hj : 1 + (j : ℝ) ≤ 2 * Real.log K) :
    Width K (K ^ 4) (128 * Cpad) (2 * Cpad * K / 2 ^ (j / 2)) (K / (1 + j) ^ 3) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hc : (1 + (j : ℝ)) ^ 3 ≤ 64 * 2 ^ (j / 2) := by exact_mod_cast dec_cube_le j
  refine
    { large := ?_
      le := div_le_self hK.le (one_le_pow₀ (by linarith))
      level := ?_ }
  · rw [Real.log_pow, le_div_iff₀ (by positivity)]
    have h1 := pow_le_pow_left₀ (by positivity) hj 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * Real.log K ^ 3 by positivity)
    push_cast
    calc (4 * Real.log K) ^ 2 * Real.log K * (1 + (j : ℝ)) ^ 3
        = 16 * Real.log K ^ 3 * (1 + (j : ℝ)) ^ 3 := by ring
      _ ≤ 16 * Real.log K ^ 3 * (2 * Real.log K) ^ 3 := h2
      _ = 128 * Real.log K ^ 6 := by ring
      _ ≤ K := hlK
  · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * Cpad * K by positivity)
    linarith

/-- The gain of one step, `L_j = (1 + log N)(log K)/D_j ≤ 8 (C_N + 2)(log K)⁴`. -/
private theorem dec_gain {K CN X : ℝ} (hK : 0 < K) (hl : 1 ≤ Real.log K) (hCN : 0 ≤ CN)
    (hX : X ≤ (CN + 2) * K) {j : ℕ} (hj : 1 + (j : ℝ) ≤ 2 * Real.log K) :
    X * Real.log K / (K / (1 + j) ^ 3) ≤ 8 * (CN + 2) * Real.log K ^ 4 := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ (by positivity) hj 3
  have h2 := mul_le_mul_of_nonneg_right hX (show 0 ≤ Real.log K by linarith)
  refine h2.trans ?_
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (CN + 2) * K * Real.log K by positivity)
  calc (CN + 2) * K * Real.log K * (1 + (j : ℝ)) ^ 3
      ≤ (CN + 2) * K * Real.log K * (2 * Real.log K) ^ 3 := h3
    _ = 8 * (CN + 2) * Real.log K ^ 4 * K := by ring

/-- The side holds the largest box: `ℬ^{G₀} 2^{n_top} ≤ N` at `ℬ = K⁴`. -/
private theorem dec_side {K CT CN G₀ : ℝ} {N : ℕ} (hK : 0 < K) (hCT : 0 ≤ CT)
    (hG : 4 * G₀ * Real.log K ≤ K) (hCN : CT + 1 ≤ CN) (hN : Real.exp (CN * K) ≤ N) :
    (K ^ 4) ^ G₀ * 2 ^ topIndex (CT * K) ≤ N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hT : 0 ≤ CT * K := mul_nonneg hCT hK.le
  have h1 : (topIndex (CT * K) : ℝ) * Real.log 2 ≤ CT * K := by
    have h2 : (topIndex (CT * K) : ℝ) ≤ CT * K / (3 * Real.log 2) :=
      Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ (topIndex (CT * K) : ℝ) * Real.log 2 := by positivity
    linarith
  refine le_trans ?_ hN
  have h4 : (K ^ 4) ^ G₀ = Real.exp (4 * G₀ * Real.log K) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    push_cast
    ring_nf
  have h5 : (2 : ℝ) ^ topIndex (CT * K) = Real.exp (topIndex (CT * K) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [h4, h5, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h6 := mul_le_mul_of_nonneg_right hCN hK.le
  linarith

/-- The rows of the growth estimate on `[0, C_T K]`: the exponential factor is at most `3/2` and
the additive term is small. -/
private theorem dec_growth_rows {K CT CN δ : ℝ} {N : ℕ} (hK : 1 ≤ K) (hCT : 0 < CT)
    (hCTK : 12 * CT ≤ K) (hδ : 4 * CT ≤ δ * K) (hCN : 1 ≤ CN) (hN : Real.exp (CN * K) ≤ N)
    {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ CT * K) :
    Real.exp (4 * K ^ (-401 : ℝ) * v) ≤ 3 / 2 ∧
      4 * v * (((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (-2 : ℝ)) ≤ δ := by
  have hK0 : 0 < K := by linarith
  have hKN : K ≤ N := by
    have h1 := Real.add_one_le_exp (CN * K)
    have h2 := le_mul_of_one_le_left hK0.le hCN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : K ^ (-401 : ℝ) ≤ (K ^ 2)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_neg hK0.le]
    exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have h2 : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (-2 : ℝ) ≤ (K ^ 2)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_two]
    have h3 : ((N : ℝ) ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hK0.le hKN 2)
    have h4 : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hK.trans hKN))
    calc ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ * 1 :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = (K ^ 2)⁻¹ := mul_one _
  have h5 : 4 * v * (K ^ 2)⁻¹ ≤ 4 * CT / K := by
    calc 4 * v * (K ^ 2)⁻¹ ≤ 4 * (CT * K) * (K ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * CT / K := by field_simp
  constructor
  · set x := 4 * K ^ (-401 : ℝ) * v with hx
    have hx3 : x ≤ 1 / 3 := by
      calc x = 4 * v * K ^ (-401 : ℝ) := by rw [hx]; ring
        _ ≤ 4 * v * (K ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ 4 * CT / K := h5
        _ ≤ 1 / 3 := by rw [div_le_div_iff₀ hK0 (by norm_num)]; linarith
    have h6 : 2 / 3 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h7 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos x).le
    linarith
  · refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (h5.trans ?_)
    rwa [div_le_iff₀ hK0]

/-- The row of the incident bound: `4 K^{401} ≤ ε₀ N⁴`. -/
private theorem dec_incident_row {K CN ε₀ : ℝ} {N : ℕ} (hK : 1 ≤ K) (hε : 0 < ε₀)
    (hεK : 4 ≤ ε₀ * K) (hCN : 101 ≤ CN) (hN : Real.exp (CN * K) ≤ N) :
    4 * K ^ (401 : ℝ) ≤ ε₀ * (N : ℝ) ^ 4 := by
  have hK0 : 0 < K := by linarith
  have h1 : K ^ (401 : ℝ) ≤ Real.exp (401 * K) := by
    rw [Real.rpow_def_of_pos hK0]
    exact Real.exp_le_exp.2 (by linarith [Real.log_le_self hK0.le])
  have h2 : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have h3 : Real.exp (402 * K) ≤ (N : ℝ) ^ 4 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hN 4)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hCN hK0.le
    push_cast
    linarith
  calc 4 * K ^ (401 : ℝ) ≤ ε₀ * K * Real.exp (401 * K) :=
        mul_le_mul hεK h1 (by positivity) (by positivity)
    _ ≤ ε₀ * Real.exp K * Real.exp (401 * K) := by gcongr
    _ = ε₀ * Real.exp (402 * K) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ ε₀ * (N : ℝ) ^ 4 := mul_le_mul_of_nonneg_left h3 hε.le

/-- The number of steps of §56.5 [sub:decay-5]: the least `J` with
`H_J = 2 C_pad K 2^(−J) < H_fin` is at most `2 log K`. -/
private theorem dec_steps {K Cpad Hfin : ℝ} (hK : 0 < K) (hC : 0 < Cpad) (hH : 0 < Hfin)
    (hl : 3 * (|Real.log (2 * Cpad / Hfin)| + 1) ≤ Real.log K) :
    ∃ J : ℕ, 2 * Cpad * K / 2 ^ J < Hfin ∧ (∀ j < J, Hfin ≤ 2 * Cpad * K / 2 ^ j) ∧
      (J : ℝ) ≤ 2 * Real.log K := by
  classical
  have hex : ∃ J : ℕ, 2 * Cpad * K / 2 ^ J < Hfin := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * Cpad * K / Hfin) one_lt_two
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ hH] at hJ
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hmin : ∀ j < Nat.find hex, Hfin ≤ 2 * Cpad * K / 2 ^ j := fun j hj =>
    not_lt.1 (Nat.find_min hex hj)
  refine ⟨Nat.find hex, Nat.find_spec hex, hmin, ?_⟩
  have habs := abs_nonneg (Real.log (2 * Cpad / Hfin))
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, Nat.cast_zero]
    linarith
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h1 := hmin n (by omega)
  rw [hn]
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : (2 : ℝ) ^ n ≤ 2 * Cpad / Hfin * K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hH]
    linarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by positivity) hK.ne'] at h3
  have h4 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h5 := mul_le_mul_of_nonneg_left h4.le (Nat.cast_nonneg (α := ℝ) n)
  have h6 := le_abs_self (Real.log (2 * Cpad / Hfin))
  push_cast
  linarith

/-- The last index of the iteration leaves a full time window below `n_top`. -/
private theorem dec_last {K CT Cadv x : ℝ} (hK : 2 ≤ K) (hCT : 0 ≤ CT)
    (hCTa : Cadv + 7 ≤ 0.4 * CT) (hx : x ≤ 5 * K + 1 + Cadv * K) :
    x + CT * K / 16 ≤ topIndex (CT * K) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 0.694 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hT : 0 ≤ CT * K := mul_nonneg hCT (by linarith)
  have h1 : CT * K / (3 * Real.log 2) < topIndex (CT * K) + 1 := Nat.lt_floor_add_one _
  have h2 : 0.48 * (CT * K) ≤ CT * K / (3 * Real.log 2) := by
    rw [le_div_iff₀ (by linarith)]
    have h3 := mul_le_mul_of_nonneg_left (show 3 * Real.log 2 * 0.48 ≤ 1 by linarith) hT
    linarith
  have h4 := mul_le_mul_of_nonneg_right hCTa (show 0 ≤ K by linarith)
  linarith

/-- `(K⁴)^{−10} ≤ K⁻⁴`. -/
private theorem dec_pow_row {K : ℝ} (hK : 1 ≤ K) :
    (K ^ 4 : ℝ) ^ (-10 : ℝ) ≤ (K ^ 4)⁻¹ ∧ (K ^ 4)⁻¹ ≤ K⁻¹ ∧ K * (K ^ 4)⁻¹ ≤ K⁻¹ ∧
      K ^ (-500 : ℝ) ≤ (K ^ 4 : ℝ) ^ (-15 : ℝ) ∧ K ^ (-400 : ℝ) = (K ^ 4 : ℝ) ^ (-100 : ℝ) := by
  have hK0 : 0 < K := by linarith
  have hB : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hr : ∀ s : ℝ, (K ^ 4 : ℝ) ^ s = K ^ (4 * s) := fun s => by
    rw [← Real.rpow_natCast K 4, ← Real.rpow_mul hK0.le]
    norm_num
  refine ⟨?_, inv_anti₀ hK0 (le_self_pow₀ hK (by norm_num)), ?_, ?_, ?_⟩
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  · calc K * (K ^ 4)⁻¹ = (K ^ 3)⁻¹ := by field_simp
      _ ≤ K⁻¹ := inv_anti₀ hK0 (le_self_pow₀ hK (by norm_num))
  · rw [hr]
    exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  · rw [hr]
    norm_num

/-- A positive mesh below finitely many positive meshes. -/
private theorem dec_mesh (h : ℕ → ℝ) (J : ℕ) (hh : ∀ j < J, 0 < h j) :
    ∃ m : ℝ, 0 < m ∧ ∀ j < J, m ≤ h j := by
  induction J with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ J ih =>
    obtain ⟨m, hm, hle⟩ := ih fun j hj => hh j (Nat.lt_succ_of_lt hj)
    refine ⟨min m (h J), lt_min hm (hh J (Nat.lt_succ_self J)), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (min_le_left _ _).trans (hle j hj)
    · exact min_le_right _ _

end Rows

/-! ### The hypotheses of the stages (§56 [sec:decay]) -/

section StageInputs

/-- If the final energy is above `ε₀`, then the hypotheses of the stages hold on `[0, C_T K]`
with the response `A_*`, the threshold `K^{401}` and the accuracy `K^{-400}`: the growth estimate
bounds `𝔣` by `K²` and keeps the energy above `ε₀/2`. -/
private theorem dec_stageHyp {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Cin Cbox Cst CT CN K ε₀ : ℝ}
    (hCin : 0 < Cin) (hε : 0 < ε₀) (hK : 2 ≤ K) (hCT : 0 < CT) (hCN : 101 ≤ CN)
    (hKT : 12 * CT ≤ K) (hKε : 32 * CT ≤ ε₀ * K) (hKi : 2 * (Cin + 1) ≤ K) (hKε' : 4 ≤ ε₀ * K)
    (e : Removal) (hncp : 0 < e.ncp) (hin : e.Inputs χ Cin Cbox Cst CT CN K)
    (hbig : ε₀ < e.energy (CT * K)) :
    StageHyp e K (K ^ 4) 2 (CT * K) e.Astar (K ^ (401 : ℝ)) (K ^ (-400 : ℝ)) := by
  have hreg := hin.regular
  have hK0 : 0 < K := by linarith
  have hT : 0 < CT * K := mul_pos hCT hK0
  have hν : IsProbabilityMeasure e.shift := e.shift_isProb (hin.chi ▸ hχ)
  have hτ1 : e.τ < 1 := hin.clock.2.trans_lt (by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith))
  have hN0 : (0 : ℝ) < e.N := (Real.exp_pos _).trans_le hin.side.1
  have hgrow : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ CT * K → ∀ δ : ℝ, 4 * CT ≤ δ * K →
      0 ≤ e.energy s + δ → e.energy t ≤ 3 / 2 * (e.energy s + δ) := by
    intro s t hs hst htT δ hδ h0
    obtain ⟨h1, h2⟩ := dec_growth_rows (by linarith) hCT hKT hδ (by linarith) hin.side.1
      (sub_nonneg.2 hst) (show t - s ≤ CT * K by linarith)
    have h3 := dec_growth e hncp hin.clock.1 hτ1 (Real.rpow_nonneg hK0.le _)
      (Real.rpow_nonneg hN0.le _) hin.angular hs hst htT
    calc e.energy t ≤ _ := h3
      _ ≤ Real.exp (4 * K ^ (-401 : ℝ) * (t - s)) * (e.energy s + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ 3 / 2 * (e.energy s + δ) := mul_le_mul_of_nonneg_right h1 h0
  have hE0 : ∀ s, 0 ≤ s → 0 ≤ e.energy s := by
    intro s hs
    unfold Removal.energy Removal.mean clockMix
    refine mul_nonneg (by positivity) (integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
      mul_nonneg (dec_weight_nonneg e.m hs A) (integral_nonneg fun y => dec_trans_nonneg _))
  have hlow : ∀ s ∈ Set.Icc 0 (CT * K), ε₀ / 2 ≤ e.energy s := by
    intro s hs
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hgrow s (CT * K) hs.1 hs.2 le_rfl (ε₀ / 8) (by linarith)
      (by linarith [hE0 s hs.1])
    linarith
  refine
    { q_pos := Real.rpow_pos_of_pos hK0 _
      eps_nonneg := Real.rpow_nonneg hK0.le _
      eps_le := (dec_pow_row (by linarith)).2.2.2.2.le
      incident := incident_of_angular e hε hK
        (dec_incident_row (by linarith) hε hKε' hCN hin.side.1) hlow hin.angular
      fsup_le := ?_
      fourth := hin.fourth }
  unfold Removal.fsup
  refine csSup_le ((Set.nonempty_Icc.2 hT.le).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have h1 := hgrow 0 t le_rfl ht.1 ht.2 1 (by linarith) (by linarith [hE0 0 le_rfl])
  have h2 := mul_le_mul_of_nonneg_right hKi hK0.le
  have h3 := hin.start
  have h4 := mul_pos hCin hK0
  rw [sq]
  linarith

end StageInputs

/-! ### The iteration (§56.5 [sub:decay-5]) -/

section Iteration

/-- The arithmetic of the last step: the start `r₀ ≤ 2ℬ⁻¹`, the recursion over halved indices and
the reverse estimate give `f̄(T) ≤ ε₀`. -/
private theorem dec_finish {K A ε₀ f R Q HJ : ℝ} (hK : 1 ≤ K) (hl : 1 ≤ Real.log K) (hA : 1 ≤ A)
    (hKε : 16 ≤ ε₀ * K)
    (hfac : ∀ l : ℕ, (2 : ℝ) ^ l ≤ 2 * Real.log K + 1 →
      (A * Real.log K ^ 4) ^ l * (2 + (l : ℝ)) ≤ K)
    {J : ℕ} (hJ : (J : ℝ) ≤ 2 * Real.log K) (L r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hL : ∀ j < J, L j ≤ A * Real.log K ^ 4)
    (hstep : ∀ j < J, r (j + 1) ≤ L j * r (j / 2) + (K ^ 4)⁻¹)
    (h0 : r 0 ≤ 2 * (K ^ 4)⁻¹) (hHJ : HJ ≤ ε₀ / 8) (hQ : Q ≤ r J) (hR : R ≤ HJ + Q)
    (hf : f - (K ^ 4 : ℝ) ^ (-10 : ℝ) - (K ^ 4)⁻¹ ≤ 2 * R) : f ≤ ε₀ := by
  have hK0 : 0 < K := by linarith
  obtain ⟨p1, p2, p3, -, -⟩ := dec_pow_row hK
  have hM : 1 ≤ A * Real.log K ^ 4 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hl)
  have hb : (0 : ℝ) ≤ (K ^ 4)⁻¹ := by positivity
  have h1 := half_index_recursion hM hb L r hr J hL hstep
  set l := Nat.log 2 (J + 1) with hldef
  have h2 : (2 : ℝ) ^ l ≤ 2 * Real.log K + 1 := by
    have h3 : 2 ^ l ≤ J + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero J)
    have h4 : (2 : ℝ) ^ l ≤ J + 1 := by exact_mod_cast h3
    linarith
  have hM0 : 0 ≤ (A * Real.log K ^ 4) ^ l := by positivity
  have h5 : r J ≤ K⁻¹ := by
    calc r J ≤ (A * Real.log K ^ 4) ^ l * (r 0 + l * (K ^ 4)⁻¹) := h1
      _ ≤ (A * Real.log K ^ 4) ^ l * (2 * (K ^ 4)⁻¹ + l * (K ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = (A * Real.log K ^ 4) ^ l * (2 + (l : ℝ)) * (K ^ 4)⁻¹ := by ring
      _ ≤ K * (K ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hfac l h2) hb
      _ ≤ K⁻¹ := p3
  have h6 : 16 * K⁻¹ ≤ ε₀ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hK0]
    exact hKε
  linarith

end Iteration

set_option maxHeartbeats 400000 in
-- one proof joins the constants of six results, the levels, the widths and the grids
/-- Proposition 29 [pr:decay], (54.1) [eq:finish], for an arbitrary law. -/
theorem removal_decay {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cin Cbox Cst ε₀ : ℝ) (h₁ : 0 < Cin)
    (h₂ : 0 < Cbox) (h₃ : 0 < Cst) (hε : 0 < ε₀) :
    ∃ CT CN₀ : ℝ, 1 ≤ CT ∧ 100 * (4 + CT) ≤ CN₀ ∧ ∀ CN : ℝ, CN₀ ≤ CN →
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (N : ℕ) (sig Astar τ : ℝ),
    ∃ n₀ : ℕ, ∀ e : Removal, e.N = N → e.sig = sig → e.Astar = Astar → e.τ = τ → n₀ ≤ e.ncp →
      e.Inputs χ Cin Cbox Cst CT CN K → e.energy (CT * K) ≤ ε₀ := by
  -- the constants
  obtain ⟨G₀, hG₀, hhalf⟩ := halving_step hχ 2 5
  obtain ⟨Ch, -, hhalf⟩ := hhalf G₀ le_rfl Cbox h₂
  obtain ⟨Cp, -, hpad⟩ := pad_bound hχ Cbox G₀ 2 5 h₂ hG₀
  obtain ⟨Cpad, hC1, hCh, hCp⟩ : ∃ Cpad : ℝ, 1 ≤ Cpad ∧ Ch ≤ Cpad ∧ Cp ≤ Cpad :=
    ⟨max 1 (max Ch Cp), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hC0 : 0 < Cpad := by linarith
  have hHf : 0 < ε₀ / 8 := by positivity
  obtain ⟨Kp, hpad⟩ := hpad Cpad hCp
  obtain ⟨Cw, U, hCw, hU, hhalf⟩ := hhalf Cpad (128 * Cpad) hCh (by positivity) (ε₀ / 8) hHf
  obtain ⟨Cadv, hCadv, hadv⟩ := advance_sum Cw U Cpad hCw hU hC1
  obtain ⟨Ka, hadv⟩ := hadv 2 two_pos
  obtain ⟨CT, hCT⟩ : ∃ CT : ℝ, Cadv + 7 = 0.4 * CT := ⟨(Cadv + 7) / 0.4, by ring⟩
  have hCT7 : 7 ≤ CT := by linarith
  obtain ⟨Kh, hhalf⟩ := hhalf CT (by linarith)
  obtain ⟨Kr, hrev⟩ := reverse_bound hχ Cst G₀ 2 5 2 h₃ hG₀ zero_le_two
  refine ⟨CT, 100 * (4 + CT), by linarith, le_rfl, fun CN hCN => ?_⟩
  -- the size
  obtain ⟨A, hA3, hAT, hAN, hAG, hAε, hAi, hAH⟩ : ∃ A : ℝ, 128 ≤ A ∧ 12 * CT ≤ A ∧
      8 * (CN + 2) ≤ A ∧ 4 * G₀ ≤ A ∧ 32 * CT ≤ ε₀ * A ∧ 2 * (Cin + 1) ≤ A ∧
      3 * (|Real.log (2 * Cpad / (ε₀ / 8))| + 1) ≤ A := by
    have habs := abs_nonneg (Real.log (2 * Cpad / (ε₀ / 8)))
    have h0 : 0 ≤ 32 * CT / ε₀ := div_nonneg (by linarith) hε.le
    refine ⟨128 + 12 * CT + 8 * (CN + 2) + 4 * G₀ + 32 * CT / ε₀ + 2 * (Cin + 1) +
      3 * (|Real.log (2 * Cpad / (ε₀ / 8))| + 1), by linarith, by linarith, by linarith,
      by linarith, ?_, by linarith, by linarith⟩
    rw [← div_le_iff₀' hε]
    linarith
  obtain ⟨Kl, hlarge⟩ := dec_large (show (3 : ℝ) ≤ A by linarith)
  refine ⟨max Kp (max Ka (max Kh (max Kr Kl))), fun K hKK N sig Astar τ => ?_⟩
  simp only [max_le_iff] at hKK
  obtain ⟨hKp, hKa, hKh, hKr, hKl⟩ := hKK
  obtain ⟨hAK, hAl, hA6, hfac⟩ := hlarge K hKl
  have hK128 : 128 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hl0 : 128 ≤ Real.log K := by linarith
  have hl6 : 1 ≤ Real.log K ^ 6 := one_le_pow₀ (by linarith)
  have hKε : 32 * CT ≤ ε₀ * K := hAε.trans (mul_le_mul_of_nonneg_left hAK hε.le)
  -- the ranges of the parameters
  by_cases hgood : 0 < N ∧ 0 < sig ∧ 0 < Astar ∧ (0 < τ ∧ τ ≤ Real.exp (-(2 * (CT * K)))) ∧
      Real.exp (CN * K) ≤ N ∧ (N : ℝ) ≤ 2 * Real.exp (CN * K)
  swap
  · refine ⟨0, fun e hN hsig hAs hτ _ hin => absurd ?_ hgood⟩
    have hreg := hin.regular
    subst hN hsig hAs hτ
    exact ⟨NeZero.pos e.N, hreg.sig_pos, hreg.astar_pos, hin.clock, hin.side⟩
  obtain ⟨hN0, hsig, hAs, hτ, hNl, hNu⟩ := hgood
  have hNz : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨hsc, hside⟩ := dec_scales (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hτ.1 hτ.2 hN0 hNu
  have hbox : (K ^ 4) ^ G₀ * 2 ^ topIndex (CT * K) ≤ N := by
    refine dec_side hK0 (by linarith) ?_ (by linarith) hNl
    calc 4 * G₀ * Real.log K ≤ A * Real.log K ^ 6 :=
          mul_le_mul hAG (le_self_pow₀ (by linarith) (by norm_num)) (by linarith) (by linarith)
      _ ≤ K := hA6
  -- the levels, the widths and the indices
  obtain ⟨J, hJlt, hJge, hJ⟩ := dec_steps hK0 hC0 hHf (hAH.trans hAl)
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ j, H j = 2 * Cpad * K / 2 ^ j := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j, D j = K / (1 + j) ^ 3 := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ j, a j = ⌈5 * K⌉₊ +
      ∑ i ∈ Finset.range j, stageLen (K ^ 4) Cw U K (H i) (D i) := ⟨_, fun _ => rfl⟩
  have hH0 : H 0 = 2 * Cpad * K := by rw [hH, pow_zero, div_one]
  have hHs : ∀ j, H j / 2 = H (j + 1) := fun j => by rw [hH, hH, pow_succ]; field_simp
  have hHa : Antitone H := fun i j hij => by
    rw [hH, hH]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two hij)
  have has : ∀ j, a j + stageLen (K ^ 4) Cw U K (H j) (D j) = a (j + 1) := fun j => by
    rw [ha, ha, Finset.sum_range_succ, add_assoc]
  have ham : Monotone a := monotone_nat_of_le_succ fun j => by
    rw [← has]
    exact Nat.le_add_right _ _
  have ha0 : 5 * K ≤ a 0 := by
    rw [ha, Finset.sum_range_zero, add_zero]
    exact Nat.le_ceil _
  have haj : ∀ j, 5 * K ≤ a j := fun j => ha0.trans (by exact_mod_cast ham (Nat.zero_le j))
  have hlast : (a J : ℝ) + CT * K / 16 ≤ topIndex (CT * K) := by
    refine dec_last (by linarith) (by linarith) hCT.le ?_
    have h1 := hadv K hKa J hJ
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ 5 * K by positivity)).le
    have h3 : (a J : ℝ) = (⌈5 * K⌉₊ : ℝ) + ∑ j ∈ Finset.range J,
        (stageLen (K ^ 4) Cw U K (2 * Cpad * K / 2 ^ j) (K / (1 + j) ^ 3) : ℝ) := by
      rw [ha]
      push_cast
      simp only [hH, hD]
    rw [h3]
    linarith
  have hjl : ∀ j < J, 1 + (j : ℝ) ≤ 2 * Real.log K := fun j hj => by
    have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    linarith
  have hη : (0 : ℝ) < (K ^ 4)⁻¹ := by positivity
  -- the numbers of copies
  obtain ⟨np, hpad⟩ := hpad K (K ^ 4) hKp (CT * K) τ N sig Astar hsig hAs hsc hbox (K ^ 4)⁻¹ hη
    Astar (K ^ (401 : ℝ)) (K ^ (-400 : ℝ))
  obtain ⟨nr, hrev⟩ := hrev K (K ^ 4) hKr (CT * K) τ N sig Astar hsig hAs hsc
    (mul_le_mul_of_nonneg_right (by norm_num; linarith) hK0.le) hbox (K ^ 4)⁻¹ hη
    Astar (K ^ (401 : ℝ)) (K ^ (-400 : ℝ))
  have hhalf' := fun (j : ℕ) (hj : j < J) => hhalf K (K ^ 4) hKh (CT * K) τ N sig Astar hsig hAs
    hsc le_rfl hbox (a (j / 2)) (a j) (haj _) (ham (Nat.div_le_self j 2)) (H j) (H (j / 2)) (D j)
    (by rw [hH]; exact hJge j hj) (hHa (Nat.div_le_self j 2))
    (by rw [← hH0]; exact hHa (Nat.zero_le _))
    (by
      rw [hH, hD]
      exact dec_width hK0 (by linarith)
        ((mul_le_mul_of_nonneg_right hA3 (by positivity)).trans hA6) hC0 (hjl j hj))
    Astar (K ^ (401 : ℝ)) (K ^ (-400 : ℝ))
  choose! nh hhalf' using hhalf'
  refine ⟨max 1 (max np (max nr ((Finset.range J).sup nh))),
    fun e hN hsige hAse hτe hncp hin => ?_⟩
  simp only [max_le_iff] at hncp
  obtain ⟨hn1, hnp, hnr, hnh⟩ := hncp
  by_contra hbig
  rw [not_le] at hbig
  have hst := dec_stageHyp hχ h₁ hε (by linarith) (by linarith) (by linarith) (by linarith) hKε
    (by linarith) (by linarith) e hn1 hin hbig
  rw [hAse] at hst
  have hreg := hin.regular
  have hboxe : ∃ l₀ : ℕ, 1 ≤ l₀ ∧ (l₀ : ℝ) ≤ Real.exp (2 * K) ∧ ((e.N : ℝ) ^ 2)⁻¹ *
      ∑ z : Site e.N, ∫ w, max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤
        (K ^ 4 : ℝ) ^ (-15 : ℝ) := by
    obtain ⟨l₀, h1, h2, h3⟩ := hin.box
    exact ⟨l₀, h1, h2, h3.trans (dec_pow_row (by linarith)).2.2.2.1⟩
  -- one grid for all the stages
  obtain ⟨hν, hp, hp0, hpad⟩ := hpad e hreg hin.chi hN hsige hAse hτe hnp hst hboxe
  obtain ⟨hν', hr, hr0, hrev⟩ := hrev e hreg hin.chi hN hsige hAse hτe hnr hst hin.terminal
  have hhalf'' := fun (j : ℕ) (hj : j < J) => hhalf' j hj e hreg hin.chi hN hsige hAse hτe
    ((Finset.le_sup (Finset.mem_range.2 hj)).trans hnh) hst hboxe
  choose! hh hh0 hhalf'' using hhalf''
  obtain ⟨m, hm0, hmle⟩ := dec_mesh hh J hh0
  obtain ⟨ng, gr, hgr⟩ := exists_stageGrid (T := CT * K) (by nlinarith)
    (lt_min hm0 (lt_min hp0 hr0))
  have hgp := stageGrid_mono hgr ((min_le_right _ _).trans (min_le_left _ _))
  have hgr' := stageGrid_mono hgr ((min_le_right _ _).trans (min_le_right _ _))
  have hgm := stageGrid_mono hgr (min_le_left _ _)
  have hτ1 : e.τ ≤ 1 := by
    rw [hτe]
    exact hτ.2.trans (Real.exp_le_one_iff.2 (by nlinarith))
  have hB : (1 : ℝ) ≤ K ^ 4 := one_le_pow₀ (by linarith)
  have hbox2 : (2 : ℝ) ^ topIndex (CT * K) ≤ e.N := by
    rw [hN]
    exact (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hB (by linarith))).trans hbox
  have hHJ : 0 ≤ H J := by rw [hH]; positivity
  refine absurd (dec_finish (R := e.retainMean hν gr (K ^ 4) G₀ (topIndex (CT * K)) ng)
    (Q := e.retainExcess hν gr (K ^ 4) G₀ (topIndex (CT * K)) ng (H J)) (HJ := H J)
    (by linarith) (by linarith) (show 1 ≤ A by linarith)
    (show 16 ≤ ε₀ * K by linarith) hfac hJ (fun j => (1 + Real.log N) * Real.log K / D j)
    (fun j => stageExcess (stageObs e gr (K ^ 4) G₀) (topIndex (CT * K)) (CT * K) (a j) (H j))
    (fun j => dec_excess_nonneg _ _ _ _ _) (fun j hj => ?_) (fun j hj => ?_) ?_
    (by rw [hH]; exact hJlt.le) (dec_excess_end e hν gr hgr (by nlinarith) hlast)
    (dec_mean_le e (by rw [hτe]; exact hτ.1.le) hτ1 hν gr (by positivity) G₀ hbox2 ng hHJ)
    (hrev ng gr hgr')) (not_le.2 hbig)
  · rw [hD]
    exact (dec_gain hK0 (by linarith) (by linarith) hside (hjl j hj)).trans
      (mul_le_mul_of_nonneg_right hAN (by positivity))
  · have h1 := hhalf'' j hj ng gr (stageGrid_mono hgm (hmle j hj))
    rw [has, hHs] at h1
    exact h1
  · refine dec_excess_start e hν gr hgr (by positivity) fun k hk hkt j hj => ?_
    have h1 := hpad ng gr hgp k (ha0.trans (by exact_mod_cast hk)) hkt j hj
    rw [hH0]
    linarith [(dec_pow_row (show 1 ≤ K by linarith)).1]

end AndersonEdge
