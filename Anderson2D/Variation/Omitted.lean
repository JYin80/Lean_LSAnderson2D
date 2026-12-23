module

public import Anderson2D.Variation.FirstVariation
public import Anderson2D.Variation.Closure
public import Anderson2D.Scatter.Angular
public import Anderson2D.Scatter.Haar
public import Anderson2D.Boundary.DeletedArc

/-!
# Omitted triples and small links, (41.19), (41.22), (41.23)

The retained triples of copies; window moments and tails of the closing update `U`; the lower
bound `m_j ≥ 1/4` at irregular marks; and, at admissible physical states, the omitted triples
and the small links bounded by `𝓡`, and the small-link row energies bounded by `𝓗`.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

section OmittedAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The entries of a unitary matrix have norm at most `1`. -/
private theorem omit_norm_le_one {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i j : κ) : ‖S i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary hS i j

/-- `ϖ_a ≥ 0` for a unitary matrix. -/
private theorem omit_cAp_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (a : κ) : 0 ≤ cAp S a := by
  have h := omit_norm_le_one hS a a
  unfold cAp
  nlinarith [norm_nonneg (S a a)]

/-- `û_ab ≥ 0` for a unitary matrix. -/
private theorem omit_cU_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (a b : κ) : 0 ≤ cU S a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg (omit_cAp_nonneg hS a) (omit_cAp_nonneg hS b))

/-- `û_ab = û_ba` for a symmetric matrix. -/
private theorem omit_cU_comm {κ : Type*} {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) (a b : κ) :
    cU S a b = cU S b a := by
  have h : S b a = S a b := by
    have := congrFun (congrFun hsym a) b
    rwa [Matrix.transpose_apply] at this
  unfold cU
  rw [h, mul_comm (cAp S a)]

/-- `|Y_ik|² = |Y_ki|²`. -/
private theorem omit_vecYsq_comm {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℂ)
    (X : κ → F) (i k : κ) : vecYsq S X i k = vecYsq S X k i := by
  by_cases h : i = k
  · subst h; rfl
  have hc : ∀ l, S k l * conj (S i l) = conj (S i l * conj (S k l)) := by
    intro l
    rw [map_mul, Complex.conj_conj, mul_comm]
  simp only [vecYsq, vecY, hc, Complex.conj_re, Complex.conj_im, h, Ne.symm h, ite_false,
    neg_smul, Finset.sum_neg_distrib, norm_neg]

/-- The sum over distinct triples written over the full cube with an indicator. -/
private theorem omit_sum_erase3 {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → α → α → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s.erase p, ∑ r ∈ (s.erase p).erase q, g p q r =
      ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, if q ≠ p ∧ r ≠ p ∧ r ≠ q then g p q r else 0 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : s.erase p = s.filter (fun q => q ≠ p) := by
    ext q; simp [and_comm]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 : (s.filter (fun q => q ≠ p)).erase q = s.filter (fun r => r ≠ p ∧ r ≠ q) := by
    ext r; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [h2, Finset.sum_filter]
  by_cases hq : q = p
  · simp [hq]
  · simp only [hq, ne_eq, not_false_eq_true, true_and, ite_true]

/-- The sum over distinct triples `(p, q, r)` is invariant under `p ↔ r`. -/
private theorem omit_sum_swap {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α → α → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s.erase p, ∑ r ∈ (s.erase p).erase q, f p q r =
      ∑ p ∈ s, ∑ q ∈ s.erase p, ∑ r ∈ (s.erase p).erase q, f r q p := by
  rw [omit_sum_erase3, omit_sum_erase3]
  have e : ∀ G : α → α → α → ℝ,
      ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, G p q r = ∑ r ∈ s, ∑ q ∈ s, ∑ p ∈ s, G p q r := by
    intro G
    calc ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, G p q r = ∑ q ∈ s, ∑ p ∈ s, ∑ r ∈ s, G p q r :=
          Finset.sum_comm
      _ = ∑ q ∈ s, ∑ r ∈ s, ∑ p ∈ s, G p q r :=
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ r ∈ s, ∑ q ∈ s, ∑ p ∈ s, G p q r := Finset.sum_comm
  rw [e]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun p _ => ?_
  have hiff : (q ≠ p ∧ r ≠ p ∧ r ≠ q) ↔ (q ≠ r ∧ p ≠ r ∧ p ≠ q) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨Ne.symm h3, Ne.symm h2, Ne.symm h1⟩
  exact if_congr hiff rfl rfl

/-- Membership in the active copies. -/
private theorem omit_mem_active {Mk : Finset ι} {A : Finset (ι × Fin ncp)} {i : ι}
    {o : Option (Fin ncp)} (h : ((i, o) : CopyIdx ι ncp) ∈ activeCopies Mk A) :
    i ∈ Mk ∧ ∃ k, o = some k ∧ (i, k) ∉ A := by
  simpa [activeCopies] using h

omit [Fintype ι] in
/-- `t_i > 0` for `0 < τ < 1`. -/
private theorem omit_copyT_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 < copyT τ A i := by
  unfold copyT copyBeta
  have h1 : 0 ≤ (1 - τ) / (ncp : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have := mul_nonneg h1 (Nat.cast_nonneg (α := ℝ) (openCount A i))
  linarith

omit [Fintype ι] in
/-- `|i + ℓ G_jj| ≥ 1 + ℓ Im G_jj`. -/
private theorem omit_markF_ge (S : Matrix ι ι ℂ) (a : ι → ℝ) (ℓ : ℝ) (j : ι) :
    1 + ℓ * (markG S a j).im ≤ ‖Complex.I + (ℓ : ℂ) * markG S a j‖ := by
  have h := Complex.abs_im_le_norm (Complex.I + (ℓ : ℂ) * markG S a j)
  have him : (Complex.I + (ℓ : ℂ) * markG S a j).im = 1 + ℓ * (markG S a j).im := by simp
  rw [him] at h
  exact (le_abs_self _).trans h

omit [Fintype ι] in
/-- `0 ≤ φ_j ≤ ℓ Im G_jj` and `φ_j ≤ 1` when `ℓ ≥ 0` and `Im G_jj ≥ 0`. -/
private theorem omit_markPhi (S : Matrix ι ι ℂ) (a : ι → ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j : ι)
    (him : 0 ≤ (markG S a j).im) :
    0 ≤ markPhi S a ℓ j ∧ markPhi S a ℓ j ≤ ℓ * (markG S a j).im ∧ markPhi S a ℓ j ≤ 1 := by
  have hx : 0 ≤ ℓ * (markG S a j).im := mul_nonneg hℓ him
  have hn := omit_markF_ge S a ℓ j
  have hn1 : 1 ≤ ‖Complex.I + (ℓ : ℂ) * markG S a j‖ := by linarith
  have hnpos : 0 < ‖Complex.I + (ℓ : ℂ) * markG S a j‖ := by linarith
  unfold markPhi markF
  rw [norm_inv]
  refine ⟨mul_nonneg hx (inv_nonneg.2 hnpos.le), mul_le_of_le_one_right hx
    (inv_le_one_of_one_le₀ hn1), ?_⟩
  rw [← div_eq_mul_inv, div_le_one hnpos]
  linarith

/-- `a_j |G_jj|² ≤ Im G_jj` for unitary `S` and `a_j > 0`. -/
private theorem omit_markG_im {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {a : ι → ℝ}
    {j : ι} (ha : 0 < a j) : a j * ‖markG S a j‖ ^ 2 ≤ (markG S a j).im := by
  have ha' : (a j : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hS1 : S j j = 1 + 2 * Complex.I * (a j : ℂ) * markG S a j := by
    unfold markG
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    field_simp
    ring
  have hle : ‖S j j‖ ^ 2 ≤ 1 := by
    have := omit_norm_le_one hS j j
    nlinarith [norm_nonneg (S j j)]
  rw [hS1, Complex.sq_norm, Complex.normSq_apply] at hle
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat] at hle
  set x := (markG S a j).re
  set z := (markG S a j).im
  have h4 : a j * (a j * (x * x + z * z) - z) ≤ 0 := by nlinarith
  have h5 : a j * (x * x + z * z) - z ≤ 0 := by
    by_contra hc
    have := mul_pos ha (lt_of_not_ge hc)
    linarith
  linarith

/-- The aggregate matrix at an admissible physical state is unitary and symmetric. -/
private theorem omit_phys_unitary {N : ℕ} [NeZero N] {c₀ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) :
    physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState (torusHam N v) σ' τ A y E)ᵀ = physCopyState (torusHam N v) σ' τ A y E := by
  have hnn : ∀ x, 0 ≤ physAbsorb σ' τ A x := by
    intro x
    unfold physAbsorb
    rcases hA.marks x with h | h <;> rw [h]
    · simp
    · exact mul_nonneg hA.sigma_pos.le (omit_copyT_pos hA.tau_pos hA.tau_lt A x).le
  exact ⟨scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) hnn E (hA.inv A y),
    scatMatrix_transpose (physHam_symm v σ' A y) _ E 0⟩

/-- At a mark of an admissible state, `a_j = σ t_j > 0`. -/
private theorem omit_absorb_pos {N : ℕ} [NeZero N] {c₀ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    {j : Site N} (hj : σ' j ≠ 0) :
    σ' j = σ ∧ 0 < physAbsorb σ' τ A j := by
  have hσ : σ' j = σ := (hA.marks j).resolve_left hj
  refine ⟨hσ, ?_⟩
  unfold physAbsorb
  rw [hσ]
  exact mul_pos hA.sigma_pos (omit_copyT_pos hA.tau_pos hA.tau_lt A j)

/-- `v_ij ≤ 4 û_ac` for distinct active copies `a` over `i`, `c` over `j`. -/
private theorem omit_markV_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)}
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) {Mk : Finset ι} {p q : CopyIdx ι ncp}
    (hpA : p ∈ activeCopies Mk A) (hqA : q ∈ activeCopies Mk A) (hpq : p ≠ q) :
    markV S p.1 q.1 ≤ 4 * cU (copyMatrix τ A S) p q := by
  obtain ⟨i, o₁⟩ := p
  obtain ⟨j, o₂⟩ := q
  obtain ⟨-, k₁, rfl, h₁⟩ := omit_mem_active hpA
  obtain ⟨-, k₂, rfl, h₂⟩ := omit_mem_active hqA
  have hI := copy_identities (F := ℝ) hS hsym hτ0 hτ1 hncp A 0 h₁ h₂ hpq (hp i)
  have hJ := copy_identities (F := ℝ) hS hsym hτ0 hτ1 hncp A 0 h₂ h₁ (Ne.symm hpq) (hp j)
  dsimp only at hI hJ
  obtain ⟨-, -, -, -, -, hU, hρi, hρi'⟩ := hI
  obtain ⟨-, -, -, -, -, -, hρj, hρj'⟩ := hJ
  dsimp only
  rw [hU, markV]
  have hw : 0 ≤ wQ (scatW S) i j := by
    unfold wQ wAlpha scatW
    positivity
  have hd : 0 < copyRho τ A S i * copyRho τ A S j := mul_pos (by linarith) (by linarith)
  have hd1 : copyRho τ A S i * copyRho τ A S j ≤ 1 := by nlinarith
  have := le_div_self hw hd hd1
  linarith

/-- `Σ_{c active} p_{c.1} g_{c.1} = Σ_i ω_i g_i`. -/
private theorem omit_sum_open (τ : ℝ) (A : Finset (ι × Fin ncp)) (g : ι → ℝ) :
    ∑ c ∈ activeCopies Finset.univ A, copyP τ A c.1 * g c.1 = ∑ i, copyOmega τ A i * g i := by
  rw [activeCopies, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  simp only [Finset.mem_univ, true_and, reduceCtorEq, false_and, exists_false, ite_false,
    zero_add, Option.some.injEq, exists_eq_left']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold copyOmega openCount
  ring

omit [Fintype ι] in
/-- `0 ≤ ω_i ≤ 1` for `0 < τ < 1`. -/
private theorem omit_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn
  have hc : (0 : ℝ) ≤ openCount A i := Nat.cast_nonneg _
  have ht := omit_copyT_pos hτ0 hτ1 A i
  refine ⟨mul_nonneg hc (div_nonneg hβ.le ht.le), ?_⟩
  unfold copyOmega copyP
  rw [← mul_div_assoc, div_le_one ht]
  unfold copyT
  nlinarith

/-- `d̂_a = p_j d_j` for an open ordinary copy `a` over `j` and unitary `S` (41.16). -/
private theorem omit_cRowE_copy {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {j : ι}
    {k : Fin ncp} (hk : (j, k) ∉ A) (X : ι → F) :
    cRowE (copyMatrix τ A S) (fun c => X c.1) (j, some k) = copyP τ A j * rowEn (scatW S) X j := by
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hw : ∀ l, l ≠ j → ∑ o : Option (Fin ncp), ‖copyMatrix τ A S (j, some k) (l, o)‖ ^ 2 =
      copyP τ A j * scatW S j l := by
    intro l hl
    have h := copy_rowEnergy hτ0 hτ1.le hncp hk S (fun m => if m = l then (1 : ℝ) else 0)
    have hjl : j ≠ l := Ne.symm hl
    have hL : ∑ c : CopyIdx ι ncp, ‖copyMatrix τ A S (j, some k) c‖ ^ 2 *
        ((if c.1 = l then (1 : ℝ) else 0) - (if j = l then 1 else 0)) ^ 2 =
        ∑ o : Option (Fin ncp), ‖copyMatrix τ A S (j, some k) (l, o)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
      · simp [hjl]
      · intro m _ hm; simp [hm, hjl]
      · simp
    have hR : copyP τ A j * ∑ m, ‖(S - 1) j m‖ ^ 2 *
        ((if m = l then (1 : ℝ) else 0) - (if j = l then 1 else 0)) ^ 2 =
        copyP τ A j * scatW S j l := by
      rw [Finset.sum_eq_single l]
      · simp [hjl, scatW]
      · intro m _ hm; simp [hm, hjl]
      · simp
    rw [hL, hR] at h
    exact h
  rw [cRowE, ← (variations_le hSh _).1, rowEn, Fintype.sum_prod_type, rowEn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = j
  · subst hl
    simp
  · rw [← mul_assoc, ← hw l hl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hne : ((j, some k) : CopyIdx ι ncp) ≠ (l, o) := by
      intro h; exact hl (congrArg Prod.fst h).symm
    rw [scatW, Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]

/-- Summing over `r` and bounding by `copy_R_bound`: if each summand is at most
`K 1_{v_ij φ_j ≤ 1/8} ϖ_b û_ab m_j |Ŷ_ac|²`, the triple sum is at most `K (8/7) 𝓡`. -/
private theorem omit_triple_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) (a : ι → ℝ) (ℓ : ℝ) (X : ι → F)
    {K : ℝ} (hK : 0 ≤ K) (T : CopyIdx ι ncp → CopyIdx ι ncp → CopyIdx ι ncp → ℝ)
    (hT : ∀ p ∈ activeCopies Mk A, ∀ q ∈ (activeCopies Mk A).erase p,
      ∀ r ∈ ((activeCopies Mk A).erase p).erase q,
        T p q r ≤ K * (if markV S p.1 q.1 * markPhi S a ℓ q.1 ≤ 1 / 8 then
          cAp (copyMatrix τ A S) q * cU (copyMatrix τ A S) p q * markM S a ℓ q.1 *
            vecYsq (copyMatrix τ A S) (fun c => X c.1) p r else 0)) :
    ∑ p ∈ activeCopies Mk A, ∑ q ∈ (activeCopies Mk A).erase p,
        ∑ r ∈ ((activeCopies Mk A).erase p).erase q, T p q r ≤
      K * (8 / 7 * markRR S a ℓ (copyOmega τ A) X) := by
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hR := copy_R_bound hS hsym hτ0 hτ1 hncp A hp Mk a ℓ X
  dsimp only at hR
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR hK)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp' => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  refine (Finset.sum_le_sum fun r hr => hT p hp' q hq r hr).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  split_ifs with hc
  · rw [← Finset.mul_sum, cRowE]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun r _ _ => by unfold vecYsq; positivity
    · exact mul_nonneg (mul_nonneg (omit_cAp_nonneg hSh q) (omit_cU_nonneg hSh p q))
        (sq_nonneg _)
  · simp

/-- `|μ_b|² ≤ 4 C² m_j` for the closing copy `b` over the mark `j`, at an admissible state,
`ξ ∈ (0, 1]`, from the deleted-arc bound `|μ| ≤ C min(1, 1/(A_*|G_jj|))`. -/
private theorem omit_mean_sq {χ : ℝ → ℝ} {c₀ Cμ : ℝ} (hCμ : 0 < Cμ)
    (hd : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ c₀ → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cμ * min 1 (1 / (A * ‖G‖)))
    {N : ℕ} [NeZero N] {v σ' : Site N → ℝ} {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)}
    (hA : PhysAdm c₀ v σ' σ τ E Astar A) (y : Site N × Fin ncp → ℝ) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1) {q : CopyIdx (Site N) ncp}
    (hq : q ∈ activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A) :
    ‖closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
        (copyMatrix τ A (physCopyState (torusHam N v) σ' τ A y E) q q)‖ ^ 2 ≤
      4 * Cμ ^ 2 * markM (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A)
        (ξ * Astar) q.1 := by
  obtain ⟨j, o⟩ := q
  obtain ⟨hjM, k, rfl, hk⟩ := omit_mem_active hq
  have hj : σ' j ≠ 0 := by simpa using hjM
  dsimp only
  set S := physCopyState (torusHam N v) σ' τ A y E with hSdef
  set a := physAbsorb σ' τ A with hadef
  set β := copyBeta τ ncp with hβdef
  set g := markG S a j with hgdef
  have hSu := (omit_phys_unitary hA y).1
  obtain ⟨hσj, haj⟩ := omit_absorb_pos hA hj
  replace haj : 0 < a j := haj
  have hσ := hA.sigma_pos
  have hAs := hA.astar_pos
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hA.ncp_pos
  have hβ : 0 < β := div_pos (by linarith [hA.tau_lt]) hn
  have ht := omit_copyT_pos hA.tau_pos hA.tau_lt A j
  have hgim : a j * ‖g‖ ^ 2 ≤ g.im := omit_markG_im hSu haj
  have hpj := hA.small_p j
  have hβt : β ≤ copyT τ A j := by
    have h1 : β / copyT τ A j ≤ 1 / 32 := hpj
    rw [div_le_iff₀ ht] at h1
    linarith
  have hsjj : (S - 1) j j = 2 * Complex.I * (a j : ℂ) * g := by
    have ha' : (a j : ℂ) ≠ 0 := by exact_mod_cast haj.ne'
    rw [hgdef, markG]
    field_simp
  have hpa : copyP τ A j * a j = β * σ := by
    rw [hadef, physAbsorb, hσj, copyP, hβdef]
    field_simp
  have hss : copyMatrix τ A S (j, some k) (j, some k) =
      1 + 2 * Complex.I * ((β : ℝ) : ℂ) * ((σ : ℂ) * g) := by
    rw [copyMatrix_self hA.tau_pos hA.tau_lt.le hA.ncp_pos hk S, hsjj]
    have hc : ((copyP τ A j : ℝ) : ℂ) * ((a j : ℝ) : ℂ) = ((β : ℝ) : ℂ) * (σ : ℂ) := by
      exact_mod_cast hpa
    linear_combination (2 * Complex.I * g) * hc
  have hnG : ‖(σ : ℂ) * g‖ = σ * ‖g‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
  have hiG : ((σ : ℂ) * g).im = σ * g.im := Complex.im_ofReal_mul σ g
  have hG : β * ‖(σ : ℂ) * g‖ ^ 2 ≤ ((σ : ℂ) * g).im := by
    rw [hnG, hiG]
    have haj' : a j = σ * copyT τ A j := by rw [hadef, physAbsorb, hσj]
    rw [haj'] at hgim
    have hg2 : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
    have h1 : β * (σ * ‖g‖) ^ 2 = σ * (σ * β * ‖g‖ ^ 2) := by ring
    have h2 : σ * β * ‖g‖ ^ 2 ≤ σ * copyT τ A j * ‖g‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hβt hσ.le
      exact mul_le_mul_of_nonneg_right this hg2
    rw [h1]
    exact mul_le_mul_of_nonneg_left (h2.trans hgim) hσ.le
  have hratio : β / (Astar / σ) ≤ c₀ := hA.ratio
  have hμ := hd β (Astar / σ) hβ (div_pos hAs hσ) hratio ((σ : ℂ) * g) hG
  rw [← hss] at hμ
  have hx : Astar / σ * ‖(σ : ℂ) * g‖ = Astar * ‖g‖ := by
    rw [hnG]; field_simp
  rw [hx] at hμ
  -- `m_j = |i + ℓ G_jj|⁻²` with `1 ≤ |i + ℓ G_jj| ≤ 1 + A_*|G_jj|`
  set n := ‖Complex.I + ((ξ * Astar : ℝ) : ℂ) * g‖ with hndef
  have him0 : 0 ≤ g.im := le_trans (mul_nonneg haj.le (sq_nonneg _)) hgim
  have hn1 : 1 ≤ n := by
    have := omit_markF_ge S a (ξ * Astar) j
    have : 0 ≤ ξ * Astar * g.im := mul_nonneg (mul_nonneg hξ0.le hAs.le) him0
    linarith
  have hn2 : n ≤ 1 + Astar * ‖g‖ := by
    have h := norm_add_le Complex.I (((ξ * Astar : ℝ) : ℂ) * g)
    rw [Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg hξ0.le hAs.le)] at h
    have : ξ * Astar * ‖g‖ ≤ Astar * ‖g‖ := by
      have := mul_le_mul_of_nonneg_right hξ1 (mul_nonneg hAs.le (norm_nonneg g))
      linarith
    linarith
  have hmin : min 1 (1 / (Astar * ‖g‖)) * n ≤ 2 := by
    set x := Astar * ‖g‖ with hxdef
    have hx0 : 0 ≤ x := mul_nonneg hAs.le (norm_nonneg g)
    by_cases hx1 : x ≤ 1
    · have := min_le_left (1 : ℝ) (1 / x)
      have h0 : 0 ≤ min 1 (1 / x) := le_min zero_le_one (by positivity)
      nlinarith
    · replace hx1 := lt_of_not_ge hx1
      have hxpos : 0 < x := by linarith
      have h1 := min_le_right (1 : ℝ) (1 / x)
      have h0 : 0 ≤ min 1 (1 / x) := le_min zero_le_one (by positivity)
      have h2 : 1 / x * (1 + x) ≤ 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hxpos]; linarith
      calc min 1 (1 / x) * n ≤ 1 / x * n := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ 1 / x * (1 + x) := mul_le_mul_of_nonneg_left hn2 (by positivity)
        _ ≤ 2 := h2
  have hμn : ‖closeMean (shiftLaw χ (Astar / σ) β.toNNReal) β
      (copyMatrix τ A S (j, some k) (j, some k))‖ * n ≤ 2 * Cμ := by
    have h := mul_le_mul_of_nonneg_right hμ (by linarith : (0 : ℝ) ≤ n)
    calc _ ≤ Cμ * min 1 (1 / (Astar * ‖g‖)) * n := h
      _ = Cμ * (min 1 (1 / (Astar * ‖g‖)) * n) := by ring
      _ ≤ Cμ * 2 := mul_le_mul_of_nonneg_left hmin hCμ.le
      _ = 2 * Cμ := by ring
  have hmM : markM S a (ξ * Astar) j = (n⁻¹) ^ 2 := by
    rw [markM, markF, norm_inv]
  rw [hmM]
  set μn := ‖closeMean (shiftLaw χ (Astar / σ) β.toNNReal) β
      (copyMatrix τ A S (j, some k) (j, some k))‖
  have hnpos : 0 < n := by linarith
  have e : μn = μn * n * n⁻¹ := by field_simp
  rw [e, mul_pow]
  have hμ0 : 0 ≤ μn * n := mul_nonneg (norm_nonneg _) hnpos.le
  calc (μn * n) ^ 2 * (n⁻¹) ^ 2 ≤ (2 * Cμ) ^ 2 * (n⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ0 hμn 2) (sq_nonneg _)
    _ = 4 * Cμ ^ 2 * (n⁻¹) ^ 2 := by ring

/-- The law `ν` of (37.3) has finite total mass. -/
private theorem omit_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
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
private theorem omit_gamma_measurable (s : ℂ) (β : ℝ) :
    Measurable fun y : ℝ => closeGamma s (closePhase β y) := by
  unfold closeGamma closePhase
  fun_prop

/-- `‖γ(z)‖ ≤ 1/(1 − |s|)` on the unit circle. -/
private theorem omit_gamma_norm_le {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma s z‖ ≤ 1 / (1 - ‖s‖) := by
  have h1 : 1 - ‖s‖ ≤ ‖1 - s * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (s * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le (by linarith) h1

/-- `ϖ > 0` for `‖s‖ < 1`. -/
private theorem omit_aperture_pos {s : ℂ} (hs : ‖s‖ < 1) : 0 < closeAperture s := by
  rw [closeAperture]; nlinarith [norm_nonneg s]

/-- `‖U‖ = ϖ ‖γ‖` for `‖s‖ < 1`. -/
private theorem omit_norm_U {s : ℂ} (hs : ‖s‖ < 1) (z : ℂ) :
    ‖closeU s z‖ = closeAperture s * ‖closeGamma s z‖ := by
  rw [closeU, norm_mul, Complex.norm_real, Real.norm_of_nonneg (omit_aperture_pos hs).le]

end OmittedAux

section Omitted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- §41.2.3: the triple `(p, q, r)` of copies, closing copy `q` at the
mark `j = q.1`, is retained: `w ≤ 1/32` and `A_*|G_jj| ≥ B₀`, or `w > 1/32` and (41.20),
with `w = û_pq + û_qr`. -/
def linkKept (S : Matrix ι ι ℂ) (a : ι → ℝ) (Sh : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ)
    (Astar B₀ H : ℝ) (p q r : CopyIdx ι ncp) : Prop :=
  (cU Sh p q + cU Sh q r ≤ 1 / 32 ∧ B₀ ≤ Astar * ‖markG S a q.1‖) ∨
    (1 / 32 < cU Sh p q + cU Sh q r ∧
      (B₀ ≤ Astar * ‖markG S a q.1‖ ∨
        H ≤ (cU Sh p q + cU Sh q r) * Astar * (markG S a q.1).im))

/-- (41.19): `∫_I |U|ⁿ dν ≤ C ϖ rⁿ⁻¹` for every measurable `I ⊆ {|U| ≤ r}` and every
real `n ≥ 2`. -/
theorem window_moments {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ →
      ∀ s : ℂ, ‖s‖ < 1 → ∀ r : ℝ, 0 < r → ∀ I : Set ℝ, MeasurableSet I →
        I ⊆ {y | ‖closeU s (closePhase β y)‖ ≤ r} → ∀ n : ℝ, 2 ≤ n →
          ∫ y in I, ‖closeU s (closePhase β y)‖ ^ n ∂(shiftLaw χ Λ β.toNNReal) ≤
            C * closeAperture s * r ^ (n - 1) := by
  obtain ⟨c₀, C, hc₀, hC, hmom⟩ := angular_moments hχ
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  intro β Λ hβ hΛ hβΛ s hs r hr I hI hIsub n hn
  have := omit_shiftLaw_finite χ Λ β.toNNReal
  have h2 := ((hmom β Λ hβ hΛ hβΛ s hs).1 r hr).2.1
  have hϖ := omit_aperture_pos hs
  set ν := shiftLaw χ Λ β.toNNReal
  set u : ℝ → ℝ := fun y => closeAperture s * ‖closeGamma s (closePhase β y)‖ with hudef
  have hu0 : ∀ y, 0 ≤ u y := fun y => mul_nonneg hϖ.le (norm_nonneg _)
  have hum : Measurable u := measurable_const.mul (omit_gamma_measurable s β).norm
  have hW : MeasurableSet {y | u y ≤ r} := measurableSet_le hum measurable_const
  have hIsub' : ∀ y ∈ I, u y ≤ r := fun y hy => by
    have := hIsub hy
    simp only [Set.mem_ofPred_eq, omit_norm_U hs] at this
    exact this
  have hgoal : ∫ y in I, ‖closeU s (closePhase β y)‖ ^ n ∂ν =
      ∫ y, I.indicator (fun y => u y ^ n) y ∂ν := by
    rw [integral_indicator hI]
    simp only [omit_norm_U hs, hudef]
  rw [hgoal]
  have hint : Integrable (fun y => r ^ (n - 2) *
      Set.indicator {y | u y ≤ r} (fun y => u y ^ 2) y) ν := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound ((hum.pow_const 2).indicator hW).aestronglyMeasurable (r ^ 2)
      (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ {y | u y ≤ r}
    · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hu0 y) hy 2
    · rw [Set.indicator_of_notMem hy, norm_zero]; positivity
  have hrp : 0 ≤ r ^ (n - 2) := Real.rpow_nonneg hr.le _
  have hle : ∫ y, I.indicator (fun y => u y ^ n) y ∂ν ≤
      ∫ y, r ^ (n - 2) * Set.indicator {y | u y ≤ r} (fun y => u y ^ 2) y ∂ν := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hint (ae_of_all _ fun y => ?_)
    · simp only [Pi.zero_apply]
      exact Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (hu0 y) _) y
    · dsimp only
      by_cases hy : y ∈ I
      · have hyr := hIsub' y hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y | u y ≤ r} from hyr)]
        rcases (hu0 y).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith)]
          positivity
        · have e : u y ^ n = u y ^ (n - 2) * u y ^ (2 : ℝ) := by
            rw [← Real.rpow_add hpos]; ring_nf
          rw [e, Real.rpow_two]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hu0 y) hyr (by linarith)) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg hrp (Set.indicator_nonneg (fun y _ => sq_nonneg _) y)
  refine hle.trans ?_
  rw [integral_const_mul]
  have e : r ^ (n - 1) = r ^ (n - 2) * r := by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  rw [e]
  have h2' : ∫ y, Set.indicator {y | u y ≤ r} (fun y => u y ^ 2) y ∂ν ≤
      C * closeAperture s * r := h2
  calc r ^ (n - 2) * ∫ y, Set.indicator {y | u y ≤ r} (fun y => u y ^ 2) y ∂ν
      ≤ r ^ (n - 2) * (C * closeAperture s * r) := mul_le_mul_of_nonneg_left h2' hrp
    _ = C * closeAperture s * (r ^ (n - 2) * r) := by ring

/-- §41.2.3: `ν(|U| > v) ≤ Cϖ/v` and
`|𝖤[U 1_{|U| ≤ v}]| + |𝖤[U 1_{|U| > v}]| ≤ 2Cϖ`. -/
theorem window_tail {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ →
      ∀ s : ℂ, ‖s‖ < 1 → ∀ v : ℝ, 0 < v →
        (shiftLaw χ Λ β.toNNReal).real {y | v < ‖closeU s (closePhase β y)‖} ≤
            C * closeAperture s / v ∧
          ‖∫ y, Set.indicator {y | ‖closeU s (closePhase β y)‖ ≤ v}
              (fun y => closeU s (closePhase β y)) y ∂(shiftLaw χ Λ β.toNNReal)‖ ≤
            C * closeAperture s ∧
          ‖∫ y, Set.indicator {y | v < ‖closeU s (closePhase β y)‖}
              (fun y => closeU s (closePhase β y)) y ∂(shiftLaw χ Λ β.toNNReal)‖ ≤
            2 * C * closeAperture s := by
  obtain ⟨c₀, C, hc₀, hC, hmom⟩ := angular_moments hχ
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  intro β Λ hβ hΛ hβΛ s hs v hv
  have := omit_shiftLaw_finite χ Λ β.toNNReal
  obtain ⟨h1, hmean, -, -⟩ := hmom β Λ hβ hΛ hβΛ s hs
  obtain ⟨ht, -, hE⟩ := h1 v hv
  have hϖ := omit_aperture_pos hs
  simp only [omit_norm_U hs]
  refine ⟨ht, hE, ?_⟩
  set ν := shiftLaw χ Λ β.toNNReal
  set U : ℝ → ℂ := fun y => closeU s (closePhase β y) with hUdef
  have hUm : Measurable U := by
    simp only [hUdef, closeU]
    exact measurable_const.mul (omit_gamma_measurable s β)
  have hUi : Integrable U ν := by
    refine Integrable.of_bound hUm.aestronglyMeasurable (closeAperture s * (1 / (1 - ‖s‖)))
      (ae_of_all _ fun y => ?_)
    simp only [hUdef]
    rw [omit_norm_U hs]
    exact mul_le_mul_of_nonneg_left (omit_gamma_norm_le hs (norm_closePhase hβ y)) hϖ.le
  have hset : MeasurableSet {y | closeAperture s * ‖closeGamma s (closePhase β y)‖ ≤ v} :=
    measurableSet_le (measurable_const.mul (omit_gamma_measurable s β).norm) measurable_const
  have hsplit : (fun y => Set.indicator
      {y | v < closeAperture s * ‖closeGamma s (closePhase β y)‖} U y) =
      fun y => U y - Set.indicator
        {y | closeAperture s * ‖closeGamma s (closePhase β y)‖ ≤ v} U y := by
    funext y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h1 h2 h2
    · linarith
    · rw [sub_zero]
    · rw [sub_self]
    · linarith
  have hEU : ∫ y, U y ∂ν = (closeAperture s : ℂ) * closeMean ν β s := by
    have hne : ¬ ‖s‖ = 1 := hs.ne
    simp only [hUdef, closeU, closeMean, hne, ↓reduceIte]
    exact integral_const_mul _ _
  change ‖∫ y, Set.indicator {y | v < closeAperture s * ‖closeGamma s (closePhase β y)‖} U y
    ∂ν‖ ≤ 2 * C * closeAperture s
  rw [hsplit, integral_sub hUi (hUi.indicator hset), hEU]
  have hE' : ‖∫ y, Set.indicator {y | closeAperture s * ‖closeGamma s (closePhase β y)‖ ≤ v}
      U y ∂ν‖ ≤ C * closeAperture s := hE
  calc ‖(closeAperture s : ℂ) * closeMean ν β s -
        ∫ y, Set.indicator {y | closeAperture s * ‖closeGamma s (closePhase β y)‖ ≤ v} U y ∂ν‖
      ≤ ‖(closeAperture s : ℂ) * closeMean ν β s‖ +
        ‖∫ y, Set.indicator {y | closeAperture s * ‖closeGamma s (closePhase β y)‖ ≤ v}
          U y ∂ν‖ := norm_sub_le _ _
    _ ≤ closeAperture s * C + C * closeAperture s := by
        refine add_le_add ?_ hE'
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
        exact mul_le_mul_of_nonneg_left hmean hϖ.le
    _ = 2 * C * closeAperture s := by ring

omit [Fintype ι] in
/-- `m_j ≥ 1/4` when `ℓ|G_jj| ≤ 1` and `Im G_jj ≥ 0` (irregular marks, §41.2.2). -/
theorem irregular_markM (S : Matrix ι ι ℂ) (a : ι → ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j : ι)
    (him : 0 ≤ (markG S a j).im) (hreg : ℓ * ‖markG S a j‖ ≤ 1) : 1 / 4 ≤ markM S a ℓ j := by
  have hle : ‖Complex.I + (ℓ : ℂ) * markG S a j‖ ≤ 2 := by
    calc ‖Complex.I + (ℓ : ℂ) * markG S a j‖ ≤ ‖Complex.I‖ + ‖(ℓ : ℂ) * markG S a j‖ :=
          norm_add_le _ _
      _ = 1 + ℓ * ‖markG S a j‖ := by
          rw [Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ]
      _ ≤ 2 := by linarith
  have hge : 1 ≤ ‖Complex.I + (ℓ : ℂ) * markG S a j‖ := by
    have h := Complex.abs_im_le_norm (Complex.I + (ℓ : ℂ) * markG S a j)
    have him' : (Complex.I + (ℓ : ℂ) * markG S a j).im = 1 + ℓ * (markG S a j).im := by
      simp
    rw [him', abs_of_nonneg (by positivity)] at h
    nlinarith [mul_nonneg hℓ him]
  unfold markM markF
  rw [norm_inv, inv_pow]
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  nlinarith

open Classical in
/-- (41.22): at an admissible state, with `ξB₀ ≤ 1` and `32ξH ≤ 1`, the omitted
triples carry `Σ ϖ_b uv/(1 + w) |Ŷ_ac|² ≤ (32/7) 𝓡`. -/
theorem omitted_triples {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) {B₀ H ξ : ℝ} (hξ : 0 < ξ) (hξB : ξ * B₀ ≤ 1)
    (hξH : 32 * ξ * H ≤ 1) (X : Site N → F) :
    let S := physCopyState (torusHam N v) σ' τ A y E
    let a := physAbsorb σ' τ A
    let Sh := copyMatrix τ A S
    let Xh : CopyIdx (Site N) ncp → F := fun c => X c.1
    let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
    ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q,
        (if linkKept S a Sh Astar B₀ H p q r then 0 else
          cAp Sh q * (cU Sh p q * cU Sh q r / (1 + cU Sh p q + cU Sh q r)) *
            vecYsq Sh Xh p r) ≤
      32 / 7 * markRR S a (ξ * Astar) (copyOmega τ A) X := by
  dsimp only
  obtain ⟨hSu, hSs⟩ := omit_phys_unitary hA y
  set S := physCopyState (torusHam N v) σ' τ A y E with hSdef
  set a := physAbsorb σ' τ A with hadef
  set Sh := copyMatrix τ A S with hShdef
  set 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A with h𝒜
  have hSh : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hA.tau_pos hA.tau_lt.le hA.ncp_pos A hSu
  have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ.le hA.astar_pos.le
  calc _ ≤ 4 * (8 / 7 * markRR S a (ξ * Astar) (copyOmega τ A) X) :=
        omit_triple_le hSu hSs hA.tau_pos hA.tau_lt hA.ncp_pos A hA.small_p _ a (ξ * Astar) X
          (by norm_num) _ ?_
    _ = 32 / 7 * markRR S a (ξ * Astar) (copyOmega τ A) X := by ring
  intro p hp q hq r hr
  obtain ⟨hqp, hqA⟩ := Finset.mem_erase.mp hq
  have hj : σ' q.1 ≠ 0 := by
    obtain ⟨j, o⟩ := q
    simpa using (omit_mem_active hqA).1
  obtain ⟨-, haj⟩ := omit_absorb_pos hA hj
  have hgim := omit_markG_im hSu haj
  have him0 : 0 ≤ (markG S a q.1).im := le_trans (mul_nonneg haj.le (sq_nonneg _)) hgim
  have hu := omit_cU_nonneg hSh p q
  have hv := omit_cU_nonneg hSh q r
  have hϖ := omit_cAp_nonneg hSh q
  have hY : 0 ≤ vecYsq Sh (fun c => X c.1) p r := by unfold vecYsq; positivity
  have hm0 : 0 ≤ markM S a (ξ * Astar) q.1 := sq_nonneg _
  have hV := omit_markV_le hSu hSs hA.tau_pos hA.tau_lt hA.ncp_pos hA.small_p hp hqA
    (Ne.symm hqp)
  obtain ⟨hφ0, hφ1, hφ2⟩ := omit_markPhi S a hℓ q.1 him0
  have hrhs0 : 0 ≤ (if markV S p.1 q.1 * markPhi S a (ξ * Astar) q.1 ≤ 1 / 8 then
      cAp Sh q * cU Sh p q * markM S a (ξ * Astar) q.1 * vecYsq Sh (fun c => X c.1) p r
      else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hϖ hu) hm0) hY
    · exact le_rfl
  by_cases hk : linkKept S a Sh Astar B₀ H p q r
  · simp only [hk, ↓reduceIte]
    exact mul_nonneg (by norm_num) hrhs0
  simp only [hk, ↓reduceIte]
  simp only [linkKept, not_or, not_and, not_le] at hk
  obtain ⟨hk1, hk2⟩ := hk
  -- the mark is irregular, so `m_j ≥ 1/4`
  have hirr : Astar * ‖markG S a q.1‖ < B₀ := by
    by_cases hw : cU Sh p q + cU Sh q r ≤ 1 / 32
    · exact hk1 hw
    · exact (hk2 (lt_of_not_ge hw)).1
  have hm : 1 / 4 ≤ markM S a (ξ * Astar) q.1 := by
    refine irregular_markM S a hℓ q.1 him0 ?_
    have := mul_lt_mul_of_pos_left hirr hξ
    nlinarith
  -- the link condition `v_ij φ_j ≤ 1/8`
  have hcond : markV S p.1 q.1 * markPhi S a (ξ * Astar) q.1 ≤ 1 / 8 := by
    have hVφ : markV S p.1 q.1 * markPhi S a (ξ * Astar) q.1 ≤
        4 * cU Sh p q * markPhi S a (ξ * Astar) q.1 := mul_le_mul_of_nonneg_right hV hφ0
    by_cases hw : cU Sh p q + cU Sh q r ≤ 1 / 32
    · have : 4 * cU Sh p q * markPhi S a (ξ * Astar) q.1 ≤ 4 * cU Sh p q * 1 :=
        mul_le_mul_of_nonneg_left hφ2 (by linarith)
      linarith
    · have hH := (hk2 (lt_of_not_ge hw)).2
      have h1 : 4 * cU Sh p q * markPhi S a (ξ * Astar) q.1 ≤
          4 * cU Sh p q * (ξ * Astar * (markG S a q.1).im) :=
        mul_le_mul_of_nonneg_left hφ1 (by linarith)
      have h2 : 4 * cU Sh p q * (ξ * Astar * (markG S a q.1).im) ≤
          4 * ξ * ((cU Sh p q + cU Sh q r) * Astar * (markG S a q.1).im) := by
        have hx : 0 ≤ Astar * (markG S a q.1).im := mul_nonneg hA.astar_pos.le him0
        have := mul_le_mul_of_nonneg_right (by linarith : cU Sh p q ≤ cU Sh p q + cU Sh q r)
          (mul_nonneg hξ.le hx)
        nlinarith
      have h3 : 4 * ξ * ((cU Sh p q + cU Sh q r) * Astar * (markG S a q.1).im) ≤ 4 * ξ * H :=
        mul_le_mul_of_nonneg_left hH.le (by linarith)
      linarith
  simp only [hcond, ↓reduceIte]
  have hfrac : cU Sh p q * cU Sh q r / (1 + cU Sh p q + cU Sh q r) ≤ cU Sh p q := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc cAp Sh q * (cU Sh p q * cU Sh q r / (1 + cU Sh p q + cU Sh q r)) *
        vecYsq Sh (fun c => X c.1) p r
      ≤ cAp Sh q * cU Sh p q * vecYsq Sh (fun c => X c.1) p r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hϖ) hY
    _ ≤ cAp Sh q * cU Sh p q * (4 * markM S a (ξ * Astar) q.1) *
        vecYsq Sh (fun c => X c.1) p r := by
        refine mul_le_mul_of_nonneg_right ?_ hY
        have h41 : 1 ≤ 4 * markM S a (ξ * Astar) q.1 := by linarith
        have := mul_le_mul_of_nonneg_left h41 (mul_nonneg hϖ hu)
        linarith
    _ = 4 * (cAp Sh q * cU Sh p q * markM S a (ξ * Astar) q.1 *
        vecYsq Sh (fun c => X c.1) p r) := by ring

/-- (41.23): at admissible states, for `ξ ∈ (0, 1]`,
`Σ_{w ≤ 1/32} ϖ_b √(uv) |μ_b|² |Ŷ_ac|² ≤ C 𝓡`. -/
theorem small_link_mean {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
    ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ) (σ τ E Astar : ℝ)
      (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (X : Site N → F),
      PhysAdm c₀ v σ' σ τ E Astar A →
      let S := physCopyState (torusHam N v) σ' τ A y E
      let a := physAbsorb σ' τ A
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx (Site N) ncp → F := fun c => X c.1
      let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
      let ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
      ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q,
          (if cU Sh p q + cU Sh q r ≤ 1 / 32 then
            cAp Sh q * Real.sqrt (cU Sh p q * cU Sh q r) *
              ‖closeMean ν (copyBeta τ ncp) (Sh q q)‖ ^ 2 * vecYsq Sh Xh p r else 0) ≤
        C * markRR S a (ξ * Astar) (copyOmega τ A) X := by
  obtain ⟨cd, Cμ, hcd, hCμ, hd⟩ := deleted_arc hχ
  refine ⟨cd, 32 / 7 * Cμ ^ 2, hcd, by positivity, ?_⟩
  intro ξ hξ0 hξ1 N _ ncp v σ' σ τ E Astar A y X hA
  dsimp only
  obtain ⟨hSu, hSs⟩ := omit_phys_unitary hA y
  set S := physCopyState (torusHam N v) σ' τ A y E with hSdef
  set a := physAbsorb σ' τ A with hadef
  set Sh := copyMatrix τ A S with hShdef
  set 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A with h𝒜
  set ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal with hν
  set ℓ := ξ * Astar with hℓdef
  set R := markRR S a ℓ (copyOmega τ A) X with hR
  have hSh : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hA.tau_pos hA.tau_lt.le hA.ncp_pos A hSu
  have hShs : Shᵀ = Sh := copyMatrix_transpose τ A hSs
  have hℓ : 0 ≤ ℓ := mul_nonneg hξ0.le hA.astar_pos.le
  set Y : CopyIdx (Site N) ncp → CopyIdx (Site N) ncp → ℝ :=
    fun p r => vecYsq Sh (fun c => X c.1) p r with hYdef
  set m : CopyIdx (Site N) ncp → ℝ := fun q => markM S a ℓ q.1 with hmdef
  -- facts at an active closing copy `q`
  have hfacts : ∀ q ∈ 𝒜, 0 ≤ m q ∧ ‖closeMean ν (copyBeta τ ncp) (Sh q q)‖ ^ 2 ≤
      4 * Cμ ^ 2 * m q ∧ 0 ≤ markPhi S a ℓ q.1 ∧ markPhi S a ℓ q.1 ≤ 1 := by
    intro q hq
    have hj : σ' q.1 ≠ 0 := by
      obtain ⟨j, o⟩ := q
      simpa using (omit_mem_active hq).1
    obtain ⟨-, haj⟩ := omit_absorb_pos hA hj
    have him0 : 0 ≤ (markG S a q.1).im :=
      le_trans (mul_nonneg haj.le (sq_nonneg _)) (omit_markG_im hSu haj)
    obtain ⟨hφ0, -, hφ2⟩ := omit_markPhi S a hℓ q.1 him0
    exact ⟨sq_nonneg _, omit_mean_sq hCμ hd hA y hξ0 hξ1 hq, hφ0, hφ2⟩
  -- the link condition from `û_pq ≤ 1/32`
  have hcond : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜, p ≠ q → cU Sh p q ≤ 1 / 32 →
      markV S p.1 q.1 * markPhi S a ℓ q.1 ≤ 1 / 8 := by
    intro p hp q hq hpq hu
    have hV := omit_markV_le hSu hSs hA.tau_pos hA.tau_lt hA.ncp_pos hA.small_p hp hq hpq
    obtain ⟨-, -, hφ0, hφ2⟩ := hfacts q hq
    have h1 : markV S p.1 q.1 * markPhi S a ℓ q.1 ≤ 4 * cU Sh p q * markPhi S a ℓ q.1 :=
      mul_le_mul_of_nonneg_right hV hφ0
    have h2 : 4 * cU Sh p q * markPhi S a ℓ q.1 ≤ 4 * cU Sh p q * 1 :=
      mul_le_mul_of_nonneg_left hφ2 (by linarith [omit_cU_nonneg hSh p q])
    linarith
  have hnn : ∀ p q r, 0 ≤ cAp Sh q * cU Sh p q * m q * Y p r := fun p q r =>
    mul_nonneg (mul_nonneg (mul_nonneg (omit_cAp_nonneg hSh q) (omit_cU_nonneg hSh p q))
      (sq_nonneg _)) (by simp only [hYdef]; unfold vecYsq; positivity)
  set U1 : CopyIdx (Site N) ncp → CopyIdx (Site N) ncp → CopyIdx (Site N) ncp → ℝ :=
    fun p q r => if cU Sh p q + cU Sh q r ≤ 1 / 32 then cAp Sh q * cU Sh p q * m q * Y p r
      else 0 with hU1
  set U2 : CopyIdx (Site N) ncp → CopyIdx (Site N) ncp → CopyIdx (Site N) ncp → ℝ :=
    fun p q r => if cU Sh p q + cU Sh q r ≤ 1 / 32 then cAp Sh q * cU Sh q r * m q * Y p r
      else 0 with hU2
  have hpt : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜.erase p, ∀ r ∈ (𝒜.erase p).erase q,
      (if cU Sh p q + cU Sh q r ≤ 1 / 32 then
        cAp Sh q * Real.sqrt (cU Sh p q * cU Sh q r) *
          ‖closeMean ν (copyBeta τ ncp) (Sh q q)‖ ^ 2 * Y p r else 0) ≤
        2 * Cμ ^ 2 * U1 p q r + 2 * Cμ ^ 2 * U2 p q r := by
    intro p _ q hq r _
    have hqA := (Finset.mem_erase.mp hq).2
    obtain ⟨hm0, hμ, -, -⟩ := hfacts q hqA
    simp only [hU1, hU2]
    split_ifs with hw
    · have hu := omit_cU_nonneg hSh p q
      have hv := omit_cU_nonneg hSh q r
      have hϖ := omit_cAp_nonneg hSh q
      have hY : 0 ≤ Y p r := by simp only [hYdef]; unfold vecYsq; positivity
      have hsq : Real.sqrt (cU Sh p q * cU Sh q r) ≤ (cU Sh p q + cU Sh q r) / 2 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [sq_nonneg (cU Sh p q - cU Sh q r)]
      have hsq0 := Real.sqrt_nonneg (cU Sh p q * cU Sh q r)
      calc cAp Sh q * Real.sqrt (cU Sh p q * cU Sh q r) *
            ‖closeMean ν (copyBeta τ ncp) (Sh q q)‖ ^ 2 * Y p r
          ≤ cAp Sh q * ((cU Sh p q + cU Sh q r) / 2) * (4 * Cμ ^ 2 * m q) * Y p r := by
            refine mul_le_mul_of_nonneg_right ?_ hY
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hϖ) hμ (sq_nonneg _)
              (mul_nonneg hϖ (by linarith))
        _ = 2 * Cμ ^ 2 * (cAp Sh q * cU Sh p q * m q * Y p r) +
            2 * Cμ ^ 2 * (cAp Sh q * cU Sh q r * m q * Y p r) := by ring
    · simp
  have hsum1 : ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q, U1 p q r ≤
      1 * (8 / 7 * R) := by
    refine omit_triple_le hSu hSs hA.tau_pos hA.tau_lt hA.ncp_pos A hA.small_p _ a ℓ X
      zero_le_one U1 ?_
    intro p hp q hq r _
    obtain ⟨hqp, hqA⟩ := Finset.mem_erase.mp hq
    simp only [hU1, one_mul]
    by_cases hw : cU Sh p q + cU Sh q r ≤ 1 / 32
    · have hc := hcond p hp q hqA (Ne.symm hqp) (by linarith [omit_cU_nonneg hSh q r])
      simp only [hw, hc, ↓reduceIte]
      exact le_rfl
    · simp only [hw, ↓reduceIte]
      split_ifs
      · exact hnn p q r
      · exact le_rfl
  have hsum2 : ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q, U2 p q r ≤
      1 * (8 / 7 * R) := by
    rw [omit_sum_swap]
    refine omit_triple_le hSu hSs hA.tau_pos hA.tau_lt hA.ncp_pos A hA.small_p _ a ℓ X
      zero_le_one (fun p q r => U2 r q p) ?_
    intro p hp q hq r _
    obtain ⟨hqp, hqA⟩ := Finset.mem_erase.mp hq
    have hc' := omit_cU_comm hShs q p
    have hYc : Y r p = Y p r := omit_vecYsq_comm _ _ r p
    simp only [hU2, one_mul, hc', hYc]
    by_cases hw : cU Sh r q + cU Sh p q ≤ 1 / 32
    · have hc := hcond p hp q hqA (Ne.symm hqp) (by linarith [omit_cU_nonneg hSh r q])
      simp only [hw, hc, ↓reduceIte]
      exact le_rfl
    · simp only [hw, ↓reduceIte]
      split_ifs
      · exact hnn p q r
      · exact le_rfl
  calc _ ≤ ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q,
        (2 * Cμ ^ 2 * U1 p q r + 2 * Cμ ^ 2 * U2 p q r) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
          Finset.sum_le_sum fun r hr => hpt p hp q hq r hr
    _ = 2 * Cμ ^ 2 * (∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q, U1 p q r) +
        2 * Cμ ^ 2 * (∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q, U2 p q r) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * Cμ ^ 2 * (1 * (8 / 7 * R)) + 2 * Cμ ^ 2 * (1 * (8 / 7 * R)) := by
        have hC2 : 0 ≤ 2 * Cμ ^ 2 := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hC2)
          (mul_le_mul_of_nonneg_left hsum2 hC2)
    _ = 32 / 7 * Cμ ^ 2 * R := by ring

/-- §41.2.4: at admissible states, for `ξ ∈ (0, 1]`,
`Σ_b |μ_b|² d̂_b ≤ C 𝓗`. -/
theorem small_link_rowE {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
    ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ) (σ τ E Astar : ℝ)
      (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (X : Site N → F),
      PhysAdm c₀ v σ' σ τ E Astar A →
      let S := physCopyState (torusHam N v) σ' τ A y E
      let a := physAbsorb σ' τ A
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx (Site N) ncp → F := fun c => X c.1
      let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
      let ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
      ∑ q ∈ 𝒜, ‖closeMean ν (copyBeta τ ncp) (Sh q q)‖ ^ 2 * cRowE Sh Xh q ≤
        C * markHH S a (ξ * Astar) X := by
  obtain ⟨cd, Cμ, hcd, hCμ, hd⟩ := deleted_arc hχ
  refine ⟨cd, 4 * Cμ ^ 2, hcd, by positivity, ?_⟩
  intro ξ hξ0 hξ1 N _ ncp v σ' σ τ E Astar A y X hA
  dsimp only
  obtain ⟨hSu, -⟩ := omit_phys_unitary hA y
  set S := physCopyState (torusHam N v) σ' τ A y E with hSdef
  set a := physAbsorb σ' τ A with hadef
  set ℓ := ξ * Astar with hℓdef
  set g : Site N → ℝ := fun j => markM S a ℓ j * rowEn (scatW S) X j with hgdef
  have hg0 : ∀ j, 0 ≤ g j := fun j => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hC0 : 0 ≤ 4 * Cμ ^ 2 := by positivity
  have hpt : ∀ q ∈ activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A,
      ‖closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
        (copyMatrix τ A S q q)‖ ^ 2 * cRowE (copyMatrix τ A S) (fun c => X c.1) q ≤
        4 * Cμ ^ 2 * (copyP τ A q.1 * g q.1) := by
    intro q hq
    have hμ := omit_mean_sq hCμ hd hA y hξ0 hξ1 hq
    obtain ⟨j, o⟩ := q
    obtain ⟨-, k, rfl, hk⟩ := omit_mem_active hq
    rw [omit_cRowE_copy hSu hA.tau_pos hA.tau_lt hA.ncp_pos hk X]
    have hp0 : 0 ≤ copyP τ A j :=
      div_nonneg (div_nonneg (by linarith [hA.tau_lt]) (Nat.cast_nonneg _))
        (omit_copyT_pos hA.tau_pos hA.tau_lt A j).le
    have hd0 : 0 ≤ rowEn (scatW S) X j :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc _ ≤ 4 * Cμ ^ 2 * markM S a ℓ j * (copyP τ A j * rowEn (scatW S) X j) :=
          mul_le_mul_of_nonneg_right hμ (mul_nonneg hp0 hd0)
      _ = 4 * Cμ ^ 2 * (copyP τ A j * g j) := by simp only [hgdef]; ring
  have hsub : activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A ⊆
      activeCopies Finset.univ A := by
    intro u hu
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  have hp0 : ∀ c : CopyIdx (Site N) ncp, 0 ≤ copyP τ A c.1 := fun c =>
    div_nonneg (div_nonneg (by linarith [hA.tau_lt]) (Nat.cast_nonneg _))
      (omit_copyT_pos hA.tau_pos hA.tau_lt A c.1).le
  calc _ ≤ ∑ q ∈ activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A,
        4 * Cμ ^ 2 * (copyP τ A q.1 * g q.1) := Finset.sum_le_sum hpt
    _ ≤ ∑ q ∈ activeCopies Finset.univ A, 4 * Cμ ^ 2 * (copyP τ A q.1 * g q.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ =>
          mul_nonneg hC0 (mul_nonneg (hp0 c) (hg0 _))
    _ = 4 * Cμ ^ 2 * ∑ i, copyOmega τ A i * g i := by
        rw [← Finset.mul_sum, omit_sum_open]
    _ ≤ 4 * Cμ ^ 2 * ∑ i, g i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC0
        have := omit_copyOmega_mem hA.tau_pos hA.tau_lt hA.ncp_pos A i
        nlinarith [hg0 i]
    _ = 4 * Cμ ^ 2 * markHH S a ℓ X := rfl

end Omitted

end Anderson2D.Variation
