module

public import AndersonEdge.Sets.CapStart
public import Anderson2D.PathWarm.TrCompress
public import Anderson2D.Return.CommonJumpRank

/-!
# Compression to small sets and the count of the retained eigenvalues (§18.4 [sec:compressions])
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.CommonJump Anderson2D.Stage
open Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- What the rank statement (17.2) [eq:W2] reads at one state that uses the common metric: the
scales `K, β`, the real pencil `C⁻¹ + i`, `y` in `[1/2, 2]`, and the bound `C_P` of the normalized
passive diagonals. -/
def RankCopy (d : RespData l) (K β CP : ℝ) : Prop :=
  d.m = K ∧ d.β = β ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧
  d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
  (realL d).IsSymm ∧
  ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (K * d.mass x) ≤ CP

/-- The common metric `V_I = Σ_t R_t⁻¹Z_{I,t}R_t⁻¹`, `R_t² = βy_t`, of the incident states on one
cell, §17.1 [sub:warm-1] and §18.4 [sec:compressions]. -/
def copyMetric {τ κc : Type} [Fintype τ] (ds : τ → RespData l) (cell : Site l → κc) (i : κc)
    (β : ℝ) : Matrix (Site l) (Site l) ℝ :=
  cellMetric (fun t x => Real.sqrt (β * (ds t).y x)) fun t => cellZ (ds t) cell i

/-! ### Functions of a real symmetric matrix -/

section LinAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a matrix. -/
private theorem rankCount_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

/-- A function of a real matrix is symmetric. -/
private theorem rankCount_symm (f : ℝ → ℝ) (M : Matrix ι ι ℝ) : (cfc f M)ᵀ = cfc f M := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

omit [DecidableEq ι] in
/-- The Hilbert–Schmidt sum of the transpose. -/
private theorem rankCount_hs_transpose (M : Matrix ι ι ℝ) :
    ∑ x, ∑ z, Mᵀ x z ^ 2 = ∑ x, ∑ z, M x z ^ 2 := by
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq ι] in
/-- A contraction on the left does not increase the Hilbert–Schmidt sum. -/
private theorem rankCount_hs_left {N : Matrix ι ι ℝ} (hN : ∀ v, ∑ x, (N *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2)
    (M : Matrix ι ι ℝ) : ∑ x, ∑ z, (N * M) x z ^ 2 ≤ ∑ x, ∑ z, M x z ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x z => M x z ^ 2)]
  exact Finset.sum_le_sum fun z _ => hN fun x => M x z

omit [DecidableEq ι] in
/-- The transpose of a contraction is a contraction. -/
private theorem rankCount_contr_transpose {N : Matrix ι ι ℝ}
    (hN : ∀ v, ∑ x, (N *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2) (v : ι → ℝ) :
    ∑ x, (Nᵀ *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2 := by
  have h1 : ∑ x, (Nᵀ *ᵥ v) x ^ 2 = ∑ x, v x * (N *ᵥ (Nᵀ *ᵥ v)) x := by
    have := dotProduct_mulVec v N (Nᵀ *ᵥ v)
    rw [← mulVec_transpose] at this
    simp only [dotProduct] at this
    rw [this]
    exact Finset.sum_congr rfl fun x _ => sq _
  have h2 := hN (Nᵀ *ᵥ v)
  have h3 : 2 * ∑ x, v x * (N *ᵥ (Nᵀ *ᵥ v)) x ≤
      (∑ x, v x ^ 2) + ∑ x, (N *ᵥ (Nᵀ *ᵥ v)) x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (v x - (N *ᵥ (Nᵀ *ᵥ v)) x)]
  linarith

/-- The square root and the inverse square root on the range of a positive semidefinite `V`:
`V^{1/2}V^{1/2} = V`, `V V^{−1/2} = V^{1/2}`, and `P = V^{1/2}V^{−1/2}` is a symmetric idempotent
with `VP = V`. -/
private theorem rankCount_metric {V : Matrix ι ι ℝ} (hV : V.PosSemidef) :
    let A := cfc Real.sqrt V
    let W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V
    A * A = V ∧ V * W = A ∧ W * A = A * W ∧ (A * W) * (A * W) = A * W ∧ V * (A * W) = V := by
  intro A W
  have hs : IsSelfAdjoint V := hV.isHermitian
  have hsp : ∀ t ∈ spectrum ℝ V, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hV.nonneg ht
  have hc := rankCount_cont V
  have hAA : A * A = V := by
    rw [← cfc_mul _ _ V (hc _) (hc _)]
    conv_rhs => rw [← cfc_id' ℝ V hs]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hsp t ht)
  have hAWA : A * W * A = A := by
    rw [← cfc_mul _ _ V (hc _) (hc _), ← cfc_mul _ _ V (hc _) (hc _)]
    exact cfc_congr fun t _ => mul_inv_mul_cancel _
  have hWA : W * A = A * W := (cfc_commute_cfc _ _ V).eq
  refine ⟨hAA, ?_, hWA, ?_, ?_⟩
  · rw [← hAA, Matrix.mul_assoc, ← hWA, ← Matrix.mul_assoc, hAWA]
  · rw [← Matrix.mul_assoc, hAWA]
  · rw [← hAA, ← hWA, Matrix.mul_assoc, ← Matrix.mul_assoc A W A, hAWA]

/-- The rank of `T_I` of §18.4 [sec:compressions] is at most the number of eigenvalues of
`S = V^{1/2}[g]V^{1/2}` outside `[−δ, δ]`, for a positive semidefinite `V` whose kernel vanishes on
the support of `g`. -/
private theorem rankCount_eigs {V : Matrix ι ι ℝ} (hV : V.PosSemidef) {g : ι → ℝ}
    (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0) (δ : ℝ)
    (hS : (scaled V g).IsHermitian) :
    (rest V δ g).rank ≤ Fintype.card {k // δ < |hS.eigenvalues k|} := by
  obtain ⟨-, -, hWA, -, hVP⟩ := rankCount_metric hV
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hgP : diagonal g * (A * W) = diagonal g := by
    ext x z
    rw [diagonal_mul]
    have h1 := hker ((1 - A * W) *ᵥ Pi.single z 1) (by
      rw [mulVec_mulVec, Matrix.mul_sub, hVP, Matrix.mul_one, sub_self, zero_mulVec]) x
    rw [mulVec_single_one, col_apply, Matrix.sub_apply, Matrix.one_apply] at h1
    by_cases hg : g x = 0
    · by_cases hxz : x = z
      · subst hxz; simp [hg]
      · simp [hg, diagonal_apply_ne _ hxz]
    · have h2 := h1 hg
      by_cases hxz : x = z
      · subst hxz
        rw [ite_eq_left rfl] at h2
        rw [diagonal_apply_eq, show (A * W) x x = 1 by linarith, mul_one]
      · rw [ite_eq_right hxz] at h2
        rw [diagonal_apply_ne _ hxz, show (A * W) x z = 0 by linarith, mul_zero]
  have hPg : W * A * diagonal g = diagonal g := by
    have := congrArg transpose hgP
    rwa [transpose_mul, transpose_mul, diagonal_transpose, hA, hW, rankCount_symm,
      rankCount_symm] at this
  have hg : diagonal g = W * scaled V g * W := by
    have h : W * scaled V g * W = W * A * diagonal g * (A * W) := by
      simp only [scaled, ← hA, Matrix.mul_assoc]
    rw [h, hPg, hgP]
  have hT : rest V δ g = W * (scaled V g - phi V δ g) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hg, rest, install]
  have hdiff : scaled V g - phi V δ g =
      cfc (fun t : ℝ => t - if |t| ≤ δ then t else 0) (scaled V g) := by
    rw [cfc_sub (fun t : ℝ => t) _ (scaled V g) (rankCount_cont _ _) (rankCount_cont _ _),
      cfc_id' ℝ (scaled V g) hS.isSelfAdjoint]
    rfl
  rw [hT]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [hdiff, hS.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal]
  refine Fintype.card_subtype_mono _ _ fun k hk => ?_
  by_contra h
  apply hk
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id]
  rw [ite_eq_left (not_lt.1 h), sub_self]

/-- The count for several copies, with the common metric `V` named: each unit eigenvector
of `V^{1/2}[a]V^{1/2}` outside `[−t₀, t₀]` takes at least `t₀²/(4n²)` of the Hilbert–Schmidt sums of
the copies. -/
private theorem rankCount_vectors {τ : Type*} [Fintype τ] (r : τ → ι → ℝ)
    (Z : τ → Matrix ι ι ℝ) (hn : 0 < Fintype.card τ) (hZ : ∀ t, (Z t).PosSemidef)
    (hZ1 : ∀ t (b : ι → ℝ), b ⬝ᵥ (Z t *ᵥ b) ≤ b ⬝ᵥ b) {a : ι → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    {V : Matrix ι ι ℝ} (hVdef : V = cellMetric r Z) (hS : (scaled V a).IsHermitian)
    (h : τ → ι → ℝ) (hh : ∀ t x, h t x =
      if t₀ / (2 * Fintype.card τ) < |a x| / r t x ^ 2 then |a x| / r t x ^ 2 else 0) :
    t₀ ^ 2 * (Fintype.card {k // t₀ < |hS.eigenvalues k|} : ℝ) ≤
      4 * (Fintype.card τ : ℝ) ^ 2 * ∑ t, ∑ x, ∑ z, h t x * h t z * Z t x z ^ 2 := by
  set n : ℝ := (Fintype.card τ : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast hn
  set R : τ → Matrix ι ι ℝ := fun t => diagonal fun x => (r t x)⁻¹ with hR
  have hVR : V = ∑ t, R t * Z t * R t := by
    ext x z
    rw [Matrix.sum_apply, hVdef, cellMetric, of_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hR, mul_diagonal, diagonal_mul, div_eq_mul_inv, mul_inv]
    ring
  have hRt : ∀ t, (R t)ᵀ = R t := fun t => diagonal_transpose _
  have hV : V.PosSemidef := by
    rw [hVR]
    refine posSemidef_sum _ fun t _ => ?_
    have := (hZ t).mul_mul_conjTranspose_same (R t)
    rwa [conjTranspose_eq_transpose_of_trivial, hRt] at this
  obtain ⟨hAA, hVW, hWA, hPP, -⟩ := rankCount_metric hV
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hAt : Aᵀ = A := rankCount_symm _ _
  have hWt : Wᵀ = W := rankCount_symm _ _
  -- the square roots of the copies
  set Q : τ → Matrix ι ι ℝ := fun t => cfc Real.sqrt (Z t) with hQ
  have hQt : ∀ t, (Q t)ᵀ = Q t := fun t => rankCount_symm _ _
  have hQQ : ∀ t, Q t * Q t = Z t := fun t => (rankCount_metric (hZ t)).1
  set N : τ → Matrix ι ι ℝ := fun t => Q t * R t * W with hNdef
  have hNt : ∀ t, (N t)ᵀ = W * R t * Q t := fun t => by
    simp only [hNdef, transpose_mul, hQt, hRt, hWt, Matrix.mul_assoc]
  have hNN : ∑ t, (N t)ᵀ * N t = A * W := by
    have h1 : ∀ t, (N t)ᵀ * N t = W * (R t * Z t * R t) * W := fun t => by
      rw [hNt, ← hQQ t]
      simp only [hNdef, Matrix.mul_assoc]
    simp only [h1]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hVR, Matrix.mul_assoc, hVW, hWA]
  have hRN : ∑ t, R t * Q t * N t = A := by
    have h1 : ∀ t, R t * Q t * N t = R t * Z t * R t * W := fun t => by
      rw [← hQQ t]
      simp only [hNdef, Matrix.mul_assoc]
    simp only [h1]
    rw [← Finset.sum_mul, ← hVR, hVW]
  have hsq : ∀ (M : Matrix ι ι ℝ) (v : ι → ℝ),
      ∑ x, (M *ᵥ v) x ^ 2 = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := fun M v => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, sq]
  have hPt : (A * W)ᵀ = A * W := by rw [transpose_mul, hAt, hWt, hWA]
  have hPle : ∀ v : ι → ℝ, v ⬝ᵥ ((A * W) *ᵥ v) ≤ ∑ x, v x ^ 2 := fun v => by
    have h1 := hsq (A * W) v
    rw [hPt, hPP] at h1
    have h2 : 0 ≤ ∑ x, (v x - ((A * W) *ᵥ v) x) ^ 2 := by positivity
    have h3 : ∑ x, (v x - ((A * W) *ᵥ v) x) ^ 2 =
        (∑ x, v x ^ 2) - 2 * (v ⬝ᵥ ((A * W) *ᵥ v)) + ∑ x, ((A * W) *ᵥ v) x ^ 2 := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hNsum : ∀ v : ι → ℝ, ∑ t, ∑ x, (N t *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2 := fun v => by
    refine le_trans (le_of_eq ?_) (hPle v)
    rw [← hNN, sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun t _ => hsq _ _
  have hN1 : ∀ t (v : ι → ℝ), ∑ x, (N t *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2 := fun t v =>
    (Finset.single_le_sum (f := fun t => ∑ x, (N t *ᵥ v) x ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ t)).trans (hNsum v)
  -- the restricted copies
  set H : τ → Matrix ι ι ℝ := fun t => Q t * diagonal (h t) * Q t with hHdef
  have hHt : ∀ t, (H t)ᵀ = H t := fun t => by
    simp only [hHdef, transpose_mul, diagonal_transpose, hQt, Matrix.mul_assoc]
  have hHHS : ∀ t, ∑ x, ∑ z, H t x z ^ 2 = ∑ x, ∑ z, h t x * h t z * Z t x z ^ 2 := fun t => by
    have e1 : ∑ x, ∑ z, H t x z ^ 2 = (H t * H t).trace := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      have : H t z x = H t x z := congrFun (congrFun (hHt t) x) z
      rw [this, sq]
    have e2 : H t * H t = Q t * (diagonal (h t) * (Q t * Q t) * diagonal (h t) * Q t) := by
      simp only [hHdef, Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm, Matrix.mul_assoc _ (Q t), hQQ, Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : Z t z x = Z t x z := by simpa using (hZ t).isHermitian.apply x z
    rw [mul_diagonal, diagonal_mul, this]
    ring
  -- the eigenvectors
  set U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hU1 : Uᵀ * U = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hU2 : U * Uᵀ = 1 := by
    rw [← hstar]; exact Unitary.coe_mul_star_self hS.eigenvectorUnitary
  set v : ι → ι → ℝ := fun k x => U x k with hv
  have hv1 : ∀ k, ∑ x, v k x ^ 2 = 1 := fun k => by
    have := congrFun (congrFun hU1 k) k
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => by rw [transpose_apply, sq]
  have hlam : ∀ k, hS.eigenvalues k = ∑ x, a x * (A *ᵥ v k) x ^ 2 := fun k => by
    have h1 : scaled V a *ᵥ v k = hS.eigenvalues k • v k := hS.mulVec_eigenvectorBasis k
    have h2 : v k ⬝ᵥ (scaled V a *ᵥ v k) = hS.eigenvalues k := by
      rw [h1, dotProduct_smul, smul_eq_mul]
      have : v k ⬝ᵥ v k = 1 := by
        rw [← hv1 k]; exact Finset.sum_congr rfl fun x _ => (sq _).symm
      rw [this, mul_one]
    rw [← h2, scaled, ← hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hAt, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_diagonal]
    ring
  set η : ℝ := t₀ / (2 * n) with hη
  have hη0 : 0 < η := by positivity
  have hh0 : ∀ t x, 0 ≤ h t x := fun t x => by
    rw [hh]
    split_ifs <;> positivity
  have hfh : ∀ t x, |a x| / r t x ^ 2 ≤ η + h t x := fun t x => by
    rw [hh]
    split_ifs with h1
    · linarith
    · linarith [not_lt.1 h1]
  -- one eigenvector
  have hkey : ∀ k, t₀ < |hS.eigenvalues k| →
      t₀ ^ 2 ≤ 4 * n ^ 2 * ∑ t, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 := fun k hk => by
    set b : τ → ι → ℝ := fun t => N t *ᵥ v k with hb
    set p : τ → ι → ℝ := fun t => Q t *ᵥ b t with hp
    have hb1 : ∑ t, ∑ x, b t x ^ 2 ≤ 1 := (hNsum (v k)).trans_eq (hv1 k)
    have hAv : ∀ x, (A *ᵥ v k) x = ∑ t, (r t x)⁻¹ * p t x := fun x => by
      rw [← hRN, sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, hR, mulVec_diagonal]
    have h1 : |hS.eigenvalues k| ≤ n * ∑ t, ∑ x, |a x| / r t x ^ 2 * p t x ^ 2 := by
      rw [hlam k]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ((A *ᵥ v k) x)), hAv]
      have h2 : (∑ t, (r t x)⁻¹ * p t x) ^ 2 ≤ n * ∑ t, ((r t x)⁻¹ * p t x) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun t => (r t x)⁻¹ * p t x)
      refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (le_of_eq ?_)
      rw [← mul_assoc, mul_comm |a x| n, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow, inv_pow]
      ring
    have h3 : ∀ t, ∑ x, |a x| / r t x ^ 2 * p t x ^ 2 ≤
        3 / 2 * η * (∑ x, b t x ^ 2) + (2 * η)⁻¹ * ∑ x, (H t *ᵥ b t) x ^ 2 := fun t => by
      have e1 : ∑ x, |a x| / r t x ^ 2 * p t x ^ 2 ≤
          η * (∑ x, p t x ^ 2) + ∑ x, h t x * p t x ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hfh t x) (sq_nonneg _)
      have e2 : ∑ x, p t x ^ 2 ≤ ∑ x, b t x ^ 2 := by
        rw [hp, hsq, hQt, hQQ]
        refine (hZ1 t (b t)).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun x _ => (sq _).symm
      have e3 : ∑ x, h t x * p t x ^ 2 = ∑ x, b t x * (H t *ᵥ b t) x := by
        have : ∑ x, b t x * (H t *ᵥ b t) x = b t ⬝ᵥ (H t *ᵥ b t) := rfl
        rw [this, hHdef, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
          hQt, dotProduct]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mulVec_diagonal]
        ring
      have e4 : ∑ x, b t x * (H t *ᵥ b t) x ≤
          1 / 2 * η * (∑ x, b t x ^ 2) + (2 * η)⁻¹ * ∑ x, (H t *ᵥ b t) x ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have : 1 / 2 * η * b t x ^ 2 + (2 * η)⁻¹ * (H t *ᵥ b t) x ^ 2 -
            b t x * (H t *ᵥ b t) x = (2 * η)⁻¹ * (η * b t x - (H t *ᵥ b t) x) ^ 2 := by
          field_simp
          ring
        have h5 : 0 ≤ (2 * η)⁻¹ * (η * b t x - (H t *ᵥ b t) x) ^ 2 := by positivity
        linarith
      have e5 := mul_le_mul_of_nonneg_left e2 hη0.le
      linarith
    have h4 : ∑ t, ∑ x, |a x| / r t x ^ 2 * p t x ^ 2 ≤
        3 / 2 * η + (2 * η)⁻¹ * ∑ t, ∑ x, (H t *ᵥ b t) x ^ 2 := by
      refine (Finset.sum_le_sum fun t _ => h3 t).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 3 / 2 * η)
      linarith
    have h5 : ∑ t, ∑ x, (H t *ᵥ b t) x ^ 2 = ∑ t, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 := by
      simp only [hb, mulVec_mulVec]
    rw [← h5]
    set X := ∑ t, ∑ x, (H t *ᵥ b t) x ^ 2 with hX
    have h6 : t₀ < n * (3 / 2 * η + (2 * η)⁻¹ * X) :=
      hk.trans_le (h1.trans (mul_le_mul_of_nonneg_left h4 hn0.le))
    have h7 : n * (3 / 2 * η + (2 * η)⁻¹ * X) = 3 / 4 * t₀ + n ^ 2 * X / t₀ := by
      rw [hη]
      field_simp
      ring
    rw [h7] at h6
    have h8 : t₀ / 4 < n ^ 2 * X / t₀ := by linarith
    rw [lt_div_iff₀ ht₀] at h8
    nlinarith
  -- the sum over the eigenvectors
  have hsum : ∀ t, ∑ k, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 ≤ ∑ x, ∑ z, H t x z ^ 2 := fun t => by
    have e1 : ∑ k, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 = ∑ x, ∑ k, (H t * N t * U) x k ^ 2 := by
      rw [Finset.sum_comm]
      rfl
    have hUc : ∀ w, ∑ x, (Uᵀ *ᵥ w) x ^ 2 ≤ ∑ x, w x ^ 2 := fun w => by
      rw [hsq, transpose_transpose, hU2, one_mulVec]
      exact le_of_eq (Finset.sum_congr rfl fun x _ => (sq _).symm)
    rw [e1, ← rankCount_hs_transpose, transpose_mul]
    refine (rankCount_hs_left hUc _).trans ?_
    rw [transpose_mul, hHt]
    exact rankCount_hs_left (rankCount_contr_transpose (hN1 t)) _
  calc t₀ ^ 2 * (Fintype.card {k // t₀ < |hS.eigenvalues k|} : ℝ)
      = ∑ k ∈ Finset.univ.filter fun k => t₀ < |hS.eigenvalues k|, t₀ ^ 2 := by
        rw [Finset.sum_const, Fintype.card_subtype, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.univ.filter fun k => t₀ < |hS.eigenvalues k|,
          4 * n ^ 2 * ∑ t, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 :=
        Finset.sum_le_sum fun k hk => hkey k (Finset.mem_filter.1 hk).2
    _ ≤ ∑ k, 4 * n ^ 2 * ∑ t, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = 4 * n ^ 2 * ∑ t, ∑ k, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * n ^ 2 * ∑ t, ∑ x, ∑ z, h t x * h t z * Z t x z ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        exact (hsum t).trans_eq (hHHS t)

end LinAlg

/-! ### The cell operator `Z_I` -/

/-- `𝔇 = |C|^{.98}` is positive semidefinite, at most `1`, and injective. -/
private theorem rankCount_dpow (L : Matrix (Site l) (Site l) ℝ) (hL : L.IsSymm) :
    (dpow 0.98 L).PosSemidef ∧ (∀ a : Site l → ℝ, a ⬝ᵥ (dpow 0.98 L *ᵥ a) ≤ a ⬝ᵥ a) ∧
      ∀ a : Site l → ℝ, a ⬝ᵥ (dpow 0.98 L *ᵥ a) = 0 → a = 0 := by
  have hLs : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hf : ∀ t : ℝ, 0 < (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) := fun t => by positivity
  have hmono : ∀ {f g : ℝ → ℝ}, (∀ t, f t ≤ g t) → (cfc g L - cfc f L).PosSemidef :=
    fun {f g} h => by
      open scoped MatrixOrder in
      exact Matrix.le_iff.1 (cfc_mono (fun t _ => h t) (rankCount_cont L f) (rankCount_cont L g))
  have hpsd : (dpow 0.98 L).PosSemidef := by
    have h := hmono (f := fun _ => 0) (g := fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2))
      fun t => (hf t).le
    rwa [cfc_const_zero, sub_zero] at h
  refine ⟨hpsd, fun a => ?_, fun a ha => ?_⟩
  · have h := hmono (f := fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2)) (g := fun _ => 1)
      fun t => Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)
    rw [cfc_const_one ℝ L hLs] at h
    have h1 := h.dotProduct_mulVec_nonneg a
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h1
    exact sub_nonneg.1 h1
  · have h1 : dpow 0.98 L *ᵥ a = 0 := hpsd.dotProduct_mulVec_zero_iff.1 (by
      rwa [star_trivial])
    have h2 : cfc (fun t : ℝ => ((1 + t ^ 2) ^ (-(0.98 : ℝ) / 2))⁻¹) L * dpow 0.98 L = 1 := by
      rw [dpow, ← cfc_mul _ _ L (rankCount_cont L _) (rankCount_cont L _), ← cfc_const_one ℝ L hLs]
      exact cfc_congr fun t _ => inv_mul_cancel₀ (hf t).ne'
    rw [← one_mulVec a, ← h2, ← mulVec_mulVec, h1, mulVec_zero]

/-- `Z_I` is positive semidefinite, at most `1`, and its kernel vanishes on the cell. -/
private theorem rankCount_cellZ (d : RespData l) (hL : (realL d).IsSymm) {κc : Type*}
    (cell : Site l → κc) (i : κc) :
    (cellZ d cell i).PosSemidef ∧ (∀ a : Site l → ℝ, a ⬝ᵥ (cellZ d cell i *ᵥ a) ≤ a ⬝ᵥ a) ∧
      ∀ w : Site l → ℝ, cellZ d cell i *ᵥ w = 0 → ∀ x, cell x = i → w x = 0 := by
  classical
  obtain ⟨hD, hD1, hDi⟩ := rankCount_dpow (realL d) hL
  set D := dpow 0.98 (realL d) with hDdef
  set B := cellBlock cell i D with hB
  set P : (Site l → ℝ) → Site l → ℝ := fun a x => if cell x = i then a x else 0 with hP
  have hform : ∀ a, a ⬝ᵥ (B *ᵥ a) = P a ⬝ᵥ (D *ᵥ P a) := fun a => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [hB, hP, cellBlock, of_apply]
    by_cases h1 : cell x = i <;> by_cases h2 : cell z = i <;> simp [h1, h2]
  have hDs : ∀ x z, D z x = D x z := fun x z => by simpa using hD.isHermitian.apply x z
  have hBh : B.IsHermitian := by
    ext x z
    simp only [conjTranspose_apply, star_trivial, hB, cellBlock, of_apply, hDs x z,
      and_comm (a := cell z = i)]
  have hBp : B.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hBh fun a => by
    rw [star_trivial, hform]
    have := hD.dotProduct_mulVec_nonneg (P a)
    rwa [star_trivial] at this
  have hB1 : ∀ a, a ⬝ᵥ (B *ᵥ a) ≤ a ⬝ᵥ a := fun a => by
    rw [hform]
    refine (hD1 (P a)).trans (Finset.sum_le_sum fun x _ => ?_)
    simp only [hP]
    split_ifs
    · exact le_rfl
    · rw [mul_zero]; exact mul_self_nonneg _
  have hsp : ∀ t ∈ spectrum ℝ B, 0 ≤ t ∧ t ≤ 1 := fun t ht => by
    rw [hBh.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨k, rfl⟩ := ht
    refine ⟨hBp.eigenvalues_nonneg k, ?_⟩
    have h1 := hB1 (hBh.eigenvectorBasis k)
    rw [hBh.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul] at h1
    have h2 : (hBh.eigenvectorBasis k : Site l → ℝ) ⬝ᵥ (hBh.eigenvectorBasis k) = 1 := by
      have := hBh.eigenvectorBasis.orthonormal.1 k
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    rwa [h2, mul_one] at h1
  have hBs : IsSelfAdjoint B := hBh
  have hmono : ∀ {f g : ℝ → ℝ}, (∀ t ∈ spectrum ℝ B, f t ≤ g t) →
      (cfc g B - cfc f B).PosSemidef := fun {f g} h => by
    open scoped MatrixOrder in
    exact Matrix.le_iff.1 (cfc_mono h (rankCount_cont B f) (rankCount_cont B g))
  refine ⟨?_, fun a => ?_, fun w hw x hx => ?_⟩
  · have h := hmono (f := fun _ => 0) (g := fun t : ℝ => t ^ (3 / 4 : ℝ))
      fun t ht => Real.rpow_nonneg (hsp t ht).1 _
    rwa [cfc_const_zero, sub_zero] at h
  · have h := hmono (f := fun t : ℝ => t ^ (3 / 4 : ℝ)) (g := fun _ => 1)
      fun t ht => Real.rpow_le_one (hsp t ht).1 (hsp t ht).2 (by norm_num)
    rw [cfc_const_one ℝ B hBs] at h
    have h1 := h.dotProduct_mulVec_nonneg a
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h1
    exact sub_nonneg.1 h1
  · have h1 : cfc (fun t : ℝ => t ^ (1 / 4 : ℝ)) B * cellZ d cell i = B := by
      rw [cellZ, ← hDdef, ← hB, ← cfc_mul _ _ B (rankCount_cont B _) (rankCount_cont B _)]
      conv_rhs => rw [← cfc_id' ℝ B hBs]
      refine cfc_congr fun t ht => ?_
      rw [← Real.rpow_add' (hsp t ht).1 (by norm_num)]
      norm_num
    have h2 : B *ᵥ w = 0 := by rw [← h1, ← mulVec_mulVec, hw, mulVec_zero]
    have h3 := hDi (P w) (by rw [← hform, h2, dotProduct_zero])
    have h4 := congrFun h3 x
    simpa [hP, hx] using h4

/-! ### The large set of one copy -/

/-- The form of `Γ_c(W)` on real vectors supported on `S` is at most `𝒩_S(W)²` times the squared
norm. -/
private theorem rankCount_form (d : RespData l) (S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (φ : Site l → ℝ) (hφ : ∀ x, x ∉ S → φ x = 0) :
    ∑ x, ∑ z, φ x * φ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ≤
      setSemiSq d S S W * ∑ x, φ x ^ 2 := by
  have hN : 0 ≤ setSemiSq d S S W := Real.sInf_nonneg fun _ h => h.1
  set r : Site l → ℝ := fun x => ∑ z, (if x ∈ S then 1 else 0) *
    (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) * (if z ∈ S then 1 else 0) * φ z
    with hr
  have h1 := opNormLe_opNorm (restr S * gammaC d W * restr S) (fun z => (φ z : ℂ))
  have e1 : ∀ x, ((restr S * gammaC d W * restr S) *ᵥ fun z => (φ z : ℂ)) x = ((r x : ℝ) : ℂ) :=
    fun x => by
      rw [mulVec, dotProduct, hr, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [restr, mul_diagonal, diagonal_mul, gammaC, of_apply]
      split_ifs <;> simp
  simp only [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 : ∑ x, ∑ z, φ x * φ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) =
      ∑ x, φ x * r x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;> simp [hx, hz, hφ]
    ring
  rw [h2]
  have h0 : 0 ≤ ∑ x, φ x ^ 2 := by positivity
  have h3 : (∑ x, φ x * r x) ^ 2 ≤ (setSemiSq d S S W * ∑ x, φ x ^ 2) ^ 2 := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left h1 h0).trans (le_of_eq ?_)
    rw [setSemiSq]
    ring
  exact (abs_le_of_sq_le_sq' h3 (mul_nonneg hN h0)).2

/-- One copy in §18.4 [sec:compressions]: for `f = |a|/(βy)`, `S = {f > η}` and `h = f1_S`, the
squared Hilbert–Schmidt sum `Σh_xh_zZ_{xz}²` is at most `𝒜𝒩_S(Z)²`, and `c(S) ≤ 𝒜/(Kη²)`, with
`𝒜 = ‖a‖²/β`. -/
private theorem rankCount_copy (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (Z : Matrix (Site l) (Site l) ℝ) {η : ℝ} (hη : 0 < η)
    (a h : Site l → ℝ) (S : Finset (Site l))
    (hS : ∀ x, x ∈ S ↔ η < |a x| / Real.sqrt (d.β * d.y x) ^ 2)
    (hh : ∀ x, h x = if η < |a x| / Real.sqrt (d.β * d.y x) ^ 2 then
      |a x| / Real.sqrt (d.β * d.y x) ^ 2 else 0) :
    ∑ x, ∑ z, h x * h z * Z x z ^ 2 ≤
        (∑ x, a x ^ 2) / d.β * setSemiSq d S S (Z.map Complex.ofReal) ∧
      ∑ x ∈ S, d.mass x ≤ (∑ x, a x ^ 2) / d.β / (d.m * η ^ 2) := by
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  set f : Site l → ℝ := fun x => |a x| / Real.sqrt (d.β * d.y x) ^ 2 with hf
  have hcf : ∀ x, d.mass x * f x ^ 2 = a x ^ 2 / d.β / d.m := fun x => by
    have h1 := (hy x).ne'
    have h2 : Real.sqrt (d.β * d.y x) ^ 2 = d.β * d.y x :=
      Real.sq_sqrt (mul_pos hβ (hy x)).le
    simp only [hf]
    rw [h2, RespData.mass, RespData.h, div_pow, sq_abs]
    field_simp
  have hsum : ∑ x, d.mass x * f x ^ 2 = (∑ x, a x ^ 2) / d.β / d.m := by
    simp only [hcf]
    rw [← Finset.sum_div, ← Finset.sum_div]
  have hhS : ∀ x, x ∉ S → h x = 0 := fun x hx => by
    rw [hh, ite_eq_right (fun h => hx ((hS x).2 h))]
  have hhf : ∀ x, h x ^ 2 ≤ f x ^ 2 := fun x => by
    rw [hh]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (f x)
  constructor
  · have h1 := rankCount_form d S (Z.map Complex.ofReal) (fun x => Real.sqrt (d.mass x) * h x)
      fun x hx => by rw [hhS x hx, mul_zero]
    have e1 : ∑ x, ∑ z, h x * h z * Z x z ^ 2 = d.m * ∑ x, ∑ z,
        Real.sqrt (d.mass x) * h x * (Real.sqrt (d.mass z) * h z) *
          (‖Z.map Complex.ofReal x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      have h2 := (Real.sqrt_pos.2 (hc x)).ne'
      have h3 := (Real.sqrt_pos.2 (hc z)).ne'
      rw [Real.sqrt_mul (hc x).le, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp
    have h4 : ∑ x, (Real.sqrt (d.mass x) * h x) ^ 2 ≤ (∑ x, a x ^ 2) / d.β / d.m := by
      rw [← hsum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (hc x).le]
      exact mul_le_mul_of_nonneg_left (hhf x) (hc x).le
    have hN : 0 ≤ setSemiSq d S S (Z.map Complex.ofReal) := Real.sInf_nonneg fun _ h => h.1
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 hN)) hm.le).trans
      (le_of_eq ?_)
    field_simp
  · rw [← div_div, le_div_iff₀ (by positivity), ← hsum, Finset.sum_mul]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun x _ _ => mul_nonneg (hc x).le (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le ((hS x).1 hx).le 2) (hc x).le


/-! ### The statements of §18.4 -/

/-- (18.4) [eq:W17]: `𝒩_S(Z_I)² ≤ Cρ_Ξ(c(S))^{63/950}` for every set `S`, for each of the bases
`Ξ = u, 𝔟`. -/
theorem rankCount_compress (C₁ CP : ℝ) (hC₁ : 0 < C₁) (hCP : 0 < CP) : ∃ C : ℝ, 0 < C ∧
    ∀ u 𝔟 Ξ : ℝ, 1 ≤ u → 1 ≤ 𝔟 → CapBase u 𝔟 Ξ → ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (κc : Type) (cell : Site l → κc) (i : κc) (K β : ℝ), 0 < K → 0 < β →
    RankCopy d K β CP → TrSets d Ξ C₁ → ∀ S : Finset (Site l),
      setSemiSq d S S ((cellZ d cell i).map Complex.ofReal) ≤
        C * trRho Ξ (∑ x ∈ S, d.mass x) ^ (63 / 950 : ℝ) := by
  obtain ⟨C, hC, h⟩ := tr_compress C₁ CP hC₁ hCP
  refine ⟨C, hC, fun u 𝔟 Ξ hu h𝔟 hΞ l _ d κc cell i K β hK hβ hd hT S => ?_⟩
  obtain ⟨hm, hb, hy, hroot, hL, hN⟩ := hd
  have hΞ1 : 1 ≤ Ξ := by rcases hΞ with h | h <;> rw [h] <;> assumption
  exact h Ξ hΞ1 l d κc cell i (by rw [hm]; exact hK) (by rw [hb]; exact hβ)
    (fun x => by linarith [(hy x).1]) hroot hL hT (fun w hw x => by rw [hm]; exact hN w hw x) S

/-- The kernel of the common metric vanishes on its cell, and `S_I = V_I^{1/2}[a]V_I^{1/2}` is real
symmetric (§18.4 [sec:compressions]). -/
theorem rankCount_kernel {τ κc : Type} [Fintype τ] (hτ : 0 < Fintype.card τ)
    (ds : τ → RespData l) (cell : Site l → κc) (i : κc) {K β CP : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (h : ∀ t, RankCopy (ds t) K β CP) (a : Site l → ℝ) :
    (copyMetric ds cell i β).PosSemidef ∧
      (∀ w : Site l → ℝ, copyMetric ds cell i β *ᵥ w = 0 → ∀ x, cell x = i → w x = 0) ∧
      (scaled (copyMetric ds cell i β) a).IsHermitian := by
  have _ := hK
  have hr : ∀ t x, 0 < Real.sqrt (β * (ds t).y x) := fun t x =>
    Real.sqrt_pos.2 (mul_pos hβ (by linarith [((h t).2.2.1 x).1]))
  have hZ := fun t => rankCount_cellZ (ds t) (h t).2.2.2.2.1 cell i
  have hform : ∀ w : Site l → ℝ, w ⬝ᵥ (copyMetric ds cell i β *ᵥ w) =
      ∑ t, (fun x => w x / Real.sqrt (β * (ds t).y x)) ⬝ᵥ
        (cellZ (ds t) cell i *ᵥ fun x => w x / Real.sqrt (β * (ds t).y x)) := fun w => by
    simp only [dotProduct, mulVec, copyMetric, cellMetric, of_apply, Finset.mul_sum,
      Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc', div_div,
      mul_div_assoc', mul_comm (Real.sqrt _) (Real.sqrt (β * (ds t).y a))]
  have hp : ∀ t (v : Site l → ℝ), 0 ≤ v ⬝ᵥ (cellZ (ds t) cell i *ᵥ v) := fun t v => by
    have := (hZ t).1.dotProduct_mulVec_nonneg v
    rwa [star_trivial] at this
  have hV : (copyMetric ds cell i β).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · refine Matrix.IsHermitian.ext fun x z => ?_
      rw [star_trivial, copyMetric, cellMetric, of_apply, of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : cellZ (ds t) cell i z x = cellZ (ds t) cell i x z := by
        simpa using (hZ t).1.isHermitian.apply x z
      rw [this, mul_comm (Real.sqrt _)]
    · rw [star_trivial, hform]
      exact Finset.sum_nonneg fun t _ => hp t _
  refine ⟨hV, fun w hw x hx => ?_, ?_⟩
  · have h1 := hform w
    rw [hw, dotProduct_zero] at h1
    obtain ⟨t⟩ : Nonempty τ := Fintype.card_pos_iff.1 hτ
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hp t _).1 h1.symm t (Finset.mem_univ t)
    have h4 := (hZ t).1.dotProduct_mulVec_zero_iff.1 (by rwa [star_trivial])
    have h5 := (hZ t).2.2 _ h4 x hx
    exact (div_eq_zero_iff.1 h5).resolve_right (hr t x).ne'
  · have hA : (cfc Real.sqrt (copyMetric ds cell i β)).IsHermitian :=
      cfc_predicate Real.sqrt (copyMetric ds cell i β)
    have := isHermitian_mul_mul_conjTranspose (cfc Real.sqrt (copyMetric ds cell i β))
      (isHermitian_diagonal a)
    rwa [hA.eq] at this

/-- The min–max count of §18.4 [sec:compressions] with several copies: for positive semidefinite
contractions `Z_t` on `n` copies and `V = Σ_t[r_t]⁻¹Z_t[r_t]⁻¹`, the number of eigenvalues of
`V^{1/2}[a]V^{1/2}` outside `[−t₀, t₀]` is at most `(2n/t₀)²Σ_tΣ_{x,z}h_{t,x}h_{t,z}(Z_t)_{xz}²`,
where `h_t` is `f_t = |a|/r_t²` cut to `{f_t > t₀/(2n)}`. -/
theorem rankCount_minmax {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] (r : τ → ι → ℝ)
    (Z : τ → Matrix ι ι ℝ) (hn : 0 < Fintype.card τ) (hr : ∀ t x, 0 < r t x)
    (hZ : ∀ t, (Z t).PosSemidef) (hZ1 : ∀ t (b : ι → ℝ), b ⬝ᵥ (Z t *ᵥ b) ≤ b ⬝ᵥ b)
    {a : ι → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hS : (scaled (cellMetric r Z) a).IsHermitian)
    (h : τ → ι → ℝ) (hh : ∀ t x, h t x =
      if t₀ / (2 * Fintype.card τ) < |a x| / r t x ^ 2 then |a x| / r t x ^ 2 else 0) :
    t₀ ^ 2 * (Fintype.card {k // t₀ < |hS.eigenvalues k|} : ℝ) ≤
      4 * (Fintype.card τ : ℝ) ^ 2 * ∑ t, ∑ x, ∑ z, h t x * h t z * Z t x z ^ 2 := by
  have _ := hr
  exact rankCount_vectors r Z hn hZ hZ1 ht₀ rfl hS h hh

/-- The count of §18.4 [sec:compressions] at a threshold `t₀` between `t_c/4` and `t_c`,
`t_c = 𝔟^{−b_c}`, for up to `n₀` copies and either base:
`#{|λ(S_I)| > t₀} ≤ C𝔟^{2b_c}𝒜ρ_Ξ(C𝔟^{2b_c}𝒜/u)^{63/950}`, `𝒜 = ‖a‖²/β`. -/
theorem rankCount_card (C₁ CP : ℝ) (n₀ : ℕ) (hC₁ : 0 < C₁) (hCP : 0 < CP) : ∃ C : ℝ, 0 < C ∧
    ∀ u 𝔟 Ξ : ℝ, 1 ≤ u → 1 ≤ 𝔟 → CapBase u 𝔟 Ξ →
    ∀ (l : ℕ) [NeZero l] (τ κc : Type) [Fintype τ], 0 < Fintype.card τ → Fintype.card τ ≤ n₀ →
    ∀ (ds : τ → RespData l) (cell : Site l → κc) (i : κc) (K β t₀ : ℝ) (a : Site l → ℝ),
    u ≤ K → 0 < β → (∀ t, RankCopy (ds t) K β CP ∧ TrSets (ds t) Ξ C₁) →
    𝔟 ^ (-bcExp) / 4 ≤ t₀ → t₀ ≤ 𝔟 ^ (-bcExp) →
    ∀ hS : (scaled (copyMetric ds cell i β) a).IsHermitian,
      let 𝒜 := (∑ x, a x ^ 2) / β
      (Fintype.card {k // t₀ < |hS.eigenvalues k|} : ℝ) ≤
        C * 𝔟 ^ (2 * bcExp) * 𝒜 * trRho Ξ (C * 𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) := by
  classical
  obtain ⟨C', hC', hcomp⟩ := rankCount_compress C₁ CP hC₁ hCP
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 1 + 64 * (n₀ : ℝ) ^ 2 + 64 * (n₀ : ℝ) ^ 3 * C' := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCd]; positivity
  have hCa : 64 * (n₀ : ℝ) ^ 2 ≤ C := by
    have : 0 ≤ 64 * (n₀ : ℝ) ^ 3 * C' := by positivity
    linarith
  have hCb : 64 * (n₀ : ℝ) ^ 3 * C' ≤ C := by
    have : 0 ≤ 64 * (n₀ : ℝ) ^ 2 := by positivity
    linarith
  refine ⟨C, hC, fun u 𝔟 Ξ hu h𝔟 hΞ l _ τ κc _ hn hnn ds cell i K β t₀ a huK hβ hds ht1 _ hS => ?_⟩
  intro 𝒜
  have hu0 : 0 < u := by linarith
  have hK : 0 < K := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hΞ1 : 1 ≤ Ξ := by rcases hΞ with h | h <;> rw [h] <;> assumption
  have hΞ0 : 0 < Ξ := by linarith
  have h𝒜0 : 0 ≤ 𝒜 := by positivity
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = (Fintype.card τ : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast hn
  have hnn' : n ≤ n₀ := by rw [hn']; exact_mod_cast hnn
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 𝔟 ^ (2 * bcExp) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hp0 : 0 < 𝔟 ^ (-bcExp) := Real.rpow_pos_of_pos h𝔟0 _
  have ht₀ : 0 < t₀ := by linarith
  -- the loss in the threshold
  have ht2 : 1 / t₀ ^ 2 ≤ 16 * D := by
    have h1 : (𝔟 ^ (-bcExp)) ^ 2 * D = 1 := by
      rw [hD, ← Real.rpow_mul_natCast h𝔟0.le, ← Real.rpow_add h𝔟0]
      norm_num
      rw [show -(bcExp * 2) + 2 * bcExp = 0 by ring, Real.rpow_zero]
    have h2 : (𝔟 ^ (-bcExp) / 4) ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ (by positivity) ht1 2
    rw [div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * D)
    have h4 : 16 * D * (𝔟 ^ (-bcExp) / 4) ^ 2 = 1 := by rw [← h1]; ring
    linarith
  rw [← hD]
  have hr0 : ∀ q, 0 ≤ trRho Ξ q := fun q =>
    (Real.rpow_nonneg hΞ0.le _).trans (trRho_floor hΞ1).1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = trRho Ξ (C * D * 𝒜 / u) ^ (63 / 950 : ℝ) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.rpow_nonneg (hr0 _) _
  rw [← hR]
  -- the two inputs
  have hy : ∀ t x, 0 < (ds t).y x := fun t x => by linarith [((hds t).1.2.2.1 x).1]
  have hZ := fun t => rankCount_cellZ (ds t) (hds t).1.2.2.2.2.1 cell i
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = t₀ / (2 * n) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  set h : τ → Site l → ℝ := fun t x =>
    if η < |a x| / Real.sqrt (β * (ds t).y x) ^ 2 then
      |a x| / Real.sqrt (β * (ds t).y x) ^ 2 else 0 with hh
  have hmm := rankCount_minmax (fun t x => Real.sqrt (β * (ds t).y x))
    (fun t => cellZ (ds t) cell i) hn (fun t x => Real.sqrt_pos.2 (mul_pos hβ (hy t x)))
    (fun t => (hZ t).1) (fun t => (hZ t).2.1) ht₀ hS h fun t x => by simp only [hh, hη, hn']
  rw [← hn'] at hmm
  have hone : ∀ t, ∑ x, ∑ z, h t x * h t z * cellZ (ds t) cell i x z ^ 2 ≤ 𝒜 * (C' * R) :=
    fun t => by
    obtain ⟨hcopy, hT⟩ := hds t
    have hm : (ds t).m = K := hcopy.1
    have hb : (ds t).β = β := hcopy.2.1
    set S : Finset (Site l) := Finset.univ.filter fun x =>
      η < |a x| / Real.sqrt (β * (ds t).y x) ^ 2 with hSd
    obtain ⟨h1, h2⟩ := rankCount_copy (ds t) (by rw [hm]; exact hK) (by rw [hb]; exact hβ) (hy t)
      (cellZ (ds t) cell i) hη0 a (h t) S
      (fun x => by rw [hb, hSd, Finset.mem_filter]; simp) (fun x => by rw [hb])
    rw [hb] at h1 h2
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ h𝒜0)
    refine (hcomp u 𝔟 Ξ hu h𝔟 hΞ l (ds t) κc cell i K β hK hβ hcopy hT S).trans
      (mul_le_mul_of_nonneg_left ?_ hC'.le)
    rw [hR]
    refine Real.rpow_le_rpow (hr0 _) ?_ (by norm_num)
    have h3 : ∑ x ∈ S, (ds t).mass x ≤ C * D * 𝒜 / u := by
      refine h2.trans ?_
      rw [hm]
      have e : (∑ x, a x ^ 2) / β / (K * η ^ 2) = 4 * n ^ 2 * 𝒜 * (1 / K) * (1 / t₀ ^ 2) := by
        rw [hη]
        simp only [𝒜]
        field_simp
        ring
      have h4 : 1 / K ≤ 1 / u := one_div_le_one_div_of_le hu0 huK
      have h5 : n ^ 2 ≤ (n₀ : ℝ) ^ 2 := pow_le_pow_left₀ hn0.le hnn' 2
      rw [e]
      calc 4 * n ^ 2 * 𝒜 * (1 / K) * (1 / t₀ ^ 2)
          ≤ 4 * (n₀ : ℝ) ^ 2 * 𝒜 * (1 / u) * (16 * D) := by gcongr
        _ = 64 * (n₀ : ℝ) ^ 2 * (D * 𝒜 / u) := by ring
        _ ≤ C * (D * 𝒜 / u) := mul_le_mul_of_nonneg_right hCa (by positivity)
        _ = _ := by ring
    unfold trRho
    gcongr
  have hsum : ∑ t, ∑ x, ∑ z, h t x * h t z * cellZ (ds t) cell i x z ^ 2 ≤
      n * (𝒜 * (C' * R)) := by
    refine (Finset.sum_le_sum fun t _ => hone t).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn']
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card {k // t₀ < |hS.eigenvalues k|} : ℝ) := ⟨_, rfl⟩
  rw [← hN]
  have h6 : N ≤ 4 * n ^ 3 * (𝒜 * (C' * R)) * (1 / t₀ ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm, hN]
    refine hmm.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_))
    ring
  have h7 : n ^ 3 ≤ (n₀ : ℝ) ^ 3 := pow_le_pow_left₀ hn0.le hnn' 3
  calc N ≤ 4 * (n₀ : ℝ) ^ 3 * (𝒜 * (C' * R)) * (16 * D) := h6.trans (by gcongr)
    _ = 64 * (n₀ : ℝ) ^ 3 * C' * (D * 𝒜 * R) := by ring
    _ ≤ C * (D * 𝒜 * R) := mul_le_mul_of_nonneg_right hCb (by positivity)
    _ = C * D * 𝒜 * R := by ring

/-- The rank bound of (17.2) [eq:W2] for the spectral rule: for `𝒜 ≤ u^{.9905}` and
`𝒜 ≤ max(e^{L₁}, 𝔟^{dExp})b`, `b = ‖a‖²/(β_prev − β)`, the rank of
`T_I = V_I^{−1/2}S_I1_{|S_I|>t_c}V_I^{−1/2}` is at most `u^{−.00018}b`. -/
theorem rankCount_rank (C₁ CP L₁ Ab : ℝ) (n₀ : ℕ) (hC₁ : 0 < C₁) (hCP : 0 < CP) (hAb : 1 ≤ Ab) :
    ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (τ κc : Type) [Fintype τ], 0 < Fintype.card τ → Fintype.card τ ≤ n₀ →
    ∀ (ds : τ → RespData l) (cell : Site l → κc) (i : κc) (K β b : ℝ) (a : Site l → ℝ),
    u ≤ K → 0 < β → (∀ t, RankCopy (ds t) K β CP ∧ TrSets (ds t) u C₁) →
    (∀ x, cell x ≠ i → a x = 0) → (∑ x, a x ^ 2) / β ≤ u ^ (0.9905 : ℝ) →
    (∑ x, a x ^ 2) / β ≤ max (Real.exp L₁) (𝔟 ^ dExp) * b →
    ((rest (copyMetric ds cell i β) (𝔟 ^ (-bcExp)) a).rank : ℝ) ≤ u ^ (-(0.00018 : ℝ)) * b := by
  obtain ⟨C, hC, hcard⟩ := rankCount_card C₁ CP n₀ hC₁ hCP
  have e1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0029875)).eventually_ge_atTop (2 * C)
  have e2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.000006447)).eventually_ge_atTop
    (2 * C * (Real.exp L₁ + 2))
  obtain ⟨u₀, h0⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (Filter.eventually_ge_atTop 1)))
  refine ⟨u₀, fun u 𝔟 hu h𝔟 h𝔟2 hub l _ τ κc _ hn hnn ds cell i K β b a huK hβ hds ha hA1 hA2 => ?_⟩
  obtain ⟨g1, g2, hu1⟩ := h0 u hu
  have hu0 : 0 < u := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra hlt
    have : 𝔟 ^ Ab < 1 := Real.rpow_lt_one h𝔟.le (not_le.1 hlt) (by linarith)
    linarith
  obtain ⟨hV, hker, hS⟩ := rankCount_kernel hn ds cell i (hu0.trans_le huK) hβ
    (fun t => (hds t).1) a
  have hrank := rankCount_eigs hV
    (fun w hw x hx => hker w hw x (by by_contra hc; exact hx (ha x hc))) (𝔟 ^ (-bcExp)) hS
  have hp0 : 0 < 𝔟 ^ (-bcExp) := Real.rpow_pos_of_pos h𝔟 _
  have hc := hcard u 𝔟 u hu1 h𝔟1 (.inl rfl) l τ κc hn hnn ds cell i K β _ a huK hβ hds
    (by linarith) le_rfl hS
  dsimp only at hc
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : ℝ, 𝒜 = (∑ x, a x ^ 2) / β := ⟨_, rfl⟩
  rw [← h𝒜] at hc hA1 hA2
  have h𝒜0 : 0 ≤ 𝒜 := by rw [h𝒜]; positivity
  -- powers of `𝔟` against powers of `u`
  have hpow : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → 𝔟 ^ e ≤ 2 * u ^ e := fun e he he1 => by
    refine (Real.rpow_le_rpow h𝔟.le h𝔟2 he).trans ?_
    rw [Real.mul_rpow zero_le_two hu0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu0.le _)
    calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two he1
      _ = 2 := Real.rpow_one 2
  have hD : 𝔟 ^ (2 * bcExp) ≤ 2 * u ^ (0.0000125 : ℝ) := by
    have h1 : 2 * bcExp = 0.0000125 := by norm_num [bcExp]
    rw [h1]
    exact hpow _ (by norm_num) (by norm_num)
  have hmax : max (Real.exp L₁) (𝔟 ^ dExp) ≤ (Real.exp L₁ + 2) * u ^ dExp := by
    have h1 : 1 ≤ u ^ dExp := Real.one_le_rpow hu1 (by norm_num [dExp])
    have h2 := hpow dExp (by norm_num [dExp]) (by norm_num [dExp])
    have h3 := Real.exp_pos L₁
    exact max_le (by nlinarith) (by nlinarith)
  have hb : 0 ≤ b :=
    nonneg_of_mul_nonneg_right (h𝒜0.trans hA2) (lt_max_of_lt_left (Real.exp_pos L₁))
  -- the floor of `ρ` is active
  have hfl : trRho u (C * 𝔟 ^ (2 * bcExp) * 𝒜 / u) ≤ u ^ (-(0.003 : ℝ)) := by
    refine (min_le_right _ _).trans (max_le ?_ le_rfl)
    calc u ^ (0.0035 : ℝ) * (C * 𝔟 ^ (2 * bcExp) * 𝒜 / u)
        ≤ u ^ (0.0035 : ℝ) * (C * (2 * u ^ (0.0000125 : ℝ)) * u ^ (0.9905 : ℝ) / u) := by gcongr
      _ = 2 * C * (u ^ (0.0035 : ℝ) * u ^ (0.0000125 : ℝ) * u ^ (0.9905 : ℝ) / u) := by ring
      _ = 2 * C * u ^ (-(0.0059875 : ℝ)) := by
          rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_sub_one hu0.ne']
          norm_num
      _ ≤ u ^ (0.0029875 : ℝ) * u ^ (-(0.0059875 : ℝ)) :=
          mul_le_mul_of_nonneg_right g1 (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-(0.003 : ℝ)) := by rw [← Real.rpow_add hu0]; norm_num
  have hρ : trRho u (C * 𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) ≤
      u ^ (-(0.003 * (63 / 950)) : ℝ) := by
    refine (Real.rpow_le_rpow ((Real.rpow_nonneg hu0.le _).trans (trRho_floor hu1).1) hfl
      (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hu0.le]
    norm_num
  calc ((rest (copyMetric ds cell i β) (𝔟 ^ (-bcExp)) a).rank : ℝ)
      ≤ (Fintype.card {k // 𝔟 ^ (-bcExp) < |hS.eigenvalues k|} : ℝ) := by exact_mod_cast hrank
    _ ≤ C * (2 * u ^ (0.0000125 : ℝ)) * ((Real.exp L₁ + 2) * u ^ dExp * b) *
          u ^ (-(0.003 * (63 / 950)) : ℝ) := by
        have h1 : 𝒜 ≤ (Real.exp L₁ + 2) * u ^ dExp * b :=
          hA2.trans (mul_le_mul_of_nonneg_right hmax hb)
        have h2 : 0 ≤ trRho u (C * 𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) :=
          Real.rpow_nonneg ((Real.rpow_nonneg hu0.le _).trans (trRho_floor hu1).1) _
        refine hc.trans ?_
        gcongr
    _ = 2 * C * (Real.exp L₁ + 2) *
          (u ^ (0.0000125 : ℝ) * u ^ dExp * u ^ (-(0.003 * (63 / 950)) : ℝ)) * b := by ring
    _ ≤ u ^ (0.000006447 : ℝ) *
          (u ^ (0.0000125 : ℝ) * u ^ dExp * u ^ (-(0.003 * (63 / 950)) : ℝ)) * b := by gcongr
    _ ≤ u ^ (-(0.00018 : ℝ)) * b := by
        refine mul_le_mul_of_nonneg_right ?_ hb
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num [dExp])

end AndersonEdge
