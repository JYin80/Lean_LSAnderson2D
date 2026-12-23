module

public import Anderson2D.PathWarm.TrSets
public import Anderson2D.PathWarm.TrCompress
public import Anderson2D.PathWarm.TrWidth
public import Anderson2D.PathWarm.TsClean
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive

/-!
# The rank of the remainder of the correction

The deterministic part of Proposition 17 [tr:rank]: both rank bounds, uniform in the side, and the
account of the cost of a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The rank count -/

section LinAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a matrix. -/
private theorem trk_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

/-- A function of a real matrix is symmetric. -/
private theorem trk_symm (f : ℝ → ℝ) (M : Matrix ι ι ℝ) : (cfc f M)ᵀ = cfc f M := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

omit [DecidableEq ι] in
/-- The square of a matrix entry sum as a trace: `‖M‖²_HS` of the transpose. -/
private theorem trk_hs_transpose (M : Matrix ι ι ℝ) :
    ∑ x, ∑ z, Mᵀ x z ^ 2 = ∑ x, ∑ z, M x z ^ 2 := by
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq ι] in
/-- A contraction on the left does not increase the Hilbert–Schmidt sum. -/
private theorem trk_hs_left {N : Matrix ι ι ℝ} (hN : ∀ v, ∑ x, (N *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2)
    (M : Matrix ι ι ℝ) : ∑ x, ∑ z, (N * M) x z ^ 2 ≤ ∑ x, ∑ z, M x z ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x z => M x z ^ 2)]
  exact Finset.sum_le_sum fun z _ => hN fun x => M x z

omit [DecidableEq ι] in
/-- The transpose of a contraction is a contraction. -/
private theorem trk_contr_transpose {N : Matrix ι ι ℝ}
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
private theorem trk_metric {V : Matrix ι ι ℝ} (hV : V.PosSemidef) :
    let A := cfc Real.sqrt V
    let W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V
    A * A = V ∧ V * W = A ∧ W * A = A * W ∧ (A * W) * (A * W) = A * W ∧ V * (A * W) = V := by
  intro A W
  have hs : IsSelfAdjoint V := hV.isHermitian
  have hsp : ∀ t ∈ spectrum ℝ V, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hV.nonneg ht
  have hc := trk_cont V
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

/-- The rank of the remainder of (15.2) [co:rank] is at most the number of eigenvalues of
`S = V^{1/2}[g]V^{1/2}` outside `[−δ, δ]`, for a positive semidefinite `V` whose kernel vanishes on
the support of `g`. -/
private theorem trk_rank_count {V : Matrix ι ι ℝ} (hV : V.PosSemidef) {g : ι → ℝ}
    (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0) (δ : ℝ)
    (hS : (scaled V g).IsHermitian) :
    (rest V δ g).rank ≤ Fintype.card {k // δ < |hS.eigenvalues k|} := by
  obtain ⟨-, -, hWA, -, hVP⟩ := trk_metric hV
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
    rwa [transpose_mul, transpose_mul, diagonal_transpose, hA, hW, trk_symm, trk_symm] at this
  have hg : diagonal g = W * scaled V g * W := by
    have h : W * scaled V g * W = W * A * diagonal g * (A * W) := by
      simp only [scaled, ← hA, Matrix.mul_assoc]
    rw [h, hPg, hgP]
  have hT : rest V δ g = W * (scaled V g - phi V δ g) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hg, rest, install]
  have hdiff : scaled V g - phi V δ g =
      cfc (fun t : ℝ => t - if |t| ≤ δ then t else 0) (scaled V g) := by
    rw [cfc_sub (fun t : ℝ => t) _ (scaled V g) (trk_cont _ _) (trk_cont _ _),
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

/-- The count of §21.4 for several copies: for positive semidefinite
contractions `Z_t` on `n` copies and `V = Σ_t[r_t]⁻¹Z_t[r_t]⁻¹`, the rank of the remainder of
(15.2) [co:rank] is at most `(2n/δ)²Σ_tΣ_{x,z}h_{t,x}h_{t,z}(Z_t)_{xz}²`, where `h_t` is
`f_t = |g|/r_t²` restricted to `{f_t > δ/(2n)}`. -/
private theorem trk_count {τ : Type*} [Fintype τ] (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ)
    (hn : 0 < Fintype.card τ) (hZ : ∀ t, (Z t).PosSemidef)
    (hZ1 : ∀ t (a : ι → ℝ), a ⬝ᵥ (Z t *ᵥ a) ≤ a ⬝ᵥ a) {g : ι → ℝ}
    (hker : ∀ w : ι → ℝ, cellMetric r Z *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0) {δ : ℝ} (hδ : 0 < δ)
    (h : τ → ι → ℝ) (hh : ∀ t x, h t x =
      if δ / (2 * Fintype.card τ) < |g x| / r t x ^ 2 then |g x| / r t x ^ 2 else 0) :
    δ ^ 2 * ((rest (cellMetric r Z) δ g).rank : ℝ) ≤
      4 * (Fintype.card τ : ℝ) ^ 2 * ∑ t, ∑ x, ∑ z, h t x * h t z * Z t x z ^ 2 := by
  set n : ℝ := (Fintype.card τ : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast hn
  set V := cellMetric r Z with hVdef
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
  obtain ⟨hAA, hVW, hWA, hPP, -⟩ := trk_metric hV
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hAt : Aᵀ = A := trk_symm _ _
  have hWt : Wᵀ = W := trk_symm _ _
  have hSt : (scaled V g)ᵀ = scaled V g := by
    simp only [scaled, ← hA, transpose_mul, diagonal_transpose, hAt, Matrix.mul_assoc]
  have hS : (scaled V g).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSt
  -- the square roots of the copies
  set Q : τ → Matrix ι ι ℝ := fun t => cfc Real.sqrt (Z t) with hQ
  have hQt : ∀ t, (Q t)ᵀ = Q t := fun t => trk_symm _ _
  have hQQ : ∀ t, Q t * Q t = Z t := fun t => (trk_metric (hZ t)).1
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
  have hlam : ∀ k, hS.eigenvalues k = ∑ x, g x * (A *ᵥ v k) x ^ 2 := fun k => by
    have h1 : scaled V g *ᵥ v k = hS.eigenvalues k • v k := hS.mulVec_eigenvectorBasis k
    have h2 : v k ⬝ᵥ (scaled V g *ᵥ v k) = hS.eigenvalues k := by
      rw [h1, dotProduct_smul, smul_eq_mul]
      have : v k ⬝ᵥ v k = 1 := by
        rw [← hv1 k]; exact Finset.sum_congr rfl fun x _ => (sq _).symm
      rw [this, mul_one]
    rw [← h2, scaled, ← hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hAt, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_diagonal]
    ring
  set η : ℝ := δ / (2 * n) with hη
  have hη0 : 0 < η := by positivity
  have hh0 : ∀ t x, 0 ≤ h t x := fun t x => by
    rw [hh]
    split_ifs <;> positivity
  have hfh : ∀ t x, |g x| / r t x ^ 2 ≤ η + h t x := fun t x => by
    rw [hh]
    split_ifs with h1
    · linarith
    · linarith [not_lt.1 h1]
  -- one eigenvector
  have hkey : ∀ k, δ < |hS.eigenvalues k| →
      δ ^ 2 ≤ 4 * n ^ 2 * ∑ t, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 := fun k hk => by
    set b : τ → ι → ℝ := fun t => N t *ᵥ v k with hb
    set p : τ → ι → ℝ := fun t => Q t *ᵥ b t with hp
    have hb1 : ∑ t, ∑ x, b t x ^ 2 ≤ 1 := (hNsum (v k)).trans_eq (hv1 k)
    have hAv : ∀ x, (A *ᵥ v k) x = ∑ t, (r t x)⁻¹ * p t x := fun x => by
      rw [← hRN, sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, hR, mulVec_diagonal]
    have h1 : |hS.eigenvalues k| ≤ n * ∑ t, ∑ x, |g x| / r t x ^ 2 * p t x ^ 2 := by
      rw [hlam k]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ((A *ᵥ v k) x)), hAv]
      have h2 : (∑ t, (r t x)⁻¹ * p t x) ^ 2 ≤ n * ∑ t, ((r t x)⁻¹ * p t x) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun t => (r t x)⁻¹ * p t x)
      refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (le_of_eq ?_)
      rw [← mul_assoc, mul_comm |g x| n, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow, inv_pow]
      ring
    have h3 : ∀ t, ∑ x, |g x| / r t x ^ 2 * p t x ^ 2 ≤
        3 / 2 * η * (∑ x, b t x ^ 2) + (2 * η)⁻¹ * ∑ x, (H t *ᵥ b t) x ^ 2 := fun t => by
      have e1 : ∑ x, |g x| / r t x ^ 2 * p t x ^ 2 ≤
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
    have h4 : ∑ t, ∑ x, |g x| / r t x ^ 2 * p t x ^ 2 ≤
        3 / 2 * η + (2 * η)⁻¹ * ∑ t, ∑ x, (H t *ᵥ b t) x ^ 2 := by
      refine (Finset.sum_le_sum fun t _ => h3 t).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 3 / 2 * η)
      linarith
    have h5 : ∑ t, ∑ x, (H t *ᵥ b t) x ^ 2 = ∑ t, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 := by
      simp only [hb, mulVec_mulVec]
    rw [← h5]
    set X := ∑ t, ∑ x, (H t *ᵥ b t) x ^ 2 with hX
    have h6 : δ < n * (3 / 2 * η + (2 * η)⁻¹ * X) :=
      hk.trans_le (h1.trans (mul_le_mul_of_nonneg_left h4 hn0.le))
    have h7 : n * (3 / 2 * η + (2 * η)⁻¹ * X) = 3 / 4 * δ + n ^ 2 * X / δ := by
      rw [hη]
      field_simp
      ring
    rw [h7] at h6
    have h8 : δ / 4 < n ^ 2 * X / δ := by linarith
    rw [lt_div_iff₀ hδ] at h8
    nlinarith
  -- the sum over the eigenvectors
  have hsum : ∀ t, ∑ k, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 ≤ ∑ x, ∑ z, H t x z ^ 2 := fun t => by
    have e1 : ∑ k, ∑ x, ((H t * N t) *ᵥ v k) x ^ 2 = ∑ x, ∑ k, (H t * N t * U) x k ^ 2 := by
      rw [Finset.sum_comm]
      rfl
    have hUc : ∀ w, ∑ x, (Uᵀ *ᵥ w) x ^ 2 ≤ ∑ x, w x ^ 2 := fun w => by
      rw [hsq, transpose_transpose, hU2, one_mulVec]
      exact le_of_eq (Finset.sum_congr rfl fun x _ => (sq _).symm)
    rw [e1, ← trk_hs_transpose, transpose_mul]
    refine (trk_hs_left hUc _).trans ?_
    rw [transpose_mul, hHt]
    exact trk_hs_left (trk_contr_transpose (hN1 t)) _
  have hcount := trk_rank_count hV hker δ hS
  calc δ ^ 2 * ((rest V δ g).rank : ℝ)
      ≤ δ ^ 2 * (Fintype.card {k // δ < |hS.eigenvalues k|} : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (sq_nonneg _)
    _ = ∑ k ∈ Finset.univ.filter fun k => δ < |hS.eigenvalues k|, δ ^ 2 := by
        rw [Finset.sum_const, Fintype.card_subtype, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.univ.filter fun k => δ < |hS.eigenvalues k|,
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
private theorem trk_dpow (L : Matrix (Site l) (Site l) ℝ) (hL : L.IsSymm) :
    (dpow 0.98 L).PosSemidef ∧ (∀ a : Site l → ℝ, a ⬝ᵥ (dpow 0.98 L *ᵥ a) ≤ a ⬝ᵥ a) ∧
      ∀ a : Site l → ℝ, a ⬝ᵥ (dpow 0.98 L *ᵥ a) = 0 → a = 0 := by
  have hLs : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hf : ∀ t : ℝ, 0 < (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) := fun t => by positivity
  have hmono : ∀ {f g : ℝ → ℝ}, (∀ t, f t ≤ g t) → (cfc g L - cfc f L).PosSemidef :=
    fun {f g} h => by
      open scoped MatrixOrder in
      exact Matrix.le_iff.1 (cfc_mono (fun t _ => h t) (trk_cont L f) (trk_cont L g))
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
      rw [dpow, ← cfc_mul _ _ L (trk_cont L _) (trk_cont L _), ← cfc_const_one ℝ L hLs]
      exact cfc_congr fun t _ => inv_mul_cancel₀ (hf t).ne'
    rw [← one_mulVec a, ← h2, ← mulVec_mulVec, h1, mulVec_zero]

/-- `Z_I` is positive semidefinite, at most `1`, and its kernel vanishes on the cell. -/
private theorem trk_cellZ (d : RespData l) (hL : (realL d).IsSymm) {κc : Type*}
    (cell : Site l → κc) (i : κc) :
    (cellZ d cell i).PosSemidef ∧ (∀ a : Site l → ℝ, a ⬝ᵥ (cellZ d cell i *ᵥ a) ≤ a ⬝ᵥ a) ∧
      ∀ w : Site l → ℝ, cellZ d cell i *ᵥ w = 0 → ∀ x, cell x = i → w x = 0 := by
  classical
  obtain ⟨hD, hD1, hDi⟩ := trk_dpow (realL d) hL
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
    exact Matrix.le_iff.1 (cfc_mono h (trk_cont B f) (trk_cont B g))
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
      rw [cellZ, ← hDdef, ← hB, ← cfc_mul _ _ B (trk_cont B _) (trk_cont B _)]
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
private theorem trk_form (d : RespData l) (S : Finset (Site l))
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

/-- One copy in §21.4: for `f = |g|/(βy)` with `g = YΔ`, `S = {f > η}` and `h = f1_S`, the squared
Hilbert–Schmidt norm `Σh_xh_z|Z_{xz}|²` is at most `𝒜𝒩_S(Z)²`, and `c(S) ≤ 𝒜/(Kη²)`, with
`𝒜 = Y²‖Δ‖²/β`. -/
private theorem trk_copy (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (Z : Matrix (Site l) (Site l) ℝ) {Y η : ℝ} (hη : 0 < η) (Δ h : Site l → ℝ)
    (S : Finset (Site l)) (hS : ∀ x, x ∈ S ↔ η < |Y * Δ x| / Real.sqrt (d.β * d.y x) ^ 2)
    (hh : ∀ x, h x = if η < |Y * Δ x| / Real.sqrt (d.β * d.y x) ^ 2 then
      |Y * Δ x| / Real.sqrt (d.β * d.y x) ^ 2 else 0) :
    ∑ x, ∑ z, h x * h z * Z x z ^ 2 ≤
        Y ^ 2 * (∑ x, Δ x ^ 2) / d.β * setSemiSq d S S (Z.map Complex.ofReal) ∧
      ∑ x ∈ S, d.mass x ≤ Y ^ 2 * (∑ x, Δ x ^ 2) / d.β / (d.m * η ^ 2) := by
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  set f : Site l → ℝ := fun x => |Y * Δ x| / Real.sqrt (d.β * d.y x) ^ 2 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hcf : ∀ x, d.mass x * f x ^ 2 = Y ^ 2 * Δ x ^ 2 / d.β / d.m := fun x => by
    have h1 := (hy x).ne'
    have h2 : Real.sqrt (d.β * d.y x) ^ 2 = d.β * d.y x :=
      Real.sq_sqrt (mul_pos hβ (hy x)).le
    simp only [hf]
    rw [h2, RespData.mass, RespData.h, div_pow, sq_abs]
    field_simp
  have hsum : ∑ x, d.mass x * f x ^ 2 = Y ^ 2 * (∑ x, Δ x ^ 2) / d.β / d.m := by
    simp only [hcf]
    rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
  have hhS : ∀ x, x ∉ S → h x = 0 := fun x hx => by
    rw [hh, ite_eq_right (fun h => hx ((hS x).2 h))]
  have hhf : ∀ x, h x ^ 2 ≤ f x ^ 2 := fun x => by
    rw [hh]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (f x)
  constructor
  · have h1 := trk_form d S (Z.map Complex.ofReal) (fun x => Real.sqrt (d.mass x) * h x)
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
    have h4 : ∑ x, (Real.sqrt (d.mass x) * h x) ^ 2 ≤
        Y ^ 2 * (∑ x, Δ x ^ 2) / d.β / d.m := by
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

/-- `y_x > 0` from `|y_x − 1| ≤ 𝔟^{−ϑ}` once `𝔪 ≥ 2^{A_b/ϑ}`. -/
private theorem trk_y {d : RespData l} {Ab ϑ 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (hϑ : 0 < ϑ)
    (h𝔟 : 0 < 𝔟) (h𝔪 : 2 ^ (Ab / ϑ) ≤ 𝔪) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab)
    (hy : ∀ x, |d.y x - 1| ≤ 𝔟 ^ (-ϑ)) (x : Site l) : 0 < d.y x := by
  have h1 : (2 : ℝ) ^ (1 / ϑ) ≤ 𝔟 := by
    have h2 : ((2 : ℝ) ^ (1 / ϑ)) ^ Ab ≤ 𝔟 ^ Ab := by
      rw [← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
      exact h𝔪.trans h𝔪𝔟
    exact (Real.rpow_le_rpow_iff (by positivity) h𝔟.le hAb).1 h2
  have h3 : 𝔟 ^ (-ϑ) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 hϑ.le)).trans_eq ?_
    rw [← Real.rpow_mul zero_le_two, show 1 / ϑ * -ϑ = -1 by field_simp, Real.rpow_neg_one, one_div]
  have := abs_le.1 ((hy x).trans h3)
  linarith

/-! ### Proposition 17, deterministic part -/

/-- The count of §21.4 at admissible copies, before the exponents are collected:
`δ² rank T ≤ 4n²·n·𝒜·C'ρ^γ` once the floor of `ρ` is active on every set of mass at most
`4n²𝒜/(Kδ²)`. -/
private theorem trk_rank {C' : ℝ} {τ κc : Type} [Fintype τ] (hn : 0 < Fintype.card τ)
    (ds : τ → RespData l) (cell : Site l → κc) (i : κc) {K β Y δ B : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hY : 0 < Y) (hδ : 0 < δ) (Δ : Site l → ℝ) (hm : ∀ t, (ds t).m = K) (hb : ∀ t, (ds t).β = β)
    (hy : ∀ t x, 0 < (ds t).y x) (hL : ∀ t, (realL (ds t)).IsSymm)
    (hΔ : ∀ x, cell x ≠ i → Δ x = 0)
    (hB : ∀ t (S : Finset (Site l)), ∑ x ∈ S, (ds t).mass x ≤
        4 * (Fintype.card τ : ℝ) ^ 2 * (Y ^ 2 * (∑ x, Δ x ^ 2) / β) / (K * δ ^ 2) →
      setSemiSq (ds t) S S ((cellZ (ds t) cell i).map Complex.ofReal) ≤ C' * B) :
    δ ^ 2 * ((rest (cellMetric (fun t x => Real.sqrt (β * (ds t).y x))
        fun t => cellZ (ds t) cell i) δ (fun x => Y * Δ x)).rank : ℝ) ≤
      4 * (Fintype.card τ : ℝ) ^ 3 * (Y ^ 2 * (∑ x, Δ x ^ 2) / β) * (C' * B) := by
  classical
  set n : ℝ := (Fintype.card τ : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast hn
  have hr : ∀ t x, 0 < Real.sqrt (β * (ds t).y x) := fun t x =>
    Real.sqrt_pos.2 (mul_pos hβ (hy t x))
  have hZ := fun t => trk_cellZ (ds t) (hL t) cell i
  have hker : ∀ w : Site l → ℝ, cellMetric (fun t x => Real.sqrt (β * (ds t).y x))
      (fun t => cellZ (ds t) cell i) *ᵥ w = 0 → ∀ x, Y * Δ x ≠ 0 → w x = 0 := fun w hw x hx => by
    have hxi : cell x = i := by
      by_contra h
      exact hx (by rw [hΔ x h, mul_zero])
    set u : τ → Site l → ℝ := fun t x => w x / Real.sqrt (β * (ds t).y x) with hu
    have h1 : ∑ t, u t ⬝ᵥ (cellZ (ds t) cell i *ᵥ u t) = 0 := by
      have h2 : w ⬝ᵥ (cellMetric (fun t x => Real.sqrt (β * (ds t).y x))
          (fun t => cellZ (ds t) cell i) *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
      rw [← h2]
      simp only [dotProduct, mulVec, cellMetric, of_apply, Finset.mul_sum, Finset.sum_mul, hu]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc', div_div,
        mul_div_assoc', mul_comm (Real.sqrt _) (Real.sqrt (β * (ds t).y a))]
    have hp : ∀ t, 0 ≤ u t ⬝ᵥ (cellZ (ds t) cell i *ᵥ u t) := fun t => by
      have := (hZ t).1.dotProduct_mulVec_nonneg (u t)
      rwa [star_trivial] at this
    obtain ⟨t⟩ : Nonempty τ := Fintype.card_pos_iff.1 hn
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hp t).1 h1 t (Finset.mem_univ t)
    have h4 : cellZ (ds t) cell i *ᵥ u t = 0 :=
      (hZ t).1.dotProduct_mulVec_zero_iff.1 (by rwa [star_trivial])
    have h5 := (hZ t).2.2 (u t) h4 x hxi
    exact (div_eq_zero_iff.1 h5).resolve_right (hr t x).ne'
  set η : ℝ := δ / (2 * n) with hη
  have hη0 : 0 < η := by positivity
  set h : τ → Site l → ℝ := fun t x =>
    if η < |Y * Δ x| / Real.sqrt (β * (ds t).y x) ^ 2 then
      |Y * Δ x| / Real.sqrt (β * (ds t).y x) ^ 2 else 0 with hh
  have hA0 : 0 ≤ Y ^ 2 * (∑ x, Δ x ^ 2) / β := by positivity
  refine (trk_count _ _ hn (fun t => (hZ t).1) (fun t => (hZ t).2.1) hker hδ h
    fun t x => rfl).trans ?_
  have hone : ∀ t, ∑ x, ∑ z, h t x * h t z * cellZ (ds t) cell i x z ^ 2 ≤
      Y ^ 2 * (∑ x, Δ x ^ 2) / β * (C' * B) := fun t => by
    set S : Finset (Site l) := Finset.univ.filter fun x =>
      η < |Y * Δ x| / Real.sqrt (β * (ds t).y x) ^ 2 with hS
    obtain ⟨h1, h2⟩ := trk_copy (ds t) (by rw [hm]; exact hK) (by rw [hb]; exact hβ) (hy t)
      (cellZ (ds t) cell i) (Y := Y) hη0 Δ (h t) S
      (fun x => by rw [hb, hS, Finset.mem_filter]; simp) (fun x => by rw [hb])
    rw [hb] at h1 h2
    refine h1.trans (mul_le_mul_of_nonneg_left (hB t S (h2.trans (le_of_eq ?_))) hA0)
    rw [hm, hη]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hone t)
    (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Proposition 17 [tr:rank], deterministic part, with `C, 𝔪₀` before the side `l`:
both rank bounds, uniform in the side. -/
theorem tr_rank_det' (C₁ CP CI Cb Cc CK L₁ Ab ϑ : ℝ) (n₀ : ℕ) (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (τ κc : Type) [Fintype τ], 0 < Fintype.card τ → Fintype.card τ ≤ n₀ →
    ∀ (ds : τ → RespData l) (cell : Site l → κc) (i : κc) (K β Y bq : ℝ) (Δ : Site l → ℝ),
    0 < K → 0 < β → 0 < Y → CK⁻¹ ≤ 𝔪 / K → 𝔪 / K ≤ CK * Real.log 𝔪 →
    (∀ t, TrCopy (ds t) cell 𝔪 𝔟 K β C₁ CP CI Cb Cc ϑ) →
    (∀ x, cell x ≠ i → Δ x = 0) →
    Y ^ 2 * (∑ x, Δ x ^ 2) / β ≤ 𝔪 ^ (0.9905 : ℝ) →
    Y ^ 2 * (∑ x, Δ x ^ 2) / β ≤ max (Real.exp L₁) (𝔟 ^ dExp) * bq →
    let T := rest (cellMetric (fun t x => Real.sqrt (β * (ds t).y x)) fun t => cellZ (ds t) cell i)
      (𝔟 ^ (-bcExp)) (fun x => Y * Δ x)
    (T.rank : ℝ) ≤ C * 𝔪 ^ (-(0.00018644 : ℝ)) * (Y ^ 2 * (∑ x, Δ x ^ 2) / β) ∧
      (T.rank : ℝ) ≤ 𝔪 ^ (-(0.00018 : ℝ)) * bq := by
  obtain ⟨C', hC', hcomp⟩ := tr_compress (max C₁ 1) (max CP 1) (by positivity) (by positivity)
  obtain ⟨M₁, hM₁, hlog1⟩ := Free_log_pow_le (8 * (n₀ : ℝ) ^ 2 * max CK 1) 1 (0.0029875 : ℝ) 1
    one_pos (by norm_num)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 8 * ((n₀ : ℝ) ^ 3 + 1) * C' := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  obtain ⟨M₂, -, hlog2⟩ := Free_log_pow_le (C * (Real.exp L₁ + 2)) 0 (0.0000064399 : ℝ) 1
    one_pos (by norm_num)
  refine ⟨C, max 2 (max (2 ^ (Ab / ϑ)) (max M₁ M₂)), hC, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟1 h𝔟2 h𝔪𝔟 l _ τ κc _ hn hnn ds cell i K β Y bq Δ hK hβ hY _ hKup hds hΔ hA1 hA2 T
  simp only [max_le_iff] at h𝔪
  obtain ⟨m2, my, m₁, m₂⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hAb0 : 0 < Ab := by linarith
  have hy : ∀ t x, 0 < (ds t).y x := fun t =>
    trk_y hAb0 hϑ h𝔟0 my h𝔪𝔟 (hds t).2.2.2.2.2.2.2.1
  set 𝒜 : ℝ := Y ^ 2 * (∑ x, Δ x ^ 2) / β with h𝒜
  have h𝒜0 : 0 ≤ 𝒜 := by positivity
  set n : ℝ := (Fintype.card τ : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast hn
  have hnn' : n ≤ n₀ := by rw [hn']; exact_mod_cast hnn
  set δ : ℝ := 𝔟 ^ (-bcExp) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos h𝔟0 _
  have hbc : bcExp = 0.00000625 := by norm_num [bcExp]
  -- the loss in `δ`
  have hδ2 : 1 / δ ^ 2 ≤ 2 * 𝔪 ^ (0.0000125 : ℝ) := by
    have e1 : 1 / δ ^ 2 = 𝔟 ^ (0.0000125 : ℝ) := by
      rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le, one_div, ← Real.rpow_neg h𝔟0.le, hbc]
      norm_num
    rw [e1]
    refine (Real.rpow_le_rpow h𝔟0.le h𝔟2 (by norm_num)).trans ?_
    rw [Real.mul_rpow zero_le_two h𝔪0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔪0.le _)
    calc (2 : ℝ) ^ (0.0000125 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  -- the floor of `ρ` is active
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hfloor : ∀ q : ℝ, q ≤ 4 * n ^ 2 * 𝒜 / (K * δ ^ 2) → trRho 𝔪 q ≤ 𝔪 ^ (-(0.003 : ℝ)) :=
    fun q hq => by
      refine (min_le_right _ _).trans (max_le ?_ le_rfl)
      have h1 : 1 / K ≤ max CK 1 * Real.log 𝔪 / 𝔪 := by
        rw [le_div_iff₀ h𝔪0, one_div_mul_eq_div]
        exact hKup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)
      have h2 : 4 * n ^ 2 * 𝒜 / (K * δ ^ 2) ≤
          4 * (n₀ : ℝ) ^ 2 * 𝔪 ^ (0.9905 : ℝ) * (max CK 1 * Real.log 𝔪 / 𝔪) *
            (2 * 𝔪 ^ (0.0000125 : ℝ)) := by
        have e : 4 * n ^ 2 * 𝒜 / (K * δ ^ 2) = 4 * n ^ 2 * 𝒜 * (1 / K) * (1 / δ ^ 2) := by
          field_simp
        rw [e]
        gcongr
      have h3 := hlog1 𝔪 m₁
      rw [pow_one, one_mul] at h3
      have h4 : 8 * (n₀ : ℝ) ^ 2 * max CK 1 * Real.log 𝔪 ≤ 𝔪 ^ (0.0029875 : ℝ) := by
        refine le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h3
      have e2 : 𝔪 ^ (0.0035 : ℝ) * (4 * (n₀ : ℝ) ^ 2 * 𝔪 ^ (0.9905 : ℝ) *
          (max CK 1 * Real.log 𝔪 / 𝔪) * (2 * 𝔪 ^ (0.0000125 : ℝ))) =
          8 * (n₀ : ℝ) ^ 2 * max CK 1 * Real.log 𝔪 * 𝔪 ^ (-(0.0059875 : ℝ)) := by
        have : 𝔪 ^ (-(0.0059875 : ℝ)) =
            𝔪 ^ (0.0035 : ℝ) * 𝔪 ^ (0.9905 : ℝ) * 𝔪 ^ (0.0000125 : ℝ) / 𝔪 := by
          rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_sub_one h𝔪0.ne']
          norm_num
        rw [this]
        ring
      calc 𝔪 ^ (0.0035 : ℝ) * q ≤ 𝔪 ^ (0.0035 : ℝ) * (4 * (n₀ : ℝ) ^ 2 * 𝔪 ^ (0.9905 : ℝ) *
          (max CK 1 * Real.log 𝔪 / 𝔪) * (2 * 𝔪 ^ (0.0000125 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hq.trans h2) (Real.rpow_nonneg h𝔪0.le _)
        _ ≤ 𝔪 ^ (0.0029875 : ℝ) * 𝔪 ^ (-(0.0059875 : ℝ)) := by
            rw [e2]
            exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h𝔪0.le _)
        _ = 𝔪 ^ (-(0.003 : ℝ)) := by
            rw [← Real.rpow_add h𝔪0]
            norm_num
  -- the set seminorm at the floor
  have hB : ∀ t (S : Finset (Site l)), ∑ x ∈ S, (ds t).mass x ≤ 4 * n ^ 2 * 𝒜 / (K * δ ^ 2) →
      setSemiSq (ds t) S S ((cellZ (ds t) cell i).map Complex.ofReal) ≤
        C' * 𝔪 ^ (-(0.003 * (63 / 950) : ℝ)) := fun t S hq => by
    obtain ⟨hm, hb, hroot, hL, -, -, hT, -, -, hN, -⟩ := hds t
    have hr0 : 0 < 𝔪 ^ (-(0.003 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
    have hT' : TrSets (ds t) 𝔪 (max C₁ 1) := fun S' w hw => by
      refine (hT S' w hw).trans ?_
      have h1 : 0 ≤ trRho 𝔪 (∑ x ∈ S', (ds t).mass x) := hr0.le.trans (trRho_floor h𝔪1).1
      gcongr
      exact le_max_left _ _
    have hN' : ∀ w : ℝ, 1 ≤ w → ∀ x,
        (passiveN (ds t).C w x x).re / ((ds t).m * (ds t).mass x) ≤ max CP 1 := fun w hw x => by
      rw [hm]
      exact (hN w hw x).trans (le_max_left _ _)
    refine (hcomp 𝔪 h𝔪1 l (ds t) κc cell i (by rw [hm]; exact hK) (by rw [hb]; exact hβ) (hy t)
      hroot hL hT' hN' S).trans (mul_le_mul_of_nonneg_left ?_ hC'.le)
    refine (Real.rpow_le_rpow (hr0.le.trans (trRho_floor h𝔪1).1) (hfloor _ hq)
      (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔪0.le]
    norm_num
  have hrank := trk_rank hn ds cell i hK hβ hY hδ0 Δ (fun t => (hds t).1) (fun t => (hds t).2.1)
    hy (fun t => (hds t).2.2.2.1) hΔ hB
  have hfirst : (T.rank : ℝ) ≤ C * 𝔪 ^ (-(0.00018644 : ℝ)) * 𝒜 := by
    have hg0 : 0 < 𝔪 ^ (-(0.003 * (63 / 950) : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
    have h1 : (T.rank : ℝ) ≤ 4 * n ^ 3 * 𝒜 * (C' * 𝔪 ^ (-(0.003 * (63 / 950) : ℝ))) *
        (1 / δ ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]
      exact hrank
    refine h1.trans ?_
    have h2 : 𝔪 ^ (-(0.003 * (63 / 950) : ℝ)) * 𝔪 ^ (0.0000125 : ℝ) ≤
        𝔪 ^ (-(0.00018644 : ℝ)) := by
      rw [← Real.rpow_add h𝔪0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
    have h3 : n ^ 3 ≤ (n₀ : ℝ) ^ 3 + 1 := by
      linarith [pow_le_pow_left₀ hn0.le hnn' 3]
    calc 4 * n ^ 3 * 𝒜 * (C' * 𝔪 ^ (-(0.003 * (63 / 950) : ℝ))) * (1 / δ ^ 2)
        ≤ 4 * ((n₀ : ℝ) ^ 3 + 1) * 𝒜 * (C' * 𝔪 ^ (-(0.003 * (63 / 950) : ℝ))) *
          (2 * 𝔪 ^ (0.0000125 : ℝ)) := by gcongr
      _ = C * (𝔪 ^ (-(0.003 * (63 / 950) : ℝ)) * 𝔪 ^ (0.0000125 : ℝ)) * 𝒜 := by
          rw [hCdef]; ring
      _ ≤ C * 𝔪 ^ (-(0.00018644 : ℝ)) * 𝒜 := by gcongr
  refine ⟨hfirst, hfirst.trans ?_⟩
  -- the second bound
  have hmax : max (Real.exp L₁) (𝔟 ^ dExp) ≤ (Real.exp L₁ + 2) * 𝔪 ^ dExp := by
    have hd : 0 ≤ dExp := by norm_num [dExp]
    have h1 : 1 ≤ 𝔪 ^ dExp := Real.one_le_rpow h𝔪1 hd
    have h2 : 𝔟 ^ dExp ≤ 2 * 𝔪 ^ dExp := by
      refine (Real.rpow_le_rpow h𝔟0.le h𝔟2 hd).trans ?_
      rw [Real.mul_rpow zero_le_two h𝔪0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      calc (2 : ℝ) ^ dExp ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [dExp])
        _ = 2 := Real.rpow_one 2
    have h3 := Real.exp_pos L₁
    exact max_le (by nlinarith) (by nlinarith)
  have hbq : 0 ≤ bq :=
    nonneg_of_mul_nonneg_right (h𝒜0.trans hA2) (lt_max_of_lt_left (Real.exp_pos L₁))
  have h1 := hlog2 𝔪 m₂
  rw [zero_mul, add_zero, one_pow, mul_one] at h1
  calc C * 𝔪 ^ (-(0.00018644 : ℝ)) * 𝒜
      ≤ C * 𝔪 ^ (-(0.00018644 : ℝ)) * ((Real.exp L₁ + 2) * 𝔪 ^ dExp * bq) := by
        refine mul_le_mul_of_nonneg_left (hA2.trans (mul_le_mul_of_nonneg_right hmax hbq)) ?_
        positivity
    _ = C * (Real.exp L₁ + 2) * (𝔪 ^ (-(0.00018644 : ℝ)) * 𝔪 ^ dExp) * bq := by ring
    _ ≤ 𝔪 ^ (0.0000064399 : ℝ) * (𝔪 ^ (-(0.00018644 : ℝ)) * 𝔪 ^ dExp) * bq := by gcongr
    _ = 𝔪 ^ (-(0.00018 : ℝ)) * bq := by
        rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
        norm_num [dExp]

end Anderson2D.PathWarm
