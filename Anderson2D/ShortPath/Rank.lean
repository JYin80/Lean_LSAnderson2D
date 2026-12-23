module

public import Anderson2D.Assign.Defs
public import Anderson2D.PathWarm.TrRank
public import Anderson2D.Assign.Frame

/-!
# The rank of an installation in the transition range

(28.5) [low:M:5] and (28.6) [low:M:6].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.ShortPath

/-- The transition case of `Mt`: `TrCopy` (set bounds at base `𝔪`), the set bounds at base `𝔟`,
and the lines of `MetOK`, at every incoming state. -/
def MtT (CP CI Cb CZ : ℝ) : MtTy := fun Cc θ _ F _ _ _ h j => ∀ j' ≤ j,
  TrCopy (h.pre F j') (h.c.cell j') F.𝔪 F.𝔟 F.K (F.bet j') θ.1 CP CI Cb Cc θ.2 ∧
    TrSets (h.pre F j') F.𝔟 θ.1 ∧ MetOK CZ (h.pre F j') (h.c.cell j')

/-- The transition lines contain `MetOK`. -/
theorem mtT_met (CP CI Cb CZ : ℝ) (hCZ : 0 < CZ) : HasMet (MtT CP CI Cb CZ) :=
  ⟨fun _ => CZ, fun _ _ => hCZ, fun _ _ _ _ _ _ _ _ _ h j' hj' => (h j' hj').2.2⟩

/-! ### The count on the eigenvalues -/

/-- A matrix of rank `0` vanishes. -/
private theorem rank_zero_of {ι : Type*} [Finite ι] (T : Matrix ι ι ℝ) (h : T.rank = 0) :
    T = 0 := by
  classical
  cases nonempty_fintype ι
  rw [rank_eq_finrank_range_toLin T (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι),
    Matrix.toLin_eq_toLin'] at h
  have h1 : LinearMap.range (Matrix.toLin' T) = ⊥ := Submodule.finrank_eq_zero.1 h
  exact Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 h1)

section LinAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a matrix. -/
private theorem rank_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

/-- A function of a real matrix is symmetric. -/
private theorem rank_symm (f : ℝ → ℝ) (M : Matrix ι ι ℝ) : (cfc f M)ᵀ = cfc f M := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

omit [DecidableEq ι] in
/-- The square of a matrix entry sum as a trace: `‖M‖²_HS` of the transpose. -/
private theorem rank_hs_transpose (M : Matrix ι ι ℝ) :
    ∑ x, ∑ z, Mᵀ x z ^ 2 = ∑ x, ∑ z, M x z ^ 2 := by
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq ι] in
/-- A contraction on the left does not increase the Hilbert–Schmidt sum. -/
private theorem rank_hs_left {N : Matrix ι ι ℝ} (hN : ∀ v, ∑ x, (N *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2)
    (M : Matrix ι ι ℝ) : ∑ x, ∑ z, (N * M) x z ^ 2 ≤ ∑ x, ∑ z, M x z ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x z => M x z ^ 2)]
  exact Finset.sum_le_sum fun z _ => hN fun x => M x z

omit [DecidableEq ι] in
/-- The transpose of a contraction is a contraction. -/
private theorem rank_contr_transpose {N : Matrix ι ι ℝ}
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
private theorem rank_metric {V : Matrix ι ι ℝ} (hV : V.PosSemidef) :
    let A := cfc Real.sqrt V
    let W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V
    A * A = V ∧ V * W = A ∧ W * A = A * W ∧ (A * W) * (A * W) = A * W ∧ V * (A * W) = V := by
  intro A W
  have hs : IsSelfAdjoint V := hV.isHermitian
  have hsp : ∀ t ∈ spectrum ℝ V, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hV.nonneg ht
  have hc := rank_cont V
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
private theorem rank_spec_count {V : Matrix ι ι ℝ} (hV : V.PosSemidef) {g : ι → ℝ}
    (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0) (δ : ℝ)
    (hS : (scaled V g).IsHermitian) :
    (rest V δ g).rank ≤ Fintype.card {k // δ < |hS.eigenvalues k|} := by
  obtain ⟨-, -, hWA, -, hVP⟩ := rank_metric hV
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
    rwa [transpose_mul, transpose_mul, diagonal_transpose, hA, hW, rank_symm, rank_symm] at this
  have hg : diagonal g = W * scaled V g * W := by
    have h : W * scaled V g * W = W * A * diagonal g * (A * W) := by
      simp only [scaled, ← hA, Matrix.mul_assoc]
    rw [h, hPg, hgP]
  have hT : rest V δ g = W * (scaled V g - phi V δ g) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hg, rest, install]
  have hdiff : scaled V g - phi V δ g =
      cfc (fun t : ℝ => t - if |t| ≤ δ then t else 0) (scaled V g) := by
    rw [cfc_sub (fun t : ℝ => t) _ (scaled V g) (rank_cont _ _) (rank_cont _ _),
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
private theorem rank_count {τ : Type*} [Fintype τ] (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ)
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
  obtain ⟨hAA, hVW, hWA, hPP, -⟩ := rank_metric hV
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hAt : Aᵀ = A := rank_symm _ _
  have hWt : Wᵀ = W := rank_symm _ _
  have hSt : (scaled V g)ᵀ = scaled V g := by
    simp only [scaled, ← hA, transpose_mul, diagonal_transpose, hAt, Matrix.mul_assoc]
  have hS : (scaled V g).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSt
  -- the square roots of the copies
  set Q : τ → Matrix ι ι ℝ := fun t => cfc Real.sqrt (Z t) with hQ
  have hQt : ∀ t, (Q t)ᵀ = Q t := fun t => rank_symm _ _
  have hQQ : ∀ t, Q t * Q t = Z t := fun t => (rank_metric (hZ t)).1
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
    rw [e1, ← rank_hs_transpose, transpose_mul]
    refine (rank_hs_left hUc _).trans ?_
    rw [transpose_mul, hHt]
    exact rank_hs_left (rank_contr_transpose (hN1 t)) _
  have hcount := rank_spec_count hV hker δ hS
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

/-- A function `f` of a symmetric matrix with `f² ≤ c` on the spectrum has `‖f(V)u‖² ≤ c‖u‖²`. -/
private theorem rank_cfc_sq (V : Matrix ι ι ℝ) (hV : V.IsHermitian) (f : ℝ → ℝ) {c : ℝ}
    (hf : ∀ t ∈ spectrum ℝ V, f t ^ 2 ≤ c) (u : ι → ℝ) :
    ∑ x, (cfc f V *ᵥ u) x ^ 2 ≤ c * ∑ x, u x ^ 2 := by
  have h1 : ∑ x, (cfc f V *ᵥ u) x ^ 2 = u ⬝ᵥ (cfc (fun t => f t ^ 2) V *ᵥ u) := by
    have e : cfc (fun t => f t ^ 2) V = (cfc f V)ᵀ * cfc f V := by
      rw [rank_symm, ← cfc_mul f f V (rank_cont V _) (rank_cont V _)]
      exact cfc_congr fun t _ => sq (f t)
    rw [e, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    simp only [dotProduct, sq]
  have h2 : (c • (1 : Matrix ι ι ℝ) - cfc (fun t => f t ^ 2) V).PosSemidef := by
    have hs : IsSelfAdjoint V := hV
    open scoped MatrixOrder in
    refine Matrix.le_iff.1 ?_
    open scoped MatrixOrder in
    have h : cfc (fun t => f t ^ 2) V ≤ cfc (fun _ => c) V :=
      cfc_mono hf (rank_cont V _) (rank_cont V _)
    rwa [cfc_const c V hs, Algebra.algebraMap_eq_smul_one] at h
  have h3 := h2.dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h3
  have h4 : u ⬝ᵥ u = ∑ x, u x ^ 2 := by simp only [dotProduct, sq]
  rw [h1, ← h4]
  linarith

/-- The remainder of (15.2) [co:rank] vanishes at a displacement below the cutoff: `|g| ≤ t`,
`V ≤ Λ` and `tΛ ≤ δ`. -/
private theorem rank_clip {V : Matrix ι ι ℝ} (hV : V.PosSemidef) {g : ι → ℝ}
    (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0) {t Λ δ : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ x, |g x| ≤ t) (hΛ : ∀ v : ι → ℝ, v ⬝ᵥ (V *ᵥ v) ≤ Λ * ∑ x, v x ^ 2)
    (h : t * Λ ≤ δ) : rest V δ g = 0 := by
  obtain ⟨hAA, -⟩ := rank_metric hV
  set A := cfc Real.sqrt V with hA
  have hAt : Aᵀ = A := rank_symm _ _
  have hSt : (scaled V g)ᵀ = scaled V g := by
    simp only [scaled, ← hA, transpose_mul, diagonal_transpose, hAt, Matrix.mul_assoc]
  have hS : (scaled V g).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSt
  have hsmall : ∀ k, |hS.eigenvalues k| ≤ δ := fun k => by
    set v : ι → ℝ := ⇑(hS.eigenvectorBasis k) with hv
    have hv1 : ∑ x, v x ^ 2 = 1 := by
      have := hS.eigenvectorBasis.orthonormal.1 k
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs]
    have hvv : v ⬝ᵥ v = 1 := by
      rw [← hv1]
      simp only [dotProduct, sq]
    have h1 : hS.eigenvalues k = v ⬝ᵥ (scaled V g *ᵥ v) := by
      rw [hv, hS.mulVec_eigenvectorBasis k, ← hv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    have h2 : v ⬝ᵥ (scaled V g *ᵥ v) = ∑ x, g x * (A *ᵥ v) x ^ 2 := by
      rw [scaled, ← hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, hAt, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mulVec_diagonal]
      ring
    have h3 : ∑ x, (A *ᵥ v) x ^ 2 = v ⬝ᵥ (V *ᵥ v) := by
      rw [← hAA, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hAt]
      simp only [dotProduct, sq]
    rw [h1, h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |g x * (A *ᵥ v) x ^ 2| ≤ ∑ x, t * (A *ᵥ v) x ^ 2 :=
          Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ((A *ᵥ v) x))]
            exact mul_le_mul_of_nonneg_right (ht x) (sq_nonneg _)
      _ = t * (v ⬝ᵥ (V *ᵥ v)) := by rw [← Finset.mul_sum, h3]
      _ ≤ t * Λ := by
          refine mul_le_mul_of_nonneg_left ((hΛ v).trans (le_of_eq ?_)) ht0
          rw [hv1, mul_one]
      _ ≤ δ := h
  have h0 : Fintype.card {k // δ < |hS.eigenvalues k|} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun k => (not_lt.2 (hsmall k.val)) k.property⟩
  exact rank_zero_of _ (Nat.le_zero.1 ((rank_spec_count hV hker δ hS).trans_eq h0))

/-- (15.1) [co:metric] in a metric with spectrum in `{0} ∪ [κ⁻¹, ∞)`: the installation of the cut at
`δ ≤ 1` is symmetric of operator norm at most `κ`. -/
private theorem rank_block {V : Matrix ι ι ℝ} (hV : V.PosSemidef) {κ δ : ℝ} (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hsp : ∀ t ∈ spectrum ℝ V, t = 0 ∨ κ⁻¹ ≤ t) (g : ι → ℝ) :
    SymOpLe (install V (phi V δ g)) κ := by
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hWt : Wᵀ = W := rank_symm _ _
  have hSt : (scaled V g)ᵀ = scaled V g := by
    simp only [scaled, transpose_mul, diagonal_transpose, rank_symm, Matrix.mul_assoc]
  have hS : (scaled V g).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSt
  have hΦt : (phi V δ g)ᵀ = phi V δ g := rank_symm _ _
  have hΦ : ∀ u : ι → ℝ, ∑ x, (phi V δ g *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2 := fun u => by
    refine rank_cfc_sq _ hS _ (fun t _ => ?_) u
    split_ifs with h
    · exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    · rw [zero_pow two_ne_zero]
      positivity
  have hWb : ∀ u : ι → ℝ, ∑ x, (W *ᵥ u) x ^ 2 ≤ κ * ∑ x, u x ^ 2 := fun u => by
    refine rank_cfc_sq _ hV.isHermitian _ (fun t ht => ?_) u
    rcases hsp t ht with h | h
    · rw [h, Real.sqrt_zero, _root_.inv_zero, zero_pow two_ne_zero]
      exact hκ.le
    · have ht0 : 0 < t := lt_of_lt_of_le (inv_pos.2 hκ) h
      rw [inv_pow, Real.sq_sqrt ht0.le]
      exact inv_le_of_inv_le₀ hκ h
  refine ⟨?_, fun u => ?_⟩
  · change (W * phi V δ g * W)ᵀ = W * phi V δ g * W
    rw [transpose_mul, transpose_mul, hWt, hΦt, Matrix.mul_assoc]
  · change ∑ x, ((W * phi V δ g * W) *ᵥ u) x ^ 2 ≤ _
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have h0 : 0 ≤ ∑ x, u x ^ 2 := by positivity
    have h1 := hWb (phi V δ g *ᵥ (W *ᵥ u))
    have h2 := hΦ (W *ᵥ u)
    have h3 := hWb u
    have h4 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ hδ1
    calc ∑ x, (W *ᵥ (phi V δ g *ᵥ (W *ᵥ u))) x ^ 2
        ≤ κ * (1 * (κ * ∑ x, u x ^ 2)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hκ.le)
          exact mul_le_mul h4 h3 (by positivity) zero_le_one
      _ = κ ^ 2 * ∑ x, u x ^ 2 := by ring

end LinAlg

/-! ### The metric that sums several copies -/

section Copies

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- The form of `Σ_t R_t⁻¹Z_tR_t⁻¹` is the sum of the forms of `Z_t` at `R_t⁻¹w`. -/
private theorem rank_metric_form (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ (cellMetric r Z *ᵥ w) =
      ∑ t, (fun x => w x / r t x) ⬝ᵥ (Z t *ᵥ fun x => w x / r t x) := by
  simp only [dotProduct, mulVec, cellMetric, of_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

omit [Fintype ι] in
/-- The metric of positive semidefinite copies is positive semidefinite. -/
private theorem rank_metric_psd [Finite ι] (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ)
    (hZ : ∀ t, (Z t).PosSemidef) : (cellMetric r Z).PosSemidef := by
  cases nonempty_fintype ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext x z
    rw [conjTranspose_apply, star_trivial, cellMetric, of_apply, of_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : Z t z x = Z t x z := by simpa using (hZ t).isHermitian.apply x z
    rw [this, mul_comm (r t z)]
  · rw [star_trivial, rank_metric_form]
    refine Finset.sum_nonneg fun t _ => ?_
    have := (hZ t).dotProduct_mulVec_nonneg (fun x => w x / r t x)
    rwa [star_trivial] at this

/-- The metric of at least one copy has no kernel on the sites on which no copy has one. -/
private theorem rank_metric_ker (r : τ → ι → ℝ) (Z : τ → Matrix ι ι ℝ) (hr : ∀ t x, 0 < r t x)
    (hZ : ∀ t, (Z t).PosSemidef) (S : ι → Prop)
    (hker : ∀ t (w : ι → ℝ), Z t *ᵥ w = 0 → ∀ x, S x → w x = 0) (hn : 0 < Fintype.card τ)
    (w : ι → ℝ) (hw : cellMetric r Z *ᵥ w = 0) (x : ι) (hx : S x) : w x = 0 := by
  have h1 : ∑ t, (fun x => w x / r t x) ⬝ᵥ (Z t *ᵥ fun x => w x / r t x) = 0 := by
    rw [← rank_metric_form, hw, dotProduct_zero]
  have hp : ∀ t, 0 ≤ (fun x => w x / r t x) ⬝ᵥ (Z t *ᵥ fun x => w x / r t x) := fun t => by
    have := (hZ t).dotProduct_mulVec_nonneg (fun x => w x / r t x)
    rwa [star_trivial] at this
  obtain ⟨t⟩ : Nonempty τ := Fintype.card_pos_iff.1 hn
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hp t).1 h1 t (Finset.mem_univ t)
  have h4 : (Z t *ᵥ fun x => w x / r t x) = 0 :=
    (hZ t).dotProduct_mulVec_zero_iff.1 (by rwa [star_trivial])
  exact (div_eq_zero_iff.1 (hker t _ h4 x hx)).resolve_right (hr t x).ne'

/-- The count of §21.4 over copies whose kernels vanish on the sites `S`: if `Σh_th_tZ_t² ≤ B` for
every copy, `h_t = f_t` on `{f_t > δ/(2n)}` and `f_t = |g|/r_t²`, then `δ² rank T ≤ 4n³B`. -/
private theorem rank_sum_le [DecidableEq ι] (hn : 0 < Fintype.card τ) (r : τ → ι → ℝ)
    (Z : τ → Matrix ι ι ℝ) (hr : ∀ t x, 0 < r t x) (hZ : ∀ t, (Z t).PosSemidef)
    (hZ1 : ∀ t (a : ι → ℝ), a ⬝ᵥ (Z t *ᵥ a) ≤ a ⬝ᵥ a) (S : ι → Prop)
    (hker : ∀ t (w : ι → ℝ), Z t *ᵥ w = 0 → ∀ x, S x → w x = 0)
    (g : ι → ℝ) (hg : ∀ x, ¬ S x → g x = 0) {δ B : ℝ} (hδ : 0 < δ) (h : τ → ι → ℝ)
    (hh : ∀ t x, h t x =
      if δ / (2 * Fintype.card τ) < |g x| / r t x ^ 2 then |g x| / r t x ^ 2 else 0)
    (hB : ∀ t, ∑ x, ∑ z, h t x * h t z * Z t x z ^ 2 ≤ B) :
    δ ^ 2 * ((rest (cellMetric r Z) δ g).rank : ℝ) ≤ 4 * (Fintype.card τ : ℝ) ^ 3 * B := by
  have hVker : ∀ w : ι → ℝ, cellMetric r Z *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0 :=
    fun w hw x hx => rank_metric_ker r Z hr hZ S hker hn w hw x
      (not_not.1 fun hS => hx (hg x hS))
  refine (rank_count r Z hn hZ hZ1 hVker hδ h hh).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hB t)
    (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Copies

/-! ### The cell operator and the large set of one copy -/

section Cell

variable {l : ℕ} [NeZero l]

/-- `𝔇 = |C|^{.98}` is positive semidefinite, at most `1`, and injective. -/
private theorem rank_dpow (L : Matrix (Site l) (Site l) ℝ) (hL : L.IsSymm) :
    (dpow 0.98 L).PosSemidef ∧ (∀ a : Site l → ℝ, a ⬝ᵥ (dpow 0.98 L *ᵥ a) ≤ a ⬝ᵥ a) ∧
      ∀ a : Site l → ℝ, a ⬝ᵥ (dpow 0.98 L *ᵥ a) = 0 → a = 0 := by
  have hLs : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hf : ∀ t : ℝ, 0 < (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) := fun t => by positivity
  have hmono : ∀ {f g : ℝ → ℝ}, (∀ t, f t ≤ g t) → (cfc g L - cfc f L).PosSemidef :=
    fun {f g} h => by
      open scoped MatrixOrder in
      exact Matrix.le_iff.1 (cfc_mono (fun t _ => h t) (rank_cont L f) (rank_cont L g))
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
      rw [dpow, ← cfc_mul _ _ L (rank_cont L _) (rank_cont L _), ← cfc_const_one ℝ L hLs]
      exact cfc_congr fun t _ => inv_mul_cancel₀ (hf t).ne'
    rw [← one_mulVec a, ← h2, ← mulVec_mulVec, h1, mulVec_zero]

/-- `Z_I` is positive semidefinite, at most `1`, and its kernel vanishes on the cell. -/
private theorem rank_cellZ (d : RespData l) (hL : (realL d).IsSymm) {κc : Type*}
    (cell : Site l → κc) (i : κc) :
    (cellZ d cell i).PosSemidef ∧ (∀ a : Site l → ℝ, a ⬝ᵥ (cellZ d cell i *ᵥ a) ≤ a ⬝ᵥ a) ∧
      ∀ w : Site l → ℝ, cellZ d cell i *ᵥ w = 0 → ∀ x, cell x = i → w x = 0 := by
  classical
  obtain ⟨hD, hD1, hDi⟩ := rank_dpow (realL d) hL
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
    exact Matrix.le_iff.1 (cfc_mono h (rank_cont B f) (rank_cont B g))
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
      rw [cellZ, ← hDdef, ← hB, ← cfc_mul _ _ B (rank_cont B _) (rank_cont B _)]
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
private theorem rank_form (d : RespData l) (S : Finset (Site l))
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
private theorem rank_copy (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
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
  · have h1 := rank_form d S (Z.map Complex.ofReal) (fun x => Real.sqrt (d.mass x) * h x)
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
private theorem rank_y {d : RespData l} {Ab ϑ 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (hϑ : 0 < ϑ)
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

end Cell

/-! ### Carrying a copy to another square -/

section Transfer

/-- A sum over the image of the sites `S` under a map that is injective on `S`. -/
private theorem rank_sum_image {α β : Type*} [Fintype α] [Fintype β] (S : α → Prop) (e : α → β)
    (he : Set.InjOn e {x | S x}) (F : β → ℝ) (G : α → ℝ)
    (hF : ∀ y, (∀ x, S x → e x ≠ y) → F y = 0) (hG : ∀ x, ¬ S x → G x = 0)
    (h : ∀ x, S x → F (e x) = G x) : ∑ y, F y = ∑ x, G x := by
  classical
  have h1 : ∑ y ∈ (Finset.univ.filter S).image e, F y = ∑ y, F y :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hF y fun x hx hxy =>
      hy (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, hxy⟩)
  have h2 : ∑ x ∈ Finset.univ.filter S, G x = ∑ x, G x :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hG x fun h =>
      hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rw [← h1, ← h2, Finset.sum_image]
  · exact Finset.sum_congr rfl fun x hx => h x (Finset.mem_filter.1 hx).2
  · exact fun a ha b hb hab => he (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab

/-- A vector on the sites `S` carried along a map that is injective on `S`, extended by `0`. -/
private theorem rank_push {α β : Type*} (S : α → Prop) (e : α → β) (he : Set.InjOn e {x | S x})
    (a : α → ℝ) : ∃ b : β → ℝ, (∀ x, S x → b (e x) = a x) ∧
      ∀ y, (∀ x, S x → e x ≠ y) → b y = 0 := by
  have hf : Function.Injective fun x : {x // S x} => e x.val :=
    fun x y h => Subtype.ext (he x.property y.property h)
  refine ⟨Function.extend (fun x : {x // S x} => e x.val) (fun x => a x.val) 0,
    fun x hx => hf.extend_apply _ _ ⟨x, hx⟩, fun y hy => ?_⟩
  exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy x.val x.property hx

/-- A positive semidefinite contraction on the square of side `l`, pulled back to the sites `S`
along a map that is injective on `S` with values where it has no kernel, keeps these properties and
a lower bound of its form. -/
private theorem rank_pull {ι : Type*} [Fintype ι] {l : ℕ} [NeZero l] (S : ι → Prop)
    [DecidablePred S] (e : ι → Site l) (he : Set.InjOn e {x | S x})
    (Z₀ : Matrix (Site l) (Site l) ℝ) (Z : Matrix ι ι ℝ)
    (hZ : Z = of fun x y => if S x ∧ S y then Z₀ (e x) (e y) else 0) (h0 : Z₀.PosSemidef)
    (h1 : ∀ a : Site l → ℝ, a ⬝ᵥ (Z₀ *ᵥ a) ≤ a ⬝ᵥ a) (P : Site l → Prop)
    (hP : ∀ x, S x → P (e x))
    (hk : ∀ w : Site l → ℝ, Z₀ *ᵥ w = 0 → ∀ y, P y → w y = 0) (c : ℝ)
    (hlow : ∀ v : Site l → ℝ, (∀ y, ¬ P y → v y = 0) → c * ∑ y, v y ^ 2 ≤ v ⬝ᵥ (Z₀ *ᵥ v)) :
    Z.PosSemidef ∧ (∀ a : ι → ℝ, a ⬝ᵥ (Z *ᵥ a) ≤ a ⬝ᵥ a) ∧
      (∀ w : ι → ℝ, Z *ᵥ w = 0 → ∀ x, S x → w x = 0) ∧
      ∀ v : ι → ℝ, (∀ x, ¬ S x → v x = 0) → c * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (Z *ᵥ v) := by
  have key : ∀ a : ι → ℝ, ∃ b : Site l → ℝ, a ⬝ᵥ (Z *ᵥ a) = b ⬝ᵥ (Z₀ *ᵥ b) ∧
      ∑ y, b y ^ 2 = ∑ x, (if S x then a x ^ 2 else 0) ∧ (∀ x, S x → b (e x) = a x) ∧
      ∀ y, (∀ x, S x → e x ≠ y) → b y = 0 := fun a => by
    obtain ⟨b, hb1, hb0⟩ := rank_push S e he a
    refine ⟨b, ?_, ?_, hb1, hb0⟩
    · symm
      refine rank_sum_image S e he _ _ (fun y hy => by rw [hb0 y hy, zero_mul])
        (fun x hx => ?_) fun x hx => ?_
      · have : (Z *ᵥ a) x = 0 := Finset.sum_eq_zero fun y _ => by
          change Z x y * a y = 0
          rw [hZ, of_apply, ite_eq_right fun h => hx h.1, zero_mul]
        rw [this, mul_zero]
      · rw [hb1 x hx]
        congr 1
        refine rank_sum_image S e he (fun v => Z₀ (e x) v * b v) (fun y => Z x y * a y)
          (fun v hv => by rw [hb0 v hv, mul_zero]) (fun y hy => ?_) fun y hy => ?_
        · rw [hZ, of_apply, ite_eq_right fun h => hy h.2, zero_mul]
        · rw [hb1 y hy, hZ, of_apply, ite_eq_left ⟨hx, hy⟩]
    · exact rank_sum_image S e he _ _ (fun y hy => by rw [hb0 y hy, zero_pow two_ne_zero])
        (fun x hx => ite_eq_right hx) fun x hx => by rw [hb1 x hx, ite_eq_left hx]
  have hsym : Z.IsHermitian := by
    ext x y
    have h := h0.isHermitian.apply (e x) (e y)
    rw [star_trivial] at h
    rw [conjTranspose_apply, star_trivial, hZ, of_apply, of_apply]
    by_cases hx : S x <;> by_cases hy : S y <;> simp [hx, hy, h]
  have hpos : ∀ b : Site l → ℝ, 0 ≤ b ⬝ᵥ (Z₀ *ᵥ b) := fun b => by
    have := h0.dotProduct_mulVec_nonneg b
    rwa [star_trivial] at this
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hsym fun a => ?_, fun a => ?_,
    fun w hw x hx => ?_, fun v hv => ?_⟩
  · obtain ⟨b, hb, -⟩ := key a
    rw [star_trivial, hb]
    exact hpos b
  · obtain ⟨b, hb, hsq, -⟩ := key a
    rw [hb]
    refine (h1 b).trans ?_
    have e1 : b ⬝ᵥ b = ∑ y, b y ^ 2 := by simp only [dotProduct, sq]
    rw [e1, hsq]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · rw [sq]
    · exact mul_self_nonneg _
  · obtain ⟨b, hb, -, hb1, -⟩ := key w
    rw [hw, dotProduct_zero] at hb
    have h2 : Z₀ *ᵥ b = 0 := h0.dotProduct_mulVec_zero_iff.1 (by rw [star_trivial, ← hb])
    rw [← hb1 x hx]
    exact hk b h2 _ (hP x hx)
  · obtain ⟨b, hb, hsq, -, hb0⟩ := key v
    have e1 : ∑ y, b y ^ 2 = ∑ x, v x ^ 2 := by
      rw [hsq]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rfl
      · rw [hv x hx, zero_pow two_ne_zero]
    rw [hb, ← e1]
    exact hlow b fun y hy => hb0 y fun x hx hxy => hy (hxy ▸ hP x hx)

end Transfer

/-! ### The two rows of the count -/

/-- `𝔟^a ≤ 2𝔪^a` for `𝔟 ≤ 2𝔪` and `0 ≤ a ≤ 1`. -/
private theorem rank_two_mul {𝔟 𝔪 a : ℝ} (h𝔟 : 0 ≤ 𝔟) (h𝔪 : 0 ≤ 𝔪) (h : 𝔟 ≤ 2 * 𝔪)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) : 𝔟 ^ a ≤ 2 * 𝔪 ^ a := by
  refine (Real.rpow_le_rpow h𝔟 h ha).trans ?_
  rw [Real.mul_rpow zero_le_two h𝔪]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔪 _)
  calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two ha1
    _ = 2 := Real.rpow_one 2

/-- (28.5) [low:M:5], (28.6) [low:M:6] for copies that live on the square of side `l` and are pulled
back to the sites `S` of another index set: the floor of `ρ` on base `𝔟` gives the rank bound up to
`𝔪𝔟^{−.0105}`, the floor on base `𝔪` gives exact installation up to `10𝔪^{.00014}`. -/
private theorem rank_rows (C₁ CP CI Cb Cc CK Ab ϑ : ℝ) (n₀ : ℕ) (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (ι τ κc : Type) [Fintype ι] [DecidableEq ι] [Fintype τ],
    0 < Fintype.card τ → Fintype.card τ ≤ n₀ →
    ∀ (ds : τ → RespData l) (cell : τ → Site l → κc) (i : κc) (e : τ → ι → Site l) (S : ι → Prop)
      (Z : τ → Matrix ι ι ℝ) (K β δ' bq : ℝ) (z : ι → ℝ),
    0 < K → 0 < β → 𝔪 / K ≤ CK * Real.log 𝔪 ^ 2 → 𝔟 ^ (-bcExp) / 2 ≤ δ' →
    (∀ t, TrCopy (ds t) (cell t) 𝔪 𝔟 K β C₁ CP CI Cb Cc ϑ ∧ TrSets (ds t) 𝔟 C₁) →
    (∀ t, Set.InjOn (e t) {x | S x}) →
    (∀ t x y, S x → S y → Z t x y = cellZ (ds t) (cell t) i (e t x) (e t y)) →
    (∀ t, (Z t).PosSemidef) → (∀ t (a : ι → ℝ), a ⬝ᵥ (Z t *ᵥ a) ≤ a ⬝ᵥ a) →
    (∀ t (w : ι → ℝ), Z t *ᵥ w = 0 → ∀ x, S x → w x = 0) →
    (∀ x, ¬ S x → z x = 0) → (∑ x, z x ^ 2) / β ≤ 𝔟 ^ bjExp * bq →
    (bq ≤ 𝔪 * 𝔟 ^ (-(0.0105 : ℝ)) →
        ((rest (cellMetric (fun t x => Real.sqrt (β * (ds t).y (e t x))) Z) δ' z).rank : ℝ) ≤
          𝔟 ^ (-(0.00018 : ℝ)) * bq) ∧
      (bq ≤ 10 * 𝔪 ^ (0.00014 : ℝ) →
        rest (cellMetric (fun t x => Real.sqrt (β * (ds t).y (e t x))) Z) δ' z = 0) := by
  obtain ⟨C', hC', hcomp⟩ := tr_compress (max C₁ 1) (max CP 1) (by positivity) (by positivity)
  obtain ⟨CK', hCK'⟩ : ∃ CK' : ℝ, CK' = max CK 1 := ⟨_, rfl⟩
  have hCK0 : 0 < CK' := by rw [hCK']; positivity
  have hCKle : CK ≤ CK' := by rw [hCK']; exact le_max_left _ _
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨B₁, hB₁, hlog1⟩ := Free_log_pow_le (16 * (n₀ : ℝ) ^ 2 * CK' * Ab ^ 2) 1
    (0.003984375 : ℝ) 2 two_pos (by norm_num)
  obtain ⟨B₂, hB₂, hlog2⟩ := Free_log_pow_le (16 * (n₀ : ℝ) ^ 3 * C') 0 (0.000003322 : ℝ) 1
    one_pos (by norm_num)
  obtain ⟨B₃, -, hlog3⟩ := Free_log_pow_le (640 * (n₀ : ℝ) ^ 2 * CK') 1 (0.99 : ℝ) 2 two_pos
    (by norm_num)
  obtain ⟨B₄, -, hlog4⟩ := Free_log_pow_le (640 * (n₀ : ℝ) ^ 3 * C' + 1) 0 (0.000043 : ℝ) 1
    one_pos (by norm_num)
  refine ⟨max 1 (max (2 ^ (Ab / ϑ)) (max (B₁ ^ Ab) (max (B₂ ^ Ab) (max B₃ B₄)))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟1 h𝔟2 h𝔪𝔟 l _ ι τ κc _ _ _ hn hnn ds cell i e S Z K β δ' bq z hK hβ hKup
    hδ' hds he hZe hZ hZ1 hZk hz hA
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪1, my, m1, m2, m3, m4⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hroot𝔟 : ∀ B : ℝ, 1 ≤ B → B ^ Ab ≤ 𝔪 → B ≤ 𝔟 := fun B hB h =>
    (Real.rpow_le_rpow_iff (by linarith) h𝔟0.le hAb0).1 (h.trans h𝔪𝔟)
  have b1 := hroot𝔟 B₁ hB₁ m1
  have b2 := hroot𝔟 B₂ hB₂ m2
  have hy : ∀ t x, 0 < (ds t).y x := fun t =>
    rank_y hAb0 hϑ h𝔟0 my h𝔪𝔟 (hds t).1.2.2.2.2.2.2.2.1
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : ℝ, 𝒜 = (∑ x, z x ^ 2) / β := ⟨_, rfl⟩
  rw [← h𝒜] at hA
  have h𝒜0 : 0 ≤ 𝒜 := by rw [h𝒜]; positivity
  have hbq : 0 ≤ bq :=
    nonneg_of_mul_nonneg_right (h𝒜0.trans hA) (Real.rpow_pos_of_pos h𝔟0 _)
  set n : ℝ := (Fintype.card τ : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast hn
  have hnn' : n ≤ n₀ := by rw [hn']; exact_mod_cast hnn
  have hδ0 : 0 < δ' := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos h𝔟0 _) two_pos) hδ'
  set T := rest (cellMetric (fun t x => Real.sqrt (β * (ds t).y (e t x))) Z) δ' z with hTdef
  -- the loss in the cutoff
  have hδ2 : 1 / δ' ^ 2 ≤ 4 * 𝔟 ^ (2 * bcExp) := by
    have h1 : (𝔟 ^ (-bcExp) / 2) ^ 2 ≤ δ' ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg h𝔟0.le _) two_pos.le) hδ' 2
    have h2 : (𝔟 ^ (-bcExp)) ^ 2 = (𝔟 ^ (2 * bcExp))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le, ← Real.rpow_neg h𝔟0.le]
      congr 1
      push_cast
      ring
    have h3 : 0 < 𝔟 ^ (2 * bcExp) := Real.rpow_pos_of_pos h𝔟0 _
    rw [div_pow, h2] at h1
    rw [div_le_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * 𝔟 ^ (2 * bcExp) by positivity)
    refine le_trans (le_of_eq ?_) h4
    field_simp
    ring
  have hK1 : 1 / K ≤ CK' * Real.log 𝔪 ^ 2 / 𝔪 := by
    rw [le_div_iff₀ h𝔪0, one_div_mul_eq_div]
    exact hKup.trans (mul_le_mul_of_nonneg_right hCKle (sq_nonneg _))
  -- the count at a base whose floor is active
  have hgen : ∀ Ξ : ℝ, 1 ≤ Ξ → (∀ t, TrSets (ds t) Ξ C₁) →
      4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) ≤ Ξ ^ (-(0.0065 : ℝ)) →
      δ' ^ 2 * (T.rank : ℝ) ≤ 4 * n ^ 3 * (𝒜 * (C' * Ξ ^ (-(0.003 * (63 / 950) : ℝ)))) := by
    intro Ξ hΞ hT hmass
    have hΞ0 : 0 < Ξ := by linarith
    refine rank_sum_le hn _ Z (fun t x => Real.sqrt_pos.2 (mul_pos hβ (hy t _))) hZ hZ1 S hZk z
      hz hδ0 (fun t x => if δ' / (2 * Fintype.card τ) < |z x| /
          Real.sqrt (β * (ds t).y (e t x)) ^ 2 then
        |z x| / Real.sqrt (β * (ds t).y (e t x)) ^ 2 else 0) (fun t x => rfl) fun t => ?_
    obtain ⟨hm, hb, hroot, hL, -, -, -, -, -, hN, -⟩ := (hds t).1
    obtain ⟨b, hb1, hb0⟩ := rank_push S (e t) (he t) z
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ' / (2 * n) := ⟨_, rfl⟩
    have hη0 : 0 < η := by rw [hη]; positivity
    rw [← hn', ← hη]
    obtain ⟨h', hh'⟩ : ∃ h' : Site l → ℝ, h' = fun y =>
        if η < |b y| / Real.sqrt ((ds t).β * (ds t).y y) ^ 2 then
          |b y| / Real.sqrt ((ds t).β * (ds t).y y) ^ 2 else 0 := ⟨_, rfl⟩
    obtain ⟨Sf, hSf⟩ : ∃ Sf : Finset (Site l), Sf = Finset.univ.filter fun y =>
        η < |b y| / Real.sqrt ((ds t).β * (ds t).y y) ^ 2 := ⟨_, rfl⟩
    have h1m : 0 < (ds t).m := by rw [hm]; exact hK
    have h1b : 0 < (ds t).β := by rw [hb]; exact hβ
    obtain ⟨hform, hmassS⟩ := rank_copy (ds t) h1m h1b (hy t) (cellZ (ds t) (cell t) i) (Y := 1)
      hη0 b h' Sf (fun y => by rw [one_mul, hSf, Finset.mem_filter]; simp)
      (fun y => by rw [one_mul, hh'])
    have hbz : ∑ y, b y ^ 2 = ∑ x, z x ^ 2 :=
      rank_sum_image S (e t) (he t) _ _ (fun y hy => by rw [hb0 y hy, zero_pow two_ne_zero])
        (fun x hx => by rw [hz x hx, zero_pow two_ne_zero]) fun x hx => by rw [hb1 x hx]
    have hh'0 : ∀ y, (∀ x, S x → e t x ≠ y) → h' y = 0 := fun y hy => by
      rw [hh']
      simp only [hb0 y hy, abs_zero, zero_div]
      rw [ite_eq_right (not_lt.2 hη0.le)]
    have h0 : ∀ x, ¬ S x → (if η < |z x| / Real.sqrt (β * (ds t).y (e t x)) ^ 2 then
        |z x| / Real.sqrt (β * (ds t).y (e t x)) ^ 2 else 0) = 0 := fun x hx => by
      simp only [hz x hx, abs_zero, zero_div]
      rw [ite_eq_right (not_lt.2 hη0.le)]
    have hh'e : ∀ x, S x → h' (e t x) = if η < |z x| / Real.sqrt (β * (ds t).y (e t x)) ^ 2 then
        |z x| / Real.sqrt (β * (ds t).y (e t x)) ^ 2 else 0 := fun x hx => by
      rw [hh']
      simp only [hb1 x hx, hb]
    have hHS : ∑ x, ∑ y, (if η < |z x| / Real.sqrt (β * (ds t).y (e t x)) ^ 2 then
          |z x| / Real.sqrt (β * (ds t).y (e t x)) ^ 2 else 0) *
        (if η < |z y| / Real.sqrt (β * (ds t).y (e t y)) ^ 2 then
          |z y| / Real.sqrt (β * (ds t).y (e t y)) ^ 2 else 0) * Z t x y ^ 2 =
        ∑ u, ∑ v, h' u * h' v * cellZ (ds t) (cell t) i u v ^ 2 := by
      symm
      refine rank_sum_image S (e t) (he t) _ _ (fun u hu => ?_) (fun x hx => ?_) fun x hx => ?_
      · exact Finset.sum_eq_zero fun v _ => by rw [hh'0 u hu, zero_mul, zero_mul]
      · exact Finset.sum_eq_zero fun y _ => by rw [h0 x hx, zero_mul, zero_mul]
      · exact rank_sum_image S (e t) (he t) _ _
          (fun v hv => by rw [hh'0 v hv, mul_zero, zero_mul])
          (fun y hy => by rw [h0 y hy, mul_zero, zero_mul])
          fun y hy => by rw [hh'e x hx, hh'e y hy, hZe t x y hx hy]
    have hnorm : setSemiSq (ds t) Sf Sf ((cellZ (ds t) (cell t) i).map Complex.ofReal) ≤
        C' * Ξ ^ (-(0.003 * (63 / 950) : ℝ)) := by
      have hr0 : 0 < Ξ ^ (-(0.003 : ℝ)) := Real.rpow_pos_of_pos hΞ0 _
      have hT' : TrSets (ds t) Ξ (max C₁ 1) := fun S' w hw => by
        refine (hT t S' w hw).trans ?_
        have h1 : 0 ≤ trRho Ξ (∑ x ∈ S', (ds t).mass x) := hr0.le.trans (trRho_floor hΞ).1
        gcongr
        exact le_max_left _ _
      have hN' : ∀ w : ℝ, 1 ≤ w → ∀ x,
          (passiveN (ds t).C w x x).re / ((ds t).m * (ds t).mass x) ≤ max CP 1 := fun w hw x => by
        rw [hm]
        exact (hN w hw x).trans (le_max_left _ _)
      refine (hcomp Ξ hΞ l (ds t) κc (cell t) i h1m h1b (hy t) hroot hL hT' hN' Sf).trans
        (mul_le_mul_of_nonneg_left ?_ hC'.le)
      have hq : ∑ x ∈ Sf, (ds t).mass x ≤ 4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) := by
        refine hmassS.trans (le_of_eq ?_)
        rw [one_pow, one_mul, hbz, hb, hm, hη, h𝒜]
        field_simp
        ring
      have hfloor : trRho Ξ (∑ x ∈ Sf, (ds t).mass x) ≤ Ξ ^ (-(0.003 : ℝ)) := by
        refine (min_le_right _ _).trans (max_le ?_ le_rfl)
        refine (mul_le_mul_of_nonneg_left (hq.trans hmass)
          (Real.rpow_nonneg hΞ0.le _)).trans_eq ?_
        rw [← Real.rpow_add hΞ0]
        norm_num
      refine (Real.rpow_le_rpow (hr0.le.trans (trRho_floor hΞ).1) hfloor (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hΞ0.le]
      norm_num
    rw [hHS]
    refine hform.trans ?_
    rw [one_pow, one_mul, hbz, hb, ← h𝒜]
    exact mul_le_mul_of_nonneg_left hnorm h𝒜0
  refine ⟨fun hbq1 => ?_, fun hbq2 => ?_⟩
  · have hmass : 4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) ≤ 𝔟 ^ (-(0.0065 : ℝ)) := by
      have h3 : 𝒜 ≤ 𝔟 ^ bjExp * (𝔪 * 𝔟 ^ (-(0.0105 : ℝ))) :=
        hA.trans (mul_le_mul_of_nonneg_left hbq1 (Real.rpow_nonneg h𝔟0.le _))
      have h6 : 16 * (n₀ : ℝ) ^ 2 * CK' * Real.log 𝔪 ^ 2 ≤ 𝔟 ^ (0.003984375 : ℝ) := by
        have h8 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
          rw [← Real.log_rpow h𝔟0]
          exact Real.log_le_log h𝔪0 h𝔪𝔟
        have h9 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
        have h10 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
        calc 16 * (n₀ : ℝ) ^ 2 * CK' * Real.log 𝔪 ^ 2
            ≤ 16 * (n₀ : ℝ) ^ 2 * CK' * (Ab * Real.log 𝔟) ^ 2 := by gcongr
          _ = 16 * (n₀ : ℝ) ^ 2 * CK' * Ab ^ 2 * Real.log 𝔟 ^ 2 := by ring
          _ ≤ 16 * (n₀ : ℝ) ^ 2 * CK' * Ab ^ 2 * (1 + 1 * Real.log 𝔟) ^ 2 := by
              gcongr
              linarith
          _ ≤ _ := hlog1 𝔟 b1
      have e : 4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) = 4 * n ^ 2 * 𝒜 * (1 / K) * (1 / δ' ^ 2) := by
        field_simp
      calc 4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) = 4 * n ^ 2 * 𝒜 * (1 / K) * (1 / δ' ^ 2) := e
        _ ≤ 4 * (n₀ : ℝ) ^ 2 * (𝔟 ^ bjExp * (𝔪 * 𝔟 ^ (-(0.0105 : ℝ)))) *
            (CK' * Real.log 𝔪 ^ 2 / 𝔪) * (4 * 𝔟 ^ (2 * bcExp)) := by gcongr
        _ = 16 * (n₀ : ℝ) ^ 2 * CK' * Real.log 𝔪 ^ 2 *
            (𝔟 ^ bjExp * 𝔟 ^ (-(0.0105 : ℝ)) * 𝔟 ^ (2 * bcExp)) := by
            field_simp
            ring
        _ ≤ 𝔟 ^ (0.003984375 : ℝ) *
            (𝔟 ^ bjExp * 𝔟 ^ (-(0.0105 : ℝ)) * 𝔟 ^ (2 * bcExp)) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ ≤ 𝔟 ^ (-(0.0065 : ℝ)) := by
            rw [← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0]
            exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bjExp, bcExp])
    have h := hgen 𝔟 h𝔟1 (fun t => (hds t).2) hmass
    have hr : (T.rank : ℝ) ≤
        4 * n ^ 3 * (𝒜 * (C' * 𝔟 ^ (-(0.003 * (63 / 950) : ℝ)))) * (1 / δ' ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]
      exact h
    have h7 : 16 * (n₀ : ℝ) ^ 3 * C' ≤ 𝔟 ^ (0.000003322 : ℝ) := by
      have h8 := hlog2 𝔟 b2
      rwa [zero_mul, add_zero, one_pow, mul_one] at h8
    calc (T.rank : ℝ)
        ≤ 4 * n ^ 3 * (𝒜 * (C' * 𝔟 ^ (-(0.003 * (63 / 950) : ℝ)))) * (1 / δ' ^ 2) := hr
      _ ≤ 4 * (n₀ : ℝ) ^ 3 * ((𝔟 ^ bjExp * bq) * (C' * 𝔟 ^ (-(0.003 * (63 / 950) : ℝ)))) *
          (4 * 𝔟 ^ (2 * bcExp)) := by gcongr
      _ = 16 * (n₀ : ℝ) ^ 3 * C' *
          (𝔟 ^ bjExp * 𝔟 ^ (-(0.003 * (63 / 950) : ℝ)) * 𝔟 ^ (2 * bcExp)) * bq := by ring
      _ ≤ 𝔟 ^ (0.000003322 : ℝ) *
          (𝔟 ^ bjExp * 𝔟 ^ (-(0.003 * (63 / 950) : ℝ)) * 𝔟 ^ (2 * bcExp)) * bq := by
          gcongr
      _ ≤ 𝔟 ^ (-(0.00018 : ℝ)) * bq := by
          refine mul_le_mul_of_nonneg_right ?_ hbq
          rw [← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0]
          exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bjExp, bcExp])
  · have hbj : 0 ≤ bjExp ∧ bjExp ≤ 1 := by norm_num [bjExp]
    have hbc : 0 ≤ 2 * bcExp ∧ 2 * bcExp ≤ 1 := by norm_num [bcExp]
    have h𝒜2 : 𝒜 ≤ 20 * (𝔪 ^ bjExp * 𝔪 ^ (0.00014 : ℝ)) := by
      have h1 := rank_two_mul h𝔟0.le h𝔪0.le h𝔟2 hbj.1 hbj.2
      refine hA.trans ((mul_le_mul h1 hbq2 hbq (by positivity)).trans_eq ?_)
      ring
    have hδ3 : 1 / δ' ^ 2 ≤ 8 * 𝔪 ^ (2 * bcExp) := by
      have h1 := rank_two_mul h𝔟0.le h𝔪0.le h𝔟2 hbc.1 hbc.2
      linarith
    have hmass : 4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) ≤ 𝔪 ^ (-(0.0065 : ℝ)) := by
      have h6 : 640 * (n₀ : ℝ) ^ 2 * CK' * Real.log 𝔪 ^ 2 ≤ 𝔪 ^ (0.99 : ℝ) := by
        have h9 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
        refine le_trans ?_ (hlog3 𝔪 m3)
        gcongr
        linarith
      have e : 4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) = 4 * n ^ 2 * 𝒜 * (1 / K) * (1 / δ' ^ 2) := by
        field_simp
      calc 4 * n ^ 2 * 𝒜 / (K * δ' ^ 2) = 4 * n ^ 2 * 𝒜 * (1 / K) * (1 / δ' ^ 2) := e
        _ ≤ 4 * (n₀ : ℝ) ^ 2 * (20 * (𝔪 ^ bjExp * 𝔪 ^ (0.00014 : ℝ))) *
            (CK' * Real.log 𝔪 ^ 2 / 𝔪) * (8 * 𝔪 ^ (2 * bcExp)) := by gcongr
        _ = 640 * (n₀ : ℝ) ^ 2 * CK' * Real.log 𝔪 ^ 2 *
            (𝔪 ^ bjExp * 𝔪 ^ (0.00014 : ℝ) * 𝔪 ^ (2 * bcExp) * 𝔪 ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]
            field_simp
            ring
        _ ≤ 𝔪 ^ (0.99 : ℝ) *
            (𝔪 ^ bjExp * 𝔪 ^ (0.00014 : ℝ) * 𝔪 ^ (2 * bcExp) * 𝔪 ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ ≤ 𝔪 ^ (-(0.0065 : ℝ)) := by
            rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0,
              ← Real.rpow_add h𝔪0]
            exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [bjExp, bcExp])
    have h := hgen 𝔪 h𝔪1 (fun t => (hds t).1.2.2.2.2.2.2.1) hmass
    have hr : (T.rank : ℝ) ≤
        4 * n ^ 3 * (𝒜 * (C' * 𝔪 ^ (-(0.003 * (63 / 950) : ℝ)))) * (1 / δ' ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]
      exact h
    have h7 : 640 * (n₀ : ℝ) ^ 3 * C' + 1 ≤ 𝔪 ^ (0.000043 : ℝ) := by
      have h8 := hlog4 𝔪 m4
      rwa [zero_mul, add_zero, one_pow, mul_one] at h8
    have hlt : (T.rank : ℝ) < 1 := by
      have hp : 0 < 𝔪 ^ (-(0.000043 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
      calc (T.rank : ℝ)
          ≤ 4 * n ^ 3 * (𝒜 * (C' * 𝔪 ^ (-(0.003 * (63 / 950) : ℝ)))) * (1 / δ' ^ 2) := hr
        _ ≤ 4 * (n₀ : ℝ) ^ 3 * ((20 * (𝔪 ^ bjExp * 𝔪 ^ (0.00014 : ℝ))) *
            (C' * 𝔪 ^ (-(0.003 * (63 / 950) : ℝ)))) * (8 * 𝔪 ^ (2 * bcExp)) := by gcongr
        _ = 640 * (n₀ : ℝ) ^ 3 * C' * (𝔪 ^ bjExp * 𝔪 ^ (0.00014 : ℝ) *
            𝔪 ^ (-(0.003 * (63 / 950) : ℝ)) * 𝔪 ^ (2 * bcExp)) := by ring
        _ ≤ 640 * (n₀ : ℝ) ^ 3 * C' * 𝔪 ^ (-(0.000043 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
            exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [bjExp, bcExp])
        _ < (640 * (n₀ : ℝ) ^ 3 * C' + 1) * 𝔪 ^ (-(0.000043 : ℝ)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) hp
        _ ≤ 𝔪 ^ (0.000043 : ℝ) * 𝔪 ^ (-(0.000043 : ℝ)) := mul_le_mul_of_nonneg_right h7 hp.le
        _ = 1 := by rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
    have h0 : T.rank = 0 := by
      have : T.rank < 1 := by exact_mod_cast hlt
      omega
    exact rank_zero_of T h0

/-- (28.5) [low:M:5], (28.6) [low:M:6] on one cell in the metric of at most `n₀` copies: the floor
of `ρ` on base `𝔟` and the cutoff between `δ/2` and `δ`. -/
theorem path_rank (C₁ CP CI Cb Cc CK Ab ϑ : ℝ) (n₀ : ℕ) (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (τ κc : Type) [Fintype τ], 0 < Fintype.card τ → Fintype.card τ ≤ n₀ →
    ∀ (ds : τ → RespData l) (cell : Site l → κc) (i : κc) (K β δ' bq : ℝ) (z : Site l → ℝ),
    0 < K → 0 < β → CK⁻¹ ≤ 𝔪 / K → 𝔪 / K ≤ CK * Real.log 𝔪 →
    𝔟 ^ (-bcExp) / 2 ≤ δ' → δ' ≤ 𝔟 ^ (-bcExp) →
    (∀ t, TrCopy (ds t) cell 𝔪 𝔟 K β C₁ CP CI Cb Cc ϑ ∧ TrSets (ds t) 𝔟 C₁) →
    (∀ x, cell x ≠ i → z x = 0) → (∑ x, z x ^ 2) / β ≤ 𝔟 ^ bjExp * bq →
    let T := rest (cellMetric (fun t x => Real.sqrt (β * (ds t).y x)) fun t => cellZ (ds t) cell i)
      δ' z
    (bq ≤ 𝔪 * 𝔟 ^ (-(0.0105 : ℝ)) → (T.rank : ℝ) ≤ 𝔟 ^ (-(0.00018 : ℝ)) * bq) ∧
      (𝔪 ≤ 𝔟 ^ (10000 : ℝ) → bq ≤ 10 * 𝔪 ^ (0.00014 : ℝ) → T = 0) := by
  obtain ⟨𝔪₀, h⟩ := rank_rows C₁ CP CI Cb Cc (max CK 1) Ab ϑ n₀ hAb hϑ
  refine ⟨max 𝔪₀ 3, fun 𝔪 𝔟 h𝔪 h𝔟1 h𝔟2 h𝔪𝔟 l _ τ κc _ hn hnn ds cell i K β δ' bq z hK hβ _
    hKup hδl _ hds hz hA => ?_⟩
  have h3 : (3 : ℝ) ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have hlog : 1 ≤ Real.log 𝔪 :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hZ := fun t => rank_cellZ (ds t) (hds t).1.2.2.2.1 cell i
  have hK' : 𝔪 / K ≤ max CK 1 * Real.log 𝔪 ^ 2 := by
    refine hKup.trans (mul_le_mul (le_max_left _ _) ?_ (by linarith)
      (zero_le_one.trans (le_max_right _ _)))
    calc Real.log 𝔪 = Real.log 𝔪 ^ 1 := (pow_one _).symm
      _ ≤ Real.log 𝔪 ^ 2 := pow_le_pow_right₀ hlog one_le_two
  have := h 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟1 h𝔟2 h𝔪𝔟 l (Site l) τ κc hn hnn ds
    (fun _ => cell) i (fun _ x => x) (fun x => cell x = i) (fun t => cellZ (ds t) cell i)
    K β δ' bq z hK hβ hK' hδl hds (fun _ => Set.injOn_id _) (fun _ _ _ _ _ => rfl)
    (fun t => (hZ t).1) (fun t => (hZ t).2.1) (fun t => (hZ t).2.2) hz hA
  intro T
  exact ⟨this.1, fun _ => this.2⟩

/-- The threshold `H_act = M^{.00014}`. -/
def HaT (M _𝔟 : ℝ) : ℝ := M ^ (0.00014 : ℝ)

/-! ### The windows of a site -/

/-- The window of the tile `i` of an axis contains the coordinate `s` exactly when the tile of `s`
is one of `i − 1`, `i`, `i + 1` modulo the number of tiles. -/
private theorem rank_window {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (i : ℕ) (s : ZMod L) :
    (s - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i ↔
      ∃ m : ℤ, (i : ℤ) - 1 ≤ (Host.tileOf L k s : ℤ) - m * k ∧
        (Host.tileOf L k s : ℤ) - m * k ≤ (i : ℤ) + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk1
  obtain ⟨-, hlo, hhi⟩ := Host.tileOf_spec (L := L) hk1 s
  have hmono : ∀ a b : ℤ, a ≤ b → Host.tileStart L k a ≤ Host.tileStart L k b := fun a b h =>
    Int.ediv_le_ediv hk0 (Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L))
  have hper : ∀ a m : ℤ, Host.tileStart L k (a - m * k) = Host.tileStart L k a - m * L :=
    fun a m => by
      unfold Host.tileStart
      rw [show (a - m * k) * (L : ℤ) = a * L + (-(m * L)) * k by ring,
        Int.add_mul_ediv_right _ _ hk0.ne']
      ring
  obtain ⟨-, -, hwL⟩ := Host.winLen_bounds (L := L) hk i
  have hW : (Host.winLen L k i : ℤ) =
      Host.tileStart L k ((i : ℤ) + 2) - Host.tileStart L k ((i : ℤ) - 1) := by
    unfold Host.winLen
    rw [Int.toNat_of_nonneg]
    have := hmono ((i : ℤ) - 1) ((i : ℤ) + 2) (by omega)
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (Host.tileOf L k s : ℤ) := ⟨_, rfl⟩
  rw [← hj]
  have hlo' : Host.tileStart L k j ≤ (s.val : ℤ) := by rw [hj]; exact hlo
  have hhi' : (s.val : ℤ) < Host.tileStart L k (j + 1) := by rw [hj]; exact hhi
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℤ, S0 = Host.tileStart L k ((i : ℤ) - 1) := ⟨_, rfl⟩
  rw [← hS0]
  have hsv : ((s.val : ℕ) : ZMod L) = s := ZMod.natCast_zmod_val s
  constructor
  · intro h
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (s - (S0 : ZMod L)).val := ⟨_, rfl⟩
    rw [← hd] at h
    have h1 : ((S0 + d : ℤ) : ZMod L) = ((s.val : ℤ) : ZMod L) := by
      push_cast
      rw [hsv, hd, ZMod.natCast_zmod_val]
      ring
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    have e1 : (s.val : ℤ) - m * L = S0 + d := by rw [mul_comm]; omega
    have h2 : Host.tileStart L k (j - m * k) ≤ S0 + d := by rw [hper, ← e1]; omega
    have h3 : S0 + d < Host.tileStart L k (j - m * k + 1) := by
      rw [show j - m * k + 1 = (j + 1) - m * k by ring, hper, ← e1]
      omega
    refine ⟨m, ?_, ?_⟩
    · by_contra hc
      have := hmono (j - m * k + 1) ((i : ℤ) - 1) (by omega)
      omega
    · by_contra hc
      have := hmono ((i : ℤ) + 2) (j - m * k) (by omega)
      omega
  · rintro ⟨m, h1, h2⟩
    have h3 := hmono _ _ h1
    have h4 := hmono (j - m * k + 1) ((i : ℤ) + 2) (by omega)
    rw [show j - m * k + 1 = (j + 1) - m * k by ring, hper] at h4
    rw [hper] at h3
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (s.val : ℤ) - m * L - S0 := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by omega
    have hrW : r < (Host.winLen L k i : ℤ) := by omega
    have hrL : r < (L : ℤ) := by omega
    have e : s - (S0 : ZMod L) = (r : ZMod L) := by
      rw [hr]
      push_cast
      rw [hsv, ZMod.natCast_self, mul_zero, sub_zero]
    have e2 : ((s - (S0 : ZMod L)).val : ℤ) = r := by
      rw [e, ZMod.val_intCast, Int.emod_eq_of_lt hr0 hrL]
    omega

/-- The windows that contain a site depend on its tile only. -/
private theorem rank_window_tile {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (a : ℕ × ℕ) (x y : Site L)
    (h1 : Host.tileOf L k x.1 = Host.tileOf L k y.1)
    (h2 : Host.tileOf L k x.2 = Host.tileOf L k y.2) :
    Host.inWindow L k a x ↔ Host.inWindow L k a y := by
  unfold Host.inWindow
  rw [rank_window hk, rank_window hk, rank_window hk, rank_window hk, h1, h2]

/-- A site lies in at least one and at most nine windows. -/
private theorem rank_window_card {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (x : Site L)
    [Fintype {a : Tl k // Host.inWindow L k (ix a) x}] :
    0 < Fintype.card {a : Tl k // Host.inWindow L k (ix a) x} ∧
      Fintype.card {a : Tl k // Host.inWindow L k (ix a) x} ≤ 9 := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hj : ∀ s : ZMod L, Host.tileOf L k s < k := fun s => (Host.tileOf_spec hk1 s).1
  constructor
  · refine Fintype.card_pos_iff.2 ⟨⟨(⟨_, hj x.1⟩, ⟨_, hj x.2⟩), ?_, ?_⟩⟩
    · exact (rank_window hk _ x.1).2 ⟨0, by simp [ix], by simp [ix]⟩
    · exact (rank_window hk _ x.2).2 ⟨0, by simp [ix], by simp [ix]⟩
  · have hax : ∀ (s : ZMod L) (i : ℕ), i < k →
        (s - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i →
        ∃ e : Fin 3, (Host.tileOf L k s + k - 1 + e.val) % k = i := by
      intro s i hi h
      obtain ⟨m, h1, h2⟩ := (rank_window hk i s).1 h
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = m * k := ⟨_, rfl⟩
      rw [← hc] at h1 h2
      obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = (i : ℤ) - ((Host.tileOf L k s : ℤ) - c) + 1 :=
        ⟨((i : ℤ) - ((Host.tileOf L k s : ℤ) - c) + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
      refine ⟨⟨e, by omega⟩, ?_⟩
      have h3 : ((Host.tileOf L k s + k - 1 + e : ℕ) : ℤ) = (i : ℤ) + (m + 1) * k := by
        rw [add_mul, one_mul, ← hc]
        omega
      have h4 : (((Host.tileOf L k s + k - 1 + e) % k : ℕ) : ℤ) = (i : ℤ) := by
        rw [Int.natCast_emod, h3, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      exact_mod_cast h4
    have h : ∀ a : {a : Tl k // Host.inWindow L k (ix a) x}, ∃ e : Fin 3 × Fin 3,
        (Host.tileOf L k x.1 + k - 1 + e.1.val) % k = a.val.1.val ∧
          (Host.tileOf L k x.2 + k - 1 + e.2.val) % k = a.val.2.val := fun a => by
      obtain ⟨e1, h1⟩ := hax x.1 a.val.1.val a.val.1.isLt a.property.1
      obtain ⟨e2, h2⟩ := hax x.2 a.val.2.val a.val.2.isLt a.property.2
      exact ⟨(e1, e2), h1, h2⟩
    choose g hg using h
    have hinj : Function.Injective g := fun a b hab => by
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · rw [← (hg a).1, ← (hg b).1, hab]
      · rw [← (hg a).2, ← (hg b).2, hab]
    exact (Fintype.card_le_of_injective g hinj).trans_eq (by simp)

/-! ### The price in the transition range -/

/-- The price in the transition range: `𝔟^{−.00018}` per unit cost up to `𝔪𝔟^{−.0105}` and exact
installation up to `10𝔪^{.00014}`. -/
theorem price_transition (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (CP CI Cb CZ : ℝ) (hCP : 0 < CP)
    (hCZ : 0 < CZ) :
    PriceAt (TsWindow κ) (MtT CP CI Cb CZ) HaT
      (fun _ 𝔟 => 𝔟 ^ (-(0.00018 : ℝ))) (fun M 𝔟 => M / 2 * 𝔟 ^ (-(0.0105 : ℝ)))
      fun M _ => 4 * M ^ (0.00014 : ℝ) := by
  classical
  intro Cc aρ B₀ L₀ θ _ hL₀ _ hθ2
  obtain ⟨cY, Cν, hcY, -, hW⟩ := winOK_transition κ hκ
  obtain ⟨M₁, -, hW⟩ := hW aρ B₀ L₀ Cc hL₀
  obtain ⟨𝔪₀, hrows⟩ := rank_rows θ.1 CP CI Cb Cc 4 10000 θ.2 9 (by norm_num) hθ2
  obtain ⟨B₁, -, hlog1⟩ := Free_log_pow_le 4 1 (1 / 2 : ℝ) 2 two_pos (by norm_num)
  obtain ⟨B₂, -, hlog2⟩ := Free_log_pow_le 72 0 (0.009 : ℝ) 1 one_pos (by norm_num)
  refine ⟨max M₁ (max (2 * 𝔪₀) (max (2 * B₁) (max (2 * B₂) (max 4 (2 / cY))))), ?_⟩
  intro M hM Ag n F L k np _ _ hk hkL hnp hAt
  simp only [max_le_iff] at hM
  obtain ⟨m1, m0, mB1, mB2, m4, mcY⟩ := hM
  obtain ⟨hOK, hfr, hYup, -⟩ := hW M m1 Ag F np hAt
  obtain ⟨h𝔪M, hM2, h𝔟0, h𝔟2, h𝔪𝔟, -⟩ := hAt
  obtain ⟨h𝔪1, h𝔟1, -, hY, -, -, -, hsig⟩ := hOK
  have h𝔪2 : 2 ≤ F.𝔪 := by linarith
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have h0 : 𝔪₀ ≤ F.𝔪 := by linarith
  have hY0 : 0 < F.m.im := lt_of_lt_of_le hcY hY
  have hK : 0 < F.K := div_pos h𝔪0 hY0
  have h𝔪K : F.𝔪 / F.K = F.m.im := by
    rw [Fr.K]
    field_simp
  have hlogM : Real.log M ≤ 2 * Real.log F.𝔪 := by
    have h1 : M ≤ F.𝔪 ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hYlog : F.m.im ≤ 4 * Real.log F.𝔪 ^ 2 := by
    refine hYup.trans ((pow_le_pow_left₀ hlogM0 hlogM 2).trans_eq ?_)
    ring
  have hKlog : F.𝔪 / F.K ≤ 4 * Real.log F.𝔪 ^ 2 := by rw [h𝔪K]; exact hYlog
  have hclip : 36 * F.K ^ (-(0.02 : ℝ)) ≤ F.𝔟 ^ (-bcExp) := by
    have h1 : 4 * Real.log F.𝔪 ^ 2 ≤ F.𝔪 ^ (1 / 2 : ℝ) := by
      have h9 : 0 ≤ Real.log F.𝔪 := Real.log_nonneg h𝔪1
      refine le_trans ?_ (hlog1 F.𝔪 (by linarith))
      gcongr
      linarith
    have h2 : F.𝔪 ^ (1 / 2 : ℝ) ≤ F.K := by
      have h3 : F.𝔪 ^ (1 / 2 : ℝ) * F.𝔪 ^ (1 / 2 : ℝ) = F.𝔪 := by
        rw [← Real.rpow_add h𝔪0, add_halves, Real.rpow_one]
      rw [Fr.K, le_div_iff₀ hY0]
      exact (mul_le_mul_of_nonneg_left (hYlog.trans h1) (Real.rpow_nonneg h𝔪0.le _)).trans_eq h3
    have h4 : F.K ^ (-(0.02 : ℝ)) ≤ F.𝔪 ^ (-(0.01 : ℝ)) := by
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) h2
        (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul h𝔪0.le]
      norm_num
    have h5 : 72 ≤ F.𝔪 ^ (0.01 - bcExp) := by
      have h6 := hlog2 F.𝔪 (by linarith)
      rw [zero_mul, add_zero, one_pow, mul_one] at h6
      exact h6.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [bcExp]))
    have h7 : F.𝔪 ^ (-bcExp) ≤ 2 * F.𝔟 ^ (-bcExp) := by
      have h8 := rank_two_mul h𝔟0.le h𝔪0.le h𝔟2 (a := bcExp) (by norm_num [bcExp])
        (by norm_num [bcExp])
      rw [Real.rpow_neg h𝔪0.le, Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos h𝔟0 _), inv_mul_eq_div,
        div_le_iff₀ (Real.rpow_pos_of_pos h𝔪0 _)]
      exact h8
    have h9 : F.𝔪 ^ (0.01 - bcExp) * F.𝔪 ^ (-(0.01 : ℝ)) = F.𝔪 ^ (-bcExp) := by
      rw [← Real.rpow_add h𝔪0]
      congr 1
      ring
    have h10 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg h𝔪0.le (-(0.01 : ℝ)))
    rw [h9] at h10
    linarith
  have hblock : 2 * F.K ≤ M ^ 3 := by
    have h1 : F.K ≤ M / cY := div_le_div₀ (by linarith) h𝔪M hcY hY
    have h2 : 2 / cY ≤ M ^ 2 := mcY.trans (by nlinarith)
    have h3 : 2 * (M / cY) = 2 / cY * M := by ring
    calc 2 * F.K ≤ 2 * (M / cY) := by linarith
      _ = 2 / cY * M := h3
      _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = M ^ 3 := by ring
  have hbmax : M / 2 * F.𝔟 ^ (-(0.0105 : ℝ)) ≤ F.𝔪 * F.𝔟 ^ (-(0.0105 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h𝔟0.le _)
  have hex : 4 * M ^ (0.00014 : ℝ) ≤ 10 * F.𝔪 ^ (0.00014 : ℝ) := by
    have h1 := rank_two_mul (𝔟 := M) (by linarith) h𝔪0.le hM2 (a := 0.00014) (by norm_num)
      (by norm_num)
    have h2 := Real.rpow_nonneg h𝔪0.le (0.00014 : ℝ)
    linarith
  have hdl : 0 < F.dl ∧ F.dl ≤ 1 :=
    ⟨Real.rpow_pos_of_pos h𝔟0 _,
      Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num [bcExp])⟩
  -- one cell in the metric of at most nine copies
  have hcell : ∀ (Lh ns : ℕ) [NeZero Lh] [NeZero ns] (τ κc : Type) [Fintype τ],
      0 < Fintype.card τ → Fintype.card τ ≤ 9 → ∀ j ≤ F.N,
      ∀ (ds : τ → RespData ns) (cell : τ → Site ns → κc) (i : κc) (e : τ → Site Lh → Site ns)
        (S : Site Lh → Prop) (V : Matrix (Site Lh) (Site Lh) ℝ),
      (∀ t, TrCopy (ds t) (cell t) F.𝔪 F.𝔟 F.K (F.bet j) θ.1 CP CI Cb Cc θ.2 ∧
        TrSets (ds t) F.𝔟 θ.1 ∧ MetOK CZ (ds t) (cell t)) →
      (∀ t, Set.InjOn (e t) {x | S x}) → (∀ t x, S x → cell t (e t x) = i) →
      (∀ x y, V x y = if S x ∧ S y then ∑ t, cellZ (ds t) (cell t) i (e t x) (e t y) /
        (Real.sqrt (F.bet j * (ds t).y (e t x)) * Real.sqrt (F.bet j * (ds t).y (e t y)))
        else 0) →
      PriceOn F (F.𝔟 ^ (-(0.00018 : ℝ))) (M / 2 * F.𝔟 ^ (-(0.0105 : ℝ)))
          (4 * M ^ (0.00014 : ℝ)) V S j ∧
        ∀ (δ'' : ℝ) (g : Site Lh → ℝ), 0 ≤ δ'' → δ'' ≤ 1 →
          SymOpLe (install V (phi V δ'' g)) (M ^ 3) := by
    intro Lh ns _ _ τ κc _ hn hn9 j hj ds cell i e S V hl he hm hV
    obtain ⟨hσ0, hβK, -⟩ := hfr j hj
    have hβ : 0 < F.bet j := (div_pos_iff_of_pos_right hK).1 hβK
    have hy : ∀ t x, 1 / 2 ≤ (ds t).y x ∧ (ds t).y x ≤ 2 := fun t => (hl t).2.2.2.1
    have hy0 : ∀ t x, 0 < (ds t).y x := fun t x => lt_of_lt_of_le one_half_pos (hy t x).1
    obtain ⟨r, hr⟩ : ∃ r : τ → Site Lh → ℝ,
        r = fun t x => Real.sqrt (F.bet j * (ds t).y (e t x)) := ⟨_, rfl⟩
    have hr0 : ∀ t x, 0 < r t x := fun t x => by
      rw [hr]
      exact Real.sqrt_pos.2 (mul_pos hβ (hy0 t _))
    have hr2 : ∀ t x, r t x ^ 2 = F.bet j * (ds t).y (e t x) := fun t x => by
      rw [hr]
      exact Real.sq_sqrt (mul_pos hβ (hy0 t _)).le
    obtain ⟨Z, hZd⟩ : ∃ Z : τ → Matrix (Site Lh) (Site Lh) ℝ, Z = fun t => of fun x y =>
        if S x ∧ S y then cellZ (ds t) (cell t) i (e t x) (e t y) else 0 := ⟨_, rfl⟩
    have hZ : ∀ t, (Z t).PosSemidef ∧ (∀ a : Site Lh → ℝ, a ⬝ᵥ (Z t *ᵥ a) ≤ a ⬝ᵥ a) ∧
        (∀ w : Site Lh → ℝ, Z t *ᵥ w = 0 → ∀ x, S x → w x = 0) ∧
        ∀ v : Site Lh → ℝ, (∀ x, ¬ S x → v x = 0) →
          F.bet j / F.K * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (Z t *ᵥ v) := fun t => by
      obtain ⟨g0, g1, gk⟩ := rank_cellZ (ds t) (hl t).1.2.2.2.1 (cell t) i
      refine rank_pull S (e t) (he t) _ (Z t) (by rw [hZd]) g0 g1 (fun y => cell t y = i) (hm t)
        gk (F.bet j / F.K) fun v hv => ?_
      have h2 := ((hl t).2.2.2.2 i).2.2.1 v hv
      have hm' : (ds t).m = F.K := (hl t).1.1
      have hb' : (ds t).β = F.bet j := (hl t).1.2.1
      rwa [hm', hb'] at h2
    have hVZ : V = cellMetric r Z := by
      ext x y
      rw [hV]
      simp only [cellMetric, of_apply, hZd, hr]
      split_ifs with h
      · rfl
      · simp
    have hVpsd : V.PosSemidef := by
      rw [hVZ]
      exact rank_metric_psd r Z fun t => (hZ t).1
    have hVker : ∀ g : Site Lh → ℝ, (∀ x, ¬ S x → g x = 0) →
        ∀ w : Site Lh → ℝ, V *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0 := fun g hg w hw x hx => by
      rw [hVZ] at hw
      exact rank_metric_ker r Z hr0 (fun t => (hZ t).1) S (fun t => (hZ t).2.2.1) hn w hw x
        (not_not.1 fun h => hx (hg x h))
    refine ⟨⟨fun δ' z hδ' hz => ?_, fun z hz hzc => ?_⟩, fun δ'' g hd0 hd1 => ?_⟩
    · have hδl : F.𝔟 ^ (-bcExp) / 2 ≤ δ' := by
        have h1 := Real.rpow_pos_of_pos h𝔟0 (-bcExp)
        rcases hδ' with h | h <;> rw [h, Fr.dl]
        linarith
      have hσ2 : 0 < F.sig j ^ 2 := pow_pos hσ0 2
      have hbq : (∑ x, z x ^ 2) / F.bet j ≤
          F.𝔟 ^ bjExp * ((∑ x, z x ^ 2) / F.sig j ^ 2) := by
        rw [div_le_iff₀ hβ]
        calc ∑ x, z x ^ 2 = (∑ x, z x ^ 2) / F.sig j ^ 2 * F.sig j ^ 2 :=
              (div_mul_cancel₀ _ hσ2.ne').symm
          _ ≤ (∑ x, z x ^ 2) / F.sig j ^ 2 * (F.𝔟 ^ bjExp * F.bet j) :=
              mul_le_mul_of_nonneg_left (hsig j hj) (by positivity)
          _ = F.𝔟 ^ bjExp * ((∑ x, z x ^ 2) / F.sig j ^ 2) * F.bet j := by ring
      have h := hrows F.𝔪 F.𝔟 h0 h𝔟1 h𝔟2 h𝔪𝔟 ns (Site Lh) τ κc hn hn9 ds cell i e S Z F.K
        (F.bet j) δ' _ z hK hβ hKlog hδl (fun t => ⟨(hl t).1, (hl t).2.1⟩) he
        (fun t x y hx hy => by rw [hZd]; exact ite_eq_left ⟨hx, hy⟩) (fun t => (hZ t).1)
        (fun t => (hZ t).2.1) (fun t => (hZ t).2.2.1) hz hbq
      rw [hVZ, hr]
      exact ⟨fun hb => h.1 (hb.trans hbmax), fun hb => h.2 (hb.trans hex)⟩
    · refine rank_clip hVpsd (hVker z hz) (t := F.clp j) (Λ := 18 / F.bet j)
        (mul_nonneg (Real.rpow_nonneg hK.le _) hβ.le) hzc (fun v => ?_) ?_
      · rw [hVZ, rank_metric_form]
        have h1 : ∀ t, (fun x => v x / r t x) ⬝ᵥ (Z t *ᵥ fun x => v x / r t x) ≤
            2 / F.bet j * ∑ x, v x ^ 2 := fun t => by
          refine ((hZ t).2.1 _).trans ?_
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sq, div_pow, hr2, div_mul_eq_mul_div, div_le_div_iff₀
            (mul_pos hβ (hy0 t _)) hβ]
          have h2 := mul_le_mul_of_nonneg_left (hy t (e t x)).1
            (mul_nonneg (sq_nonneg (v x)) hβ.le)
          linarith
        refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h3 : (Fintype.card τ : ℝ) ≤ 9 := by exact_mod_cast hn9
        have h4 : 0 ≤ 2 / F.bet j * ∑ x, v x ^ 2 :=
          mul_nonneg (div_nonneg zero_le_two hβ.le) (by positivity)
        refine (mul_le_mul_of_nonneg_right h3 h4).trans_eq ?_
        ring
      · have h1 : F.clp j * (18 / F.bet j) = 18 * F.K ^ (-(0.02 : ℝ)) := by
          rw [Fr.clp]
          field_simp
        rw [h1, Fr.dl]
        linarith
    · have hsp : ∀ μ ∈ spectrum ℝ V, μ = 0 ∨ (2 * F.K)⁻¹ ≤ μ := by
        intro μ hμ
        have hVh := hVpsd.isHermitian
        rw [hVh.spectrum_real_eq_range_eigenvalues] at hμ
        obtain ⟨p, rfl⟩ := hμ
        refine or_iff_not_imp_left.2 fun hne => ?_
        obtain ⟨v, hv⟩ : ∃ v : Site Lh → ℝ, v = ⇑(hVh.eigenvectorBasis p) := ⟨_, rfl⟩
        have hv1 : ∑ x, v x ^ 2 = 1 := by
          have := hVh.eigenvectorBasis.orthonormal.1 p
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
          rw [← this, hv]
          exact Finset.sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs]
        have hVv : V *ᵥ v = hVh.eigenvalues p • v := by
          rw [hv]
          exact hVh.mulVec_eigenvectorBasis p
        have hvS : ∀ x, ¬ S x → v x = 0 := fun x hx => by
          have h2 := congrFun hVv x
          have h3 : (V *ᵥ v) x = 0 := Finset.sum_eq_zero fun y _ => by
            change V x y * v y = 0
            rw [hV, ite_eq_right fun h => hx h.1, zero_mul]
          rw [h3, Pi.smul_apply, smul_eq_mul] at h2
          exact (mul_eq_zero.1 h2.symm).resolve_left hne
        have hlow : (2 * F.K)⁻¹ * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (V *ᵥ v) := by
          rw [hVZ, rank_metric_form]
          obtain ⟨t⟩ : Nonempty τ := Fintype.card_pos_iff.1 hn
          have hpos : ∀ t, 0 ≤ (fun x => v x / r t x) ⬝ᵥ (Z t *ᵥ fun x => v x / r t x) :=
            fun t => by
              have := (hZ t).1.dotProduct_mulVec_nonneg (fun x => v x / r t x)
              rwa [star_trivial] at this
          refine le_trans ?_ (Finset.single_le_sum (fun t _ => hpos t) (Finset.mem_univ t))
          refine le_trans ?_ ((hZ t).2.2.2 (fun x => v x / r t x) fun x hx => by
            rw [hvS x hx, zero_div])
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : F.bet j / F.K * (v x / r t x) ^ 2 = v x ^ 2 / (F.K * (ds t).y (e t x)) := by
            rw [div_pow, hr2]
            field_simp
          rw [h1, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hK (hy0 t _))
            (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (hy t _).2 hK.le)
        rw [hVv, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hlow
        have hvv : v ⬝ᵥ v = 1 := by
          rw [← hv1]
          simp only [dotProduct, sq]
        rwa [hvv, mul_one] at hlow
      have h := rank_block hVpsd (κ := 2 * F.K) (by positivity) hd0 hd1 hsp g
      exact ⟨h.1, fun u => (h.2 u).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hblock 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  refine ⟨Real.rpow_nonneg (by linarith) _, le_rfl, Real.rpow_nonneg h𝔟0.le _,
    fun Ω κc I mk la nat A hA ω hP hX => ?_⟩
  -- the cells of the host
  have host : ∀ j ≤ F.N, ∀ q : κc,
      PriceOn F (F.𝔟 ^ (-(0.00018 : ℝ))) (M / 2 * F.𝔟 ^ (-(0.0105 : ℝ)))
          (4 * M ^ (0.00014 : ℝ)) (cellBlock (A.c.cell j) q (A.c.V j ω q))
          (fun x => A.c.cell j x = q) j ∧
        SymOpLe (install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q)) (M ^ 3) := by
    intro j hj q
    by_cases hq : ∃ x₀, A.c.cell j x₀ = q
    · obtain ⟨x₀, hx₀⟩ := hq
      have hwin : ∀ x, A.c.cell j x = q → ∀ a : Tl k,
          (Host.inWindow L k (ix a) x ↔ Host.inWindow L k (ix a) x₀) := fun x hx a => by
        have h1 : ∀ s : ZMod L, Host.tileOf L k s < k := fun s =>
          (Host.tileOf_spec (by omega) s).1
        have h2 := (hA.cells j).1 x₀ x (by rw [hx₀, hx]) (⟨_, h1 x₀.1⟩, ⟨_, h1 x₀.2⟩) ⟨rfl, rfl⟩
        exact rank_window_tile hk (ix a) x x₀ h2.1 h2.2
      obtain ⟨hc1, hc9⟩ := rank_window_card hk x₀
      have h := hcell L np {a : Tl k // Host.inWindow L k (ix a) x₀} κc hc1 hc9 j hj
        (fun t => (A.hp ω t.val).pre F j) (fun t => (A.cp t.val).cell j) q
        (fun t => Host.primEmb L k np (ix t.val)) (fun x => A.c.cell j x = q)
        (cellBlock (A.c.cell j) q (A.c.V j ω q)) (fun t => hP t.val j hj)
        (fun t => (Host.primEmb_injOn hk hkL hnp (ix t.val)).mono fun x hx =>
          (hwin x hx t.val).2 t.property)
        (fun t x hx => ((hA.cells j).2.1 t.val x ((hwin x hx t.val).2 t.property)).trans hx)
        (fun x y => by
          by_cases hxy : A.c.cell j x = q ∧ A.c.cell j y = q
          · rw [ite_eq_left hxy]
            have h2 := hA.met ω j x y (hxy.1.trans hxy.2.symm)
            rw [hxy.1] at h2
            simp only [cellBlock, of_apply, ite_eq_left hxy]
            rw [h2, ← Finset.sum_filter]
            refine (Finset.sum_subtype _ (fun a => by
              rw [Finset.mem_filter]
              exact ⟨fun h => (hwin x hxy.1 a).1 h.2,
                fun h => ⟨Finset.mem_univ _, (hwin x hxy.1 a).2 h⟩⟩) _).trans
              (Finset.sum_congr rfl fun t _ => ?_)
            simp only [ownV, cellMetric, of_apply, Finset.sum_const, Finset.card_univ,
              Fintype.card_unit, one_smul]
            rw [(hP t.val j hj).1.2.1]
          · rw [ite_eq_right hxy]
            simp only [cellBlock, of_apply, ite_eq_right hxy])
      refine ⟨h.1, ?_⟩
      have hΦ := hA.phi ω j x₀
      rw [hx₀] at hΦ
      rw [hΦ]
      unfold primPhi
      split_ifs
      · exact h.2 _ _ (by linarith) (by linarith)
      · exact h.2 _ _ hdl.1.le hdl.2
    · have hV0 : cellBlock (A.c.cell j) q (A.c.V j ω q) = 0 := by
        ext x y
        simp only [cellBlock, of_apply, Matrix.zero_apply]
        rw [ite_eq_right]
        exact fun h => hq ⟨x, h.1⟩
      rw [hV0]
      refine ⟨⟨fun δ' z _ hz => ?_, fun z hz _ => ?_⟩, ?_⟩
      · have z0 : z = 0 := funext fun x => hz x fun h => hq ⟨x, h⟩
        subst z0
        rw [(phi_zero (0 : Matrix (Site L) (Site L) ℝ) δ').2]
        exact ⟨fun _ => by simp [Matrix.rank_zero], fun _ => rfl⟩
      · have z0 : z = 0 := funext fun x => hz x fun h => hq ⟨x, h⟩
        rw [z0]
        exact (phi_zero _ _).2
      · have h1 : install (0 : Matrix (Site L) (Site L) ℝ) (A.c.Φ j ω q) = 0 := by
          simp [install, cfc_apply_zero]
        rw [h1]
        exact ⟨transpose_zero, fun v => by
          simp only [zero_mulVec, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero]
          positivity⟩
  refine ⟨fun j hj => ⟨fun q => (host j hj q).1, fun i q => ?_⟩, fun j hj q => (host j hj q).2⟩
  -- the cells of an auxiliary square
  refine (hcell np np Unit κc (by simp) (by simp) j hj (fun _ => (A.hx ω i).pre F j)
    (fun _ => (A.cx i).cell j) q (fun _ y => y) (fun y => (A.cx i).cell j y = q) _
    (fun _ => hX i j hj) (fun _ => Set.injOn_id _) (fun _ _ h => h) fun x y => ?_).1
  have hβx : ((A.hx ω i).pre F j).β = F.bet j := (hX i j hj).1.2.1
  rw [hA.metx]
  simp only [cellBlock, ownV, cellMetric, of_apply, hβx]

end Anderson2D.ShortPath
