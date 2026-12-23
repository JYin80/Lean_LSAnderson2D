module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The signed spectral cutoff of the common jump

The cutoff `Φ = S 1_{[−δ,δ]}(S)` of `S = V^{1/2}diag(g)V^{1/2}`, its installation
`V^{−1/2}ΦV^{−1/2}` and the remainder `T = diag(g) − V^{−1/2}ΦV^{−1/2}`: the rank split (15.2)
with `δ² rank T` bounded by `∑ V_xz²|g_x||g_z|`, and the norm of an installation.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.CommonJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed spectral cutoff `S 1_{[-δ,δ]}(S)` of a real symmetric matrix, proof of
Proposition 9 [co:jump]. -/
def cutoff (δ : ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => if |t| ≤ δ then t else 0) S

/-- The matrix `S_i = V^{1/2} diag(g) V^{1/2}` of the proof of Proposition 9 [co:jump]. -/
def scaled (V : Matrix ι ι ℝ) (g : ι → ℝ) : Matrix ι ι ℝ :=
  cfc Real.sqrt V * diagonal g * cfc Real.sqrt V

/-- The installation `E = V^{-1/2} Φ V^{-1/2}` of (15.1) [co:metric]. -/
def install (V Φ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V * Φ * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V

/-- The cutoff part `Φ = S 1_{[-δ,δ]}(S)` of the displacement `g = YΔ` in the metric `V`,
proof of Proposition 9 [co:jump]. -/
def phi (V : Matrix ι ι ℝ) (δ : ℝ) (g : ι → ℝ) : Matrix ι ι ℝ := cutoff δ (scaled V g)

/-- The remainder `T = diag(g) - V^{-1/2} Φ V^{-1/2}` of (15.2) [co:rank]. -/
def rest (V : Matrix ι ι ℝ) (δ : ℝ) (g : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal g - install V (phi V δ g)

/-- A function of a real matrix is symmetric. -/
private theorem transpose_cfc (f : ℝ → ℝ) (M : Matrix ι ι ℝ) : (cfc f M)ᵀ = cfc f M := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

/-- Every function is continuous on the spectrum of a matrix. -/
private theorem continuousOn_spectrum (M : Matrix ι ι ℝ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ M) :=
  (Matrix.finite_real_spectrum (A := M)).continuousOn f

/-- Spectral form of `cfc` for a real symmetric matrix. -/
private theorem cfc_eq_conj {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (h : ℝ → ℝ) :
    cfc h S = (hS.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (h ∘ hS.eigenvalues) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℝ) := by
  rw [hS.cfc_eq h, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

omit [DecidableEq ι] in
/-- The squared norm of `M v` as a quadratic form. -/
private theorem sum_sq_mulVec (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    ∑ x, (M *ᵥ v) x ^ 2 = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- A matrix with orthonormal columns preserves the squared norm. -/
private theorem sum_sq_mulVec_orthogonal {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (v : ι → ℝ) :
    ∑ x, (U *ᵥ v) x ^ 2 = ∑ x, v x ^ 2 := by
  rw [sum_sq_mulVec, hU, one_mulVec]
  simp [dotProduct, sq]

/-- A function bounded by `δ` of a real symmetric matrix has norm at most `δ`. -/
private theorem sum_sq_cfc_le {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {h : ℝ → ℝ} {δ : ℝ}
    (hh : ∀ t, |h t| ≤ δ) (u : ι → ℝ) :
    ∑ x, (cfc h S *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2 := by
  set U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hU1 : Uᵀ * U = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hU2 : Uᵀᵀ * Uᵀ = 1 := by
    rw [transpose_transpose, ← hstar]; exact Unitary.coe_mul_star_self hS.eigenvectorUnitary
  rw [cfc_eq_conj hS h, ← hUdef, hstar, ← mulVec_mulVec, ← mulVec_mulVec,
    sum_sq_mulVec_orthogonal hU1, ← sum_sq_mulVec_orthogonal hU2 u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq' (abs_le.1 (hh _)).1 (abs_le.1 (hh _)).2

/-- The rank of a function of a real symmetric matrix is at most the number of eigenvalues at
which the function does not vanish. -/
private theorem rank_cfc_le {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (h : ℝ → ℝ) :
    (cfc h S).rank ≤ Fintype.card {i // h (hS.eigenvalues i) ≠ 0} := by
  rw [cfc_eq_conj hS h]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans_eq ?_)
  rw [rank_diagonal]
  rfl

/-- The trace of a function of a real symmetric matrix. -/
private theorem trace_cfc {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (h : ℝ → ℝ) :
    (cfc h S).trace = ∑ i, h (hS.eigenvalues i) := by
  rw [cfc_eq_conj hS h, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    trace_diagonal]
  rfl

/-- For `V` positive definite, `A = V^{1/2}` and `W = V^{-1/2}` are symmetric, mutually
inverse, and `A² = V`. -/
private theorem metric_facts {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    cfc Real.sqrt V * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V = 1 ∧
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V * cfc Real.sqrt V = 1 ∧
      cfc Real.sqrt V * cfc Real.sqrt V = V := by
  have hsa : IsSelfAdjoint V := hV.isHermitian
  have hpos : ∀ t ∈ spectrum ℝ V, 0 < t := by
    intro t ht
    rw [hV.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hV.eigenvalues_pos i
  have hc := continuousOn_spectrum V
  refine ⟨?_, ?_, ?_⟩
  · rw [← cfc_mul _ _ V (hc _) (hc _), ← cfc_const_one ℝ V]
    exact cfc_congr fun t ht => mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (hpos t ht))
  · rw [← cfc_mul _ _ V (hc _) (hc _), ← cfc_const_one ℝ V]
    exact cfc_congr fun t ht => inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (hpos t ht))
  · rw [← cfc_mul _ _ V (hc _) (hc _)]
    conv_rhs => rw [← cfc_id' ℝ V]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hpos t ht).le

/-- `Tr S² = Σ V_xz² g_x g_z` for `S = V^{1/2} diag(g) V^{1/2}`. -/
private theorem trace_scaled_sq {V : Matrix ι ι ℝ} (hV : V.PosDef) (g : ι → ℝ) :
    (scaled V g * scaled V g).trace = ∑ x, ∑ z, V x z ^ 2 * (g x * g z) := by
  obtain ⟨-, -, hAA⟩ := metric_facts hV
  have h1 : scaled V g * scaled V g =
      cfc Real.sqrt V * (diagonal g * (cfc Real.sqrt V * cfc Real.sqrt V) * diagonal g *
        cfc Real.sqrt V) := by
    simp only [scaled, Matrix.mul_assoc]
  rw [h1, trace_mul_comm, Matrix.mul_assoc _ (cfc Real.sqrt V), hAA]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hsymm : V z x = V x z := by simpa using hV.isHermitian.apply x z
  rw [mul_diagonal, diagonal_mul, hsymm]
  ring

/-- Proposition 9 [co:jump], rank split (15.2) [co:rank]: for a positive definite metric `V`
and `δ > 0`, `Φ` and `T` are real symmetric, `diag(g) = V^{-1/2} Φ V^{-1/2} + T`, `‖Φ‖ ≤ δ`, and
`δ² rank T ≤ Tr S² ≤ Σ_{x,z} V_xz² |g_x| |g_z|`. -/
theorem split {V : Matrix ι ι ℝ} (hV : V.PosDef) {δ : ℝ} (hδ : 0 < δ) (g : ι → ℝ) :
    (phi V δ g).IsSymm ∧ (rest V δ g).IsSymm ∧
      diagonal g = install V (phi V δ g) + rest V δ g ∧
      (∀ u : ι → ℝ, ∑ x, (phi V δ g *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) ∧
      δ ^ 2 * ((rest V δ g).rank : ℝ) ≤ ∑ x, ∑ z, V x z ^ 2 * |g x| * |g z| := by
  obtain ⟨hAW, hWA, -⟩ := metric_facts hV
  have hSt : (scaled V g)ᵀ = scaled V g := by
    simp only [scaled, transpose_mul, diagonal_transpose, transpose_cfc, Matrix.mul_assoc]
  have hS : (scaled V g).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSt
  have hΦt : (phi V δ g)ᵀ = phi V δ g := transpose_cfc _ _
  have hRt : (rest V δ g)ᵀ = rest V δ g := by
    simp only [rest, install, transpose_sub, diagonal_transpose, transpose_mul, transpose_cfc,
      hΦt, Matrix.mul_assoc]
  have hcut : ∀ t : ℝ, |if |t| ≤ δ then t else 0| ≤ δ := by
    intro t
    split_ifs with h
    · exact h
    · simpa using hδ.le
  refine ⟨hΦt, hRt, ?_, sum_sq_cfc_le hS hcut, ?_⟩
  · rw [rest, add_sub_cancel]
  have hg : diagonal g = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V * scaled V g *
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
    simp only [scaled, Matrix.mul_assoc]
    rw [hAW, Matrix.mul_one, ← Matrix.mul_assoc, hWA, Matrix.one_mul]
  have hT : rest V δ g = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V * (scaled V g - phi V δ g) *
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hg, rest, install]
  have hdiff : scaled V g - phi V δ g =
      cfc (fun t : ℝ => t - if |t| ≤ δ then t else 0) (scaled V g) := by
    rw [cfc_sub (fun t : ℝ => t) _ (scaled V g) (continuousOn_spectrum _ _)
      (continuousOn_spectrum _ _), cfc_id' ℝ (scaled V g) hS.isSelfAdjoint]
    rfl
  have hrank : (rest V δ g).rank ≤ Fintype.card
      {i // hS.eigenvalues i - (if |hS.eigenvalues i| ≤ δ then hS.eigenvalues i else 0) ≠ 0} := by
    rw [hT]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [hdiff]
    exact rank_cfc_le hS _
  have hcount : δ ^ 2 * (Fintype.card {i // hS.eigenvalues i -
      (if |hS.eigenvalues i| ≤ δ then hS.eigenvalues i else 0) ≠ 0} : ℝ) ≤
      ∑ i, hS.eigenvalues i ^ 2 := by
    rw [Fintype.card_subtype, mul_comm, ← nsmul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun i => hS.eigenvalues i ^ 2) _ fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => sq_nonneg _)
    have hbig : ¬ |hS.eigenvalues i| ≤ δ := fun h =>
      (Finset.mem_filter.1 hi).2 (by rw [ite_eq_left h, sub_self])
    rw [← sq_abs (hS.eigenvalues i)]
    exact pow_le_pow_left₀ hδ.le (not_le.1 hbig).le 2
  have htrace : ∑ i, hS.eigenvalues i ^ 2 = ∑ x, ∑ z, V x z ^ 2 * (g x * g z) := by
    rw [← trace_cfc hS (fun t => t ^ 2), cfc_pow_id (R := ℝ) (scaled V g) 2 hS.isSelfAdjoint,
      sq, trace_scaled_sq hV]
  calc δ ^ 2 * ((rest V δ g).rank : ℝ)
      ≤ ∑ i, hS.eigenvalues i ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hrank) (sq_nonneg δ)) hcount
    _ = ∑ x, ∑ z, V x z ^ 2 * (g x * g z) := htrace
    _ ≤ ∑ x, ∑ z, V x z ^ 2 * |g x| * |g z| := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
        rw [mul_assoc, ← abs_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)

/-- Proposition 9 [co:jump]: both matrices vanish at zero displacement. -/
theorem phi_zero (V : Matrix ι ι ℝ) (δ : ℝ) : phi V δ 0 = 0 ∧ rest V δ 0 = 0 := by
  have hs : scaled V 0 = 0 := by
    have h0 : diagonal (0 : ι → ℝ) = 0 := diagonal_zero
    rw [scaled, h0, Matrix.mul_zero, Matrix.zero_mul]
  have h : phi V δ 0 = 0 := by
    rw [phi, hs, cutoff, cfc_apply_zero]
    simp
  refine ⟨h, ?_⟩
  have h0 : diagonal (0 : ι → ℝ) = 0 := diagonal_zero
  rw [rest, install, h, h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- Split of Proposition 9 [co:jump], (15.1) [co:metric] and (15.2) [co:rank]: on a cell,
`diag(YΔ) = E + T` with `E = W Φ W`, `Φ` real symmetric of norm at most `δ` (`W = V^{-1/2}`
the incoming metric), and `rank T ≤ r`. -/
def CommonJumpSplit (W : Matrix ι ι ℝ) (Y δ r : ℝ) (Δ : ι → ℝ) : Prop :=
  ∃ Φ T : Matrix ι ι ℝ, Φ.IsSymm ∧ T.IsSymm ∧
    diagonal (fun x => Y * Δ x) = W * Φ * W + T ∧
    (∀ u : ι → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) ∧ (T.rank : ℝ) ≤ r

/-- Proposition 9 [co:jump]: the explicit cutoff gives `CommonJumpSplit` with
`W = V^{-1/2}` and `r = δ⁻² Σ_{x,z} V_xz² Y² |Δ_x| |Δ_z|`. -/
theorem commonJumpSplit_of {V : Matrix ι ι ℝ} (hV : V.PosDef) {δ : ℝ} (hδ : 0 < δ)
    (Y : ℝ) (Δ : ι → ℝ) :
    CommonJumpSplit (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V) Y δ
      ((∑ x, ∑ z, V x z ^ 2 * |Y * Δ x| * |Y * Δ z|) / δ ^ 2) Δ := by
  obtain ⟨hΦ, hT, hsplit, hnorm, hrank⟩ := split hV hδ (fun x => Y * Δ x)
  refine ⟨_, _, hΦ, hT, hsplit, hnorm, ?_⟩
  rw [le_div_iff₀' (pow_pos hδ 2)]
  exact hrank

/-- (15.2) [co:rank], norm clause: for any installation (15.1) [co:metric] with `‖Φ‖ ≤ δ` and
`V ⪰ λ`, `‖V^{-1/2} Φ V^{-1/2}‖ ≤ δ / λ`. -/
theorem install_norm_le {V Φ : Matrix ι ι ℝ} (hV : V.PosDef) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 ≤ δ) (hlow : ∀ u : ι → ℝ, lam * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (V *ᵥ u))
    (hΦ : ∀ u : ι → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) (u : ι → ℝ) :
    ∑ x, (install V Φ *ᵥ u) x ^ 2 ≤ (δ / lam) ^ 2 * ∑ x, u x ^ 2 := by
  obtain ⟨hAW, -, hAA⟩ := metric_facts hV
  have hW : ∀ v : ι → ℝ,
      ∑ x, (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V *ᵥ v) x ^ 2 ≤ (∑ x, v x ^ 2) / lam := by
    intro v
    rw [le_div_iff₀' hlam]
    refine (hlow _).trans_eq ?_
    have hsq := sum_sq_mulVec (cfc Real.sqrt V)
      (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V *ᵥ v)
    rw [transpose_cfc, hAA, mulVec_mulVec v (cfc Real.sqrt V), hAW, one_mulVec] at hsq
    exact hsq.symm
  have happ : install V Φ *ᵥ u = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V *ᵥ
      (Φ *ᵥ (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V *ᵥ u)) := by
    simp only [install, mulVec_mulVec, Matrix.mul_assoc]
  rw [happ]
  calc _ ≤ (∑ x, (Φ *ᵥ (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V *ᵥ u)) x ^ 2) / lam := hW _
    _ ≤ (δ ^ 2 * ∑ x, (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V *ᵥ u) x ^ 2) / lam := by
        gcongr; exact hΦ _
    _ ≤ (δ ^ 2 * ((∑ x, u x ^ 2) / lam)) / lam := by
        gcongr; exact hW _
    _ = (δ / lam) ^ 2 * ∑ x, u x ^ 2 := by ring

end Anderson2D.CommonJump
