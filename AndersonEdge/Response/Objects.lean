module

public import AndersonEdge.Sources.Objects
public import Anderson2D.Resp.Frame
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Objects of the evolution with fixed small error

§34 [sec:response]: the bounds (34.2) [eq:restr] for a real map, the tail of the singular values of
(34.6) [eq:L19], and the ratios (34.5) [eq:L18] with one small number.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The bounds (34.2) [eq:restr] through order `m` for the real map `W` and the form
`B(f) = ‖R G W f‖² + κ|f|²`, along the four chords and in both orientations. -/
def RestrAt (d : RespData l) (κ : ℝ) (m : ℕ) (C : ℕ → ℝ) {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) :
    Prop := ∀ i : Fin 4, OutBounds d (chord 1 i) m C (toC W) (mapForm d κ (toC W))

/-- The square of the Hilbert–Schmidt norm. -/
def hsSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ := ∑ x, ∑ i, ‖A x i‖ ^ 2

/-- The matrix `R_s G_s W` of (34.6) [eq:L19]. -/
def outMat (d : RespData l) {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) : Matrix (Site l) (Fin n) ℂ :=
  Rmat d * d.G * toC W

/-- The sum of the squares of the singular values after the first `k`: with `k = d₁ − 1` the left
side of (34.6) [eq:L19]. -/
def svTail {n : ℕ} (A : Matrix (Site l) (Fin n) ℂ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico k n, (Matrix.toEuclideanLin A).singularValues i ^ 2

/-- The ratios (34.5) [eq:L18] with one small number `ε₁`, for a slope `a ≤ a₀`, the start `r`, the
end `v`, the size `u` and the entry scale `b` at the start. The condition `v ≤ T` of the paper is
not a field: the field `len` of `Leg.Adm` gives the weaker bound `v − r ≤ p` for the length of the
leg, with `p ≤ εu`. -/
structure RankRatios (ε₁ a₀ a r v u b : ℝ) : Prop where
  /-- `0 < a ≤ a₀`. -/
  slope : 0 < a ∧ a ≤ a₀
  /-- `1 + b_r + log u + √v + v/√u ≤ ε₁av`. -/
  small : 1 + b + Real.log u + √v + v / √u ≤ ε₁ * (a * v)
  /-- `r ≤ ε₁v`. -/
  start : r ≤ ε₁ * v
  /-- `r ≥ 60 log u`. -/
  late : 60 * Real.log u ≤ r
  /-- `a²v ≥ 1/ε₁`. -/
  rate : 1 / ε₁ ≤ a ^ 2 * v

/-- `OutBounds` reads the constants only through order `m`. -/
private theorem objects_outBounds_congr {d : RespData l} {φ : Site l → ℝ} {m : ℕ} {C C' : ℕ → ℝ}
    {n : ℕ} {D : Matrix (Site l) (Fin n) ℂ} {B : (Fin n → ℂ) → ℝ} (h : OutBounds d φ m C D B)
    (hC : ∀ j ≤ m, C j = C' j) : OutBounds d φ m C' D B := by
  intro rev f
  refine ⟨fun j hj => ?_, fun j hj hj' g => ?_⟩
  · rw [← hC j hj]
    exact (h rev f).1 j hj
  · rw [← hC j hj']
    exact (h rev f).2 j hj hj' g

/-- The sum of all squared singular values is the squared Hilbert–Schmidt norm. -/
private theorem objects_sum_sq_sv {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℂ) :
    ∑ i ∈ Finset.Ico 0 n, (Matrix.toEuclideanLin A).singularValues i ^ 2 = hsSq A := by
  set T := Matrix.toEuclideanLin A
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hS := T.isSymmetric_adjoint_comp_self
  have htr : ∀ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      LinearMap.trace ℂ _ (LinearMap.adjoint T ∘ₗ T) =
        ∑ i, inner ℂ (b i) ((LinearMap.adjoint T ∘ₗ T) (b i)) := fun b => by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have h1 : LinearMap.trace ℂ _ (LinearMap.adjoint T ∘ₗ T) =
      ((∑ i, hS.eigenvalues hn i : ℝ) : ℂ) := by
    rw [htr (hS.eigenvectorBasis hn), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (hS.eigenvectorBasis hn).orthonormal.1 i]
    simp
  have h2 : LinearMap.trace ℂ _ (LinearMap.adjoint T ∘ₗ T) = ((hsSq A : ℝ) : ℂ) := by
    have h3 : ∀ i : Fin n, inner ℂ (EuclideanSpace.basisFun (Fin n) ℂ i)
        ((LinearMap.adjoint T ∘ₗ T) (EuclideanSpace.basisFun (Fin n) ℂ i)) =
          ((∑ x, ‖A x i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      have h4 : ‖T (EuclideanSpace.basisFun (Fin n) ℂ i)‖ ^ 2 = ∑ x, ‖A x i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [T, Matrix.toLpLin_apply]
      rw [← h4, Complex.ofReal_pow]
      rfl
    rw [htr (EuclideanSpace.basisFun (Fin n) ℂ), Finset.sum_congr rfl fun i _ => h3 i,
      ← Complex.ofReal_sum, hsSq, Finset.sum_comm]
  rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_congr rfl fun i _ => T.sq_singularValues_fin hn i]
  exact_mod_cast h1.symm.trans h2

/-- (34.2) [eq:restr] is monotone in the regularizer and in the constants. -/
theorem restr_mono {d : RespData l} {κ κ' : ℝ} (h : κ ≤ κ') {m : ℕ} {C C' : ℕ → ℝ}
    (hC : ∀ j ≤ m, 0 ≤ C j ∧ C j ≤ C' j) {n : ℕ} {W : Matrix (Site l) (Fin n) ℝ}
    (hW : RestrAt d κ m C W) : RestrAt d κ' m C' W := by
  intro i
  -- the constants above order `m` are replaced by `0`
  have h1 := objects_outBounds_congr (C' := fun j => if j ≤ m then C j else 0) (hW i)
    fun j hj => (ite_eq_left hj).symm
  have h2 := h1.mono (m' := m) (C' := fun j => if j ≤ m then C' j else 0)
    (B' := mapForm d κ' (toC W)) le_rfl
    (fun j => by
      by_cases hj : j ≤ m
      · simpa [hj] using hC j hj
      · simp [hj])
    fun f => by
      unfold mapForm
      gcongr
  exact objects_outBounds_congr h2 fun j hj => ite_eq_left hj

/-- The Gram matrix of `R_sG_sW` is real and equals `Wᵗ(Im G_s)W` (Ward), and the sum of all
squared singular values is the squared Hilbert–Schmidt norm. -/
theorem outMat_gram {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} (hd : StatePt H E d)
    {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) :
    (outMat d W)ᴴ * outMat d W = toC (Wᵀ * d.G.map Complex.im * W) ∧
      svTail (outMat d W) 0 = hsSq (outMat d W) :=
  ⟨(frame_gram hd (κ₀ := 1) (lam := 0) one_pos W).1, objects_sum_sq_sv _⟩

/-- The consequences of (34.5) [eq:L18] that the proof uses: `av ≥ 1/ε₁`, `au ≥ 1/ε₁` when
`v ≤ u`, and `v ≥ 60(log u)/ε₁`. -/
theorem ratios_large {ε₁ a₀ a r v u b : ℝ} (h : RankRatios ε₁ a₀ a r v u b) (hε : 0 < ε₁)
    (ha : a₀ ≤ 1) (hu : 1 ≤ u) :
    0 < v ∧ 1 / ε₁ ≤ a * v ∧ 60 * Real.log u ≤ ε₁ * v ∧ (v ≤ u → 1 / ε₁ ≤ a ^ 2 * u) := by
  obtain ⟨⟨ha0, haa⟩, -, hstart, hlate, hrate⟩ := h
  have hv : 0 < v :=
    pos_of_mul_pos_right ((one_div_pos.2 hε).trans_le hrate) (sq_nonneg a)
  have ha1 : a ^ 2 ≤ a := by
    rw [sq]
    exact mul_le_of_le_one_left ha0.le (haa.trans ha)
  exact ⟨hv, hrate.trans (mul_le_mul_of_nonneg_right ha1 hv.le), hlate.trans hstart,
    fun hvu => hrate.trans (mul_le_mul_of_nonneg_left hvu (sq_nonneg a))⟩

end AndersonEdge
