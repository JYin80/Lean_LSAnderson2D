module

public import AndersonEdge.Assembly.Legs
public import AndersonEdge.Assembly.PathRows
public import AndersonEdge.Restoration.Guard
public import AndersonEdge.Response.Maps
public import Anderson2D.Legs.PathEst
public import Anderson2D.Unif.DynCaps

/-!
# The Gram matrices of the lists on a leg

§43.2 [sub:joint-2]: (43.1) [eq:L43] on the leg from a stage to its left limit, the lower bound of
the Gram matrices.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The lower bound of the Gram matrices in (43.1) [eq:L43] at the node `j` for the operator of the
stage `m`, with the constant `cg`, on every protected list of the stage `m`. -/
def AsmPath.GramAt (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (cg : ℝ) (m j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ s : ListIx l, Q.Prot K H m ω s → ∀ f : Fin (Q.dm s.1) → ℝ,
    Real.exp (-(cg * (1 + Real.log H.u + √(physTime Q.g H.h j) + physTime Q.g H.h j / √H.u +
      physTime Q.g H.h j * s.1 / H.u))) * ∑ j, f j ^ 2 ≤
        f ⬝ᵥ (srcGram (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) j ω) (s.2 * Q.V s ω) *ᵥ f)

/-- The ceiling of the normalized fourth norms in (43.1) [eq:L43] at the node `j` for the operator
of the stage `m`, on every protected list of the stage `m`. -/
def AsmPath.FourthAt (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (c4 : ℝ) (m j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ s : ListIx l, Q.Prot K H m ω s → ∀ f : Fin (Q.dm s.1) → ℝ,
    √(Fq (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) j ω) (colVec (s.2 * Q.V s ω) f)) ≤
      c4 * Rq (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) j ω) (colVec (s.2 * Q.V s ω) f)

/-- (43.1) [eq:L43] is the bound of the Gram matrices and the ceiling of the fourth norms. -/
theorem listAt_iff (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (cg c4 : ℝ) (m j : ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    Q.ListAt K H cg c4 m j ω ↔ Q.GramAt K H cg m j ω ∧ Q.FourthAt K H c4 m j ω :=
  ⟨fun h => ⟨fun s hs f => (h s hs f).1, fun s hs f => (h s hs f).2⟩,
    fun h s hs f => ⟨h.1 s hs f, h.2 s hs f⟩⟩

omit [NeZero kt] [∀ k, MeasurableSpace (Ωs k)] in
/-- The kept part of a list is a source of (34.2) [eq:restr]: the squared first norms of the columns
of `S₀V` have a sum of at most `k²`, for orthonormal `V`. -/
theorem list_first {h u c C : ℝ} {k r : ℕ} {S₀ : Matrix (Site l) (Fin k) ℝ}
    {V₀ : Matrix (Fin k) (Fin r) ℝ} (hS : PrimaryList h u c C S₀) (hV : V₀ᵀ * V₀ = 1) :
    ∑ i, (∑ y, |(S₀ * V₀) y i|) ^ 2 ≤ (k : ℝ) ^ 2 := by
  have hr : r ≤ k := by
    have h1 : (V₀ᵀ * V₀).rank = r := by rw [hV, Matrix.rank_one, Fintype.card_fin]
    have h2 := (Matrix.rank_mul_le_right V₀ᵀ V₀).trans (Matrix.rank_le_height V₀)
    omega
  have h1 : ∀ i, ∑ y, |(S₀ * V₀) y i| ≤ ∑ j, |V₀ j i| := fun i => by
    calc ∑ y, |(S₀ * V₀) y i| ≤ ∑ y, ∑ j, S₀ y j * |V₀ j i| := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Matrix.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (hS.1 y j)]
      _ = ∑ j, |V₀ j i| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, hS.2.1 j, one_mul]
  have h2 : ∀ i, ∑ j, V₀ j i ^ 2 = 1 := fun i => by
    have h3 := congrFun (congrFun hV i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, sq]
  calc ∑ i, (∑ y, |(S₀ * V₀) y i|) ^ 2 ≤ ∑ _i : Fin r, (k : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |V₀ j i|)
        simp only [sq_abs, h2 i, Finset.card_univ, Fintype.card_fin, mul_one] at h3
        exact (pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => abs_nonneg _) (h1 i) 2).trans h3
    _ ≤ (k : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)


/-- An approximate whitening of a measurable family of positive definite matrices. -/
private theorem listGram_whiten {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Ω → Matrix (Fin d) (Fin d) ℝ) (hP : ∀ i j, Measurable fun ω => P ω i j) :
    ∃ W : Ω → Matrix (Fin d) (Fin d) ℝ, (∀ i j, Measurable fun ω => W ω i j) ∧
      ∀ ω, (P ω).PosDef → ∀ g : Fin d → ℝ,
        (∑ j, g j ^ 2) / 2 ≤ (W ω *ᵥ g) ⬝ᵥ (P ω *ᵥ (W ω *ᵥ g)) ∧
        (W ω *ᵥ g) ⬝ᵥ (P ω *ᵥ (W ω *ᵥ g)) ≤ 2 * ∑ j, g j ^ 2 := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin d → Fin d → ℚ)
  let q : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k => Matrix.of fun i j => (e k i j : ℝ)
  set η : ℝ := 1 / (2 * (d + 1)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  let Φ : Ω → ℕ → Prop := fun ω k => ∀ i j, |((q k)ᵀ * P ω * q k - 1) i j| ≤ η
  have hΦ : ∀ k, MeasurableSet {ω | Φ ω k} := by
    intro k
    have e1 : {ω | Φ ω k} = ⋂ i, ⋂ j, {ω | |((q k)ᵀ * P ω * q k - 1) i j| ≤ η} := by
      ext ω; simp [Φ]
    rw [e1]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    refine measurableSet_le ?_ measurable_const
    have h1 : (fun ω => ((q k)ᵀ * P ω * q k - 1) i j) =
        fun ω => (∑ b, (∑ a, (q k)ᵀ i a * P ω a b) * q k b j) -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      funext ω
      simp [Matrix.mul_apply, Matrix.sub_apply]
    have h2 : Measurable fun ω => ((q k)ᵀ * P ω * q k - 1) i j := by
      rw [h1]
      exact (Finset.measurable_sum _ fun b _ => (Finset.measurable_sum _ fun a _ =>
        (hP a b).const_mul _).mul_const _).sub measurable_const
    exact continuous_abs.measurable.comp h2
  have hex : ∀ ω, ∃ k, Φ ω k ∨ ¬ ∃ j, Φ ω j := by
    intro ω
    by_cases h : ∃ j, Φ ω j
    · exact h.imp fun k hk => Or.inl hk
    · exact ⟨0, Or.inr h⟩
  have hfind : Measurable fun ω => Nat.find (hex ω) := by
    refine measurable_find hex fun k => ?_
    have e1 : {ω | Φ ω k ∨ ¬ ∃ j, Φ ω j} = {ω | Φ ω k} ∪ (⋃ j, {ω | Φ ω j})ᶜ := by
      ext ω; simp
    rw [e1]
    exact (hΦ k).union (MeasurableSet.iUnion hΦ).compl
  refine ⟨fun ω => q (Nat.find (hex ω)), fun i j => ?_, fun ω hpos g => ?_⟩
  · exact (measurable_from_nat (f := fun k => q k i j)).comp hfind
  -- a rational matrix that whitens exists
  have hne : ∃ k, Φ ω k := by
    obtain ⟨U, lam, hUU, hspec, hlam⟩ : ∃ (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
        Uᵀ * U = 1 ∧ P ω = U * diagonal lam * Uᵀ ∧ ∀ i, 0 < lam i := by
      have hh := hpos.isHermitian
      refine ⟨(hh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ), hh.eigenvalues, ?_, ?_,
        fun i => hpos.eigenvalues_pos i⟩
      · have := (Unitary.mem_iff.1 hh.eigenvectorUnitary.property).1
        simpa [Matrix.star_eq_conjTranspose] using this
      · have h := hh.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h
    set D : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => (√(lam i))⁻¹ with hD
    set R : Matrix (Fin d) (Fin d) ℝ := U * D with hR
    have hRR : Rᵀ * P ω * R = 1 := by
      have h1 : Rᵀ * P ω * R = D * (Uᵀ * U) * diagonal lam * (Uᵀ * U) * D := by
        rw [hR, hspec, transpose_mul, hD, diagonal_transpose]
        simp only [Matrix.mul_assoc]
      rw [h1, hUU, Matrix.mul_one, Matrix.mul_one, hD, diagonal_mul_diagonal,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      have hl := hlam i
      have hs : √(lam i) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
      field_simp
      rw [Real.sq_sqrt hl.le]
    let O : Set (Fin d → Fin d → ℝ) :=
      {M | ∀ i j, |((Matrix.of M)ᵀ * P ω * Matrix.of M - 1) i j| < η}
    have hO : IsOpen O := by
      have e1 : O = ⋂ i, ⋂ j, {M | |((Matrix.of M)ᵀ * P ω * Matrix.of M - 1) i j| < η} := by
        ext M; simp [O]
      rw [e1]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      refine isOpen_lt ?_ continuous_const
      have h1 : (fun M : Fin d → Fin d → ℝ => ((Matrix.of M)ᵀ * P ω * Matrix.of M - 1) i j) =
          fun M => (∑ b, (∑ a, M a i * P ω a b) * M b j) - (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        funext M
        simp [Matrix.mul_apply, Matrix.sub_apply]
      have h2 : Continuous fun M : Fin d → Fin d → ℝ =>
          ((Matrix.of M)ᵀ * P ω * Matrix.of M - 1) i j := by
        rw [h1]
        fun_prop
      exact h2.abs
    have hOne : O.Nonempty := by
      refine ⟨fun i j => R i j, fun i j => ?_⟩
      have h1 : (Matrix.of fun i j => R i j) = R := rfl
      rw [h1, hRR, sub_self]
      simpa using hη0
    have hdense : DenseRange fun (M : Fin d → Fin d → ℚ) (i j : Fin d) => (M i j : ℝ) := by
      have h1 : DenseRange fun (v : Fin d → ℚ) (j : Fin d) => (v j : ℝ) :=
        DenseRange.piMap fun _ => Rat.denseRange_cast
      exact DenseRange.piMap (f := fun _ (v : Fin d → ℚ) (j : Fin d) => (v j : ℝ)) fun _ => h1
    obtain ⟨M, hM⟩ := hdense.exists_mem_open hO hOne
    obtain ⟨k, hk⟩ := he M
    refine ⟨k, fun i j => ?_⟩
    have h1 : q k = Matrix.of fun i j => (M i j : ℝ) := by simp only [q, hk]
    rw [h1]
    exact (hM i j).le
  have hΦk : Φ ω (Nat.find (hex ω)) := by
    rcases Nat.find_spec (hex ω) with h | h
    · exact h
    · exact absurd hne h
  set M := q (Nat.find (hex ω)) with hM
  set E := Mᵀ * P ω * M - 1 with hE
  have hquad : (M *ᵥ g) ⬝ᵥ (P ω *ᵥ (M *ᵥ g)) = (∑ j, g j ^ 2) + g ⬝ᵥ (E *ᵥ g) := by
    have h1 : (M *ᵥ g) ⬝ᵥ (P ω *ᵥ (M *ᵥ g)) = g ⬝ᵥ ((Mᵀ * P ω * M) *ᵥ g) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec g, vecMul_transpose]
    have h2 : Mᵀ * P ω * M = 1 + E := by rw [hE]; abel
    rw [h1, h2, add_mulVec, one_mulVec, dotProduct_add]
    simp only [dotProduct, sq]
  have herr : |g ⬝ᵥ (E *ᵥ g)| ≤ (∑ j, g j ^ 2) / 2 := by
    have h1 : |g ⬝ᵥ (E *ᵥ g)| ≤ η * (∑ j, |g j|) ^ 2 := by
      have h2 : g ⬝ᵥ (E *ᵥ g) = ∑ i, ∑ j, g i * (E i j * g j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [h2, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      calc |g i| * (|E i j| * |g j|) ≤ |g i| * (η * |g j|) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hΦk i j) (abs_nonneg _))
              (abs_nonneg _)
        _ = η * (|g i| * |g j|) := by ring
    have h3 : (∑ j, |g j|) ^ 2 ≤ (d : ℝ) * ∑ j, g j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |g j|)
      simpa [sq_abs] using this
    have h4 : η * (d : ℝ) ≤ 1 / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have h5 : 0 ≤ ∑ j, g j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc |g ⬝ᵥ (E *ᵥ g)| ≤ η * ((d : ℝ) * ∑ j, g j ^ 2) := h1.trans
          (mul_le_mul_of_nonneg_left h3 hη0.le)
      _ = (η * d) * ∑ j, g j ^ 2 := by ring
      _ ≤ 1 / 2 * ∑ j, g j ^ 2 := mul_le_mul_of_nonneg_right h4 h5
      _ = _ := by ring
  have h5 : 0 ≤ ∑ j, g j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hquad]
  rw [abs_le] at herr
  constructor
  · linarith [herr.1]
  · linarith [herr.2]

/-- A net of the unit sphere of `ℝ^d`. -/
private theorem listGram_net (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), (N.card : ℝ) ≤ (6 / δ) ^ d ∧ (∀ y ∈ N, ‖y‖ = 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ := by
  classical
  obtain ⟨M, hc, hM⟩ := Anderson2D.TwoGauss.exists_ball_net (E := EuclideanSpace ℝ (Fin d)) 1
    (δ / 2) (by positivity) (by linarith)
  rw [finrank_euclideanSpace_fin] at hc
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z =>
    if h : ∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ δ / 2 then h.choose else z
  have hφ : ∀ z, (∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ δ / 2) → ‖φ z‖ = 1 ∧ ‖φ z - z‖ ≤ δ / 2 := by
    intro z h
    simp only [φ, dite_eq_left h]
    exact h.choose_spec
  refine ⟨(M.filter fun z => ∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ δ / 2).image φ, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.2 (Finset.card_image_le.trans (Finset.card_filter_le _ _))).trans
      (hc.trans_eq ?_)
    congr 1
    field_simp
    ring
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact (hφ z (Finset.mem_filter.1 hz).2).1
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := hM x hx.le
    have hzx : ∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ δ / 2 := ⟨x, hx, hxz⟩
    refine ⟨φ z, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hz, hzx⟩), ?_⟩
    have h1 := (hφ z hzx).2
    have h2 := norm_sub_le_norm_sub_add_norm_sub x z (φ z)
    rw [norm_sub_rev z] at h2
    linarith

/-- From a net to the sphere with induction along the nodes. -/
private theorem listGram_fall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℕ → E →L[ℝ] F) (nT : ℕ) (Nc Nf : Finset E)
    (Λ : ℝ) (hNc : ∀ y ∈ Nc, ‖y‖ = 1) (hNf : ∀ y ∈ Nf, ‖y‖ = 1)
    (covc : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ Nc, ‖x - y‖ ≤ 1 / 2)
    (covf : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ Nf, ‖x - y‖ ≤ Real.exp (-Λ) / 10)
    (h0 : ∀ x : E, ‖x‖ = 1 → 1 / 2 ≤ ‖T 0 x‖ ^ 2 ∧ ‖T 0 x‖ ^ 2 ≤ 2)
    (step : ∀ J ≤ nT, (∀ i < J, ∀ h, Real.exp (-(Λ + 3)) * ‖T 0 h‖ ^ 2 ≤ ‖T i h‖ ^ 2) →
      ∀ y, y ∈ Nc ∨ y ∈ Nf → 0 < ‖T J y‖ ^ 2 ∧
        |Real.log (‖T J y‖ ^ 2) - Real.log (‖T 0 y‖ ^ 2)| ≤ Λ) :
    ∀ J ≤ nT, ∀ h, Real.exp (-(Λ + 3)) * ‖T 0 h‖ ^ 2 ≤ ‖T J h‖ ^ 2 := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    intro hJ h
    have hstep := step J hJ fun i hi => ih i hi (hi.le.trans hJ)
    have hunit : ∀ x : E, ‖x‖ = 1 →
        Real.exp (-(Λ + 3)) * ‖T 0 x‖ ^ 2 ≤ ‖T J x‖ ^ 2 := by
      intro x hx
      set e2 := Real.exp (Λ / 2) with he2
      have he20 : 0 < e2 := Real.exp_pos _
      have he2sq : e2 ^ 2 = Real.exp Λ := by
        rw [he2, sq, ← Real.exp_add, add_halves]
      have hlog : ∀ y, y ∈ Nc ∨ y ∈ Nf → ‖y‖ = 1 →
          Real.exp (-Λ) / 2 ≤ ‖T J y‖ ^ 2 ∧ ‖T J y‖ ^ 2 ≤ 2 * Real.exp Λ := by
        intro y hy hy1
        obtain ⟨hpos, hl⟩ := hstep y hy
        obtain ⟨a1, a2⟩ := h0 y hy1
        have hpos0 : 0 < ‖T 0 y‖ ^ 2 := lt_of_lt_of_le (by norm_num) a1
        rw [abs_le] at hl
        have u1 : ‖T J y‖ ^ 2 ≤ ‖T 0 y‖ ^ 2 * Real.exp Λ := by
          have := (Real.log_le_iff_le_exp hpos).1
            (show Real.log (‖T J y‖ ^ 2) ≤ Real.log (‖T 0 y‖ ^ 2) + Λ by linarith [hl.2])
          rwa [Real.exp_add, Real.exp_log hpos0] at this
        have u2 : ‖T 0 y‖ ^ 2 * Real.exp (-Λ) ≤ ‖T J y‖ ^ 2 := by
          have := (Real.le_log_iff_exp_le hpos).1
            (show Real.log (‖T 0 y‖ ^ 2) + -Λ ≤ Real.log (‖T J y‖ ^ 2) by linarith [hl.1])
          rwa [Real.exp_add, Real.exp_log hpos0] at this
        constructor
        · refine le_trans ?_ u2
          have := mul_le_mul_of_nonneg_right a1 (Real.exp_pos (-Λ)).le
          linarith
        · exact u1.trans (mul_le_mul_of_nonneg_right a2 (Real.exp_pos Λ).le)
      have hup : ‖T J‖ ≤ 3 * e2 := by
        have h1 : ∀ y ∈ Nc, ‖T J y‖ ≤ 3 / 2 * e2 := by
          intro y hy
          have := (hlog y (Or.inl hy) (hNc y hy)).2
          rw [← he2sq] at this
          refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
          nlinarith [sq_nonneg e2]
        have h2 : ‖T J‖ ≤ 3 / 2 * e2 + ‖T J‖ / 2 := by
          refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
          obtain ⟨y, hy, hzy⟩ := covc z hz
          have e1 : T J z = T J y + T J (z - y) := by rw [map_sub]; abel
          rw [e1]
          refine (norm_add_le _ _).trans (add_le_add (h1 y hy) ?_)
          refine ((T J).le_opNorm _).trans ?_
          have := mul_le_mul_of_nonneg_left hzy (norm_nonneg (T J))
          linarith
        linarith
      obtain ⟨y, hy, hxy⟩ := covf x hx
      have hlow : 7 / 10 * Real.exp (-(Λ / 2)) ≤ ‖T J y‖ := by
        have h1 := (hlog y (Or.inr hy) (hNf y hy)).1
        have h2 : Real.exp (-(Λ / 2)) ^ 2 = Real.exp (-Λ) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
        rw [mul_pow, h2]
        nlinarith [Real.exp_pos (-Λ)]
      have herr : ‖T J (y - x)‖ ≤ 3 / 10 * Real.exp (-(Λ / 2)) := by
        have h1 : ‖y - x‖ ≤ Real.exp (-Λ) / 10 := by rwa [norm_sub_rev]
        refine ((T J).le_opNorm _).trans ?_
        refine (mul_le_mul hup h1 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        have h2 : e2 * Real.exp (-Λ) = Real.exp (-(Λ / 2)) := by
          rw [he2, ← Real.exp_add]; congr 1; ring
        rw [← h2]; ring
      have hx2 : 4 / 10 * Real.exp (-(Λ / 2)) ≤ ‖T J x‖ := by
        have e1 : T J y = T J x + T J (y - x) := by rw [map_sub]; abel
        have h1 := norm_add_le (T J x) (T J (y - x))
        rw [← e1] at h1
        linarith
      have hx3 : 16 / 100 * Real.exp (-Λ) ≤ ‖T J x‖ ^ 2 := by
        have h2 : Real.exp (-(Λ / 2)) ^ 2 = Real.exp (-Λ) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have := pow_le_pow_left₀ (by positivity) hx2 2
        rw [mul_pow, h2] at this
        linarith
      have h20 : (25 : ℝ) / 2 ≤ Real.exp 3 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h2]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)
      have h3 : Real.exp (-(Λ + 3)) * 2 ≤ 16 / 100 * Real.exp (-Λ) := by
        have h4 : Real.exp (-(Λ + 3)) = Real.exp (-Λ) * (Real.exp 3)⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        have h5 : (Real.exp 3)⁻¹ ≤ 2 / 25 := by
          rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
          linarith
        rw [h4]
        have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-Λ)).le
        linarith
      calc Real.exp (-(Λ + 3)) * ‖T 0 x‖ ^ 2 ≤ Real.exp (-(Λ + 3)) * 2 :=
            mul_le_mul_of_nonneg_left (h0 x hx).2 (Real.exp_pos _).le
        _ ≤ 16 / 100 * Real.exp (-Λ) := h3
        _ ≤ _ := hx3
    by_cases hh : h = 0
    · simp [hh]
    have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
    have hx : ‖‖h‖⁻¹ • h‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hunit _ hx
    rw [map_smul, map_smul, norm_smul, norm_smul, mul_pow, mul_pow] at h1
    have h2 : (0 : ℝ) < ‖‖h‖⁻¹‖ ^ 2 := by
      have : ‖‖h‖⁻¹‖ ≠ 0 := by
        rw [norm_inv, norm_norm]; exact inv_ne_zero hn.ne'
      positivity
    rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 h2

/-- A maximal bound for a product of factors close to one, with the drift and the second moment of
each factor given on an event of the past. -/
private theorem listGram_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ i, MeasurableSet[𝓕 i] (G i)) (ρ : ℕ → Ω → ℝ) (hρ : ∀ i, Measurable[𝓕 (i + 1)] (ρ i))
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) (hρβ : ∀ i ω, ω ∈ G i → |ρ i ω| ≤ β) (K : ℕ)
    (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h1 : ∀ i < K, ∀ᵐ ω ∂μ, ω ∈ G i → |(μ[(G i).indicator (ρ i) | 𝓕 i]) ω| ≤ a i)
    (h2 : ∀ i < K, ∀ᵐ ω ∂μ, ω ∈ G i →
      (μ[(G i).indicator (fun ω => ρ i ω ^ 2) | 𝓕 i]) ω ≤ b i)
    (x : ℝ) (hx : 0 ≤ x) :
    μ {ω | ∃ J ≤ K, (∀ i < J, ω ∈ G i) ∧ x + ∑ i ∈ Finset.range K, (a i + 2 * b i) <
        |∑ i ∈ Finset.range J, Real.log (1 + ρ i ω)|} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 /
        (2 * ((∑ i ∈ Finset.range K, 8 * b i) + 4 * β * x)))) := by
  classical
  set X : ℕ → Ω → ℝ := fun i => (G i).indicator fun ω => Real.log (1 + ρ i ω) with hX
  set Ei : ℕ → Ω → ℝ := fun i => μ[X i | 𝓕 i] with hEi
  have hGm : ∀ i, MeasurableSet (G i) := fun i => 𝓕.le i _ (hG i)
  have hρm : ∀ i, Measurable (ρ i) := fun i => (hρ i).mono (𝓕.le (i + 1)) le_rfl
  have hXm1 : ∀ i, Measurable[𝓕 (i + 1)] (X i) := fun i =>
    ((hρ i).const_add 1).log.indicator (𝓕.mono (Nat.le_succ i) _ (hG i))
  have hXm : ∀ i, Measurable (X i) := fun i => (hXm1 i).mono (𝓕.le (i + 1)) le_rfl
  have hlog : ∀ r : ℝ, |r| ≤ 1 / 2 → |Real.log (1 + r)| ≤ 2 * |r| ∧
      |Real.log (1 + r) - r| ≤ 2 * r ^ 2 := by
    intro r hr
    rw [abs_le] at hr
    have hp : 0 < 1 + r := by linarith [hr.1]
    have h3 := Real.log_le_sub_one_of_pos hp
    have h4 := Real.one_sub_inv_le_log_of_pos hp
    have h5 : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp; ring
    rw [h5] at h4
    have h6 : r - 2 * r ^ 2 ≤ r / (1 + r) := by
      rw [le_div_iff₀ hp]
      nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1 + 2 * r by linarith [hr.1])]
    have h7 : -(2 * |r|) ≤ r / (1 + r) := by
      rw [le_div_iff₀ hp]
      rcases abs_cases r with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [c] <;> nlinarith [hr.1, hr.2]
    constructor
    · rw [abs_le]
      exact ⟨h7.trans h4, by linarith [le_abs_self r, abs_nonneg r]⟩
    · rw [abs_le]
      exact ⟨by linarith, by nlinarith [sq_nonneg r]⟩
  have hXb : ∀ i ω, |X i ω| ≤ 2 * β := by
    intro i ω
    by_cases h : ω ∈ G i
    · simp only [hX, Set.indicator_of_mem h]
      exact (hlog _ ((hρβ i ω h).trans hβ)).1.trans (by linarith [hρβ i ω h])
    · simp only [hX, Set.indicator_of_notMem h, abs_zero]; linarith
  have hXi : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (hXm i).aestronglyMeasurable (2 * β)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hXb i ω)
  have hρ1 : ∀ i, Integrable ((G i).indicator (ρ i)) μ := fun i =>
    Integrable.of_bound ((hρm i).indicator (hGm i)).aestronglyMeasurable β
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        by_cases h : ω ∈ G i
        · rw [Set.indicator_of_mem h]; exact hρβ i ω h
        · rw [Set.indicator_of_notMem h, abs_zero]; exact hβ0)
  have hρ2 : ∀ i, Integrable ((G i).indicator fun ω => ρ i ω ^ 2) μ := fun i =>
    Integrable.of_bound (((hρm i).pow_const 2).indicator (hGm i)).aestronglyMeasurable (β ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        by_cases h : ω ∈ G i
        · rw [Set.indicator_of_mem h, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hρβ i ω h) 2
        · rw [Set.indicator_of_notMem h, abs_zero]; exact sq_nonneg _)
  -- the drift of the compensator
  have hEb : ∀ i < K, ∀ᵐ ω ∂μ, |Ei i ω| ≤ a i + 2 * b i := by
    intro i hi
    have hsupp : ∀ᵐ ω ∂μ, ω ∉ G i → Ei i ω = 0 := by
      have e1 : (G i).indicator (X i) = X i := by
        simp only [hX, Set.indicator_indicator, Set.inter_self]
      have h3 := condExp_indicator (μ := μ) (m := 𝓕 i) (hXi i) (hG i)
      rw [e1] at h3
      filter_upwards [h3] with ω h4 h5
      simp only [hEi]
      rw [h4, Set.indicator_of_notMem h5]
    have hd : Integrable (fun ω => X i ω - (G i).indicator (ρ i) ω) μ := (hXi i).sub (hρ1 i)
    have hle : ∀ ω, |X i ω - (G i).indicator (ρ i) ω| ≤
        2 * (G i).indicator (fun ω => ρ i ω ^ 2) ω := by
      intro ω
      by_cases h : ω ∈ G i
      · simp only [hX, Set.indicator_of_mem h]
        exact (hlog _ ((hρβ i ω h).trans hβ)).2
      · simp [hX, Set.indicator_of_notMem h]
    have h3 : ∀ᵐ ω ∂μ, |(μ[fun ω => X i ω - (G i).indicator (ρ i) ω | 𝓕 i]) ω| ≤
        2 * (μ[(G i).indicator (fun ω => ρ i ω ^ 2) | 𝓕 i]) ω := by
      have c1 := condExp_mono (m := 𝓕 i) hd ((hρ2 i).const_mul 2)
        (ae_of_all _ fun ω => (le_abs_self _).trans (hle ω))
      have c2 := condExp_mono (m := 𝓕 i) hd.neg ((hρ2 i).const_mul 2)
        (ae_of_all _ fun ω => (neg_le_abs _).trans (hle ω))
      have c3 := condExp_smul (μ := μ) (2 : ℝ) ((G i).indicator fun ω => ρ i ω ^ 2) (𝓕 i)
      have c4 := condExp_neg (μ := μ) (fun ω => X i ω - (G i).indicator (ρ i) ω) (𝓕 i)
      filter_upwards [c1, c2, c3, c4] with ω d1 d2 d3 d4
      have e2 : (fun ω => 2 * (G i).indicator (fun ω => ρ i ω ^ 2) ω) =
          (2 : ℝ) • (G i).indicator fun ω => ρ i ω ^ 2 := rfl
      rw [e2, d3] at d1 d2
      rw [d4] at d2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at d1 d2
      exact abs_le.2 ⟨by linarith, d1⟩
    have h4 := condExp_sub (m := 𝓕 i) (hXi i) (hρ1 i)
    filter_upwards [h1 i hi, h2 i hi, h3, h4, hsupp] with ω d1 d2 d3 d4 d5
    by_cases h : ω ∈ G i
    · have e3 : (fun ω => X i ω - (G i).indicator (ρ i) ω) = X i - (G i).indicator (ρ i) := rfl
      rw [e3, d4] at d3
      simp only [Pi.sub_apply] at d3
      have d6 := d1 h
      have d7 := d2 h
      rw [abs_le] at d3 d6 ⊢
      simp only [hEi]
      constructor <;> linarith [d3.1, d3.2, d6.1, d6.2]
    · rw [d5 h, abs_zero]
      linarith [ha i, hb i]
  -- the compensated sum
  set Z : ℕ → Ω → ℝ := fun i ω => X i ω - Ei i ω with hZ
  set Y : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range j, Z i ω with hY
  have hEim : ∀ i, Measurable[𝓕 i] (Ei i) := fun i => stronglyMeasurable_condExp.measurable
  have hZm : ∀ i, Measurable[𝓕 (i + 1)] (Z i) := fun i =>
    (hXm1 i).sub ((hEim i).mono (𝓕.mono (Nat.le_succ i)) le_rfl)
  have hZm0 : ∀ i, Measurable (Z i) := fun i => (hZm i).mono (𝓕.le (i + 1)) le_rfl
  have hEib : ∀ i, ∀ᵐ ω ∂μ, |Ei i ω| ≤ 2 * β := by
    intro i
    exact ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝓕 i) (ae_of_all _ (hXb i))
  have hZb : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ 4 * β := by
    intro i
    filter_upwards [hEib i] with ω h
    exact (abs_sub _ _).trans (by linarith [hXb i ω])
  have hY' : Adapted 𝓕 Y := fun j => by
    refine Finset.measurable_sum _ fun i hi => ?_
    exact (hZm i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl
  have hinc : ∀ j ω, Y (j + 1) ω - Y j ω = Z j ω := fun j ω => by
    simp only [hY, Finset.sum_range_succ, add_sub_cancel_left]
  have hexpi : ∀ j (t : ℝ), Integrable (fun ω => Real.exp (t * Z j ω)) μ := by
    intro j t
    refine Integrable.of_bound ((hZm0 j).const_mul t).exp.aestronglyMeasurable
      (Real.exp (|t| * (4 * β))) ?_
    filter_upwards [hZb j] with ω h
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hfre := Anderson2D.Grid.freedman_maximal (P := μ) 𝓕 Y (fun i => 8 * b i) (2 * β) K hY'
    (fun ω => by simp [hY]) (by linarith) (fun i => by linarith [hb i])
    (fun j _ t _ => by
      have e1 : (fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω))) =
          fun ω => Real.exp (t * Z j ω) := by funext ω; rw [hinc]
      rw [e1]; exact hexpi j t)
    (fun j hj t ht => by
      have e1 : (fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω))) =
          fun ω => Real.exp (t * Z j ω) := by funext ω; rw [hinc]
      rw [e1]
      have hZi : Integrable (Z j) μ := (hXi j).sub integrable_condExp
      have hZ2 : Integrable (fun ω => Z j ω ^ 2) μ := by
        refine Integrable.of_bound ((hZm0 j).pow_const 2).aestronglyMeasurable ((4 * β) ^ 2) ?_
        filter_upwards [hZb j] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have hexp : ∀ᵐ ω ∂μ, Real.exp (t * Z j ω) ≤ 1 + t * Z j ω + t ^ 2 * Z j ω ^ 2 := by
        filter_upwards [hZb j] with ω h
        have h3 : |t * Z j ω| ≤ 1 := by
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
          have : |t| * (4 * β) = |t| * (2 * (2 * β)) := by ring
          rw [this]; exact ht.le
        have h4 := Real.abs_exp_sub_one_sub_id_le h3
        rw [abs_le, mul_pow] at h4
        linarith [h4.2]
      have i1 : Integrable (fun ω => 1 + t * Z j ω) μ := (integrable_const 1).add (hZi.const_mul t)
      have i2 : Integrable (fun ω => 1 + t * Z j ω + t ^ 2 * Z j ω ^ 2) μ :=
        i1.add (hZ2.const_mul _)
      have c1 := condExp_mono (m := 𝓕 j) (hexpi j t) i2 hexp
      have c2 := condExp_add (m := 𝓕 j) i1 (hZ2.const_mul (t ^ 2))
      have c3 := condExp_add (m := 𝓕 j) (integrable_const (1 : ℝ)) (hZi.const_mul t)
      have c4 := condExp_smul (μ := μ) t (Z j) (𝓕 j)
      have c5 := condExp_smul (μ := μ) (t ^ 2) (fun ω => Z j ω ^ 2) (𝓕 j)
      have c6 : μ[fun _ => (1 : ℝ) | 𝓕 j] = fun _ => 1 := condExp_const (𝓕.le j) 1
      -- the compensated increment has mean zero
      have c7 : ∀ᵐ ω ∂μ, (μ[Z j | 𝓕 j]) ω = 0 := by
        have d1 := condExp_sub (m := 𝓕 j) (hXi j) (integrable_condExp (m := 𝓕 j) (f := X j))
        have d2 : μ[Ei j | 𝓕 j] = Ei j :=
          condExp_of_stronglyMeasurable (𝓕.le j) stronglyMeasurable_condExp integrable_condExp
        filter_upwards [d1] with ω h
        have e2 : Z j = X j - Ei j := rfl
        rw [e2]
        rw [show μ[X j - Ei j | 𝓕 j] ω = (μ[X j | 𝓕 j] - μ[Ei j | 𝓕 j]) ω from h, d2]
        simp [hEi]
      -- its second moment
      have c8 : ∀ᵐ ω ∂μ, (μ[fun ω => Z j ω ^ 2 | 𝓕 j]) ω ≤ 4 * b j := by
        have hX2 : Integrable (fun ω => X j ω ^ 2) μ := by
          refine Integrable.of_bound ((hXm j).pow_const 2).aestronglyMeasurable ((2 * β) ^ 2)
            (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hXb j ω) 2
        have hEiae : AEStronglyMeasurable (Ei j) μ :=
          (stronglyMeasurable_condExp.mono (𝓕.le j)).aestronglyMeasurable
        have hEX : Integrable (fun ω => Ei j ω * X j ω) μ := by
          refine (hXi j).bdd_mul (c := 2 * β) hEiae ?_
          filter_upwards [hEib j] with ω h
          rwa [Real.norm_eq_abs]
        have hE2 : Integrable (fun ω => Ei j ω ^ 2) μ := by
          refine Integrable.of_bound (hEiae.pow 2) ((2 * β) ^ 2) ?_
          filter_upwards [hEib j] with ω h
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have e2 : (fun ω => Z j ω ^ 2) =
            (fun ω => X j ω ^ 2) - (fun ω => (2 : ℝ) * (Ei j ω * X j ω)) +
              fun ω => Ei j ω ^ 2 := by
          funext ω; simp only [hZ, Pi.sub_apply, Pi.add_apply]; ring
        have d1 := condExp_add (m := 𝓕 j) (hX2.sub (hEX.const_mul 2)) hE2
        have d2 := condExp_sub (m := 𝓕 j) hX2 (hEX.const_mul 2)
        have d3 := condExp_smul (μ := μ) (2 : ℝ) (fun ω => Ei j ω * X j ω) (𝓕 j)
        have d4 : μ[fun ω => Ei j ω * X j ω | 𝓕 j] =ᵐ[μ] fun ω => Ei j ω * Ei j ω :=
          condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hEX (hXi j)
        have d5 : μ[fun ω => Ei j ω ^ 2 | 𝓕 j] = fun ω => Ei j ω ^ 2 :=
          condExp_of_stronglyMeasurable (𝓕.le j) (stronglyMeasurable_condExp.pow 2) hE2
        have d6 : ∀ ω, X j ω ^ 2 ≤ 4 * (G j).indicator (fun ω => ρ j ω ^ 2) ω := by
          intro ω
          by_cases h : ω ∈ G j
          · simp only [hX, Set.indicator_of_mem h]
            have h3 := (hlog _ ((hρβ j ω h).trans hβ)).1
            have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
            rw [mul_pow, sq_abs, sq_abs] at h4
            linarith
          · simp [hX, Set.indicator_of_notMem h]
        have d7 := condExp_mono (m := 𝓕 j) hX2 ((hρ2 j).const_mul 4) (ae_of_all _ d6)
        have d8 := condExp_smul (μ := μ) (4 : ℝ) ((G j).indicator fun ω => ρ j ω ^ 2) (𝓕 j)
        have d9 : ∀ᵐ ω ∂μ, (μ[(G j).indicator (fun ω => ρ j ω ^ 2) | 𝓕 j]) ω ≤ b j := by
          have e3 : (G j).indicator ((G j).indicator fun ω => ρ j ω ^ 2) =
              (G j).indicator fun ω => ρ j ω ^ 2 := by
            rw [Set.indicator_indicator, Set.inter_self]
          have h3 := condExp_indicator (μ := μ) (m := 𝓕 j) (hρ2 j) (hG j)
          rw [e3] at h3
          filter_upwards [h3, h2 j hj] with ω h4 h5
          by_cases h : ω ∈ G j
          · exact h5 h
          · rw [h4, Set.indicator_of_notMem h]; exact hb j
        filter_upwards [d1, d2, d3, d4, d7, d8, d9] with ω f1 f2 f3 f4 f7 f8 f9
        have e4 : (fun ω => (2 : ℝ) * (Ei j ω * X j ω)) =
            (2 : ℝ) • fun ω => Ei j ω * X j ω := rfl
        have e5 : (fun ω => 4 * (G j).indicator (fun ω => ρ j ω ^ 2) ω) =
            (4 : ℝ) • (G j).indicator fun ω => ρ j ω ^ 2 := rfl
        rw [e2, f1, Pi.add_apply, f2, Pi.sub_apply, d5, e4, f3, Pi.smul_apply, f4]
        rw [e5, f8] at f7
        simp only [Pi.smul_apply, smul_eq_mul] at f7 ⊢
        nlinarith [sq_nonneg (Ei j ω)]
      filter_upwards [c1, c2, c3, c4, c5, c7, c8] with ω f1 f2 f3 f4 f5 f7 f8
      have e2 : (fun ω => t * Z j ω) = t • Z j := rfl
      have e3 : (fun ω => t ^ 2 * Z j ω ^ 2) = (t ^ 2) • fun ω => Z j ω ^ 2 := rfl
      have e4 : (fun ω => 1 + t * Z j ω + t ^ 2 * Z j ω ^ 2) =
          (fun ω => 1 + t * Z j ω) + fun ω => t ^ 2 * Z j ω ^ 2 := rfl
      have e5 : (fun ω => 1 + t * Z j ω) = (fun _ => (1 : ℝ)) + fun ω => t * Z j ω := rfl
      rw [e4, f2, Pi.add_apply, e5, f3, Pi.add_apply, c6, e2, f4, e3, f5] at f1
      simp only [Pi.smul_apply, smul_eq_mul, f7, mul_zero, add_zero] at f1
      have h1t : 0 < 1 - 2 * |t| * (2 * β) := by nlinarith
      have h3 : t ^ 2 * (8 * b j) / 2 ≤ t ^ 2 * (8 * b j) / (2 * (1 - 2 * |t| * (2 * β))) := by
        refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by linarith [hb j]))
          (by positivity) ?_
        have : 0 ≤ 2 * |t| * (2 * β) := by positivity
        linarith
      refine f1.trans (le_trans ?_ (Real.exp_le_exp.2 h3))
      have h4 := Real.add_one_le_exp (t ^ 2 * (8 * b j) / 2)
      have h5 := mul_le_mul_of_nonneg_left f8 (sq_nonneg t)
      linarith) x hx
  have hnull : μ {ω | ¬ ∀ i < K, |Ei i ω| ≤ a i + 2 * b i} = 0 := by
    have : ∀ᵐ ω ∂μ, ∀ i, i < K → |Ei i ω| ≤ a i + 2 * b i := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i < K
      · filter_upwards [hEb i hi] with ω h _ using h
      · exact ae_of_all _ fun ω h => absurd h hi
    exact ae_iff.1 this
  have hsub : {ω | ∃ J ≤ K, (∀ i < J, ω ∈ G i) ∧ x + ∑ i ∈ Finset.range K, (a i + 2 * b i) <
        |∑ i ∈ Finset.range J, Real.log (1 + ρ i ω)|} ⊆
      {ω | ∃ j ≤ K, x ≤ |Y j ω|} ∪ {ω | ¬ ∀ i < K, |Ei i ω| ≤ a i + 2 * b i} := by
    rintro ω ⟨J, hJ, hG', hlt⟩
    by_cases h : ∀ i < K, |Ei i ω| ≤ a i + 2 * b i
    swap
    · exact Or.inr h
    refine Or.inl ⟨J, hJ, ?_⟩
    have e1 : ∑ i ∈ Finset.range J, Real.log (1 + ρ i ω) =
        Y J ω + ∑ i ∈ Finset.range J, Ei i ω := by
      simp only [hY, hZ, Finset.sum_sub_distrib, sub_add_cancel]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hX, Set.indicator_of_mem (hG' i (Finset.mem_range.1 hi))]
    have e2 : |∑ i ∈ Finset.range J, Ei i ω| ≤ ∑ i ∈ Finset.range K, (a i + 2 * b i) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi =>
        h i (lt_of_lt_of_le (Finset.mem_range.1 hi) hJ)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ)
        fun i _ _ => by linarith [ha i, hb i]
    rw [e1] at hlt
    have := abs_add_le (Y J ω) (∑ i ∈ Finset.range J, Ei i ω)
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hnull, add_zero]
  have htop : μ {ω | ∃ j ≤ K, x ≤ |Y j ω|} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  refine hfre.trans (le_of_eq ?_)
  congr 3
  ring

/-- The Ward identity at a state with a gapped root: the Gram form of a real matrix is the squared
norm of the output. -/
theorem listGram_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) {d : ℕ}
    (S : Matrix (Site l) (Fin d) ℝ) (f : Fin d → ℝ) :
    f ⬝ᵥ (srcGram (stateData' H0 E γ p) S *ᵥ f) = Rq (stateData' H0 E γ p) (colVec S f) := by
  obtain ⟨H, hHdef⟩ : ∃ H, H = respHam' H0 p.1 := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = remVar γ p.2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; exact mul_pos hγ (Real.exp_pos _)
  have hHh : H.IsHermitian := by
    rw [hHdef]
    exact hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (p.1 x)))
  obtain ⟨ν, hν⟩ : ∃ ν, ν = rootField' H0 E γ p := ⟨_, rfl⟩
  have hroot : IsPositiveRoot H E β ν := by
    have hc : ∃ ν q, IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q ν := hp
    have h1 : ν = hc.choose := by
      rw [hν]
      unfold rootField'
      rw [dite_eq_left hp]
    rw [hHdef, hβdef, h1]
    exact hc.choose_spec.choose_spec.1
  have hG : (stateData' H0 E γ p).G = (fieldPencil H E β ν)⁻¹ := by
    rw [hHdef, hβdef, hν]; rfl
  have hy : ∀ a, (stateData' H0 E γ p).y a = (ν a).im := fun a => by rw [hν]; rfl
  have hb : (stateData' H0 E γ p).β = β := by rw [hβdef]; rfl
  set G := (stateData' H0 E γ p).G with hGdef
  set w : Site l → ℂ := colVec S f with hw
  set u : Site l → ℂ := G *ᵥ w with hu
  have hMu : fieldPencil H E β ν *ᵥ u = w := by
    rw [hu, hG, mulVec_mulVec, mul_nonsing_inv _ hroot.1, one_mulVec]
  have hAh : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    refine hHh.sub ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have hkey : (∑ a, (w a).re * (u a).im) = β * ∑ a, (ν a).im * ‖u a‖ ^ 2 := by
    have h1 : star u ⬝ᵥ (fieldPencil H E β ν *ᵥ u) = star u ⬝ᵥ w := by rw [hMu]
    have h2 : fieldPencil H E β ν *ᵥ u =
        (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ u -
          fun a => (β : ℂ) * (ν a * u a) := by
      rw [fieldPencil, sub_mulVec, smul_mulVec]
      funext a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    rw [h2, dotProduct_sub] at h1
    have h3 := congrArg Complex.im h1
    rw [Complex.sub_im, show (star u ⬝ᵥ ((H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ
      u)).im = 0 from hAh.im_star_dotProduct_mulVec_self u] at h3
    have h4 : (star u ⬝ᵥ fun a => (β : ℂ) * (ν a * u a)).im = β * ∑ a, (ν a).im * ‖u a‖ ^ 2 := by
      rw [dotProduct, Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.star_apply, Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h5 : (star u ⬝ᵥ w).im = -∑ a, (w a).re * (u a).im := by
      rw [dotProduct, Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h6 : (w a).im = 0 := by rw [hw]; exact Complex.ofReal_im _
      rw [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, h6]
      ring
    rw [h4, h5] at h3
    linarith
  have hR : Rq (stateData' H0 E γ p) w = β * ∑ a, (ν a).im * ‖u a‖ ^ 2 := by
    rw [Rq, ← mulVec_mulVec, ← hGdef, ← hu, l2sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : 0 ≤ β * (ν a).im := mul_nonneg hβ0.le (hroot.2.2 a).le
    rw [Rmat, mulVec_diagonal, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      hb, hy, Real.sq_sqrt h1]
    ring
  have hL : f ⬝ᵥ (srcGram (stateData' H0 E γ p) S *ᵥ f) = ∑ a, (w a).re * (u a).im := by
    have h1 : srcGram (stateData' H0 E γ p) S *ᵥ f = Sᵀ *ᵥ (G.map Complex.im *ᵥ (S *ᵥ f)) := by
      rw [srcGram, ← hGdef, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [h1, dotProduct_mulVec, vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : (w a).re = (S *ᵥ f) a := by rw [hw]; exact Complex.ofReal_re _
    have h3 : (u a).im = (G.map Complex.im *ᵥ (S *ᵥ f)) a := by
      rw [hu, mulVec, dotProduct, mulVec, dotProduct, Complex.im_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h4 : (w z).re = (S *ᵥ f) z := by rw [hw]; exact Complex.ofReal_re _
      have h5 : (w z).im = 0 := by rw [hw]; exact Complex.ofReal_im _
      rw [Complex.mul_im, h4, h5, map_apply]
      ring
    rw [h2, h3]
  rw [hL, hR, hkey]

/-- The two quadratic forms scale with the input. -/
private theorem listGram_scale (d : RespData l) (t : ℝ) (ξ : Site l → ℂ) :
    Rq d ((t : ℂ) • ξ) = t ^ 2 * Rq d ξ ∧ Fq d ((t : ℂ) • ξ) = t ^ 4 * Fq d ξ := by
  have h : ∀ a, ‖((Rmat d * d.G) *ᵥ ((t : ℂ) • ξ)) a‖ = |t| * ‖((Rmat d * d.G) *ᵥ ξ) a‖ := by
    intro a
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
  have h4 : |t| ^ 4 = t ^ 4 := by
    rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, h2]; ring
  constructor
  · rw [Rq, Rq, l2sq, l2sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h, mul_pow, h2]
  · rw [Fq, Fq, fourthC, fourthC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h, mul_pow, h4, mul_div_assoc]

omit [NeZero l] in
/-- `colVec` scales with the coefficients. -/
private theorem listGram_colVec_smul {d : ℕ} (S : Matrix (Site l) (Fin d) ℝ) (t : ℝ)
    (f : Fin d → ℝ) : colVec S (t • f) = (t : ℂ) • colVec S f := by
  funext a
  simp [colVec, mulVec_smul]

/-- A leg with smaller empirical errors and grid parameter is a leg for a larger smallness. -/
theorem listGram_adm_mono {L : Leg l n Ωs} {c : LegLow} {ε ε' N0 N0' AF D : ℝ}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF D := by
  have hu : 0 < L.uSize := by
    rw [Leg.uSize]
    exact one_div_pos.2 h.grid.1
  have hp : 0 ≤ L.p := zero_le_one.trans h.one_le_p
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.grid
  exact { h with
    grid := ⟨g1, g2, g3, hN.trans g4, g5⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu.le)
    log_small := h.log_small.trans (mul_le_mul_of_nonneg_right hε hp)
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- One step of a run inside its guard moves `R` by a factor `1 + O(1/u)` on a fine grid. -/
private theorem listGram_incr (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) : ∃ AF1 N1 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (r : Run l n Ωs) (Ng N0 AF D : ℝ), GridSizes l r.γ r.g Ng r.x N0 AF D → AF1 ≤ AF →
      N1 ≤ N0 → r.gp.q = q → |r.E| ≤ 4 → (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) →
      gridTime r.g n ≤ pVol l → ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), r.k₀ + j < n →
      (r.st ω j).1 = true → (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) → ∀ ξ : Site l → ℂ,
      |Rq (r.dat ω (j + 1)) ξ - Rq (r.dat ω j) ξ| ≤ r.γ * Rq (r.dat ω j) ξ := by
  obtain ⟨c, hc, a₀, a, C, hcap⟩ := Anderson2D.Unif.dynamics_caps q hq aH
  refine ⟨|a₀| + |a| + 10, max 2 (max (1 / c) (|C| + 1)), ?_⟩
  intro l _ n Ωs _ r Ng N0 AF D hG hAF hN hrq hE hB hT ω j hk halive hguard ξ
  obtain ⟨hγ0, hγ1, hγV, hN0, hVN, hmesh, hx1, -, hxN⟩ := hG
  have hN2 : (2 : ℝ) ≤ Ng := (le_max_left _ _).trans (hN.trans hN0)
  have hNc : 1 / c ≤ Ng := (le_max_left _ _).trans ((le_max_right _ _).trans (hN.trans hN0))
  have hNC : |C| + 1 ≤ Ng := (le_max_right _ _).trans ((le_max_right _ _).trans (hN.trans hN0))
  have hN1 : 1 ≤ Ng := by linarith
  have hNp : 0 < Ng := by linarith
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by
    rw [hV]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hV0 : 0 < V := by linarith
  rw [← hV] at hγV hVN
  have hAF0 : 0 ≤ AF := le_trans (by positivity) hAF
  set k := r.k₀ + j with hkdef
  set Δ := r.t (j + 1) - r.t j with hΔ
  have hstep := i9_step r.g hk
  have htj : r.t j = gridTime r.g k := rfl
  have htj1 : r.t (j + 1) = gridTime r.g (k + 1) := rfl
  have hΔ0 : 0 ≤ Δ := by rw [hΔ, htj, htj1]; linarith [hstep.1]
  have hΔm : Δ ≤ Ng ^ (-(2 * AF + 36)) := by
    rw [hΔ, htj, htj1]; exact hstep.2.trans hmesh
  set v := r.g.stepVarN r.γ k with hv
  have hve : v = remVar r.γ (r.t j) - remVar r.γ (r.t j + Δ) := by
    have e1 : gridTime r.g (k + 1) = r.g.time (⟨k, hk⟩ : Fin n).succ := by
      unfold gridTime
      congr 1
      ext
      simp only [Fin.val_succ]
      omega
    have e0 : gridTime r.g k = r.g.time (⟨k, hk⟩ : Fin n).castSucc := by
      unfold gridTime
      congr 1
      ext
      simp only [Fin.val_castSucc]
      omega
    have h : r.t j + Δ = r.t (j + 1) := by rw [hΔ]; ring
    rw [h, htj, htj1, e0, e1, hv]
    simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hv0 : 0 ≤ v := by
    rw [hve]
    unfold remVar
    refine sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hγ0.le)
  have hvΔ : v ≤ Δ := by
    have h1 : remVar r.γ (r.t j + Δ) = remVar r.γ (r.t j) * Real.exp (-Δ) := by
      unfold remVar
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have h2 : remVar r.γ (r.t j) ≤ 1 := by
      unfold remVar
      exact (mul_le_of_le_one_right hγ0.le (Real.exp_le_one_iff.2 (by linarith))).trans hγ1
    have h3 : 0 ≤ remVar r.γ (r.t j) := mul_nonneg hγ0.le (Real.exp_pos _).le
    have h4 : 1 - Real.exp (-Δ) ≤ Δ := by linarith [Real.add_one_le_exp (-Δ)]
    have h5 : 0 ≤ 1 - Real.exp (-Δ) := by
      linarith [Real.exp_le_one_iff.2 (show -Δ ≤ 0 by linarith)]
    rw [hve, h1]
    calc remVar r.γ (r.t j) - remVar r.γ (r.t j) * Real.exp (-Δ)
        = remVar r.γ (r.t j) * (1 - Real.exp (-Δ)) := by ring
      _ ≤ 1 * Δ := mul_le_mul h2 h4 h5 zero_le_one
      _ = Δ := one_mul _
  set Z := (r.st ω j).2 with hZ
  set Z' := (r.st ω (j + 1)).2 with hZ'
  have hmove : ‖Z' - Z‖ ≤ Real.sqrt v * r.x := by
    have hx0 : 0 ≤ r.x := by linarith
    by_cases hfr : ∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x
    · have h1 : Z' = Z + Real.sqrt v • drawAt ω (r.k₀ + j) := by
        have h2 : r.st ω (j + 1) = (true, Z + Real.sqrt v • drawAt ω (r.k₀ + j)) := by
          change frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1) = _
          rw [frozenSeq]
          exact ite_eq_left ⟨halive, hguard, hfr⟩
        rw [hZ', h2]
      rw [h1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => by
        rw [Real.norm_eq_abs]; exact hfr y) (Real.sqrt_nonneg _)
    · have h1 : Z' = Z := by
        have h2 : r.st ω (j + 1) = (false, Z) := by
          change frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1) = _
          rw [frozenSeq]
          exact ite_eq_right fun h => hfr h.2.2
        rw [hZ', h2]
      rw [h1, sub_self, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) hx0
  -- the caps
  have hpt : CappedPt (r.H0 ω) r.E r.γ q V Z (r.t j) := by
    rw [← hrq, hV]
    exact ⟨hguard.1, hguard.2.1.1, hguard.2.2⟩
  have hsV : r.t j ≤ 1 + Real.log V := by
    rw [hV]; exact ((i9_time_le_end r.g k).trans hT)
  have hJ := (hcap l (r.H0 ω) r.E r.γ V (r.t j) Z ξ (hV ▸ hB ω) hE hγ0 hγ1 hV1 hγV hV.ge hs0
    hsV hpt).1
  -- the sizes of the step
  set M := Ng ^ (-(AF + 17)) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hNp _
  have hΔM : Δ ≤ M := hΔm.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hρM : Real.sqrt v * r.x ≤ M := by
    have h1 : Real.sqrt v ≤ Ng ^ (-(AF + 18)) := by
      refine (Real.sqrt_le_left (Real.rpow_nonneg hNp.le _)).2 (hvΔ.trans (hΔm.trans_eq ?_))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
      congr 1; push_cast; ring
    have h2 : r.x ≤ Ng := by
      have h3 : r.x ≤ r.x ^ 2 := by nlinarith
      exact h3.trans hxN
    calc Real.sqrt v * r.x ≤ Ng ^ (-(AF + 18)) * Ng :=
          mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hNp.le _)
      _ = M := by
          rw [hM, ← Real.rpow_add_one hNp.ne']; congr 1; ring
  have hMr : M ≤ c * V ^ (-a₀) := by
    have h1 : Ng ^ (-|a₀|) ≤ V ^ (-a₀) := by
      have h2 : Ng ^ (-|a₀|) ≤ V ^ (-|a₀|) := by
        rw [Real.rpow_neg hNp.le, Real.rpow_neg hV0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hV0 _)
          (Real.rpow_le_rpow hV0.le hVN (abs_nonneg _))
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_abs_self _)))
    have h3 : Ng ^ (-1 : ℝ) ≤ c := by
      rw [Real.rpow_neg_one, inv_le_comm₀ hNp hc, ← one_div]
      exact hNc
    have h4 : M ≤ Ng ^ (-1 : ℝ) * Ng ^ (-|a₀|) := by
      rw [hM, ← Real.rpow_add hNp]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by
        have := abs_nonneg a
        linarith)
    exact h4.trans (mul_le_mul h3 h1 (Real.rpow_nonneg hNp.le _) hc.le)
  set R := Rq (stateData' (r.H0 ω) r.E r.γ (Z, r.t j)) ξ with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmv : ∀ K : ℝ, JointCap (fun p => Rq (stateData' (r.H0 ω) r.E r.γ p) ξ) Z (r.t j)
      (c * V ^ (-a₀)) K → 0 ≤ K ∧
      |Rq (stateData' (r.H0 ω) r.E r.γ (Z', r.t j + Δ)) ξ - R| ≤ K * M := by
    intro K hJ
    have hrad : 0 ≤ c * V ^ (-a₀) := mul_nonneg hc.le (Real.rpow_nonneg hV0.le _)
    have hself := hJ Z (r.t j) (by rw [sub_self, norm_zero]; exact hrad)
      (by rw [sub_self, abs_zero]; exact hrad)
    have hK : 0 ≤ K := (norm_nonneg _).trans (hself.2 1 (by simp))
    refine ⟨hK, ?_⟩
    have hmem : ∀ x ∈ Metric.closedBall (Z, r.t j) (c * V ^ (-a₀)),
        ‖x.1 - Z‖ ≤ c * V ^ (-a₀) ∧ |x.2 - r.t j| ≤ c * V ^ (-a₀) := fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hx
      exact ⟨le_of_max_le_left hx, by simpa [Real.norm_eq_abs] using le_of_max_le_right hx⟩
    have hdiff : |r.t j + Δ - r.t j| = Δ := by rw [add_sub_cancel_left, abs_of_nonneg hΔ0]
    have hdist : ‖(Z', r.t j + Δ) - (Z, r.t j)‖ ≤ M := by
      rw [Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs, hdiff]
      exact max_le (hmove.trans hρM) hΔM
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun p => Rq (stateData' (r.H0 ω) r.E r.γ p) ξ)
      (s := Metric.closedBall (Z, r.t j) (c * V ^ (-a₀))) (C := K) (x := (Z, r.t j))
      (y := (Z', r.t j + Δ))
      (fun x hx => ((hJ x.1 x.2 (hmem x hx).1 (hmem x hx).2).1).differentiableAt (by simp))
      (fun x hx => by
        rw [← norm_iteratedFDeriv_one]
        exact (hJ x.1 x.2 (hmem x hx).1 (hmem x hx).2).2 1 (by simp))
      (convex_closedBall _ _) (Metric.mem_closedBall_self hrad)
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist.trans hMr)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist hK)
  obtain ⟨hK0, hinc⟩ := hmv _ hJ
  have hsize : C * V ^ a * R * M ≤ r.γ * R := by
    have h1 : C * V ^ a * M ≤ r.γ := by
      have h2 : C * V ^ a ≤ Ng * Ng ^ |a| := by
        refine mul_le_mul ((le_abs_self C).trans (by linarith)) ?_
          (Real.rpow_nonneg hV0.le _) hNp.le
        exact (Real.rpow_le_rpow_of_exponent_le hV1 (le_abs_self a)).trans
          (Real.rpow_le_rpow hV0.le hVN (abs_nonneg _))
      have h3 : Ng * Ng ^ |a| * M ≤ Ng ^ (-1 : ℝ) := by
        have e1 : Ng * Ng ^ |a| = Ng ^ (1 + |a|) := by
          rw [Real.rpow_add hNp, Real.rpow_one]
        rw [e1, hM, ← Real.rpow_add hNp]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by
          have := abs_nonneg a₀
          linarith)
      have h4 : Ng ^ (-1 : ℝ) ≤ r.γ := by
        rw [Real.rpow_neg_one]
        refine (inv_anti₀ hV0 hVN).trans ?_
        rw [inv_le_comm₀ hV0 hγ0, ← one_div]
        exact hγV
      exact (mul_le_mul_of_nonneg_right h2 hM0.le).trans (h3.trans h4)
    calc C * V ^ a * R * M = (C * V ^ a * M) * R := by ring
      _ ≤ r.γ * R := mul_le_mul_of_nonneg_right h1 hR0
  have htime : r.t (j + 1) = r.t j + Δ := by rw [hΔ]; ring
  have e1 : r.dat ω (j + 1) = stateData' (r.H0 ω) r.E r.γ (Z', r.t j + Δ) := by
    rw [Run.dat, ← hZ', htime]
  have e0 : r.dat ω j = stateData' (r.H0 ω) r.E r.γ (Z, r.t j) := rfl
  rw [e1, e0]
  exact hinc.trans hsize

/-- The event of the step `j` of a leg for the input `v`: alive, inside the guard, `R > 0` and the
ceiling `F ≤ H R²`. -/
def listGram_set (L : Leg l n Ωs) (v : GridSpace (Site l) n Ωs → Site l → ℝ) (Hb : ℝ)
    (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | (L.st ω j).1 = true ∧ (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) ∧
    0 < Rq (L.dat ω j) (realVec (v ω)) ∧
    Fq (L.dat ω j) (realVec (v ω)) / Rq (L.dat ω j) (realVec (v ω)) ^ 2 ≤ Hb}

/-- The relative increment of `R` at the step `j`. -/
def listGram_rho (L : Leg l n Ωs) (v : GridSpace (Site l) n Ωs → Site l → ℝ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : ℝ :=
  Rq (L.dat ω (j + 1)) (realVec (v ω)) / Rq (L.dat ω j) (realVec (v ω)) - 1

/-- The drift and the second moment of the relative increment on the event of a step. -/
def listGram_Step (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (L : Leg l n Ωs) (Cr Hb CH : ℝ) : Prop :=
  ∀ (v : GridSpace (Site l) n Ωs → Site l → ℝ) (j : ℕ), Measurable[gridPast L.k₀] v →
    (∀ ω, ∑ x, v ω x ^ 2 ≤ 1) → ∀ᵐ ω ∂gridMeasure P, ω ∈ listGram_set L v Hb j →
      |((gridMeasure P)[(listGram_set L v Hb j).indicator (listGram_rho L v j) |
          gridPast (L.k₀ + j)]) ω| ≤ Cr * √L.γ * (L.t (j + 1) - L.t j) ∧
      ((gridMeasure P)[(listGram_set L v Hb j).indicator (fun ω => listGram_rho L v j ω ^ 2) |
          gridPast (L.k₀ + j)]) ω ≤ CH * L.γ * (L.t (j + 1) - L.t j)

/-- The imaginary part of the Green form of a real input is the Gram form. -/
private theorem listGram_im (d : RespData l) {r : ℕ} (S : Matrix (Site l) (Fin r) ℝ)
    (f : Fin r → ℝ) :
    (star (colVec S f) ⬝ᵥ (d.G *ᵥ colVec S f)).im = f ⬝ᵥ (srcGram d S *ᵥ f) := by
  have h1 : srcGram d S *ᵥ f = Sᵀ *ᵥ (d.G.map Complex.im *ᵥ (S *ᵥ f)) := by
    rw [srcGram, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [h1, dotProduct_mulVec f, vecMul_transpose, dotProduct, dotProduct, Complex.im_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 : ((d.G *ᵥ colVec S f) a).im = (d.G.map Complex.im *ᵥ (S *ᵥ f)) a := by
    rw [mulVec, dotProduct, mulVec, dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [colVec, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, map_apply]
    ring
  rw [Pi.star_apply, colVec, Complex.star_def, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, h3]
  ring

/-- (34.2) [eq:restr] at order zero with a regularizer below `R` gives the ceiling `F ≤ 4C⁴R²`. -/
theorem listGram_ceiling (d : RespData l) {r : ℕ} (S : Matrix (Site l) (Fin r) ℝ)
    {κ C₀ : ℝ} (hC : 0 ≤ C₀) (hm : ∀ a, 0 < d.mass a)
    (hR : RestrAt d κ 0 (fun _ => C₀) S) (f : Fin r → ℝ)
    (hW : f ⬝ᵥ (srcGram d S *ᵥ f) = Rq d (colVec S f))
    (hκ : κ * ∑ j, f j ^ 2 ≤ Rq d (colVec S f)) :
    Fq d (colVec S f) ≤ 4 * C₀ ^ 4 * Rq d (colVec S f) ^ 2 := by
  have hD : toC S *ᵥ (fun j => (f j : ℂ)) = colVec S f := by
    funext a
    simp [toC, colVec, mulVec, dotProduct]
  have h := ((hR 0) false fun j => (f j : ℂ)).1 0 le_rfl
  have hz : srcOut d (Anderson2D.Return.chord 1 0) 0 false (toC S *ᵥ fun j => (f j : ℂ)) =
      (Rmat d * d.G) *ᵥ colVec S f := by
    rw [hD]; rfl
  have hB : mapForm d κ (toC S) (fun j => (f j : ℂ)) =
      Rq d (colVec S f) + κ * ∑ j, f j ^ 2 := by
    rw [mapForm, hD, listGram_im, hW]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hz, hB] at h
  set z := (Rmat d * d.G) *ᵥ colVec S f with hzdef
  have hR0 : 0 ≤ Rq d (colVec S f) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF : wNorm 4 d.mass z ^ 4 = Fq d (colVec S f) := by
    have h0 : 0 ≤ ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) * ‖z a‖ ^ (4 : ℝ) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hm a).le _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    rw [wNorm, ← Real.rpow_natCast, ← Real.rpow_mul h0, show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by
      norm_num, Real.rpow_one, Fq, fourthC, ← hzdef]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_inv_mul]
  have hw0 : 0 ≤ wNorm 4 d.mass z :=
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hm a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  have h1 : wNorm 4 d.mass z ≤ C₀ * √(2 * Rq d (colVec S f)) := by
    refine le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg (l2sq z))) (h.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC
  have h2 := pow_le_pow_left₀ hw0 h1 4
  rw [hF, mul_pow, show √(2 * Rq d (colVec S f)) ^ 4 = (2 * Rq d (colVec S f)) ^ 2 by
    rw [show √(2 * Rq d (colVec S f)) ^ 4 = (√(2 * Rq d (colVec S f)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by linarith)]] at h2
  linarith

/-- **One list on one leg**: except on a set of small probability, the ceilings of the path estimate
and of (34.2) [eq:restr], the martingale bound for the vectors of a net and the induction over the
nodes give the lower bound of `R` at the end of the leg relative to its start. -/
private theorem listGram_list (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (L : Leg l n Ωs) {d : ℕ} (X : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ)
    (hXm : Measurable[gridPast L.k₀] X) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hRH : Anderson2D.Unif.RunHyps L.toRun gp aH Ng N0 AF D) (hnT : L.k₀ + L.nT ≤ n)
    (hA : MeasurableSet[gridPast L.k₀] L.A) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτ : L.AliveBefore τ) {u : ℝ} (hγ : L.γ = 1 / u) (hu : 2 ≤ u)
    {E H4 Hs C₀ c4 g0 x Cr CH4 CHs t1 Λ rpe : ℝ} (κ : ℕ → ℝ) (hC0 : 0 ≤ C₀)
    (hH4 : 2 * c4 ^ 2 ≤ H4) (hHs : 4 * C₀ ^ 4 ≤ Hs) (hCr : 0 ≤ Cr) (hCH4 : 0 ≤ CH4)
    (hCHs : 0 ≤ CHs) (hrel4 : listGram_Step P L Cr H4 CH4) (hrels : listGram_Step P L Cr Hs CHs)
    (hpe : ∀ (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ) (b : ℝ)
      (B : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast L.k₀] S → 0 < b →
      (∀ ω ∈ B, KeptBound (L.dat ω 0) (S ω) b (H4 / 2)) →
      JointFailureBound (gridMeasure P) (gridPast L.k₀)
        (B ∩ {ω | ∃ j < τ ω, let a := L.t j - L.t 0
          ¬ (KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a))) H4 ∧
            (1 ≤ a → KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a)))
              (2 * H4 / 5)))}) rpe)
    (hincr : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), L.k₀ + j < n → (L.st ω j).1 = true →
      (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) → ∀ ξ : Site l → ℂ,
      |Rq (L.dat ω (j + 1)) ξ - Rq (L.dat ω j) ξ| ≤ L.γ * Rq (L.dat ω j) ξ)
    (hdt : ∀ j < L.nT, 0 ≤ L.t (j + 1) - L.t j ∧ L.t (j + 1) - L.t j ≤ 1)
    (hlen : L.t L.nT - L.t 0 ≤ t1) (ht1 : 0 < t1) (hE0 : 0 ≤ E) (hE : CH4 * (E + 1) ≤ t1)
    (hx0 : 0 < x) (hx : 4 * x ≤ t1) (hΛ : x + (Cr * t1 / √u + 2 * (1 + CHs) * t1 / u) ≤ Λ)
    (hlate : ∀ i < L.nT, E < L.el i → κ i ≤ Real.exp (-(Λ + 3 + g0))) {len : ℝ}
    (hlen0 : 0 < len) :
    ∃ B : Set (GridSpace (Site l) n Ωs), gridMeasure P B ≤ ENNReal.ofReal rpe +
        ENNReal.ofReal (4 * (60 * Real.exp Λ) ^ d *
          Real.exp (-x ^ 2 * u / (2 * (8 * CHs + 9) * t1))) ∧
      ∀ ω ∈ L.A, ω ∉ B → τ ω = L.nT →
        (∀ i < L.nT, RestrAt (L.dat ω i) (κ i) 0 (fun _ => C₀) (X ω)) →
        (∀ θ : Fin d → ℝ, Real.exp (-g0) * ∑ j, θ j ^ 2 ≤ Rq (L.dat ω 0) (colVec (X ω) θ) ∧
          √(Fq (L.dat ω 0) (colVec (X ω) θ)) ≤ c4 * Rq (L.dat ω 0) (colVec (X ω) θ)) →
        (∀ θ : Fin d → ℝ, l2sq (colVec (X ω) θ) ≤ len * ∑ j, θ j ^ 2) →
        ∀ θ : Fin d → ℝ, Real.exp (-(Λ + 3)) * Rq (L.dat ω 0) (colVec (X ω) θ) ≤
          Rq (L.dat ω L.nT) (colVec (X ω) θ) := by
  classical
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) :=
    Anderson2D.Assign.run_grid_prob P
  have hγ0 : 0 < L.γ := by rw [hγ]; exact one_div_pos.2 (by linarith)
  have hγ2 : L.γ ≤ 1 / 2 := by
    rw [hγ]; exact one_div_le_one_div_of_le two_pos hu
  have hu0 : 0 < u := by linarith
  have hHs0 : 0 ≤ Hs := le_trans (by positivity) hHs
  have hcl : 0 ≤ Cr * t1 / √u + 2 * (1 + CHs) * t1 / u := by
    have := ht1.le
    positivity
  have hΛ0 : 0 ≤ Λ := by linarith
  have hRS : ∀ ω, RealSym (L.H0 ω) := hRH.2.1.2
  have hrun := fun (ξ : GridSpace (Site l) n Ωs → Site l → ℂ) (j : ℕ) =>
    Anderson2D.Unif.run_adapted gp aH D l n Ωs L.toRun Ng N0 AF ξ j hRH
  have hXm' : ∀ a i, Measurable[gridPast L.k₀] fun ω => X ω a i := fun a i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply a).comp hXm)
  -- the measurable Gram matrix at the start and its whitening
  have hcol : ∀ f : GridSpace (Site l) n Ωs → Fin d → ℝ,
      (∀ i, Measurable[gridPast L.k₀] fun ω => f ω i) →
      Measurable[gridPast L.k₀] fun ω => X ω *ᵥ f ω := by
    intro f hf
    refine @Measurable.of_eval _ _ _ (gridPast L.k₀) _ _ fun a => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun i _ => (hXm' a i).mul (hf i)
  have hreal : ∀ f : GridSpace (Site l) n Ωs → Fin d → ℝ,
      (∀ i, Measurable[gridPast L.k₀] fun ω => f ω i) →
      Measurable[gridPast L.k₀] fun ω => colVec (X ω) (f ω) := by
    intro f hf
    refine @Measurable.of_eval _ _ _ (gridPast L.k₀) _ _ fun a => ?_
    exact Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp (hcol f hf))
  have hRm : ∀ f : Fin d → ℝ, Measurable[gridPast L.k₀] fun ω =>
      Rq (L.dat ω 0) (colVec (X ω) f) := fun f =>
    (hrun (fun ω => colVec (X ω) f) 0 (hreal _ fun _ => measurable_const)).2.2.1
  obtain ⟨Pm, hPm⟩ : ∃ Pm : GridSpace (Site l) n Ωs → Matrix (Fin d) (Fin d) ℝ,
      Pm = fun ω => Matrix.of fun i j =>
        (Rq (L.dat ω 0) (colVec (X ω) (Pi.single i 1 + Pi.single j 1)) -
          Rq (L.dat ω 0) (colVec (X ω) (Pi.single i 1)) -
          Rq (L.dat ω 0) (colVec (X ω) (Pi.single j 1))) / 2 := ⟨_, rfl⟩
  have hPmm : ∀ i j, Measurable[gridPast L.k₀] fun ω => Pm ω i j := by
    intro i j
    rw [hPm]
    exact (((hRm _).sub (hRm _)).sub (hRm _)).div_const 2
  obtain ⟨W, hWm, hW⟩ := @listGram_whiten _ (gridPast L.k₀) d Pm hPmm
  have hWy : ∀ (y : Fin d → ℝ) i, Measurable[gridPast L.k₀] fun ω => (W ω *ᵥ y) i := by
    intro y i
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => (hWm i j).mul_const _
  -- the normalized input of a net vector
  obtain ⟨vec, hvec⟩ : ∃ vec : (Fin d → ℝ) → GridSpace (Site l) n Ωs → Site l → ℝ,
      vec = fun y ω x => (√(∑ z, (X ω *ᵥ (W ω *ᵥ y)) z ^ 2))⁻¹ * (X ω *ᵥ (W ω *ᵥ y)) x :=
    ⟨_, rfl⟩
  have hvm : ∀ y, Measurable[gridPast L.k₀] (vec y) := by
    intro y
    have h1 : ∀ a, Measurable[gridPast L.k₀] fun ω => (X ω *ᵥ (W ω *ᵥ y)) a := fun a =>
      (measurable_pi_apply a).comp (hcol _ (hWy y))
    rw [hvec]
    refine @Measurable.of_eval _ _ _ (gridPast L.k₀) _ _ fun a => ?_
    exact ((Finset.measurable_sum _ fun z _ => (h1 z).pow_const 2).sqrt.inv).mul (h1 a)
  have hv1 : ∀ y ω, ∑ x, vec y ω x ^ 2 ≤ 1 := by
    intro y ω
    simp only [hvec, mul_pow]
    rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact inv_mul_le_one
  -- the ceiling at a node
  set Hc : ℕ → ℝ := fun i => if L.el i ≤ E then H4 else Hs with hHc
  set CHc : ℕ → ℝ := fun i => if L.el i ≤ E then CH4 else CHs with hCHc
  have hCHc0 : ∀ i, 0 ≤ CHc i := fun i => by
    simp only [hCHc]; split_ifs <;> assumption
  have hstep : ∀ (y : Fin d → ℝ) (j : ℕ), ∀ᵐ ω ∂gridMeasure P,
      ω ∈ listGram_set L (vec y) (Hc j) j →
      |((gridMeasure P)[(listGram_set L (vec y) (Hc j) j).indicator (listGram_rho L (vec y) j) |
          gridPast (L.k₀ + j)]) ω| ≤ Cr * √L.γ * (L.t (j + 1) - L.t j) ∧
      ((gridMeasure P)[(listGram_set L (vec y) (Hc j) j).indicator
          (fun ω => listGram_rho L (vec y) j ω ^ 2) | gridPast (L.k₀ + j)]) ω ≤
        CHc j * L.γ * (L.t (j + 1) - L.t j) := by
    intro y j
    simp only [hHc, hCHc]
    split_ifs
    · exact hrel4 (vec y) j (hvm y) (hv1 y)
    · exact hrels (vec y) j (hvm y) (hv1 y)
  -- the events of the steps and their filtration
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) :=
    ⟨fun j => gridPast (L.k₀ + j), fun i j h => gridPast_mono (by omega), fun j => gridPast_le _⟩
  set G : (Fin d → ℝ) → ℕ → Set (GridSpace (Site l) n Ωs) := fun y j =>
    L.A ∩ listGram_set L (vec y) (Hc j) j with hG
  have hξm : ∀ y, Measurable[gridPast L.k₀] fun ω => realVec (vec y ω) := by
    intro y
    refine @Measurable.of_eval _ _ _ (gridPast L.k₀) _ _ fun a => ?_
    exact Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp (hvm y))
  have hRvm : ∀ y j, Measurable[gridPast (L.k₀ + j)] fun ω =>
      Rq (L.dat ω j) (realVec (vec y ω)) := fun y j => (hrun _ j (hξm y)).2.2.1
  have hSm : ∀ y j, MeasurableSet[gridPast (L.k₀ + j)] (listGram_set L (vec y) (Hc j) j) := by
    intro y j
    obtain ⟨-, h2, h3, h4⟩ := hrun (fun ω => realVec (vec y ω)) j (hξm y)
    have e1 : listGram_set L (vec y) (Hc j) j =
        {ω | (L.st ω j).1 = true ∧ (L.st ω j).2 ∈ L.guard ω (L.k₀ + j)} ∩
        ({ω | 0 < Rq (L.dat ω j) (realVec (vec y ω))} ∩
          {ω | Fq (L.dat ω j) (realVec (vec y ω)) /
            Rq (L.dat ω j) (realVec (vec y ω)) ^ 2 ≤ Hc j}) := by
      ext ω
      simp only [listGram_set, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [e1]
    exact h2.inter ((measurableSet_lt measurable_const h3).inter
      (measurableSet_le (h4.div (h3.pow_const 2)) measurable_const))
  have hGm : ∀ y j, MeasurableSet[gridPast (L.k₀ + j)] (G y j) := fun y j =>
    (gridPast_mono (Nat.le_add_right _ _) _ hA).inter (hSm y j)
  set ρ : (Fin d → ℝ) → ℕ → GridSpace (Site l) n Ωs → ℝ := fun y j ω =>
    if j < L.nT then max (-L.γ) (min L.γ (listGram_rho L (vec y) j ω)) else 0 with hρ
  have hρm : ∀ y j, Measurable[gridPast (L.k₀ + (j + 1))] (ρ y j) := by
    intro y j
    have h1 : Measurable[gridPast (L.k₀ + (j + 1))] (listGram_rho L (vec y) j) :=
      (((hRvm y (j + 1))).div
        ((hRvm y j).mono (gridPast_mono (by omega)) le_rfl)).sub_const 1
    simp only [hρ]
    split_ifs
    · exact measurable_const.max (measurable_const.min h1)
    · exact measurable_const
  have hρb : ∀ y j ω, |ρ y j ω| ≤ L.γ := by
    intro y j ω
    simp only [hρ]
    split_ifs
    · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rw [abs_zero]; exact hγ0.le
  -- on the event of a step the truncation does nothing
  have hρle : ∀ y j ω, j < L.nT → ω ∈ listGram_set L (vec y) (Hc j) j →
      |listGram_rho L (vec y) j ω| ≤ L.γ := by
    intro y j ω hj hω
    obtain ⟨h1, h2, h3, -⟩ := hω
    have h4 := hincr ω j (by omega) h1 h2 (realVec (vec y ω))
    rw [listGram_rho, div_sub_one h3.ne', abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact h4
  have hρeq : ∀ y j ω, j < L.nT → ω ∈ G y j → ρ y j ω = listGram_rho L (vec y) j ω := by
    intro y j ω hj hω
    have h5 := hρle y j ω hj hω.2
    rw [abs_le] at h5
    simp only [hρ, ite_eq_left hj]
    rw [min_eq_right h5.2, max_eq_right h5.1]
  have hgm : ∀ y j, Measurable (listGram_rho L (vec y) j) := fun y j =>
    (((hRvm y (j + 1)).mono (gridPast_le _) le_rfl).div
      ((hRvm y j).mono (gridPast_le _) le_rfl)).sub_const 1
  -- the drift and the second moment on the event of a step
  have hce : ∀ (y : Fin d → ℝ) (j : ℕ), j < L.nT → ∀ (g : ℝ → ℝ), Measurable g → g 0 = 0 →
      ∀ M : ℝ, 0 ≤ M → (∀ z : ℝ, |z| ≤ L.γ → |g z| ≤ M) →
      (gridMeasure P)[(G y j).indicator (fun ω => g (ρ y j ω)) | 𝓕 j] =ᵐ[gridMeasure P]
        L.A.indicator ((gridMeasure P)[(listGram_set L (vec y) (Hc j) j).indicator
          (fun ω => g (listGram_rho L (vec y) j ω)) | 𝓕 j]) := by
    intro y j hj g hg hg0 M hM0 hgM
    set f : GridSpace (Site l) n Ωs → ℝ := (listGram_set L (vec y) (Hc j) j).indicator
      (fun ω => g (listGram_rho L (vec y) j ω)) with hf
    have hfm : Measurable f :=
      (hg.comp (hgm y j)).indicator (gridPast_le _ _ (hSm y j))
    have hfb : ∀ ω, ‖f ω‖ ≤ M := by
      intro ω
      rw [Real.norm_eq_abs, hf]
      by_cases h : ω ∈ listGram_set L (vec y) (Hc j) j
      · rw [Set.indicator_of_mem h]; exact hgM _ (hρle y j ω hj h)
      · rw [Set.indicator_of_notMem h, abs_zero]; exact hM0
    have hfi : Integrable f (gridMeasure P) :=
      memLp_one_iff_integrable.1 (MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all _ hfb))
    have e1 : (G y j).indicator (fun ω => g (ρ y j ω)) = L.A.indicator f := by
      rw [hf, Set.indicator_indicator]
      funext ω
      by_cases h : ω ∈ G y j
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈ _ from h),
          hρeq y j ω hj h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ω ∉ _ from h)]
    rw [e1]
    exact condExp_indicator hfi (gridPast_mono (Nat.le_add_right _ _) _ hA)
  set a : ℕ → ℝ := fun j => if j < L.nT then Cr * √L.γ * (L.t (j + 1) - L.t j) else 0 with ha
  set b : ℕ → ℝ := fun j => if j < L.nT then CHc j * L.γ * (L.t (j + 1) - L.t j) else 0 with hb
  have ha0 : ∀ j, 0 ≤ a j := fun j => by
    simp only [ha]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg hCr (Real.sqrt_nonneg _)) (hdt j h).1
    · exact le_rfl
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    simp only [hb]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (hCHc0 j) hγ0.le) (hdt j h).1
    · exact le_rfl
  set bad : (Fin d → ℝ) → Set (GridSpace (Site l) n Ωs) := fun y =>
    {ω | ∃ J ≤ L.nT, (∀ i < J, ω ∈ G y i) ∧ x + ∑ i ∈ Finset.range L.nT, (a i + 2 * b i) <
        |∑ i ∈ Finset.range J, Real.log (1 + ρ y i ω)|} with hbad
  -- the sums of the drift and of the bracket
  have hsumdt : ∑ i ∈ Finset.range L.nT, (L.t (i + 1) - L.t i) = L.t L.nT - L.t 0 :=
    Finset.sum_range_sub (fun i => L.t i) L.nT
  have hmono : ∀ i j, i ≤ j → j ≤ L.nT → L.t i ≤ L.t j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (by linarith [(hdt j (by omega)).1])
  have hearly : ∑ i ∈ (Finset.range L.nT).filter (fun i => L.el i ≤ E),
      (L.t (i + 1) - L.t i) ≤ E + 1 := by
    have key : ∀ N ≤ L.nT, ∑ i ∈ (Finset.range N).filter (fun i => L.el i ≤ E),
        (L.t (i + 1) - L.t i) ≤ E + 1 := by
      intro N
      induction N with
      | zero => intro _; simp; linarith
      | succ N ih =>
        intro hN
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.sum_insert (by simp)]
          have h1 : ∑ i ∈ (Finset.range N).filter (fun i => L.el i ≤ E),
              (L.t (i + 1) - L.t i) ≤ L.t N - L.t 0 := by
            rw [← Finset.sum_range_sub (fun i => L.t i) N]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i hi _ => (hdt i (by have := Finset.mem_range.1 hi; omega)).1
          have h2 : L.t N - L.t 0 ≤ E := h
          linarith [(hdt N (by omega)).2]
        · exact ih (by omega)
    exact key L.nT le_rfl
  have hsumCH : ∑ i ∈ Finset.range L.nT, CHc i * (L.t (i + 1) - L.t i) ≤ (1 + CHs) * t1 := by
    have h1 : ∀ i ∈ Finset.range L.nT, CHc i * (L.t (i + 1) - L.t i) ≤
        CH4 * (if L.el i ≤ E then L.t (i + 1) - L.t i else 0) +
          CHs * (L.t (i + 1) - L.t i) := by
      intro i hi
      have h2 := (hdt i (Finset.mem_range.1 hi)).1
      simp only [hCHc]
      split_ifs
      · linarith [mul_nonneg hCHs h2]
      · linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, hsumdt]
    have h3 := mul_le_mul_of_nonneg_left hearly hCH4
    have h4 := mul_le_mul_of_nonneg_left hlen hCHs
    linarith
  have hsuma : ∑ i ∈ Finset.range L.nT, a i ≤ Cr * t1 / √u := by
    have h1 : ∑ i ∈ Finset.range L.nT, a i = Cr * √L.γ * (L.t L.nT - L.t 0) := by
      rw [← hsumdt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [ha, ite_eq_left (Finset.mem_range.1 hi)]
    have h2 : √L.γ = 1 / √u := by
      rw [hγ, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [h1, h2]
    have h3 := mul_le_mul_of_nonneg_left hlen (show 0 ≤ Cr * (1 / √u) by positivity)
    exact h3.trans_eq (by ring)
  have hsumb : ∑ i ∈ Finset.range L.nT, b i ≤ (1 + CHs) * t1 / u := by
    have h1 : ∑ i ∈ Finset.range L.nT, b i =
        L.γ * ∑ i ∈ Finset.range L.nT, CHc i * (L.t (i + 1) - L.t i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [hb, ite_eq_left (Finset.mem_range.1 hi)]; ring
    rw [h1, hγ]
    have h2 := mul_le_mul_of_nonneg_left hsumCH (show (0 : ℝ) ≤ 1 / u by positivity)
    exact h2.trans_eq (by ring)
  have hsb0 : 0 ≤ ∑ i ∈ Finset.range L.nT, b i := Finset.sum_nonneg fun i _ => hb0 i
  have hdrift : x + ∑ i ∈ Finset.range L.nT, (a i + 2 * b i) ≤ Λ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have e1 : 2 * (1 + CHs) * t1 / u = 2 * ((1 + CHs) * t1 / u) := by ring
    linarith
  -- the probability of one vector
  have hbadm : ∀ y, gridMeasure P (bad y) ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 * u / (2 * (8 * CHs + 9) * t1))) := by
    intro y
    have h := listGram_comp (μ := gridMeasure P) 𝓕 (G y) (hGm y) (ρ y) (hρm y) L.γ hγ0.le hγ2
      (fun j ω _ => hρb y j ω) L.nT a b ha0 hb0 (fun j hj => ?_) (fun j hj => ?_) x hx0.le
    · refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) two_pos.le))
      have hsum8 : (∑ i ∈ Finset.range L.nT, 8 * b i) + 4 * L.γ * x ≤
          (8 * CHs + 9) * t1 / u := by
        rw [← Finset.mul_sum, hγ]
        have h1 : 4 * (1 / u) * x ≤ t1 / u := by
          rw [show 4 * (1 / u) * x = 4 * x / u by ring]
          exact div_le_div_of_nonneg_right hx hu0.le
        have e1 : (8 * CHs + 9) * t1 / u = 8 * ((1 + CHs) * t1 / u) + t1 / u := by ring
        linarith
      have hpos : 0 < (∑ i ∈ Finset.range L.nT, 8 * b i) + 4 * L.γ * x := by
        rw [← Finset.mul_sum]
        have := mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) hγ0) hx0
        linarith
      have e2 : -x ^ 2 * u / (2 * (8 * CHs + 9) * t1) =
          -x ^ 2 / (2 * ((8 * CHs + 9) * t1 / u)) := by
        have h9 : (8 * CHs + 9) ≠ 0 := by positivity
        field_simp
      rw [e2, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith)
        (by linarith))
    · have h4 := hce y j hj id measurable_id rfl L.γ hγ0.le fun z hz => hz
      simp only [id_eq] at h4
      filter_upwards [hstep y j, h4] with ω h1 h4 h2
      have h3 := (h1 h2.2).1
      rw [h4, Set.indicator_of_mem h2.1]
      simpa only [ha, ite_eq_left hj] using h3
    · have h4 := hce y j hj (fun z => z ^ 2) (measurable_id.pow_const 2) (by ring) (L.γ ^ 2)
        (sq_nonneg _) fun z hz => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      filter_upwards [hstep y j, h4] with ω h1 h4 h2
      have h3 := (h1 h2.2).2
      rw [h4, Set.indicator_of_mem h2.1]
      simpa only [hb, ite_eq_left hj] using h3
  -- the path estimate
  have hb0' : 0 < Real.exp (-g0) / len := div_pos (Real.exp_pos _) hlen0
  have hpe' := hpe X (Real.exp (-g0) / len)
    (L.A ∩ {ω | KeptBound (L.dat ω 0) (X ω) (Real.exp (-g0) / len) (H4 / 2)}) hXm hb0'
    (fun ω h => h.2) Set.univ MeasurableSet.univ
  rw [Set.univ_inter, measure_univ, mul_one] at hpe'
  -- the two nets
  obtain ⟨Nc, hNcc, hNc1, hNccov⟩ := listGram_net d (δ := 1 / 2) (by norm_num) (by norm_num)
  have hexp : Real.exp (-Λ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨Nf, hNfc, hNf1, hNfcov⟩ := listGram_net d (δ := Real.exp (-Λ) / 10) (by positivity)
    (by linarith)
  refine ⟨_, (measure_union_le _ (⋃ y ∈ Nc ∪ Nf, bad y.ofLp)).trans (add_le_add hpe' ?_), ?_⟩
  · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y _ =>
      hbadm y.ofLp).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((Nc ∪ Nf).card : ℝ) ≤ 2 * (60 * Real.exp Λ) ^ d := by
      have h2 : ((Nc ∪ Nf).card : ℝ) ≤ (Nc.card : ℝ) + Nf.card := by
        exact_mod_cast Finset.card_union_le Nc Nf
      have h3 : (Nc.card : ℝ) ≤ (60 * Real.exp Λ) ^ d := by
        refine hNcc.trans (pow_le_pow_left₀ (by norm_num) ?_ d)
        have := Real.one_le_exp hΛ0
        linarith
      have h4 : (6 : ℝ) / (Real.exp (-Λ) / 10) = 60 * Real.exp Λ := by
        rw [Real.exp_neg]; field_simp; ring
      rw [h4] at hNfc
      linarith
    have h5 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ 2 * Real.exp (-x ^ 2 * u / (2 * (8 * CHs + 9) * t1)) by positivity)
    exact h5.trans_eq (by ring)
  intro ω hωA hωB hτω hrestr hstart hlenθ θ
  rw [Set.mem_union, not_or] at hωB
  obtain ⟨hB1, hB2⟩ := hωB
  have hkept : KeptBound (L.dat ω 0) (X ω) (Real.exp (-g0) / len) (H4 / 2) := by
    intro θ
    have h1 := (hstart θ).1
    constructor
    · refine le_trans ?_ h1
      refine (mul_le_mul_of_nonneg_left (hlenθ θ) hb0'.le).trans_eq ?_
      field_simp
    · have h2 := (hstart θ).2
      have h3 := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h2)).1 h2
      refine h3.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hF4 : ∀ j < L.nT, ∀ θ : Fin d → ℝ, Fq (L.dat ω j) (colVec (X ω) θ) ≤
      H4 * Rq (L.dat ω j) (colVec (X ω) θ) ^ 2 := by
    intro j hj θ
    by_contra hc
    refine hB1 ⟨⟨hωA, hkept⟩, j, hτω ▸ hj, fun h => hc ?_⟩
    exact (h.1 θ).2
  -- the whitened linear maps
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ, M = Rmat (L.dat ω 0) * (L.dat ω 0).G :=
    ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin d → Site l → ℂ, z = fun i => M *ᵥ colVec (X ω) (Pi.single i 1) :=
    ⟨_, rfl⟩
  have hRq0 : ∀ θ : Fin d → ℝ, Rq (L.dat ω 0) (colVec (X ω) θ) = l2sq (M *ᵥ colVec (X ω) θ) :=
    fun θ => by rw [Rq, hM]
  have hpol : ∀ i j, Pm ω i j = ∑ a, (z i a * (starRingEnd ℂ) (z j a)).re := by
    intro i j
    have h1 : colVec (X ω) (Pi.single i 1 + Pi.single j 1) =
        colVec (X ω) (Pi.single i 1) + colVec (X ω) (Pi.single j 1) := by
      funext a; simp [colVec, mulVec_add]
    have h2 : Rq (L.dat ω 0) (colVec (X ω) (Pi.single i 1 + Pi.single j 1)) =
        l2sq (z i + z j) := by
      rw [hRq0, h1, mulVec_add, hz]
    have h3 : Rq (L.dat ω 0) (colVec (X ω) (Pi.single i 1)) = l2sq (z i) := by rw [hRq0, hz]
    have h4 : Rq (L.dat ω 0) (colVec (X ω) (Pi.single j 1)) = l2sq (z j) := by rw [hRq0, hz]
    have h5 : l2sq (z i + z j) =
        l2sq (z i) + l2sq (z j) + 2 * ∑ a, (z i a * (starRingEnd ℂ) (z j a)).re := by
      simp only [l2sq, Pi.add_apply, Complex.sq_norm, Complex.normSq_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [hPm, of_apply]
    rw [h2, h3, h4, h5]
    ring
  have hPmR : ∀ θ : Fin d → ℝ, θ ⬝ᵥ (Pm ω *ᵥ θ) = Rq (L.dat ω 0) (colVec (X ω) θ) := by
    intro θ
    have h1 : colVec (X ω) θ = ∑ i, (θ i : ℂ) • colVec (X ω) (Pi.single i 1) := by
      funext a
      simp only [colVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one,
        col_apply]
      rw [mulVec, dotProduct]
      push_cast
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : M *ᵥ colVec (X ω) θ = fun a => ∑ i, (θ i : ℂ) * z i a := by
      rw [h1, mulVec_sum]
      funext a
      simp only [mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz]
    have h3 : ∀ a, ‖∑ i, (θ i : ℂ) * z i a‖ ^ 2 =
        ∑ i, ∑ j, θ i * θ j * (z i a * (starRingEnd ℂ) (z j a)).re := by
      intro a
      have h4 : ‖∑ i, (θ i : ℂ) * z i a‖ ^ 2 = ((∑ i, (θ i : ℂ) * z i a) *
          (starRingEnd ℂ) (∑ j, (θ j : ℂ) * z j a)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
      rw [h4, map_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, show (θ i : ℂ) * z i a * ((θ j : ℂ) *
        (starRingEnd ℂ) (z j a)) = ((θ i * θ j : ℝ) : ℂ) * (z i a * (starRingEnd ℂ) (z j a)) by
        push_cast; ring, Complex.re_ofReal_mul]
    rw [hRq0, h2]
    simp only [l2sq, h3, dotProduct, mulVec]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpol, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hPD : (Pm ω).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_)
      fun θ hθ => ?_
    · rw [star_trivial, hpol, hpol]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show z i a * (starRingEnd ℂ) (z j a) =
        (starRingEnd ℂ) (z j a * (starRingEnd ℂ) (z i a)) by
          rw [map_mul, Complex.conj_conj, mul_comm], Complex.conj_re]
    · rw [star_trivial, hPmR]
      refine lt_of_lt_of_le (mul_pos (Real.exp_pos _) ?_) (hstart θ).1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hθ
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i, Finset.mem_univ _, (sq_pos_iff).2 hi⟩
  have hWP := hW ω hPD
  have hW0 : ∀ g : Fin d → ℝ, (∑ j, g j ^ 2) / 2 ≤
        Rq (L.dat ω 0) (colVec (X ω) (W ω *ᵥ g)) ∧
      Rq (L.dat ω 0) (colVec (X ω) (W ω *ᵥ g)) ≤ 2 * ∑ j, g j ^ 2 := fun g => by
    rw [← hPmR]; exact hWP g
  -- `W` is onto
  have hsurj : ∃ h : Fin d → ℝ, W ω *ᵥ h = θ := by
    have hinj : Function.Injective (Matrix.mulVecLin (W ω)) := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      rw [mulVecLin_apply] at hg
      have h1 := (hW0 g).1
      rw [hg] at h1
      have h2 : Rq (L.dat ω 0) (colVec (X ω) 0) = 0 := by
        have h3 : colVec (X ω) (0 : Fin d → ℝ) = 0 := by funext a; simp [colVec]
        rw [h3, Rq, mulVec_zero]; simp [l2sq]
      rw [h2] at h1
      have h4 : ∑ j, g j ^ 2 = 0 := le_antisymm (by linarith)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      funext i
      exact pow_eq_zero_iff (two_ne_zero) |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h4 i (Finset.mem_univ _))
    obtain ⟨h, hh⟩ := LinearMap.surjective_of_injective hinj θ
    exact ⟨h, hh⟩
  -- the maps of the nodes
  have hT : ∀ i : ℕ, ∃ T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Site l),
      ∀ h, ‖T h‖ ^ 2 = Rq (L.dat ω i) (colVec (X ω) (W ω *ᵥ h.ofLp)) := by
    intro i
    obtain ⟨Mi, hMi⟩ : ∃ Mi : Matrix (Site l) (Site l) ℂ,
        Mi = Rmat (L.dat ω i) * (L.dat ω i).G := ⟨_, rfl⟩
    have hadd : ∀ a b : EuclideanSpace ℝ (Fin d), colVec (X ω) (W ω *ᵥ (a + b).ofLp) =
        colVec (X ω) (W ω *ᵥ a.ofLp) + colVec (X ω) (W ω *ᵥ b.ofLp) := by
      intro a b; funext y; simp [colVec, mulVec_add]
    have hsmul : ∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin d)),
        colVec (X ω) (W ω *ᵥ (c • a).ofLp) = (c : ℂ) • colVec (X ω) (W ω *ᵥ a.ofLp) := by
      intro c a
      rw [← listGram_colVec_smul, ← mulVec_smul]
      rfl
    let T₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℂ (Site l) :=
      { toFun := fun h => WithLp.toLp 2 (Mi *ᵥ colVec (X ω) (W ω *ᵥ h.ofLp))
        map_add' := fun a b => by rw [hadd, mulVec_add, WithLp.toLp_add]
        map_smul' := fun c a => by
          rw [hsmul, mulVec_smul, Complex.coe_smul, WithLp.toLp_smul]; rfl }
    refine ⟨LinearMap.toContinuousLinearMap T₀, fun h => ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Rq, l2sq, ← hMi]
    rfl
  choose T hTn using hT
  have h0 : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 →
      1 / 2 ≤ ‖T 0 y‖ ^ 2 ∧ ‖T 0 y‖ ^ 2 ≤ 2 := by
    intro y hy
    have h1 : ∑ j, y.ofLp j ^ 2 = 1 := by
      have h2 := EuclideanSpace.norm_sq_eq y
      rw [hy, one_pow] at h2
      simpa only [Real.norm_eq_abs, sq_abs] using h2.symm
    have h3 := hW0 y.ofLp
    rw [h1, mul_one] at h3
    rw [hTn]; exact h3
  have hfall := listGram_fall T L.nT Nc Nf Λ hNc1 hNf1 hNccov hNfcov h0 (fun J hJ hfloor y hy => ?_)
  · obtain ⟨h, hh⟩ := hsurj
    have h1 := hfall L.nT le_rfl (WithLp.toLp 2 h)
    rw [hTn, hTn] at h1
    rwa [← hh]
  have hy1 : ‖y‖ = 1 := hy.elim (hNc1 y) (hNf1 y)
  have hynot : ω ∉ bad y.ofLp := fun h =>
    hB2 (Set.mem_biUnion (Finset.mem_union.2 hy) h)
  set Y : Fin d → ℝ := W ω *ᵥ y.ofLp with hY
  have hR0y : 1 / 2 ≤ Rq (L.dat ω 0) (colVec (X ω) Y) := by
    have h1 := (h0 y hy1).1
    rwa [hTn] at h1
  -- the normalized input
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (√(∑ a, (X ω *ᵥ Y) a ^ 2))⁻¹ := ⟨_, rfl⟩
  have hv : realVec (vec y.ofLp ω) = (c : ℂ) • colVec (X ω) Y := by
    funext a
    simp only [realVec, hvec, colVec, Pi.smul_apply, smul_eq_mul, hc, hY]
    push_cast
    rfl
  have hc0 : 0 < c := by
    rw [hc]
    refine inv_pos.2 (Real.sqrt_pos.2 ?_)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => ?_
    have h1 : X ω *ᵥ Y = 0 := by
      funext a
      exact pow_eq_zero_iff (two_ne_zero) |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h.symm a (Finset.mem_univ _))
    have h2 : colVec (X ω) Y = 0 := by
      funext a; rw [colVec, h1]; simp
    rw [h2, Rq, mulVec_zero] at hR0y
    simp [l2sq] at hR0y
    linarith
  have hRv : ∀ i, Rq (L.dat ω i) (realVec (vec y.ofLp ω)) =
      c ^ 2 * Rq (L.dat ω i) (colVec (X ω) Y) := fun i => by
    rw [hv, (listGram_scale _ _ _).1]
  have hFv : ∀ i, Fq (L.dat ω i) (realVec (vec y.ofLp ω)) =
      c ^ 4 * Fq (L.dat ω i) (colVec (X ω) Y) := fun i => by
    rw [hv, (listGram_scale _ _ _).2]
  have hfl : ∀ i < J, Real.exp (-(Λ + 3)) * Rq (L.dat ω 0) (colVec (X ω) Y) ≤
      Rq (L.dat ω i) (colVec (X ω) Y) := by
    intro i hi
    have h1 := hfloor i hi y
    rwa [hTn, hTn] at h1
  have hRpos : ∀ i < J, 0 < Rq (L.dat ω i) (colVec (X ω) Y) := fun i hi =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by linarith)) (hfl i hi)
  have hmem : ∀ i < J, ω ∈ G y.ofLp i := by
    intro i hi
    have hinT : i < L.nT := lt_of_lt_of_le hi hJ
    have halive := hτ ω i (hτω ▸ hinT)
    refine ⟨hωA, halive.1, halive.2, ?_, ?_⟩
    · rw [hRv]; exact mul_pos (pow_pos hc0 _) (hRpos i hi)
    have e1 : Fq (L.dat ω i) (realVec (vec y.ofLp ω)) /
        Rq (L.dat ω i) (realVec (vec y.ofLp ω)) ^ 2 =
        Fq (L.dat ω i) (colVec (X ω) Y) / Rq (L.dat ω i) (colVec (X ω) Y) ^ 2 := by
      rw [hRv, hFv, mul_pow, ← pow_mul]
      exact mul_div_mul_left _ _ (pow_ne_zero _ hc0.ne')
    rw [e1, div_le_iff₀ (pow_pos (hRpos i hi) 2)]
    simp only [hHc]
    split_ifs with hel
    · exact hF4 i hinT Y
    have hdom : ((L.st ω i).2, L.t i) ∈ rootDomain' (L.H0 ω) L.E L.γ := halive.2.1
    have hm : ∀ a, 0 < (L.dat ω i).mass a := sourcesSteps_mass_pos (hRS ω) hγ0 hdom
    have hward := listGram_ward (hRS ω) hγ0 hdom (X ω) Y
    have hκθ : κ i * ∑ j, Y j ^ 2 ≤ Rq (L.dat ω i) (colVec (X ω) Y) := by
      have h1 := hlate i hinT (not_le.1 hel)
      have hS0 : 0 ≤ ∑ j, Y j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine (mul_le_mul_of_nonneg_right h1 hS0).trans (le_trans ?_ (hfl i hi))
      have e2 : Real.exp (-(Λ + 3 + g0)) = Real.exp (-(Λ + 3)) * Real.exp (-g0) := by
        rw [← Real.exp_add]; ring_nf
      rw [e2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstart Y).1 (Real.exp_pos _).le
    have h2 := listGram_ceiling (L.dat ω i) (X ω) hC0 hm (hrestr i hinT) Y hward hκθ
    exact h2.trans (mul_le_mul_of_nonneg_right hHs (sq_nonneg _))
  have hRJ : ∀ j ≤ J, 0 < Rq (L.dat ω j) (realVec (vec y.ofLp ω)) ∧
      ∑ i ∈ Finset.range j, Real.log (1 + ρ y.ofLp i ω) =
        Real.log (Rq (L.dat ω j) (realVec (vec y.ofLp ω))) -
          Real.log (Rq (L.dat ω 0) (realVec (vec y.ofLp ω))) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, by simp⟩
      rw [hRv]; exact mul_pos (pow_pos hc0 _) (by linarith)
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hjJ : j < J := by omega
      have hjn : j < L.nT := by omega
      have h3 := hρeq y.ofLp j ω hjn (hmem j hjJ)
      have h4 := hρle y.ofLp j ω hjn (hmem j hjJ).2
      rw [← h3, abs_le] at h4
      have h5 : 0 < 1 + ρ y.ofLp j ω := by linarith [h4.1]
      have h6 : Rq (L.dat ω (j + 1)) (realVec (vec y.ofLp ω)) =
          (1 + ρ y.ofLp j ω) * Rq (L.dat ω j) (realVec (vec y.ofLp ω)) := by
        rw [h3, listGram_rho]; field_simp; ring
      refine ⟨h6 ▸ mul_pos h5 h1, ?_⟩
      rw [Finset.sum_range_succ, h2, h6, Real.log_mul h5.ne' h1.ne']
      ring
  have hlogb : |∑ i ∈ Finset.range J, Real.log (1 + ρ y.ofLp i ω)| ≤ Λ := by
    refine le_trans (not_lt.1 fun h => hynot ?_) hdrift
    exact ⟨J, hJ, hmem, h⟩
  obtain ⟨hpos, hsum⟩ := hRJ J le_rfl
  rw [hsum, hRv, hRv, Real.log_mul (pow_ne_zero _ hc0.ne'),
    Real.log_mul (pow_ne_zero _ hc0.ne') (by linarith : (0 : ℝ) <
      Rq (L.dat ω 0) (colVec (X ω) Y)).ne'] at hlogb
  · have h1 : 0 < Rq (L.dat ω J) (colVec (X ω) Y) := by
      rw [hRv] at hpos
      exact pos_of_mul_pos_right hpos (pow_nonneg hc0.le _)
    refine ⟨by rw [hTn]; exact h1, ?_⟩
    rw [hTn, hTn, ← hY]
    simpa only [add_sub_add_left_eq_sub] using hlogb
  · rw [hRv] at hpos
    exact (pos_of_mul_pos_right hpos (pow_nonneg hc0.le _)).ne'

/-- A matrix with nonnegative columns of sum one and `k` columns has `‖S₀w‖² ≤ k‖w‖²`; with
orthonormal `V` the columns of `S₀V` satisfy the same bound. -/
private theorem listGram_col {k r : ℕ} {S₀ : Matrix (Site l) (Fin k) ℝ}
    {V₀ : Matrix (Fin k) (Fin r) ℝ} (hS0 : ∀ x j, 0 ≤ S₀ x j) (hS1 : ∀ j, ∑ x, S₀ x j = 1)
    (hV : V₀ᵀ * V₀ = 1) (f : Fin r → ℝ) :
    l2sq (colVec (S₀ * V₀) f) ≤ (k : ℝ) * ∑ j, f j ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = V₀ *ᵥ f := ⟨_, rfl⟩
  have hw2 : ∑ j, w j ^ 2 = ∑ j, f j ^ 2 := by
    have h1 : w ⬝ᵥ w = f ⬝ᵥ f := by
      rw [hw, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV, one_mulVec]
    simpa only [dotProduct, sq] using h1
  have h1 : l2sq (colVec (S₀ * V₀) f) = ∑ x, (∑ j, S₀ x j * w j) ^ 2 := by
    unfold l2sq colVec
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mulVec_mulVec, ← hw]
    rfl
  have h2 : ∀ x, (∑ j, S₀ x j * w j) ^ 2 ≤ (k : ℝ) * ∑ j, S₀ x j * w j ^ 2 := by
    intro x
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(S₀ x j))
      (fun j => √(S₀ x j) * w j)
    have e1 : ∀ j, √(S₀ x j) * (√(S₀ x j) * w j) = S₀ x j * w j := fun j => by
      rw [← mul_assoc, Real.mul_self_sqrt (hS0 x j)]
    have e2 : ∀ j, √(S₀ x j) ^ 2 = S₀ x j := fun j => Real.sq_sqrt (hS0 x j)
    have e3 : ∀ j, (√(S₀ x j) * w j) ^ 2 = S₀ x j * w j ^ 2 := fun j => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun j _ => mul_nonneg (hS0 x j) (sq_nonneg _)))
    calc ∑ j, S₀ x j ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          (Finset.single_le_sum (fun y _ => hS0 y j) (Finset.mem_univ x)).trans (hS1 j).le
      _ = k := by simp
  rw [h1, ← hw2]
  refine (Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hS1, one_mul]

/-- The exponents of the two failures of one list of length `k`, times the number of the lists of
this length, are below the unit of failure divided by `u`. -/
private theorem listGram_count {u T A₀ t f K1 CD CHs Ce ce : ℝ} {k d : ℕ} (hu : 1 ≤ u)
    (ht : 0 < t) (hf1 : 1 ≤ f) (hfu : Real.log u ≤ f) (hft : √t ≤ f) (hfk : t * k / u ≤ f)
    (hk : 1 ≤ k) (hdk : d ≤ k) (hK1 : 0 ≤ K1) (hCD : 0 ≤ CD) (hCHs : 0 ≤ CHs) (hCe : 1 ≤ Ce)
    {C' : ℝ}
    (hC' : C' = 4 * (8 * CHs + 9) * (1 + (K1 + CD + 6)) + 1)
    (hpe : (A₀ + 20) * T + K1 * k * Real.log u + Ce * k + Real.log Ce + Real.log (1 + t) +
      Real.log u ≤ ce * u)
    (hfree : (A₀ + 20) * T + Real.log 4 ≤ u) :
    Real.exp (12 * T + K1 * k * Real.log u) *
      (Ce * (1 + t) * Real.exp (Ce * d - ce * u) +
        4 * (60 * Real.exp ((C' + CD) * f)) ^ d *
          Real.exp (-(C' * f) ^ 2 * u / (2 * (8 * CHs + 9) * t))) ≤
      2 * Real.exp (-((A₀ + 8) * T) - Real.log u) := by
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdk' : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h60 : Real.log 60 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (60 : ℝ) ≤ 2.7 ^ 5 := by norm_num
    refine h2.trans ((pow_le_pow_left₀ (by norm_num) h1 5).trans_eq ?_)
    rw [← Real.exp_natCast_mul]; norm_num
  have hC'1 : 1 ≤ C' := by
    have : 0 ≤ 4 * (8 * CHs + 9) * (1 + (K1 + CD + 6)) := by
      have := mul_nonneg (show (0 : ℝ) ≤ 4 * (8 * CHs + 9) by linarith)
        (show (0 : ℝ) ≤ 1 + (K1 + CD + 6) by linarith)
      linarith
    linarith
  -- the path estimate
  have h1 : Real.exp (12 * T + K1 * k * Real.log u) *
      (Ce * (1 + t) * Real.exp (Ce * d - ce * u)) ≤
      Real.exp (-((A₀ + 8) * T) - Real.log u) := by
    have e1 : Ce * (1 + t) = Real.exp (Real.log Ce + Real.log (1 + t)) := by
      rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith)]
    rw [e1, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_left hdk' (show 0 ≤ Ce by linarith)
    linarith
  -- the martingale bound
  have h3 : Real.exp (12 * T + K1 * k * Real.log u) *
      (4 * (60 * Real.exp ((C' + CD) * f)) ^ d *
        Real.exp (-(C' * f) ^ 2 * u / (2 * (8 * CHs + 9) * t))) ≤
      Real.exp (-((A₀ + 8) * T) - Real.log u) := by
    have hf0 : 0 ≤ f := by linarith
    have hbase : 1 ≤ 60 * Real.exp ((C' + CD) * f) := by
      have h4 : 1 ≤ Real.exp ((C' + CD) * f) :=
        Real.one_le_exp (mul_nonneg (by linarith) hf0)
      linarith
    have e1 : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    have e2 : (60 * Real.exp ((C' + CD) * f)) ^ k =
        Real.exp (k * (Real.log 60 + (C' + CD) * f)) := by
      rw [Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by norm_num)]
    have h5 : 4 * (60 * Real.exp ((C' + CD) * f)) ^ d ≤
        Real.exp (Real.log 4 + k * (Real.log 60 + (C' + CD) * f)) := by
      rw [Real.exp_add, ← e1, ← e2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hdk) (by norm_num)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hkf : (k : ℝ) ≤ k * f := le_mul_of_one_le_right hk0 hf1
    have hfsq : u ≤ f ^ 2 * u / t := by
      rw [le_div_iff₀ ht]
      have h6 : t ≤ f ^ 2 := by
        have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg t) hft 2
        rwa [Real.sq_sqrt ht.le] at h7
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ u by linarith)
      linarith
    have hfsqk : k * f ≤ f ^ 2 * u / t := by
      rw [le_div_iff₀ ht]
      have h6 : t * k ≤ f * u := (div_le_iff₀ (by linarith)).1 hfk
      have h7 := mul_le_mul_of_nonneg_left h6 hf0
      linarith
    have hA9 : 0 < 8 * CHs + 9 := by linarith
    have hquad : C' + (K1 + CD + 6) ≤ C' ^ 2 / (4 * (8 * CHs + 9)) ∧
        2 ≤ C' ^ 2 / (4 * (8 * CHs + 9)) := by
      have hK0 : 6 ≤ K1 + CD + 6 := by linarith
      have h9 : C' * (1 + (K1 + CD + 6)) ≤ C' ^ 2 / (4 * (8 * CHs + 9)) := by
        rw [le_div_iff₀ (by linarith), sq]
        have h10 : (1 + (K1 + CD + 6)) * (4 * (8 * CHs + 9)) ≤ C' := by
          rw [hC']; linarith
        have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ C' by linarith)
        linarith
      have h12 : (K1 + CD + 6) ≤ C' * (K1 + CD + 6) :=
        le_mul_of_one_le_left (by linarith) hC'1
      have h13 : C' * (1 + (K1 + CD + 6)) = C' + C' * (K1 + CD + 6) := by ring
      refine ⟨by linarith, ?_⟩
      have h14 : 2 ≤ C' * (1 + (K1 + CD + 6)) := by
        have := mul_le_mul_of_nonneg_left (show 2 ≤ 1 + (K1 + CD + 6) by linarith)
          (show 0 ≤ C' by linarith)
        linarith
      exact h14.trans h9
    set Q := C' ^ 2 / (4 * (8 * CHs + 9)) with hQ
    have hQ0 : 0 ≤ Q := by linarith [hquad.2]
    have hexp : -(C' * f) ^ 2 * u / (2 * (8 * CHs + 9) * t) = -(Q * (2 * (f ^ 2 * u / t))) := by
      have h15 : (8 * CHs + 9) ≠ 0 := hA9.ne'
      rw [hQ]; field_simp; ring
    have hsum : Q * (u + k * f) ≤ Q * (2 * (f ^ 2 * u / t)) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ0
    have hQu : 2 * u ≤ Q * u := mul_le_mul_of_nonneg_right hquad.2 (by linarith)
    have hQk : (C' + (K1 + CD + 6)) * (k * f) ≤ Q * (k * f) :=
      mul_le_mul_of_nonneg_right hquad.1 (mul_nonneg hk0 hf0)
    have hKl : K1 * k * Real.log u ≤ K1 * (k * f) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfu hk0) hK1
    have h60f : (k : ℝ) * Real.log 60 ≤ 5 * (k * f) := by
      have h16 := mul_le_mul_of_nonneg_left h60 hk0
      linarith
    have hluf : Real.log u ≤ k * f := hfu.trans (le_mul_of_one_le_left hf0 hk1)
    have e3 : (k : ℝ) * (Real.log 60 + (C' + CD) * f) =
        k * Real.log 60 + (C' + CD) * (k * f) := by ring
    rw [hexp, e3]
    linarith
  rw [mul_add]
  linarith

/-- **The protected lists**, §43.2 [sub:joint-2]: they are among the lists near the tiles, and the
number of those of length `k` is at most `e^{12T}e^{κ'(κ+4)k log u}`. -/
theorem listGram_prot (Q : AsmPath l kt n Ωs) (K : StageConst)
    (H : HostPar) (m : ℕ) {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam}
    (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hκ : 0 ≤ κ) (hW : K.rule.At H l) (hu3 : 3 ≤ H.u)
    (Kmax : ℕ) (hlen : ∀ s ∈ K.rule.fam H l, 1 ≤ s.1 ∧ s.1 ≤ Kmax) :
    ∃ Tk : ℕ → Finset (ListIx l), (∀ k, ∀ s ∈ Tk k, s ∈ K.rule.fam H l ∧ s.1 = k) ∧
      (∀ k, ((Tk k).card : ℝ) ≤
        Real.exp (12 * H.T + K.rule.κ * (κ + 4) * k * Real.log H.u)) ∧
      ∀ (ω : GridSpace (Site l) n Ωs) (s : ListIx l), Q.Prot K H m ω s →
        s ∈ (Finset.Icc 1 Kmax).biUnion Tk := by
  classical
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hlu : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  obtain ⟨hne, hdist, -, hcardt, htile⟩ := hQ.tiles
  choose z hz using hne
  have hh : 0 < H.h := Real.exp_pos _
  have hfin : ∀ (b : TileIndex kt kt) (k : ℕ),
      {s ∈ K.rule.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ (κ + 3)) (z b)}.Finite := fun b k =>
    (hW.count (κ + 3) (by linarith) (z b) k).1
  obtain ⟨Tk, hTk⟩ : ∃ Tk : ℕ → Finset (ListIx l), Tk = fun k =>
      Finset.univ.biUnion fun b : TileIndex kt kt => (hfin b k).toFinset := ⟨_, rfl⟩
  have hTkm : ∀ k, ∀ s ∈ Tk k, s ∈ K.rule.fam H l ∧ s.1 = k := by
    intro k s hs
    simp only [hTk, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset] at hs
    obtain ⟨b, hb1, hb2, -⟩ := hs
    exact ⟨hb1, hb2⟩
  have hTkc : ∀ k, ((Tk k).card : ℝ) ≤
      Real.exp (12 * H.T + K.rule.κ * (κ + 4) * k * Real.log H.u) := by
    intro k
    have h1 : ((Tk k).card : ℝ) ≤ ∑ b : TileIndex kt kt, ((hfin b k).toFinset.card : ℝ) := by
      rw [hTk]
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    have h2 : ∀ b : TileIndex kt kt, ((hfin b k).toFinset.card : ℝ) ≤
        Real.exp (K.rule.κ * (κ + 4) * k * Real.log H.u) := by
      intro b
      have h3 := (hW.count (κ + 3) (by linarith) (z b) k).2
      rw [Set.ncard_eq_toFinset_card _ (hfin b k)] at h3
      have e : K.rule.κ * (1 + (κ + 3)) * k * Real.log H.u =
          K.rule.κ * (κ + 4) * k * Real.log H.u := by ring
      rwa [e] at h3
    refine (Finset.sum_le_sum fun b _ => h2 b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hcardt) (Real.exp_pos _).le
    rw [Finset.card_univ]
    simp [TileIndex]
  refine ⟨Tk, hTkm, hTkc, ?_⟩
  · rintro ω s ⟨h2, b, -, y', hy', x, j, hx, hxy⟩
    obtain ⟨h3, h4⟩ := hlen s h2
    rw [Finset.mem_biUnion]
    refine ⟨s.1, Finset.mem_Icc.2 ⟨h3, h4⟩, ?_⟩
    simp only [hTk, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    refine ⟨b, h2, rfl, x, j, hx, ?_⟩
    have h5 := (htile b b y' hy' (z b) (hz b)).2
    rw [hdist.self b, zero_add] at h5
    have h6 : (AndersonEdge.torusDist x (z b) : ℝ) ≤
        AndersonEdge.torusDist x y' + AndersonEdge.torusDist y' (z b) := by
      exact_mod_cast torusDist_tri x y' (z b)
    have h7 : H.u ^ (κ + 3) = H.u ^ κ * H.u ^ 3 := by
      rw [Real.rpow_add hu0]; norm_cast
    have h8 : 1 ≤ H.u ^ κ := Real.one_le_rpow hu1 hκ
    have h9 : H.u ^ (2 : ℝ) = H.u ^ 2 := by norm_cast
    rw [h9] at hxy
    calc H.h * AndersonEdge.torusDist x (z b)
        ≤ H.h * AndersonEdge.torusDist x y' + H.h * AndersonEdge.torusDist y' (z b) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left h6 hh.le
      _ ≤ H.u ^ 2 + 2 * H.u ^ κ := add_le_add hxy h5
      _ ≤ H.u ^ κ * H.u ^ 3 := by
          have h10 : 3 * H.u ^ 2 ≤ H.u ^ 3 := by nlinarith [sq_nonneg H.u]
          have h11 : 9 ≤ H.u ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h10 (zero_le_one.trans h8)]
      _ = _ := h7.symm

/-- **One protected list on one leg** with the constants of a stage: the numeric conditions on the
time give those of the martingale argument. -/
private theorem listGram_one (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (L : Leg l n Ωs) {d : ℕ} (X : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ)
    (hXm : Measurable[gridPast L.k₀] X) {gp : GuardPar} {aH Ng N1 AF1 D1 : ℝ}
    (hRH : Anderson2D.Unif.RunHyps L.toRun gp aH Ng N1 AF1 D1) (hnT : L.k₀ + L.nT ≤ n)
    (hAm : MeasurableSet[gridPast L.k₀] L.A) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτa : L.AliveBefore τ) (hτle : ∀ ω, τ ω ≤ L.nT) {u : ℝ} (hγ : L.γ = 1 / u) (hu : 2 ≤ u)
    (hu1 : 1 ≤ u)
    {C0 Cκ Cr CHs CH4 Hs H4 Ce ce C' CD c4 CLm tm t f η : ℝ} {k : ℕ}
    (hC0 : 0 ≤ C0) (hCκ : 0 ≤ Cκ) (hCr : 0 ≤ Cr) (hCHs : 0 ≤ CHs) (hCH4 : 0 ≤ CH4)
    (hHs : 4 * C0 ^ 4 ≤ Hs) (hH4 : 2 * c4 ^ 2 ≤ H4)
    (hpe : ∀ (d : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ) (b : ℝ)
      (B : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast L.k₀] S → 0 < b →
      (∀ ω ∈ B, KeptBound (L.dat ω 0) (S ω) b (H4 / 2)) → ∀ g : ℝ, 0 ≤ g →
      (∀ ω j, j < τ ω → L.t j - L.t 0 ≤ g) →
      JointFailureBound (gridMeasure P) (gridPast L.k₀)
        (B ∩ {ω | ∃ j < τ ω, let a := L.t j - L.t 0
          ¬ (KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a))) H4 ∧
            (1 ≤ a → KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a)))
              (2 * H4 / 5)))}) (Ce * (1 + g) * Real.exp (Ce * d - ce * u)))
    (hrels : listGram_Step P L Cr Hs CHs) (hrel4 : listGram_Step P L Cr H4 CH4)
    (hincr : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), L.k₀ + j < n → (L.st ω j).1 = true →
      (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) → ∀ ξ : Site l → ℂ,
      |Rq (L.dat ω (j + 1)) ξ - Rq (L.dat ω j) ξ| ≤ L.γ * Rq (L.dat ω j) ξ)
    (hdt : ∀ j < L.nT, 0 ≤ L.t (j + 1) - L.t j ∧ L.t (j + 1) - L.t j ≤ 1)
    (htT : L.t L.nT - L.t 0 = t - tm) (htm0 : 0 ≤ tm) (ht0 : 0 < t) (hC'0 : 1 ≤ C')
    (hCD : CD = Cr + 2 * CHs + 2) (hCLm : 0 ≤ CLm)
    (hη : η * (CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * CLm + 400) + 4 * C' + 1) = 1)
    (hη0 : 0 < η) (ht1 : 1 ≤ η * t) (htm : tm ≤ η * t) (hfη : f ≤ η * t) (hf1 : 1 ≤ f)
    (hff : √t + t / √u ≤ f) (hk : 1 ≤ k) :
    ∃ B : Set (GridSpace (Site l) n Ωs),
      gridMeasure P B ≤ ENNReal.ofReal (Ce * (1 + t) * Real.exp (Ce * d - ce * u)) +
        ENNReal.ofReal (4 * (60 * Real.exp ((C' + CD) * f)) ^ d *
          Real.exp (-(C' * f) ^ 2 * u / (2 * (8 * CHs + 9) * t))) ∧
      ∀ ω ∈ L.A, ω ∉ B → τ ω = L.nT →
        (∀ i < L.nT, RestrAt (L.dat ω i) (respKap Cκ (1 / 100) tm (L.el i)) 0 (fun _ => C0)
          (X ω)) →
        (∀ θ : Fin d → ℝ,
          Real.exp (-(CLm * f)) * ∑ j, θ j ^ 2 ≤ Rq (L.dat ω 0) (colVec (X ω) θ) ∧
            √(Fq (L.dat ω 0) (colVec (X ω) θ)) ≤ c4 * Rq (L.dat ω 0) (colVec (X ω) θ)) →
        (∀ θ : Fin d → ℝ, l2sq (colVec (X ω) θ) ≤ k * ∑ j, θ j ^ 2) →
        ∀ θ : Fin d → ℝ,
          Real.exp (-((C' + CD) * f + 3)) * Rq (L.dat ω 0) (colVec (X ω) θ) ≤
            Rq (L.dat ω L.nT) (colVec (X ω) θ) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * CLm + 400)
      + 4 * C' + 1 := ⟨_, rfl⟩
  rw [← hM0] at hη
  have hCD0 : 0 ≤ CD := by rw [hCD]; linarith
  have hCHM : 0 ≤ CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * CLm + 400) :=
    mul_nonneg hCH4 (by linarith)
  have hCf : 0 ≤ (C' + CD) * f := mul_nonneg (by linarith) (by linarith)
  have hg0 : 0 ≤ CLm * f := mul_nonneg hCLm (by linarith)
  obtain ⟨E, hE⟩ : ∃ E, E = 100 * (Cκ * (1 + tm) + (C' + CD) * f + 3 +
      CLm * f) := ⟨_, rfl⟩
  have hCκt : 0 ≤ Cκ * (1 + tm) := mul_nonneg hCκ (by linarith)
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hEt : CH4 * (E + 1) ≤ t := by
    have h1 : E + 1 ≤ (200 * Cκ + 100 * (C' + CD) + 100 * (CLm) + 400) * (η * t) := by
      have h2 : Cκ * (1 + tm) ≤ Cκ * (2 * (η * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCκ
      have h3 : (C' + CD) * f ≤ (C' + CD) * (η * t) :=
        mul_le_mul_of_nonneg_left hfη (by linarith)
      have h4 : CLm * f ≤ CLm * (η * t) :=
        mul_le_mul_of_nonneg_left hfη hCLm
      rw [hE]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 hCH4
    have h6 : CH4 * ((200 * Cκ + 100 * (C' + CD) + 100 * (CLm) + 400) * (η * t)) =
        (CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * (CLm) + 400) * η) * t := by ring
    have h7 : CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * (CLm) + 400) * η ≤ 1 := by
      have h8 := mul_le_mul_of_nonneg_left (show
        CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * (CLm) + 400) ≤ M0 by linarith)
        hη0.le
      linarith
    have h9 := mul_le_mul_of_nonneg_right h7 ht0.le
    linarith
  have h4x : 4 * (C' * f) ≤ t := by
    have h1 := mul_le_mul_of_nonneg_left hfη (show 0 ≤ 4 * C' by linarith)
    have h2 : 4 * C' * η ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_left (show 4 * C' ≤ M0 by linarith) hη0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 ht0.le
    linarith
  have htu : t / u ≤ t / √u := by
    refine div_le_div_of_nonneg_left ht0.le (Real.sqrt_pos.2 hu0) ?_
    rw [Real.sqrt_le_left hu0.le]
    exact le_self_pow₀ hu1 two_ne_zero
  have hΛ : C' * f + (Cr * t / √u + 2 * (1 + CHs) * t / u) ≤ (C' + CD) * f := by
    have h1 : t / √u ≤ f := by
      have := Real.sqrt_nonneg t
      linarith
    have h2 : Cr * t / √u ≤ Cr * f := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hCr
    have h3 : 2 * (1 + CHs) * t / u ≤ 2 * (1 + CHs) * f := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (htu.trans h1) (by linarith)
    have h4 : (C' + CD) * f = C' * f + (Cr * f + 2 * (1 + CHs) * f) := by
      rw [hCD]; ring
    linarith
  have hlate : ∀ i < L.nT, E < L.el i → respKap Cκ (1 / 100) tm (L.el i) ≤
      Real.exp (-((C' + CD) * f + 3 + CLm * f)) := by
    intro i _ hi
    unfold respKap
    refine Real.exp_le_exp.2 ?_
    rw [hE] at hi
    linarith
  obtain ⟨B, hB, hB'⟩ := listGram_list P L X hXm hRH hnT hAm τ hτa hγ (by linarith)
    (E := E) (H4 := H4) (Hs := Hs) (C₀ := C0) (c4 := c4) (g0 := CLm * f)
    (x := C' * f) (Cr := Cr) (CH4 := CH4) (CHs := CHs) (t1 := t)
    (Λ := (C' + CD) * f) (rpe := Ce * (1 + t) * Real.exp (Ce * d - ce * u))
    (fun i => respKap Cκ (1 / 100) tm (L.el i)) hC0 hH4 hHs hCr hCH4 hCHs hrel4 hrels
    (fun S b B hS hb hB => hpe _ S b B hS hb hB t ht0.le fun ω j hj => by
      have h1 : L.t j ≤ L.t L.nT := by
        have h2 : j ≤ L.nT := by have := (hτle ω); omega
        exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n
          (Nat.add_le_add_left h2 _)))
      linarith)
    hincr hdt (by rw [htT]; linarith) ht0 hE0 hEt
    (mul_pos (by linarith) (by linarith : (0 : ℝ) < f)) h4x hΛ hlate
    (len := (k : ℝ)) (by exact_mod_cast hk)
  exact ⟨B, hB, hB'⟩

/-- **(34.2) [eq:restr] for the lists of one stage**, at the order zero and with `λ = 1/100`: the
constants of the sources for the constants `y` of a leg, §43.2 [sub:joint-2]. -/
theorem listGram_sources (CV CG : ℝ) (hCG : 0 ≤ CG) (y : LegCore) (D : ℝ) (hD0 : 0 < D) (m : ℕ)
    (hk300 : 300 ≤ y.k) (hSk : y.S.k = y.k) (hS : y.S.Ok y.c.low) :
    ∃ (C0 Cκ a₀ csr εr : ℝ),
    (0 ≤ C0 ∧ 0 ≤ Cκ ∧ 0 < a₀ ∧ 0 < csr ∧ 0 < εr) ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (L : Leg l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (card : ℕ) (dim : Fin card → ℕ)
      (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ) (r X : ℝ),
      L.Adm y.c εr N0 AF D →
      SrcStop y.S (guardV CV y.O) (guardJ m y.O) (60 + 2 * returnsLeft m) L τ →
      0 ≤ X → L.t 0 = r + X → 60 * Real.log L.uSize ≤ r →
      (card : ℝ) ≤ Real.exp (a₀ * L.uSize) → (∀ v, (dim v : ℝ) ≤ a₀ * L.uSize) →
      (∀ v, Measurable[gridPast L.k₀] (W v)) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ 2 ∧ ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
            ¬ RestrAt (L.dat ω j) (respKap Cκ (1 / 100) r (L.el j)) 0 (fun _ => C0)
              (W v ω)}) ≤
        ENNReal.ofReal (Real.exp (-(csr * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨Clow, hClow, h⟩ := resp_sources (guardV CV y.O) (guardJ m y.O) CG hCG 0
    (60 + 2 * returnsLeft m) 2 (by omega)
  obtain ⟨Cκ, hCκ, h⟩ := h 0 y.k le_rfl (by omega)
  obtain ⟨C, hC, hCl, h⟩ := h y.S.δ hS.weight.1
  obtain ⟨a₀, cs, εr, ha₀, hcs, hε, h⟩ := h y.S _ hS hSk rfl
  obtain ⟨AF0, h⟩ := h y.c D hD0
  refine ⟨Clow 0, Cκ, a₀, cs, εr, ⟨by linarith [hClow 0], hCκ.le, ha₀, hcs, hε⟩, AF0,
    fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L τ card dim W r X hadm hτ hX ht hlog hcard hdim hW => ?_⟩
  have h' := h l n Ωs P L τ card dim W r X Cκ (1 / 100) hadm hτ hX ht hlog le_rfl (by norm_num)
    le_rfl hcard hdim hW
  refine le_trans (measure_mono ?_) h'
  rintro ω ⟨h1, h2, v, h3, j, h4, h5, h6⟩
  refine ⟨h1, h2, v, h3, j, h4, h5, fun h7 => h6 (restr_mono le_rfl (fun i hi => ?_) h7)⟩
  obtain rfl : i = 0 := by omega
  exact ⟨by linarith [hC 0], (hCl 0 le_rfl).le⟩

/-- **The common stop on a leg of the path and the failure of the leg**, §43.1 [sub:joint-1]: the
stop of the sources reaches the end of the leg where the estimates of the leg hold, and these fail
with probability at most `e^{−DT}`. -/
theorem listGram_stop {kt : ℕ} [NeZero kt] {CV : ℝ} (hCV : GuardConst CV)
    (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ) (x : LegPar) {J D : ℝ}
    (hx : x.Ok (11 + 2 * J) D) (hlow : x.c.low = lowOrders (returnsLeft m)) (hu : 0 < H.u)
    (hT : 0 < H.T) (hp : H.T ≤ pVol l ∧ pVol l ≤ (11 + 2 * J) * H.T) (hc : H.T ≤ x.c₁ * H.u)
    (L : Leg l n Ωs) (hL : Q.IsLeg K H m L) {AF : ℝ} (hAF : x.AF0 ≤ AF) (hgp : L.gp = x.S.gp)
    (hadm : L.Adm x.c x.ε (x.N0 AF) AF D)
    (hrest : L.FromRest (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)))
    (hst : L.Starts x.c x.k x.Ck) (hsmall : x.CD * √(L.p / L.uSize) ≤ 1 / 200) {ε N' : ℝ}
    (hadm2 : L.Adm x.c ε N' AF D) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ,
      SrcStop x.S (guardV CV x.O) (guardJ m x.O) (60 + 2 * returnsLeft m) L τ ∧
      (∀ ω, (∀ j ≤ L.nT, RespGood x.c x.O x.S (1 / 8) x.Ch x.CD x.eM L ω j) →
        τ ω = L.nT ∧ ∀ j ≤ L.nT, (L.st ω j).1 = true) ∧
      gridMeasure Q.P (L.A ∩ {ω | ∃ j ≤ L.nT,
          ¬ RespGood x.c x.O x.S (1 / 8) x.Ch x.CD x.eM L ω j}) ≤
        ENNReal.ofReal (Real.exp (-(D * H.T))) := by
  obtain ⟨τ, hτ, hτ'⟩ := good_stop (KV := guardV CV x.O) (KJ := guardJ m x.O) (Ce := x.O.C + 1)
    (ν := 60 + 2 * returnsLeft m) L hadm2 hx.stop.2.2.1 hgp
  refine ⟨τ, hτ, fun ω hgood => hτ' ω fun j hj => ?_, ?_⟩
  · exact hCV.2 l n Ωs x.c x.O x.S _ _ _ _ _ _ _ L ω j m hadm2 hj hx.out hx.gap hlow hx.pos.1.le
      hsmall (hgood j hj)
  have h1 := leg_bound_on_path (J := J) (D := D) (y := x) (K := K) (H := H) (m := m) Q hx hu hT hp
    hc hL hAF hgp hadm hrest hst
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  rw [hL.event]
  exact h1.trans (mul_le_of_le_one_right zero_le prob_le_one)

/-- The number of all protected lists, §43.2 [sub:joint-2], is at most `e^{a₀u}`. -/
theorem listGram_card (Tk : ℕ → Finset (ListIx l)) {u T K1 a₀ : ℝ} {Kmax : ℕ}
    (hTk : ∀ k, ((Tk k).card : ℝ) ≤ Real.exp (12 * T + K1 * k * Real.log u)) (hu : 1 ≤ u)
    (hK1 : 0 ≤ K1) (hKu : (Kmax : ℝ) ≤ u)
    (hcard : Real.log u + 12 * T + K1 * Kmax * Real.log u ≤ a₀ * u) :
    (((Finset.Icc 1 Kmax).biUnion Tk).card : ℝ) ≤ Real.exp (a₀ * u) := by
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : (((Finset.Icc 1 Kmax).biUnion Tk).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 Kmax, ((Tk k).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have h2 : ∀ k ∈ Finset.Icc 1 Kmax, ((Tk k).card : ℝ) ≤
      Real.exp (12 * T + K1 * Kmax * Real.log u) := by
    intro k hk
    refine (hTk k).trans (Real.exp_le_exp.2 ?_)
    have h3 : (k : ℝ) ≤ Kmax := by exact_mod_cast (Finset.mem_Icc.1 hk).2
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK1) hlu
    linarith
  have h5 := h1.trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h5
  refine h5.trans ?_
  have h6 : ((Kmax + 1 - 1 : ℕ) : ℝ) ≤ Real.exp (Real.log u) := by
    rw [Nat.add_sub_cancel, Real.exp_log hu0]; exact hKu
  refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The Gram matrices on one leg**: from the path estimate, (34.2) [eq:restr] and the martingale
bound on every protected list, the lower bound of (43.1) [eq:L43] at the left limit fails with
probability at most the unit of the next power. -/
private theorem listGram_stage (Q : AsmPath l kt n Ωs) (K : StageConst)
    (H : HostPar) (m : ℕ) {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam}
    (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hm : m ≤ lastLevel) (hκ : 0 ≤ κ)
    (hW : K.rule.At H l) (hu3 : 3 ≤ H.u) (hT1 : 1 ≤ H.T) (hD : A₀ + 8 ≤ D)
    (y : LegPar) (L : Leg l n Ωs) (hL : Q.IsLeg K H m L)
    (hrest : L.FromRest (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)))
    (hAm : MeasurableSet[gridPast L.k₀] L.A) (hnT : L.k₀ + L.nT ≤ n)
    {gp : GuardPar} {aH Ng N1 AF1 D1 : ℝ}
    (hRH : Anderson2D.Unif.RunHyps L.toRun gp aH Ng N1 AF1 D1)
    (hlegbad : gridMeasure Q.P (L.A ∩ {ω | ∃ j ≤ L.nT,
        ¬ RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j}) ≤
      ENNReal.ofReal (Real.exp (-(D * H.T))))
    (τ : GridSpace (Site l) n Ωs → ℕ) (hτa : L.AliveBefore τ) (hτle : ∀ ω, τ ω ≤ L.nT)
    (hτgood : ∀ ω, (∀ j ≤ L.nT, RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j) →
      τ ω = L.nT ∧ ∀ j ≤ L.nT, (L.st ω j).1 = true)
    {C0 Cκ a₀ csr Cr CHs CH4 Hs H4 Ce ce C' CD : ℝ}
    (hC0 : 0 ≤ C0) (hCκ : 0 ≤ Cκ) (hCr : 0 ≤ Cr) (hCHs : 0 ≤ CHs) (hCH4 : 0 ≤ CH4)
    (hCe : 1 ≤ Ce) (hHs : 4 * C0 ^ 4 ≤ Hs) (hH4 : 2 * K.C4 m ^ 2 ≤ H4)
    (hresp : ∀ (card : ℕ) (dim : Fin card → ℕ)
      (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ),
      (card : ℝ) ≤ Real.exp (a₀ * H.u) → (∀ v, (dim v : ℝ) ≤ a₀ * H.u) →
      (∀ v, Measurable[gridPast L.k₀] (W v)) →
      gridMeasure Q.P (L.A ∩ {ω | KernelStart (L.dat ω 0) K.CG (physTime Q.g H.h (Q.nd m))
          (-(2 * Real.log H.h)) ∧ ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ H.u ^ 2 ∧
          ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ¬ RestrAt (L.dat ω j)
            (respKap Cκ (1 / 100) (physTime Q.g H.h (Q.nd m)) (L.el j)) 0 (fun _ => C0)
            (W v ω)}) ≤ ENNReal.ofReal (Real.exp (-(csr * H.u))))
    (hpe : ∀ (d : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ) (b : ℝ)
      (B : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast L.k₀] S → 0 < b →
      (∀ ω ∈ B, KeptBound (L.dat ω 0) (S ω) b (H4 / 2)) → ∀ g : ℝ, 0 ≤ g →
      (∀ ω j, j < τ ω → L.t j - L.t 0 ≤ g) →
      JointFailureBound (gridMeasure Q.P) (gridPast L.k₀)
        (B ∩ {ω | ∃ j < τ ω, let a := L.t j - L.t 0
          ¬ (KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a))) H4 ∧
            (1 ≤ a → KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a)))
              (2 * H4 / 5)))}) (Ce * (1 + g) * Real.exp (Ce * d - ce * H.u)))
    (hrels : listGram_Step Q.P L Cr Hs CHs) (hrel4 : listGram_Step Q.P L Cr H4 CH4)
    (hincr : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), L.k₀ + j < n → (L.st ω j).1 = true →
      (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) → ∀ ξ : Site l → ℂ,
      |Rq (L.dat ω (j + 1)) ξ - Rq (L.dat ω j) ξ| ≤ L.γ * Rq (L.dat ω j) ξ)
    (hdt : ∀ j < L.nT, 0 ≤ L.t (j + 1) - L.t j ∧ L.t (j + 1) - L.t j ≤ 1)
    (Kmax : ℕ) (hlen : ∀ s ∈ K.rule.fam H l, 1 ≤ s.1 ∧ s.1 ≤ Kmax)
    (hKu : (Kmax : ℝ) ≤ H.u) (hκ1 : 0 ≤ K.rule.κ)
    (hcard : Real.log H.u + 12 * H.T + K.rule.κ * (κ + 4) * Kmax * Real.log H.u ≤ a₀ * H.u)
    (hdim : (Kmax : ℝ) ≤ a₀ * H.u) (hcsr : (A₀ + 8) * H.T ≤ csr * H.u)
    (hpeN : (A₀ + 20) * H.T + K.rule.κ * (κ + 4) * Kmax * Real.log H.u + Ce * Kmax +
      Real.log Ce + Real.log (1 + physTime Q.g H.h (Q.nd (m + 1))) + Real.log H.u ≤ ce * H.u)
    (hfreeN : (A₀ + 20) * H.T + Real.log 4 ≤ H.u)
    (hC' : C' = 4 * (8 * CHs + 9) * (1 + (K.rule.κ * (κ + 4) + CD + 6)) + 1)
    (hCD : CD = Cr + 2 * CHs + 2) (hCL : 2 * (C' + CD + 3) ≤ K.CL)
    {η : ℝ} (hη : η * (CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * (K.CL * (m + 1)) + 400) +
      4 * C' + 1) = 1)
    (ht1 : 1 ≤ η * physTime Q.g H.h (Q.nd (m + 1)))
    (htm : physTime Q.g H.h (Q.nd m) ≤ η * physTime Q.g H.h (Q.nd (m + 1)))
    (hfK : 1 + Real.log H.u + √(physTime Q.g H.h (Q.nd (m + 1))) +
      physTime Q.g H.h (Q.nd (m + 1)) / √H.u +
      physTime Q.g H.h (Q.nd (m + 1)) * Kmax / H.u ≤ η * physTime Q.g H.h (Q.nd (m + 1))) :
    gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧
        ¬ Q.GramAt K H (K.CL * (m + 3 / 2)) m (Q.nd (m + 1)) ω}) ≤ failUnit (A₀ + 1) H := by
  classical
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  obtain ⟨t, ht⟩ : ∃ t, t = physTime Q.g H.h (Q.nd (m + 1)) := ⟨_, rfl⟩
  obtain ⟨tm, htmdef⟩ : ∃ tm, tm = physTime Q.g H.h (Q.nd m) := ⟨_, rfl⟩
  rw [← ht] at hpeN ht1 htm hfK
  rw [← htmdef] at htm
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hlu : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  have hT0 : 0 ≤ H.T := by linarith
  have hLA : L.A = Q.Reach K H m := hL.event
  have hk₀ : L.k₀ = Q.nd m := hL.nodes.2.1
  have hg : L.g = Q.g := hL.nodes.1
  have hstop : L.k₀ + L.nT = Q.nd (m + 1) := by
    rw [hL.nodes.2.2, AsmPath.stop, ite_eq_left hm]
  have hγ : L.γ = 1 / H.u := hL.data.1
  have hγ0 : 0 < L.γ := by rw [hγ]; exact one_div_pos.2 hu0
  have huS : L.uSize = H.u := by rw [Leg.uSize, hγ, one_div_one_div]
  have hLt : ∀ j, L.t j = gridTime Q.g (Q.nd m + j) := fun j => by
    rw [← hg, ← hk₀]; rfl
  have htT : L.t L.nT - L.t 0 = t - tm := by
    rw [hLt, hLt, Nat.add_zero, ← hk₀, hstop, ht, htmdef, ← hk₀]
    unfold physTime; ring
  have htm0 : 0 ≤ tm := by
    have h1 := hrest.late
    rw [huS, ← htmdef] at h1
    linarith
  have hC'0 : 1 ≤ C' := by
    have h1 := mul_nonneg hκ1 (show (0 : ℝ) ≤ κ + 4 by linarith)
    have h2 := mul_nonneg (show (0 : ℝ) ≤ 4 * (8 * CHs + 9) by linarith)
      (show (0 : ℝ) ≤ 1 + (K.rule.κ * (κ + 4) + CD + 6) by rw [hCD]; linarith)
    linarith
  have hCD0 : 0 ≤ CD := by rw [hCD]; linarith
  have hCL0 : 0 ≤ K.CL := by linarith
  have hCL1 : 0 ≤ K.CL * (m + 1) := mul_nonneg hCL0 (by positivity)
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * (K.CL * (m + 1)) + 400)
      + 4 * C' + 1 := ⟨_, rfl⟩
  rw [← hM0] at hη
  have hCHM : 0 ≤ CH4 * (200 * Cκ + 100 * (C' + CD) + 100 * (K.CL * (m + 1)) + 400) :=
    mul_nonneg hCH4 (by linarith)
  have hM01 : 1 ≤ M0 := by linarith
  have hη0 : 0 < η := by
    by_contra h
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (show 0 ≤ M0 by linarith)
    linarith
  have hη1 : η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hM01 hη0.le
    linarith
  have ht0 : 0 < t := by
    by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hη0.le (not_lt.1 h)
    linarith
  -- the sizes of the lists
  set f : ℕ → ℝ := fun k => 1 + Real.log H.u + √t + t / √H.u + t * k / H.u with hf
  have hsq0 : 0 ≤ t / √H.u := div_nonneg ht0.le (Real.sqrt_nonneg _)
  have hfk0 : ∀ k : ℕ, 0 ≤ t * k / H.u := fun k =>
    div_nonneg (mul_nonneg ht0.le (Nat.cast_nonneg _)) hu0.le
  have hf1 : ∀ k, 1 ≤ f k := fun k => by
    have := Real.sqrt_nonneg t
    have := hfk0 k
    simp only [hf]; linarith
  have hfu : ∀ k, Real.log H.u ≤ f k := fun k => by
    have := Real.sqrt_nonneg t
    have := hfk0 k
    simp only [hf]; linarith
  have hft : ∀ k, √t ≤ f k := fun k => by
    have := hfk0 k
    simp only [hf]; linarith
  have hfk : ∀ k : ℕ, t * k / H.u ≤ f k := fun k => by
    have := Real.sqrt_nonneg t
    simp only [hf]; linarith
  have hfmono : ∀ k ≤ Kmax, f k ≤ η * t := fun k hk => by
    refine le_trans ?_ hfK
    have h1 : t * k / H.u ≤ t * Kmax / H.u := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) ht0.le) hu0.le
    simp only [hf]; linarith
  let X : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (Q.dm s.1)) ℝ :=
    fun s ω => s.2 * Q.V s ω
  obtain ⟨Tk, hTkm, hTkc, hprot'⟩ := listGram_prot Q K H m hQ hκ hW hu3 Kmax hlen
  obtain ⟨T, hT⟩ : ∃ T : Finset (ListIx l), T = (Finset.Icc 1 Kmax).biUnion Tk := ⟨_, rfl⟩
  have hTm : ∀ s ∈ T, s ∈ K.rule.fam H l ∧ 1 ≤ s.1 ∧ s.1 ≤ Kmax := by
    intro s hs
    rw [hT, Finset.mem_biUnion] at hs
    obtain ⟨k, hk, hsk⟩ := hs
    obtain ⟨h1, h2⟩ := hTkm k s hsk
    rw [Finset.mem_Icc] at hk
    exact ⟨h1, h2 ▸ hk.1, h2 ▸ hk.2⟩
  have hprot : ∀ (ω : GridSpace (Site l) n Ωs) (s : ListIx l), Q.Prot K H m ω s → s ∈ T :=
    fun ω s hs => hT ▸ hprot' ω s hs
  -- the frames
  have hnd : ∀ j ≤ lastLevel + 1, Q.nd 0 ≤ Q.nd j := by
    intro j
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (hQ.nodes.2.1 j (by omega)).le
  have hXm : ∀ s : ListIx l, Measurable[gridPast L.k₀] (X s) := by
    intro s
    have h1 : Measurable[gridPast L.k₀] (Q.V s) :=
      (hQ.frames.1 s).mono (gridPast_mono (hk₀ ▸ hnd m (by omega))) le_rfl
    refine (AsmPath.meas_matrix _).2 fun x i => ?_
    change Measurable[gridPast L.k₀] fun ω => ∑ j, s.2 x j * Q.V s ω j i
    exact Finset.measurable_sum _ fun j _ =>
      (((AsmPath.meas_matrix _).1 h1) j i).const_mul _
  have horth : ∀ ω, ∀ s ∈ T, (Q.V s ω)ᵀ * Q.V s ω = 1 := fun ω s hs =>
    hQ.frames.2.1 ω s (hTm s hs).1
  have hdm : ∀ s ∈ T, Q.dm s.1 ≤ s.1 := fun s hs => (hQ.frames.2.2 s.1 (hTm s hs).2.1).1
  -- one set for every list
  have hone : ∀ s : ListIx l, ∃ B : Set (GridSpace (Site l) n Ωs), s ∈ T →
      gridMeasure Q.P B ≤ ENNReal.ofReal (Ce * (1 + t) * Real.exp (Ce * Q.dm s.1 - ce * H.u)) +
        ENNReal.ofReal (4 * (60 * Real.exp ((C' + CD) * f s.1)) ^ Q.dm s.1 *
          Real.exp (-(C' * f s.1) ^ 2 * H.u / (2 * (8 * CHs + 9) * t))) ∧
      ∀ ω ∈ L.A, ω ∉ B → τ ω = L.nT →
        (∀ i < L.nT, RestrAt (L.dat ω i) (respKap Cκ (1 / 100) tm (L.el i)) 0 (fun _ => C0)
          (X s ω)) →
        (∀ θ : Fin (Q.dm s.1) → ℝ,
          Real.exp (-(K.CL * (m + 1) * f s.1)) * ∑ j, θ j ^ 2 ≤
              Rq (L.dat ω 0) (colVec (X s ω) θ) ∧
            √(Fq (L.dat ω 0) (colVec (X s ω) θ)) ≤ K.C4 m * Rq (L.dat ω 0) (colVec (X s ω) θ)) →
        (∀ θ : Fin (Q.dm s.1) → ℝ, l2sq (colVec (X s ω) θ) ≤ s.1 * ∑ j, θ j ^ 2) →
        ∀ θ : Fin (Q.dm s.1) → ℝ,
          Real.exp (-((C' + CD) * f s.1 + 3)) * Rq (L.dat ω 0) (colVec (X s ω) θ) ≤
            Rq (L.dat ω L.nT) (colVec (X s ω) θ) := by
    intro s
    by_cases hs : s ∈ T
    swap
    · exact ⟨∅, fun h => (hs h).elim⟩
    obtain ⟨-, hs1, hsK⟩ := hTm s hs
    have hsq : √t ≤ f s.1 := hft s.1
    obtain ⟨B, hB⟩ := listGram_one Q.P L (X s) (hXm s) hRH hnT hAm τ hτa hτle hγ (by linarith)
      (by linarith) (C0 := C0) (Cκ := Cκ) (Cr := Cr) (CHs := CHs) (CH4 := CH4) (Hs := Hs)
      (H4 := H4) (Ce := Ce) (ce := ce) (C' := C') (CD := CD) (c4 := K.C4 m) (CLm := K.CL * (m + 1))
      (tm := tm) (t := t) (f := f s.1) (k := s.1) (η := η) hC0 hCκ hCr hCHs hCH4 hHs hH4 hpe
      hrels hrel4 hincr hdt htT htm0 ht0 hC'0 hCD hCL1 (hM0 ▸ hη) hη0 ht1 htm (hfmono s.1 hsK)
      (hf1 s.1) (by
        have := Real.sqrt_nonneg t
        have := hfk0 s.1
        simp only [hf]; linarith) hs1
    exact ⟨B, fun _ => hB⟩
  choose Bs hBs using hone
  -- the restrictions of all lists at once
  obtain ⟨Br, hBr⟩ : ∃ Br, Br = L.A ∩ {ω | KernelStart (L.dat ω 0) K.CG tm
      (-(2 * Real.log H.h)) ∧ ∃ v : Fin T.card,
        ∑ i, (∑ y, |X (T.equivFin.symm v).val ω y i|) ^ 2 ≤ H.u ^ 2 ∧
        ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ¬ RestrAt (L.dat ω j)
          (respKap Cκ (1 / 100) tm (L.el j)) 0 (fun _ => C0) (X (T.equivFin.symm v).val ω)} :=
    ⟨_, rfl⟩
  have hTcard : (T.card : ℝ) ≤ Real.exp (a₀ * H.u) := by
    rw [hT]
    exact listGram_card Tk hTkc hu1 (mul_nonneg hκ1 (by linarith)) hKu hcard
  have hBrm : gridMeasure Q.P Br ≤ ENNReal.ofReal (Real.exp (-(csr * H.u))) := by
    rw [hBr, htmdef]
    refine hresp T.card (fun v => Q.dm (T.equivFin.symm v).val.1)
      (fun v => X (T.equivFin.symm v).val) hTcard (fun v => ?_) (fun v => hXm _)
    have h1 := (T.equivFin.symm v).property
    refine le_trans ?_ hdim
    exact_mod_cast (hdm _ h1).trans (hTm _ h1).2.2
  -- the three failures
  obtain ⟨Bl, hBl⟩ : ∃ Bl, Bl = L.A ∩ {ω | ∃ j ≤ L.nT,
      ¬ RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j} := ⟨_, rfl⟩
  have hsub : Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧
      ¬ Q.GramAt K H (K.CL * (m + 3 / 2)) m (Q.nd (m + 1)) ω} ⊆
      Bl ∪ Br ∪ ⋃ s ∈ T, Bs s := by
    rintro ω ⟨hreach, hleft, hnot⟩
    by_contra hbad
    simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hbad
    obtain ⟨⟨hnl, hnr⟩, hns⟩ := hbad
    have hωA : ω ∈ L.A := hLA ▸ hreach
    have hgood : ∀ j ≤ L.nT, RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j := by
      intro j hj
      by_contra h
      exact hnl (hBl ▸ ⟨hωA, j, hj, h⟩)
    obtain ⟨hτω, halive⟩ := hτgood ω hgood
    apply hnot
    intro s hs θ
    have hsT := hprot ω s hs
    have hrec := hreach m le_rfl
    have hz₀ : L.z₀ ω = nativeX L.g L.γ Q.n₀ L.k₀ ω := by
      rw [hL.state, hg, hk₀, hγ, nodePt]
    have hfirst : L.dat ω 0 =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m) ω := by
      have h1 : (L.st ω 0).2 = L.z₀ ω := by rw [Run.st, frozenSeq]
      rw [Run.dat, h1, hz₀, hL.data.2.1, hL.data.2.2, hγ, hLt, Nat.add_zero, hg, hk₀, nodeSt,
        nodePt]
    have hsec : (L.st ω L.nT).2 = nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω := by
      rw [nativeX_state L (n₀ := Q.n₀) hnT hz₀ (halive _ le_rfl), hg, hγ, hstop]
    have hlast : L.dat ω L.nT =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd (m + 1)) ω := by
      rw [Run.dat, hsec, hL.data.2.1, hL.data.2.2, hγ, hLt, ← hk₀, hstop, nodeSt, nodePt]
    have hsym : RealSym (Q.op K H m ω) := by
      have h1 := hRH.2.1.2 ω
      rwa [show L.toRun.H0 ω = Q.op K H m ω from congrFun hL.data.2.2 ω] at h1
    have hγu : (0 : ℝ) < 1 / H.u := one_div_pos.2 hu0
    have hroot0 : (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd m) ω, gridTime Q.g (Q.nd m)) ∈
        rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u) := hrec.start.state.root
    have hroot1 : (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω, gridTime Q.g (Q.nd (m + 1))) ∈
        rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u) := hleft.root
    have hW0 : ∀ (s' : ListIx l) (θ' : Fin (Q.dm s'.1) → ℝ),
        θ' ⬝ᵥ (srcGram (L.dat ω 0) (X s' ω) *ᵥ θ') = Rq (L.dat ω 0) (colVec (X s' ω) θ') := by
      intro s' θ'
      rw [hfirst]
      exact listGram_ward hsym hγu hroot0 (X s' ω) θ'
    have hstart : ∀ θ' : Fin (Q.dm s.1) → ℝ,
        Real.exp (-(K.CL * (m + 1) * f s.1)) * ∑ j, θ' j ^ 2 ≤
            Rq (L.dat ω 0) (colVec (X s ω) θ') ∧
          √(Fq (L.dat ω 0) (colVec (X s ω) θ')) ≤ K.C4 m * Rq (L.dat ω 0) (colVec (X s ω) θ') := by
      intro θ'
      have h1 := hrec.lists s hs θ'
      have hX : X s ω = s.2 * Q.V s ω := rfl
      rw [← hfirst, ← hX, hW0] at h1
      refine ⟨le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h1.1, h1.2⟩
      have h2 : physTime Q.g H.h (Q.nd m) = tm := htmdef.symm
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ hCL1
      have htmt : tm ≤ t := htm.trans (mul_le_of_le_one_left ht0.le hη1)
      have h3 : √tm ≤ √t := Real.sqrt_le_sqrt htmt
      have h4 : tm / √H.u ≤ t / √H.u := div_le_div_of_nonneg_right htmt (Real.sqrt_nonneg _)
      have h5 : tm * s.1 / H.u ≤ t * s.1 / H.u := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right htmt (Nat.cast_nonneg _)) hu0.le
      simp only [hf]; linarith
    have hcol : ∀ θ' : Fin (Q.dm s.1) → ℝ, l2sq (colVec (X s ω) θ') ≤ s.1 * ∑ j, θ' j ^ 2 := by
      intro θ'
      have h1 := hW.cols s (hTm s hsT).1
      exact listGram_col h1.1 h1.2.1 (horth ω s hsT) θ'
    have hrestr : ∀ i < L.nT, RestrAt (L.dat ω i) (respKap Cκ (1 / 100) tm (L.el i)) 0
        (fun _ => C0) (X s ω) := by
      intro i hi
      by_contra h
      apply hnr
      rw [hBr]
      have hker : KernelStart (L.dat ω 0) K.CG tm (-(2 * Real.log H.h)) := by
        rw [hfirst, htmdef]; exact hrec.start.kernel
      refine ⟨hωA, hker, T.equivFin ⟨s, hsT⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
      refine ⟨?_, i, hτω ▸ hi.le, halive i hi.le, h⟩
      refine (list_first (hW.cols s (hTm s hsT).1) (horth ω s hsT)).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ?_ hKu) 2)
      exact_mod_cast (hTm s hsT).2.2
    have hfin' := (hBs s hsT).2 ω hωA (hns s hsT) hτω hrestr hstart hcol θ
    have h1 := hW0 s θ
    have h2 : θ ⬝ᵥ (srcGram (L.dat ω L.nT) (s.2 * Q.V s ω) *ᵥ θ) =
        Rq (L.dat ω L.nT) (colVec (X s ω) θ) := by
      rw [hlast]
      exact listGram_ward hsym hγu hroot1 (X s ω) θ
    rw [← hlast, h2, ← ht]
    refine le_trans ?_ hfin'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hstart θ).1 (Real.exp_pos _).le)
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : 1 + Real.log H.u + √t + t / √H.u + t * s.1 / H.u = f s.1 := rfl
    rw [h3]
    have h4 : (C' + CD + 3) * f s.1 ≤ K.CL / 2 * f s.1 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [hf1 s.1])
    have h5 := hf1 s.1
    have h6 : K.CL * (m + 3 / 2) * f s.1 = K.CL * (m + 1) * f s.1 + K.CL / 2 * f s.1 := by ring
    have h7 : (C' + CD + 3) * f s.1 = (C' + CD) * f s.1 + 3 * f s.1 := by ring
    linarith
  -- the measures
  have hunit : 0 ≤ Real.exp (-((A₀ + 8) * H.T)) := (Real.exp_pos _).le
  have hPl : gridMeasure Q.P Bl ≤ ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T))) := by
    rw [hBl]
    refine hlegbad.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    exact mul_le_mul_of_nonneg_right hD hT0
  have hPr : gridMeasure Q.P Br ≤ ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T))) :=
    hBrm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hcsr)))
  have hPs : gridMeasure Q.P (⋃ s ∈ T, Bs s) ≤
      ENNReal.ofReal (2 * Real.exp (-((A₀ + 8) * H.T))) := by
    have e1 : (⋃ s ∈ T, Bs s) = ⋃ k ∈ Finset.Icc 1 Kmax, ⋃ s ∈ Tk k, Bs s := by
      rw [hT, Finset.set_biUnion_biUnion]
    have hk : ∀ k ∈ Finset.Icc 1 Kmax, gridMeasure Q.P (⋃ s ∈ Tk k, Bs s) ≤
        ENNReal.ofReal (2 * Real.exp (-((A₀ + 8) * H.T) - Real.log H.u)) := by
      intro k hk
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.1 hk
      obtain ⟨rpe, hrpe⟩ : ∃ r, r = Ce * (1 + t) * Real.exp (Ce * (min k (Q.dm k)) - ce * H.u) :=
        ⟨_, rfl⟩
      obtain ⟨fr, hfr⟩ : ∃ r, r = 4 * (60 * Real.exp ((C' + CD) * f k)) ^ (Q.dm k) *
          Real.exp (-(C' * f k) ^ 2 * H.u / (2 * (8 * CHs + 9) * t)) := ⟨_, rfl⟩
      have hdk : Q.dm k ≤ k := (hQ.frames.2.2 k hk1).1
      have hrpe0 : 0 ≤ rpe := by
        rw [hrpe]
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
      have hfr0 : 0 ≤ fr := by rw [hfr]; positivity
      have h1 : ∀ s ∈ Tk k, gridMeasure Q.P (Bs s) ≤ ENNReal.ofReal (rpe + fr) := by
        intro s hs
        have hsT : s ∈ T := by rw [hT]; exact Finset.mem_biUnion.2 ⟨k, hk, hs⟩
        have h2 := (hBs s hsT).1
        have h3 := (hTkm k s hs).2
        subst h3
        rw [ENNReal.ofReal_add hrpe0 hfr0, hrpe, hfr, Nat.min_eq_right hdk]
        exact h2
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (hTkc k) (add_nonneg hrpe0 hfr0)).trans ?_
      rw [hrpe, hfr, Nat.min_eq_right hdk]
      have hkc : (k : ℝ) ≤ Kmax := by exact_mod_cast hkK
      refine listGram_count (A₀ := A₀) (K1 := K.rule.κ * (κ + 4)) (CD := CD) (CHs := CHs) (Ce := Ce)
        (ce := ce) (k := k) (d := Q.dm k) (f := f k) hu1 ht0 (hf1 k) (hfu k) (hft k) (hfk k)
        hk1 hdk (mul_nonneg hκ1 (by linarith)) hCD0 hCHs hCe hC' ?_ hfreeN
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkc
        (mul_nonneg hκ1 (show (0 : ℝ) ≤ κ + 4 by linarith))) hlu
      have h5 := mul_le_mul_of_nonneg_left hkc (show (0 : ℝ) ≤ Ce by linarith)
      linarith
    rw [e1]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hk).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.add_sub_cancel]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (Kmax : ℝ) * Real.exp (-Real.log H.u) ≤ 1 := by
      rw [Real.exp_neg, Real.exp_log hu0, ← div_eq_mul_inv, div_le_one hu0]; exact hKu
    have h3 : Real.exp (-((A₀ + 8) * H.T) - Real.log H.u) =
        Real.exp (-((A₀ + 8) * H.T)) * Real.exp (-Real.log H.u) := by
      rw [← Real.exp_add]; ring_nf
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Real.exp (-((A₀ + 8) * H.T)) by
      positivity)
    rw [h3]
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add hPl hPr)) hPs).trans ?_))
  rw [← ENNReal.ofReal_add hunit hunit, ← ENNReal.ofReal_add (add_nonneg hunit hunit)
    (mul_nonneg two_pos.le hunit)]
  unfold failUnit
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-((A₀ + 1 + 5) * H.T)) =
      Real.exp (-((A₀ + 8) * H.T)) * Real.exp (2 * H.T) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (4 : ℝ) ≤ Real.exp (2 * H.T) := by
    have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have h5 := pow_le_pow_left₀ (by norm_num) h3 2
    have h6 : Real.exp 2 ≤ Real.exp (2 * H.T) := Real.exp_le_exp.2 (by linarith)
    linarith
  rw [h1]
  have h7 := mul_le_mul_of_nonneg_left h2 hunit
  linarith

/-- Below finitely many positive bounds there is a positive number. -/
theorem listGram_small (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m < N, 0 < f m) :
    ∃ c : ℝ, 0 < c ∧ ∀ m < N, c ≤ f m := by
  induction N with
  | zero => exact ⟨1, one_pos, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih fun m hm => hf m (Nat.lt_succ_of_lt hm)
    refine ⟨min c (f N), lt_min hc (hf N (Nat.lt_succ_self N)), fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | h1
    · exact (min_le_left _ _).trans (h m h1)
    · rw [h1]; exact min_le_right _ _

/-- The sizes of §43.2 [sub:joint-2] for `u` large: the lengths of the lists are `o(u/log u)`, and
`log u = o(i)`. -/
theorem listGram_growth {κ' δ : ℝ} (hκ : 0 ≤ κ') (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop,
      (⌊κ' * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ : ℝ) * Real.log u ≤ δ * u ∧
      (⌊κ' * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ : ℝ) ≤ δ * u ∧
      Real.log u ≤ δ * u ∧ Real.log u ≤ δ * insertTime u ∧ M ≤ insertTime u ∧ M ≤ δ * u ∧
      1 ≤ Real.log u ∧ 1 ≤ u := by
  have hf : (0 : ℝ) < 3 * fineExp := by norm_num [fineExp]
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 4 / 1000000 by norm_num)).def
    (show 0 < δ / (κ' + 1) by positivity)
  have h2 := (isLittleO_log_rpow_atTop hf).def hδ
  have h3 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).def hδ
  have h4 := (tendsto_rpow_atTop hf).eventually_ge_atTop M
  filter_upwards [h1, h2, h3, h4, Filter.eventually_ge_atTop (Real.exp 1),
    Filter.eventually_ge_atTop (M / δ)] with u g1 g2 g3 g4 g5 g6
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans g5
  have hu0 : 0 < u := by linarith
  have hl1 : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  have hl0 : 0 ≤ Real.log u := by linarith
  have habs : ∀ {r c : ℝ}, ‖Real.log u‖ ≤ c * ‖u ^ r‖ → Real.log u ≤ c * u ^ r := by
    intro r c h
    rwa [Real.norm_of_nonneg hl0, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at h
  have e1 := habs g1
  have e2 := habs g2
  have e3 := habs g3
  rw [Real.rpow_one] at e3
  have hKlog : (⌊κ' * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ : ℝ) * Real.log u ≤ δ * u := by
    have hs : scaleD u ^ (-(4 / 100) : ℝ) = u ^ (-(4 / 1000000) : ℝ) := by
      rw [scaleD, ← Real.rpow_mul hu0.le]; norm_num
    have h5 : (⌊κ' * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ : ℝ) ≤
        κ' * u * u ^ (-(4 / 1000000) : ℝ) := by
      rw [hs]
      exact Nat.floor_le (mul_nonneg (mul_nonneg hκ hu0.le) (Real.rpow_nonneg hu0.le _))
    refine (mul_le_mul h5 e1 hl0 (mul_nonneg (mul_nonneg hκ hu0.le)
      (Real.rpow_nonneg hu0.le _))).trans ?_
    have h6 : u ^ (-(4 / 1000000) : ℝ) * u ^ (4 / 1000000 : ℝ) = 1 := by
      rw [← Real.rpow_add hu0]; norm_num
    have h7 : κ' * u * u ^ (-(4 / 1000000) : ℝ) * (δ / (κ' + 1) * u ^ (4 / 1000000 : ℝ)) =
        (κ' * (δ / (κ' + 1))) * u * (u ^ (-(4 / 1000000) : ℝ) * u ^ (4 / 1000000 : ℝ)) := by ring
    rw [h7, h6, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hKlog, (le_mul_of_one_le_right (Nat.cast_nonneg _) hl1).trans hKlog, e3, e2, g4, ?_,
    hl1, hu1⟩
  rw [div_le_iff₀ hδ, mul_comm] at g6
  exact g6

/-- The times of the stages, (31.3) [eq:R3]: each stage starts before a small fraction of the next
one, and every stage after `s_w` starts after the time `i`. -/
theorem listGram_times {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ (t τ : ℕ → ℝ), t 0 = 60 * Real.log u →
      insertTime u ≤ t 1 → t 1 ≤ insertTime u + 1 → RoundedTimes u τ →
      (∀ r, 1 ≤ r → r ≤ lastLevel → t (r + 1) = τ r) →
      ∀ m ≤ lastLevel, insertTime u ≤ t (m + 1) ∧ t m ≤ η * t (m + 1) := by
  obtain ⟨u₀, h⟩ := scaleOrder_eventually 0 (show 0 < η / 4 by positivity)
  have hf : (0 : ℝ) < 3 * fineExp := by norm_num [fineExp]
  have hg : (0 : ℝ) < 13 / 100000 - 3 * fineExp := by norm_num [fineExp]
  filter_upwards [Filter.eventually_ge_atTop u₀, Filter.eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hg).eventually_ge_atTop (2 / η),
    (tendsto_rpow_atTop hf).eventually_ge_atTop (2 / η)] with u h1 h2 h3 h4
  intro t τ ht0 ht1 ht1' hτ htτ m hm
  have hO := h u h1
  have hu0 : 0 < u := by linarith
  have hD : 0 < scaleD u := Real.rpow_pos_of_pos hu0 _
  have hord1 : ordScale u 1 = u ^ (13 / 100000 : ℝ) := by
    rw [ordScale, scaleD, ← Real.rpow_mul hu0.le]; norm_num
  have hord : insertTime u ≤ ordScale u 1 := by
    rw [hord1]
    exact Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
  have hins0 : 0 ≤ insertTime u := Real.rpow_nonneg hu0.le _
  have h1i : 2 ≤ η * insertTime u := by
    rw [div_le_iff₀ hη, mul_comm] at h4
    exact h4
  -- `insertTime u + 1` is small against the first ordinary time
  have hbig : insertTime u + 1 ≤ η * ordScale u 1 := by
    have h5 : ordScale u 1 = u ^ (13 / 100000 - 3 * fineExp) * insertTime u := by
      rw [hord1, insertTime, ← Real.rpow_add hu0]; congr 1; ring
    have h6 : 2 * insertTime u ≤ η * ordScale u 1 := by
      have h7 : 2 ≤ η * u ^ (13 / 100000 - 3 * fineExp) := by
        rw [div_le_iff₀ hη, mul_comm] at h3
        exact h3
      have h8 := mul_le_mul_of_nonneg_right h7 hins0
      rw [h5]; linarith
    have h9 : 1 ≤ insertTime u := by
      have h10 := mul_le_mul_of_nonneg_right hη1 hins0
      linarith
    linarith
  have hpos : ∀ n, 0 ≤ levelScale u n := by
    intro n
    unfold levelScale lateScale ordScale
    split_ifs
    · exact Real.rpow_nonneg hD.le _
    · exact mul_nonneg (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hD.le _)
  have hstep : ∀ n, 1 ≤ n → n < lastLevel → levelScale u n ≤ η / 4 * levelScale u (n + 1) := by
    intro n hn1 hn
    unfold levelScale
    rcases lt_trichotomy n numOrd with hlt | heq | hgt
    · have h5 := hO.ord_step n hn1 hlt.le
      rw [pow_zero, one_mul, nextScale, ite_eq_left hlt] at h5
      rwa [ite_eq_left hlt.le, ite_eq_left (show n + 1 ≤ numOrd from hlt)]
    · have h5 := hO.ord_step n hn1 heq.le
      rw [pow_zero, one_mul, nextScale, ite_eq_right (by omega)] at h5
      rw [ite_eq_left heq.le, ite_eq_right (show ¬ n + 1 ≤ numOrd by omega),
        show n + 1 - numOrd = 1 by omega]
      exact h5
    · have hlast : lastLevel = numOrd + numLate := rfl
      have h5 := hO.late_step (n - numOrd) (by omega)
      rw [pow_zero, one_mul] at h5
      rwa [ite_eq_right (show ¬ n ≤ numOrd by omega), ite_eq_right (show ¬ n + 1 ≤ numOrd by omega),
        show n + 1 - numOrd = n - numOrd + 1 by omega]
  have hη4 : η / 4 ≤ 1 := by linarith
  have hmono : ∀ n, 1 ≤ n → n ≤ lastLevel → ordScale u 1 ≤ levelScale u n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      have h5 : (1 : ℕ) ≤ numOrd := by unfold numOrd; omega
      rw [levelScale, ite_eq_left h5]
    | succ n hn ih =>
      intro hn'
      refine (ih (by omega)).trans ((hstep n hn (by omega)).trans ?_)
      exact mul_le_of_le_one_left (hpos _) hη4
  have hnext : ∀ n, 1 ≤ n → n ≤ lastLevel → levelScale u n ≤ t (n + 1) := by
    intro n hn hn'
    rw [htτ n hn hn']
    exact (hτ n).1
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    refine ⟨ht1, ?_⟩
    have h5 := hO.warm_insert
    rw [pow_zero, one_mul, warmEnd] at h5
    rw [ht0]
    have h6 := mul_le_mul_of_nonneg_left ht1 hη.le
    have h7 : η / 4 * insertTime u ≤ η * insertTime u :=
      mul_le_mul_of_nonneg_right (by linarith) hins0
    linarith
  have h5 : ordScale u 1 ≤ t (m + 1) := (hmono m h0 hm).trans (hnext m h0 hm)
  refine ⟨hord.trans h5, ?_⟩
  rcases Nat.lt_or_ge m 2 with h6 | h6
  · obtain rfl : m = 1 := by omega
    exact ht1'.trans (hbig.trans (mul_le_mul_of_nonneg_left h5 hη.le))
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have h7 : t (n + 1) ≤ levelScale u n + 1 := by
    rw [htτ n hn1 (by omega)]
    exact (hτ n).2
  have h8 := hstep n hn1 (by omega)
  have h9 := hmono (n + 1) h0 hm
  have h10 : levelScale u (n + 1) ≤ t (n + 1 + 1) := hnext (n + 1) h0 hm
  have h11 : 2 ≤ η * levelScale u (n + 1) :=
    h1i.trans (mul_le_mul_of_nonneg_left (hord.trans h9) hη.le)
  have h12 := mul_le_mul_of_nonneg_left h10 hη.le
  linarith

/-- The sizes that `u` large gives on one leg, §43.2 [sub:joint-2], with `Kx` the bound of the
lengths of the lists. -/
def listGram_Large (K1 a₀ ce Ce J A₀ M0 γ1 γ2 γ3 u : ℝ) (Kx : ℕ) : Prop :=
  3 ≤ u ∧ 1 / γ1 ≤ u ∧ 1 / γ2 ≤ u ∧ 1 / γ3 ≤ u ∧ (Kx : ℝ) ≤ u ∧
    Real.log u + K1 * Kx * Real.log u ≤ a₀ * u / 2 ∧ (Kx : ℝ) ≤ a₀ * u ∧
    K1 * Kx * Real.log u + Ce * Kx + Real.log Ce + Real.log (1 + (11 + 2 * J) * u) +
      Real.log u ≤ ce * u / 2 ∧
    (A₀ + 30) * Real.log 4 ≤ 10 * u ∧ M0 ≤ insertTime u ∧ 8 * M0 * Real.log u ≤ insertTime u ∧
    16 * M0 ^ 2 ≤ insertTime u ∧ 16 * M0 ^ 2 ≤ u ∧ 4 * M0 * Kx ≤ u ∧ 1 ≤ Real.log u

private theorem listGram_large {κ' K1 a₀ ce Ce J A₀ M0 γ1 γ2 γ3 : ℝ} (hκ' : 0 ≤ κ') (hK1 : 0 ≤ K1)
    (ha₀ : 0 < a₀) (hce : 0 < ce) (hCe : 1 ≤ Ce) (hJ : 1 ≤ J) (hM : 1 ≤ M0) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ Kx : ℕ, Kx = ⌊κ' * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ →
      listGram_Large K1 a₀ ce Ce J A₀ M0 γ1 γ2 γ3 u Kx := by
  have hM00 : 0 < M0 := by linarith
  have hJ0 : (0 : ℝ) < 11 + 2 * J := by linarith
  have G1 := listGram_growth hκ' (show 0 < a₀ / (4 * (1 + K1)) by positivity) 0
  have G2 := listGram_growth hκ' (show 0 < ce / (10 * (1 + K1 + Ce)) by positivity)
    (Real.log Ce + Real.log (12 + 2 * J))
  have G3 := listGram_growth hκ' (show 0 < 1 / (8 * M0) by positivity)
    (max (M0) (16 * M0 ^ 2))
  filter_upwards [G1, G2, G3, Filter.eventually_ge_atTop (3 : ℝ),
    Filter.eventually_ge_atTop (1 / γ1),
    Filter.eventually_ge_atTop (1 / γ2),
    Filter.eventually_ge_atTop (1 / γ3),
    Filter.eventually_ge_atTop (16 * M0 ^ 2),
    Filter.eventually_ge_atTop ((A₀ + 30) * Real.log 4)] with u g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hu0 : 0 < u := by linarith
  intro Kx hKx
  rw [← hKx] at g1 g2 g3
  obtain ⟨a1, a2, a3, -, -, -, a7, -⟩ := g1
  obtain ⟨b1, b2, b3, -, -, b6, -, -⟩ := g2
  obtain ⟨-, c2, -, c4', c5, -, -, -⟩ := g3
  have hK0 : (0 : ℝ) ≤ Kx := Nat.cast_nonneg _
  have hlu : 0 ≤ Real.log u := by linarith
  have hKu : (Kx : ℝ) ≤ u := by
    refine c2.trans (mul_le_of_le_one_left hu0.le ?_)
    rw [div_le_one (by positivity)]
    linarith
  have hsum1 : Real.log u + K1 * Kx * Real.log u ≤ a₀ * u / 2 := by
    have h1 := mul_le_mul_of_nonneg_left a1 hK1
    have h2 : (1 + K1) * (a₀ / (4 * (1 + K1)) * u) = a₀ * u / 4 := by
      have : (1 + K1) ≠ 0 := by positivity
      field_simp
    have h3 := mul_nonneg ha₀.le hu0.le
    linarith
  have hKa : (Kx : ℝ) ≤ a₀ * u := by
    refine a2.trans (mul_le_mul_of_nonneg_right (div_le_self ha₀.le (by linarith)) hu0.le)
  have hsum2 : K1 * Kx * Real.log u + Ce * Kx + Real.log Ce +
      Real.log (1 + (11 + 2 * J) * u) + Real.log u ≤ ce * u / 2 := by
    set δ := ce / (10 * (1 + K1 + Ce)) with hδ
    have hδ0 : 0 ≤ δ * u := by positivity
    have h10 : (1 + K1 + Ce) * (δ * u) = ce * u / 10 := by
      rw [hδ]
      have : (1 + K1 + Ce) ≠ 0 := by positivity
      field_simp
    have h1 := mul_le_mul_of_nonneg_left b1 hK1
    have h2 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ Ce by linarith)
    have h3 : Real.log (1 + (11 + 2 * J) * u) ≤ Real.log (12 + 2 * J) + Real.log u := by
      rw [← Real.log_mul (by linarith) hu0.ne']
      refine Real.log_le_log (by positivity) ?_
      nlinarith
    have h4 : 0 ≤ K1 * (δ * u) := mul_nonneg hK1 hδ0
    have h5 : 0 ≤ Ce * (δ * u) := mul_nonneg (by linarith) hδ0
    linarith
  have hins : 0 ≤ insertTime u := Real.rpow_nonneg hu0.le _
  have hMi : M0 ≤ insertTime u := (le_max_left _ _).trans c5
  have h16i : 16 * M0 ^ 2 ≤ insertTime u := (le_max_right _ _).trans c5
  have h8l : 8 * M0 * Real.log u ≤ insertTime u := by
    have h1 := mul_le_mul_of_nonneg_left c4' (show 0 ≤ 8 * M0 by positivity)
    have h2 : 8 * M0 * (1 / (8 * M0) * insertTime u) = insertTime u := by field_simp
    rwa [h2] at h1
  have h4K : 4 * M0 * Kx ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 4 * M0 by positivity)
    have h2 : 4 * M0 * (1 / (8 * M0) * u) = u / 2 := by field_simp; ring
    rw [h2] at h1
    linarith
  refine ⟨g4, g5, g6, g7, hKu, hsum1, hKa, hsum2, by linarith, hMi, h8l, h16i, g8, h4K, a7⟩

/-- **The Gram matrix of a protected list at the end of a leg**, (34.2) [eq:restr] and (34.3)
[eq:L16]: the path reaches the leg, its estimates hold at the left limit, and the bound `GramAt`
fails there, with probability at most `e^{−(A₀+6)T}`. The bound says that the logarithm of the Gram
matrix has fallen by at most `C(1 + t/√u + tk/u)`, for `t` the elapsed time and `k` the length of
the list. -/
theorem gram_on_path (A₀ J : ℝ) : LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ K H _ _ _ _ _ _ _ _ _ Q => ∀ m ≤ lastLevel,
      gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧
        ¬ Q.GramAt K H (K.CL * (m + 3 / 2)) m (Q.nd (m + 1)) ω}) ≤ failUnit (A₀ + 1) H := by
  intro hA hJ
  obtain ⟨CV, hCV⟩ := guard_const
  refine ⟨A₀ + 8, fun k => k + 300, fun D up hD hup a κ 𝒞 w ha hκ _ hw c₀ O₀ _ _ =>
    ⟨0, fun CG hCG => ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y _ _ hy => ?_⟩⟩⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨x₀, hx₀⟩ := hy 1 one_pos
  -- the constants of the legs before the errors
  have hyk : ∀ m ≤ lastLevel, 300 ≤ (y m).k := by
    intro m hm
    have h1 := (hx₀.1.2.2 m (by omega)).order
    rw [← hx₀.2.1 m]
    exact (Nat.le_add_left _ _).trans ((hup (x₀ (m + 1)).k).trans h1)
  have hstop : ∀ m ≤ lastLevel, (y m).S.gp.q = 1 / 8 ∧ (y m).S.k = (y m).k ∧
      (y m).S.Ok (y m).c.low := by
    intro m hm
    have h1 := (hx₀.1.2.1 m (by omega)).stop
    rw [← hx₀.2.1 m]
    exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  -- the sources
  choose! C0 Cκ a₀ csr εr hRpos AFr N0r hRm using fun m (hm : m ≤ lastLevel) =>
    listGram_sources CV CG hCG (y m) D hD0 m (hyk m hm) (hstop m hm).2.1 (hstop m hm).2.2
  -- the relative steps
  have hrel : ∀ m, m ≤ lastLevel → ∃ Cr H₀r : ℝ, 0 ≤ Cr ∧ ∀ Hb : ℝ, H₀r ≤ Hb →
      ∃ CH γ₀ : ℝ, (0 ≤ CH ∧ 0 < γ₀) ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (Ng : ℝ),
        Anderson2D.Unif.RunHyps L.toRun (y m).S.gp (y m).c.aH Ng N0 AF D → L.γ ≤ γ₀ →
        listGram_Step P L Cr Hb CH := by
    intro m hm
    obtain ⟨-, -, hS⟩ := hstop m hm
    obtain ⟨Cr, H₀r, hCr, -, h⟩ := Anderson2D.RLists.rel_step (y m).S.gp hS.guard
      (y m).c.aH D hD0
    refine ⟨Cr, H₀r, by linarith, fun Hb hHb => ?_⟩
    obtain ⟨CH, γ₀, hCH, hγ₀, AF0, h⟩ := h Hb hHb
    refine ⟨CH, γ₀, ⟨by linarith, hγ₀⟩, AF0, fun AF hAF => ?_⟩
    obtain ⟨N0, h⟩ := h AF hAF
    refine ⟨N0, fun l _ n Ωs _ P _ L Ng hRH hγ v j hv hv1 => ?_⟩
    have h1 := h l n Ωs P L.toRun Ng v 0 j hRH hγ (Nat.zero_le _)
      (by simpa only [Nat.add_zero] using hv) hv1
    filter_upwards [h1] with ω h2 h3
    exact ⟨(h2 h3).1, (h2 h3).2.1⟩
  choose! Cr H₀r hCr0 hrel' using hrel
  choose! CHf γf hCHγ AFs N0s hrelm using hrel'
  -- the path estimate
  have hpe : ∀ m, m ≤ lastLevel → ∃ H₀p : ℝ, ∀ Hb : ℝ, H₀p ≤ Hb → ∃ Ce ce γ₀ : ℝ,
      (1 ≤ Ce ∧ 0 < ce ∧ 0 < γ₀) ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (Ng : ℝ)
        (τ : GridSpace (Site l) n Ωs → ℕ),
        Anderson2D.Unif.RunHyps L.toRun (y m).S.gp (y m).c.aH Ng N0 AF D → L.γ ≤ γ₀ →
        L.IsStop τ → L.AliveBefore τ →
        ∀ (d : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ) (b : ℝ)
          (B : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast L.k₀] S → 0 < b →
          (∀ ω ∈ B, KeptBound (L.dat ω 0) (S ω) b (Hb / 2)) → ∀ g : ℝ, 0 ≤ g →
          (∀ ω j, j < τ ω → L.t j - L.t 0 ≤ g) →
          JointFailureBound (gridMeasure P) (gridPast L.k₀)
            (B ∩ {ω | ∃ j < τ ω, let a := L.t j - L.t 0
              ¬ (KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a))) Hb ∧
                (1 ≤ a → KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a)))
                  (2 * Hb / 5)))}) (Ce * (1 + g) * Real.exp (Ce * d - ce / L.γ)) := by
    intro m hm
    obtain ⟨-, -, hS⟩ := hstop m hm
    obtain ⟨H₀p, -, h⟩ := Anderson2D.RLists.path_est (y m).S.gp hS.guard (y m).c.aH D hD0
    refine ⟨H₀p, fun Hb hHb => ?_⟩
    obtain ⟨Ce, ce, γ₀, hCe, hce, hγ₀, AF0, h⟩ := h (1 / 50) Hb (by norm_num) (by norm_num) hHb
    refine ⟨Ce, ce, γ₀, ⟨hCe, hce, hγ₀⟩, AF0, fun AF hAF => ?_⟩
    obtain ⟨N0, h⟩ := h AF hAF
    refine ⟨N0, fun l _ n Ωs _ P _ L Ng τ hRH hγ hs ha' d S b B hS' hb hB g hg hlen => ?_⟩
    exact h l n Ωs P L.toRun Ng τ hRH hγ hs ha' d S b B hS' hb hB g hg hlen
  choose! H₀p hpe' using hpe
  choose! Cef cef γp hCec AFp N0p hpem using hpe'
  -- the increments
  have hinc : ∀ m : ℕ, ∃ AF1 N1 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng N0 AF D : ℝ),
      GridSizes l r.γ r.g Ng r.x N0 AF D → AF1 ≤ AF → N1 ≤ N0 → r.gp.q = 1 / 8 → |r.E| ≤ 4 →
      (∀ ω, BaseMat (r.H0 ω) (y m).c.aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), r.k₀ + j < n → (r.st ω j).1 = true →
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) → ∀ ξ : Site l → ℂ,
      |Rq (r.dat ω (j + 1)) ξ - Rq (r.dat ω j) ξ| ≤ r.γ * Rq (r.dat ω j) ξ := fun m =>
    listGram_incr (1 / 8) ⟨by norm_num, by norm_num⟩ (y m).c.aH
  choose AFi Ni hincm using hinc
  -- the ceilings
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℕ → ℝ, Hs = fun m => max (H₀r m) (4 * C0 m ^ 4) := ⟨_, rfl⟩
  obtain ⟨H4, hH4⟩ : ∃ H4 : ℕ → ℝ → ℝ, H4 = fun m c => max (H₀r m) (max (H₀p m) (2 * c ^ 2 + 1)) :=
    ⟨_, rfl⟩
  have hHsr : ∀ m, H₀r m ≤ Hs m := fun m => by rw [hHs]; exact le_max_left _ _
  have hH4r : ∀ m c, H₀r m ≤ H4 m c := fun m c => by rw [hH4]; exact le_max_left _ _
  have hH4p : ∀ m c, H₀p m ≤ H4 m c := fun m c => by
    rw [hH4]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hH4c : ∀ m c, 2 * c ^ 2 ≤ H4 m c := fun m c => by
    rw [hH4]
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  -- the empirical error
  obtain ⟨tol, htol, htolm⟩ := listGram_small (lastLevel + 1) εr fun m hm =>
    (hRpos m (by omega)).2.2.2.2
  -- the legs
  obtain ⟨AF', hAF'⟩ : ∃ AF' : StageConst → ℝ → ℝ → ℝ, AF' = fun K _ _ =>
      ∑ m ∈ Finset.range (lastLevel + 1), (|AFr m| + |AFs m (Hs m)| + |AFs m (H4 m (K.C4 m))| +
        |AFp m (H4 m (K.C4 m))| + |AFi m|) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : StageConst → ℝ → ℝ → ℝ → ℝ, N' = fun K _ _ AF =>
      ∑ m ∈ Finset.range (lastLevel + 1), (|N0r m AF| + |N0s m (Hs m) AF| +
        |N0s m (H4 m (K.C4 m)) AF| + |N0p m (H4 m (K.C4 m)) AF| + |Ni m|) := ⟨_, rfl⟩
  obtain ⟨θ₀, hθ₀, h⟩ := legs_on_path A₀ J κ 𝒞 w a D up R CG hJ hD0 ha hκ hw y hy
    (fun _ => tol) (fun _ => htol) AF' N'
  refine ⟨θ₀, hθ₀, fun θ h2 h3 => ?_⟩
  obtain ⟨Cb₀, h⟩ := h θ h2 h3
  refine ⟨Cb₀, fun Cb h4 => ?_⟩
  obtain ⟨t₀, s₀, h⟩ := h Cb h4
  refine ⟨min t₀ tol, lt_min s₀ htol, fun x hx => ?_⟩
  obtain ⟨𝒲₀, w₀, h⟩ := h x (hx.mono (min_le_left _ _))
  refine ⟨𝒲₀, w₀, fun 𝒲 w₁ w₂ cV hcV => ?_⟩
  obtain ⟨p₄, r₄, g, h⟩ := h 𝒲 w₁ w₂ cV hcV
  have hκ' : 0 ≤ 𝒲.κ := zero_le_one.trans w₁.1
  have hK1 : 0 ≤ 𝒲.κ * (κ + 4) := mul_nonneg hκ' (by linarith)
  obtain ⟨CD, hCD⟩ : ∃ CD : ℕ → ℝ, CD = fun m => Cr m + 2 * CHf m (Hs m) + 2 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℕ → ℝ, C' = fun m =>
      4 * (8 * CHf m (Hs m) + 9) * (1 + (𝒲.κ * (κ + 4) + CD m + 6)) + 1 := ⟨_, rfl⟩
  have hCH0 : ∀ m ≤ lastLevel, 0 ≤ CHf m (Hs m) := fun m hm => (hCHγ m hm _ (hHsr m)).1
  have hCD0 : ∀ m ≤ lastLevel, 0 ≤ CD m := fun m hm => by
    have h1 := hCr0 m hm
    have h2 := hCH0 m hm
    rw [hCD]; change 0 ≤ Cr m + 2 * CHf m (Hs m) + 2; linarith
  have hC'1 : ∀ m ≤ lastLevel, 1 ≤ C' m := fun m hm => by
    have h1 := hCD0 m hm
    have h2 := hCH0 m hm
    have h3 := mul_nonneg (show (0 : ℝ) ≤ 4 * (8 * CHf m (Hs m) + 9) by linarith)
      (show (0 : ℝ) ≤ 1 + (𝒲.κ * (κ + 4) + CD m + 6) by linarith)
    rw [hC']; change 1 ≤ 4 * (8 * CHf m (Hs m) + 9) * (1 + (𝒲.κ * (κ + 4) + CD m + 6)) + 1
    linarith
  obtain ⟨CL1, hCL1⟩ : ∃ CL1 : ℝ, CL1 = ∑ m ∈ Finset.range (lastLevel + 1),
      2 * (C' m + CD m + 3) := ⟨_, rfl⟩
  have hCL1m : ∀ m ≤ lastLevel, 2 * (C' m + CD m + 3) ≤ CL1 := fun m hm => by
    rw [hCL1]
    refine Finset.single_le_sum (f := fun m => 2 * (C' m + CD m + 3)) (fun i hi => ?_)
      (Finset.mem_range.2 (by omega))
    have hi' : i ≤ lastLevel := by have := Finset.mem_range.1 hi; omega
    have h1 := hC'1 i hi'
    have h2 := hCD0 i hi'
    linarith
  refine ⟨max p₄ CL1, r₄, g, fun CL C4 h5 h6 h7 => ?_⟩
  obtain ⟨p₅, q₅, h⟩ := h CL C4 ((le_max_left _ _).trans h5) h6 h7
  refine ⟨p₅, q₅, fun b h8 h9 => ?_⟩
  obtain ⟨p₆, q₆, h⟩ := h b h8 h9
  refine ⟨p₆, q₆, fun ε h10 h11 => ?_⟩
  obtain ⟨c₁, q₈, h⟩ := h ε h10 h11
  obtain ⟨c₂, hc₂, hc₂m⟩ := listGram_small (lastLevel + 1)
    (fun m => min (csr m / (A₀ + 9)) (min (a₀ m / 24) (cef m (H4 m (C4 m)) / (2 * (A₀ + 20)))))
    fun m hm => by
      have hm' : m ≤ lastLevel := by omega
      have h1 := (hRpos m hm').2.2.1
      have h2 := (hRpos m hm').2.2.2.1
      have h3 := (hCec m hm' _ (hH4p m (C4 m))).2.1
      have hA9 : 0 < A₀ + 9 := by linarith
      have hA20 : 0 < 2 * (A₀ + 20) := by linarith
      exact lt_min (div_pos h2 hA9) (lt_min (by positivity) (div_pos h3 hA20))
  have hA30 : 0 < A₀ + 30 := by linarith
  refine ⟨min c₁ (min c₂ (1 / (A₀ + 30))), lt_min q₈ (lt_min hc₂ (one_div_pos.2 hA30)),
    fun cs h14 h15 => ?_⟩
  obtain ⟨r₆, h⟩ := h cs h14 (h15.trans (min_le_left _ _))
  refine ⟨r₆, fun AF h12 => ?_⟩
  obtain ⟨p₇, h⟩ := h AF h12
  refine ⟨p₇, fun N0 h13 η hη => ?_⟩
  obtain ⟨p₉, u₉, q₉, h⟩ := h N0 h13 η hη
  have hcsle : cs ≤ c₂ := h15.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcs30 : cs ≤ 1 / (A₀ + 30) := h15.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the sizes for `u` large
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℝ → ℕ, Kx = fun u => ⌊𝒲.κ * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ :=
    ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ → ℝ, M0 = fun m =>
      CHf m (H4 m (C4 m)) * (200 * Cκ m + 100 * (C' m + CD m) + 100 * (CL * (m + 1)) + 400) +
        4 * C' m + 1 := ⟨_, rfl⟩
  have hCLm : ∀ m ≤ lastLevel, 2 * (C' m + CD m + 3) ≤ CL := fun m hm =>
    (hCL1m m hm).trans ((le_max_right _ _).trans h5)
  have hCL0 : 0 ≤ CL := by
    have h1 := hCLm 0 (Nat.zero_le _)
    have h2 := hC'1 0 (Nat.zero_le _)
    have h3 := hCD0 0 (Nat.zero_le _)
    linarith
  have hM01 : ∀ m ≤ lastLevel, 1 ≤ M0 m := fun m hm => by
    have h1 := hC'1 m hm
    have h2 := hCD0 m hm
    have h3 := (hRpos m hm).2.1
    have h4' := (hCHγ m hm _ (hH4r m (C4 m))).1
    have h5' := mul_nonneg h4' (show (0 : ℝ) ≤ 200 * Cκ m + 100 * (C' m + CD m) +
      100 * (CL * (m + 1)) + 400 by
        have := mul_nonneg hCL0 (show (0 : ℝ) ≤ m + 1 by positivity)
        linarith)
    rw [hM0]
    change 1 ≤ CHf m (H4 m (C4 m)) * (200 * Cκ m + 100 * (C' m + CD m) +
      100 * (CL * (m + 1)) + 400) + 4 * C' m + 1
    linarith
  have hbig : ∀ m ∈ Finset.range (lastLevel + 1), ∀ᶠ u : ℝ in Filter.atTop,
      ∀ Kx : ℕ, Kx = ⌊𝒲.κ * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ →
      listGram_Large (𝒲.κ * (κ + 4)) (a₀ m) (cef m (H4 m (C4 m))) (Cef m (H4 m (C4 m))) J A₀ (M0 m)
        (γp m (H4 m (C4 m))) (γf m (Hs m)) (γf m (H4 m (C4 m))) u Kx := by
    intro m hm
    have hm' : m ≤ lastLevel := by have := Finset.mem_range.1 hm; omega
    exact listGram_large hκ' hK1 (hRpos m hm').2.2.1 (hCec m hm' _ (hH4p m (C4 m))).2.1
      (hCec m hm' _ (hH4p m (C4 m))).1 hJ (hM01 m hm')
  have htimes : ∀ m ∈ Finset.range (lastLevel + 1), ∀ᶠ u : ℝ in Filter.atTop,
      ∀ (t τ : ℕ → ℝ), t 0 = 60 * Real.log u → insertTime u ≤ t 1 → t 1 ≤ insertTime u + 1 →
        RoundedTimes u τ → (∀ r, 1 ≤ r → r ≤ lastLevel → t (r + 1) = τ r) →
        ∀ j ≤ lastLevel, insertTime u ≤ t (j + 1) ∧ t j ≤ 1 / M0 m * t (j + 1) := by
    intro m hm
    have hm' : m ≤ lastLevel := by have := Finset.mem_range.1 hm; omega
    have hM := hM01 m hm'
    exact listGram_times (one_div_pos.2 (by linarith)) (by rw [div_le_one (by linarith)]; exact hM)
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    (((Filter.eventually_all_finset _).2 hbig).and ((Filter.eventually_all_finset _).2 htimes))
  obtain ⟨-, uW, hWat⟩ := w₁
  refine ⟨min p₉ 1, max u₉ (max (max u₁ uW) (1 / cs)), lt_min q₉ one_pos,
    fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₁, ⟨g₂, g₄⟩, g₃⟩ := hu
  have hH' : HostParams cs J p₉ H.u H.T H.M H.d l :=
    { hH with
      gap_le := hH.gap_le.trans (min_le_left _ _)
      side := hH.side.trans (min_le_left _ _) }
  have hres := h H l kt n Ωs Q g₁ hH' hQ
  obtain ⟨hp, AF1, hAF1, hlegs⟩ := hres
  intro m hm
  have hmr : m ∈ Finset.range (lastLevel + 1) := Finset.mem_range.2 (by omega)
  obtain ⟨hb, ht'⟩ := hu₁ H.u g₂
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ :=
    hb m hmr (Kx H.u) (by rw [hKx])
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hQ hlegs hAF1 ⊢
  have hKrule : K.rule = 𝒲 := by rw [hK]; rfl
  have hKCL : K.CL = CL := by rw [hK]; rfl
  have hKC4 : K.C4 = C4 := by rw [hK]; rfl
  have hKCG : K.CG = CG := by rw [hK]; rfl
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hT : H.T = cs * H.u := hH.time
  have hT1 : 1 ≤ H.T := by
    rw [hT]; rwa [div_le_iff₀ h14, mul_comm] at g₃
  have hT0 : 0 < H.T := by linarith
  have hTu : H.T ≤ H.u := by
    rw [hT]
    refine mul_le_of_le_one_left hu0.le (hcs30.trans ?_)
    rw [div_le_one hA30]; linarith
  rcases (Q.Reach K H m).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Set.empty_inter, measure_empty]; exact zero_le
  obtain ⟨hcleg, hleg⟩ := hlegs m (by omega)
  obtain ⟨L, hL, l1, l2, l3, l4, l5, l6, l7, -, -⟩ := hleg h0
  -- the constants of the leg
  have hxm := hx.1.2.1 m (by omega)
  have hxy : (x m).toLegCore = y m := hx.2.1 m
  have hxc : (x m).c = (y m).c := congrArg LegCore.c hxy
  have hxO : (x m).O = (y m).O := congrArg LegCore.O hxy
  have hxS : (x m).S = (y m).S := congrArg LegCore.S hxy
  have htolx : (x m).e ≤ tol := by
    have h1 := hx.2.2 m (by omega)
    have h2 := hxm.pos.2.2.2
    exact (le_add_of_nonneg_right (by linarith)).trans (h1.trans (min_le_right _ _))
  have hadm2' := l4 htolx
  have l2' := l2
  have l3' := l3
  have hadm2 := hadm2'
  rw [hxc] at hadm2 l3
  rw [hxS] at l2
  -- the thresholds
  have hAFm : |AFr m| + |AFs m (Hs m)| + |AFs m (H4 m (C4 m))| + |AFp m (H4 m (C4 m))| +
      |AFi m| ≤ AF1 := by
    refine le_trans ?_ hAF1
    rw [hAF']
    change _ ≤ ∑ m ∈ Finset.range (lastLevel + 1), (|AFr m| + |AFs m (Hs m)| +
      |AFs m (H4 m (K.C4 m))| + |AFp m (H4 m (K.C4 m))| + |AFi m|)
    rw [hKC4]
    exact Finset.single_le_sum (f := fun m => |AFr m| + |AFs m (Hs m)| + |AFs m (H4 m (C4 m))| +
      |AFp m (H4 m (C4 m))| + |AFi m|) (fun i _ => by positivity) hmr
  have hNm : |N0r m AF1| + |N0s m (Hs m) AF1| + |N0s m (H4 m (C4 m)) AF1| +
      |N0p m (H4 m (C4 m)) AF1| + |Ni m| ≤ N' K b (H.T / H.u) AF1 := by
    rw [hN']
    change _ ≤ ∑ m ∈ Finset.range (lastLevel + 1), (|N0r m AF1| + |N0s m (Hs m) AF1| +
      |N0s m (H4 m (K.C4 m)) AF1| + |N0p m (H4 m (K.C4 m)) AF1| + |Ni m|)
    rw [hKC4]
    exact Finset.single_le_sum (f := fun m => |N0r m AF1| + |N0s m (Hs m) AF1| +
      |N0s m (H4 m (C4 m)) AF1| + |N0p m (H4 m (C4 m)) AF1| + |Ni m|)
      (fun i _ => by positivity) hmr
  have hAF1r : AFr m ≤ AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hAFm)
    linarith only [abs_nonneg (AFs m (Hs m)), abs_nonneg (AFs m (H4 m (C4 m))),
      abs_nonneg (AFp m (H4 m (C4 m))), abs_nonneg (AFi m)]
  have hAF1s : AFs m (Hs m) ≤ AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hAFm)
    linarith only [abs_nonneg (AFr m), abs_nonneg (AFs m (H4 m (C4 m))),
      abs_nonneg (AFp m (H4 m (C4 m))), abs_nonneg (AFi m)]
  have hAF14 : AFs m (H4 m (C4 m)) ≤ AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hAFm)
    linarith only [abs_nonneg (AFr m), abs_nonneg (AFs m (Hs m)),
      abs_nonneg (AFp m (H4 m (C4 m))), abs_nonneg (AFi m)]
  have hAF1p : AFp m (H4 m (C4 m)) ≤ AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hAFm)
    linarith only [abs_nonneg (AFr m), abs_nonneg (AFs m (Hs m)),
      abs_nonneg (AFs m (H4 m (C4 m))), abs_nonneg (AFi m)]
  have hAF1i : AFi m ≤ AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hAFm)
    linarith only [abs_nonneg (AFr m), abs_nonneg (AFs m (Hs m)),
      abs_nonneg (AFs m (H4 m (C4 m))), abs_nonneg (AFp m (H4 m (C4 m)))]
  have hN1r : N0r m AF1 ≤ N' K b (H.T / H.u) AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hNm)
    linarith only [abs_nonneg (N0s m (Hs m) AF1), abs_nonneg (N0s m (H4 m (C4 m)) AF1),
      abs_nonneg (N0p m (H4 m (C4 m)) AF1), abs_nonneg (Ni m)]
  have hN1s : N0s m (Hs m) AF1 ≤ N' K b (H.T / H.u) AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hNm)
    linarith only [abs_nonneg (N0r m AF1), abs_nonneg (N0s m (H4 m (C4 m)) AF1),
      abs_nonneg (N0p m (H4 m (C4 m)) AF1), abs_nonneg (Ni m)]
  have hN14 : N0s m (H4 m (C4 m)) AF1 ≤ N' K b (H.T / H.u) AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hNm)
    linarith only [abs_nonneg (N0r m AF1), abs_nonneg (N0s m (Hs m) AF1),
      abs_nonneg (N0p m (H4 m (C4 m)) AF1), abs_nonneg (Ni m)]
  have hN1p : N0p m (H4 m (C4 m)) AF1 ≤ N' K b (H.T / H.u) AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hNm)
    linarith only [abs_nonneg (N0r m AF1), abs_nonneg (N0s m (Hs m) AF1),
      abs_nonneg (N0s m (H4 m (C4 m)) AF1), abs_nonneg (Ni m)]
  have hN1i : Ni m ≤ N' K b (H.T / H.u) AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hNm)
    linarith only [abs_nonneg (N0r m AF1), abs_nonneg (N0s m (Hs m) AF1),
      abs_nonneg (N0s m (H4 m (C4 m)) AF1), abs_nonneg (N0p m (H4 m (C4 m)) AF1)]
  -- the grid of the leg
  have hRH : ∀ N1 AF2 : ℝ, L.Adm (y m).c tol N1 AF2 D →
      Anderson2D.Unif.RunHyps L.toRun (y m).S.gp (y m).c.aH L.Ng N1 AF2 D := by
    intro N1 AF2 hadm
    exact ⟨l2, hadm.base, hadm.meas_z, hadm.norm, hadm.grid, hadm.energy, hadm.time⟩
  have hadm3 : ∀ N1 : ℝ, N1 ≤ N' K b (H.T / H.u) AF1 → ∀ AF2 : ℝ, AF2 = AF1 →
      L.Adm (y m).c tol N1 AF2 D := fun N1 hN1 AF2 hAF2 =>
    hAF2 ▸ listGram_adm_mono hadm2 le_rfl hN1
  have hγ : L.γ = 1 / H.u := hL.data.1
  have huS : L.uSize = H.u := by rw [Leg.uSize, hγ, one_div_one_div]
  have hγle : ∀ γ₀ : ℝ, 0 < γ₀ → 1 / γ₀ ≤ H.u → L.γ ≤ γ₀ := fun γ₀ h0' h => by
    rw [hγ, one_div_le hu0 h0']; exact h
  -- the stop of the sources and the failure of the leg
  obtain ⟨τ, hτ, hτgood, hlegbad⟩ := listGram_stop (CV := CV) hCV Q K H m (x m) hxm
    (hx.1.lists m (by omega)) hu0 hT0 hp hcleg L hL l1 l2' l3' l5 l6 l7 hadm2'
  have hyq := (hstop m hm).1
  have hτ' : SrcStop (y m).S (guardV CV (y m).O) (guardJ m (y m).O) (60 + 2 * returnsLeft m) L τ :=
    hxS ▸ hxO ▸ hτ
  -- the relative steps, the path estimate and the increments
  have hHH4 := hH4p m (C4 m)
  have hHr4 := hH4r m (C4 m)
  have hg4 := (hCHγ m hm _ hHr4).2
  have hgs := (hCHγ m hm _ (hHsr m)).2
  have hgp := (hCec m hm _ hHH4).2.2
  have hrel4 : listGram_Step Q.P L (Cr m) (H4 m (C4 m)) (CHf m (H4 m (C4 m))) :=
    hrelm m hm _ hHr4 AF1 hAF14 l n Ωs Q.P L L.Ng
      (hRH _ _ (hadm3 _ hN14 AF1 rfl)) (hγle _ hg4 k4)
  have hrels : listGram_Step Q.P L (Cr m) (Hs m) (CHf m (Hs m)) :=
    hrelm m hm _ (hHsr m) AF1 hAF1s l n Ωs Q.P L L.Ng
      (hRH _ _ (hadm3 _ hN1s AF1 rfl)) (hγle _ hgs k3)
  have hpeL : ∀ (d : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d) ℝ) (b : ℝ)
      (B : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast L.k₀] S → 0 < b →
      (∀ ω ∈ B, KeptBound (L.dat ω 0) (S ω) b (H4 m (C4 m) / 2)) → ∀ g : ℝ, 0 ≤ g →
      (∀ ω j, j < τ ω → L.t j - L.t 0 ≤ g) →
      JointFailureBound (gridMeasure Q.P) (gridPast L.k₀)
        (B ∩ {ω | ∃ j < τ ω, let a := L.t j - L.t 0
          ¬ (KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a))) (H4 m (C4 m)) ∧
            (1 ≤ a → KeptBound (L.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 50 * a)))
              (2 * H4 m (C4 m) / 5)))}) (Cef m (H4 m (C4 m)) * (1 + g) *
                Real.exp (Cef m (H4 m (C4 m)) * d - cef m (H4 m (C4 m)) * H.u)) := by
    intro d S b B hS' hb' hB g hg hlen
    have h1 := hpem m hm _ hHH4 AF1 hAF1p l n Ωs Q.P L L.Ng τ
      (hRH _ _ (hadm3 _ hN1p AF1 rfl)) (hγle _ hgp k2) hτ.stop hτ.alive d S b B hS' hb' hB g hg
      hlen
    have e : cef m (H4 m (C4 m)) / L.γ = cef m (H4 m (C4 m)) * H.u := by
      rw [hγ, div_div_eq_mul_div, div_one]
    rwa [e] at h1
  have hincr : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), L.k₀ + j < n → (L.st ω j).1 = true →
      (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) → ∀ ξ : Site l → ℂ,
      |Rq (L.dat ω (j + 1)) ξ - Rq (L.dat ω j) ξ| ≤ L.γ * Rq (L.dat ω j) ξ := by
    have h1 := hadm3 _ hN1i AF1 rfl
    refine hincm m l n Ωs L.toRun L.Ng (Ni m) AF1 D h1.grid hAF1i le_rfl ?_ h1.energy h1.norm
      h1.time
    have h2 : L.gp = (y m).S.gp := l2
    exact (congrArg GuardPar.q h2).trans hyq
  -- the sources
  have hrest := l5
  have hresp : ∀ (card : ℕ) (dim : Fin card → ℕ)
      (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ),
      (card : ℝ) ≤ Real.exp (a₀ m * H.u) → (∀ v, (dim v : ℝ) ≤ a₀ m * H.u) →
      (∀ v, Measurable[gridPast L.k₀] (W v)) →
      gridMeasure Q.P (L.A ∩ {ω | KernelStart (L.dat ω 0) K.CG (physTime Q.g H.h (Q.nd m))
          (-(2 * Real.log H.h)) ∧ ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ H.u ^ 2 ∧
          ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ¬ RestrAt (L.dat ω j)
            (respKap (Cκ m) (1 / 100) (physTime Q.g H.h (Q.nd m)) (L.el j)) 0 (fun _ => C0 m)
            (W v ω)}) ≤ ENNReal.ofReal (Real.exp (-(csr m * H.u))) := by
    intro card dim W hcard hdim hW
    have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
      Anderson2D.Assign.run_grid_prob Q.P
    have hεr : tol ≤ εr m := htolm m (by omega)
    have h1 := listGram_adm_mono (hadm3 _ hN1r AF1 rfl) hεr le_rfl
    have h2 := hRm m hm AF1 hAF1r l n Ωs Q.P L τ card dim W (physTime Q.g H.h (Q.nd m))
      (-(2 * Real.log H.h)) h1 hτ' hrest.clock.1 hrest.clock.2 hrest.late
      (by rwa [huS]) (by rwa [huS]) hW
    rw [huS] at h2
    rw [hKCG]
    exact h2.trans (mul_le_of_le_one_right zero_le prob_le_one)
  -- the times
  obtain ⟨n1, n2, n3, n4⟩ := hQ.times
  have htim := ht' m hmr (Q.t H) Q.τ n1 n2.1 n2.2 n3 n4 m hm
  obtain ⟨t1, t2⟩ := htim
  have htdef : Q.t H (m + 1) = physTime Q.g H.h (Q.nd (m + 1)) := rfl
  have htmdef : Q.t H m = physTime Q.g H.h (Q.nd m) := rfl
  rw [htdef] at t1 t2
  rw [htmdef] at t2
  obtain ⟨t, ht⟩ : ∃ t, t = physTime Q.g H.h (Q.nd (m + 1)) := ⟨_, rfl⟩
  rw [← ht] at t1 t2
  have hM := hM01 m hm
  have hM00 : 0 < M0 m := by linarith
  have htpV : t ≤ (11 + 2 * J) * H.u := by
    have h1 : t ≤ gridTime Q.g (Q.nd (m + 1)) := by
      have h2 := hrest.clock.1
      rw [ht]; unfold physTime; linarith
    have h3 : gridTime Q.g (Q.nd (m + 1)) ≤ gridTime L.g n := by
      rw [hL.nodes.1]
      exact i9_time_le_end Q.g _
    refine h1.trans (h3.trans (hadm2.time.trans (hp.2.trans ?_)))
    exact mul_le_mul_of_nonneg_left hTu (by linarith)
  have ht0 : 0 < t := by linarith
  have hsqrt : ∀ x y : ℝ, 0 ≤ y → y ^ 2 ≤ x → y ≤ √x := fun x y hy h =>
    Real.le_sqrt_of_sq_le h
  -- the sizes of the lists
  have hWa : K.rule.At H l := by rw [hKrule]; exact hWat H l g₄
  have hlenL : ∀ s ∈ K.rule.fam H l, 1 ≤ s.1 ∧ s.1 ≤ Kx H.u := by
    intro s hs
    have h1 := hWa.len s hs
    refine ⟨h1.1, ?_⟩
    rw [hKx]
    refine Nat.le_floor ?_
    rw [hKrule] at h1
    exact h1.2
  -- the sizes of the leg and of the grid
  have hdt : ∀ j < L.nT, 0 ≤ L.t (j + 1) - L.t j ∧ L.t (j + 1) - L.t j ≤ 1 := by
    intro j hj
    have hk : L.k₀ + j < n := by have := hadm2.nodes; omega
    have hstep := i9_step L.g hk
    have h1 : L.t (j + 1) - L.t j =
        gridTime L.g (L.k₀ + j + 1) - gridTime L.g (L.k₀ + j) := rfl
    obtain ⟨-, -, -, -, hVN, hmesh, -, -, -⟩ := hadm2.grid
    have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
    have hAF0 : 0 ≤ AF1 := le_trans (by positivity) hAFm
    have h2 : L.Ng ^ (-(2 * AF1 + 36)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hl1.trans hVN) (by linarith only [hAF0])
    rw [h1]
    exact ⟨by linarith only [hstep.1], hstep.2.trans (hmesh.trans h2)⟩
  -- the numeric conditions
  have hcs1 : cs ≤ min (csr m / (A₀ + 9)) (min (a₀ m / 24)
      (cef m (H4 m (C4 m)) / (2 * (A₀ + 20)))) := hcsle.trans (hc₂m m (by omega))
  have hcsa : cs ≤ csr m / (A₀ + 9) := hcs1.trans (min_le_left _ _)
  have hcsb : cs ≤ a₀ m / 24 := hcs1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcsc : cs ≤ cef m (H4 m (C4 m)) / (2 * (A₀ + 20)) :=
    hcs1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hA9 : 0 < A₀ + 9 := by linarith only [hA]
  have hA20 : 0 < 2 * (A₀ + 20) := by linarith only [hA]
  have h12T : 12 * H.T ≤ a₀ m * H.u / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcsb hu0.le
    rw [hT]; linarith only [h1]
  have hcsrT : (A₀ + 8) * H.T ≤ csr m * H.u := by
    have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hA9).1 hcsa) hu0.le
    have h2 : (A₀ + 8) * H.T ≤ (A₀ + 9) * H.T :=
      mul_le_mul_of_nonneg_right (by linarith only) hT0.le
    rw [hT] at h2 ⊢
    linarith only [h1, h2]
  have hceT : (A₀ + 20) * H.T ≤ cef m (H4 m (C4 m)) * H.u / 2 := by
    have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hA20).1 hcsc) hu0.le
    rw [hT]; linarith only [h1]
  have h30T : (A₀ + 30) * H.T ≤ H.u := by
    have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hA30).1 hcs30) hu0.le
    rw [hT]; linarith only [h1]
  have hfreeT : (A₀ + 20) * H.T + Real.log 4 ≤ H.u := by
    have h1 : Real.log 4 ≤ 10 * H.T := by
      have h2 : Real.log 4 ≤ 3 := by
        have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
        linarith only [h3]
      linarith only [h2, hT1]
    linarith only [h1, h30T]
  have hlogt : Real.log (1 + t) ≤ Real.log (1 + (11 + 2 * J) * H.u) :=
    Real.log_le_log (by linarith only [ht0]) (by linarith only [htpV])
  have htu : insertTime H.u ≤ t := t1
  have hM0t : M0 m ≤ t := k10.trans htu
  have hηt : 1 ≤ 1 / M0 m * t := by
    rw [one_div_mul_eq_div, le_div_iff₀ hM00, one_mul]; exact hM0t
  have hfK : 1 + Real.log H.u + √t + t / √H.u + t * Kx H.u / H.u ≤ 1 / M0 m * t := by
    have h4M : 0 < 4 * M0 m := by linarith only [hM00]
    have e1 : 1 + Real.log H.u ≤ t / (4 * M0 m) := by
      rw [le_div_iff₀ h4M]
      have h1 := mul_le_mul_of_nonneg_left k15 h4M.le
      linarith only [h1, k11, htu]
    have hs : ∀ x : ℝ, 16 * M0 m ^ 2 ≤ x → 4 * M0 m ≤ √x := fun x hx =>
      Real.le_sqrt_of_sq_le (by linarith only [hx])
    have e2 : √t ≤ t / (4 * M0 m) := by
      rw [le_div_iff₀ h4M]
      have h1 := mul_le_mul_of_nonneg_left (hs t (k12.trans htu)) (Real.sqrt_nonneg t)
      rwa [Real.mul_self_sqrt ht0.le] at h1
    have e3 : t / √H.u ≤ t / (4 * M0 m) :=
      div_le_div_of_nonneg_left ht0.le h4M (hs _ k13)
    have e4 : t * Kx H.u / H.u ≤ t / (4 * M0 m) := by
      rw [div_le_div_iff₀ hu0 h4M]
      have h1 := mul_le_mul_of_nonneg_left k14 ht0.le
      linarith only [h1]
    have e5 : 1 / M0 m * t = t / (4 * M0 m) + t / (4 * M0 m) + t / (4 * M0 m) + t / (4 * M0 m) := by
      field_simp; ring
    rw [e5]
    linarith only [e1, e2, e3, e4]
  have hMsum : 1 / M0 m * (CHf m (H4 m (C4 m)) * (200 * Cκ m + 100 * (C' m + CD m) +
      100 * (K.CL * (m + 1)) + 400) + 4 * C' m + 1) = 1 := by
    have h1 : CHf m (H4 m (C4 m)) * (200 * Cκ m + 100 * (C' m + CD m) +
        100 * (K.CL * (m + 1)) + 400) + 4 * C' m + 1 = M0 m := by rw [hM0, hKCL]
    rw [h1, one_div_mul_cancel hM00.ne']
  rw [ht] at hηt hfK t2
  refine listGram_stage Q K H m (y := x m) hQ hm hκ.le hWa k1 hT1 hD
    L hL l5 hadm2.meas_A hadm2.nodes (hRH _ _ (hadm3 _ hN1i AF1 rfl)) hlegbad τ hτ.alive
    hτ.le_nT hτgood (C0 := C0 m) (Cκ := Cκ m) (a₀ := a₀ m) (csr := csr m) (Cr := Cr m)
    (CHs := CHf m (Hs m)) (CH4 := CHf m (H4 m (C4 m))) (Hs := Hs m) (H4 := H4 m (C4 m))
    (Ce := Cef m (H4 m (C4 m))) (ce := cef m (H4 m (C4 m))) (C' := C' m) (CD := CD m)
    (hRpos m hm).1 (hRpos m hm).2.1 (hCr0 m hm) (hCH0 m hm) (hCHγ m hm _ hHr4).1
    (hCec m hm _ hHH4).1 (by rw [hHs]; exact le_max_right _ _) (by rw [hKC4]; exact hH4c m _)
    hresp hpeL hrels hrel4 hincr hdt (Kx H.u) hlenL k5 (by rw [hKrule]; exact hκ') ?_ k7 hcsrT
    ?_ hfreeT (by rw [hKrule, hC']) (by rw [hCD]) (by rw [hKCL]; exact hCLm m hm) hMsum hηt
    t2 hfK
  · rw [hKrule]; linarith only [k6, h12T]
  · rw [hKrule, ← ht]; linarith only [k8, hlogt, hceT]

end AndersonEdge
