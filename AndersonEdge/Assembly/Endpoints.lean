module

public import AndersonEdge.MainDefs
public import AndersonEdge.Lower.Volume
public import Anderson2D.Flow.Root

/-!
# The two endpoints

The statement of Proposition 15 [pr:lower], (L) [eq:lower], for the terminal potential on the even
torus, and of Proposition 16 [pr:upper], (P) [eq:upper], at a real energy, with the order of
constants that §§67, 68 and 72 read.
-/

@[expose] public section

open MeasureTheory Matrix
open Anderson2D.Flow

noncomputable section

namespace AndersonEdge

section Defs

variable {l : ℕ} [NeZero l]

/-- The graph distance of the torus, the distance in (L) [eq:lower]. -/
def graphDist (x z : Site l) : ℕ := cyclicDist x.1 z.1 + cyclicDist x.2 z.2

/-- The four conclusions of (L) [eq:lower] for one potential `V` and one solution `ν`, at the energy
`E` and the variance `β`: `cap` stands for `e^{o(T)}`, and `ℓ = (u/β)^{1/2}`. -/
structure LowerRoot (M u E β C cap : ℝ) (V : Site l → ℝ) (ν : Site l → ℂ) : Prop where
  /-- The optical equation on the positive branch. -/
  root : IsPositiveRoot (hamiltonian M V) E β ν
  /-- `|ν_z| + 1/y_z ≤ e^{o(T)}`. -/
  cap : ∀ z, ‖ν z‖ + 1 / (ν z).im ≤ cap
  /-- `‖Q‖ ≤ 1/8`. -/
  gap : AnalyticGap (analyticQ (fieldPencil (hamiltonian M V) E β ν)⁻¹ β) (1 / 8)
  /-- The moment of order `120` of the row, with the graph distance. -/
  moment : ∀ x, β * u / (ν x).im ^ 2 * ∑ z, (graphDist x z / √(u / β)) ^ 120 *
    ‖(fieldPencil (hamiltonian M V) E β ν)⁻¹ x z‖ ^ 4 ≤ C

/-- The good event of (L) [eq:lower]: a solution with the four conclusions exists. -/
def LowerGood (M u E β C cap : ℝ) (V : Site l → ℝ) : Prop := ∃ ν, LowerRoot M u E β C cap V ν

/-- The bound (P) [eq:upper] at the energy `v` for one pair of sites, with the almost sure existence
of the inverse and the integrability of the root of the entry. -/
structure UpperBound (M v c₀ C₀ : ℝ) (x y : Site l) : Prop where
  /-- The inverse exists almost surely. -/
  unit : ∀ᵐ V ∂noiseLaw l, IsUnit (pencil M v V).det
  /-- The left side of (P) [eq:upper] is finite. -/
  integrable : Integrable (greenHalf M v x y) (noiseLaw l)
  /-- (P) [eq:upper]. -/
  bound : ∫ V, greenHalf M v x y V ∂noiseLaw l ≤ C₀ * M ^ (1 / 4 : ℝ) *
    Real.exp (-(c₀ * torusDist x y * Real.exp (-(C₀ * edgeU M v))))

end Defs

/-- The variance `β_T = 1/(M(e^T − 1))` of (L) [eq:lower]. -/
def termVar (M T : ℝ) : ℝ := 1 / (M * (Real.exp T - 1))

/-- **Proposition 15 [pr:lower], (L) [eq:lower].** First `A₀` and `J_ref`, then every `c_*` below a
threshold, then the moment constant, then the rate `η` of `o(T)`, then the thresholds in the
distance to the edge and in `u`; the torus is the last. The failure is that no solution has the four
conclusions. -/
def LowerStmt : Prop :=
  ∀ A₀ J : ℝ, 10 ≤ A₀ → 1 ≤ J → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cs : ℝ, 0 < cs → cs ≤ c₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ η₁ u₀ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 2 ∧
    ∀ (u T M d : ℝ) (N : ℕ) [NeZero N], u₀ ≤ u → Lower.HostParams cs J η₁ u T M d N →
      noiseLaw N {V | ¬ LowerGood M u (4 - d) (termVar M T) C (Real.exp (η * T)) V} ≤
        ENNReal.ofReal (Real.exp (-(A₀ * T)))

/-- **Proposition 16 [pr:upper], (P) [eq:upper]**, at both edges, with all constants before the
periodic square, the energy and the two sites. -/
def UpperStmt : Prop :=
  ∃ d₀ c₀ C₀ M₀ : ℝ, 0 < d₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 1 ≤ M₀ ∧ ∀ M v : ℝ, M₀ ≤ M → 0 ≤ 4 - |v| →
    4 - |v| ≤ d₀ → ∀ (l : ℕ) [NeZero l] (x y : Site l), UpperBound M v c₀ C₀ x y

section Facts

variable {l : ℕ} [NeZero l]

/-- The good set of (L) [eq:lower] is closed, hence an event, §43.5 [sub:joint-5]. -/
theorem lowerGood_closed {M u E β C cap : ℝ} (hM : 0 < M) (hβ : 0 < β) (hu : 0 ≤ u) :
    IsClosed {V : Site l → ℝ | LowerGood M u E β C cap V} := by
  rcases le_or_gt cap 0 with hc | hc
  · have h0 : {V : Site l → ℝ | LowerGood M u E β C cap V} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun V => ?_
      rintro ⟨ν, h⟩
      have h1 : 0 < 1 / (ν 0).im := one_div_pos.mpr (h.root.2.2 0)
      linarith [h.cap 0, norm_nonneg (ν 0)]
    rw [h0]
    exact isClosed_empty
  -- The solutions move in a compact set.
  set K : Set (Site l → ℂ) :=
    Set.univ.pi fun _ => Metric.closedBall 0 cap ∩ {z : ℂ | cap⁻¹ ≤ z.im} with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have him : ∀ (p : (Site l → ℝ) × K) (z : Site l), 0 < (p.2.val z).im := fun p z =>
    lt_of_lt_of_le (inv_pos.mpr hc) (p.2.property z (Set.mem_univ z)).2
  set G : (Site l → ℝ) × K → Matrix (Site l) (Site l) ℂ :=
    fun p => (fieldPencil (hamiltonian M p.1) E β p.2.val)⁻¹ with hGdef
  have hdet : ∀ p : (Site l → ℝ) × K, (fieldPencil (hamiltonian M p.1) E β p.2.val).det ≠ 0 :=
    fun p => root_det_ne_zero (Anderson2D.hamiltonian_isHermitian M p.1) hβ (him p)
  have hν : ∀ z, Continuous fun p : (Site l → ℝ) × K => p.2.val z := fun z =>
    (continuous_apply z).comp (continuous_subtypeVal.comp continuous_snd)
  have hP : Continuous fun p : (Site l → ℝ) × K =>
      fieldPencil (hamiltonian M p.1) E β p.2.val := by
    have hH : Continuous fun p : (Site l → ℝ) × K => hamiltonian M p.1 := by
      refine continuous_const.add (Continuous.matrix_diagonal ?_)
      exact continuous_pi fun x => Complex.continuous_ofReal.comp
        (((continuous_apply x).comp continuous_fst).div_const _)
    have hD : Continuous fun p : (Site l → ℝ) × K => diagonal p.2.val :=
      Continuous.matrix_diagonal (continuous_subtypeVal.comp continuous_snd)
    exact (hH.sub continuous_const).sub (hD.const_smul (β : ℂ))
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h1 : ContinuousAt Ring.inverse (fieldPencil (hamiltonian M p.1) E β p.2.val).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet p)
    exact (continuousAt_matrix_inv _ h1).comp (f := fun q : (Site l → ℝ) × K =>
      fieldPencil (hamiltonian M q.1) E β q.2.val) hP.continuousAt
  have hGe : ∀ x z, Continuous fun p => G p x z := fun x z => hG.matrix_elem x z
  have hT : IsClosed {p : (Site l → ℝ) × K | LowerRoot M u E β C cap p.1 p.2.val} := by
    have h1 : IsClosed {p : (Site l → ℝ) × K | ∀ x, p.2.val x = G p x x} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (hν x) (hGe x x)
    have h2 : IsClosed {p : (Site l → ℝ) × K | ∀ z, ‖p.2.val z‖ + 1 / (p.2.val z).im ≤ cap} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun z => isClosed_le ((hν z).norm.add ?_) continuous_const
      exact continuous_const.div (Complex.continuous_im.comp (hν z)) fun p => (him p z).ne'
    have h3 : IsClosed {p : (Site l → ℝ) × K | ∀ v : Site l → ℂ,
        ∑ x, ‖(analyticQ (G p) β *ᵥ v) x‖ ^ 2 ≤ (1 / 8) ^ 2 * ∑ x, ‖v x‖ ^ 2} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
      refine continuous_finsetSum _ fun x _ => ?_
      simp only [mulVec, dotProduct, analyticQ, of_apply]
      refine (continuous_norm.comp (continuous_finsetSum _ fun z _ => ?_)).pow 2
      exact (continuous_const.mul ((hGe x z).pow 2)).mul continuous_const
    have h4 : IsClosed {p : (Site l → ℝ) × K | ∀ x, β * u / (p.2.val x).im ^ 2 *
        ∑ z, (graphDist x z / √(u / β)) ^ 120 * ‖G p x z‖ ^ 4 ≤ C} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun x => isClosed_le (Continuous.mul ?_ ?_) continuous_const
      · exact continuous_const.div ((Complex.continuous_im.comp (hν x)).pow 2)
          fun p => pow_ne_zero _ (him p x).ne'
      · exact continuous_finsetSum _ fun z _ => continuous_const.mul ((hGe x z).norm.pow 4)
    have h0 : {p : (Site l → ℝ) × K | LowerRoot M u E β C cap p.1 p.2.val} =
        {p | ∀ x, p.2.val x = G p x x} ∩ {p | ∀ z, ‖p.2.val z‖ + 1 / (p.2.val z).im ≤ cap} ∩
        {p | ∀ v : Site l → ℂ,
          ∑ x, ‖(analyticQ (G p) β *ᵥ v) x‖ ^ 2 ≤ (1 / 8) ^ 2 * ∑ x, ‖v x‖ ^ 2} ∩
        {p | ∀ x, β * u / (p.2.val x).im ^ 2 *
          ∑ z, (graphDist x z / √(u / β)) ^ 120 * ‖G p x z‖ ^ 4 ≤ C} := by
      ext p
      constructor
      · intro h
        exact ⟨⟨⟨h.root.2.1, h.cap⟩, h.gap⟩, h.moment⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨isUnit_iff_ne_zero.mpr (hdet p), h1, him p⟩, h2, h3, h4⟩
    rw [h0]
    exact ((h1.inter h2).inter h3).inter h4
  -- The good set is the projection of the closed set of solutions.
  have hS : {V : Site l → ℝ | LowerGood M u E β C cap V} =
      Prod.fst '' {p : (Site l → ℝ) × K | LowerRoot M u E β C cap p.1 p.2.val} := by
    ext V
    constructor
    · rintro ⟨ν, h⟩
      have hmem : ν ∈ K := by
        intro z _
        have hz : 0 < (ν z).im := h.root.2.2 z
        have h1 : 0 < 1 / (ν z).im := one_div_pos.mpr hz
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          linarith [h.cap z]
        · have h2 : (ν z).im⁻¹ ≤ cap := by
            rw [← one_div]
            linarith [h.cap z, norm_nonneg (ν z)]
          exact inv_le_of_inv_le₀ hz h2
      exact ⟨(V, ⟨ν, hmem⟩), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2.val, hp⟩
  rw [hS]
  exact isClosedMap_fst_of_compactSpace _ hT

end Facts

end AndersonEdge
