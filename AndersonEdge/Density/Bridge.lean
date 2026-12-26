module

public import AndersonEdge.Density.FlowRate
public import Anderson2D.Grid.Law

/-!
# The endpoint and the bridge between two nodes

§39.1 [inw:33.1]: between the node of `i` and the node of a late time the increment of the native
field is replaced by an independent standard vector, and the bridge, the seeds and all other draws
are kept. The statement is a finite Gaussian decomposition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The coefficient of the draw `j` in the standardized increment from the node `k` to the node
`k'`. -/
def endCoef (g : GridNodes n) (k k' : ℕ) (j : Fin n) : ℝ :=
  if k ≤ (j : ℕ) ∧ (j : ℕ) < k' then
    √(g.stepVar 1 j) / √(∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < k' then g.stepVar 1 i else 0)
  else 0

/-- The standardized increment `Z` of the native field from the node `k` to the node `k'`, §39.1
[inw:33.1]. -/
def endDraw (g : GridNodes n) (k k' : ℕ) (ω : GridSpace ι n Ωs) (x : ι) : ℝ :=
  ∑ j : Fin n, endCoef g k k' j * ω.2.1 j x

/-- The realization with the increment `Z` replaced by `z`; the seeds, the bridge and the other
draws are kept, §39.1 [inw:33.1]. -/
def setEnd (g : GridNodes n) (k k' : ℕ) (ω : GridSpace ι n Ωs) (z : ι → ℝ) : GridSpace ι n Ωs :=
  (ω.1, fun j x => ω.2.1 j x + endCoef g k k' j * (z x - endDraw g k k' ω x), ω.2.2)

/-- The realization with the final draw replaced. -/
def setLast (ω : GridSpace ι n Ωs) (f : ι → ℝ) : GridSpace ι n Ωs := (ω.1, ω.2.1, f)

variable [∀ k, MeasurableSpace (Ωs k)]

/-- An event of the past of a node reads the seeds up to the node and the draws before it only. -/
theorem gridPast_congr {k : ℕ} {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast k] E)
    {ω ω' : GridSpace ι n Ωs} (h1 : ∀ j : Fin (n + 1), (j : ℕ) ≤ k → ω.1 j = ω'.1 j)
    (h2 : ∀ j : Fin n, (j : ℕ) < k → ω.2.1 j = ω'.2.1 j) : ω ∈ E ↔ ω' ∈ E := by
  let r : GridSpace ι n Ωs →
      (∀ j : {j : Fin (n + 1) // (j : ℕ) ≤ k}, Ωs j.val) ×
        ({j : Fin n // (j : ℕ) < k} → ι → ℝ) :=
    fun ω => (fun j => ω.1 j.val, fun j => ω.2.1 j.val)
  have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) k ≤ MeasurableSpace.comap r inferInstance := by
    refine sup_le (iSup₂_le fun j hj => ?_) (iSup₂_le fun j hj => ?_)
    · have h : Measurable fun p : (∀ j : {j : Fin (n + 1) // (j : ℕ) ≤ k}, Ωs j.val) ×
          ({j : Fin n // (j : ℕ) < k} → ι → ℝ) => p.1 ⟨j, hj⟩ :=
        (measurable_pi_apply _).comp measurable_fst
      refine le_trans ?_ (MeasurableSpace.comap_mono h.comap_le)
      rw [MeasurableSpace.comap_comp]
      exact le_rfl
    · have h : Measurable fun p : (∀ j : {j : Fin (n + 1) // (j : ℕ) ≤ k}, Ωs j.val) ×
          ({j : Fin n // (j : ℕ) < k} → ι → ℝ) => p.2 ⟨j, hj⟩ :=
        (measurable_pi_apply _).comp measurable_snd
      refine le_trans ?_ (MeasurableSpace.comap_mono h.comap_le)
      rw [MeasurableSpace.comap_comp]
      exact le_rfl
  obtain ⟨t, -, rfl⟩ := hle E hE
  have hr : r ω = r ω' :=
    Prod.ext (funext fun j => h1 j.val j.property) (funext fun j => h2 j.val j.property)
  rw [Set.mem_preimage, Set.mem_preimage, hr]

/-- The squares of the coefficients of the endpoint sum to one. -/
private theorem bridge_sum_sq (g : GridNodes n) {k k' : ℕ} (hk : k < k') (hk' : k' ≤ n) :
    ∑ j : Fin n, endCoef g k k' j ^ 2 = 1 := by
  have hv : ∀ i : Fin n, 0 < g.stepVar 1 i := fun i => by
    have h : g.time i.castSucc < g.time i.succ := g.strictMono i.castSucc_lt_succ
    unfold GridNodes.stepVar remVar
    simpa using h
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ,
      w = fun i : Fin n => if k ≤ (i : ℕ) ∧ (i : ℕ) < k' then g.stepVar 1 i else 0 := ⟨_, rfl⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    rw [hw]
    dsimp only
    split_ifs
    exacts [(hv i).le, le_rfl]
  have hV : 0 < ∑ i, w i := by
    have hkn : k < n := lt_of_lt_of_le hk hk'
    refine Finset.sum_pos' (fun i _ => hw0 i) ⟨⟨k, hkn⟩, Finset.mem_univ _, ?_⟩
    rw [hw]
    dsimp only
    rw [ite_eq_left ⟨le_rfl, hk⟩]
    exact hv _
  have h : ∀ j, endCoef g k k' j ^ 2 = w j / ∑ i, w i := by
    intro j
    unfold endCoef
    rw [hw]
    dsimp only
    rw [hw] at hV
    split_ifs
    · rw [div_pow, Real.sq_sqrt (hv j).le, Real.sq_sqrt hV.le]
    · simp
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_div]
  exact div_self hV.ne'

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The rules of the replacement of the endpoint: the new endpoint is `z`, the endpoint of the
realization gives it back, and a second replacement forgets the first, §39.1 [inw:33.1]. -/
theorem setEnd_spec (g : GridNodes n) {k k' : ℕ} (hk : k < k') (hk' : k' ≤ n)
    (ω : GridSpace ι n Ωs) (z z' : ι → ℝ) :
    endDraw g k k' (setEnd g k k' ω z) = z ∧ setEnd g k k' ω (endDraw g k k' ω) = ω ∧
      setEnd g k k' (setEnd g k k' ω z) z' = setEnd g k k' ω z' := by
  have hend : endDraw g k k' (setEnd g k k' ω z) = z := by
    funext x
    have h : ∀ j : Fin n,
        endCoef g k k' j * (ω.2.1 j x + endCoef g k k' j * (z x - endDraw g k k' ω x)) =
          endCoef g k k' j * ω.2.1 j x +
            endCoef g k k' j ^ 2 * (z x - endDraw g k k' ω x) := fun j => by ring
    have hx : endDraw g k k' (setEnd g k k' ω z) x = ∑ j : Fin n,
        endCoef g k k' j * (ω.2.1 j x + endCoef g k k' j * (z x - endDraw g k k' ω x)) := by
      simp only [endDraw, setEnd]
    have hy : ∑ j : Fin n, endCoef g k k' j * ω.2.1 j x = endDraw g k k' ω x := by
      simp only [endDraw]
    rw [hx, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.sum_mul,
      bridge_sum_sq g hk hk', hy]
    ring
  refine ⟨hend, ?_, ?_⟩
  · refine Prod.ext rfl (Prod.ext (funext fun j => funext fun x => ?_) rfl)
    simp [setEnd]
  · refine Prod.ext rfl (Prod.ext (funext fun j => funext fun x => ?_) rfl)
    have h : ∀ (η : GridSpace ι n Ωs) (y : ι → ℝ),
        (setEnd g k k' η y).2.1 j x =
          η.2.1 j x + endCoef g k k' j * (y x - endDraw g k k' η x) := fun η y => by
      simp only [setEnd]
    rw [h, h, h, hend]
    ring

/-- The characteristic function of the standard Gaussian law on the line. -/
private theorem bridge_char_real (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 ^ 2 : ℝ) : ℂ) / 2) := by
  have h : (L : ℝ → ℝ) = fun x => L 1 * x := by
    funext x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [charFunDual_eq_charFun_map_one, h, gaussianReal_map_const_mul, charFun_gaussianReal]
  congr 1
  simp [neg_div]

/-- The characteristic function of independent standard Gaussian vectors, one for each step. -/
private theorem bridge_char [DecidableEq ι] (L : StrongDual ℝ (Fin n → ι → ℝ)) :
    charFunDual (Measure.pi fun _ : Fin n => stdGauss ι) L =
      Complex.exp (-((∑ i, ∑ x, L (Pi.single i (Pi.single x 1)) ^ 2 : ℝ) : ℂ) / 2) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h : ∀ M : StrongDual ℝ (ι → ℝ), charFunDual (stdGauss ι) M =
      Complex.exp (∑ x, -((M (Pi.single x 1) ^ 2 : ℝ) : ℂ) / 2) := by
    intro M
    unfold stdGauss
    rw [charFunDual_pi, Complex.exp_sum]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [bridge_char_real, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  rw [charFunDual_pi]
  simp_rw [h]
  rw [← Complex.exp_sum]
  congr 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-- Replacing the component of the draws along a unit vector `c` by an independent standard vector
keeps the law of the draws. -/
private theorem bridge_draws (c : Fin n → ℝ) (h1 : ∑ i, c i ^ 2 = 1) :
    MeasurePreserving
      (fun p : (Fin n → ι → ℝ) × (ι → ℝ) => fun j x =>
        p.1 j x + c j * (p.2 x - ∑ i, c i * p.1 i x))
      ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι))
      (Measure.pi fun _ : Fin n => stdGauss ι) := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  let B : (ι → ℝ) →L[ℝ] (Fin n → ι → ℝ) :=
    ContinuousLinearMap.pi fun j => c j • ContinuousLinearMap.id ℝ (ι → ℝ)
  let S : (Fin n → ι → ℝ) →L[ℝ] (ι → ℝ) := ∑ i, c i • ContinuousLinearMap.proj i
  let A : (Fin n → ι → ℝ) × (ι → ℝ) →L[ℝ] (Fin n → ι → ℝ) :=
    ContinuousLinearMap.fst ℝ _ _ +
      B.comp (ContinuousLinearMap.snd ℝ _ _ - S.comp (ContinuousLinearMap.fst ℝ _ _))
  have hA : ∀ p, A p = p.1 + B (p.2 - S p.1) := fun p => by
    simp only [A, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hfun : (fun p : (Fin n → ι → ℝ) × (ι → ℝ) => fun j x =>
      p.1 j x + c j * (p.2 x - ∑ i, c i * p.1 i x)) = A := by
    funext p j x
    rw [hA]
    simp [B, S, Finset.sum_apply]
  rw [hfun]
  refine ⟨A.continuous.measurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [charFunDual_map, charFunDual_prod, bridge_char, bridge_char]
  have h2 : charFunDual (stdGauss ι) ((L.comp A).comp (ContinuousLinearMap.inr ℝ _ _)) =
      Complex.exp (-((∑ x, L (B (Pi.single x 1)) ^ 2 : ℝ) : ℂ) / 2) := by
    unfold stdGauss
    rw [charFunDual_pi]
    simp_rw [bridge_char_real]
    rw [← Complex.exp_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ContinuousLinearMap.inr_apply, hA, map_zero, sub_zero, zero_add]
  rw [h2, ← Complex.exp_add, ← add_div, ← neg_add, ← Complex.ofReal_add]
  congr 4
  -- the images of the coordinate vectors
  have hB : ∀ z : ι → ℝ, L (B z) = ∑ k, c k * L (Pi.single k z) := by
    intro z
    have h : B z = ∑ k, c k • (Pi.single k z : Fin n → ι → ℝ) := by
      simp_rw [← Pi.single_smul]
      rw [Finset.univ_sum_single fun k => c k • z]
      funext k
      simp [B]
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have hS : ∀ (i : Fin n) (z : ι → ℝ), S (Pi.single i z) = c i • z := by
    intro i z
    simp only [S, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, smul_zero]
    · simp
  have hv : ∀ (i : Fin n) (x : ι),
      ((L.comp A).comp (ContinuousLinearMap.inl ℝ _ _)) (Pi.single i (Pi.single x 1)) =
        L (Pi.single i (Pi.single x 1)) - c i * L (B (Pi.single x 1)) := by
    intro i x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, hA]
    simp only [hS, zero_sub, map_add, map_neg, map_smul, smul_eq_mul]
    ring
  simp_rw [hv]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ i, (L (Pi.single i (Pi.single x 1)) - c i * L (B (Pi.single x 1))) ^ 2 =
      L (Pi.single i (Pi.single x 1)) ^ 2 -
        2 * L (B (Pi.single x 1)) * (c i * L (Pi.single i (Pi.single x 1))) +
        L (B (Pi.single x 1)) ^ 2 * c i ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hB, h1]
  ring

/-- **The endpoint and the bridge**, §39.1 [inw:33.1]: replacing the endpoint by an independent
standard vector keeps the law of the grid. -/
theorem setEnd_law (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    {k k' : ℕ} (hk : k < k') (hk' : k' ≤ n) :
    MeasurePreserving (fun p : GridSpace ι n Ωs × (ι → ℝ) => setEnd g k k' p.1 p.2)
      ((gridMeasure P).prod (stdGauss ι)) (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  -- the draws, the final draw and the new vector
  have h2 := ((bridge_draws (ι := ι) (endCoef g k k') (bridge_sum_sq g hk hk')).prod
    (MeasurePreserving.id (stdGauss ι))).comp
    (((measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => stdGauss ι) (stdGauss ι)
        (stdGauss ι)).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id (Measure.pi fun _ : Fin n => stdGauss ι)).prod
          (Measure.measurePreserving_swap (μ := stdGauss ι) (ν := stdGauss ι))).comp
        (measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => stdGauss ι) (stdGauss ι)
          (stdGauss ι))))
  -- the seeds are not moved
  exact ((MeasurePreserving.id (Measure.pi P)).prod h2).comp
    (measurePreserving_prodAssoc (Measure.pi P)
      ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι)) (stdGauss ι))

end AndersonEdge
