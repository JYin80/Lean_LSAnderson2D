module

public import Anderson2D.Grid.Law
public import Anderson2D.Return.JointSteps

/-!
# The block law of the window increments

On a window of grid steps and disjoint blocks of sites, the grid space splits as the product of
the other coordinates with independent standard Gaussian draws on each block (proof of Lemma 14).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open Anderson2D Anderson2D.Grid
open scoped ENNReal NNReal Classical

noncomputable section

namespace Anderson2D.Return

variable {L : ℕ} [NeZero L]

/-- Scaled increment `X^inc = Y (X_{k_T} − X_{k_τ})`. -/
def jointXinc {n : ℕ} {Ωs : Fin (n + 1) → Type*} (g : GridNodes n) (γ Y : ℝ) (kτ kT : ℕ)
    (ω : GridSpace (Site L) n Ωs) (x : Site L) : ℝ :=
  Y * (gridX g γ kT ω x - gridX g γ kτ ω x)

/-- Two sample points agree off the window blocks `[k_τ, k_T) × A_i`. -/
def JointAgreeOffBlocks {n : ℕ} {Ωs : Fin (n + 1) → Type*} {ι' : Type*} (kτ kT : ℕ)
    (A : ι' → Finset (Site L)) (ω ω' : GridSpace (Site L) n Ωs) : Prop :=
  ω.1 = ω'.1 ∧ ω.2.2 = ω'.2.2 ∧
    ∀ (j : Fin n) x, ¬ (kτ ≤ (j : ℕ) ∧ (j : ℕ) < kT ∧ ∃ i, x ∈ A i) → ω.2.1 j x = ω'.2.1 j x

/-- Window steps `k_τ ≤ j < k_T`. -/
abbrev jointWindow (n kτ kT : ℕ) := {j : Fin n // kτ ≤ (j : ℕ) ∧ (j : ℕ) < kT}

/-- Draw indices of one block. -/
abbrev jointBlockIdx (n kτ kT : ℕ) (A : Finset (Site L)) := jointWindow n kτ kT × A

/-- Draw indices off all blocks. -/
abbrev jointRestIdx {ι' : Type*} (n kτ kT : ℕ) (A : ι' → Finset (Site L)) :=
  {p : Fin n × Site L // ¬ (kτ ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < kT ∧ ∃ i, p.2 ∈ A i)}

/-! ### Coordinate reshuffles of i.i.d. draws -/

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
instance blockLaw_stdGauss_isProbabilityMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- Uncurrying `ℝ^{ι → κ} → ℝ^{ι × κ}` carries the product law `∏_i ∏_j ν` to `∏_{(i,j)} ν`. -/
private theorem blockLaw_mp_uncurry {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure ℝ)
    [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν) (Measure.pi fun _ : ι × κ => ν) := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have h : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext w
    simp [Set.mem_pi, MeasurableEquiv.coe_curry_symm, Prod.forall]
  rw [h, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ => ν (s p))).symm

/-- Currying `ℝ^{Σ_i κ_i} → ∏_i ℝ^{κ_i}` carries the product law `∏_{(i,j)} ν` to
`∏_i ∏_j ν`. -/
private theorem blockLaw_mp_piCurry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.piCurry fun i (_ : κ i) => ℝ)
      (Measure.pi fun _ : (Σ i, κ i) => ν) (Measure.pi fun i => Measure.pi fun _ : κ i => ν) := by
  have h : MeasurePreserving (MeasurableEquiv.piCurry fun i (_ : κ i) => ℝ).symm
      (Measure.pi fun i => Measure.pi fun _ : κ i => ν) (Measure.pi fun _ : (Σ i, κ i) => ν) := by
    refine ⟨(MeasurableEquiv.piCurry _).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [MeasurableEquiv.map_apply]
    have h : (MeasurableEquiv.piCurry fun i (_ : κ i) => ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s ⟨i, j⟩ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Sigma.forall,
        MeasurableEquiv.coe_piCurry_symm]
      exact Iff.rfl
    rw [h, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p : Σ i, κ i => ν (s p))).symm
  exact h.symm _

/-- For pairwise disjoint blocks, the draw indices `(j, x)` are the indices off the window blocks
together with the indices of the blocks `[k_τ, k_T) × A_i`, each in exactly one block. -/
def blockLaw_split {ι' : Type*} (n kτ kT : ℕ) (A : ι' → Finset (Site L))
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) :
    (jointRestIdx n kτ kT A ⊕ Σ i, jointBlockIdx n kτ kT (A i)) ≃ Fin n × Site L where
  toFun
    | .inl r => r.val
    | .inr b => (b.2.1.val, b.2.2.val)
  invFun p :=
    if h : kτ ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < kT ∧ ∃ i, p.2 ∈ A i then
      .inr ⟨h.2.2.choose, (⟨p.1, h.1, h.2.1⟩, ⟨p.2, h.2.2.choose_spec⟩)⟩
    else .inl ⟨p, h⟩
  left_inv := by
    rintro (r | ⟨i, j, x⟩)
    · simp [r.property]
    · have h : kτ ≤ (j.val : ℕ) ∧ (j.val : ℕ) < kT ∧ ∃ i, x.val ∈ A i :=
        ⟨j.property.1, j.property.2, i, x.property⟩
      simp only [h]
      have hi : h.2.2.choose = i := by
        by_contra hne
        exact Finset.disjoint_left.1 (hA hne) h.2.2.choose_spec x.property
      have key : ∀ (i' : ι') (hx : x.val ∈ A i'), i' = i →
          (Sum.inr ⟨i', (⟨j.val, h.1, h.2.1⟩, ⟨x.val, hx⟩)⟩ :
            jointRestIdx n kτ kT A ⊕ Σ i, jointBlockIdx n kτ kT (A i)) = .inr ⟨i, (j, x)⟩ := by
        rintro i' hx rfl
        rfl
      exact key _ _ hi
  right_inv := by
    intro p
    by_cases h : kτ ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < kT ∧ ∃ i, p.2 ∈ A i
    · simp [h]
    · simp [h]

/-- The draws `Fin n → Site L → ℝ` as the pair (draws off the window blocks, draws on each
block), through `blockLaw_split`. -/
def blockLaw_draws {ι' : Type*} [Fintype ι'] (n kτ kT : ℕ) (A : ι' → Finset (Site L))
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) :
    (Fin n → Site L → ℝ) ≃ᵐ
      (jointRestIdx n kτ kT A → ℝ) × ∀ i, jointBlockIdx n kτ kT (A i) → ℝ :=
  (MeasurableEquiv.curry (Fin n) (Site L) ℝ).symm.trans <|
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (blockLaw_split n kτ kT A hA)).symm.trans <|
      (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).trans <|
        MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
          (MeasurableEquiv.piCurry fun i (_ : jointBlockIdx n kτ kT (A i)) => ℝ)

/-- The grid space as ((seeds, draws off the window blocks, final draw), draws on each block). -/
def blockLaw_equiv {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    {ι' : Type*} [Fintype ι'] (kτ kT : ℕ) (A : ι' → Finset (Site L))
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) :
    GridSpace (Site L) n Ωs ≃ᵐ
      (((∀ k, Ωs k) × (jointRestIdx n kτ kT A → ℝ) × (Site L → ℝ)) ×
        ∀ i, jointBlockIdx n kτ kT (A i) → ℝ) where
  toFun ω := ((ω.1, (blockLaw_draws n kτ kT A hA ω.2.1).1, ω.2.2),
    (blockLaw_draws n kτ kT A hA ω.2.1).2)
  invFun p := (p.1.1, (blockLaw_draws n kτ kT A hA).symm (p.1.2.1, p.2), p.1.2.2)
  left_inv ω := by simp
  right_inv p := by simp
  measurable_toFun := by
    have hD := (blockLaw_draws (L := L) n kτ kT A hA).measurable
    dsimp only [Equiv.coe_fn_mk]
    fun_prop
  measurable_invFun := by
    have hD := (blockLaw_draws (L := L) n kτ kT A hA).symm.measurable
    dsimp only [Equiv.coe_fn_symm_mk]
    fun_prop

/-- `blockLaw_equiv` carries the grid law to the product of the law of the seeds, the draws off
the blocks and the final draw with independent standard Gaussian draws on each block. -/
theorem blockLaw_equiv_measurePreserving {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {ι' : Type*} [Fintype ι'] (kτ kT : ℕ) (A : ι' → Finset (Site L))
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) :
    MeasurePreserving (blockLaw_equiv (Ωs := Ωs) kτ kT A hA) (gridMeasure P)
      (((Measure.pi P).prod ((stdGauss (jointRestIdx n kτ kT A)).prod (stdGauss (Site L)))).prod
        (Measure.pi fun i => stdGauss (jointBlockIdx n kτ kT (A i)))) := by
  set ν : Measure ℝ := gaussianReal 0 1
  have hD : MeasurePreserving (blockLaw_draws n kτ kT A hA)
      (Measure.pi fun _ : Fin n => stdGauss (Site L))
      ((stdGauss (jointRestIdx n kτ kT A)).prod
        (Measure.pi fun i => stdGauss (jointBlockIdx n kτ kT (A i)))) := by
    have h1 := blockLaw_mp_uncurry (ι := Fin n) (κ := Site L) ν
    have h2 := (measurePreserving_piCongrLeft (fun _ : Fin n × Site L => ν)
      (blockLaw_split n kτ kT A hA)).symm _
    have h3 := measurePreserving_sumPiEquivProdPi (X := fun _ :
      jointRestIdx n kτ kT A ⊕ Σ i, jointBlockIdx n kτ kT (A i) => ℝ) fun _ => ν
    have h4 := (MeasurePreserving.id (Measure.pi fun _ : jointRestIdx n kτ kT A => ν)).prod
      (blockLaw_mp_piCurry (κ := fun i => jointBlockIdx n kτ kT (A i)) ν)
    exact h4.comp (h3.comp (h2.comp h1))
  have hM : MeasurePreserving
      (Prod.map id (Prod.map (blockLaw_draws n kτ kT A hA) id) :
        GridSpace (Site L) n Ωs → _) (gridMeasure P)
      ((Measure.pi P).prod (((stdGauss (jointRestIdx n kτ kT A)).prod
        (Measure.pi fun i => stdGauss (jointBlockIdx n kτ kT (A i)))).prod (stdGauss (Site L)))) :=
    (MeasurePreserving.id _).prod (hD.prod (MeasurePreserving.id _))
  set μa := Measure.pi P
  set μr := stdGauss (jointRestIdx n kτ kT A)
  set μf := stdGauss (Site L)
  set μb := Measure.pi fun i => stdGauss (jointBlockIdx n kτ kT (A i))
  have g1 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μr μb μf)
  have g2 := (MeasurePreserving.id μa).prod ((MeasurePreserving.id μr).prod
    (Measure.measurePreserving_swap (μ := μb) (ν := μf)))
  have g3 := (MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μr μf μb).symm _)
  have g4 := (measurePreserving_prodAssoc μa (μr.prod μf) μb).symm _
  exact g4.comp (g3.comp (g2.comp (g1.comp hM)))

omit [NeZero L] in
/-- For `k ≤ m`, the increment `X_m − X_k` is the weighted sum `Σ_{k ≤ j < m} √v_j g_j` of the
draws of the window steps. -/
private theorem blockLaw_gridX_sub {n : ℕ} {Ωs : Fin (n + 1) → Type*} (g : GridNodes n) (γ : ℝ)
    {k m : ℕ} (hkm : k ≤ m) (ω : GridSpace (Site L) n Ωs) (x : Site L) :
    gridX g γ m ω x - gridX g γ k ω x =
      ∑ j : jointWindow n k m, Real.sqrt (g.stepVar γ j.val) * ω.2.1 j.val x := by
  rw [gridX, gridX, ← Finset.sum_sub_distrib]
  have h : ∀ j : Fin n, ((if (j : ℕ) < m then Real.sqrt (g.stepVar γ j) * ω.2.1 j x else 0) -
      if (j : ℕ) < k then Real.sqrt (g.stepVar γ j) * ω.2.1 j x else 0) =
      if k ≤ (j : ℕ) ∧ (j : ℕ) < m then Real.sqrt (g.stepVar γ j) * ω.2.1 j x else 0 := by
    intro j
    by_cases h₁ : (j : ℕ) < k
    · rw [ite_eq_left (lt_of_lt_of_le h₁ hkm), ite_eq_left h₁, sub_self,
        ite_eq_right fun h => by omega]
    · by_cases h₂ : (j : ℕ) < m
      · rw [ite_eq_left h₂, ite_eq_right h₁, sub_zero, ite_eq_left ⟨by omega, h₂⟩]
      · rw [ite_eq_right h₂, ite_eq_right h₁, sub_zero, ite_eq_right fun h => h₂ h.2]
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun j => by simp) _

/-- The block law of the proof of Lemma 14: the grid space is the product of the
seeds, the draws off the blocks and the final draw with independent standard Gaussian draws on
each window block; the past at `k_τ` depends only on the first factor, the increment on a block is
the weighted sum of its block draws, off the blocks it depends only on the first factor, and two
points with the same first factor agree off the window blocks (for `k_τ ≤ k_T`). -/
theorem joint_blockLaw {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {ι' : Type*} [Fintype ι'] (A : ι' → Finset (Site L))
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (g : GridNodes n) (γ : ℝ)
    (kτ kT : Fin (n + 1)) (hk : kτ ≤ kT) :
    ∃ e : GridSpace (Site L) n Ωs ≃ᵐ
        (((∀ k, Ωs k) × (jointRestIdx n kτ kT A → ℝ) × (Site L → ℝ)) ×
          ∀ i, jointBlockIdx n kτ kT (A i) → ℝ),
      MeasurePreserving e (gridMeasure P)
        (((Measure.pi P).prod ((stdGauss (jointRestIdx n kτ kT A)).prod (stdGauss (Site L)))).prod
          (Measure.pi fun i => stdGauss (jointBlockIdx n kτ kT (A i)))) ∧
      gridPast (ι := Site L) (Ωs := Ωs) kτ ≤
        MeasurableSpace.comap (fun ω => (e ω).1) inferInstance ∧
      (∀ ω i (x : A i), gridX g γ kT ω x - gridX g γ kτ ω x =
          ∑ j : jointWindow n kτ kT, Real.sqrt (g.stepVar γ j.1) * (e ω).2 i (j, x)) ∧
      (∀ x, (∀ i, x ∉ A i) →
        Measurable[MeasurableSpace.comap (fun ω => (e ω).1) inferInstance]
          (fun ω => gridX g γ kT ω x - gridX g γ kτ ω x)) ∧
      ∀ ω ω' : GridSpace (Site L) n Ωs, (e ω).1 = (e ω').1 →
        JointAgreeOffBlocks kτ kT A ω ω' := by
  set E := blockLaw_equiv (Ωs := Ωs) (kτ : ℕ) kT A hA with hE
  have hF : Measurable[MeasurableSpace.comap (fun ω => (E ω).1) inferInstance]
      (fun ω => (E ω).1) := comap_measurable _
  refine ⟨E, blockLaw_equiv_measurePreserving P kτ kT A hA, ?_, ?_, ?_, ?_⟩
  · refine sup_le (iSup₂_le fun j _ => ?_) (iSup₂_le fun j hj => ?_)
    · exact (((measurable_pi_apply j).comp measurable_fst).comp hF).comap_le
    · have hjx : ∀ x, ¬ ((kτ : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < kT ∧ ∃ i, x ∈ A i) :=
        fun x h => by omega
      have hr : Measurable fun (r : jointRestIdx n kτ kT A → ℝ) (x : Site L) =>
          r ⟨(j, x), hjx x⟩ := by fun_prop
      exact ((hr.comp (measurable_fst.comp measurable_snd)).comp hF).comap_le
  · intro ω i x
    exact blockLaw_gridX_sub g γ (hk : (kτ : ℕ) ≤ kT) ω x
  · intro x hx
    have hd : ∀ j : Fin n,
        Measurable[MeasurableSpace.comap (fun ω => (E ω).1) inferInstance]
          (fun ω : GridSpace (Site L) n Ωs => ω.2.1 j x) := fun j =>
      ((measurable_pi_apply (⟨(j, x), fun h => hx h.2.2.choose h.2.2.choose_spec⟩ :
        jointRestIdx n kτ kT A)).comp (measurable_fst.comp measurable_snd)).comp hF
    have hX : ∀ k : ℕ,
        Measurable[MeasurableSpace.comap (fun ω => (E ω).1) inferInstance]
          (fun ω : GridSpace (Site L) n Ωs => gridX g γ k ω x) := fun k => by
      unfold gridX
      refine Finset.measurable_sum _ fun j _ => ?_
      by_cases h : (j : ℕ) < k
      · simp only [h, ↓reduceIte]
        exact (hd j).const_mul _
      · simp only [h, ↓reduceIte]
        exact measurable_const
    exact (hX _).sub (hX _)
  · intro ω ω' h
    have h' : (ω.1, (blockLaw_draws (L := L) n kτ kT A hA ω.2.1).1, ω.2.2) =
        (ω'.1, (blockLaw_draws n kτ kT A hA ω'.2.1).1, ω'.2.2) := h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    exact ⟨h1, h3, fun j x hjx => congrFun h2 ⟨(j, x), hjx⟩⟩

end Anderson2D.Return
