module

public import AndersonEdge.Assembly.Late
public import AndersonEdge.Density.Bridge
public import AndersonEdge.Density.Cell
public import AndersonEdge.Density.Patch
public import AndersonEdge.Density.Rows

/-!
# The density comparison on a native grid

§39 [sec:determinant]: the sections of an event at the node `k'` of a late time by the anchored
coordinates. The kept squares, their number and the field at the node `k` of `i` are functions of
the past at `k`. The parameters `V` of the inverse maps and the Gaussian vector of (39.3) [eq:D10]
are functions of the final draw, which no event of the past at `k'` sees.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D.Grid Anderson2D.Spatial
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- The data of the anchored coordinates of §39 [sec:determinant] on a grid. -/
structure SecData (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) where
  /-- The grid. -/
  g : GridNodes n
  /-- The node of the time `i`. -/
  k : ℕ
  /-- The node of the late time. -/
  k' : ℕ
  /-- The coefficient of the first part in `X' = aX + sZ`. -/
  a : ℝ
  /-- The coefficient of the new part. -/
  s : ℝ
  /-- The standardized field at `i`. -/
  X : GridSpace (Site l) n Ωs → Site l → ℝ
  /-- The number of labels. -/
  m : ℕ
  /-- The square with its flow. -/
  cell : FlowCell
  /-- The square about the site of a label. -/
  pt : GridSpace (Site l) n Ωs → Fin m → Sq cell.side → Site l
  /-- The labels that are kept, §39 [sec:determinant]. -/
  keep : GridSpace (Site l) n Ωs → Finset (Fin m)
  /-- The deviation `σ` of (30.2) [eq:D3]. -/
  σ : ℝ
  /-- The rate `R`. -/
  R : ℝ

namespace SecData

variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (D : SecData l n Ωs)

/-- The field `X' = aX + sZ` at the late time. -/
def out (ω : GridSpace (Site l) n Ωs) : Site l → ℝ := D.a • D.X ω + D.s • endDraw D.g D.k D.k' ω

open Classical in
/-- Two sites for each label, all different if the torus has enough sites. -/
def ix : Fin D.m ⊕ Fin D.m → Site l := Classical.epsilon fun e => Function.Injective e

/-- The parameter `V_j ∈ [−σ, σ]` of the inverse map on the square `j`, §39.1 [inw:33.1]. -/
def V (ω : GridSpace (Site l) n Ωs) (j : Fin D.m) : ℝ :=
  max (-D.σ) (min D.σ (ω.2.2 (D.ix (.inl j))))

/-- The Gaussian part `X^{(2)}` of the shift, with the deviation `e^{−20R}`, (39.3) [eq:D10]. -/
def small (ω : GridSpace (Site l) n Ωs) (j : Fin D.m) : ℝ :=
  Real.exp (-(20 * D.R)) * ω.2.2 (D.ix (.inr j))

/-- The effective shift `x_j` of `ω` relative to the anchor `ω₀`, (39.2) [eq:D9]. -/
def eff (ω₀ ω : GridSpace (Site l) n Ωs) (j : Fin D.m) : ℝ :=
  D.cell.x (D.V ω j - D.V ω₀ j) (D.out ω₀ ∘ D.pt ω₀ j)

/-- The section through `ω₀`, §39.2 [inw:33.2]: the past at `i` and the bridge are those of `ω₀`,
the field at the late time is moved along the flows of the kept squares, and `|X^{(2)}| ≤ σ√σ/2`.
-/
def sec (ω₀ : GridSpace (Site l) n Ωs) : Set (GridSpace (Site l) n Ωs) :=
  {ω | (∃ z f, ω = setLast (setEnd D.g D.k D.k' ω₀ z) f) ∧
    D.out ω = patchMove (D.keep ω₀) (D.pt ω₀) (fun j => D.cell.Φ (D.V ω j - D.V ω₀ j)) (D.out ω₀) ∧
    ∀ j ∈ D.keep ω₀, |D.small ω j| ≤ D.σ * √D.σ / 2}

/-- The kept labels in increasing order. -/
def lab (ω₀ : GridSpace (Site l) n Ωs) : Fin (D.keep ω₀).card ↪ Fin D.m :=
  ((D.keep ω₀).orderEmbOfFin rfl).toEmbedding

/-- The sections with the shifts `X^{(1)} = x − ξ − X^{(2)}`, `ξ = V(ω₀)`, and `X^{(2)}`, (39.3)
[eq:D10]. -/
def sections : Sections (GridSpace (Site l) n Ωs) where
  num ω₀ := (D.keep ω₀).card
  sec := D.sec
  shift ω₀ ω := (fun i => D.eff ω₀ ω (D.lab ω₀ i) - D.V ω₀ (D.lab ω₀ i) - D.small ω (D.lab ω₀ i),
    fun i => D.small ω (D.lab ω₀ i))

/-- The outputs that pass the tests on all kept squares, and the squares are disjoint. -/
def good (ρ W : ℝ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | Apart (D.keep ω) (D.pt ω) ∧ ∀ j ∈ D.keep ω, D.out ω ∘ D.pt ω j ∈
    goodOut D.a D.s ρ W D.cell.Dom D.cell.b D.cell.Φ (D.X ω ∘ D.pt ω j)}

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The structural properties: the nodes, `a² + s² = 1`, and everything except the late field is
known at `i`. -/
structure Known : Prop where
  /-- The nodes. -/
  nodes : D.k < D.k' ∧ D.k' ≤ n
  /-- The coefficients. -/
  unit : D.a ^ 2 + D.s ^ 2 = 1 ∧ 0 < D.s
  /-- The field at `i`. -/
  field : Measurable[gridPast D.k] D.X
  /-- The squares. -/
  pts : ∀ j v, Measurable[gridPast D.k] fun ω => D.pt ω j v
  /-- The kept labels. -/
  kept : ∀ K, MeasurableSet[gridPast D.k] {ω | D.keep ω = K}

end SecData

/-! ### Realizations with another endpoint or another final draw -/

section Rules

variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- An event of the past at `k` does not see the endpoint of an increment that starts at `k`. -/
private theorem gridRow_setEnd_past {g : GridNodes n} {k k' : ℕ}
    {E : Set (GridSpace (Site l) n Ωs)} (hE : MeasurableSet[gridPast k] E)
    (ω : GridSpace (Site l) n Ωs) (z : Site l → ℝ) : setEnd g k k' ω z ∈ E ↔ ω ∈ E := by
  refine gridPast_congr hE (fun _ _ => by simp only [setEnd]) fun j hj => funext fun x => ?_
  have h : endCoef g k k' j = 0 := by
    unfold endCoef
    exact ite_eq_right fun h => by omega
  simp only [setEnd, h, zero_mul, add_zero]

/-- An event of the past at a node does not see the final draw. -/
private theorem gridRow_setLast_past {k : ℕ} {E : Set (GridSpace (Site l) n Ωs)}
    (hE : MeasurableSet[gridPast k] E) (ω : GridSpace (Site l) n Ωs) (f : Site l → ℝ) :
    setLast ω f ∈ E ↔ ω ∈ E :=
  gridPast_congr hE (fun _ _ => by simp only [setLast]) fun _ _ => by simp only [setLast]

/-- A function of the past at `k` does not change with the endpoint. -/
private theorem gridRow_setEnd_fun {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β]
    {g : GridNodes n} {k k' : ℕ} {f : GridSpace (Site l) n Ωs → β} (hf : Measurable[gridPast k] f)
    (ω : GridSpace (Site l) n Ωs) (z : Site l → ℝ) : f (setEnd g k k' ω z) = f ω :=
  (gridRow_setEnd_past (E := f ⁻¹' {f ω}) (hf (measurableSet_singleton _)) ω z).2 rfl

/-- A function of the past at a node does not change with the final draw. -/
private theorem gridRow_setLast_fun {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β]
    {k : ℕ} {f : GridSpace (Site l) n Ωs → β} (hf : Measurable[gridPast k] f)
    (ω : GridSpace (Site l) n Ωs) (z : Site l → ℝ) : f (setLast ω z) = f ω :=
  (gridRow_setLast_past (E := f ⁻¹' {f ω}) (hf (measurableSet_singleton _)) ω z).2 rfl

end Rules

/-- The law of `X'` for a fixed `X` is a probability measure. -/
private theorem gridRow_condLaw_prob {κ : Type} [Fintype κ] (a s : ℝ) (X : κ → ℝ) :
    IsProbabilityMeasure (condLaw a s X) := by
  have : IsProbabilityMeasure (stdGauss κ) := by unfold stdGauss; infer_instance
  unfold condLaw
  infer_instance

/-- The uniform law on an interval is a probability measure. -/
private theorem gridRow_intervalLaw_prob {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (intervalLaw a) := by
  constructor
  rw [intervalLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), show (2 * a)⁻¹ * (a - -a) = 1 by field_simp; ring,
    ENNReal.ofReal_one]

/-- The increment between two nodes does not read the final draw. -/
private theorem gridRow_endDraw_setLast {l n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n)
    (k k' : ℕ) (ω : GridSpace (Site l) n Ωs) (f : Site l → ℝ) :
    endDraw g k k' (setLast ω f) = endDraw g k k' ω := by
  funext x
  simp only [endDraw, setLast]

/-- Replacements of the final draw on both sides of a replacement of the endpoint: the last one
counts. -/
private theorem gridRow_setLast_setEnd {l n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n)
    (k k' : ℕ) (ω : GridSpace (Site l) n Ωs) (f f' z : Site l → ℝ) :
    setLast (setEnd g k k' (setLast ω f') z) f = setLast (setEnd g k k' ω z) f := by
  have h := gridRow_endDraw_setLast g k k' ω f'
  unfold setEnd
  rw [h]
  simp only [setLast]

/-- The field at the late time does not read the final draw. -/
private theorem gridRow_out_setLast {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {D : SecData l n Ωs} (hD : D.Known)
    (ω : GridSpace (Site l) n Ωs) (f : Site l → ℝ) : D.out (setLast ω f) = D.out ω := by
  unfold SecData.out
  rw [gridRow_setLast_fun hD.field, gridRow_endDraw_setLast]

/-- The sites of the labels are different if the torus has enough sites. -/
private theorem gridRow_ix {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (D : SecData l n Ωs)
    (hm : 2 * D.m ≤ l ^ 2) : Function.Injective D.ix := by
  have h1 : Fintype.card (Fin D.m ⊕ Fin D.m) ≤ Fintype.card (Site l) := by
    have h2 : Fintype.card (Site l) = l ^ 2 :=
      (Fintype.card_prod (ZMod l) (ZMod l)).trans (by rw [ZMod.card, sq])
    rw [h2, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    exact hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h1
  exact Classical.epsilon_spec (p := fun e : Fin D.m ⊕ Fin D.m → Site l => Function.Injective e)
    ⟨e, e.injective⟩

/-- Every value of the parameters in the interval and of the Gaussian vector is taken by a final
draw. -/
private theorem gridRow_real {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (D : SecData l n Ωs)
    (hm : 2 * D.m ≤ l ^ 2) (w : (Fin D.m → ℝ) × (Fin D.m → ℝ)) (hw : ∀ j, |w.1 j| ≤ D.σ) :
    ∃ f : Site l → ℝ, ∀ ω', (∀ j, D.V (setLast ω' f) j = w.1 j) ∧
      ∀ j, D.small (setLast ω' f) j = Real.exp (-(20 * D.R)) * w.2 j := by
  have hix := gridRow_ix D hm
  refine ⟨Function.extend D.ix (Sum.elim w.1 w.2) 0, fun ω' => ⟨fun j => ?_, fun j => ?_⟩⟩
  · unfold SecData.V setLast
    simp only [hix.extend_apply, Sum.elim_inl]
    have h := abs_le.1 (hw j)
    rw [min_eq_right h.2, max_eq_right h.1]
  · unfold SecData.small setLast
    simp only [hix.extend_apply, Sum.elim_inr]

/-- **(39.3) [eq:D10] on a native grid**, §39 [sec:determinant]: every event of the past at the late
node that is contained in the good outputs satisfies the density comparison for its sections, with
the interval of radius `σ(1 + √σ)` and the Gaussian deviation `e^{−20R}`. -/
theorem grid_row {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (D : SecData l n Ωs)
    (hD : D.Known) {ρ Λ W : ℝ} (hc : D.cell.Ok ρ Λ) {E : Set (GridSpace (Site l) n Ωs)}
    (hE : MeasurableSet[gridPast D.k'] E) (hg : E ⊆ D.good ρ W) (hm : E.Nonempty → 2 * D.m ≤ l ^ 2)
    (hr : ∀ ω ∈ E, LossRow (D.keep ω).card D.σ D.R D.s ρ Λ W) :
    DensityRow (gridMeasure P) E D.sections (wideDev D.σ) D.R := by
  classical
  intro N hN
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (stdGauss (Fin D.m)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by unfold gridMeasure; infer_instance
  obtain ⟨hk, hk'⟩ := hD.nodes
  obtain ⟨has, hs⟩ := hD.unit
  have hEm : MeasurableSet E := gridPast_le _ _ hE
  obtain ⟨B, hB⟩ : ∃ B, B = ⨆ ω₀ ∈ E, centeredLaw (D.sections.num ω₀) (wideDev D.σ) D.R (N ω₀) :=
    ⟨_, rfl⟩
  rw [← hB]
  have hset := setEnd_law (ι := Site l) P D.g hk hk'
  have hE1 : gridMeasure P E = ∫⁻ ω, stdGauss (Site l) {z | setEnd D.g D.k D.k' ω z ∈ E}
      ∂gridMeasure P := by
    rw [← hset.measure_preimage hEm.nullMeasurableSet, Measure.prod_apply (hset.measurable hEm)]
    rfl
  suffices h : ∀ ω, stdGauss (Site l) {z | setEnd D.g D.k D.k' ω z ∈ E} ≤ 2 * B by
    rw [hE1]
    refine (lintegral_mono h).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  intro ω
  -- the functions of the past at `i`
  have hX : ∀ z, D.X (setEnd D.g D.k D.k' ω z) = D.X ω := gridRow_setEnd_fun hD.field ω
  have hp : ∀ z, D.pt (setEnd D.g D.k D.k' ω z) = D.pt ω := fun z =>
    funext fun j => funext fun v => gridRow_setEnd_fun (hD.pts j v) ω z
  have hK : ∀ z, D.keep (setEnd D.g D.k D.k' ω z) = D.keep ω := fun z =>
    (gridRow_setEnd_past (hD.kept (D.keep ω)) ω z).2 rfl
  have hp' : ∀ ω f, D.pt (setLast ω f) = D.pt ω := fun ω z =>
    funext fun j => funext fun v => gridRow_setLast_fun (hD.pts j v) ω z
  have hK' : ∀ ω f, D.keep (setLast ω f) = D.keep ω := fun ω z =>
    (gridRow_setLast_past (hD.kept (D.keep ω)) ω z).2 rfl
  have hout' : ∀ ω f, D.out (setLast ω f) = D.out ω := gridRow_out_setLast hD
  -- the event in the coordinate `y = aX + sz`
  obtain ⟨Yy, hYy⟩ : ∃ Yy : (Site l → ℝ) → GridSpace (Site l) n Ωs,
      Yy = fun y => setEnd D.g D.k D.k' ω (D.s⁻¹ • (y - D.a • D.X ω)) := ⟨_, rfl⟩
  have hYm : Measurable Yy := by
    rw [hYy]
    exact hset.measurable.comp (measurable_const.prodMk (by fun_prop))
  obtain ⟨A, hA⟩ : ∃ A, A = Yy ⁻¹' E := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ hYm hEm
  have hYout : ∀ y, D.out (Yy y) = y := fun y => by
    unfold SecData.out
    rw [hYy]
    simp only [hX, (setEnd_spec D.g hk hk' ω _ 0).1]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hYK : ∀ y, D.keep (Yy y) = D.keep ω := fun y => by rw [hYy]; exact hK _
  have hYp : ∀ y, D.pt (Yy y) = D.pt ω := fun y => by rw [hYy]; exact hp _
  have hYX : ∀ y, D.X (Yy y) = D.X ω := fun y => by rw [hYy]; exact hX _
  have hEA : stdGauss (Site l) {z | setEnd D.g D.k D.k' ω z ∈ E} =
      condLaw D.a D.s (D.X ω) A := by
    unfold condLaw
    rw [Measure.map_apply (by fun_prop) hAm, hA, hYy]
    refine congrArg (stdGauss (Site l)) (Set.ext fun z => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  rw [hEA]
  have := gridRow_condLaw_prob D.a D.s (D.X ω)
  rcases A.eq_empty_or_nonempty with h0 | ⟨y₁, hy₁⟩
  · rw [h0, measure_empty]; exact zero_le
  have hYE : ∀ y ∈ A, Yy y ∈ E := fun y hy => by rw [hA] at hy; exact hy
  obtain ⟨hap, -⟩ := hg (hYE _ hy₁)
  rw [hYK, hYp] at hap
  have hgood : ∀ y ∈ A, ∀ j ∈ D.keep ω, y ∘ D.pt ω j ∈
      goodOut D.a D.s ρ W D.cell.Dom D.cell.b D.cell.Φ (D.X ω ∘ D.pt ω j) := fun y hy j hj => by
    have h := (hg (hYE y hy)).2 j (by rw [hYK]; exact hj)
    rwa [hYout, hYp, hYX] at h
  have hrow := hr _ (hYE _ hy₁)
  rw [hYK] at hrow
  obtain ⟨⟨hσ, hσρ⟩, ⟨hΛ, hW, hρΛ, h4⟩, htail, hloss⟩ := hrow
  have hρ : 0 ≤ ρ := by linarith
  have hδ : 0 ≤ ρ * Λ := mul_nonneg hρ hΛ
  have hF := hc.flow
  have := gridRow_intervalLaw_prob hσ
  have hreal := gridRow_real D (hm ⟨_, hYE _ hy₁⟩)
  -- the parameters
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (Measure.pi fun _ : Fin D.m => intervalLaw D.σ).prod
      (stdGauss (Fin D.m)) := ⟨_, rfl⟩
  have : IsProbabilityMeasure lam := by rw [hlam]; infer_instance
  obtain ⟨I, hI⟩ : ∃ I : Set ((Fin D.m → ℝ) × (Fin D.m → ℝ)), I = {w | (∀ j, |w.1 j| ≤ D.σ) ∧
      ∀ j ∈ D.keep ω, |Real.exp (-(20 * D.R)) * w.2 j| ≤ D.σ * √D.σ / 2} := ⟨_, rfl⟩
  have hIm : MeasurableSet I := by
    rw [hI, Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (by fun_prop) measurable_const
  obtain ⟨F, hFd⟩ : ∃ F : (Fin D.m → ℝ) × (Fin D.m → ℝ) → (Site l → ℝ) → Site l → ℝ,
      F = fun w y => patchMove (D.keep ω) (D.pt ω) (fun j => D.cell.Φ (-w.1 j)) y := ⟨_, rfl⟩
  have hFm : Measurable fun p : ((Fin D.m → ℝ) × (Fin D.m → ℝ)) × (Site l → ℝ) => F p.1 p.2 := by
    rw [hFd]
    have h : Measurable fun p : ((Fin D.m → ℝ) × (Fin D.m → ℝ)) × (Site l → ℝ) =>
        ((fun j => -p.1.1 j, p.2) : (Fin D.m → ℝ) × (Site l → ℝ)) := by fun_prop
    exact (patchMove_meas (D.keep ω) (D.pt ω) hF.meas_flow).comp h
  have hgm : ∀ X₀, MeasurableSet (goodOut D.a D.s ρ W D.cell.Dom D.cell.b D.cell.Φ X₀) := fun X₀ =>
    measurable_prodMk_left (goodOut_meas hF D.a D.s W)
  have hmove : ∀ w ∈ I, Set.InjOn (F w) A ∧ condLaw D.a D.s (D.X ω) A ≤
      ENNReal.ofReal (Real.exp (rateBd D.s ρ Λ W)) ^ (D.keep ω).card *
        condLaw D.a D.s (D.X ω) (F w '' A) := by
    intro w hw
    rw [hI] at hw
    have hz : ∀ j, |(-w.1 j)| ≤ ρ := fun j => by rw [abs_neg]; linarith [hw.1 j]
    rw [hFd]
    refine patch_move hap (D.X ω) ENNReal.ofReal_ne_top (fun j _ => hgm (D.X ω ∘ D.pt ω j))
      (fun j _ => hF.meas_flow.comp (measurable_const.prodMk measurable_id))
      (fun j _ => ((hF.density _ (hz j)).1.mono fun y hy => hy.1)) (fun j _ A' hA' hAm' =>
        cond_flow_move hF has hs hΛ hW _ (hz j) hA' hAm') hgood hAm
  -- one image point
  have hpoint : ∀ y, lam {w | w ∈ I ∧ y ∈ F w '' A} ≤
      ENNReal.ofReal ((1 + √D.σ) / (1 - ρ * Λ)) ^ (D.keep ω).card * B := by
    intro y
    rcases {w | w ∈ I ∧ y ∈ F w '' A}.eq_empty_or_nonempty with h | ⟨w₀, hw₀, y₀, hy₀, hF₀⟩
    · rw [h, measure_empty]; exact zero_le
    have hw₀' := hw₀
    rw [hI] at hw₀'
    obtain ⟨f₀, hf₀⟩ := hreal w₀ hw₀'.1
    obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, ω₀ = setLast (Yy y₀) f₀ := ⟨_, rfl⟩
    have h₀E : ω₀ ∈ E := by rw [hω₀, gridRow_setLast_past hE]; exact hYE _ hy₀
    have h₀K : D.keep ω₀ = D.keep ω := by rw [hω₀, hK', hYK]
    have h₀p : D.pt ω₀ = D.pt ω := by rw [hω₀, hp', hYp]
    have h₀o : D.out ω₀ = y₀ := by rw [hω₀, hout', hYout]
    have h₀V : ∀ j, D.V ω₀ j = w₀.1 j := by rw [hω₀]; exact (hf₀ _).1
    have hdom : ∀ i, y₀ ∘ D.pt ω (D.lab ω₀ i) ∈ D.cell.Dom := fun i =>
      (hgood y₀ hy₀ _ (by
        rw [← h₀K]; exact Finset.orderEmbOfFin_mem (D.keep ω₀) rfl i)).1
    have hcmp := shift_compare (D.lab ω₀) (R := D.R)
      (x := fun i t => D.cell.x t (y₀ ∘ D.pt ω (D.lab ω₀ i))) (fun i => hc.shift _ (hdom i)) hσ hσρ
      hδ hρΛ h4 (z₀ := w₀.1) hw₀'.1 (N ω₀)
    have hle : centeredLaw (D.keep ω₀).card (wideDev D.σ) D.R (N ω₀) ≤ B := by
      rw [hB]
      exact le_iSup₂ (f := fun ω₀ (_ : ω₀ ∈ E) =>
        centeredLaw (D.sections.num ω₀) (wideDev D.σ) D.R (N ω₀)) ω₀ h₀E
    rw [← h₀K, hlam]
    refine (measure_mono ?_).trans (hcmp.trans (mul_le_mul' le_rfl hle))
    rintro w ⟨hw, y₂, hy₂, hF₂⟩
    rw [hI] at hw
    refine ⟨fun i => hw.2 _ (by
      rw [← h₀K]; exact Finset.orderEmbOfFin_mem (D.keep ω₀) rfl i), ?_⟩
    obtain ⟨f, hf⟩ := hreal w hw.1
    have h₂E : setLast (Yy y₂) f ∈ E := (gridRow_setLast_past hE _ _).2 (hYE _ hy₂)
    have hsec : setLast (Yy y₂) f ∈ D.sec ω₀ := by
      refine ⟨⟨D.s⁻¹ • (y₂ - D.a • D.X ω), f, ?_⟩, ?_, fun j hj => ?_⟩
      · rw [hω₀, hYy]
        rw [gridRow_setLast_setEnd, (setEnd_spec D.g hk hk' ω _ _).2.2]
      · rw [hout', hYout, h₀K, h₀p, h₀o]
        have h1 : ∀ v : Fin D.m → ℝ, (∀ j, |v j| ≤ D.σ) → ∀ y ∈ A, ∀ v' : Fin D.m → ℝ,
            (∀ j, |v' j| ≤ D.σ) → patchMove (D.keep ω) (D.pt ω) (fun j => D.cell.Φ (v' j))
              (patchMove (D.keep ω) (D.pt ω) (fun j => D.cell.Φ (-v j)) y) =
              patchMove (D.keep ω) (D.pt ω) (fun j => D.cell.Φ (v' j - v j)) y := by
          intro v hv y hy v' hv'
          refine patchMove_comp hap fun j hj => ?_
          rw [hF.group _ (hgood y hy j hj).1 _ _ (by rw [abs_neg]; linarith [hv j, hv' j])]
          rw [neg_add_eq_sub]
        have h2 : patchMove (D.keep ω) (D.pt ω) (fun j => D.cell.Φ (w.1 j - w.1 j)) y₂ = y₂ := by
          have h3 := patchMove_spec hap (fun j => D.cell.Φ (w.1 j - w.1 j)) y₂
          funext i
          by_cases hi : ∃ j ∈ D.keep ω, ∃ v, D.pt ω j v = i
          · obtain ⟨j, hj, v, rfl⟩ := hi
            have h4 := congrFun (h3.1 j hj) v
            rw [sub_self, hF.start _ (hgood y₂ hy₂ j hj).1] at h4
            exact h4
          · push Not at hi
            exact h3.2 i hi
        rw [← h2, ← h1 _ hw.1 y₂ hy₂ _ hw.1]
        simp only [(hf _).1, h₀V]
        rw [← h1 _ hw₀'.1 y₀ hy₀ _ hw.1]
        rw [hFd] at hF₀ hF₂
        exact congrArg _ (hF₂.trans hF₀.symm)
      · rw [(hf _).2]
        exact hw.2 j (by rw [← h₀K]; exact hj)
    have hsh := hN ω₀ h₀E _ ⟨h₂E, hsec⟩
    have e : D.sections.shift ω₀ (setLast (Yy y₂) f) =
        (fun i => D.cell.x (w.1 (D.lab ω₀ i) - w₀.1 (D.lab ω₀ i)) (y₀ ∘ D.pt ω (D.lab ω₀ i)) -
          w₀.1 (D.lab ω₀ i) - Real.exp (-(20 * D.R)) * w.2 (D.lab ω₀ i),
          fun i => Real.exp (-(20 * D.R)) * w.2 (D.lab ω₀ i)) := by
      unfold SecData.sections SecData.eff
      simp only [(hf _).1, (hf _).2, h₀V, h₀o, h₀p]
    rw [e] at hsh
    exact hsh
  -- the total factor
  have hfin := fibre_bound hFm hAm hIm (fun w hw => (hmove w hw).1) (fun w hw => (hmove w hw).2)
    hpoint
  have hroom := shift_room (D.keep ω) hσ D.R
  rw [← hlam, ← hI] at hroom
  obtain ⟨p, hpd⟩ : ∃ p, p = 1 - 2 * ((D.keep ω).card : ℝ) *
    Real.exp (-(D.σ ^ 3 * Real.exp (40 * D.R) / 8)) := ⟨_, rfl⟩
  rw [← hpd] at hroom htail hloss
  have h1 : ENNReal.ofReal p * condLaw D.a D.s (D.X ω) A ≤ ENNReal.ofReal p * (2 * B) := by
    refine ((mul_le_mul' hroom le_rfl).trans hfin).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_pow (by
      have : 0 < 1 - ρ * Λ := by linarith
      positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    refine mul_le_mul' ((ENNReal.ofReal_le_ofReal hloss).trans (le_of_eq ?_)) le_rfl
    rw [ENNReal.ofReal_mul zero_le_two, mul_comm]
    norm_num
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 htail).ne' ENNReal.ofReal_ne_top).1 h1

end AndersonEdge
