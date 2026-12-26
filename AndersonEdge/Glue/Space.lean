module

public import AndersonEdge.Glue.Charge
public import AndersonEdge.Lift.Couple
public import AndersonEdge.Lift.Scale

/-!
# The common probability space

§25.2 [sub:common-path-2]: on the space of the physical path, with standard Gaussian seeds in the
past of `s_w`, the primed path has its unconditioned law and its endpoint is the coupled field of
§23.1 [sub:warm-lift-1].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- The law of a sequence of independent standard Gaussian seeds. -/
def seqLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The seeds have a probability law. -/
instance seqLaw_prob : IsProbabilityMeasure seqLaw := by
  unfold seqLaw
  infer_instance

/-- The past of `s_w` on the space of the physical path, §25.2 [sub:common-path-2]: a σ-algebra `mp`
that contains the native endpoint `X`, with the product law of the variance `v`, and a sequence `S`
of standard Gaussian seeds that is independent of `X`. -/
structure SeededPast {Ω : Type} (mp : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {l : ℕ} (v : ℝ) (X : Ω → Site l → ℝ) (S : Ω → ℕ → ℝ) [NeZero l] : Prop where
  /-- The past. -/
  le : mp ≤ mΩ
  /-- The endpoint and the seeds are functions of the past. -/
  meas : Measurable[mp] X ∧ Measurable[mp] S
  /-- The law of the endpoint, with no condition. -/
  law : μ.map X = fieldLaw fun _ => v
  /-- The law of the seeds. -/
  seeds : μ.map S = seqLaw
  /-- The endpoint and the seeds are independent. -/
  indep : IndepFun X S μ

/-! ### The sequence of seeds -/

/-- The seeds at the places of an injection are independent standard Gaussians. -/
private theorem space_pull {α : Type*} {f : α → ℕ} (hf : Function.Injective f) :
    MeasurePreserving (fun (s : ℕ → ℝ) (i : α) => s (f i)) seqLaw
      (Measure.infinitePi fun _ : α => gaussianReal 0 1) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hf⟩

/-- The seeds at the places of an injection of a product, as a family of independent families. -/
private theorem space_curry {α β : Type*} {f : α × β → ℕ} (hf : Function.Injective f) :
    MeasurePreserving (fun (s : ℕ → ℝ) (i : α) (j : β) => s (f (i, j))) seqLaw
      (Measure.infinitePi fun _ : α => Measure.infinitePi fun _ : β => gaussianReal 0 1) :=
  MeasurePreserving.comp ⟨(MeasurableEquiv.curry α β ℝ).measurable,
    Measure.infinitePi_map_curry fun (_ : α) (_ : β) => gaussianReal 0 1⟩ (space_pull hf)

/-- The even and the odd seeds are two independent sequences of standard Gaussian seeds. -/
private theorem space_split :
    MeasurePreserving (fun s : ℕ → ℝ => ((fun m => s (2 * m)), fun m => s (2 * m + 1))) seqLaw
      (seqLaw.prod seqLaw) := by
  have hf : Function.Injective fun p : Bool × ℕ => if p.1 then 2 * p.2 + 1 else 2 * p.2 := by
    rintro ⟨a, m⟩ ⟨b, m'⟩ h
    cases a <;> cases b <;> simp at h ⊢ <;> omega
  have h1 : MeasurePreserving (fun x : Bool → ℕ → ℝ => (x false, x true))
      (Measure.infinitePi fun _ : Bool => seqLaw) (seqLaw.prod seqLaw) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod (P := fun _ : Bool => seqLaw)
      Bool.false_ne_true⟩
  have h2 := h1.comp (space_curry hf)
  have e : (fun s : ℕ → ℝ => ((fun m => s (2 * m)), fun m => s (2 * m + 1))) =
      (fun x : Bool → ℕ → ℝ => (x false, x true)) ∘ fun (s : ℕ → ℝ) (i : Bool) (j : ℕ) =>
        s (if (i, j).1 then 2 * (i, j).2 + 1 else 2 * (i, j).2) := by
    funext s
    simp
  rw [e]
  exact h2

/-- A standard Gaussian vector is a function of the seeds. -/
private theorem space_std (ι : Type) [Fintype ι] :
    ∃ θ : (ℕ → ℝ) → ι → ℝ, MeasurePreserving θ seqLaw (stdGauss ι) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have h := space_pull hf
  rw [Measure.infinitePi_eq_pi] at h
  exact ⟨fun s i => s (f i), h⟩

/-- A point of the grid with sequences as seeds is a function of the seeds. -/
private theorem space_grid (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ Θ : (ℕ → ℝ) → GridSpace ι n fun _ => ℕ → ℝ,
      MeasurePreserving Θ seqLaw (gridMeasure fun _ => seqLaw) := by
  have : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  obtain ⟨f, hf⟩ := exists_injective_nat (Fin (n + 1) × ℕ)
  obtain ⟨f', hf'⟩ := exists_injective_nat (Fin n × ι)
  obtain ⟨θ, hθ⟩ := space_std ι
  have h1 : MeasurePreserving (fun (s : ℕ → ℝ) (i : Fin (n + 1)) (j : ℕ) => s (f (i, j))) seqLaw
      (Measure.pi fun _ : Fin (n + 1) => seqLaw) := by
    have h := space_curry hf
    rwa [Measure.infinitePi_eq_pi] at h
  have h2 : MeasurePreserving (fun (s : ℕ → ℝ) (i : Fin n) (x : ι) => s (f' (i, x))) seqLaw
      (Measure.pi fun _ : Fin n => stdGauss ι) := by
    have h := space_curry hf'
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  exact ⟨_, (h1.prod ((h2.prod hθ).comp space_split)).comp space_split⟩

/-! ### The product law of the endpoint and the seeds -/

/-- The product law of a field is a probability. -/
private theorem space_prob {l : ℕ} [NeZero l] (v : Site l → ℝ) :
    IsProbabilityMeasure (fieldLaw v) := by
  unfold fieldLaw
  infer_instance

/-- The law of independent centered Gaussian coordinates of the same variance, by scaling. -/
private theorem space_scale {l : ℕ} [NeZero l] {v : ℝ} (hv : 0 ≤ v) :
    MeasurePreserving (fun (z : Site l → ℝ) x => Real.sqrt v * z x) (stdGauss (Site l))
      (fieldLaw fun _ => v) := by
  unfold stdGauss fieldLaw
  refine measurePreserving_pi _ _ fun _ => ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  refine congrArg (gaussianReal 0) (NNReal.eq ?_)
  rw [Real.coe_toNNReal _ hv]
  exact Real.sq_sqrt hv

/-- The endpoint and the seeds have the product law. -/
private theorem space_joint {Ω : Type} {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : ℕ} [NeZero l] {v : ℝ} {X : Ω → Site l → ℝ} {S : Ω → ℕ → ℝ}
    (hX : SeededPast mp μ v X S) :
    MeasurePreserving (fun ω => (X ω, S ω)) μ ((fieldLaw fun _ => v).prod seqLaw) := by
  have h1 := hX.meas.1.mono hX.le le_rfl
  have h2 := hX.meas.2.mono hX.le le_rfl
  refine ⟨h1.prodMk h2, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).1 hX.indep, hX.law,
    hX.seeds]

/-- The factors of a product law are independent and have the laws of the factors. -/
private theorem space_factors {Ω β β' : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace β'] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure β} {ν' : Measure β'}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {X : Ω → β} {Y : Ω → β'}
    (h : MeasurePreserving (fun ω => (X ω, Y ω)) μ (ν.prod ν')) :
    μ.map X = ν ∧ μ.map Y = ν' ∧ IndepFun X Y μ := by
  have h1 : MeasurePreserving X μ ν := measurePreserving_fst.comp h
  have h2 : MeasurePreserving Y μ ν' := measurePreserving_snd.comp h
  refine ⟨h1.map_eq, h2.map_eq, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map h1.measurable.aemeasurable h2.measurable.aemeasurable,
    h.map_eq, h1.map_eq, h2.map_eq]

/-- With `h² = uγ` the variance of the endpoint at `s = 60 log u` is `γ(1 − e^{−s})`. -/
private theorem space_var {u γ h : ℝ} (hu : 0 < u) (hh : h ^ 2 = u * γ) :
    warmVar u h = γ * (1 - Real.exp (-(60 * Real.log u))) := by
  unfold warmVar
  rw [hh, mul_div_cancel_left₀ _ hu.ne']

/-- The variance of the endpoint is nonnegative. -/
private theorem space_var_nonneg {u : ℝ} (hu : 1 ≤ u) (h : ℝ) : 0 ≤ warmVar u h := by
  have h1 : Real.exp (-(60 * Real.log u)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu])
  unfold warmVar
  exact mul_nonneg (by positivity) (by linarith)

/-! ### The statements -/

/-- The auxiliary field and the coupled endpoint, §23.1 [sub:warm-lift-1]: from one half of the
seeds one gets the field `Y`, independent of `X`; the endpoint `X'` has its product law and the
other half of the seeds is independent of it. No law is conditioned on the physical endpoint. -/
theorem couple_past {Ω : Type} {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l l' : ℕ} [NeZero l] [NeZero l'] {u h h' δ : ℝ} (hu : 1 ≤ u)
    (hh : 0 < h) {a₀ : ZMod l → ZMod l'} {cg' : Spatial.CellGrid l'} {o : Site l → Site l}
    {o' : Site l' → Site l'} {p : ℕ} (hc : CellPair h h' δ a₀ cg' o o' p) {X : Ω → Site l → ℝ}
    {S : Ω → ℕ → ℝ} (hX : SeededPast mp μ (warmVar u h) X S) :
    ∃ (Y : Ω → Site l' → ℝ) (S' : Ω → ℕ → ℝ), Measurable[mp] Y ∧ IndepFun X Y μ ∧
      μ.map Y = fieldLaw (fun _ => warmVar u h') ∧
      SeededPast mp μ (warmVar u h') (fun ω => coupleField a₀ cg' (δ / h) p (X ω) (Y ω)) S' := by
  have := space_prob (l := l) fun _ => warmVar u h
  have := space_prob (l := l') fun _ => warmVar u h'
  obtain ⟨θ, hθ⟩ := space_std (Site l')
  have hv := space_var_nonneg hu h'
  have hY := (space_scale (l := l') hv).comp hθ
  obtain ⟨y, hy⟩ : ∃ y : (ℕ → ℝ) → Site l' → ℝ,
      y = (fun (z : Site l' → ℝ) x => Real.sqrt (warmVar u h') * z x) ∘ θ := ⟨_, rfl⟩
  rw [← hy] at hY
  -- the law of the endpoint, the field `Y` and the second half of the seeds
  have h1 : MeasurePreserving
      (fun ω => (X ω, y fun m => S ω (2 * m), fun m => S ω (2 * m + 1))) μ
      ((fieldLaw fun _ => warmVar u h).prod
        ((fieldLaw fun _ => warmVar u h').prod seqLaw)) :=
    ((MeasurePreserving.id _).prod
      ((hY.prod (MeasurePreserving.id seqLaw)).comp space_split)).comp (space_joint hX)
  have h2 : MeasurePreserving
      (fun ω => ((X ω, y fun m => S ω (2 * m)), fun m => S ω (2 * m + 1))) μ
      (((fieldLaw fun _ => warmVar u h).prod (fieldLaw fun _ => warmVar u h')).prod seqLaw) :=
    ((measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc).comp h1
  have h3 := measurePreserving_fst.comp h2
  -- the coupled endpoint
  obtain ⟨v, hv0, hvw⟩ : ∃ v : ℝ, 0 ≤ v ∧ ∀ a, warmVar u a = a ^ 2 * v := by
    refine ⟨warmVar u 1, space_var_nonneg hu 1, fun a => ?_⟩
    unfold warmVar
    ring
  obtain ⟨hm, hl⟩ := couple_law hh hv0 hc
  simp only [← hvw] at hl
  have h4 := ((MeasurePreserving.mk hm hl).prod (MeasurePreserving.id seqLaw)).comp h2
  obtain ⟨k1, k2, k3⟩ := space_factors h4
  obtain ⟨-, j2, j3⟩ := space_factors h3
  have hS0 : Measurable[mp] fun ω => y fun m => S ω (2 * m) :=
    (hY.measurable.comp (measurable_fst.comp space_split.measurable)).comp hX.meas.2
  exact ⟨fun ω => y fun m => S ω (2 * m), fun ω m => S ω (2 * m + 1), hS0, j3, j2, hX.le,
    ⟨hm.comp (hX.meas.1.prodMk hS0),
      (measurable_snd.comp space_split.measurable).comp hX.meas.2⟩, k1, k2, k3⟩

/-- The native path with a given endpoint, §25.2 [sub:common-path-2]: a map `Ψ` into the grid that
is a function of the past, has exactly the law of the grid, and has the endpoint `X` at the node
`k` of `s_w`. So the assignment runs on fresh increments of the unconditioned path. -/
theorem path_past {Ω : Type} {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l n : ℕ} [NeZero l] (g : GridNodes n) {u γ h : ℝ} (hu : 1 < u)
    (hγ : 0 < γ) (hh : h ^ 2 = u * γ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (ht : gridTime g k = 60 * Real.log u) {X : Ω → Site l → ℝ} {S : Ω → ℕ → ℝ}
    (hX : SeededPast mp μ (warmVar u h) X S) :
    ∃ Ψ : Ω → GridSpace (Site l) n fun _ => ℕ → ℝ, Measurable[mp] Ψ ∧
      μ.map Ψ = gridMeasure (fun _ => seqLaw) ∧ ∀ ω, gridX g γ k (Ψ ω) = X ω := by
  have := space_prob (l := l) fun _ => warmVar u h
  obtain ⟨Θ, hΘ⟩ := space_grid (Site l) n
  obtain ⟨Φ, hΦ, hend, hlaw⟩ := couple_path (ι := Site l) (fun _ => seqLaw) g hγ hk1 hk
  have hv : γ * (1 - Real.exp (-(gridTime g k))) = warmVar u h := by
    rw [ht, space_var (by linarith) hh]
  rw [hv] at hlaw
  have h1 : MeasurePreserving (fun ω => (X ω, Θ (S ω))) μ
      ((fieldLaw fun _ => warmVar u h).prod (gridMeasure fun _ => seqLaw)) := by
    have : IsProbabilityMeasure (gridMeasure (ι := Site l) fun _ : Fin (n + 1) => seqLaw) :=
      run_grid_prob _
    exact ((MeasurePreserving.id _).prod hΘ).comp (space_joint hX)
  have h2 : MeasurePreserving Φ
      ((fieldLaw fun _ => warmVar u h).prod (gridMeasure fun _ => seqLaw))
      (gridMeasure (ι := Site l) fun _ : Fin (n + 1) => seqLaw) := by
    refine ⟨hΦ, ?_⟩
    unfold fieldLaw
    exact hlaw
  exact ⟨fun ω => Φ (X ω, Θ (S ω)),
    hΦ.comp (hX.meas.1.prodMk (hΘ.measurable.comp hX.meas.2)), (h2.comp h1).map_eq,
    fun ω => funext fun i => hend (X ω) (Θ (S ω)) i⟩

/-- (25.2) [eq:G96] is a statement about the law of the charges, so it passes to the space of the
physical path, §25.3 [sub:common-path-3]. -/
theorem tileMoment_map {Ω Ω' σ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {Ψ : Ω → Ω'} (hΨ : Measurable Ψ) {BA : Ω' → σ → ℝ} {D₁ u : ℝ}
    (h : TileMoment (μ.map Ψ) BA D₁ u) : TileMoment μ (fun ω => BA (Ψ ω)) D₁ u := by
  obtain ⟨h0, hm, hS⟩ := h
  refine ⟨fun ω a => h0 (Ψ ω) a, fun a => (hm a).comp hΨ, fun S => ?_⟩
  have hs : MeasurableSet {ω : Ω' | ∀ a ∈ S, 0 < BA ω a} := by
    have e : {ω : Ω' | ∀ a ∈ S, 0 < BA ω a} = ⋂ a ∈ S, {ω | 0 < BA ω a} := by
      ext ω
      simp
    rw [e]
    exact S.measurableSet_biInter fun a _ => measurableSet_lt measurable_const (hm a)
  have hf : Measurable fun ω => ENNReal.ofReal (Real.exp (1 / 16 * ∑ a ∈ S, BA ω a)) :=
    (Real.measurable_exp.comp
      ((Finset.measurable_sum S fun a _ => hm a).const_mul _)).ennreal_ofReal
  have h1 := hS S
  rw [setLIntegral_map hs hf hΨ] at h1
  exact h1

end AndersonEdge
