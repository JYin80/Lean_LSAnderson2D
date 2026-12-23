module

public import Anderson2D.Native.Root
public import Anderson2D.Flow.ContinuationLow
public import Anderson2D.Sampling.SpecAvg

/-!
# The native Gaussian history from the node `j`

The grid process, the native potential at `i` from the seed at `j`, the potential and strengths
after `i`, the terminal pair of the history, and its law `ctTermLaw` for every mesh.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native

noncomputable section

namespace Anderson2D.Native

open Anderson2D.Spatial

variable {L : ℕ} [NeZero L]

/-- The grid process `Z_k = ∑_{m<k} √v_m ξ_m` (scaled units). -/
def ctGridZ {n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n) (γ : ℝ)
    (ω : GridSpace (Site L) n Ωs) (k : ℕ) : Site L → ℝ :=
  fun x => ∑ m ∈ Finset.range k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x

/-- The native potential at `i`: `V_i = V_j + Y⁻¹(Z_{k₁} − Z_{k₀})`, `V_j` the seed at `k₀`. -/
def ctHistVi {n : ℕ} (Y γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) : Site L → ℝ :=
  ω.1 k₀ + Y⁻¹ • (ctGridZ g γ ω k₁ - ctGridZ g γ ω k₀)

/-- The potential at a node `k ≥ k₁`: `V_i + Φ(V_i, coins)₁ + Y⁻¹(Z_k − Z_{k₁})`. -/
def ctHistPot {n : ℕ} (Y γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (k : ℕ) : Site L → ℝ :=
  ctHistVi Y γ g k₀ k₁ ω + (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 +
    Y⁻¹ • (ctGridZ g γ ω k - ctGridZ g γ ω k₁)

/-- The strengths after `i`: `Φ(V_i, coins)₂`. -/
def ctHistStr {n : ℕ} (Y γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) : Site L → ℝ :=
  (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).2

/-- The terminal pair of the history at `T_g` (node `n`). -/
def ctHistTerm {n : ℕ} (Y γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) : (Site L → ℝ) × (Site L → ℝ) :=
  (ctHistPot Y γ g k₀ k₁ Φ ω n, ctHistStr Y γ g k₀ k₁ Φ ω)

/-- The sum of two independent vectors with i.i.d. centred Gaussian coordinates of variances `s`
and `t` has i.i.d. centred Gaussian coordinates of variance `s + t`. -/
private theorem history_conv_pi {ι : Type} [Fintype ι] (s t : NNReal) :
    ((Measure.pi fun _ : ι => gaussianReal 0 s).prod
      (Measure.pi fun _ : ι => gaussianReal 0 t)).map (fun p => p.1 + p.2) =
      Measure.pi fun _ : ι => gaussianReal 0 (s + t) := by
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 s)
    (fun _ => gaussianReal 0 t)).map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  have h : ((fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)) =
      fun q i => (fun pr : ℝ × ℝ => pr.1 + pr.2) (q i) := by
    ext q i
    simp [MeasurableEquiv.arrowProdEquivProdArrow]
  rw [h, Measure.pi_map_pi (f := fun _ (pr : ℝ × ℝ) => pr.1 + pr.2) (fun _ => by fun_prop)]
  congr 1
  ext1 i
  have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := s) (v₂ := t)
  rw [zero_add] at this
  exact this


/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem history_stdGauss_prob (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Scaling a standard Gaussian vector by `c` gives i.i.d. centred Gaussian coordinates of
variance `c²`. -/
private theorem history_scale_pi {ι : Type} [Fintype ι] (c : ℝ) :
    (stdGauss ι).map (fun v => c • v) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (c ^ 2)) := by
  unfold stdGauss
  have h : (fun v : ι → ℝ => c • v) = fun v i => (fun _ (t : ℝ) => c * t) i (v i) := by
    ext v i; simp
  rw [h, Measure.pi_map_pi (f := fun _ (t : ℝ) => c * t) (fun _ => by fun_prop)]
  congr 1
  ext1 i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp [Real.coe_toNNReal _ (sq_nonneg c)]


/-- Under i.i.d. standard Gaussian draws, the weighted block sum `∑_{m ∈ s} a_m ξ_m` has i.i.d.
centred Gaussian coordinates of variance `∑_{m ∈ s} a_m²`. -/
private theorem history_block_law {ι : Type} [Fintype ι] {n : ℕ} (a : Fin n → ℝ)
    (s : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => stdGauss ι).map (fun d => ∑ m ∈ s, a m • d m) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (∑ m ∈ s, a m ^ 2)) := by
  classical
  have := history_stdGauss_prob ι
  induction s using Finset.induction_on with
  | empty =>
    have h0 := history_scale_pi (ι := ι) 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.toNNReal_zero] at h0
    simp only [Finset.sum_empty, Real.toNNReal_zero]
    rw [← h0, Measure.map_const, Measure.map_const]
    simp
  | insert m s hm ih =>
    have hind : iIndepFun (fun (i : Fin n) (d : Fin n → ι → ℝ) => a i • d i)
        (Measure.pi fun _ : Fin n => stdGauss ι) :=
      iIndepFun_pi (X := fun i (v : ι → ℝ) => a i • v) (fun i => by fun_prop)
    have hmeas : ∀ i, Measurable (fun d : Fin n → ι → ℝ => a i • d i) := fun i => by fun_prop
    have hI := hind.indepFun_finsetSum_of_notMem hmeas hm
    have hsum : (fun d : Fin n → ι → ℝ => ∑ j ∈ insert m s, a j • d j) =
        (fun d => a m • d m) + ∑ j ∈ s, (fun d : Fin n → ι → ℝ => a j • d j) := by
      ext d i
      simp [Finset.sum_insert hm]
    rw [hsum, hI.symm.map_add_eq_map_conv_map (hmeas m) (by fun_prop)]
    have hs : (∑ j ∈ s, (fun d : Fin n → ι → ℝ => a j • d j)) =
        fun d => ∑ j ∈ s, a j • d j := by
      ext d i; simp
    rw [hs, ih]
    have hm' : (Measure.pi fun _ : Fin n => stdGauss ι).map (fun d : Fin n → ι → ℝ => a m • d m) =
        Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (a m ^ 2)) := by
      have h1 : (Measure.pi fun _ : Fin n => stdGauss ι).map
          (fun d : Fin n → ι → ℝ => a m • d m) =
          ((Measure.pi fun _ : Fin n => stdGauss ι).map (Function.eval m)).map
            (fun v : ι → ℝ => a m • v) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [h1, (measurePreserving_eval (fun _ : Fin n => stdGauss ι) m).map_eq,
        history_scale_pi]
    rw [hm']
    unfold Measure.conv
    rw [history_conv_pi, Finset.sum_insert hm,
      Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)]


/-- Weighted block sums over disjoint sets of i.i.d. draws are independent. -/
private theorem history_block_indep {ι : Type} [Fintype ι] {n : ℕ} (a : Fin n → ℝ)
    {s t : Finset (Fin n)} (hst : Disjoint s t) :
    IndepFun (fun d : Fin n → ι → ℝ => ∑ m ∈ s, a m • d m) (fun d => ∑ m ∈ t, a m • d m)
      (Measure.pi fun _ : Fin n => stdGauss ι) := by
  classical
  have := history_stdGauss_prob ι
  have hind : iIndepFun (fun (i : Fin n) (d : Fin n → ι → ℝ) => a i • d i)
      (Measure.pi fun _ : Fin n => stdGauss ι) :=
    iIndepFun_pi (X := fun i (v : ι → ℝ) => a i • v) (fun i => by fun_prop)
  have hmeas : ∀ i, Measurable (fun d : Fin n → ι → ℝ => a i • d i) := fun i => by fun_prop
  have h := (hind.indepFun_finset s t hst hmeas).comp
    (φ := fun u : s → ι → ℝ => ∑ i, u i) (ψ := fun u : t → ι → ℝ => ∑ i, u i)
    (by fun_prop) (by fun_prop)
  convert h using 1
  · ext d : 1
    simp only [Function.comp_apply]
    exact (Finset.sum_attach s fun i => a i • d i).symm
  · ext d : 1
    simp only [Function.comp_apply]
    exact (Finset.sum_attach t fun i => a i • d i).symm

/-- The law of a function of the first factor of a product probability measure. -/
private theorem history_map_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → γ} (hf : Measurable f) :
    (μ.prod ν).map (fun p => f p.1) = μ.map f := by
  rw [← Function.comp_def, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- The law of a function of the second factor of a product probability measure. -/
private theorem history_map_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : β → γ} (hf : Measurable f) :
    (μ.prod ν).map (fun p => f p.2) = ν.map f := by
  rw [← Function.comp_def, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- Independent variables on the first factor stay independent on a product probability
measure. -/
private theorem history_indepFun_comp_fst {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → γ} {g : α → δ}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g μ) :
    IndepFun (fun p : α × β => f p.1) (fun p : α × β => g p.1) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    history_map_fst μ ν hf, history_map_fst μ ν hg]
  rw [← h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  exact history_map_fst μ ν (f := fun a => (f a, g a)) (hf.prodMk hg)


/-- Independence is preserved by products: pairs of independent σ-algebras on the two factors
give independent joins on the product space. -/
private theorem history_indep_prod {α β : Type*} {a a' mα : MeasurableSpace α}
    {b b' mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ha : a ≤ mα) (ha' : a' ≤ mα)
    (hb : b ≤ mβ) (hb' : b' ≤ mβ) (h₁ : Indep a a' μ) (h₂ : Indep b b' ν) :
    Indep (a.comap Prod.fst ⊔ b.comap Prod.snd) (a'.comap Prod.fst ⊔ b'.comap Prod.snd)
      (μ.prod ν) := by
  refine IndepSets.indep
    (p1 := Set.image2 (· ×ˢ ·) {s | MeasurableSet[a] s} {t | MeasurableSet[b] t})
    (p2 := Set.image2 (· ×ˢ ·) {s | MeasurableSet[a'] s} {t | MeasurableSet[b'] t})
    (sup_le ((MeasurableSpace.comap_mono ha).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hb).trans measurable_snd.comap_le))
    (sup_le ((MeasurableSpace.comap_mono ha').trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hb').trans measurable_snd.comap_le))
    (@isPiSystem_prod α β a b) (@isPiSystem_prod α β a' b')
    (@generateFrom_prod α β a b).symm (@generateFrom_prod α β a' b').symm ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨s, hs, t, ht, rfl⟩ ⟨s', hs', t', ht', rfl⟩
  rw [Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).1 h₁ s s' hs hs', (Indep_iff _ _ _).1 h₂ t t' ht ht', mul_mul_mul_comm]

/-- Pairs of variables, one coordinate from each factor of a product probability measure, are
independent when the variables on each factor are. -/
private theorem history_indepFun_pair {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f₀ : α → γ} {f₁ : α → δ} {g₀ : β → γ}
    {g₁ : β → δ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hg₀ : Measurable g₀)
    (hg₁ : Measurable g₁) (h₁ : IndepFun f₀ f₁ μ) (h₂ : IndepFun g₀ g₁ ν) :
    IndepFun (fun p : α × β => (f₀ p.1, g₀ p.2)) (fun p : α × β => (f₁ p.1, g₁ p.2))
      (μ.prod ν) := by
  have e₁ : MeasurableSpace.comap (fun p : α × β => (f₀ p.1, g₀ p.2)) inferInstance =
      MeasurableSpace.comap (fun p : α × β => f₀ p.1) inferInstance ⊔
        MeasurableSpace.comap (fun p : α × β => g₀ p.2) inferInstance :=
    MeasurableSpace.comap_prodMk _ _
  have e₂ : MeasurableSpace.comap (fun p : α × β => (f₁ p.1, g₁ p.2)) inferInstance =
      MeasurableSpace.comap (fun p : α × β => f₁ p.1) inferInstance ⊔
        MeasurableSpace.comap (fun p : α × β => g₁ p.2) inferInstance :=
    MeasurableSpace.comap_prodMk _ _
  rw [IndepFun_iff_Indep, e₁, e₂]
  rw [IndepFun_iff_Indep] at h₁ h₂
  have h := history_indep_prod hf₀.comap_le hf₁.comap_le hg₀.comap_le hg₁.comap_le h₁ h₂
  simp only [MeasurableSpace.comap_comp] at h
  exact h


/-- The law of `((ω₀ + B₁, ω₁), B₂)` under the grid measure: the seed at `k₀` plus the block sum
`B₁`, the seed at `k₁`, and the block sum `B₂` over a set of steps disjoint from the first are
independent, with the product law of their marginals. -/
private theorem history_assemble {ι : Type} [Fintype ι] {n : ℕ}
    (P : Fin (n + 1) → Measure (ι → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ k₁ : Fin (n + 1)) (hk : k₀ ≠ k₁) (a : Fin n → ℝ) {s₁ s₂ : Finset (Fin n)}
    (hs : Disjoint s₁ s₂) (c₀ : NNReal)
    (hP0 : P k₀ = Measure.pi fun _ : ι => gaussianReal 0 c₀) :
    (gridMeasure P).map (fun ω : GridSpace ι n (fun _ => ι → ℝ) =>
        ((ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m, ω.1 k₁), ∑ m ∈ s₂, a m • ω.2.1 m)) =
      ((Measure.pi fun _ : ι =>
          gaussianReal 0 (c₀ + Real.toNNReal (∑ m ∈ s₁, a m ^ 2))).prod (P k₁)).prod
        (Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (∑ m ∈ s₂, a m ^ 2))) := by
  have hstd := history_stdGauss_prob ι
  have hprob : IsProbabilityMeasure
      (gridMeasure (ι := ι) (n := n) (Ωs := fun _ => ι → ℝ) P) := by
    unfold gridMeasure; infer_instance
  have hB₁m : Measurable (fun d : Fin n → ι → ℝ => ∑ m ∈ s₁, a m • d m) := by fun_prop
  have hB₂m : Measurable (fun d : Fin n → ι → ℝ => ∑ m ∈ s₂, a m • d m) := by fun_prop
  have hS₀m : Measurable (fun u : Fin (n + 1) → ι → ℝ => u k₀) := measurable_pi_apply k₀
  have hS₁m : Measurable (fun u : Fin (n + 1) → ι → ℝ => u k₁) := measurable_pi_apply k₁
  -- the three independence facts
  have hseed : IndepFun (fun u : Fin (n + 1) → ι → ℝ => u k₀) (fun u => u k₁) (Measure.pi P) :=
    (iIndepFun_pi (μ := P) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hk
  have hdraw : IndepFun (fun r : (Fin n → ι → ℝ) × (ι → ℝ) => ∑ m ∈ s₁, a m • r.1 m)
      (fun r => ∑ m ∈ s₂, a m • r.1 m) ((Measure.pi fun _ : Fin n => stdGauss ι).prod
        (stdGauss ι)) :=
    history_indepFun_comp_fst _ _ hB₁m hB₂m (history_block_indep a hs)
  have hW := history_indepFun_pair hS₀m hS₁m (by fun_prop : Measurable fun r :
      (Fin n → ι → ℝ) × (ι → ℝ) => ∑ m ∈ s₁, a m • r.1 m)
    (by fun_prop : Measurable fun r : (Fin n → ι → ℝ) × (ι → ℝ) => ∑ m ∈ s₂, a m • r.1 m)
    hseed hdraw
  have hX := hW.comp (measurable_add : Measurable fun q : (ι → ℝ) × (ι → ℝ) => q.1 + q.2)
    (measurable_id : Measurable fun q : (ι → ℝ) × (ι → ℝ) => q)
  -- the laws of the four variables under the product measure
  have hlaw₀ : (gridMeasure P).map (fun ω : GridSpace ι n (fun _ => ι → ℝ) => ω.1 k₀) =
      Measure.pi fun _ : ι => gaussianReal 0 c₀ := by
    rw [← hP0]
    exact (history_map_fst (Measure.pi P) _ hS₀m).trans (measurePreserving_eval P k₀).map_eq
  have hlaw₁ : (gridMeasure P).map (fun ω : GridSpace ι n (fun _ => ι → ℝ) => ω.1 k₁) =
      P k₁ :=
    (history_map_fst (Measure.pi P) _ hS₁m).trans (measurePreserving_eval P k₁).map_eq
  have hlawB₁ : (gridMeasure P).map (fun ω : GridSpace ι n (fun _ => ι → ℝ) =>
      ∑ m ∈ s₁, a m • ω.2.1 m) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (∑ m ∈ s₁, a m ^ 2)) := by
    have h := history_map_snd (Measure.pi P) ((Measure.pi fun _ : Fin n => stdGauss ι).prod
      (stdGauss ι)) (f := fun r : (Fin n → ι → ℝ) × (ι → ℝ) => ∑ m ∈ s₁, a m • r.1 m)
      (by fun_prop)
    have h' := history_map_fst (Measure.pi fun _ : Fin n => stdGauss ι) (stdGauss ι)
      (f := fun d : Fin n → ι → ℝ => ∑ m ∈ s₁, a m • d m) hB₁m
    exact h.trans (h'.trans (history_block_law a s₁))
  have hlawB₂ : (gridMeasure P).map (fun ω : GridSpace ι n (fun _ => ι → ℝ) =>
      ∑ m ∈ s₂, a m • ω.2.1 m) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (∑ m ∈ s₂, a m ^ 2)) := by
    have h := history_map_snd (Measure.pi P) ((Measure.pi fun _ : Fin n => stdGauss ι).prod
      (stdGauss ι)) (f := fun r : (Fin n → ι → ℝ) × (ι → ℝ) => ∑ m ∈ s₂, a m • r.1 m)
      (by fun_prop)
    have h' := history_map_fst (Measure.pi fun _ : Fin n => stdGauss ι) (stdGauss ι)
      (f := fun d : Fin n → ι → ℝ => ∑ m ∈ s₂, a m • d m) hB₂m
    exact h.trans (h'.trans (history_block_law a s₂))
  have hind₀ : IndepFun (fun ω : GridSpace ι n (fun _ => ι → ℝ) => ω.1 k₀)
      (fun ω => ∑ m ∈ s₁, a m • ω.2.1 m) (gridMeasure P) :=
    indepFun_prod (X := fun u : Fin (n + 1) → ι → ℝ => u k₀)
      (Y := fun r : (Fin n → ι → ℝ) × (ι → ℝ) => ∑ m ∈ s₁, a m • r.1 m) hS₀m (by fun_prop)
  have hind₁ : IndepFun (fun ω : GridSpace ι n (fun _ => ι → ℝ) => ω.1 k₁)
      (fun ω => ∑ m ∈ s₂, a m • ω.2.1 m) (gridMeasure P) :=
    indepFun_prod (X := fun u : Fin (n + 1) → ι → ℝ => u k₁)
      (Y := fun r : (Fin n → ι → ℝ) × (ι → ℝ) => ∑ m ∈ s₂, a m • r.1 m) hS₁m (by fun_prop)
  have hlawX : (gridMeasure P).map (fun ω : GridSpace ι n (fun _ => ι → ℝ) =>
      ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m) =
      Measure.pi fun _ : ι => gaussianReal 0 (c₀ + Real.toNNReal (∑ m ∈ s₁, a m ^ 2)) := by
    have h := hind₀.map_add_eq_map_conv_map (by fun_prop) (by fun_prop)
    have e : (fun ω : GridSpace ι n (fun _ => ι → ℝ) => ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m) =
        (fun ω : GridSpace ι n (fun _ => ι → ℝ) => ω.1 k₀) +
          (fun ω : GridSpace ι n (fun _ => ι → ℝ) => ∑ m ∈ s₁, a m • ω.2.1 m) := rfl
    rw [e, h, hlaw₀, hlawB₁]
    unfold Measure.conv
    exact history_conv_pi _ _
  have hindX : IndepFun (fun ω : GridSpace ι n (fun _ => ι → ℝ) =>
      ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m) (fun ω => (ω.1 k₁, ∑ m ∈ s₂, a m • ω.2.1 m))
      (gridMeasure P) := hX
  have hmapX := hindX.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  have hmapY := hind₁.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  have e : (fun ω : GridSpace ι n (fun _ => ι → ℝ) =>
      ((ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m, ω.1 k₁), ∑ m ∈ s₂, a m • ω.2.1 m)) =
      MeasurableEquiv.prodAssoc.symm ∘ (fun ω : GridSpace ι n (fun _ => ι → ℝ) =>
        (ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m, (ω.1 k₁, ∑ m ∈ s₂, a m • ω.2.1 m))) := rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), hmapX, hmapY, hlawX,
    hlaw₁, hlawB₂]
  rw [← Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.measurable _)
    (MeasurableEquiv.measurable _)]
  have hid : (⇑(MeasurableEquiv.prodAssoc (α := ι → ℝ) (β := ι → ℝ) (γ := ι → ℝ)).symm ∘
      ⇑(MeasurableEquiv.prodAssoc (α := ι → ℝ) (β := ι → ℝ) (γ := ι → ℝ))) = id := by
    ext x <;> simp
  rw [hid, Measure.map_id]

/-- A sum over `[lo, hi)` with `hi ≤ n` is the sum over the matching nodes of `Fin n`. -/
private theorem history_sum_Ico {M : Type*} [AddCommMonoid M] {n : ℕ} (lo hi : ℕ) (hhi : hi ≤ n)
    (f : ℕ → M) :
    ∑ m ∈ Finset.Ico lo hi, f m =
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => lo ≤ (m : ℕ) ∧ (m : ℕ) < hi), f m := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun m => if lo ≤ m ∧ m < hi then f m else 0) n,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

/-- Step variances are nonnegative for `γ ≥ 0`. -/
private theorem history_stepVarN_nonneg {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) :
    0 ≤ g.stepVarN γ m := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar remVar
    have hlt : g.time (⟨m, h⟩ : Fin n).castSucc < g.time (⟨m, h⟩ : Fin n).succ :=
      g.strictMono (Fin.castSucc_lt_succ)
    have := Real.exp_lt_exp.2 (neg_lt_neg hlt)
    nlinarith
  · exact le_rfl

/-- The step variances between two nodes add up to `β_{s_lo} − β_{s_hi}`. -/
private theorem history_telescope {n : ℕ} (g : GridNodes n) (γ : ℝ) (lo hi : Fin (n + 1))
    (h : lo ≤ hi) :
    ∑ m ∈ Finset.Ico (lo : ℕ) hi, g.stepVarN γ m = remVar γ (g.time lo) - remVar γ (g.time hi) := by
  have key : ∀ k : ℕ, (lo : ℕ) ≤ k → ∀ hk : k < n + 1,
      ∑ m ∈ Finset.Ico (lo : ℕ) k, g.stepVarN γ m =
        remVar γ (g.time lo) - remVar γ (g.time ⟨k, hk⟩) := by
    intro k hlo
    induction k, hlo using Nat.le_induction with
    | base =>
      intro hk
      simp
    | succ k hlo ih =>
      intro hk
      rw [Finset.sum_Ico_succ_top hlo, ih (by omega)]
      have hkn : k < n := by omega
      simp only [GridNodes.stepVarN, hkn, ↓reduceDIte, GridNodes.stepVar, Fin.castSucc_mk,
        Fin.succ_mk]
      ring
  exact key hi h hi.isLt

omit [NeZero L] in
/-- `Y⁻¹(Z_hi − Z_lo)` is the weighted sum of the draws on `[lo, hi)`. -/
private theorem history_term {n : ℕ} (Y γ : ℝ) (g : GridNodes n) (lo hi : ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ n) (ω : GridSpace (Site L) n fun _ => Site L → ℝ) :
    Y⁻¹ • (ctGridZ g γ ω hi - ctGridZ g γ ω lo) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => lo ≤ (m : ℕ) ∧ (m : ℕ) < hi),
        (Y⁻¹ * Real.sqrt (g.stepVarN γ m)) • ω.2.1 m := by
  ext x
  simp only [Pi.smul_apply, Pi.sub_apply, ctGridZ, smul_eq_mul, Finset.sum_apply]
  rw [← Finset.sum_Ico_eq_sub _ hlh, Finset.mul_sum,
    history_sum_Ico lo hi hhi (fun m => Y⁻¹ * (Real.sqrt (g.stepVarN γ m) * drawAt ω m x))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [drawAt, mul_assoc]

/-- The variance rows of Lemma 24 [ph:law]: the seed variance plus the variance of the history
block is `M⁻¹ − r` at the marking time, and the variance of the fresh block is `r`. -/
private theorem history_variance_rows {M Y j : ℝ} (hM : 1 < M) (hY : 0 < Y) :
    (1 - Real.exp (-j) / Y) / trialMass M +
        Y⁻¹ ^ 2 * (Y / trialMass M * Real.exp (-j) -
          Y / trialMass M * Real.exp (-markTime M Y)) = M⁻¹ - reserveVar M ∧
      Y⁻¹ ^ 2 * (Y / trialMass M * Real.exp (-markTime M Y) -
          Y / trialMass M * Real.exp (-obsTime .transmission M Y)) = reserveVar M := by
  have hM0 : 0 < M := by linarith
  have hm : 0 < trialMass M := by unfold trialMass etaF; positivity
  have h1 := exposed_at_markTime hM hY
  have h2 := exposed_at_obsTime .transmission hM0 hY
  rw [trialMassOf_transmission] at h1 h2
  have hr : markVar M = reserveVar M := rfl
  rw [hr] at h1
  constructor
  · have e : (1 - Real.exp (-j) / Y) / trialMass M +
        Y⁻¹ ^ 2 * (Y / trialMass M * Real.exp (-j) - Y / trialMass M * Real.exp (-markTime M Y)) =
        (trialMass M)⁻¹ - (trialMass M)⁻¹ * Real.exp (-markTime M Y) / Y := by
      field_simp
      ring
    rw [e, h1]
  · have e : Y⁻¹ ^ 2 * (Y / trialMass M * Real.exp (-markTime M Y) -
          Y / trialMass M * Real.exp (-obsTime .transmission M Y)) =
        ((trialMass M)⁻¹ - (trialMass M)⁻¹ * Real.exp (-obsTime .transmission M Y) / Y) -
          ((trialMass M)⁻¹ - (trialMass M)⁻¹ * Real.exp (-markTime M Y) / Y) := by
      field_simp
      ring
    rw [e, h2, h1]
    ring

/-- The terminal pair of the native history has the law `ctTermLaw` (Lemma 24
[ph:law]), for every grid with nodes `j`, `i`, `T_g`, every mesh. -/
theorem ctHist_map (M Y j : ℝ) (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) (hΦ : Measurable Φ)
    (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
    (hM : 1 < M) (hY : 0 < Y) (hj : Real.exp (-j) < Y) (hk : k₀ < k₁)
    (h0 : g.time k₀ = j) (h1 : g.time k₁ = markTime M Y)
    (hn : g.time (Fin.last n) = obsTime .transmission M Y)
    (hP0 : P k₀ = Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M)))
    (hP1 : P k₁ = Measure.pi fun _ : Site L => unifLaw (1 / 2)) :
    (gridMeasure P).map (ctHistTerm Y (Y / trialMass M) g k₀ k₁ Φ) = ctTermLaw M L Φ := by
  have hM0 : 0 < M := by linarith
  have hm : 0 < trialMass M := by unfold trialMass etaF; positivity
  have hγ : 0 ≤ Y / trialMass M := by positivity
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, ∀ m, a m = Y⁻¹ * Real.sqrt ((g.stepVarN (Y / trialMass M)) m) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s : Finset (Fin n), s = Finset.univ.filter
      (fun m : Fin n => (k₀ : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (k₁ : ℕ)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s : Finset (Fin n), s = Finset.univ.filter
      (fun m : Fin n => (k₁ : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < n) := ⟨_, rfl⟩
  have hk' : (k₀ : ℕ) ≤ (k₁ : ℕ) := Fin.le_iff_val_le_val.1 hk.le
  have hdisj : Disjoint s₁ s₂ := by
    rw [hs₁, hs₂, Finset.disjoint_filter]
    intro m _ h1 h2
    omega
  -- the terminal pair as the image of the three independent blocks
  have hterm : ctHistTerm Y (Y / trialMass M) g k₀ k₁ Φ =
      (fun p : ((Site L → ℝ) × (Site L → ℝ)) × (Site L → ℝ) =>
        (p.1.1 + (Φ p.1).1 + p.2, (Φ p.1).2)) ∘
      (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
        ((ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m, ω.1 k₁), ∑ m ∈ s₂, a m • ω.2.1 m)) := by
    funext ω
    have e1 := history_term (L := L) Y (Y / trialMass M) g k₀ k₁ hk' k₁.is_le ω
    have e2 := history_term (L := L) Y (Y / trialMass M) g k₁ n k₁.is_le le_rfl ω
    simp only [ctHistTerm, ctHistPot, ctHistStr, ctHistVi, Function.comp_apply]
    rw [e1, e2, hs₁, hs₂]
    simp only [ha]
  have hFm : Measurable (fun p : ((Site L → ℝ) × (Site L → ℝ)) × (Site L → ℝ) =>
      (p.1.1 + (Φ p.1).1 + p.2, (Φ p.1).2)) := by
    have hΦ1 : Measurable (fun p : ((Site L → ℝ) × (Site L → ℝ)) × (Site L → ℝ) => Φ p.1) :=
      hΦ.comp measurable_fst
    exact ((measurable_fst.fst.add hΦ1.fst).add measurable_snd).prodMk hΦ1.snd
  have hHm : Measurable (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ((ω.1 k₀ + ∑ m ∈ s₁, a m • ω.2.1 m, ω.1 k₁), ∑ m ∈ s₂, a m • ω.2.1 m)) := by
    fun_prop
  -- the variances
  have hq₀ : 0 ≤ (1 - Real.exp (-j) / Y) / trialMass M :=
    div_nonneg (sub_nonneg.2 ((div_le_one hY).2 hj.le)) hm.le
  have hsum : ∀ lo hi : Fin (n + 1), lo ≤ hi →
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => (lo : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (hi : ℕ)),
        a m ^ 2 = Y⁻¹ ^ 2 * (remVar (Y / trialMass M) (g.time lo) -
          remVar (Y / trialMass M) (g.time hi)) := by
    intro lo hi hlh
    rw [← history_telescope g (Y / trialMass M) lo hi hlh, Finset.mul_sum,
      history_sum_Ico (lo : ℕ) hi hi.is_le (fun m => Y⁻¹ ^ 2 * g.stepVarN (Y / trialMass M) m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ha, mul_pow, Real.sq_sqrt (history_stepVarN_nonneg g hγ m)]
  have hsum₁ : ∑ m ∈ s₁, a m ^ 2 = Y⁻¹ ^ 2 * (Y / trialMass M * Real.exp (-j) -
      Y / trialMass M * Real.exp (-markTime M Y)) := by
    rw [hs₁, hsum k₀ k₁ hk.le]
    simp only [remVar, h0, h1]
  have hsum₂ : ∑ m ∈ s₂, a m ^ 2 = Y⁻¹ ^ 2 * (Y / trialMass M * Real.exp (-markTime M Y) -
      Y / trialMass M * Real.exp (-obsTime .transmission M Y)) := by
    have := hsum k₁ (Fin.last n) (Fin.le_last k₁)
    rw [hs₂]
    simp only [remVar, h1, hn, Fin.val_last] at this ⊢
    exact this
  obtain ⟨V1, V2⟩ := history_variance_rows (j := j) hM hY
  have hnn₁ : 0 ≤ ∑ m ∈ s₁, a m ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M) +
      Real.toNNReal (∑ m ∈ s₁, a m ^ 2) = Real.toNNReal (M⁻¹ - reserveVar M) := by
    rw [← Real.toNNReal_add hq₀ hnn₁, hsum₁, V1]
  have hB : Real.toNNReal (∑ m ∈ s₂, a m ^ 2) = Real.toNNReal (reserveVar M) := by
    rw [hsum₂, V2]
  rw [hterm, ← Measure.map_map hFm hHm, history_assemble P k₀ k₁ hk.ne a hdisj _ hP0,
    hA, hB, hP1]
  rfl

end Anderson2D.Native
