module

public import AndersonEdge.Growth.Labels
public import Anderson2D.Growth.SmoothTraceLeg

/-!
# The smooth trace of a centered compression along a leg

The probability estimate of §38.2 [sub:growth-2]: the exponential moment of `Φ(Z − g[w])` along the
nodes of a leg, for weights, sites and a scalar that are functions of the past at the start. The
bounds contain `∑_jw_jy_{x_j}` and not the number of labels.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Growth Anderson2D.TwoGauss
  Anderson2D.Unif

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {N : ℕ}

/-- The weights of the labels as a function on the sites, zero off the labels. -/
def siteWeight (w : Fin N → ℝ) (x : Fin N → Site l) (y : Site l) : ℝ := ∑ j with x j = y, w j

omit [NeZero l] in
/-- At the site of a label the site weight is the weight of the label, for distinct sites. -/
private theorem siteWeight_at {w : Fin N → ℝ} {x : Fin N → Site l} (hx : Function.Injective x)
    (i : Fin N) : siteWeight w x (x i) = w i := by
  have h : (Finset.univ.filter fun j => x j = x i) = {i} := by
    ext j
    simp [hx.eq_iff]
  rw [siteWeight, h, Finset.sum_singleton]

/-- For distinct sites the weighted sum of a function over the sites is the sum over the labels:
`∑_yw̃_yφ_y = ∑_jw_jφ(x_j)`, and `W^{1/2}CW^{1/2}` is the submatrix of `√w̃G√w̃` on the labels, as
in §38.2 [sub:growth-2]. -/
theorem siteWeight_labels {w : Fin N → ℝ} {x : Fin N → Site l} (hx : Function.Injective x)
    (φ : Site l → ℝ) (G : Matrix (Site l) (Site l) ℂ) :
    ∑ y, siteWeight w x y * φ y = ∑ j, w j * φ (x j) ∧
      (smoothTraceLeg_wt (fun y => √(siteWeight w x y)) G).submatrix x x =
        weightA w (G.submatrix x x) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_fiberwise Finset.univ x fun j => w j * φ (x j)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [siteWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  · ext i j
    simp [smoothTraceLeg_wt, weightA, rdiag, mul_diagonal, diagonal_mul, siteWeight_at hx]

/-- The smooth trace `Φ` of (33.4) [eq:L14] is continuous. -/
private theorem siteWeight_phi_continuous (N : ℕ) : Continuous (smoothTrace (N := N)) := by
  obtain ⟨B, -, -, hstep⟩ := smoothTrace_step N
  refine continuous_iff_continuousAt.2 fun Z => ?_
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin N) (Fin N) ℂ → ℝ,
      L = fun Z' => ((B Z)ᴴ * (Z' - Z)).trace.re := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin N) (Fin N) ℂ → ℝ,
      Q = fun Z' => 1 / 2 * ∑ i, ∑ j, ‖(Z' - Z) i j‖ ^ 2 := ⟨_, rfl⟩
  have hLc : Continuous L := by
    rw [hL]
    exact Complex.continuous_re.comp
      ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_trace)
  have hQc : Continuous Q := by
    rw [hQ]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_id.sub continuous_const).matrix_elem i j).norm).pow 2
  have hL0 : L Z = 0 := by simp [hL]
  have hQ0 : Q Z = 0 := by simp [hQ]
  have h1 : Filter.Tendsto (fun Z' => smoothTrace Z + L Z') (nhds Z) (nhds (smoothTrace Z)) := by
    have hc : Continuous fun Z' => smoothTrace Z + L Z' := continuous_const.add hLc
    have h := hc.tendsto Z
    rwa [hL0, add_zero] at h
  have h2 : Filter.Tendsto (fun Z' => smoothTrace Z + L Z' + Q Z') (nhds Z)
      (nhds (smoothTrace Z)) := by
    have hc : Continuous fun Z' => smoothTrace Z + L Z' + Q Z' := (continuous_const.add hLc).add hQc
    have h := hc.tendsto Z
    rwa [hL0, hQ0, add_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun Z' => ?_) fun Z' => ?_
  · have := (hstep Z Z').1
    simp only [hL]
    linarith
  · have := (hstep Z Z').2
    simp only [hL, hQ]
    linarith

/-- A sum over distinct sites of a nonnegative function is at most the sum over all sites. -/
private theorem siteWeight_sum_le {x : Fin N → Site l} (hx : Function.Injective x)
    (f : Site l → ℝ) (hf : ∀ a, 0 ≤ f a) : ∑ i, f (x i) ≤ ∑ a, f a := by
  rw [← Finset.sum_image (f := f) (g := x) (s := Finset.univ) fun i _ j _ h => hx h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hf a

/-- The convexity of §38.2 [sub:growth-2]: for a fixed matrix `M` and distinct sites the function
`Z ↦ Φ(Z|_x − M)` has a gradient of operator norm at most one and a remainder of at most half the
squared Hilbert–Schmidt norm. -/
theorem phi_labels_step {x : Fin N → Site l} (hx : Function.Injective x)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    smoothTraceLeg_StepF (fun Z => smoothTrace (Z.submatrix x x - M)) ∧
      Measurable fun Z : Matrix (Site l) (Site l) ℂ => smoothTrace (Z.submatrix x x - M) := by
  have hc : Continuous fun Z : Matrix (Site l) (Site l) ℂ => smoothTrace (Z.submatrix x x - M) :=
    (siteWeight_phi_continuous N).comp
      ((continuous_id.matrix_submatrix x x).sub continuous_const)
  refine ⟨fun Z => ?_, hc.measurable⟩
  obtain ⟨B, -, hB, hstep⟩ := smoothTrace_step N
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = B (Z.submatrix x x - M) := ⟨_, rfl⟩
  have key : ∀ f : Site l → Site l → ℂ,
      ∑ a, ∑ b, (∑ i, ∑ j, if x i = a ∧ x j = b then star (B₀ i j) else 0) * f a b =
        ∑ i, ∑ j, star (B₀ i j) * f (x i) (x j) := fun f => by
    have h1 : ∑ a, ∑ b, (∑ i, ∑ j, if x i = a ∧ x j = b then star (B₀ i j) else 0) * f a b =
        ∑ a, ∑ b, ∑ i, ∑ j,
          if x i = a then (if x j = b then star (B₀ i j) * f a b else 0) else 0 := by
      simp only [Finset.sum_mul, ite_mul, zero_mul, ite_and]
    rw [h1, Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  refine ⟨of fun a b => ∑ i, ∑ j, if x i = a ∧ x j = b then star (B₀ i j) else 0,
    fun p q => ?_, fun Z' => ?_⟩
  · have e : ∑ a, ∑ b, (of fun a b => ∑ i, ∑ j, if x i = a ∧ x j = b then star (B₀ i j) else 0 :
        Matrix (Site l) (Site l) ℂ) a b * p a * q b =
          ∑ i, ∑ j, star (B₀ i j) * (p (x i) * q (x j)) := by
      simp only [of_apply, mul_assoc]
      exact key fun a b => p a * q b
    have h := smoothTraceLeg_contr_of_norm (Equiv.refl (Fin N)) B₀ (hB₀ ▸ hB _)
      (fun i => p (x i)) (fun j => q (x j))
    simp only [of_apply, Equiv.refl_symm, Equiv.refl_apply, mul_assoc] at h
    rw [e]
    refine h.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact Real.sqrt_le_sqrt (siteWeight_sum_le hx (fun a => ‖p a‖ ^ 2) fun _ => sq_nonneg _)
    · exact Real.sqrt_le_sqrt (siteWeight_sum_le hx (fun a => ‖q a‖ ^ 2) fun _ => sq_nonneg _)
  · have h := (hstep (Z.submatrix x x - M) (Z'.submatrix x x - M)).2
    rw [← hB₀, sub_sub_sub_cancel_right] at h
    have htr : (B₀ᴴ * (Z'.submatrix x x - Z.submatrix x x)).trace =
        ∑ a, ∑ b, (of fun a b => ∑ i, ∑ j, if x i = a ∧ x j = b then star (B₀ i j) else 0 :
          Matrix (Site l) (Site l) ℂ) a b * (Z' a b - Z a b) := by
      simp only [of_apply]
      rw [key fun a b => Z' a b - Z a b]
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Matrix.sub_apply, submatrix_apply]
      exact Finset.sum_comm
    have hsq : ∑ i, ∑ j, ‖(Z'.submatrix x x - Z.submatrix x x) i j‖ ^ 2 ≤
        ∑ a, ∑ b, ‖Z' a b - Z a b‖ ^ 2 := by
      simp only [Matrix.sub_apply, submatrix_apply]
      refine (Finset.sum_le_sum fun i _ => siteWeight_sum_le hx
        (fun b => ‖Z' (x i) b - Z (x i) b‖ ^ 2) fun _ => sq_nonneg _).trans ?_
      exact siteWeight_sum_le hx (fun a => ∑ b, ‖Z' a b - Z a b‖ ^ 2)
        fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [htr] at h
    linarith

/-- Two independent copies of a product law, mixed coordinate by coordinate, have the product
law. -/
private theorem siteWeight_mix {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : κ → Prop) [DecidablePred p] :
    MeasurePreserving (fun q : (∀ i, E i) × (∀ i, E i) => fun i => if p i then q.1 i else q.2 i)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable fun q : (∀ i, E i) × (∀ i, E i) =>
      fun i => if p i then q.1 i else q.2 i := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : p i
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : (fun q : (∀ i, E i) × (∀ i, E i) => fun i => if p i then q.1 i else q.2 i) ⁻¹'
        Set.univ.pi s =
      (Set.univ.pi fun i => if p i then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if p i then Set.univ else s i) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases h : p i <;> simp [h]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Exchange of the middle factors of a product of four probability laws. -/
private theorem siteWeight_shuffle {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    (μd : Measure δ) [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    [IsProbabilityMeasure μc] [IsProbabilityMeasure μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod
    ((measurePreserving_prodAssoc μb μc μd).symm MeasurableEquiv.prodAssoc)
  have h3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm MeasurableEquiv.prodAssoc
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- The past of one copy of the grid space spliced with the future of another has the grid law. -/
private theorem siteWeight_splice {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) :
    MeasurePreserving (fun q : GridSpace ι n Ωs × GridSpace ι n Ωs =>
        (((fun j => if (j : ℕ) ≤ k then q.1.1 j else q.2.1 j),
          (fun j => if (j : ℕ) < k then q.1.2.1 j else q.2.2.1 j), q.2.2.2) :
            GridSpace ι n Ωs))
      ((gridMeasure P).prod (gridMeasure P)) (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  unfold gridMeasure
  have h1 := siteWeight_shuffle (Measure.pi P)
    ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι)) (Measure.pi P)
    ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι))
  have h2 := siteWeight_shuffle (Measure.pi fun _ : Fin n => stdGauss ι) (stdGauss ι)
    (Measure.pi fun _ : Fin n => stdGauss ι) (stdGauss ι)
  have hA := siteWeight_mix P fun j => (j : ℕ) ≤ k
  have hB := siteWeight_mix (fun _ : Fin n => stdGauss ι) fun j => (j : ℕ) < k
  have h3 := (hB.prod (measurePreserving_snd (μ := stdGauss ι) (ν := stdGauss ι))).comp h2
  exact (hA.prod h3).comp h1

/-- A function of the past at node `k` takes the same value at two points with the same seeds up
to `k` and the same draws before `k`. -/
private theorem siteWeight_past {ι β : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] [MeasurableSpace β] [MeasurableSingletonClass β]
    {k : ℕ} {f : GridSpace ι n Ωs → β} (hf : Measurable[gridPast k] f) {ω ω' : GridSpace ι n Ωs}
    (h1 : ∀ j : Fin (n + 1), (j : ℕ) ≤ k → ω'.1 j = ω.1 j)
    (h2 : ∀ j : Fin n, (j : ℕ) < k → ω'.2.1 j = ω.2.1 j) : f ω' = f ω := by
  obtain ⟨π, hπ⟩ : ∃ π : GridSpace ι n Ωs →
      (∀ j : {j : Fin (n + 1) // (j : ℕ) ≤ k}, Ωs j.val) × ({j : Fin n // (j : ℕ) < k} → ι → ℝ),
      π = fun ω => (fun j => ω.1 j.val, fun j => ω.2.1 j.val) := ⟨_, rfl⟩
  have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) k ≤ MeasurableSpace.comap π inferInstance := by
    refine sup_le (iSup₂_le fun j hj => ?_) (iSup₂_le fun j hj => ?_)
    · refine Measurable.comap_le (m₁ := MeasurableSpace.comap π inferInstance) ?_
      have e : (fun ω : GridSpace ι n Ωs => ω.1 j) =
          (fun p => p.1 (⟨j, hj⟩ : {j : Fin (n + 1) // (j : ℕ) ≤ k})) ∘ π := by
        rw [hπ]
        rfl
      rw [e]
      exact ((measurable_pi_apply _).comp measurable_fst).comp (comap_measurable π)
    · refine Measurable.comap_le (m₁ := MeasurableSpace.comap π inferInstance) ?_
      have e : (fun ω : GridSpace ι n Ωs => ω.2.1 j) =
          (fun p => p.2 (⟨j, hj⟩ : {j : Fin n // (j : ℕ) < k})) ∘ π := by
        rw [hπ]
        rfl
      rw [e]
      exact ((measurable_pi_apply _).comp measurable_snd).comp (comap_measurable π)
  obtain ⟨T, -, hT⟩ : MeasurableSet[MeasurableSpace.comap π inferInstance] (f ⁻¹' {f ω}) :=
    hle _ (hf (measurableSet_singleton _))
  have hππ : π ω' = π ω := by
    rw [hπ]
    exact Prod.ext (funext fun j => h1 j.val j.property) (funext fun j => h2 j.val j.property)
  have h3 : ω ∈ π ⁻¹' T := by
    rw [hT]
    exact Set.mem_preimage.2 rfl
  have h4 : ω' ∈ π ⁻¹' T := by
    rw [Set.mem_preimage, hππ]
    exact h3
  rw [hT] at h4
  exact h4

/-- The frozen process depends on the history only through its start and the draws from the start
node on. -/
private theorem siteWeight_frozen {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    {z z' : GridSpace ι n Ωs → ι → ℝ} {ω ω' : GridSpace ι n Ωs} (hz : z ω = z' ω')
    (hd : ∀ m, drawAt ω (k₀ + m) = drawAt ω' (k₀ + m)) (j : ℕ) :
    frozenSeq g γ guard x k₀ z ω j = frozenSeq g γ guard x k₀ z' ω' j := by
  induction j with
  | zero => simp only [frozenSeq, hz]
  | succ j ih =>
    simp only [frozenSeq]
    rw [ih, hd j]

/-- Two runs on the same grid from the same node have the same node times. -/
private theorem siteWeight_time {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {a b : Run l n Ωs} (hg : a.g = b.g) (hk : a.k₀ = b.k₀) (j : ℕ) : a.t j = b.t j := by
  unfold Run.t
  rw [hg, hk]

/-- The run whose start potential and base matrix are fixed at the history `ω₀` has at `ω` the
guard, states and data of the run at a history `ω'` with the start data of `ω₀` and the draws of
`ω`. -/
private theorem siteWeight_atPast {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω₀ ω ω' : GridSpace (Site l) n Ωs)
    (hH : r.H0 ω' = r.H0 ω₀) (hz : r.z₀ ω' = r.z₀ ω₀)
    (hd : ∀ m, drawAt ω (r.k₀ + m) = drawAt ω' (r.k₀ + m)) (j : ℕ) :
    ({ r with z₀ := fun _ => r.z₀ ω₀, H0 := fun _ => r.H0 ω₀ } : Run l n Ωs).guard ω =
        r.guard ω' ∧
      ({ r with z₀ := fun _ => r.z₀ ω₀, H0 := fun _ => r.H0 ω₀ } : Run l n Ωs).st ω j =
        r.st ω' j ∧
      ({ r with z₀ := fun _ => r.z₀ ω₀, H0 := fun _ => r.H0 ω₀ } : Run l n Ωs).dat ω j =
        r.dat ω' j := by
  have hg : ({ r with z₀ := fun _ => r.z₀ ω₀, H0 := fun _ => r.H0 ω₀ } : Run l n Ωs).guard ω =
      r.guard ω' := by
    unfold Run.guard
    dsimp only
    rw [hH]
  have hs : ({ r with z₀ := fun _ => r.z₀ ω₀, H0 := fun _ => r.H0 ω₀ } : Run l n Ωs).st ω j =
      r.st ω' j := by
    unfold Run.st
    rw [hg]
    exact siteWeight_frozen r.g r.γ (r.guard ω') r.x r.k₀ (z := fun _ => r.z₀ ω₀) hz.symm hd j
  have ht := siteWeight_time
    (a := ({ r with z₀ := fun _ => r.z₀ ω₀, H0 := fun _ => r.H0 ω₀ } : Run l n Ωs)) (b := r)
    rfl rfl j
  refine ⟨hg, hs, ?_⟩
  unfold Run.dat
  rw [hs, ht]
  dsimp only
  rw [hH]

/-- The good event of a node and the weighted resolvent at it are measurable. -/
private theorem siteWeight_meas {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ} (hR : RunHyps r gp aH Ng N0 AF D)
    {w : GridSpace (Site l) n Ωs → Site l → ℝ} (hw : Measurable w) (ā : ℝ) (j : ℕ) :
    MeasurableSet (smoothTraceLeg_good r w ā j) ∧ Measurable (smoothTraceLeg_mat r w j) := by
  obtain ⟨hZ, hA, -, -⟩ := run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ _ => 0) j hR
    measurable_const
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hR.2.1.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hR.2.1.1.mono (gridPast_le _) le_rfl).subtype_mk
  have hZ' : Measurable fun ω => (r.st ω j).2 := hZ.mono (gridPast_le _) le_rfl
  have hZt : Measurable fun ω => ((r.st ω j).2, r.t j) := hZ'.prodMk measurable_const
  have hq : Measurable fun ω => ((⟨r.H0 ω, hR.2.1.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j).2, r.t j)) := hH.prodMk hZt
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have h1 := hν.comp hq
  have h2 := hG.comp hq
  simp only [Function.comp_def] at h1 h2
  have ey : ∀ ω x, (r.dat ω j).y x = (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) x).im :=
    fun _ _ => rfl
  have eG : ∀ ω, (r.dat ω j).G = stateG' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) := fun _ => rfl
  constructor
  · have e : smoothTraceLeg_good r w ā j =
        {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
        ({ω | ∑ x, w ω x * (r.dat ω j).y x ≤ ā} ∩ ⋂ x, {ω | w ω x ≤ ((l : ℝ) ^ 2) ^ 2}) := by
      ext ω
      simp [smoothTraceLeg_good]
    rw [e]
    refine (gridPast_le _ _ hA).inter (MeasurableSet.inter ?_ ?_)
    · refine measurableSet_le (Finset.measurable_sum _ fun x _ => ?_) measurable_const
      simp only [ey]
      exact ((measurable_pi_apply x).comp hw).mul
        (Complex.measurable_im.comp ((measurable_pi_apply x).comp h1))
    · exact MeasurableSet.iInter fun x =>
        measurableSet_le ((measurable_pi_apply x).comp hw) measurable_const
  · have hs : ∀ y : Site l, Measurable fun ω => ((√(w ω y) : ℝ) : ℂ) := fun y =>
      Complex.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply y).comp hw))
    refine Matrix.measurable_iff.2 fun x z => ?_
    simp only [smoothTraceLeg_mat, smoothTraceLeg_wt, of_apply, eG]
    exact ((hs x).mul h2.eval_matrix).mul (hs z)

/-- The exponential moment along a leg for a function of the matrix with a parameter known at the
start, §38.2 [sub:growth-2]. -/
theorem trace_param (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH : ℝ) :
    ∃ CV : ℝ, 0 < CV ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng D : ℝ)
      (Θ : Type) [MeasurableSpace Θ] (θ : GridSpace (Site l) n Ωs → Θ)
      (F : Θ → Matrix (Site l) (Site l) ℂ → ℝ) (w : GridSpace (Site l) n Ωs → Site l → ℝ)
      (ā t lam : ℝ) (L : ℕ),
      RunHyps r gp aH Ng N0 AF D → (∀ ϑ, smoothTraceLeg_StepF (F ϑ)) →
      Measurable (Function.uncurry F) → Measurable[gridPast r.k₀] θ →
      Measurable[gridPast r.k₀] w → (∀ ω x, 0 ≤ w ω x) → 0 ≤ t → t ≤ (l : ℝ) ^ 2 →
      r.k₀ + L ≤ n →
      gridMeasure P {ω | (∀ i < L, ω ∈ smoothTraceLeg_good r w ā i) ∧
        lam ≤ F (θ ω) (smoothTraceLeg_mat r w L ω) - F (θ ω) (smoothTraceLeg_mat r w 0 ω)} ≤
        ENNReal.ofReal (Real.exp (-(t * lam) +
          smoothTraceLeg_rate CV gp.q gp.J r.γ ā t * (r.t L - r.t 0))) := by
  obtain ⟨CV, hCV, AF0, H⟩ := smoothTraceLeg_bound gp hgp aH
  refine ⟨CV, hCV, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ r Ng D Θ _ θ F w ā t lam L hR hF hFm hθ hw hw0 ht0 ht2 hL => ?_⟩
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨S, hS⟩ : ∃ S, S = {ω | (∀ i < L, ω ∈ smoothTraceLeg_good r w ā i) ∧
      lam ≤ F (θ ω) (smoothTraceLeg_mat r w L ω) - F (θ ω) (smoothTraceLeg_mat r w 0 ω)} :=
    ⟨_, rfl⟩
  rw [← hS]
  have hSm : MeasurableSet S := by
    have hw' : Measurable w := hw.mono (gridPast_le _) le_rfl
    have hθ' : Measurable θ := hθ.mono (gridPast_le _) le_rfl
    have hF' : ∀ j, Measurable fun ω => F (θ ω) (smoothTraceLeg_mat r w j ω) := fun j =>
      hFm.comp (hθ'.prodMk (siteWeight_meas hR hw' ā j).2)
    have e : S = (⋂ i, ⋂ (_ : i < L), smoothTraceLeg_good r w ā i) ∩
        {ω | lam ≤ F (θ ω) (smoothTraceLeg_mat r w L ω) -
          F (θ ω) (smoothTraceLeg_mat r w 0 ω)} := by
      ext ω
      simp [hS]
    rw [e]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (siteWeight_meas hR hw' ā i).1).inter
      (measurableSet_le measurable_const ((hF' L).sub (hF' 0)))
  have hsp := siteWeight_splice (ι := Site l) P r.k₀
  rw [← hsp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply (hsp.measurable hSm)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-(t * lam) +
    smoothTraceLeg_rate CV gp.q gp.J r.γ ā t * (r.t L - r.t 0)))) fun ω₀ => ?_).trans
    (by rw [lintegral_const, measure_univ, mul_one])
  obtain ⟨r', hr'⟩ : ∃ r' : Run l n Ωs,
      r' = { r with z₀ := fun _ => r.z₀ ω₀, H0 := fun _ => r.H0 ω₀ } := ⟨_, rfl⟩
  have hR' : RunHyps r' gp aH Ng N0 AF D := by
    rw [hr']
    exact ⟨hR.1, ⟨measurable_const, fun _ => hR.2.1.2 ω₀⟩, measurable_const,
      fun _ => hR.2.2.2.1 ω₀, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2⟩
  have hk : r'.k₀ = r.k₀ := by rw [hr']
  have hγ : r'.γ = r.γ := by rw [hr']
  have ht : ∀ j, r'.t j = r.t j := fun j => siteWeight_time (by rw [hr']) hk j
  have h := H l n Ωs P r' Ng D (F (θ ω₀)) (fun _ => w ω₀) ā t lam L hR' (hF _)
    (hFm.comp measurable_prodMk_left) measurable_const (fun _ => hw0 ω₀) ht0 ht2
    (by rw [hk]; exact hL)
  rw [hγ, ht, ht] at h
  refine le_trans (measure_mono fun ω hω => ?_) h
  obtain ⟨sp, hsp'⟩ : ∃ sp : GridSpace (Site l) n Ωs,
      sp = ((fun j : Fin (n + 1) => if (j : ℕ) ≤ r.k₀ then ω₀.1 j else ω.1 j),
        (fun j : Fin n => if (j : ℕ) < r.k₀ then ω₀.2.1 j else ω.2.1 j), ω.2.2) := ⟨_, rfl⟩
  have hmem : sp ∈ S := by
    rw [hsp']
    exact hω
  rw [hS] at hmem
  have p1 : ∀ j : Fin (n + 1), (j : ℕ) ≤ r.k₀ → sp.1 j = ω₀.1 j := fun j hj => by
    rw [hsp']
    exact ite_eq_left hj
  have p2 : ∀ j : Fin n, (j : ℕ) < r.k₀ → sp.2.1 j = ω₀.2.1 j := fun j hj => by
    rw [hsp']
    exact ite_eq_left hj
  have hH : r.H0 sp = r.H0 ω₀ := by
    ext x z
    exact siteWeight_past (f := fun ω => r.H0 ω x z)
      ((Matrix.measurable_apply (i := x) (j := z)).comp hR.2.1.1) p1 p2
  have hz : r.z₀ sp = r.z₀ ω₀ := siteWeight_past hR.2.2.1 p1 p2
  have hww : w sp = w ω₀ := siteWeight_past hw p1 p2
  have hFθ : F (θ sp) = F (θ ω₀) := funext fun Z =>
    siteWeight_past (f := fun ω => F (θ ω) Z) (hFm.comp (hθ.prodMk measurable_const)) p1 p2
  have hd : ∀ m, drawAt ω (r.k₀ + m) = drawAt sp (r.k₀ + m) := fun m => by
    unfold drawAt
    split_ifs with hm
    · rw [hsp']
      exact (ite_eq_right (show ¬ r.k₀ + m < r.k₀ by omega)).symm
    · rfl
  have hfr : ∀ j, r'.guard ω = r.guard sp ∧ r'.st ω j = r.st sp j ∧ r'.dat ω j = r.dat sp j :=
    fun j => by
      rw [hr']
      exact siteWeight_atPast r ω₀ ω sp hH hz hd j
  have hmat : ∀ j, smoothTraceLeg_mat r' (fun _ => w ω₀) j ω = smoothTraceLeg_mat r w j sp :=
    fun j => by
      unfold smoothTraceLeg_mat
      rw [(hfr j).2.2, hww]
  have hgood : ∀ j, sp ∈ smoothTraceLeg_good r w ā j →
      ω ∈ smoothTraceLeg_good r' (fun _ => w ω₀) ā j := fun j hj => by
    unfold smoothTraceLeg_good at hj ⊢
    simp only [Set.mem_ofPred_eq] at hj ⊢
    rw [(hfr j).1, (hfr j).2.1, (hfr j).2.2, hk, ← hww]
    exact hj
  refine ⟨fun i hi => hgood i (hmem.1 i hi), ?_⟩
  rw [hmat, hmat, ← hFθ]
  exact hmem.2

/-- The trace estimate of §38.2 [sub:growth-2] for distinct labels: while `∑_jw_jy_{x_j} ≤ ā`, the
increment of `Φ(Z − g[w])` along a leg reaches `lam` with probability at most `exp(−lam + ρ·(elapsed
time))`, `ρ = O(ā/√u + ā²/u) + 1`. The bound does not contain the number of labels. -/
theorem trace_labels (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH : ℝ) :
    ∃ CV : ℝ, 0 < CV ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng D : ℝ)
      (N : ℕ) (w : GridSpace (Site l) n Ωs → Fin N → ℝ)
      (x : GridSpace (Site l) n Ωs → Fin N → Site l)
      (g ā lam : ℝ) (L : ℕ),
      RunHyps r gp aH Ng N0 AF D → Measurable[gridPast r.k₀] w → Measurable[gridPast r.k₀] x →
      r.k₀ + L ≤ n →
      gridMeasure P {ω | ((∀ j, 0 ≤ w ω j ∧ w ω j ≤ ((l : ℝ) ^ 2) ^ 2) ∧
          Function.Injective (x ω)) ∧
          (∀ i < L, ((r.st ω i).1 = true ∧ (r.st ω i).2 ∈ r.guard ω (r.k₀ + i)) ∧
          ∑ j, w ω j * (r.dat ω i).y (x ω j) ≤ ā) ∧
        lam ≤ smoothTrace (cenA (w ω) ((r.dat ω L).G.submatrix (x ω) (x ω)) g) -
          smoothTrace (cenA (w ω) ((r.dat ω 0).G.submatrix (x ω) (x ω)) g)} ≤
        ENNReal.ofReal (Real.exp (-lam +
          smoothTraceLeg_rate CV gp.q gp.J r.γ ā 1 * (r.t L - r.t 0))) := by
  obtain ⟨CV, hCV, AF0, H⟩ := trace_param gp hgp aH
  refine ⟨CV, hCV, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ r Ng D N w x g ā lam L hR hw hx hL => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin N → ℝ) × (Fin N → Site l) → Matrix (Site l) (Site l) ℂ → ℝ,
      F = fun θ Z => if Function.Injective θ.2 then
        smoothTrace (Z.submatrix θ.2 θ.2 - rdiag fun j => g * θ.1 j) else 0 := ⟨_, rfl⟩
  have hStep : ∀ θ, smoothTraceLeg_StepF (F θ) := fun θ => by
    by_cases h : Function.Injective θ.2
    · simp only [hF, ite_eq_left h]
      exact (phi_labels_step h _).1
    · simp only [hF, ite_eq_right h]
      exact fun _ => ⟨0, fun p q => by
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero]
        positivity, fun _ => by
        simp only [sub_self, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Complex.zero_re,
          zero_add]
        positivity⟩
  have hFm : Measurable (Function.uncurry F) := by
    have hG : Measurable fun q : ((Fin N → ℝ) × Matrix (Site l) (Site l) ℂ) × (Fin N → Site l) =>
        F (q.1.1, q.2) q.1.2 := by
      refine measurable_from_prod_countable_left fun x' => ?_
      by_cases h : Function.Injective x'
      · simp only [hF, ite_eq_left h]
        refine (Continuous.comp (siteWeight_phi_continuous N) ?_).measurable
        unfold rdiag
        exact (continuous_snd.matrix_submatrix x' x').sub (Continuous.matrix_diagonal
          (continuous_pi fun j => Complex.continuous_ofReal.comp
            (continuous_const.mul ((continuous_apply j).comp continuous_fst))))
      · simp only [hF, ite_eq_right h]
        exact measurable_const
    exact hG.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  obtain ⟨wt, hwt⟩ : ∃ wt : GridSpace (Site l) n Ωs → Site l → ℝ,
      wt = fun ω => siteWeight (fun j => max (w ω j) 0) (x ω) := ⟨_, rfl⟩
  have hwtm : Measurable[gridPast r.k₀] wt := by
    rw [hwt]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast r.k₀
    refine measurable_pi_iff.2 fun y => ?_
    simp only [siteWeight, Finset.sum_filter]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_
      (((measurable_pi_apply j).comp hw).max measurable_const) measurable_const
    exact ((measurable_pi_apply j).comp hx) (measurableSet_singleton y)
  have hwt0 : ∀ ω y, 0 ≤ wt ω y := fun ω y => by
    rw [hwt]
    exact Finset.sum_nonneg fun j _ => le_max_right _ _
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have h := H l n Ωs P r Ng D _ (fun ω => (w ω, x ω)) F wt ā 1 lam L hR hStep hFm (hw.prodMk hx)
    hwtm hwt0 zero_le_one hl1 hL
  rw [one_mul] at h
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨⟨hwb, hinj⟩, hgood, hinc⟩ := hω
  have hmax : (fun j => max (w ω j) 0) = w ω := funext fun j => max_eq_left (hwb j).1
  have hwω : wt ω = siteWeight (w ω) (x ω) := by simp only [hwt, hmax]
  have key : ∀ j, F (w ω, x ω) (smoothTraceLeg_mat r wt j ω) =
      smoothTrace (cenA (w ω) ((r.dat ω j).G.submatrix (x ω) (x ω)) g) := fun j => by
    simp only [hF, ite_eq_left hinj, smoothTraceLeg_mat, hwω, cenA]
    rw [(siteWeight_labels hinj (fun _ => 0) (r.dat ω j).G).2]
  refine ⟨fun i hi => ⟨(hgood i hi).1, ?_, fun y => ?_⟩, ?_⟩
  · rw [hwω, (siteWeight_labels hinj (r.dat ω i).y (r.dat ω i).G).1]
    exact (hgood i hi).2
  · rw [hwω]
    by_cases hy : ∃ j, x ω j = y
    · obtain ⟨j, rfl⟩ := hy
      rw [siteWeight_at hinj]
      exact (hwb j).2
    · rw [siteWeight, Finset.filter_false_of_mem fun j _ => not_exists.1 hy j, Finset.sum_empty]
      positivity
  · rw [key, key]
    exact hinc

end AndersonEdge
