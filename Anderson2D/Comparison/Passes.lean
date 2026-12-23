module

public import Anderson2D.Comparison.PassGrowth
public import Anderson2D.Comparison.TwoCopies
public import Anderson2D.Comparison.Pass
public import Anderson2D.Comparison.Selection
public import Anderson2D.Comparison.AngularTorus
public import Anderson2D.Transmission.DiskIntegral

/-!
# The transmission during the two passes, §46.1.5

The conditional expectation of a weight of the start as a weight on samples, and the bounds
(46.12), (46.13) through the two passes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section Cond

variable {N : ℕ}

/-- The selection through its conditional expectation (§46.1.5): for a finite law
`π` of `(w, ω)` and a weight `ĝ ∈ [0, 1]` of `ω` there is a weight `g ∈ [0, 1]` of `w` with
`E ĝ(ω) G(w) = E g(w) G(w)` for every bounded measurable `G`. -/
theorem cond_weight {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (π : Measure (Sample N × Ω)) [IsFiniteMeasure π] {gh : Ω → ℝ} (hm : Measurable gh)
    (h0 : ∀ ω, 0 ≤ gh ω) (h1 : ∀ ω, gh ω ≤ 1) :
    ∃ g : Sample N → ℝ, Measurable g ∧ (∀ w, 0 ≤ g w) ∧ (∀ w, g w ≤ 1) ∧
      ∀ G : Sample N → ℝ, Measurable G → ∀ K : ℝ, (∀ w, |G w| ≤ K) →
        ∫ p, gh p.2 * G p.1 ∂π = ∫ w, g w * G w ∂π.fst := by
  refine ⟨fun w => ∫ ω, gh ω ∂π.condKernel w,
    (hm.stronglyMeasurable.integral_kernel (κ := π.condKernel)).measurable,
    fun w => integral_nonneg h0, fun w => ?_, fun G hG K hK => ?_⟩
  · calc ∫ ω, gh ω ∂π.condKernel w ≤ ∫ _ω, (1 : ℝ) ∂π.condKernel w :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const 1)
            (Filter.Eventually.of_forall h1)
      _ = 1 := by simp
  · have hint : Integrable (fun p : Sample N × Ω => gh p.2 * G p.1) (π.fst ⊗ₘ π.condKernel) := by
      refine Integrable.of_bound (C := K) ((hm.comp measurable_snd).mul
        (hG.comp measurable_fst)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 _)]
      calc gh p.2 * |G p.1| ≤ 1 * |G p.1| :=
            mul_le_mul_of_nonneg_right (h1 _) (abs_nonneg _)
        _ ≤ K := by rw [one_mul]; exact hK _
    conv_lhs => rw [← π.disintegrate π.condKernel]
    rw [Measure.integral_compProd hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    rw [integral_mul_const]

end Cond

/-! ### The chain of the two passes -/

section Chain

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded measurable function is integrable under a finite measure. -/
private theorem passes_int {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK x)

/-- A weighted bound for every weight `g ∈ [0, 1]` of the current sample gives the same bound
with a weight `ĝ ∈ [0, 1]` of the start, through its conditional expectation (§46.1.5
[step:SD3]). -/
private theorem passes_transfer [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure (Sample N × Ω)) [IsFiniteMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1) {Φ Ψ : Sample N → ℝ} (hΦ : Measurable Φ)
    (hΨ : Measurable Ψ) {K : ℝ} (hΦb : ∀ w, |Φ w| ≤ K) (hΨb : ∀ w, |Ψ w| ≤ K) {c : ℝ}
    (h : ∀ g : Sample N → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
      ∫ w, g w * Φ w ∂P.fst ≤ ∫ w, g w * Ψ w ∂P.fst + c) :
    ∫ p, W p.2 * Φ p.1 ∂P ≤ ∫ p, W p.2 * Ψ p.1 ∂P + c := by
  obtain ⟨g, hgm, hg0, hg1, hg⟩ := cond_weight P hW hW0 hW1
  rw [hg Φ hΦ K hΦb, hg Ψ hΨ K hΨb]
  exact h g hgm hg0 hg1

/-- One step of the chain of the two passes on the joint law of the current sample and the
start (§46.1.5 [step:SD3]): the current sample moves by the kernel `K`, the start is kept. -/
def passes_step (P : Measure (Sample N × Ω)) (K : Kernel (Sample N) (Sample N)) :
    Measure (Sample N × Ω) :=
  (P ⊗ₘ K.comap Prod.fst measurable_fst).map fun q => (q.2, q.1.2)

/-- One step of the chain keeps a probability law a probability law. -/
private theorem passes_step_prob (P : Measure (Sample N × Ω)) [IsProbabilityMeasure P]
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K] :
    IsProbabilityMeasure (passes_step P K) := by
  unfold passes_step
  infer_instance

/-- The expectation after one step of the chain, for a bounded measurable function. -/
private theorem passes_step_integral (P : Measure (Sample N × Ω)) [IsFiniteMeasure P]
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K] {f : Sample N × Ω → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂passes_step P K = ∫ p, ∫ v, f (v, p.2) ∂K p.1 ∂P := by
  unfold passes_step
  have hm : Measurable fun q : (Sample N × Ω) × Sample N => (q.2, q.1.2) := by fun_prop
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd (f := fun q : (Sample N × Ω) × Sample N => f (q.2, q.1.2))
      (passes_int _ (hf.comp hm) fun q => hC _)]
  rfl

/-- One step of the chain keeps the law of the start. -/
private theorem passes_step_snd (P : Measure (Sample N × Ω)) [IsFiniteMeasure P]
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K] :
    (passes_step P K).map Prod.snd = P.map Prod.snd := by
  unfold passes_step
  have hm : Measurable fun q : (Sample N × Ω) × Sample N => (q.2, q.1.2) := by fun_prop
  rw [Measure.map_map measurable_snd hm]
  have : (Prod.snd ∘ fun q : (Sample N × Ω) × Sample N => (q.2, q.1.2)) =
      Prod.snd ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst,
    Measure.fst_compProd]

/-- After one step of the chain the current sample has the law `P.fst` bound with `K`. -/
private theorem passes_step_fst (P : Measure (Sample N × Ω)) [IsFiniteMeasure P]
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K] :
    (passes_step P K).map Prod.fst = (P.map Prod.fst).bind K := by
  unfold passes_step
  have hm : Measurable fun q : (Sample N × Ω) × Sample N => (q.2, q.1.2) := by fun_prop
  rw [Measure.map_map measurable_fst hm]
  have : (Prod.fst ∘ fun q : (Sample N × Ω) × Sample N => (q.2, q.1.2)) = Prod.snd := rfl
  rw [this, ← Measure.snd, Measure.snd_compProd]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) measurable_fst]
  rfl

/-- The expectation of a function of the current sample after one step of the chain. -/
private theorem passes_step_fst_integral (P : Measure (Sample N × Ω)) [IsFiniteMeasure P]
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K] {f : Sample N → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ w, f w ∂(passes_step P K).map Prod.fst = ∫ w, ∫ v, f v ∂K w ∂P.map Prod.fst := by
  rw [integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    passes_step_integral P K (f := fun x => f x.1) (hf.comp measurable_fst) fun x => hC _,
    integral_map measurable_fst.aemeasurable]
  exact (hf.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable

/-- The expectation of a function of the current sample times a weight of the start after one
step of the chain. -/
private theorem passes_step_weighted (P : Measure (Sample N × Ω)) [IsFiniteMeasure P]
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K] {W : Ω → ℝ} (hW : Measurable W)
    (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1) {f : Sample N → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ p, W p.2 * f p.1 ∂passes_step P K = ∫ p, W p.2 * ∫ v, f v ∂K p.1 ∂P := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  rw [passes_step_integral P K (f := fun x => W x.2 * f x.1)
    ((hW.comp measurable_snd).mul (hf.comp measurable_fst))
    (C := C) fun x => by
      rw [abs_mul, abs_of_nonneg (hW0 _)]
      nlinarith [hW0 x.2, hW1 x.2, hC x.1, abs_nonneg (f x.1)]]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact integral_const_mul (W p.2) _

end Chain

/-! ### The pass and the closure as kernels on samples -/

section Kernels

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem passes_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
    0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem passes_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) [ph:shift] with cutoff `A > 0` is a probability measure. -/
private theorem passes_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact passes_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (passes_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- A product of measurable families of finite measures is measurable. -/
private theorem passes_measurable_pi {β : Type*} [MeasurableSpace β] {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (κ : ∀ i, β → Measure (α i))
    [∀ i b, IsFiniteMeasure (κ i b)] (hκ : ∀ i, Measurable (κ i)) :
    Measurable fun b => Measure.pi fun i => κ i b := by
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (Set.mem_univ _))).comp (hκ i)
  · have : (Set.univ : Set (∀ i, α i)) = Set.pi Set.univ fun _ => Set.univ := by simp
    simp_rw [this, Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hκ i)

/-- A measurable family of probability measures, pushed forward by a jointly measurable map,
is measurable. -/
private theorem passes_measurable_map_kernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (η : α → Measure β) (hη : Measurable η)
    [hp : ∀ a, IsProbabilityMeasure (η a)] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => (η a).map fun b => g (a, b) := by
  let κ : Kernel α β := ⟨η, hη⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, ((η a).map fun b => g (a, b)) S = κ a (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hg hS)

/-- A family `a ↦ ρ.map (g (a, ·))` of image measures is measurable. -/
private theorem passes_measurable_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ρ : Measure β) [SFinite ρ] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => ρ.map fun b => g (a, b) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, (ρ.map fun b => g (a, b)) S = ρ (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact measurable_measure_prodMk_left (hg hS)

/-- A finite combination of measurable families of measures is measurable. -/
private theorem passes_measurable_sum_smul {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (s : Finset ι) (c : ι → ℝ≥0∞) {K : ι → α → Measure β}
    (hK : ∀ j, Measurable (K j)) :
    Measurable fun a => ∑ j ∈ s, c j • K j a := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ =>
    ((Measure.measurable_coe hS).comp (hK j)).const_mul _

/-- The pass kernel of one marked cell is measurable in the status. -/
private theorem passes_passKernel_meas {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hA : 0 < Astar) (σ τ : ℝ) (n : ℕ) (s : ℝ) :
    Measurable (passKernel χ Astar σ τ n s) := by
  have : IsProbabilityMeasure (copyLaw χ Astar σ τ n 0) := passes_shiftLaw_prob hχ hA _
  let F : ℝ × ℕ → Measure (ℝ × ℝ) := fun q => ∑ j ∈ Finset.range (q.2 + 1),
      ENNReal.ofReal ((q.2.choose j : ℝ) * Real.exp (-s) ^ j * (1 - Real.exp (-s)) ^ (q.2 - j)) •
      (Measure.pi fun _ : Fin (q.2 - j) => copyLaw χ Astar σ τ n 0).map
        (fun y => (τ + (1 - τ) / n * j, q.1 + ∑ k, y k))
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact passes_measurable_sum_smul (Finset.range (k + 1)) (fun j => ENNReal.ofReal
      ((k.choose j : ℝ) * Real.exp (-s) ^ j * (1 - Real.exp (-s)) ^ (k - j))) fun j =>
      passes_measurable_map (Measure.pi fun _ : Fin (k - j) => copyLaw χ Astar σ τ n 0)
        (g := fun q : ℝ × (Fin (k - j) → ℝ) => (τ + (1 - τ) / n * j, q.1 + ∑ i, q.2 i))
        (by fun_prop)
  have hO : Measurable fun t : ℝ => passOpen τ n t := by
    unfold passOpen
    exact Measurable.nat_floor (by fun_prop)
  have : passKernel χ Astar σ τ n s = F ∘ fun p => (p.2, passOpen τ n p.1) := rfl
  rw [this]
  exact hF.comp (measurable_snd.prodMk (hO.comp measurable_fst))

/-- A pass of length `s ≥ 0` of one marked cell is a probability kernel. -/
private theorem passes_passKernel_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hA : 0 < Astar) (σ τ : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℝ) :
    IsProbabilityMeasure (passKernel χ Astar σ τ n s p) := by
  have : IsProbabilityMeasure (copyLaw χ Astar σ τ n 0) := passes_shiftLaw_prob hχ hA _
  have hx0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hx1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor
  unfold passKernel
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hx0 _)) (pow_nonneg (by linarith) _), ENNReal.ofReal_eq_one]
  have h := add_pow (Real.exp (-s)) (1 - Real.exp (-s)) (passOpen τ n p.1)
  rw [show Real.exp (-s) + (1 - Real.exp (-s)) = 1 by ring, one_pow] at h
  exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm

/-- The closure kernel of one marked cell is measurable in the status. -/
private theorem passes_closeKernel_meas (piece : ℝ → Measure ℝ) [∀ b, SigmaFinite (piece b)]
    (σ τ : ℝ) (n : ℕ) : Measurable (closeKernel piece σ τ n) := by
  let F : ℝ × ℕ → Measure (ℝ × ℝ) := fun q =>
    ((Measure.pi fun _ : Fin q.2 => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))).map fun y => ((0 : ℝ), q.1 + (∑ k, y.1 k) + y.2)
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact passes_measurable_map ((Measure.pi fun _ : Fin k => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))) (g := fun q : ℝ × ((Fin k → ℝ) × ℝ) =>
      ((0 : ℝ), q.1 + (∑ i, q.2.1 i) + q.2.2)) (by fun_prop)
  have hO : Measurable fun t : ℝ => passOpen τ n t := by
    unfold passOpen
    exact Measurable.nat_floor (by fun_prop)
  have : closeKernel piece σ τ n = F ∘ fun p => (p.2, passOpen τ n p.1) := by
    funext p
    rfl
  rw [this]
  exact hF.comp (measurable_snd.prodMk (hO.comp measurable_fst))

/-- The closure kernel with probability piece laws is a probability kernel. -/
private theorem passes_closeKernel_prob (piece : ℝ → Measure ℝ)
    [∀ b, IsProbabilityMeasure (piece b)] (σ τ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    IsProbabilityMeasure (closeKernel piece σ τ n p) := by
  unfold closeKernel
  infer_instance

variable {N : ℕ} [NeZero N]

/-- A pass or a terminal closure of the cells of `B` on samples, with the status kernel `k` of
one marked cell (§46.1.5 [step:SD3]): at each `c ∈ B` of strength `w.2 c > 0` the status
`(w.2 c / σ, 0)` moves by `k`, the added shift goes to the root potential and the strength
becomes `σ t'`; every other site is unchanged. -/
def passes_sk (k : ℝ × ℝ → Measure (ℝ × ℝ)) (σ : ℝ) (B : Finset (Site N)) (w : Sample N) :
    Measure (Sample N) :=
  (Measure.pi fun c : Site N =>
    if c ∈ B ∧ 0 < w.2 c then k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, 0)).map
    fun u => (fun c => w.1 c + (u c).2, fun c => σ * (u c).1)

/-- The sample kernel of a measurable probability kernel is measurable. -/
private theorem passes_sk_meas {k : ℝ × ℝ → Measure (ℝ × ℝ)} (hk : Measurable k)
    (hkp : ∀ p, IsProbabilityMeasure (k p)) (σ : ℝ) (B : Finset (Site N)) :
    Measurable (passes_sk k σ B) := by
  classical
  have hk1 : ∀ c (w : Sample N), IsProbabilityMeasure (if c ∈ B ∧ 0 < w.2 c then
      k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, (0 : ℝ))) := fun c w => by
    split_ifs
    · exact hkp _
    · infer_instance
  have hkm : ∀ c, Measurable fun w : Sample N => if c ∈ B ∧ 0 < w.2 c then
      k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, (0 : ℝ)) := fun c => by
    have hw : Measurable fun w : Sample N => (w.2 c / σ, (0 : ℝ)) := by fun_prop
    refine Measurable.ite ?_ (hk.comp hw) (Measure.measurable_dirac.comp hw)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
      ((measurable_pi_apply c).comp measurable_snd))
  have : ∀ c (w : Sample N), IsFiniteMeasure (if c ∈ B ∧ 0 < w.2 c then
      k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, (0 : ℝ))) := fun c w => by
    have := hk1 c w
    infer_instance
  have hη := passes_measurable_pi _ hkm
  unfold passes_sk
  exact passes_measurable_map_kernel _ hη
    (g := fun q : Sample N × (Site N → ℝ × ℝ) =>
      (fun c => q.1.1 c + (q.2 c).2, fun c => σ * (q.2 c).1)) (by fun_prop)

/-- The sample kernel of a probability kernel is a probability kernel. -/
private theorem passes_sk_prob {k : ℝ × ℝ → Measure (ℝ × ℝ)}
    (hkp : ∀ p, IsProbabilityMeasure (k p)) (σ : ℝ) (B : Finset (Site N)) (w : Sample N) :
    IsProbabilityMeasure (passes_sk k σ B w) := by
  classical
  have : ∀ c, IsProbabilityMeasure (if c ∈ B ∧ 0 < w.2 c then
      k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, (0 : ℝ))) := fun c => by
    split_ifs
    · exact hkp _
    · infer_instance
  unfold passes_sk
  infer_instance

/-- The sample kernel through the cells of `B` only: the other coordinates of the product are
fixed at `(0, 0)` and the other sites keep their values. -/
private theorem passes_sk_repr {k : ℝ × ℝ → Measure (ℝ × ℝ)}
    (hkp : ∀ p, IsProbabilityMeasure (k p)) {σ : ℝ} (hσ : σ ≠ 0) (B : Finset (Site N))
    (w : Sample N) :
    passes_sk k σ B w = (Measure.pi fun c : Site N => if c ∈ B then
        (if 0 < w.2 c then k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, 0))
        else Measure.dirac ((0 : ℝ), (0 : ℝ))).map
      fun u => (fun c => if c ∈ B then w.1 c + (u c).2 else w.1 c,
        fun c => if c ∈ B then σ * (u c).1 else w.2 c) := by
  classical
  set P : Site N → Measure (ℝ × ℝ) := fun c =>
    if c ∈ B ∧ 0 < w.2 c then k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, 0) with hPdef
  have hP : ∀ c, IsProbabilityMeasure (P c) := fun c => by
    simp only [hPdef]
    split_ifs
    · exact hkp _
    · infer_instance
  set D : ∀ c : Site N, ℝ × ℝ → ℝ × ℝ := fun c x => if c ∈ B then x else (0, 0) with hDdef
  have hDm : ∀ c, Measurable (D c) := fun c => by
    simp only [hDdef]
    split_ifs
    · exact measurable_id
    · exact measurable_const
  have hD : (Measure.pi P).map (fun u c => D c (u c)) = Measure.pi fun c : Site N =>
      if c ∈ B then (if 0 < w.2 c then k (w.2 c / σ, 0) else Measure.dirac (w.2 c / σ, 0))
      else Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
    have : ∀ c, SigmaFinite ((P c).map (D c)) := fun c => by infer_instance
    rw [Measure.pi_map_pi fun c => (hDm c).aemeasurable]
    congr 1
    funext c
    by_cases hc : c ∈ B
    · have e : D c = id := by funext x; simp [hDdef, hc]
      rw [e, Measure.map_id]
      by_cases hw : 0 < w.2 c <;> simp [hPdef, hc, hw]
    · have e : D c = fun _ => ((0 : ℝ), (0 : ℝ)) := by funext x; simp [hDdef, hc]
      rw [e, Measure.map_const, measure_univ, one_smul]
      simp [hc]
  set ft : (Site N → ℝ × ℝ) → Sample N := fun u =>
    (fun c => if c ∈ B then w.1 c + (u c).2 else w.1 c,
      fun c => if c ∈ B then σ * (u c).1 else w.2 c) with hft
  have hftm : Measurable ft := by
    simp only [hft]
    refine Measurable.prodMk (Measurable.of_eval fun c => ?_)
      (Measurable.of_eval fun c => ?_)
    · by_cases hc : c ∈ B
      · simp only [hc, ↓reduceIte]; fun_prop
      · simp only [hc, ↓reduceIte]; exact measurable_const
    · by_cases hc : c ∈ B
      · simp only [hc, ↓reduceIte]; fun_prop
      · simp only [hc, ↓reduceIte]; exact measurable_const
  have hfD : ft ∘ (fun u c => D c (u c)) = ft := by
    funext u
    simp only [Function.comp_apply, hft, hDdef]
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;> by_cases hc : c ∈ B <;>
      simp [hc]
  have hcoord : ∀ c, ∀ᵐ x ∂P c, c ∉ B → x = (w.2 c / σ, 0) := fun c => by
    by_cases hc : c ∈ B
    · exact ae_of_all _ fun _ h => absurd hc h
    · have e : P c = Measure.dirac (w.2 c / σ, 0) := by simp [hPdef, hc]
      rw [e, ae_dirac_eq]
      exact Filter.eventually_pure.2 fun _ => rfl
  have hae : (fun u : Site N → ℝ × ℝ => ((fun c => w.1 c + (u c).2, fun c => σ * (u c).1) :
      Sample N)) =ᵐ[Measure.pi P] ft := by
    filter_upwards [Measure.ae_pi_le_pi (Filter.eventually_pi hcoord)] with u hu
    simp only [hft]
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
    · by_cases hc : c ∈ B
      · simp [hc]
      · simp [hc, hu c hc]
    · by_cases hc : c ∈ B
      · simp [hc]
      · simp only [hc, ↓reduceIte, hu c hc]
        field_simp
  have hDpm : Measurable fun (u : Site N → ℝ × ℝ) c => D c (u c) :=
    Measurable.of_eval fun c => (hDm c).comp (measurable_pi_apply c)
  unfold passes_sk
  rw [Measure.map_congr hae]
  conv_lhs => rw [← hfD]
  rw [← Measure.map_map hftm hDpm, hD]

end Kernels


/-! ### Distances and tiles on the torus -/

section TorusGeom

variable {L : ℕ} [NeZero L]

/-- The value of `-a`: `0` at `a = 0`, `L - a.val` otherwise. -/
private theorem passes_neg_val (a : ZMod L) :
    (a.val = 0 ∧ (-a).val = 0) ∨ (0 < a.val ∧ (-a).val = L - a.val) := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · left; simp [h]
  · right
    simp only [h, ite_false]
    exact ⟨Nat.pos_of_ne_zero (fun h' => h ((ZMod.val_eq_zero a).1 h')), trivial⟩

/-- The value of a sum: `a.val + b.val`, reduced once modulo `L`. -/
private theorem passes_add_val (a b : ZMod L) :
    (a.val + b.val < L ∧ (a + b).val = a.val + b.val) ∨
      (L ≤ a.val + b.val ∧ (a + b).val = a.val + b.val - L) := by
  rcases lt_or_ge (a.val + b.val) L with h | h
  · exact Or.inl ⟨h, ZMod.val_add_of_lt h⟩
  · exact Or.inr ⟨h, ZMod.val_add_of_le h⟩

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private theorem passes_cyc_comm (x y : ZMod L) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

/-- The triangle inequality of the cyclic distance. -/
private theorem passes_cyc_triangle (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  have hzx : z - x = -((x - y) + (y - z)) := by ring
  have hyx : y - x = -(x - y) := by ring
  have hzy : z - y = -(y - z) := by ring
  simp only [cyclicDist, hxz, hzx, hyx, hzy]
  have h1 := passes_neg_val (x - y)
  have h2 := passes_neg_val (y - z)
  have h3 := passes_neg_val ((x - y) + (y - z))
  have h4 := passes_add_val (x - y) (y - z)
  have l1 := ZMod.val_lt (x - y)
  have l2 := ZMod.val_lt (y - z)
  omega

omit [NeZero L] in
/-- Translation invariance of the cyclic distance. -/
private theorem passes_cyc_add (o a b : ZMod L) :
    cyclicDist (o + a) (o + b) = cyclicDist a b := by
  simp only [cyclicDist, add_sub_add_left_eq_sub]

omit [NeZero L] in
/-- The cyclic distance of `d` from `0` is at most `|d|`. -/
private theorem passes_cyc_int_le (d : ℤ) :
    min ((d : ZMod L).val) ((-(d : ZMod L)).val) ≤ d.natAbs := by
  rcases d with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · rw [Int.cast_negSucc, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by simp [Int.natAbs_negSucc])

omit [NeZero L] in
/-- The cyclic distance of two integers is at most their distance. -/
private theorem passes_cyc_intCast_le (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := passes_cyc_int_le (L := L) (a - b)
  have e1 : ((a - b : ℤ) : ZMod L) = (a : ZMod L) - b := by push_cast; ring
  have e2 : -((a : ZMod L) - b) = (b : ZMod L) - a := by ring
  rw [e1, e2] at h
  exact h

omit [NeZero L] in
/-- A displacement by `d` moves a residue by at most `|d|`. -/
private theorem passes_cyc_shift (u : ZMod L) (d : ℤ) :
    cyclicDist u (u + (d : ZMod L)) ≤ d.natAbs := by
  have h := passes_cyc_add u ((0 : ℤ) : ZMod L) (d : ZMod L)
  rw [Int.cast_zero, add_zero] at h
  rw [h]
  have := passes_cyc_intCast_le (L := L) 0 d
  simpa using this

omit [NeZero L] in
/-- Residues at cyclic distance `0` are equal. -/
private theorem passes_cyc_eq_zero {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

omit [NeZero L] in
/-- The max distance is symmetric. -/
private theorem passes_dist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, passes_cyc_comm x.1, passes_cyc_comm x.2]

/-- The triangle inequality of the max distance. -/
private theorem passes_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  exact max_le ((passes_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((passes_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Distinct candidates `c₀ + (P ℤ)²` lie at distance at least `P` when `P ∣ L`. -/
private theorem passes_cand_sep {P : ℕ} (hPL : P ∣ L) {c₀ o o' : Site L}
    (ho : o ∈ candSet L P c₀) (ho' : o' ∈ candSet L P c₀) (hne : o ≠ o') :
    P ≤ torusDist o o' := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ho'
  have hcast : ∀ x : ZMod L, ZMod.castHom hPL (ZMod P) x = (x.val : ZMod P) := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hdv : ∀ a b c : ZMod L, P ∣ (a - c).val → P ∣ (b - c).val → P ∣ (a - b).val := by
    intro a b c ha hb
    rw [← ZMod.natCast_eq_zero_iff, ← hcast,
      show a - b = (a - c) - (b - c) by ring, map_sub, hcast, hcast,
      (ZMod.natCast_eq_zero_iff _ _).2 ha, (ZMod.natCast_eq_zero_iff _ _).2 hb, sub_zero]
  have key : ∀ u u' c : ZMod L, P ∣ (u - c).val → P ∣ (u' - c).val → cyclicDist u u' < P →
      u = u' := by
    intro u u' c hu hu' hlt
    have h1 := hdv u u' c hu hu'
    have h2 := hdv u' u c hu' hu
    have hmin : P ∣ cyclicDist u u' := by
      unfold cyclicDist
      rcases min_choice (u - u').val (u' - u).val with h | h <;> rw [h]
      · exact h1
      · exact h2
    exact passes_cyc_eq_zero (Nat.eq_zero_of_dvd_of_lt hmin hlt)
  by_contra hlt
  rw [not_le] at hlt
  simp only [torusDist, max_lt_iff] at hlt
  exact hne (Prod.ext (key _ _ _ ho.1 ho'.1 hlt.1) (key _ _ _ ho.2 ho'.2 hlt.2))

/-- The tile centre `o(y)` of §46.1.2 is a candidate. -/
private theorem passes_tc_mem (Lc P : ℕ) (c₀ y : Site L) :
    tileCentre Lc P c₀ y ∈ candSet L P c₀ := by
  have key : ∀ u c : ZMod L, P ∣ (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % P : ℕ) : ZMod L) - c).val := by
    intro u c
    set w := u - c + ((50 * Lc : ℕ) : ZMod L) with hw
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((w.val % P : ℕ) : ZMod L) - c =
        ((w.val - w.val % P : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (Nat.mod_le _ _), ZMod.natCast_zmod_val, hw]
      ring
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))]
    exact Nat.dvd_sub_mod _
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, tileCentre]
  exact ⟨key _ _, key _ _⟩

omit [NeZero L] in
/-- Every site lies within `50 L_c` of its tile centre, `P_* = 100 L_c`. -/
private theorem passes_tc_dist {Lc : ℕ} (hLc : 1 ≤ Lc) (c₀ y : Site L) :
    torusDist y (tileCentre Lc (100 * Lc) c₀ y) ≤ 50 * Lc := by
  have key : ∀ u c : ZMod L, cyclicDist u (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) : ℕ) : ZMod L)) ≤ 50 * Lc := by
    intro u c
    set r := (u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) with hr
    have hr1 : r < 100 * Lc := Nat.mod_lt _ (by omega)
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((r : ℕ) : ZMod L) =
        u + (((50 * Lc : ℕ) : ℤ) - (r : ℤ) : ℤ) := by
      push_cast; ring
    rw [e]
    refine (passes_cyc_shift _ _).trans ?_
    omega
  simp only [torusDist, tileCentre]
  exact max_le (key _ _) (key _ _)

omit [NeZero L] in
/-- `d(x, x) = 0`. -/
private theorem passes_dist_self (x : Site L) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- A site within `10 L_c + 1` of a candidate `o` has the tile centre `o`, `P_* = 100 L_c`
(§46.1.2). -/
private theorem passes_tc_near {Lc : ℕ} (hLc : 1 ≤ Lc) (hPL : 100 * Lc ∣ L) {c₀ o v : Site L}
    (ho : o ∈ candSet L (100 * Lc) c₀) (hv : torusDist v o ≤ 10 * Lc + 1) :
    tileCentre Lc (100 * Lc) c₀ v = o := by
  by_contra hne
  have h1 := passes_cand_sep hPL (passes_tc_mem Lc (100 * Lc) c₀ v) ho hne
  have h2 := passes_tc_dist hLc c₀ v
  have h4 := passes_dist_triangle (tileCentre Lc (100 * Lc) c₀ v) v o
  rw [passes_dist_comm (tileCentre Lc (100 * Lc) c₀ v) v] at h4
  omega

end TorusGeom

/-! ### Tile mixtures and the kernels -/

section Mix

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The tile mixture is measurable in the pair of samples. -/
private theorem passes_tileMix_meas (keep : Site N → Prop) :
    Measurable fun p : Sample N × Sample N => tileMix keep p.1 p.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun y => ?_) (Measurable.of_eval fun y => ?_)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)

omit [NeZero N] in
/-- The tile mixture with a fixed first sample is measurable. -/
private theorem passes_tileMix_meas_left (keep : Site N → Prop) (a : Sample N) :
    Measurable (tileMix keep a) :=
  (passes_tileMix_meas keep).comp (measurable_const.prodMk measurable_id)

omit [NeZero N] in
/-- Mixing twice with the same tiles keeps the outer choice. -/
private theorem passes_tileMix_mix (keep : Site N → Prop) (a b v : Sample N) :
    tileMix keep a (tileMix keep b v) = tileMix keep a v := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> by_cases hy : keep y <;>
    simp [tileMix, hy]

omit [NeZero N] in
/-- The map of the cells of `B` through the product, for a fixed start `w`. -/
private theorem passes_ft_meas (σ : ℝ) (B : Finset (Site N)) (w : Sample N) :
    Measurable fun u : Site N → ℝ × ℝ =>
      ((fun c => if c ∈ B then w.1 c + (u c).2 else w.1 c,
        fun c => if c ∈ B then σ * (u c).1 else w.2 c) : Sample N) := by
  refine Measurable.prodMk (Measurable.of_eval fun c => ?_) (Measurable.of_eval fun c => ?_)
  · by_cases hc : c ∈ B
    · simp only [hc, ↓reduceIte]; fun_prop
    · simp only [hc, ↓reduceIte]; exact measurable_const
  · by_cases hc : c ∈ B
    · simp only [hc, ↓reduceIte]; fun_prop
    · simp only [hc, ↓reduceIte]; exact measurable_const

/-- A sample kernel on cells outside the kept tiles commutes with the mixture of the kept tiles
(§46.1.3, §46.1.5): `K(mix(a, y)) = K(y)` mixed with `a`. -/
private theorem passes_sk_mix {k : ℝ × ℝ → Measure (ℝ × ℝ)}
    (hkp : ∀ p, IsProbabilityMeasure (k p)) {σ : ℝ} (hσ : σ ≠ 0) (keep : Site N → Prop)
    (B : Finset (Site N)) (hB : ∀ c ∈ B, ¬ keep c) (a y : Sample N) :
    passes_sk k σ B (tileMix keep a y) = (passes_sk k σ B y).map (tileMix keep a) := by
  classical
  rw [passes_sk_repr hkp hσ, passes_sk_repr hkp hσ,
    Measure.map_map (passes_tileMix_meas_left keep a) (passes_ft_meas σ B y)]
  have e1 : (Measure.pi fun c : Site N => if c ∈ B then
        (if 0 < (tileMix keep a y).2 c then k ((tileMix keep a y).2 c / σ, 0)
          else Measure.dirac ((tileMix keep a y).2 c / σ, 0))
        else Measure.dirac ((0 : ℝ), (0 : ℝ))) = Measure.pi fun c : Site N => if c ∈ B then
        (if 0 < y.2 c then k (y.2 c / σ, 0) else Measure.dirac (y.2 c / σ, 0))
        else Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
    congr 1
    funext c
    by_cases hc : c ∈ B
    · have : (tileMix keep a y).2 c = y.2 c := by simp [tileMix, hB c hc]
      simp only [hc, ↓reduceIte, this]
    · simp only [hc, ↓reduceIte]
  rw [e1]
  congr 1
  funext u
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;> by_cases hc : c ∈ B
  · simp [tileMix, hc, hB c hc]
  · by_cases hk : keep c <;> simp [tileMix, hc, hk]
  · simp [tileMix, hc, hB c hc]
  · by_cases hk : keep c <;> simp [tileMix, hc, hk]

/-- A weight that does not see the cells of `B` comes out of the sample kernel of `B`. -/
private theorem passes_sk_off {k : ℝ × ℝ → Measure (ℝ × ℝ)}
    (hkp : ∀ p, IsProbabilityMeasure (k p)) {σ : ℝ} (hσ : σ ≠ 0) (B : Finset (Site N))
    (w : Sample N) {g F : Sample N → ℝ} (hgm : Measurable g) (hFm : Measurable F)
    (hg : ∀ v : Sample N, (∀ c, c ∉ B → v.1 c = w.1 c ∧ v.2 c = w.2 c) → g v = g w) :
    ∫ v, g v * F v ∂passes_sk k σ B w = g w * ∫ v, F v ∂passes_sk k σ B w := by
  classical
  rw [passes_sk_repr hkp hσ, integral_map (f := fun v => g v * F v)
    (passes_ft_meas σ B w).aemeasurable (hgm.mul hFm).aestronglyMeasurable,
    integral_map (passes_ft_meas σ B w).aemeasurable hFm.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [hg _ fun c hc => by simp [hc]]

end Mix


/-! ### The selection at the start of the inner pass -/

section SelectWeight

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Mixing the kept tiles of an independent sample of `μ` into a sample of `μ` gives `μ`, also
with further independent coordinates, when it does for three independent samples
(§46.1.3 [step:KC4]). -/
private theorem passes_mix_prod (μ : Measure (Sample N)) [IsProbabilityMeasure μ]
    (keep : Site N → Prop)
    (hinner : (μ.prod (μ.prod μ)).map (fun ω => tileMix keep ω.1 ω.2.1) = μ)
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν] :
    (μ.prod (μ.prod ν)).map (fun q => (tileMix keep q.1 q.2.1, q.2.2)) = μ.prod ν := by
  have h2 : (μ.prod μ).map (fun p : Sample N × Sample N => tileMix keep p.1 p.2) = μ := by
    have e : (fun ω : Sample N × Sample N × Sample N => tileMix keep ω.1 ω.2.1) =
        (fun p : Sample N × Sample N => tileMix keep p.1 p.2) ∘ Prod.map id Prod.fst := rfl
    rw [e, ← Measure.map_map (passes_tileMix_meas keep) (measurable_id.prodMap measurable_fst),
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul] at hinner
    exact hinner
  have hm : Measurable fun q : Sample N × Sample N × β => (tileMix keep q.1 q.2.1, q.2.2) :=
    ((passes_tileMix_meas keep).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
  rw [← (measurePreserving_prodAssoc μ μ ν).map_eq,
    Measure.map_map hm MeasurableEquiv.prodAssoc.measurable]
  have e : ((fun q : Sample N × Sample N × β => (tileMix keep q.1 q.2.1, q.2.2)) ∘
      MeasurableEquiv.prodAssoc) =
      Prod.map (fun p : Sample N × Sample N => tileMix keep p.1 p.2) id := by
    funext x
    rfl
  rw [e, ← Measure.map_prod_map _ _ (passes_tileMix_meas keep) measurable_id, h2,
    Measure.map_id]

/-- The tiles kept by `keep` of `a` mixed into the current sample and into the original sample
of the start (§46.1.3 [step:KC4], §46.1.5 [step:SD3]). -/
def passes_remix (keep : Site N → Prop)
    (q : Sample N × (Sample N × (Sample N × Sample N × Sample N))) :
    Sample N × (Sample N × Sample N × Sample N) :=
  (tileMix keep q.1 q.2.1, (tileMix keep q.1 q.2.2.1, q.2.2.2))

omit [NeZero N] in
/-- The remixing is measurable. -/
private theorem passes_remix_meas (keep : Site N → Prop) : Measurable (passes_remix keep) := by
  unfold passes_remix
  exact ((passes_tileMix_meas keep).comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).prodMk (((passes_tileMix_meas keep).comp
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- At the start the joint law of the sample and the start is invariant under remixing the
kept tiles of an independent sample of `μ`. -/
private theorem passes_ss_base (μ : Measure (Sample N)) [IsProbabilityMeasure μ]
    (keep : Site N → Prop)
    (hinner : (μ.prod (μ.prod μ)).map (fun ω => tileMix keep ω.1 ω.2.1) = μ)
    (f : Sample N × (Sample N × Sample N × Sample N) → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂((μ.prod (μ.prod μ)).map fun ω => (ω.1, ω)) =
      ∫ q, f (passes_remix keep q) ∂(μ.prod ((μ.prod (μ.prod μ)).map fun ω => (ω.1, ω))) := by
  have hd : Measurable fun ω : Sample N × Sample N × Sample N => (ω.1, ω) :=
    measurable_fst.prodMk measurable_id
  have hm : Measurable fun q : Sample N × Sample N × (Sample N × Sample N) =>
      (tileMix keep q.1 q.2.1, q.2.2) :=
    ((passes_tileMix_meas keep).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
  have e1 : μ.prod ((μ.prod (μ.prod μ)).map fun ω => (ω.1, ω)) =
      (μ.prod (μ.prod (μ.prod μ))).map (Prod.map id fun ω => (ω.1, ω)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hd, Measure.map_id]
  have e2 : passes_remix keep ∘ Prod.map id (fun ω : Sample N × Sample N × Sample N => (ω.1, ω)) =
      (fun ω => (ω.1, ω)) ∘ fun q : Sample N × Sample N × (Sample N × Sample N) =>
        (tileMix keep q.1 q.2.1, q.2.2) := by
    funext q
    rfl
  have hE : (μ.prod ((μ.prod (μ.prod μ)).map fun ω => (ω.1, ω))).map (passes_remix keep) =
      (μ.prod (μ.prod μ)).map fun ω => (ω.1, ω) := by
    rw [e1, Measure.map_map (passes_remix_meas keep) (measurable_id.prodMap hd), e2,
      ← Measure.map_map hd hm, passes_mix_prod μ keep hinner (μ.prod μ)]
  conv_lhs => rw [← hE]
  rw [integral_map (passes_remix_meas keep).aemeasurable hf.aestronglyMeasurable]

/-- The invariance under remixing passes through a kernel that commutes with the mixture of the
kept tiles. -/
private theorem passes_ss_step (μ : Measure (Sample N)) [IsProbabilityMeasure μ]
    (keep : Site N → Prop) (P : Measure (Sample N × (Sample N × Sample N × Sample N)))
    [IsProbabilityMeasure P]
    (hP : ∀ f : Sample N × (Sample N × Sample N × Sample N) → ℝ, Measurable f → ∀ C : ℝ,
      (∀ x, |f x| ≤ C) → ∫ x, f x ∂P = ∫ q, f (passes_remix keep q) ∂(μ.prod P))
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K]
    (hK : ∀ a y, K (tileMix keep a y) = (K y).map (tileMix keep a))
    (f : Sample N × (Sample N × Sample N × Sample N) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂passes_step P K = ∫ q, f (passes_remix keep q) ∂(μ.prod (passes_step P K)) := by
  have : IsProbabilityMeasure (passes_step P K) := passes_step_prob P K
  set f' : Sample N × (Sample N × Sample N × Sample N) → ℝ := fun p => ∫ v, f (v, p.2) ∂K p.1
    with hf'
  have hf'm : Measurable f' :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
      (f := fun x : (Sample N × (Sample N × Sample N × Sample N)) × Sample N => f (x.2, x.1.2))
      (hf.comp (by fun_prop)).stronglyMeasurable).measurable
  have hf'b : ∀ p, |f' p| ≤ C := fun p => by
    have := norm_integral_le_of_norm_le_const (μ := K p.1) (C := C)
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hC (v, p.2))
    simpa [Real.norm_eq_abs, measure_univ] using this
  have hR := passes_remix_meas keep
  rw [passes_step_integral P K hf hC, hP f' hf'm C hf'b,
    integral_prod (fun q => f' (passes_remix keep q)) (passes_int _ (hf'm.comp hR) fun q => hf'b _),
    integral_prod (fun q => f (passes_remix keep q)) (passes_int _ (hf.comp hR) fun q => hC _)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [passes_step_integral P K (f := fun x => f (passes_remix keep (a, x)))
    (hf.comp (hR.comp measurable_prodMk_left)) fun x => hC _]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [hf', passes_remix]
  rw [hK, integral_map (f := fun v => f (v, tileMix keep a p.2.1, p.2.2))
    (passes_tileMix_meas_left keep a).aemeasurable
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]

/-- The selection weight at the start of the inner pass (§46.1.4, §46.1.5 [step:SD3]): for a
joint law of the current sample and the start that is invariant under remixing, and a weight
`W ∈ [0, 1]` of the start that does not see the kept tiles of the original sample, there is a
weight `g ∈ [0, 1]` of the current sample that sees only its tiles off `keep`, with
`E W G(w) = E g(w) G(w)` for bounded measurable `G`. -/
private theorem passes_select_weight (μ : Measure (Sample N)) [IsProbabilityMeasure μ]
    (keep : Site N → Prop) (P : Measure (Sample N × (Sample N × Sample N × Sample N)))
    [IsProbabilityMeasure P]
    (hP : ∀ f : Sample N × (Sample N × Sample N × Sample N) → ℝ, Measurable f → ∀ C : ℝ,
      (∀ x, |f x| ≤ C) → ∫ x, f x ∂P = ∫ q, f (passes_remix keep q) ∂(μ.prod P))
    {W : Sample N × Sample N × Sample N → ℝ} (hWm : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω)
    (hW1 : ∀ ω, W ω ≤ 1) (hWi : ∀ a ω, W (tileMix keep a ω.1, ω.2) = W ω) :
    ∃ g : Sample N → ℝ, Measurable g ∧ (∀ w, 0 ≤ g w) ∧ (∀ w, g w ≤ 1) ∧
      (∀ w, g (tileMix keep 0 w) = g w) ∧
      ∀ G : Sample N → ℝ, Measurable G → ∀ K : ℝ, (∀ w, |G w| ≤ K) →
        ∫ p, W p.2 * G p.1 ∂P = ∫ w, g w * G w ∂P.map Prod.fst := by
  set ρ : Sample N → Sample N := tileMix keep 0 with hρ
  have hρm : Measurable ρ := passes_tileMix_meas_left keep 0
  have hρp : Measurable fun p : Sample N × (Sample N × Sample N × Sample N) => (ρ p.1, p.2) :=
    (hρm.comp measurable_fst).prodMk measurable_snd
  set lam := P.map fun p => (ρ p.1, p.2) with hlam
  obtain ⟨φ, hφm, hφ0, hφ1, hφ⟩ := cond_weight lam hWm hW0 hW1
  refine ⟨φ ∘ ρ, hφm.comp hρm, fun w => hφ0 _, fun w => hφ1 _,
    fun w => by simp only [Function.comp_apply, hρ, passes_tileMix_mix], fun G hG K hK => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hR := passes_remix_meas keep
  have hb1 : ∀ p : Sample N × (Sample N × Sample N × Sample N), |W p.2 * G p.1| ≤ K := fun p => by
    rw [abs_mul, abs_of_nonneg (hW0 _)]
    nlinarith [hW0 p.2, hW1 p.2, hK p.1, abs_nonneg (G p.1)]
  have hb2 : ∀ p : Sample N × (Sample N × Sample N × Sample N), |φ (ρ p.1) * G p.1| ≤ K :=
    fun p => by
      rw [abs_mul, abs_of_nonneg (hφ0 _)]
      nlinarith [hφ0 (ρ p.1), hφ1 (ρ p.1), hK p.1, abs_nonneg (G p.1)]
  have hm1 : Measurable fun p : Sample N × (Sample N × Sample N × Sample N) => W p.2 * G p.1 :=
    (hWm.comp measurable_snd).mul (hG.comp measurable_fst)
  have hm2 : Measurable fun p : Sample N × (Sample N × Sample N × Sample N) =>
      φ (ρ p.1) * G p.1 :=
    (hφm.comp (hρm.comp measurable_fst)).mul (hG.comp measurable_fst)
  rw [integral_map (f := fun w => (φ ∘ ρ) w * G w) measurable_fst.aemeasurable
    ((hφm.comp hρm).mul hG).aestronglyMeasurable]
  rw [hP _ hm1 K hb1, show (fun x : Sample N × (Sample N × Sample N × Sample N) =>
      (φ ∘ ρ) x.1 * G x.1) = fun x => φ (ρ x.1) * G x.1 from rfl, hP _ hm2 K hb2,
    integral_prod (fun q => W (passes_remix keep q).2 * G (passes_remix keep q).1)
      (passes_int _ (hm1.comp hR) fun q => hb1 _),
    integral_prod (fun q => φ (ρ (passes_remix keep q).1) * G (passes_remix keep q).1)
      (passes_int _ (hm2.comp hR) fun q => hb2 _)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [passes_remix]
  have hGa : Measurable (G ∘ tileMix keep a) := hG.comp (passes_tileMix_meas_left keep a)
  have e1 : ∀ p : Sample N × (Sample N × Sample N × Sample N),
      W (tileMix keep a p.2.1, p.2.2) * G (tileMix keep a p.1) =
        W (ρ p.1, p.2).2 * (G ∘ tileMix keep a) (ρ p.1, p.2).1 := fun p => by
    simp only [hWi, Function.comp_apply, hρ, passes_tileMix_mix]
  have e2 : ∀ p : Sample N × (Sample N × Sample N × Sample N),
      φ (ρ (tileMix keep a p.1)) * G (tileMix keep a p.1) =
        φ (ρ p.1) * (G ∘ tileMix keep a) (ρ p.1) := fun p => by
    simp only [Function.comp_apply, hρ, passes_tileMix_mix]
  simp_rw [e1, e2]
  have h1 := hφ (G ∘ tileMix keep a) hGa K fun w => hK _
  rw [hlam, integral_map (f := fun r : Sample N × (Sample N × Sample N × Sample N) =>
      W r.2 * (G ∘ tileMix keep a) r.1) hρp.aemeasurable ((hWm.comp measurable_snd).mul
    (hGa.comp measurable_fst)).aestronglyMeasurable, Measure.fst,
    Measure.map_map measurable_fst hρp, integral_map (f := fun w => φ w * (G ∘ tileMix keep a) w)
      (measurable_fst.comp hρp).aemeasurable (hφm.mul hGa).aestronglyMeasurable] at h1
  exact h1

end SelectWeight


/-! ### The probed scattering matrix and the strengths of the mask laws -/

section Scat

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem passes_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem passes_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, passes_hop_transpose, Matrix.diagonal_transpose]

/-- The entries of `S_ξ = I + 2i U G_ξ U`, `U = diag √a`. -/
private theorem passes_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E ξ : ℝ) (x y : Site N) :
    scatMatrix H a E ξ x y = (if x = y then 1 else 0) + 2 * Complex.I *
      (((Real.sqrt (a x) : ℝ) : ℂ) * scatResolvent H a E ξ x y * ((Real.sqrt (a y) : ℝ) : ℂ)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]

/-- `S_0` is unitary for nonnegative strengths: by Section 37.2.1 when `Ĥ - E - iD` is
invertible, and `S_0 = 1` otherwise. -/
private theorem passes_scat_unitary (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix (torusHam N v) a E 0 ∈ unitaryGroup (Site N) ℂ := by
  by_cases hdet : IsUnit (scatArg (torusHam N v) a E 0).det
  · exact scatMatrix_mem_unitaryGroup (passes_ham_transpose v) ha E hdet
  · have h0 : scatResolvent (torusHam N v) a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hdet
    have h1 : scatMatrix (torusHam N v) a E 0 = 1 := by
      simp only [scatMatrix, h0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    rw [h1]
    exact one_mem _

/-- An off-diagonal entry `S_xb` vanishes when the strength at `b` vanishes. -/
private theorem passes_scat_zero (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ} (E ξ : ℝ)
    {x b : Site N} (hxb : x ≠ b) (hb : a b = 0) : scatMatrix H a E ξ x b = 0 := by
  rw [passes_scat_apply, hb, Real.sqrt_zero]
  simp [hxb]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem passes_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem passes_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (passes_meas_det hA).inv.mul (passes_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem passes_meas_arg (γ : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of the probed scattering matrix are measurable in the sample. -/
private theorem passes_meas_scat (E γ : ℝ) (i j x y : Site N) :
    Measurable fun w : Sample N => probedScat N E γ i j w x y := by
  unfold probedScat
  simp only [passes_scat_apply]
  have hst : ∀ z, Measurable fun w : Sample N => (w.2 + probeVec i j γ) z := fun z => by
    simp only [Pi.add_apply]
    have h : Measurable fun w : Sample N => w.2 z := (measurable_pi_apply z).comp measurable_snd
    exact h.add_const _
  have hs : ∀ z, Measurable fun w : Sample N =>
      ((Real.sqrt ((w.2 + probeVec i j γ) z) : ℝ) : ℂ) := fun z =>
    Complex.measurable_ofReal.comp (hst z).sqrt
  have hres : Measurable fun w : Sample N =>
      scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E 0 x y :=
    passes_meas_inv (passes_meas_arg _ E 0) x y
  exact measurable_const.add (measurable_const.mul (((hs x).mul hres).mul (hs y)))

/-- The transmission `h_z(S_jj)` of the probed scattering matrix is measurable. -/
private theorem passes_meas_trans (E γ : ℝ) (i j : Site N) (z : ℂ) :
    Measurable fun w : Sample N => transFun z (probedScat N E γ i j w j j) := by
  have hr := passes_meas_scat E γ i j j j
  have hn : Measurable Complex.normSq := Complex.continuous_normSq.measurable
  unfold transFun
  exact (measurable_const.mul (measurable_const.sub (hn.comp hr))).div
    (hn.comp (measurable_const.sub (measurable_const.mul hr)))

omit [NeZero N] in
/-- The probes are nonnegative. -/
private theorem passes_probe_nonneg (i j : Site N) {γ : ℝ} (hγ : 0 ≤ γ) (x : Site N) :
    0 ≤ probeVec i j γ x := by
  simp only [probeVec]
  split_ifs
  · exact hγ
  · exact le_rfl

/-- The probed scattering matrix is unitary for nonnegative strengths. -/
private theorem passes_probed_unitary {w : Sample N} (hw : ∀ x, 0 ≤ w.2 x) (E : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (i j : Site N) : probedScat N E γ i j w ∈ unitaryGroup (Site N) ℂ :=
  passes_scat_unitary w.1 _ (fun x => add_nonneg (hw x) (passes_probe_nonneg i j hγ x)) E

/-- The probed scattering matrix is symmetric. -/
private theorem passes_probed_symm (w : Sample N) (E γ : ℝ) (i j x y : Site N) :
    probedScat N E γ i j w x y = probedScat N E γ i j w y x := by
  have h := congrFun (congrFun (scatMatrix_transpose (passes_ham_transpose w.1)
    (w.2 + probeVec i j γ) E 0) y) x
  simpa [Matrix.transpose_apply, probedScat] using h

/-- The block energy is nonnegative. -/
private theorem passes_block_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℂ) (R : Finset ι) : 0 ≤ blockEnergy S R := by
  unfold blockEnergy dataEnergy
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    zero_le_two

/-- At the end of the passes, with every strength off `X ∪ {j}` zero and `j ∉ X ∋ i`:
`h_z(S_jj) = A_{{j}}(z) ≤ A_X(z)` (§46.1.4, (46.9) [eq:SD3]). -/
private theorem passes_trans_le_block {w : Sample N} (hw0 : ∀ x, 0 ≤ w.2 x)
    {X : Finset (Site N)} {i j : Site N} (hiX : i ∈ X) (hjX : j ∉ X)
    (hoff : ∀ x, x ∉ X → x ≠ j → w.2 x = 0) {γ : ℝ} (hγ : 0 ≤ γ) (E : ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    transFun z (probedScat N E γ i j w j j) ≤
      blockEnergy (redheffer (probedScat N E γ i j w) j z) X := by
  classical
  set S := probedScat N E γ i j w with hSdef
  have hS := passes_probed_unitary hw0 E hγ i j
  rw [← hSdef] at hS
  have hzero : ∀ v, v ∉ X → v ≠ j → S j v = 0 := fun v hvX hvj => by
    have hvi : v ≠ i := fun h => hvX (h ▸ hiX)
    have hstr : (w.2 + probeVec i j γ) v = 0 := by
      simp [probeVec, hvi, hvj, hoff v hvX hvj]
    exact passes_scat_zero _ E 0 (Ne.symm hvj) hstr
  have hrow : ∀ v, v ∉ X → v ≠ j → redheffer S j z j v = 0 := fun v hvX hvj => by
    simp [redheffer, hvj, hzero v hvX hvj]
  have hcol : ∀ u, u ∉ X → u ≠ j → redheffer S j z u j = 0 := fun u huX huj => by
    have : S u j = 0 := by
      rw [hSdef, passes_probed_symm]
      exact hzero u huX huj
    simp [redheffer, huj, this]
  rw [← blockEnergy_redheffer_single hS j hz]
  unfold blockEnergy dataEnergy
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun v _ => ?_) zero_le_two
  by_cases hu : u = j <;> by_cases hv : v = j
  · subst hu; subst hv; simp
  · subst hu
    by_cases hvX : v ∈ X
    · simp [hvX, hjX, hv]
    · simp [hrow v hvX hv]
  · subst hv
    by_cases huX : u ∈ X
    · simp [huX, hjX, hu]
    · simp [hcol u huX hu]
  · simp only [Finset.mem_singleton, hu, hv, ↓reduceIte, sub_self]
    norm_num
    positivity


end Scat


/-! ### The strengths, the mean update coefficient and the scales -/

section Bounds

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate, and `t = 0` at
the candidates off `A`, all strengths are nonnegative and vanish off `A` almost surely. -/
private theorem passes_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Site L → Measure (ℝ × ℝ)) [∀ z, IsProbabilityMeasure (st z)] (A : Finset (Site L))
    (hst : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1 ∧ (z ∉ A → p.1 = 0)) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st, ∀ z, 0 ≤ w.2 z ∧ (z ∉ A → w.2 z = 0) := by
  have : ∀ c, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcell : ∀ c : Site L, ∀ᵐ cs ∂cellStateLaw μ (st c),
      0 ≤ cs.2.1 ∧ (c ∉ A → cs.2.1 = 0) := by
    intro c
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st c)).ae (hst c)
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae
          (p := fun q : ℝ × ℝ => 0 ≤ q.1 ∧ (c ∉ A → q.1 = 0)) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)),
      ∀ i : candSet L P c₀, 0 ≤ (c i).2.1 ∧ ((i : Site L) ∉ A → (c i).2.1 = 0) :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun i : candSet L P c₀ => hcell i)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z ∧ (z ∉ A → w.2 z = 0)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun z => ?_
    have hm : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => w.2 z :=
      (measurable_pi_apply z).comp measurable_snd
    rw [Set.ofPred_and]
    refine (measurableSet_le measurable_const hm).inter ?_
    by_cases hz : z ∈ A
    · simp only [hz, not_true_eq_false, false_implies, Set.ofPred_true, MeasurableSet.univ]
    · simp only [hz, not_false_eq_true, true_implies]
      exact measurableSet_eq_fun hm measurable_const
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact ⟨mul_nonneg hσ0 (hx _).1, fun hz => by rw [(hx ⟨z, h1⟩).2 hz, mul_zero]⟩
  · exact ⟨le_rfl, fun _ => rfl⟩
  · exact ⟨le_rfl, fun _ => rfl⟩

/-- The completed status has relative strength `0` almost surely. -/
private theorem passes_complete_ae (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) :
    ∀ᵐ p ∂completeStatus χ Astar σ τ n, p.1 = 0 := by
  unfold completeStatus
  have hm : Measurable fun y : Fin (n + 1) → ℝ => ((0 : ℝ), ∑ k, y k) :=
    measurable_const.prodMk (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
  exact Filter.Eventually.of_forall fun _ => rfl

variable {N : ℕ} [NeZero N]

/-- The law of `S(A)` is a probability measure. -/
private theorem passes_mask_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    [IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc)]
    (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) {s : ℝ} (hs : 0 ≤ s) :
    IsProbabilityMeasure (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s) :=
  exposedLaw_isProbability _ _ _ _ _ _ _ _ fun c =>
    (stageStatus_prob hχ hM hτ0 hτ1 hn hT A B hs c).1

/-- Under the law of `S(A)` the strengths are nonnegative and vanish off `A` almost surely. -/
private theorem passes_mask_good {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A : Finset (Site N)) :
    ∀ᵐ w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n A, ∀ x, 0 ≤ w.2 x ∧ (x ∉ A → w.2 x = 0) := by
  have hstp : ∀ c, IsProbabilityMeasure (maskStatus χ M τ T n A c) := fun c =>
    (stageStatus_prob hχ hM hτ0 hτ1 hn hT A ∅ le_rfl c).1
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  refine passes_ae_str c₀ M (markProb M) (Real.exp_pos _).le (stdCellLaw χ M D₁ D₂ Db cc) _
    A fun c => ?_
  have h1 := (stageStatus_prob hχ hM hτ0 hτ1 hn hT A ∅ le_rfl c).2
  by_cases hc : c ∈ A
  · exact h1.mono fun p hp => ⟨hp, fun h' => absurd hc h'⟩
  · have h2 : ∀ᵐ p ∂maskStatus χ M τ T n A c, p.1 = 0 := by
      simp only [maskStatus, stageStatus, hc, Finset.notMem_empty, ↓reduceIte]
      exact passes_complete_ae _ _ _ _ _
    filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, fun _ => hp2⟩

/-- `|μ_c| ≤ C_μ` on the outer clock (§46.1.5, (37.6)): with `β = σ(1 - τ)/n`,
`β/A_* ≤ σ/A_* ≤ c_a` and an open copy at a grid strength `a > στ`, the copy reflection
`1 + (β/a)(r - 1)` lies in the closed unit disk; the factor `(1 - στ/a)₊` vanishes otherwise. -/
private theorem passes_agg_le {χ : ℝ → ℝ} {ca Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hang : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ ca → ∀ b : ℂ, ‖b‖ < 1 →
      ‖closeMean (shiftLaw χ Λ β.toNNReal) β b‖ ≤ Cμ)
    {A σ τ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hσA : σ / A ≤ ca) {a : ℝ} (ha0 : 0 ≤ a)
    (hgrid : 0 < a → ∃ k : ℕ, k ≤ n ∧ a = σ * (τ + (1 - τ) / n * ((n : ℝ) - k)))
    {r : ℂ} (hr : ‖r‖ ≤ 1) :
    max 0 (1 - σ * τ / a) * ‖aggCopyMean χ A σ τ n a r‖ ≤ Cμ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hβe : copyStrengths σ τ n 0 = σ * (1 - τ) / n := by
    simp [copyStrengths, show 0 < n by omega]
  set β := copyStrengths σ τ n 0 with hβ
  have hβ0 : 0 < β := by rw [hβe]; exact div_pos (mul_pos hσ (by linarith)) hn0
  have hβσ : β ≤ σ := by
    rw [hβe, div_le_iff₀ hn0]
    nlinarith
  have hβA : β / A ≤ ca := le_trans (div_le_div_of_nonneg_right hβσ hA.le) hσA
  unfold aggCopyMean copyLaw
  rw [← hβ]
  rcases ha0.eq_or_lt with rfl | hapos
  · simpa [closeMean] using hCμ
  by_cases hle : a ≤ σ * τ
  · have : 1 - σ * τ / a ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hapos]
      linarith
    rw [max_eq_left this, zero_mul]
    exact hCμ
  push Not at hle
  obtain ⟨k, -, hak⟩ := hgrid hapos
  have hkn : (k : ℝ) < n := by
    by_contra hc
    push Not at hc
    have : (1 - τ) / n * ((n : ℝ) - k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  have hk1 : (1 : ℝ) ≤ (n : ℝ) - k := by
    have h1 : k < n := by exact_mod_cast hkn
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hβa : β ≤ a := by
    rw [hak, hβe]
    have h1 : (1 - τ) / n * 1 ≤ (1 - τ) / n * ((n : ℝ) - k) :=
      mul_le_mul_of_nonneg_left hk1 (by positivity)
    have h2 : σ * (1 - τ) / n = σ * ((1 - τ) / n * 1) := by ring
    rw [h2]
    nlinarith
  set t := β / a with ht
  have ht0 : 0 ≤ t := div_nonneg hβ0.le hapos.le
  have ht1 : t ≤ 1 := (div_le_one hapos).2 hβa
  have hb : ‖(1 : ℂ) + (t : ℂ) * (r - 1)‖ ≤ 1 := by
    have e : (1 : ℂ) + (t : ℂ) * (r - 1) = ((1 - t : ℝ) : ℂ) + (t : ℂ) * r := by
      push_cast
      ring
    rw [e]
    calc _ ≤ ‖((1 - t : ℝ) : ℂ)‖ + ‖(t : ℂ) * r‖ := norm_add_le _ _
      _ = (1 - t) + t * ‖r‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht0]
      _ ≤ 1 := by nlinarith
  have hfac : max 0 (1 - σ * τ / a) ≤ 1 :=
    max_le zero_le_one (by have : 0 ≤ σ * τ / a := by positivity
                           linarith)
  have hm : ‖closeMean (shiftLaw χ A β.toNNReal) β (1 + (t : ℂ) * (r - 1))‖ ≤ Cμ := by
    by_cases h1 : ‖(1 : ℂ) + (t : ℂ) * (r - 1)‖ = 1
    · simp [closeMean, h1, hCμ]
    · exact hang β A hβ0 hA hβA _ (lt_of_le_of_ne hb h1)
  calc _ ≤ 1 * Cμ := mul_le_mul hfac hm (norm_nonneg _) zero_le_one
    _ = Cμ := one_mul _

/-- For a symmetric matrix and `X` disjoint from `B`:
`Σ_{c ∈ B} d_c(1_X) = ‖S_{X, B}‖²_HS`. -/
private theorem passes_row_sum (S : Matrix (Site N) (Site N) ℂ) (hS : ∀ x y, S x y = S y x)
    {X B : Finset (Site N)} (hXB : Disjoint X B) :
    ∑ c ∈ B, rowEnergy S (fun x => if x ∈ X then 1 else 0) c =
      ∑ x ∈ X, ∑ y ∈ B, ‖S x y‖ ^ 2 := by
  classical
  have h1 : ∀ c ∈ B, rowEnergy S (fun x => if x ∈ X then 1 else 0) c =
      ∑ v ∈ X, ‖S v c‖ ^ 2 := by
    intro c hc
    have hcX : c ∉ X := Finset.disjoint_right.1 hXB hc
    have e : ∀ v, ‖S c v‖ ^ 2 * ((0 : ℝ) - if v ∈ X then 1 else 0) ^ 2 =
        if v ∈ X then ‖S v c‖ ^ 2 else 0 := fun v => by
      split_ifs <;> simp [hS c v]
    unfold rowEnergy
    simp only [hcX, ↓reduceIte, e, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

end Bounds

/-- `σ/A_* = M^{620} e^{-P} ≤ c` for all large `M`. -/
private theorem passes_ratio_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M in atTop, markProb M / shiftCut M ≤ c := by
  have hr : (0 : ℝ) < 1 - 5 / 10 ^ 9 := by norm_num
  have hlo := (isLittleO_log_rpow_atTop hr).bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  filter_upwards [hlo, eventually_ge_atTop (max 1 (Real.exp |Real.log c|))] with M hM1 hM2
  have hM : 1 ≤ M := le_trans (le_max_left _ _) hM2
  have hM0 : 0 < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlc : |Real.log c| ≤ Real.log M := by
    rw [← Real.log_exp |Real.log c|]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hM2)
  rw [Real.norm_of_nonneg hlogM, Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _)] at hM1
  have hP : transP M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := transP_eq_rpow hM0
  unfold markProb shiftCut
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hM0 _), Real.rpow_def_of_pos hM0, hP,
    show c * Real.exp (Real.log M * -620) = Real.exp (Real.log c + Real.log M * -620) by
      rw [Real.exp_add, Real.exp_log hc], Real.exp_le_exp]
  have := neg_abs_le (Real.log c)
  nlinarith

/-- `6 x⁴ e^{-s} ≤ x^{-10⁴}` once `x ≥ 1` and `s ≥ 10⁵ log(10 x²)`: the closure cost at
`s = s_*` of (37.2) [ph:clock]. -/
private theorem passes_err_le {x s : ℝ} (hx : 1 ≤ x) (hs : 100000 * Real.log (10 * x ^ 2) ≤ s) :
    6 * x ^ 4 * Real.exp (-s) ≤ x ^ (-(10000 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl6 : Real.log 6 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog : Real.log (10 * x ^ 2) = Real.log 10 + 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hlog] at hs
  rw [Real.rpow_def_of_pos hx0]
  have e4 : x ^ 4 = Real.exp (4 * Real.log x) := by
    rw [show (4 : ℝ) * Real.log x = ((4 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_natCast_mul,
      Real.exp_log hx0]
  have e6 : (6 : ℝ) = Real.exp (Real.log 6) := (Real.exp_log (by norm_num)).symm
  rw [e4, e6, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- The parameters of the setting of §46 at `M ≥ 1` with `K = 𝔪/Y ≥ 9 log M`: `0 < τ < 1`,
`T ≥ 0`, `P_* ∣ N` and `s_* ≥ 10⁵ log(10 N²)`. -/
private theorem passes_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n N : ℕ} [NeZero N] (hM : 1 ≤ M) (hCT : 1 ≤ CT)
    (hK9 : 9 * Real.log M ≤ trialMass M / Y)
    (hset : CompSetting κ C₀ C c M Y CT CN τ T cc n N) :
    0 < τ ∧ τ < 1 ∧ 0 ≤ T ∧ candPeriod M ∣ N ∧
      100000 * Real.log (10 * (N : ℝ) ^ 2) ≤ passTime M CT CN (trialMass M / Y) := by
  obtain ⟨-, -, -, hN, hT, hτ⟩ := hset
  have hK0 : 0 ≤ trialMass M / Y :=
    le_trans (mul_nonneg (by norm_num) (Real.log_nonneg hM)) hK9
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hs : 100000 * Real.log (10 * (N : ℝ) ^ 2) ≤ passTime M CT CN (trialMass M / Y) := by
    unfold passTime
    rw [← hN]
    have : 0 ≤ CT * (trialMass M / Y) := mul_nonneg (by linarith) hK0
    nlinarith
  have hL : 0 < Real.log (10 * (N : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  refine ⟨by rw [hτ]; exact Real.exp_pos _, ?_, ?_, ?_, hs⟩
  · rw [hτ, Real.exp_lt_one_iff]
    linarith
  · rw [hT]
    exact mul_nonneg (by linarith) hK0
  · rw [hN]
    exact Dvd.intro _ rfl


/-! ### One weighted step of the chain -/

section WStep

variable {N : ℕ}

/-- One step of the chain with a weight `W ∈ [0, 1]` of the start: a bound
`E g ∫F dK ≤ E g F + c` for every weight `g ∈ [0, 1]` of the current sample gives
`E W F` after the step `≤ E W F` before it `+ c` (§46.1.5 [step:SD3]). -/
private theorem passes_wstep {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (P : Measure (Sample N × Ω)) [IsProbabilityMeasure P]
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K] {W : Ω → ℝ} (hW : Measurable W)
    (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1) {F : Sample N → ℝ} (hF : Measurable F)
    {C : ℝ} (hFb : ∀ w, |F w| ≤ C) {c : ℝ}
    (h : ∀ g : Sample N → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
      ∫ w, g w * ∫ v, F v ∂K w ∂P.fst ≤ ∫ w, g w * F w ∂P.fst + c) :
    ∫ p, W p.2 * F p.1 ∂passes_step P K ≤ ∫ p, W p.2 * F p.1 ∂P + c := by
  rw [passes_step_weighted P K hW hW0 hW1 hF hFb]
  have hΦ : Measurable fun w => ∫ v, F v ∂K w :=
    (hF.stronglyMeasurable.integral_kernel (κ := K)).measurable
  refine passes_transfer P hW hW0 hW1 hΦ hF (K := C) (fun w => ?_) hFb h
  have := norm_integral_le_of_norm_le_const (μ := K w) (C := C)
    (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hFb v)
  simpa [Real.norm_eq_abs, measure_univ] using this

/-- `E g f ≤ D` from `E g f₊ ≤ D` for `g ≥ 0`, `D ≥ 0`. -/
private theorem passes_pos_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {g f : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) {D : ℝ} (hD0 : 0 ≤ D) (h : ∫ x, g x * max 0 (f x) ∂ν ≤ D) :
    ∫ x, g x * f x ∂ν ≤ D := by
  by_cases hi : Integrable (fun x => g x * f x) ν
  · have e : (fun x => g x * max 0 (f x)) = fun x => max (g x * f x) 0 := by
      funext x
      rw [mul_max_of_nonneg _ _ (hg0 x), mul_zero, max_comm]
    have hi' : Integrable (fun x => g x * max 0 (f x)) ν := by
      rw [e]
      exact hi.pos_part
    exact le_trans (integral_mono hi hi' fun x =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (hg0 x)) h
  · rw [integral_undef hi]
    exact hD0

/-- `E f₊ ≤ D` from `f ≤ G` almost surely, `G ≥ 0` and `∫⁻ G ≤ D`. -/
private theorem passes_pos_ae_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f G : α → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hfG : ∀ᵐ x ∂ν, f x ≤ G x) {D : ℝ} (hD0 : 0 ≤ D)
    (h : ∫⁻ x, ENNReal.ofReal (G x) ∂ν ≤ ENNReal.ofReal D) :
    ∫ x, max 0 (f x) ∂ν ≤ D := by
  by_cases hi : Integrable (fun x => max 0 (f x)) ν
  · rw [← ENNReal.ofReal_le_ofReal_iff hD0,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_left 0 _)]
    exact le_trans (lintegral_mono_ae (hfG.mono fun x hx =>
      ENNReal.ofReal_le_ofReal (max_le (hG0 x) hx))) h
  · rw [integral_undef hi]
    exact hD0

end WStep

/-! ### The steps of the chain for the block energies -/

section Steps

variable {N : ℕ} [NeZero N]

/-- `F = min(V, A_R(z))` of the probed matrix is measurable with `|F| ≤ V`. -/
private theorem passes_F_meas (E γ : ℝ) (i j : Site N) (z : ℂ) (R : Finset (Site N)) :
    Measurable (fun v : Sample N =>
      min ((N : ℝ) ^ 2) (blockEnergy (redheffer (probedScat N E γ i j v) j z) R)) ∧
    ∀ v : Sample N, |min ((N : ℝ) ^ 2)
      (blockEnergy (redheffer (probedScat N E γ i j v) j z) R)| ≤ (N : ℝ) ^ 2 := by
  refine ⟨(probedPort_measurable E γ i j z (fun _ => 0) R).2, fun v => ?_⟩
  rw [abs_of_nonneg (le_min (by positivity) (passes_block_nonneg _ _))]
  exact min_le_left _ _

/-- A terminal closure of `B` in the chain, with a weight `V ∈ [0, 1]` of the start
(§46.1.5 [step:SD3], (46.12), (46.13)): it raises `E V F` by at most `3V|B|σ(τ + e^{-s})/A_*`. -/
private theorem passes_close_step {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    [IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc)] (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N))
    (hAB : Disjoint A B) {s : ℝ} (hs : 0 ≤ s) {γ : ℝ} (hγ : 0 ≤ γ) {i j : Site N}
    (hi : i ∉ B) (hj : j ∉ B) {z : ℂ} (hz : ‖z‖ < 1) (R : Finset (Site N))
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure (Sample N × Ω)) [IsProbabilityMeasure P]
    (hP : P.map Prod.fst = stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s)
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K]
    (hK : ∀ w, K w = closeSample (pieceTrunc χ (shiftCut M)) M τ n B w)
    {V : Ω → ℝ} (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω) (hV1 : ∀ ω, V ω ≤ 1) :
    ∫ p, V p.2 * min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j p.1) j z) R) ∂passes_step P K ≤
      ∫ p, V p.2 * min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j p.1) j z) R) ∂P +
      3 * (N : ℝ) ^ 2 * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M := by
  obtain ⟨hFm, hFb⟩ := passes_F_meas cc.E γ i j z R
  refine passes_wstep P K hV hV0 hV1 hFm hFb fun g hg hg0 hg1 => ?_
  rw [Measure.fst, hP]
  simp only [hK]
  exact terminal_cost hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB hs hFm hFb
    (terminal_haar_block hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hs cc.E γ hγ i j hi hj hz R)
    hg hg0 hg1

/-- A pass of length `s` on `B` in the chain, with a weight `V ∈ [0, 1]` of the start
(§46.1.5 [step:SD3]): a bound `D` on the stage expectations of `(𝓛F)₊` raises `E V F` by at
most `sD`. -/
private theorem passes_clock_step {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (hPN : candPeriod M ∣ N) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {s : ℝ} (hs : 0 ≤ s) (γ : ℝ) (i j : Site N)
    (z : ℂ) (R : Finset (Site N))
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure (Sample N × Ω)) [IsProbabilityMeasure P]
    (hP : P.map Prod.fst = maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B))
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K]
    (hK : ∀ w, K w = passSample χ M τ n s B w)
    {V : Ω → ℝ} (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω) (hV1 : ∀ ω, V ω ≤ 1) {D : ℝ}
    (hD : ∀ u ∈ Set.Icc 0 s, ∫ w, max 0 (passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j v) j z) R)) w)
        ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤ D) :
    ∫ p, V p.2 * min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j p.1) j z) R) ∂passes_step P K ≤
      ∫ p, V p.2 * min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j p.1) j z) R) ∂P + s * D := by
  obtain ⟨hFm, hFb⟩ := passes_F_meas cc.E γ i j z R
  refine passes_wstep P K hV hV0 hV1 hFm hFb fun g hg hg0 hg1 => ?_
  rw [Measure.fst, hP]
  simp only [hK]
  exact pass_growth_start hχ hM hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB hFm hFb hg hg0 hg1 hs hD

/-- The closure cost at `s = s_*` (§46.1.5, (37.2) [ph:clock]): with `τ = e^{-s}`, `σ ≤ A_*` and
`s ≥ 10⁵ log(10N²)`, `0 ≤ 3N²|B|σ(τ + e^{-s})/A_* ≤ N^{-10⁴}`. -/
private theorem passes_cost_le {M : ℝ} (hM : 0 < M) (hσA : markProb M / shiftCut M ≤ 1)
    {s τ : ℝ} (hτ : τ = Real.exp (-s))
    (hs : 100000 * Real.log (10 * (N : ℝ) ^ 2) ≤ s) (B : Finset (Site N)) :
    0 ≤ 3 * (N : ℝ) ^ 2 * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M ∧
      3 * (N : ℝ) ^ 2 * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M ≤
        (N : ℝ) ^ (-(10000 : ℝ)) := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  subst hτ
  refine ⟨by positivity, ?_⟩
  have hcard : (B.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : B.card ≤ Fintype.card (Site N) := Finset.card_le_univ B
    have h2 : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [← h2]
    exact_mod_cast h1
  have h1 : (B.card : ℝ) * (markProb M / shiftCut M) ≤ (N : ℝ) ^ 2 * 1 :=
    mul_le_mul hcard hσA (div_nonneg hσ.le hA.le) (by positivity)
  calc 3 * (N : ℝ) ^ 2 * B.card * markProb M * (Real.exp (-s) + Real.exp (-s)) / shiftCut M
      = 6 * (N : ℝ) ^ 2 * Real.exp (-s) * ((B.card : ℝ) * (markProb M / shiftCut M)) := by
        field_simp
        ring
    _ ≤ 6 * (N : ℝ) ^ 2 * Real.exp (-s) * ((N : ℝ) ^ 2 * 1) := by gcongr
    _ = 6 * (N : ℝ) ^ 4 * Real.exp (-s) := by ring
    _ ≤ (N : ℝ) ^ (-(10000 : ℝ)) := passes_err_le hN1 hs

/-- The outer clock of (46.13) (§46.1.5 [step:SD3]): by (46.11), `|μ_c| ≤ C_μ` and the
symmetry of `S(z)`, `(𝓛F_X)₊ ≤ 2C_μ ‖S(z)_{X, B}‖²_HS` almost surely, so a bound `δ` on
`E ‖S(z)_{X, B}‖²_HS` gives `E (𝓛F_X)₊ ≤ 2C_μ δ`. -/
private theorem passes_outer_gen {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {u : ℝ}
    (hu : 0 ≤ u) {γ : ℝ} (hγ : 0 ≤ γ) {i j : Site N} (hi : i ∉ B) (hj : j ∉ B) {z : ℂ}
    (hz : ‖z‖ < 1) (X : Finset (Site N)) (hXB : Disjoint X B) {ca Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hang : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ ca → ∀ b : ℂ, ‖b‖ < 1 →
      ‖closeMean (shiftLaw χ Λ β.toNNReal) β b‖ ≤ Cμ)
    (hσA : markProb M / shiftCut M ≤ ca) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsel : ∫⁻ w, ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ B,
        ‖redheffer (probedScat N cc.E γ i j w) j z x y‖ ^ 2)
        ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤ ENNReal.ofReal δ) :
    ∫ w, max 0 (passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j v) j z) X)) w)
        ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤ 2 * Cμ * δ := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hGB := passGen_block_le hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hu cc.E γ hγ i j hi hj hz
    X hXB
  have hgood := stage_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hu cc.E 0
  refine passes_pos_ae_le (G := fun w => 2 * Cμ * ∑ x ∈ X, ∑ y ∈ B,
    ‖redheffer (probedScat N cc.E γ i j w) j z x y‖ ^ 2) (fun w => by positivity) ?_
    (by positivity) ?_
  · filter_upwards [hGB, hgood] with w hw hw'
    obtain ⟨hw0, hgrid, -⟩ := hw'
    refine hw.trans ?_
    have hU := passes_probed_unitary hw0 cc.E hγ i j
    have hTU := redheffer_mem_unitaryGroup hU j hz
    have hTs : ∀ x y, redheffer (probedScat N cc.E γ i j w) j z x y =
        redheffer (probedScat N cc.E γ i j w) j z y x := fun x y => by
      have := congrFun (congrFun (redheffer_transpose (scatMatrix_transpose
        (passes_ham_transpose w.1) (w.2 + probeVec i j γ) cc.E 0) j z) y) x
      simpa [Matrix.transpose_apply, probedScat] using this
    calc _ ≤ 2 * ∑ c ∈ B, Cμ * rowEnergy (redheffer (probedScat N cc.E γ i j w) j z)
          (fun x => if x ∈ X then 1 else 0) c := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by norm_num)
          have hrE : 0 ≤ rowEnergy (redheffer (probedScat N cc.E γ i j w) j z)
              (fun x => if x ∈ X then 1 else 0) c :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hagg := passes_agg_le hCμ hang hA hσ hτ0.le hτ1 hn hσA (hw0 c) (hgrid c)
            (entry_norm_bound_of_unitary hTU c c)
          exact mul_le_mul_of_nonneg_right hagg hrE
      _ = 2 * Cμ * ∑ x ∈ X, ∑ y ∈ B, ‖redheffer (probedScat N cc.E γ i j w) j z x y‖ ^ 2 := by
          rw [← Finset.mul_sum, passes_row_sum _ hTs hXB]
          ring
  · calc ∫⁻ w, ENNReal.ofReal (2 * Cμ * ∑ x ∈ X, ∑ y ∈ B,
          ‖redheffer (probedScat N cc.E γ i j w) j z x y‖ ^ 2)
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u =
        ENNReal.ofReal (2 * Cμ) * ∫⁻ w, ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ B,
          ‖redheffer (probedScat N cc.E γ i j w) j z x y‖ ^ 2)
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u := by
          simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Cμ)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 * Cμ) * ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal (2 * Cμ * δ) := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- The inner clock of (46.13) (§46.1.5 [step:SD3]): for a joint law `P` of the current sample
and the start invariant under remixing the kept tiles, a weight `W ∈ [0, 1]` of the start blind
to the kept tiles of the original sample, and the incident estimate for every weight fixed
inside the cells of `B ⊆ keep`, the pass on `B` raises `E W F` at most by the factor
`e^{4εs}`. -/
private theorem passes_inner_clock {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (hPN : candPeriod M ∣ N) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {s : ℝ} (hs : 0 ≤ s) (γ : ℝ) (i j : Site N)
    (z : ℂ) (R : Finset (Site N))
    (μ : Measure (Sample N)) [IsProbabilityMeasure μ] (keep : Site N → Prop)
    (P : Measure (Sample N × (Sample N × Sample N × Sample N))) [IsProbabilityMeasure P]
    (hP : ∀ f : Sample N × (Sample N × Sample N × Sample N) → ℝ, Measurable f → ∀ C : ℝ,
      (∀ x, |f x| ≤ C) → ∫ x, f x ∂P = ∫ q, f (passes_remix keep q) ∂(μ.prod P))
    (hPf : P.map Prod.fst = maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B))
    (K : Kernel (Sample N) (Sample N)) [IsMarkovKernel K]
    (hK : ∀ w, K w = passSample χ M τ n s B w)
    {W : Sample N × Sample N × Sample N → ℝ} (hWm : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω)
    (hW1 : ∀ ω, W ω ≤ 1) (hWi : ∀ a ω, W (tileMix keep a ω.1, ω.2) = W ω)
    (hfixed : ∀ g : Sample N → ℝ, (∀ w, g (tileMix keep 0 w) = g w) →
      CellFixed (cellSide M) B g)
    (hoff : ∀ g : Sample N → ℝ, (∀ w, g (tileMix keep 0 w) = g w) → ∀ w v : Sample N,
      (∀ c, c ∉ B → v.1 c = w.1 c ∧ v.2 c = w.2 c) → g v = g w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hinc : ∀ g : Sample N → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
      CellFixed (cellSide M) B g → ∀ u : ℝ, 0 ≤ u →
        ∫ w, g w * max 0 (passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2)
            (blockEnergy (redheffer (probedScat N cc.E γ i j v) j z) R)) w)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
          4 * ε * ∫ w, g w * min ((N : ℝ) ^ 2)
            (blockEnergy (redheffer (probedScat N cc.E γ i j w) j z) R)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u) :
    ∫ p, W p.2 * min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j p.1) j z) R) ∂passes_step P K ≤
      Real.exp (4 * ε * s) * ∫ p, W p.2 * min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E γ i j p.1) j z) R) ∂P := by
  obtain ⟨hFm, hFb⟩ := passes_F_meas cc.E γ i j z R
  set F : Sample N → ℝ := fun v => min ((N : ℝ) ^ 2)
    (blockEnergy (redheffer (probedScat N cc.E γ i j v) j z) R) with hF
  have hF0 : ∀ v, 0 ≤ F v := fun v => le_min (by positivity) (passes_block_nonneg _ _)
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hkp := passes_passKernel_prob hχ hA (markProb M) τ n hs
  have hKf : ⇑K = passSample χ M τ n s B := funext hK
  obtain ⟨g, hgm, hg0, hg1, hginv, hgG⟩ := passes_select_weight μ keep P hP hWm hW0 hW1 hWi
  have hGm : Measurable fun w => ∫ v, F v ∂K w :=
    (hFm.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hGb : ∀ w, |∫ v, F v ∂K w| ≤ (N : ℝ) ^ 2 := fun w => by
    have := norm_integral_le_of_norm_le_const (μ := K w) (C := (N : ℝ) ^ 2)
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hFb v)
    simpa [Real.norm_eq_abs, measure_univ] using this
  have hgFb : ∀ w, |g w * F w| ≤ (N : ℝ) ^ 2 := fun w => by
    rw [abs_mul, abs_of_nonneg (hg0 w)]
    nlinarith [hg0 w, hg1 w, hFb w, abs_nonneg (F w)]
  have h1 := hgG (fun w => ∫ v, F v ∂K w) hGm _ hGb
  have h2 := hgG F hFm _ hFb
  rw [passes_step_weighted P K hWm hW0 hW1 hFm hFb, h1, h2, hPf]
  have e1 : ∀ w, g w * ∫ v, F v ∂K w = ∫ v, g v * F v ∂K w := fun w => by
    rw [hK]
    exact (passes_sk_off hkp hσ.ne' B w hgm hFm fun v hv => hoff g hginv w v hv).symm
  simp_rw [e1]
  have hlaw := (passes_law hχ hM hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB hs).1
  have h3 := passes_step_fst_integral P K (f := fun w => g w * F w) (hgm.mul hFm) hgFb
  rw [passes_step_fst, hPf, hKf, hlaw] at h3
  rw [hKf, ← h3]
  refine pass_growth hχ hM hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB hFm hFb hgm hg0 hg1
    (cellFixed_copyClose (hfixed g hginv) M τ n) hs (fun u hu => ?_)
  exact passes_pos_le hg0 (mul_nonneg (by positivity)
    (integral_nonneg fun w => mul_nonneg (hg0 w) (hF0 w)))
    (hinc g hgm hg0 hg1 (hfixed g hginv) u hu.1)

end Steps

set_option maxHeartbeats 800000 in
-- the two chains (46.12), (46.13) are elaborated in one declaration
/-- (46.12) and (46.13): a coupling of `(S⁺, the two copies)` with the end
`S(P')` of the passes, the same for every `z`, such that for `1/2 ≤ |z| ≤ 1 - N^{-4B-4}`
`E 1_{𝓗_zᶜ} h_z(r^f) ≤ E[h_z(w) 1{h_z(w) ≤ θ}] + η E h_z(w) + C N^{-90B}` and
`E 1_{𝓗_z} h_z(r^f) ≤ 2c_0 P(h_z(w) > θ/4) + C N^{-80B}`; `η` stands for `Cεs_*`. -/
theorem pass_transmission {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ θ cs : ℝ, 0 < θ → θ < 1 → 0 < cs →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε₁ → ∀ η : ℝ, 0 < η →
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀ →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
        let μ := maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h)
        let S := probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j
        ∃ Q : Measure ((Sample N × Sample N × Sample N) × Sample N), IsProbabilityMeasure Q ∧
          Q.map Prod.fst = μ.prod (μ.prod μ) ∧
          Q.map Prod.snd = maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P' ∧
          ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 - (N : ℝ) ^ (-(404 : ℝ)) →
            let H := selectEvent (cellSide M) (candPeriod M) c₀ i j h cc.E
              ((N : ℝ) ^ (-(2 : ℝ))) z θ
            ∫⁻ ω, Hᶜ.indicator (fun _ => ENNReal.ofReal (transFun z (S ω.2 j j))) ω.1 ∂Q ≤
                ∫⁻ ω, ENNReal.ofReal (transFun z (S ω.1 j j) *
                  if transFun z (S ω.1 j j) ≤ θ then 1 else 0) ∂(μ.prod (μ.prod μ)) +
                ENNReal.ofReal η *
                  ∫⁻ ω, ENNReal.ofReal (transFun z (S ω.1 j j)) ∂(μ.prod (μ.prod μ)) +
                ENNReal.ofReal (C₆ * (N : ℝ) ^ (-(9000 : ℝ))) ∧
            ∫⁻ ω, H.indicator (fun _ => ENNReal.ofReal (transFun z (S ω.2 j j))) ω.1 ∂Q ≤
              ENNReal.ofReal (2 * cs) *
                  (μ.prod (μ.prod μ)) {ω | θ / 4 < transFun z (S ω.1 j j)} +
                ENNReal.ofReal (C₆ * (N : ℝ) ^ (-(8000 : ℝ))) := by
  classical
  have hχ : IsShiftCutoff χ := hK.1
  obtain ⟨ca, Cμ, hca, hCμ, hang⟩ := angular_moments hχ
  have hang' : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ ca → ∀ b : ℂ, ‖b‖ < 1 →
      ‖closeMean (shiftLaw χ Λ β.toNNReal) β b‖ ≤ Cμ :=
    fun β Λ hβ hΛ hβΛ b hb => (hang β Λ hβ hΛ hβΛ b hb).2.1
  obtain ⟨D₂a, c₁, hc₁, hpgw⟩ := pass_growth_weighted hK
  obtain ⟨D₂b, hsel⟩ := select_bounds hK
  obtain ⟨D₂c, htc⟩ := two_copies hK
  obtain ⟨-, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK
  refine ⟨4 * Cμ + 10, by positivity, max (max D₂a D₂b) (max D₂c (2 * C₀ + 5)),
    fun D₂ hD₂ θ cs hθ hθ1 hcs => ?_⟩
  obtain ⟨⟨hDa, hDb'⟩, hDc, hDd⟩ : (D₂a ≤ D₂ ∧ D₂b ≤ D₂) ∧ D₂c ≤ D₂ ∧ 2 * C₀ + 5 ≤ D₂ := by
    simpa only [max_le_iff] using hD₂
  obtain ⟨ε₁, hε₁, hsel'⟩ := hsel D₂ hDb' θ cs hθ hθ1 hcs
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hε₀1 η hη CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hpgw D₂ hDa CT CN cκ Cκ (min η 1) hCT hCN hcκ hCκ (lt_min hη one_pos)
  obtain ⟨M₂, hM₂⟩ := hsel' ε₀ hε₀ hε₀1 CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₃, hM₃⟩ := htc D₂ hDc CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₄, hM₄⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hDd hDb
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₆, hM₆⟩ := eventually_atTop.1 (passes_ratio_eventually (lt_min hca one_pos))
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max (max M₅ M₆) 2),
    fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j hfree hsmall h hh1 hh2 hij P' hP' => ?_⟩
  obtain ⟨⟨⟨hMa, hMb⟩, hMc, hMd⟩, ⟨hMe, hMf⟩, hMg⟩ := by simpa only [max_le_iff] using hM
  have hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := hM₄ M hMd cc hS.1
  obtain ⟨hrow1, hrow2, hpg⟩ := hM₁ M hMa Y hY1 hY2 cc τ T n N hS
  obtain ⟨-, -, -, hsM, hM4N, h26, -, hK9, -⟩ := hM₅ M hMe Y hY1 hY2
  have hratio := hM₆ M hMf
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨hτ0, hτ1, hT0, hPN, hs_ge⟩ := passes_setting hM1 hCT hK9 hS
  have hn : 1 ≤ n := hS.2.1
  have hτe : τ = Real.exp (-passTime M CT CN (trialMass M / Y)) := hS.2.2.2.2.2
  have hNref : N = refSide M CN (trialMass M / Y) := hS.2.2.2.1
  rw [← hNref] at hM4N h26
  obtain ⟨hinner, -, -, -⟩ := hM₃ M hMc Y hY1 hY2 cc τ T n N hS c₀ i j hfree h hh1 hh2 hij P' hP'
  have hselz := hM₂ M hMb Y hY1 hY2 cc τ T n N hS c₀ i j hfree hsmall h hh1 hh2 hij P' hP'
  clear hpgw hsel htc hM₁ hM₂ hM₃ hM₄ hM₅ hM₆ hsel' hang
  set s := passTime M CT CN (trialMass M / Y) with hsdef
  set ε := Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) with hεdef
  intro μ S
  -- the scales
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hs0 : 0 ≤ s := le_trans (by
    have : 0 ≤ Real.log (10 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    positivity) hs_ge
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hγ0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hh1
  have hLc : 1 ≤ cellSide M :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)).ne'
  have hPL : 100 * cellSide M ∣ N := hPN
  -- the geometry of the passes
  set Z := annulus (candPeriod M) c₀ i h with hZdef
  set Zi := annulusIn (candPeriod M) c₀ i h with hZidef
  set Zo := annulusOut (candPeriod M) c₀ i h with hZodef
  set X := insert i P' with hXdef
  set keep : Site N → Prop :=
    fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ) < 3 * h with hkeep
  have hZmem : ∀ o, o ∈ Z ↔ o ∈ candSet N (candPeriod M) c₀ ∧
      2 * h ≤ (torusDist i o : ℝ) ∧ (torusDist i o : ℝ) ≤ 4 * h := fun o => by
    simp [hZdef, annulus]
  have hZimem : ∀ o, o ∈ Zi ↔ o ∈ Z ∧ (torusDist i o : ℝ) < 3 * h := fun o => by
    simp [hZidef, annulusIn, hZdef]
  have hZomem : ∀ o, o ∈ Zo ↔ o ∈ Z ∧ ¬ (torusDist i o : ℝ) < 3 * h := fun o => by
    rw [hZodef, annulusOut, Finset.mem_sdiff, ← hZidef, ← hZdef, hZimem]
    tauto
  have hP'mem : ∀ o ∈ P', o ∈ candSet N (candPeriod M) c₀ ∧ (torusDist i o : ℝ) ≤ h :=
    fun o ho => by
      have := hP' ho
      simp only [Finset.mem_inter, maxBall, Finset.mem_filter, Finset.mem_univ,
        true_and] at this
      exact this
  have hP'Z : Disjoint P' Z := Finset.disjoint_left.2 fun o ho hoZ => by
    have h1 := (hP'mem o ho).2
    have h2 := ((hZmem o).1 hoZ).2.1
    linarith
  have hZsub : Zi ∪ Zo = Z := by
    ext o
    simp only [Finset.mem_union, hZimem, hZomem]
    tauto
  have hdisjio : Disjoint Zi Zo := Finset.disjoint_left.2 fun o h1 h2 =>
    ((hZomem o).1 h2).2 ((hZimem o).1 h1).2
  have hdisj1 : Disjoint (P' ∪ Zi) Zo := by
    refine Finset.disjoint_union_left.2 ⟨?_, hdisjio⟩
    exact hP'Z.mono_right (by rw [← hZsub]; exact Finset.subset_union_right)
  have hdisj2 : Disjoint P' Zi :=
    hP'Z.mono_right (by rw [← hZsub]; exact Finset.subset_union_left)
  have hunion : P' ∪ Zi ∪ Zo = P' ∪ Z := by
    rw [Finset.union_assoc, hZsub]
  have hcand : ∀ o ∈ candSet N (candPeriod M) c₀, i ≠ o ∧ j ≠ o := fun o ho => by
    have := hfree o ho
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · subst h'
      rw [passes_dist_self] at this
      omega
    · subst h'
      rw [passes_dist_self] at this
      omega
  have hiZ : ∀ o ∈ Z, i ≠ o ∧ j ≠ o := fun o ho => hcand o ((hZmem o).1 ho).1
  have hiZo : i ∉ Zo := fun h' => (hiZ i ((hZomem i).1 h').1).1 rfl
  have hjZo : j ∉ Zo := fun h' => (hiZ j ((hZomem j).1 h').1).2 rfl
  have hiZi : i ∉ Zi := fun h' => (hiZ i ((hZimem i).1 h').1).1 rfl
  have hjZi : j ∉ Zi := fun h' => (hiZ j ((hZimem j).1 h').1).2 rfl
  have hXZo : Disjoint X Zo := by
    rw [hXdef, Finset.disjoint_insert_left]
    exact ⟨hiZo, hdisj1.mono_left Finset.subset_union_left⟩
  have hXZi : Disjoint X Zi := by
    rw [hXdef, Finset.disjoint_insert_left]
    exact ⟨hiZi, hdisj2⟩
  have hij0 : i ≠ j := fun h' => by
    rw [h', passes_dist_self] at hij
    push_cast at hij
    linarith
  have hjX : j ∉ X := by
    rw [hXdef, Finset.mem_insert, not_or]
    exact ⟨fun h' => hij0 h'.symm, fun h' => (hcand j (hP'mem j h').1).2 rfl⟩
  have hjZi' : Disjoint {j} Zi := Finset.disjoint_singleton_left.2 hjZi
  have hjZo' : Disjoint {j} Zo := Finset.disjoint_singleton_left.2 hjZo
  -- the kept tiles
  have hlev : ∀ o ∈ candSet N (candPeriod M) c₀, ∀ v, torusDist v o ≤ 10 * cellSide M + 1 →
      tileLevel (cellSide M) (candPeriod M) c₀ i v = torusDist i o := fun o ho v hv => by
    unfold tileLevel
    rw [show candPeriod M = 100 * cellSide M from rfl, passes_tc_near hLc hPL ho hv]
  have hkeepo : ∀ c ∈ Zo, ¬ keep c := fun c hc => by
    have hc' := (hZomem c).1 hc
    simp only [hkeep]
    rw [hlev c ((hZmem c).1 hc'.1).1 c (by rw [passes_dist_self]; omega)]
    exact hc'.2
  have hfixed : ∀ g : Sample N → ℝ, (∀ w, g (tileMix keep 0 w) = g w) →
      CellFixed (cellSide M) Zi g := by
    intro g hg c hc w w' hpot hstr
    have hc' := (hZimem c).1 hc
    have hck : ∀ v, torusDist v c ≤ 10 * cellSide M + 1 → keep v := fun v hv => by
      simp only [hkeep]
      rw [hlev c ((hZmem c).1 hc'.1).1 v hv]
      exact hc'.2
    rw [← hg w, ← hg w']
    congr 1
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · by_cases hv : keep v
      · simp [tileMix, hv]
      · have : 10 * cellSide M + 1 < torusDist v c := by
          by_contra hle
          exact hv (hck v (not_lt.1 hle))
        simp [tileMix, hv, hpot v this]
    · by_cases hv : keep v
      · simp [tileMix, hv]
      · have : v ≠ c := fun h' => hv (hck v (by rw [h', passes_dist_self]; omega))
        simp [tileMix, hv, hstr v this]
  have hoff : ∀ g : Sample N → ℝ, (∀ w, g (tileMix keep 0 w) = g w) → ∀ w v : Sample N,
      (∀ c, c ∉ Zi → v.1 c = w.1 c ∧ v.2 c = w.2 c) → g v = g w := by
    intro g hg w v hvw
    rw [← hg w, ← hg v]
    congr 1
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · by_cases hy : keep y
      · simp [tileMix, hy]
      · have hyZ : y ∉ Zi := fun h' => hy (by
          have hc' := (hZimem y).1 h'
          simp only [hkeep]
          rw [hlev y ((hZmem y).1 hc'.1).1 y (by rw [passes_dist_self]; omega)]
          exact hc'.2)
        simp [tileMix, hy, (hvw y hyZ).1]
    · by_cases hy : keep y
      · simp [tileMix, hy]
      · have hyZ : y ∉ Zi := fun h' => hy (by
          have hc' := (hZimem y).1 h'
          simp only [hkeep]
          rw [hlev y ((hZmem y).1 hc'.1).1 y (by rw [passes_dist_self]; omega)]
          exact hc'.2)
        simp [tileMix, hy, (hvw y hyZ).2]
  -- the laws and the kernels
  have hstage : ∀ (A B : Finset (Site N)) (u : ℝ), 0 ≤ u →
      IsProbabilityMeasure (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u) := fun A B u hu =>
    passes_mask_prob hχ hM0 D₁ D₂ Db cc c₀ hτ0.le hτ1 hn hT0 A B hu
  have hmask : ∀ A : Finset (Site N),
      IsProbabilityMeasure (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n A) := fun A =>
    hstage A ∅ 0 le_rfl
  have hμ : IsProbabilityMeasure μ := hmask _
  have hkp1 := passes_passKernel_prob hχ hA (markProb M) τ n hs0
  have hkm1 := passes_passKernel_meas hχ hA (markProb M) τ n s
  have : ∀ b, IsProbabilityMeasure (pieceTrunc χ (shiftCut M) b) := fun b =>
    passes_shiftLaw_prob hχ hA _
  have hkp2 := passes_closeKernel_prob (pieceTrunc χ (shiftCut M)) (markProb M) τ n
  have hkm2 := passes_closeKernel_meas (pieceTrunc χ (shiftCut M)) (markProb M) τ n
  let Kp : Finset (Site N) → Kernel (Sample N) (Sample N) := fun B =>
    { toFun := passSample χ M τ n s B
      measurable' := passes_sk_meas hkm1 hkp1 _ B }
  let Kc : Finset (Site N) → Kernel (Sample N) (Sample N) := fun B =>
    { toFun := closeSample (pieceTrunc χ (shiftCut M)) M τ n B
      measurable' := passes_sk_meas hkm2 hkp2 _ B }
  have hKp : ∀ B, IsMarkovKernel (Kp B) := fun B => ⟨fun w => passes_sk_prob hkp1 _ B w⟩
  have hKc : ∀ B, IsMarkovKernel (Kc B) := fun B => ⟨fun w => passes_sk_prob hkp2 _ B w⟩
  have hKpe : ∀ B w, Kp B w = passSample χ M τ n s B w := fun _ _ => rfl
  have hKce : ∀ B w, Kc B w = closeSample (pieceTrunc χ (shiftCut M)) M τ n B w :=
    fun _ _ => rfl
  -- the chain
  have hd : Measurable fun ω : Sample N × Sample N × Sample N => (ω.1, ω) :=
    measurable_fst.prodMk measurable_id
  set P0 : Measure (Sample N × (Sample N × Sample N × Sample N)) :=
    (μ.prod (μ.prod μ)).map fun ω => (ω.1, ω) with hP0
  have : IsProbabilityMeasure P0 := by rw [hP0]; infer_instance
  set P1 := passes_step P0 (Kp Zo) with hP1
  have : IsProbabilityMeasure P1 := passes_step_prob _ _
  set P2 := passes_step P1 (Kc Zo) with hP2
  have : IsProbabilityMeasure P2 := passes_step_prob _ _
  set P3 := passes_step P2 (Kp Zi) with hP3
  have : IsProbabilityMeasure P3 := passes_step_prob _ _
  set P4 := passes_step P3 (Kc Zi) with hP4
  have : IsProbabilityMeasure P4 := passes_step_prob _ _
  have hlaw1 := passes_law hχ hM0 hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 (P' ∪ Zi) Zo hdisj1 hs0
  have hlaw2 := passes_law hχ hM0 hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 P' Zi hdisj2 hs0
  rw [hunion] at hlaw1
  have hF0 : P0.map Prod.fst = μ := by
    rw [hP0, Measure.map_map measurable_fst hd]
    have : (Prod.fst ∘ fun ω : Sample N × Sample N × Sample N => (ω.1, ω)) = Prod.fst := rfl
    rw [this, Measure.map_fst_prod, measure_univ, one_smul]
  have hF1 : P1.map Prod.fst = stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) Zo s := by
    rw [hP1, passes_step_fst, hF0]
    exact hlaw1.1
  have hF2 : P2.map Prod.fst = maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) := by
    rw [hP2, passes_step_fst, hF1]
    exact hlaw1.2
  have hF3 : P3.map Prod.fst = stageLaw χ M D₁ D₂ Db cc N c₀ τ T n P' Zi s := by
    rw [hP3, passes_step_fst, hF2]
    exact hlaw2.1
  have hF4 : P4.map Prod.fst = maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P' := by
    rw [hP4, passes_step_fst, hF3]
    exact hlaw2.2
  have hS4 : P4.map Prod.snd = μ.prod (μ.prod μ) := by
    rw [hP4, passes_step_snd, hP3, passes_step_snd, hP2, passes_step_snd, hP1, passes_step_snd,
      hP0, Measure.map_map measurable_snd hd]
    exact Measure.map_id
  refine ⟨P4.map Prod.swap, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact hS4
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact hF4
  intro z hz1 hz2 H
  have hz : ‖z‖ < 1 := by
    have : 0 < (N : ℝ) ^ (-(404 : ℝ)) := Real.rpow_pos_of_pos hN0 _
    linarith
  obtain ⟨hsel1, hsel2, hsel3⟩ := hselz z hz1 hz2
  -- the energies and the transmission
  set Fr : Finset (Site N) → Sample N → ℝ := fun R v =>
    min ((N : ℝ) ^ 2) (blockEnergy (redheffer (S v) j z) R) with hFr
  have hFrm : ∀ R, Measurable (Fr R) := fun R =>
    (probedPort_measurable cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j z (fun _ => 0) R).2
  have hFr0 : ∀ R v, 0 ≤ Fr R v := fun R v =>
    le_min (by positivity) (passes_block_nonneg _ _)
  have hFrb : ∀ R v, |Fr R v| ≤ (N : ℝ) ^ 2 := fun R v => by
    rw [abs_of_nonneg (hFr0 R v)]
    exact min_le_left _ _
  set ht : Sample N → ℝ := fun v => transFun z (S v j j) with hht
  have hhtm : Measurable ht := passes_meas_trans cc.E _ i j z
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  have hht01 : ∀ v : Sample N, (∀ x, 0 ≤ v.2 x) → 0 ≤ ht v ∧ ht v ≤ 1 := fun v hv =>
    transFun_mem_Icc hz (entry_norm_bound_of_unitary (passes_probed_unitary hv cc.E hγ0 i j) j j)
  have hFj : ∀ v : Sample N, (∀ x, 0 ≤ v.2 x) → Fr {j} v = ht v := fun v hv => by
    have hU := passes_probed_unitary hv cc.E hγ0 i j
    change min _ (blockEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j v) j z)
      {j}) =
      transFun z (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j v j j)
    rw [blockEnergy_redheffer_single hU j hz]
    exact min_eq_right ((hht01 v hv).2.trans hN2)
  have hFX : ∀ v : Sample N, (∀ x, 0 ≤ v.2 x) → (∀ x, x ∉ P' → v.2 x = 0) →
      ht v ≤ Fr X v := fun v hv hv' =>
    le_min ((hht01 v hv).2.trans hN2) (passes_trans_le_block hv (Finset.mem_insert_self i P')
      hjX (fun x hx _ => hv' x fun h' => hx (Finset.mem_insert_of_mem h')) hγ0 cc.E hz)
  -- almost sure facts
  have hgood4 := passes_mask_good hχ hM0 D₁ D₂ Db cc c₀ hτ0.le hτ1 hn hT0 P'
  have hgoodμ := passes_mask_good hχ hM0 D₁ D₂ Db cc c₀ hτ0.le hτ1 hn hT0 (P' ∪ Z)
  have hae4 : ∀ᵐ p ∂P4, ∀ x, 0 ≤ p.1.2 x ∧ (x ∉ P' → p.1.2 x = 0) :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hF4]; exact hgood4)
  have hμ3fst : (μ.prod (μ.prod μ)).map Prod.fst = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have haeμ3 : ∀ᵐ ω ∂(μ.prod (μ.prod μ)), ∀ x, 0 ≤ ω.1.2 x :=
    ae_of_ae_map measurable_fst.aemeasurable
      (by rw [hμ3fst]; exact hgoodμ.mono fun w hw x => (hw x).1)
  -- the weights
  have houtm : Measurable (outerCopy (cellSide M) (candPeriod M) c₀ i h) :=
    (passes_tileMix_meas _).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  have hHm : MeasurableSet H := by
    change MeasurableSet {ω | θ / 2 < transFun z (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j
      (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j)}
    exact measurableSet_lt measurable_const ((passes_meas_trans cc.E _ i j z).comp houtm)
  set W : Sample N × Sample N × Sample N → ℝ := H.indicator 1 with hWdef
  set Wc : Sample N × Sample N × Sample N → ℝ := Hᶜ.indicator 1 with hWcdef
  have hWm : Measurable W := measurable_const.indicator hHm
  have hWcm : Measurable Wc := measurable_const.indicator hHm.compl
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => by
    simp only [hWdef, Set.indicator_apply]; split_ifs <;> norm_num
  have hW1 : ∀ ω, W ω ≤ 1 := fun ω => by
    simp only [hWdef, Set.indicator_apply]; split_ifs <;> norm_num
  have hWc0 : ∀ ω, 0 ≤ Wc ω := fun ω => by
    simp only [hWcdef, Set.indicator_apply]; split_ifs <;> norm_num
  have hWc1 : ∀ ω, Wc ω ≤ 1 := fun ω => by
    simp only [hWcdef, Set.indicator_apply]; split_ifs <;> norm_num
  have hVFb : ∀ V : Sample N × Sample N × Sample N → ℝ, (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ 1) →
      ∀ R (p : Sample N × (Sample N × Sample N × Sample N)), |V p.2 * Fr R p.1| ≤ (N : ℝ) ^ 2 :=
    fun V hV0 hV1 R p => by
      rw [abs_mul, abs_of_nonneg (hV0 _)]
      nlinarith [hV0 p.2, hV1 p.2, hFrb R p.1, abs_nonneg (Fr R p.1)]
  -- the closure costs
  set Ecost : Finset (Site N) → ℝ := fun B =>
    3 * (N : ℝ) ^ 2 * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M with hEcost
  have hEB : ∀ B : Finset (Site N), 0 ≤ Ecost B ∧ Ecost B ≤ (N : ℝ) ^ (-(10000 : ℝ)) :=
    fun B => passes_cost_le hM0 (hratio.trans (min_le_right _ _)) hτe hs_ge B
  -- the four steps
  have hstep4 : ∀ R (V : Sample N × Sample N × Sample N → ℝ), Measurable V →
      (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ 1) →
      ∫ p, V p.2 * Fr R p.1 ∂P4 ≤ ∫ p, V p.2 * Fr R p.1 ∂P3 + Ecost Zi :=
    fun R V hV hV0 hV1 => passes_close_step hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 P' Zi hdisj2
      hs0 hγ0 hiZi hjZi hz R P3 hF3 (Kc Zi) (hKce Zi) hV hV0 hV1
  have hstep2 : ∀ R (V : Sample N × Sample N × Sample N → ℝ), Measurable V →
      (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ 1) →
      ∫ p, V p.2 * Fr R p.1 ∂P2 ≤ ∫ p, V p.2 * Fr R p.1 ∂P1 + Ecost Zo :=
    fun R V hV hV0 hV1 => passes_close_step hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 (P' ∪ Zi) Zo
      hdisj1 hs0 hγ0 hiZo hjZo hz R P1 hF1 (Kc Zo) (hKce Zo) hV hV0 hV1
  have hstep3 : ∀ R (V : Sample N × Sample N × Sample N → ℝ), Measurable V →
      (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ 1) → ∀ D : ℝ, (∀ u ∈ Set.Icc 0 s,
        ∫ w, max 0 (passGen χ M τ n Zi (Fr R) w)
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n P' Zi u ≤ D) →
      ∫ p, V p.2 * Fr R p.1 ∂P3 ≤ ∫ p, V p.2 * Fr R p.1 ∂P2 + s * D :=
    fun R V hV hV0 hV1 D hD => passes_clock_step hχ hM0 hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 P'
      Zi hdisj2 hs0 _ i j z R P2 hF2 (Kp Zi) (hKpe Zi) hV hV0 hV1 hD
  have hF0' : P0.map Prod.fst = maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi ∪ Zo) := by
    rw [hF0, hunion]
  have hstep1 : ∀ R (V : Sample N × Sample N × Sample N → ℝ), Measurable V →
      (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ 1) → ∀ D : ℝ, (∀ u ∈ Set.Icc 0 s,
        ∫ w, max 0 (passGen χ M τ n Zo (Fr R) w)
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) Zo u ≤ D) →
      ∫ p, V p.2 * Fr R p.1 ∂P1 ≤ ∫ ω, V ω * Fr R ω.1 ∂(μ.prod (μ.prod μ)) + s * D := by
    intro R V hV hV0 hV1 D hD
    have h0 : ∫ p, V p.2 * Fr R p.1 ∂P0 = ∫ ω, V ω * Fr R ω.1 ∂(μ.prod (μ.prod μ)) := by
      rw [hP0, integral_map (f := fun p : Sample N × (Sample N × Sample N × Sample N) =>
        V p.2 * Fr R p.1) hd.aemeasurable
        ((hV.comp measurable_snd).mul ((hFrm R).comp measurable_fst)).aestronglyMeasurable]
    rw [← h0]
    exact passes_clock_step hχ hM0 hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 (P' ∪ Zi) Zo hdisj1 hs0 _
      i j z R P0 hF0' (Kp Zo) (hKpe Zo) hV hV0 hV1 hD
  -- (46.12): the growth of `E h_z` along the passes
  have hpgc : ∀ (A B : Finset (Site N)), Disjoint A B → Disjoint ({j} : Finset (Site N)) B →
      ∀ u, 0 ≤ u → u ≤ s →
      ∫ w, max 0 (passGen χ M τ n B (Fr {j}) w) ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
        4 * ε * (Real.exp (4 * ε * s) *
          ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)) := by
    intro A B hAB hjB u hu0 hus
    have hp := hpg c₀ i j hfree A B hAB z hz {j} hjB (fun _ => 1) measurable_const
      (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ _ _ _ _ => rfl)
    have h1 : ∫ w, max 0 (passGen χ M τ n B (Fr {j}) w)
        ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
        4 * ε * ∫ w, Fr {j} w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u := by
      simpa only [one_mul] using hp.1 u hu0
    have h2 : ∫ w, Fr {j} w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
        Real.exp (4 * ε * u) * ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
      simpa only [one_mul] using hp.2 u hu0 hus
    have h3 : Real.exp (4 * ε * u) ≤ Real.exp (4 * ε * s) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hJ0 : 0 ≤ ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) :=
      integral_nonneg (hFr0 {j})
    calc _ ≤ 4 * ε * ∫ w, Fr {j} w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u := h1
      _ ≤ 4 * ε * (Real.exp (4 * ε * u) *
          ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by gcongr
  have hJ : ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) ≤
      Real.exp (4 * ε * s) * ∫ w, Fr {j} w ∂μ + Ecost Zo := by
    have h1 : ∫ p, (1 : ℝ) * Fr {j} p.1 ∂P2 ≤ ∫ p, (1 : ℝ) * Fr {j} p.1 ∂P1 + Ecost Zo :=
      hstep2 {j} (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
    have h2 : ∫ w, Fr {j} w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) Zo s ≤
        Real.exp (4 * ε * s) * ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n
          (P' ∪ Zi ∪ Zo) := by
      simpa only [one_mul] using (hpg c₀ i j hfree (P' ∪ Zi) Zo hdisj1 z hz {j} hjZo'
        (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
        (fun _ _ _ _ _ _ => rfl)).2 s hs0 le_rfl
    rw [hunion] at h2
    have e2 : ∫ p, (1 : ℝ) * Fr {j} p.1 ∂P2 =
        ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) := by
      rw [← hF2, integral_map measurable_fst.aemeasurable (hFrm {j}).aestronglyMeasurable]
      simp only [one_mul]
    have e1 : ∫ p, (1 : ℝ) * Fr {j} p.1 ∂P1 =
        ∫ w, Fr {j} w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) Zo s := by
      rw [← hF1, integral_map measurable_fst.aemeasurable (hFrm {j}).aestronglyMeasurable]
      simp only [one_mul]
    rw [e1, e2] at h1
    have h2' : ∫ w, Fr {j} w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi) Zo s ≤
        Real.exp (4 * ε * s) * ∫ w, Fr {j} w ∂μ := h2
    linarith
  have c4 := hstep4 {j} Wc hWcm hWc0 hWc1
  have c3 := hstep3 {j} Wc hWcm hWc0 hWc1 _ fun u hu => hpgc P' Zi hdisj2 hjZi' u hu.1 hu.2
  have c2 := hstep2 {j} Wc hWcm hWc0 hWc1
  have c1 := hstep1 {j} Wc hWcm hWc0 hWc1 (4 * ε * (Real.exp (4 * ε * s) * ∫ w, Fr {j} w ∂μ))
    fun u hu => by
      have := hpgc (P' ∪ Zi) Zo hdisj1 hjZo' u hu.1 hu.2
      rw [hunion] at this
      exact this
  -- the start of (46.12)
  set Eset := {ω : Sample N × Sample N × Sample N | ω ∉ H ∧ θ < transFun z (S ω.1 j j)}
    with hEset
  have hEm : MeasurableSet Eset :=
    hHm.compl.inter (measurableSet_lt measurable_const (hhtm.comp measurable_fst))
  have hAm : Measurable fun ω : Sample N × Sample N × Sample N =>
      Fr {j} ω.1 * (if Fr {j} ω.1 ≤ θ then (1 : ℝ) else 0) :=
    ((hFrm {j}).comp measurable_fst).mul (Measurable.ite
      (measurableSet_le ((hFrm {j}).comp measurable_fst) measurable_const) measurable_const
      measurable_const)
  have hAb : ∀ ω : Sample N × Sample N × Sample N,
      |Fr {j} ω.1 * (if Fr {j} ω.1 ≤ θ then (1 : ℝ) else 0)| ≤ (N : ℝ) ^ 2 := fun ω => by
    split_ifs
    · rw [mul_one]
      exact hFrb _ _
    · rw [mul_zero, abs_zero]
      positivity
  have hWcFm : Measurable fun ω : Sample N × Sample N × Sample N => Wc ω * Fr {j} ω.1 :=
    hWcm.mul ((hFrm {j}).comp measurable_fst)
  have hWcFb : ∀ ω : Sample N × Sample N × Sample N, |Wc ω * Fr {j} ω.1| ≤ (N : ℝ) ^ 2 :=
    fun ω => by
      rw [abs_mul, abs_of_nonneg (hWc0 _)]
      nlinarith [hWc0 ω, hWc1 ω, hFrb {j} ω.1, abs_nonneg (Fr {j} ω.1)]
  have c0 : ∫ ω, Wc ω * Fr {j} ω.1 ∂(μ.prod (μ.prod μ)) ≤
      ∫ ω, Fr {j} ω.1 * (if Fr {j} ω.1 ≤ θ then (1 : ℝ) else 0) ∂(μ.prod (μ.prod μ)) +
        (μ.prod (μ.prod μ)).real Eset := by
    have hint2 : Integrable (Eset.indicator (1 : Sample N × Sample N × Sample N → ℝ))
        (μ.prod (μ.prod μ)) :=
      (integrable_const (1 : ℝ)).indicator hEm
    rw [← integral_indicator_one hEm, ← integral_add (passes_int _ hAm hAb) hint2]
    refine integral_mono_ae (passes_int _ hWcFm hWcFb) ((passes_int _ hAm hAb).add hint2) ?_
    filter_upwards [haeμ3] with ω hω
    have h01 := hht01 ω.1 hω
    have hind0 : 0 ≤ Eset.indicator (1 : Sample N × Sample N × Sample N → ℝ) ω :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    change Wc ω * Fr {j} ω.1 ≤
      Fr {j} ω.1 * (if Fr {j} ω.1 ≤ θ then (1 : ℝ) else 0) + Eset.indicator 1 ω
    rw [hFj ω.1 hω]
    by_cases hH : ω ∈ H
    · have hw : Wc ω = 0 := by simp [hWcdef, hH]
      rw [hw, zero_mul]
      have : 0 ≤ ht ω.1 * (if ht ω.1 ≤ θ then (1 : ℝ) else 0) :=
        mul_nonneg h01.1 (by split_ifs <;> norm_num)
      linarith
    · have hw : Wc ω = 1 := by simp [hWcdef, hH]
      rw [hw, one_mul]
      by_cases hθ' : ht ω.1 ≤ θ
      · simp only [hθ', ↓reduceIte, mul_one]
        linarith
      · have hE : ω ∈ Eset := by
          rw [hEset]
          exact ⟨hH, lt_of_not_ge hθ'⟩
        simp only [hθ', ↓reduceIte, mul_zero, Set.indicator_of_mem hE, Pi.one_apply]
        linarith [h01.2]
  have hI3 : ∫ ω, Fr {j} ω.1 ∂(μ.prod (μ.prod μ)) = ∫ w, Fr {j} w ∂μ := by
    rw [integral_fun_fst]
    simp
  -- the rates
  have hx0 : 0 ≤ 4 * ε * s := by positivity
  have hex1 : 1 ≤ Real.exp (4 * ε * s) := Real.one_le_exp hx0
  have hexsq : Real.exp (8 * ε * s) = Real.exp (4 * ε * s) * Real.exp (4 * ε * s) := by
    rw [← Real.exp_add]
    ring_nf
  have hq : 2 * (4 * ε * s) * (Real.exp (4 * ε * s) * Real.exp (4 * ε * s)) ≤ min η 1 := by
    have h := hrow2
    rw [hexsq] at h
    linarith
  have hm1 := min_le_left η 1
  have hm2 := min_le_right η 1
  have hxe : 4 * ε * s * Real.exp (4 * ε * s) ≤
      4 * ε * s * (Real.exp (4 * ε * s) * Real.exp (4 * ε * s)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hex1) hx0
  have hI0 : 0 ≤ ∫ w, Fr {j} w ∂μ := integral_nonneg (hFr0 {j})
  have hEo := hEB Zo
  have hEi := hEB Zi
  have hN9 : (N : ℝ) ^ (-(10000 : ℝ)) ≤ (N : ℝ) ^ (-(9000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN8 : (N : ℝ) ^ (-(10000 : ℝ)) ≤ (N : ℝ) ^ (-(8000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN40 : 0 ≤ (N : ℝ) ^ (-(10000 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  have hCμ0 := hCμ.le
  have R12 : ∫ p, Wc p.2 * Fr {j} p.1 ∂P4 ≤
      ∫ ω, Fr {j} ω.1 * (if Fr {j} ω.1 ≤ θ then (1 : ℝ) else 0) ∂(μ.prod (μ.prod μ)) +
        η * ∫ ω, Fr {j} ω.1 ∂(μ.prod (μ.prod μ)) +
        (4 * Cμ + 10) * (N : ℝ) ^ (-(9000 : ℝ)) := by
    rw [hI3]
    have hJ' : s * (4 * ε * (Real.exp (4 * ε * s) *
        ∫ w, Fr {j} w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Zi))) ≤
        s * (4 * ε * (Real.exp (4 * ε * s) *
          (Real.exp (4 * ε * s) * ∫ w, Fr {j} w ∂μ + Ecost Zo))) := by gcongr
    have F2 : 4 * ε * s * (Real.exp (4 * ε * s) * Real.exp (4 * ε * s)) *
        ∫ w, Fr {j} w ∂μ ≤ η / 2 * ∫ w, Fr {j} w ∂μ :=
      mul_le_mul_of_nonneg_right (by linarith) hI0
    have F1 : 4 * ε * s * Real.exp (4 * ε * s) * ∫ w, Fr {j} w ∂μ ≤
        4 * ε * s * (Real.exp (4 * ε * s) * Real.exp (4 * ε * s)) * ∫ w, Fr {j} w ∂μ :=
      mul_le_mul_of_nonneg_right hxe hI0
    have F3 : 4 * ε * s * Real.exp (4 * ε * s) * Ecost Zo ≤ 1 / 2 * Ecost Zo :=
      mul_le_mul_of_nonneg_right (by linarith) hEo.1
    have hEset : (μ.prod (μ.prod μ)).real Eset ≤ (N : ℝ) ^ (-(10000 : ℝ)) := hsel1
    have hC9 : 0 ≤ Cμ * (N : ℝ) ^ (-(9000 : ℝ)) :=
      mul_nonneg hCμ0 (Real.rpow_pos_of_pos hN0 _).le
    linarith
  -- (46.13): the selection along the passes
  have hinner' : (μ.prod (μ.prod μ)).map (fun ω => tileMix keep ω.1 ω.2.1) = μ := hinner
  have hss0 : ∀ f : Sample N × (Sample N × Sample N × Sample N) → ℝ, Measurable f → ∀ C : ℝ,
      (∀ x, |f x| ≤ C) → ∫ x, f x ∂P0 = ∫ q, f (passes_remix keep q) ∂(μ.prod P0) :=
    fun f hf _ _ => passes_ss_base μ keep hinner' f hf
  have hss1 := passes_ss_step μ keep P0 hss0 (Kp Zo)
    (fun a y => passes_sk_mix hkp1 hσ.ne' keep Zo hkeepo a y)
  have hss2 := passes_ss_step μ keep P1 hss1 (Kc Zo)
    (fun a y => passes_sk_mix hkp2 hσ.ne' keep Zo hkeepo a y)
  have hWi : ∀ a ω, W (tileMix keep a ω.1, ω.2) = W ω := fun a ω => by
    have e : outerCopy (cellSide M) (candPeriod M) c₀ i h (tileMix keep a ω.1, ω.2) =
        outerCopy (cellSide M) (candPeriod M) c₀ i h ω := passes_tileMix_mix keep _ _ _
    simp only [hWdef, H, selectEvent, Set.indicator, Set.mem_ofPred_eq, e, Pi.one_apply]
  have d4 := hstep4 X W hWm hW0 hW1
  have d3 : ∫ p, W p.2 * Fr X p.1 ∂P3 ≤ Real.exp (4 * ε * s) * ∫ p, W p.2 * Fr X p.1 ∂P2 :=
    passes_inner_clock hχ hM0 hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 P' Zi hdisj2 hs0 _ i j z X μ
      keep P2 hss2 hF2 (Kp Zi) (hKpe Zi) hWm hW0 hW1 hWi hfixed hoff hε0
      fun g hg hg0 hg1 hgf => (hpg c₀ i j hfree P' Zi hdisj2 z hz X hXZi g hg hg0 hg1 hgf).1
  have d2 := hstep2 X W hWm hW0 hW1
  have d1 := hstep1 X W hWm hW0 hW1 (2 * Cμ * (N : ℝ) ^ (-(10000 : ℝ))) fun u hu =>
    passes_outer_gen hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 (P' ∪ Zi) Zo hu.1 hγ0 hiZo hjZo hz X
      hXZo hCμ.le hang' (hratio.trans (min_le_left _ _)) hN40 (hsel3 u hu)
  -- the start of (46.13)
  have hWFm : Measurable fun ω : Sample N × Sample N × Sample N => W ω * Fr X ω.1 :=
    hWm.mul ((hFrm X).comp measurable_fst)
  have hWFb : ∀ ω : Sample N × Sample N × Sample N, |W ω * Fr X ω.1| ≤ (N : ℝ) ^ 2 :=
    fun ω => by
      rw [abs_mul, abs_of_nonneg (hW0 _)]
      nlinarith [hW0 ω, hW1 ω, hFrb X ω.1, abs_nonneg (Fr X ω.1)]
  have hp0 : 0 ≤ (μ.prod (μ.prod μ)).real {ω | θ / 4 < transFun z (S ω.1 j j)} :=
    measureReal_nonneg
  have d0 : ∫ ω, W ω * Fr X ω.1 ∂(μ.prod (μ.prod μ)) ≤
      cs * (μ.prod (μ.prod μ)).real {ω | θ / 4 < transFun z (S ω.1 j j)} +
        (N : ℝ) ^ (-(10000 : ℝ)) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hcs.le hp0) hN40),
      ofReal_integral_eq_lintegral_ofReal (passes_int _ hWFm hWFb)
        (ae_of_all _ fun ω => mul_nonneg (hW0 _) (hFr0 _ _)),
      ENNReal.ofReal_add (mul_nonneg hcs.le hp0) hN40, ENNReal.ofReal_mul hcs.le,
      ofReal_measureReal (measure_ne_top _ _)]
    refine le_trans (lintegral_mono fun ω => ?_) hsel2
    by_cases hH : ω ∈ H
    · rw [Set.indicator_of_mem hH]
      simp only [hWdef, Set.indicator_of_mem hH, Pi.one_apply, one_mul]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · rw [Set.indicator_of_notMem hH]
      simp [hWdef, hH]
  have hsN : s ≤ N := by
    have : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
    linarith
  have hNN : (N : ℝ) * (N : ℝ) ^ (-(10000 : ℝ)) ≤ (N : ℝ) ^ (-(8000 : ℝ)) := by
    rw [show (N : ℝ) * (N : ℝ) ^ (-(10000 : ℝ)) = (N : ℝ) ^ ((1 : ℝ) + -(10000 : ℝ)) by
      rw [Real.rpow_add hN0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have R13 : ∫ p, W p.2 * Fr X p.1 ∂P4 ≤
      2 * cs * (μ.prod (μ.prod μ)).real {ω | θ / 4 < transFun z (S ω.1 j j)} +
        (4 * Cμ + 10) * (N : ℝ) ^ (-(8000 : ℝ)) := by
    have hB0 : 0 ≤ ∫ p, W p.2 * Fr X p.1 ∂P2 :=
      integral_nonneg fun p => mul_nonneg (hW0 _) (hFr0 _ _)
    have hsN4 : s * (N : ℝ) ^ (-(10000 : ℝ)) ≤ (N : ℝ) ^ (-(8000 : ℝ)) :=
      (mul_le_mul_of_nonneg_right hsN hN40).trans hNN
    have hC1 : Cμ * (s * (N : ℝ) ^ (-(10000 : ℝ))) ≤ Cμ * (N : ℝ) ^ (-(8000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsN4 hCμ0
    have hB : ∫ p, W p.2 * Fr X p.1 ∂P2 ≤
        cs * (μ.prod (μ.prod μ)).real {ω | θ / 4 < transFun z (S ω.1 j j)} +
          (N : ℝ) ^ (-(10000 : ℝ)) + s * (2 * Cμ * (N : ℝ) ^ (-(10000 : ℝ))) + Ecost Zo := by
      linarith
    have hB2 := mul_le_mul_of_nonneg_left hB (Real.exp_pos (4 * ε * s)).le
    have hB3 : Real.exp (4 * ε * s) * (cs * (μ.prod (μ.prod μ)).real
        {ω | θ / 4 < transFun z (S ω.1 j j)} + (N : ℝ) ^ (-(10000 : ℝ)) +
          s * (2 * Cμ * (N : ℝ) ^ (-(10000 : ℝ))) + Ecost Zo) ≤
        2 * (cs * (μ.prod (μ.prod μ)).real {ω | θ / 4 < transFun z (S ω.1 j j)} +
          (N : ℝ) ^ (-(10000 : ℝ)) + s * (2 * Cμ * (N : ℝ) ^ (-(10000 : ℝ))) + Ecost Zo) :=
      mul_le_mul_of_nonneg_right hrow1 (le_trans hB0 hB)
    have hC9 : 0 ≤ Cμ * (N : ℝ) ^ (-(8000 : ℝ)) :=
      mul_nonneg hCμ0 (Real.rpow_pos_of_pos hN0 _).le
    linarith
  -- the two bounds
  refine ⟨?_, ?_⟩
  · have e1 : ∀ ω : (Sample N × Sample N × Sample N) × Sample N,
        Hᶜ.indicator (fun _ => ENNReal.ofReal (transFun z (S ω.2 j j))) ω.1 =
          ENNReal.ofReal (Wc ω.1 * ht ω.2) := fun ω => by
      by_cases hH : ω.1 ∈ H <;> simp [hWcdef, hH, hht]
    rw [lintegral_congr e1, lintegral_map (f := fun ω : (Sample N × Sample N × Sample N) ×
      Sample N => ENNReal.ofReal (Wc ω.1 * ht ω.2)) (ENNReal.measurable_ofReal.comp
      ((hWcm.comp measurable_fst).mul (hhtm.comp measurable_snd))) measurable_swap]
    have e2 : ∫⁻ p, ENNReal.ofReal (Wc (Prod.swap p).1 * ht (Prod.swap p).2) ∂P4 =
        ENNReal.ofReal (∫ p, Wc p.2 * Fr {j} p.1 ∂P4) := by
      rw [ofReal_integral_eq_lintegral_ofReal (passes_int (f := fun p : Sample N ×
        (Sample N × Sample N × Sample N) => Wc p.2 * Fr {j} p.1) _ ((hWcm.comp measurable_snd).mul
        ((hFrm _).comp measurable_fst)) (hVFb Wc hWc0 hWc1 {j}))
        (ae_of_all _ fun p => mul_nonneg (hWc0 _) (hFr0 _ _))]
      refine lintegral_congr_ae ?_
      filter_upwards [hae4] with p hp
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hFj p.1 fun x => (hp x).1]
    have eA : ∫⁻ ω, ENNReal.ofReal (transFun z (S ω.1 j j) *
          if transFun z (S ω.1 j j) ≤ θ then 1 else 0) ∂(μ.prod (μ.prod μ)) =
        ENNReal.ofReal (∫ ω, Fr {j} ω.1 * (if Fr {j} ω.1 ≤ θ then (1 : ℝ) else 0)
          ∂(μ.prod (μ.prod μ))) := by
      rw [ofReal_integral_eq_lintegral_ofReal (passes_int _ hAm hAb)
        (ae_of_all _ fun ω => mul_nonneg (hFr0 _ _) (by split_ifs <;> norm_num))]
      refine lintegral_congr_ae ?_
      filter_upwards [haeμ3] with ω hω
      rw [hFj ω.1 hω]
    have eI : ∫⁻ ω, ENNReal.ofReal (transFun z (S ω.1 j j)) ∂(μ.prod (μ.prod μ)) =
        ENNReal.ofReal (∫ ω, Fr {j} ω.1 ∂(μ.prod (μ.prod μ))) := by
      rw [ofReal_integral_eq_lintegral_ofReal (passes_int (f := fun ω : Sample N × Sample N ×
        Sample N => Fr {j} ω.1) _ ((hFrm {j}).comp measurable_fst)
        fun ω => hFrb {j} ω.1) (ae_of_all _ fun ω => hFr0 _ _)]
      refine lintegral_congr_ae ?_
      filter_upwards [haeμ3] with ω hω
      rw [hFj ω.1 hω]
    have hA0 : 0 ≤ ∫ ω, Fr {j} ω.1 * (if Fr {j} ω.1 ≤ θ then (1 : ℝ) else 0)
        ∂(μ.prod (μ.prod μ)) :=
      integral_nonneg fun ω => mul_nonneg (hFr0 _ _) (by split_ifs <;> norm_num)
    have hI0' : 0 ≤ ∫ ω, Fr {j} ω.1 ∂(μ.prod (μ.prod μ)) := integral_nonneg fun ω => hFr0 _ _
    rw [e2, eA, eI, ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_add hA0 (mul_nonneg hη.le hI0'),
      ← ENNReal.ofReal_add (add_nonneg hA0 (mul_nonneg hη.le hI0')) (by positivity)]
    exact ENNReal.ofReal_le_ofReal R12
  · have e1 : ∀ ω : (Sample N × Sample N × Sample N) × Sample N,
        H.indicator (fun _ => ENNReal.ofReal (transFun z (S ω.2 j j))) ω.1 =
          ENNReal.ofReal (W ω.1 * ht ω.2) := fun ω => by
      by_cases hH : ω.1 ∈ H <;> simp [hWdef, hH, hht]
    rw [lintegral_congr e1, lintegral_map (f := fun ω : (Sample N × Sample N × Sample N) ×
      Sample N => ENNReal.ofReal (W ω.1 * ht ω.2)) (ENNReal.measurable_ofReal.comp
      ((hWm.comp measurable_fst).mul (hhtm.comp measurable_snd))) measurable_swap]
    have e2 : ∫⁻ p, ENNReal.ofReal (W (Prod.swap p).1 * ht (Prod.swap p).2) ∂P4 ≤
        ENNReal.ofReal (∫ p, W p.2 * Fr X p.1 ∂P4) := by
      rw [ofReal_integral_eq_lintegral_ofReal (passes_int (f := fun p : Sample N ×
        (Sample N × Sample N × Sample N) => W p.2 * Fr X p.1) _ ((hWm.comp measurable_snd).mul
        ((hFrm _).comp measurable_fst)) (hVFb W hW0 hW1 X))
        (ae_of_all _ fun p => mul_nonneg (hW0 _) (hFr0 _ _))]
      refine lintegral_mono_ae ?_
      filter_upwards [hae4] with p hp
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hFX p.1 (fun x => (hp x).1) (fun x hx => (hp x).2 hx)) (hW0 _))
    refine le_trans e2 ?_
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) hp0) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith


end Anderson2D.Comparison
