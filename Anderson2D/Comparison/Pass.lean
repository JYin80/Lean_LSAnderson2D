module

public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Comparison.DataDrift
public import Anderson2D.Scatter.Haar
public import Anderson2D.Scatter.Trace
public import Anderson2D.Scatter.Physical
public import Anderson2D.Scatter.Copies
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The passes of the comparison, §46.1

The pass of length `s` on a set of marked cells and its terminal closure, as kernels on the
statuses of one cell and on samples (proof of Lemma 28); the laws they produce, and the stage law
as a clock mixture over the ordinary copies of the cells.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section Kernels

/-- The number `k = (t - τ)/β`, `β = (1 - τ)/n`, of open ordinary pieces of a marked cell of
relative strength `t`, rounded to the nearest natural number. -/
def passOpen (τ : ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌊(t - τ) * n / (1 - τ) + 1 / 2⌋₊

/-- A pass of length `s` on one marked cell (proof of Lemma 28): each of the `k`
open ordinary pieces stays open with probability `e^{-s}`, independently, and the `k - j` pieces
that close add independent shifts of law `ν_{σβ}` to the used shift. -/
def passKernel (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ) (p : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  ∑ j ∈ Finset.range (passOpen τ n p.1 + 1),
    ENNReal.ofReal (((passOpen τ n p.1).choose j : ℝ) * Real.exp (-s) ^ j *
      (1 - Real.exp (-s)) ^ (passOpen τ n p.1 - j)) •
    (Measure.pi fun _ : Fin (passOpen τ n p.1 - j) => copyLaw χ Astar σ τ n 0).map
      fun y => (τ + (1 - τ) / n * j, p.2 + ∑ k, y k)

/-- The terminal closure of one marked cell, with piece laws `piece b` for a piece of strength
`b`: the `k` open ordinary pieces (strength `σβ`) and the residual piece (strength `στ`) close,
the relative strength becomes `0` and their independent shifts are added to the used shift. -/
def closeKernel (piece : ℝ → Measure ℝ) (σ τ : ℝ) (n : ℕ) (p : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  ((Measure.pi fun _ : Fin (passOpen τ n p.1) => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))).map
    fun y => ((0 : ℝ), p.2 + (∑ k, y.1 k) + y.2)

/-- The truncated Cauchy laws `ν_b` of (37.3) with cutoff `A_*`. -/
def pieceTrunc (χ : ℝ → ℝ) (Astar : ℝ) : ℝ → Measure ℝ := fun b => shiftLaw χ Astar b.toNNReal

variable {N : ℕ} [NeZero N]

/-- A pass of length `s` on the cells of `B`, on samples: at each `c ∈ B` of strength
`w.2 c > 0` the status `(w.2 c / σ, 0)` moves by `passKernel`, the added shift goes to the root
potential and the strength becomes `σ t'`; every other site is unchanged. -/
def passSample (χ : ℝ → ℝ) (M τ : ℝ) (n : ℕ) (s : ℝ) (B : Finset (Site N)) (w : Sample N) :
    Measure (Sample N) :=
  (Measure.pi fun c : Site N =>
    if c ∈ B ∧ 0 < w.2 c then
      passKernel χ (shiftCut M) (markProb M) τ n s (w.2 c / markProb M, 0)
    else Measure.dirac (w.2 c / markProb M, 0)).map
    fun u => (fun c => w.1 c + (u c).2, fun c => markProb M * (u c).1)

/-- The terminal closure of the cells of `B` on samples, with piece laws `piece`. -/
def closeSample (piece : ℝ → Measure ℝ) (M τ : ℝ) (n : ℕ) (B : Finset (Site N))
    (w : Sample N) : Measure (Sample N) :=
  (Measure.pi fun c : Site N =>
    if c ∈ B ∧ 0 < w.2 c then closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
    else Measure.dirac (w.2 c / markProb M, 0)).map
    fun u => (fun c => w.1 c + (u c).2, fun c => markProb M * (u c).1)

/-- The statuses of a stage with the ordinary copies of `B` frozen at the closed set `A'` and the
shifts `y` (copies indexed through `e : B × Fin n ≃ Fin m`): a cell `c ∈ B` has relative
strength `τ + (1 - τ)(n - |closed at c|)/n` and used shift the sum of its closed shifts; time `T`
on `A`, completed elsewhere. -/
def stageFrozen (χ : ℝ → ℝ) (M τ T : ℝ) (n m : ℕ) (A B : Finset (Site N))
    (e : B × Fin n ≃ Fin m) (A' : Finset (Fin m)) (y : Fin m → ℝ) :
    Site N → Measure (ℝ × ℝ) := fun c =>
  if h : c ∈ B then
    Measure.dirac (τ + (1 - τ) / n *
        ((n : ℝ) - (Finset.univ.filter fun k : Fin n => e (⟨c, h⟩, k) ∈ A').card),
      ∑ k : Fin n, if e (⟨c, h⟩, k) ∈ A' then y (e (⟨c, h⟩, k)) else 0)
  else stageStatus χ M τ T n A ∅ 0 c

/-- The mean of `G` under the exposed law at the frozen statuses `stageFrozen`. -/
def frozenMean (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    (τ T : ℝ) (n m : ℕ) (A B : Finset (Site N)) (e : B × Fin n ≃ Fin m) (G : Sample N → ℝ)
    (A' : Finset (Fin m)) (y : Fin m → ℝ) : ℝ :=
  ∫ w, G w ∂stdExposed χ M D₁ D₂ Db cc N c₀ (stageFrozen χ M τ T n m A B e A' y)

end Kernels

/-! ### Product measures, sums of shifts and kernels -/

section Helpers

/-- The integral of a product of functions of the coordinates under a product measure. -/
private theorem pass_lintegral_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Nonempty (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  classical
  have hF : Measurable fun x : ∀ i, α i => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have key : ∀ (s : Finset ι) (x : ∀ i, α i),
      (∫⋯∫⁻_s, (fun x => ∏ i, f i (x i)) ∂μ) x =
        (∏ i ∈ s, ∫⁻ y, f i y ∂μ i) * ∏ i ∈ sᶜ, f i (x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hF hi]
      simp_rw [ih]
      have hc : ∀ xi : α i, ∏ j ∈ sᶜ, f j (Function.update x i xi j) =
          f i xi * ∏ j ∈ (insert i s)ᶜ, f j (x j) := by
        intro xi
        have hmem : i ∈ sᶜ := Finset.mem_compl.2 hi
        rw [← Finset.mul_prod_erase _ _ hmem, Function.update_self]
        congr 1
        have : sᶜ.erase i = (insert i s)ᶜ := by
          ext j; simp [Finset.mem_erase]
        rw [this]
        refine Finset.prod_congr rfl fun j hj => ?_
        have : j ≠ i := by
          intro h; subst h; simp at hj
        rw [Function.update_of_ne this]
      simp_rw [hc]
      rw [lintegral_const_mul _ (by fun_prop), Finset.prod_insert hi,
        lintegral_mul_const _ (hf i)]
      ring
  have x0 : ∀ i, α i := fun i => Classical.arbitrary _
  rw [lintegral_eq_lmarginal_univ x0, key]
  simp

/-- A product of measurable families of finite measures is measurable. -/
private theorem pass_measurable_pi {β : Type*} [MeasurableSpace β] {ι : Type*} [Fintype ι]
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

/-- The product of binds is the bind of the product kernel. -/
private theorem pass_pi_bind {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (κ : ∀ i, α i → Measure (β i))
    [∀ i a, IsFiniteMeasure (κ i a)] (hκ : ∀ i, Measurable (κ i))
    [∀ i, SigmaFinite ((μ i).bind (κ i))] :
    (Measure.pi μ).bind (fun x => Measure.pi fun i => κ i (x i)) =
      Measure.pi fun i => (μ i).bind (κ i) := by
  have hm : Measurable fun x : ∀ i, α i => Measure.pi fun i => κ i (x i) :=
    pass_measurable_pi (fun i (x : ∀ i, α i) => κ i (x i)) fun i =>
      (hκ i).comp (measurable_pi_apply i)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) hm.aemeasurable]
  simp_rw [Measure.pi_pi]
  rw [pass_lintegral_pi_prod μ (fun i a => κ i a (s i))
    fun i => (Measure.measurable_coe (hs i)).comp (hκ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.bind_apply (hs i) (hκ i).aemeasurable]

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem pass_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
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
private theorem pass_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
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
private theorem pass_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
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
    exact pass_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pass_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- The law `ν_b` of (37.3) [ph:shift] has finite total mass for every cutoff. -/
private theorem pass_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw
  simp only
  set μ := (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

/-- The law of the sum of `c` independent shifts of law `ν`. -/
def pass_sumLaw (ν : Measure ℝ) (c : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin c => ν).map fun y => ∑ k, y k

/-- The law of a sum of shifts is a probability measure. -/
private theorem pass_sum_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℕ) :
    IsProbabilityMeasure (pass_sumLaw ν c) := by
  unfold pass_sumLaw
  infer_instance

/-- The law of a sum of shifts is finite. -/
private theorem pass_sum_finite (ν : Measure ℝ) [IsFiniteMeasure ν] (c : ℕ) :
    IsFiniteMeasure (pass_sumLaw ν c) := by
  unfold pass_sumLaw
  infer_instance

/-- The characteristic function of a sum of independent coordinates. -/
private theorem pass_charFun_pi {ι : Type*} (μ : ι → Measure ℝ) [Fintype ι]
    [∀ i, IsProbabilityMeasure (μ i)] :
    charFun ((Measure.pi μ).map fun y => ∑ k, y k) = ∏ i, charFun (μ i) :=
  charFun_map_sum_pi_eq_prod μ

/-- The sum of the shifts under `ν^A` has the law of a sum of `|A|` shifts. -/
private theorem pass_stateLaw_sum (ν : Measure ℝ) [IsProbabilityMeasure ν] {n : ℕ}
    (A : Finset (Fin n)) :
    (stateLaw (fun _ : Fin n => ν) A).map (fun y => ∑ k, y k) = pass_sumLaw ν A.card := by
  have : IsProbabilityMeasure (pass_sumLaw ν A.card) := pass_sum_prob ν _
  have hst : ∀ a : Fin n, IsProbabilityMeasure (if a ∈ A then ν else Measure.dirac (0 : ℝ)) := by
    intro a; split_ifs <;> infer_instance
  refine Measure.ext_of_charFun ?_
  unfold stateLaw pass_sumLaw
  rw [pass_charFun_pi, pass_charFun_pi]
  have h1 : ∀ a : Fin n, charFun (if a ∈ A then ν else Measure.dirac (0 : ℝ)) =
      if a ∈ A then charFun ν else 1 := by
    intro a
    split_ifs
    · rfl
    · funext t; simp
  simp_rw [h1]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Sums of independent shifts add under convolution. -/
private theorem pass_sum_conv (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℕ) :
    pass_sumLaw ν a ∗ pass_sumLaw ν b = pass_sumLaw ν (a + b) := by
  have := pass_sum_prob ν a
  have := pass_sum_prob ν b
  have := pass_sum_prob ν (a + b)
  refine Measure.ext_of_charFun ?_
  funext t
  rw [charFun_conv]
  unfold pass_sumLaw
  simp only [pass_charFun_pi, Finset.prod_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_add]

/-- The binomial thinning identity behind the memorylessness of the clocks. -/
private theorem pass_scalar (n c : ℕ) (hc : c ≤ n) (x y : ℝ) :
    ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * ((1 - x) ^ a * x ^ (n - a)) *
        (if a ≤ c then ((n - a).choose (n - c) : ℝ) * y ^ (n - c) *
          (1 - y) ^ (n - a - (n - c)) else 0) =
      (n.choose c : ℝ) * ((1 - x * y) ^ c * (x * y) ^ (n - c)) := by
  rw [← Finset.sum_filter_of_ne (p := fun a => a ≤ c) (fun a _ h => by
    by_contra hac; simp [hac] at h)]
  have hf : (Finset.range (n + 1)).filter (fun a => a ≤ c) = Finset.range (c + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  have key : ∀ a ∈ Finset.range (c + 1), (n.choose a : ℝ) * ((1 - x) ^ a * x ^ (n - a)) *
      (if a ≤ c then ((n - a).choose (n - c) : ℝ) * y ^ (n - c) *
        (1 - y) ^ (n - a - (n - c)) else 0) =
      (n.choose c : ℝ) * (x * y) ^ (n - c) *
        ((1 - x) ^ a * (x * (1 - y)) ^ (c - a) * (c.choose a : ℝ)) := by
    intro a ha
    have hac : a ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    simp only [hac, ↓reduceIte]
    have h1 : (n.choose a : ℝ) * ((n - a).choose (n - c) : ℝ) =
        (n.choose c : ℝ) * (c.choose a : ℝ) := by
      have := Nat.choose_mul (n := n) (k := c) (s := a) hac
      have h2 : (n - a).choose (c - a) = (n - a).choose (n - c) := by
        rw [Nat.choose_symm_of_eq_add]; omega
      rw [h2] at this
      exact_mod_cast this.symm
    have hx : x ^ (n - a) = x ^ (n - c) * x ^ (c - a) := by
      rw [← pow_add]; congr 1; omega
    have e2 : n - a - (n - c) = c - a := by omega
    rw [hx, e2, mul_pow, mul_pow]
    linear_combination ((1 - x) ^ a * x ^ (n - c) * x ^ (c - a) * y ^ (n - c) *
      (1 - y) ^ (c - a)) * h1
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← add_pow,
    show 1 - x + x * (1 - y) = 1 - x * y by ring]
  ring

/-- A family `a ↦ ρ.map (g (a, ·))` of image measures is measurable. -/
private theorem pass_measurable_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ρ : Measure β) [SFinite ρ] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => ρ.map fun b => g (a, b) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, (ρ.map fun b => g (a, b)) S = ρ (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact measurable_measure_prodMk_left (hg hS)

/-- A finite combination of measurable families of measures is measurable. -/
private theorem pass_measurable_sum_smul {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (c : ι → ℝ≥0∞) {K : ι → α → Measure β} (hK : ∀ j, Measurable (K j)) :
    Measurable fun a => ∑ j ∈ s, c j • K j a := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ =>
    ((Measure.measurable_coe hS).comp (hK j)).const_mul _

/-- Binding a finite combination of kernels. -/
private theorem pass_bind_sum_smul {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (s : Finset ι) (c : ι → ℝ≥0∞) {K : ι → α → Measure β}
    (hK : ∀ j, Measurable (K j)) :
    μ.bind (fun a => ∑ j ∈ s, c j • K j a) = ∑ j ∈ s, c j • μ.bind (K j) := by
  ext S hS
  rw [Measure.bind_apply hS (pass_measurable_sum_smul s c hK).aemeasurable]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  rw [lintegral_finsetSum (f := fun j a => c j * K j a S) _ fun j _ =>
    ((Measure.measurable_coe hS).comp (hK j)).const_mul (c j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul (f := fun a => K j a S) _ ((Measure.measurable_coe hS).comp (hK j)),
    Measure.bind_apply hS (hK j).aemeasurable]

/-- A finite combination of measures, bound with a kernel. -/
private theorem pass_sum_smul_bind {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (c : ι → ℝ≥0∞) (μ : ι → Measure α) {K : α → Measure β}
    (hK : Measurable K) :
    (∑ j ∈ s, c j • μ j).bind K = ∑ j ∈ s, c j • (μ j).bind K := by
  ext S hS
  rw [Measure.bind_apply hS hK.aemeasurable]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, Measure.bind_apply hS hK.aemeasurable, smul_eq_mul]

/-- Binding with translated copies of `ρ` is the image of the convolution. -/
private theorem pass_bind_translate {γ : Type*} [MeasurableSpace γ] (μ ρ : Measure ℝ)
    [SFinite μ] [SFinite ρ] {g : ℝ → γ} (hg : Measurable g) :
    μ.bind (fun d => ρ.map fun z => g (d + z)) = (μ ∗ ρ).map g := by
  have hm : Measurable fun d => ρ.map fun z => g (d + z) :=
    pass_measurable_map ρ (g := fun p : ℝ × ℝ => g (p.1 + p.2)) (hg.comp measurable_add)
  ext S hS
  rw [Measure.bind_apply hS hm.aemeasurable, Measure.map_apply hg hS, Measure.conv,
    Measure.map_apply measurable_add (hg hS), Measure.prod_apply (measurable_add (hg hS))]
  refine lintegral_congr fun d => ?_
  have hm : Measurable fun z => g (d + z) := hg.comp (measurable_const_add d)
  rw [Measure.map_apply hm hS]
  rfl

/-- A measurable family of probability measures, pushed forward by a jointly measurable map,
is measurable. -/
private theorem pass_measurable_map_kernel {α β γ : Type*} [MeasurableSpace α]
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

/-- Binding a sum of two measures. -/
private theorem pass_add_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {K : α → Measure β} (hK : Measurable K) :
    (μ + ν).bind K = μ.bind K + ν.bind K := by
  ext S hS
  rw [add_apply, Measure.bind_apply hS hK.aemeasurable,
    Measure.bind_apply hS hK.aemeasurable, Measure.bind_apply hS hK.aemeasurable,
    lintegral_add_measure]

/-- A kernel acting on the second factor of a product. -/
private theorem pass_prod_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : Measure α) [SFinite a] (ρ : Measure β) [SFinite ρ] (κ : β → Measure β)
    (hκ : Measurable κ) [∀ p, IsProbabilityMeasure (κ p)] :
    (a.prod ρ).bind (fun q => (κ q.2).map (Prod.mk q.1)) = a.prod (ρ.bind κ) := by
  have hm : Measurable fun q : α × β => (κ q.2).map (Prod.mk q.1) :=
    pass_measurable_map_kernel (fun q : α × β => κ q.2) (hκ.comp measurable_snd)
      (g := fun x : (α × β) × β => (x.1.1, x.2)) (by fun_prop)
  let K : Kernel (α × β) β := ⟨fun q => κ q.2, hκ.comp measurable_snd⟩
  have : IsMarkovKernel K := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (κ q.2))⟩
  have hρκ : SFinite (ρ.bind κ) := by
    let K' : Kernel β β := ⟨κ, hκ⟩
    have : IsMarkovKernel K' := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (κ q))⟩
    exact inferInstanceAs (SFinite (K' ∘ₘ ρ))
  ext S hS
  rw [Measure.bind_apply hS hm.aemeasurable, Measure.prod_apply hS]
  have h1 : ∀ q : α × β, ((κ q.2).map (Prod.mk q.1)) S =
      K q (Prod.mk q ⁻¹' {x : (α × β) × β | (x.1.1, x.2) ∈ S}) := fun q => by
    rw [Measure.map_apply measurable_prodMk_left hS]; rfl
  simp_rw [h1]
  rw [lintegral_prod (fun q => K q (Prod.mk q ⁻¹' {x : (α × β) × β | (x.1.1, x.2) ∈ S}))
    (Kernel.measurable_kernel_prodMk_left
    (measurable_fst.fst.prodMk measurable_snd hS)).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Measure.bind_apply (measurable_prodMk_left hS) hκ.aemeasurable]
  rfl

/-- One cell with its status, moved by the status kernel `κ₀` when it is a marked cell of the
moving set (`b`) with positive relative strength. -/
private theorem pass_cell_bind {L : ℕ} (μ : Measure (Bool × CellCoord L)) [SigmaFinite μ]
    (κ₀ : ℝ × ℝ → Measure (ℝ × ℝ)) (hκm : Measurable κ₀) [∀ p, IsProbabilityMeasure (κ₀ p)]
    (b : Prop) [Decidable b] (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
    (hpos : b → ∀ᵐ p ∂ρ, 0 < p.1) :
    (cellStateLaw μ ρ).bind (fun q => if b ∧ q.1.1 = true ∧ 0 < q.2.1 then
        (κ₀ q.2).map (Prod.mk q.1) else Measure.dirac q) =
      cellStateLaw μ (if b then ρ.bind κ₀ else ρ) := by
  have hT : MeasurableSet {q : Bool × CellCoord L | q.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hF : MeasurableSet {q : Bool × CellCoord L | q.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hset : MeasurableSet {q : (Bool × CellCoord L) × (ℝ × ℝ) |
      b ∧ q.1.1 = true ∧ 0 < q.2.1} :=
    (MeasurableSet.const b).inter ((measurableSet_eq_fun measurable_fst.fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd.fst))
  have hm : Measurable fun q : (Bool × CellCoord L) × (ℝ × ℝ) => (κ₀ q.2).map (Prod.mk q.1) :=
    pass_measurable_map_kernel (fun q : (Bool × CellCoord L) × (ℝ × ℝ) => κ₀ q.2)
      (hκm.comp measurable_snd) (g := fun x => (x.1.1, x.2)) (by fun_prop)
  have hk : Measurable fun q : (Bool × CellCoord L) × (ℝ × ℝ) =>
      if b ∧ q.1.1 = true ∧ 0 < q.2.1 then (κ₀ q.2).map (Prod.mk q.1) else Measure.dirac q :=
    Measurable.ite hset hm Measure.measurable_dirac
  unfold cellStateLaw
  rw [pass_add_bind _ _ hk]
  have hun : ((μ.restrict {q | q.1 = false}).prod (Measure.dirac ((0 : ℝ), (0 : ℝ)))).bind
      (fun q => if b ∧ q.1.1 = true ∧ 0 < q.2.1 then (κ₀ q.2).map (Prod.mk q.1)
        else Measure.dirac q) =
      (μ.restrict {q | q.1 = false}).prod (Measure.dirac ((0 : ℝ), (0 : ℝ))) := by
    have hae : ∀ᵐ q ∂(μ.restrict {q | q.1 = false}).prod (Measure.dirac ((0 : ℝ), (0 : ℝ))),
        q.1.1 = false := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hF)
    rw [Measure.bind_congr_right (g := Measure.dirac) (hae.mono fun q hq => by
      simp [hq])]
    exact Measure.bind_dirac
  rw [hun]
  congr 1
  by_cases hb : b
  · have hae : ∀ᵐ q ∂(μ.restrict {q | q.1 = true}).prod ρ, q.1.1 = true ∧ 0 < q.2.1 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hT)).and
        (Measure.quasiMeasurePreserving_snd.ae (hpos hb))
    rw [Measure.bind_congr_right (g := fun q => (κ₀ q.2).map (Prod.mk q.1)) (hae.mono
      fun q hq => by simp [hb, hq]), pass_prod_bind _ _ κ₀ hκm]
    simp only [hb, ↓reduceIte]
  · rw [Measure.bind_congr_right (g := Measure.dirac) (Filter.Eventually.of_forall fun q => by
      simp [hb]), Measure.bind_dirac]
    simp only [hb, ↓reduceIte]

/-- A kernel acting on the first factor of a product. -/
private theorem pass_prod_bind_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [SFinite ρ] (a : Measure β) [SFinite a] (κ : α → Measure α)
    (hκ : Measurable κ) [∀ p, IsProbabilityMeasure (κ p)] :
    (ρ.prod a).bind (fun q => (κ q.1).map fun v => (v, q.2)) = (ρ.bind κ).prod a := by
  have hm : Measurable fun q : α × β => (κ q.1).map fun v => (v, q.2) :=
    pass_measurable_map_kernel (fun q : α × β => κ q.1) (hκ.comp measurable_fst)
      (g := fun x : (α × β) × α => (x.2, x.1.2)) (by fun_prop)
  let K : Kernel (α × β) α := ⟨fun q => κ q.1, hκ.comp measurable_fst⟩
  have : IsMarkovKernel K := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (κ q.1))⟩
  have hρκ : SFinite (ρ.bind κ) := by
    let K' : Kernel α α := ⟨κ, hκ⟩
    have : IsMarkovKernel K' := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (κ q))⟩
    exact inferInstanceAs (SFinite (K' ∘ₘ ρ))
  ext S hS
  rw [Measure.bind_apply hS hm.aemeasurable, Measure.prod_apply_symm hS]
  have h1 : ∀ q : α × β, ((κ q.1).map fun v => (v, q.2)) S =
      K q (Prod.mk q ⁻¹' {x : (α × β) × α | (x.2, x.1.2) ∈ S}) := fun q => by
    rw [Measure.map_apply (by fun_prop) hS]; rfl
  simp_rw [h1]
  rw [lintegral_prod_symm (fun q => K q (Prod.mk q ⁻¹' {x : (α × β) × α | (x.2, x.1.2) ∈ S}))
    (Kernel.measurable_kernel_prodMk_left
    (measurable_snd.prodMk measurable_fst.snd hS)).aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [Measure.bind_apply (measurable_prodMk_right hS) hκ.aemeasurable]
  rfl

/-- Regrouping the coordinates of a product measure on `Fin m` into blocks through
`e : β × Fin n ≃ Fin m`. -/
private theorem pass_pi_block {β : Type*} [Fintype β] {n m : ℕ}
    (e : β × Fin n ≃ Fin m) (l : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (l a)] :
    (Measure.pi l).map (fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k))) =
      Measure.pi fun b => Measure.pi fun k => l (e (b, k)) := by
  have hm : Measurable fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k)) := by
    fun_prop
  refine (Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun b => Measure.FiniteSpanningSetsIn.pi fun k => (l (e (b, k))).toFiniteSpanningSetsIn)
    ?_).symm
  intro s hs
  choose t ht hts using hs
  have hmeas : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi fun b => by
    rw [← hts b]
    exact MeasurableSet.univ_pi fun k => ht b k (Set.mem_univ k)
  rw [Measure.map_apply hm hmeas]
  have hpre : (fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k))) ⁻¹'
      Set.pi Set.univ s = Set.pi Set.univ fun a => t (e.symm a).1 (e.symm a).2 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, ← hts]
    constructor
    · intro h a
      have := h (e.symm a).1 (e.symm a).2
      simpa using this
    · intro h b k
      have := h (e (b, k))
      simpa using this
  rw [hpre, Measure.pi_pi]
  simp_rw [← hts, Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (fun b k => l (e (b, k)) (t b k))]
  exact (Fintype.prod_equiv e _ _ fun p => by simp).symm

/-- The closed sets of the blocks have sizes adding up to `|A'|`. -/
private theorem pass_block_card {β : Type*} [Fintype β] {n m : ℕ} (e : β × Fin n ≃ Fin m)
    (A' : Finset (Fin m)) :
    ∑ b, (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A').card = A'.card := by
  have h1 : A'.card = ∑ a : Fin m, if a ∈ A' then 1 else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [h1, ← Fintype.sum_equiv e (fun p => if e p ∈ A' then 1 else 0) _ fun p => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

/-- The clock weights factor over the blocks of `e : β × Fin n ≃ Fin m` (§46.1.2). -/
private theorem pass_block_weight {β : Type*} [Fintype β] {n m : ℕ} (e : β × Fin n ≃ Fin m)
    (u : ℝ) (A' : Finset (Fin m)) :
    clockWeight m u A' =
      ∏ b, clockWeight n u (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A') := by
  have hm : Fintype.card β * n = m := by
    have := Fintype.card_congr e
    simpa using this
  have hle : ∀ b, (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A').card ≤ n := fun b => by
    simpa using Finset.card_le_univ (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A')
  have hsum : ∑ b, (n - (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A').card) =
      m - A'.card := by
    rw [← pass_block_card e A', Finset.sum_tsub_distrib _ fun b _ => hle b, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, hm]
  unfold clockWeight
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    pass_block_card e A', hsum]

/-- The mixture over closed sets of `Fin m` of products over blocks is the product over blocks of
the mixtures over closed sets of `Fin n` (independence of the clocks, §46.1.2). -/
private theorem pass_block_mix {β : Type*} [Fintype β] {n m : ℕ}
    (e : β × Fin n ≃ Fin m) (ν : Measure ℝ) [IsProbabilityMeasure ν] {u : ℝ} (hu : 0 ≤ u)
    (H : β → Finset (Fin n) → (Fin n → ℝ) → ℝ≥0∞) (hH : ∀ b A, Measurable (H b A)) :
    ∑ A' : Finset (Fin m), ENNReal.ofReal (clockWeight m u A') *
        ∫⁻ y, ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k)))
          ∂stateLaw (fun _ => ν) A' =
      ∏ b, ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) *
        ∫⁻ z, H b A z ∂stateLaw (fun _ => ν) A := by
  classical
  have hw : ∀ (k : ℕ) (A : Finset (Fin k)), 0 ≤ clockWeight k u A := fun k A => by
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    unfold clockWeight
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  have hint : ∀ A' : Finset (Fin m),
      ∫⁻ y, ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k)))
          ∂stateLaw (fun _ => ν) A' =
        ∏ b, ∫⁻ z, H b (Finset.univ.filter fun k => e (b, k) ∈ A') z
          ∂stateLaw (fun _ => ν) (Finset.univ.filter fun k => e (b, k) ∈ A') := by
    intro A'
    have hl : ∀ a, IsProbabilityMeasure ((fun a : Fin m => if a ∈ A' then ν else
        Measure.dirac (0 : ℝ)) a) := fun a => by
      dsimp only; split_ifs <;> infer_instance
    have hF : Measurable fun Y : β → Fin n → ℝ =>
        ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (Y b) :=
      Finset.measurable_prod _ fun b _ => (hH b _).comp (measurable_pi_apply b)
    have hm : Measurable fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k)) := by
      fun_prop
    unfold stateLaw
    rw [← lintegral_map (f := fun Y : β → Fin n → ℝ =>
        ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (Y b)) hF hm, pass_pi_block]
    have hsl : ∀ b, SigmaFinite (Measure.pi fun k : Fin n =>
        (fun a : Fin m => if a ∈ A' then ν else Measure.dirac (0 : ℝ)) (e (b, k))) :=
      fun b => inferInstance
    rw [pass_lintegral_pi_prod _ (fun b => H b (Finset.univ.filter fun k => e (b, k) ∈ A'))
      fun b => hH b _]
    refine Finset.prod_congr rfl fun b _ => ?_
    congr 2
    funext k
    simp
  simp_rw [hint, pass_block_weight e u, ENNReal.ofReal_prod_of_nonneg fun b _ => hw n _,
    ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  let E : Finset (Fin m) ≃ (β → Finset (Fin n)) :=
    { toFun := fun A' b => Finset.univ.filter fun k => e (b, k) ∈ A'
      invFun := fun x => Finset.univ.filter fun a => (e.symm a).2 ∈ x (e.symm a).1
      left_inv := fun A' => by ext a; simp
      right_inv := fun x => by funext b; ext k; simp }
  exact Fintype.sum_equiv E _ _ fun A' => rfl

end Helpers

/-! ### One cell at a fixed status -/

section CellStatus

/-- One cell at the fixed status `p`. -/
private theorem pass_cell_dirac {L : ℕ} (μ : Measure (Bool × CellCoord L)) [SFinite μ]
    (p : ℝ × ℝ) {S : Set ((Bool × CellCoord L) × (ℝ × ℝ))} (hS : MeasurableSet S) :
    cellStateLaw μ (Measure.dirac p) S = μ.restrict {q | q.1 = true} ((fun q => (q, p)) ⁻¹' S) +
      (μ.restrict {q | q.1 = false}).prod (Measure.dirac ((0 : ℝ), (0 : ℝ))) S := by
  unfold cellStateLaw
  rw [add_apply, Measure.prod_dirac, Measure.map_apply measurable_prodMk_right hS]

/-- The mass of a set under one cell depends measurably on the status. -/
private theorem pass_cell_dirac_measurable {L : ℕ} (μ : Measure (Bool × CellCoord L))
    [SFinite μ] {S : Set ((Bool × CellCoord L) × (ℝ × ℝ))} (hS : MeasurableSet S) :
    Measurable fun p : ℝ × ℝ => cellStateLaw μ (Measure.dirac p) S := by
  simp_rw [pass_cell_dirac μ _ hS]
  exact (measurable_measure_prodMk_right hS).add measurable_const

/-- One cell under a random status is the mixture of the cells at fixed statuses. -/
private theorem pass_cell_lintegral {L : ℕ} (μ : Measure (Bool × CellCoord L)) [SFinite μ]
    (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] {S : Set ((Bool × CellCoord L) × (ℝ × ℝ))}
    (hS : MeasurableSet S) :
    cellStateLaw μ ρ S = ∫⁻ p, cellStateLaw μ (Measure.dirac p) S ∂ρ := by
  simp_rw [pass_cell_dirac μ _ hS]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  unfold cellStateLaw
  rw [add_apply, Measure.prod_apply_symm hS]

/-- One cell depends measurably on a fixed status. -/
private theorem pass_cell_measurable {L : ℕ} (μ : Measure (Bool × CellCoord L)) [SFinite μ] :
    Measurable fun p : ℝ × ℝ => cellStateLaw μ (Measure.dirac p) :=
  Measure.measurable_of_measurable_coe _ fun _ hS => pass_cell_dirac_measurable μ hS

/-- One cell under a probability status has the mass of the cell law. -/
private theorem pass_cell_univ {L : ℕ} (μ : Measure (Bool × CellCoord L))
    (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] :
    cellStateLaw μ ρ Set.univ = μ Set.univ := by
  have hT : MeasurableSet {q : Bool × CellCoord L | q.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hF : {q : Bool × CellCoord L | q.1 = false} = {q | q.1 = true}ᶜ := by
    ext q
    simp
  unfold cellStateLaw
  rw [add_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod,
    measure_univ (μ := ρ), measure_univ (μ := Measure.dirac ((0 : ℝ), (0 : ℝ))), mul_one,
    mul_one, Measure.restrict_apply_univ, Measure.restrict_apply_univ, hF,
    measure_add_measure_compl hT]

/-- One cell under a finite status is finite. -/
private theorem pass_cell_finite {L : ℕ} (μ : Measure (Bool × CellCoord L)) [IsFiniteMeasure μ]
    (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] : IsFiniteMeasure (cellStateLaw μ ρ) := by
  unfold cellStateLaw
  infer_instance

/-- A finite product splits into the factors off `B` and the factors on `B`. -/
private theorem pass_prod_split {α ι : Type*} [CommMonoid α] [DecidableEq ι]
    (C B : Finset ι) (f : C → α) :
    ∏ c : C, f c = (∏ c : C, if (c : ι) ∈ B then 1 else f c) *
      ∏ b : B, if h : (b : ι) ∈ C then f ⟨b, h⟩ else 1 := by
  let g : ι → α := fun x => if h : x ∈ C ∧ x ∈ B then f ⟨x, h.1⟩ else 1
  have h1 : ∏ c : C, (if (c : ι) ∈ B then f c else 1) = ∏ x ∈ C ∪ B, g x := by
    rw [← Finset.prod_subset Finset.subset_union_left fun x _ hx => by simp [g, hx]]
    rw [← Finset.prod_coe_sort C]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : (c : ι) ∈ B
    · simp [g, hc, c.property]
    · simp [g, hc]
  have h2 : ∏ b : B, (if h : (b : ι) ∈ C then f ⟨b, h⟩ else 1) = ∏ x ∈ C ∪ B, g x := by
    rw [← Finset.prod_subset Finset.subset_union_right fun x _ hx => by simp [g, hx]]
    rw [← Finset.prod_coe_sort B]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases hb : (b : ι) ∈ C
    · simp [g, hb, b.property]
    · simp [g, hb]
  rw [h2, ← h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- The integral against the bind of a finite kernel. -/
private theorem pass_integral_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (R : Measure α) [IsFiniteMeasure R] (Kf : α → Measure β) (hK : Measurable Kf) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hb : ∀ a, Kf a Set.univ ≤ c) {f : β → ℝ} (hf : Integrable f (R.bind Kf)) :
    ∫ x, f x ∂R.bind Kf = ∫ a, ∫ x, f x ∂Kf a ∂R := by
  let κ : Kernel Unit α := Kernel.const Unit R
  let η : Kernel α β := ⟨Kf, hK⟩
  have : IsFiniteKernel η := ⟨⟨c, hc.lt_top, hb⟩⟩
  have h : (η ∘ₖ κ) () = R.bind Kf := by
    rw [Kernel.comp_apply]
    rfl
  rw [← h] at hf ⊢
  exact Kernel.integral_comp hf

end CellStatus

/-! ### Finiteness of the cell law -/

section CellFinite

/-- The bump law has finite mass for every width. -/
private theorem pass_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  rcases lt_or_ge 0 w with hw | hw
  · have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
    have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
    refine ⟨?_⟩
    rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi'.2.lt_top.trans_le' (lintegral_mono fun y => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  · have h0 : (fun y => ENNReal.ofReal (bumpF (y / w) / w)) = 0 := by
      funext y
      simp only [Pi.zero_apply]
      exact ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (h2 _) hw)
    rw [bumpLaw, h0, withDensity_zero]
    infer_instance

/-- The product law of the marked variables has finite mass. -/
private theorem pass_markedPrior_finite (L : ℕ) (D₁ D₂ Db ε : ℝ) :
    IsFiniteMeasure (markedPrior L D₁ D₂ Db ε) := by
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := pass_bumpLaw_finite
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  unfold markedPrior boundaryLaw
  infer_instance

/-- The marked law in cell coordinates has finite mass. -/
private theorem pass_cellMarked_finite (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) :
    IsFiniteMeasure (cellMarked L D₁ D₂ Db cc) := by
  have := pass_markedPrior_finite L D₁ D₂ Db (shellResp L cc.v₀ cc.E)
  unfold cellMarked markedLaw
  infer_instance

/-- The cell law of Lemma 24 has finite mass. -/
private theorem pass_stdCell_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have := pass_cellMarked_finite (cellSide M) D₁ D₂ Db cc
  have hgi : Integrable (gaussDens (ι := CellSlot (cellSide M)) M) :=
    show Integrable _ (volume : Measure (CellSlot (cellSide M) → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hg : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hle : volume.withDensity (fun y : CellCoord (cellSide M) => ENNReal.ofReal
      (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
        mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ENNReal.ofReal (markProb M) *
      cellMarked (cellSide M) D₁ D₂ Db cc Set.univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_)
    calc ∫⁻ y, ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)
        ≤ ∫⁻ y, ENNReal.ofReal (markProb M) *
            (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y := by
          refine lintegral_mono fun y => ?_
          rw [ENNReal.ofReal_mul (show 0 ≤ markProb M from (Real.exp_pos _).le)]
          gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal (markProb M) *
            ∫⁻ y, (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
      _ ≤ _ := by gcongr; exact Measure.lintegral_rnDeriv_le
  unfold stdCellLaw cellLaw
  infer_instance

end CellFinite

/-! ### The placement map at the roots -/

/-- The plane points of the cell slots have both coordinates in `[-(10 L + 1), 10 L + 1]`. -/
private theorem pass_slotPlane_bound {Lc : ℕ} (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).1 ∧ (slotPlane Lc s).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).2 ∧ (slotPlane Lc s).2 ≤ 10 * Lc + 1) := by
  have hcell : ∀ x : Plane, x ∈ cellSet Lc →
      (-(10 * (Lc : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * Lc + 1) ∧
        (-(10 * (Lc : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * Lc + 1) := by
    intro x hx
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases s with _ | s | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> omega
  · exact hcell _ (Finset.mem_of_mem_erase s.property)
  · have hq : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    obtain ⟨-, x, hx, hadj⟩ := hq
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    change (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).1 ∧ (layerSite Lc q).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).2 ∧ (layerSite Lc q).2 ≤ 10 * Lc + 1)
    omega

/-- The plane points of distinct cell slots are distinct. -/
private theorem pass_slotPlane_injective {Lc : ℕ} (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hlay : ∀ q, slotPlane Lc (some (Sum.inr q)) ∉ cellSet Lc := fun q => by
    have hq : slotPlane Lc (some (Sum.inr q)) ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    exact hq.1
  intro s s' h
  rcases s with _ | s | q <;> rcases s' with _ | s' | q'
  · rfl
  · exact absurd h.symm (Finset.ne_of_mem_erase s'.property)
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (Finset.ne_of_mem_erase s.property)
  · have : s = s' := Subtype.ext h
    rw [this]
  · exact absurd (h ▸ Finset.mem_of_mem_erase s.property) (hlay q')
  · exact absurd (h.symm ▸ h0) (hlay q)
  · exact absurd (h.symm ▸ Finset.mem_of_mem_erase s'.property) (hlay q)
  · have : q = q' := (layerSite_spec Lc hLc).1 h
    rw [this]

/-- The reduction of a torus site modulo a divisor `P` of the side. -/
private theorem pass_castHom_val {L P : ℕ} [NeZero L] (hPL : P ∣ L) (a : ZMod L) :
    ZMod.castHom hPL (ZMod P) a = (a.val : ZMod P) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- A candidate has the same residue modulo `P` as the base candidate in each coordinate. -/
private theorem pass_candSet_residue {L P : ℕ} [NeZero L] (hPL : P ∣ L) {c₀ z : Site L}
    (hz : z ∈ candSet L P c₀) :
    ZMod.castHom hPL (ZMod P) z.1 = ZMod.castHom hPL (ZMod P) c₀.1 ∧
      ZMod.castHom hPL (ZMod P) z.2 = ZMod.castHom hPL (ZMod P) c₀.2 := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, pass_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h1
  · rw [← sub_eq_zero, ← map_sub, pass_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h2

/-- The placement of the cells of the candidates `c₀ + (P ℤ)²` on the torus of side `L` is
injective when `P = 100 L_c` divides `L`. -/
private theorem pass_placement_injective {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hPL : P ∣ L) (c₀ : Site L) :
    Function.Injective fun p : candSet L P c₀ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) := by
  rintro ⟨⟨c, hc⟩, s⟩ ⟨⟨c', hc'⟩, s'⟩ h
  simp only [cellEmb] at h
  obtain ⟨hc1, hc2⟩ := pass_candSet_residue hPL hc
  obtain ⟨hc1', hc2'⟩ := pass_candSet_residue hPL hc'
  have hb := pass_slotPlane_bound hLc s
  have hb' := pass_slotPlane_bound hLc s'
  have key : ∀ (a b : ℤ) (u u' : ZMod L), ZMod.castHom hPL (ZMod P) u =
      ZMod.castHom hPL (ZMod P) u' → u + (a : ZMod L) = u' + (b : ZMod L) →
      -(10 * (Lc : ℤ) + 1) ≤ a → a ≤ 10 * Lc + 1 → -(10 * (Lc : ℤ) + 1) ≤ b →
      b ≤ 10 * Lc + 1 → a = b := by
    intro a b u u' hu hab ha1 ha2 hb1 hb2
    have h1 := congrArg (ZMod.castHom hPL (ZMod P)) hab
    simp only [map_add, map_intCast, hu, add_right_inj] at h1
    have h2 : ((P : ℕ) : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).1 h1
    have h3 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
      rw [abs_lt, hP]; push_cast; constructor <;> omega)
    omega
  have hx1 : (slotPlane Lc s).1 = (slotPlane Lc s').1 := by
    refine key _ _ c.1 c'.1 (hc1.trans hc1'.symm) ?_ hb.1.1 hb.1.2 hb'.1.1 hb'.1.2
    exact congrArg Prod.fst h
  have hx2 : (slotPlane Lc s).2 = (slotPlane Lc s').2 := by
    refine key _ _ c.2 c'.2 (hc2.trans hc2'.symm) ?_ hb.2.1 hb.2.2 hb'.2.1 hb'.2.2
    exact congrArg Prod.snd h
  have hs : slotPlane Lc s = slotPlane Lc s' := Prod.ext hx1 hx2
  rw [hs] at h
  have hcc : c = c' := add_right_cancel h
  subst hcc
  rw [pass_slotPlane_injective hLc hs]

section Placement

variable {N : ℕ} [NeZero N]

/-- The strength of the exposed sample at a candidate: `σ t` on the marked branch. -/
private theorem pass_exposed_str_cand {Lc P : ℕ} (c₀ : Site N) (σ : ℝ)
    (x : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ))
    (c : candSet N P c₀) :
    (exposedMap N Lc P c₀ σ x).2 c = if (x.1 c).1.1 = true then σ * (x.1 c).2.1 else 0 := by
  simp only [exposedMap, dite_eq_left c.property]

/-- The strength of the exposed sample off the candidates is `0`. -/
private theorem pass_exposed_str_off {Lc P : ℕ} (c₀ : Site N) (σ : ℝ)
    (x : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ)) {z : Site N}
    (hz : z ∉ candSet N P c₀) : (exposedMap N Lc P c₀ σ x).2 z = 0 := by
  simp only [exposedMap, dite_eq_right hz]

/-- With an injective placement, changing only the statuses of the cells changes the potential
by the change of the used shifts at the marked roots. -/
private theorem pass_exposed_pot {Lc P : ℕ} (c₀ : Site N) (σ : ℝ)
    (hinj : Function.Injective fun p : candSet N P c₀ × CellSlot Lc =>
      cellEmb N (p.1 : Site N) (slotPlane Lc p.2))
    (v v₀ : candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) (g : Site N → ℝ)
    (hv : ∀ c, (v c).1 = (v₀ c).1) (z : Site N) :
    (exposedMap N Lc P c₀ σ (v, g)).1 z = (exposedMap N Lc P c₀ σ (v₀, g)).1 z +
      (if h : z ∈ candSet N P c₀ then (if (v₀ ⟨z, h⟩).1.1 = true then
        (v ⟨z, h⟩).2.2 - (v₀ ⟨z, h⟩).2.2 else 0) else 0) := by
  have hroot : ∀ c : candSet N P c₀, cellEmb N (c : Site N) (slotPlane Lc none) = c := by
    intro c
    simp [cellEmb, slotPlane]
  by_cases h : ∃ p : candSet N P c₀ × CellSlot Lc, cellEmb N (p.1 : Site N) (slotPlane Lc p.2) = z
  · simp only [exposedMap, dite_eq_left h]
    rw [hv h.choose.1]
    by_cases hz : z ∈ candSet N P c₀
    · have hc : h.choose = (⟨z, hz⟩, none) := hinj (by
        change cellEmb N (h.choose.1 : Site N) (slotPlane Lc h.choose.2) = _
        rw [h.choose_spec]; exact (hroot ⟨z, hz⟩).symm)
      rw [dite_eq_left hz]
      simp only [hc, true_and]
      split_ifs <;> ring
    · have hn : h.choose.2 ≠ none := by
        intro hn
        apply hz
        have := h.choose_spec
        rw [hn, hroot] at this
        rw [← this]
        exact h.choose.1.property
      rw [dite_eq_right hz]
      simp [hn]
  · have hz : z ∉ candSet N P c₀ := fun hz => h ⟨(⟨z, hz⟩, none), hroot _⟩
    simp only [exposedMap, dite_eq_right h, dite_eq_right hz, add_zero]

/-- The sample kernel at an exposed sample is the image of independent kernels on the cells,
once the placement is injective. -/
private theorem pass_sample_cells {Lc P : ℕ} (c₀ : Site N) {σ : ℝ} (hσ : 0 < σ)
    (hinj : Function.Injective fun p : candSet N P c₀ × CellSlot Lc =>
      cellEmb N (p.1 : Site N) (slotPlane Lc p.2))
    (κ₀ : ℝ × ℝ → Measure (ℝ × ℝ)) [∀ p, IsProbabilityMeasure (κ₀ p)]
    (hκt : ∀ t d, κ₀ (t, d) = (κ₀ (t, 0)).map (fun q => (q.1, q.2 + d)))
    (B : Finset (Site N))
    (x : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ)) :
    (Measure.pi fun z : Site N =>
        if z ∈ B ∧ 0 < (exposedMap N Lc P c₀ σ x).2 z then
          κ₀ ((exposedMap N Lc P c₀ σ x).2 z / σ, 0)
        else Measure.dirac ((exposedMap N Lc P c₀ σ x).2 z / σ, 0)).map
      (fun u => (fun z => (exposedMap N Lc P c₀ σ x).1 z + (u z).2,
        fun z => σ * (u z).1)) =
    (Measure.pi fun c : candSet N P c₀ => if (c : Site N) ∈ B ∧ (x.1 c).1.1 = true ∧
        0 < (x.1 c).2.1 then (κ₀ (x.1 c).2).map (Prod.mk (x.1 c).1)
        else Measure.dirac (x.1 c)).map
      (fun v => exposedMap N Lc P c₀ σ (v, x.2)) := by
  classical
  set w := exposedMap N Lc P c₀ σ x with hw
  set k : candSet N P c₀ → Measure ((Bool × CellCoord Lc) × (ℝ × ℝ)) := fun c =>
    if (c : Site N) ∈ B ∧ (x.1 c).1.1 = true ∧ 0 < (x.1 c).2.1 then
      (κ₀ (x.1 c).2).map (Prod.mk (x.1 c).1) else Measure.dirac (x.1 c) with hk
  set qz : Site N → Measure (ℝ × ℝ) := fun z =>
    if z ∈ B ∧ 0 < w.2 z then κ₀ (w.2 z / σ, 0) else Measure.dirac (w.2 z / σ, 0) with hqz
  have hkp : ∀ c, IsProbabilityMeasure (k c) := fun c => by
    simp only [hk]; split_ifs <;> infer_instance
  have hqp : ∀ z, IsProbabilityMeasure (qz z) := fun z => by
    simp only [hqz]; split_ifs <;> infer_instance
  let ψc : candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ) → ℝ × ℝ := fun c q =>
    if q.1.1 = true then (q.2.1, q.2.2 - (x.1 c).2.2) else (0, 0)
  let ψ : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) → Site N → ℝ × ℝ := fun v z =>
    if h : z ∈ candSet N P c₀ then ψc ⟨z, h⟩ (v ⟨z, h⟩) else (0, 0)
  have hψc : ∀ c, Measurable (ψc c) := fun c =>
    Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const) (by fun_prop)
      measurable_const
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun z => ?_
    by_cases h : z ∈ candSet N P c₀
    · simp only [ψ, dite_eq_left h]
      exact (hψc _).comp (measurable_pi_apply _)
    · simp only [ψ, dite_eq_right h]
      exact measurable_const
  have hΦ : Measurable fun u : Site N → ℝ × ℝ =>
      ((fun z => w.1 z + (u z).2, fun z => σ * (u z).1) : (Site N → ℝ) × (Site N → ℝ)) := by
    fun_prop
  -- the cell parts are not moved
  have hae : ∀ᵐ v ∂Measure.pi k, ∀ c, (v c).1 = (x.1 c).1 := by
    rw [ae_all_iff]
    intro c
    have h1 : ∀ᵐ q ∂k c, q.1 = (x.1 c).1 := by
      have hS : MeasurableSet {q : (Bool × CellCoord Lc) × (ℝ × ℝ) | q.1 = (x.1 c).1} :=
        measurableSet_eq_fun measurable_fst measurable_const
      simp only [hk]
      split_ifs
      · exact (ae_map_iff measurable_prodMk_left.aemeasurable hS).2
          (Filter.Eventually.of_forall fun p => rfl)
      · exact (ae_dirac_iff hS).2 rfl
    exact (Measure.tendsto_eval_ae_ae (i := c)).eventually h1
  -- the exposed sample after the move, from the moved statuses
  have hEq : ∀ v, (∀ c, (v c).1 = (x.1 c).1) → exposedMap N Lc P c₀ σ (v, x.2) =
      ((fun z => w.1 z + (ψ v z).2, fun z => σ * (ψ v z).1) :
        (Site N → ℝ) × (Site N → ℝ)) := by
    intro v hv
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · rw [pass_exposed_pot c₀ σ hinj v x.1 x.2 hv z]
      by_cases hz : z ∈ candSet N P c₀
      · simp only [ψ, ψc, dite_eq_left hz, hv ⟨z, hz⟩]
        split_ifs <;> rfl
      · simp only [ψ, dite_eq_right hz]
        rfl
    · by_cases hz : z ∈ candSet N P c₀
      · rw [show z = ((⟨z, hz⟩ : candSet N P c₀) : Site N) from rfl,
          pass_exposed_str_cand c₀ σ (v, x.2) ⟨z, hz⟩]
        simp only [ψ, ψc, dite_eq_left hz]
        split_ifs <;> simp
      · rw [pass_exposed_str_off c₀ σ (v, x.2) hz]
        simp [ψ, hz]
  -- cellwise images
  have hcell : ∀ c : candSet N P c₀, (k c).map (ψc c) = qz c := by
    intro c
    have hwc : w.2 c = if (x.1 c).1.1 = true then σ * (x.1 c).2.1 else 0 :=
      pass_exposed_str_cand c₀ σ x c
    by_cases hm : (x.1 c).1.1 = true
    · simp only [hm, ↓reduceIte] at hwc
      by_cases hc : (c : Site N) ∈ B ∧ 0 < (x.1 c).2.1
      · have hk' : k c = (κ₀ (x.1 c).2).map (Prod.mk (x.1 c).1) := by
          simp only [hk, hc.1, hm, hc.2, and_self, ↓reduceIte]
        have hq' : qz c = κ₀ ((x.1 c).2.1, 0) := by
          simp only [hqz, hwc, hc.1, mul_pos hσ hc.2, and_self, ↓reduceIte]
          rw [mul_div_cancel_left₀ _ hσ.ne']
        rw [hk', hq', Measure.map_map (hψc c) measurable_prodMk_left]
        have : ψc c ∘ Prod.mk (x.1 c).1 = fun q => (q.1, q.2 - (x.1 c).2.2) := by
          funext q
          simp [ψc, hm]
        rw [this]
        conv_lhs => rw [show (x.1 c).2 = ((x.1 c).2.1, (x.1 c).2.2) from rfl, hκt]
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        conv_rhs => rw [← Measure.map_id (μ := κ₀ ((x.1 c).2.1, 0))]
        congr 1
        funext q
        simp
      · have hk' : k c = Measure.dirac (x.1 c) := by
          simp only [hk]
          rw [ite_eq_right]
          rintro ⟨h1, -, h3⟩
          exact hc ⟨h1, h3⟩
        have hq' : qz c = Measure.dirac ((x.1 c).2.1, 0) := by
          simp only [hqz, hwc]
          rw [ite_eq_right, mul_div_cancel_left₀ _ hσ.ne']
          rintro ⟨h1, h2⟩
          exact hc ⟨h1, (pos_iff_pos_of_mul_pos h2).1 hσ⟩
        rw [hk', hq', Measure.map_dirac' (hψc c)]
        simp [ψc, hm]
    · have hm' : (x.1 c).1.1 = false := by simpa using hm
      simp only [hm] at hwc
      have hk' : k c = Measure.dirac (x.1 c) := by
        simp only [hk, hm', Bool.false_eq_true, false_and, and_false, ↓reduceIte]
      have hq' : qz c = Measure.dirac (0, 0) := by
        simp [hqz, hwc]
      rw [hk', hq', Measure.map_dirac' (hψc c)]
      simp [ψc, hm']
  -- the image of the cell kernels is the site kernel
  have hmap : Measure.pi qz = (Measure.pi k).map ψ := by
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply hψ (MeasurableSet.univ_pi hS)]
    have hoff : ∀ z, z ∉ candSet N P c₀ → qz z = Measure.dirac (0, 0) := by
      intro z hz
      have h0 : w.2 z = 0 := pass_exposed_str_off c₀ σ x hz
      simp [hqz, h0]
    by_cases P0 : ∀ z, z ∉ candSet N P c₀ → ((0 : ℝ), (0 : ℝ)) ∈ S z
    · have hpre : ψ ⁻¹' Set.pi Set.univ S = Set.pi Set.univ fun c => ψc c ⁻¹' S c := by
        ext v
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro h c
          have := h c
          simpa [ψ, c.property] using this
        · intro h z
          by_cases hz : z ∈ candSet N P c₀
          · simpa [ψ, hz] using h ⟨z, hz⟩
          · simpa [ψ, hz] using P0 z hz
      rw [hpre, Measure.pi_pi,
        ← Fintype.prod_subtype_mul_prod_subtype (fun z => z ∈ candSet N P c₀)]
      have h1 : ∏ z : {z // ¬ z ∈ candSet N P c₀}, qz z (S z) = 1 := by
        refine Finset.prod_eq_one fun z _ => ?_
        rw [hoff z z.property, Measure.dirac_apply_of_mem (P0 z z.property)]
      rw [h1, mul_one]
      have hc : ∀ c : candSet N P c₀, k c (ψc c ⁻¹' S c) = qz c (S c) := fun c => by
        rw [← Measure.map_apply (hψc c) (hS c), hcell c]
      simp_rw [hc]
      convert rfl
    · push Not at P0
      obtain ⟨z₀, hz₀, h0⟩ := P0
      have hpre : ψ ⁻¹' Set.pi Set.univ S = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨z₀, by simpa [ψ, hz₀] using h0⟩
      rw [hpre, measure_empty]
      refine (Finset.prod_eq_zero (Finset.mem_univ z₀) ?_).symm
      rw [hoff z₀ hz₀, Measure.dirac_apply' _ (hS z₀), Set.indicator_of_notMem h0]
  rw [Measure.map_congr (g := fun v => ((fun z => w.1 z + (ψ v z).2,
      fun z => σ * (ψ v z).1) : (Site N → ℝ) × (Site N → ℝ))) (hae.mono hEq),
    show (fun v => ((fun z => w.1 z + (ψ v z).2, fun z => σ * (ψ v z).1) :
      (Site N → ℝ) × (Site N → ℝ))) =
      (fun u : Site N → ℝ × ℝ => ((fun z => w.1 z + (u z).2, fun z => σ * (u z).1) :
        (Site N → ℝ) × (Site N → ℝ))) ∘ ψ from rfl,
    ← Measure.map_map hΦ hψ, ← hmap]

/-- The exposed law under a sample kernel that moves the status of each marked cell of `B` of
positive relative strength by `κ₀` is the exposed law at the moved statuses. -/
private theorem pass_exposed_bind {Lc P : ℕ} (c₀ : Site N) (V : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hinj : Function.Injective fun p : candSet N P c₀ × CellSlot Lc =>
      cellEmb N (p.1 : Site N) (slotPlane Lc p.2))
    (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (κ₀ : ℝ × ℝ → Measure (ℝ × ℝ)) (hκm : Measurable κ₀) [∀ p, IsProbabilityMeasure (κ₀ p)]
    (hκt : ∀ t d, κ₀ (t, d) = (κ₀ (t, 0)).map (fun q => (q.1, q.2 + d)))
    (B : Finset (Site N)) (st st' : Site N → Measure (ℝ × ℝ))
    [∀ c, IsProbabilityMeasure (st c)] (hpos : ∀ c ∈ B, ∀ᵐ p ∂st c, 0 < p.1)
    (hst : ∀ c, st' c = if c ∈ B then (st c).bind κ₀ else st c) :
    (exposedLaw N Lc P c₀ V σ μ st).bind (fun w => (Measure.pi fun z : Site N =>
        if z ∈ B ∧ 0 < w.2 z then κ₀ (w.2 z / σ, 0) else Measure.dirac (w.2 z / σ, 0)).map
      (fun u => (fun z => w.1 z + (u z).2, fun z => σ * (u z).1))) =
    exposedLaw N Lc P c₀ V σ μ st' := by
  classical
  have hE := exposedMap_measurable N Lc P c₀ σ
  let kc : candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ) →
      Measure ((Bool × CellCoord Lc) × (ℝ × ℝ)) := fun c q =>
    if (c : Site N) ∈ B ∧ q.1.1 = true ∧ 0 < q.2.1 then (κ₀ q.2).map (Prod.mk q.1)
    else Measure.dirac q
  have hkc : ∀ c, Measurable (kc c) := fun c => by
    have hset : MeasurableSet {q : (Bool × CellCoord Lc) × (ℝ × ℝ) |
        (c : Site N) ∈ B ∧ q.1.1 = true ∧ 0 < q.2.1} :=
      (MeasurableSet.const _).inter ((measurableSet_eq_fun measurable_fst.fst
        measurable_const).inter (measurableSet_lt measurable_const measurable_snd.fst))
    exact Measurable.ite hset (pass_measurable_map_kernel
      (fun q : (Bool × CellCoord Lc) × (ℝ × ℝ) => κ₀ q.2) (hκm.comp measurable_snd)
      (g := fun x => (x.1.1, x.2)) (by fun_prop)) Measure.measurable_dirac
  have hkcp : ∀ c q, IsProbabilityMeasure (kc c q) := fun c q => by
    simp only [kc]; split_ifs <;> infer_instance
  let Kp : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) →
      Measure (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) := fun v =>
    Measure.pi fun c => kc c (v c)
  have hKp : Measurable Kp :=
    pass_measurable_pi (fun c (v : candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) =>
      kc c (v c)) fun c => (hkc c).comp (measurable_pi_apply c)
  have hKpp : ∀ v, IsProbabilityMeasure (Kp v) := fun v => by
    simp only [Kp]; infer_instance
  let qz : Sample N → Site N → Measure (ℝ × ℝ) := fun w z =>
    if z ∈ B ∧ 0 < w.2 z then κ₀ (w.2 z / σ, 0) else Measure.dirac (w.2 z / σ, 0)
  have hqz : ∀ z, Measurable fun w : Sample N => qz w z := fun z => by
    have hset : MeasurableSet {w : Sample N | z ∈ B ∧ 0 < w.2 z} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const
        ((measurable_pi_apply z).comp measurable_snd))
    exact Measurable.ite hset (hκm.comp (by fun_prop)) (Measure.measurable_dirac.comp
      (by fun_prop))
  have hqzp : ∀ w z, IsProbabilityMeasure (qz w z) := fun w z => by
    simp only [qz]; split_ifs <;> infer_instance
  have hK : Measurable fun w : Sample N => (Measure.pi (qz w)).map
      (fun u => ((fun z => w.1 z + (u z).2, fun z => σ * (u z).1) : Sample N)) :=
    pass_measurable_map_kernel (fun w => Measure.pi (qz w))
      (pass_measurable_pi (fun z w => qz w z) hqz)
      (g := fun x : Sample N × (Site N → ℝ × ℝ) =>
        ((fun z => x.1.1 z + (x.2 z).2, fun z => σ * (x.2 z).1) : Sample N)) (by fun_prop)
  have hcs : ∀ c : candSet N P c₀, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcb : ∀ c : candSet N P c₀, (cellStateLaw μ (st c)).bind (kc c) =
      cellStateLaw μ (st' c) := fun c => by
    rw [hst c]
    exact pass_cell_bind μ κ₀ hκm ((c : Site N) ∈ B) (st c) (hpos c)
  have hcbs : ∀ c : candSet N P c₀, SigmaFinite ((cellStateLaw μ (st c)).bind (kc c)) :=
    fun c => by
      rw [hcb c]
      have : IsProbabilityMeasure (st' c) := by
        rw [hst c]
        split_ifs
        · let K' : Kernel (ℝ × ℝ) (ℝ × ℝ) := ⟨κ₀, hκm⟩
          have : IsMarkovKernel K' := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (κ₀ q))⟩
          exact inferInstanceAs (IsProbabilityMeasure (K' ∘ₘ st c))
        · infer_instance
      unfold cellStateLaw; infer_instance
  unfold exposedLaw
  change Measure.bind (Measure.map (exposedMap N Lc P c₀ σ)
    ((Measure.pi fun c : candSet N P c₀ => cellStateLaw μ (st c)).prod
      (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal V⁻¹))))
      (fun w => (Measure.pi (qz w)).map
        (fun u => ((fun z => w.1 z + (u z).2, fun z => σ * (u z).1) : Sample N))) = _
  rw [Measure.bind_map hE.aemeasurable hK.aemeasurable]
  have hpt : (fun x => (Measure.pi (qz (exposedMap N Lc P c₀ σ x))).map
      (fun u => ((fun z => (exposedMap N Lc P c₀ σ x).1 z + (u z).2,
        fun z => σ * (u z).1) : Sample N))) =
      fun x => ((Kp x.1).map fun v => (v, x.2)).map (exposedMap N Lc P c₀ σ) := by
    funext x
    rw [pass_sample_cells c₀ hσ hinj κ₀ hκt B x, Measure.map_map hE (by fun_prop)]
    rfl
  have hΨ : Measurable fun x : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) ×
      (Site N → ℝ) => (Kp x.1).map fun v => (v, x.2) :=
    pass_measurable_map_kernel (fun x : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) ×
      (Site N → ℝ) => Kp x.1) (hKp.comp measurable_fst)
      (g := fun y : ((candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ)) ×
        (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) => (y.2, y.1.2)) (by fun_prop)
  rw [hpt, ← Measure.map_bind hΨ.aemeasurable hE.aemeasurable,
    pass_prod_bind_fst _ _ Kp hKp, pass_pi_bind _ kc hkc]
  simp_rw [hcb]

end Placement

/-! ### The status kernels on the grid of statuses -/

section StatusKernels

/-- All ordinary copies have the law of copy `0`. -/
private theorem pass_copyLaw_eq (χ : ℝ → ℝ) (Astar σ τ : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    copyLaw χ Astar σ τ n k = copyLaw χ Astar σ τ n 0 := by
  unfold copyLaw copyStrengths
  simp [k.isLt, show 0 < n by omega]

/-- `passOpen` recovers the number `n - a` of open copies at the status with `a` closed copies. -/
private theorem pass_passOpen_grid {τ : ℝ} (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {a : ℕ}
    (ha : a ≤ n) : passOpen τ n (τ + (1 - τ) / n * ((n : ℝ) - a)) = n - a := by
  unfold passOpen
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 1 - τ := by linarith
  have e : (τ + (1 - τ) / n * ((n : ℝ) - a) - τ) * n / (1 - τ) = ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha]
    field_simp
    ring
  rw [e, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- The status law at time `u`, by closed sets: the closed set `A` has relative strength
`τ + (1 - τ)(n - |A|)/n` and used shift the sum of `|A|` independent shifts. -/
private theorem pass_clockStatus_eq (χ : ℝ → ℝ) (Astar σ τ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    [IsProbabilityMeasure (copyLaw χ Astar σ τ n 0)] (u : ℝ) :
    clockStatus χ Astar σ τ n u = ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) •
      (pass_sumLaw (copyLaw χ Astar σ τ n 0) A.card).map
        (fun d => (τ + (1 - τ) / n * ((n : ℝ) - A.card), d)) := by
  unfold clockStatus
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  have hcl : (fun k : Fin n => copyLaw χ Astar σ τ n k) = fun _ => copyLaw χ Astar σ τ n 0 :=
    funext (pass_copyLaw_eq χ Astar σ τ hn)
  rw [hcl, ← pass_stateLaw_sum, Measure.map_map (by fun_prop)
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)]
  rfl

/-- A sum over closed sets of terms depending on the size only, grouped by size. -/
private theorem pass_group_card {E : Type*} [AddCommMonoid E] [Module ℝ≥0∞ E] (n : ℕ)
    (w : ℕ → ℝ) (L : ℕ → E) :
    ∑ A : Finset (Fin n), ENNReal.ofReal (w A.card) • L A.card =
      ∑ c ∈ Finset.range (n + 1), ENNReal.ofReal (n.choose c * w c) • L c := by
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := fun c =>
    ENNReal.ofReal (w c) • L c)]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- Reindexing the survivors `j` of a pass by the closed count `c = n - j`. -/
private theorem pass_reindex {E : Type*} [AddCommMonoid E] [Module ℝ≥0∞ E] {n a : ℕ}
    (ha : a ≤ n) (f : ℕ → ℝ) (L : ℕ → E) :
    ∑ j ∈ Finset.range (n - a + 1), ENNReal.ofReal (f j) • L (n - j) =
      ∑ c ∈ Finset.range (n + 1), ENNReal.ofReal (if a ≤ c then f (n - c) else 0) • L c := by
  have h0 : ∀ c ∈ Finset.range (n + 1), ENNReal.ofReal (if a ≤ c then f (n - c) else 0) • L c =
      if a ≤ c then ENNReal.ofReal (f (n - c)) • L c else 0 := by
    intro c _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h0, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j => n - j) (fun c => n - c) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
    omega
  · intro c hc
    simp only [Finset.mem_range, Finset.mem_filter] at hc ⊢
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    rw [show n - (n - j) = j by omega]

/-- `passKernel` with the sums of the closing shifts written as `pass_sumLaw`. -/
private theorem pass_passKernel_eq (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ) (p : ℝ × ℝ) :
    passKernel χ Astar σ τ n s p = ∑ j ∈ Finset.range (passOpen τ n p.1 + 1),
      ENNReal.ofReal (((passOpen τ n p.1).choose j : ℝ) * Real.exp (-s) ^ j *
        (1 - Real.exp (-s)) ^ (passOpen τ n p.1 - j)) •
      (pass_sumLaw (copyLaw χ Astar σ τ n 0) (passOpen τ n p.1 - j)).map
        (fun z => (τ + (1 - τ) / n * j, p.2 + z)) := by
  unfold passKernel pass_sumLaw
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_map (by fun_prop) (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)]
  rfl

/-- The pass kernel is measurable in the status. -/
private theorem pass_passKernel_measurable (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ) :
    Measurable (passKernel χ Astar σ τ n s) := by
  set ν := copyLaw χ Astar σ τ n 0
  have : IsFiniteMeasure ν := pass_shiftLaw_finite _ _ _
  let F : ℝ × ℕ → Measure (ℝ × ℝ) := fun q => ∑ j ∈ Finset.range (q.2 + 1),
      ENNReal.ofReal ((q.2.choose j : ℝ) * Real.exp (-s) ^ j * (1 - Real.exp (-s)) ^ (q.2 - j)) •
      (pass_sumLaw ν (q.2 - j)).map (fun z => (τ + (1 - τ) / n * j, q.1 + z))
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    refine pass_measurable_sum_smul (Finset.range (k + 1)) (fun j => ENNReal.ofReal
      ((k.choose j : ℝ) * Real.exp (-s) ^ j * (1 - Real.exp (-s)) ^ (k - j))) fun j => ?_
    have := pass_sum_finite ν (k - j)
    exact pass_measurable_map (pass_sumLaw ν (k - j)) (g := fun q : ℝ × ℝ => (τ + (1 - τ) / n * j,
        q.1 + q.2)) (by fun_prop)
  have hO : Measurable fun t : ℝ => passOpen τ n t := by
    unfold passOpen
    exact Measurable.nat_floor (by fun_prop)
  have : passKernel χ Astar σ τ n s = F ∘ fun p => (p.2, passOpen τ n p.1) := by
    funext p
    exact pass_passKernel_eq χ Astar σ τ n s p
  rw [this]
  exact hF.comp (measurable_snd.prodMk (hO.comp measurable_fst))

/-- The pass kernel at a status with `a` closed copies: `j` survivors with binomial weights,
and `n - a - j` new shifts added. -/
private theorem pass_passKernel_grid (χ : ℝ → ℝ) (Astar σ : ℝ) {τ : ℝ} (hτ1 : τ < 1) {n : ℕ}
    (hn : 1 ≤ n) (s : ℝ) {a : ℕ} (ha : a ≤ n) (d : ℝ) :
    passKernel χ Astar σ τ n s (τ + (1 - τ) / n * ((n : ℝ) - a), d) =
      ∑ j ∈ Finset.range (n - a + 1),
        ENNReal.ofReal (((n - a).choose j : ℝ) * Real.exp (-s) ^ j *
          (1 - Real.exp (-s)) ^ (n - a - j)) •
        (pass_sumLaw (copyLaw χ Astar σ τ n 0) (n - a - j)).map
          (fun z => (τ + (1 - τ) / n * j, d + z)) := by
  rw [pass_passKernel_eq]
  simp only [pass_passOpen_grid hτ1 hn ha]

/-- One status class bound with the pass kernel. -/
private theorem pass_class_bind (χ : ℝ → ℝ) (Astar σ : ℝ) {τ : ℝ} (hτ1 : τ < 1) {n : ℕ}
    (hn : 1 ≤ n) [IsProbabilityMeasure (copyLaw χ Astar σ τ n 0)] (s : ℝ) {a : ℕ}
    (ha : a ≤ n) :
    ((pass_sumLaw (copyLaw χ Astar σ τ n 0) a).map
        (fun d => (τ + (1 - τ) / n * ((n : ℝ) - a), d))).bind (passKernel χ Astar σ τ n s) =
      ∑ j ∈ Finset.range (n - a + 1),
        ENNReal.ofReal (((n - a).choose j : ℝ) * Real.exp (-s) ^ j *
          (1 - Real.exp (-s)) ^ (n - a - j)) •
        (pass_sumLaw (copyLaw χ Astar σ τ n 0) (n - j)).map
          (fun d => (τ + (1 - τ) / n * ((n : ℝ) - (n - j : ℕ)), d)) := by
  set ν := copyLaw χ Astar σ τ n 0
  have := pass_sum_prob ν a
  have hK := pass_passKernel_measurable χ Astar σ τ n s
  rw [Measure.bind_map (by fun_prop) hK.aemeasurable]
  simp_rw [pass_passKernel_grid χ Astar σ hτ1 hn s ha]
  rw [pass_bind_sum_smul _ _ _ fun j => by
    have := pass_sum_prob ν (n - a - j)
    exact pass_measurable_map (pass_sumLaw ν (n - a - j))
      (g := fun q : ℝ × ℝ => (τ + (1 - τ) / n * j, q.1 + q.2)) (by fun_prop)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n - a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have := pass_sum_prob ν (n - a - j)
  rw [pass_bind_translate (pass_sumLaw ν a) (pass_sumLaw ν (n - a - j))
    (g := fun z => (τ + (1 - τ) / n * j, z)) (by fun_prop), pass_sum_conv,
    show a + (n - a - j) = n - j by omega]
  congr 3
  rw [Nat.cast_sub (by omega : j ≤ n)]
  funext z
  congr 1
  ring

/-- The closure kernel is measurable in the status. -/
private theorem pass_closeKernel_measurable (piece : ℝ → Measure ℝ)
    [∀ b, SigmaFinite (piece b)] (σ τ : ℝ) (n : ℕ) :
    Measurable (closeKernel piece σ τ n) := by
  let F : ℝ × ℕ → Measure (ℝ × ℝ) := fun q =>
    ((Measure.pi fun _ : Fin q.2 => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))).map fun y => ((0 : ℝ), q.1 + (∑ k, y.1 k) + y.2)
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact pass_measurable_map ((Measure.pi fun _ : Fin k => piece (copyStrengths σ τ n 0)).prod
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

/-- The closure kernel at a status with `a` closed copies: the `n - a` open copies and the
residual piece add independent shifts. -/
private theorem pass_closeKernel_grid (χ : ℝ → ℝ) (Astar σ : ℝ) {τ : ℝ} (hτ1 : τ < 1) {n : ℕ}
    (hn : 1 ≤ n) [IsFiniteMeasure (copyLaw χ Astar σ τ n 0)]
    [IsFiniteMeasure (copyLaw χ Astar σ τ n n)] {a : ℕ} (ha : a ≤ n) (d : ℝ) :
    closeKernel (pieceTrunc χ Astar) σ τ n (τ + (1 - τ) / n * ((n : ℝ) - a), d) =
      (pass_sumLaw (copyLaw χ Astar σ τ n 0) (n - a) ∗ copyLaw χ Astar σ τ n n).map
        (fun z => ((0 : ℝ), d + z)) := by
  unfold closeKernel
  rw [pass_passOpen_grid hτ1 hn ha]
  change ((Measure.pi fun _ : Fin (n - a) => copyLaw χ Astar σ τ n 0).prod
      (copyLaw χ Astar σ τ n n)).map (fun y => ((0 : ℝ), d + (∑ k, y.1 k) + y.2)) = _
  rw [Measure.conv, pass_sumLaw, ← Measure.map_id (μ := copyLaw χ Astar σ τ n n),
    Measure.map_prod_map _ _ (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
      measurable_id, Measure.map_id, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  congr 1
  ring

/-- The sum of the shifts of all `n + 1` pieces. -/
private theorem pass_complete_sum (χ : ℝ → ℝ) (Astar σ τ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    [∀ k, IsProbabilityMeasure (copyLaw χ Astar σ τ n k)] :
    (Measure.pi fun k : Fin (n + 1) => copyLaw χ Astar σ τ n k).map (fun y => ∑ k, y k) =
      pass_sumLaw (copyLaw χ Astar σ τ n 0) n ∗ copyLaw χ Astar σ τ n n := by
  have := pass_sum_prob (copyLaw χ Astar σ τ n 0) n
  refine Measure.ext_of_charFun ?_
  funext t
  rw [charFun_conv, pass_charFun_pi, pass_sumLaw, pass_charFun_pi, Finset.prod_apply,
    Fin.prod_univ_castSucc, Finset.prod_apply, Fin.val_last]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.val_castSucc, pass_copyLaw_eq χ Astar σ τ hn k]

/-- The relative strength of a status at any clock time is at least `τ`. -/
private theorem pass_clockStatus_ge (χ : ℝ → ℝ) (Astar σ : ℝ) {τ : ℝ} (hτ1 : τ < 1) (n : ℕ)
    (u : ℝ) : ∀ᵐ p ∂clockStatus χ Astar σ τ n u, τ ≤ p.1 := by
  rw [ae_iff]
  have hS : MeasurableSet {p : ℝ × ℝ | ¬ τ ≤ p.1} :=
    (measurableSet_le measurable_const measurable_fst).compl
  unfold clockStatus
  rw [_root_.sum_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [smul_apply, Measure.map_apply (by fun_prop) hS, smul_eq_mul]
  have hA : (A.card : ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ A)
  have hpre : ((fun y : Fin n → ℝ => (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k)) ⁻¹'
      {p : ℝ × ℝ | ¬ τ ≤ p.1}) = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le, Set.mem_empty_iff_false, iff_false,
      not_lt]
    have : 0 ≤ (1 - τ) / n * ((n : ℝ) - A.card) :=
      mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
    linarith
  rw [hpre, measure_empty, mul_zero]

/-- The completed status is a probability measure for a positive cutoff. -/
private theorem pass_completeStatus_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hA : 0 < Astar) (σ τ : ℝ) (n : ℕ) : IsProbabilityMeasure (completeStatus χ Astar σ τ n) := by
  have : ∀ k, IsProbabilityMeasure (copyLaw χ Astar σ τ n k) := fun k =>
    pass_shiftLaw_prob hχ hA _
  unfold completeStatus
  infer_instance

/-- The completed status has relative strength `0`. -/
private theorem pass_completeStatus_fst (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) :
    ∀ᵐ p ∂completeStatus χ Astar σ τ n, p.1 = 0 := by
  rw [ae_iff]
  have hS : MeasurableSet {p : ℝ × ℝ | ¬ p.1 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  unfold completeStatus
  rw [Measure.map_apply (by fun_prop) hS]
  simp

/-- The stage statuses are probability measures with nonnegative relative strength. -/
private theorem pass_stageStatus_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    {τ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) {s : ℝ} (hs : 0 ≤ s) (c : Site N) :
    IsProbabilityMeasure (stageStatus χ M τ T n A B s c) ∧
      ∀ᵐ p ∂stageStatus χ M τ T n A B s c, 0 ≤ p.1 := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  unfold stageStatus
  split_ifs
  · exact ⟨(clockStatus_mean hχ hA hσ hτ0 hτ1 hn hT).1,
      (pass_clockStatus_ge χ _ _ hτ1 n T).mono fun p hp => hτ0.trans hp⟩
  · exact ⟨(clockStatus_mean hχ hA hσ hτ0 hτ1 hn (by linarith)).1,
      (pass_clockStatus_ge χ _ _ hτ1 n (T + s)).mono fun p hp => hτ0.trans hp⟩
  · exact ⟨pass_completeStatus_prob hχ hA _ _ n,
      (pass_completeStatus_fst χ _ _ _ n).mono fun p hp => hp.symm ▸ le_rfl⟩

/-- A pass of length `s ≥ 0` is a probability kernel. -/
private theorem pass_passKernel_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hA : 0 < Astar) (σ τ : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℝ) :
    IsProbabilityMeasure (passKernel χ Astar σ τ n s p) := by
  have : IsProbabilityMeasure (copyLaw χ Astar σ τ n 0) := pass_shiftLaw_prob hχ hA _
  have hx0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hx1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor
  rw [pass_passKernel_eq]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  have hp : ∀ j, ((pass_sumLaw (copyLaw χ Astar σ τ n 0) (passOpen τ n p.1 - j)).map
      (fun z => (τ + (1 - τ) / n * j, p.2 + z))) Set.univ = 1 := fun j => by
    have := pass_sum_prob (copyLaw χ Astar σ τ n 0) (passOpen τ n p.1 - j)
    exact measure_univ
  simp only [hp, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hx0 _)) (pow_nonneg (by linarith) _), ENNReal.ofReal_eq_one]
  have h := add_pow (Real.exp (-s)) (1 - Real.exp (-s)) (passOpen τ n p.1)
  rw [show Real.exp (-s) + (1 - Real.exp (-s)) = 1 by ring, one_pow] at h
  exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm

/-- A pass commutes with translation of the used shift. -/
private theorem pass_passKernel_shift (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s t d : ℝ) :
    passKernel χ Astar σ τ n s (t, d) =
      (passKernel χ Astar σ τ n s (t, 0)).map (fun q => (q.1, q.2 + d)) := by
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS, pass_passKernel_eq, pass_passKernel_eq]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Measure.map_apply (by fun_prop) hS, Measure.map_apply (by fun_prop)
    ((by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, q.2 + d)) hS)]
  congr 1
  ext z
  simp [add_comm]

/-- The terminal closure with the truncated laws is a probability kernel. -/
private theorem pass_closeKernel_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hA : 0 < Astar) (σ τ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    IsProbabilityMeasure (closeKernel (pieceTrunc χ Astar) σ τ n p) := by
  have : ∀ b, IsProbabilityMeasure (pieceTrunc χ Astar b) := fun b => pass_shiftLaw_prob hχ hA _
  unfold closeKernel
  infer_instance

/-- The terminal closure commutes with translation of the used shift. -/
private theorem pass_closeKernel_shift (piece : ℝ → Measure ℝ) (σ τ : ℝ) (n : ℕ) (t d : ℝ) :
    closeKernel piece σ τ n (t, d) =
      (closeKernel piece σ τ n (t, 0)).map (fun q => (q.1, q.2 + d)) := by
  unfold closeKernel
  dsimp only
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  ring

end StatusKernels

/-! ### The stage statuses as a mixture of frozen statuses -/

section Frozen

variable {N : ℕ} [NeZero N]

/-- The clock weights at time `u ≥ 0` sum to `1`. -/
private theorem pass_weight_sum {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) = 1 := by
  have hw : ∀ A : Finset (Fin n), 0 ≤ clockWeight n u A := fun A => by
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    unfold clockWeight
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : ∑ A : Finset (Fin n), clockWeight n u A = 1 := by
    have := Fin.sum_pow_mul_eq_add_pow (n := n) (1 - Real.exp (-u)) (Real.exp (-u))
    simpa [clockWeight] using this
  rw [← ENNReal.ofReal_sum_of_nonneg fun A _ => hw A, hsum, ENNReal.ofReal_one]

/-- Under `ν^A` the open coordinates vanish. -/
private theorem pass_stateLaw_ae {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (A : Finset (Fin n)) : ∀ᵐ y ∂stateLaw (fun _ => ν) A, ∀ k, k ∉ A → y k = 0 := by
  have : ∀ k, SigmaFinite (if k ∈ A then ν else Measure.dirac (0 : ℝ)) := fun k => by
    split_ifs <;> infer_instance
  rw [ae_all_iff]
  intro k
  by_cases hk : k ∈ A
  · exact Filter.Eventually.of_forall fun _ h => absurd hk h
  · have h1 : ∀ᵐ x ∂(if k ∈ A then ν else Measure.dirac (0 : ℝ)), x = 0 := by
      simp only [hk, ↓reduceIte]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact ((Measure.tendsto_eval_ae_ae (i := k)).eventually h1).mono fun _ h _ => h

omit [NeZero N] in
/-- The statuses are finite measures. -/
private theorem pass_stageStatus_finite (χ : ℝ → ℝ) (M τ T : ℝ) (n : ℕ)
    (A B : Finset (Site N)) (s : ℝ) (c : Site N) :
    IsFiniteMeasure (stageStatus χ M τ T n A B s c) := by
  have hν : ∀ k, IsFiniteMeasure (copyLaw χ (shiftCut M) (markProb M) τ n k) := fun k =>
    pass_shiftLaw_finite _ _ _
  have hcl : ∀ u, IsFiniteMeasure (clockStatus χ (shiftCut M) (markProb M) τ n u) := by
    intro u
    have hst : ∀ A₀ : Finset (Fin n), IsFiniteMeasure
        (stateLaw (fun k : Fin n => copyLaw χ (shiftCut M) (markProb M) τ n k) A₀) := by
      intro A₀
      unfold stateLaw
      have : ∀ a : Fin n, IsFiniteMeasure (if a ∈ A₀ then
          copyLaw χ (shiftCut M) (markProb M) τ n a else Measure.dirac (0 : ℝ)) := by
        intro a
        split_ifs <;> infer_instance
      infer_instance
    unfold clockStatus
    have : ∀ A₀ : Finset (Fin n), IsFiniteMeasure (ENNReal.ofReal (clockWeight n u A₀) •
        (stateLaw (fun k : Fin n => copyLaw χ (shiftCut M) (markProb M) τ n k) A₀).map
          fun y => (τ + (1 - τ) / n * ((n : ℝ) - A₀.card), ∑ k, y k)) := fun A₀ => by
      have := hst A₀
      exact ⟨by
        simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    infer_instance
  unfold stageStatus completeStatus
  split_ifs
  · exact hcl T
  · exact hcl (T + s)
  · infer_instance

omit [NeZero N] in
/-- The frozen statuses of the cells of `B`. -/
private theorem pass_stageFrozen_mem (χ : ℝ → ℝ) (M τ T : ℝ) {n m : ℕ}
    (A B : Finset (Site N)) (e : B × Fin n ≃ Fin m) (A' : Finset (Fin m)) (y : Fin m → ℝ)
    (b : B) :
    stageFrozen χ M τ T n m A B e A' y b = Measure.dirac
      (τ + (1 - τ) / n * ((n : ℝ) - (Finset.univ.filter fun k => e (b, k) ∈ A').card),
        ∑ k, if k ∈ Finset.univ.filter (fun k => e (b, k) ∈ A') then y (e (b, k)) else 0) := by
  simp [stageFrozen, b.property]

omit [NeZero N] in
/-- The frozen statuses off `B`. -/
private theorem pass_stageFrozen_off (χ : ℝ → ℝ) (M τ T : ℝ) {n m : ℕ}
    (A B : Finset (Site N)) (e : B × Fin n ≃ Fin m) (A' : Finset (Fin m)) (y : Fin m → ℝ)
    (s : ℝ) {c : Site N} (hc : c ∉ B) :
    stageFrozen χ M τ T n m A B e A' y c = stageStatus χ M τ T n A B s c := by
  simp [stageFrozen, stageStatus, hc]

/-- The cells at the frozen statuses form a measurable kernel. -/
private theorem pass_frozen_measurable {Lc P : ℕ} (c₀ : Site N) (μ : Measure (Bool × CellCoord Lc))
    [IsFiniteMeasure μ] (χ : ℝ → ℝ) (M τ T : ℝ) {n m : ℕ} (A B : Finset (Site N))
    (e : B × Fin n ≃ Fin m) (A' : Finset (Fin m)) :
    Measurable fun y : Fin m → ℝ => Measure.pi fun c : candSet N P c₀ =>
      cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c) := by
  have hf : ∀ (c : candSet N P c₀) (y : Fin m → ℝ),
      IsFiniteMeasure (cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) := by
    intro c y
    have : IsFiniteMeasure (stageFrozen χ M τ T n m A B e A' y c) := by
      unfold stageFrozen
      split_ifs
      · infer_instance
      · exact pass_stageStatus_finite _ _ _ _ _ _ _ _ _
    exact pass_cell_finite μ _
  refine pass_measurable_pi (fun (c : candSet N P c₀) (y : Fin m → ℝ) =>
    cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) fun c => ?_
  by_cases h : (c : Site N) ∈ B
  · have : (fun y => cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) = fun y =>
        cellStateLaw μ (Measure.dirac
          (τ + (1 - τ) / n * ((n : ℝ) - (Finset.univ.filter fun k =>
              e (⟨c, h⟩, k) ∈ A').card),
            ∑ k, if k ∈ Finset.univ.filter (fun k => e (⟨c, h⟩, k) ∈ A') then
              y (e (⟨c, h⟩, k)) else 0)) := by
      funext y
      rw [← pass_stageFrozen_mem χ M τ T A B e A' y ⟨c, h⟩]
    rw [this]
    refine (pass_cell_measurable μ).comp (measurable_const.prodMk ?_)
    refine Finset.measurable_sum _ fun k _ => ?_
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  · simp_rw [pass_stageFrozen_off χ M τ T A B e A' _ 0 h]
    exact measurable_const

/-- The cells at the stage statuses are the mixture over the closed sets `A'` and the shifts `y`
of the cells at the frozen statuses (§46.1.2, proof of Lemma 28). -/
private theorem pass_stage_core {Lc P : ℕ} (c₀ : Site N) (μ : Measure (Bool × CellCoord Lc))
    [IsFiniteMeasure μ] {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) {τ T : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (A B : Finset (Site N))
    (hAB : Disjoint A B) {m : ℕ} (e : B × Fin n ≃ Fin m) {s : ℝ} (hu : 0 ≤ T + s) :
    Measure.pi (fun c : candSet N P c₀ => cellStateLaw μ (stageStatus χ M τ T n A B s c)) =
      ∑ A' : Finset (Fin m), ENNReal.ofReal (clockWeight m (T + s) A') •
        (stateLaw (fun _ => copyLaw χ (shiftCut M) (markProb M) τ n 0) A').bind
          (fun y => Measure.pi fun c : candSet N P c₀ =>
            cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) := by
  classical
  set ν := copyLaw χ (shiftCut M) (markProb M) τ n 0 with hν
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hνp : IsProbabilityMeasure ν := pass_shiftLaw_prob hχ hA _
  have hcf : ∀ c : candSet N P c₀,
      IsFiniteMeasure (cellStateLaw μ (stageStatus χ M τ T n A B s c)) := fun c => by
    have := pass_stageStatus_finite χ M τ T n A B s c
    exact pass_cell_finite μ _
  have hnA : ∀ b : Site N, b ∈ B → b ∉ A := fun b hb hbA => Finset.disjoint_left.1 hAB hbA hb
  set t : Finset (Fin n) → ℝ := fun A₀ => τ + (1 - τ) / n * ((n : ℝ) - A₀.card) with ht
  refine Measure.pi_eq fun S hS => ?_
  let H : B → Finset (Fin n) → (Fin n → ℝ) → ℝ≥0∞ := fun b A₀ z =>
    if h : (b : Site N) ∈ candSet N P c₀ then
      cellStateLaw μ (Measure.dirac (t A₀, ∑ k, if k ∈ A₀ then z k else 0)) (S ⟨b, h⟩)
    else 1
  have hH : ∀ b A₀, Measurable (H b A₀) := by
    intro b A₀
    by_cases h : (b : Site N) ∈ candSet N P c₀
    · simp only [H, h, dite_true]
      refine (pass_cell_dirac_measurable μ (hS _)).comp (measurable_const.prodMk ?_)
      refine Finset.measurable_sum _ fun k _ => ?_
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
    · simp only [H, h, dite_false]
      exact measurable_const
  set K0 : ℝ≥0∞ := ∏ c : candSet N P c₀, if (c : Site N) ∈ B then 1 else
    cellStateLaw μ (stageStatus χ M τ T n A B s c) (S c) with hK0
  -- the integrand at frozen statuses
  have hint : ∀ (A' : Finset (Fin m)) (y : Fin m → ℝ),
      ∏ c : candSet N P c₀, cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c) (S c) =
        K0 * ∏ b : B, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k))) := by
    intro A' y
    rw [pass_prod_split (candSet N P c₀) B]
    congr 1
    · refine Finset.prod_congr rfl fun c _ => ?_
      by_cases h : (c : Site N) ∈ B
      · simp [h]
      · simp only [h, ite_false]
        rw [pass_stageFrozen_off χ M τ T A B e A' y s h]
    · refine Finset.prod_congr rfl fun b _ => ?_
      by_cases h : (b : Site N) ∈ candSet N P c₀
      · simp only [H, h, dite_true]
        rw [show stageFrozen χ M τ T n m A B e A' y (⟨(b : Site N), h⟩ : candSet N P c₀) =
          stageFrozen χ M τ T n m A B e A' y b from rfl, pass_stageFrozen_mem]
      · simp [H, h]
  -- the closed blocks
  have hblock : ∀ b : B, ∑ A₀ : Finset (Fin n), ENNReal.ofReal (clockWeight n (T + s) A₀) *
      ∫⁻ z, H b A₀ z ∂stateLaw (fun _ => ν) A₀ =
        if h : (b : Site N) ∈ candSet N P c₀ then
          cellStateLaw μ (stageStatus χ M τ T n A B s b) (S ⟨b, h⟩) else 1 := by
    intro b
    by_cases h : (b : Site N) ∈ candSet N P c₀
    · simp only [h, dite_true]
      have hst : stageStatus χ M τ T n A B s b =
          clockStatus χ (shiftCut M) (markProb M) τ n (T + s) := by
        simp [stageStatus, hnA b b.property, b.property]
      have hcp := (clockStatus_mean hχ hA hσ hτ0.le hτ1 hn hu).1
      rw [hst, pass_cell_lintegral μ _ (hS _)]
      unfold clockStatus
      rw [lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun A₀ _ => ?_
      rw [lintegral_smul_measure, lintegral_map (pass_cell_dirac_measurable μ (hS _))
        (by fun_prop)]
      congr 1
      have hlaw : stateLaw (fun k : Fin n => copyLaw χ (shiftCut M) (markProb M) τ n k) A₀ =
          stateLaw (fun _ => ν) A₀ := by
        unfold stateLaw
        congr 1
        funext k
        dsimp only
        rw [pass_copyLaw_eq χ _ _ _ hn k]
      rw [hlaw]
      refine lintegral_congr_ae ((pass_stateLaw_ae ν A₀).mono fun z hz => ?_)
      simp only [H, h, dite_true]
      have hp : (t A₀, ∑ k, if k ∈ A₀ then z k else 0) =
          (τ + (1 - τ) / n * ((n : ℝ) - A₀.card), ∑ k, z k) :=
        Prod.ext rfl (by
          dsimp only
          exact Finset.sum_congr rfl fun k _ => by
            split_ifs with hk
            · rfl
            · exact (hz k hk).symm)
      rw [hp]
    · simp only [H, h, dite_false, lintegral_const, measure_univ, mul_one]
      exact pass_weight_sum hu
  -- assemble
  have hKm := pass_frozen_measurable (P := P) c₀ μ χ M τ T A B e
  have hbox : MeasurableSet (Set.pi Set.univ S) := MeasurableSet.univ_pi hS
  rw [_root_.sum_apply]
  have hsm : ∀ A' : Finset (Fin m), (ENNReal.ofReal (clockWeight m (T + s) A') •
      (stateLaw (fun _ => ν) A').bind (fun y => Measure.pi fun c : candSet N P c₀ =>
        cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c))) (Set.pi Set.univ S) =
      ENNReal.ofReal (clockWeight m (T + s) A') * (stateLaw (fun _ => ν) A').bind
        (fun y => Measure.pi fun c : candSet N P c₀ =>
          cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) (Set.pi Set.univ S) :=
    fun A' => by rw [smul_apply, smul_eq_mul]
  have hbd : ∀ A' : Finset (Fin m), (stateLaw (fun _ => ν) A').bind
      (fun y => Measure.pi fun c : candSet N P c₀ =>
        cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) (Set.pi Set.univ S) =
      ∫⁻ y, K0 * ∏ b : B, H b (Finset.univ.filter fun k => e (b, k) ∈ A')
        (fun k => y (e (b, k))) ∂stateLaw (fun _ => ν) A' := fun A' => by
    rw [Measure.bind_apply hbox (hKm A').aemeasurable]
    refine lintegral_congr fun y => ?_
    have hfin : ∀ c : candSet N P c₀,
        IsFiniteMeasure (cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) := by
      intro c
      have : IsFiniteMeasure (stageFrozen χ M τ T n m A B e A' y c) := by
        unfold stageFrozen
        split_ifs
        · infer_instance
        · exact pass_stageStatus_finite _ _ _ _ _ _ _ _ _
      exact pass_cell_finite μ _
    rw [Measure.pi_pi, hint]
  simp_rw [hsm, hbd]
  have hHm : ∀ A' : Finset (Fin m), Measurable fun y : Fin m → ℝ =>
      ∏ b : B, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k))) :=
    fun A' => Finset.measurable_prod _ fun b _ => (hH b _).comp (by fun_prop)
  simp_rw [lintegral_const_mul _ (hHm _)]
  simp_rw [mul_left_comm _ K0]
  rw [← Finset.mul_sum, pass_block_mix e ν hu H hH, pass_prod_split (candSet N P c₀) B]
  congr 1
  refine Finset.prod_congr rfl fun b _ => hblock b

omit [NeZero N] in
/-- The cells at the frozen statuses are finite measures. -/
private theorem pass_frozen_cell_finite {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [IsFiniteMeasure μ] (χ : ℝ → ℝ) (M τ T : ℝ) {n m : ℕ} (A B : Finset (Site N))
    (e : B × Fin n ≃ Fin m) (A' : Finset (Fin m)) (y : Fin m → ℝ) (c : Site N) :
    IsFiniteMeasure (cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) := by
  have : IsFiniteMeasure (stageFrozen χ M τ T n m A B e A' y c) := by
    unfold stageFrozen
    split_ifs
    · infer_instance
    · exact pass_stageStatus_finite _ _ _ _ _ _ _ _ _
  exact pass_cell_finite μ _

/-- The cells at the frozen statuses have a mass that does not depend on `A'` and `y`. -/
private theorem pass_frozen_mass {Lc P : ℕ} (c₀ : Site N) (μ : Measure (Bool × CellCoord Lc))
    [IsFiniteMeasure μ] (χ : ℝ → ℝ) (M τ T : ℝ) {n m : ℕ} (A B : Finset (Site N))
    (e : B × Fin n ≃ Fin m) (A' : Finset (Fin m)) (y : Fin m → ℝ) :
    (Measure.pi fun c : candSet N P c₀ =>
        cellStateLaw μ (stageFrozen χ M τ T n m A B e A' y c)) Set.univ =
      (Measure.pi fun c : candSet N P c₀ =>
        cellStateLaw μ (stageFrozen χ M τ T n m A B e ∅ 0 c)) Set.univ := by
  have := pass_frozen_cell_finite μ χ M τ T A B e A' y
  have := pass_frozen_cell_finite μ χ M τ T A B e ∅ 0
  rw [← Set.pi_univ, Measure.pi_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases h : (c : Site N) ∈ B
  · rw [show stageFrozen χ M τ T n m A B e A' y c =
      stageFrozen χ M τ T n m A B e A' y (⟨c, h⟩ : B) from rfl,
      show stageFrozen χ M τ T n m A B e ∅ 0 c =
      stageFrozen χ M τ T n m A B e ∅ 0 (⟨c, h⟩ : B) from rfl,
      pass_stageFrozen_mem, pass_stageFrozen_mem, pass_cell_univ, pass_cell_univ]
  · rw [pass_stageFrozen_off χ M τ T A B e A' y 0 h, pass_stageFrozen_off χ M τ T A B e ∅ 0 0 h]

end Frozen

/-! ### Laws of the passes -/

/-- Memorylessness: the status at time `T` followed by a pass of length `s` is the status at
time `T + s` (proof of Lemma 28). -/
theorem clockStatus_pass {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar σ τ : ℝ} (hA : 0 < Astar)
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {T s : ℝ} (hT : 0 ≤ T)
    (hs : 0 ≤ s) :
    (clockStatus χ Astar σ τ n T).bind (passKernel χ Astar σ τ n s) =
      clockStatus χ Astar σ τ n (T + s) := by
  set ν := copyLaw χ Astar σ τ n 0
  have hν : IsProbabilityMeasure ν := pass_shiftLaw_prob hχ hA _
  have hK := pass_passKernel_measurable χ Astar σ τ n s
  let Λ : ℕ → Measure (ℝ × ℝ) := fun c =>
    (pass_sumLaw ν c).map (fun d => (τ + (1 - τ) / n * ((n : ℝ) - c), d))
  let cw : ℝ → ℕ → ℝ := fun u c => (1 - Real.exp (-u)) ^ c * Real.exp (-u) ^ (n - c)
  let b : ℕ → ℕ → ℝ := fun k j =>
    (k.choose j : ℝ) * Real.exp (-s) ^ j * (1 - Real.exp (-s)) ^ (k - j)
  have hx0 : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
  have hx1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hy0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hy1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hcw : ∀ a, 0 ≤ (n.choose a : ℝ) * cw T a := fun a =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hx0 _))
  have hb : ∀ k j, 0 ≤ b k j := fun k j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0 _)) (pow_nonneg (by linarith) _)
  rw [pass_clockStatus_eq χ Astar σ τ hn T, pass_clockStatus_eq χ Astar σ τ hn (T + s)]
  calc (∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n T A) • Λ A.card).bind
          (passKernel χ Astar σ τ n s)
      = ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n T A) •
          (Λ A.card).bind (passKernel χ Astar σ τ n s) := pass_sum_smul_bind _ _ _ hK
    _ = ∑ a ∈ Finset.range (n + 1), ENNReal.ofReal ((n.choose a : ℝ) * cw T a) •
          (Λ a).bind (passKernel χ Astar σ τ n s) :=
        pass_group_card n (cw T) fun c => (Λ c).bind (passKernel χ Astar σ τ n s)
    _ = ∑ a ∈ Finset.range (n + 1), ENNReal.ofReal ((n.choose a : ℝ) * cw T a) •
          ∑ c ∈ Finset.range (n + 1),
            ENNReal.ofReal (if a ≤ c then b (n - a) (n - c) else 0) • Λ c := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        rw [pass_class_bind χ Astar σ hτ1 hn s ha']
        exact congrArg _ (pass_reindex ha' (b (n - a)) Λ)
    _ = ∑ c ∈ Finset.range (n + 1), ENNReal.ofReal (∑ a ∈ Finset.range (n + 1),
          (n.choose a : ℝ) * cw T a * (if a ≤ c then b (n - a) (n - c) else 0)) • Λ c := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_smul, ENNReal.ofReal_sum_of_nonneg fun a _ =>
          mul_nonneg (hcw a) (by split_ifs; exacts [hb _ _, le_rfl])]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_mul (hcw a)]
    _ = ∑ c ∈ Finset.range (n + 1), ENNReal.ofReal ((n.choose c : ℝ) * cw (T + s) c) • Λ c := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc' : c ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
        congr 2
        have h := pass_scalar n c hc' (Real.exp (-T)) (Real.exp (-s))
        simp only [cw, b, neg_add, Real.exp_add]
        exact h
    _ = ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n (T + s) A) • Λ A.card :=
        (pass_group_card n (cw (T + s)) Λ).symm

/-- The terminal closure of a status at any time `s ≥ 0` gives the completed status. -/
theorem clockStatus_close {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar σ τ : ℝ} (hA : 0 < Astar)
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    (clockStatus χ Astar σ τ n s).bind (closeKernel (pieceTrunc χ Astar) σ τ n) =
      completeStatus χ Astar σ τ n := by
  set ν := copyLaw χ Astar σ τ n 0
  have hpr : ∀ k, IsProbabilityMeasure (copyLaw χ Astar σ τ n k) := fun k =>
    pass_shiftLaw_prob hχ hA _
  have hν := hpr 0
  have hr := hpr n
  have hfin : ∀ b, SigmaFinite (pieceTrunc χ Astar b) := fun b => by
    have : IsFiniteMeasure (pieceTrunc χ Astar b) := pass_shiftLaw_finite _ _ _
    infer_instance
  have hK := pass_closeKernel_measurable (pieceTrunc χ Astar) σ τ n
  set X := (pass_sumLaw ν n ∗ copyLaw χ Astar σ τ n n).map (fun z => ((0 : ℝ), z)) with hX
  have hclass : ∀ A : Finset (Fin n), ((pass_sumLaw ν A.card).map
      (fun d => (τ + (1 - τ) / n * ((n : ℝ) - A.card), d))).bind
        (closeKernel (pieceTrunc χ Astar) σ τ n) = X := by
    intro A
    have ha : A.card ≤ n := by simpa using Finset.card_le_univ A
    have := pass_sum_prob ν A.card
    have := pass_sum_prob ν (n - A.card)
    have hc : IsFiniteMeasure (pass_sumLaw ν (n - A.card) ∗ copyLaw χ Astar σ τ n n) := by
      unfold Measure.conv; infer_instance
    rw [Measure.bind_map (by fun_prop) hK.aemeasurable]
    simp_rw [pass_closeKernel_grid χ Astar σ hτ1 hn ha]
    rw [pass_bind_translate (pass_sumLaw ν A.card)
      (pass_sumLaw ν (n - A.card) ∗ copyLaw χ Astar σ τ n n) (g := fun z => ((0 : ℝ), z))
      (by fun_prop), ← Measure.conv_assoc, pass_sum_conv, Nat.add_sub_cancel' ha]
  have hw : ∀ A : Finset (Fin n), 0 ≤ clockWeight n s A := fun A => by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    unfold clockWeight
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : ∑ A : Finset (Fin n), clockWeight n s A = 1 := by
    have := Fin.sum_pow_mul_eq_add_pow (n := n) (1 - Real.exp (-s)) (Real.exp (-s))
    simpa [clockWeight] using this
  rw [pass_clockStatus_eq χ Astar σ τ hn s, pass_sum_smul_bind _ _ _ hK]
  trans ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n s A) • X
  · exact Finset.sum_congr rfl fun A _ => congrArg _ (hclass A)
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun A _ => hw A, hsum,
    ENNReal.ofReal_one, one_smul, hX, ← pass_complete_sum χ Astar σ τ hn, completeStatus,
    Measure.map_map (by fun_prop) (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)]
  rfl

variable {N : ℕ} [NeZero N]

/-- The two steps of a pass on `B` (proof of Lemma 28, the law of `S(P')`): the
pass of length `s` takes `S(A ∪ B)` to the stage law with time `T + s` on `B`, and the terminal
closure of `B` takes that stage law to `S(A)`; `P_* ∣ N` places the cells injectively. -/
theorem passes_law {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (hP : candPeriod M ∣ N) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {s : ℝ} (hs : 0 ≤ s) :
    (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)).bind (passSample χ M τ n s B) =
        stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ∧
      (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s).bind
          (closeSample (pieceTrunc χ (shiftCut M)) M τ n B) =
        maskLaw χ M D₁ D₂ Db cc N c₀ τ T n A := by
  classical
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hLc : 1 ≤ cellSide M := Nat.one_le_iff_ne_zero.2
    (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)).ne'
  have hinj := pass_placement_injective hLc rfl hP c₀
  have hμ : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  have hkp := pass_passKernel_prob hχ hA (markProb M) τ n hs
  have hkc := pass_closeKernel_prob hχ hA (markProb M) τ n
  have hpt : ∀ b, IsProbabilityMeasure (pieceTrunc χ (shiftCut M) b) := fun b =>
    pass_shiftLaw_prob hχ hA _
  have hcl : ∀ c, c ∈ B → ∀ t, ∀ᵐ p ∂clockStatus χ (shiftCut M) (markProb M) τ n t, 0 < p.1 :=
    fun _ _ t => (pass_clockStatus_ge χ _ _ hτ1 n t).mono fun p hp => hτ0.trans_le hp
  have hnA : ∀ c, c ∈ B → c ∉ A := fun c hc hcA => Finset.disjoint_left.1 hAB hcA hc
  constructor
  · have : ∀ c, IsProbabilityMeasure (maskStatus χ M τ T n (A ∪ B) c) := fun c =>
      (pass_stageStatus_prob hχ hM hτ0.le hτ1 hn hT (A ∪ B) ∅ le_rfl c).1
    refine pass_exposed_bind c₀ M hσ hinj _ _ (pass_passKernel_measurable _ _ _ _ _ _)
      (pass_passKernel_shift _ _ _ _ _ _) B _ _ ?_ ?_
    · intro c hc
      simpa [maskStatus, stageStatus, hc] using hcl c hc T
    · intro c
      by_cases hc : c ∈ B
      · simp only [stageStatus, maskStatus, hnA c hc, hc, Finset.mem_union, or_true,
          ↓reduceIte]
        exact (clockStatus_pass hχ hA hσ hτ0 hτ1 hn hT hs).symm
      · by_cases hcA : c ∈ A
        · simp [stageStatus, maskStatus, hc, hcA]
        · simp [stageStatus, maskStatus, hc, hcA]
  · have : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
      (pass_stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
    refine pass_exposed_bind c₀ M hσ hinj _ _ (pass_closeKernel_measurable _ _ _ _)
      (pass_closeKernel_shift _ _ _ _) B _ _ ?_ ?_
    · intro c hc
      simpa [stageStatus, hc, hnA c hc] using hcl c hc (T + s)
    · intro c
      by_cases hc : c ∈ B
      · simp only [stageStatus, maskStatus, hnA c hc, hc, Finset.notMem_empty, ↓reduceIte]
        exact (clockStatus_close hχ hA hσ hτ0 hτ1 hn (by linarith)).symm
      · by_cases hcA : c ∈ A
        · simp [stageStatus, maskStatus, hc, hcA]
        · simp [stageStatus, maskStatus, hc, hcA]

/-- The stage law as a clock mixture over the `m` ordinary copies of `B`: for bounded measurable
`G`, the stage expectation at `s` is `clockMix` at time `T + s` of the frozen means, which are
measurable and bounded (§37.2.1, proof of Lemma 28). -/
theorem stage_clockMix {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) (D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {n : ℕ} (hn : 1 ≤ n) (A B : Finset (Site N)) (hAB : Disjoint A B) {m : ℕ}
    (e : B × Fin n ≃ Fin m) {G : Sample N → ℝ} (hGm : Measurable G) {K : ℝ}
    (hGb : ∀ w, |G w| ≤ K) :
    (∀ A', Measurable (frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e G A')) ∧
      (∃ Kb : ℝ, ∀ A' y, |frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e G A' y| ≤ Kb) ∧
      ∀ s : ℝ, 0 ≤ T + s →
        ∫ w, G w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s =
          clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
            (frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e G) (T + s) := by
  classical
  have hμ : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := pass_stdCell_finite χ M D₁ D₂ Db cc
  have hEm := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hGb (fun _ => 0, fun _ => 0))
  have hcell := pass_frozen_cell_finite (stdCellLaw χ M D₁ D₂ Db cc) χ M τ T A B e
  let Gs : Measure (Site N → ℝ) := Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)
  let Γ : (candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × (ℝ × ℝ)) → ℝ :=
    fun x => ∫ g, G (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (x, g)) ∂Gs
  have hΓm : StronglyMeasurable Γ :=
    (hGm.comp hEm).stronglyMeasurable.integral_prod_right'
  have hΓb : ∀ x, ‖Γ x‖ ≤ K := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := Gs) (C := K)
      (f := fun g => G (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (x, g)))
      (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hGb _)
    simpa [Gs] using this
  have hFA : ∀ X : Measure (candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) ×
      (ℝ × ℝ)), IsFiniteMeasure X → ∫ w, G w ∂(X.prod Gs).map
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) = ∫ x, Γ x ∂X := by
    intro X hX
    rw [integral_map hEm.aemeasurable hGm.aestronglyMeasurable, integral_prod]
    exact Integrable.of_bound (hGm.comp hEm).aestronglyMeasurable K
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hGb _)
  let Kf : Finset (Fin m) → (Fin m → ℝ) →
      Measure (candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × (ℝ × ℝ)) :=
    fun A' y => Measure.pi fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageFrozen χ M τ T n m A B e A' y c)
  have hKm : ∀ A', Measurable (Kf A') := fun A' =>
    pass_frozen_measurable c₀ (stdCellLaw χ M D₁ D₂ Db cc) χ M τ T A B e A'
  have hKfin : ∀ A' y, IsFiniteMeasure (Kf A' y) := fun A' y => by
    have := hcell A' y
    simp only [Kf]
    infer_instance
  set cst := Kf ∅ 0 Set.univ with hcst
  have hcst_ne : cst ≠ ⊤ := by
    have := hKfin ∅ 0
    exact measure_ne_top _ _
  have hmass : ∀ A' y, Kf A' y Set.univ = cst := fun A' y =>
    pass_frozen_mass c₀ (stdCellLaw χ M D₁ D₂ Db cc) χ M τ T A B e A' y
  have hfm : ∀ A' y, frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e G A' y = ∫ x, Γ x ∂Kf A' y :=
    fun A' y => hFA _ (hKfin A' y)
  refine ⟨fun A' => ?_, ⟨K * cst.toReal, fun A' y => ?_⟩, fun s hu => ?_⟩
  · let η : Kernel (Fin m → ℝ) _ := ⟨Kf A', hKm A'⟩
    have : frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e G A' = fun y => ∫ x, Γ x ∂η y :=
      funext fun y => hfm A' y
    rw [this]
    exact (hΓm.integral_kernel (κ := η)).measurable
  · rw [hfm, ← Real.norm_eq_abs]
    have := hKfin A' y
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hΓb)).trans ?_
    rw [measureReal_def, hmass]
  · have hst : ∀ c, IsFiniteMeasure (stageStatus χ M τ T n A B s c) := fun c =>
      pass_stageStatus_finite χ M τ T n A B s c
    have hcs : ∀ c : candSet N (candPeriod M) c₀,
        IsFiniteMeasure (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc)
          (stageStatus χ M τ T n A B s c)) := fun c => pass_cell_finite _ _
    have hνp : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
      pass_shiftLaw_prob hχ (Real.rpow_pos_of_pos hM _) _
    have hR : ∀ A' : Finset (Fin m), IsProbabilityMeasure
        (stateLaw (fun _ => copyLaw χ (shiftCut M) (markProb M) τ n 0) A') := fun A' => by
      unfold stateLaw
      have : ∀ a : Fin m, IsProbabilityMeasure (if a ∈ A' then
          copyLaw χ (shiftCut M) (markProb M) τ n 0 else Measure.dirac (0 : ℝ)) := fun a => by
        split_ifs <;> infer_instance
      infer_instance
    have hbf : ∀ A' : Finset (Fin m), IsFiniteMeasure
        ((stateLaw (fun _ => copyLaw χ (shiftCut M) (markProb M) τ n 0) A').bind (Kf A')) :=
      fun A' => ⟨by
        rw [Measure.bind_apply MeasurableSet.univ (hKm A').aemeasurable]
        simp_rw [hmass]
        rw [lintegral_const, measure_univ, mul_one]
        exact hcst_ne.lt_top⟩
    have hΓi : ∀ A' : Finset (Fin m), Integrable Γ
        ((stateLaw (fun _ => copyLaw χ (shiftCut M) (markProb M) τ n 0) A').bind (Kf A')) :=
      fun A' => Integrable.of_bound hΓm.aestronglyMeasurable K (ae_of_all _ hΓb)
    change ∫ w, G w ∂((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)).prod Gs).map
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) = _
    rw [hFA _ inferInstance, pass_stage_core c₀ _ hχ hM hτ0 hτ1 hn A B hAB e hu,
      integral_finsetSum_measure fun A' _ => (hΓi A').smul_measure ENNReal.ofReal_ne_top]
    unfold clockMix
    refine Finset.sum_congr rfl fun A' _ => ?_
    have hw : 0 ≤ clockWeight m (T + s) A' := by
      have h1 : Real.exp (-(T + s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      unfold clockWeight
      exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul,
      pass_integral_bind _ (Kf A') (hKm A') hcst_ne (fun y => (hmass A' y).le) (hΓi A')]
    simp_rw [hfm]

/-- Every stage status is a probability measure with nonnegative relative strength. -/
theorem stageStatus_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) {τ T : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N))
    {s : ℝ} (hs : 0 ≤ s) (c : Site N) :
    IsProbabilityMeasure (stageStatus χ M τ T n A B s c) ∧
      ∀ᵐ p ∂stageStatus χ M τ T n A B s c, 0 ≤ p.1 :=
  pass_stageStatus_prob hχ hM hτ0 hτ1 hn hT A B hs c

end Anderson2D.Comparison
