module

public import Anderson2D.Grid.Frozen
public import Anderson2D.Grid.Space
public import Anderson2D.Grid.Law
public import Anderson2D.Grid.GaussConc
public import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Grid tools for the evolution from the free matrix

Stopping indices, the site shift of the grid sample space and its invariance, translation
covariance of the frozen process, Doob’s `L²` maximal inequality on the grid, the discrete Gronwall
inequality and the Gaussian enlargement.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D

noncomputable section

namespace Anderson2D.Grid

section Shift

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- A stopping index for the filtration from node `k₀`: `{τ ≤ j}` lies in the past of `k₀ + j`. -/
def IsStopIdx {ι : Type*} [Fintype ι] (k₀ : ℕ) (τ : GridSpace ι n Ωs → ℕ) : Prop :=
  ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}

/-- The site shift of the draws by `a` on the grid sample space. -/
def siteShift (a : Site l) (ω : GridSpace (Site l) n Ωs) : GridSpace (Site l) n Ωs :=
  (ω.1, fun j y => ω.2.1 j (y + a), fun y => ω.2.2 (y + a))

/-- The site shift preserves the standard Gaussian law on `ℝ^{Site l}`. -/
private theorem tools_gauss_shift (a : Site l) :
    MeasurePreserving (fun (x : Site l → ℝ) (y : Site l) => x (y + a)) (stdGauss (Site l))
      (stdGauss (Site l)) :=
  measurePreserving_arrowCongr' (fun _ : Site l => gaussianReal 0 1)
    (fun _ : Site l => gaussianReal 0 1) (Equiv.subRight a) (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)

/-- The site shift preserves the grid law. -/
theorem siteShift_measurePreserving (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (a : Site l) :
    MeasurePreserving (siteShift (n := n) a) (gridMeasure P) (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have h1 : MeasurePreserving
      (fun (w : Fin n → Site l → ℝ) j => (fun (x : Site l → ℝ) y => x (y + a)) (w j))
      (Measure.pi fun _ : Fin n => stdGauss (Site l))
      (Measure.pi fun _ : Fin n => stdGauss (Site l)) :=
    measurePreserving_pi _ _ (fun _ => tools_gauss_shift a)
  exact (MeasurePreserving.id (Measure.pi P)).prod (h1.prod (tools_gauss_shift a))

end Shift

/-- The product of two functions with integrable squares is integrable. -/
private theorem tools_integrable_mul {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) (hg2 : Integrable (fun ω => g ω ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2) (hf.mul hg) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

/-- One step of the running maximum of `|Y_i|` over the first `j` indices (`0` for `j = 0`). -/
private theorem tools_runMax_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    (Finset.range (j + 1)).fold max 0 (fun i => |Y i ω|) =
      max |Y j ω| ((Finset.range j).fold max 0 (fun i => |Y i ω|)) := by
  rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]

/-- Doob's `L²` maximal inequality for a square-integrable martingale on a filtered probability
space: the expected maximum of the squares up to time `K` is at most `4 E Y_K²`. -/
private theorem tools_doob_abstract {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (Y : ℕ → Ω → ℝ)
    (hY : ∀ j, Measurable[ℱ j] (Y j)) (hint : ∀ j, Integrable (fun ω => Y j ω ^ 2) μ)
    (hmart : ∀ j, μ[fun ω => Y (j + 1) ω - Y j ω | ℱ j] =ᵐ[μ] 0) (K : ℕ) :
    ∫ ω, (⨆ j : Fin (K + 1), Y j ω ^ 2) ∂μ ≤ 4 * ∫ ω, Y K ω ^ 2 ∂μ := by
  -- basic regularity of `Y`
  have hYm : ∀ j, Measurable (Y j) := fun j => (hY j).mono (ℱ.le j) le_rfl
  have hYi : ∀ j, Integrable (Y j) μ := fun j =>
    ((memLp_two_iff_integrable_sq (hYm j).aestronglyMeasurable).2 (hint j)).integrable
      one_le_two
  have hmg : Martingale Y ℱ μ :=
    martingale_of_condExp_sub_eq_zero_nat (fun j => (hY j).stronglyMeasurable) hYi hmart
  -- the running maximum
  set Mx : ℕ → Ω → ℝ := fun j ω => (Finset.range j).fold max 0 (fun i => |Y i ω|) with hMx
  have hMx0 : ∀ ω, Mx 0 ω = 0 := fun ω => by simp [hMx]
  have hMxs : ∀ j ω, Mx (j + 1) ω = max |Y j ω| (Mx j ω) := fun j ω =>
    tools_runMax_succ Y j ω
  have hMxnn : ∀ j ω, 0 ≤ Mx j ω := fun j ω => by
    induction j with
    | zero => rw [hMx0]
    | succ j ih => rw [hMxs]; exact le_max_of_le_right ih
  have hMxmono : ∀ j ω, Mx j ω ≤ Mx (j + 1) ω := fun j ω => by
    rw [hMxs]; exact le_max_right _ _
  have hMxge : ∀ j i ω, i < j → |Y i ω| ≤ Mx j ω := fun j => by
    induction j with
    | zero => intro i ω h; omega
    | succ j ih =>
      intro i ω h
      rw [hMxs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact le_max_of_le_right (ih i ω h)
      · subst h; exact le_max_left _ _
  have hMxsq : ∀ j ω, Mx j ω ^ 2 ≤ ∑ i ∈ Finset.range j, Y i ω ^ 2 := fun j ω => by
    induction j with
    | zero => simp [hMx0]
    | succ j ih =>
      rw [hMxs, Finset.sum_range_succ]
      have hs : 0 ≤ ∑ i ∈ Finset.range j, Y i ω ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      rcases max_cases |Y j ω| (Mx j ω) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, sq_abs]; linarith
      · rw [h]; linarith [sq_nonneg (Y j ω)]
  -- measurability of the running maximum
  have hMxF : ∀ j, Measurable[ℱ j] (Mx j) ∧ Measurable[ℱ j] (Mx (j + 1)) := by
    intro j
    induction j with
    | zero =>
      have h0 : Measurable[ℱ 0] (Mx 0) := by
        have : Mx 0 = fun _ => 0 := funext hMx0
        rw [this]; exact measurable_const
      refine ⟨h0, ?_⟩
      have : Mx 1 = fun ω => max |Y 0 ω| (Mx 0 ω) := funext (hMxs 0)
      rw [this]
      let _ : MeasurableSpace Ω := ℱ 0
      exact (continuous_abs.measurable.comp (hY 0)).max h0
    | succ j ih =>
      have h1 : Measurable[ℱ (j + 1)] (Mx (j + 1)) := ih.2.mono (ℱ.mono (Nat.le_succ j)) le_rfl
      refine ⟨h1, ?_⟩
      have : Mx (j + 2) = fun ω => max |Y (j + 1) ω| (Mx (j + 1) ω) := funext (hMxs (j + 1))
      rw [this]
      let _ : MeasurableSpace Ω := ℱ (j + 1)
      exact (continuous_abs.measurable.comp (hY (j + 1))).max h1
  have hMxm : ∀ j, Measurable (Mx j) := fun j => (hMxF j).1.mono (ℱ.le j) le_rfl
  have hMxi : ∀ j, Integrable (fun ω => Mx j ω ^ 2) μ := fun j =>
    Integrable.mono' (integrable_finsetSum _ fun i _ => hint i)
      ((hMxm j).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hMxsq j ω)
  -- the pathwise telescoping bound
  have hpath : ∀ J ω, Mx J ω ^ 2 ≤
      2 * ∑ j ∈ Finset.range J, |Y j ω| * (Mx (j + 1) ω - Mx j ω) := fun J ω => by
    induction J with
    | zero => simp [hMx0]
    | succ J ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hb := hMxnn J ω
      have ha := abs_nonneg (Y J ω)
      have hstep : Mx (J + 1) ω ^ 2 ≤ Mx J ω ^ 2 + 2 * (|Y J ω| * (Mx (J + 1) ω - Mx J ω)) := by
        rw [hMxs]
        rcases max_cases |Y J ω| (Mx J ω) with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h]; nlinarith [sq_nonneg (|Y J ω| - Mx J ω)]
        · rw [h]; nlinarith
      linarith
  -- the increments of the running maximum
  have hΔm : ∀ j, Measurable[ℱ j] (fun ω => Mx (j + 1) ω - Mx j ω) := fun j => by
    let _ : MeasurableSpace Ω := ℱ j
    exact (hMxF j).2.sub (hMxF j).1
  have hΔnn : ∀ j ω, 0 ≤ Mx (j + 1) ω - Mx j ω := fun j ω => sub_nonneg.2 (hMxmono j ω)
  have hMxmono' : ∀ ω, Monotone (fun j => Mx j ω) := fun ω =>
    monotone_nat_of_le_succ fun j => hMxmono j ω
  have hΔle : ∀ j ω, j ≤ K → Mx (j + 1) ω - Mx j ω ≤ Mx (K + 1) ω := fun j ω hj => by
    have h1 : Mx (j + 1) ω ≤ Mx (K + 1) ω := hMxmono' ω (Nat.succ_le_succ hj)
    have h2 := hMxnn j ω
    linarith
  have hΔae : ∀ j, AEStronglyMeasurable (fun ω => Mx (j + 1) ω - Mx j ω) μ := fun j =>
    ((hMxm (j + 1)).sub (hMxm j)).aestronglyMeasurable
  have hΔi : ∀ j, j ≤ K → Integrable (fun ω => (Mx (j + 1) ω - Mx j ω) ^ 2) μ := fun j hj =>
    Integrable.mono' (hMxi (K + 1))
      ((((hMxm (j + 1)).sub (hMxm j)).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hΔnn j ω) (hΔle j ω hj) 2)
  have habsm : ∀ j, AEStronglyMeasurable (fun ω => |Y j ω|) μ := fun j =>
    (continuous_abs.measurable.comp (hYm j)).aestronglyMeasurable
  have habsi : ∀ j, Integrable (fun ω => |Y j ω| ^ 2) μ := fun j => by
    simpa only [sq_abs] using hint j
  have hI1 : ∀ j, j ≤ K →
      Integrable (fun ω => |Y j ω| * (Mx (j + 1) ω - Mx j ω)) μ := fun j hj =>
    tools_integrable_mul (habsm j) (hΔae j) (habsi j) (hΔi j hj)
  have hI2 : ∀ j, j ≤ K →
      Integrable (fun ω => |Y K ω| * (Mx (j + 1) ω - Mx j ω)) μ := fun j hj =>
    tools_integrable_mul (habsm K) (hΔae j) (habsi K) (hΔi j hj)
  -- the martingale step: `E[|Y_j| Δ_j] ≤ E[|Y_K| Δ_j]`
  have hkey : ∀ j, j ≤ K → ∫ ω, |Y j ω| * (Mx (j + 1) ω - Mx j ω) ∂μ ≤
      ∫ ω, |Y K ω| * (Mx (j + 1) ω - Mx j ω) ∂μ := by
    intro j hj
    set Δ : Ω → ℝ := fun ω => Mx (j + 1) ω - Mx j ω with hΔdef
    set Z : Ω → ℝ := fun ω => (if 0 ≤ Y j ω then 1 else -1) * Δ ω with hZdef
    have hZm : Measurable[ℱ j] Z := by
      let _ : MeasurableSpace Ω := ℱ j
      exact (Measurable.ite (measurableSet_le measurable_const (hY j)) measurable_const
        measurable_const).mul (hΔm j)
    have hZabs : ∀ ω, |Z ω| = Δ ω := fun ω => by
      simp only [hZdef]
      rw [abs_mul, abs_of_nonneg (hΔnn j ω)]
      split_ifs <;> simp [hΔdef]
    have hZm' : Measurable Z := hZm.mono (ℱ.le j) le_rfl
    have hYjZ : ∀ ω, Y j ω * Z ω = |Y j ω| * Δ ω := fun ω => by
      simp only [hZdef]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.1 h)]; ring
    have hZ2 : Integrable (fun ω => Z ω ^ 2) μ := by
      have : (fun ω => Z ω ^ 2) = fun ω => Δ ω ^ 2 :=
        funext fun ω => by rw [← sq_abs (Z ω), hZabs]
      rw [this]
      exact hΔi j hj
    have hYKZ : Integrable (fun ω => Y K ω * Z ω) μ :=
      tools_integrable_mul (hYm K).aestronglyMeasurable hZm'.aestronglyMeasurable (hint K) hZ2
    have hce : μ[fun ω => Y K ω * Z ω | ℱ j] =ᵐ[μ] fun ω => Y j ω * Z ω := by
      have h1 : μ[fun ω => Y K ω * Z ω | ℱ j] =ᵐ[μ] μ[Y K | ℱ j] * Z :=
        condExp_mul_of_stronglyMeasurable_right (μ := μ) (m := ℱ j) (f := Y K) (g := Z)
          hZm.stronglyMeasurable hYKZ (hYi K)
      have h2 := hmg.condExp_ae_eq hj
      filter_upwards [h1, h2] with ω h1 h2
      simp only [Pi.mul_apply] at h1
      rw [h1, h2]
    have heq : ∫ ω, Y j ω * Z ω ∂μ = ∫ ω, Y K ω * Z ω ∂μ := by
      rw [← integral_condExp (ℱ.le j) (f := fun ω => Y K ω * Z ω) (μ := μ)]
      exact (integral_congr_ae hce).symm
    calc ∫ ω, |Y j ω| * Δ ω ∂μ = ∫ ω, Y j ω * Z ω ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => (hYjZ ω).symm)
      _ = ∫ ω, Y K ω * Z ω ∂μ := heq
      _ ≤ ∫ ω, |Y K ω| * Δ ω ∂μ := by
          refine integral_mono hYKZ (hI2 j hj) fun ω => ?_
          calc Y K ω * Z ω ≤ |Y K ω * Z ω| := le_abs_self _
            _ = |Y K ω| * Δ ω := by rw [abs_mul, hZabs]
  have hrange : ∀ j ∈ Finset.range (K + 1), j ≤ K := fun j hj =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hA : ∫ ω, Mx (K + 1) ω ^ 2 ∂μ ≤ 2 * ∫ ω, |Y K ω| * Mx (K + 1) ω ∂μ := by
    calc ∫ ω, Mx (K + 1) ω ^ 2 ∂μ
        ≤ ∫ ω, 2 * ∑ j ∈ Finset.range (K + 1), |Y j ω| * (Mx (j + 1) ω - Mx j ω) ∂μ :=
          integral_mono (hMxi _)
            ((integrable_finsetSum _ fun j hj => hI1 j (hrange j hj)).const_mul 2)
            (fun ω => hpath _ ω)
      _ = 2 * ∑ j ∈ Finset.range (K + 1), ∫ ω, |Y j ω| * (Mx (j + 1) ω - Mx j ω) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun j hj => hI1 j (hrange j hj)]
      _ ≤ 2 * ∑ j ∈ Finset.range (K + 1), ∫ ω, |Y K ω| * (Mx (j + 1) ω - Mx j ω) ∂μ := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j hj => hkey j (hrange j hj)) (by norm_num)
      _ = 2 * ∫ ω, |Y K ω| * Mx (K + 1) ω ∂μ := by
          rw [← integral_finsetSum _ fun j hj => hI2 j (hrange j hj)]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => Mx j ω), hMx0, sub_zero]
  have hB : Integrable (fun ω => |Y K ω| * Mx (K + 1) ω) μ :=
    tools_integrable_mul (habsm K) (hMxm _).aestronglyMeasurable (habsi K) (hMxi _)
  have hC : ∫ ω, 2 * (|Y K ω| * Mx (K + 1) ω) ∂μ ≤
      ∫ ω, ((1 / 2) * Mx (K + 1) ω ^ 2 + 2 * Y K ω ^ 2) ∂μ :=
    integral_mono (hB.const_mul 2) (((hMxi _).const_mul _).add ((hint K).const_mul _))
      (fun ω => by nlinarith [sq_nonneg (Mx (K + 1) ω - 2 * |Y K ω|), sq_abs (Y K ω)])
  rw [integral_const_mul, integral_add ((hMxi _).const_mul _) ((hint K).const_mul _),
    integral_const_mul, integral_const_mul] at hC
  -- the supremum of squares is the square of the running maximum
  have hsup : ∀ ω, (⨆ j : Fin (K + 1), Y j ω ^ 2) = Mx (K + 1) ω ^ 2 := fun ω => by
    apply le_antisymm
    · refine ciSup_le fun j => ?_
      rw [← sq_abs (Y j ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMxge (K + 1) j ω j.isLt) 2
    · have hbdd : BddAbove (Set.range fun j : Fin (K + 1) => Y j ω ^ 2) :=
        (Set.finite_range _).bddAbove
      have hle : ∀ i : Fin (K + 1), Y i ω ^ 2 ≤ ⨆ j : Fin (K + 1), Y j ω ^ 2 := fun i =>
        le_ciSup hbdd i
      set S := ⨆ j : Fin (K + 1), Y j ω ^ 2
      have hS : 0 ≤ S := (sq_nonneg _).trans (hle 0)
      have hJ : ∀ J, J ≤ K + 1 → Mx J ω ≤ Real.sqrt S := fun J => by
        induction J with
        | zero => intro _; rw [hMx0]; exact Real.sqrt_nonneg _
        | succ J ih =>
          intro hJ
          rw [hMxs]
          exact max_le (Real.abs_le_sqrt (hle ⟨J, by omega⟩)) (ih (by omega))
      calc Mx (K + 1) ω ^ 2 ≤ Real.sqrt S ^ 2 :=
            pow_le_pow_left₀ (hMxnn _ _) (hJ _ le_rfl) 2
        _ = S := Real.sq_sqrt hS
  rw [show (fun ω => ⨆ j : Fin (K + 1), Y j ω ^ 2) = fun ω => Mx (K + 1) ω ^ 2 from funext hsup]
  linarith

/-- Doob's `L²` maximal inequality for a square-integrable martingale on the grid from node `k₀`. -/
theorem grid_doobL2 {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ K : ℕ) (Y : ℕ → GridSpace ι n Ωs → ℝ) (hY : ∀ j, Measurable[gridPast (k₀ + j)] (Y j))
    (hint : ∀ j, Integrable (fun ω => Y j ω ^ 2) (gridMeasure P))
    (hmart : ∀ j, (gridMeasure P)[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0) :
    ∫ ω, (⨆ j : Fin (K + 1), Y j ω ^ 2) ∂(gridMeasure P) ≤
      4 * ∫ ω, Y K ω ^ 2 ∂(gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) (n := n) P) := by
    unfold gridMeasure; infer_instance
  exact tools_doob_abstract
    (⟨fun j => gridPast (k₀ + j), fun i j h => gridPast_mono (Nat.add_le_add_left h k₀),
      fun j => gridPast_le _⟩ : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)))
    Y hY hint hmart K

/-- The discrete Gronwall majorant `a ∏_{i<k} (1 + b_i)` solves the recursion with equality. -/
private theorem tools_gronwall_prod (b : ℕ → ℝ) (a : ℝ) (k : ℕ) :
    a + ∑ j ∈ Finset.range k, b j * (a * ∏ i ∈ Finset.range j, (1 + b i)) =
      a * ∏ i ∈ Finset.range k, (1 + b i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.prod_range_succ]
    ring

/-- Discrete Gronwall: `F_k ≤ a + ∑_{j<k} b_jF_j` with `a, b_j ≥ 0` gives
`F_k ≤ a exp(∑_{j<k} b_j)`. -/
theorem gronwall_discrete (F b : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (hb : ∀ j, 0 ≤ b j)
    (hF : ∀ k, F k ≤ a + ∑ j ∈ Finset.range k, b j * F j) (k : ℕ) :
    F k ≤ a * Real.exp (∑ j ∈ Finset.range k, b j) := by
  have hG : ∀ k, F k ≤ a * ∏ i ∈ Finset.range k, (1 + b i) := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      calc F k ≤ a + ∑ j ∈ Finset.range k, b j * F j := hF k
        _ ≤ a + ∑ j ∈ Finset.range k, b j * (a * ∏ i ∈ Finset.range j, (1 + b i)) :=
          add_le_add le_rfl (Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (ih j (Finset.mem_range.1 hj)) (hb j))
        _ = a * ∏ i ∈ Finset.range k, (1 + b i) := tools_gronwall_prod b a k
  refine (hG k).trans (mul_le_mul_of_nonneg_left ?_ ha)
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [hb i])
    (fun i _ => by linarith [Real.add_one_le_exp (b i)])

/-- The Euclidean distance of two vectors of `ℝ^ι`. -/
private theorem tools_dist_eq {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y) =
      Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, sq_abs]

/-- Chernoff bound for a `1`-Lipschitz function of a standard Gaussian vector. -/
private theorem tools_chernoff {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ 1 * Real.sqrt (∑ i, (x i - y i) ^ 2)) (s t : ℝ) (ht : 0 ≤ t) :
    (stdGauss ι).real {x | s ≤ F x - ∫ y, F y ∂stdGauss ι} ≤ Real.exp (-t * s + t ^ 2 / 2) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  obtain ⟨-, hint, hmgf⟩ := gauss_conc F 1 t zero_le_one hF
  have h := measure_ge_le_exp_mul_mgf (μ := stdGauss ι) (X := fun x => F x - ∫ y, F y ∂stdGauss ι)
    s ht (by simpa only [mul_sub] using hint)
  refine h.trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  convert hmgf using 1
  · simp only [mgf, mul_sub]
  · congr 1; ring

/-- The Gaussian enlargement after (13.28): a measurable set of standard Gaussian
measure at least `1/2` has its complement at distance `> √(2 log 2) + u` with probability at most
`e^{−u²/2}`. -/
theorem gauss_enlarge {ι : Type*} [Fintype ι] (A : Set (ι → ℝ)) (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (stdGauss ι).real A) (u : ℝ) (hu : 0 ≤ u) :
    (stdGauss ι).real {x | ∀ y ∈ A, Real.sqrt (2 * Real.log 2) + u <
      Real.sqrt (∑ i, (x i - y i) ^ 2)} ≤ Real.exp (-u ^ 2 / 2) := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measureReal_empty] at hA2
    norm_num at hA2
  let S : Set (EuclideanSpace ℝ ι) := (WithLp.toLp 2) '' A
  have hS : S.Nonempty := hne.image _
  let f : (ι → ℝ) → ℝ := fun x => Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ ι) S
  have hf : ∀ x y, |f x - f y| ≤ 1 * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y => by
    rw [one_mul, ← tools_dist_eq, abs_sub_le_iff]
    have h1 := Metric.infDist_le_infDist_add_dist (x := (WithLp.toLp 2 x : EuclideanSpace ℝ ι))
      (y := (WithLp.toLp 2 y : EuclideanSpace ℝ ι)) (s := S)
    have h2 := Metric.infDist_le_infDist_add_dist (x := (WithLp.toLp 2 y : EuclideanSpace ℝ ι))
      (y := (WithLp.toLp 2 x : EuclideanSpace ℝ ι)) (s := S)
    rw [dist_comm] at h2
    exact ⟨by linarith, by linarith⟩
  set m : ℝ := ∫ y, f y ∂stdGauss ι with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => Metric.infDist_nonneg
  -- the mean of the distance to `A` is at most `√(2 log 2)`
  have hmean : m ≤ Real.sqrt (2 * Real.log 2) := by
    have hnf : ∀ x y, |(-f) x - (-f) y| ≤ 1 * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y => by
      have h := hf x y
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
      exact h
    have hc := tools_chernoff (-f) hnf m m hm0
    have hint : ∫ y, (-f) y ∂stdGauss ι = -m := by
      simp only [Pi.neg_apply]
      exact integral_neg _
    rw [hint] at hc
    have hsub : A ⊆ {x | m ≤ (-f) x - -m} := fun x hx => by
      have : f x = 0 := Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hx)
      simp [this]
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-m * m + m ^ 2 / 2) :=
      hA2.trans ((measureReal_mono hsub).trans hc)
    have h2 : Real.log (1 / 2) ≤ -m * m + m ^ 2 / 2 := by
      rw [← Real.log_exp (-m * m + m ^ 2 / 2)]
      exact Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at h2
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hsub : {x : ι → ℝ | ∀ y ∈ A, Real.sqrt (2 * Real.log 2) + u <
      Real.sqrt (∑ i, (x i - y i) ^ 2)} ⊆ {x | u ≤ f x - m} := fun x hx => by
    have : Real.sqrt (2 * Real.log 2) + u ≤ f x := by
      refine (Metric.le_infDist hS).2 ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [tools_dist_eq]
      exact (hx y hy).le
    simp only [Set.mem_ofPred_eq]
    linarith
  have hc := tools_chernoff f hf u u hu
  refine (measureReal_mono hsub).trans (hc.trans (le_of_eq ?_))
  congr 1
  ring


end Anderson2D.Grid
