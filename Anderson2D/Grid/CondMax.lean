module

public import Anderson2D.Grid.Azuma
public import Anderson2D.Grid.Param

/-!
# Conditional maximal bounds on the grid

The unit-interval primitive maximum and the Azuma bound conditioned on an event of the past of
the start node, with the factor `P(A)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The box indicator is Borel. -/
private theorem condMax_boxInd_measurable (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- The box indicator takes the values `0` and `1`. -/
private theorem condMax_boxInd_01 (x : ℝ) (w : ι → ℝ) : boxInd x w = 0 ∨ boxInd x w = 1 := by
  unfold boxInd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The box indicator is even. -/
private theorem condMax_boxInd_neg (x : ℝ) (w : ι → ℝ) : boxInd x (-w) = boxInd x w := by
  simp [boxInd, abs_neg]

/-- Convexity of `exp` on `[−c, c]`: for `|d| ≤ c`, `e^{td} ≤ cosh(tc) + s d` with the slope
`s = sinh(tc)/c` (and `s = 0` if `c = 0`). -/
private theorem condMax_exp_le {c d : ℝ} (t : ℝ) (hd : |d| ≤ c) :
    Real.exp (t * d) ≤
      Real.cosh (t * c) + (if c = 0 then 0 else Real.sinh (t * c) / c) * d := by
  rcases eq_or_lt_of_le ((abs_nonneg d).trans hd) with hc | hc
  · subst hc
    have hd0 : d = 0 := abs_nonpos_iff.1 hd
    subst hd0
    simp
  · rw [ite_eq_right hc.ne']
    obtain ⟨h1, h2⟩ := abs_le.1 hd
    have hq1 : -1 ≤ d / c := by rw [le_div_iff₀ hc]; linarith
    have hq2 : d / c ≤ 1 := by rw [div_le_iff₀ hc]; linarith
    have ha : 0 ≤ (1 + d / c) / 2 := by linarith
    have hb : 0 ≤ (1 - d / c) / 2 := by linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (t * c)) (Set.mem_univ (-(t * c))) ha hb
      (by ring)
    simp only [smul_eq_mul] at hconv
    have hx : (1 + d / c) / 2 * (t * c) + (1 - d / c) / 2 * -(t * c) = t * d := by
      field_simp
      ring
    rw [hx] at hconv
    refine hconv.trans (le_of_eq ?_)
    rw [Real.cosh_eq, Real.sinh_eq]
    field_simp
    ring

/-- Conditional Hoeffding lemma: a measurable increment with `|D| ≤ c` and conditional mean `0`
has an integrable exponential and `E[e^{tD} | m] ≤ e^{t²c²/2}`. -/
private theorem condMax_hoeffding {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {D : Ω → ℝ} (hD : Measurable D) {c : ℝ}
    (hDc : ∀ ω, |D ω| ≤ c) (hD0 : μ[D | m] =ᵐ[μ] 0) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * D ω)) μ ∧
      μ[fun ω => Real.exp (t * D ω) | m] ≤ᵐ[μ] fun _ => Real.exp (t ^ 2 * c ^ 2 / 2) := by
  set s : ℝ := if c = 0 then 0 else Real.sinh (t * c) / c with hs
  have hDint : Integrable D μ :=
    Integrable.of_bound hD.aestronglyMeasurable c (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hDc ω)
  have hEint : Integrable (fun ω => Real.exp (t * D ω)) μ :=
    Integrable.of_bound (hD.const_mul t).exp.aestronglyMeasurable (Real.exp (|t| * c))
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hDc ω) (abs_nonneg t))
  have hLint : Integrable (fun ω => Real.cosh (t * c) + s * D ω) μ :=
    (integrable_const _).add (hDint.const_mul s)
  have hmono := condExp_mono (m := m) hEint hLint
    (ae_of_all _ fun ω => condMax_exp_le t (hDc ω))
  have hlin : μ[fun ω => Real.cosh (t * c) + s * D ω | m] =ᵐ[μ]
      fun ω => Real.cosh (t * c) + s * μ[D | m] ω := by
    have h1 : μ[fun ω => Real.cosh (t * c) + s * D ω | m] =ᵐ[μ]
        μ[fun _ => Real.cosh (t * c) | m] + μ[s • D | m] :=
      condExp_add (f := fun _ => Real.cosh (t * c)) (g := s • D) (integrable_const _)
        (hDint.const_mul s) m
    rw [condExp_const hm] at h1
    filter_upwards [h1, condExp_smul (μ := μ) s D m] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  refine ⟨hEint, ?_⟩
  filter_upwards [hmono, hlin, hD0] with ω h1 h2 h3
  rw [h2, h3, Pi.zero_apply, mul_zero, add_zero] at h1
  refine h1.trans ((Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_))
  congr 1
  ring

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem condMax_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Every step variance is nonnegative for `γ > 0`. -/
private theorem condMax_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    0 ≤ g.stepVarN γ j := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar remVar
    have h1 : g.time (Fin.castSucc ⟨j, h⟩) ≤ g.time (Fin.succ ⟨j, h⟩) :=
      g.strictMono.monotone Fin.castSucc_lt_succ.le
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    nlinarith
  · exact le_rfl

omit [Fintype ι] in
/-- The draw of a step before node `k` is measurable for the past at `k`. -/
private theorem condMax_measurable_drawAt {j k : ℕ} (hjk : j < k) :
    Measurable[gridPast k] fun ω : GridSpace ι n Ωs => drawAt ω j := by
  by_cases h : j < n
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun ω => ω.2.1 ⟨j, h⟩ := by
      funext ω; simp [drawAt, h]
    rw [he, measurable_iff_comap_le]
    exact le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) hjk le_rfl)
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun _ => 0 := by
      funext ω; simp [drawAt, h]
    rw [he]; exact measurable_const

/-- The exponential of a linear form under the standard Gaussian law: integrability and value. -/
private theorem condMax_gauss_exp (c : ι → ℝ) :
    Integrable (fun w : ι → ℝ => Real.exp (∑ y, c y * w y)) (stdGauss ι) ∧
      ∫ w, Real.exp (∑ y, c y * w y) ∂stdGauss ι = Real.exp ((∑ y, c y ^ 2) / 2) := by
  have hfun : (fun w : ι → ℝ => Real.exp (∑ y, c y * w y)) =
      fun w => ∏ y, Real.exp (c y * w y) := by
    funext w; exact Real.exp_sum _ _
  rw [hfun]
  unfold stdGauss
  refine ⟨Integrable.fintype_prod (f := fun y x => Real.exp (c y * x))
    fun y => integrable_exp_mul_gaussianReal (c y), ?_⟩
  rw [integral_fintype_prod_eq_prod (fun y (x : ℝ) => Real.exp (c y * x)), Finset.sum_div,
    Real.exp_sum]
  refine Finset.prod_congr rfl fun y _ => ?_
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c y)
  simpa [mgf] using h

/-- One frozen step: for an even `{0,1}`-valued factor, the exponential moment of the frozen linear
form is at most that of the Gaussian linear form. -/
private theorem condMax_frozen_step (c : ι → ℝ) (χ : (ι → ℝ) → ℝ) (hχm : Measurable χ)
    (hχ01 : ∀ w, χ w = 0 ∨ χ w = 1) (hχeven : ∀ w, χ (-w) = χ w) :
    ∫ w, Real.exp (χ w * ∑ y, c y * w y) ∂stdGauss ι ≤ Real.exp ((∑ y, c y ^ 2) / 2) := by
  obtain ⟨hint, hval⟩ := condMax_gauss_exp c
  set S : Set (ι → ℝ) := {w | χ w = 1} with hSdef
  have hS : MeasurableSet S := hχm (measurableSet_singleton 1)
  have hlin : Measurable fun w : ι → ℝ => ∑ y, c y * w y :=
    Finset.measurable_sum _ fun y _ => (measurable_pi_apply y).const_mul _
  have heq : (fun w => Real.exp (χ w * ∑ y, c y * w y)) =
      fun w => Real.exp (0 + S.indicator (fun w => ∑ y, c y * w y) w) := by
    funext w
    rcases hχ01 w with h | h <;> simp [hSdef, h]
  have h := gauss_symm_freeze_le (ι := ι) Real.exp convexOn_exp Real.continuous_exp 0
    (fun w => ∑ y, c y * w y) hlin (fun w => by simp [Finset.sum_neg_distrib]) S hS
    (fun w => by simp [hSdef, hχeven]) (by simpa using hint)
  rw [← hval, heq]
  simpa using h

/-- The product of `e^{c|g_j(y)|}` over all steps and sites is integrable under the grid law. -/
private theorem condMax_integrable_bound (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (c : ℝ) :
    Integrable (fun ω : GridSpace ι n Ωs => ∏ j : Fin n, ∏ y : ι, Real.exp (c * |ω.2.1 j y|))
      (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss ι) := condMax_stdGauss_prob
  have h1 : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun x => x) (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  have h2 : Integrable (fun w : ι → ℝ => ∏ y, Real.exp (c * |w y|)) (stdGauss ι) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (c * |x|)) fun _ => h1
  have h3 : Integrable (fun x : Fin n → ι → ℝ => ∏ j, ∏ y, Real.exp (c * |x j y|))
      (Measure.pi fun _ : Fin n => stdGauss ι) :=
    Integrable.fintype_prod (f := fun _ (w : ι → ℝ) => ∏ y, Real.exp (c * |w y|)) fun _ => h2
  exact (h3.comp_fst (stdGauss ι)).comp_snd (Measure.pi P)

/-- A weighted prefix sum with weight `s` on `[u, v)` and `0` elsewhere: for `u ≤ k ≤ v` it is
`s` times the sum over `[u, k)`. -/
private theorem condMax_sum_window (f : ℕ → ℝ) (s : ℝ) {u v k : ℕ} (huk : u ≤ k) (hkv : k ≤ v) :
    ∑ j ∈ Finset.range k, (if u ≤ j ∧ j < v then s else 0) * f j =
      s * ∑ j ∈ Finset.Ico u k, f j := by
  rw [← Finset.sum_range_add_sum_Ico _ huk, Finset.mul_sum,
    Finset.sum_eq_zero (fun j hj => by
      have := Finset.mem_range.1 hj
      rw [ite_eq_right (by omega), zero_mul]), zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_Ico.1 hj
  rw [ite_eq_left (by omega)]

/-- A prefix sum of terms that vanish from `n` on: the sum over `[0, k)` equals the sum over
`[0, min k n)`. -/
private theorem condMax_sum_min (f : ℕ → ℝ) {n : ℕ} (hf : ∀ j, n ≤ j → f j = 0) (k : ℕ) :
    ∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.range (min k n), f j := by
  rcases le_total k n with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ← Finset.sum_range_add_sum_Ico _ h,
      Finset.sum_eq_zero (fun j hj => hf j (Finset.mem_Ico.1 hj).1), add_zero]

/-- Maximal inequality for a predictable, symmetrically frozen Gaussian sum with a deterministic
bracket cap `σ²`, on an event `A` of the past at node `k₀` when the coefficients vanish before
`k₀`: `P(A ∩ {∃ k ≤ n, r ≤ M_k}) ≤ e^{−r²/(2σ²)} P(A)`. -/
private theorem condMax_scalar (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (a : ℕ → GridSpace ι n Ωs → ι → ℝ)
    (ha : ∀ j, Measurable[gridPast j] (a j)) (χ : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ)
    (hχm : ∀ j, Measurable[MeasurableSpace.comap Prod.fst (gridPast j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry (χ j)))
    (hχ01 : ∀ j ω w, χ j ω w = 0 ∨ χ j ω w = 1) (hχeven : ∀ j ω w, χ j ω (-w) = χ j ω w)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2)
    (k₀ : ℕ) (ha0 : ∀ j < k₀, ∀ ω y, a j ω y = 0) (A : Set (GridSpace ι n Ωs))
    (hA : MeasurableSet[gridPast k₀] A) :
    (gridMeasure P).real (A ∩ {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * drawAt ω j y}) ≤
      Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (gridMeasure P).real A := by
  have : IsProbabilityMeasure (stdGauss ι) := condMax_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := condMax_stepVarN_nonneg g hγ
  have hvn : ∀ j, ¬ j < n → g.stepVarN γ j = 0 := fun j hj => by
    simp [GridNodes.stepVarN, hj]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = r / σ ^ 2 := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := hlam ▸ div_nonneg hr (sq_nonneg _)
  -- the increments, the sum `M`, its bracket `V` and the exponential process `Z`
  let inc : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ := fun j ω w =>
    χ j ω w * Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * w y
  let M : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => ∑ j ∈ Finset.range k, inc j ω (drawAt ω j)
  let V : ℕ → GridSpace ι n Ωs → ℝ := fun k ω =>
    ∑ j ∈ Finset.range k, g.stepVarN γ j * ∑ y, a j ω y ^ 2
  let Z : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => Real.exp (lam * M k ω - lam ^ 2 / 2 * V k ω)
  -- measurability for the past
  have hpast : ∀ {j k : ℕ}, j ≤ k → ∀ y, Measurable[gridPast k] fun ω => a j ω y :=
    fun h y => (measurable_pi_apply y).comp ((ha _).mono (gridPast_mono h) le_rfl)
  have hVm : ∀ k m, m ≤ k + 1 → Measurable[gridPast k] (V m) := by
    intro k m hm
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 ((Finset.mem_range.1 hj).trans_le hm)
    exact (Finset.measurable_sum _ fun y _ => (hpast hjk y).pow_const 2).const_mul _
  have hMm : ∀ k, Measurable[gridPast k] (M k) := by
    intro k
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hpair : Measurable[gridPast k,
        MeasurableSpace.comap Prod.fst (gridPast j) ⊔
          MeasurableSpace.comap Prod.snd inferInstance]
        fun ω : GridSpace ι n Ωs => (ω, drawAt ω j) :=
      (measurable_id'' (gridPast_mono hjk.le)).prodMk (condMax_measurable_drawAt hjk)
    refine (((hχm j).comp hpair).mul_const _).mul
      (Finset.measurable_sum _ fun y _ => (hpast hjk.le y).mul ?_)
    exact (measurable_pi_apply y).comp (condMax_measurable_drawAt hjk)
  have hZm : ∀ k, Measurable[gridPast k] (Z k) := fun k =>
    (((hMm k).const_mul _).sub ((hVm k k (Nat.le_succ k)).const_mul _)).exp
  -- domination and integrability, from the cap
  have hinc : ∀ j ω w, |inc j ω w| ≤ σ * ∑ y, |w y| := by
    intro j ω w
    have hcoef : ∀ y, Real.sqrt (g.stepVarN γ j) * |a j ω y| ≤ σ := by
      intro y
      by_cases hj : j < n
      · refine (sq_le_sq₀ (by positivity) hσ.le).1 ?_
        rw [mul_pow, Real.sq_sqrt (hv0 j), sq_abs]
        calc g.stepVarN γ j * a j ω y ^ 2 ≤ g.stepVarN γ j * ∑ y, a j ω y ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => a j ω y ^ 2)
                (fun y _ => sq_nonneg _) (Finset.mem_univ y)) (hv0 j)
          _ ≤ ∑ i ∈ Finset.range n, g.stepVarN γ i * ∑ y, a i ω y ^ 2 :=
              Finset.single_le_sum (f := fun i => g.stepVarN γ i * ∑ y, a i ω y ^ 2)
                (fun i _ => mul_nonneg (hv0 i) (Finset.sum_nonneg fun y _ => sq_nonneg _))
                (Finset.mem_range.2 hj)
          _ ≤ σ ^ 2 := hcap ω
      · rw [hvn j hj, Real.sqrt_zero, zero_mul]; exact hσ.le
    have hχ1 : |χ j ω w| ≤ 1 := by rcases hχ01 j ω w with h | h <;> simp [h]
    calc |inc j ω w|
        = |χ j ω w| * (Real.sqrt (g.stepVarN γ j) * |∑ y, a j ω y * w y|) := by
          simp only [inc]
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      _ ≤ 1 * (Real.sqrt (g.stepVarN γ j) * ∑ y, |a j ω y| * |w y|) := by
          refine mul_le_mul hχ1 (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
            (by positivity) zero_le_one
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ ≤ σ * ∑ y, |w y| := by
          rw [one_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcoef y) (abs_nonneg _)
  have hdom : ∀ k ω, Z k ω ≤ ∏ j : Fin n, ∏ y : ι, Real.exp (lam * σ * |ω.2.1 j y|) := by
    intro k ω
    simp only [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have hzero : ∀ j, ¬ j < n → |inc j ω (drawAt ω j)| = 0 := fun j hj => by
      simp [inc, hvn j hj]
    have hM : M k ω ≤ σ * ∑ j : Fin n, ∑ y, |ω.2.1 j y| := by
      calc M k ω ≤ ∑ j ∈ Finset.range k, |inc j ω (drawAt ω j)| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ j ∈ Finset.range (max k n), |inc j ω (drawAt ω j)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left k n))
              fun j _ _ => abs_nonneg _
        _ = ∑ j ∈ Finset.range n, |inc j ω (drawAt ω j)| :=
            (Finset.sum_subset (Finset.range_mono (le_max_right k n)) fun j _ hj =>
              hzero j (by simpa using hj)).symm
        _ ≤ ∑ j ∈ Finset.range n, σ * ∑ y, |drawAt ω j y| :=
            Finset.sum_le_sum fun j _ => hinc j ω _
        _ = σ * ∑ j : Fin n, ∑ y, |ω.2.1 j y| := by
            rw [← Finset.mul_sum,
              ← Fin.sum_univ_eq_sum_range (fun j => ∑ y, |drawAt ω j y|)]
            simp [drawAt]
    have hV0 : 0 ≤ V k ω := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hv0 j) (Finset.sum_nonneg fun y _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hM hlam0
    have h2 : 0 ≤ lam ^ 2 / 2 * V k ω := mul_nonneg (by positivity) hV0
    simp only [← Finset.mul_sum]
    rw [mul_assoc]
    linarith
  have hZint : ∀ k, Integrable (Z k) (gridMeasure P) := by
    intro k
    refine (condMax_integrable_bound P (lam * σ)).mono'
      ((hZm k).mono (gridPast_le k) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hdom k ω
  -- the supermartingale step
  have hstep : ∀ k, (gridMeasure P)[Z (k + 1) | gridPast k] ≤ᵐ[gridMeasure P] Z k := by
    intro k
    by_cases hk : k < n
    swap
    · have heq : Z (k + 1) = Z k := by
        funext ω
        simp [Z, M, V, inc, Finset.sum_range_succ, hvn k hk]
      rw [heq, condExp_of_stronglyMeasurable (gridPast_le k) (hZm k).stronglyMeasurable
        (hZint k)]
    let f : GridSpace ι n Ωs → (ι → ℝ) → ℝ := fun ω w =>
      Real.exp (lam * (M k ω + inc k ω w) - lam ^ 2 / 2 * V (k + 1) ω)
    have hfZ : (fun ω : GridSpace ι n Ωs => f ω (ω.2.1 ⟨k, hk⟩)) = Z (k + 1) := by
      funext ω
      have hd : drawAt ω k = ω.2.1 ⟨k, hk⟩ := by simp [drawAt, hk]
      simp only [f, Z, M, Finset.sum_range_succ, hd]
    have hfm : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
        MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry f) := by
      let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
      have hM1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => M k p.1 :=
        (hMm k).comp measurable_fst
      have hV1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => V (k + 1) p.1 :=
        (hVm k (k + 1) le_rfl).comp measurable_fst
      have hsum : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => ∑ y, a k p.1 y * p.2 y :=
        Finset.measurable_sum _ fun y _ =>
          ((hpast le_rfl y).comp measurable_fst).mul
            ((measurable_pi_apply y).comp measurable_snd)
      have hinc1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => inc k p.1 p.2 :=
        ((hχm k).mul_const _).mul hsum
      exact (((hM1.add hinc1).const_mul _).sub (hV1.const_mul _)).exp
    have hfr := @grid_freeze ι _ n Ωs _ P _ ⟨k, hk⟩ (GridSpace ι n Ωs) (gridPast k)
      (fun ω => ω) measurable_id f hfm (by rw [hfZ]; exact hZint (k + 1))
    have hG : ∀ ω, ∫ w, f ω w ∂stdGauss ι ≤ Z k ω := by
      intro ω
      obtain ⟨c, hc⟩ : ∃ c : ι → ℝ,
          c = fun y => lam * Real.sqrt (g.stepVarN γ k) * a k ω y := ⟨_, rfl⟩
      have hχw : Measurable (χ k ω) :=
        (hχm k).comp (@measurable_prodMk_left _ _ (gridPast k) _ ω)
      have hfact : ∀ w, f ω w = Real.exp (lam * M k ω - lam ^ 2 / 2 * V (k + 1) ω) *
          Real.exp (χ k ω w * ∑ y, c y * w y) := by
        intro w
        have hlin : ∑ y, c y * w y =
            lam * Real.sqrt (g.stepVarN γ k) * ∑ y, a k ω y * w y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by simp only [hc]; ring
        rw [← Real.exp_add, hlin]
        simp only [f, inc]
        congr 1
        ring
      have hsum : (∑ y, c y ^ 2) / 2 =
          lam ^ 2 / 2 * (g.stepVarN γ k * ∑ y, a k ω y ^ 2) := by
        have h : ∑ y, c y ^ 2 = lam ^ 2 * (g.stepVarN γ k * ∑ y, a k ω y ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hc]
          rw [mul_pow, mul_pow, Real.sq_sqrt (hv0 k)]
          ring
        rw [h]; ring
      rw [integral_congr_ae (ae_of_all _ hfact), integral_const_mul]
      calc Real.exp (lam * M k ω - lam ^ 2 / 2 * V (k + 1) ω) *
            ∫ w, Real.exp (χ k ω w * ∑ y, c y * w y) ∂stdGauss ι
          ≤ Real.exp (lam * M k ω - lam ^ 2 / 2 * V (k + 1) ω) *
              Real.exp ((∑ y, c y ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left
              (condMax_frozen_step c (χ k ω) hχw (hχ01 k ω) (hχeven k ω)) (Real.exp_pos _).le
        _ = Z k ω := by
            rw [← Real.exp_add, hsum]
            simp only [Z, V, Finset.sum_range_succ]
            congr 1
            ring
    rw [← hfZ]
    filter_upwards [hfr] with ω hω
    exact hω.trans_le (hG ω)
  have hZsup : Supermartingale Z gridFiltration (gridMeasure P) :=
    supermartingale_nat (fun k => (hZm k).stronglyMeasurable) hZint hstep
  -- the process restarted at node `k₀` and restricted to `A`
  have hA' : ∀ j, MeasurableSet[gridPast (k₀ + j)] A := fun j =>
    gridPast_mono (Nat.le_add_right k₀ j) _ hA
  have hAm : MeasurableSet A := gridPast_le k₀ _ hA
  let 𝓖 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun j => gridPast (k₀ + j)
      mono' := fun _ _ hij => gridPast_mono (by omega)
      le' := fun j => gridPast_le (k₀ + j) }
  let W : ℕ → GridSpace ι n Ωs → ℝ := fun j => A.indicator (Z (k₀ + j))
  have hWsup : Supermartingale W 𝓖 (gridMeasure P) := by
    refine supermartingale_of_setIntegral_succ_le (fun j => ?_) (fun j => ?_) (fun j s hs => ?_)
    · exact ((hZm (k₀ + j)).indicator (hA' j)).stronglyMeasurable
    · exact (hZint (k₀ + j)).indicator hAm
    · simp only [W]
      rw [setIntegral_indicator hAm, setIntegral_indicator hAm]
      exact hZsup.setIntegral_le (Nat.le_succ (k₀ + j)) (hs.inter (hA' j))
  have hMk₀ : ∀ k ≤ k₀, ∀ ω, M k ω = 0 := fun k hk ω =>
    Finset.sum_eq_zero fun j hj => by
      have := ha0 j (lt_of_lt_of_le (Finset.mem_range.1 hj) hk) ω
      simp [inc, this]
  have hZk₀ : ∀ ω, Z k₀ ω = 1 := by
    intro ω
    have hV : V k₀ ω = 0 := Finset.sum_eq_zero fun j hj => by
      simp [ha0 j (Finset.mem_range.1 hj) ω]
    simp [Z, hMk₀ k₀ le_rfl ω, hV]
  -- Ville from node `k₀`
  have hville := ville_supermartingale 𝓖 W hWsup
    (fun j ω => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) n
    (Real.exp (r ^ 2 / (2 * σ ^ 2))) (Real.exp_pos _)
  have hW0 : ∫ ω, W 0 ω ∂gridMeasure P = (gridMeasure P).real A := by
    have hfun : W 0 = A.indicator (1 : GridSpace ι n Ωs → ℝ) := by
      funext ω
      by_cases hω : ω ∈ A
      · simp [W, hω, hZk₀]
      · simp [W, hω]
    rw [hfun, integral_indicator_one hAm]
  have hsub : A ∩ {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * drawAt ω j y} ⊆
      {ω | ∃ j ≤ n, Real.exp (r ^ 2 / (2 * σ ^ 2)) ≤ W j ω} := by
    rintro ω ⟨hωA, k, hk, hr'⟩
    have hMk : r ≤ M k ω := hr'
    by_cases hkk : k ≤ k₀
    · have hr0 : r = 0 := le_antisymm (by rw [hMk₀ k hkk ω] at hMk; exact hMk) hr
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp [W, hωA, hZk₀, hr0]
    · refine ⟨k - k₀, by omega, ?_⟩
      have hk' : k₀ + (k - k₀) = k := by omega
      simp only [W, Set.indicator_of_mem hωA, hk']
      refine Real.exp_le_exp.2 ?_
      have hVk : V k ω ≤ σ ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ =>
          mul_nonneg (hv0 j) (Finset.sum_nonneg fun y _ => sq_nonneg _)).trans (hcap ω)
      have h1 := mul_le_mul_of_nonneg_left hMk hlam0
      have h2 := mul_le_mul_of_nonneg_left hVk (show (0 : ℝ) ≤ lam ^ 2 / 2 by positivity)
      have h3 : lam * r - lam ^ 2 / 2 * σ ^ 2 = r ^ 2 / (2 * σ ^ 2) := by
        rw [hlam]; field_simp; ring
      linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hville.trans_eq ?_)
  rw [hW0, div_eq_mul_inv, mul_comm, ← Real.exp_neg, neg_div]

/-- Primitive maxima on node blocks, conditional on an event `A` of the past at `u 0`:
`P(A ∩ {∃ i < I, ∃ k ∈ [u_i, u_{i+1}], |M_k − M_{u_i}| ≥ r}) ≤ 2I exp(−r²/(2σ²)) P(A)`. -/
theorem grid_condUnitMax :
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    (γ x σ r : ℝ) (I : ℕ) (u : ℕ → ℕ) (a : ℕ → GridSpace ι n Ωs → ι → ℝ)
    (A : Set (GridSpace ι n Ωs)),
    0 < γ → 0 < σ → 0 ≤ r → Monotone u → (∀ j y, Measurable[gridPast j] fun ω => a j ω y) →
    (∀ i < I, ∀ ω, ∑ j ∈ Finset.Ico (u i) (u (i + 1)),
      g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2) →
    MeasurableSet[gridPast (u 0)] A →
    (gridMeasure P).real (A ∩ {ω | ∃ i < I, ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧
      r ≤ |∑ j ∈ Finset.Ico (u i) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|}) ≤
      2 * I * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (gridMeasure P).real A := by
  intro ι _ n Ωs _ P _ g γ x σ r I u a A hγ hσ hr hu ha hbr hA
  have : IsProbabilityMeasure (stdGauss ι) := condMax_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set e := Real.exp (-r ^ 2 / (2 * σ ^ 2)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := condMax_stepVarN_nonneg g hγ
  -- the block weight `s` on `[u_i, u_{i+1})`, `0` elsewhere
  let w : ℕ → ℝ → ℕ → ℝ := fun i s j => if u i ≤ j ∧ j < u (i + 1) then s else 0
  let E : ℕ → ℝ → Set (GridSpace ι n Ωs) := fun i s => {ω | ∃ k ≤ n, r ≤
    ∑ j ∈ Finset.range k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
      ∑ y, w i s j * a j ω y * drawAt ω j y}
  have hE : ∀ i < I, ∀ s : ℝ, s ^ 2 = 1 →
      (gridMeasure P).real (A ∩ E i s) ≤ e * (gridMeasure P).real A := by
    intro i hi s hs
    refine condMax_scalar P g hγ (fun j ω y => w i s j * a j ω y)
      (fun j => by
        let _ := gridPast (ι := ι) (n := n) (Ωs := Ωs) j
        exact Measurable.of_eval fun y => (ha j y).const_mul _) (fun _ _ => boxInd x)
      (fun _ => (condMax_boxInd_measurable x).comp (Measurable.of_comap_le le_sup_right))
      (fun _ _ v => condMax_boxInd_01 x v) (fun _ _ v => condMax_boxInd_neg x v) hσ hr
      (fun ω => ?_) (u 0) (fun j hj ω y => ?_) A hA
    · calc ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, (w i s j * a j ω y) ^ 2
          = ∑ j ∈ (Finset.range n).filter (fun j => u i ≤ j ∧ j < u (i + 1)),
              g.stepVarN γ j * ∑ y, a j ω y ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [w]
            split_ifs
            · simp [mul_pow, hs]
            · simp
        _ ≤ ∑ j ∈ Finset.Ico (u i) (u (i + 1)), g.stepVarN γ j * ∑ y, a j ω y ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => Finset.mem_Ico.2 (Finset.mem_filter.1 hj).2)
              (fun j _ _ => mul_nonneg (hv0 j) (Finset.sum_nonneg fun y _ => sq_nonneg _))
        _ ≤ σ ^ 2 := hbr i hi ω
    · have hnot : ¬ (u i ≤ j ∧ j < u (i + 1)) := fun h =>
        absurd (lt_of_lt_of_le hj ((hu (Nat.zero_le i)).trans h.1)) (lt_irrefl _)
      simp [w, hnot]
  have hsub : {ω | ∃ i < I, ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧
      r ≤ |∑ j ∈ Finset.Ico (u i) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|} ⊆ ⋃ i ∈ Finset.range I, (E i 1 ∪ E i (-1)) := by
    rintro ω ⟨i, hi, k, hk1, hk2, hrk⟩
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, ?_⟩
    set F : ℕ → ℝ := fun j => boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
      ∑ y, a j ω y * drawAt ω j y with hF
    have hterm : ∀ s j, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, w i s j * a j ω y * drawAt ω j y = w i s j * F j := by
      intro s j
      rw [hF]
      simp only
      rw [show ∑ y, w i s j * a j ω y * drawAt ω j y =
          w i s j * ∑ y, a j ω y * drawAt ω j y by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring]
      ring
    have hFn : ∀ s j, n ≤ j → w i s j * F j = 0 := by
      intro s j hj
      have hd : drawAt ω j = 0 := by simp [drawAt, Nat.not_lt.2 hj]
      simp [hF, hd]
    have hsum : ∀ s, ∑ j ∈ Finset.range (min k n), boxInd x (drawAt ω j) *
        Real.sqrt (g.stepVarN γ j) * ∑ y, w i s j * a j ω y * drawAt ω j y =
          s * ∑ j ∈ Finset.Ico (u i) k, F j := by
      intro s
      simp only [hterm]
      rw [← condMax_sum_min _ (hFn s) k]
      exact condMax_sum_window F s hk1 hk2
    rcases le_abs'.1 hrk with h | h
    · refine Or.inr ⟨min k n, min_le_right _ _, ?_⟩
      rw [hsum (-1)]
      linarith
    · refine Or.inl ⟨min k n, min_le_right _ _, ?_⟩
      rw [hsum 1]
      linarith
  have hsub' : A ∩ {ω | ∃ i < I, ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧
      r ≤ |∑ j ∈ Finset.Ico (u i) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|} ⊆
      ⋃ i ∈ Finset.range I, (A ∩ E i 1 ∪ A ∩ E i (-1)) := by
    rintro ω ⟨hωA, hω⟩
    obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.1 (hsub hω)
    refine Set.mem_iUnion₂.2 ⟨i, hi, ?_⟩
    rcases hmem with h | h
    · exact Or.inl ⟨hωA, h⟩
    · exact Or.inr ⟨hωA, h⟩
  calc _ ≤ (gridMeasure P).real (⋃ i ∈ Finset.range I, (A ∩ E i 1 ∪ A ∩ E i (-1))) :=
        measureReal_mono hsub' (measure_ne_top _ _)
    _ ≤ ∑ i ∈ Finset.range I, (gridMeasure P).real (A ∩ E i 1 ∪ A ∩ E i (-1)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range I, 2 * (e * (gridMeasure P).real A) :=
        Finset.sum_le_sum fun i hi => by
          have h1 := hE i (Finset.mem_range.1 hi) 1 (by norm_num)
          have h2 := hE i (Finset.mem_range.1 hi) (-1) (by norm_num)
          have h3 := measureReal_union_le (μ := gridMeasure P) (A ∩ E i 1) (A ∩ E i (-1))
          linarith
    _ = 2 * I * e * (gridMeasure P).real A := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Conditioning on an event of the past keeps a conditional mean zero: if `E[D | m] = 0` under `μ`
and `A` is `m`-measurable with `μ A ≠ 0`, then `E[D | m] = 0` under `μ(· | A)`. -/
private theorem condMax_condExp_zero {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {D : Ω → ℝ} (hD : Integrable D μ)
    (hD0 : μ[D | m] =ᵐ[μ] 0) {A : Set Ω} (hA : MeasurableSet[m] A) (hA0 : μ A ≠ 0) :
    (ProbabilityTheory.cond μ A)[D | m] =ᵐ[ProbabilityTheory.cond μ A] 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ A) := cond_isProbabilityMeasure hA0
  have hDc : Integrable D (ProbabilityTheory.cond μ A) := by
    unfold ProbabilityTheory.cond
    exact hD.restrict.smul_measure (ENNReal.inv_ne_top.2 hA0)
  have hset : ∀ s, MeasurableSet[m] s →
      ∫ x in s, D x ∂ProbabilityTheory.cond μ A = 0 := by
    intro s hs
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict (hm _ hs),
      ← setIntegral_condExp hm hD (hs.inter hA)]
    rw [integral_congr_ae (ae_restrict_of_ae hD0)]
    simp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hDc (fun s _ _ => integrableOn_zero)
    (fun s hs _ => ?_)
    (stronglyMeasurable_zero : StronglyMeasurable[m] (0 : Ω → ℝ)).aestronglyMeasurable).symm
  rw [hset s hs]
  simp

/-- Azuma on the grid, conditional on an event `A` of the past at `k₀`:
`P(A ∩ {max_{j ≤ K}|Y_j| ≥ r}) ≤ 2exp(−r²/(2∑_{j<K} c_j²)) P(A)`. -/
theorem grid_condAzuma :
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k₀ K : ℕ)
    (Y : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ) (A : Set (GridSpace ι n Ωs)),
    (∀ j, Measurable[gridPast (k₀ + j)] (Y j)) → (∀ ω, Y 0 ω = 0) →
    (∀ j ω, |Y (j + 1) ω - Y j ω| ≤ c j) →
    (∀ j, (gridMeasure P)[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0) →
    MeasurableSet[gridPast k₀] A →
    ∀ r : ℝ, 0 < r → (gridMeasure P).real (A ∩ {ω | ∃ j ≤ K, r ≤ |Y j ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * ∑ j ∈ Finset.range K, c j ^ 2)) * (gridMeasure P).real A := by
  intro ι _ n Ωs _ P _ k₀ K Y c A hY hY0 hc hmean hA r hr
  have : IsProbabilityMeasure (stdGauss ι) := condMax_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hAm : MeasurableSet A := gridPast_le k₀ _ hA
  by_cases hA0 : gridMeasure P A = 0
  · have h0 : (gridMeasure P).real A = 0 := by rw [measureReal_def, hA0]; rfl
    have h1 := measureReal_mono (μ := gridMeasure P)
      (Set.inter_subset_left : A ∩ {ω | ∃ j ≤ K, r ≤ |Y j ω|} ⊆ A) (measure_ne_top _ _)
    rw [h0] at h1 ⊢
    rw [mul_zero]
    exact h1
  · have : IsProbabilityMeasure (ProbabilityTheory.cond (gridMeasure P) A) :=
      cond_isProbabilityMeasure hA0
    let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
      { seq := fun j => gridPast (k₀ + j)
        mono' := fun _ _ hij => gridPast_mono (by omega)
        le' := fun j => gridPast_le (k₀ + j) }
    have hD : ∀ j, Measurable fun ω => Y (j + 1) ω - Y j ω := fun j =>
      ((hY (j + 1)).mono (gridPast_le _) le_rfl).sub ((hY j).mono (gridPast_le _) le_rfl)
    have hDint : ∀ j, Integrable (fun ω => Y (j + 1) ω - Y j ω) (gridMeasure P) := fun j =>
      Integrable.of_bound (hD j).aestronglyMeasurable (c j) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hc j ω)
    have hmean' : ∀ j, (ProbabilityTheory.cond (gridMeasure P) A)[fun ω => Y (j + 1) ω - Y j ω |
        gridPast (k₀ + j)] =ᵐ[ProbabilityTheory.cond (gridMeasure P) A] 0 := fun j =>
      condMax_condExp_zero (gridPast_le (k₀ + j)) (hDint j) (hmean j)
        (gridPast_mono (Nat.le_add_right k₀ j) _ hA) hA0
    have h := freedman_maximal (P := ProbabilityTheory.cond (gridMeasure P) A) 𝓕 Y
      (fun j => c j ^ 2) 0 K hY hY0 le_rfl (fun j => sq_nonneg _)
      (fun j _ t _ => (condMax_hoeffding (gridPast_le (k₀ + j)) (hD j) (hc j) (hmean' j) t).1)
      (fun j _ t _ => by
        refine (condMax_hoeffding (gridPast_le (k₀ + j)) (hD j) (hc j) (hmean' j) t).2.trans
          (ae_of_all _ fun ω => le_of_eq ?_)
        simp)
      r hr.le
    have h2 : (ProbabilityTheory.cond (gridMeasure P) A).real {ω | ∃ j ≤ K, r ≤ |Y j ω|} ≤
        2 * Real.exp (-r ^ 2 / (2 * ∑ j ∈ Finset.range K, c j ^ 2)) :=
      h.trans_eq (by simp)
    have hAr : 0 < (gridMeasure P).real A := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
    have hrel : (ProbabilityTheory.cond (gridMeasure P) A).real {ω | ∃ j ≤ K, r ≤ |Y j ω|} =
        (gridMeasure P).real (A ∩ {ω | ∃ j ≤ K, r ≤ |Y j ω|}) / (gridMeasure P).real A := by
      rw [measureReal_def, measureReal_def, cond_apply hAm, ENNReal.toReal_mul,
        ENNReal.toReal_inv, inv_mul_eq_div, measureReal_def]
    rw [hrel, div_le_iff₀ hAr] at h2
    exact h2

end Anderson2D.Grid
