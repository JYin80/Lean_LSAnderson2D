module

public import Anderson2D.Grid.Space
public import Anderson2D.Grid.Freedman
public import Anderson2D.Grid.Scalar

/-!
# Azuma's inequality and block maxima on the node grid

Azuma's maximal inequality for martingales adapted to the past of the node grid, with
deterministic bounds on the increments, and the tail of the maxima of a Gaussian primitive with
box-truncated draws, restarted on deterministic node blocks with bounded bracket.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Grid

open scoped Classical in
/-- The box indicator `1{|w_y| ≤ x for all y}` of a frozen step. -/
def boxInd {ι : Type*} [Fintype ι] (x : ℝ) (w : ι → ℝ) : ℝ := if ∀ y, |w y| ≤ x then 1 else 0

section BoxInd

variable {ι : Type*} [Fintype ι]

/-- The box indicator is Borel. -/
private theorem azuma_boxInd_measurable (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- The box indicator takes the values `0` and `1`. -/
private theorem azuma_boxInd_01 (x : ℝ) (w : ι → ℝ) : boxInd x w = 0 ∨ boxInd x w = 1 := by
  unfold boxInd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The box indicator is even. -/
private theorem azuma_boxInd_neg (x : ℝ) (w : ι → ℝ) : boxInd x (-w) = boxInd x w := by
  simp [boxInd, abs_neg]

end BoxInd

/-- Convexity of `exp` on `[−c, c]`: for `|d| ≤ c`, `e^{td} ≤ cosh(tc) + s d` with the slope
`s = sinh(tc)/c` (and `s = 0` if `c = 0`). -/
private theorem azuma_exp_le {c d : ℝ} (t : ℝ) (hd : |d| ≤ c) :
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
private theorem azuma_hoeffding {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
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
    (ae_of_all _ fun ω => azuma_exp_le t (hDc ω))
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

/-- Azuma on the grid: a martingale from node `k₀` with deterministic increment bounds
`|Y_{j+1} − Y_j| ≤ c_j` has `P(max_{j ≤ K}|Y_j| ≥ r) ≤ 2exp(−r²/(2∑_{j<K} c_j²))`. -/
theorem grid_azuma :
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k₀ K : ℕ)
    (Y : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ),
    (∀ j, Measurable[gridPast (k₀ + j)] (Y j)) → (∀ ω, Y 0 ω = 0) →
    (∀ j ω, |Y (j + 1) ω - Y j ω| ≤ c j) →
    (∀ j, (gridMeasure P)[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0) →
    ∀ r : ℝ, 0 < r → (gridMeasure P).real {ω | ∃ j ≤ K, r ≤ |Y j ω|} ≤
      2 * Real.exp (-r ^ 2 / (2 * ∑ j ∈ Finset.range K, c j ^ 2)) := by
  intro ι _ n Ωs _ P _ k₀ K Y c hY hY0 hc hmean r hr
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun j => gridPast (k₀ + j)
      mono' := fun _ _ hij => gridPast_mono (by omega)
      le' := fun j => gridPast_le (k₀ + j) }
  have hD : ∀ j, Measurable fun ω => Y (j + 1) ω - Y j ω := fun j =>
    ((hY (j + 1)).mono (gridPast_le _) le_rfl).sub ((hY j).mono (gridPast_le _) le_rfl)
  have h := freedman_maximal (P := gridMeasure P) 𝓕 Y (fun j => c j ^ 2) 0 K
    hY hY0 le_rfl (fun j => sq_nonneg _)
    (fun j _ t _ => (azuma_hoeffding (gridPast_le (k₀ + j)) (hD j) (hc j) (hmean j) t).1)
    (fun j _ t _ => by
      refine (azuma_hoeffding (gridPast_le (k₀ + j)) (hD j) (hc j) (hmean j) t).2.trans
        (ae_of_all _ fun ω => le_of_eq ?_)
      simp)
    r hr.le
  refine h.trans (le_of_eq ?_)
  simp

/-- A weighted prefix sum with weight `s` on `[u, v)` and `0` elsewhere: for `u ≤ k ≤ v` it is
`s` times the sum over `[u, k)`. -/
private theorem azuma_sum_window (f : ℕ → ℝ) (s : ℝ) {u v k : ℕ} (huk : u ≤ k) (hkv : k ≤ v) :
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
private theorem azuma_sum_min (f : ℕ → ℝ) {n : ℕ} (hf : ∀ j, n ≤ j → f j = 0) (k : ℕ) :
    ∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.range (min k n), f j := by
  rcases le_total k n with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ← Finset.sum_range_add_sum_Ico _ h,
      Finset.sum_eq_zero (fun j hj => hf j (Finset.mem_Ico.1 hj).1), add_zero]

/-- Primitive maxima on deterministic node blocks `[u_i, u_{i+1}]` (unit intervals): with
bracket at most `σ²` on each block, the restarted primitive has
`P(∃ i < I, ∃ k ∈ [u_i, u_{i+1}], |M_k − M_{u_i}| ≥ r) ≤ 2I exp(−r²/(2σ²))`. -/
theorem grid_unitMax :
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    (γ x σ r : ℝ) (I : ℕ) (u : ℕ → ℕ) (a : ℕ → GridSpace ι n Ωs → ι → ℝ),
    0 < γ → 0 < σ → 0 ≤ r → Monotone u → (∀ j y, Measurable[gridPast j] fun ω => a j ω y) →
    (∀ i < I, ∀ ω, ∑ j ∈ Finset.Ico (u i) (u (i + 1)),
      g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2) →
    (gridMeasure P).real {ω | ∃ i < I, ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧
      r ≤ |∑ j ∈ Finset.Ico (u i) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|} ≤ 2 * I * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
  intro ι _ n Ωs _ P _ g γ x σ r I u a hγ hσ hr _ ha hbr
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set e := Real.exp (-r ^ 2 / (2 * σ ^ 2)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := by
    intro j
    unfold GridNodes.stepVarN
    split_ifs with h
    · unfold GridNodes.stepVar remVar
      have h1 : g.time (Fin.castSucc ⟨j, h⟩) ≤ g.time (Fin.succ ⟨j, h⟩) :=
        g.strictMono.monotone Fin.castSucc_lt_succ.le
      have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
      nlinarith
    · exact le_rfl
  -- the block weight `s` on `[u_i, u_{i+1})`, `0` elsewhere
  let w : ℕ → ℝ → ℕ → ℝ := fun i s j => if u i ≤ j ∧ j < u (i + 1) then s else 0
  let E : ℕ → ℝ → Set (GridSpace ι n Ωs) := fun i s => {ω | ∃ k ≤ n, r ≤
    ∑ j ∈ Finset.range k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
      ∑ y, w i s j * a j ω y * drawAt ω j y}
  have hE : ∀ i < I, ∀ s : ℝ, s ^ 2 = 1 → gridMeasure P (E i s) ≤ ENNReal.ofReal e := by
    intro i hi s hs
    refine grid_scalar_maximal P g hγ (fun j ω y => w i s j * a j ω y)
      (fun j => by
        let _ := gridPast (ι := ι) (n := n) (Ωs := Ωs) j
        exact Measurable.of_eval fun y => (ha j y).const_mul _) (fun _ _ => boxInd x)
      (fun _ => (azuma_boxInd_measurable x).comp (Measurable.of_comap_le le_sup_right))
      (fun _ _ v => azuma_boxInd_01 x v) (fun _ _ v => azuma_boxInd_neg x v) hσ hr
      (fun ω => ?_)
    calc ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, (w i s j * a j ω y) ^ 2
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
      rw [← azuma_sum_min _ (hFn s) k]
      exact azuma_sum_window F s hk1 hk2
    rcases le_abs'.1 hrk with h | h
    · refine Or.inr ⟨min k n, min_le_right _ _, ?_⟩
      rw [hsum (-1)]
      linarith
    · refine Or.inl ⟨min k n, min_le_right _ _, ?_⟩
      rw [hsum 1]
      linarith
  have hμ : gridMeasure P {ω | ∃ i < I, ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧
      r ≤ |∑ j ∈ Finset.Ico (u i) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|} ≤ ENNReal.ofReal (2 * I * e) := by
    calc _ ≤ gridMeasure P (⋃ i ∈ Finset.range I, (E i 1 ∪ E i (-1))) := measure_mono hsub
      _ ≤ ∑ i ∈ Finset.range I, gridMeasure P (E i 1 ∪ E i (-1)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.range I, ENNReal.ofReal (2 * e) :=
          Finset.sum_le_sum fun i hi => by
            rw [two_mul, ENNReal.ofReal_add he0 he0]
            exact (measure_union_le _ _).trans
              (add_le_add (hE i (Finset.mem_range.1 hi) 1 (by norm_num))
                (hE i (Finset.mem_range.1 hi) (-1) (by norm_num)))
      _ = ENNReal.ofReal (2 * I * e) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμ

end Anderson2D.Grid
