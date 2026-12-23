module

public import Anderson2D.Profiles.SpatialPortions

/-!
# The groups of Section 44.1.5 on the pieces

The pieces `X[a, c]` (a unit time slice of `b₀` and an offset chunk of length at most one), their
structural and ambient bounds, the additivity of the bracket and of `𝓕` over the pieces, and the
groups of three portions on every piece with summed central mass at least a fixed share of `𝓕`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The bracket of §44.1.1 [step:FS1] -/

section Bracket

private theorem sgr_box_sub (N : ℕ) : torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem sgr_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (sgr_box_sub N)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

private theorem sgr_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

variable {X : FSData}

private theorem sgr_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) : spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

private theorem sgr_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem sgr_good_of {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) {M : ℝ}
    (hb : ∀ q z, 0 ≤ Φ q z ∧ Φ q z ≤ M) : spatialProduct_good X Φ :=
  ⟨hm, M, fun q z _ => abs_le.2 ⟨by linarith [(hb q z).1, (hb q z).2], (hb q z).2⟩⟩

/-- Interval integrability in the offset and integrability of the offset integral. -/
private theorem sgr_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧ Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sgr_box_fin _).ne
  obtain ⟨hm, B, hB⟩ := h
  set Φ' : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z => if z ∈ Set.Icc 0 X.Z then Φ q z else 0
    with hΦ'
  have hm' : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ' w.1 w.2 :=
    Measurable.ite (measurable_snd measurableSet_Icc) hm measurable_const
  have hB' : ∀ q z, |Φ' q z| ≤ max B 0 := fun q z => by
    simp only [hΦ']
    split_ifs with hz
    · exact (hB q z hz).trans (le_max_left _ _)
    · simp
  have heq : ∀ q, ∫ z in (0 : ℝ)..X.Z, Φ q z = ∫ z in Set.Ioc 0 X.Z, Φ' q z := fun q => by
    rw [intervalIntegral.integral_of_le hZ]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    simp only [hΦ', Set.Ioc_subset_Icc_self hz, ite_true]
  have hIoc : volume (Set.Ioc (0 : ℝ) X.Z) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine ⟨fun q => ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hZ]
    have hi : IntegrableOn (Φ' q) (Set.Ioc 0 X.Z) :=
      sgr_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
    refine hi.congr_fun (fun z hz => ?_) measurableSet_Ioc
    simp only [hΦ', Set.Ioc_subset_Icc_self hz, ite_true]
  · simp_rw [heq]
    have hmeas : Measurable fun q => ∫ z in Set.Ioc 0 X.Z, Φ' q z :=
      (hm'.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc 0 X.Z))).measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max B 0 * volume.real (Set.Ioc 0 X.Z))
      (ae_of_all _ fun q => ?_)
    exact norm_setIntegral_le_of_norm_le_const hIoc fun z _ =>
      (Real.norm_eq_abs _).le.trans (hB' q z)

private theorem sgr_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hii, hHi⟩ := sgr_good_int hA hZ hΨ
  unfold FSData.brk FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun q => ?_) hHi.integrableOn
    (ae_of_all _ fun q => ?_)
  · exact intervalIntegral.integral_nonneg hZ fun z hz => (h q z hz).1
  · dsimp only
    rw [intervalIntegral.integral_of_le hZ, intervalIntegral.integral_of_le hZ]
    exact integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz =>
      (h q z (Set.Ioc_subset_Icc_self hz)).1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hZ).1 (hii q))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz =>
        (h q z (Set.Ioc_subset_Icc_self hz)).2)

private theorem sgr_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem sgr_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := sgr_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := sgr_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  rw [← mul_add, ← integral_add I1.integrableOn I2.integrableOn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_add (i1 q) (i2 q))

private theorem sgr_brk_nonneg (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, 0 ≤ Φ q z) : 0 ≤ X.brk Φ := by
  unfold FSData.brk FSData.avg
  refine mul_nonneg (by positivity) (integral_nonneg fun q => ?_)
  exact intervalIntegral.integral_nonneg hZ fun z _ => h q z

/-- A pointwise bound by `c₁Ψ₁ + c₂Ψ₂` on `[0, Z]` gives the same bound for the brackets. -/
private theorem sgr_brk_le2 (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ₁ Ψ₂ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (c₁ c₂ : ℝ) (g1 : spatialProduct_good X Ψ₁)
    (g2 : spatialProduct_good X Ψ₂)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ c₁ * Ψ₁ q z + c₂ * Ψ₂ q z) :
    X.brk Φ ≤ c₁ * X.brk Ψ₁ + c₂ * X.brk Ψ₂ := by
  have g1' := sgr_good_smul c₁ g1
  have g2' := sgr_good_smul c₂ g2
  refine (sgr_brk_mono hA hZ (sgr_good_add g1' g2') h).trans (le_of_eq ?_)
  rw [sgr_brk_add hA hZ g1' g2', sgr_brk_smul, sgr_brk_smul]

end Bracket

/-! ### Matrix entries and the profile of (44.1) [eq:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem sgr_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem sgr_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    scatW S i k ≤ 4 := by
  unfold scatW
  have h1 : ‖(S - 1) i k‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have h2 := entry_norm_bound_of_unitary hS i k
    have h3 : ‖(1 : Matrix ι ι ℂ) i k‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    linarith
  nlinarith [norm_nonneg ((S - 1) i k)]

omit [Fintype ι] in
private theorem sgr_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem sgr_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => sgr_W_nonneg S i k

private theorem sgr_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (sgr_W_nonneg S i k) (sgr_alpha_nonneg S i)

private theorem sgr_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

private theorem sgr_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ (Fintype.card ι : ℝ) * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => sgr_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

/-- `W_{ik} = α_i P_{ik}`. -/
private theorem sgr_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sgr_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

end Entries

section Profile

private theorem sgr_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem sgr_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem sgr_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (sgr_psi_nonneg hβ b r)

private theorem sgr_Q_pos {β : ℝ} (hβ : 0 < β) (b : ℝ) {r : ℝ} (hr : 0 < r) : 0 < fsQ β b r := by
  unfold fsQ fsPsi
  simp only [hr, ↓reduceIte]
  positivity

private theorem sgr_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem sgr_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (sgr_psi_meas β)

private theorem sgr_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem sgr_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

/-- `r_{ab} ≤ N`. -/
private theorem sgr_r_le {N : ℕ} [NeZero N] (a b : Site N) : ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

/-- `Q(r) ≤ N² β/2` for `r ≤ N`. -/
private theorem sgr_Q_le {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) {N : ℕ} [NeZero N] (i k : Site N) :
    fsQ β b ‖siteVec N i - siteVec N k‖ ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsQ
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (sgr_r_le i k) 2) (sgr_psi_le hβ _ _)
    (sgr_psi_nonneg hβ _ _) (by positivity)

/-- `E_j ≤ N² β/2`. -/
private theorem sgr_E_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    (hβ : 0 ≤ β) (b : ℝ) (j : Site N) : fsE S β b j ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsE
  calc ∑ k, scatP S j k * fsQ β b ‖siteVec N j - siteVec N k‖
      ≤ ∑ k, scatP S j k * ((N : ℝ) ^ 2 * (β / 2)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sgr_Q_le hβ b j k)
          (sgr_P_nonneg S j k)
    _ ≤ 1 * ((N : ℝ) ^ 2 * (β / 2)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sgr_sumP_le S j) (by positivity)
    _ = _ := one_mul _

end Profile

/-! ### Measurability of the row data -/

section Meas

open scoped Classical

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}
  {b : α → ℝ} {β : ℝ}

omit [NeZero N] in
private theorem sgr_W_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem sgr_alpha_meas (hS : ∀ i k, Measurable fun p => S p i k) (i : Site N) :
    Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => sgr_W_meas hS i k

private theorem sgr_P_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatP (S p) i k :=
  (sgr_W_meas hS i k).div (sgr_alpha_meas hS i)

private theorem sgr_E_meas (hS : ∀ i k, Measurable fun p => S p i k) (hb : Measurable b)
    (β : ℝ) (j : Site N) : Measurable fun p => fsE (S p) β (b p) j := by
  unfold fsE
  exact Finset.measurable_sum _ fun k _ => (sgr_P_meas hS j k).mul
    ((sgr_Q_meas β).comp (hb.prodMk measurable_const))

private theorem sgr_L_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (j : Site N) : Measurable fun w => fsL (S w) β (b w) j := by
  unfold fsL
  exact Finset.measurable_sum _ fun k _ => (sgr_P_meas hS j k).mul
    (((sgr_Q_meas β).comp (hb.prodMk measurable_const)).sqrt)

private theorem sgr_wH_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wH (scatW (S w)) i k := by
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := sgr_W_meas hS
  unfold wH wQ wAlpha
  fun_prop

private theorem sgr_gamma {β : ℝ} (hβ8 : β ≤ Real.log 2 / 8) : 1 ≤ 2 - β / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]
    linarith
  linarith

omit [NeZero N] in
/-- `Q(2^j) ≤ Q(2^k)` for `j ≤ k`. -/
private theorem sgr_Q_mono {β b : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) {j k : ℤ}
    (hjk : j ≤ k) : fsQ β b ((2 : ℝ) ^ j) ≤ fsQ β b ((2 : ℝ) ^ k) := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have hv : (1 : ℝ) ≤ 2 ^ (k - j) := one_le_zpow₀ one_le_two (by omega)
  have h := (fsQ_ratio (b := b) hβ hr hv).1
  rw [← zpow_add₀ two_ne_zero, sub_add_cancel] at h
  have h1 : 1 ≤ ((2 : ℝ) ^ (k - j)) ^ (2 - β / Real.log 2) :=
    Real.one_le_rpow hv (by linarith [sgr_gamma hβ8])
  nlinarith [sgr_Q_nonneg hβ.le b ((2 : ℝ) ^ j)]

omit [NeZero N] in
/-- The dyadic levels below `E > 0` form a nonempty set bounded above. -/
private theorem sgr_set_facts {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) :
    ({k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E}).Nonempty ∧
      BddAbove {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := by
  have hQ1 : 0 < fsQ β b 1 := sgr_Q_pos hβ b one_pos
  have hγ := sgr_gamma hβ8
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (E / fsQ β b 1) (fsQ β b 1 / E))
    (one_lt_two : (1 : ℝ) < 2)
  have hn1 : E / fsQ β b 1 < 2 ^ n := (le_max_left _ _).trans_lt hn
  have hn2 : fsQ β b 1 / E < 2 ^ n := (le_max_right _ _).trans_lt hn
  have hv : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hvv : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ (2 - β / Real.log 2) := by
    calc (2 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv hγ
  refine ⟨⟨-(n : ℤ), ?_⟩, ⟨n, fun k hk => ?_⟩⟩
  · change fsQ β b ((2 : ℝ) ^ (-(n : ℤ))) ≤ E
    have hu0 : (0 : ℝ) < 2 ^ (-(n : ℤ)) := by positivity
    have h := (fsQ_ratio (b := b) hβ hu0 hv).1
    have e : (2 : ℝ) ^ n * 2 ^ (-(n : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    rw [e] at h
    have h2 : (2 : ℝ) ^ n * fsQ β b ((2 : ℝ) ^ (-(n : ℤ))) ≤ fsQ β b 1 :=
      le_trans (mul_le_mul_of_nonneg_right hvv (sgr_Q_nonneg hβ.le _ _)) h
    rw [div_lt_iff₀ hE] at hn2
    nlinarith [sgr_Q_nonneg hβ.le b ((2 : ℝ) ^ (-(n : ℤ)))]
  · simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    have h := (fsQ_ratio (b := b) hβ one_pos hv).1
    rw [mul_one] at h
    have h3 : fsQ β b ((2 : ℝ) ^ (n : ℤ)) ≤ fsQ β b ((2 : ℝ) ^ k) := sgr_Q_mono hβ hβ8 hlt.le
    rw [zpow_natCast] at h3
    rw [div_lt_iff₀ hQ1] at hn1
    nlinarith [mul_le_mul_of_nonneg_right hvv hQ1.le]

omit [NeZero N] in
/-- For `E > 0`, `sup{k : Q(2^k) ≤ E} = k` exactly when `Q(2^k) ≤ E < Q(2^{k+1})`. -/
private theorem sgr_radius_char {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) (k : ℤ) :
    sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} = k ↔
      (fsQ β b ((2 : ℝ) ^ k) ≤ E ∧ E < fsQ β b ((2 : ℝ) ^ (k + 1))) := by
  obtain ⟨hne, hbdd⟩ := sgr_set_facts (b := b) hβ hβ8 hE
  constructor
  · intro h
    have hm := Int.csSup_mem hne hbdd
    rw [h] at hm
    refine ⟨hm, ?_⟩
    by_contra hc
    push Not at hc
    have := le_csSup hbdd (show k + 1 ∈ {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} from hc)
    omega
  · rintro ⟨h1, h2⟩
    have hle : k ≤ sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := le_csSup hbdd h1
    by_contra hne'
    have hlt : k + 1 ≤ sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := by omega
    have hm := Int.csSup_mem hne hbdd
    simp only [Set.mem_ofPred_eq] at hm
    have := sgr_Q_mono (b := b) hβ hβ8 hlt
    linarith

/-- The row radius is measurable. -/
private theorem sgr_R_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (j : Site N) :
    Measurable fun w => rowRadius (S w) β (b w) j := by
  set e : α → ℝ := fun w => fsE (S w) β (b w) j with he
  have hem : Measurable e := sgr_E_meas hS hb β j
  set K : α → ℤ := fun w => sSup {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} with hK
  have hQk : ∀ k : ℤ, Measurable fun w => fsQ β (b w) ((2 : ℝ) ^ k) := fun k =>
    (sgr_Q_meas β).comp (hb.prodMk measurable_const)
  have hKm : Measurable K := by
    refine measurable_to_countable' fun k => ?_
    have : K ⁻¹' {k} = ({w | 0 < e w} ∩ ({w | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} ∩
        {w | e w < fsQ β (b w) ((2 : ℝ) ^ (k + 1))})) ∪ ({w | e w ≤ 0} ∩ {_w | (0 : ℤ) = k}) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hK, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      by_cases hw : 0 < e w
      · simp only [hw, true_and, not_le.2 hw, false_and, or_false]
        exact sgr_radius_char hβ hβ8 hw k
      · have hemp : {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} = ∅ := by
          ext k'
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (not_lt.1 hw) (sgr_Q_pos hβ _ (by positivity))
        simp only [hw, false_and, not_lt.1 hw, true_and, false_or, hemp, Int.csSup_empty]
    rw [this]
    refine MeasurableSet.union ((measurableSet_lt measurable_const hem).inter
      ((measurableSet_le (hQk k) hem).inter (measurableSet_lt hem (hQk (k + 1)))))
      ((measurableSet_le hem measurable_const).inter ?_)
    by_cases h0 : (0 : ℤ) = k
    · simp [h0]
    · simp [h0]
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp hKm

private theorem sgr_logb_meas {f : α → ℝ} (hf : Measurable f) :
    Measurable fun w => Real.logb 2 (f w) := by
  unfold Real.logb
  exact (Real.measurable_log.comp hf).div_const _

private theorem sgr_win_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (a h : ℝ) (j : Site N) :
    MeasurableSet {w | IsWindowRow (S w) β (b w) a h j} := by
  have hE := sgr_E_meas hS hb β j
  have hR := sgr_R_meas hS hb hβ hβ8 j
  have h1 : Measurable fun w => a * Real.sqrt (fsE (S w) β (b w) j) := measurable_const.mul hE.sqrt
  have h2 : Measurable fun w => |Real.logb 2 (rowRadius (S w) β (b w) j) - b w| :=
    continuous_abs.measurable.comp ((sgr_logb_meas hR).sub hb)
  exact ((measurableSet_lt measurable_const hE).inter (measurableSet_le h1
    (sgr_L_meas hS hb j))).inter (measurableSet_le h2 measurable_const)

end Meas

/-! ### One step: the integrands of `ν` and `μ` -/

section OneStep

open scoped Classical

variable {Y : FSData}

private theorem sgr_S_meas (hA : Y.Admissible) (i k : Site Y.N) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.S w.1.1 i k :=
  (hA.meas i k).comp measurable_fst.fst

private theorem sgr_b_meas (hA : Y.Admissible) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.b₀ w.1.1.2 + w.2 :=
  (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd

private theorem sgr_spread (hA : Y.Admissible) (hAmb : Y.Ambient) :
    IsSpreadKernel Y.N 15 (2 ^ Y.m) Y.G := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  exact isSpreadKernel_gKer hAmb.scale hg

/-- `0 ≤ G_j Q(R_j) ≤ 15 R_m⁻² N² β/2` on rows with `E_j > 0`. -/
private theorem sgr_GQ_bd (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (p : Y.Ω × ℝ) (y : ℝ × ℝ) (b : ℝ) (j : Site Y.N)
    (hE : 0 < fsE (Y.S p) Y.beta b j) :
    0 ≤ Y.G y j * fsQ Y.beta b (rowRadius (Y.S p) Y.beta b j) ∧
      Y.G y j * fsQ Y.beta b (rowRadius (Y.S p) Y.beta b j) ≤
        15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) := by
  have hG := sgr_spread hA hAmb
  have hQ := (rowRadius_spec (Y.S p) hβ hβ8 hE).2.1
  exact sgr_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩ ⟨sgr_Q_nonneg hβ.le _ _,
    hQ.trans (sgr_E_le _ hβ.le _ j)⟩

end OneStep

/-! ### Sub-intervals of the offset range -/

section SubInt

variable {X : FSData}

/-- Interval integrability on `[u, v] ⊆ [0, Z]` and integrability of the integral over `[u, v]`. -/
private theorem sgr_good_sub (hA : X.Admissible) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ X.Z) :
    (∀ q, IntervalIntegrable (Φ q) volume u v) ∧ Integrable (fun q => ∫ z in u..v, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sgr_box_fin _).ne
  obtain ⟨hm, B, hB⟩ := h
  set Φ' : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z => if z ∈ Set.Icc 0 X.Z then Φ q z else 0
    with hΦ'
  have hm' : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ' w.1 w.2 :=
    Measurable.ite (measurable_snd measurableSet_Icc) hm measurable_const
  have hB' : ∀ q z, |Φ' q z| ≤ max B 0 := fun q z => by
    simp only [hΦ']
    split_ifs with hz
    · exact (hB q z hz).trans (le_max_left _ _)
    · simp
  have hsub : ∀ z ∈ Set.Ioc u v, z ∈ Set.Icc 0 X.Z := fun z hz =>
    ⟨hu.trans hz.1.le, hz.2.trans hv⟩
  have heq : ∀ q, ∫ z in u..v, Φ q z = ∫ z in Set.Ioc u v, Φ' q z := fun q => by
    rw [intervalIntegral.integral_of_le huv]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    simp only [hΦ', hsub z hz, ite_true]
  have hIoc : volume (Set.Ioc u v) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine ⟨fun q => ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    have hi : IntegrableOn (Φ' q) (Set.Ioc u v) :=
      sgr_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
    refine hi.congr_fun (fun z hz => ?_) measurableSet_Ioc
    simp only [hΦ', hsub z hz, ite_true]
  · simp_rw [heq]
    have hmeas : Measurable fun q => ∫ z in Set.Ioc u v, Φ' q z :=
      (hm'.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc u v))).measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max B 0 * volume.real (Set.Ioc u v))
      (ae_of_all _ fun q => ?_)
    exact norm_setIntegral_le_of_norm_le_const hIoc fun z _ =>
      (Real.norm_eq_abs _).le.trans (hB' q z)

/-- The site energy `Σ_i d_i` is integrable and nonnegative. -/
private theorem sgr_energy_int (hA : X.Admissible) :
    Integrable (fun p => ∑ i, rowEn (scatW (X.S p)) (siteVec X.N) i) X.κ ∧
      ∀ p, 0 ≤ ∑ i, rowEn (scatW (X.S p)) (siteVec X.N) i := by
  have := hA.fin
  have hW : ∀ i k, Measurable fun p => scatW (X.S p) i k := sgr_W_meas hA.meas
  have hterm : ∀ p i k, 0 ≤ scatW (X.S p) i k * ‖siteVec X.N i - siteVec X.N k‖ ^ 2 ∧
      scatW (X.S p) i k * ‖siteVec X.N i - siteVec X.N k‖ ^ 2 ≤ 4 * (X.N : ℝ) ^ 2 := fun p i k =>
    sgr_mul_bd ⟨sgr_W_nonneg _ i k, sgr_W_le (hA.unitary p) i k⟩
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (sgr_r_le i k) 2⟩
  have hbd : ∀ p, 0 ≤ ∑ i, rowEn (scatW (X.S p)) (siteVec X.N) i ∧
      ∑ i, rowEn (scatW (X.S p)) (siteVec X.N) i ≤
        Fintype.card (Site X.N) * (Fintype.card (Site X.N) * (4 * (X.N : ℝ) ^ 2)) := fun p =>
    sgr_sum_bd _ (by positivity) fun i _ => sgr_sum_bd _ (by positivity) fun k _ => hterm p i k
  refine ⟨Integrable.of_bound ?_ (Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
    (4 * (X.N : ℝ) ^ 2))) (ae_of_all _ fun p => ?_), fun p => (hbd p).1⟩
  · unfold rowEn
    exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (hW i k).mul_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (hbd p).1]
    exact (hbd p).2

/-- `profU ψ b r = Q(r)` for the profile of (44.1). -/
private theorem sgr_profU (b r : ℝ) : profU X.psi b r = fsQ X.beta b r := by
  unfold profU fsQ fsPsi FSData.psi
  split_ifs <;> simp

/-- The integrand of `𝓕` is good and nonnegative. -/
private theorem sgr_FF_good (hA : X.Admissible) (hAmb : X.Ambient) :
    spatialProduct_good X (fun q z => wEnergy (X.S q.1) (X.wt q z)) ∧
      ∀ q z, 0 ≤ wEnergy (X.S q.1) (X.wt q z) := by
  have hS := sgr_S_meas hA
  have hb := sgr_b_meas hA
  have hG := sgr_spread hA hAmb
  have hβ : 0 ≤ X.beta := by
    unfold FSData.beta FSData.h
    exact div_nonneg zero_le_one (Real.log_nonneg (by
      have h1 := hAmb.logN
      have h2 : 0 ≤ Real.log X.N := Real.log_natCast_nonneg X.N
      linarith))
  set M := 4 * (15 / ((2 : ℝ) ^ X.m) ^ 2 * ((X.N : ℝ) ^ 2 * (X.beta / 2)))
  have hterm : ∀ (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (i k : Site X.N),
      0 ≤ scatW (X.S q.1) i k * X.wt q z i k ∧ scatW (X.S q.1) i k * X.wt q z i k ≤ M :=
    fun q z i k => by
    unfold FSData.wt oneWeight
    rw [sgr_profU]
    exact sgr_mul_bd ⟨sgr_W_nonneg _ i k, sgr_W_le (hA.unitary q.1) i k⟩
      (sgr_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩ ⟨sgr_Q_nonneg hβ _ _, sgr_Q_le hβ _ i k⟩)
  have hbd : ∀ q z, 0 ≤ wEnergy (X.S q.1) (X.wt q z) ∧
      wEnergy (X.S q.1) (X.wt q z) ≤ Fintype.card (Site X.N) * (Fintype.card (Site X.N) * M) :=
    fun q z => sgr_sum_bd _ (by positivity) fun i _ => sgr_sum_bd _ (by positivity) fun k _ =>
      hterm q z i k
  refine ⟨sgr_good_of ?_ hbd, fun q z => (hbd q z).1⟩
  unfold wEnergy FSData.wt oneWeight
  simp_rw [sgr_profU]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
  exact (sgr_W_meas hS i k).mul (((hG.meas i).comp measurable_fst.snd).mul
    ((sgr_Q_meas X.beta).comp (hb.prodMk measurable_const)))

end SubInt

namespace FSData

open scoped Classical

/-- The time slice `σ_a = {(ω, s) : a ≤ b₀(s) < a + 1}`. -/
def sliceSet (X : FSData) (a : ℤ) : Set (X.Ω × ℝ) :=
  {p | (a : ℝ) ≤ X.b₀ p.2 ∧ X.b₀ p.2 < a + 1}

/-- The piece `X[a, c]`: `κ` restricted to `σ_a`, offsets `[0, min(1, Z − c)]`, and
`b₀` clamped to `[max(a, h³), min(a + 1, m − h³ − Z)]` and shifted by `c`. -/
def piece (X : FSData) (a : ℤ) (c : ℕ) : FSData :=
  { X with
    κ := X.κ.restrict (X.sliceSet a)
    Z := min 1 (X.Z - c)
    b₀ := fun s => max (max (a : ℝ) (X.h ^ 3))
      (min (X.b₀ s) (min ((a : ℝ) + 1) ((X.m : ℝ) - X.h ^ 3 - X.Z))) + c }

/-- The pieces: slices `⌊h³⌋ ≤ a ≤ ⌊m − h³ − Z⌋` and chunks `0 ≤ c < ⌈Z⌉`. -/
def pieceIdx (X : FSData) : Finset (ℤ × ℕ) :=
  Finset.Icc ⌊X.h ^ 3⌋ ⌊(X.m : ℝ) - X.h ^ 3 - X.Z⌋ ×ˢ Finset.range ⌈X.Z⌉₊

/-- On `σ_a`, the clamped `b₀` of `X[a, c]` is `b₀ + c`. -/
theorem piece_b₀_of_mem {X : FSData} (hAmb : X.Ambient) {a : ℤ} (c : ℕ) {p : X.Ω × ℝ}
    (hp : p ∈ X.sliceSet a) : (X.piece a c).b₀ p.2 = X.b₀ p.2 + c := by
  obtain ⟨hp1, hp2⟩ := hp
  have h1 := (hAmb.window p.2 0 le_rfl hAmb.Z_pos.le).1
  have h2 := (hAmb.window p.2 X.Z hAmb.Z_pos.le le_rfl).2
  change max (max (a : ℝ) (X.h ^ 3)) (min (X.b₀ p.2) (min ((a : ℝ) + 1)
    ((X.m : ℝ) - X.h ^ 3 - X.Z))) + c = X.b₀ p.2 + c
  rw [min_eq_left (le_min hp2.le (by linarith)), max_eq_right (max_le hp1 (by linarith))]

/-- The slices are measurable. -/
private theorem sgr_slice_meas {X : FSData} (hA : X.Admissible) (a : ℤ) :
    MeasurableSet (X.sliceSet a) := by
  have hb : Measurable fun p : X.Ω × ℝ => X.b₀ p.2 := hA.b₀_meas.comp measurable_snd
  exact (measurableSet_le measurable_const hb).inter (measurableSet_lt hb measurable_const)

/-- A piece satisfies the structural assumptions of §44.1.1 [step:FS1]. -/
theorem piece_admissible {X : FSData} (hA : X.Admissible) (a : ℤ) (c : ℕ) :
    (X.piece a c).Admissible := by
  have := hA.fin
  refine ⟨?_, hA.εf_pos, ?_, hA.ev_meas, hA.density, hA.unitary, hA.symm, hA.meas⟩
  · change IsFiniteMeasure (X.κ.restrict (X.sliceSet a))
    infer_instance
  · change Measurable fun s => max (max (a : ℝ) (X.h ^ 3))
      (min (X.b₀ s) (min ((a : ℝ) + 1) ((X.m : ℝ) - X.h ^ 3 - X.Z))) + c
    exact (measurable_const.max (hA.b₀_meas.min measurable_const)).add measurable_const

/-- A piece of `pieceIdx` satisfies the ambient bounds of §44.1.1 [step:FS1]. -/
theorem piece_ambient {X : FSData} (hA : X.Admissible) (hAmb : X.Ambient) {a : ℤ} {c : ℕ}
    (hac : (a, c) ∈ X.pieceIdx) : (X.piece a c).Ambient := by
  rw [pieceIdx, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hac
  obtain ⟨⟨-, ha2⟩, hc⟩ := hac
  have hZ := hAmb.Z_pos
  have hcZ : (c : ℝ) < X.Z := Nat.lt_ceil.1 hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hwin : ∀ s, X.h ^ 3 ≤ X.b₀ s ∧ X.b₀ s ≤ (X.m : ℝ) - X.h ^ 3 - X.Z := fun s => by
    have h1 := (hAmb.window s 0 le_rfl hZ.le).1
    have h2 := (hAmb.window s X.Z hZ.le le_rfl).2
    constructor <;> linarith
  have ha : (a : ℝ) ≤ (X.m : ℝ) - X.h ^ 3 - X.Z :=
    (Int.cast_le.2 ha2).trans (Int.floor_le _)
  have hhM : X.h ^ 3 ≤ (X.m : ℝ) - X.h ^ 3 - X.Z := (hwin 0).1.trans (hwin 0).2
  refine ⟨hAmb.D_ge, hAmb.D_le, ?_, ?_, hAmb.logN, hAmb.scale, ?_, ?_⟩
  · change 0 < min 1 (X.Z - c)
    exact lt_min one_pos (by linarith)
  · change min 1 (X.Z - c) ≤ X.Bp
    exact (min_le_right _ _).trans (by linarith [hAmb.Z_le])
  · change ((X.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ i, rowEn (scatW (X.S p)) (siteVec X.N) i
      ∂(X.κ.restrict (X.sliceSet a)) ≤ X.Bp
    obtain ⟨hi, hnn⟩ := sgr_energy_int hA
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (ae_of_all _ hnn)) (by positivity)) hAmb.energy
  · intro s z hz0 hz1
    change 0 ≤ z at hz0
    change z ≤ min 1 (X.Z - c) at hz1
    change X.h ^ 3 ≤ max (max (a : ℝ) (X.h ^ 3)) (min (X.b₀ s) (min ((a : ℝ) + 1)
      ((X.m : ℝ) - X.h ^ 3 - X.Z))) + c + z ∧ max (max (a : ℝ) (X.h ^ 3)) (min (X.b₀ s)
        (min ((a : ℝ) + 1) ((X.m : ℝ) - X.h ^ 3 - X.Z))) + c + z ≤ (X.m : ℝ) - X.h ^ 3
    have h1 : X.h ^ 3 ≤ max (max (a : ℝ) (X.h ^ 3)) (min (X.b₀ s) (min ((a : ℝ) + 1)
        ((X.m : ℝ) - X.h ^ 3 - X.Z))) := le_max_of_le_left (le_max_right _ _)
    have h2 : max (max (a : ℝ) (X.h ^ 3)) (min (X.b₀ s) (min ((a : ℝ) + 1)
        ((X.m : ℝ) - X.h ^ 3 - X.Z))) ≤ (X.m : ℝ) - X.h ^ 3 - X.Z :=
      max_le (max_le ha hhM) ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : z ≤ X.Z - c := hz1.trans (min_le_right _ _)
    constructor <;> linarith

/-- The bracket of a piece is the bracket over `σ_a` with the offsets of the piece. -/
private theorem sgr_piece_brk {X : FSData} (hA : X.Admissible) (a : ℤ) (c : ℕ)
    (Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    (X.piece a c).brk Ψ = ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev ∩ (X.sliceSet a ×ˢ Set.univ),
      (∫ z in (0 : ℝ)..min 1 (X.Z - c), Ψ q z) ∂(X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  change ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev, (∫ z in (0 : ℝ)..min 1 (X.Z - c), Ψ q z)
      ∂((X.κ.restrict (X.sliceSet a)).prod (volume.restrict (torusBox X.N))) = _
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hA.ev_meas]

/-- Two integrands that agree on `σ_a` and on the offsets of the piece have the same bracket on
the piece. -/
private theorem sgr_piece_congr {X : FSData} (hA : X.Admissible) (a : ℤ) (c : ℕ)
    {Ψ₁ Ψ₂ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q, q.1 ∈ X.sliceSet a → ∀ z ∈ Set.uIcc 0 (min 1 (X.Z - c)), Ψ₁ q z = Ψ₂ q z) :
    (X.piece a c).brk Ψ₁ = (X.piece a c).brk Ψ₂ := by
  rw [sgr_piece_brk hA, sgr_piece_brk hA]
  congr 1
  refine setIntegral_congr_fun (hA.ev_meas.inter ((sgr_slice_meas hA a).prod
    MeasurableSet.univ)) fun q hq => ?_
  exact intervalIntegral.integral_congr fun z hz => h q (Set.mem_prod.1 hq.2).1 z hz

/-- The bracket adds over the pieces. -/
theorem brk_pieces {X : FSData} (hA : X.Admissible) (hAmb : X.Ambient)
    (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) (hΦ : spatialProduct_good X Φ) :
    X.brk Φ = ∑ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).brk (fun q z => Φ q (ac.2 + z)) := by
  have hZ := hAmb.Z_pos
  set μ := X.κ.prod (volume.restrict (torusBox X.N)) with hμ
  obtain ⟨hii, hF⟩ := sgr_good_sub hA hΦ le_rfl hZ.le le_rfl
  have hck : ∀ c ∈ Finset.range ⌈X.Z⌉₊, (c : ℝ) ≤ X.Z := fun c hc =>
    (Nat.lt_ceil.1 (Finset.mem_range.1 hc)).le
  have hG : ∀ c ∈ Finset.range ⌈X.Z⌉₊, ∀ q, ∫ z in (0 : ℝ)..min 1 (X.Z - c), Φ q (c + z) =
      ∫ z in (c : ℝ)..min (c + 1) X.Z, Φ q z := by
    intro c _ q
    rw [intervalIntegral.integral_comp_add_left (Φ q) (c : ℝ), add_zero, ← min_add_add_left,
      add_sub_cancel]
  have hGi : ∀ c ∈ Finset.range ⌈X.Z⌉₊,
      Integrable (fun q => ∫ z in (c : ℝ)..min (c + 1) X.Z, Φ q z) μ := fun c hc =>
    (sgr_good_sub hA hΦ (Nat.cast_nonneg c) (le_min (by linarith) (hck c hc))
      (min_le_right _ _)).2
  have hsum : ∀ q, ∑ c ∈ Finset.range ⌈X.Z⌉₊, ∫ z in (c : ℝ)..min (c + 1) X.Z, Φ q z =
      ∫ z in (0 : ℝ)..X.Z, Φ q z := by
    intro q
    have hmem : ∀ k : ℕ, min (k : ℝ) X.Z ∈ Set.uIcc 0 X.Z := fun k =>
      Set.mem_uIcc.2 (Or.inl ⟨le_min (Nat.cast_nonneg k) hZ.le, min_le_right _ _⟩)
    have e := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := Φ q)
      (a := fun k : ℕ => min (k : ℝ) X.Z) (n := ⌈X.Z⌉₊)
      (fun k _ => (hii q).mono_set (Set.uIcc_subset_uIcc (hmem k) (hmem (k + 1))))
    simp only [Nat.cast_zero, min_eq_left hZ.le, min_eq_right (Nat.le_ceil X.Z)] at e
    rw [← e]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [min_eq_left (hck c hc), Nat.cast_add, Nat.cast_one]
  set I := Finset.Icc ⌊X.h ^ 3⌋ ⌊(X.m : ℝ) - X.h ^ 3 - X.Z⌋ with hI
  have hwin : ∀ s, X.h ^ 3 ≤ X.b₀ s ∧ X.b₀ s ≤ (X.m : ℝ) - X.h ^ 3 - X.Z := fun s => by
    have h1 := (hAmb.window s 0 le_rfl hZ.le).1
    have h2 := (hAmb.window s X.Z hZ.le le_rfl).2
    constructor <;> linarith
  have hcover : X.ev = ⋃ a ∈ I, X.ev ∩ (X.sliceSet a ×ˢ Set.univ) := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      exists_prop]
    constructor
    · intro hq
      refine ⟨⌊X.b₀ q.1.2⌋, ?_, hq, Int.floor_le _, Int.lt_floor_add_one _⟩
      exact Finset.mem_Icc.2 ⟨Int.floor_mono (hwin _).1, Int.floor_mono (hwin _).2⟩
    · rintro ⟨a, -, hq, -⟩
      exact hq
  have hdisj : Set.Pairwise (↑I)
      (Function.onFun Disjoint fun a : ℤ => X.ev ∩ (X.sliceSet a ×ˢ Set.univ)) := by
    intro a _ a' _ hne
    refine Set.disjoint_left.2 fun q hq hq' => hne ?_
    obtain ⟨h1, h2⟩ := (Set.mem_prod.1 hq.2).1
    obtain ⟨h1', h2'⟩ := (Set.mem_prod.1 hq'.2).1
    have h3 : a < a' + 1 := by exact_mod_cast lt_of_le_of_lt h1 h2'
    have h4 : a' < a + 1 := by exact_mod_cast lt_of_le_of_lt h1' h2
    omega
  have hsl := integral_biUnion_finset I (s := fun a => X.ev ∩ (X.sliceSet a ×ˢ Set.univ))
    (μ := μ) (f := fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
    (fun a _ => hA.ev_meas.inter ((sgr_slice_meas hA a).prod MeasurableSet.univ)) hdisj
    (fun a _ => hF.integrableOn)
  rw [← hcover] at hsl
  rw [pieceIdx, Finset.sum_product]
  change ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev, (∫ z in (0 : ℝ)..X.Z, Φ q z) ∂μ = _
  rw [hsl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun c _ =>
    (sgr_piece_brk hA a c (fun q z => Φ q (c + z))).symm)
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← hsum]
  rw [integral_finsetSum _ fun c hc => (hGi c hc).integrableOn]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp_rw [hG c hc]
  rfl

/-- `𝓕` of (44.1) adds over the pieces. -/
theorem FF_pieces {X : FSData} (hA : X.Admissible) (hAmb : X.Ambient) :
    X.FF = ∑ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).FF := by
  change X.brk (fun q z => wEnergy (X.S q.1) (X.wt q z)) = _
  rw [brk_pieces hA hAmb _ (sgr_FF_good hA hAmb).1]
  refine Finset.sum_congr rfl fun ac _ => ?_
  refine sgr_piece_congr hA _ _ fun q hq z _ => ?_
  change wEnergy (X.S q.1) (X.wt q (ac.2 + z)) = wEnergy (X.S q.1) (oneWeight X.psi
    (fun s => (X.piece ac.1 ac.2).b₀ s + z) X.G q.1.2 q.2)
  unfold FSData.wt oneWeight
  congr 1
  funext i k
  dsimp only
  rw [piece_b₀_of_mem hAmb ac.2 hq, add_assoc]

/-- At most `3𝓑²` pieces. -/
theorem pieceIdx_card {X : FSData} (hAmb : X.Ambient) :
    (X.pieceIdx.card : ℝ) ≤ 3 * X.Bp ^ 2 := by
  have hZ := hAmb.Z_pos
  have hN : (1 : ℝ) ≤ X.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne X.N)
  have hlogN : 0 ≤ Real.log X.N := Real.log_nonneg hN
  have hB1 : 1 ≤ X.Bp := by linarith [hAmb.logN]
  have hh : 0 ≤ X.h := Real.log_nonneg hB1
  have hm : (X.m : ℝ) ≤ 2 * (X.Bp - 1) := by
    have h1 : Real.log ((2 : ℝ) ^ X.m) ≤ Real.log X.N :=
      Real.log_le_log (by positivity) hAmb.scale
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    nlinarith [hAmb.logN]
  rw [pieceIdx, Finset.card_product, Int.card_Icc, Finset.card_range]
  have hs : (((⌊(X.m : ℝ) - X.h ^ 3 - X.Z⌋ + 1 - ⌊X.h ^ 3⌋).toNat : ℕ) : ℝ) ≤ X.m := by
    have h1 : ⌊(X.m : ℝ) - X.h ^ 3 - X.Z⌋ < X.m := by
      rw [Int.floor_lt]
      push_cast
      nlinarith [pow_nonneg hh 3]
    have h2 : 0 ≤ ⌊X.h ^ 3⌋ := Int.floor_nonneg.2 (pow_nonneg hh 3)
    have h3 : (⌊(X.m : ℝ) - X.h ^ 3 - X.Z⌋ + 1 - ⌊X.h ^ 3⌋).toNat ≤ X.m := by omega
    exact_mod_cast h3
  have hc : (⌈X.Z⌉₊ : ℝ) ≤ X.Bp + 1 :=
    (Nat.ceil_lt_add_one hZ.le).le.trans (by linarith [hAmb.Z_le])
  push_cast
  calc ((⌊(X.m : ℝ) - X.h ^ 3 - X.Z⌋ + 1 - ⌊X.h ^ 3⌋).toNat : ℝ) * (⌈X.Z⌉₊ : ℝ)
      ≤ (2 * (X.Bp - 1)) * (X.Bp + 1) :=
        mul_le_mul (hs.trans hm) hc (Nat.cast_nonneg _) (by linarith)
    _ ≤ 3 * X.Bp ^ 2 := by nlinarith

/-- The per-(sample, time, offset) clauses of §44.1.5 [step:FS5] for a family `Γ` on `Y`:
bounded label overlap, `ρ = 1` on `I`, columns in `𝒥(a)` at the radius `R` with the three
portions of probability `≥ p`, the portions in `𝒰(R)`, all sets within `R/c₁` of `o`, pairwise
separation `c₁R`, and (44.18) [eq:FS17] with bound `K D`. -/
def GroupClauses (Y : FSData) (a c₁ pr c C₁ Cg K : ℝ) {n : ℕ}
    (Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N) : Prop :=
  ∀ p z, z ∈ Set.Icc 0 Y.Z →
    (∀ u, ((Finset.univ.filter (fun t =>
      u ∈ (Γ t p z).I ∪ (Γ t p z).L₁ ∪ (Γ t p z).L₂)).card : ℝ) ≤ Cg) ∧
    ∀ t, (∀ i ∈ (Γ t p z).I, (Γ t p z).ρ i = 1) ∧
    (∀ j' ∈ (Γ t p z).J,
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' = (Γ t p z).R ∧
      pr ≤ ∑ i ∈ (Γ t p z).I.filter (fun i => wH (scatW (Y.S p)) j' i ≤ 1 / 2),
        scatP (Y.S p) j' i ∧
      pr ≤ ∑ l ∈ (Γ t p z).L₁.filter (fun l => 0 < wQ (scatW (Y.S p)) j' l ∧
        wQ (scatW (Y.S p)) j' l ≤ 1), scatP (Y.S p) j' l ∧
      pr ≤ ∑ l ∈ (Γ t p z).L₂.filter (fun l => 0 < wQ (scatW (Y.S p)) j' l ∧
        wQ (scatW (Y.S p)) j' l ≤ 1), scatP (Y.S p) j' l) ∧
    (∀ i ∈ (Γ t p z).I ∪ (Γ t p z).L₁ ∪ (Γ t p z).L₂,
      c * fsQ Y.beta (Y.b₀ p.2 + z) (Γ t p z).R ≤ fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ∧
      fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ≤ C₁ * fsQ Y.beta (Y.b₀ p.2 + z) (Γ t p z).R ∧
      c ≤ rowQR (scatW (Y.S p)) (Γ t p z).R i) ∧
    (∀ u ∈ (Γ t p z).I ∪ (Γ t p z).L₁ ∪ (Γ t p z).L₂ ∪ (Γ t p z).J,
      ‖siteVec Y.N u - siteVec Y.N (Γ t p z).o‖ ≤ (Γ t p z).R / c₁) ∧
    (∀ i ∈ (Γ t p z).I, ∀ l ∈ (Γ t p z).L₁ ∪ (Γ t p z).L₂ ∪ (Γ t p z).J,
      c₁ * (Γ t p z).R ≤ ‖siteVec Y.N i - siteVec Y.N l‖) ∧
    (∀ l ∈ (Γ t p z).L₁, ∀ l' ∈ (Γ t p z).L₂ ∪ (Γ t p z).J,
      c₁ * (Γ t p z).R ≤ ‖siteVec Y.N l - siteVec Y.N l'‖) ∧
    (∀ l ∈ (Γ t p z).L₂, ∀ j' ∈ (Γ t p z).J,
      c₁ * (Γ t p z).R ≤ ‖siteVec Y.N l - siteVec Y.N j'‖) ∧
    (∑ i ∈ (Γ t p z).I, scatAlpha (Y.S p) i) +
        ∑ l ∈ (Γ t p z).L₁ ∪ (Γ t p z).L₂, scatAlpha (Y.S p) l ≤ K * Y.D

end FSData

/-! ### The constants and the cells of §44.1.5 [step:FS5] -/

/-- The constants of the groups of §44.1.5 [step:FS5]: the window parameter of `𝒥(a)`, the
portion scale `s₀`, the annulus bound `A`, the portion mass `p₀`, the constants `c, C₁` of
`𝒰(R)` in (44.16) [eq:FS15] and the bound `K` of (44.18) [eq:FS17]. -/
structure SpatialGroups_Const where
  /-- The window parameter `a` of `𝒥(a)`. -/
  a : ℝ
  /-- The portion scale `s₀`. -/
  s₀ : ℝ
  /-- The annulus bound `A`. -/
  A : ℝ
  /-- The portion mass `p₀`. -/
  p₀ : ℝ
  /-- The lower constant `c` of `𝒰(R)`. -/
  c : ℝ
  /-- The upper constant `C₁` of `𝒰(R)`. -/
  C₁ : ℝ
  /-- The bound `K` of (44.18) [eq:FS17]. -/
  K : ℝ

/-- The separation `c₁ = min(s₀/2, 1/(A + 2))`. -/
def SpatialGroups_Const.c₁ (P : SpatialGroups_Const) : ℝ := min (P.s₀ / 2) (1 / (P.A + 2))

/-- The cell factor `ε = s₀/128`. -/
def SpatialGroups_Const.eps (P : SpatialGroups_Const) : ℝ := P.s₀ / 128

/-- The cell width `⌊ε 2^k⌋` at the dyadic scale `2^k`. -/
def SpatialGroups_Const.width (P : SpatialGroups_Const) (k : ℕ) : ℕ := ⌊P.eps * 2 ^ k⌋₊


/-- The anchor `w⌊v/w⌋` of the cell of width `w` of `v ∈ ℤ/N`; the last cell takes the
remainder. -/
def spatialGroups_cell1 {N : ℕ} (w : ℕ) (v : ZMod N) : ZMod N :=
  ((w * min (v.val / w) (max 1 (N / w) - 1) : ℕ) : ZMod N)

/-- The anchor of the cell of width `w` of a site, coordinatewise. -/
def spatialGroups_cell {N : ℕ} (w : ℕ) (u : Site N) : Site N :=
  (spatialGroups_cell1 w u.1, spatialGroups_cell1 w u.2)

section Cells

variable {N : ℕ} [NeZero N]

private theorem sgr_cyc (x y : ZMod N) : cyclicDist x y = (ZMod.valMinAbs (x - y)).natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem sgr_cyc_le (x y : ZMod N) (W : ℤ) (hW : (W : ZMod N) = x - y) :
    (cyclicDist x y : ℝ) ≤ |(W : ℝ)| := by
  rw [sgr_cyc]
  have h := ZMod.natAbs_min_of_le_div_two N (ZMod.valMinAbs (x - y)) W
    (by rw [ZMod.coe_valMinAbs, hW]) (ZMod.natAbs_valMinAbs_le _)
  have h2 : ((ZMod.valMinAbs (x - y)).natAbs : ℝ) ≤ (W.natAbs : ℝ) := by exact_mod_cast h
  rw [Nat.cast_natAbs, Nat.cast_natAbs] at h2
  simpa [Int.cast_abs] using h2

/-- `w (max(1, N/w) − 1) < N`. -/
private theorem sgr_wQ_lt {w : ℕ} (hw : 1 ≤ w) : w * (max 1 (N / w) - 1) < N := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  rcases Nat.eq_zero_or_pos (N / w) with h0 | hpos
  · simp [h0, hN]
  · rw [max_eq_right hpos]
    have h1 : w * (N / w) ≤ N := Nat.mul_div_le N w
    have h2 : w * (N / w - 1) + w = w * (N / w) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    omega

/-- The anchor of `v` is `w m` with `m ≤ max(1, N/w) − 1`, and `w m ≤ v < w m + 2w`. -/
private theorem sgr_cell1_val {w : ℕ} (hw : 1 ≤ w) (v : ZMod N) :
    ∃ m, m ≤ max 1 (N / w) - 1 ∧ (spatialGroups_cell1 w v).val = w * m ∧ w * m ≤ v.val ∧
      v.val < w * m + 2 * w := by
  set Q := max 1 (N / w) - 1 with hQ
  set m := min (v.val / w) Q with hm
  have hmN : w * m < N := lt_of_le_of_lt (Nat.mul_le_mul_left w (min_le_right _ _)) (sgr_wQ_lt hw)
  refine ⟨m, min_le_right _ _, ?_, ?_, ?_⟩
  · unfold spatialGroups_cell1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmN]
  · exact (Nat.mul_le_mul_left w (min_le_left _ _)).trans (Nat.mul_div_le v.val w)
  · have hv1 : v.val < w * (v.val / w + 1) := Nat.lt_mul_div_succ v.val hw
    have hvN : v.val < N := ZMod.val_lt v
    have hN1 : N < w * (N / w + 1) := Nat.lt_mul_div_succ N hw
    rw [Nat.mul_add, Nat.mul_one] at hv1 hN1
    rcases le_or_gt (v.val / w) Q with hle | hgt
    · have e : w * m = w * (v.val / w) := by rw [hm, min_eq_left hle]
      omega
    · have e : w * m = w * Q := by rw [hm, min_eq_right hgt.le]
      rcases Nat.eq_zero_or_pos (N / w) with h0 | hpos
      · have hQ0 : Q = 0 := by rw [hQ, h0]; rfl
        rw [hQ0, Nat.mul_zero] at e
        rw [h0, Nat.mul_zero] at hN1
        omega
      · have hQ1 : Q + 2 = N / w + 1 := by rw [hQ, max_eq_right hpos]; omega
        have : w * Q + 2 * w = w * (N / w) + w := by
          rw [show 2 * w = w * 2 by ring, ← Nat.mul_add, hQ1, Nat.mul_add, Nat.mul_one]
        omega

/-- The cell anchor map is idempotent. -/
private theorem sgr_cell1_idem {w : ℕ} (hw : 1 ≤ w) (v : ZMod N) :
    spatialGroups_cell1 w (spatialGroups_cell1 w v) = spatialGroups_cell1 w v := by
  obtain ⟨m, hmQ, hval, -, -⟩ := sgr_cell1_val hw v
  set c := spatialGroups_cell1 w v with hc
  have e1 : spatialGroups_cell1 w c = ((w * min (c.val / w) (max 1 (N / w) - 1) : ℕ) : ZMod N) :=
    rfl
  rw [e1, hval, Nat.mul_div_cancel_left m hw, min_eq_left hmQ, ← hval, ZMod.natCast_zmod_val]

/-- Distinct anchors are at cyclic distance at least `w`. -/
private theorem sgr_cell1_sep {w : ℕ} (hw : 1 ≤ w) {v v' : ZMod N}
    (hv : spatialGroups_cell1 w v = v) (hv' : spatialGroups_cell1 w v' = v') (hne : v ≠ v') :
    w ≤ cyclicDist v v' := by
  obtain ⟨m, hmQ, hval, -, -⟩ := sgr_cell1_val hw v
  obtain ⟨m', hmQ', hval', -, -⟩ := sgr_cell1_val hw v'
  rw [hv] at hval
  rw [hv'] at hval'
  have hmm : m ≠ m' := fun h => hne (ZMod.val_injective N (by rw [hval, hval', h]))
  -- the one-sided bound for `v.val < v'.val`
  have key : ∀ {x y : ZMod N} {k k' : ℕ}, k ≤ max 1 (N / w) - 1 → k' ≤ max 1 (N / w) - 1 →
      x.val = w * k → y.val = w * k' → k < k' → w ≤ min (x - y).val (y - x).val := by
    intro x y k k' hk hk' hx hy hlt
    have hQ := sgr_wQ_lt (N := N) hw
    have hpos : 0 < N / w := by
      rcases Nat.eq_zero_or_pos (N / w) with h0 | h
      · simp [h0] at hk'; omega
      · exact h
    have hQ1 : w * (max 1 (N / w) - 1) + w ≤ N := by
      rw [max_eq_right hpos]
      have h1 : w * (N / w) ≤ N := Nat.mul_div_le N w
      have h2 : w * (N / w - 1) + w = w * (N / w) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      omega
    have h1 : w * k + w ≤ w * k' := by
      have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      exact this
    have h2 : w * k' ≤ w * (max 1 (N / w) - 1) := Nat.mul_le_mul_left w hk'
    have hxy : x.val ≤ y.val := by omega
    have hyx : (y - x).val = y.val - x.val := ZMod.val_sub hxy
    have hne0 : y - x ≠ 0 := by
      intro h0
      have : (y - x).val = 0 := by rw [h0, ZMod.val_zero]
      omega
    have hxy' : (x - y).val = N - (y - x).val := by
      rw [← neg_sub y x, ZMod.neg_val]
      simp [hne0]
    refine le_min ?_ ?_ <;> omega
  unfold cyclicDist
  rcases lt_or_gt_of_ne hmm with h | h
  · exact key hmQ hmQ' hval hval' h
  · rw [min_comm]
    exact key hmQ' hmQ hval' hval h

/-- A coordinate is within cyclic distance `2w` of its anchor. -/
private theorem sgr_cell1_near {w : ℕ} (hw : 1 ≤ w) (v : ZMod N) :
    cyclicDist v (spatialGroups_cell1 w v) < 2 * w := by
  obtain ⟨m, -, hval, h1, h2⟩ := sgr_cell1_val hw v
  have hle : (spatialGroups_cell1 w v).val ≤ v.val := by rw [hval]; exact h1
  unfold cyclicDist
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  rw [ZMod.val_sub hle]
  omega

/-- A site is within chord distance `6w` of its cell anchor. -/
private theorem sgr_cell_near {w : ℕ} (hw : 1 ≤ w) (u : Site N) :
    ‖siteVec N u - siteVec N (spatialGroups_cell w u)‖ ≤ 6 * w := by
  have h1 := chordSq_le_torusDist u (spatialGroups_cell w u)
  rw [← siteVec_dist_sq] at h1
  have ht : (torusDist u (spatialGroups_cell w u) : ℝ) ≤ 2 * w := by
    have : torusDist u (spatialGroups_cell w u) < 2 * w :=
      max_lt (sgr_cell1_near hw u.1) (sgr_cell1_near hw u.2)
    exact_mod_cast this.le
  have h2 : ‖siteVec N u - siteVec N (spatialGroups_cell w u)‖ ^ 2 ≤ (6 * w) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- At most `2L/w + 1` anchors of width `w` lie within cyclic distance `L` of `x`. -/
private theorem sgr_pack1 {w : ℕ} (hw : 1 ≤ w) (x : ZMod N) {L : ℝ} (hL : 0 ≤ L) :
    ((Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
      (cyclicDist v x : ℝ) ≤ L)).card : ℝ) ≤ 2 * L / w + 1 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  set e : ZMod N → ℝ := fun v => ((ZMod.valMinAbs (v - x) : ℤ) : ℝ) with he
  have hab : ∀ v, |e v| = cyclicDist v x := fun v => by
    rw [sgr_cyc, Nat.cast_natAbs, Int.cast_abs]
  set f : ZMod N → ℤ := fun v => ⌊(e v + L) / w⌋ with hf
  have hmaps : Set.MapsTo f (Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
      (cyclicDist v x : ℝ) ≤ L) : Set (ZMod N)) (Finset.Icc 0 ⌊2 * L / w⌋ : Set ℤ) := by
    intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
    have h1 := hab v
    have h2 : -L ≤ e v ∧ e v ≤ L := abs_le.1 (h1.le.trans hv.2)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨Int.floor_nonneg.2 (div_nonneg (by linarith) hw0.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hw0.le)⟩
  have hinj : Set.InjOn f (Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
      (cyclicDist v x : ℝ) ≤ L) : Set (ZMod N)) := by
    intro v hv v' hv' hff
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hv'
    by_contra hne
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hff
    have h2 : |e v - e v'| < w := by
      have : (e v + L) / w - (e v' + L) / w = (e v - e v') / w := by ring
      rw [this, abs_div, abs_of_pos hw0, div_lt_one hw0] at h1
      exact h1
    have h3 : (cyclicDist v v' : ℝ) ≤ |e v - e v'| := by
      refine (sgr_cyc_le v v' (ZMod.valMinAbs (v - x) - ZMod.valMinAbs (v' - x)) ?_).trans
        (le_of_eq (by simp [he]))
      simp only [Int.cast_sub, ZMod.coe_valMinAbs]
      ring
    have h4 := sgr_cell1_sep hw hv.1 hv'.1 hne
    have h5 : (w : ℝ) ≤ cyclicDist v v' := by exact_mod_cast h4
    linarith
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Int.card_Icc, sub_zero] at hc
  have h0 : 0 ≤ ⌊2 * L / w⌋ := Int.floor_nonneg.2 (by positivity)
  have hc' : ((Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
      (cyclicDist v x : ℝ) ≤ L)).card : ℝ) ≤ ((⌊2 * L / w⌋ + 1).toNat : ℝ) := by
    exact_mod_cast hc
  have he' : (((⌊2 * L / w⌋ + 1).toNat : ℕ) : ℝ) = (⌊2 * L / w⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [he'] at hc'
  linarith [Int.floor_le (2 * L / w)]

/-- At most `(2L/w + 1)²` anchors of width `w` lie within torus distance `L` of `x`. -/
private theorem sgr_pack2 {w : ℕ} (hw : 1 ≤ w) (x : Site N) {L : ℝ} (hL : 0 ≤ L) :
    ((Finset.univ.filter (fun ℓ : Site N => spatialGroups_cell w ℓ = ℓ ∧
      (torusDist ℓ x : ℝ) ≤ L)).card : ℝ) ≤ (2 * L / w + 1) ^ 2 := by
  have hsub : Finset.univ.filter (fun ℓ : Site N => spatialGroups_cell w ℓ = ℓ ∧
      (torusDist ℓ x : ℝ) ≤ L) ⊆
      (Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
        (cyclicDist v x.1 : ℝ) ≤ L)) ×ˢ
      (Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
        (cyclicDist v x.2 : ℝ) ≤ L)) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    obtain ⟨h1, h2⟩ := hℓ
    have h1' := Prod.ext_iff.1 h1
    unfold torusDist at h2
    rw [Nat.cast_max] at h2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'.1,
      (le_max_left _ _).trans h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'.2,
      (le_max_right _ _).trans h2⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product] at hc
  have hc' : ((Finset.univ.filter (fun ℓ : Site N => spatialGroups_cell w ℓ = ℓ ∧
      (torusDist ℓ x : ℝ) ≤ L)).card : ℝ) ≤
      ((Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
        (cyclicDist v x.1 : ℝ) ≤ L)).card : ℝ) *
      ((Finset.univ.filter (fun v : ZMod N => spatialGroups_cell1 w v = v ∧
        (cyclicDist v x.2 : ℝ) ≤ L)).card : ℝ) := by exact_mod_cast hc
  refine hc'.trans ?_
  rw [sq]
  exact mul_le_mul (sgr_pack1 hw x.1 hL) (sgr_pack1 hw x.2 hL) (Nat.cast_nonneg _)
    (by positivity)

/-- Chord distance `≤ r` gives torus distance `≤ πr/4`. -/
private theorem sgr_torus_le {u x : Site N} {r : ℝ} (h : ‖siteVec N u - siteVec N x‖ ≤ r) :
    (torusDist u x : ℝ) ≤ Real.pi / 4 * r := by
  have h1 := chordSq_ge_torusDist u x
  rw [← siteVec_dist_sq] at h1
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hpi := Real.pi_pos
  have h3 : (torusDist u x : ℝ) ^ 2 ≤ (Real.pi / 4 * r) ^ 2 := by
    have h4 : 16 / Real.pi ^ 2 * (torusDist u x : ℝ) ^ 2 ≤ r ^ 2 := h1.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
    nlinarith
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 h3

/-- The width at a scale with `ε 2^k ≥ 1`: `1 ≤ w`, `ε2^k/2 ≤ w ≤ ε2^k`. -/
private theorem sgr_width (P : SpatialGroups_Const) {k : ℕ} (hk : 1 ≤ P.eps * 2 ^ k) :
    1 ≤ P.width k ∧ P.eps * 2 ^ k / 2 ≤ (P.width k : ℝ) ∧ (P.width k : ℝ) ≤ P.eps * 2 ^ k := by
  unfold SpatialGroups_Const.width
  have h1 := Nat.lt_floor_add_one (P.eps * 2 ^ k)
  have h2 : (1 : ℝ) ≤ ⌊P.eps * 2 ^ k⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hk)
  refine ⟨by exact_mod_cast h2, by linarith, Nat.floor_le (by linarith)⟩

/-- At a scale with `ε2^k ≥ 1`, at most `(πL/ε + 1)²` anchors lie within chord distance
`L 2^k` of `x`. -/
private theorem sgr_anchors (P : SpatialGroups_Const) (hs : 0 < P.s₀) {k : ℕ}
    (hk : 1 ≤ P.eps * 2 ^ k) (x : Site N) {L : ℝ} (hL : 0 ≤ L) :
    ((Finset.univ.filter (fun ℓ : Site N => spatialGroups_cell (P.width k) ℓ = ℓ ∧
      ‖siteVec N ℓ - siteVec N x‖ ≤ L * 2 ^ k)).card : ℝ) ≤
        (Real.pi * L / P.eps + 1) ^ 2 := by
  obtain ⟨hw1, hw2, -⟩ := sgr_width P hk
  have hε : 0 < P.eps := by unfold SpatialGroups_Const.eps; positivity
  have hw0 : (0 : ℝ) < P.width k := by exact_mod_cast hw1
  have hsub : Finset.univ.filter (fun ℓ : Site N => spatialGroups_cell (P.width k) ℓ = ℓ ∧
      ‖siteVec N ℓ - siteVec N x‖ ≤ L * 2 ^ k) ⊆
      Finset.univ.filter (fun ℓ : Site N => spatialGroups_cell (P.width k) ℓ = ℓ ∧
        (torusDist ℓ x : ℝ) ≤ Real.pi / 4 * (L * 2 ^ k)) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    exact ⟨hℓ.1, sgr_torus_le hℓ.2⟩
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ((sgr_pack2 hw1 x
    (by positivity)).trans ?_)
  have hpi := Real.pi_pos
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hle : 2 * (Real.pi / 4 * (L * 2 ^ k)) / P.width k ≤ Real.pi * L / P.eps := by
    rw [div_le_div_iff₀ hw0 hε]
    have : P.eps * 2 ^ k ≤ 2 * P.width k := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ Real.pi * L)]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- A site is within `s₀2^k/16` of its cell anchor at a scale with `ε2^k ≥ 1`. -/
private theorem sgr_cell_close (P : SpatialGroups_Const) {k : ℕ}
    (hk : 1 ≤ P.eps * 2 ^ k) (u : Site N) :
    ‖siteVec N u - siteVec N (spatialGroups_cell (P.width k) u)‖ ≤ P.s₀ * 2 ^ k / 16 := by
  obtain ⟨hw1, -, hw3⟩ := sgr_width P hk
  refine (sgr_cell_near hw1 u).trans ?_
  unfold SpatialGroups_Const.eps at hw3
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

end Cells

/-! ### The groups of §44.1.5 [step:FS5] at one (sample, time, offset) -/

section Groups

open scoped Classical

variable {N : ℕ} [NeZero N]

/-- The portion set at the scale `2^k` around `x`: the sites within `3s₀2^k/16` of `x` that lie
in `𝒰(2^k)` of (44.16) [eq:FS15]. -/
def spatialGroups_part (P : SpatialGroups_Const) (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ)
    (k : ℕ) (x : Site N) : Finset (Site N) :=
  Finset.univ.filter fun i => ‖siteVec N i - siteVec N x‖ ≤ 3 * P.s₀ * 2 ^ k / 16 ∧
    P.c * fsQ β b (2 ^ k) ≤ fsE S β b i ∧ fsE S β b i ≤ P.C₁ * fsQ β b (2 ^ k) ∧
    P.c ≤ rowQR (scatW S) (2 ^ k) i

/-- The geometry of a slot `(k, ℓ, x)`: `ε2^k ≥ 1`, `ℓ` and the `x_i` are cell anchors of
width `⌊ε2^k⌋`, `7s₀2^k/8 ≤ r(x_i, ℓ) ≤ (A + 1)2^k`, and the `x_i` are `7s₀2^k/8`-separated. -/
def spatialGroups_geom (P : SpatialGroups_Const) (k : ℕ) (ℓ : Site N) (x : Fin 3 → Site N) :
    Prop :=
  1 ≤ P.eps * 2 ^ k ∧ spatialGroups_cell (P.width k) ℓ = ℓ ∧
    (∀ i, spatialGroups_cell (P.width k) (x i) = x i) ∧
    (∀ i, 7 * P.s₀ * 2 ^ k / 8 ≤ ‖siteVec N (x i) - siteVec N ℓ‖ ∧
      ‖siteVec N (x i) - siteVec N ℓ‖ ≤ (P.A + 1) * 2 ^ k) ∧
    ∀ i i', i ≠ i' → 7 * P.s₀ * 2 ^ k / 8 ≤ ‖siteVec N (x i) - siteVec N (x i')‖

/-- The three portion masses of the column `j` at the slot `(k, x)`: `P_j` of the portion
around `x_0` restricted to `h_{ji} ≤ 1/2`, and of the portions around `x_1, x_2` restricted to
`0 < Q_{jl} ≤ 1`, each at least `p₀`. -/
def spatialGroups_valid (P : SpatialGroups_Const) (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ)
    (k : ℕ) (j : Site N) (x : Fin 3 → Site N) : Prop :=
  P.p₀ ≤ ∑ i ∈ (spatialGroups_part P S β b k (x 0)).filter (fun i => wH (scatW S) j i ≤ 1 / 2),
      scatP S j i ∧
    P.p₀ ≤ ∑ l ∈ (spatialGroups_part P S β b k (x 1)).filter (fun l => 0 < wQ (scatW S) j l ∧
      wQ (scatW S) j l ≤ 1), scatP S j l ∧
    P.p₀ ≤ ∑ l ∈ (spatialGroups_part P S β b k (x 2)).filter (fun l => 0 < wQ (scatW S) j l ∧
      wQ (scatW S) j l ≤ 1), scatP S j l

/-- The column `j` belongs to the slot `(k, ℓ, x)`: a row of `𝒥(a)` with
`𝒩_j(2/c₁, c) ≤ K D`, `R_j = 2^k`, cell anchor `ℓ`, slot geometry, and the three masses. -/
def spatialGroups_inJ (P : SpatialGroups_Const) (S : Matrix (Site N) (Site N) ℂ) (β b h D : ℝ)
    (k : ℕ) (ℓ : Site N) (x : Fin 3 → Site N) (j : Site N) : Prop :=
  IsWindowRow S β b P.a h j ∧
    localAp (scatW S) (rowRadius S β b j) (2 / P.c₁) P.c j ≤ P.K * D ∧
    rowRadius S β b j = 2 ^ k ∧ spatialGroups_cell (P.width k) j = ℓ ∧
    spatialGroups_geom P k ℓ x ∧ spatialGroups_valid P S β b k j x

/-- The `i`-th portion of the slot `s = (k, ℓ, x)`: the portion set around `x_i`, empty when the
slot has no column. -/
def spatialGroups_port (P : SpatialGroups_Const) (S : Matrix (Site N) (Site N) ℂ) (β b h D : ℝ)
    (s : ℕ × Site N × (Fin 3 → Site N)) (i : Fin 3) : Finset (Site N) :=
  if (Finset.univ.filter (spatialGroups_inJ P S β b h D s.1 s.2.1 s.2.2)).Nonempty then
    spatialGroups_part P S β b s.1 (s.2.2 i) else ∅

/-- The group of the slot `s = (k, ℓ, x)`: `R = 2^k`, `o = ℓ`, the columns of the slot,
`I, L₁, L₂` the portions around `x_0, x_1, x_2`, and `ρ = 1`. -/
def spatialGroups_grp (P : SpatialGroups_Const) (S : Matrix (Site N) (Site N) ℂ) (β b h D : ℝ)
    (s : ℕ × Site N × (Fin 3 → Site N)) : FSGroup N where
  R := 2 ^ s.1
  o := s.2.1
  I := spatialGroups_port P S β b h D s 0
  J := Finset.univ.filter (spatialGroups_inJ P S β b h D s.1 s.2.1 s.2.2)
  L₁ := spatialGroups_port P S β b h D s 1
  L₂ := spatialGroups_port P S β b h D s 2
  ρ := fun _ => 1

/-- The slots `(k, ℓ, x)` with `lo ≤ k ≤ hi` and the slot geometry. -/
def spatialGroups_slots (N : ℕ) [NeZero N] (P : SpatialGroups_Const) (lo hi : ℝ) :
    Finset (ℕ × Site N × (Fin 3 → Site N)) :=
  (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ×ˢ Finset.univ).filter fun s => spatialGroups_geom P s.1 s.2.1 s.2.2

/-- The central integrand of the grouped columns: `Σ_j G_j Q(R_j) α_j` over the columns of
some slot with `|log₂ R_j − b| ≤ 13h²`. -/
def spatialGroups_cen (P : SpatialGroups_Const) (S : Matrix (Site N) (Site N) ℂ)
    (G : Site N → ℝ) (β b h D : ℝ) : ℝ :=
  ∑ j, if |Real.logb 2 (rowRadius S β b j) - b| ≤ 13 * h ^ 2 ∧
      ∃ k ℓ x, spatialGroups_inJ P S β b h D k ℓ x j then
    G j * fsQ β b (rowRadius S β b j) * scatAlpha S j else 0

end Groups

/-- The number of groups on the piece `X[a, c]`: the slots with
`a + c − 13h² ≤ k ≤ a + c + 2 + 13h²`. -/
def spatialGroups_n (P : SpatialGroups_Const) (X : FSData) (ac : ℤ × ℕ) : ℕ :=
  (spatialGroups_slots X.N P ((ac.1 : ℝ) + ac.2 - 13 * X.h ^ 2)
    ((ac.1 : ℝ) + ac.2 + 2 + 13 * X.h ^ 2)).card

/-- The family of groups on the piece `X[a, c]`, at (sample, time) `p` and offset `z`, with
`b = b₀ + z` of the piece. -/
def spatialGroups_fam (P : SpatialGroups_Const) (X : FSData) (ac : ℤ × ℕ)
    (t : Fin (spatialGroups_n P X ac)) (p : X.Ω × ℝ) (z : ℝ) : FSGroup X.N :=
  spatialGroups_grp P (X.S p) X.beta ((X.piece ac.1 ac.2).b₀ p.2 + z) X.h X.D
    ((spatialGroups_slots X.N P ((ac.1 : ℝ) + ac.2 - 13 * X.h ^ 2)
      ((ac.1 : ℝ) + ac.2 + 2 + 13 * X.h ^ 2)).equivFin.symm t).val

/-! ### Facts on one slot -/

section SlotFacts

open scoped Classical

variable {N : ℕ} [NeZero N] {P : SpatialGroups_Const} {S : Matrix (Site N) (Site N) ℂ}
  {β b h D : ℝ}

private theorem sgr_mem_port {s : ℕ × Site N × (Fin 3 → Site N)} {i : Fin 3} {u : Site N} :
    u ∈ spatialGroups_port P S β b h D s i ↔
      (Finset.univ.filter (spatialGroups_inJ P S β b h D s.1 s.2.1 s.2.2)).Nonempty ∧
        u ∈ spatialGroups_part P S β b s.1 (s.2.2 i) := by
  unfold spatialGroups_port
  split_ifs with h0
  · exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun h => absurd h h0

private theorem sgr_mem_part {k : ℕ} {x u : Site N} :
    u ∈ spatialGroups_part P S β b k x ↔ ‖siteVec N u - siteVec N x‖ ≤ 3 * P.s₀ * 2 ^ k / 16 ∧
      P.c * fsQ β b (2 ^ k) ≤ fsE S β b u ∧ fsE S β b u ≤ P.C₁ * fsQ β b (2 ^ k) ∧
      P.c ≤ rowQR (scatW S) (2 ^ k) u := by
  unfold spatialGroups_part
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [NeZero N] in
/-- The triangle inequality for the chord distance. -/
private theorem sgr_tri (u v w : Site N) :
    ‖siteVec N u - siteVec N w‖ ≤ ‖siteVec N u - siteVec N v‖ + ‖siteVec N v - siteVec N w‖ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

private theorem sgr_c₁_pos (hs : 0 < P.s₀) (hA : 1 ≤ P.A) : 0 < P.c₁ :=
  lt_min (by linarith) (by apply div_pos one_pos; linarith)

private theorem sgr_c₁_le (hA : 1 ≤ P.A) : P.c₁ ≤ P.s₀ / 2 ∧ P.c₁ * (P.A + 2) ≤ 1 := by
  refine ⟨min_le_left _ _, ?_⟩
  have h := min_le_right (P.s₀ / 2) (1 / (P.A + 2))
  have : P.c₁ ≤ 1 / (P.A + 2) := h
  rw [le_div_iff₀ (by linarith)] at this
  exact this

/-- On a slot with a column `j`, every portion site `u` satisfies `r(u, ℓ) ≤ (A + 2)2^k` and
`r(u, j) ≤ (A + 2)2^k`, with `r(j, ℓ) ≤ s₀2^k/16`. -/
private theorem sgr_port_geom (hs1 : P.s₀ ≤ 1)
    {s : ℕ × Site N × (Fin 3 → Site N)} (hg : spatialGroups_geom P s.1 s.2.1 s.2.2) {i : Fin 3}
    {u : Site N} (hu : u ∈ spatialGroups_part P S β b s.1 (s.2.2 i)) :
    ‖siteVec N u - siteVec N (s.2.2 i)‖ ≤ 3 * P.s₀ * 2 ^ s.1 / 16 ∧
      ‖siteVec N u - siteVec N s.2.1‖ ≤ (P.A + 2) * 2 ^ s.1 := by
  have h1 := (sgr_mem_part.1 hu).1
  have h2 := ((hg.2.2.2.1 i).2)
  have h2k : (0 : ℝ) < 2 ^ s.1 := by positivity
  refine ⟨h1, (sgr_tri u (s.2.2 i) s.2.1).trans ?_⟩
  nlinarith

private theorem sgr_col_geom {s : ℕ × Site N × (Fin 3 → Site N)} {j : Site N}
    (hj : spatialGroups_inJ P S β b h D s.1 s.2.1 s.2.2 j) :
    ‖siteVec N j - siteVec N s.2.1‖ ≤ P.s₀ * 2 ^ s.1 / 16 := by
  have h := sgr_cell_close P hj.2.2.2.2.1.1 j
  rw [hj.2.2.2.1] at h
  exact h

/-- The separation of two portion sites of different portions: `r ≥ s₀2^k/2`. -/
private theorem sgr_sep_port (hs1 : P.s₀ ≤ 1)
    {s : ℕ × Site N × (Fin 3 → Site N)} (hg : spatialGroups_geom P s.1 s.2.1 s.2.2) {i i' : Fin 3}
    (hii : i ≠ i') {u v : Site N} (hu : u ∈ spatialGroups_part P S β b s.1 (s.2.2 i))
    (hv : v ∈ spatialGroups_part P S β b s.1 (s.2.2 i')) :
    P.s₀ * 2 ^ s.1 / 2 ≤ ‖siteVec N u - siteVec N v‖ := by
  have h1 := (sgr_port_geom hs1 hg hu).1
  have h2 := (sgr_port_geom hs1 hg hv).1
  have h3 := hg.2.2.2.2 i i' hii
  have t1 := sgr_tri (s.2.2 i) u (s.2.2 i')
  have t2 := sgr_tri u v (s.2.2 i')
  rw [norm_sub_rev (siteVec N (s.2.2 i)) (siteVec N u)] at t1
  linarith

/-- The separation of a portion site and a column: `r ≥ s₀2^k/2`. -/
private theorem sgr_sep_col (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1)
    {s : ℕ × Site N × (Fin 3 → Site N)} {i : Fin 3}
    {u j : Site N} (hu : u ∈ spatialGroups_part P S β b s.1 (s.2.2 i))
    (hj : spatialGroups_inJ P S β b h D s.1 s.2.1 s.2.2 j) :
    P.s₀ * 2 ^ s.1 / 2 ≤ ‖siteVec N u - siteVec N j‖ := by
  have hg := hj.2.2.2.2.1
  have h1 := (sgr_port_geom hs1 hg hu).1
  have h2 := sgr_col_geom hj
  have h3 := (hg.2.2.2.1 i).1
  have t1 := sgr_tri (s.2.2 i) u s.2.1
  have t2 := sgr_tri u j s.2.1
  rw [norm_sub_rev (siteVec N (s.2.2 i)) (siteVec N u)] at t1
  have h2k : (0 : ℝ) < 2 ^ s.1 := by positivity
  nlinarith

end SlotFacts

/-! ### Counting the groups -/

section Count

open scoped Classical

variable {N : ℕ} [NeZero N] {P : SpatialGroups_Const} {S : Matrix (Site N) (Site N) ℂ}
  {β b h D : ℝ}

/-- The slots with scale in `K`, anchor within `L₁2^k` and portion centres within `L₂2^k` of
`x` number at most `#K (πL₁/ε + 1)² ((πL₂/ε + 1)²)³`. -/
private theorem sgr_slot_count (hs : 0 < P.s₀) (T : Finset (ℕ × Site N × (Fin 3 → Site N)))
    (Ks : Finset ℕ) (x : Site N) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hT : ∀ s ∈ T, s.1 ∈ Ks ∧ 1 ≤ P.eps * 2 ^ s.1 ∧
      spatialGroups_cell (P.width s.1) s.2.1 = s.2.1 ∧
      (∀ i, spatialGroups_cell (P.width s.1) (s.2.2 i) = s.2.2 i) ∧
      ‖siteVec N s.2.1 - siteVec N x‖ ≤ L₁ * 2 ^ s.1 ∧
      ∀ i, ‖siteVec N (s.2.2 i) - siteVec N x‖ ≤ L₂ * 2 ^ s.1) :
    (T.card : ℝ) ≤ Ks.card * ((Real.pi * L₁ / P.eps + 1) ^ 2 *
      ((Real.pi * L₂ / P.eps + 1) ^ 2) ^ 3) := by
  set A1 : ℕ → Finset (Site N) := fun k => Finset.univ.filter (fun ℓ : Site N =>
    spatialGroups_cell (P.width k) ℓ = ℓ ∧ ‖siteVec N ℓ - siteVec N x‖ ≤ L₁ * 2 ^ k) with hA1
  set A2 : ℕ → Finset (Site N) := fun k => Finset.univ.filter (fun ℓ : Site N =>
    spatialGroups_cell (P.width k) ℓ = ℓ ∧ ‖siteVec N ℓ - siteVec N x‖ ≤ L₂ * 2 ^ k) with hA2
  set Ks' := Ks.filter (fun k => 1 ≤ P.eps * 2 ^ k)
  have hsub : T ⊆ Ks'.biUnion (fun k =>
      {k} ×ˢ (A1 k ×ˢ Fintype.piFinset fun _ : Fin 3 => A2 k)) := by
    intro s hs'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT s hs'
    refine Finset.mem_biUnion.2 ⟨s.1, Finset.mem_filter.2 ⟨h1, h2⟩, ?_⟩
    refine Finset.mem_product.2 ⟨Finset.mem_singleton_self _, Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h5⟩, Fintype.mem_piFinset.2 fun i =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h4 i, h6 i⟩⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hc' : (T.card : ℝ) ≤ ∑ k ∈ Ks',
      (({k} ×ˢ (A1 k ×ˢ Fintype.piFinset fun _ : Fin 3 => A2 k)).card : ℝ) := by
    exact_mod_cast hc
  refine hc'.trans ?_
  have hterm : ∀ k ∈ Ks', (({k} ×ˢ (A1 k ×ˢ Fintype.piFinset fun _ : Fin 3 => A2 k)).card : ℝ) ≤
      (Real.pi * L₁ / P.eps + 1) ^ 2 * ((Real.pi * L₂ / P.eps + 1) ^ 2) ^ 3 := by
    intro k hk
    have hk1 := (Finset.mem_filter.1 hk).2
    rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Finset.card_singleton,
      one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    have e1 := sgr_anchors P hs hk1 x hL₁
    have e2 := sgr_anchors P hs hk1 x hL₂
    exact mul_le_mul e1 (pow_le_pow_left₀ (Nat.cast_nonneg _) e2 3) (by positivity)
      (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (Ks'.card : ℝ) ≤ Ks.card := by exact_mod_cast Finset.card_filter_le _ _
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- The scales `k` with `cQ(2^k) ≤ E ≤ C₁Q(2^k)` number at most `C₁/c + 1`. -/
private theorem sgr_U_card {c C₁ : ℝ} (hc : 0 < c) (hC : 0 ≤ C₁) (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (E : ℝ) (Ks : Finset ℕ)
    (h : ∀ k ∈ Ks, c * fsQ β b (2 ^ k) ≤ E ∧ E ≤ C₁ * fsQ β b (2 ^ k)) :
    (Ks.card : ℝ) ≤ C₁ / c + 1 := by
  have hF : (⌊C₁ / c⌋₊ : ℝ) ≤ C₁ / c := Nat.floor_le (div_nonneg hC hc.le)
  rcases Ks.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ C₁ / c := div_nonneg hC hc.le
    linarith
  set k₀ := Ks.min' hne
  have hk : ∀ k ∈ Ks, k ≤ k₀ + ⌊C₁ / c⌋₊ := by
    intro k hk
    have hk0 : k₀ ≤ k := Finset.min'_le Ks k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = k₀ + d := ⟨k - k₀, by omega⟩
    have hQ0 : 0 < fsQ β b (2 ^ k₀) := sgr_Q_pos hβ b (by positivity)
    have hv : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
    have hr := (fsQ_ratio (b := b) hβ (by positivity : (0 : ℝ) < 2 ^ k₀) hv).1
    have e : (2 : ℝ) ^ d * 2 ^ k₀ = 2 ^ (k₀ + d) := by rw [pow_add, mul_comm]
    rw [e] at hr
    have hself : (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ d) ^ (2 - β / Real.log 2) :=
      Real.self_le_rpow_of_one_le hv (sgr_gamma hβ8)
    have h1 := (h _ (Finset.min'_mem Ks hne)).2
    have h2 := (h _ hk).1
    have h3 : (2 : ℝ) ^ d * fsQ β b (2 ^ k₀) ≤ fsQ β b (2 ^ (k₀ + d)) :=
      (mul_le_mul_of_nonneg_right hself hQ0.le).trans hr
    have h4 : c * ((2 : ℝ) ^ d * fsQ β b (2 ^ k₀)) ≤ C₁ * fsQ β b (2 ^ k₀) :=
      ((mul_le_mul_of_nonneg_left h3 hc.le).trans h2).trans h1
    have h5 : (2 : ℝ) ^ d ≤ C₁ / c := by
      rw [le_div_iff₀ hc]
      have h6 : (2 : ℝ) ^ d * c * fsQ β b (2 ^ k₀) ≤ C₁ * fsQ β b (2 ^ k₀) := by linarith
      exact le_of_mul_le_mul_right h6 hQ0
    have hd : (d : ℝ) ≤ C₁ / c := by
      have : (d : ℝ) < 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    exact Nat.add_le_add_left (Nat.le_floor hd) k₀
  have hsub : Ks ⊆ Finset.Icc k₀ (k₀ + ⌊C₁ / c⌋₊) := fun k hk' =>
    Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hk', hk k hk'⟩
  have hc' := Finset.card_le_card hsub
  rw [Nat.card_Icc, show k₀ + ⌊C₁ / c⌋₊ + 1 - k₀ = ⌊C₁ / c⌋₊ + 1 by omega] at hc'
  have : (Ks.card : ℝ) ≤ (⌊C₁ / c⌋₊ : ℝ) + 1 := by exact_mod_cast hc'
  linarith

/-- The groups indexed by `Fin #T` through `T.equivFin` with a property number at most the slots
of `T` with it. -/
private theorem sgr_card_fin {γ : Type*} (T : Finset γ) (Q : γ → Prop) [DecidablePred Q]
    [DecidablePred fun t : Fin T.card => Q (T.equivFin.symm t).val] :
    (Finset.univ.filter (fun t : Fin T.card => Q (T.equivFin.symm t).val)).card ≤
      (T.filter Q).card := by
  refine Finset.card_le_card_of_injOn (fun t => (T.equivFin.symm t).val) (fun t ht => ?_)
    (fun t _ t' _ htt => ?_)
  · exact Finset.mem_filter.2 ⟨(T.equivFin.symm t).property, (Finset.mem_filter.1 ht).2⟩
  · exact T.equivFin.symm.injective (Subtype.ext htt)

end Count

/-! ### The clauses on one slot -/

section Clauses

open scoped Classical

variable {N : ℕ} [NeZero N] {P : SpatialGroups_Const} {S : Matrix (Site N) (Site N) ℂ}
  {β b h D : ℝ}

private theorem sgr_mem_U {s : ℕ × Site N × (Fin 3 → Site N)} {u : Site N}
    (hu : u ∈ (spatialGroups_grp P S β b h D s).I ∪ (spatialGroups_grp P S β b h D s).L₁ ∪
      (spatialGroups_grp P S β b h D s).L₂) :
    (Finset.univ.filter (spatialGroups_inJ P S β b h D s.1 s.2.1 s.2.2)).Nonempty ∧
      ∃ i, u ∈ spatialGroups_part P S β b s.1 (s.2.2 i) := by
  simp only [spatialGroups_grp, Finset.mem_union] at hu
  rcases hu with (hu | hu) | hu
  · exact ⟨(sgr_mem_port.1 hu).1, 0, (sgr_mem_port.1 hu).2⟩
  · exact ⟨(sgr_mem_port.1 hu).1, 1, (sgr_mem_port.1 hu).2⟩
  · exact ⟨(sgr_mem_port.1 hu).1, 2, (sgr_mem_port.1 hu).2⟩

private theorem sgr_mem_J {s : ℕ × Site N × (Fin 3 → Site N)} {j : Site N} :
    j ∈ (spatialGroups_grp P S β b h D s).J ↔ spatialGroups_inJ P S β b h D s.1 s.2.1 s.2.2 j := by
  simp only [spatialGroups_grp, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The `P_j`-mass of a set dominates that of another whenever its sites of positive `P_{ji}`
lie in it. -/
private theorem sgr_mass_sub {j : Site N} {F F' : Finset (Site N)}
    (h : ∀ i ∈ F, scatP S j i ≠ 0 → i ∈ F') :
    ∑ i ∈ F, scatP S j i ≤ ∑ i ∈ F', scatP S j i := by
  rw [← Finset.sum_filter_ne_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => h i (Finset.mem_filter.1 hi).1
    (Finset.mem_filter.1 hi).2) (fun i _ _ => sgr_P_nonneg S j i)

/-- `P_{jl} > 0` and `h_{jl} ≤ 1/2` give `0 < Q_{jl} ≤ 1`. -/
private theorem sgr_wQ_of (hT : Sᵀ = S) {j l : Site N} (hP : scatP S j l ≠ 0)
    (hH : wH (scatW S) j l ≤ 1 / 2) : 0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1 := by
  have hW0 := sgr_W_nonneg S j l
  have hWne : scatW S j l ≠ 0 := fun h0 => hP (by unfold scatP; rw [h0, zero_div])
  have hW : 0 < scatW S j l := lt_of_le_of_ne hW0 (Ne.symm hWne)
  have hαj : 0 < wAlpha (scatW S) j :=
    hW.trans_le (Finset.single_le_sum (fun k _ => sgr_W_nonneg S j k) (Finset.mem_univ l))
  have hαl : 0 < wAlpha (scatW S) l := by
    rw [sgr_W_symm hT] at hW
    exact hW.trans_le (Finset.single_le_sum (fun k _ => sgr_W_nonneg S l k) (Finset.mem_univ j))
  have hQ : 0 < wQ (scatW S) j l := by unfold wQ; positivity
  refine ⟨hQ, ?_⟩
  unfold wH at hH
  rw [div_le_iff₀ (by linarith)] at hH
  linarith

/-- The portions of a column of `spatial_portions` give the three masses at the cell anchors of
its portion centres. -/
private theorem sgr_valid_of (hT : Sᵀ = S) {k : ℕ} (hε : 1 ≤ P.eps * 2 ^ k)
    {j : Site N} (hk : rowRadius S β b j = 2 ^ k) (w : Fin 3 → Site N)
    (hp : ∀ b', P.p₀ ≤ ∑ i ∈ Finset.univ.filter (fun i =>
      ‖siteVec N i - siteVec N (w b')‖ ≤ P.s₀ * rowRadius S β b j / 8 ∧
      P.c * fsQ β b (rowRadius S β b j) ≤ fsE S β b i ∧
      fsE S β b i ≤ P.C₁ * fsQ β b (rowRadius S β b j) ∧
      P.c ≤ rowQR (scatW S) (rowRadius S β b j) i ∧ wH (scatW S) j i ≤ 1 / 2), scatP S j i) :
    spatialGroups_valid P S β b k j (fun b' => spatialGroups_cell (P.width k) (w b')) := by
  have hsub : ∀ b' i, i ∈ Finset.univ.filter (fun i =>
      ‖siteVec N i - siteVec N (w b')‖ ≤ P.s₀ * rowRadius S β b j / 8 ∧
      P.c * fsQ β b (rowRadius S β b j) ≤ fsE S β b i ∧
      fsE S β b i ≤ P.C₁ * fsQ β b (rowRadius S β b j) ∧
      P.c ≤ rowQR (scatW S) (rowRadius S β b j) i ∧ wH (scatW S) j i ≤ 1 / 2) →
      i ∈ spatialGroups_part P S β b k (spatialGroups_cell (P.width k) (w b')) ∧
        wH (scatW S) j i ≤ 1 / 2 := by
    intro b' i hi
    rw [hk] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi
    refine ⟨sgr_mem_part.2 ⟨?_, h2, h3, h4⟩, h5⟩
    have h6 := sgr_cell_close P hε (w b')
    have := sgr_tri i (w b') (spatialGroups_cell (P.width k) (w b'))
    linarith
  refine ⟨(hp 0).trans (sgr_mass_sub fun i hi _ => ?_), (hp 1).trans (sgr_mass_sub fun i hi hP =>
    ?_), (hp 2).trans (sgr_mass_sub fun i hi hP => ?_)⟩
  · exact Finset.mem_filter.2 (hsub 0 i hi)
  · exact Finset.mem_filter.2 ⟨(hsub 1 i hi).1, sgr_wQ_of hT hP (hsub 1 i hi).2⟩
  · exact Finset.mem_filter.2 ⟨(hsub 2 i hi).1, sgr_wQ_of hT hP (hsub 2 i hi).2⟩

/-- The cell anchor map of a site is idempotent. -/
private theorem sgr_cell_idem {w : ℕ} (hw : 1 ≤ w) (u : Site N) :
    spatialGroups_cell w (spatialGroups_cell w u) = spatialGroups_cell w u :=
  Prod.ext (sgr_cell1_idem hw u.1) (sgr_cell1_idem hw u.2)

/-- A selected column of `spatial_portions` with `𝒩_j(2/c₁, c) ≤ K D` lies in some slot. -/
private theorem sgr_exists_slot (hT : Sᵀ = S) (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) {j : Site N} {k : ℕ}
    (hk : rowRadius S β b j = 2 ^ k) (hε : 1 ≤ P.eps * 2 ^ k)
    (hwin : IsWindowRow S β b P.a h j)
    (hloc : localAp (scatW S) (rowRadius S β b j) (2 / P.c₁) P.c j ≤ P.K * D)
    (w : Fin 3 → Site N)
    (hw : ∀ b', P.s₀ * rowRadius S β b j ≤ ‖siteVec N j - siteVec N (w b')‖ ∧
      ‖siteVec N j - siteVec N (w b')‖ ≤ P.A * rowRadius S β b j ∧
      (∀ b'', b' ≠ b'' → P.s₀ * rowRadius S β b j ≤ ‖siteVec N (w b') - siteVec N (w b'')‖) ∧
      P.p₀ ≤ ∑ i ∈ Finset.univ.filter (fun i =>
        ‖siteVec N i - siteVec N (w b')‖ ≤ P.s₀ * rowRadius S β b j / 8 ∧
        P.c * fsQ β b (rowRadius S β b j) ≤ fsE S β b i ∧
        fsE S β b i ≤ P.C₁ * fsQ β b (rowRadius S β b j) ∧
        P.c ≤ rowQR (scatW S) (rowRadius S β b j) i ∧ wH (scatW S) j i ≤ 1 / 2), scatP S j i) :
    ∃ k ℓ x, spatialGroups_inJ P S β b h D k ℓ x j := by
  have hw1 := (sgr_width P hε).1
  set ℓ := spatialGroups_cell (P.width k) j
  set x : Fin 3 → Site N := fun b' => spatialGroups_cell (P.width k) (w b')
  refine ⟨k, ℓ, x, hwin, hloc, hk, rfl, ⟨hε, sgr_cell_idem hw1 j,
    fun i => sgr_cell_idem hw1 (w i), fun i => ?_, fun i i' hii => ?_⟩,
    sgr_valid_of hT hε hk w fun b' => (hw b').2.2.2⟩
  · have hj : ‖siteVec N j - siteVec N ℓ‖ ≤ P.s₀ * 2 ^ k / 16 := sgr_cell_close P hε j
    have hx : ‖siteVec N (w i) - siteVec N (x i)‖ ≤ P.s₀ * 2 ^ k / 16 :=
      sgr_cell_close P hε (w i)
    obtain ⟨h1, h2, -, -⟩ := hw i
    rw [hk] at h1 h2
    have ta := sgr_tri j ℓ (w i)
    have tb := sgr_tri ℓ (x i) (w i)
    have tc := sgr_tri (x i) (w i) ℓ
    have td := sgr_tri (w i) j ℓ
    have e1 : ‖siteVec N (x i) - siteVec N (w i)‖ = ‖siteVec N (w i) - siteVec N (x i)‖ :=
      norm_sub_rev _ _
    have e2 : ‖siteVec N ℓ - siteVec N (x i)‖ = ‖siteVec N (x i) - siteVec N ℓ‖ :=
      norm_sub_rev _ _
    have e3 : ‖siteVec N (w i) - siteVec N j‖ = ‖siteVec N j - siteVec N (w i)‖ :=
      norm_sub_rev _ _
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hs2 : P.s₀ * 2 ^ k ≤ 2 ^ k := mul_le_of_le_one_left h2k.le hs1
    constructor
    · linarith
    · linarith
  · have hx : ‖siteVec N (w i) - siteVec N (x i)‖ ≤ P.s₀ * 2 ^ k / 16 :=
      sgr_cell_close P hε (w i)
    have hx' : ‖siteVec N (w i') - siteVec N (x i')‖ ≤ P.s₀ * 2 ^ k / 16 :=
      sgr_cell_close P hε (w i')
    have h1 := (hw i).2.2.1 i' hii
    rw [hk] at h1
    have t1 := sgr_tri (w i) (x i) (w i')
    have t2 := sgr_tri (x i) (x i') (w i')
    have e1 : ‖siteVec N (x i') - siteVec N (w i')‖ = ‖siteVec N (w i') - siteVec N (x i')‖ :=
      norm_sub_rev _ _
    linarith

end Clauses

/-! ### The clauses of §44.1.5 [step:FS5] on one slot -/

section SlotClauses

open scoped Classical

variable {N : ℕ} [NeZero N] {P : SpatialGroups_Const} {S : Matrix (Site N) (Site N) ℂ}
  {β b h D : ℝ}

private theorem sgr_port_eq {s : ℕ × Site N × (Fin 3 → Site N)} {j : Site N}
    (hj : j ∈ (spatialGroups_grp P S β b h D s).J) (i : Fin 3) :
    spatialGroups_port P S β b h D s i = spatialGroups_part P S β b s.1 (s.2.2 i) :=
  if_pos ⟨j, hj⟩

/-- The sum of `α` over the portions of a slot is at most `𝒩_j(2/c₁, c) ≤ K D` for a column
`j`, and `0 ≤ K D` without columns. -/
private theorem sgr_aperture (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hA1 : 1 ≤ P.A)
    (hKD : 0 ≤ P.K * D) {s : ℕ × Site N × (Fin 3 → Site N)}
    (hg : spatialGroups_geom P s.1 s.2.1 s.2.2) :
    (∑ i ∈ (spatialGroups_grp P S β b h D s).I, scatAlpha S i) +
      ∑ l ∈ (spatialGroups_grp P S β b h D s).L₁ ∪ (spatialGroups_grp P S β b h D s).L₂,
        scatAlpha S l ≤ P.K * D := by
  by_cases hne : (spatialGroups_grp P S β b h D s).J.Nonempty
  · obtain ⟨j, hj⟩ := hne
    have hin := sgr_mem_J.1 hj
    have hc₁ := sgr_c₁_pos hs hA1
    obtain ⟨hc₁s, hc₁A⟩ := sgr_c₁_le (P := P) hA1
    have h2k : (0 : ℝ) < 2 ^ s.1 := by positivity
    have hR : rowRadius S β b j = 2 ^ s.1 := hin.2.2.1
    have hdisj : Disjoint (spatialGroups_grp P S β b h D s).I
        ((spatialGroups_grp P S β b h D s).L₁ ∪ (spatialGroups_grp P S β b h D s).L₂) := by
      refine Finset.disjoint_left.2 fun u hu hu' => ?_
      have hu0 : u ∈ spatialGroups_part P S β b s.1 (s.2.2 0) := (sgr_mem_port.1 hu).2
      rcases Finset.mem_union.1 hu' with h1 | h1
      · have := sgr_sep_port hs1 hg (by decide : (0 : Fin 3) ≠ 1) hu0 (sgr_mem_port.1 h1).2
        rw [sub_self, norm_zero] at this
        nlinarith
      · have := sgr_sep_port hs1 hg (by decide : (0 : Fin 3) ≠ 2) hu0 (sgr_mem_port.1 h1).2
        rw [sub_self, norm_zero] at this
        nlinarith
    rw [← Finset.sum_union hdisj]
    refine le_trans ?_ hin.2.1
    unfold localAp
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
      (fun i _ _ => sgr_alpha_nonneg S i)
    have hu2 : u ∈ (spatialGroups_grp P S β b h D s).I ∪ (spatialGroups_grp P S β b h D s).L₁ ∪
        (spatialGroups_grp P S β b h D s).L₂ := by
      rw [Finset.union_assoc]; exact hu
    obtain ⟨-, i, hu⟩ := sgr_mem_U hu2
    have h1 := (sgr_port_geom hs1 hg hu).2
    have h2 := sgr_col_geom hin
    have h3 := sgr_tri u s.2.1 j
    rw [norm_sub_rev (siteVec N s.2.1) (siteVec N j)] at h3
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hR]
      have h4 : (P.A + 3) * 2 ^ s.1 ≤ 2 / P.c₁ * 2 ^ s.1 := by
        refine mul_le_mul_of_nonneg_right ?_ h2k.le
        rw [le_div_iff₀ hc₁]
        nlinarith
      nlinarith
    · rw [hR]
      exact (sgr_mem_part.1 hu).2.2.2
  · have hI : ∀ i, spatialGroups_port P S β b h D s i = ∅ := fun i => if_neg hne
    change (∑ i ∈ spatialGroups_port P S β b h D s 0, scatAlpha S i) +
      ∑ l ∈ spatialGroups_port P S β b h D s 1 ∪ spatialGroups_port P S β b h D s 2,
        scatAlpha S l ≤ P.K * D
    rw [hI, hI, hI, Finset.union_empty, Finset.sum_empty, add_zero]
    exact hKD

/-- The per-slot clauses of `GroupClauses`. -/
private theorem sgr_slot_clauses (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hA1 : 1 ≤ P.A)
    (hKD : 0 ≤ P.K * D) {s : ℕ × Site N × (Fin 3 → Site N)}
    (hg : spatialGroups_geom P s.1 s.2.1 s.2.2) (g : FSGroup N)
    (hgd : g = spatialGroups_grp P S β b h D s) :
    (∀ i ∈ g.I, g.ρ i = 1) ∧
    (∀ j' ∈ g.J,
      IsWindowRow S β b P.a h j' ∧ rowRadius S β b j' = g.R ∧
      P.p₀ ≤ ∑ i ∈ g.I.filter (fun i => wH (scatW S) j' i ≤ 1 / 2), scatP S j' i ∧
      P.p₀ ≤ ∑ l ∈ g.L₁.filter (fun l => 0 < wQ (scatW S) j' l ∧ wQ (scatW S) j' l ≤ 1),
        scatP S j' l ∧
      P.p₀ ≤ ∑ l ∈ g.L₂.filter (fun l => 0 < wQ (scatW S) j' l ∧ wQ (scatW S) j' l ≤ 1),
        scatP S j' l) ∧
    (∀ i ∈ g.I ∪ g.L₁ ∪ g.L₂,
      P.c * fsQ β b g.R ≤ fsE S β b i ∧ fsE S β b i ≤ P.C₁ * fsQ β b g.R ∧
      P.c ≤ rowQR (scatW S) g.R i) ∧
    (∀ u ∈ g.I ∪ g.L₁ ∪ g.L₂ ∪ g.J, ‖siteVec N u - siteVec N g.o‖ ≤ g.R / P.c₁) ∧
    (∀ i ∈ g.I, ∀ l ∈ g.L₁ ∪ g.L₂ ∪ g.J, P.c₁ * g.R ≤ ‖siteVec N i - siteVec N l‖) ∧
    (∀ l ∈ g.L₁, ∀ l' ∈ g.L₂ ∪ g.J, P.c₁ * g.R ≤ ‖siteVec N l - siteVec N l'‖) ∧
    (∀ l ∈ g.L₂, ∀ j' ∈ g.J, P.c₁ * g.R ≤ ‖siteVec N l - siteVec N j'‖) ∧
    (∑ i ∈ g.I, scatAlpha S i) + ∑ l ∈ g.L₁ ∪ g.L₂, scatAlpha S l ≤ P.K * D := by
  subst hgd
  have hc₁ := sgr_c₁_pos hs hA1
  obtain ⟨hc₁s, hc₁A⟩ := sgr_c₁_le (P := P) hA1
  have h2k : (0 : ℝ) < 2 ^ s.1 := by positivity
  have hRc : ∀ {L : ℝ}, L * P.c₁ ≤ 1 → L * 2 ^ s.1 ≤ 2 ^ s.1 / P.c₁ := fun hL => by
    rw [le_div_iff₀ hc₁]; nlinarith
  have hsep : P.c₁ * 2 ^ s.1 ≤ P.s₀ * 2 ^ s.1 / 2 := by nlinarith
  have hport : ∀ i {u}, u ∈ spatialGroups_port P S β b h D s i →
      u ∈ spatialGroups_part P S β b s.1 (s.2.2 i) := fun i u hu => (sgr_mem_port.1 hu).2
  refine ⟨fun _ _ => rfl, fun j' hj' => ?_, fun u hu => ?_, fun u hu => ?_, fun i hi l hl => ?_,
    fun l hl l' hl' => ?_, fun l hl j' hj' => ?_, sgr_aperture hs hs1 hA1 hKD hg⟩
  · have hin := sgr_mem_J.1 hj'
    change IsWindowRow S β b P.a h j' ∧ rowRadius S β b j' = 2 ^ s.1 ∧
      P.p₀ ≤ ∑ i ∈ (spatialGroups_port P S β b h D s 0).filter
        (fun i => wH (scatW S) j' i ≤ 1 / 2), scatP S j' i ∧
      P.p₀ ≤ ∑ l ∈ (spatialGroups_port P S β b h D s 1).filter
        (fun l => 0 < wQ (scatW S) j' l ∧ wQ (scatW S) j' l ≤ 1), scatP S j' l ∧
      P.p₀ ≤ ∑ l ∈ (spatialGroups_port P S β b h D s 2).filter
        (fun l => 0 < wQ (scatW S) j' l ∧ wQ (scatW S) j' l ≤ 1), scatP S j' l
    rw [sgr_port_eq hj', sgr_port_eq hj', sgr_port_eq hj']
    exact ⟨hin.1, hin.2.2.1, hin.2.2.2.2.2⟩
  · obtain ⟨-, i, hu⟩ := sgr_mem_U hu
    exact (sgr_mem_part.1 hu).2
  · rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨-, i, hu⟩ := sgr_mem_U hu
      exact (sgr_port_geom hs1 hg hu).2.trans (hRc (by linarith))
    · have h1 := sgr_col_geom (sgr_mem_J.1 hu)
      refine h1.trans ((show P.s₀ * 2 ^ s.1 / 16 ≤ 1 * 2 ^ s.1 by nlinarith).trans
        (hRc (by linarith)))
  · have hi0 := hport 0 hi
    rcases Finset.mem_union.1 hl with hl | hl
    · rcases Finset.mem_union.1 hl with hl | hl
      · exact hsep.trans (sgr_sep_port hs1 hg (by decide) hi0 (hport 1 hl))
      · exact hsep.trans (sgr_sep_port hs1 hg (by decide) hi0 (hport 2 hl))
    · exact hsep.trans (sgr_sep_col hs hs1 hi0 (sgr_mem_J.1 hl))
  · have hl1 := hport 1 hl
    rcases Finset.mem_union.1 hl' with hl' | hl'
    · exact hsep.trans (sgr_sep_port hs1 hg (by decide) hl1 (hport 2 hl'))
    · exact hsep.trans (sgr_sep_col hs hs1 hl1 (sgr_mem_J.1 hl'))
  · exact hsep.trans (sgr_sep_col hs hs1 (hport 2 hl) (sgr_mem_J.1 hj'))

end SlotClauses

/-! ### Measurability of the groups -/

section GroupMeas

open scoped Classical

variable {N : ℕ} [NeZero N] {P : SpatialGroups_Const} {α : Type*} [MeasurableSpace α]
  {S : α → Matrix (Site N) (Site N) ℂ} {b : α → ℝ} {β h D : ℝ}

private theorem sgr_sumF_meas {ι : Type*} [Fintype ι] {F : α → Finset ι}
    (hF : ∀ i, MeasurableSet {w | i ∈ F w}) {f : α → ι → ℝ} (hf : ∀ i, Measurable fun w => f w i) :
    Measurable fun w => ∑ i ∈ F w, f w i := by
  have e : (fun w => ∑ i ∈ F w, f w i) = fun w => ∑ i, if i ∈ F w then f w i else 0 := by
    funext w
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [e]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite (hF i) (hf i) measurable_const

private theorem sgr_fs_eq_meas {ι : Type*} [Fintype ι] {F : α → Finset ι}
    (hF : ∀ i, MeasurableSet {w | i ∈ F w}) (s : Finset ι) : MeasurableSet {w | F w = s} := by
  have e : {w | F w = s} = ⋂ i, {w | i ∈ F w ↔ i ∈ s} := by
    ext w
    simp [Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ s
  · simp only [hi, iff_true]
    exact hF i
  · simp only [hi, iff_false]
    exact (hF i).compl

private theorem sgr_rowQR_meas (hS : ∀ i k, Measurable fun w => S w i k) {R : α → ℝ}
    (hR : Measurable R) (i : Site N) : Measurable fun w => rowQR (scatW (S w)) (R w) i := by
  have hW := sgr_W_meas hS
  unfold rowQR wP wAlpha
  exact Finset.measurable_sum _ fun k _ => ((hW i k).div (Finset.measurable_sum _ fun l _ =>
    hW i l)).mul (measurable_const.min (measurable_const.div (hR.pow_const 2)))

private theorem sgr_localAp_meas (hS : ∀ i k, Measurable fun w => S w i k) {R : α → ℝ}
    (hR : Measurable R) (A δ : ℝ) (j : Site N) :
    Measurable fun w => localAp (scatW (S w)) (R w) A δ j := by
  unfold localAp
  refine sgr_sumF_meas (fun i => ?_) fun i => sgr_alpha_meas hS i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (measurableSet_le measurable_const (measurable_const.mul hR)).inter
    (measurableSet_le measurable_const (sgr_rowQR_meas hS hR i))

private theorem sgr_part_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (k : ℕ) (x u : Site N) :
    MeasurableSet {w | u ∈ spatialGroups_part P (S w) β (b w) k x} := by
  simp only [sgr_mem_part]
  have hQ : Measurable fun w => fsQ β (b w) (2 ^ k) :=
    (sgr_Q_meas β).comp (hb.prodMk measurable_const)
  have hE := sgr_E_meas hS hb β u
  exact (MeasurableSet.const _).inter ((measurableSet_le (measurable_const.mul hQ) hE).inter
    ((measurableSet_le hE (measurable_const.mul hQ)).inter
      (measurableSet_le measurable_const (sgr_rowQR_meas hS measurable_const u))))

private theorem sgr_wQ_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wQ (scatW (S w)) i k := by
  have hW := sgr_W_meas hS
  unfold wQ wAlpha
  exact (hW i k).div ((Finset.measurable_sum _ fun l _ => hW i l).mul
    (Finset.measurable_sum _ fun l _ => hW k l))

private theorem sgr_valid_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (k : ℕ) (j : Site N) (x : Fin 3 → Site N) :
    MeasurableSet {w | spatialGroups_valid P (S w) β (b w) k j x} := by
  have hQ := sgr_wQ_meas hS j
  unfold spatialGroups_valid
  simp only [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_) <;>
  apply measurableSet_le measurable_const <;>
  refine sgr_sumF_meas (fun l => ?_) fun l => sgr_P_meas hS j l <;>
  simp only [Finset.mem_filter]
  · exact (sgr_part_meas hS hb k _ l).inter (measurableSet_le (sgr_wH_meas hS j l) measurable_const)
  · exact (sgr_part_meas hS hb k _ l).inter ((measurableSet_lt measurable_const (hQ l)).inter
      (measurableSet_le (hQ l) measurable_const))
  · exact (sgr_part_meas hS hb k _ l).inter ((measurableSet_lt measurable_const (hQ l)).inter
      (measurableSet_le (hQ l) measurable_const))

private theorem sgr_inJ_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (k : ℕ) (ℓ : Site N) (x : Fin 3 → Site N)
    (j : Site N) : MeasurableSet {w | spatialGroups_inJ P (S w) β (b w) h D k ℓ x j} := by
  have hR := sgr_R_meas hS hb hβ hβ8 j
  exact (sgr_win_meas hS hb hβ hβ8 P.a h j).inter
    ((measurableSet_le (sgr_localAp_meas hS hR _ _ j) measurable_const).inter
      ((measurableSet_eq_fun hR measurable_const).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter (sgr_valid_meas hS hb k j x)))))

private theorem sgr_J_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (s : ℕ × Site N × (Fin 3 → Site N)) (j : Site N) :
    MeasurableSet {w | j ∈ (spatialGroups_grp P (S w) β (b w) h D s).J} := by
  simp only [sgr_mem_J]
  exact sgr_inJ_meas hS hb hβ hβ8 _ _ _ j

private theorem sgr_port_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (s : ℕ × Site N × (Fin 3 → Site N)) (i : Fin 3)
    (u : Site N) : MeasurableSet {w | u ∈ spatialGroups_port P (S w) β (b w) h D s i} := by
  simp only [sgr_mem_port]
  have e : {w | (Finset.univ.filter
      (spatialGroups_inJ P (S w) β (b w) h D s.1 s.2.1 s.2.2)).Nonempty} =
      ⋃ j, {w | spatialGroups_inJ P (S w) β (b w) h D s.1 s.2.1 s.2.2 j} := by
    ext w
    simp [Finset.Nonempty]
  have hne : MeasurableSet {w | (Finset.univ.filter
      (spatialGroups_inJ P (S w) β (b w) h D s.1 s.2.1 s.2.2)).Nonempty} := by
    rw [e]
    exact MeasurableSet.iUnion fun j => sgr_inJ_meas hS hb hβ hβ8 _ _ _ j
  exact hne.inter (sgr_part_meas hS hb _ _ u)

private theorem sgr_exJ_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (j : Site N) :
    MeasurableSet {w | ∃ k ℓ x, spatialGroups_inJ P (S w) β (b w) h D k ℓ x j} := by
  have e : {w | ∃ k ℓ x, spatialGroups_inJ P (S w) β (b w) h D k ℓ x j} =
      ⋃ k, ⋃ ℓ, ⋃ x, {w | spatialGroups_inJ P (S w) β (b w) h D k ℓ x j} := by
    ext w
    simp
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun ℓ => MeasurableSet.iUnion fun x =>
    sgr_inJ_meas hS hb hβ hβ8 k ℓ x j

end GroupMeas

/-! ### The central integrand and the overlap counts -/

section CenCount

open scoped Classical

variable {N : ℕ} [NeZero N] {P : SpatialGroups_Const} {S : Matrix (Site N) (Site N) ℂ}
  {β b h D : ℝ}

private theorem sgr_logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Every grouped column lies in some group of the slots of `[lo, hi]`, so the central
integrand is at most the summed group integrand. -/
private theorem sgr_cen_le (hβ : 0 ≤ β) {G : Site N → ℝ} (hG : ∀ i, 0 ≤ G i) {lo hi : ℝ}
    (hlo : lo ≤ b - 13 * h ^ 2) (hhi : b + 13 * h ^ 2 ≤ hi) :
    spatialGroups_cen P S G β b h D ≤ ∑ t : Fin (spatialGroups_slots N P lo hi).card,
      ∑ j' ∈ (spatialGroups_grp P S β b h D
          ((spatialGroups_slots N P lo hi).equivFin.symm t).val).J,
        G j' * fsQ β b (spatialGroups_grp P S β b h D
          ((spatialGroups_slots N P lo hi).equivFin.symm t).val).R * scatAlpha S j' := by
  set T := spatialGroups_slots N P lo hi with hT
  have hR : ∀ t : Fin T.card, ∑ j' ∈ (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).J,
      G j' * fsQ β b (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).R * scatAlpha S j' =
      ∑ j', if spatialGroups_inJ P S β b h D (T.equivFin.symm t).val.1
          (T.equivFin.symm t).val.2.1 (T.equivFin.symm t).val.2.2 j' then
        G j' * fsQ β b (2 ^ (T.equivFin.symm t).val.1) * scatAlpha S j' else 0 :=
    fun t => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl fun t _ => hR t, Finset.sum_comm]
  unfold spatialGroups_cen
  refine Finset.sum_le_sum fun j _ => ?_
  have hnn : ∀ t : Fin T.card, 0 ≤ (if spatialGroups_inJ P S β b h D (T.equivFin.symm t).val.1
      (T.equivFin.symm t).val.2.1 (T.equivFin.symm t).val.2.2 j then
      G j * fsQ β b (2 ^ (T.equivFin.symm t).val.1) * scatAlpha S j else 0) := fun t => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (hG j) (sgr_Q_nonneg hβ _ _)) (sgr_alpha_nonneg S j)
    · exact le_rfl
  split_ifs with hc
  · obtain ⟨hlog, k, ℓ, x, hin⟩ := hc
    have hk : rowRadius S β b j = 2 ^ k := hin.2.2.1
    rw [hk, sgr_logb_two_pow] at hlog
    have hmem : (k, ℓ, x) ∈ T := by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 ?_,
        Nat.le_floor ?_⟩, Finset.mem_univ _⟩, hin.2.2.2.2.1⟩
      · linarith [(abs_le.1 hlog).1]
      · linarith [(abs_le.1 hlog).2]
    set t₀ := T.equivFin ⟨(k, ℓ, x), hmem⟩
    have ht₀ : (T.equivFin.symm t₀).val = (k, ℓ, x) := by simp [t₀]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun t _ => hnn t) (Finset.mem_univ t₀))
    rw [ht₀]
    dsimp only
    rw [if_pos hin, hk]
  · exact Finset.sum_nonneg fun t _ => hnn t

/-- Each site is in the portions of at most `(C₁/c + 1)(π(A+2)/ε + 1)²((π(2A+3)/ε + 1)²)³`
groups. -/
private theorem sgr_label_count (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hc : 0 < P.c)
    (hC : 0 ≤ P.C₁) (hA1 : 1 ≤ P.A) (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (lo hi : ℝ)
    (u : Site N) :
    ((Finset.univ.filter (fun t : Fin (spatialGroups_slots N P lo hi).card =>
      u ∈ (spatialGroups_grp P S β b h D ((spatialGroups_slots N P lo hi).equivFin.symm t).val).I ∪
        (spatialGroups_grp P S β b h D ((spatialGroups_slots N P lo hi).equivFin.symm t).val).L₁ ∪
        (spatialGroups_grp P S β b h D
          ((spatialGroups_slots N P lo hi).equivFin.symm t).val).L₂)).card : ℝ) ≤
      (P.C₁ / P.c + 1) * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2 *
        ((Real.pi * (2 * P.A + 3) / P.eps + 1) ^ 2) ^ 3) := by
  set T := spatialGroups_slots N P lo hi
  have h1 := sgr_card_fin T (fun s => u ∈ (spatialGroups_grp P S β b h D s).I ∪
    (spatialGroups_grp P S β b h D s).L₁ ∪ (spatialGroups_grp P S β b h D s).L₂)
  refine ((Nat.cast_le (α := ℝ)).2 h1).trans ?_
  set Ks := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun k => P.c * fsQ β b (2 ^ k) ≤ fsE S β b u ∧
    fsE S β b u ≤ P.C₁ * fsQ β b (2 ^ k))
  have hK : (Ks.card : ℝ) ≤ P.C₁ / P.c + 1 :=
    sgr_U_card hc hC hβ hβ8 _ Ks fun k hk => (Finset.mem_filter.1 hk).2
  refine (sgr_slot_count hs _ Ks u (by linarith) (by linarith) fun s hs' => ?_).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))
  obtain ⟨hsT, hu⟩ := Finset.mem_filter.1 hs'
  obtain ⟨hsK, hg⟩ := Finset.mem_filter.1 hsT
  obtain ⟨-, i, hui⟩ := sgr_mem_U hu
  have hU := sgr_mem_part.1 hui
  have hgeo := sgr_port_geom hs1 hg hui
  have h2k : (0 : ℝ) < 2 ^ s.1 := by positivity
  have hℓ : ‖siteVec N s.2.1 - siteVec N u‖ ≤ (P.A + 2) * 2 ^ s.1 := by
    rw [norm_sub_rev]; exact hgeo.2
  refine ⟨Finset.mem_filter.2 ⟨(Finset.mem_product.1 hsK).1, hU.2.1, hU.2.2.1⟩, hg.1, hg.2.1,
    hg.2.2.1, hℓ, fun i' => ?_⟩
  have t := sgr_tri (s.2.2 i') s.2.1 u
  have := (hg.2.2.2.1 i').2
  linarith

/-- The row numbers of a site summed over the groups containing it in `I` are at most the
label bound. -/
private theorem sgr_row_count (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hc : 0 < P.c)
    (hC : 0 ≤ P.C₁) (hA1 : 1 ≤ P.A) (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (lo hi : ℝ)
    (u : Site N) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (spatialGroups_slots N P lo hi).card =>
      u ∈ (spatialGroups_grp P S β b h D ((spatialGroups_slots N P lo hi).equivFin.symm t).val).I),
      (spatialGroups_grp P S β b h D ((spatialGroups_slots N P lo hi).equivFin.symm t).val).ρ u ≤
      (P.C₁ / P.c + 1) * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2 *
        ((Real.pi * (2 * P.A + 3) / P.eps + 1) ^ 2) ^ 3) := by
  set T := spatialGroups_slots N P lo hi
  have hsub : Finset.univ.filter (fun t : Fin T.card =>
      u ∈ (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).I) ⊆
      Finset.univ.filter (fun t : Fin T.card =>
        u ∈ (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).I ∪
        (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).L₁ ∪
        (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).L₂) :=
    fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.1 ht).2)⟩
  have e : ∑ t ∈ Finset.univ.filter (fun t : Fin T.card =>
      u ∈ (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).I),
      (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).ρ u =
      ((Finset.univ.filter (fun t : Fin T.card =>
        u ∈ (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).I)).card : ℝ) := by
    calc _ = ∑ t ∈ Finset.univ.filter (fun t : Fin T.card =>
          u ∈ (spatialGroups_grp P S β b h D (T.equivFin.symm t).val).I), (1 : ℝ) :=
          Finset.sum_congr rfl fun t _ => rfl
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [e]
  exact ((Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)).trans
    (sgr_label_count hs hs1 hc hC hA1 hβ hβ8 lo hi u)

/-- The groups at a given scale `R` with cell point within `R` of `x` number at most
`(π/ε + 1)²((π(A+2)/ε + 1)²)³`. -/
private theorem sgr_cell_count (hs : 0 < P.s₀) (hA1 : 1 ≤ P.A) (lo hi R : ℝ) (x : Site N) :
    ((Finset.univ.filter (fun t : Fin (spatialGroups_slots N P lo hi).card =>
      (spatialGroups_grp P S β b h D ((spatialGroups_slots N P lo hi).equivFin.symm t).val).R =
        R ∧ ‖siteVec N (spatialGroups_grp P S β b h D
          ((spatialGroups_slots N P lo hi).equivFin.symm t).val).o - siteVec N x‖ ≤ R)).card
          : ℝ) ≤
      1 * ((Real.pi * 1 / P.eps + 1) ^ 2 * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2) ^ 3) := by
  set T := spatialGroups_slots N P lo hi
  have h1 := sgr_card_fin T (fun s => (spatialGroups_grp P S β b h D s).R = R ∧
    ‖siteVec N (spatialGroups_grp P S β b h D s).o - siteVec N x‖ ≤ R)
  refine ((Nat.cast_le (α := ℝ)).2 h1).trans ?_
  set Ks := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun k => (2 : ℝ) ^ k = R)
  have hK : (Ks.card : ℝ) ≤ 1 := by
    have : Ks.card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' =>
      pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
        ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm)
    exact_mod_cast this
  refine (sgr_slot_count hs _ Ks x (by norm_num) (by linarith) fun s hs' => ?_).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))
  obtain ⟨hsT, hR, ho⟩ := Finset.mem_filter.1 hs'
  obtain ⟨hsK, hg⟩ := Finset.mem_filter.1 hsT
  change (2 : ℝ) ^ s.1 = R at hR
  change ‖siteVec N s.2.1 - siteVec N x‖ ≤ R at ho
  rw [← hR] at ho
  refine ⟨Finset.mem_filter.2 ⟨(Finset.mem_product.1 hsK).1, hR⟩, hg.1, hg.2.1,
    hg.2.2.1, by linarith, fun i' => ?_⟩
  have t := sgr_tri (s.2.2 i') s.2.1 x
  have := (hg.2.2.2.1 i').2
  linarith

/-- Each column is in at most `(π/ε + 1)²((π(A+2)/ε + 1)²)³` groups. -/
private theorem sgr_col_count (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hA1 : 1 ≤ P.A) (lo hi : ℝ)
    (j : Site N) :
    ((Finset.univ.filter (fun t : Fin (spatialGroups_slots N P lo hi).card =>
      j ∈ (spatialGroups_grp P S β b h D
        ((spatialGroups_slots N P lo hi).equivFin.symm t).val).J)).card : ℝ) ≤
      1 * ((Real.pi * 1 / P.eps + 1) ^ 2 * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2) ^ 3) := by
  set T := spatialGroups_slots N P lo hi
  have h1 := sgr_card_fin T (fun s => j ∈ (spatialGroups_grp P S β b h D s).J)
  refine ((Nat.cast_le (α := ℝ)).2 h1).trans ?_
  set Ks := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun k => (2 : ℝ) ^ k = rowRadius S β b j)
  have hK : (Ks.card : ℝ) ≤ 1 := by
    have : Ks.card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' =>
      pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
        ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm)
    exact_mod_cast this
  refine (sgr_slot_count hs _ Ks j (by norm_num) (by linarith) fun s hs' => ?_).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))
  obtain ⟨hsT, hj⟩ := Finset.mem_filter.1 hs'
  obtain ⟨hsK, hg⟩ := Finset.mem_filter.1 hsT
  have hin := sgr_mem_J.1 hj
  have hc := sgr_col_geom hin
  have h2k : (0 : ℝ) < 2 ^ s.1 := by positivity
  have hℓ : ‖siteVec N s.2.1 - siteVec N j‖ ≤ 1 * 2 ^ s.1 := by
    rw [norm_sub_rev]
    have : P.s₀ * 2 ^ s.1 ≤ 2 ^ s.1 := mul_le_of_le_one_left h2k.le hs1
    linarith
  refine ⟨Finset.mem_filter.2 ⟨(Finset.mem_product.1 hsK).1, hin.2.2.1.symm⟩, hg.1, hg.2.1,
    hg.2.2.1, hℓ, fun i' => ?_⟩
  have t := sgr_tri (s.2.2 i') s.2.1 j
  have := (hg.2.2.2.1 i').2
  linarith

end CenCount

/-! ### The central split of `ν₀` -/

section Split

open scoped Classical

variable {N : ℕ} [NeZero N] {P : SpatialGroups_Const} {S : Matrix (Site N) (Site N) ℂ}
  {β b h D : ℝ}

/-- A row radius with `log₂ R ≥ L ≥ 0` is `2^k` for a natural `k ≥ L`. -/
private theorem sgr_R_nat {j : Site N} {L : ℝ} (hL : 0 ≤ L)
    (hR : L ≤ Real.logb 2 (rowRadius S β b j)) :
    ∃ k : ℕ, rowRadius S β b j = 2 ^ k ∧ L ≤ k := by
  set K' : ℤ := sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b j}
  have hRK : rowRadius S β b j = (2 : ℝ) ^ K' := rfl
  have hlog : Real.logb 2 (rowRadius S β b j) = K' := by
    rw [hRK, ← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num)]
  rw [hlog] at hR
  have hK0 : 0 ≤ K' := by exact_mod_cast hL.trans hR
  refine ⟨K'.toNat, ?_, ?_⟩
  · rw [hRK, ← zpow_natCast, Int.toNat_of_nonneg hK0]
  · have : ((K'.toNat : ℤ) : ℝ) = (K' : ℝ) := by rw [Int.toNat_of_nonneg hK0]
    rw [← this] at hR
    exact_mod_cast hR

/-- `ε2^k ≥ 1` once `k ≥ log₂(128/s₀)`. -/
private theorem sgr_eps_ge (hs : 0 < P.s₀) {k : ℕ} (hk : Real.logb 2 (128 / P.s₀) ≤ k) :
    1 ≤ P.eps * 2 ^ k := by
  have h1 : (128 / P.s₀) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [← Real.rpow_logb two_pos (by norm_num) (by positivity : (0 : ℝ) < 128 / P.s₀)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hk
  rw [Real.rpow_natCast] at h1
  unfold SpatialGroups_Const.eps
  rw [div_le_iff₀ hs] at h1
  linarith

/-- The split of one row of `ν₀(Sel)`: the grouped columns plus the crowded rows of (44.5). -/
private theorem sgr_nu_split (hT : Sᵀ = S) (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) {G : Site N → ℝ} (hG : ∀ i, 0 ≤ G i)
    (hb : Real.logb 2 (128 / P.s₀) + 13 * h ^ 2 ≤ b) (hL : 0 ≤ Real.logb 2 (128 / P.s₀))
    (j : Site N) {Q₁ Q₂ Q₃ : Prop} {_ : Decidable Q₁} {_ : Decidable Q₂} {_ : Decidable Q₃}
    (h₁ : Q₁ → 0 < fsE S β b j ∧ IsWindowRow S β b P.a h j ∧
      |Real.logb 2 (rowRadius S β b j) - b| ≤ 13 * h ^ 2 ∧
      ∃ w : Fin 3 → Site N, ∀ b',
        P.s₀ * rowRadius S β b j ≤ ‖siteVec N j - siteVec N (w b')‖ ∧
        ‖siteVec N j - siteVec N (w b')‖ ≤ P.A * rowRadius S β b j ∧
        (∀ b'', b' ≠ b'' → P.s₀ * rowRadius S β b j ≤ ‖siteVec N (w b') - siteVec N (w b'')‖) ∧
        P.p₀ ≤ ∑ i ∈ Finset.univ.filter (fun i =>
          ‖siteVec N i - siteVec N (w b')‖ ≤ P.s₀ * rowRadius S β b j / 8 ∧
          P.c * fsQ β b (rowRadius S β b j) ≤ fsE S β b i ∧
          fsE S β b i ≤ P.C₁ * fsQ β b (rowRadius S β b j) ∧
          P.c ≤ rowQR (scatW S) (rowRadius S β b j) i ∧ wH (scatW S) j i ≤ 1 / 2), scatP S j i)
    (h₂ : Q₂ ↔ |Real.logb 2 (rowRadius S β b j) - b| ≤ 13 * h ^ 2 ∧
      ∃ k ℓ x, spatialGroups_inJ P S β b h D k ℓ x j)
    (h₃ : Q₃ ↔ IsWindowRow S β b P.a h j ∧
      P.K * D < localAp (scatW S) (rowRadius S β b j) (2 / P.c₁) P.c j) :
    (∑ i, if Q₁ then G j * fsQ β b (rowRadius S β b j) * scatW S j i else 0) ≤
      (if Q₂ then G j * fsQ β b (rowRadius S β b j) * scatAlpha S j else 0) +
      (if Q₃ then G j * scatAlpha S j * fsE S β b j else 0) := by
  have hα := sgr_alpha_nonneg S j
  have hQ := sgr_Q_nonneg hβ.le b (rowRadius S β b j)
  have hn2 : 0 ≤ (if Q₂ then G j * fsQ β b (rowRadius S β b j) * scatAlpha S j else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg (hG j) hQ) hα
    · exact le_rfl
  have hn3 : 0 ≤ (if Q₃ then G j * scatAlpha S j * fsE S β b j else 0) := by
    split_ifs with h3
    · exact mul_nonneg (mul_nonneg (hG j) hα) (h₃.1 h3).1.1.1.le
    · exact le_rfl
  by_cases hq : Q₁
  · obtain ⟨hE, hwin, hlog, w, hw⟩ := h₁ hq
    have hsum : (∑ i, if Q₁ then G j * fsQ β b (rowRadius S β b j) * scatW S j i else 0) =
        G j * fsQ β b (rowRadius S β b j) * scatAlpha S j := by
      simp only [if_pos hq]
      rw [← Finset.mul_sum]
      rfl
    rw [hsum]
    by_cases hloc : localAp (scatW S) (rowRadius S β b j) (2 / P.c₁) P.c j ≤ P.K * D
    · have hL13 : Real.logb 2 (128 / P.s₀) ≤ Real.logb 2 (rowRadius S β b j) := by
        linarith [(abs_le.1 hlog).1]
      obtain ⟨k, hk, hLk⟩ := sgr_R_nat hL hL13
      have hex := sgr_exists_slot (h := h) (D := D) hT hs hs1 hk (sgr_eps_ge hs hLk) hwin hloc w hw
      rw [if_pos (h₂.2 ⟨hlog, hex⟩)]
      linarith
    · rw [if_pos (h₃.2 ⟨hwin, lt_of_not_ge hloc⟩)]
      have hQE := (rowRadius_spec S hβ hβ8 hE).2.1
      have : G j * fsQ β b (rowRadius S β b j) * scatAlpha S j ≤
          G j * scatAlpha S j * fsE S β b j := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left hQE (mul_nonneg (hG j) hα)
      linarith
  · simp only [if_neg hq, Finset.sum_const_zero]
    linarith

end Split

/-! ### Goodness of the integrands -/

section Good

open scoped Classical

variable {Y : FSData}

/-- The integrand of (44.5) is good and nonnegative. -/
private theorem sgr_crowd_good (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a A δ Kp : ℝ) :
    spatialProduct_good Y (fun q z => fsCrowd (Y.S q.1) (Y.G q.2) Y.beta (Y.b₀ q.1.2 + z) Y.h
      a A δ Kp Y.D) ∧
    ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ),
      0 ≤ fsCrowd (Y.S q.1) (Y.G q.2) Y.beta (Y.b₀ q.1.2 + z) Y.h a A δ Kp Y.D := by
  have hS := sgr_S_meas hA
  have hb := sgr_b_meas hA
  have hG := sgr_spread hA hAmb
  set M := 15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Fintype.card (Site Y.N) : ℝ) * 4) *
    ((Y.N : ℝ) ^ 2 * (Y.beta / 2))
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j : Site Y.N),
      0 ≤ (if IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧ Kp * Y.D <
        localAp (scatW (Y.S q.1)) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) A δ j then
        Y.G q.2 j * scatAlpha (Y.S q.1) j * fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j else 0) ∧
      (if IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧ Kp * Y.D <
        localAp (scatW (Y.S q.1)) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) A δ j then
        Y.G q.2 j * scatAlpha (Y.S q.1) j * fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j else 0) ≤ M :=
    fun q z j => by
    split_ifs with h
    · exact sgr_mul_bd (sgr_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩ ⟨sgr_alpha_nonneg _ j,
        sgr_alpha_le (hA.unitary q.1) j⟩) ⟨h.1.1.1.le, sgr_E_le _ hβ.le _ j⟩
    · exact ⟨le_rfl, hM0⟩
  refine ⟨sgr_good_of (M := Fintype.card (Site Y.N) * M) ?_ fun q z =>
    sgr_sum_bd _ hM0 fun j _ => hterm q z j,
    fun q z => Finset.sum_nonneg fun j _ => (hterm q z j).1⟩
  unfold fsCrowd
  refine Finset.measurable_sum _ fun j _ => Measurable.ite
    ((sgr_win_meas hS hb hβ hβ8 a Y.h j).inter
    (measurableSet_lt measurable_const (sgr_localAp_meas hS (sgr_R_meas hS hb hβ hβ8 j) A δ j)))
    ?_ measurable_const
  exact (((hG.meas j).comp measurable_fst.snd).mul (sgr_alpha_meas hS j)).mul
    (sgr_E_meas hS hb Y.beta j)

/-- The central integrand of the grouped columns is good and nonnegative. -/
private theorem sgr_cen_good (P : SpatialGroups_Const) (hA : Y.Admissible) (hAmb : Y.Ambient)
    (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8) :
    spatialProduct_good Y (fun q z => spatialGroups_cen P (Y.S q.1) (Y.G q.2) Y.beta
      (Y.b₀ q.1.2 + z) Y.h Y.D) ∧
    ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ),
      0 ≤ spatialGroups_cen P (Y.S q.1) (Y.G q.2) Y.beta (Y.b₀ q.1.2 + z) Y.h Y.D := by
  have hS := sgr_S_meas hA
  have hb := sgr_b_meas hA
  have hG := sgr_spread hA hAmb
  set M := 15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) *
    ((Fintype.card (Site Y.N) : ℝ) * 4)
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j : Site Y.N),
      0 ≤ (if |Real.logb 2 (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) - (Y.b₀ q.1.2 + z)| ≤
        13 * Y.h ^ 2 ∧ ∃ k ℓ x, spatialGroups_inJ P (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) Y.h Y.D
          k ℓ x j then Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
            (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatAlpha (Y.S q.1) j else 0) ∧
      (if |Real.logb 2 (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) - (Y.b₀ q.1.2 + z)| ≤
        13 * Y.h ^ 2 ∧ ∃ k ℓ x, spatialGroups_inJ P (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) Y.h Y.D
          k ℓ x j then Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
            (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatAlpha (Y.S q.1) j else 0) ≤ M :=
    fun q z j => by
    split_ifs with h
    · obtain ⟨-, k, ℓ, x, hin⟩ := h
      exact sgr_mul_bd (sgr_GQ_bd hA hAmb hβ hβ8 q.1 q.2 _ j hin.1.1.1)
        ⟨sgr_alpha_nonneg _ j, sgr_alpha_le (hA.unitary q.1) j⟩
    · exact ⟨le_rfl, hM0⟩
  refine ⟨sgr_good_of (M := Fintype.card (Site Y.N) * M) ?_ fun q z =>
    sgr_sum_bd _ hM0 fun j _ => hterm q z j,
    fun q z => Finset.sum_nonneg fun j _ => (hterm q z j).1⟩
  unfold spatialGroups_cen
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
  · have hR := sgr_R_meas hS hb hβ hβ8 j
    exact (measurableSet_le (continuous_abs.measurable.comp ((sgr_logb_meas hR).sub hb))
      measurable_const).inter (sgr_exJ_meas hS hb hβ hβ8 j)
  · exact (((hG.meas j).comp measurable_fst.snd).mul ((sgr_Q_meas Y.beta).comp
      (hb.prodMk (sgr_R_meas hS hb hβ hβ8 j)))).mul (sgr_alpha_meas hS j)

end Good

/-! ### The groups on one piece -/

section PieceGroups

open scoped Classical

variable {X : FSData}

/-- `γ = β/log 2 ≤ 1/8` once `h ≥ 12`. -/
private theorem sgr_beta {Y : FSData} (hh : 12 ≤ Y.h) : 0 < Y.beta ∧ Y.beta ≤ Real.log 2 / 8 := by
  unfold FSData.beta
  refine ⟨div_pos one_pos (by linarith), ?_⟩
  have := Real.log_two_gt_d9
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- `log₂ A + 16h² ≤ h³` once `h ≥ 17 + |log₂ A|`. -/
private theorem sgr_hA {Y : FSData} {A : ℝ} (hh : 17 + |Real.logb 2 A| ≤ Y.h) :
    Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3 := by
  have h1 := le_abs_self (Real.logb 2 A)
  have h2 := abs_nonneg (Real.logb 2 A)
  have h3 : 1 ≤ Y.h ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hh (sq_nonneg Y.h)
  nlinarith

/-- §44.1.2: `G_u ≤ 16 G_v` for `r_{uv} ≤ L R` at a scale `R` of the window `16h²`, when
`log₂ L + 16h² ≤ h³`. -/
private theorem sgr_harnack2 {Y : FSData} (hA : Y.Admissible) (hAmb : Y.Ambient) {L : ℝ}
    (hL : 1 ≤ L) (hhL : Real.logb 2 L + 16 * Y.h ^ 2 ≤ Y.h ^ 3) (p : Y.Ω × ℝ) (y : ℝ × ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 Y.Z) {R : ℝ} (hR : 0 < R)
    (hw : |Real.logb 2 R - (Y.b₀ p.2 + z)| ≤ 16 * Y.h ^ 2) {u v : Site Y.N}
    (hr : ‖siteVec Y.N u - siteVec Y.N v‖ ≤ L * R) : Y.G y u ≤ 16 * Y.G y v := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hH := gKer_harnack (m := Y.m) hg y u v
  have hGv := (sgr_spread hA hAmb).nonneg y v
  have hwin := (hAmb.window p.2 z hz.1 hz.2).2
  have hlog : Real.logb 2 R ≤ Y.b₀ p.2 + z + 16 * Y.h ^ 2 := by
    have := (abs_le.1 hw).2; linarith
  have h2m : (0 : ℝ) < 2 ^ Y.m := by positivity
  have hLR : L * R ≤ 2 ^ Y.m := by
    have e1 : L = (2 : ℝ) ^ Real.logb 2 L := (Real.rpow_logb two_pos (by norm_num)
      (by linarith)).symm
    have e2 : R = (2 : ℝ) ^ Real.logb 2 R := (Real.rpow_logb two_pos (by norm_num) hR).symm
    rw [e1, e2, ← Real.rpow_add two_pos, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hq : ‖siteVec Y.N u - siteVec Y.N v‖ / 2 ^ Y.m ≤ 1 := by
    rw [div_le_one h2m]; exact hr.trans hLR
  have h16 : (1 + ‖siteVec Y.N u - siteVec Y.N v‖ / 2 ^ Y.m) ^ 4 ≤ 16 := by
    have h0 : 0 ≤ ‖siteVec Y.N u - siteVec Y.N v‖ / 2 ^ Y.m := by positivity
    calc (1 + ‖siteVec Y.N u - siteVec Y.N v‖ / 2 ^ Y.m) ^ 4 ≤ (1 + 1) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = 16 := by norm_num
  exact hH.trans (mul_le_mul_of_nonneg_right h16 hGv)

/-- The integrand of `𝓕` is `Σ_i G_i α_i E_i` (44.1). -/
private theorem sgr_wE (Y : FSData) (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) :
    wEnergy (Y.S q.1) (Y.wt q z) =
      ∑ i, Y.G q.2 i * scatAlpha (Y.S q.1) i * fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i := by
  unfold wEnergy FSData.wt oneWeight fsE
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [sgr_profU, sgr_W_eq]
  ring

/-- On a piece of `pieceIdx`, `a + c ≤ b₀ + z ≤ a + c + 2` for the clamped `b₀` of the piece. -/
private theorem sgr_piece_b {ac : ℤ × ℕ} (hac : ac ∈ X.pieceIdx)
    (p : X.Ω × ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 (X.piece ac.1 ac.2).Z) :
    (ac.1 : ℝ) + ac.2 ≤ (X.piece ac.1 ac.2).b₀ p.2 + z ∧
      (X.piece ac.1 ac.2).b₀ p.2 + z ≤ (ac.1 : ℝ) + ac.2 + 2 := by
  rw [FSData.pieceIdx, Finset.mem_product, Finset.mem_Icc] at hac
  have ha1 : X.h ^ 3 < (ac.1 : ℝ) + 1 :=
    (Int.lt_floor_add_one _).trans_le (by exact_mod_cast Int.add_le_add_right hac.1.1 1)
  obtain ⟨hz0, hz1⟩ := hz
  change z ≤ min 1 (X.Z - ac.2) at hz1
  change (ac.1 : ℝ) + ac.2 ≤ max (max (ac.1 : ℝ) (X.h ^ 3)) (min (X.b₀ p.2) (min ((ac.1 : ℝ) + 1)
    ((X.m : ℝ) - X.h ^ 3 - X.Z))) + ac.2 + z ∧ max (max (ac.1 : ℝ) (X.h ^ 3)) (min (X.b₀ p.2)
      (min ((ac.1 : ℝ) + 1) ((X.m : ℝ) - X.h ^ 3 - X.Z))) + ac.2 + z ≤ (ac.1 : ℝ) + ac.2 + 2
  have h1 : (ac.1 : ℝ) ≤ max (max (ac.1 : ℝ) (X.h ^ 3)) (min (X.b₀ p.2) (min ((ac.1 : ℝ) + 1)
      ((X.m : ℝ) - X.h ^ 3 - X.Z))) := le_max_of_le_left (le_max_left _ _)
  have h2 : max (max (ac.1 : ℝ) (X.h ^ 3)) (min (X.b₀ p.2) (min ((ac.1 : ℝ) + 1)
      ((X.m : ℝ) - X.h ^ 3 - X.Z))) ≤ (ac.1 : ℝ) + 1 :=
    max_le (max_le (by linarith) ha1.le) ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : z ≤ 1 := hz1.trans (min_le_left _ _)
  constructor <;> linarith

end PieceGroups

/-! ### The families of §44.1.5 [step:FS5] on the pieces -/

section PieceFamily

open scoped Classical

variable {X : FSData}

/-- The last line of (44.11) [eq:FS10] for the family of a piece: by Harnack, `Q(R) ≤ E_i/c`
on the portions and the label overlap. -/
private theorem sgr_piece_mass (P : SpatialGroups_Const) (hA : X.Admissible) (hAmb : X.Ambient)
    {ac : ℤ × ℕ} (hac : ac ∈ X.pieceIdx) (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hA1 : 1 ≤ P.A)
    (hc : 0 < P.c) (hC : 0 < P.C₁) (hh : 17 + |Real.logb 2 (P.A + 2)| ≤ X.h) {Cg : ℝ}
    (hCg : 16 * ((P.C₁ / P.c + 1) * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2 *
      ((Real.pi * (2 * P.A + 3) / P.eps + 1) ^ 2) ^ 3)) / P.c ≤ Cg) :
    (X.piece ac.1 ac.2).brk (fun q z => ∑ t, fsPsi (X.piece ac.1 ac.2).beta
      ((X.piece ac.1 ac.2).b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R *
      (X.piece ac.1 ac.2).G q.2 (spatialGroups_fam P X ac t q.1 z).o *
      (spatialGroups_fam P X ac t q.1 z).R ^ 2 *
      ∑ i ∈ (spatialGroups_fam P X ac t q.1 z).I, (spatialGroups_fam P X ac t q.1 z).ρ i *
        scatAlpha ((X.piece ac.1 ac.2).S q.1) i) ≤ Cg * (X.piece ac.1 ac.2).FF := by
  set Y := X.piece ac.1 ac.2 with hY
  have hAY : Y.Admissible := FSData.piece_admissible hA ac.1 ac.2
  have hAmbY : Y.Ambient := FSData.piece_ambient hA hAmb hac
  have hh17 : 17 ≤ X.h := by linarith [abs_nonneg (Real.logb 2 (P.A + 2))]
  obtain ⟨hβ, hβ8⟩ := sgr_beta (Y := X) (by linarith)
  set Cov := (P.C₁ / P.c + 1) * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2 *
      ((Real.pi * (2 * P.A + 3) / P.eps + 1) ^ 2) ^ 3) with hCov
  set lo : ℝ := (ac.1 : ℝ) + ac.2 - 13 * X.h ^ 2
  set hi : ℝ := (ac.1 : ℝ) + ac.2 + 2 + 13 * X.h ^ 2
  set T := spatialGroups_slots X.N P lo hi
  have hgood := sgr_FF_good hAY hAmbY
  have hY0 : 0 ≤ Y.Z := hAmbY.Z_pos.le
  have hFF0 : 0 ≤ Y.FF := sgr_brk_nonneg hY0 hgood.2
  have hhL := sgr_hA (Y := Y) (A := P.A + 2) hh
  have hG := sgr_spread hAY hAmbY
  have hCov0 : 0 ≤ Cov := mul_nonneg (by have := div_nonneg hC.le hc.le; linarith) (by positivity)
  have hpt : ∀ q z, z ∈ Set.Icc 0 Y.Z →
      0 ≤ (∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R *
        Y.G q.2 (spatialGroups_fam P X ac t q.1 z).o * (spatialGroups_fam P X ac t q.1 z).R ^ 2 *
        ∑ i ∈ (spatialGroups_fam P X ac t q.1 z).I, (spatialGroups_fam P X ac t q.1 z).ρ i *
          scatAlpha (Y.S q.1) i) ∧
      (∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R *
        Y.G q.2 (spatialGroups_fam P X ac t q.1 z).o * (spatialGroups_fam P X ac t q.1 z).R ^ 2 *
        ∑ i ∈ (spatialGroups_fam P X ac t q.1 z).I, (spatialGroups_fam P X ac t q.1 z).ρ i *
          scatAlpha (Y.S q.1) i) ≤ 16 * Cov / P.c * wEnergy (Y.S q.1) (Y.wt q z) := by
    intro q z hz
    set b := Y.b₀ q.1.2 + z
    set F : Site X.N → ℝ := fun i => 16 / P.c * (Y.G q.2 i * scatAlpha (Y.S q.1) i *
      fsE (Y.S q.1) Y.beta b i) with hF
    have hF0 : ∀ i, 0 ≤ F i := fun i => by
      have h1 := hG.nonneg q.2 i
      have h2 := sgr_alpha_nonneg (Y.S q.1) i
      have h3 : 0 ≤ fsE (Y.S q.1) Y.beta b i := Finset.sum_nonneg fun k _ =>
        mul_nonneg (sgr_P_nonneg _ _ _) (sgr_Q_nonneg hβ.le _ _)
      exact mul_nonneg (div_nonneg (by norm_num) hc.le) (mul_nonneg (mul_nonneg h1 h2) h3)
    have hterm : ∀ t, 0 ≤ fsPsi Y.beta b (spatialGroups_fam P X ac t q.1 z).R *
        Y.G q.2 (spatialGroups_fam P X ac t q.1 z).o * (spatialGroups_fam P X ac t q.1 z).R ^ 2 *
        ∑ i ∈ (spatialGroups_fam P X ac t q.1 z).I, (spatialGroups_fam P X ac t q.1 z).ρ i *
          scatAlpha (Y.S q.1) i ∧
        fsPsi Y.beta b (spatialGroups_fam P X ac t q.1 z).R *
        Y.G q.2 (spatialGroups_fam P X ac t q.1 z).o * (spatialGroups_fam P X ac t q.1 z).R ^ 2 *
        ∑ i ∈ (spatialGroups_fam P X ac t q.1 z).I, (spatialGroups_fam P X ac t q.1 z).ρ i *
          scatAlpha (Y.S q.1) i ≤ ∑ i ∈ (spatialGroups_fam P X ac t q.1 z).I, F i := by
      intro t
      set s := (T.equivFin.symm t).val
      have hg : spatialGroups_geom P s.1 s.2.1 s.2.2 :=
        (Finset.mem_filter.1 (T.equivFin.symm t).property).2
      have hR : (spatialGroups_fam P X ac t q.1 z).R = 2 ^ s.1 := rfl
      have hR0 : (0 : ℝ) < 2 ^ s.1 := by positivity
      have hψ := sgr_psi_nonneg hβ.le b (2 ^ s.1)
      have hGo := hG.nonneg q.2 (spatialGroups_fam P X ac t q.1 z).o
      have hk : (⌈lo⌉₊ : ℕ) ≤ s.1 := (Finset.mem_Icc.1 (Finset.mem_product.1
        (Finset.mem_filter.1 (T.equivFin.symm t).property).1).1).1
      have hk2 : s.1 ≤ ⌊hi⌋₊ := (Finset.mem_Icc.1 (Finset.mem_product.1
        (Finset.mem_filter.1 (T.equivFin.symm t).property).1).1).2
      have hb := sgr_piece_b hac q.1 hz
      have hhi0 : 0 ≤ hi := by
        have w : X.h ^ 3 ≤ Y.b₀ q.1.2 + z := (hAmbY.window q.1.2 z hz.1 hz.2).1
        have : (0 : ℝ) ≤ X.h ^ 3 := pow_nonneg (by linarith) 3
        have := sq_nonneg X.h
        show (0 : ℝ) ≤ (ac.1 : ℝ) + ac.2 + 2 + 13 * X.h ^ 2
        linarith [hb.2]
      have hlo' : lo ≤ s.1 := Nat.ceil_le.1 hk
      have hhi' : (s.1 : ℝ) ≤ hi := (Nat.cast_le.2 hk2).trans (Nat.floor_le hhi0)
      have hw : |Real.logb 2 ((2 : ℝ) ^ s.1) - (Y.b₀ q.1.2 + z)| ≤ 16 * Y.h ^ 2 := by
        rw [sgr_logb_two_pow, abs_le]
        change -(16 * X.h ^ 2) ≤ _ ∧ _ ≤ 16 * X.h ^ 2
        constructor <;> nlinarith
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hψ hGo) (sq_nonneg _))
        (Finset.sum_nonneg fun i _ => mul_nonneg zero_le_one (sgr_alpha_nonneg _ i)), ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hpart : i ∈ spatialGroups_part P (X.S q.1) X.beta b s.1 (s.2.2 0) :=
        (sgr_mem_port.1 hi).2
      have hU : P.c * fsQ Y.beta b (2 ^ s.1) ≤ fsE (Y.S q.1) Y.beta b i :=
        (sgr_mem_part.1 hpart).2.1
      have hd := (sgr_port_geom hs1 hg hpart).2
      rw [norm_sub_rev] at hd
      have hH := sgr_harnack2 hAY hAmbY (L := P.A + 2) (by linarith) hhL q.1 q.2 hz hR0 hw hd
      have hα := sgr_alpha_nonneg (Y.S q.1) i
      have hQ : fsQ Y.beta b (2 ^ s.1) ≤ fsE (Y.S q.1) Y.beta b i / P.c := by
        rw [le_div_iff₀ hc]; linarith
      have e : fsPsi Y.beta b (spatialGroups_fam P X ac t q.1 z).R *
          Y.G q.2 (spatialGroups_fam P X ac t q.1 z).o *
          (spatialGroups_fam P X ac t q.1 z).R ^ 2 *
          ((spatialGroups_fam P X ac t q.1 z).ρ i * scatAlpha (Y.S q.1) i) =
          fsQ Y.beta b (2 ^ s.1) * Y.G q.2 s.2.1 * scatAlpha (Y.S q.1) i := by
        change fsPsi Y.beta b (2 ^ s.1) * Y.G q.2 s.2.1 * (2 ^ s.1) ^ 2 *
          (1 * scatAlpha (Y.S q.1) i) = _
        unfold fsQ; ring
      rw [e]
      have hQ0 : 0 ≤ fsQ Y.beta b (2 ^ s.1) := sgr_Q_nonneg hβ.le b (2 ^ s.1)
      calc fsQ Y.beta b (2 ^ s.1) * Y.G q.2 s.2.1 * scatAlpha (Y.S q.1) i
          ≤ (fsE (Y.S q.1) Y.beta b i / P.c) * (16 * Y.G q.2 i) * scatAlpha (Y.S q.1) i :=
            mul_le_mul_of_nonneg_right (mul_le_mul hQ hH (hG.nonneg _ _)
              (le_trans hQ0 hQ)) hα
        _ = F i := by
          show _ = 16 / P.c * (Y.G q.2 i * scatAlpha (Y.S q.1) i * fsE (Y.S q.1) Y.beta b i)
          ring
    refine ⟨Finset.sum_nonneg fun t _ => (hterm t).1, ?_⟩
    refine (Finset.sum_le_sum fun t _ => (hterm t).2).trans ?_
    have hswap : ∑ t, ∑ i ∈ (spatialGroups_fam P X ac t q.1 z).I, F i =
        ∑ i, ((Finset.univ.filter (fun t => i ∈ (spatialGroups_fam P X ac t q.1 z).I)).card :
          ℝ) * F i := by
      rw [Finset.sum_congr rfl fun t _ => (Finset.sum_ite_mem_eq _ F).symm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, sgr_wE, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcnt : ((Finset.univ.filter (fun t => i ∈ (spatialGroups_fam P X ac t q.1 z).I)).card :
        ℝ) ≤ Cov := by
      have hsub : Finset.univ.filter (fun t => i ∈ (spatialGroups_fam P X ac t q.1 z).I) ⊆
          Finset.univ.filter (fun t => i ∈ (spatialGroups_fam P X ac t q.1 z).I ∪
            (spatialGroups_fam P X ac t q.1 z).L₁ ∪ (spatialGroups_fam P X ac t q.1 z).L₂) :=
        fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.1 ht).2)⟩
      exact ((Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)).trans
        (sgr_label_count hs hs1 hc hC.le hA1 hβ hβ8 lo hi i)
    calc ((Finset.univ.filter (fun t => i ∈ (spatialGroups_fam P X ac t q.1 z).I)).card : ℝ) *
          F i ≤ Cov * F i := mul_le_mul_of_nonneg_right hcnt (hF0 i)
      _ = 16 * Cov / P.c * (Y.G q.2 i * scatAlpha (Y.S q.1) i *
            fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i) := by
        show Cov * (16 / P.c * (Y.G q.2 i * scatAlpha (Y.S q.1) i * fsE (Y.S q.1) Y.beta b i)) = _
        ring
  calc Y.brk _ ≤ Y.brk (fun q z => 16 * Cov / P.c * wEnergy (Y.S q.1) (Y.wt q z)) :=
        sgr_brk_mono hAY hY0 (sgr_good_smul _ hgood.1) hpt
    _ = 16 * Cov / P.c * Y.FF := sgr_brk_smul _ _
    _ ≤ Cg * Y.FF := mul_le_mul_of_nonneg_right hCg hFF0

end PieceFamily

section PieceFamily2

open scoped Classical

variable {X : FSData}

/-- The summed group integrand of a piece is good and nonnegative. -/
private theorem sgr_target_good (P : SpatialGroups_Const) (hA : X.Admissible) (hAmb : X.Ambient)
    {ac : ℤ × ℕ} (hac : ac ∈ X.pieceIdx) (hβ : 0 < X.beta) (hβ8 : X.beta ≤ Real.log 2 / 8) :
    spatialProduct_good (X.piece ac.1 ac.2) (fun q z => ∑ t, ∑ j' ∈
      (spatialGroups_fam P X ac t q.1 z).J, (X.piece ac.1 ac.2).G q.2 j' *
        fsQ X.beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R *
          scatAlpha (X.S q.1) j') ∧
    ∀ (q : ((X.piece ac.1 ac.2).Ω × ℝ) × (ℝ × ℝ)) (z : ℝ), 0 ≤ ∑ t, ∑ j' ∈
      (spatialGroups_fam P X ac t q.1 z).J, (X.piece ac.1 ac.2).G q.2 j' *
        fsQ X.beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R *
          scatAlpha (X.S q.1) j' := by
  set Y := X.piece ac.1 ac.2 with hY
  have hAY : Y.Admissible := FSData.piece_admissible hA ac.1 ac.2
  have hAmbY : Y.Ambient := FSData.piece_ambient hA hAmb hac
  have hS := sgr_S_meas hAY
  have hb := sgr_b_meas hAY
  have hG := sgr_spread hAY hAmbY
  set M := 15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) *
    ((Fintype.card (Site Y.N) : ℝ) * 4)
  have hβY : 0 < Y.beta := hβ
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (t : Fin (spatialGroups_n P X ac)),
      ∀ j' ∈ (spatialGroups_fam P X ac t q.1 z).J, 0 ≤ Y.G q.2 j' *
        fsQ X.beta (Y.b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R * scatAlpha (X.S q.1) j'
        ∧ Y.G q.2 j' * fsQ X.beta (Y.b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R *
          scatAlpha (X.S q.1) j' ≤ M := by
    intro q z t j' hj'
    have hin := sgr_mem_J.1 hj'
    have hR : (spatialGroups_fam P X ac t q.1 z).R =
        rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j' := hin.2.2.1.symm
    rw [hR]
    exact sgr_mul_bd (sgr_GQ_bd hAY hAmbY hβ hβ8 q.1 q.2 _ j' hin.1.1.1)
      ⟨sgr_alpha_nonneg _ j', sgr_alpha_le (hA.unitary q.1) j'⟩
  have hsum : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (t : Fin (spatialGroups_n P X ac)),
      0 ≤ ∑ j' ∈ (spatialGroups_fam P X ac t q.1 z).J, Y.G q.2 j' *
        fsQ X.beta (Y.b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R * scatAlpha (X.S q.1) j'
      ∧ ∑ j' ∈ (spatialGroups_fam P X ac t q.1 z).J, Y.G q.2 j' *
        fsQ X.beta (Y.b₀ q.1.2 + z) (spatialGroups_fam P X ac t q.1 z).R * scatAlpha (X.S q.1) j'
        ≤ Fintype.card (Site Y.N) * M := fun q z t => sgr_sum_bd _ hM0 (hterm q z t)
  refine ⟨sgr_good_of (M := Fintype.card (Fin (spatialGroups_n P X ac)) *
    (Fintype.card (Site Y.N) * M)) ?_ fun q z =>
      sgr_sum_bd _ (mul_nonneg (Nat.cast_nonneg _) hM0) fun t _ =>
      hsum q z t, fun q z => Finset.sum_nonneg fun t _ => (hsum q z t).1⟩
  refine Finset.measurable_sum _ fun t _ => ?_
  refine sgr_sumF_meas (fun j' => sgr_J_meas hS hb hβ hβ8 _ j') fun j' => ?_
  exact (((hG.meas j').comp measurable_fst.snd).mul ((sgr_Q_meas X.beta).comp
    (hb.prodMk measurable_const))).mul (sgr_alpha_meas hS j')

/-- On a piece, the central integrand of the grouped columns is at most the summed group
integrand. -/
private theorem sgr_piece_cen_le (P : SpatialGroups_Const) (hA : X.Admissible) (hAmb : X.Ambient)
    {ac : ℤ × ℕ} (hac : ac ∈ X.pieceIdx) (hβ : 0 < X.beta) (hβ8 : X.beta ≤ Real.log 2 / 8) :
    (X.piece ac.1 ac.2).brk (fun q z => spatialGroups_cen P (X.S q.1) (X.G q.2) X.beta
      (X.b₀ q.1.2 + (ac.2 + z)) X.h X.D) ≤
    (X.piece ac.1 ac.2).brk (fun q z => ∑ t, ∑ j' ∈ (spatialGroups_fam P X ac t q.1 z).J,
      (X.piece ac.1 ac.2).G q.2 j' * fsQ X.beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z)
        (spatialGroups_fam P X ac t q.1 z).R * scatAlpha (X.S q.1) j') := by
  have hAY := FSData.piece_admissible hA ac.1 ac.2
  have hAmbY := FSData.piece_ambient hA hAmb hac
  have hg := sgr_target_good P hA hAmb hac hβ hβ8
  have hcg := sgr_cen_good P hA hAmb hβ hβ8
  refine (le_of_eq (FSData.sgr_piece_congr hA ac.1 ac.2 (Ψ₁ := fun q z => spatialGroups_cen P
    (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + (ac.2 + z)) X.h X.D) (Ψ₂ := fun q z =>
    if q.1 ∈ X.sliceSet ac.1 then spatialGroups_cen P (X.S q.1) (X.G q.2) X.beta
      (X.b₀ q.1.2 + (ac.2 + z)) X.h X.D else 0)
    fun q hq z _ => (if_pos hq).symm)).trans ?_
  refine sgr_brk_mono hAY hAmbY.Z_pos.le hg.1 fun q z hz => ⟨?_, ?_⟩
  · split_ifs
    · exact hcg.2 q (ac.2 + z)
    · exact le_rfl
  · split_ifs with hq
    · have e : X.b₀ q.1.2 + (ac.2 + z) = (X.piece ac.1 ac.2).b₀ q.1.2 + z := by
        rw [FSData.piece_b₀_of_mem hAmb ac.2 hq]; ring
      rw [e]
      have hb := sgr_piece_b hac q.1 hz
      exact sgr_cen_le hβ.le (fun i => (sgr_spread hA hAmb).nonneg q.2 i) (by linarith)
        (by linarith)
    · exact hg.2 q z

end PieceFamily2

section PieceFamily3

open scoped Classical

variable {X : FSData}

/-- The family of a piece satisfies (44.11) [eq:FS10] and the clauses of §44.1.5
[step:FS5]. -/
private theorem sgr_piece_groups (P : SpatialGroups_Const) (hA : X.Admissible) (hAmb : X.Ambient)
    {ac : ℤ × ℕ} (hac : ac ∈ X.pieceIdx) (hs : 0 < P.s₀) (hs1 : P.s₀ ≤ 1) (hA1 : 1 ≤ P.A)
    (hc : 0 < P.c) (hC : 0 < P.C₁) (hK : 0 ≤ P.K) (hh : 17 + |Real.logb 2 (P.A + 2)| ≤ X.h)
    {Cg : ℝ} (hCg : 1 / P.c₁ ≤ Cg ∧ P.C₁ ≤ Cg ∧ P.K ≤ Cg ∧
      (P.C₁ / P.c + 1) * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2 *
        ((Real.pi * (2 * P.A + 3) / P.eps + 1) ^ 2) ^ 3) ≤ Cg ∧
      1 * ((Real.pi * 1 / P.eps + 1) ^ 2 * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2) ^ 3) ≤ Cg ∧
      16 * ((P.C₁ / P.c + 1) * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2 *
        ((Real.pi * (2 * P.A + 3) / P.eps + 1) ^ 2) ^ 3)) / P.c ≤ Cg) :
    (X.piece ac.1 ac.2).GroupHyp Cg (spatialGroups_fam P X ac) ∧
      (X.piece ac.1 ac.2).GroupClauses P.a P.c₁ P.p₀ P.c P.C₁ Cg P.K
        (spatialGroups_fam P X ac) := by
  obtain ⟨hCg1, hCg2, hCg3, hCg4, hCg5, hCg6⟩ := hCg
  set Y := X.piece ac.1 ac.2 with hY
  have hAY : Y.Admissible := FSData.piece_admissible hA ac.1 ac.2
  have hAmbY : Y.Ambient := FSData.piece_ambient hA hAmb hac
  have hh17 : 17 ≤ X.h := by linarith [abs_nonneg (Real.logb 2 (P.A + 2))]
  obtain ⟨hβ, hβ8⟩ := sgr_beta (Y := X) (by linarith)
  have hD : 0 < X.D := by linarith [hAmb.D_ge]
  have hKD : 0 ≤ P.K * X.D := mul_nonneg hK hD.le
  set lo : ℝ := (ac.1 : ℝ) + ac.2 - 13 * X.h ^ 2
  set hi : ℝ := (ac.1 : ℝ) + ac.2 + 2 + 13 * X.h ^ 2
  set T := spatialGroups_slots X.N P lo hi
  have hslot : ∀ t : Fin (spatialGroups_n P X ac), spatialGroups_geom P
      (T.equivFin.symm t).val.1 (T.equivFin.symm t).val.2.1 (T.equivFin.symm t).val.2.2 ∧
      lo ≤ ((T.equivFin.symm t).val.1 : ℝ) ∧ (((T.equivFin.symm t).val.1 : ℕ) : ℝ) ≤ hi := by
    intro t
    obtain ⟨hm, hg⟩ := Finset.mem_filter.1 (T.equivFin.symm t).property
    have hk := Finset.mem_Icc.1 (Finset.mem_product.1 hm).1
    have hhi0 : 0 ≤ hi := by
      have w := (hAmb.window 0 0 le_rfl hAmb.Z_pos.le).1
      have hac' := hac
      rw [FSData.pieceIdx, Finset.mem_product, Finset.mem_Icc] at hac'
      have h1 : X.h ^ 3 < (ac.1 : ℝ) + 1 :=
        (Int.lt_floor_add_one _).trans_le (by exact_mod_cast Int.add_le_add_right hac'.1.1 1)
      have : (0 : ℝ) ≤ X.h ^ 3 := pow_nonneg (by linarith) 3
      have : (0 : ℝ) ≤ ac.2 := Nat.cast_nonneg _
      have := sq_nonneg X.h
      show (0 : ℝ) ≤ (ac.1 : ℝ) + ac.2 + 2 + 13 * X.h ^ 2
      linarith
    exact ⟨hg, Nat.ceil_le.1 hk.1, (Nat.cast_le.2 hk.2).trans (Nat.floor_le hhi0)⟩
  have hscale : ∀ t p z, z ∈ Set.Icc 0 Y.Z →
      |Real.logb 2 (spatialGroups_fam P X ac t p z).R - (Y.b₀ p.2 + z)| ≤ 16 * Y.h ^ 2 := by
    intro t p z hz
    change |Real.logb 2 ((2 : ℝ) ^ (T.equivFin.symm t).val.1) - (Y.b₀ p.2 + z)| ≤ 16 * X.h ^ 2
    rw [sgr_logb_two_pow, abs_le]
    obtain ⟨-, h1, h2⟩ := hslot t
    obtain ⟨h3, h4⟩ := sgr_piece_b hac p hz
    constructor <;> nlinarith
  have hcl := fun t (p : X.Ω × ℝ) z => sgr_slot_clauses (S := X.S p) (β := X.beta)
    (b := Y.b₀ p.2 + z) (h := X.h) (D := X.D) hs hs1 hA1 hKD (hslot t).1
    (spatialGroups_fam P X ac t p z) rfl
  have hS' : ∀ i k, Measurable fun w : (X.Ω × ℝ) × ℝ => X.S w.1 i k :=
    fun i k => (hA.meas i k).comp measurable_fst
  have hb' : Measurable fun w : (X.Ω × ℝ) × ℝ => Y.b₀ w.1.2 + w.2 :=
    (hAY.b₀_meas.comp measurable_fst.snd).add measurable_snd
  have hR0 : ∀ t p z, (0 : ℝ) < (spatialGroups_fam P X ac t p z).R := fun t p z => by
    change (0 : ℝ) < 2 ^ _; positivity
  have hRc : ∀ t p z, (spatialGroups_fam P X ac t p z).R / P.c₁ ≤
      Cg * (spatialGroups_fam P X ac t p z).R := fun t p z => by
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_right hCg1 (hR0 t p z).le
  refine ⟨⟨fun t p z hz => ⟨⟨_, rfl⟩, hscale t p z hz⟩, fun t p z hz i hi => ?_,
    fun t p z hz j hj => ?_, fun t p z hz => ?_, fun p z hz i => ?_, fun p z hz j => ?_,
    fun p z hz R x => ?_, fun t => measurable_const, fun t i => measurable_const,
    fun t k => MeasurableSet.const ((T.equivFin.symm t).val.2.1 = k), fun t s => ?_, ?_⟩,
    fun p z hz => ⟨fun u => ?_,
      fun t => hcl t p z⟩⟩
  · obtain ⟨-, -, hU, hdist, -⟩ := hcl t p z
    have hi' : i ∈ (spatialGroups_fam P X ac t p z).I ∪ (spatialGroups_fam P X ac t p z).L₁ ∪
        (spatialGroups_fam P X ac t p z).L₂ :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    refine ⟨one_pos, le_rfl, (hdist i (Finset.mem_union_left _ hi')).trans (hRc t p z), ?_⟩
    exact (hU i hi').2.1.trans (mul_le_mul_of_nonneg_right hCg2 (sgr_Q_nonneg hβ.le _ _))
  · obtain ⟨-, -, -, hdist, -⟩ := hcl t p z
    exact (hdist j (Finset.mem_union_right _ hj)).trans (hRc t p z)
  · have hap := (hcl t p z).2.2.2.2.2.2.2
    calc ∑ i ∈ (spatialGroups_fam P X ac t p z).I, (spatialGroups_fam P X ac t p z).ρ i *
          scatAlpha (Y.S p) i = ∑ i ∈ (spatialGroups_fam P X ac t p z).I, scatAlpha (X.S p) i :=
          Finset.sum_congr rfl fun i _ => one_mul _
      _ ≤ (∑ i ∈ (spatialGroups_fam P X ac t p z).I, scatAlpha (X.S p) i) +
          ∑ l ∈ (spatialGroups_fam P X ac t p z).L₁ ∪ (spatialGroups_fam P X ac t p z).L₂,
            scatAlpha (X.S p) l :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => sgr_alpha_nonneg _ l)
      _ ≤ P.K * X.D := hap
      _ ≤ Cg * Y.D := mul_le_mul_of_nonneg_right hCg3 hD.le
  · exact (sgr_row_count hs hs1 hc hC.le hA1 hβ hβ8 lo hi i).trans hCg4
  · exact (sgr_col_count (S := X.S p) (β := X.beta) (b := Y.b₀ p.2 + z) (h := X.h)
      (D := X.D) hs hs1 hA1 lo hi j).trans hCg5
  · exact (sgr_cell_count (S := X.S p) (β := X.beta) (b := Y.b₀ p.2 + z) (h := X.h)
      (D := X.D) hs hA1 lo hi R x).trans hCg5
  · exact ⟨sgr_fs_eq_meas (fun u => sgr_port_meas hS' hb' hβ hβ8 _ 0 u) s,
      sgr_fs_eq_meas (fun u => sgr_J_meas hS' hb' hβ hβ8 _ u) s,
      sgr_fs_eq_meas (fun u => sgr_port_meas hS' hb' hβ hβ8 _ 1 u) s,
      sgr_fs_eq_meas (fun u => sgr_port_meas hS' hb' hβ hβ8 _ 2 u) s⟩
  · exact sgr_piece_mass P hA hAmb hac hs hs1 hA1 hc hC hh hCg6
  · exact (sgr_label_count (S := X.S p) (β := X.beta) (b := Y.b₀ p.2 + z) (h := X.h)
      (D := X.D) hs hs1 hc hC.le hA1 hβ hβ8 lo hi u).trans hCg4

end PieceFamily3

section FS6

open scoped Classical

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- §44.1.5 [step:FS5] on the pieces `X[a, c]`: eventually there are families on the
pieces with (44.11) [eq:FS10] and `ρ = 1` on `I`, the clauses `GroupClauses` with (44.18)
[eq:FS17] at `K_ap(a, A, δ, ξ)`, and summed central `ν₀`-mass at least `c_m 𝓕`. -/
theorem spatial_groups (hc₀ : 0 < c₀) (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0)) :
    ∃ a A δ ξ c₁ pr c C₁ Cg cm : ℝ, 0 < a ∧ a < 1 ∧ 1 ≤ A ∧ 0 < δ ∧ 0 < ξ ∧ 0 < c₁ ∧ c₁ < 1 ∧
      0 < pr ∧ 0 < c ∧ 0 < C₁ ∧ 0 < Cg ∧ 0 < cm ∧
      ∀ᶠ j in atTop, ∃ (n : ℤ × ℕ → ℕ)
        (Γ : (ac : ℤ × ℕ) → Fin (n ac) → (X j).Ω × ℝ → ℝ → FSGroup (X j).N),
        (∀ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).GroupHyp Cg (Γ ac) ∧
          ((X j).piece ac.1 ac.2).GroupClauses a c₁ pr c C₁ Cg (Kap a A δ ξ) (Γ ac)) ∧
        cm * (X j).FF ≤ ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).brk (fun q z =>
          ∑ t, ∑ j' ∈ (Γ ac t q.1 z).J, ((X j).piece ac.1 ac.2).G q.2 j' *
            fsQ (X j).beta (((X j).piece ac.1 ac.2).b₀ q.1.2 + z) (Γ ac t q.1 z).R *
              scatAlpha ((X j).S q.1) j') := by
  obtain ⟨a, s₀, A, p₀, c, C₁, cm', ha, ha1, hs, hs1, hA1, hp₀, hc, hC₁, hcm', hev⟩ :=
    spatial_portions hc₀ hX hZ
  set P : SpatialGroups_Const :=
    ⟨a, s₀, A, p₀, c, C₁, Kap a (2 / min (s₀ / 2) (1 / (A + 2))) c (cm' / 2)⟩ with hP
  have hc₁ : 0 < P.c₁ := sgr_c₁_pos (P := P) hs hA1
  have hc₁h : P.c₁ ≤ 1 / 2 := (min_le_left _ _).trans (by change s₀ / 2 ≤ 1 / 2; linarith)
  set Cov := (P.C₁ / P.c + 1) * ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2 *
    ((Real.pi * (2 * P.A + 3) / P.eps + 1) ^ 2) ^ 3) with hCov
  set Ccell := 1 * ((Real.pi * 1 / P.eps + 1) ^ 2 *
    ((Real.pi * (P.A + 2) / P.eps + 1) ^ 2) ^ 3) with hCcell
  set Cg := max 1 (max (1 / P.c₁) (max P.C₁ (max P.K (max Cov (max Ccell (16 * Cov / P.c))))))
    with hCg
  have hA2 : 1 ≤ 2 / P.c₁ := by rw [le_div_iff₀ hc₁]; linarith
  have hξ : 0 < cm' / 2 := by positivity
  refine ⟨a, 2 / P.c₁, c, cm' / 2, P.c₁, p₀, c, C₁, Cg, cm' / 2, ha, ha1, hA2, hc, hξ, hc₁,
    by linarith, hp₀, hc, hC₁, lt_of_lt_of_le one_pos (le_max_left _ _), hξ, ?_⟩
  have hCgs : 1 / P.c₁ ≤ Cg ∧ P.C₁ ≤ Cg ∧ P.K ≤ Cg ∧ Cov ≤ Cg ∧ Ccell ≤ Cg ∧
      16 * Cov / P.c ≤ Cg := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hCg, le_max_iff, le_refl, true_or, or_true]
  set H := 17 + |Real.logb 2 (P.A + 2)| + |Real.logb 2 (128 / P.s₀)|
  filter_upwards [hev, hX.ambient, hX.mass,
    (Real.tendsto_log_atTop.comp hX.scale).eventually_ge_atTop H,
    hX.crowd a (2 / P.c₁) c (cm' / 2) ha ha1 hA2 hc hξ] with j hspa hAmb hmass hh hcrowd
  have hA := hX.adm j
  have hhj : H ≤ (X j).h := hh
  have hL0 : 0 ≤ Real.logb 2 (128 / P.s₀) :=
    Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hs]; change 1 * s₀ ≤ 128; linarith)
  have hab1 := abs_nonneg (Real.logb 2 (P.A + 2))
  have hab2 := abs_nonneg (Real.logb 2 (128 / P.s₀))
  have hh17 : 17 + |Real.logb 2 (P.A + 2)| ≤ (X j).h := by linarith
  obtain ⟨hβ, hβ8⟩ := sgr_beta (Y := X j) (by linarith)
  have hFF : 0 < (X j).FF :=
    (Real.rpow_pos_of_pos (by linarith [hAmb.D_ge, hAmb.D_le]) _).trans_le hmass.1
  have hZ0 : 0 ≤ (X j).Z := hAmb.Z_pos.le
  have hcg := sgr_cen_good P hA hAmb hβ hβ8
  have hcr := sgr_crowd_good hA hAmb hβ hβ8 a (2 / P.c₁) c (Kap a (2 / P.c₁) c (cm' / 2))
  -- `h³ − 13h² ≥ log₂(128/s₀)`
  have hh3 : Real.logb 2 (128 / P.s₀) + 13 * (X j).h ^ 2 ≤ (X j).h ^ 3 := by
    have h1 : 1 ≤ (X j).h ^ 2 := by nlinarith
    have h2 : 4 + |Real.logb 2 (128 / P.s₀)| ≤ (X j).h - 13 := by linarith
    have h3 := le_abs_self (Real.logb 2 (128 / P.s₀))
    have h4 : (X j).h - 13 ≤ (X j).h ^ 2 * ((X j).h - 13) := by nlinarith
    nlinarith
  have h1 : cm' * (X j).FF ≤ 1 * (X j).brk (fun q z => spatialGroups_cen P ((X j).S q.1)
      ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) (X j).h (X j).D) + 1 * (X j).brk
      (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) (X j).h a
        (2 / P.c₁) c (Kap a (2 / P.c₁) c (cm' / 2)) (X j).D) := by
    refine hspa.trans ?_
    unfold FSData.nu
    refine sgr_brk_le2 hA hZ0 1 1 hcg.1 hcr.1 fun q z hz => by
      refine ⟨Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun i _ => ?_, ?_⟩
      · split_ifs with hq
        · exact mul_nonneg (mul_nonneg ((sgr_spread hA hAmb).nonneg _ _)
            (sgr_Q_nonneg hβ.le _ _)) (sgr_W_nonneg _ _ _)
        · exact le_rfl
      · rw [one_mul, one_mul]
        unfold spatialGroups_cen fsCrowd
        rw [← Finset.sum_add_distrib]
        have hw := (hAmb.window q.1.2 z hz.1 hz.2).1
        exact Finset.sum_le_sum fun j' _ => sgr_nu_split (P := P) (hA.symm q.1) hs hs1 hβ hβ8
          (fun i => (sgr_spread hA hAmb).nonneg q.2 i) (by linarith) hL0 j' (fun h => h)
          Iff.rfl Iff.rfl
  have hcen : cm' / 2 * (X j).FF ≤ (X j).brk (fun q z => spatialGroups_cen P ((X j).S q.1)
      ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) (X j).h (X j).D) := by
    linarith
  have hK : 0 ≤ P.K := by
    by_contra hneg
    push Not at hneg
    have hzero : (fun (q : ((X j).Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) => spatialGroups_cen P
        ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) (X j).h (X j).D) =
        fun _ _ => 0 := by
      funext q z
      unfold spatialGroups_cen
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      rintro ⟨-, k, ℓ, x, hin⟩
      have h1 := hin.2.1
      have h2 : 0 ≤ localAp (scatW ((X j).S q.1)) (rowRadius ((X j).S q.1) (X j).beta
          ((X j).b₀ q.1.2 + z) i) (2 / P.c₁) P.c i :=
        Finset.sum_nonneg fun l _ => sgr_alpha_nonneg _ l
      have h3 : P.K * (X j).D < 0 := mul_neg_of_neg_of_pos hneg (by linarith [hAmb.D_ge])
      linarith
    rw [hzero] at hcen
    have h0 : (X j).brk (fun _ _ => (0 : ℝ)) = 0 := by
      simp [FSData.brk, FSData.avg]
    rw [h0] at hcen
    exact absurd hcen (not_le.2 (mul_pos hξ hFF))
  rw [FSData.brk_pieces hA hAmb _ hcg.1] at hcen
  refine ⟨fun ac => spatialGroups_n P (X j) ac, fun ac => spatialGroups_fam P (X j) ac,
    fun ac hac => sgr_piece_groups P hA hAmb hac hs hs1 hA1 hc hC₁ hK hh17 hCgs,
    hcen.trans (Finset.sum_le_sum fun ac hac => sgr_piece_cen_le P hA hAmb hac hβ hβ8)⟩

end FS6

end Anderson2D.Variation
