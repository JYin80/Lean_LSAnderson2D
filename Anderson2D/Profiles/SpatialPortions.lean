module

public import Anderson2D.Profiles.SpatialReverse

/-!
# The three portions of Section 44.1.5

Eventually, a fixed share of the central mass sits on window rows near the current dyadic scale
that carry three separated sites, each with a fixed mass of well-coupled sites around it.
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

private theorem spo_box_sub (N : ℕ) : torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem spo_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (spo_box_sub N)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

private theorem spo_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

variable {X : FSData}

private theorem spo_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) : spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

private theorem spo_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem spo_good_of {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) {M : ℝ}
    (hb : ∀ q z, 0 ≤ Φ q z ∧ Φ q z ≤ M) : spatialProduct_good X Φ :=
  ⟨hm, M, fun q z _ => abs_le.2 ⟨by linarith [(hb q z).1, (hb q z).2], (hb q z).2⟩⟩

/-- Interval integrability in the offset and integrability of the offset integral. -/
private theorem spo_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧ Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (spo_box_fin _).ne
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
      spo_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

private theorem spo_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hii, hHi⟩ := spo_good_int hA hZ hΨ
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

private theorem spo_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem spo_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := spo_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := spo_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  rw [← mul_add, ← integral_add I1.integrableOn I2.integrableOn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_add (i1 q) (i2 q))

/-- A pointwise bound by `c₁Ψ₁ + c₂Ψ₂` on `[0, Z]` gives the same bound for the brackets. -/
private theorem spo_brk_le2 (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ₁ Ψ₂ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (c₁ c₂ : ℝ) (g1 : spatialProduct_good X Ψ₁)
    (g2 : spatialProduct_good X Ψ₂)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ c₁ * Ψ₁ q z + c₂ * Ψ₂ q z) :
    X.brk Φ ≤ c₁ * X.brk Ψ₁ + c₂ * X.brk Ψ₂ := by
  have g1' := spo_good_smul c₁ g1
  have g2' := spo_good_smul c₂ g2
  refine (spo_brk_mono hA hZ (spo_good_add g1' g2') h).trans (le_of_eq ?_)
  rw [spo_brk_add hA hZ g1' g2', spo_brk_smul, spo_brk_smul]

end Bracket

/-! ### Matrix entries and the profile of (44.1) [eq:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem spo_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem spo_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem spo_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem spo_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => spo_W_nonneg S i k

private theorem spo_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (spo_W_nonneg S i k) (spo_alpha_nonneg S i)

private theorem spo_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

private theorem spo_P_le_one (S : Matrix ι ι ℂ) (i k : ι) : scatP S i k ≤ 1 := by
  unfold scatP
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun l _ => spo_W_nonneg S i l)
    (Finset.mem_univ k)) (spo_alpha_nonneg S i)

private theorem spo_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ (Fintype.card ι : ℝ) * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => spo_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

/-- `W_{ik} = α_i P_{ik}`. -/
private theorem spo_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => spo_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

private theorem spo_wQ_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k := by
  unfold wQ wAlpha
  exact div_nonneg (spo_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
    spo_W_nonneg S i l) (Finset.sum_nonneg fun l _ => spo_W_nonneg S k l))

/-- `P_{il} ≥ (θ/2) P_{jl}` when `h_{jl} < 1/2` and `h_{il} ≥ θ h_{jl}`, for symmetric `S`. -/
private theorem spo_P_transfer {S : Matrix ι ι ℂ} (hT : Sᵀ = S) {θ : ℝ} (hθ : 0 ≤ θ) (i j l : ι)
    (hjl : wH (scatW S) j l < 1 / 2) (hil : θ * wH (scatW S) j l ≤ wH (scatW S) i l) :
    θ / 2 * scatP S j l ≤ scatP S i l := by
  have hPi := spo_P_nonneg S i l
  by_cases hl : scatAlpha S l = 0
  · have hW : scatW S j l = 0 := by
      rw [spo_W_symm hT j l]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => spo_W_nonneg S l k).1 hl j
        (Finset.mem_univ _)
    have : scatP S j l = 0 := by unfold scatP; rw [hW, zero_div]
    rw [this, mul_zero]
    exact hPi
  have hl0 : 0 < scatAlpha S l := lt_of_le_of_ne (spo_alpha_nonneg S l) (Ne.symm hl)
  have hqj := spo_wQ_nonneg S j l
  have hqi := spo_wQ_nonneg S i l
  have hPj : scatP S j l = wQ (scatW S) j l * scatAlpha S l := by
    unfold wQ scatP wAlpha scatAlpha
    have hl' : ∑ k, scatW S l k ≠ 0 := hl
    by_cases hj : ∑ k, scatW S j k = 0
    · rw [hj]; simp
    · field_simp
  have hPi' : scatP S i l = wQ (scatW S) i l * scatAlpha S l := by
    unfold wQ scatP wAlpha scatAlpha
    have hl' : ∑ k, scatW S l k ≠ 0 := hl
    by_cases hi : ∑ k, scatW S i k = 0
    · rw [hi]; simp
    · field_simp
  have hhq : wH (scatW S) i l ≤ wQ (scatW S) i l := by
    unfold wH
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hqj1 : wQ (scatW S) j l < 1 := by
    by_contra hc
    push Not at hc
    have : 1 / 2 ≤ wH (scatW S) j l := by
      unfold wH
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  have hjq : wQ (scatW S) j l / 2 ≤ wH (scatW S) j l := by
    unfold wH
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have key : θ / 2 * wQ (scatW S) j l ≤ wQ (scatW S) i l := by
    nlinarith [mul_le_mul_of_nonneg_left hjq hθ]
  rw [hPj, hPi', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right key hl0.le

end Entries

section Profile

private theorem spo_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem spo_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem spo_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (spo_psi_nonneg hβ b r)

private theorem spo_Q_pos {β : ℝ} (hβ : 0 < β) (b : ℝ) {r : ℝ} (hr : 0 < r) : 0 < fsQ β b r := by
  unfold fsQ fsPsi
  simp only [hr, ↓reduceIte]
  positivity

private theorem spo_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem spo_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (spo_psi_meas β)

private theorem spo_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem spo_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

/-- `r_{ab} ≤ N`. -/
private theorem spo_r_le {N : ℕ} [NeZero N] (a b : Site N) : ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

/-- `Q(r) ≤ N² β/2` for `r ≤ N`. -/
private theorem spo_Q_le {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) {N : ℕ} [NeZero N] (i k : Site N) :
    fsQ β b ‖siteVec N i - siteVec N k‖ ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsQ
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (spo_r_le i k) 2) (spo_psi_le hβ _ _)
    (spo_psi_nonneg hβ _ _) (by positivity)

/-- `E_j ≤ N² β/2`. -/
private theorem spo_E_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    (hβ : 0 ≤ β) (b : ℝ) (j : Site N) : fsE S β b j ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsE
  calc ∑ k, scatP S j k * fsQ β b ‖siteVec N j - siteVec N k‖
      ≤ ∑ k, scatP S j k * ((N : ℝ) ^ 2 * (β / 2)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (spo_Q_le hβ b j k)
          (spo_P_nonneg S j k)
    _ ≤ 1 * ((N : ℝ) ^ 2 * (β / 2)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (spo_sumP_le S j) (by positivity)
    _ = _ := one_mul _

end Profile

/-! ### Measurability of the row data -/

section Meas

open scoped Classical

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}
  {b : α → ℝ} {β : ℝ}

omit [NeZero N] in
private theorem spo_W_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem spo_alpha_meas (hS : ∀ i k, Measurable fun p => S p i k) (i : Site N) :
    Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => spo_W_meas hS i k

private theorem spo_P_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatP (S p) i k :=
  (spo_W_meas hS i k).div (spo_alpha_meas hS i)

private theorem spo_E_meas (hS : ∀ i k, Measurable fun p => S p i k) (hb : Measurable b)
    (β : ℝ) (j : Site N) : Measurable fun p => fsE (S p) β (b p) j := by
  unfold fsE
  exact Finset.measurable_sum _ fun k _ => (spo_P_meas hS j k).mul
    ((spo_Q_meas β).comp (hb.prodMk measurable_const))

private theorem spo_L_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (j : Site N) : Measurable fun w => fsL (S w) β (b w) j := by
  unfold fsL
  exact Finset.measurable_sum _ fun k _ => (spo_P_meas hS j k).mul
    (((spo_Q_meas β).comp (hb.prodMk measurable_const)).sqrt)

private theorem spo_wH_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wH (scatW (S w)) i k := by
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := spo_W_meas hS
  unfold wH wQ wAlpha
  fun_prop

private theorem spo_gamma {β : ℝ} (hβ8 : β ≤ Real.log 2 / 8) : 1 ≤ 2 - β / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]
    linarith
  linarith

omit [NeZero N] in
/-- `Q(2^j) ≤ Q(2^k)` for `j ≤ k`. -/
private theorem spo_Q_mono {β b : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) {j k : ℤ}
    (hjk : j ≤ k) : fsQ β b ((2 : ℝ) ^ j) ≤ fsQ β b ((2 : ℝ) ^ k) := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have hv : (1 : ℝ) ≤ 2 ^ (k - j) := one_le_zpow₀ one_le_two (by omega)
  have h := (fsQ_ratio (b := b) hβ hr hv).1
  rw [← zpow_add₀ two_ne_zero, sub_add_cancel] at h
  have h1 : 1 ≤ ((2 : ℝ) ^ (k - j)) ^ (2 - β / Real.log 2) :=
    Real.one_le_rpow hv (by linarith [spo_gamma hβ8])
  nlinarith [spo_Q_nonneg hβ.le b ((2 : ℝ) ^ j)]

omit [NeZero N] in
/-- The dyadic levels below `E > 0` form a nonempty set bounded above. -/
private theorem spo_set_facts {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) :
    ({k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E}).Nonempty ∧
      BddAbove {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := by
  have hQ1 : 0 < fsQ β b 1 := spo_Q_pos hβ b one_pos
  have hγ := spo_gamma hβ8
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
      le_trans (mul_le_mul_of_nonneg_right hvv (spo_Q_nonneg hβ.le _ _)) h
    rw [div_lt_iff₀ hE] at hn2
    nlinarith [spo_Q_nonneg hβ.le b ((2 : ℝ) ^ (-(n : ℤ)))]
  · simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    have h := (fsQ_ratio (b := b) hβ one_pos hv).1
    rw [mul_one] at h
    have h3 : fsQ β b ((2 : ℝ) ^ (n : ℤ)) ≤ fsQ β b ((2 : ℝ) ^ k) := spo_Q_mono hβ hβ8 hlt.le
    rw [zpow_natCast] at h3
    rw [div_lt_iff₀ hQ1] at hn1
    nlinarith [mul_le_mul_of_nonneg_right hvv hQ1.le]

omit [NeZero N] in
/-- For `E > 0`, `sup{k : Q(2^k) ≤ E} = k` exactly when `Q(2^k) ≤ E < Q(2^{k+1})`. -/
private theorem spo_radius_char {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) (k : ℤ) :
    sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} = k ↔
      (fsQ β b ((2 : ℝ) ^ k) ≤ E ∧ E < fsQ β b ((2 : ℝ) ^ (k + 1))) := by
  obtain ⟨hne, hbdd⟩ := spo_set_facts (b := b) hβ hβ8 hE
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
    have := spo_Q_mono (b := b) hβ hβ8 hlt
    linarith

/-- The row radius is measurable. -/
private theorem spo_R_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (j : Site N) :
    Measurable fun w => rowRadius (S w) β (b w) j := by
  set e : α → ℝ := fun w => fsE (S w) β (b w) j with he
  have hem : Measurable e := spo_E_meas hS hb β j
  set K : α → ℤ := fun w => sSup {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} with hK
  have hQk : ∀ k : ℤ, Measurable fun w => fsQ β (b w) ((2 : ℝ) ^ k) := fun k =>
    (spo_Q_meas β).comp (hb.prodMk measurable_const)
  have hKm : Measurable K := by
    refine measurable_to_countable' fun k => ?_
    have : K ⁻¹' {k} = ({w | 0 < e w} ∩ ({w | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} ∩
        {w | e w < fsQ β (b w) ((2 : ℝ) ^ (k + 1))})) ∪ ({w | e w ≤ 0} ∩ {_w | (0 : ℤ) = k}) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hK, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      by_cases hw : 0 < e w
      · simp only [hw, true_and, not_le.2 hw, false_and, or_false]
        exact spo_radius_char hβ hβ8 hw k
      · have hemp : {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} = ∅ := by
          ext k'
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (not_lt.1 hw) (spo_Q_pos hβ _ (by positivity))
        simp only [hw, false_and, not_lt.1 hw, true_and, false_or, hemp, Int.csSup_empty]
    rw [this]
    refine MeasurableSet.union ((measurableSet_lt measurable_const hem).inter
      ((measurableSet_le (hQk k) hem).inter (measurableSet_lt hem (hQk (k + 1)))))
      ((measurableSet_le hem measurable_const).inter ?_)
    by_cases h0 : (0 : ℤ) = k
    · simp [h0]
    · simp [h0]
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp hKm

private theorem spo_logb_meas {f : α → ℝ} (hf : Measurable f) :
    Measurable fun w => Real.logb 2 (f w) := by
  unfold Real.logb
  exact (Real.measurable_log.comp hf).div_const _

private theorem spo_win_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (a h : ℝ) (j : Site N) :
    MeasurableSet {w | IsWindowRow (S w) β (b w) a h j} := by
  have hE := spo_E_meas hS hb β j
  have hR := spo_R_meas hS hb hβ hβ8 j
  have h1 : Measurable fun w => a * Real.sqrt (fsE (S w) β (b w) j) := measurable_const.mul hE.sqrt
  have h2 : Measurable fun w => |Real.logb 2 (rowRadius (S w) β (b w) j) - b w| :=
    continuous_abs.measurable.comp ((spo_logb_meas hR).sub hb)
  exact ((measurableSet_lt measurable_const hE).inter (measurableSet_le h1
    (spo_L_meas hS hb j))).inter (measurableSet_le h2 measurable_const)

end Meas

/-! ### One step: the integrands of `ν` and `μ` -/

section OneStep

open scoped Classical

variable {Y : FSData}

private theorem spo_S_meas (hA : Y.Admissible) (i k : Site Y.N) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.S w.1.1 i k :=
  (hA.meas i k).comp measurable_fst.fst

private theorem spo_b_meas (hA : Y.Admissible) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.b₀ w.1.1.2 + w.2 :=
  (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd

private theorem spo_spread (hA : Y.Admissible) (hAmb : Y.Ambient) :
    IsSpreadKernel Y.N 15 (2 ^ Y.m) Y.G := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  exact isSpreadKernel_gKer hAmb.scale hg

private theorem spo_rowRadius_pos (S : Matrix (Site Y.N) (Site Y.N) ℂ) (β b : ℝ) (j : Site Y.N) :
    0 < rowRadius S β b j := by
  unfold rowRadius; positivity

/-- `0 ≤ G_j Q(R_j) ≤ 15 R_m⁻² N² β/2` on rows with `E_j > 0`. -/
private theorem spo_GQ_bd (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (p : Y.Ω × ℝ) (y : ℝ × ℝ) (b : ℝ) (j : Site Y.N)
    (hE : 0 < fsE (Y.S p) Y.beta b j) :
    0 ≤ Y.G y j * fsQ Y.beta b (rowRadius (Y.S p) Y.beta b j) ∧
      Y.G y j * fsQ Y.beta b (rowRadius (Y.S p) Y.beta b j) ≤
        15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) := by
  have hG := spo_spread hA hAmb
  have hQ := (rowRadius_spec (Y.S p) hβ hβ8 hE).2.1
  exact spo_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩ ⟨spo_Q_nonneg hβ.le _ _,
    hQ.trans (spo_E_le _ hβ.le _ j)⟩

/-- The integrand of `ν(sel)` is good and nonnegative for a measurable selection. -/
private theorem spo_nu_good (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (sel : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (hs : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | sel w.1.1 w.2 j i}) :
    spatialProduct_good Y (fun q z => ∑ j, ∑ i,
      if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatW (Y.S q.1) j i
      else 0) ∧
    ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ), 0 ≤ ∑ j, ∑ i,
      if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatW (Y.S q.1) j i
      else 0 := by
  have hS := spo_S_meas hA
  have hb := spo_b_meas hA
  have hG := spo_spread hA hAmb
  set M := 15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) * 4
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j i : Site Y.N),
      0 ≤ (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) ∧
      (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) ≤ M := fun q z j i => by
    split_ifs with h
    · exact spo_mul_bd (spo_GQ_bd hA hAmb hβ hβ8 q.1 q.2 _ j h.1)
        ⟨spo_W_nonneg _ j i, spo_W_le (hA.unitary q.1) j i⟩
    · exact ⟨le_rfl, hM0⟩
  refine ⟨spo_good_of (M := Fintype.card (Site Y.N) * (Fintype.card (Site Y.N) * M)) ?_
    fun q z => spo_sum_bd _ (by positivity) fun j _ => spo_sum_bd _ hM0 fun i _ => hterm q z j i,
    fun q z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hterm q z j i).1⟩
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ((measurableSet_lt measurable_const
    (spo_E_meas hS hb Y.beta j)).inter (hs j i)) ?_ measurable_const
  exact (((hG.meas j).comp measurable_fst.snd).mul
    ((spo_Q_meas Y.beta).comp (hb.prodMk (spo_R_meas hS hb hβ hβ8 j)))).mul (spo_W_meas hS j i)

/-- The integrand of `μ(sel)` is good and nonnegative for a measurable selection. -/
private theorem spo_mu_good (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (sel : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Site Y.N → Prop)
    (hs : ∀ j i l, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | sel w.1.1 w.2 j i l}) :
    spatialProduct_good Y (fun q z => ∑ j, ∑ i, ∑ l,
      if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l
      else 0) ∧
    ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ), 0 ≤ ∑ j, ∑ i, ∑ l,
      if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l
      else 0 := by
  have hS := spo_S_meas hA
  have hb := spo_b_meas hA
  have hG := spo_spread hA hAmb
  set M := 15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) *
    ((Fintype.card (Site Y.N) : ℝ) * 4) * 1 * 1
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j i l : Site Y.N),
      0 ≤ (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l else 0) ∧
      (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l else 0) ≤ M :=
      fun q z j i l => by
    split_ifs with h
    · exact spo_mul_bd (spo_mul_bd (spo_mul_bd (spo_GQ_bd hA hAmb hβ hβ8 q.1 q.2 _ j h.1)
        ⟨spo_alpha_nonneg _ j, spo_alpha_le (hA.unitary q.1) j⟩)
        ⟨spo_P_nonneg _ j i, spo_P_le_one _ j i⟩) ⟨spo_P_nonneg _ j l, spo_P_le_one _ j l⟩
    · exact ⟨le_rfl, hM0⟩
  refine ⟨spo_good_of (M := Fintype.card (Site Y.N) * (Fintype.card (Site Y.N) *
    (Fintype.card (Site Y.N) * M))) ?_ fun q z => spo_sum_bd _ (by positivity) fun j _ =>
      spo_sum_bd _ (by positivity) fun i _ => spo_sum_bd _ hM0 fun l _ => hterm q z j i l,
    fun q z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun l _ => (hterm q z j i l).1⟩
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.ite ((measurableSet_lt measurable_const
    (spo_E_meas hS hb Y.beta j)).inter (hs j i l)) ?_ measurable_const
  exact (((((hG.meas j).comp measurable_fst.snd).mul
    ((spo_Q_meas Y.beta).comp (hb.prodMk (spo_R_meas hS hb hβ hβ8 j)))).mul
    (spo_alpha_meas hS j)).mul (spo_P_meas hS j i)).mul (spo_P_meas hS j l)


private theorem spo_mR (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (c : ℝ) (j : Site Y.N) : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      c * rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j :=
  measurable_const.mul (spo_R_meas (spo_S_meas hA) (spo_b_meas hA) hβ hβ8 j)

private theorem spo_mH (hA : Y.Admissible) (i k : Site Y.N) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => wH (scatW (Y.S w.1.1)) i k :=
  spo_wH_meas (spo_S_meas hA) i k

private theorem spo_mW (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (a : ℝ) (j : Site Y.N) : MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      IsWindowRow (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) a Y.h j} :=
  spo_win_meas (spo_S_meas hA) (spo_b_meas hA) hβ hβ8 a Y.h j

/-- §44.1.2: on a window row, `G_j ≤ 16 G_l` for `r_{jl} ≤ AR_j`, when
`log₂ A + 16h² ≤ h³`. -/
private theorem spo_harnack (hA : Y.Admissible) (hAmb : Y.Ambient) {A : ℝ} (hA1 : 1 ≤ A)
    (hhA : Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3) (p : Y.Ω × ℝ) (y : ℝ × ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc 0 Y.Z) {j l : Site Y.N}
    (hw : |Real.logb 2 (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) - (Y.b₀ p.2 + z)| ≤
      16 * Y.h ^ 2)
    (hr : ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) :
    Y.G y j ≤ 16 * Y.G y l := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hH := gKer_harnack (m := Y.m) hg y j l
  have hGl := (spo_spread hA hAmb).nonneg y l
  set R := rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j
  have hR := spo_rowRadius_pos (Y.S p) Y.beta (Y.b₀ p.2 + z) j
  have hwin := (hAmb.window p.2 z hz.1 hz.2).2
  have hlog : Real.logb 2 R ≤ Y.b₀ p.2 + z + 16 * Y.h ^ 2 := by
    have := (abs_le.1 hw).2; linarith
  have h2m : (0 : ℝ) < 2 ^ Y.m := by positivity
  have hAR : A * R ≤ 2 ^ Y.m := by
    have e1 : A = (2 : ℝ) ^ Real.logb 2 A := (Real.rpow_logb two_pos (by norm_num)
      (by linarith)).symm
    have e2 : R = (2 : ℝ) ^ Real.logb 2 R := (Real.rpow_logb two_pos (by norm_num) hR).symm
    rw [e1, e2, ← Real.rpow_add two_pos, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hq : ‖siteVec Y.N j - siteVec Y.N l‖ / 2 ^ Y.m ≤ 1 := by
    rw [div_le_one h2m]; exact hr.trans hAR
  have h16 : (1 + ‖siteVec Y.N j - siteVec Y.N l‖ / 2 ^ Y.m) ^ 4 ≤ 16 := by
    have h0 : 0 ≤ ‖siteVec Y.N j - siteVec Y.N l‖ / 2 ^ Y.m := by positivity
    calc (1 + ‖siteVec Y.N j - siteVec Y.N l‖ / 2 ^ Y.m) ^ 4 ≤ (1 + 1) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = 16 := by norm_num
  exact hH.trans (mul_le_mul_of_nonneg_right h16 hGl)

end OneStep

/-! ### Sums over the third index of `μ` -/

section Sums

open scoped Classical

variable {N : ℕ} [NeZero N]

/-- The sum over the middle index, for a selection `E_j > 0 ∧ c(j, l)`. -/
private theorem spo_sum_l (S : Matrix (Site N) (Site N) ℂ) (K : Site N → ℝ)
    (hK : ∀ j, 0 ≤ K j) (e : Site N → ℝ) (c : Site N → Site N → Prop) :
    ∑ j, ∑ i, ∑ l, (if 0 < e j ∧ c j l then
      K j * scatAlpha S j * scatP S j i * scatP S j l else 0) ≤
      ∑ j, ∑ l, if 0 < e j ∧ c j l then K j * scatW S j l else 0 := by
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · rw [spo_W_eq S j l]
    calc ∑ i, K j * scatAlpha S j * scatP S j i * scatP S j l
        = K j * scatAlpha S j * (∑ i, scatP S j i) * scatP S j l := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ K j * scatAlpha S j * 1 * scatP S j l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (spo_sumP_le S j)
            (mul_nonneg (hK j) (spo_alpha_nonneg S j))) (spo_P_nonneg S j l)
      _ = K j * (scatAlpha S j * scatP S j l) := by ring
  · simp
end Sums

/-! ### The forward portion of (44.17) [eq:FS16] for one row -/

section Forward

/-- Points of `ℝ⁴` with the same cell `⌊(x − c)/s⌋` are at distance less than `2s`. -/
private theorem spo_cell_near {x y c : EuclideanSpace ℝ (Fin 4)} {s : ℝ} (hs : 0 < s)
    (h : (fun k : Fin 4 => ⌊(x - c) k / s⌋) = fun k => ⌊(y - c) k / s⌋) : ‖x - y‖ < 2 * s := by
  have hk : ∀ k : Fin 4, ‖(x - y) k‖ ^ 2 < s ^ 2 := fun k => by
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h k)
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
    have e : (x - c) k - (y - c) k = (x - y) k := by simp
    rw [e] at h1
    rw [Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos hs]
    exact h1
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity)]
  calc ∑ k, ‖(x - y).ofLp k‖ ^ 2 < ∑ _k : Fin 4, s ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hk k
    _ = (2 * s) ^ 2 := by simp; ring

/-- The cell count of §44.1.5: the points `i` with `r_{ci} ≤ ρ ≤ Ks` whose ball of radius `2s`
has `P`-mass below `p₀` carry `P`-mass at most `(2K + 1)⁴ p₀`. -/
private theorem spo_cells {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ l, 0 ≤ P l)
    (Xv : ι → EuclideanSpace ℝ (Fin 4)) (c : EuclideanSpace ℝ (Fin 4)) {s ρ p₀ : ℝ} (hs : 0 < s)
    (hp₀ : 0 ≤ p₀) (K : ℕ) (hK : ρ ≤ K * s) (Bd : ι → Prop) [DecidablePred Bd]
    (hBd : ∀ i, Bd i → ‖c - Xv i‖ ≤ ρ ∧
      ∑ l ∈ Finset.univ.filter (fun l => ‖Xv l - Xv i‖ < 2 * s), P l < p₀) :
    ∑ i ∈ Finset.univ.filter Bd, P i ≤
      ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K).card : ℝ) * p₀ := by
  classical
  set T := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K
  set g : ι → (Fin 4 → ℤ) := fun i k => ⌊(Xv i - c) k / s⌋ with hg
  have hmap : ∀ i ∈ Finset.univ.filter Bd, g i ∈ T := fun i hi => by
    have h1 := (hBd i (Finset.mem_filter.1 hi).2).1
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
    have hk : |(Xv i - c) k| ≤ K * s := by
      have := PiLp.norm_apply_le (Xv i - c) k
      rw [Real.norm_eq_abs] at this
      rw [norm_sub_rev] at h1
      linarith
    have hk2 : |(Xv i - c) k / s| ≤ K := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hk
    obtain ⟨hl, hu⟩ := abs_le.1 hk2
    constructor
    · exact Int.le_floor.2 (by push_cast; exact hl)
    · have := Int.floor_le ((Xv i - c) k / s)
      exact_mod_cast this.trans hu
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc ∑ y ∈ T, ∑ i ∈ Finset.univ.filter Bd with g i = y, P i ≤ ∑ _y ∈ T, p₀ :=
        Finset.sum_le_sum fun y _ => ?_
    _ = (T.card : ℝ) * p₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hne : ({i ∈ Finset.univ.filter Bd | g i = y} : Finset ι).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨hi₀B, hgi₀⟩ := Finset.mem_filter.1 hi₀
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun l _ _ => hP l)
      (hBd i₀ (Finset.mem_filter.1 hi₀B).2).2.le
    obtain ⟨-, hgi⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, spo_cell_near (c := c) hs ?_⟩
    rw [← hgi₀] at hgi
    exact hgi
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact hp₀

/-- `t ≤ t^{2−γ}/√A` for `t ≥ A ≥ 1` and `γ ≤ 1/2`. -/
private theorem spo_tail_pt {t A γ : ℝ} (hA : 1 ≤ A) (ht : A ≤ t) (hγ : γ ≤ 1 / 2) :
    t * Real.sqrt A ≤ t ^ (2 - γ) := by
  have ht1 : 1 ≤ t := hA.trans ht
  have ht0 : 0 < t := by linarith
  have h1 : t ^ ((3 : ℝ) / 2) ≤ t ^ (2 - γ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have h2 : t ^ ((3 : ℝ) / 2) = t * Real.sqrt t := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h3 : Real.sqrt A ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  calc t * Real.sqrt A ≤ t * Real.sqrt t := mul_le_mul_of_nonneg_left h3 ht0.le
    _ = t ^ ((3 : ℝ) / 2) := h2.symm
    _ ≤ _ := h1

/-- The forward portion (44.17) [eq:FS16] for one row: with `m = 7p₀σ₀/16`, a centroid at most
`mR`, a moment of order `2 − γ` at most `6`, `r_{ji} ≥ σ₀R` and `P_j(B(X_i, σ₀R/8)) ≥ p₀`, the
portion `{l : (X_l − X_j)·v ≥ mR/4, r_{jl} ≤ A₁R}` has `P_j`-mass at least `m/(2A₁)` when
`√A₁ ≥ 24/m`. -/
private theorem spo_fwd_core {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ l, 0 ≤ P l)
    (hP1 : ∑ l, P l ≤ 1) (Xv : ι → EuclideanSpace ℝ (Fin 4)) (j i : ι) {R σ₀ γ p₀ m A₁ : ℝ}
    (hR : 0 < R) (hσ₀ : 0 < σ₀) (hγ : γ ≤ 1 / 2) (hA₁ : 1 ≤ A₁) (hm : m = 7 / 16 * p₀ * σ₀)
    (hm0 : 0 < m) (hA₁m : 24 / m ≤ Real.sqrt A₁)
    (hmom : ∑ l, P l * (‖Xv j - Xv l‖ / R) ^ (2 - γ) ≤ 6)
    (hcent : ‖∑ l, P l • (Xv l - Xv j)‖ ≤ m * R)
    (hi : σ₀ * R ≤ ‖Xv j - Xv i‖)
    (hnear : p₀ ≤ ∑ l ∈ Finset.univ.filter (fun l => ‖Xv l - Xv i‖ < 2 * (σ₀ * R / 16)), P l) :
    m / (2 * A₁) ≤ ∑ l ∈ Finset.univ.filter (fun l =>
      m / 4 * R ≤ inner ℝ (Xv l - Xv j) (‖Xv j - Xv i‖⁻¹ • (Xv j - Xv i)) ∧
      ‖Xv j - Xv l‖ ≤ A₁ * R), P l := by
  classical
  obtain ⟨r, hrd⟩ : ∃ r, r = ‖Xv j - Xv i‖ := ⟨_, rfl⟩
  rw [← hrd] at hi ⊢
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hi
  obtain ⟨v, hvd⟩ : ∃ v, v = r⁻¹ • (Xv j - Xv i) := ⟨_, rfl⟩
  rw [← hvd]
  have hv : ‖v‖ = 1 := by
    rw [hvd, norm_smul, norm_inv, hrd, norm_norm, inv_mul_cancel₀ (hrd ▸ hr.ne')]
  obtain ⟨f, hfd⟩ : ∃ f : ι → ℝ, f = fun l => inner ℝ (Xv l - Xv j) v := ⟨_, rfl⟩
  have hf : ∀ l, inner ℝ (Xv l - Xv j) v = f l := fun l => by rw [hfd]
  simp only [hf]
  have hf_le : ∀ l, f l ≤ ‖Xv j - Xv l‖ := fun l => by
    have := real_inner_le_norm (Xv l - Xv j) v
    rw [hv, mul_one, norm_sub_rev, hf] at this
    exact this
  -- the signed mean
  have hmean : -(m * R) ≤ ∑ l, P l * f l := by
    have e : ∑ l, P l * f l = inner ℝ (∑ l, P l • (Xv l - Xv j)) v := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, hf]
    rw [e]
    have := abs_real_inner_le_norm (∑ l, P l • (Xv l - Xv j)) v
    rw [hv, mul_one] at this
    linarith [neg_abs_le (inner ℝ (∑ l, P l • (Xv l - Xv j)) v)]
  -- the near ball lies on the negative side
  have hfi : inner ℝ (Xv i - Xv j) v = -r := by
    rw [hvd, real_inner_smul_right, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq, ← hrd]
    field_simp
  have hneg : ∀ l, ‖Xv l - Xv i‖ < 2 * (σ₀ * R / 16) → f l ≤ -(7 / 8 * σ₀ * R) := fun l hl => by
    have e1 : Xv l - Xv j = (Xv l - Xv i) + (Xv i - Xv j) := by abel
    have e : f l = inner ℝ (Xv l - Xv i) v + inner ℝ (Xv i - Xv j) v := by
      rw [← hf, e1, inner_add_left]
    have := real_inner_le_norm (Xv l - Xv i) v
    rw [hv, mul_one] at this
    rw [e, hfi]
    linarith
  -- positive and negative parts
  have hnsum : p₀ * (7 / 8 * σ₀ * R) ≤ ∑ l, P l * max (-f l) 0 := by
    calc p₀ * (7 / 8 * σ₀ * R)
        ≤ (∑ l ∈ Finset.univ.filter (fun l => ‖Xv l - Xv i‖ < 2 * (σ₀ * R / 16)), P l) *
          (7 / 8 * σ₀ * R) := mul_le_mul_of_nonneg_right hnear (by positivity)
      _ = ∑ l ∈ Finset.univ.filter (fun l => ‖Xv l - Xv i‖ < 2 * (σ₀ * R / 16)),
          P l * (7 / 8 * σ₀ * R) := Finset.sum_mul _ _ _
      _ ≤ ∑ l ∈ Finset.univ.filter (fun l => ‖Xv l - Xv i‖ < 2 * (σ₀ * R / 16)),
          P l * max (-f l) 0 := Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
            ((by linarith [hneg l (Finset.mem_filter.1 hl).2] : 7 / 8 * σ₀ * R ≤ -f l).trans
              (le_max_left _ _)) (hP l)
      _ ≤ ∑ l, P l * max (-f l) 0 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun l _ _ => mul_nonneg (hP l) (le_max_right _ _)
  have hpos : m * R ≤ ∑ l, P l * max (f l) 0 := by
    have e : ∑ l, P l * max (f l) 0 = (∑ l, P l * f l) + ∑ l, P l * max (-f l) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_add]; congr 1
      rcases le_total (f l) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [e]
    have : p₀ * (7 / 8 * σ₀ * R) = 2 * (m * R) := by rw [hm]; ring
    linarith
  -- the pointwise split of the positive part
  set por := Finset.univ.filter (fun l => m / 4 * R ≤ f l ∧ ‖Xv j - Xv l‖ ≤ A₁ * R) with hpord
  have hsplit : ∀ l, P l * max (f l) 0 ≤ m / 4 * R * P l + A₁ * R * (if l ∈ por then P l else 0) +
      R / Real.sqrt A₁ * (P l * (‖Xv j - Xv l‖ / R) ^ (2 - γ)) := fun l => by
    have hPl := hP l
    have hsA : 0 < Real.sqrt A₁ := Real.sqrt_pos.2 (by linarith)
    have ht0 : 0 ≤ P l * (‖Xv j - Xv l‖ / R) ^ (2 - γ) := mul_nonneg hPl (by positivity)
    have hX3 : 0 ≤ R / Real.sqrt A₁ * (P l * (‖Xv j - Xv l‖ / R) ^ (2 - γ)) := by positivity
    by_cases h1 : f l < m / 4 * R
    · have : max (f l) 0 ≤ m / 4 * R := max_le h1.le (by positivity)
      have h2 : 0 ≤ A₁ * R * (if l ∈ por then P l else 0) := by split_ifs <;> positivity
      nlinarith [mul_le_mul_of_nonneg_left this hPl]
    · push Not at h1
      have hmax : max (f l) 0 = f l := max_eq_left (le_trans (by positivity) h1)
      rw [hmax]
      by_cases h2 : ‖Xv j - Xv l‖ ≤ A₁ * R
      · have hl : l ∈ por := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
        simp only [hl, ite_true]
        have : f l ≤ A₁ * R := (hf_le l).trans h2
        have h5 : 0 ≤ m / 4 * R * P l := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this hPl]
      · push Not at h2
        have ht : A₁ ≤ ‖Xv j - Xv l‖ / R := by rw [le_div_iff₀ hR]; exact h2.le
        have key := spo_tail_pt hA₁ ht hγ
        have hd : ‖Xv j - Xv l‖ ≤ R / Real.sqrt A₁ * (‖Xv j - Xv l‖ / R) ^ (2 - γ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hsA]
          calc ‖Xv j - Xv l‖ * Real.sqrt A₁ = R * (‖Xv j - Xv l‖ / R * Real.sqrt A₁) := by
                field_simp
            _ ≤ R * (‖Xv j - Xv l‖ / R) ^ (2 - γ) := mul_le_mul_of_nonneg_left key hR.le
        have h3 : 0 ≤ A₁ * R * (if l ∈ por then P l else 0) := by split_ifs <;> positivity
        have h4 : P l * f l ≤ P l * (R / Real.sqrt A₁ * (‖Xv j - Xv l‖ / R) ^ (2 - γ)) :=
          mul_le_mul_of_nonneg_left ((hf_le l).trans hd) hPl
        have h5 : 0 ≤ m / 4 * R * P l := by positivity
        have h6 : P l * (R / Real.sqrt A₁ * (‖Xv j - Xv l‖ / R) ^ (2 - γ)) =
            R / Real.sqrt A₁ * (P l * (‖Xv j - Xv l‖ / R) ^ (2 - γ)) := by ring
        linarith
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hsplit l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter] at hsum
  have hsA : 0 < Real.sqrt A₁ := Real.sqrt_pos.2 (by linarith)
  have htail : R / Real.sqrt A₁ * ∑ l, P l * (‖Xv j - Xv l‖ / R) ^ (2 - γ) ≤ m / 4 * R := by
    calc R / Real.sqrt A₁ * ∑ l, P l * (‖Xv j - Xv l‖ / R) ^ (2 - γ) ≤ R / Real.sqrt A₁ * 6 :=
          mul_le_mul_of_nonneg_left hmom (by positivity)
      _ ≤ m / 4 * R := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hsA]
          rw [div_le_iff₀ hm0] at hA₁m
          nlinarith
  have hb : m / 4 * R * ∑ l, P l ≤ m / 4 * R := mul_le_of_le_one_right (by positivity) hP1
  have hfin : m / 2 * R ≤ A₁ * R * ∑ l ∈ por, P l := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Forward


section Geo

/-- §44.1.5: a point `l` of the forward portion `(X_l − X_j)·v ≥ t`, `v = (X_j − X_i)/r_{ij}`,
has `r_{jl} ≥ t` and `r_{il} ≥ t + r_{ij}`. -/
private theorem spo_geo {xi xj xl : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (hr : 0 < ‖xj - xi‖)
    (h : t ≤ inner ℝ (xl - xj) (‖xj - xi‖⁻¹ • (xj - xi))) :
    t ≤ ‖xj - xl‖ ∧ t + ‖xj - xi‖ ≤ ‖xi - xl‖ := by
  have hv : ‖‖xj - xi‖⁻¹ • (xj - xi)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 := real_inner_le_norm (xl - xj) (‖xj - xi‖⁻¹ • (xj - xi))
  have h2 := real_inner_le_norm (xl - xi) (‖xj - xi‖⁻¹ • (xj - xi))
  rw [hv, mul_one] at h1 h2
  have e : inner ℝ (xl - xi) (‖xj - xi‖⁻¹ • (xj - xi)) =
      inner ℝ (xl - xj) (‖xj - xi‖⁻¹ • (xj - xi)) + ‖xj - xi‖ := by
    have e1 : xl - xi = (xl - xj) + (xj - xi) := by abel
    rw [e1, inner_add_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  rw [norm_sub_rev xl xj] at h1
  rw [norm_sub_rev xl xi] at h2
  exact ⟨h.trans h1, by linarith⟩


end Geo

/-! ### Sequences of steps -/

section Seq

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- Eventually the step is ambient, with `h ≥ H` and `𝓕 > 0`. -/
private theorem spo_ev (hX : SpatialHyp c₀ CH Kap X) (H : ℝ) :
    ∀ᶠ j in atTop, (X j).Ambient ∧ H ≤ (X j).h ∧ 0 < (X j).FF := by
  filter_upwards [hX.ambient, (Real.tendsto_log_atTop.comp hX.scale).eventually_ge_atTop H,
    hX.mass] with j h1 h2 h3
  exact ⟨h1, h2, (Real.rpow_pos_of_pos (by linarith [h1.D_ge, h1.D_le]) _).trans_le h3.1⟩

/-- `γ = β/log 2 ≤ 1/8` once `h ≥ 12`. -/
private theorem spo_beta {Y : FSData} (hh : 12 ≤ Y.h) : 0 < Y.beta ∧ Y.beta ≤ Real.log 2 / 8 := by
  unfold FSData.beta
  refine ⟨div_pos one_pos (by linarith), ?_⟩
  have := Real.log_two_gt_d9
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- `log₂ A + 16h² ≤ h³` once `h ≥ 17 + |log₂ A|`. -/
private theorem spo_hA {Y : FSData} {A : ℝ} (hh : 17 + |Real.logb 2 A| ≤ Y.h) :
    Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3 := by
  have h1 := le_abs_self (Real.logb 2 A)
  have h2 := abs_nonneg (Real.logb 2 A)
  have h3 : 1 ≤ Y.h ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hh (sq_nonneg Y.h)
  nlinarith


end Seq

/-! ### Brackets of sums of selections -/

section Lin

variable {X : FSData}

/-- A pointwise bound by `Ψ₁ + cΨ₂ + cΨ₃` on `[0, Z]` gives the same bound for the brackets. -/
private theorem spo_brk_le3c (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ₁ Ψ₂ Ψ₃ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (c : ℝ) (g1 : spatialProduct_good X Ψ₁)
    (g2 : spatialProduct_good X Ψ₂) (g3 : spatialProduct_good X Ψ₃)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ₁ q z + c * Ψ₂ q z + c * Ψ₃ q z) :
    X.brk Φ ≤ X.brk Ψ₁ + c * X.brk Ψ₂ + c * X.brk Ψ₃ := by
  have g2' := spo_good_smul c g2
  have g3' := spo_good_smul c g3
  refine (spo_brk_mono hA hZ (spo_good_add (spo_good_add g1 g2') g3') h).trans (le_of_eq ?_)
  rw [spo_brk_add hA hZ (spo_good_add g1 g2') g3', spo_brk_add hA hZ g1 g2', spo_brk_smul,
    spo_brk_smul]

/-- A pointwise bound by `Ψ₁ + dΨ₂ + Ψ₃ + cΨ₄ + cΨ₅` on `[0, Z]` gives the same bound for the
brackets. -/
private theorem spo_brk_le5 (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ₁ Ψ₂ Ψ₃ Ψ₄ Ψ₅ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (d c : ℝ)
    (g1 : spatialProduct_good X Ψ₁) (g2 : spatialProduct_good X Ψ₂)
    (g3 : spatialProduct_good X Ψ₃) (g4 : spatialProduct_good X Ψ₄)
    (g5 : spatialProduct_good X Ψ₅)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧
      Φ q z ≤ Ψ₁ q z + d * Ψ₂ q z + Ψ₃ q z + c * Ψ₄ q z + c * Ψ₅ q z) :
    X.brk Φ ≤ X.brk Ψ₁ + d * X.brk Ψ₂ + X.brk Ψ₃ + c * X.brk Ψ₄ + c * X.brk Ψ₅ := by
  have g2' := spo_good_smul d g2
  have g4' := spo_good_smul c g4
  have g5' := spo_good_smul c g5
  have a1 := spo_good_add g1 g2'
  have a2 := spo_good_add a1 g3
  have a3 := spo_good_add a2 g4'
  refine (spo_brk_mono hA hZ (spo_good_add a3 g5') h).trans (le_of_eq ?_)
  rw [spo_brk_add hA hZ a3 g5', spo_brk_add hA hZ a2 g4', spo_brk_add hA hZ a1 g3,
    spo_brk_add hA hZ g1 g2', spo_brk_smul, spo_brk_smul, spo_brk_smul]

/-- `1_P x ≤ 1_{P₁} x + 1_{P₂} x` for `x ≥ 0` when `P` implies `P₁ ∨ P₂`. -/
private theorem spo_ite_or {P P₁ P₂ : Prop} {_ : Decidable P} {_ : Decidable P₁}
    {_ : Decidable P₂} {x : ℝ} (hx : 0 ≤ x) (h : P → P₁ ∨ P₂) :
    (if P then x else 0) ≤ (if P₁ then x else 0) + (if P₂ then x else 0) := by
  by_cases hP : P
  · rcases h hP with h1 | h1
    · simp only [hP, h1, ↓reduceIte]; split_ifs <;> linarith
    · simp only [hP, h1, ↓reduceIte]; split_ifs <;> linarith
  · simp only [hP, ↓reduceIte]; split_ifs <;> linarith

end Lin

/-! ### The selections of §44.1.5 [step:FS5] -/

section Sel

open scoped Classical

variable (Y : FSData)

/-- The base pairs of §44.1.5 [step:FS5]: `j` is `a`-broad and `σ₀R_j ≤ r_{ji} ≤ AR_j`. -/
abbrev spatialPortions_base (a σ₀ A : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i : Site Y.N) : Prop :=
  IsBroad (Y.S p) Y.beta (Y.b₀ p.2 + z) a j ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j

/-- The forward portion of (44.17) [eq:FS16] for the pair `(j, i)`:
`{l : (X_l − X_j)·v ≥ b₁R_j, r_{jl} ≤ A₁R_j}` with `v = (X_j − X_i)/r_{ij}`. -/
abbrev spatialPortions_fwd (b₁ A₁ : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i : Site Y.N) :
    Finset (Site Y.N) :=
  Finset.univ.filter (fun l =>
    b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤
      inner ℝ (siteVec Y.N l - siteVec Y.N j)
        (‖siteVec Y.N j - siteVec Y.N i‖⁻¹ • (siteVec Y.N j - siteVec Y.N i)) ∧
    ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j)

/-- `i ∈ 𝒰(R)` of (44.16) [eq:FS15]: `cQ(R) ≤ E_i ≤ C₁Q(R)` and `q_i(R) ≥ c`. -/
abbrev spatialPortions_U (c C₁ : ℝ) (p : Y.Ω × ℝ) (z R : ℝ) (i : Site Y.N) : Prop :=
  c * fsQ Y.beta (Y.b₀ p.2 + z) R ≤ fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ∧
    fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ≤ C₁ * fsQ Y.beta (Y.b₀ p.2 + z) R ∧
    c ≤ rowQR (scatW (Y.S p)) R i

/-- The kept pairs of §44.1.5 [step:FS5]: `|log₂ R_j − b_z| ≤ 12h²`, `σ₀R_j ≤ r_{ji} ≤ AR_j`,
`i ∈ 𝒰(R_j)` and `P_i`-mass at least `pr` on the forward portion of `(j, i)`. -/
abbrev spatialPortions_good (σ₀ A c C₁ b₁ A₁ pr : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i : Site Y.N) :
    Prop :=
  |Real.logb 2 (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) - (Y.b₀ p.2 + z)| ≤ 12 * Y.h ^ 2 ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
    spatialPortions_U Y c C₁ p z (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) i ∧
    pr ≤ ∑ l ∈ spatialPortions_fwd Y b₁ A₁ p z j i, scatP (Y.S p) i l

/-- The pairs of `𝒥(a)` with `σ₀R_j ≤ r_{ji} ≤ AR_j` and `P_i`-mass below `pr` on the forward
portion of `(j, i)` (§44.1.5 [step:FS5]). -/
abbrev spatialPortions_bad (a σ₀ A b₁ A₁ pr : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i : Site Y.N) :
    Prop :=
  IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
    ∑ l ∈ spatialPortions_fwd Y b₁ A₁ p z j i, scatP (Y.S p) i l < pr

/-- A selection with its two site arguments exchanged. -/
abbrev spatialPortions_swap (sel : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop) (p : Y.Ω × ℝ)
    (z : ℝ) (i j : Site Y.N) : Prop :=
  sel p z j i

/-- The `a`-broad centres outside `|log₂ R_j − b_z| ≤ 12h²` (§44.1.2). -/
abbrev spatialPortions_win (a : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j _i : Site Y.N) : Prop :=
  IsBroad (Y.S p) Y.beta (Y.b₀ p.2 + z) a j ∧
    12 * Y.h ^ 2 < |Real.logb 2 (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) - (Y.b₀ p.2 + z)|

/-- The pairs of (44.16) [eq:FS15]: `j ∈ 𝒥(a)`, `σ₀R_j ≤ r_{ji} ≤ AR_j`, `i ∉ 𝒰(R_j)`. -/
abbrev spatialPortions_unif (a σ₀ A c C₁ : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i : Site Y.N) : Prop :=
  IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
    ¬ spatialPortions_U Y c C₁ p z (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) i

/-- The pairs of (44.17) [eq:FS16]: `j ∈ 𝒥(a)`, `σ₀R_j ≤ r_{ji} ≤ AR_j` and `P_j`-mass below
`p₁` on the forward portion of `(j, i)`. -/
abbrev spatialPortions_ffwd (a σ₀ A b₁ A₁ p₁ : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i : Site Y.N) :
    Prop :=
  IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
    ∑ l ∈ spatialPortions_fwd Y b₁ A₁ p z j i, scatP (Y.S p) j l < p₁

/-- The rejected links of (44.15) [eq:FS14]: `j ∈ 𝒥(a)`, `l ∈ [σ₀R_j, AR_j]`,
`i ∈ [σ₁R_j, A₁R_j]`, `r_{il} ≥ σ₀R_j` and `h_{il} < θh_{jl}`. -/
abbrev spatialPortions_near (a σ₀ A σ₁ A₁ θ : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i l : Site Y.N) :
    Prop :=
  IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
    ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
    σ₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
    wH (scatW (Y.S p)) i l < θ * wH (scatW (Y.S p)) j l

/-- The strong links of (44.14) [eq:FS13]: `j ∈ 𝒥(a)`, `σ₀R_j ≤ r_{ji} ≤ AR_j`, `h_{ji} ≥ η`. -/
abbrev spatialPortions_strong (a σ₀ A η : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j i : Site Y.N) : Prop :=
  IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
    η ≤ wH (scatW (Y.S p)) j i

/-- The centres of `𝒥(a)` whose row centroid exceeds `τR_j` (§44.1.4 [step:FS4]). -/
abbrev spatialPortions_cent (a τ : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j _i : Site Y.N) : Prop :=
  IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
    τ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j <
      ‖∑ i, scatP (Y.S p) j i • (siteVec Y.N i - siteVec Y.N j)‖

/-- The centres of §44.1.5 [step:FS5] carrying the three portions: `j' ∈ 𝒥(a)` with
`|log₂ R_{j'} − b_z| ≤ 13h²` and three sites `w_b` at distance `[s₀R, AR]`, pairwise
`≥ s₀R` apart, each with `P_{j'}`-mass `≥ p₀` of `k ∈ 𝒰(R)` with `h_{j'k} ≤ 1/2` within
`s₀R/8`. -/
abbrev spatialPortions_sel (a s₀ A p₀ c C₁ : ℝ) (p : Y.Ω × ℝ) (z : ℝ) (j' _i : Site Y.N) :
    Prop :=
  IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
    |Real.logb 2 (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') -
      (Y.b₀ p.2 + z)| ≤ 13 * Y.h ^ 2 ∧
    ∃ w : Fin 3 → Site Y.N, ∀ b,
      s₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤
        ‖siteVec Y.N j' - siteVec Y.N (w b)‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N (w b)‖ ≤
        A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      (∀ b', b ≠ b' → s₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤
        ‖siteVec Y.N (w b) - siteVec Y.N (w b')‖) ∧
      p₀ ≤ ∑ k ∈ Finset.univ.filter (fun k =>
          ‖siteVec Y.N k - siteVec Y.N (w b)‖ ≤
            s₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' / 8 ∧
          c * fsQ Y.beta (Y.b₀ p.2 + z)
              (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') ≤
            fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) k ∧
          fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) k ≤ C₁ * fsQ Y.beta
            (Y.b₀ p.2 + z) (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') ∧
          c ≤ rowQR (scatW (Y.S p))
            (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') k ∧
          wH (scatW (Y.S p)) j' k ≤ 1 / 2),
        scatP (Y.S p) j' k

end Sel

/-! ### Measurability of the selections -/

section SelMeas

open scoped Classical

variable {Y : FSData}

private theorem spo_mE (hA : Y.Admissible) (j : Site Y.N) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      fsE (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j :=
  spo_E_meas (spo_S_meas hA) (spo_b_meas hA) _ j

private theorem spo_mQR (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (c : ℝ) (j : Site Y.N) : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      c * fsQ Y.beta (Y.b₀ w.1.1.2 + w.2) (rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j) :=
  measurable_const.mul ((spo_Q_meas Y.beta).comp ((spo_b_meas hA).prodMk
    (spo_R_meas (spo_S_meas hA) (spo_b_meas hA) hβ hβ8 j)))

private theorem spo_mqR (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (j k : Site Y.N) : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      rowQR (scatW (Y.S w.1.1)) (rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j) k := by
  have hR := spo_R_meas (spo_S_meas hA) (spo_b_meas hA) hβ hβ8 j
  unfold rowQR
  exact Finset.measurable_sum _ fun l _ => (spo_P_meas (spo_S_meas hA) k l).mul
    (measurable_const.min (measurable_const.div (hR.pow_const 2)))

private theorem spo_mbroad (hA : Y.Admissible) (a : ℝ) (j : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      IsBroad (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) a j} :=
  (measurableSet_lt measurable_const (spo_mE hA j)).inter (measurableSet_le
    (measurable_const.mul (spo_mE hA j).sqrt) (spo_L_meas (spo_S_meas hA) (spo_b_meas hA) j))

private theorem spo_mlog (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (j : Site Y.N) : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      |Real.logb 2 (rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j) -
        (Y.b₀ w.1.1.2 + w.2)| :=
  continuous_abs.measurable.comp ((spo_logb_meas (spo_R_meas (spo_S_meas hA) (spo_b_meas hA)
    hβ hβ8 j)).sub (spo_b_meas hA))

private theorem spo_mlog_le (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (t : ℝ) (j : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      |Real.logb 2 (rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j) -
        (Y.b₀ w.1.1.2 + w.2)| ≤ t} :=
  measurableSet_le (spo_mlog hA hβ hβ8 j) measurable_const

private theorem spo_mlog_lt (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (t : ℝ) (j : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | t <
      |Real.logb 2 (rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j) -
        (Y.b₀ w.1.1.2 + w.2)|} :=
  measurableSet_lt measurable_const (spo_mlog hA hβ hβ8 j)

private theorem spo_mU (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (c C₁ : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | spatialPortions_U Y c C₁ w.1.1 w.2
      (rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j) i} :=
  (measurableSet_le (spo_mQR hA hβ hβ8 c j) (spo_mE hA i)).inter
    ((measurableSet_le (spo_mE hA i) (spo_mQR hA hβ hβ8 C₁ j)).inter
    (measurableSet_le measurable_const (spo_mqR hA hβ hβ8 j i)))

private theorem spo_mfwd (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (b₁ A₁ : ℝ) (j i x : Site Y.N) : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      ∑ l ∈ spatialPortions_fwd Y b₁ A₁ w.1.1 w.2 j i, scatP (Y.S w.1.1) x l := by
  simp only [Finset.sum_filter]
  refine Finset.measurable_sum _ fun l _ => Measurable.ite ?_
    (spo_P_meas (spo_S_meas hA) x l) measurable_const
  exact (measurableSet_le (spo_mR hA hβ hβ8 b₁ j) measurable_const).inter
    (measurableSet_le measurable_const (spo_mR hA hβ hβ8 A₁ j))

private theorem spo_m_base (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | spatialPortions_base Y a σ₀ A w.1.1 w.2 j i} :=
  (spo_mbroad hA a j).inter ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    (measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)))

private theorem spo_m_good (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (σ₀ A c C₁ b₁ A₁ pr : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialPortions_good Y σ₀ A c C₁ b₁ A₁ pr w.1.1 w.2 j i} := by
  have h1 := spo_mlog_le hA hβ hβ8 (12 * Y.h ^ 2) j
  exact h1.inter ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)).inter
    ((spo_mU hA hβ hβ8 c C₁ j i).inter
    (measurableSet_le measurable_const (spo_mfwd hA hβ hβ8 b₁ A₁ j i i)))))

private theorem spo_m_bad (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A b₁ A₁ pr : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialPortions_bad Y a σ₀ A b₁ A₁ pr w.1.1 w.2 j i} :=
  (spo_mW hA hβ hβ8 a j).inter ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)).inter
    (measurableSet_lt (spo_mfwd hA hβ hβ8 b₁ A₁ j i i) measurable_const)))

private theorem spo_m_win (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | spatialPortions_win Y a w.1.1 w.2 j i} := by
  have h1 := spo_mlog_lt hA hβ hβ8 (12 * Y.h ^ 2) j
  exact (spo_mbroad hA a j).inter h1

private theorem spo_m_unif (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A c C₁ : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialPortions_unif Y a σ₀ A c C₁ w.1.1 w.2 j i} :=
  (spo_mW hA hβ hβ8 a j).inter ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)).inter
    (spo_mU hA hβ hβ8 c C₁ j i).compl))

private theorem spo_m_ffwd (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A b₁ A₁ p₁ : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialPortions_ffwd Y a σ₀ A b₁ A₁ p₁ w.1.1 w.2 j i} :=
  (spo_mW hA hβ hβ8 a j).inter ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)).inter
    (measurableSet_lt (spo_mfwd hA hβ hβ8 b₁ A₁ j i j) measurable_const)))

private theorem spo_m_near (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A σ₁ A₁ θ : ℝ) (j i l : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialPortions_near Y a σ₀ A σ₁ A₁ θ w.1.1 w.2 j i l} :=
  (spo_mW hA hβ hβ8 a j).inter
    ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)).inter
    ((measurableSet_le (spo_mR hA hβ hβ8 σ₁ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A₁ j)).inter
    ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    (measurableSet_lt (spo_mH hA i l) (measurable_const.mul (spo_mH hA j l))))))))

private theorem spo_m_strong (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A η : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialPortions_strong Y a σ₀ A η w.1.1 w.2 j i} :=
  (spo_mW hA hβ hβ8 a j).inter ((measurableSet_le (spo_mR hA hβ hβ8 σ₀ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)).inter
    (measurableSet_le measurable_const (spo_mH hA j i))))

private theorem spo_m_cent (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a τ : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | spatialPortions_cent Y a τ w.1.1 w.2 j i} := by
  refine (spo_mW hA hβ hβ8 a j).inter (measurableSet_lt (spo_mR hA hβ hβ8 τ j) ?_)
  refine (Finset.measurable_sum _ fun k _ => ?_).norm
  exact (spo_P_meas (spo_S_meas hA) j k).smul_const _

private theorem spo_m_sel (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a s₀ A p₀ c C₁ : ℝ) (j i : Site Y.N) :
    MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialPortions_sel Y a s₀ A p₀ c C₁ w.1.1 w.2 j i} := by
  have h1 := spo_mlog_le hA hβ hβ8 (13 * Y.h ^ 2) j
  simp only [spatialPortions_sel, Set.ofPred_and, Set.ofPred_exists, Set.ofPred_forall]
  refine (spo_mW hA hβ hβ8 a j).inter (h1.inter (MeasurableSet.iUnion fun w =>
    MeasurableSet.iInter fun b => ?_))
  refine (measurableSet_le (spo_mR hA hβ hβ8 s₀ j) measurable_const).inter
    ((measurableSet_le measurable_const (spo_mR hA hβ hβ8 A j)).inter
    ((MeasurableSet.iInter fun b' => ?_).inter ?_))
  · by_cases hb : b = b'
    · simp [hb]
    · simpa [hb] using measurableSet_le (spo_mR hA hβ hβ8 s₀ j) measurable_const
  · simp only [Finset.sum_filter]
    refine measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ =>
      Measurable.ite ?_ (spo_P_meas (spo_S_meas hA) j k) measurable_const)
    exact (measurableSet_le measurable_const ((spo_mR hA hβ hβ8 s₀ j).div_const 8)).inter
      ((measurableSet_le (spo_mQR hA hβ hβ8 c j) (spo_mE hA k)).inter
      ((measurableSet_le (spo_mE hA k) (spo_mQR hA hβ hβ8 C₁ j)).inter
      ((measurableSet_le measurable_const (spo_mqR hA hβ hβ8 j k)).inter
      (measurableSet_le (spo_mH hA j k) measurable_const))))

end SelMeas

/-! ### One step: the base pairs, the kept pairs and the reversal -/

section Steps

open scoped Classical

variable {Y : FSData}

/-- `d · 1_P x ≤ 1_{P'} y` for `d, y ≥ 0` when `P` implies `P'` and `dx ≤ y`. -/
private theorem spo_ite_le {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {x y d : ℝ}
    (hy : 0 ≤ y) (h : P → P' ∧ d * x ≤ y) :
    d * (if P then x else 0) ≤ if P' then y else 0 := by
  by_cases hP : P
  · obtain ⟨h1, h2⟩ := h hP
    simp only [hP, h1, ↓reduceIte]; exact h2
  · simp only [hP, ↓reduceIte, mul_zero]; split_ifs <;> linarith

/-- `ν(sel) ≤ ν(sel₁) + ν(sel₂)` when `sel` implies `sel₁ ∨ sel₂`. -/
private theorem spo_nu_or (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (sel sel₁ sel₂ : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (m₁ : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | sel₁ w.1.1 w.2 j i})
    (m₂ : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | sel₂ w.1.1 w.2 j i})
    (h : ∀ p z j i, sel p z j i → sel₁ p z j i ∨ sel₂ p z j i) :
    Y.nu sel ≤ Y.nu sel₁ + Y.nu sel₂ := by
  have hG := spo_spread hA hAmb
  have g1 := spo_nu_good hA hAmb hβ hβ8 sel₁ m₁
  have g2 := spo_nu_good hA hAmb hβ hβ8 sel₂ m₂
  unfold FSData.nu
  refine (spo_brk_le2 hA hAmb.Z_pos.le 1 1 g1.1 g2.1 fun q z _ => ⟨?_, ?_⟩).trans_eq
    (by ring)
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hG.nonneg _ _) (spo_Q_nonneg hβ.le _ _))
          (spo_W_nonneg _ _ _)
      · exact le_rfl
  · rw [one_mul, one_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => spo_ite_or (mul_nonneg (mul_nonneg (hG.nonneg _ _)
      (spo_Q_nonneg hβ.le _ _)) (spo_W_nonneg _ _ _)) fun hs => ?_
    rcases h _ _ _ _ hs.2 with h1 | h1
    exacts [Or.inl ⟨hs.1, h1⟩, Or.inr ⟨hs.1, h1⟩]

/-- (44.2) [eq:FS2] on the base pairs: for `a ≤ c₀`, `p(a)/5 · [Σ_{c₀-broad} G α E] ≤ ν(base)`
with `p(a) = (a/2)A'^{−17/16}`, `σ = (a/4)^{16/15}`, `A' = (20/a)^{16/15}`. -/
private theorem spo_base_lower (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {c₀ a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hac : a ≤ c₀) :
    a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) / 5 *
      Y.brk (fun q z => fsBroadMass (Y.S q.1) (Y.G q.2) Y.beta (Y.b₀ q.1.2 + z) c₀) ≤
      Y.nu (spatialPortions_base Y a ((a / 4) ^ ((16 : ℝ) / 15))
        ((20 / a) ^ ((16 : ℝ) / 15))) := by
  have hpb0 : 0 < a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) := by positivity
  have hG := spo_spread hA hAmb
  have g := spo_nu_good hA hAmb hβ hβ8 _ (spo_m_base hA hβ hβ8 a ((a / 4) ^ ((16 : ℝ) / 15))
    ((20 / a) ^ ((16 : ℝ) / 15)))
  rw [← spo_brk_smul]
  unfold FSData.nu
  refine spo_brk_mono hA hAmb.Z_pos.le g.1 fun q z _ => ⟨?_, ?_⟩
  · unfold fsBroadMass
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
    split_ifs with hb
    · exact mul_nonneg (mul_nonneg (hG.nonneg _ _) (spo_alpha_nonneg _ _)) hb.1.le
    · exact le_rfl
  unfold fsBroadMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hK : 0 ≤ Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
      (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) :=
    mul_nonneg (hG.nonneg _ _) (spo_Q_nonneg hβ.le _ _)
  have hα := spo_alpha_nonneg (Y.S q.1) j
  split_ifs with hb
  swap
  · rw [mul_zero]
    exact Finset.sum_nonneg fun i _ => by
      split_ifs; exacts [mul_nonneg hK (spo_W_nonneg _ _ _), le_rfl]
  obtain ⟨hE, hb2⟩ := hb
  have ha' : IsBroad (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a j :=
    ⟨hE, le_trans (mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg _)) hb2⟩
  have hann := (broad_annulus (Y.S q.1) hβ hβ8 ha ha1 ha').1
  have hsp := (rowRadius_spec (Y.S q.1) hβ hβ8 hE).2.2.1
  calc a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) / 5 *
        (Y.G q.2 j * scatAlpha (Y.S q.1) j * fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j)
      ≤ a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) / 5 *
        (Y.G q.2 j * scatAlpha (Y.S q.1) j * (5 * fsQ Y.beta (Y.b₀ q.1.2 + z)
          (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp
          (mul_nonneg (hG.nonneg _ _) hα)) (by positivity)
    _ = Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
          (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatAlpha (Y.S q.1) j *
        (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)) := by ring
    _ ≤ Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
          (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatAlpha (Y.S q.1) j *
        ∑ k ∈ Finset.univ.filter (fun k =>
          (a / 4) ^ ((16 : ℝ) / 15) * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
            ‖siteVec Y.N j - siteVec Y.N k‖ ∧
          ‖siteVec Y.N j - siteVec Y.N k‖ ≤
            (20 / a) ^ ((16 : ℝ) / 15) * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j),
          scatP (Y.S q.1) j k := mul_le_mul_of_nonneg_left hann (mul_nonneg hK hα)
    _ = ∑ k ∈ Finset.univ.filter (fun k =>
          (a / 4) ^ ((16 : ℝ) / 15) * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
            ‖siteVec Y.N j - siteVec Y.N k‖ ∧
          ‖siteVec Y.N j - siteVec Y.N k‖ ≤
            (20 / a) ^ ((16 : ℝ) / 15) * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j),
          Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
            (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatW (Y.S q.1) j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [spo_W_eq]; ring
    _ ≤ _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : (a / 4) ^ ((16 : ℝ) / 15) * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
            ‖siteVec Y.N j - siteVec Y.N i‖ ∧
          ‖siteVec Y.N j - siteVec Y.N i‖ ≤
            (20 / a) ^ ((16 : ℝ) / 15) * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j
        · have h' : 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
              spatialPortions_base Y a ((a / 4) ^ ((16 : ℝ) / 15)) ((20 / a) ^ ((16 : ℝ) / 15))
                q.1 z j i := ⟨hE, ha', hi⟩
          rw [ite_eq_left hi, ite_eq_left h']
        · rw [ite_eq_right hi]
          split_ifs; exacts [mul_nonneg hK (spo_W_nonneg _ _ _), le_rfl]

/-- (44.15) [eq:FS14]–(44.17) [eq:FS16] for one pair `(j, i)` of `𝒥(a)` in `[σ₀R_j, AR_j]`
with `P_i`-mass below `θp₁/4` on the forward portion: the pair is charged to a small forward
portion of `j`, to the rejected links of (44.15) [eq:FS14] or to strong links. -/
private theorem spo_bad_term (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    {a σ₀ A b₁ p₁ A₁ θ : ℝ} (hσ₀ : 0 < σ₀) (hp₁ : 0 < p₁) (hθ : 0 < θ)
    (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j i : Site Y.N)
    (selU selF : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (selN : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Site Y.N → Prop)
    (selS : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (hU : selU q.1 z j i → spatialPortions_bad Y a σ₀ A b₁ A₁ (θ * p₁ / 4) q.1 z j i)
    (hF : spatialPortions_ffwd Y a σ₀ A b₁ A₁ p₁ q.1 z j i → selF q.1 z j i)
    (hN : ∀ l, spatialPortions_near Y a b₁ A₁ σ₀ A θ q.1 z j i l → selN q.1 z j i l)
    (hS : ∀ l, spatialPortions_strong Y a b₁ A₁ (1 / 2) q.1 z j l → selS q.1 z j l) :
    (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selU q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) ≤
    (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selF q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) +
    2 / p₁ * ∑ l, ((if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selN q.1 z j i l then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l else 0) +
      (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selS q.1 z j l then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l else 0)) := by
  set S := Y.S q.1 with hSd
  set b := Y.b₀ q.1.2 + z with hbd
  set R := rowRadius S Y.beta b j with hRd
  set KK := Y.G q.2 j * fsQ Y.beta b R with hKK
  have hG := spo_spread hA hAmb
  have hT := hA.symm q.1
  have hK0 : 0 ≤ KK := mul_nonneg (hG.nonneg _ _) (spo_Q_nonneg hβ.le _ _)
  have hRp : 0 < R := spo_rowRadius_pos S Y.beta b j
  have hP0 := spo_P_nonneg S
  have hα0 := spo_alpha_nonneg S j
  have hKW : 0 ≤ KK * scatW S j i := mul_nonneg hK0 (spo_W_nonneg S j i)
  have hT0 : ∀ l, 0 ≤ KK * scatAlpha S j * scatP S j i * scatP S j l := fun l =>
    mul_nonneg (mul_nonneg (mul_nonneg hK0 hα0) (hP0 j i)) (hP0 j l)
  have hsum0 : 0 ≤ ∑ l, ((if 0 < fsE S Y.beta b j ∧
      selN q.1 z j i l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0) +
      (if 0 < fsE S Y.beta b j ∧ selS q.1 z j l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0)) :=
    Finset.sum_nonneg fun l _ => add_nonneg (by split_ifs; exacts [hT0 l, le_rfl])
      (by split_ifs; exacts [hT0 l, le_rfl])
  have hFs : 0 ≤ (if 0 < fsE S Y.beta b j ∧ selF q.1 z j i
      then KK * scatW S j i else 0) := by
    split_ifs; exacts [hKW, le_rfl]
  have hX : 0 ≤ 2 / p₁ * ∑ l, ((if 0 < fsE S Y.beta b j ∧
      selN q.1 z j i l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0) +
      (if 0 < fsE S Y.beta b j ∧ selS q.1 z j l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0)) := mul_nonneg (by positivity) hsum0
  by_cases hsel : 0 < fsE S Y.beta b j ∧ selU q.1 z j i
  swap
  · rw [ite_eq_right hsel]; linarith
  rw [ite_eq_left hsel]
  obtain ⟨hE, hu⟩ := hsel
  obtain ⟨hw, hlo, hhi, hsmall⟩ := hU hu
  by_cases hfwd : ∑ l ∈ spatialPortions_fwd Y b₁ A₁ q.1 z j i, scatP S j l < p₁
  · have h' : 0 < fsE S Y.beta b j ∧ selF q.1 z j i := ⟨hE, hF ⟨hw, hlo, hhi, hfwd⟩⟩
    rw [ite_eq_left h']; linarith
  push Not at hfwd
  set por := spatialPortions_fwd Y b₁ A₁ q.1 z j i with hpord
  have hr : 0 < ‖siteVec Y.N j - siteVec Y.N i‖ := lt_of_lt_of_le (by positivity) hlo
  have hgeo : ∀ l ∈ por, b₁ * R ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * R ∧
      b₁ * R + σ₀ * R ≤ ‖siteVec Y.N i - siteVec Y.N l‖ := fun l hl => by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hl).2
    obtain ⟨g1, g2⟩ := spo_geo hr h1
    exact ⟨g1, h2, by linarith⟩
  set ρ := ∑ l ∈ por, (if wH (scatW S) i l < θ * wH (scatW S) j l ∨ 1 / 2 ≤ wH (scatW S) j l
    then scatP S j l else 0) with hρd
  by_cases hρ : p₁ / 2 ≤ ρ
  · have hW : scatW S j i = scatAlpha S j * scatP S j i := spo_W_eq S j i
    have h1 : KK * scatW S j i ≤ 2 / p₁ * (KK * scatW S j i * ρ) := by
      rw [show 2 / p₁ * (KK * scatW S j i * ρ) = KK * scatW S j i * (2 / p₁ * ρ) by ring]
      refine le_mul_of_one_le_right hKW ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hp₁]; linarith
    have h2 : KK * scatW S j i * ρ ≤ ∑ l, ((if 0 < fsE S Y.beta b j ∧
        selN q.1 z j i l then
        KK * scatAlpha S j * scatP S j i * scatP S j l else 0) +
        (if 0 < fsE S Y.beta b j ∧ selS q.1 z j l then
        KK * scatAlpha S j * scatP S j i * scatP S j l else 0)) := by
      rw [hρd, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ por) fun l _ _ => add_nonneg (by split_ifs; exacts [hT0 l, le_rfl])
          (by split_ifs; exacts [hT0 l, le_rfl]))
      obtain ⟨g1, g2, g3⟩ := hgeo l hl
      split_ifs with hrej hn hs hs
      · rw [hW]; linarith [hT0 l]
      · rw [hW]; linarith [hT0 l]
      · rw [hW]; linarith [hT0 l]
      · exfalso
        rcases hrej with hrej | hrej
        · exact hn ⟨hE, hN l ⟨hw, g1, g2, hlo, hhi, by linarith [mul_pos hσ₀ hRp], hrej⟩⟩
        · exact hs ⟨hE, hS l ⟨hw, g1, g2, hrej⟩⟩
      all_goals rw [mul_zero]; linarith [hT0 l]
    calc KK * scatW S j i ≤ 2 / p₁ * (KK * scatW S j i * ρ) := h1
      _ ≤ 2 / p₁ * _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by linarith
  · exfalso
    push Not at hρ
    have hsplit : ∑ l ∈ por, scatP S j l = ρ + ∑ l ∈ por,
        (if wH (scatW S) i l < θ * wH (scatW S) j l ∨ 1 / 2 ≤ wH (scatW S) j l then 0
          else scatP S j l) := by
      rw [hρd, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
    have hgood : p₁ / 2 ≤ ∑ l ∈ por,
        (if wH (scatW S) i l < θ * wH (scatW S) j l ∨ 1 / 2 ≤ wH (scatW S) j l then 0
          else scatP S j l) := by linarith
    have htr : θ / 2 * (p₁ / 2) ≤ ∑ l ∈ por, scatP S i l := by
      calc θ / 2 * (p₁ / 2) ≤ θ / 2 * ∑ l ∈ por,
            (if wH (scatW S) i l < θ * wH (scatW S) j l ∨ 1 / 2 ≤ wH (scatW S) j l then 0
              else scatP S j l) := mul_le_mul_of_nonneg_left hgood (by positivity)
        _ = ∑ l ∈ por, θ / 2 *
            (if wH (scatW S) i l < θ * wH (scatW S) j l ∨ 1 / 2 ≤ wH (scatW S) j l then 0
              else scatP S j l) := Finset.mul_sum _ _ _
        _ ≤ ∑ l ∈ por, scatP S i l := Finset.sum_le_sum fun l _ => by
            split_ifs with hrej
            · rw [mul_zero]; exact hP0 i l
            · push Not at hrej
              exact spo_P_transfer hT hθ.le i j l hrej.2 hrej.1
    linarith

/-- (44.15) [eq:FS14]–(44.17) [eq:FS16] at one step: the pairs of `𝒥(a)` in `[σ₀R_j, AR_j]`
with `P_i`-mass below `θp₁/4` on the forward portion have
`𝓕ν ≤ 𝓕ν(small forward portion) + (2/p₁)(𝓕μ(rejected links) + 𝓕ν(h_{jl} ≥ 1/2))`. -/
private theorem spo_bad_brk (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {a σ₀ A b₁ p₁ A₁ θ : ℝ} (hσ₀ : 0 < σ₀) (hp₁ : 0 < p₁)
    (hθ : 0 < θ) (selU selF : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (selN : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Site Y.N → Prop)
    (selS : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (mF : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selF w.1.1 w.2 j i})
    (mN : ∀ j i l, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selN w.1.1 w.2 j i l})
    (mS : ∀ j l, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selS w.1.1 w.2 j l})
    (hU : ∀ p z j i, selU p z j i → spatialPortions_bad Y a σ₀ A b₁ A₁ (θ * p₁ / 4) p z j i)
    (hF : ∀ p z j i, spatialPortions_ffwd Y a σ₀ A b₁ A₁ p₁ p z j i → selF p z j i)
    (hN : ∀ p z j i l, spatialPortions_near Y a b₁ A₁ σ₀ A θ p z j i l → selN p z j i l)
    (hS : ∀ p z j l, spatialPortions_strong Y a b₁ A₁ (1 / 2) p z j l → selS p z j l) :
    Y.nu selU ≤ Y.nu selF + 2 / p₁ * Y.mu selN + 2 / p₁ * Y.nu selS := by
  have hG := spo_spread hA hAmb
  have gF := spo_nu_good hA hAmb hβ hβ8 selF mF
  have gN := spo_mu_good hA hAmb hβ hβ8 selN mN
  have gS := spo_nu_good hA hAmb hβ hβ8 selS mS
  unfold FSData.nu FSData.mu
  refine spo_brk_le3c hA hAmb.Z_pos.le (2 / p₁) gF.1 gN.1 gS.1 fun q z _ => ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (hG.nonneg _ _) (spo_Q_nonneg hβ.le _ _))
        (spo_W_nonneg _ _ _)
    · exact le_rfl
  have hK : ∀ j, 0 ≤ Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
      (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) := fun j =>
    mul_nonneg (hG.nonneg _ _) (spo_Q_nonneg hβ.le _ _)
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => Finset.sum_le_sum
    fun i (_ : i ∈ Finset.univ) => spo_bad_term hA hAmb hβ hσ₀ hp₁ hθ q z j i
      selU selF selN selS (hU q.1 z j i) (hF q.1 z j i)
      (fun l => hN q.1 z j i l) (fun l => hS q.1 z j l)
  have h2 := spo_sum_l (Y.S q.1) _ hK (fun j => fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j)
    (fun j l => selS q.1 z j l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / p₁)
  linarith

end Steps

/-! ### The three portions around one centre -/

section Portions

/-- `0 ≤ Σ_j 1_{φ(j)} f(j)` for `f ≥ 0`. -/
private theorem spo_sum_ite_nonneg {ι : Type*} [Fintype ι] (φ : ι → Prop) [DecidablePred φ]
    (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j) : 0 ≤ ∑ j, (if φ j then f j else 0) :=
  Finset.sum_nonneg fun j _ => by split_ifs; exacts [hf j, le_rfl]

/-- The choice of one site per portion (§44.1.5 [step:FS5]): a portion `F` of `P`-mass
`≥ 2q` inside the annulus `[lo, hi]` around `c`, where the sites outside `gk` carry `P`-mass
`< q`, contains a site `w` whose ball of radius `t` carries `P`-mass `≥ p₀` on `gk`, when
`hi ≤ K₂ t/2` and `(2K₂ + 1)⁴ p₀ < q`. -/
private theorem spo_pick {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ l, 0 ≤ P l)
    (Xv : ι → EuclideanSpace ℝ (Fin 4)) (c : EuclideanSpace ℝ (Fin 4)) (gk : ι → Prop)
    [DecidablePred gk] {lo hi t q p₀ : ℝ} (ht : 0 < t) (K₂ : ℕ) (hK₂ : hi ≤ K₂ * (t / 2))
    (hp₀ : 0 ≤ p₀)
    (hT₂ : ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₂ : ℤ)) K₂).card : ℝ) * p₀ < q)
    (F : Finset ι) (hF : 2 * q ≤ ∑ l ∈ F, P l)
    (hFa : ∀ l ∈ F, lo ≤ ‖c - Xv l‖ ∧ ‖c - Xv l‖ ≤ hi)
    (hMk : ∑ k, (if (lo ≤ ‖c - Xv k‖ ∧ ‖c - Xv k‖ ≤ hi) ∧ ¬ gk k then P k else 0) < q) :
    ∃ w ∈ F, p₀ ≤ ∑ k ∈ Finset.univ.filter (fun k => ‖Xv k - Xv w‖ ≤ t ∧ gk k), P k := by
  classical
  by_contra hcon
  push Not at hcon
  set P' : ι → ℝ := fun k => if gk k then P k else 0 with hP'd
  have hP' : ∀ l, 0 ≤ P' l := fun l => by
    simp only [hP'd]; split_ifs; exacts [hP l, le_rfl]
  have hcell := spo_cells P' hP' Xv c (s := t / 2) (ρ := hi) (by positivity) hp₀ K₂ hK₂
    (fun w => w ∈ F) fun w hw => ⟨(hFa w hw).2, ?_⟩
  swap
  · refine lt_of_le_of_lt ?_ (hcon w hw)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases h1 : ‖Xv l - Xv w‖ < 2 * (t / 2)
    · rw [ite_eq_left h1]
      by_cases h2 : gk l
      · rw [ite_eq_left (show ‖Xv l - Xv w‖ ≤ t ∧ gk l from ⟨by linarith, h2⟩)]
        simp only [hP'd, h2, ↓reduceIte, le_refl]
      · simp only [hP'd, h2, ↓reduceIte]; split_ifs; exacts [hP l, le_rfl]
    · rw [ite_eq_right h1]; split_ifs; exacts [hP l, le_rfl]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hcell
  have hsplit : ∑ l ∈ F, P l = (∑ l ∈ F, P' l) + ∑ l ∈ F, (if gk l then 0 else P l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [hP'd]; split_ifs <;> ring
  have hbad : ∑ l ∈ F, (if gk l then 0 else P l) ≤
      ∑ k, (if (lo ≤ ‖c - Xv k‖ ∧ ‖c - Xv k‖ ≤ hi) ∧ ¬ gk k then P k else 0) := by
    refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ F) fun k _ _ => by split_ifs; exacts [hP k, le_rfl])
    by_cases h2 : gk l
    · rw [ite_eq_left h2]; split_ifs; exacts [hP l, le_rfl]
    · rw [ite_eq_right h2, ite_eq_left ⟨hFa l hl, h2⟩]
  linarith

/-- The projection `π(x) = (x − x_i)·u`, `u = (x_i − x_j)/r_{ij}`: `|π(x) − π(y)| ≤ ‖x − y‖`. -/
private theorem spo_proj_sub {xi xj x y : EuclideanSpace ℝ (Fin 4)} (hr : 0 < ‖xi - xj‖) :
    |inner ℝ (x - xi) (‖xi - xj‖⁻¹ • (xi - xj)) - inner ℝ (y - xi) (‖xi - xj‖⁻¹ • (xi - xj))| ≤
      ‖x - y‖ := by
  have hv : ‖‖xi - xj‖⁻¹ • (xi - xj)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  rw [← inner_sub_left, show x - xi - (y - xi) = x - y by abel]
  have := abs_real_inner_le_norm (x - y) (‖xi - xj‖⁻¹ • (xi - xj))
  rwa [hv, mul_one] at this

/-- `π(x_j) = −r_{ij}` for the projection of `spo_proj_sub`. -/
private theorem spo_proj_j {xi xj : EuclideanSpace ℝ (Fin 4)} (hr : 0 < ‖xi - xj‖) :
    inner ℝ (xj - xi) (‖xi - xj‖⁻¹ • (xi - xj)) = -‖xi - xj‖ := by
  rw [real_inner_smul_right, show xj - xi = -(xi - xj) by abel, inner_neg_left,
    real_inner_self_eq_norm_sq]
  field_simp

/-- The forward portion of `(j, i)` in terms of the projection of `spo_proj_sub`:
`(x − x_j)·(x_j − x_i)/r_{ij} ≥ t` gives `π(x) ≤ −t − r_{ij}`. -/
private theorem spo_proj_fwd {xi xj x : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (hr : 0 < ‖xi - xj‖)
    (h : t ≤ inner ℝ (x - xj) (‖xj - xi‖⁻¹ • (xj - xi))) :
    inner ℝ (x - xi) (‖xi - xj‖⁻¹ • (xi - xj)) ≤ -t - ‖xi - xj‖ := by
  have e1 : ‖xj - xi‖⁻¹ • (xj - xi) = -(‖xi - xj‖⁻¹ • (xi - xj)) := by
    rw [norm_sub_rev, ← smul_neg, neg_sub]
  rw [e1, inner_neg_right] at h
  have e2 : inner ℝ (x - xi) (‖xi - xj‖⁻¹ • (xi - xj)) =
      inner ℝ (x - xj) (‖xi - xj‖⁻¹ • (xi - xj)) +
        inner ℝ (xj - xi) (‖xi - xj‖⁻¹ • (xi - xj)) := by
    rw [← inner_add_left]; congr 1; abel
  rw [e2, spo_proj_j hr]
  linarith

/-- §44.1.5 [step:FS5] for one centre `i`: a kept pair `(j, i)` whose ball `B(X_j, σ'R_i/8)`
carries `P_i`-mass `≥ p₂`, a centroid at most `mR_i` and the sites outside `gk` in
`[s₀R_i, AR_i]` of `P_i`-mass `< q` give three sites `w_b` at distance `[s₀R_i, AR_i]`,
pairwise `≥ s₀R_i` apart, each with `P_i`-mass `≥ p₀` of `gk` within `s₀R_i/8`. -/
private theorem spo_core {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ l, 0 ≤ P l)
    (hP1 : ∑ l, P l ≤ 1) (Xv : ι → EuclideanSpace ℝ (Fin 4)) (i j : ι) (gk : ι → Prop)
    [DecidablePred gk] {Ri Rj σ b₁ K A' A₁ σ' p₂ m A₃ s₀ A pr q p₀ γ : ℝ} (K₂ : ℕ)
    (hRi : 0 < Ri) (hRj : 0 < Rj) (hRji : Rj ≤ K * Ri) (hRij : Ri ≤ K * Rj)
    (hσ' : 0 < σ') (hσ'σ : σ' * K ≤ σ) (hσ'b : σ' * K ≤ b₁) (hσ'1 : σ' ≤ 1)
    (hA₁ : 0 ≤ A₁) (hA'0 : 0 ≤ A') (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1) (hm : m = 7 / 16 * p₂ * σ')
    (hA₃ : 1 ≤ A₃) (hA₃m : 24 / m ≤ Real.sqrt A₃) (hs₀ : s₀ = m / 4)
    (hA1 : A' * K + 1 ≤ A) (hA2 : (A' + A₁) * K ≤ A) (hA3 : A₃ ≤ A)
    (hqp : 2 * q ≤ p₂) (hqr : 2 * q ≤ pr) (hq3 : 2 * q ≤ m / (2 * A₃))
    (hK₂ : A * Ri ≤ K₂ * (s₀ * Ri / 8 / 2)) (hp₀ : 0 ≤ p₀)
    (hT₂ : ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₂ : ℤ)) K₂).card : ℝ) * p₀ < q)
    (hγ : γ ≤ 1 / 2) (hlo : σ * Rj ≤ ‖Xv j - Xv i‖) (hhi : ‖Xv j - Xv i‖ ≤ A' * Rj)
    (hfwd : pr ≤ ∑ l ∈ Finset.univ.filter (fun l => b₁ * Rj ≤
      inner ℝ (Xv l - Xv j) (‖Xv j - Xv i‖⁻¹ • (Xv j - Xv i)) ∧ ‖Xv j - Xv l‖ ≤ A₁ * Rj), P l)
    (hnear : p₂ ≤ ∑ l ∈ Finset.univ.filter (fun l => ‖Xv l - Xv j‖ < 2 * (σ' * Ri / 16)), P l)
    (hmom : ∑ l, P l * (‖Xv i - Xv l‖ / Ri) ^ (2 - γ) ≤ 6)
    (hcent : ‖∑ l, P l • (Xv l - Xv i)‖ ≤ m * Ri)
    (hMk : ∑ k, (if (s₀ * Ri ≤ ‖Xv i - Xv k‖ ∧ ‖Xv i - Xv k‖ ≤ A * Ri) ∧ ¬ gk k then P k
      else 0) < q) :
    ∃ w : Fin 3 → ι, ∀ b, s₀ * Ri ≤ ‖Xv i - Xv (w b)‖ ∧ ‖Xv i - Xv (w b)‖ ≤ A * Ri ∧
      (∀ b', b ≠ b' → s₀ * Ri ≤ ‖Xv (w b) - Xv (w b')‖) ∧
      p₀ ≤ ∑ k ∈ Finset.univ.filter (fun k => ‖Xv k - Xv (w b)‖ ≤ s₀ * Ri / 8 ∧ gk k), P k := by
  classical
  have hm0 : 0 < m := by rw [hm]; positivity
  have hs₀0 : 0 < s₀ := by rw [hs₀]; positivity
  have hs₀R : s₀ * Ri ≤ 7 / 64 * (σ' * Ri) := by
    have h1 := mul_le_mul_of_nonneg_right hp₂1 (mul_pos hσ' hRi).le
    rw [hs₀, hm]; linarith
  have hσ'R : σ' * Ri ≤ Ri := by
    have := mul_le_mul_of_nonneg_right hσ'1 hRi.le; linarith
  have hσ'R0 : 0 < σ' * Ri := mul_pos hσ' hRi
  have hA1R : (A' * K + 1) * Ri ≤ A * Ri := mul_le_mul_of_nonneg_right hA1 hRi.le
  have hσ'Ri : σ' * Ri ≤ σ * Rj := by
    calc σ' * Ri ≤ σ' * (K * Rj) := mul_le_mul_of_nonneg_left hRij hσ'.le
      _ = σ' * K * Rj := by ring
      _ ≤ σ * Rj := mul_le_mul_of_nonneg_right hσ'σ hRj.le
  have hb₁Ri : σ' * Ri ≤ b₁ * Rj := by
    calc σ' * Ri ≤ σ' * (K * Rj) := mul_le_mul_of_nonneg_left hRij hσ'.le
      _ = σ' * K * Rj := by ring
      _ ≤ b₁ * Rj := mul_le_mul_of_nonneg_right hσ'b hRj.le
  set r := ‖Xv i - Xv j‖ with hrd
  have hrr : ‖Xv j - Xv i‖ = r := norm_sub_rev _ _
  rw [hrr] at hlo hhi
  have hr : σ' * Ri ≤ r := hσ'Ri.trans hlo
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrA : r ≤ A' * K * Ri := by
    calc r ≤ A' * Rj := hhi
      _ ≤ A' * (K * Ri) := mul_le_mul_of_nonneg_left hRji hA'0
      _ = A' * K * Ri := by ring
  set u := ‖Xv i - Xv j‖⁻¹ • (Xv i - Xv j) with hud
  have hπ : ∀ x y, |inner ℝ (Xv x - Xv i) u - inner ℝ (Xv y - Xv i) u| ≤ ‖Xv x - Xv y‖ :=
    fun x y => spo_proj_sub hr0
  have hπj : inner ℝ (Xv j - Xv i) u = -r := spo_proj_j hr0
  have hπi : ∀ x, |inner ℝ (Xv x - Xv i) u| ≤ ‖Xv i - Xv x‖ := fun x => by
    have := hπ x i
    rwa [sub_self, inner_zero_left, sub_zero, norm_sub_rev] at this
  -- the three portions
  set F₁ := Finset.univ.filter (fun l => ‖Xv l - Xv j‖ < 2 * (σ' * Ri / 16)) with hF₁
  set F₂ := Finset.univ.filter (fun l => b₁ * Rj ≤
      inner ℝ (Xv l - Xv j) (‖Xv j - Xv i‖⁻¹ • (Xv j - Xv i)) ∧ ‖Xv j - Xv l‖ ≤ A₁ * Rj)
    with hF₂
  have hσi : σ' * Ri ≤ ‖Xv i - Xv j‖ := hr
  have h3 := spo_fwd_core P hP hP1 Xv i j hRi hσ' hγ hA₃ hm hm0 hA₃m hmom hcent hσi hnear
  set F₃ := Finset.univ.filter (fun l => m / 4 * Ri ≤ inner ℝ (Xv l - Xv i) u ∧
      ‖Xv i - Xv l‖ ≤ A₃ * Ri) with hF₃
  -- projections on the portions
  have p1 : ∀ x ∈ F₁, -r - σ' * Ri / 8 < inner ℝ (Xv x - Xv i) u ∧
      inner ℝ (Xv x - Xv i) u < -r + σ' * Ri / 8 ∧ ‖Xv j - Xv x‖ < σ' * Ri / 8 := fun x hx => by
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := abs_le.1 (hπ x j)
    rw [hπj] at h2
    rw [norm_sub_rev]
    refine ⟨by linarith, by linarith, by linarith⟩
  have p2 : ∀ x ∈ F₂, inner ℝ (Xv x - Xv i) u ≤ -(b₁ * Rj) - r ∧
      ‖Xv j - Xv x‖ ≤ A₁ * Rj := fun x hx => by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨spo_proj_fwd hr0 h1, h2⟩
  have p3 : ∀ x ∈ F₃, s₀ * Ri ≤ inner ℝ (Xv x - Xv i) u ∧ ‖Xv i - Xv x‖ ≤ A₃ * Ri :=
    fun x hx => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
      exact ⟨by rw [hs₀]; exact h1, h2⟩
  -- the annulus
  have a1 : ∀ x ∈ F₁, s₀ * Ri ≤ ‖Xv i - Xv x‖ ∧ ‖Xv i - Xv x‖ ≤ A * Ri := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := p1 x hx
    have h4 := abs_le.1 (hπi x)
    have h5 : ‖Xv i - Xv x‖ ≤ ‖Xv i - Xv j‖ + ‖Xv j - Xv x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact ⟨by linarith, by linarith⟩
  have a2 : ∀ x ∈ F₂, s₀ * Ri ≤ ‖Xv i - Xv x‖ ∧ ‖Xv i - Xv x‖ ≤ A * Ri := fun x hx => by
    obtain ⟨h1, h2⟩ := p2 x hx
    have h4 := abs_le.1 (hπi x)
    have h5 : ‖Xv i - Xv x‖ ≤ ‖Xv i - Xv j‖ + ‖Xv j - Xv x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h6 : (A' + A₁) * Rj ≤ (A' + A₁) * (K * Ri) :=
      mul_le_mul_of_nonneg_left hRji (by linarith)
    have h7 : (A' + A₁) * K * Ri ≤ A * Ri := mul_le_mul_of_nonneg_right hA2 hRi.le
    exact ⟨by linarith, by linarith⟩
  have a3 : ∀ x ∈ F₃, s₀ * Ri ≤ ‖Xv i - Xv x‖ ∧ ‖Xv i - Xv x‖ ≤ A * Ri := fun x hx => by
    obtain ⟨h1, h2⟩ := p3 x hx
    have h4 := abs_le.1 (hπi x)
    exact ⟨by linarith, h2.trans (mul_le_mul_of_nonneg_right hA3 hRi.le)⟩
  -- the separations
  have s12 : ∀ x ∈ F₁, ∀ y ∈ F₂, s₀ * Ri ≤ ‖Xv x - Xv y‖ := fun x hx y hy => by
    obtain ⟨h1, -, -⟩ := p1 x hx
    obtain ⟨h2, -⟩ := p2 y hy
    have h3 := abs_le.1 (hπ x y)
    linarith
  have s13 : ∀ x ∈ F₁, ∀ y ∈ F₃, s₀ * Ri ≤ ‖Xv x - Xv y‖ := fun x hx y hy => by
    obtain ⟨-, h1, -⟩ := p1 x hx
    obtain ⟨h2, -⟩ := p3 y hy
    have h3 := abs_le.1 (hπ x y)
    linarith
  have s23 : ∀ x ∈ F₂, ∀ y ∈ F₃, s₀ * Ri ≤ ‖Xv x - Xv y‖ := fun x hx y hy => by
    obtain ⟨h1, -⟩ := p2 x hx
    obtain ⟨h2, -⟩ := p3 y hy
    have h3 := abs_le.1 (hπ x y)
    linarith
  -- the choice of the sites
  have hpick : ∀ F : Finset ι, 2 * q ≤ ∑ l ∈ F, P l →
      (∀ l ∈ F, s₀ * Ri ≤ ‖Xv i - Xv l‖ ∧ ‖Xv i - Xv l‖ ≤ A * Ri) →
      ∃ w ∈ F, p₀ ≤ ∑ k ∈ Finset.univ.filter (fun k => ‖Xv k - Xv w‖ ≤ s₀ * Ri / 8 ∧ gk k),
        P k := fun F hF hFa =>
    spo_pick P hP Xv (Xv i) gk (by positivity) K₂ hK₂ hp₀ hT₂ F hF hFa hMk
  obtain ⟨w₁, hw₁, hp₁⟩ := hpick F₁ (hqp.trans hnear) a1
  obtain ⟨w₂, hw₂, hp₂'⟩ := hpick F₂ (hqr.trans hfwd) a2
  obtain ⟨w₃, hw₃, hp₃⟩ := hpick F₃ (hq3.trans h3) a3
  refine ⟨![w₁, w₂, w₃], fun b => ?_⟩
  fin_cases b
  · refine ⟨(a1 w₁ hw₁).1, (a1 w₁ hw₁).2, fun b' hb' => ?_, hp₁⟩
    fin_cases b'
    · exact absurd rfl hb'
    · exact s12 w₁ hw₁ w₂ hw₂
    · exact s13 w₁ hw₁ w₃ hw₃
  · refine ⟨(a2 w₂ hw₂).1, (a2 w₂ hw₂).2, fun b' hb' => ?_, hp₂'⟩
    fin_cases b'
    · rw [norm_sub_rev]; exact s12 w₁ hw₁ w₂ hw₂
    · exact absurd rfl hb'
    · exact s23 w₂ hw₂ w₃ hw₃
  · refine ⟨(a3 w₃ hw₃).1, (a3 w₃ hw₃).2, fun b' hb' => ?_, hp₃⟩
    fin_cases b'
    · rw [norm_sub_rev]; exact s13 w₁ hw₁ w₃ hw₃
    · rw [norm_sub_rev]; exact s23 w₂ hw₂ w₃ hw₃
    · exact absurd rfl hb'

end Portions

/-! ### One step: the reversal and the new centres -/

section Centres

open scoped Classical

variable {Y : FSData}

/-- The reversal of §44.1.5 [step:FS5]: on the kept pairs `(j, i)`, `G_j ≤ 16G_i` (§44.1.2),
`Q(R_j) ≤ K E_i ≤ 5K Q(R_i)` and `W_{ji} = W_{ij}`, so `ν(kept)/(80K) ≤ ν(reversed)`. -/
private theorem spo_rev (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {σ₀ A c C₁ b₁ A₁ pr a K : ℝ} (hA1 : 1 ≤ A) (hc : 0 < c)
    (hK : 1 ≤ K)
    (hrow : ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b R : ℝ) (i : Site N),
      0 < β → β ≤ Real.log 2 / 8 → 0 < R → fsE S β b i ≤ C₁ * fsQ β b R →
      c ≤ rowQR (scatW S) R i →
      IsBroad S β b a i ∧ R ≤ K * rowRadius S β b i ∧ rowRadius S β b i ≤ K * R ∧
        fsQ β b R ≤ K * fsE S β b i)
    (hhA : Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3)
    (sel sel' : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (m' : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | sel' w.1.1 w.2 j i})
    (hs : ∀ p z j i, sel p z j i →
      sel' p z i j ∧ spatialPortions_good Y σ₀ A c C₁ b₁ A₁ pr p z j i) :
    1 / (80 * K) * Y.nu sel ≤ Y.nu sel' := by
  have hG := spo_spread hA hAmb
  have g := spo_nu_good hA hAmb hβ hβ8 sel' m'
  unfold FSData.nu
  rw [← spo_brk_smul]
  refine spo_brk_mono hA hAmb.Z_pos.le g.1 fun q z hz => ⟨?_, ?_⟩
  · refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg (hG.nonneg _ _) (spo_Q_nonneg hβ.le _ _))
        (spo_W_nonneg _ _ _)
    · exact le_rfl
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => spo_ite_le (mul_nonneg (mul_nonneg (hG.nonneg _ _)
    (spo_Q_nonneg hβ.le _ _)) (spo_W_nonneg _ _ _)) fun hP => ?_
  obtain ⟨hEj, hsl⟩ := hP
  obtain ⟨hsw, hwin, hlo, hhi, ⟨hU1, hU2, hU3⟩, -⟩ := hs _ _ _ _ hsl
  have hRj := spo_rowRadius_pos (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j
  have hQj := spo_Q_pos hβ (Y.b₀ q.1.2 + z) hRj
  have hEi : 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i :=
    lt_of_lt_of_le (mul_pos hc hQj) hU1
  have hr := (hrow Y.N (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) _ i hβ hβ8 hRj hU2 hU3).2.2.2
  have hsp := (rowRadius_spec (Y.S q.1) hβ hβ8 hEi).2.2.1
  have hw16 : |Real.logb 2 (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) -
      (Y.b₀ q.1.2 + z)| ≤ 16 * Y.h ^ 2 := le_trans hwin (by have := sq_nonneg Y.h; linarith)
  have harn := spo_harnack hA hAmb hA1 hhA q.1 q.2 hz hw16 hhi
  refine ⟨⟨hEi, hsw⟩, ?_⟩
  rw [spo_W_symm (hA.symm q.1) j i]
  have hGi := hG.nonneg q.2 i
  have hGj := hG.nonneg q.2 j
  have hQi := spo_Q_nonneg hβ.le (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i)
  have hW := spo_W_nonneg (Y.S q.1) i j
  have key : Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
        (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) ≤
      80 * K * (Y.G q.2 i * fsQ Y.beta (Y.b₀ q.1.2 + z)
        (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i)) := by
    calc _ ≤ (16 * Y.G q.2 i) * (K * (5 * fsQ Y.beta (Y.b₀ q.1.2 + z)
          (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i))) :=
          mul_le_mul harn (hr.trans (mul_le_mul_of_nonneg_left hsp (by linarith))) hQj.le
            (by linarith)
      _ = _ := by ring
  calc 1 / (80 * K) * (Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
        (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatW (Y.S q.1) i j)
      ≤ 1 / (80 * K) * (80 * K * (Y.G q.2 i * fsQ Y.beta (Y.b₀ q.1.2 + z)
        (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i)) * scatW (Y.S q.1) i j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key hW) (by positivity)
    _ = _ := by field_simp

/-- §44.1.5 [step:FS5] for one new centre `i` with `E_i > 0`: the reversed kept pairs `(i, j)`
are charged to the selection of the three portions, to the cells with small mass, to a large
centroid, or to the targets outside `𝒰(R_i)` and the strong links. -/
private theorem spo_row (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8)
    {σ A' c' C₁' b₁ A₁ pr a K σ' p₂ m A₃ s₀ A c C₁ q p₀ : ℝ} {K₁ K₂ : ℕ}
    (hA₁ : 0 ≤ A₁) (hA'0 : 0 ≤ A') (hK : 1 ≤ K)
    (hrow : ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b R : ℝ) (i : Site N),
      0 < β → β ≤ Real.log 2 / 8 → 0 < R → fsE S β b i ≤ C₁' * fsQ β b R →
      c' ≤ rowQR (scatW S) R i →
      IsBroad S β b a i ∧ R ≤ K * rowRadius S β b i ∧ rowRadius S β b i ≤ K * R ∧
        fsQ β b R ≤ K * fsE S β b i)
    (hKh : Real.logb 2 K ≤ Y.h ^ 2)
    (hσ' : 0 < σ') (hσ'σ : σ' * K ≤ σ) (hσ'b : σ' * K ≤ b₁) (hσ'1 : σ' ≤ 1)
    (hK₁ : A' * K ≤ K₁ * (σ' / 16))
    (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1) (hm : m = 7 / 16 * p₂ * σ') (hA₃ : 1 ≤ A₃)
    (hA₃m : 24 / m ≤ Real.sqrt A₃) (hs₀ : s₀ = m / 4)
    (hA1 : A' * K + 1 ≤ A) (hA2 : (A' + A₁) * K ≤ A) (hA3 : A₃ ≤ A)
    (hq : 0 < q) (hqp : 2 * q ≤ p₂) (hqr : 2 * q ≤ pr) (hq3 : 2 * q ≤ m / (2 * A₃))
    (hK₂ : A ≤ K₂ * (s₀ / 8 / 2)) (hp₀ : 0 ≤ p₀)
    (hT₂ : ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₂ : ℤ)) K₂).card : ℝ) * p₀ < q)
    (w : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (i : Site Y.N)
    (selG selT selTr selC selU selS : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (hG' : ∀ j, selG w.1 z i j → spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr w.1 z j i)
    (hT : ∀ j, spatialPortions_sel Y a s₀ A p₀ c C₁ w.1 z i j → selT w.1 z i j)
    (hTr : ∀ j, selTr w.1 z i j)
    (hC : ∀ j, spatialPortions_cent Y a m w.1 z i j → selC w.1 z i j)
    (hU : ∀ k, spatialPortions_unif Y a s₀ A c C₁ w.1 z i k → selU w.1 z i k)
    (hS : ∀ k, spatialPortions_strong Y a s₀ A (1 / 2) w.1 z i k → selS w.1 z i k) :
    (∑ j, if 0 < fsE (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i ∧ selG w.1 z i j then
      Y.G w.2 i * fsQ Y.beta (Y.b₀ w.1.2 + z) (rowRadius (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i) *
        scatW (Y.S w.1) i j else 0) ≤
    (∑ j, if 0 < fsE (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i ∧ selT w.1 z i j then
      Y.G w.2 i * fsQ Y.beta (Y.b₀ w.1.2 + z) (rowRadius (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i) *
        scatW (Y.S w.1) i j else 0) +
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₁ : ℤ)) K₁).card : ℝ) * p₂ *
    (∑ j, if 0 < fsE (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i ∧ selTr w.1 z i j then
      Y.G w.2 i * fsQ Y.beta (Y.b₀ w.1.2 + z) (rowRadius (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i) *
        scatW (Y.S w.1) i j else 0) +
    (∑ j, if 0 < fsE (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i ∧ selC w.1 z i j then
      Y.G w.2 i * fsQ Y.beta (Y.b₀ w.1.2 + z) (rowRadius (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i) *
        scatW (Y.S w.1) i j else 0) +
    1 / q * (∑ j, if 0 < fsE (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i ∧ selU w.1 z i j then
      Y.G w.2 i * fsQ Y.beta (Y.b₀ w.1.2 + z) (rowRadius (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i) *
        scatW (Y.S w.1) i j else 0) +
    1 / q * (∑ j, if 0 < fsE (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i ∧ selS w.1 z i j then
      Y.G w.2 i * fsQ Y.beta (Y.b₀ w.1.2 + z) (rowRadius (Y.S w.1) Y.beta (Y.b₀ w.1.2 + z) i) *
        scatW (Y.S w.1) i j else 0) := by
  set S := Y.S w.1 with hSd
  set b := Y.b₀ w.1.2 + z with hbd
  set Ri := rowRadius S Y.beta b i with hRid
  set KK := Y.G w.2 i * fsQ Y.beta b Ri with hKK
  set T₁ := ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₁ : ℤ)) K₁).card : ℝ) with hT₁d
  have hGs := spo_spread hA hAmb
  have hK0 : 0 ≤ KK := mul_nonneg (hGs.nonneg _ _) (spo_Q_nonneg hβ.le _ _)
  have hKW : ∀ j, 0 ≤ KK * scatW S i j := fun j => mul_nonneg hK0 (spo_W_nonneg S i j)
  have hT₁0 : 0 ≤ T₁ := Nat.cast_nonneg _
  have hq1 : 0 ≤ 1 / q := by positivity
  have n1 := spo_sum_ite_nonneg (fun j => 0 < fsE S Y.beta b i ∧ selT w.1 z i j) _ hKW
  have n2 := spo_sum_ite_nonneg (fun j => 0 < fsE S Y.beta b i ∧ selTr w.1 z i j) _ hKW
  have n3 := spo_sum_ite_nonneg (fun j => 0 < fsE S Y.beta b i ∧ selC w.1 z i j) _ hKW
  have n4 := spo_sum_ite_nonneg (fun j => 0 < fsE S Y.beta b i ∧ selU w.1 z i j) _ hKW
  have n5 := spo_sum_ite_nonneg (fun j => 0 < fsE S Y.beta b i ∧ selS w.1 z i j) _ hKW
  have m2 := mul_nonneg (mul_nonneg hT₁0 hp₂.le) n2
  have m4 := mul_nonneg hq1 n4
  have m5 := mul_nonneg hq1 n5
  by_cases hE : 0 < fsE S Y.beta b i
  swap
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hE h.1]
    linarith
  have hall : ∑ j, KK * scatW S i j = KK * scatAlpha S i := by rw [← Finset.mul_sum]; rfl
  have hfull : ∀ (φ : Site Y.N → Prop) [DecidablePred φ], (∀ j, φ j) →
      ∑ j, (if 0 < fsE S Y.beta b i ∧ φ j then KK * scatW S i j else 0) = KK * scatAlpha S i :=
    fun φ _ h => by rw [← hall]; exact Finset.sum_congr rfl fun j _ => ite_eq_left ⟨hE, h j⟩
  have hTr' := hfull _ hTr
  have hLle : ∑ j, (if 0 < fsE S Y.beta b i ∧ selG w.1 z i j then KK * scatW S i j else 0) ≤
      KK * scatAlpha S i := by
    rw [← hall]
    exact Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, hKW j]
  by_cases hex : ∃ j, selG w.1 z i j
  swap
  · push Not at hex
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hex j h.2]
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  -- the facts from one kept pair
  have hfacts : ∀ j, selG w.1 z i j →
      0 < rowRadius S Y.beta b j ∧ IsBroad S Y.beta b a i ∧
        rowRadius S Y.beta b j ≤ K * Ri ∧ Ri ≤ K * rowRadius S Y.beta b j := fun j hj => by
    obtain ⟨-, -, -, ⟨-, hU2, hU3⟩, -⟩ := hG' j hj
    have hRj := spo_rowRadius_pos S Y.beta b j
    obtain ⟨h1, h2, h3, -⟩ := hrow Y.N S Y.beta b _ i hβ hβ8 hRj hU2 hU3
    exact ⟨hRj, h1, h2, h3⟩
  obtain ⟨hRj₀, hbri, hR1, hR2⟩ := hfacts j₀ hj₀
  have hRi : 0 < Ri := spo_rowRadius_pos S Y.beta b i
  have hlog1 : Real.logb 2 (rowRadius S Y.beta b j₀) ≤ Real.logb 2 K + Real.logb 2 Ri := by
    rw [← Real.logb_mul (by positivity : K ≠ 0) hRi.ne']
    exact Real.logb_le_logb_of_le one_lt_two hRj₀ hR1
  have hlog2 : Real.logb 2 Ri ≤ Real.logb 2 K + Real.logb 2 (rowRadius S Y.beta b j₀) := by
    rw [← Real.logb_mul (by positivity : K ≠ 0) hRj₀.ne']
    exact Real.logb_le_logb_of_le one_lt_two hRi hR2
  have hw₀ := (hG' j₀ hj₀).1
  have h13 : |Real.logb 2 Ri - b| ≤ 13 * Y.h ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hw₀
    rw [abs_le]; constructor <;> linarith
  have hwin : IsWindowRow S Y.beta b a Y.h i :=
    ⟨hbri, le_trans h13 (by have := sq_nonneg Y.h; linarith)⟩
  -- a large centroid
  by_cases hC0 : spatialPortions_cent Y a m w.1 z i i
  · have := hfull _ fun j => hC j hC0
    linarith
  have hcent : ‖∑ k, scatP S i k • (siteVec Y.N k - siteVec Y.N i)‖ ≤ m * Ri := by
    by_contra h; push Not at h; exact hC0 ⟨hwin, h⟩
  -- the targets outside `𝒰(R_i)` and the strong links
  by_cases hM : q ≤ ∑ k, (if (s₀ * Ri ≤ ‖siteVec Y.N i - siteVec Y.N k‖ ∧
      ‖siteVec Y.N i - siteVec Y.N k‖ ≤ A * Ri) ∧ ¬ (c * fsQ Y.beta b Ri ≤ fsE S Y.beta b k ∧
        fsE S Y.beta b k ≤ C₁ * fsQ Y.beta b Ri ∧ c ≤ rowQR (scatW S) Ri k ∧
        wH (scatW S) i k ≤ 1 / 2) then scatP S i k else 0)
  · have hα := spo_alpha_nonneg S i
    have h1 := mul_le_mul_of_nonneg_left hM (mul_nonneg hK0 hα)
    have h2 : KK * scatAlpha S i * ∑ k, (if (s₀ * Ri ≤ ‖siteVec Y.N i - siteVec Y.N k‖ ∧
        ‖siteVec Y.N i - siteVec Y.N k‖ ≤ A * Ri) ∧ ¬ (c * fsQ Y.beta b Ri ≤ fsE S Y.beta b k ∧
          fsE S Y.beta b k ≤ C₁ * fsQ Y.beta b Ri ∧ c ≤ rowQR (scatW S) Ri k ∧
          wH (scatW S) i k ≤ 1 / 2) then scatP S i k else 0) ≤
        (∑ j, if 0 < fsE S Y.beta b i ∧ selU w.1 z i j then KK * scatW S i j else 0) +
        (∑ j, if 0 < fsE S Y.beta b i ∧ selS w.1 z i j then KK * scatW S i j else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_ite, mul_zero, show KK * scatAlpha S i * scatP S i k = KK * scatW S i k by
        rw [spo_W_eq]; ring]
      refine spo_ite_or (hKW k) fun hk => ?_
      obtain ⟨⟨hlo, hhi⟩, hng⟩ := hk
      by_cases hU0 : spatialPortions_U Y c C₁ w.1 z Ri k
      · right
        refine ⟨hE, hS k ⟨hwin, hlo, hhi, ?_⟩⟩
        by_contra hh
        push Not at hh
        exact hng ⟨hU0.1, hU0.2.1, hU0.2.2, hh.le⟩
      · left
        exact ⟨hE, hU k ⟨hwin, hlo, hhi, hU0⟩⟩
    have h3 : KK * scatAlpha S i ≤ 1 / q *
        ((∑ j, if 0 < fsE S Y.beta b i ∧ selU w.1 z i j then KK * scatW S i j else 0) +
        (∑ j, if 0 < fsE S Y.beta b i ∧ selS w.1 z i j then KK * scatW S i j else 0)) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hq]; linarith
    linarith
  replace hM := lt_of_not_ge hM
  -- the cells of small mass
  have hsplit : (∑ j, if 0 < fsE S Y.beta b i ∧ selG w.1 z i j then KK * scatW S i j else 0) ≤
      (∑ j, if selG w.1 z i j ∧ ∑ k ∈ Finset.univ.filter (fun k =>
          ‖siteVec Y.N k - siteVec Y.N j‖ < 2 * (σ' * Ri / 16)), scatP S i k < p₂
        then KK * scatW S i j else 0) +
      (∑ j, if selG w.1 z i j ∧ ¬ ∑ k ∈ Finset.univ.filter (fun k =>
          ‖siteVec Y.N k - siteVec Y.N j‖ < 2 * (σ' * Ri / 16)), scatP S i k < p₂
        then KK * scatW S i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : 0 < fsE S Y.beta b i ∧ selG w.1 z i j
    · rw [ite_eq_left h1]
      by_cases h2 : ∑ k ∈ Finset.univ.filter (fun k =>
          ‖siteVec Y.N k - siteVec Y.N j‖ < 2 * (σ' * Ri / 16)), scatP S i k < p₂
      · rw [ite_eq_left ⟨h1.2, h2⟩, ite_eq_right fun h => h.2 h2]; linarith
      · rw [ite_eq_right fun h => h2 h.2, ite_eq_left ⟨h1.2, h2⟩]; linarith
    · rw [ite_eq_right h1]
      exact add_nonneg (by split_ifs; exacts [hKW j, le_rfl]) (by split_ifs; exacts [hKW j, le_rfl])
  have hcells : (∑ j, if selG w.1 z i j ∧ ∑ k ∈ Finset.univ.filter (fun k =>
          ‖siteVec Y.N k - siteVec Y.N j‖ < 2 * (σ' * Ri / 16)), scatP S i k < p₂
        then KK * scatW S i j else 0) ≤ T₁ * p₂ * (KK * scatAlpha S i) := by
    have hc := spo_cells (scatP S i) (spo_P_nonneg S i) (siteVec Y.N) (siteVec Y.N i)
      (s := σ' * Ri / 16) (ρ := A' * K * Ri) (by positivity) hp₂.le K₁
      (by have := mul_le_mul_of_nonneg_right hK₁ hRi.le; linarith)
      (fun j => selG w.1 z i j ∧ ∑ k ∈ Finset.univ.filter (fun k =>
          ‖siteVec Y.N k - siteVec Y.N j‖ < 2 * (σ' * Ri / 16)), scatP S i k < p₂)
      fun j hj => ⟨?_, hj.2⟩
    · rw [Finset.sum_filter] at hc
      calc _ = KK * scatAlpha S i * ∑ j, (if selG w.1 z i j ∧ ∑ k ∈ Finset.univ.filter
            (fun k => ‖siteVec Y.N k - siteVec Y.N j‖ < 2 * (σ' * Ri / 16)), scatP S i k < p₂
            then scatP S i j else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_ite, mul_zero, spo_W_eq]; ring_nf
        _ ≤ KK * scatAlpha S i * (T₁ * p₂) :=
            mul_le_mul_of_nonneg_left hc (mul_nonneg hK0 (spo_alpha_nonneg S i))
        _ = _ := by ring
    · obtain ⟨-, -, hhi, -, -⟩ := hG' j hj.1
      obtain ⟨-, -, hRj, -⟩ := hfacts j hj.1
      rw [norm_sub_rev]
      calc _ ≤ A' * rowRadius S Y.beta b j := hhi
        _ ≤ A' * (K * Ri) := mul_le_mul_of_nonneg_left hRj hA'0
        _ = A' * K * Ri := by ring
  -- the kept pairs with a cell of mass `≥ p₂` give the three portions
  have hrest : (∑ j, if selG w.1 z i j ∧ ¬ ∑ k ∈ Finset.univ.filter (fun k =>
          ‖siteVec Y.N k - siteVec Y.N j‖ < 2 * (σ' * Ri / 16)), scatP S i k < p₂
        then KK * scatW S i j else 0) ≤
      ∑ j, if 0 < fsE S Y.beta b i ∧ selT w.1 z i j then KK * scatW S i j else 0 := by
    by_cases hsel : spatialPortions_sel Y a s₀ A p₀ c C₁ w.1 z i i
    · rw [hfull _ fun j => hT j hsel, ← hall]
      exact Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, hKW j]
    · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => hsel ?_]
      · exact n1
      obtain ⟨hjG, hjL⟩ := hj
      obtain ⟨hlo, hhi, hfwd⟩ : _ ∧ _ ∧ _ := ⟨(hG' j hjG).2.1, (hG' j hjG).2.2.1,
        (hG' j hjG).2.2.2.2⟩
      obtain ⟨hRj, -, hRji, hRij⟩ := hfacts j hjG
      push Not at hjL
      refine ⟨hwin, h13, ?_⟩
      exact spo_core (scatP S i) (spo_P_nonneg S i) (spo_sumP_le S i) (siteVec Y.N) i j
        (fun k => c * fsQ Y.beta b Ri ≤ fsE S Y.beta b k ∧ fsE S Y.beta b k ≤ C₁ * fsQ Y.beta b Ri ∧
          c ≤ rowQR (scatW S) Ri k ∧ wH (scatW S) i k ≤ 1 / 2)
        (γ := Y.beta / Real.log 2) K₂ hRi hRj hRji hRij hσ' hσ'σ hσ'b hσ'1 hA₁ hA'0 hp₂ hp₂1
        hm hA₃ hA₃m hs₀ hA1 hA2 hA3 hqp hqr hq3
        (by have := mul_le_mul_of_nonneg_right hK₂ hRi.le; linarith) hp₀ hT₂
        (by rw [div_le_iff₀ (Real.log_pos one_lt_two)]; linarith)
        hlo hhi hfwd hjL (rowRadius_spec S hβ hβ8 hE).2.2.2 hcent hM
  rw [hTr']
  linarith

/-- §44.1.5 [step:FS5] at one step: `𝓕ν(reversed kept pairs) ≤ 𝓕ν(three portions)
+ (2K₁ + 1)⁴p₂ 𝓕ν₀ + 𝓕ν(large centroid) + q⁻¹(𝓕ν(i ∉ 𝒰(R_j)) + 𝓕ν(h_{ji} ≥ 1/2))`. -/
private theorem spo_swap_brk (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8)
    {σ A' c' C₁' b₁ A₁ pr a K σ' p₂ m A₃ s₀ A c C₁ q p₀ : ℝ} {K₁ K₂ : ℕ}
    (hA₁ : 0 ≤ A₁) (hA'0 : 0 ≤ A') (hK : 1 ≤ K)
    (hrow : ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b R : ℝ) (i : Site N),
      0 < β → β ≤ Real.log 2 / 8 → 0 < R → fsE S β b i ≤ C₁' * fsQ β b R →
      c' ≤ rowQR (scatW S) R i →
      IsBroad S β b a i ∧ R ≤ K * rowRadius S β b i ∧ rowRadius S β b i ≤ K * R ∧
        fsQ β b R ≤ K * fsE S β b i)
    (hKh : Real.logb 2 K ≤ Y.h ^ 2)
    (hσ' : 0 < σ') (hσ'σ : σ' * K ≤ σ) (hσ'b : σ' * K ≤ b₁) (hσ'1 : σ' ≤ 1)
    (hK₁ : A' * K ≤ K₁ * (σ' / 16))
    (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1) (hm : m = 7 / 16 * p₂ * σ') (hA₃ : 1 ≤ A₃)
    (hA₃m : 24 / m ≤ Real.sqrt A₃) (hs₀ : s₀ = m / 4)
    (hA1 : A' * K + 1 ≤ A) (hA2 : (A' + A₁) * K ≤ A) (hA3 : A₃ ≤ A)
    (hq : 0 < q) (hqp : 2 * q ≤ p₂) (hqr : 2 * q ≤ pr) (hq3 : 2 * q ≤ m / (2 * A₃))
    (hK₂ : A ≤ K₂ * (s₀ / 8 / 2)) (hp₀ : 0 ≤ p₀)
    (hT₂ : ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₂ : ℤ)) K₂).card : ℝ) * p₀ < q)
    (selG selT selTr selC selU selS : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (mT : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selT w.1.1 w.2 j i})
    (mTr : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selTr w.1.1 w.2 j i})
    (mC : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selC w.1.1 w.2 j i})
    (mU : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selU w.1.1 w.2 j i})
    (mS : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selS w.1.1 w.2 j i})
    (hG' : ∀ p z i j, selG p z i j → spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr p z j i)
    (hT : ∀ p z i j, spatialPortions_sel Y a s₀ A p₀ c C₁ p z i j → selT p z i j)
    (hTr : ∀ p z i j, selTr p z i j)
    (hC : ∀ p z i j, spatialPortions_cent Y a m p z i j → selC p z i j)
    (hU : ∀ p z i k, spatialPortions_unif Y a s₀ A c C₁ p z i k → selU p z i k)
    (hS : ∀ p z i k, spatialPortions_strong Y a s₀ A (1 / 2) p z i k → selS p z i k) :
    Y.nu selG ≤ Y.nu selT +
      ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₁ : ℤ)) K₁).card : ℝ) * p₂ *
        Y.nu selTr + Y.nu selC + 1 / q * Y.nu selU + 1 / q * Y.nu selS := by
  have hG := spo_spread hA hAmb
  have g1 := spo_nu_good hA hAmb hβ hβ8 selT mT
  have g2 := spo_nu_good hA hAmb hβ hβ8 selTr mTr
  have g3 := spo_nu_good hA hAmb hβ hβ8 selC mC
  have g4 := spo_nu_good hA hAmb hβ hβ8 selU mU
  have g5 := spo_nu_good hA hAmb hβ hβ8 selS mS
  unfold FSData.nu
  refine spo_brk_le5 hA hAmb.Z_pos.le _ (1 / q) g1.1 g2.1 g3.1 g4.1 g5.1
    fun w z _ => ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (hG.nonneg _ _) (spo_Q_nonneg hβ.le _ _))
        (spo_W_nonneg _ _ _)
    · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun i _ => spo_row hA hAmb hβ hβ8 hA₁ hA'0 hK hrow hKh hσ'
    hσ'σ hσ'b hσ'1 hK₁ hp₂ hp₂1 hm hA₃ hA₃m hs₀ hA1 hA2 hA3 hq hqp hqr hq3 hK₂ hp₀ hT₂ w z i
    selG selT selTr selC selU selS (fun j => hG' w.1 z i j) (fun j => hT w.1 z i j)
    (fun j => hTr w.1 z i j) (fun j => hC w.1 z i j) (fun k => hU w.1 z i k)
    (fun k => hS w.1 z i k)) (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

end Centres

section FS6

open scoped Classical

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- FS-6a, the three portions of §44.1.5 [step:FS5] from (44.14) [eq:FS13]–(44.17)
[eq:FS16]: eventually, central `ν₀`-mass `≥ c_m 𝓕` of rows `j ∈ 𝒥(a)` with
`|log₂ R_j − b_z| ≤ 13h²` that have three sites `w_b` at distance `[s₀R_j, AR_j]`, pairwise
`≥ s₀R_j` apart, each carrying `P_j`-mass `≥ p₀` of `k ∈ 𝒰(R_j)` with `h_jk ≤ 1/2` within
`s₀R_j/8`. -/
theorem spatial_portions (hc₀ : 0 < c₀) (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0)) :
    ∃ a s₀ A p₀ c C₁ cm : ℝ, 0 < a ∧ a < 1 ∧ 0 < s₀ ∧ s₀ ≤ 1 ∧ 1 ≤ A ∧ 0 < p₀ ∧ 0 < c ∧
      0 < C₁ ∧ 0 < cm ∧ ∀ᶠ j in atTop, cm * (X j).FF ≤ (X j).nu (fun p z j' _ =>
        IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
        |Real.logb 2 (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') -
          ((X j).b₀ p.2 + z)| ≤ 13 * (X j).h ^ 2 ∧
        ∃ w : Fin 3 → Site (X j).N, ∀ b,
          s₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
            ‖siteVec (X j).N j' - siteVec (X j).N (w b)‖ ∧
          ‖siteVec (X j).N j' - siteVec (X j).N (w b)‖ ≤
            A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
          (∀ b', b ≠ b' → s₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
            ‖siteVec (X j).N (w b) - siteVec (X j).N (w b')‖) ∧
          p₀ ≤ ∑ k ∈ Finset.univ.filter (fun k =>
              ‖siteVec (X j).N k - siteVec (X j).N (w b)‖ ≤
                s₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' / 8 ∧
              c * fsQ (X j).beta ((X j).b₀ p.2 + z)
                  (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') ≤
                fsE ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) k ∧
              fsE ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) k ≤ C₁ * fsQ (X j).beta
                ((X j).b₀ p.2 + z) (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') ∧
              c ≤ rowQR (scatW ((X j).S p))
                (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') k ∧
              wH (scatW ((X j).S p)) j' k ≤ 1 / 2),
            scatP ((X j).S p) j' k) := by
  classical
  -- the base pairs: broadness `a₀`, annulus `[σR_j, A'R_j]`, mass `p(a₀)`
  obtain ⟨a₀, ha₀d⟩ : ∃ a₀ : ℝ, a₀ = min c₀ (1 / 2) := ⟨_, rfl⟩
  have ha₀ : 0 < a₀ := by rw [ha₀d]; exact lt_min hc₀ (by norm_num)
  have ha₀1 : a₀ < 1 := by rw [ha₀d]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ha₀c : a₀ ≤ c₀ := by rw [ha₀d]; exact min_le_left _ _
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ, σ = (a₀ / 4) ^ ((16 : ℝ) / 15) := ⟨_, rfl⟩
  obtain ⟨A', hA'd⟩ : ∃ A' : ℝ, A' = (20 / a₀) ^ ((16 : ℝ) / 15) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσd]; positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσd]; exact Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
  have hA'1 : 1 ≤ A' := by
    rw [hA'd]; exact Real.one_le_rpow (by rw [le_div_iff₀ ha₀]; linarith) (by norm_num)
  obtain ⟨pb, hpbd⟩ : ∃ pb : ℝ, pb = a₀ / 2 * ((20 / a₀) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) :=
    ⟨_, rfl⟩
  have hpb : 0 < pb := by rw [hpbd]; positivity
  obtain ⟨m₀, hm₀d⟩ : ∃ m₀ : ℝ, m₀ = pb * c₀ / 5 := ⟨_, rfl⟩
  have hm₀ : 0 < m₀ := by rw [hm₀d]; positivity
  obtain ⟨ξ, hξd⟩ : ∃ ξ : ℝ, ξ = m₀ / 10 := ⟨_, rfl⟩
  have hξ : 0 < ξ := by rw [hξd]; positivity
  -- (44.14)–(44.17) on the base pairs
  obtain ⟨c', C₁', hc', hC₁', hU'⟩ := unif_targets hX hZ a₀ σ A' ξ ha₀ ha₀1 hσ hA'1 hξ
  obtain ⟨b₁, p₁, A₁, hb₁, hp₁, hA₁, hF'⟩ :=
    forward_portion hX hZ a₀ σ A' ξ ha₀ ha₀1 hσ hA'1 hξ
  obtain ⟨θ, hθ, hN'⟩ := reverse_portion_near hX hZ a₀ b₁ A₁ σ A' (ξ * p₁ / 2) ha₀ ha₀1 hb₁
    hA₁ hσ hA'1 (by positivity)
  have hS' := strong_links hX hZ a₀ b₁ A₁ (1 / 2) ha₀ ha₀1 hb₁ hA₁ (by norm_num)
  have hW' := nu_window hX a₀ ha₀ ha₀1
  -- the new centres
  obtain ⟨a, K, ha, ha1, hK, hrow⟩ := unif_row C₁' c' hC₁' hc'
  have hK0 : 0 < K := by linarith
  obtain ⟨crev, hcrevd⟩ : ∃ crev : ℝ, crev = 1 / (80 * K) := ⟨_, rfl⟩
  have hcrev : 0 < crev := by rw [hcrevd]; positivity
  obtain ⟨σ', hσ'd⟩ : ∃ σ' : ℝ, σ' = min σ b₁ / K := ⟨_, rfl⟩
  have hσ' : 0 < σ' := by rw [hσ'd]; exact div_pos (lt_min hσ hb₁) hK0
  have hσ'K : σ' * K = min σ b₁ := by rw [hσ'd]; field_simp
  have hσ'σ : σ' * K ≤ σ := hσ'K ▸ min_le_left _ _
  have hσ'b : σ' * K ≤ b₁ := hσ'K ▸ min_le_right _ _
  have hσ'1 : σ' ≤ 1 := by
    rw [hσ'd]
    exact (div_le_self (lt_min hσ hb₁).le hK).trans ((min_le_left _ _).trans hσ1)
  obtain ⟨K₁, hK₁d⟩ : ∃ K₁ : ℕ, K₁ = ⌈16 * A' * K / σ'⌉₊ := ⟨_, rfl⟩
  have hK₁ : A' * K ≤ K₁ * (σ' / 16) := by
    have h := Nat.le_ceil (16 * A' * K / σ')
    rw [← hK₁d, div_le_iff₀ hσ'] at h
    linarith
  obtain ⟨T₁, hT₁d⟩ : ∃ T₁ : ℝ,
      T₁ = ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₁ : ℤ)) K₁).card : ℝ) :=
    ⟨_, rfl⟩
  have hT₁0 : 0 ≤ T₁ := by rw [hT₁d]; exact Nat.cast_nonneg _
  obtain ⟨p₂, hp₂d⟩ : ∃ p₂ : ℝ, p₂ = min 1 (crev * m₀ / (16 * (T₁ + 1))) := ⟨_, rfl⟩
  have hp₂ : 0 < p₂ := by rw [hp₂d]; exact lt_min one_pos (by positivity)
  have hp₂1 : p₂ ≤ 1 := by rw [hp₂d]; exact min_le_left _ _
  have hT₁p₂ : T₁ * p₂ ≤ crev * m₀ / 16 := by
    have h1 : p₂ ≤ crev * m₀ / (16 * (T₁ + 1)) := by rw [hp₂d]; exact min_le_right _ _
    have h2 : (T₁ + 1) * p₂ ≤ (T₁ + 1) * (crev * m₀ / (16 * (T₁ + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (T₁ + 1) * (crev * m₀ / (16 * (T₁ + 1))) = crev * m₀ / 16 := by
      field_simp
    linarith
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = 7 / 16 * p₂ * σ' := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmd]; positivity
  obtain ⟨A₃, hA₃d⟩ : ∃ A₃ : ℝ, A₃ = max 1 ((24 / m) ^ 2) := ⟨_, rfl⟩
  have hA₃ : 1 ≤ A₃ := by rw [hA₃d]; exact le_max_left _ _
  have hA₃m : 24 / m ≤ Real.sqrt A₃ := by
    have h1 : Real.sqrt ((24 / m) ^ 2) = 24 / m := Real.sqrt_sq (by positivity)
    rw [← h1, hA₃d]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  obtain ⟨s₀, hs₀d⟩ : ∃ s₀ : ℝ, s₀ = m / 4 := ⟨_, rfl⟩
  have hs₀ : 0 < s₀ := by rw [hs₀d]; positivity
  have hs₀1 : s₀ ≤ 1 := by
    rw [hs₀d, hmd]
    have := mul_le_mul hp₂1 hσ'1 hσ'.le zero_le_one
    linarith
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = (A' + A₁) * K + A₃ + 1 := ⟨_, rfl⟩
  have hA₁K : 0 ≤ A₁ * K := by positivity
  have hA'K : 0 ≤ A' * K := by positivity
  have hA1 : A' * K + 1 ≤ A := by rw [hAd]; linarith
  have hA2 : (A' + A₁) * K ≤ A := by rw [hAd]; linarith
  have hA3 : A₃ ≤ A := by rw [hAd]; linarith
  have hA1' : 1 ≤ A := by linarith
  obtain ⟨pr, hprd⟩ : ∃ pr : ℝ, pr = θ * p₁ / 4 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = min p₂ (min pr (m / (2 * A₃))) / 2 := ⟨_, rfl⟩
  have hq : 0 < q := by
    rw [hqd, hprd]; exact div_pos (lt_min hp₂ (lt_min (by positivity) (by positivity))) two_pos
  have hqp : 2 * q ≤ p₂ := by rw [hqd]; linarith [min_le_left p₂ (min pr (m / (2 * A₃)))]
  have hqr : 2 * q ≤ pr := by
    rw [hqd]
    linarith [min_le_right p₂ (min pr (m / (2 * A₃))), min_le_left pr (m / (2 * A₃))]
  have hq3 : 2 * q ≤ m / (2 * A₃) := by
    rw [hqd]
    linarith [min_le_right p₂ (min pr (m / (2 * A₃))), min_le_right pr (m / (2 * A₃))]
  obtain ⟨K₂, hK₂d⟩ : ∃ K₂ : ℕ, K₂ = ⌈16 * A / s₀⌉₊ := ⟨_, rfl⟩
  have hK₂ : A ≤ K₂ * (s₀ / 8 / 2) := by
    have h := Nat.le_ceil (16 * A / s₀)
    rw [← hK₂d, div_le_iff₀ hs₀] at h
    linarith
  obtain ⟨T₂, hT₂d⟩ : ∃ T₂ : ℝ,
      T₂ = ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K₂ : ℤ)) K₂).card : ℝ) :=
    ⟨_, rfl⟩
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂d]; exact Nat.cast_nonneg _
  obtain ⟨p₀, hp₀d⟩ : ∃ p₀ : ℝ, p₀ = 2 * q / (2 * (T₂ + 1)) := ⟨_, rfl⟩
  have hp₀ : 0 < p₀ := by rw [hp₀d]; positivity
  have hT₂ : T₂ * p₀ < q := by
    have e : T₂ * p₀ = q - q / (T₂ + 1) := by rw [hp₀d]; field_simp; ring
    have : 0 < q / (T₂ + 1) := by positivity
    linarith
  rw [hT₂d] at hT₂
  -- (44.14)–(44.16) on the new centres
  obtain ⟨c, C₁, hc, hC₁, hU2⟩ := unif_targets hX hZ a s₀ A (q * (crev * m₀ / 16)) ha ha1 hs₀
    hA1' (by positivity)
  have hS2 := strong_links hX hZ a s₀ A (1 / 2) ha ha1 hs₀ hA1' (by norm_num)
  have hC2 := centroid_small hX hZ a m ha ha1 hm
  refine ⟨a, s₀, A, p₀, c, C₁, crev * m₀ / 4, ha, ha1, hs₀, hs₀1, hA1', hp₀, hc, hC₁,
    by positivity, ?_⟩
  filter_upwards [spo_ev hX (17 + |Real.logb 2 A'| + |Real.logb 2 K|), hX.mass, nu_mass hX,
    hU', hF', hN', hS'.eventually (gt_mem_nhds (by positivity : 0 < ξ * p₁ / 2)),
    hW'.eventually (gt_mem_nhds hξ), hU2,
    hS2.eventually (gt_mem_nhds (by positivity : 0 < q * (crev * m₀ / 16))),
    hC2.eventually (gt_mem_nhds (by positivity : 0 < crev * m₀ / 16))]
    with j ⟨hAmb, hh, hF⟩ hmass hnu h1 h2 h3 h4 h5 h6 h7 h8
  have hA := hX.adm j
  generalize X j = Y at hA hAmb hh hF hmass hnu h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  have hh12 : 12 ≤ Y.h := by
    have := abs_nonneg (Real.logb 2 A'); have := abs_nonneg (Real.logb 2 K); linarith
  obtain ⟨hβ, hβ8⟩ := spo_beta hh12
  have hhA : Real.logb 2 A' + 16 * Y.h ^ 2 ≤ Y.h ^ 3 :=
    spo_hA (by have := abs_nonneg (Real.logb 2 K); linarith)
  have hKh : Real.logb 2 K ≤ Y.h ^ 2 := by
    have h1 := le_abs_self (Real.logb 2 K)
    have h2 := abs_nonneg (Real.logb 2 A')
    have h3 : Y.h ≤ Y.h ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  rw [div_lt_iff₀ hF] at h4 h5 h7 h8
  -- step 1: the base pairs carry `m₀𝓕`
  have hbase := spo_base_lower hA hAmb hβ hβ8 ha₀ ha₀1 ha₀c
  rw [← hpbd, ← hσd, ← hA'd] at hbase
  have s1 : m₀ * Y.FF ≤ Y.nu (spatialPortions_base Y a₀ σ A') := by
    rw [hm₀d]
    have := mul_le_mul_of_nonneg_left hmass.2 (by positivity : (0 : ℝ) ≤ pb / 5)
    linarith
  -- step 2: the base pairs outside the kept pairs
  have mG := spo_m_good hA hβ hβ8 σ A' c' C₁' b₁ A₁ pr
  have s2a := spo_nu_or hA hAmb hβ hβ8 (spatialPortions_base Y a₀ σ A')
    (spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr)
    (fun p z j i => spatialPortions_win Y a₀ p z j i ∨
      spatialPortions_unif Y a₀ σ A' c' C₁' p z j i ∨
      spatialPortions_bad Y a₀ σ A' b₁ A₁ pr p z j i) mG
    (fun j i => (spo_m_win hA hβ hβ8 a₀ j i).union ((spo_m_unif hA hβ hβ8 a₀ σ A' c' C₁' j i).union
      (spo_m_bad hA hβ hβ8 a₀ σ A' b₁ A₁ pr j i))) fun p z j i hb => by
    obtain ⟨hbr, hlo, hhi⟩ := hb
    by_cases h12 : |Real.logb 2 (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) - (Y.b₀ p.2 + z)| ≤
        12 * Y.h ^ 2
    · have hw : IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a₀ Y.h j :=
        ⟨hbr, le_trans h12 (by have := sq_nonneg Y.h; linarith)⟩
      by_cases hU : spatialPortions_U Y c' C₁' p z (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) i
      · by_cases hpr : pr ≤ ∑ l ∈ spatialPortions_fwd Y b₁ A₁ p z j i, scatP (Y.S p) i l
        · exact Or.inl ⟨h12, hlo, hhi, hU, hpr⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hw, hlo, hhi, lt_of_not_ge hpr⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hw, hlo, hhi, hU⟩))
    · exact Or.inr (Or.inl ⟨hbr, lt_of_not_ge h12⟩)
  have s2b := spo_nu_or hA hAmb hβ hβ8 _ (spatialPortions_win Y a₀)
    (fun p z j i => spatialPortions_unif Y a₀ σ A' c' C₁' p z j i ∨
      spatialPortions_bad Y a₀ σ A' b₁ A₁ pr p z j i) (spo_m_win hA hβ hβ8 a₀)
    (fun j i => (spo_m_unif hA hβ hβ8 a₀ σ A' c' C₁' j i).union
      (spo_m_bad hA hβ hβ8 a₀ σ A' b₁ A₁ pr j i)) fun _ _ _ _ h => h
  have s2c := spo_nu_or hA hAmb hβ hβ8 _ (spatialPortions_unif Y a₀ σ A' c' C₁')
    (spatialPortions_bad Y a₀ σ A' b₁ A₁ pr) (spo_m_unif hA hβ hβ8 a₀ σ A' c' C₁')
    (spo_m_bad hA hβ hβ8 a₀ σ A' b₁ A₁ pr) fun _ _ _ _ h => h
  have s2d := spo_bad_brk hA hAmb hβ hβ8 hσ hp₁ hθ (spatialPortions_bad Y a₀ σ A' b₁ A₁ pr)
    (spatialPortions_ffwd Y a₀ σ A' b₁ A₁ p₁) (spatialPortions_near Y a₀ b₁ A₁ σ A' θ)
    (spatialPortions_strong Y a₀ b₁ A₁ (1 / 2)) (spo_m_ffwd hA hβ hβ8 a₀ σ A' b₁ A₁ p₁)
    (spo_m_near hA hβ hβ8 a₀ b₁ A₁ σ A' θ) (spo_m_strong hA hβ hβ8 a₀ b₁ A₁ (1 / 2))
    (fun p z j i h => by rw [hprd] at h; exact h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
  have e1 : Y.nu (spatialPortions_unif Y a₀ σ A' c' C₁') ≤ ξ * Y.FF := h1
  have e2 : Y.nu (spatialPortions_ffwd Y a₀ σ A' b₁ A₁ p₁) ≤ ξ * Y.FF := h2
  have e3 : Y.mu (spatialPortions_near Y a₀ b₁ A₁ σ A' θ) ≤ ξ * p₁ / 2 * Y.FF := h3
  have e4 : Y.nu (spatialPortions_strong Y a₀ b₁ A₁ (1 / 2)) < ξ * p₁ / 2 * Y.FF := h4
  have e5 : Y.nu (spatialPortions_win Y a₀) < ξ * Y.FF := h5
  have e3' : 2 / p₁ * Y.mu (spatialPortions_near Y a₀ b₁ A₁ σ A' θ) ≤ ξ * Y.FF := by
    calc _ ≤ 2 / p₁ * (ξ * p₁ / 2 * Y.FF) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = ξ * Y.FF := by field_simp
  have e4' : 2 / p₁ * Y.nu (spatialPortions_strong Y a₀ b₁ A₁ (1 / 2)) ≤ ξ * Y.FF := by
    calc _ ≤ 2 / p₁ * (ξ * p₁ / 2 * Y.FF) := mul_le_mul_of_nonneg_left e4.le (by positivity)
      _ = ξ * Y.FF := by field_simp
  have s2 : m₀ / 2 * Y.FF ≤ Y.nu (spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr) := by
    rw [hξd] at e1 e2 e3' e4' e5
    linarith
  -- step 3: the reversal
  have s3 := spo_rev hA hAmb hβ hβ8 hA'1 hc' hK hrow hhA
    (spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr)
    (spatialPortions_swap Y (spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr))
    (fun j i => mG i j) fun _ _ _ _ h => ⟨h, h⟩
  rw [← hcrevd] at s3
  -- step 4: the three portions
  have s4 := spo_swap_brk (σ := σ) (b₁ := b₁) (K₁ := K₁) hA hAmb hβ hβ8 (by linarith)
    (by linarith) hK hrow hKh hσ' hσ'σ hσ'b hσ'1 hK₁ hp₂ hp₂1 hmd hA₃ hA₃m hs₀d hA1 hA2 hA3 hq
    hqp hqr hq3 hK₂ hp₀.le hT₂
    (spatialPortions_swap Y (spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr))
    (spatialPortions_sel Y a s₀ A p₀ c C₁) (fun _ _ _ _ => True) (spatialPortions_cent Y a m)
    (spatialPortions_unif Y a s₀ A c C₁) (spatialPortions_strong Y a s₀ A (1 / 2))
    (spo_m_sel hA hβ hβ8 a s₀ A p₀ c C₁) (fun _ _ => MeasurableSet.univ)
    (spo_m_cent hA hβ hβ8 a m) (spo_m_unif hA hβ hβ8 a s₀ A c C₁)
    (spo_m_strong hA hβ hβ8 a s₀ A (1 / 2)) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  rw [← hT₁d] at s4
  have f6 : Y.nu (spatialPortions_unif Y a s₀ A c C₁) ≤ q * (crev * m₀ / 16) * Y.FF := h6
  have f7 : Y.nu (spatialPortions_strong Y a s₀ A (1 / 2)) < q * (crev * m₀ / 16) * Y.FF := h7
  have f8 : Y.nu (spatialPortions_cent Y a m) < crev * m₀ / 16 * Y.FF := h8
  have g6 : 1 / q * Y.nu (spatialPortions_unif Y a s₀ A c C₁) ≤ crev * m₀ / 16 * Y.FF := by
    calc _ ≤ 1 / q * (q * (crev * m₀ / 16) * Y.FF) := mul_le_mul_of_nonneg_left f6 (by positivity)
      _ = _ := by field_simp
  have g7 : 1 / q * Y.nu (spatialPortions_strong Y a s₀ A (1 / 2)) ≤ crev * m₀ / 16 * Y.FF := by
    calc _ ≤ 1 / q * (q * (crev * m₀ / 16) * Y.FF) :=
          mul_le_mul_of_nonneg_left f7.le (by positivity)
      _ = _ := by field_simp
  have g5 : T₁ * p₂ * Y.nu (fun _ _ _ _ => True) ≤ crev * m₀ / 16 * Y.FF := by
    calc _ ≤ T₁ * p₂ * Y.FF := mul_le_mul_of_nonneg_left hnu.2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hT₁p₂ hF.le
  have g3 : crev * (m₀ / 2 * Y.FF) ≤ crev * Y.nu (spatialPortions_good Y σ A' c' C₁' b₁ A₁ pr) :=
    mul_le_mul_of_nonneg_left s2 hcrev.le
  change crev * m₀ / 4 * Y.FF ≤ Y.nu (spatialPortions_sel Y a s₀ A p₀ c C₁)
  linarith

end FS6

end Anderson2D.Variation
