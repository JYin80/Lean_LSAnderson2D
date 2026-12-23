module

public import Anderson2D.Profiles.SpatialLinks

/-!
# The reverse row of the spatial lower bound, (44.15)–(44.17)

Transferring a step to the reverse row (44.15), the uniform targets `𝒰(R)` (44.16) and the
forward portion (44.17) along a sequence of steps with `D⟨𝒵⟩ = o(𝓕)`.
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

private theorem srv_box_sub (N : ℕ) : torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem srv_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (srv_box_sub N)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

private theorem srv_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

variable {X : FSData}

private theorem srv_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) : spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

private theorem srv_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem srv_good_of {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) {M : ℝ}
    (hb : ∀ q z, 0 ≤ Φ q z ∧ Φ q z ≤ M) : spatialProduct_good X Φ :=
  ⟨hm, M, fun q z _ => abs_le.2 ⟨by linarith [(hb q z).1, (hb q z).2], (hb q z).2⟩⟩

/-- Interval integrability in the offset and integrability of the offset integral. -/
private theorem srv_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧ Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (srv_box_fin _).ne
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
      srv_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

private theorem srv_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hii, hHi⟩ := srv_good_int hA hZ hΨ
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

private theorem srv_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem srv_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := srv_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := srv_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  rw [← mul_add, ← integral_add I1.integrableOn I2.integrableOn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_add (i1 q) (i2 q))

/-- A pointwise bound by `c₁Ψ₁ + Ψ₂ + Ψ₃` on `[0, Z]` gives the same bound for the brackets. -/
private theorem srv_brk_le3 (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ₁ Ψ₂ Ψ₃ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (c₁ : ℝ) (g1 : spatialProduct_good X Ψ₁)
    (g2 : spatialProduct_good X Ψ₂) (g3 : spatialProduct_good X Ψ₃)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ c₁ * Ψ₁ q z + Ψ₂ q z + Ψ₃ q z) :
    X.brk Φ ≤ c₁ * X.brk Ψ₁ + X.brk Ψ₂ + X.brk Ψ₃ := by
  have g1' := srv_good_smul c₁ g1
  refine (srv_brk_mono hA hZ (srv_good_add (srv_good_add g1' g2) g3) h).trans (le_of_eq ?_)
  rw [srv_brk_add hA hZ (srv_good_add g1' g2) g3, srv_brk_add hA hZ g1' g2, srv_brk_smul]

/-- A pointwise bound by `Ψ₁ + Ψ₂ + cΨ₃ + cΨ₄` on `[0, Z]` gives the same bound for the
brackets. -/
private theorem srv_brk_le4 (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ₁ Ψ₂ Ψ₃ Ψ₄ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (c : ℝ) (g1 : spatialProduct_good X Ψ₁)
    (g2 : spatialProduct_good X Ψ₂) (g3 : spatialProduct_good X Ψ₃)
    (g4 : spatialProduct_good X Ψ₄)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z →
      0 ≤ Φ q z ∧ Φ q z ≤ Ψ₁ q z + Ψ₂ q z + c * Ψ₃ q z + c * Ψ₄ q z) :
    X.brk Φ ≤ X.brk Ψ₁ + X.brk Ψ₂ + c * X.brk Ψ₃ + c * X.brk Ψ₄ := by
  have g3' := srv_good_smul c g3
  have g4' := srv_good_smul c g4
  refine (srv_brk_mono hA hZ (srv_good_add (srv_good_add (srv_good_add g1 g2) g3') g4')
    h).trans (le_of_eq ?_)
  rw [srv_brk_add hA hZ (srv_good_add (srv_good_add g1 g2) g3') g4',
    srv_brk_add hA hZ (srv_good_add g1 g2) g3', srv_brk_add hA hZ g1 g2, srv_brk_smul,
    srv_brk_smul]

/-- A pointwise bound by `c₁Ψ₁ + c₂Ψ₂` on `[0, Z]` gives the same bound for the brackets. -/
private theorem srv_brk_le2 (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ₁ Ψ₂ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (c₁ c₂ : ℝ) (g1 : spatialProduct_good X Ψ₁)
    (g2 : spatialProduct_good X Ψ₂)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ c₁ * Ψ₁ q z + c₂ * Ψ₂ q z) :
    X.brk Φ ≤ c₁ * X.brk Ψ₁ + c₂ * X.brk Ψ₂ := by
  have g1' := srv_good_smul c₁ g1
  have g2' := srv_good_smul c₂ g2
  refine (srv_brk_mono hA hZ (srv_good_add g1' g2') h).trans (le_of_eq ?_)
  rw [srv_brk_add hA hZ g1' g2', srv_brk_smul, srv_brk_smul]

end Bracket

/-! ### Matrix entries and the profile of (44.1) [eq:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem srv_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem srv_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem srv_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem srv_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => srv_W_nonneg S i k

private theorem srv_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (srv_W_nonneg S i k) (srv_alpha_nonneg S i)

private theorem srv_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

private theorem srv_P_le_one (S : Matrix ι ι ℂ) (i k : ι) : scatP S i k ≤ 1 := by
  unfold scatP
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun l _ => srv_W_nonneg S i l)
    (Finset.mem_univ k)) (srv_alpha_nonneg S i)

private theorem srv_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ (Fintype.card ι : ℝ) * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => srv_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

/-- `W_{ik} = α_i P_{ik}`. -/
private theorem srv_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => srv_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

private theorem srv_wQ_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k := by
  unfold wQ wAlpha
  exact div_nonneg (srv_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
    srv_W_nonneg S i l) (Finset.sum_nonneg fun l _ => srv_W_nonneg S k l))

private theorem srv_wH_bd (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ wH (scatW S) i k ∧ wH (scatW S) i k ≤ 1 := by
  have hq := srv_wQ_nonneg S i k
  unfold wH
  exact ⟨div_nonneg hq (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- `h_{ik} = h_{ki}` for symmetric `S`. -/
private theorem srv_wH_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    wH (scatW S) i k = wH (scatW S) k i := by
  unfold wH wQ
  rw [srv_W_symm hT i k, mul_comm (wAlpha (scatW S) i)]

/-- `P_{il} ≥ (θ/2) P_{jl}` when `h_{jl} < 1/2` and `h_{il} ≥ θ h_{jl}`, for symmetric `S`. -/
private theorem srv_P_transfer {S : Matrix ι ι ℂ} (hT : Sᵀ = S) {θ : ℝ} (hθ : 0 ≤ θ) (i j l : ι)
    (hjl : wH (scatW S) j l < 1 / 2) (hil : θ * wH (scatW S) j l ≤ wH (scatW S) i l) :
    θ / 2 * scatP S j l ≤ scatP S i l := by
  have hPi := srv_P_nonneg S i l
  by_cases hl : scatAlpha S l = 0
  · have hW : scatW S j l = 0 := by
      rw [srv_W_symm hT j l]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => srv_W_nonneg S l k).1 hl j
        (Finset.mem_univ _)
    have : scatP S j l = 0 := by unfold scatP; rw [hW, zero_div]
    rw [this, mul_zero]
    exact hPi
  have hl0 : 0 < scatAlpha S l := lt_of_le_of_ne (srv_alpha_nonneg S l) (Ne.symm hl)
  have hqj := srv_wQ_nonneg S j l
  have hqi := srv_wQ_nonneg S i l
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

private theorem srv_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem srv_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem srv_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (srv_psi_nonneg hβ b r)

private theorem srv_Q_pos {β : ℝ} (hβ : 0 < β) (b : ℝ) {r : ℝ} (hr : 0 < r) : 0 < fsQ β b r := by
  unfold fsQ fsPsi
  simp only [hr, ↓reduceIte]
  positivity

private theorem srv_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem srv_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (srv_psi_meas β)

private theorem srv_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem srv_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

/-- `r_{ab} ≤ N`. -/
private theorem srv_r_le {N : ℕ} [NeZero N] (a b : Site N) : ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

/-- `Q(r) ≤ N² β/2` for `r ≤ N`. -/
private theorem srv_Q_le {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) {N : ℕ} [NeZero N] (i k : Site N) :
    fsQ β b ‖siteVec N i - siteVec N k‖ ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsQ
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (srv_r_le i k) 2) (srv_psi_le hβ _ _)
    (srv_psi_nonneg hβ _ _) (by positivity)

/-- `E_j ≤ N² β/2`. -/
private theorem srv_E_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    (hβ : 0 ≤ β) (b : ℝ) (j : Site N) : fsE S β b j ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsE
  calc ∑ k, scatP S j k * fsQ β b ‖siteVec N j - siteVec N k‖
      ≤ ∑ k, scatP S j k * ((N : ℝ) ^ 2 * (β / 2)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (srv_Q_le hβ b j k)
          (srv_P_nonneg S j k)
    _ ≤ 1 * ((N : ℝ) ^ 2 * (β / 2)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (srv_sumP_le S j) (by positivity)
    _ = _ := one_mul _

/-- §44.1.2: for `γ ≤ 1/8` and `r ≥ σR`, `Q(r) ≥ min(σ, 1)³ Q(R)`. -/
private theorem srv_Q_low {β b σ R r : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hσ : 0 < σ)
    (hR : 0 < R) (hr : σ * R ≤ r) : min σ 1 ^ 3 * fsQ β b R ≤ fsQ β b r := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]; linarith
  have hγ0 : 0 ≤ β / Real.log 2 := div_nonneg hβ.le hl2.le
  have hQR := srv_Q_nonneg hβ.le b R
  have hm0 : 0 < min σ 1 := lt_min hσ one_pos
  have hm1 : min σ 1 ^ 3 ≤ 1 := pow_le_one₀ hm0.le (min_le_right _ _)
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  rcases le_or_gt R r with h | h
  · have hv : 1 ≤ r / R := (one_le_div hR).2 h
    have h1 := (fsQ_ratio (b := b) hβ hR hv).1
    rw [div_mul_cancel₀ r hR.ne'] at h1
    have h2 : 1 ≤ (r / R) ^ (2 - β / Real.log 2) := Real.one_le_rpow hv (by linarith)
    calc min σ 1 ^ 3 * fsQ β b R ≤ 1 * fsQ β b R := mul_le_mul_of_nonneg_right hm1 hQR
      _ ≤ (r / R) ^ (2 - β / Real.log 2) * fsQ β b R := mul_le_mul_of_nonneg_right h2 hQR
      _ ≤ fsQ β b r := h1
  · have hv : 1 ≤ R / r := (one_le_div hr0).2 h.le
    have h1 := (fsQ_ratio (b := b) hβ hr0 hv).2
    rw [div_mul_cancel₀ R hr0.ne'] at h1
    have h2 : (R / r) ^ (2 + β / Real.log 2) ≤ (R / r) ^ ((3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hv (by push_cast; linarith)
    rw [Real.rpow_natCast] at h2
    have hσ1 : σ < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    rw [min_eq_left hσ1.le]
    have h3 : σ * (R / r) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hr0]; exact hr
    have h4 : σ ^ 3 * (R / r) ^ 3 ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) h3
    have hQr := srv_Q_nonneg hβ.le b r
    calc σ ^ 3 * fsQ β b R ≤ σ ^ 3 * ((R / r) ^ 3 * fsQ β b r) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hQr)) (by positivity)
      _ = (σ ^ 3 * (R / r) ^ 3) * fsQ β b r := by ring
      _ ≤ 1 * fsQ β b r := mul_le_mul_of_nonneg_right h4 hQr
      _ = fsQ β b r := one_mul _

end Profile

/-! ### Measurability of the row data -/

section Meas

open scoped Classical

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}
  {b : α → ℝ} {β : ℝ}

omit [NeZero N] in
private theorem srv_W_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem srv_alpha_meas (hS : ∀ i k, Measurable fun p => S p i k) (i : Site N) :
    Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => srv_W_meas hS i k

private theorem srv_P_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatP (S p) i k :=
  (srv_W_meas hS i k).div (srv_alpha_meas hS i)

private theorem srv_E_meas (hS : ∀ i k, Measurable fun p => S p i k) (hb : Measurable b)
    (β : ℝ) (j : Site N) : Measurable fun p => fsE (S p) β (b p) j := by
  unfold fsE
  exact Finset.measurable_sum _ fun k _ => (srv_P_meas hS j k).mul
    ((srv_Q_meas β).comp (hb.prodMk measurable_const))

private theorem srv_L_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (j : Site N) : Measurable fun w => fsL (S w) β (b w) j := by
  unfold fsL
  exact Finset.measurable_sum _ fun k _ => (srv_P_meas hS j k).mul
    (((srv_Q_meas β).comp (hb.prodMk measurable_const)).sqrt)

private theorem srv_wH_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wH (scatW (S w)) i k := by
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := srv_W_meas hS
  unfold wH wQ wAlpha
  fun_prop

private theorem srv_gamma {β : ℝ} (hβ8 : β ≤ Real.log 2 / 8) : 1 ≤ 2 - β / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]
    linarith
  linarith

omit [NeZero N] in
/-- `Q(2^j) ≤ Q(2^k)` for `j ≤ k`. -/
private theorem srv_Q_mono {β b : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) {j k : ℤ}
    (hjk : j ≤ k) : fsQ β b ((2 : ℝ) ^ j) ≤ fsQ β b ((2 : ℝ) ^ k) := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have hv : (1 : ℝ) ≤ 2 ^ (k - j) := one_le_zpow₀ one_le_two (by omega)
  have h := (fsQ_ratio (b := b) hβ hr hv).1
  rw [← zpow_add₀ two_ne_zero, sub_add_cancel] at h
  have h1 : 1 ≤ ((2 : ℝ) ^ (k - j)) ^ (2 - β / Real.log 2) :=
    Real.one_le_rpow hv (by linarith [srv_gamma hβ8])
  nlinarith [srv_Q_nonneg hβ.le b ((2 : ℝ) ^ j)]

omit [NeZero N] in
/-- The dyadic levels below `E > 0` form a nonempty set bounded above. -/
private theorem srv_set_facts {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) :
    ({k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E}).Nonempty ∧
      BddAbove {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := by
  have hQ1 : 0 < fsQ β b 1 := srv_Q_pos hβ b one_pos
  have hγ := srv_gamma hβ8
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
      le_trans (mul_le_mul_of_nonneg_right hvv (srv_Q_nonneg hβ.le _ _)) h
    rw [div_lt_iff₀ hE] at hn2
    nlinarith [srv_Q_nonneg hβ.le b ((2 : ℝ) ^ (-(n : ℤ)))]
  · simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    have h := (fsQ_ratio (b := b) hβ one_pos hv).1
    rw [mul_one] at h
    have h3 : fsQ β b ((2 : ℝ) ^ (n : ℤ)) ≤ fsQ β b ((2 : ℝ) ^ k) := srv_Q_mono hβ hβ8 hlt.le
    rw [zpow_natCast] at h3
    rw [div_lt_iff₀ hQ1] at hn1
    nlinarith [mul_le_mul_of_nonneg_right hvv hQ1.le]

omit [NeZero N] in
/-- For `E > 0`, `sup{k : Q(2^k) ≤ E} = k` exactly when `Q(2^k) ≤ E < Q(2^{k+1})`. -/
private theorem srv_radius_char {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) (k : ℤ) :
    sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} = k ↔
      (fsQ β b ((2 : ℝ) ^ k) ≤ E ∧ E < fsQ β b ((2 : ℝ) ^ (k + 1))) := by
  obtain ⟨hne, hbdd⟩ := srv_set_facts (b := b) hβ hβ8 hE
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
    have := srv_Q_mono (b := b) hβ hβ8 hlt
    linarith

/-- The row radius is measurable. -/
private theorem srv_R_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (j : Site N) :
    Measurable fun w => rowRadius (S w) β (b w) j := by
  set e : α → ℝ := fun w => fsE (S w) β (b w) j with he
  have hem : Measurable e := srv_E_meas hS hb β j
  set K : α → ℤ := fun w => sSup {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} with hK
  have hQk : ∀ k : ℤ, Measurable fun w => fsQ β (b w) ((2 : ℝ) ^ k) := fun k =>
    (srv_Q_meas β).comp (hb.prodMk measurable_const)
  have hKm : Measurable K := by
    refine measurable_to_countable' fun k => ?_
    have : K ⁻¹' {k} = ({w | 0 < e w} ∩ ({w | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} ∩
        {w | e w < fsQ β (b w) ((2 : ℝ) ^ (k + 1))})) ∪ ({w | e w ≤ 0} ∩ {_w | (0 : ℤ) = k}) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hK, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      by_cases hw : 0 < e w
      · simp only [hw, true_and, not_le.2 hw, false_and, or_false]
        exact srv_radius_char hβ hβ8 hw k
      · have hemp : {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} = ∅ := by
          ext k'
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (not_lt.1 hw) (srv_Q_pos hβ _ (by positivity))
        simp only [hw, false_and, not_lt.1 hw, true_and, false_or, hemp, Int.csSup_empty]
    rw [this]
    refine MeasurableSet.union ((measurableSet_lt measurable_const hem).inter
      ((measurableSet_le (hQk k) hem).inter (measurableSet_lt hem (hQk (k + 1)))))
      ((measurableSet_le hem measurable_const).inter ?_)
    by_cases h0 : (0 : ℤ) = k
    · simp [h0]
    · simp [h0]
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp hKm

private theorem srv_logb_meas {f : α → ℝ} (hf : Measurable f) :
    Measurable fun w => Real.logb 2 (f w) := by
  unfold Real.logb
  exact (Real.measurable_log.comp hf).div_const _

private theorem srv_win_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (a h : ℝ) (j : Site N) :
    MeasurableSet {w | IsWindowRow (S w) β (b w) a h j} := by
  have hE := srv_E_meas hS hb β j
  have hR := srv_R_meas hS hb hβ hβ8 j
  have h1 : Measurable fun w => a * Real.sqrt (fsE (S w) β (b w) j) := measurable_const.mul hE.sqrt
  have h2 : Measurable fun w => |Real.logb 2 (rowRadius (S w) β (b w) j) - b w| :=
    continuous_abs.measurable.comp ((srv_logb_meas hR).sub hb)
  exact ((measurableSet_lt measurable_const hE).inter (measurableSet_le h1
    (srv_L_meas hS hb j))).inter (measurableSet_le h2 measurable_const)

end Meas

/-! ### One step: the integrands of `ν`, `μ`, (44.3) and (44.4) -/

section OneStep

open scoped Classical

variable {Y : FSData}

private theorem srv_S_meas (hA : Y.Admissible) (i k : Site Y.N) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.S w.1.1 i k :=
  (hA.meas i k).comp measurable_fst.fst

private theorem srv_b_meas (hA : Y.Admissible) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.b₀ w.1.1.2 + w.2 :=
  (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd

private theorem srv_spread (hA : Y.Admissible) (hAmb : Y.Ambient) :
    IsSpreadKernel Y.N 15 (2 ^ Y.m) Y.G := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  exact isSpreadKernel_gKer hAmb.scale hg

private theorem srv_rowRadius_pos (S : Matrix (Site Y.N) (Site Y.N) ℂ) (β b : ℝ) (j : Site Y.N) :
    0 < rowRadius S β b j := by
  unfold rowRadius; positivity

/-- `0 ≤ G_j Q(R_j) ≤ 15 R_m⁻² N² β/2` on rows with `E_j > 0`. -/
private theorem srv_GQ_bd (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (p : Y.Ω × ℝ) (y : ℝ × ℝ) (b : ℝ) (j : Site Y.N)
    (hE : 0 < fsE (Y.S p) Y.beta b j) :
    0 ≤ Y.G y j * fsQ Y.beta b (rowRadius (Y.S p) Y.beta b j) ∧
      Y.G y j * fsQ Y.beta b (rowRadius (Y.S p) Y.beta b j) ≤
        15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) := by
  have hG := srv_spread hA hAmb
  have hQ := (rowRadius_spec (Y.S p) hβ hβ8 hE).2.1
  exact srv_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩ ⟨srv_Q_nonneg hβ.le _ _,
    hQ.trans (srv_E_le _ hβ.le _ j)⟩

/-- The integrand of `ν(sel)` is good and nonnegative for a measurable selection. -/
private theorem srv_nu_good (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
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
  have hS := srv_S_meas hA
  have hb := srv_b_meas hA
  have hG := srv_spread hA hAmb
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
    · exact srv_mul_bd (srv_GQ_bd hA hAmb hβ hβ8 q.1 q.2 _ j h.1)
        ⟨srv_W_nonneg _ j i, srv_W_le (hA.unitary q.1) j i⟩
    · exact ⟨le_rfl, hM0⟩
  refine ⟨srv_good_of (M := Fintype.card (Site Y.N) * (Fintype.card (Site Y.N) * M)) ?_
    fun q z => srv_sum_bd _ (by positivity) fun j _ => srv_sum_bd _ hM0 fun i _ => hterm q z j i,
    fun q z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hterm q z j i).1⟩
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ((measurableSet_lt measurable_const
    (srv_E_meas hS hb Y.beta j)).inter (hs j i)) ?_ measurable_const
  exact (((hG.meas j).comp measurable_fst.snd).mul
    ((srv_Q_meas Y.beta).comp (hb.prodMk (srv_R_meas hS hb hβ hβ8 j)))).mul (srv_W_meas hS j i)

/-- The integrand of `μ(sel)` is good and nonnegative for a measurable selection. -/
private theorem srv_mu_good (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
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
  have hS := srv_S_meas hA
  have hb := srv_b_meas hA
  have hG := srv_spread hA hAmb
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
    · exact srv_mul_bd (srv_mul_bd (srv_mul_bd (srv_GQ_bd hA hAmb hβ hβ8 q.1 q.2 _ j h.1)
        ⟨srv_alpha_nonneg _ j, srv_alpha_le (hA.unitary q.1) j⟩)
        ⟨srv_P_nonneg _ j i, srv_P_le_one _ j i⟩) ⟨srv_P_nonneg _ j l, srv_P_le_one _ j l⟩
    · exact ⟨le_rfl, hM0⟩
  refine ⟨srv_good_of (M := Fintype.card (Site Y.N) * (Fintype.card (Site Y.N) *
    (Fintype.card (Site Y.N) * M))) ?_ fun q z => srv_sum_bd _ (by positivity) fun j _ =>
      srv_sum_bd _ (by positivity) fun i _ => srv_sum_bd _ hM0 fun l _ => hterm q z j i l,
    fun q z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun l _ => (hterm q z j i l).1⟩
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.ite ((measurableSet_lt measurable_const
    (srv_E_meas hS hb Y.beta j)).inter (hs j i l)) ?_ measurable_const
  exact (((((hG.meas j).comp measurable_fst.snd).mul
    ((srv_Q_meas Y.beta).comp (hb.prodMk (srv_R_meas hS hb hβ hβ8 j)))).mul
    (srv_alpha_meas hS j)).mul (srv_P_meas hS j i)).mul (srv_P_meas hS j l)

/-- The integrand of (44.4) is good. -/
private theorem srv_ann_good (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A Af : ℝ) :
    spatialProduct_good Y (fun q z => fsAnnulus (Y.S q.1) (Y.G q.2) Y.beta (Y.b₀ q.1.2 + z) Y.h
      a σ₀ A Af Y.εf) := by
  have hS := srv_S_meas hA
  have hb := srv_b_meas hA
  have hG := srv_spread hA hAmb
  set M := 15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) *
    (Fintype.card (Site Y.N) * 4)
  have hM0 : 0 ≤ M := by positivity
  refine srv_good_of (M := Fintype.card (Site Y.N) * M) ?_ fun q z => srv_sum_bd _ hM0
    fun j _ => ?_
  · unfold fsAnnulus
    simp_rw [Finset.sum_filter]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite (srv_win_meas hS hb hβ hβ8 a Y.h j)
      ?_ measurable_const
    refine (((hG.meas j).comp measurable_fst.snd).mul
      ((srv_Q_meas Y.beta).comp (hb.prodMk (srv_R_meas hS hb hβ hβ8 j)))).mul ?_
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (srv_W_meas hS j i)
      measurable_const
    have hR := srv_R_meas hS hb hβ hβ8 j
    exact (measurableSet_le (measurable_const.mul hR) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_const.mul hR)).inter
      (measurableSet_le (srv_wH_meas hS j i) measurable_const))
  · split_ifs with h
    · refine srv_mul_bd (srv_GQ_bd hA hAmb hβ hβ8 q.1 q.2 _ j h.1.1) ?_
      exact srv_sum_bd _ (by norm_num) fun i _ => ⟨srv_W_nonneg _ j i,
        srv_W_le (hA.unitary q.1) j i⟩
    · exact ⟨le_rfl, hM0⟩

private theorem srv_wt_eq (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (i k : Site Y.N) :
    Y.wt q z i k = Y.G q.2 i * fsQ Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N i - siteVec Y.N k‖ := by
  unfold FSData.wt oneWeight profU fsQ fsPsi FSData.psi
  split_ifs <;> simp

/-- The loss integrand of (44.3) is good and nonnegative. -/
private theorem srv_loss_good (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 ≤ Y.beta) :
    spatialProduct_good Y (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z)) ∧
      ∀ q z, 0 ≤ lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z) := by
  have hG := srv_spread hA hAmb
  have he := hA.εf_pos
  have hS := srv_S_meas hA
  have hb := srv_b_meas hA
  set Bw := 15 / ((2 : ℝ) ^ Y.m) ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2))
  set BL := (1 + Y.εf) / Y.εf
  have hBw : 0 ≤ Bw := by positivity
  have hBL : 0 ≤ BL := by positivity
  have hw : ∀ q z i k, 0 ≤ Y.wt q z i k ∧ Y.wt q z i k ≤ Bw := fun q z i k => by
    rw [srv_wt_eq]
    exact srv_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩ ⟨srv_Q_nonneg hβ _ _, srv_Q_le hβ _ _ _⟩
  have hcl : ∀ (S : Matrix (Site Y.N) (Site Y.N) ℂ) i k, Y.εf ≤ clipAmax Y.εf⁻¹ S i k ∧
      clipAmax Y.εf⁻¹ S i k ≤ 1 + Y.εf := fun S i k => by
    unfold clipAmax
    rw [inv_inv]
    exact ⟨le_max_right _ _, max_le ((srv_wH_bd S i k).2.trans (by linarith)) (by linarith)⟩
  have hL : ∀ x, 0 ≤ x → x ≤ BL → 0 ≤ Real.posLog x ∧ Real.posLog x ≤ BL := fun x h0 h1 =>
    ⟨Real.posLog_nonneg, (Real.posLog_le_abs x).trans (by rwa [abs_of_nonneg h0])⟩
  have hterm : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j i k : Site Y.N),
      0 ≤ scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j k *
        (Y.wt q z i k * Real.posLog (min (clipAmax Y.εf⁻¹ (Y.S q.1) i j)
          (clipAmax Y.εf⁻¹ (Y.S q.1) j k) / (clipAmax Y.εf⁻¹ (Y.S q.1) i k +
            clipAmax Y.εf⁻¹ (Y.S q.1) i j * clipAmax Y.εf⁻¹ (Y.S q.1) j k)) +
        Y.wt q z i j * Real.posLog (clipAmax Y.εf⁻¹ (Y.S q.1) i j /
          clipAmax Y.εf⁻¹ (Y.S q.1) j k)) ∧
      scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j k *
        (Y.wt q z i k * Real.posLog (min (clipAmax Y.εf⁻¹ (Y.S q.1) i j)
          (clipAmax Y.εf⁻¹ (Y.S q.1) j k) / (clipAmax Y.εf⁻¹ (Y.S q.1) i k +
            clipAmax Y.εf⁻¹ (Y.S q.1) i j * clipAmax Y.εf⁻¹ (Y.S q.1) j k)) +
        Y.wt q z i j * Real.posLog (clipAmax Y.εf⁻¹ (Y.S q.1) i j /
          clipAmax Y.εf⁻¹ (Y.S q.1) j k)) ≤
      (Fintype.card (Site Y.N) : ℝ) * 4 * 1 * 1 * (Bw * BL + Bw * BL) := fun q z j i k => by
    set S := Y.S q.1
    obtain ⟨a1, a2⟩ := hcl S i j
    obtain ⟨b1, b2⟩ := hcl S j k
    obtain ⟨c1, c2⟩ := hcl S i k
    have x1 := hL (min (clipAmax Y.εf⁻¹ S i j) (clipAmax Y.εf⁻¹ S j k) /
      (clipAmax Y.εf⁻¹ S i k + clipAmax Y.εf⁻¹ S i j * clipAmax Y.εf⁻¹ S j k))
      (div_nonneg (le_min (by linarith) (by linarith))
        (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))))
      (div_le_div₀ (by linarith) ((min_le_left _ _).trans a2) he (by nlinarith))
    have x2 := hL (clipAmax Y.εf⁻¹ S i j / clipAmax Y.εf⁻¹ S j k)
      (div_nonneg (by linarith) (by linarith)) (div_le_div₀ (by linarith) a2 he b1)
    have hs := srv_mul_bd (hw q z i k) x1
    have ht := srv_mul_bd (hw q z i j) x2
    exact srv_mul_bd (srv_mul_bd (srv_mul_bd ⟨srv_alpha_nonneg S j,
      srv_alpha_le (hA.unitary q.1) j⟩ ⟨srv_P_nonneg S j i, srv_P_le_one S j i⟩)
      ⟨srv_P_nonneg S j k, srv_P_le_one S j k⟩) ⟨add_nonneg hs.1 ht.1, add_le_add hs.2 ht.2⟩
  refine ⟨srv_good_of (M := (Fintype.card (Site Y.N) : ℝ) * ((Fintype.card (Site Y.N) : ℝ) *
    ((Fintype.card (Site Y.N) : ℝ) * ((Fintype.card (Site Y.N) : ℝ) * 4 * 1 * 1 *
      (Bw * BL + Bw * BL))))) ?_ fun q z => srv_sum_bd _ (by positivity) fun j _ =>
      srv_sum_bd _ (by positivity) fun i _ => srv_sum_bd _ (by positivity) fun k _ =>
        hterm q z j i k, fun q z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun k _ => (hterm q z j i k).1⟩
  have hc : ∀ i k, Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      clipAmax Y.εf⁻¹ (Y.S w.1.1) i k := fun i k => by
    unfold clipAmax; exact (srv_wH_meas hS i k).max measurable_const
  have hwm : ∀ i k, Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.wt w.1 w.2 i k :=
    fun i k => by
    simp only [srv_wt_eq]
    exact ((hG.meas i).comp measurable_fst.snd).mul
      ((srv_Q_meas Y.beta).comp (hb.prodMk measurable_const))
  have hpl := Real.continuous_posLog.measurable
  show Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => lossPmax Y.εf⁻¹ (Y.S w.1.1) (Y.wt w.1 w.2)
  unfold lossPmax
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun k _ => ?_
  exact (((srv_alpha_meas hS j).mul (srv_P_meas hS j i)).mul (srv_P_meas hS j k)).mul
    (((hwm i k).mul (hpl.comp (((hc i j).min (hc j k)).div ((hc i k).add
      ((hc i j).mul (hc j k)))))).add ((hwm i j).mul (hpl.comp ((hc i j).div (hc j k)))))

private theorem srv_mR (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (c : ℝ) (j : Site Y.N) : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      c * rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j :=
  measurable_const.mul (srv_R_meas (srv_S_meas hA) (srv_b_meas hA) hβ hβ8 j)

private theorem srv_mH (hA : Y.Admissible) (i k : Site Y.N) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => wH (scatW (Y.S w.1.1)) i k :=
  srv_wH_meas (srv_S_meas hA) i k

private theorem srv_mW (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (a : ℝ) (j : Site Y.N) : MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      IsWindowRow (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) a Y.h j} :=
  srv_win_meas (srv_S_meas hA) (srv_b_meas hA) hβ hβ8 a Y.h j

/-- §44.1.2: on a window row, `G_j ≤ 16 G_l` for `r_{jl} ≤ AR_j`, when
`log₂ A + 16h² ≤ h³`. -/
private theorem srv_harnack (hA : Y.Admissible) (hAmb : Y.Ambient) {A : ℝ} (hA1 : 1 ≤ A)
    (hhA : Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3) (p : Y.Ω × ℝ) (y : ℝ × ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc 0 Y.Z) {j l : Site Y.N}
    (hw : |Real.logb 2 (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) - (Y.b₀ p.2 + z)| ≤
      16 * Y.h ^ 2)
    (hr : ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) :
    Y.G y j ≤ 16 * Y.G y l := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hH := gKer_harnack (m := Y.m) hg y j l
  have hGl := (srv_spread hA hAmb).nonneg y l
  set R := rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j
  have hR := srv_rowRadius_pos (Y.S p) Y.beta (Y.b₀ p.2 + z) j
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

/-- `Σ_i α_j P_{ji} P_{jl} ≤ W_{jl}`: a selection on `(j, l)` has `μ`-integrand at most its
`ν`-integrand. -/
private theorem srv_sum_l0 (S : Matrix (Site N) (Site N) ℂ) (K : Site N → ℝ)
    (hK : ∀ j, 0 ≤ K j) (c : Site N → Site N → Prop) :
    ∑ j, ∑ i, ∑ l, (if c j l then K j * scatAlpha S j * scatP S j i * scatP S j l else 0) ≤
      ∑ j, ∑ l, if c j l then K j * scatW S j l else 0 := by
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · rw [srv_W_eq S j l]
    calc ∑ i, K j * scatAlpha S j * scatP S j i * scatP S j l
        = K j * scatAlpha S j * (∑ i, scatP S j i) * scatP S j l := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ K j * scatAlpha S j * 1 * scatP S j l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (srv_sumP_le S j)
            (mul_nonneg (hK j) (srv_alpha_nonneg S j))) (srv_P_nonneg S j l)
      _ = K j * (scatAlpha S j * scatP S j l) := by ring
  · simp

/-- `srv_sum_l0` for a selection `E_j > 0 ∧ c(j, l)`. -/
private theorem srv_sum_l (S : Matrix (Site N) (Site N) ℂ) (K : Site N → ℝ)
    (hK : ∀ j, 0 ≤ K j) (e : Site N → ℝ) (c : Site N → Site N → Prop) :
    ∑ j, ∑ i, ∑ l, (if 0 < e j ∧ c j l then
      K j * scatAlpha S j * scatP S j i * scatP S j l else 0) ≤
      ∑ j, ∑ l, if 0 < e j ∧ c j l then K j * scatW S j l else 0 := by
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · rw [srv_W_eq S j l]
    calc ∑ i, K j * scatAlpha S j * scatP S j i * scatP S j l
        = K j * scatAlpha S j * (∑ i, scatP S j i) * scatP S j l := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ K j * scatAlpha S j * 1 * scatP S j l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (srv_sumP_le S j)
            (mul_nonneg (hK j) (srv_alpha_nonneg S j))) (srv_P_nonneg S j l)
      _ = K j * (scatAlpha S j * scatP S j l) := by ring
  · simp

/-- `Σ_l α_j P_{ji} P_{jl} ≤ W_{ji}`: a selection on `(j, i)` has `μ`-integrand at most its
`ν`-integrand. -/
private theorem srv_sum_i (S : Matrix (Site N) (Site N) ℂ) (K : Site N → ℝ)
    (hK : ∀ j, 0 ≤ K j) (e : Site N → ℝ) (c : Site N → Site N → Prop) :
    ∑ j, ∑ i, ∑ l, (if 0 < e j ∧ c j i then
      K j * scatAlpha S j * scatP S j i * scatP S j l else 0) ≤
      ∑ j, ∑ i, if 0 < e j ∧ c j i then K j * scatW S j i else 0 := by
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [srv_W_eq S j i]
    calc ∑ l, K j * scatAlpha S j * scatP S j i * scatP S j l
        = K j * scatAlpha S j * scatP S j i * ∑ l, scatP S j l := by rw [Finset.mul_sum]
      _ ≤ K j * scatAlpha S j * scatP S j i * 1 :=
          mul_le_mul_of_nonneg_left (srv_sumP_le S j)
            (mul_nonneg (mul_nonneg (hK j) (srv_alpha_nonneg S j)) (srv_P_nonneg S j i))
      _ = K j * (scatAlpha S j * scatP S j i) := by ring
  · simp

end Sums

/-! ### The reverse row of (44.15) [eq:FS14] at one step -/

section RevStep

open scoped Classical

/-- `x ≤ e^H` from `log⁺ x ≤ H`. -/
private theorem srv_le_of_posLog {x H : ℝ} (h : Real.posLog x ≤ H) : x ≤ Real.exp H := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos H).le
  · have : Real.log x ≤ H := (le_max_right _ _).trans h
    calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp H := Real.exp_le_exp.2 this

/-- The step of (44.15) [eq:FS14] with `E = e^{−H}`: from the two loss logarithms at most
`H`, `h_{ji}, h_{jl} ≤ E/4`, `ε ≤ E/4` and `h_{jl} > 4E^{−2}ε`, `h_{il} ≥ (E²/2) h_{jl}`. -/
private theorem srv_core {hji hjl hil ε E : ℝ} (hε : 0 < ε) (hE : 0 < E) (hE1 : E ≤ 1)
    (hjiη : hji ≤ E / 4) (hjlη : hjl < E / 4) (hεE : ε ≤ E / 4)
    (hfl : 4 * ε < E ^ 2 * hjl)
    (h1 : min (max hjl ε) (max hji ε) / (max hil ε + max hjl ε * max hji ε) ≤ E⁻¹)
    (h2 : max hjl ε / max hji ε ≤ E⁻¹) : E ^ 2 / 2 * hjl ≤ hil := by
  have hE2 : E ^ 2 ≤ 1 := pow_le_one₀ hE.le hE1
  have hjlε : ε ≤ hjl := by nlinarith
  have hjl0 : 0 < hjl := lt_of_lt_of_le hε hjlε
  rw [max_eq_left hjlε] at h1 h2
  set x := max hji ε with hxd
  have hx0 : ε ≤ x := le_max_right _ _
  have hxp : 0 < x := lt_of_lt_of_le hε hx0
  have hxη : x ≤ E / 4 := max_le hjiη hεE
  have hux : ε ≤ max hil ε := le_max_right _ _
  have hu0 : 0 < max hil ε := lt_of_lt_of_le hε hux
  rw [div_le_iff₀ hxp] at h2
  have hxl : E * hjl ≤ x := by
    have := mul_le_mul_of_nonneg_left h2 hE.le
    rwa [← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul] at this
  have hm : E * hjl ≤ min hjl x := le_min (by nlinarith) hxl
  have hmp : 0 < min hjl x := lt_min hjl0 hxp
  have hden : 0 < max hil ε + hjl * x := by positivity
  rw [div_le_iff₀ hden] at h1
  have hprod : hjl * x ≤ E / 4 * min hjl x := by
    rcases le_total hjl x with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hu : 3 / 4 * E * min hjl x ≤ max hil ε := by
    have := mul_le_mul_of_nonneg_left h1 hE.le
    rw [← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul] at this
    nlinarith
  have hu2 : 3 / 4 * E ^ 2 * hjl ≤ max hil ε := by nlinarith
  have hil' : max hil ε = hil := by
    refine max_eq_left ?_
    by_contra hc
    push Not at hc
    rw [max_eq_right hc.le] at hu2
    nlinarith
  rw [hil'] at hu2
  nlinarith

variable {Y : FSData}

/-- The `μ`-term of (44.15) [eq:FS14] at one step: a link `(j, i, l)` of the selection is
charged to the loss (44.3), to a strong link `h_{jl} ≥ η`, or to (44.4). -/
private theorem srv_rp_term (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {a σ₀ A H : ℝ} (hσ₀ : 0 < σ₀) (hA1 : 1 ≤ A) (hH : 0 < H)
    (hhA : Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3)
    (hεf : Y.εf ≤ Real.exp (-H) / 4) (q : (Y.Ω × ℝ) × (ℝ × ℝ)) {z : ℝ}
    (hz : z ∈ Set.Icc 0 Y.Z) (j i l : Site Y.N)
    (sel : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Site Y.N → Prop)
    (st : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop) (an : Site Y.N → Site Y.N → Prop)
    (hsel : sel q.1 z j i l →
        IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
        σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
          ‖siteVec Y.N j - siteVec Y.N l‖ ∧
        ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
        σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
          ‖siteVec Y.N i - siteVec Y.N l‖ ∧
        wH (scatW (Y.S q.1)) j i ≤ Real.exp (-H) / 4 ∧
        wH (scatW (Y.S q.1)) i l < Real.exp (-H) ^ 2 / 2 * wH (scatW (Y.S q.1)) j l)
    (hst : IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
          σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
            ‖siteVec Y.N j - siteVec Y.N l‖ ∧
          ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
          Real.exp (-H) / 4 ≤ wH (scatW (Y.S q.1)) j l → st q.1 z j l)
    (han : IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
          (σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
            ‖siteVec Y.N j - siteVec Y.N l‖ ∧
          ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
          wH (scatW (Y.S q.1)) j l ≤ 4 / Real.exp (-H) ^ 2 * Y.εf) → an j l) :
    (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l else 0) ≤
      16 / (min σ₀ 1 ^ 3 * H) * (scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j l *
        scatP (Y.S q.1) j i * (Y.wt q z l i * Real.posLog (min (clipAmax Y.εf⁻¹ (Y.S q.1) l j)
          (clipAmax Y.εf⁻¹ (Y.S q.1) j i) / (clipAmax Y.εf⁻¹ (Y.S q.1) l i +
            clipAmax Y.εf⁻¹ (Y.S q.1) l j * clipAmax Y.εf⁻¹ (Y.S q.1) j i)) +
        Y.wt q z l j * Real.posLog (clipAmax Y.εf⁻¹ (Y.S q.1) l j /
          clipAmax Y.εf⁻¹ (Y.S q.1) j i))) +
      (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ st q.1 z j l then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l else 0) +
      (if an j l then
        Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l else 0) := by
  set S := Y.S q.1 with hSd
  set b := Y.b₀ q.1.2 + z with hbd
  set R := rowRadius S Y.beta b j with hRd
  set E := Real.exp (-H) with hEd
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hG := srv_spread hA hAmb
  have hT := hA.symm q.1
  have hεf0 := hA.εf_pos
  have hcσ : 0 < min σ₀ 1 ^ 3 := pow_pos (lt_min hσ₀ one_pos) 3
  have hR := srv_rowRadius_pos (Y := Y) S Y.beta b j
  have hc : ∀ k k', clipAmax Y.εf⁻¹ S k k' = max (wH (scatW S) k k') Y.εf := fun k k' => by
    unfold clipAmax; rw [inv_inv]
  have hP0 := srv_P_nonneg S
  have hα0 := srv_alpha_nonneg S j
  have hK0 : 0 ≤ Y.G q.2 j * fsQ Y.beta b R :=
    mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _)
  have hT0 : 0 ≤ Y.G q.2 j * fsQ Y.beta b R * scatAlpha S j * scatP S j i * scatP S j l :=
    mul_nonneg (mul_nonneg (mul_nonneg hK0 hα0) (hP0 j i)) (hP0 j l)
  set L1 := Real.posLog (min (clipAmax Y.εf⁻¹ S l j) (clipAmax Y.εf⁻¹ S j i) /
    (clipAmax Y.εf⁻¹ S l i + clipAmax Y.εf⁻¹ S l j * clipAmax Y.εf⁻¹ S j i)) with hL1
  set L2 := Real.posLog (clipAmax Y.εf⁻¹ S l j / clipAmax Y.εf⁻¹ S j i) with hL2
  have hL10 : 0 ≤ L1 := Real.posLog_nonneg
  have hL20 : 0 ≤ L2 := Real.posLog_nonneg
  have hwt : ∀ k k', 0 ≤ Y.wt q z k k' := fun k k' => by
    rw [srv_wt_eq]; exact mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _)
  have hX0 : 0 ≤ 16 / (min σ₀ 1 ^ 3 * H) * (scatAlpha S j * scatP S j l * scatP S j i *
      (Y.wt q z l i * L1 + Y.wt q z l j * L2)) := by
    have := hwt l i; have := hwt l j; have := hP0 j l; have := hP0 j i; positivity
  split_ifs with h1 h2 h3 h3 <;> try linarith
  · -- the case `h_{jl} < η` and `h_{jl} > A_f ε_f`: the loss carries the term
    obtain ⟨hEj, hs⟩ := h1
    obtain ⟨hwin, hlo, hhi, hil, hji, hθ⟩ := hsel hs
    have hjl : wH (scatW S) j l < E / 4 := by
      by_contra hc'; push Not at hc'; exact h2 ⟨hEj, hst ⟨hwin, hlo, hhi, hc'⟩⟩
    have hfl : 4 * Y.εf < E ^ 2 * wH (scatW S) j l := by
      by_contra hc'; push Not at hc'
      refine h3 (han ⟨hwin, hlo, hhi, ?_⟩)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hbad : H < L1 + L2 := by
      by_contra hc'
      push Not at hc'
      have e1 := srv_le_of_posLog (show L1 ≤ H by linarith)
      have e2 := srv_le_of_posLog (show L2 ≤ H by linarith)
      have hEi : Real.exp H = E⁻¹ := by rw [hEd, Real.exp_neg, inv_inv]
      rw [hEi] at e1
      rw [hEi] at e2
      rw [hc, hc, hc, srv_wH_symm hT l j, srv_wH_symm hT l i] at e1
      rw [hc, hc, srv_wH_symm hT l j] at e2
      have := srv_core hεf0 hE hE1 hji hjl hεf hfl e1 e2
      linarith
    have hhar : Y.G q.2 j ≤ 16 * Y.G q.2 l :=
      srv_harnack hA hAmb hA1 hhA q.1 q.2 hz hwin.2 hhi
    have hQi : min σ₀ 1 ^ 3 * fsQ Y.beta b R ≤ fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N i‖ := by
      rw [norm_sub_rev]; exact srv_Q_low hβ hβ8 hσ₀ hR hil
    have hQj : min σ₀ 1 ^ 3 * fsQ Y.beta b R ≤ fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N j‖ := by
      rw [norm_sub_rev]; exact srv_Q_low hβ hβ8 hσ₀ hR hlo
    have hGl := hG.nonneg q.2 l
    have hGj := hG.nonneg q.2 j
    have hQR := srv_Q_nonneg hβ.le b R
    have key : min σ₀ 1 ^ 3 * H * (Y.G q.2 j * fsQ Y.beta b R) ≤
        16 * (Y.wt q z l i * L1 + Y.wt q z l j * L2) := by
      rw [srv_wt_eq, srv_wt_eq]
      have k1 : min σ₀ 1 ^ 3 * (Y.G q.2 j * fsQ Y.beta b R) ≤
          16 * (Y.G q.2 l * fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N i‖) := by
        calc min σ₀ 1 ^ 3 * (Y.G q.2 j * fsQ Y.beta b R)
            = Y.G q.2 j * (min σ₀ 1 ^ 3 * fsQ Y.beta b R) := by ring
          _ ≤ (16 * Y.G q.2 l) * fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N i‖ :=
              mul_le_mul hhar hQi (by positivity) (by positivity)
          _ = _ := by ring
      have k2 : min σ₀ 1 ^ 3 * (Y.G q.2 j * fsQ Y.beta b R) ≤
          16 * (Y.G q.2 l * fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N j‖) := by
        calc min σ₀ 1 ^ 3 * (Y.G q.2 j * fsQ Y.beta b R)
            = Y.G q.2 j * (min σ₀ 1 ^ 3 * fsQ Y.beta b R) := by ring
          _ ≤ (16 * Y.G q.2 l) * fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N j‖ :=
              mul_le_mul hhar hQj (by positivity) (by positivity)
          _ = _ := by ring
      have hK' : 0 ≤ min σ₀ 1 ^ 3 * (Y.G q.2 j * fsQ Y.beta b R) := by positivity
      calc min σ₀ 1 ^ 3 * H * (Y.G q.2 j * fsQ Y.beta b R)
          ≤ min σ₀ 1 ^ 3 * (L1 + L2) * (Y.G q.2 j * fsQ Y.beta b R) := by gcongr
        _ = min σ₀ 1 ^ 3 * (Y.G q.2 j * fsQ Y.beta b R) * L1 +
            min σ₀ 1 ^ 3 * (Y.G q.2 j * fsQ Y.beta b R) * L2 := by ring
        _ ≤ 16 * (Y.G q.2 l * fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N i‖) * L1 +
            16 * (Y.G q.2 l * fsQ Y.beta b ‖siteVec Y.N l - siteVec Y.N j‖) * L2 := by gcongr
        _ = _ := by ring
    have hK : Y.G q.2 j * fsQ Y.beta b R ≤
        16 / (min σ₀ 1 ^ 3 * H) * (Y.wt q z l i * L1 + Y.wt q z l j * L2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hPP : 0 ≤ scatAlpha S j * scatP S j l * scatP S j i := by
      have := hP0 j l; have := hP0 j i; positivity
    calc Y.G q.2 j * fsQ Y.beta b R * scatAlpha S j * scatP S j i * scatP S j l
        = Y.G q.2 j * fsQ Y.beta b R * (scatAlpha S j * scatP S j l * scatP S j i) := by ring
      _ ≤ 16 / (min σ₀ 1 ^ 3 * H) * (Y.wt q z l i * L1 + Y.wt q z l j * L2) *
          (scatAlpha S j * scatP S j l * scatP S j i) := mul_le_mul_of_nonneg_right hK hPP
      _ = _ := by ring

/-- (44.15) [eq:FS14] at one step: `𝓕μ(sel) ≤ (16/(c_σH))⟨loss⟩ + 𝓕ν(h_{jl} ≥ η) + ⟨(44.4)⟩`,
with `η = e^{−H}/4`, `θ = e^{−2H}/2`, `A_f = 4e^{2H}` and `c_σ = min(σ₀, 1)³`. -/
private theorem srv_rp_brk (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {a σ₀ A H : ℝ} (hσ₀ : 0 < σ₀) (hA1 : 1 ≤ A) (hH : 0 < H)
    (hhA : Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3)
    (hεf : Y.εf ≤ Real.exp (-H) / 4) :
    Y.mu (fun p z j' i l =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S p)) j' i ≤ Real.exp (-H) / 4 ∧
      wH (scatW (Y.S p)) i l < Real.exp (-H) ^ 2 / 2 * wH (scatW (Y.S p)) j' l) ≤
    16 / (min σ₀ 1 ^ 3 * H) * Y.brk (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z)) +
      Y.nu (fun p z j' i =>
        IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
        σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
        ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
        Real.exp (-H) / 4 ≤ wH (scatW (Y.S p)) j' i) +
      Y.brk (fun q z => fsAnnulus (Y.S q.1) (Y.G q.2) Y.beta (Y.b₀ q.1.2 + z) Y.h a σ₀ A
        (4 / Real.exp (-H) ^ 2) Y.εf) := by
  have hS := srv_S_meas hA
  have hb := srv_b_meas hA
  have hG := srv_spread hA hAmb
  have gL := srv_loss_good hA hAmb hβ.le
  have gN := srv_nu_good hA hAmb hβ hβ8 (fun p z j' i =>
    IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
    σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
    ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
    Real.exp (-H) / 4 ≤ wH (scatW (Y.S p)) j' i) fun j i => by
      have hR := srv_R_meas hS hb hβ hβ8 j
      exact (srv_win_meas hS hb hβ hβ8 a Y.h j).inter
        ((measurableSet_le (measurable_const.mul hR) measurable_const).inter
        ((measurableSet_le measurable_const (measurable_const.mul hR)).inter
        (measurableSet_le measurable_const (srv_wH_meas hS j i))))
  have gA := srv_ann_good hA hAmb hβ hβ8 a σ₀ A (4 / Real.exp (-H) ^ 2)
  unfold FSData.mu
  unfold FSData.nu at gN ⊢
  refine srv_brk_le3 hA hAmb.Z_pos.le _ gL.1 gN.1 gA fun q z hz => ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg
      fun l _ => ?_
    split_ifs
    · have := hG.nonneg q.2 j
      have := srv_Q_nonneg hβ.le (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j)
      have := srv_alpha_nonneg (Y.S q.1) j
      have := srv_P_nonneg (Y.S q.1) j i
      have := srv_P_nonneg (Y.S q.1) j l
      positivity
    · exact le_rfl
  have hK : ∀ j, 0 ≤ Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
      (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) := fun j =>
    mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _)
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum
    fun l _ => srv_rp_term hA hAmb hβ hβ8 hσ₀ hA1 hH hhA hεf q hz j i l
      (fun p z j' i l => IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
        σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N l‖ ∧
        ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
        σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
        wH (scatW (Y.S p)) j' i ≤ Real.exp (-H) / 4 ∧
        wH (scatW (Y.S p)) i l < Real.exp (-H) ^ 2 / 2 * wH (scatW (Y.S p)) j' l)
      (fun p z j' i => IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
        σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
        ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
        Real.exp (-H) / 4 ≤ wH (scatW (Y.S p)) j' i)
      (fun j l => IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
        (σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
        ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
        wH (scatW (Y.S q.1)) j l ≤ 4 / Real.exp (-H) ^ 2 * Y.εf)) id id id).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
  · unfold lossPmax
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
  · exact srv_sum_l (Y.S q.1) _ hK _ _
  · refine (srv_sum_l0 (Y.S q.1) _ hK _).trans (le_of_eq ?_)
    unfold fsAnnulus
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hw
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hw, true_and]
      split_ifs <;> simp
    · simp [hw]

/-- A selected term splits along a cover `P → Q₁ ∨ Q₂` of its selection. -/
private theorem srv_split {e : ℝ} {P Q₁ Q₂ : Prop} {x : ℝ} (hx : 0 ≤ x) (h : P → Q₁ ∨ Q₂) :
    (if 0 < e ∧ P then x else 0) ≤
      (if 0 < e ∧ Q₁ then x else 0) + (if 0 < e ∧ Q₂ then x else 0) := by
  split_ifs with h1 h2 h3 h3 <;> try linarith
  exact absurd ⟨h1.1, (h h1.2).resolve_left fun hq => h2 ⟨h1.1, hq⟩⟩ h3

/-- (44.15) [eq:FS14] for `i` in a fixed annulus at one step: the selection without
`h_{ji} ≤ η` is covered by the selection of (44.15) and the strong links `h_{ji} ≥ η`. -/
private theorem srv_near_brk (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a σ₀ A σ₁ A₁ θ η : ℝ) :
    Y.mu (fun p z j' i l =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      σ₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S p)) i l < θ * wH (scatW (Y.S p)) j' l) ≤
    Y.mu (fun p z j' i l =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S p)) j' i ≤ η ∧
      wH (scatW (Y.S p)) i l < θ * wH (scatW (Y.S p)) j' l) +
    Y.nu (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      η ≤ wH (scatW (Y.S p)) j' i) := by
  have hG := srv_spread hA hAmb
  have gM := srv_mu_good hA hAmb hβ hβ8 (fun p z j' i l =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S p)) j' i ≤ η ∧
      wH (scatW (Y.S p)) i l < θ * wH (scatW (Y.S p)) j' l) fun j i l =>
    (srv_mW hA hβ hβ8 a j).inter ((measurableSet_le (srv_mR hA hβ hβ8 σ₀ j) measurable_const).inter
      ((measurableSet_le measurable_const (srv_mR hA hβ hβ8 A j)).inter
      ((measurableSet_le (srv_mR hA hβ hβ8 σ₀ j) measurable_const).inter
      ((measurableSet_le (srv_mH hA j i) measurable_const).inter
      (measurableSet_lt (srv_mH hA i l) (measurable_const.mul (srv_mH hA j l)))))))
  have gN := srv_nu_good hA hAmb hβ hβ8 (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      η ≤ wH (scatW (Y.S p)) j' i) fun j i =>
    (srv_mW hA hβ hβ8 a j).inter ((measurableSet_le (srv_mR hA hβ hβ8 σ₁ j) measurable_const).inter
      ((measurableSet_le measurable_const (srv_mR hA hβ hβ8 A₁ j)).inter
      (measurableSet_le measurable_const (srv_mH hA j i))))
  unfold FSData.mu FSData.nu
  refine (srv_brk_le2 hA hAmb.Z_pos.le 1 1 gM.1 gN.1 ?_).trans
    (le_of_eq (by rw [one_mul, one_mul]))
  intro q z _
  have hK : ∀ j, 0 ≤ Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
      (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) := fun j =>
    mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _)
  have hT : ∀ j i l, 0 ≤ Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
      (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatAlpha (Y.S q.1) j *
        scatP (Y.S q.1) j i * scatP (Y.S q.1) j l := fun j i l =>
    mul_nonneg (mul_nonneg (mul_nonneg (hK j) (srv_alpha_nonneg _ j)) (srv_P_nonneg _ j i))
      (srv_P_nonneg _ j l)
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun l _ => by split_ifs; exacts [hT j i l, le_rfl], ?_⟩
  rw [one_mul, one_mul]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum
    fun l _ => srv_split (hT j i l) (Q₁ := IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S q.1)) j i ≤ η ∧
      wH (scatW (Y.S q.1)) i l < θ * wH (scatW (Y.S q.1)) j l)
      (Q₂ := IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      σ₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      η ≤ wH (scatW (Y.S q.1)) j i) fun h => ?_).trans ?_
  · obtain ⟨hw, h1, h2, h3, h4, h5, h6⟩ := h
    by_cases hji : wH (scatW (Y.S q.1)) j i ≤ η
    · exact Or.inl ⟨hw, h1, h2, h5, hji, h6⟩
    · exact Or.inr ⟨hw, h3, h4, (not_le.1 hji).le⟩
  simp only [Finset.sum_add_distrib]
  exact add_le_add le_rfl (srv_sum_i (Y.S q.1) _ hK _ _)

end RevStep

/-! ### The forward portion of (44.17) [eq:FS16] for one row -/

section Forward

/-- Points of `ℝ⁴` with the same cell `⌊(x − c)/s⌋` are at distance less than `2s`. -/
private theorem srv_cell_near {x y c : EuclideanSpace ℝ (Fin 4)} {s : ℝ} (hs : 0 < s)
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
private theorem srv_cells {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ l, 0 ≤ P l)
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
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, srv_cell_near (c := c) hs ?_⟩
    rw [← hgi₀] at hgi
    exact hgi
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact hp₀

/-- `t ≤ t^{2−γ}/√A` for `t ≥ A ≥ 1` and `γ ≤ 1/2`. -/
private theorem srv_tail_pt {t A γ : ℝ} (hA : 1 ≤ A) (ht : A ≤ t) (hγ : γ ≤ 1 / 2) :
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
private theorem srv_fwd_core {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ l, 0 ≤ P l)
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
        have key := srv_tail_pt hA₁ ht hγ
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

/-! ### The forward portion of (44.17) [eq:FS16] at one step -/

section FwdStep

open scoped Classical

variable {Y : FSData}

/-- (44.17) [eq:FS16] for the pairs of one row `j`: the pairs with a small forward portion are
charged to a large centroid or, through the cell count, to `M p₀` times the row mass. -/
private theorem srv_fwd_row (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {a σ₀ A p₀ m A₁ : ℝ} (hσ₀ : 0 < σ₀) (hp₀ : 0 < p₀)
    (hm : m = 7 / 16 * p₀ * σ₀) (hA₁ : 1 ≤ A₁) (hA₁m : 24 / m ≤ Real.sqrt A₁) (K : ℕ)
    (hK : 16 * A / σ₀ ≤ K) (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j : Site Y.N)
    (selB selC selT : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (hB : ∀ i, selB q.1 z j i →
      IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          m / 4 * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
            inner ℝ (siteVec Y.N l - siteVec Y.N j)
              (‖siteVec Y.N j - siteVec Y.N i‖⁻¹ • (siteVec Y.N j - siteVec Y.N i)) ∧
          ‖siteVec Y.N j - siteVec Y.N l‖ ≤
            A₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j),
        scatP (Y.S q.1) j l < m / (2 * A₁))
    (hC : IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      m * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j <
        ‖∑ i, scatP (Y.S q.1) j i • (siteVec Y.N i - siteVec Y.N j)‖ → ∀ i, selC q.1 z j i)
    (hT : ∀ i, selT q.1 z j i) :
    ∑ i, (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selB q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) ≤
    (∑ i, (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selC q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0)) +
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K).card : ℝ) * p₀ *
    ∑ i, (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selT q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) := by
  set S := Y.S q.1 with hSd
  set b := Y.b₀ q.1.2 + z with hbd
  set R := rowRadius S Y.beta b j with hRd
  set KK := Y.G q.2 j * fsQ Y.beta b R with hKK
  set M := ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K).card : ℝ) with hMd
  have hG := srv_spread hA hAmb
  have hK0 : 0 ≤ KK := mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _)
  have hW0 := srv_W_nonneg S j
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hRp : 0 < R := srv_rowRadius_pos S Y.beta b j
  have hCs : 0 ≤ ∑ i, (if 0 < fsE S Y.beta b j ∧ selC q.1 z j i then KK * scatW S j i else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs; exacts [mul_nonneg hK0 (hW0 i), le_rfl]
  by_cases hE : 0 < fsE S Y.beta b j
  swap
  · simp only [hE, false_and, ite_false, Finset.sum_const_zero, mul_zero, add_zero, le_refl]
  by_cases hc : IsWindowRow S Y.beta b a Y.h j ∧
      m * R < ‖∑ i, scatP S j i • (siteVec Y.N i - siteVec Y.N j)‖
  · have hTs : 0 ≤ M * p₀ * ∑ i, (if 0 < fsE S Y.beta b j ∧ selT q.1 z j i then
        KK * scatW S j i else 0) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
      split_ifs; exacts [mul_nonneg hK0 (hW0 i), le_rfl]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_add_of_nonneg_right hTs)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨hE, hC hc i⟩ h2
    · exact mul_nonneg hK0 (hW0 i)
    · exact le_rfl
  -- the bad pairs lie in the cells of small mass
  set Bd : Site Y.N → Prop := fun i => ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * R ∧
    ∑ l ∈ Finset.univ.filter (fun l => ‖siteVec Y.N l - siteVec Y.N i‖ < 2 * (σ₀ * R / 16)),
      scatP S j l < p₀ with hBdd
  have hm0 : 0 < m := by rw [hm]; positivity
  have hterm : ∀ i, (if 0 < fsE S Y.beta b j ∧ selB q.1 z j i then KK * scatW S j i else 0) ≤
      if Bd i then KK * scatW S j i else 0 := fun i => by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨hw, hlo, hhi, hpor⟩ := hB i h1.2
      have hcen : ‖∑ i, scatP S j i • (siteVec Y.N i - siteVec Y.N j)‖ ≤ m * R := by
        by_contra hc'; push Not at hc'; exact hc ⟨hw, hc'⟩
      have hnear : p₀ ≤ ∑ l ∈ Finset.univ.filter
          (fun l => ‖siteVec Y.N l - siteVec Y.N i‖ < 2 * (σ₀ * R / 16)), scatP S j l := by
        by_contra hc'; push Not at hc'; exact h2 ⟨hhi, hc'⟩
      have hγ : Y.beta / Real.log 2 ≤ 1 / 2 := by
        have := Real.log_two_gt_d9
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have := srv_fwd_core (fun l => scatP S j l) (srv_P_nonneg S j) (srv_sumP_le S j)
        (siteVec Y.N) j i hRp hσ₀ hγ hA₁ hm hm0 hA₁m
        (rowRadius_spec S hβ hβ8 hE).2.2.2 hcen hlo hnear
      linarith
    · exact mul_nonneg hK0 (hW0 i)
    · exact le_rfl
  have hcell := srv_cells (fun l => scatP S j l) (srv_P_nonneg S j) (siteVec Y.N)
    (siteVec Y.N j) (s := σ₀ * R / 16) (ρ := A * R) (by positivity) hp₀.le K
    (by rw [div_le_iff₀ hσ₀] at hK; nlinarith) Bd fun i h => h
  have hsumT : ∑ i, (if 0 < fsE S Y.beta b j ∧ selT q.1 z j i then KK * scatW S j i else 0) =
      KK * scatAlpha S j := by
    rw [show scatAlpha S j = ∑ i, scatW S j i from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hE, hT i, and_self, ite_true]
  rw [hsumT]
  calc ∑ i, (if 0 < fsE S Y.beta b j ∧ selB q.1 z j i then KK * scatW S j i else 0)
      ≤ ∑ i, (if Bd i then KK * scatW S j i else 0) := Finset.sum_le_sum fun i _ => hterm i
    _ = KK * scatAlpha S j * ∑ i ∈ Finset.univ.filter Bd, scatP S j i := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [srv_W_eq S j i]; ring
        · ring
    _ ≤ KK * scatAlpha S j * (M * p₀) :=
        mul_le_mul_of_nonneg_left hcell (mul_nonneg hK0 (srv_alpha_nonneg S j))
    _ ≤ _ := by nlinarith [mul_nonneg hK0 (srv_alpha_nonneg S j)]

/-- (44.17) [eq:FS16] at one step: `𝓕ν(small forward portion) ≤ 𝓕ν(large centroid) + M p₀ 𝓕ν₀`. -/
private theorem srv_fwd_brk (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {a σ₀ A p₀ m A₁ : ℝ} (hσ₀ : 0 < σ₀) (hp₀ : 0 < p₀)
    (hm : m = 7 / 16 * p₀ * σ₀) (hA₁ : 1 ≤ A₁) (hA₁m : 24 / m ≤ Real.sqrt A₁) (K : ℕ)
    (hK : 16 * A / σ₀ ≤ K) :
    Y.nu (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          m / 4 * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤
            inner ℝ (siteVec Y.N l - siteVec Y.N j')
              (‖siteVec Y.N j' - siteVec Y.N i‖⁻¹ • (siteVec Y.N j' - siteVec Y.N i)) ∧
          ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j'),
        scatP (Y.S p) j' l < m / (2 * A₁)) ≤
    Y.nu (fun p z j' _ =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      m * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' <
        ‖∑ i, scatP (Y.S p) j' i • (siteVec Y.N i - siteVec Y.N j')‖) +
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K).card : ℝ) * p₀ *
      Y.nu (fun _ _ _ _ => True) := by
  have hS := srv_S_meas hA
  have hG := srv_spread hA hAmb
  have gC := srv_nu_good hA hAmb hβ hβ8 (fun p z j' _ =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      m * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' <
        ‖∑ i, scatP (Y.S p) j' i • (siteVec Y.N i - siteVec Y.N j')‖) fun j _ => by
    refine (srv_mW hA hβ hβ8 a j).inter (measurableSet_lt (srv_mR hA hβ hβ8 m j) ?_)
    refine Measurable.norm (Finset.measurable_sum _ fun i _ => ?_)
    exact (srv_P_meas hS j i).smul_const _
  have gT := srv_nu_good hA hAmb hβ hβ8 (fun _ _ _ _ => True) fun _ _ => MeasurableSet.univ
  unfold FSData.nu
  refine (srv_brk_le2 hA hAmb.Z_pos.le 1
    (((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K).card : ℝ) * p₀) gC.1 gT.1
    fun q z _ => ⟨?_, ?_⟩).trans (le_of_eq (by rw [one_mul]))
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _))
        (srv_W_nonneg _ _ _)
    · exact le_rfl
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  exact srv_fwd_row hA hAmb hβ hβ8 hσ₀ hp₀ hm hA₁ hA₁m K hK q z j
    (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          m / 4 * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤
            inner ℝ (siteVec Y.N l - siteVec Y.N j')
              (‖siteVec Y.N j' - siteVec Y.N i‖⁻¹ • (siteVec Y.N j' - siteVec Y.N i)) ∧
          ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j'),
        scatP (Y.S p) j' l < m / (2 * A₁))
    (fun p z j' _ =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      m * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' <
        ‖∑ i, scatP (Y.S p) j' i • (siteVec Y.N i - siteVec Y.N j')‖)
    (fun _ _ _ _ => True) (fun _ h => h) (fun h _ => h) (fun _ => trivial)

end FwdStep

/-! ### The uniform targets of (44.16) [eq:FS15] at one step -/

section UnifStep

open scoped Classical

/-- §44.1.5: a point `l` of the forward portion `(X_l − X_j)·v ≥ t`, `v = (X_j − X_i)/r_{ij}`,
has `r_{jl} ≥ t` and `r_{il} ≥ t + r_{ij}`. -/
private theorem srv_geo {xi xj xl : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (hr : 0 < ‖xj - xi‖)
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

variable {Y : FSData}

/-- (44.16) [eq:FS15] for one annular pair `(j, i)`: outside the large reverse rows, the small
forward portions and the rejected links, `i ∈ 𝒰(R_j)` with `c = θ p₁ min(σ₀, 1)³/4`. -/
private theorem srv_unif_term (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {a σ₀ A C₁ b₁ p₁ A₁ θ c : ℝ} (hσ₀ : 0 < σ₀) (hb₁ : 0 < b₁)
    (hp₁ : 0 < p₁) (hθ : 0 < θ) (hc : c = θ * p₁ * min σ₀ 1 ^ 3 / 4)
    (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j i : Site Y.N)
    (selU selR selF : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (selN : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Site Y.N → Prop)
    (selS : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (hU : selU q.1 z j i →
      IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      ¬ (c * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) ≤
          fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i ∧
        fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i ≤ C₁ * fsQ Y.beta (Y.b₀ q.1.2 + z)
          (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) ∧
        c ≤ rowQR (scatW (Y.S q.1)) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) i))
    (hR : IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      C₁ * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) <
        fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i → selR q.1 z j i)
    (hF : IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          b₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤
            inner ℝ (siteVec Y.N l - siteVec Y.N j)
              (‖siteVec Y.N j - siteVec Y.N i‖⁻¹ • (siteVec Y.N j - siteVec Y.N i)) ∧
          ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j),
        scatP (Y.S q.1) j l < p₁ → selF q.1 z j i)
    (hN : ∀ l, IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      b₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      σ₀ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      b₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S q.1)) i l < θ * wH (scatW (Y.S q.1)) j l → selN q.1 z j i l)
    (hS : ∀ l, IsWindowRow (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h j ∧
      b₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
      1 / 2 ≤ wH (scatW (Y.S q.1)) j l → selS q.1 z j l) :
    (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selU q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) ≤
    (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ selR q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) +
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
  have hG := srv_spread hA hAmb
  have hT := hA.symm q.1
  have hK0 : 0 ≤ KK := mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _)
  have hRp : 0 < R := srv_rowRadius_pos S Y.beta b j
  have hP0 := srv_P_nonneg S
  have hα0 := srv_alpha_nonneg S j
  have hKW : 0 ≤ KK * scatW S j i := mul_nonneg hK0 (srv_W_nonneg S j i)
  have hT0 : ∀ l, 0 ≤ KK * scatAlpha S j * scatP S j i * scatP S j l := fun l =>
    mul_nonneg (mul_nonneg (mul_nonneg hK0 hα0) (hP0 j i)) (hP0 j l)
  have hsum0 : 0 ≤ ∑ l, ((if 0 < fsE S Y.beta b j ∧ selN q.1 z j i l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0) +
      (if 0 < fsE S Y.beta b j ∧ selS q.1 z j l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0)) :=
    Finset.sum_nonneg fun l _ => add_nonneg (by split_ifs; exacts [hT0 l, le_rfl])
      (by split_ifs; exacts [hT0 l, le_rfl])
  have hRs : 0 ≤ (if 0 < fsE S Y.beta b j ∧ selR q.1 z j i then KK * scatW S j i else 0) := by
    split_ifs; exacts [hKW, le_rfl]
  have hFs : 0 ≤ (if 0 < fsE S Y.beta b j ∧ selF q.1 z j i then KK * scatW S j i else 0) := by
    split_ifs; exacts [hKW, le_rfl]
  have hX : 0 ≤ 2 / p₁ * ∑ l, ((if 0 < fsE S Y.beta b j ∧ selN q.1 z j i l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0) +
      (if 0 < fsE S Y.beta b j ∧ selS q.1 z j l then
      KK * scatAlpha S j * scatP S j i * scatP S j l else 0)) := mul_nonneg (by positivity) hsum0
  by_cases hsel : 0 < fsE S Y.beta b j ∧ selU q.1 z j i
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsel)]; linarith
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  obtain ⟨hE, hu⟩ := hsel
  obtain ⟨hw, hlo, hhi, hnU⟩ := hU hu
  by_cases hrev : C₁ * fsQ Y.beta b R < fsE S Y.beta b i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 < fsE S Y.beta b j ∧ selR q.1 z j i from
      ⟨hE, hR ⟨hw, hlo, hhi, hrev⟩⟩))]; linarith
  by_cases hfwd : ∑ l ∈ Finset.univ.filter (fun l => b₁ * R ≤
      inner ℝ (siteVec Y.N l - siteVec Y.N j)
        (‖siteVec Y.N j - siteVec Y.N i‖⁻¹ • (siteVec Y.N j - siteVec Y.N i)) ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * R), scatP S j l < p₁
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 < fsE S Y.beta b j ∧ selF q.1 z j i from
      ⟨hE, hF ⟨hw, hlo, hhi, hfwd⟩⟩))]; linarith
  push Not at hrev hfwd
  set por := Finset.univ.filter (fun l => b₁ * R ≤
      inner ℝ (siteVec Y.N l - siteVec Y.N j)
        (‖siteVec Y.N j - siteVec Y.N i‖⁻¹ • (siteVec Y.N j - siteVec Y.N i)) ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * R) with hpord
  have hr : 0 < ‖siteVec Y.N j - siteVec Y.N i‖ := lt_of_lt_of_le (by positivity) hlo
  have hgeo : ∀ l ∈ por, b₁ * R ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * R ∧
      b₁ * R + σ₀ * R ≤ ‖siteVec Y.N i - siteVec Y.N l‖ := fun l hl => by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hl).2
    obtain ⟨g1, g2⟩ := srv_geo hr h1
    exact ⟨g1, h2, by linarith⟩
  set ρ := ∑ l ∈ por, (if wH (scatW S) i l < θ * wH (scatW S) j l ∨ 1 / 2 ≤ wH (scatW S) j l
    then scatP S j l else 0) with hρd
  by_cases hρ : p₁ / 2 ≤ ρ
  · -- the rejected links carry the pair
    have hW : scatW S j i = scatAlpha S j * scatP S j i := srv_W_eq S j i
    have h1 : KK * scatW S j i ≤ 2 / p₁ * (KK * scatW S j i * ρ) := by
      rw [show 2 / p₁ * (KK * scatW S j i * ρ) = KK * scatW S j i * (2 / p₁ * ρ) by ring]
      refine le_mul_of_one_le_right hKW ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hp₁]; linarith
    have h2 : KK * scatW S j i * ρ ≤ ∑ l, ((if 0 < fsE S Y.beta b j ∧ selN q.1 z j i l then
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
  · -- otherwise `i ∈ 𝒰(R_j)`
    exfalso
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
              exact srv_P_transfer hT hθ.le i j l hrej.2 hrej.1
    have hcσ : 0 < min σ₀ 1 ^ 3 := pow_pos (lt_min hσ₀ one_pos) 3
    have hQR := srv_Q_nonneg hβ.le b R
    -- the lower bounds on `E_i` and `q_i(R_j)`
    have hEi : c * fsQ Y.beta b R ≤ fsE S Y.beta b i := by
      calc c * fsQ Y.beta b R = (θ / 2 * (p₁ / 2)) * (min σ₀ 1 ^ 3 * fsQ Y.beta b R) := by
            rw [hc]; ring
        _ ≤ (∑ l ∈ por, scatP S i l) * (min σ₀ 1 ^ 3 * fsQ Y.beta b R) :=
            mul_le_mul_of_nonneg_right htr (by positivity)
        _ = ∑ l ∈ por, scatP S i l * (min σ₀ 1 ^ 3 * fsQ Y.beta b R) := Finset.sum_mul _ _ _
        _ ≤ ∑ l ∈ por, scatP S i l * fsQ Y.beta b ‖siteVec Y.N i - siteVec Y.N l‖ :=
            Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
              (srv_Q_low hβ hβ8 hσ₀ hRp (by linarith [(hgeo l hl).2.2, mul_pos hb₁ hRp]))
              (hP0 i l)
        _ ≤ fsE S Y.beta b i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun l _ _ => mul_nonneg (hP0 i l) (srv_Q_nonneg hβ.le _ _)
    have hmin : min σ₀ 1 ^ 3 ≤ min 1 (σ₀ ^ 2) := by
      rcases le_total σ₀ 1 with h | h
      · rw [min_eq_left h, min_eq_right (by nlinarith)]
        nlinarith [pow_pos hσ₀ 2]
      · rw [min_eq_right h, min_eq_left (by nlinarith)]; norm_num
    have hqi : c ≤ rowQR (scatW S) R i := by
      unfold rowQR
      calc c = (θ / 2 * (p₁ / 2)) * min σ₀ 1 ^ 3 := by rw [hc]; ring
        _ ≤ (∑ l ∈ por, scatP S i l) * min 1 (σ₀ ^ 2) :=
            mul_le_mul htr hmin (by positivity) (Finset.sum_nonneg fun l _ => hP0 i l)
        _ = ∑ l ∈ por, scatP S i l * min 1 (σ₀ ^ 2) := Finset.sum_mul _ _ _
        _ ≤ ∑ l ∈ por, wP (scatW S) i l *
              min 1 (‖siteVec Y.N i - siteVec Y.N l‖ ^ 2 / R ^ 2) :=
            Finset.sum_le_sum fun l hl => by
              refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (hP0 i l)
              rw [le_div_iff₀ (by positivity), ← mul_pow]
              exact pow_le_pow_left₀ (by positivity)
                (by linarith [(hgeo l hl).2.2, mul_pos hb₁ hRp]) 2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun l _ _ => mul_nonneg (hP0 i l) (le_min zero_le_one (by positivity))
    exact hnU ⟨hEi, hrev, hqi⟩

/-- (44.16) [eq:FS15] at one step: `𝓕ν(i ∉ 𝒰(R_j)) ≤ 𝓕ν(E_i > C₁Q(R_j)) +
𝓕ν(small forward portion) + (2/p₁)(𝓕μ(rejected links) + 𝓕ν(h_{jl} ≥ 1/2))`. -/
private theorem srv_unif_brk (hA : Y.Admissible) (hAmb : Y.Ambient) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) {a σ₀ A C₁ b₁ p₁ A₁ θ c : ℝ} (hσ₀ : 0 < σ₀) (hb₁ : 0 < b₁)
    (hp₁ : 0 < p₁) (hθ : 0 < θ) (hc : c = θ * p₁ * min σ₀ 1 ^ 3 / 4)
    (selU selR selF : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (selN : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Site Y.N → Prop)
    (selS : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
    (mR : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selR w.1.1 w.2 j i})
    (mF : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selF w.1.1 w.2 j i})
    (mN : ∀ j i l, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selN w.1.1 w.2 j i l})
    (mS : ∀ j l, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ | selS w.1.1 w.2 j l})
    (hU : ∀ p z j i, selU p z j i →
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
      ¬ (c * fsQ Y.beta (Y.b₀ p.2 + z) (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) ≤
          fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ∧
        fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ≤ C₁ * fsQ Y.beta (Y.b₀ p.2 + z)
          (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) ∧
        c ≤ rowQR (scatW (Y.S p)) (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) i))
    (hR : ∀ p z j i, IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
      C₁ * fsQ Y.beta (Y.b₀ p.2 + z) (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) <
        fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i → selR p z j i)
    (hF : ∀ p z j i, IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤
            inner ℝ (siteVec Y.N l - siteVec Y.N j)
              (‖siteVec Y.N j - siteVec Y.N i‖⁻¹ • (siteVec Y.N j - siteVec Y.N i)) ∧
          ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j),
        scatP (Y.S p) j l < p₁ → selF p z j i)
    (hN : ∀ p z j i l, IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S p)) i l < θ * wH (scatW (Y.S p)) j l → selN p z j i l)
    (hS : ∀ p z j l, IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ ‖siteVec Y.N j - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ∧
      1 / 2 ≤ wH (scatW (Y.S p)) j l → selS p z j l) :
    Y.nu selU ≤ Y.nu selR + Y.nu selF + 2 / p₁ * Y.mu selN + 2 / p₁ * Y.nu selS := by
  have hG := srv_spread hA hAmb
  have gR := srv_nu_good hA hAmb hβ hβ8 selR mR
  have gF := srv_nu_good hA hAmb hβ hβ8 selF mF
  have gN := srv_mu_good hA hAmb hβ hβ8 selN mN
  have gS := srv_nu_good hA hAmb hβ hβ8 selS mS
  unfold FSData.nu FSData.mu
  refine srv_brk_le4 hA hAmb.Z_pos.le (2 / p₁) gR.1 gF.1 gN.1 gS.1 fun q z _ => ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _))
        (srv_W_nonneg _ _ _)
    · exact le_rfl
  have hK : ∀ j, 0 ≤ Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
      (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) := fun j =>
    mul_nonneg (hG.nonneg _ _) (srv_Q_nonneg hβ.le _ _)
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => Finset.sum_le_sum
    fun i (_ : i ∈ Finset.univ) => srv_unif_term hA hAmb hβ hβ8 hσ₀ hb₁ hp₁ hθ hc q z j i
      selU selR selF selN selS (hU q.1 z j i) (hR q.1 z j i) (hF q.1 z j i)
      (fun l => hN q.1 z j i l) (fun l => hS q.1 z j l)
  have h2 := srv_sum_l (Y.S q.1) _ hK (fun j => fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j)
    (fun j l => selS q.1 z j l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / p₁)
  linarith

end UnifStep

/-! ### Sequences of steps -/

section Seq

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- Eventually the step is ambient, with `h ≥ H` and `𝓕 > 0`. -/
private theorem srv_ev (hX : SpatialHyp c₀ CH Kap X) (H : ℝ) :
    ∀ᶠ j in atTop, (X j).Ambient ∧ H ≤ (X j).h ∧ 0 < (X j).FF := by
  filter_upwards [hX.ambient, (Real.tendsto_log_atTop.comp hX.scale).eventually_ge_atTop H,
    hX.mass] with j h1 h2 h3
  exact ⟨h1, h2, (Real.rpow_pos_of_pos (by linarith [h1.D_ge, h1.D_le]) _).trans_le h3.1⟩

/-- `γ = β/log 2 ≤ 1/8` once `h ≥ 12`. -/
private theorem srv_beta {Y : FSData} (hh : 12 ≤ Y.h) : 0 < Y.beta ∧ Y.beta ≤ Real.log 2 / 8 := by
  unfold FSData.beta
  refine ⟨div_pos one_pos (by linarith), ?_⟩
  have := Real.log_two_gt_d9
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- `log₂ A + 16h² ≤ h³` once `h ≥ 17 + |log₂ A|`. -/
private theorem srv_hA {Y : FSData} {A : ℝ} (hh : 17 + |Real.logb 2 A| ≤ Y.h) :
    Real.logb 2 A + 16 * Y.h ^ 2 ≤ Y.h ^ 3 := by
  have h1 := le_abs_self (Real.logb 2 A)
  have h2 := abs_nonneg (Real.logb 2 A)
  have h3 : 1 ≤ Y.h ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hh (sq_nonneg Y.h)
  nlinarith

/-- (44.17) [eq:FS16] along the sequence, with `b₁ = m/4`, `p₁ = m/(2A₁)`,
`m = 7p₀σ₀/16`, `p₀ = ξ/(2(M + 1))` for the cell count `M` and `A₁ = max(1, (24/m)²)`. -/
private theorem srv_forward (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0))
    (a σ₀ A ξ : ℝ) (ha : 0 < a) (ha1 : a < 1) (hσ₀ : 0 < σ₀) (hξ : 0 < ξ) :
    ∃ b₁ p₁ A₁ : ℝ, 0 < b₁ ∧ 0 < p₁ ∧ 1 ≤ A₁ ∧ ∀ᶠ j in atTop, (X j).nu (fun p z j' i =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N i‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N i‖ ≤
        A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          b₁ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
            inner ℝ (siteVec (X j).N l - siteVec (X j).N j')
              (‖siteVec (X j).N j' - siteVec (X j).N i‖⁻¹ •
                (siteVec (X j).N j' - siteVec (X j).N i)) ∧
          ‖siteVec (X j).N j' - siteVec (X j).N l‖ ≤
            A₁ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j'),
        scatP ((X j).S p) j' l < p₁) ≤ ξ * (X j).FF := by
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = ⌈16 * A / σ₀⌉₊ := ⟨_, rfl⟩
  have hK : 16 * A / σ₀ ≤ K := hKd ▸ Nat.le_ceil _
  obtain ⟨M, hMd⟩ : ∃ M : ℝ,
      M = ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K).card : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hMd ▸ Nat.cast_nonneg _
  obtain ⟨p₀, hp₀d⟩ : ∃ p₀ : ℝ, p₀ = ξ / (2 * (M + 1)) := ⟨_, rfl⟩
  have hp₀ : 0 < p₀ := by rw [hp₀d]; positivity
  have hMp : M * p₀ ≤ ξ / 2 := by
    rw [hp₀d, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 7 / 16 * p₀ * σ₀ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  obtain ⟨A₁, hA₁d⟩ : ∃ A₁ : ℝ, A₁ = max 1 ((24 / m) ^ 2) := ⟨_, rfl⟩
  have hA₁ : 1 ≤ A₁ := hA₁d ▸ le_max_left _ _
  have hA₁m : 24 / m ≤ Real.sqrt A₁ := by
    rw [hA₁d]
    calc 24 / m = Real.sqrt ((24 / m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_max_right _ _)
  refine ⟨m / 4, m / (2 * A₁), A₁, by positivity, by positivity, hA₁, ?_⟩
  filter_upwards [srv_ev hX 12, nu_mass hX, (centroid_small hX hZ a m ha ha1 hm0).eventually
    (gt_mem_nhds (by positivity : 0 < ξ / 2))] with j ⟨hAmb, hh, hF⟩ hnu hC
  have hA' := hX.adm j
  generalize X j = Y at hA' hAmb hh hF hnu hC ⊢
  obtain ⟨hβ, hβ8⟩ := srv_beta hh
  rw [div_lt_iff₀ hF] at hC
  have key := srv_fwd_brk hA' hAmb hβ hβ8 (a := a) (A := A) hσ₀ hp₀ hm hA₁ hA₁m K hK
  rw [← hMd] at key
  have hn0 : 0 ≤ Y.nu (fun _ _ _ _ => True) := le_trans (by positivity) hnu.1
  have : M * p₀ * Y.nu (fun _ _ _ _ => True) ≤ ξ / 2 * Y.FF :=
    mul_le_mul hMp hnu.2 hn0 (by positivity)
  linarith

end Seq

/-! ### FS-5 `Profiles/SpatialReverse.lean`: (44.15)–(44.17), `𝒰(R)` -/

section Reverse

open scoped Classical

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- (44.15): for each `ξ > 0` there are `θ, η > 0` with
`μ{j ∈ 𝒥(a), σ₀R_j ≤ r_{jl} ≤ AR_j, r_{il} ≥ σ₀R_j, h_{ji} ≤ η, h_{il} < θh_{jl}} ≤ ξ`,
eventually. -/
theorem reverse_portion (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0))
    (a σ₀ A ξ : ℝ) (ha : 0 < a) (ha1 : a < 1) (hσ₀ : 0 < σ₀) (hA : 1 ≤ A) (hξ : 0 < ξ) :
    ∃ θ η : ℝ, 0 < θ ∧ 0 < η ∧ ∀ᶠ j in atTop, (X j).mu (fun p z j' i l =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N l‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N l‖ ≤
        A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N i - siteVec (X j).N l‖ ∧
      wH (scatW ((X j).S p)) j' i ≤ η ∧
      wH (scatW ((X j).S p)) i l < θ * wH (scatW ((X j).S p)) j' l) ≤ ξ * (X j).FF := by
  have hcσ : 0 < min σ₀ 1 ^ 3 := pow_pos (lt_min hσ₀ one_pos) 3
  obtain ⟨H, hHd⟩ : ∃ H : ℝ, H = 48 * max CH 0 / (min σ₀ 1 ^ 3 * ξ) + 1 := ⟨_, rfl⟩
  have hC0 : 0 ≤ max CH 0 := le_max_right _ _
  have hH : 0 < H := by rw [hHd]; positivity
  have hE : 0 < Real.exp (-H) := Real.exp_pos _
  have hcL : 16 / (min σ₀ 1 ^ 3 * H) * max CH 0 ≤ ξ / 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hHd, mul_add, mul_div_assoc',
      mul_div_mul_comm, div_self hcσ.ne', one_mul]
    have : ξ / 3 * (48 * max CH 0 / ξ) = 16 * max CH 0 := by field_simp; ring
    nlinarith [mul_pos hξ hcσ]
  refine ⟨Real.exp (-H) ^ 2 / 2, Real.exp (-H) / 4, by positivity, by positivity, ?_⟩
  filter_upwards [srv_ev hX (17 + |Real.logb 2 A|), hX.loss,
    (strong_links hX hZ a σ₀ A (Real.exp (-H) / 4) ha ha1 hσ₀ hA (by positivity)).eventually
      (gt_mem_nhds (by positivity : 0 < ξ / 3)),
    (hX.annulus a σ₀ A (4 / Real.exp (-H) ^ 2) ha ha1 hσ₀ hA (by positivity)).eventually
      (gt_mem_nhds (by positivity : 0 < ξ / 3)),
    hX.floor.eventually (gt_mem_nhds (by positivity : 0 < Real.exp (-H) / 4))]
    with j ⟨hAmb, hh, hF⟩ hLo hSt hAn hεf
  have hA' := hX.adm j
  generalize X j = Y at hA' hAmb hh hF hLo hSt hAn hεf ⊢
  have h12 : 12 ≤ Y.h := by linarith [abs_nonneg (Real.logb 2 A)]
  obtain ⟨hβ, hβ8⟩ := srv_beta h12
  have key := srv_rp_brk hA' hAmb hβ hβ8 (a := a) hσ₀ hA hH (srv_hA hh) hεf.le
  rw [div_lt_iff₀ hF] at hSt hAn
  have hL : 16 / (min σ₀ 1 ^ 3 * H) *
      Y.brk (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z)) ≤ ξ / 3 * Y.FF := by
    calc 16 / (min σ₀ 1 ^ 3 * H) * Y.brk (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z))
        ≤ 16 / (min σ₀ 1 ^ 3 * H) * (max CH 0 * Y.FF) :=
          mul_le_mul_of_nonneg_left (hLo.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            hF.le)) (by positivity)
      _ = 16 / (min σ₀ 1 ^ 3 * H) * max CH 0 * Y.FF := by ring
      _ ≤ ξ / 3 * Y.FF := mul_le_mul_of_nonneg_right hcL hF.le
  linarith

/-- (44.15) with `i` in a fixed annulus `[σ₁R_j, A₁R_j]` and no condition on `h_{ji}`. -/
theorem reverse_portion_near (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0))
    (a σ₀ A σ₁ A₁ ξ : ℝ) (ha : 0 < a) (ha1 : a < 1) (hσ₀ : 0 < σ₀) (hA : 1 ≤ A)
    (hσ₁ : 0 < σ₁) (hA₁ : 1 ≤ A₁) (hξ : 0 < ξ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ j in atTop, (X j).mu (fun p z j' i l =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N l‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N l‖ ≤
        A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      σ₁ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N i‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N i‖ ≤
        A₁ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N i - siteVec (X j).N l‖ ∧
      wH (scatW ((X j).S p)) i l < θ * wH (scatW ((X j).S p)) j' l) ≤ ξ * (X j).FF := by
  obtain ⟨θ, η, hθ, hη, hev⟩ := reverse_portion hX hZ a σ₀ A (ξ / 2) ha ha1 hσ₀ hA
    (by positivity)
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [srv_ev hX 12, hev, (strong_links hX hZ a σ₁ A₁ η ha ha1 hσ₁ hA₁ hη).eventually
    (gt_mem_nhds (by positivity : 0 < ξ / 2))] with j ⟨hAmb, hh, hF⟩ h1 h2
  have hA' := hX.adm j
  generalize X j = Y at hA' hAmb hh hF h1 h2 ⊢
  obtain ⟨hβ, hβ8⟩ := srv_beta hh
  rw [div_lt_iff₀ hF] at h2
  have key := srv_near_brk hA' hAmb hβ hβ8 a σ₀ A σ₁ A₁ θ η
  linarith

/-- (44.16): for each `ξ > 0` there are `c > 0`, `C₁` with
`ν{j ∈ 𝒥(a), σ₀R_j ≤ r_{ji} ≤ AR_j, i ∉ 𝒰(R_j)} ≤ ξ`, eventually,
`𝒰(R) = {i : cQ(R) ≤ E_i ≤ C₁Q(R), q_i(R) ≥ c}`. -/
theorem unif_targets (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0))
    (a σ₀ A ξ : ℝ) (ha : 0 < a) (ha1 : a < 1) (hσ₀ : 0 < σ₀) (hA : 1 ≤ A) (hξ : 0 < ξ) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ ∀ᶠ j in atTop, (X j).nu (fun p z j' i =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N i‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N i‖ ≤
        A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      ¬ (c * fsQ (X j).beta ((X j).b₀ p.2 + z)
            (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') ≤
          fsE ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) i ∧
        fsE ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) i ≤ C₁ * fsQ (X j).beta
          ((X j).b₀ p.2 + z) (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') ∧
        c ≤ rowQR (scatW ((X j).S p))
          (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') i)) ≤ ξ * (X j).FF := by
  obtain ⟨K, hK, hrev⟩ := annulus_reverse hX a σ₀ A ha ha1 hσ₀ hA
  obtain ⟨b₁, p₁, A₁, hb₁, hp₁, hA₁, hfwd⟩ := srv_forward hX hZ a σ₀ A (ξ / 4) ha ha1 hσ₀
    (by positivity)
  obtain ⟨θ, hθ, hnear⟩ := reverse_portion_near hX hZ a b₁ A₁ σ₀ A (ξ * p₁ / 16) ha ha1 hb₁
    hA₁ hσ₀ hA (by positivity)
  have hst := strong_links hX hZ a b₁ A₁ (1 / 2) ha ha1 hb₁ hA₁ (by norm_num)
  have hm : 0 < min σ₀ 1 := lt_min hσ₀ one_pos
  refine ⟨θ * p₁ * min σ₀ 1 ^ 3 / 4, 4 * K / ξ, by positivity, by positivity, ?_⟩
  filter_upwards [srv_ev hX 12, hrev (4 * K / ξ) (by positivity), hfwd, hnear,
    hst.eventually (gt_mem_nhds (by positivity : 0 < ξ * p₁ / 16))]
    with j ⟨hAmb, hh, hF⟩ h1 h2 h3 h4
  have hA' := hX.adm j
  generalize X j = Y at hA' hAmb hh hF h1 h2 h3 h4 ⊢
  obtain ⟨hβ, hβ8⟩ := srv_beta hh
  rw [div_lt_iff₀ hF] at h4
  have hS := srv_S_meas hA'
  have hb := srv_b_meas hA'
  have hRm := fun j => srv_R_meas hS hb hβ hβ8 j
  have hFm : ∀ j i, MeasurableSet {w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      ∑ l ∈ Finset.univ.filter (fun l =>
          b₁ * rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j ≤
            inner ℝ (siteVec Y.N l - siteVec Y.N j)
              (‖siteVec Y.N j - siteVec Y.N i‖⁻¹ • (siteVec Y.N j - siteVec Y.N i)) ∧
          ‖siteVec Y.N j - siteVec Y.N l‖ ≤
            A₁ * rowRadius (Y.S w.1.1) Y.beta (Y.b₀ w.1.1.2 + w.2) j),
        scatP (Y.S w.1.1) j l < p₁} := fun j i => by
    simp only [Finset.sum_filter]
    refine measurableSet_lt (Finset.measurable_sum _ fun l _ => Measurable.ite ?_
      (srv_P_meas hS j l) measurable_const) measurable_const
    exact (measurableSet_le (srv_mR hA' hβ hβ8 b₁ j) measurable_const).inter
      (measurableSet_le measurable_const (srv_mR hA' hβ hβ8 A₁ j))
  have key := srv_unif_brk hA' hAmb hβ hβ8 (a := a) (A := A) (C₁ := 4 * K / ξ) (A₁ := A₁)
    hσ₀ hb₁ hp₁ hθ rfl
    (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      ¬ (θ * p₁ * min σ₀ 1 ^ 3 / 4 * fsQ Y.beta (Y.b₀ p.2 + z)
            (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') ≤
          fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ∧
        fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ≤ 4 * K / ξ * fsQ Y.beta
          (Y.b₀ p.2 + z) (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') ∧
        θ * p₁ * min σ₀ 1 ^ 3 / 4 ≤ rowQR (scatW (Y.S p))
          (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') i))
    (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      4 * K / ξ * fsQ Y.beta (Y.b₀ p.2 + z) (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j') <
        fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i)
    (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤
            inner ℝ (siteVec Y.N l - siteVec Y.N j')
              (‖siteVec Y.N j' - siteVec Y.N i‖⁻¹ • (siteVec Y.N j' - siteVec Y.N i)) ∧
          ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j'),
        scatP (Y.S p) j' l < p₁)
    (fun p z j' i l =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S p)) i l < θ * wH (scatW (Y.S p)) j' l)
    (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      1 / 2 ≤ wH (scatW (Y.S p)) j' i)
    (fun j i => (srv_mW hA' hβ hβ8 a j).inter
      ((measurableSet_le (srv_mR hA' hβ hβ8 σ₀ j) measurable_const).inter
      ((measurableSet_le measurable_const (srv_mR hA' hβ hβ8 A j)).inter
      (measurableSet_lt (measurable_const.mul ((srv_Q_meas Y.beta).comp (hb.prodMk (hRm j))))
        (srv_E_meas hS hb Y.beta i)))))
    (fun j i => (srv_mW hA' hβ hβ8 a j).inter
      ((measurableSet_le (srv_mR hA' hβ hβ8 σ₀ j) measurable_const).inter
      ((measurableSet_le measurable_const (srv_mR hA' hβ hβ8 A j)).inter (hFm j i))))
    (fun j i l => (srv_mW hA' hβ hβ8 a j).inter
      ((measurableSet_le (srv_mR hA' hβ hβ8 b₁ j) measurable_const).inter
      ((measurableSet_le measurable_const (srv_mR hA' hβ hβ8 A₁ j)).inter
      ((measurableSet_le (srv_mR hA' hβ hβ8 σ₀ j) measurable_const).inter
      ((measurableSet_le measurable_const (srv_mR hA' hβ hβ8 A j)).inter
      ((measurableSet_le (srv_mR hA' hβ hβ8 b₁ j) measurable_const).inter
      (measurableSet_lt (srv_mH hA' i l) (measurable_const.mul (srv_mH hA' j l)))))))))
    (fun j l => (srv_mW hA' hβ hβ8 a j).inter
      ((measurableSet_le (srv_mR hA' hβ hβ8 b₁ j) measurable_const).inter
      ((measurableSet_le measurable_const (srv_mR hA' hβ hβ8 A₁ j)).inter
      (measurableSet_le measurable_const (srv_mH hA' j l)))))
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
  have e : K / (4 * K / ξ) = ξ / 4 := by field_simp
  rw [e] at h1
  have h3' : 2 / p₁ * Y.mu (fun p z j' i l =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N l‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N l‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      σ₀ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N i - siteVec Y.N l‖ ∧
      wH (scatW (Y.S p)) i l < θ * wH (scatW (Y.S p)) j' l) ≤ ξ / 8 * Y.FF := by
    calc _ ≤ 2 / p₁ * (ξ * p₁ / 16 * Y.FF) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ξ / 8 * Y.FF := by field_simp; ring
  have h4' : 2 / p₁ * Y.nu (fun p z j' i =>
      IsWindowRow (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h j' ∧
      b₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ≤ ‖siteVec Y.N j' - siteVec Y.N i‖ ∧
      ‖siteVec Y.N j' - siteVec Y.N i‖ ≤ A₁ * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j' ∧
      1 / 2 ≤ wH (scatW (Y.S p)) j' i) ≤ ξ / 8 * Y.FF := by
    calc _ ≤ 2 / p₁ * (ξ * p₁ / 16 * Y.FF) := mul_le_mul_of_nonneg_left h4.le (by positivity)
      _ = ξ / 8 * Y.FF := by field_simp; ring
  refine (key.trans (add_le_add (add_le_add (add_le_add h1 h2) h3') h4')).trans ?_
  nlinarith

/-- (44.17): for each `ξ > 0` there are `b₁, p₁ > 0`, `A₁` such that, outside
`ν`-mass `ξ` of annular pairs, `P_j{l : (X_l − X_j)·v ≥ b₁R_j, r_{jl} ≤ A₁R_j} ≥ p₁` with
`v = (X_j − X_i)/r_{ij}`, eventually. -/
theorem forward_portion (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0))
    (a σ₀ A ξ : ℝ) (ha : 0 < a) (ha1 : a < 1) (hσ₀ : 0 < σ₀) (hA : 1 ≤ A) (hξ : 0 < ξ) :
    ∃ b₁ p₁ A₁ : ℝ, 0 < b₁ ∧ 0 < p₁ ∧ 1 ≤ A₁ ∧ ∀ᶠ j in atTop, (X j).nu (fun p z j' i =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N i‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N i‖ ≤
        A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      ∑ l ∈ Finset.univ.filter (fun l =>
          b₁ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
            inner ℝ (siteVec (X j).N l - siteVec (X j).N j')
              (‖siteVec (X j).N j' - siteVec (X j).N i‖⁻¹ •
                (siteVec (X j).N j' - siteVec (X j).N i)) ∧
          ‖siteVec (X j).N j' - siteVec (X j).N l‖ ≤
            A₁ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j'),
        scatP ((X j).S p) j' l < p₁) ≤ ξ * (X j).FF := by
  exact srv_forward hX hZ a σ₀ A ξ ha ha1 hσ₀ hξ

end Reverse

end Anderson2D.Variation
