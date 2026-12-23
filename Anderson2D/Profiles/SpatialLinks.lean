module

public import Anderson2D.Profiles.SpatialStrong

/-!
# Strong links of the spatial lower bound, (44.14)

On a sequence of steps with `D⟨𝒵⟩ = o(𝓕)`, the links of the window rows in a fixed annulus whose
strength `h_{ji}` stays above a fixed level carry a vanishing fraction of `ν`, (44.14).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Bracket

private theorem slk_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem slk_box_sub (N : ℕ) : torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem slk_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem slk_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (slk_box_sub N)) (slk_cpt N).measure_lt_top

private theorem slk_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

variable {X : FSData}

private theorem slk_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) :
    spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

private theorem slk_good_of {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) {M : ℝ}
    (hb : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ M) : spatialProduct_good X Φ :=
  ⟨hm, M, fun q z hz => abs_le.2 ⟨by linarith [(hb q z hz).1, (hb q z hz).2], (hb q z hz).2⟩⟩

/-- Interval integrability in the offset and integrability of the offset integral. -/
private theorem slk_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧ Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (slk_box_fin _).ne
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
      slk_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

private theorem slk_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hii, hHi⟩ := slk_good_int hA hZ hΨ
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

private theorem slk_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

end Bracket

/-! ### Matrix entries and the profile of (44.1) [eq:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem slk_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem slk_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem slk_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem slk_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => slk_W_nonneg S i k

private theorem slk_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (slk_W_nonneg S i k) (slk_alpha_nonneg S i)

private theorem slk_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

/-- `W_{ik} = α_i P_{ik}`. -/
private theorem slk_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => slk_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

end Entries

section Profile

private theorem slk_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem slk_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem slk_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (slk_psi_nonneg hβ b r)

private theorem slk_Q_pos {β : ℝ} (hβ : 0 < β) (b : ℝ) {r : ℝ} (hr : 0 < r) : 0 < fsQ β b r := by
  unfold fsQ fsPsi
  simp only [hr, ↓reduceIte]
  positivity

private theorem slk_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem slk_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (slk_psi_meas β)

private theorem slk_W_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem slk_alpha_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i : Site N) : Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => slk_W_meas hS i k

private theorem slk_P_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => scatP (S p) i k :=
  (slk_W_meas hS i k).div (slk_alpha_meas hS i)

private theorem slk_E_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {c : α → ℝ} (hc : Measurable c) (β : ℝ) (j : Site N) :
    Measurable fun p => fsE (S p) β (c p) j := by
  unfold fsE
  exact Finset.measurable_sum _ fun k _ => (slk_P_meas hS j k).mul
    ((slk_Q_meas β).comp (hc.prodMk measurable_const))

private theorem slk_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem slk_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

/-- `r_{ab} ≤ N`. -/
private theorem slk_r_le {N : ℕ} [NeZero N] (a b : Site N) : ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

/-- `α_i E_i = Σ_k W_{ik} Q(r_{ik})`. -/
private theorem slk_alphaE {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ)
    (i : Site N) :
    scatAlpha S i * fsE S β b i = ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖ := by
  unfold fsE
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [slk_W_eq S i k]; ring

private theorem slk_E_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    (hβ : 0 ≤ β)
    (b : ℝ) (i : Site N) : 0 ≤ fsE S β b i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (slk_P_nonneg S i k) (slk_Q_nonneg hβ b _)

end Profile

/-! ### The row radius of §44.1.1 [step:FS1] -/

section Radius

open scoped Classical

private theorem slk_gamma {β : ℝ} (hβ8 : β ≤ Real.log 2 / 8) : 1 ≤ 2 - β / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]
    linarith
  linarith

/-- `Q(2^j) ≤ Q(2^k)` for `j ≤ k`. -/
private theorem slk_Q_mono {β b : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) {j k : ℤ}
    (hjk : j ≤ k) : fsQ β b ((2 : ℝ) ^ j) ≤ fsQ β b ((2 : ℝ) ^ k) := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have hv : (1 : ℝ) ≤ 2 ^ (k - j) := one_le_zpow₀ one_le_two (by omega)
  have h := (fsQ_ratio (b := b) hβ hr hv).1
  rw [← zpow_add₀ two_ne_zero, sub_add_cancel] at h
  have h1 : 1 ≤ ((2 : ℝ) ^ (k - j)) ^ (2 - β / Real.log 2) :=
    Real.one_le_rpow hv (by linarith [slk_gamma hβ8])
  nlinarith [slk_Q_nonneg hβ.le b ((2 : ℝ) ^ j)]

/-- The dyadic levels below `E > 0` form a nonempty set bounded above. -/
private theorem slk_set_facts {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) :
    ({k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E}).Nonempty ∧
      BddAbove {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := by
  have hQ1 : 0 < fsQ β b 1 := slk_Q_pos hβ b one_pos
  have hγ := slk_gamma hβ8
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
      le_trans (mul_le_mul_of_nonneg_right hvv (slk_Q_nonneg hβ.le _ _)) h
    rw [div_lt_iff₀ hE] at hn2
    nlinarith [slk_Q_nonneg hβ.le b ((2 : ℝ) ^ (-(n : ℤ)))]
  · simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    have h := (fsQ_ratio (b := b) hβ one_pos hv).1
    rw [mul_one] at h
    have h3 : fsQ β b ((2 : ℝ) ^ (n : ℤ)) ≤ fsQ β b ((2 : ℝ) ^ k) := slk_Q_mono hβ hβ8 hlt.le
    rw [zpow_natCast] at h3
    rw [div_lt_iff₀ hQ1] at hn1
    nlinarith [mul_le_mul_of_nonneg_right hvv hQ1.le]

/-- For `E > 0`, `sup{k : Q(2^k) ≤ E} = k` exactly when `Q(2^k) ≤ E < Q(2^{k+1})`. -/
private theorem slk_radius_char {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) (k : ℤ) :
    sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} = k ↔
      (fsQ β b ((2 : ℝ) ^ k) ≤ E ∧ E < fsQ β b ((2 : ℝ) ^ (k + 1))) := by
  obtain ⟨hne, hbdd⟩ := slk_set_facts (b := b) hβ hβ8 hE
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
    have := slk_Q_mono (b := b) hβ hβ8 hlt
    linarith

end Radius

/-! ### One step: the integrands of `𝓕` and `ν` -/

section OneStep

open scoped Classical

variable {X : FSData}

/-- `Q(r) ≤ N² β/2` for `r ≤ N`. -/
private theorem slk_Q_le {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) {N : ℕ} [NeZero N] (i k : Site N) :
    fsQ β b ‖siteVec N i - siteVec N k‖ ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsQ
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (slk_r_le i k) 2) (slk_psi_le hβ _ _)
    (slk_psi_nonneg hβ _ _) (by positivity)

/-- `0 ≤ α_i E_i ≤ |Λ| 4 N² β/2`. -/
private theorem slk_aE_bd {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) (i : Site N) :
    0 ≤ scatAlpha S i * fsE S β b i ∧
      scatAlpha S i * fsE S β b i ≤ Fintype.card (Site N) * (4 * ((N : ℝ) ^ 2 * (β / 2))) := by
  rw [slk_alphaE]
  exact slk_sum_bd _ (by positivity) fun k _ => slk_mul_bd ⟨slk_W_nonneg S i k, slk_W_le hS i k⟩
    ⟨slk_Q_nonneg hβ _ _, slk_Q_le hβ b i k⟩

/-- The integrand of `𝓕`: `Σ_i G_i α_i E_i`. -/
private theorem slk_ff_form (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) :
    wEnergy (X.S q.1) (X.wt q z) = ∑ i, X.G q.2 i *
      (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i) := by
  have hp : ∀ b r, profU X.psi b r = fsQ X.beta b r := fun b r => by
    unfold profU fsQ fsPsi FSData.psi
    split_ifs <;> simp
  simp only [wEnergy, FSData.wt, oneWeight, hp, slk_alphaE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem slk_FF_eq : X.FF = X.brk fun q z => ∑ i, X.G q.2 i *
    (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i) := by
  unfold FSData.FF
  simp only [slk_ff_form]

/-- The measurability of the data of a step in (sample, time, centre, offset). -/
private theorem slk_S_meas (hA : X.Admissible) (i k : Site X.N) :
    Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 i k :=
  (hA.meas i k).comp measurable_fst.fst

private theorem slk_b_meas (hA : X.Admissible) :
    Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.b₀ w.1.1.2 + w.2 :=
  (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd

private theorem slk_good_ff (hA : X.Admissible) (hG : IsSpreadKernel X.N 15 (2 ^ X.m) X.G)
    (hβ : 0 ≤ X.beta) :
    spatialProduct_good X (fun q z => ∑ i, X.G q.2 i *
      (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i)) := by
  refine slk_good_of (M := Fintype.card (Site X.N) * (15 / ((2 : ℝ) ^ X.m) ^ 2 *
    (Fintype.card (Site X.N) * (4 * ((X.N : ℝ) ^ 2 * (X.beta / 2)))))) ?_ fun q z _ => ?_
  · refine Finset.measurable_sum _ fun i _ => ((hG.meas i).comp measurable_fst.snd).mul ?_
    exact ((slk_alpha_meas (slk_S_meas hA) i)).mul
      (slk_E_meas (slk_S_meas hA) (slk_b_meas hA) _ i)
  · exact slk_sum_bd _ (by positivity) fun i _ => slk_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩
      (slk_aE_bd (hA.unitary q.1) hβ _ i)

end OneStep

/-! ### The kernels of (42.1) [eq:Y1] and (42.13) [eq:SG5] -/

section Kernel

/-- A bounded measurable function times a continuous one is integrable on the box. -/
private theorem slk_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (slk_intOn_bdd (slk_box_fin N) hψ hB) hu.continuousOn
    (slk_box_meas N) (slk_cpt N) (slk_box_sub N)

private theorem slk_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (torusBox N ×ˢ torusBox N)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF

private theorem slk_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
private theorem slk_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := slk_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem slk_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (slk_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem slk_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have hae : torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
    rw [torusBox, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set hae
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (slk_cpt N)

private theorem slk_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact slk_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine slk_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      slk_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem slk_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (slk_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem slk_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) : 0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (slk_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

/-- `P_n` has mass one in its first variable. -/
private theorem slk_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [slk_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)]
    · simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact ih z
    · have hc : Continuous (Function.uncurry fun x y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
        (slk_lam_cont N hR).mul ((slk_kerP_cont1 N n z).comp continuous_snd)
      exact (hc.continuousOn.integrableOn_compact ((slk_cpt N).prod (slk_cpt N))).mono_set
        (Set.prod_mono (slk_box_sub N) (slk_box_sub N))

end Kernel

section GKer

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem slk_g_abs (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

/-- `0 ≤ G_{n,y}(x) ≤ ‖g‖_∞`. -/
private theorem slk_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (slk_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (slk_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((slk_kerP_cont1 N n x).continuousOn.integrableOn_compact (slk_cpt N)).mono_set
        (slk_box_sub N)
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (slk_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) (fun z => slk_g_abs hg _)
            (slk_kerP_cont1 N n x)) (Integrable.const_mul hPi _) (slk_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (slk_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, slk_kerP_left, mul_one]

end GKer

/-! ### Off-diagonal entries: `|S_{kl}|² = W_{kl}` -/

section Entries2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem slk_W_eq_sq (S : Matrix ι ι ℂ) {k l : ι} (h : k ≠ l) :
    ‖S k l‖ ^ 2 = scatW S k l := by
  rw [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]

end Entries2

/-! ### Pieces of a step: one slice of `⌊b₀(s)⌋` and one unit block of offsets -/

section Pieces

open scoped Classical

/-- A time in the slice `⌊b₀(s)⌋ = a` when the slice is nonempty (`0` otherwise). -/
def spatialLinks_t0 (X : FSData) (a : ℕ) : ℝ := if h : ∃ s, ⌊X.b₀ s⌋₊ = a then h.choose else 0

/-- The piece of a step on the slice `⌊b₀(s)⌋ = a` and the offsets `[c, c + min(1, Z − c)]`,
with `b₀` shifted by `c` (and frozen off the slice). -/
def spatialLinks_piece (X : FSData) (a c : ℕ) : FSData where
  N := X.N
  m := X.m
  Ω := X.Ω
  κ := X.κ
  ev := X.ev ∩ {q | ⌊X.b₀ q.1.2⌋₊ = a}
  Bp := X.Bp
  D := X.D
  Z := min 1 (X.Z - c)
  εf := X.εf
  b₀ := fun s => if ⌊X.b₀ s⌋₊ = a then X.b₀ s + c else X.b₀ (spatialLinks_t0 X a) + c
  g := X.g
  S := X.S

variable {X : FSData}

private theorem slk_pc_b (a c : ℕ) (s : ℝ) (h : ⌊X.b₀ s⌋₊ = a) :
    (spatialLinks_piece X a c).b₀ s = X.b₀ s + c := by
  simp [spatialLinks_piece, h]

private theorem slk_pc_b' (a c : ℕ) (s : ℝ) :
    ∃ s', (spatialLinks_piece X a c).b₀ s = X.b₀ s' + c := by
  by_cases h : ⌊X.b₀ s⌋₊ = a
  · exact ⟨s, slk_pc_b a c s h⟩
  · exact ⟨spatialLinks_t0 X a, by simp [spatialLinks_piece, h]⟩

private theorem slk_pc_adm (hA : X.Admissible) (a c : ℕ) :
    (spatialLinks_piece X a c).Admissible where
  fin := hA.fin
  εf_pos := hA.εf_pos
  b₀_meas := by
    change Measurable fun s => if ⌊X.b₀ s⌋₊ = a then X.b₀ s + c
      else X.b₀ (spatialLinks_t0 X a) + c
    refine Measurable.ite ?_ (hA.b₀_meas.add measurable_const) measurable_const
    exact (Nat.measurable_floor.comp hA.b₀_meas) (measurableSet_singleton a)
  ev_meas := hA.ev_meas.inter
    ((Nat.measurable_floor.comp (hA.b₀_meas.comp measurable_fst.snd)) (measurableSet_singleton a))
  density := hA.density
  unitary := hA.unitary
  symm := hA.symm
  meas := hA.meas

private theorem slk_h_nonneg (hAmb : X.Ambient) : 0 ≤ X.h :=
  Real.log_nonneg (hAmb.D_ge.trans hAmb.D_le)

private theorem slk_pc_amb (hAmb : X.Ambient) {a c : ℕ} (hc : (c : ℝ) < X.Z) :
    (spatialLinks_piece X a c).Ambient where
  D_ge := hAmb.D_ge
  D_le := hAmb.D_le
  Z_pos := lt_min one_pos (by change 0 < X.Z - c; linarith)
  Z_le := (min_le_left _ _).trans (hAmb.D_ge.trans hAmb.D_le)
  logN := hAmb.logN
  scale := hAmb.scale
  energy := hAmb.energy
  window := fun s z hz hz1 => by
    obtain ⟨s', hs'⟩ := slk_pc_b' (X := X) a c s
    change z ≤ min 1 (X.Z - c) at hz1
    have h1 : z ≤ X.Z - c := hz1.trans (min_le_right _ _)
    have hw := hAmb.window s' (c + z) (by positivity) (by linarith)
    change X.h ^ 3 ≤ (spatialLinks_piece X a c).b₀ s + z ∧
      (spatialLinks_piece X a c).b₀ s + z ≤ X.m - X.h ^ 3
    rw [hs']
    constructor <;> linarith [hw.1, hw.2]

/-- On a piece, `b₀` varies by at most one. -/
private theorem slk_pc_narrow (hAmb : X.Ambient) (a c : ℕ) :
    ∃ v : ℝ, ∀ s, v ≤ (spatialLinks_piece X a c).b₀ s ∧
      (spatialLinks_piece X a c).b₀ s ≤ v + 1 := by
  have h0 : ∀ s, 0 ≤ X.b₀ s := fun s => by
    have := (hAmb.window s 0 le_rfl hAmb.Z_pos.le).1
    have := pow_nonneg (slk_h_nonneg hAmb) 3
    linarith
  have hfl : ∀ s, ⌊X.b₀ s⌋₊ = a → (a : ℝ) ≤ X.b₀ s ∧ X.b₀ s ≤ a + 1 := fun s h => by
    rw [← h]
    exact ⟨Nat.floor_le (h0 s), (Nat.lt_floor_add_one _).le⟩
  by_cases hex : ∃ s, ⌊X.b₀ s⌋₊ = a
  · refine ⟨a + c, fun s => ?_⟩
    by_cases h : ⌊X.b₀ s⌋₊ = a
    · rw [slk_pc_b a c s h]
      constructor <;> linarith [hfl s h]
    · have ht : ⌊X.b₀ (spatialLinks_t0 X a)⌋₊ = a := by
        simp only [spatialLinks_t0, hex, dite_true]
        exact hex.choose_spec
      simp only [spatialLinks_piece, h, ite_false]
      constructor <;> linarith [hfl _ ht]
  · refine ⟨X.b₀ (spatialLinks_t0 X a) + c, fun s => ?_⟩
    have h : ¬ ⌊X.b₀ s⌋₊ = a := fun h => hex ⟨s, h⟩
    simp only [spatialLinks_piece, h, ite_false]
    constructor <;> linarith

/-- The bracket splits over the pieces. -/
private theorem slk_pc_sum (hA : X.Admissible) (hAmb : X.Ambient)
    (F : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ)
    (hF : spatialProduct_good X fun q z => F q (X.b₀ q.1.2 + z)) :
    X.brk (fun q z => F q (X.b₀ q.1.2 + z)) =
      ∑ a ∈ Finset.range (X.m + 1), ∑ c ∈ Finset.range ⌈X.Z⌉₊, (spatialLinks_piece X a c).brk
          (fun q z => F q ((spatialLinks_piece X a c).b₀ q.1.2 + z)) := by
  have hZ := hAmb.Z_pos.le
  have hgi := slk_good_int hA hZ hF
  obtain ⟨hm, B, hB⟩ := hF
  set H : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ := fun q => ∫ z in (0 : ℝ)..X.Z, F q (X.b₀ q.1.2 + z) with hH
  set Zc : ℕ → ℝ := fun c => min 1 (X.Z - c) with hZc
  set inner : ℕ → (X.Ω × ℝ) × (ℝ × ℝ) → ℝ := fun c q =>
    ∫ z in (c : ℝ)..(c + Zc c), F q (X.b₀ q.1.2 + z) with hinner
  set sl : ℕ → Set ((X.Ω × ℝ) × (ℝ × ℝ)) := fun a => {q | ⌊X.b₀ q.1.2⌋₊ = a} with hsl
  have hslm : ∀ a, MeasurableSet (sl a) := fun a =>
    (Nat.measurable_floor.comp (hA.b₀_meas.comp measurable_fst.snd)) (measurableSet_singleton a)
  -- the offsets
  set pt : ℕ → ℝ := fun k => min (k : ℝ) X.Z with hpt
  have hpt0 : pt 0 = 0 := by simp [hpt, hZ]
  have hptn : pt ⌈X.Z⌉₊ = X.Z := min_eq_right (Nat.le_ceil _)
  have hptk : ∀ c < ⌈X.Z⌉₊, pt c = c ∧ pt (c + 1) = c + Zc c := fun c hc => by
    have hc' : (c : ℝ) < X.Z := Nat.lt_ceil.1 hc
    refine ⟨min_eq_left hc'.le, ?_⟩
    simp only [hpt, hZc, Nat.cast_add, Nat.cast_one]
    rcases le_total ((c : ℝ) + 1) X.Z with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]
      ring
  have hII : ∀ q, ∀ u v : ℝ, 0 ≤ u → v ≤ X.Z → u ≤ v →
      IntervalIntegrable (fun z => F q (X.b₀ q.1.2 + z)) volume u v := fun q u v hu hv huv =>
    (hgi.1 q).mono_set (by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le hZ]
      exact Set.Icc_subset_Icc hu hv)
  have hsumc : ∀ q, ∑ c ∈ Finset.range ⌈X.Z⌉₊, inner c q = H q := fun q => by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := fun z => F q (X.b₀ q.1.2 + z))
      (μ := volume) (a := pt) (n := ⌈X.Z⌉₊) fun k hk => by
        rw [(hptk k hk).1, (hptk k hk).2]
        have hk' : (k : ℝ) < X.Z := Nat.lt_ceil.1 hk
        refine hII q _ _ (Nat.cast_nonneg _) ?_ ?_
        · simp only [hZc]; linarith [min_le_right (1 : ℝ) (X.Z - k)]
        · simp only [hZc]; linarith [le_min zero_le_one (by linarith : (0 : ℝ) ≤ X.Z - k)]
    rw [hpt0, hptn] at this
    simp only [hH]
    rw [← this]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(hptk c (Finset.mem_range.1 hc)).1, (hptk c (Finset.mem_range.1 hc)).2]
  -- the blocks as integrals over `[0, Z]` of good integrands
  have hblk : ∀ c ∈ Finset.range ⌈X.Z⌉₊, Integrable (inner c)
      (X.κ.prod (volume.restrict (torusBox X.N))) := fun c hc => by
    obtain ⟨h1, h2⟩ := hptk c (Finset.mem_range.1 hc)
    have hc' : (c : ℝ) < X.Z := Nat.lt_ceil.1 (Finset.mem_range.1 hc)
    have hZc0 : 0 ≤ Zc c := le_min zero_le_one (by linarith)
    have hZc1 : (c : ℝ) + Zc c ≤ X.Z := by
      simp only [hZc]; linarith [min_le_right (1 : ℝ) (X.Z - c)]
    set G' : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z =>
      (Set.Ioc (c : ℝ) (c + Zc c)).indicator (fun z => F q (X.b₀ q.1.2 + z)) z with hG'
    have hgG : spatialProduct_good X G' := by
      refine ⟨?_, B, fun q z hz => ?_⟩
      · have : (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => G' w.1 w.2) = fun w =>
            if w.2 ∈ Set.Ioc (c : ℝ) (c + Zc c) then F w.1 (X.b₀ w.1.1.2 + w.2) else 0 := by
          funext w; simp only [hG', Set.indicator_apply]
        rw [this]
        exact Measurable.ite (measurable_snd measurableSet_Ioc) hm measurable_const
      · simp only [hG', Set.indicator_apply]
        split_ifs
        · exact hB q z hz
        · simpa using (abs_nonneg _).trans (hB q 0 ⟨le_rfl, hZ⟩)
    have heq : inner c = fun q => ∫ z in (0 : ℝ)..X.Z, G' q z := by
      funext q
      simp only [hinner, hG']
      rw [intervalIntegral.integral_of_le hZ, intervalIntegral.integral_of_le (by linarith),
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2]
      intro z hz
      exact ⟨by linarith [hz.1, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)], by linarith [hz.2]⟩
    rw [heq]
    exact (slk_good_int hA hZ hgG).2
  -- the piece brackets
  have hpc : ∀ a, ∀ c ∈ Finset.range ⌈X.Z⌉₊,
      (spatialLinks_piece X a c).brk (fun q z => F q ((spatialLinks_piece X a c).b₀ q.1.2 + z)) =
        ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev ∩ sl a, inner c q ∂(X.κ.prod (volume.restrict
          (torusBox X.N))) := fun a c hc => by
    change ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev ∩ sl a, (∫ z in (0 : ℝ)..min 1 (X.Z - c),
      F q ((spatialLinks_piece X a c).b₀ q.1.2 + z)) ∂(X.κ.prod (volume.restrict
        (torusBox X.N))) = _
    congr 1
    refine setIntegral_congr_fun (hA.ev_meas.inter (hslm a)) fun q hq => ?_
    show _ = ∫ z in (c : ℝ)..(c + Zc c), F q (X.b₀ q.1.2 + z)
    rw [slk_pc_b a c q.1.2 hq.2]
    have := intervalIntegral.integral_comp_add_left (fun z => F q (X.b₀ q.1.2 + z)) (c : ℝ)
      (a := 0) (b := Zc c)
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun z _ => ?_
    show F q (X.b₀ q.1.2 + c + z) = F q (X.b₀ q.1.2 + (c + z))
    rw [add_assoc]
  -- assemble
  have hcov : ∀ q, H q = ∑ a ∈ Finset.range (X.m + 1), (sl a).indicator H q := fun q => by
    simp only [Set.indicator_apply, hsl, Set.mem_setOf_eq]
    rw [Finset.sum_ite_eq]
    have hb := (hAmb.window q.1.2 0 le_rfl hZ).2
    have h3 := pow_nonneg (slk_h_nonneg hAmb) 3
    have : ⌊X.b₀ q.1.2⌋₊ < X.m + 1 := by
      rw [Nat.lt_succ_iff]
      exact Nat.floor_le_of_le (by linarith)
    simp [Finset.mem_range, this]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c hc => hpc a c hc]
  simp_rw [← Finset.mul_sum]
  change ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev, H q ∂(X.κ.prod (volume.restrict (torusBox X.N))) = _
  congr 1
  have hHi := hgi.2
  calc ∫ q in X.ev, H q ∂(X.κ.prod (volume.restrict (torusBox X.N)))
      = ∫ q in X.ev, ∑ a ∈ Finset.range (X.m + 1), (sl a).indicator H q
          ∂(X.κ.prod (volume.restrict (torusBox X.N))) :=
        setIntegral_congr_fun hA.ev_meas fun q _ => hcov q
    _ = ∑ a ∈ Finset.range (X.m + 1), ∫ q in X.ev, (sl a).indicator H q
          ∂(X.κ.prod (volume.restrict (torusBox X.N))) :=
        integral_finsetSum _ fun a _ => (hHi.indicator (hslm a)).integrableOn
    _ = ∑ a ∈ Finset.range (X.m + 1), ∑ c ∈ Finset.range ⌈X.Z⌉₊, ∫ q in X.ev ∩ sl a, inner c q
          ∂(X.κ.prod (volume.restrict (torusBox X.N))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [setIntegral_indicator (hslm a), ← integral_finsetSum _ fun c hc =>
          (hblk c hc).integrableOn]
        exact setIntegral_congr_fun (hA.ev_meas.inter (hslm a)) fun q _ => (hsumc q).symm

end Pieces

/-! ### The links kept in the test of §44.1.4 [step:FS4] -/

section Kept

open scoped Classical

variable {N : ℕ} [NeZero N]

/-- The annular strong links `(j, i)` with a controlled reverse row:
`σ₀R_j ≤ r_{ji} ≤ AR_j`, `h_{ji} ≥ η` and `E_i ≤ C Q(R_j)`. -/
def spatialLinks_rem (S : Matrix (Site N) (Site N) ℂ) (β b σ₀ A η C : ℝ) (j i : Site N) : Prop :=
  σ₀ * rowRadius S β b j ≤ ‖siteVec N j - siteVec N i‖ ∧
    ‖siteVec N j - siteVec N i‖ ≤ A * rowRadius S β b j ∧ η ≤ wH (scatW S) j i ∧
    fsE S β b i ≤ C * fsQ β b (rowRadius S β b j)

/-- The kept centres: rows of `𝒥(a)` in the window `12h²`, with local aperture
`𝒩_j(6, δ) ≤ K D`, whose kept links carry probability at least `p`. -/
def spatialLinks_ret (S : Matrix (Site N) (Site N) ℂ) (β b a h σ₀ A η C p δ K D : ℝ)
    (j : Site N) : Prop :=
  IsWindowRow S β b a h j ∧ |Real.logb 2 (rowRadius S β b j) - b| ≤ 12 * h ^ 2 ∧
    localAp (scatW S) (rowRadius S β b j) 6 δ j ≤ K * D ∧
    p ≤ ∑ i, if spatialLinks_rem S β b σ₀ A η C j i then scatP S j i else 0

variable {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}
  {b : α → ℝ} {β : ℝ}

/-- The row radius is measurable. -/
private theorem slk_R_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (j : Site N) :
    Measurable fun w => rowRadius (S w) β (b w) j := by
  set e : α → ℝ := fun w => fsE (S w) β (b w) j with he
  have hem : Measurable e := slk_E_meas hS hb β j
  set K : α → ℤ := fun w => sSup {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} with hK
  have hQk : ∀ k : ℤ, Measurable fun w => fsQ β (b w) ((2 : ℝ) ^ k) := fun k =>
    (slk_Q_meas β).comp (hb.prodMk measurable_const)
  have hKm : Measurable K := by
    refine measurable_to_countable' fun k => ?_
    have : K ⁻¹' {k} = ({w | 0 < e w} ∩ ({w | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} ∩
        {w | e w < fsQ β (b w) ((2 : ℝ) ^ (k + 1))})) ∪ ({w | e w ≤ 0} ∩ {_w | (0 : ℤ) = k}) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hK, Set.mem_union, Set.mem_inter_iff,
        Set.mem_setOf_eq]
      by_cases hw : 0 < e w
      · simp only [hw, true_and, not_le.2 hw, false_and, or_false]
        exact slk_radius_char hβ hβ8 hw k
      · have hemp : {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} = ∅ := by
          ext k'
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (not_lt.1 hw) (slk_Q_pos hβ _ (by positivity))
        simp only [hw, false_and, not_lt.1 hw, true_and, false_or, hemp, Int.csSup_empty]
    rw [this]
    refine MeasurableSet.union ((measurableSet_lt measurable_const hem).inter
      ((measurableSet_le (hQk k) hem).inter (measurableSet_lt hem (hQk (k + 1)))))
      ((measurableSet_le hem measurable_const).inter ?_)
    by_cases h0 : (0 : ℤ) = k
    · simp [h0]
    · simp [h0]
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp hKm

private theorem slk_wH_meas' (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wH (scatW (S w)) i k := by
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := slk_W_meas hS
  unfold wH wQ wAlpha
  fun_prop

private theorem slk_L_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (j : Site N) :
    Measurable fun w => fsL (S w) β (b w) j := by
  unfold fsL
  exact Finset.measurable_sum _ fun k _ => (slk_P_meas hS j k).mul
    (((slk_Q_meas β).comp (hb.prodMk measurable_const)).sqrt)

private theorem slk_logb_meas {f : α → ℝ} (hf : Measurable f) :
    Measurable fun w => Real.logb 2 (f w) := by
  unfold Real.logb
  exact (Real.measurable_log.comp hf).div_const _

private theorem slk_win_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (a h : ℝ) (j : Site N) :
    MeasurableSet {w | IsWindowRow (S w) β (b w) a h j} := by
  have hE := slk_E_meas hS hb β j
  have hR := slk_R_meas hS hb hβ hβ8 j
  have h1 : Measurable fun w => a * Real.sqrt (fsE (S w) β (b w) j) := measurable_const.mul hE.sqrt
  have h2 : Measurable fun w => |Real.logb 2 (rowRadius (S w) β (b w) j) - b w| :=
    continuous_abs.measurable.comp ((slk_logb_meas hR).sub hb)
  exact ((measurableSet_lt measurable_const hE).inter (measurableSet_le h1
    (slk_L_meas hS hb j))).inter (measurableSet_le h2 measurable_const)

private theorem slk_rem_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (σ₀ A η C : ℝ) (j i : Site N) :
    MeasurableSet {w | spatialLinks_rem (S w) β (b w) σ₀ A η C j i} := by
  have hR := slk_R_meas hS hb hβ hβ8 j
  have h1 : Measurable fun w => σ₀ * rowRadius (S w) β (b w) j := measurable_const.mul hR
  have h2 : Measurable fun w => A * rowRadius (S w) β (b w) j := measurable_const.mul hR
  have h3 : Measurable fun w => C * fsQ β (b w) (rowRadius (S w) β (b w) j) :=
    measurable_const.mul ((slk_Q_meas β).comp (hb.prodMk hR))
  have h0 : Measurable fun _ : α => ‖siteVec N j - siteVec N i‖ := measurable_const
  unfold spatialLinks_rem
  exact (measurableSet_le h1 h0).inter ((measurableSet_le h0 h2).inter
    ((measurableSet_le measurable_const (slk_wH_meas' hS j i)).inter
    (measurableSet_le (slk_E_meas hS hb β i) h3)))

private theorem slk_ap_meas (hS : ∀ i k, Measurable fun w => S w i k) {R : α → ℝ}
    (hR : Measurable R)
    (A δ : ℝ) (j : Site N) : Measurable fun w => localAp (scatW (S w)) (R w) A δ j := by
  unfold localAp rowQR wP wAlpha
  simp_rw [Finset.sum_filter]
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := slk_W_meas hS
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (by fun_prop) measurable_const
  have h1 : Measurable fun w => A * R w := measurable_const.mul hR
  have h2 : Measurable fun w => ∑ k, (scatW (S w) i k / ∑ k', scatW (S w) i k') *
      min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R w ^ 2) := by fun_prop
  exact (measurableSet_le measurable_const h1).inter (measurableSet_le measurable_const h2)

private theorem slk_ret_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (a h σ₀ A η C p δ K D : ℝ) (j : Site N) :
    MeasurableSet {w | spatialLinks_ret (S w) β (b w) a h σ₀ A η C p δ K D j} := by
  have hR := slk_R_meas hS hb hβ hβ8 j
  have h2 : Measurable fun w => |Real.logb 2 (rowRadius (S w) β (b w) j) - b w| :=
    continuous_abs.measurable.comp ((slk_logb_meas hR).sub hb)
  have h3 : Measurable fun w => ∑ i, if spatialLinks_rem (S w) β (b w) σ₀ A η C j i then
      scatP (S w) j i else 0 :=
    Finset.measurable_sum _ fun i _ => Measurable.ite
      (slk_rem_meas hS hb hβ hβ8 σ₀ A η C j i) (slk_P_meas hS j i) measurable_const
  unfold spatialLinks_ret
  exact (slk_win_meas hS hb hβ hβ8 a h j).inter ((measurableSet_le h2 measurable_const).inter
    ((measurableSet_le (slk_ap_meas hS hR 6 δ j) measurable_const).inter
      (measurableSet_le measurable_const h3)))

end Kept

/-! ### Grid cells of side `2^k` on the lattice torus -/

section Cells

open scoped Classical

variable {N : ℕ} [NeZero N]

/-- The corner of the grid cell of side `2^k` that contains the site `j`. -/
def spatialLinks_cc (k : ℕ) (j : Site N) : Site N :=
  (((j.1.val / 2 ^ k * 2 ^ k : ℕ) : ZMod N), ((j.2.val / 2 ^ k * 2 ^ k : ℕ) : ZMod N))

private theorem slk_cc_val (k : ℕ) (u : ZMod N) :
    ((u.val / 2 ^ k * 2 ^ k : ℕ) : ZMod N).val = u.val / 2 ^ k * 2 ^ k :=
  ZMod.val_cast_of_lt ((Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt u))

private theorem slk_cc_corner (k : ℕ) (j : Site N) :
    2 ^ k ∣ (spatialLinks_cc k j).1.val ∧ 2 ^ k ∣ (spatialLinks_cc k j).2.val := by
  simp only [spatialLinks_cc, slk_cc_val]
  exact ⟨Dvd.intro_left _ rfl, Dvd.intro_left _ rfl⟩

/-- Two multiples of `m` closer than `m` coincide. -/
private theorem slk_mult_eq {m a a' : ℕ} (ha : m ∣ a) (ha' : m ∣ a') (h1 : a < a' + m)
    (h2 : a' < a + m) :
    a = a' := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨p', rfl⟩ := ha'
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at h1
    · exact h
  have e1 : p < p' + 1 := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [mul_add, mul_one]; exact h1)
  have e2 : p' < p + 1 := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [mul_add, mul_one]; exact h2)
  have : p = p' := by omega
  rw [this]

/-- The site `j` is within chord distance `3 · 2^k` of the corner of its cell. -/
private theorem slk_cc_dist (k : ℕ) (j : Site N) :
    ‖siteVec N j - siteVec N (spatialLinks_cc k j)‖ ≤ 3 * 2 ^ k := by
  have hc : ∀ u : ZMod N, cyclicDist u ((u.val / 2 ^ k * 2 ^ k : ℕ) : ZMod N) < 2 ^ k := by
    intro u
    have hle : ((u.val / 2 ^ k * 2 ^ k : ℕ) : ZMod N).val ≤ u.val := by
      rw [slk_cc_val]; exact Nat.div_mul_le_self _ _
    refine (min_le_left _ _).trans_lt ?_
    rw [ZMod.val_sub hle, slk_cc_val]
    have := Nat.mod_lt u.val (pow_pos two_pos k)
    have e := Nat.div_add_mod u.val (2 ^ k)
    rw [mul_comm] at e
    omega
  have ht : torusDist j (spatialLinks_cc k j) < 2 ^ k := max_lt (hc j.1) (hc j.2)
  have h8 := chordSq_le_torusDist j (spatialLinks_cc k j)
  rw [← siteVec_dist_sq] at h8
  have ht' : (torusDist j (spatialLinks_cc k j) : ℝ) ≤ 2 ^ k := by exact_mod_cast ht.le
  have h2 : ‖siteVec N j - siteVec N (spatialLinks_cc k j)‖ ^ 2 ≤ (3 * 2 ^ k) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- On one cyclic factor, at most four multiples of `2^k` lie within cyclic distance `2^k`
of a point. -/
private theorem slk_card_one (k : ℕ) (x : ZMod N) :
    (Finset.univ.filter (fun u : ZMod N => 2 ^ k ∣ u.val ∧ cyclicDist u x < 2 ^ k)).card ≤ 4 := by
  set m := 2 ^ k with hm
  have hm0 : 0 < m := pow_pos two_pos k
  set I : Fin 4 → Finset (ZMod N) := fun t => Finset.univ.filter fun u => m ∣ u.val ∧ (match t with
      | 0 => x.val ≤ u.val ∧ u.val < x.val + m
      | 1 => u.val < m
      | 2 => u.val ≤ x.val ∧ x.val < u.val + m
      | 3 => N < u.val + m) with hI
  have hsub : Finset.univ.filter (fun u : ZMod N => m ∣ u.val ∧ cyclicDist u x < m) ⊆
      Finset.univ.biUnion I := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hd, hc⟩ := hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hI, Finset.mem_filter]
    have hu1 := ZMod.val_lt u
    have hx1 := ZMod.val_lt x
    have hux := ZMod.val_lt (u - x)
    have hxu := ZMod.val_lt (x - u)
    rcases min_lt_iff.1 hc with h | h
    · have e := ZMod.val_add (u - x) x
      rw [sub_add_cancel] at e
      by_cases hw : (u - x).val + x.val < N
      · rw [Nat.mod_eq_of_lt hw] at e
        exact ⟨0, hd, by omega, by omega⟩
      · rw [Nat.mod_eq_sub_mod (not_lt.1 hw),
          Nat.mod_eq_of_lt (show (u - x).val + x.val - N < N by omega)] at e
        exact ⟨1, hd, by omega⟩
    · have e := ZMod.val_add (x - u) u
      rw [sub_add_cancel] at e
      by_cases hw : (x - u).val + u.val < N
      · rw [Nat.mod_eq_of_lt hw] at e
        exact ⟨2, hd, by omega, by omega⟩
      · rw [Nat.mod_eq_sub_mod (not_lt.1 hw),
          Nat.mod_eq_of_lt (show (x - u).val + u.val - N < N by omega)] at e
        exact ⟨3, hd, by omega⟩
  have hone : ∀ t, (I t).card ≤ 1 := fun t => by
    refine Finset.card_le_one.2 fun u hu u' hu' => ?_
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    have := ZMod.val_lt u
    have := ZMod.val_lt u'
    refine ZMod.val_injective N (slk_mult_eq hu.1 hu'.1 ?_ ?_)
    · fin_cases t <;> simp at hu hu' <;> omega
    · fin_cases t <;> simp at hu hu' <;> omega
  calc _ ≤ (Finset.univ.biUnion I).card := Finset.card_le_card hsub
    _ ≤ ∑ t, (I t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin 4, 1 := Finset.sum_le_sum fun t _ => hone t
    _ = 4 := by simp

/-- At most sixteen cell corners of side `2^k` lie within chord distance `2^k` of a site. -/
private theorem slk_card_corner (k : ℕ) (x : Site N) :
    (Finset.univ.filter (fun c : Site N => (2 ^ k ∣ c.1.val ∧ 2 ^ k ∣ c.2.val) ∧
      ‖siteVec N c - siteVec N x‖ ≤ 2 ^ k)).card ≤ 16 := by
  set U : ZMod N → Finset (ZMod N) := fun v =>
    Finset.univ.filter (fun u : ZMod N => 2 ^ k ∣ u.val ∧ cyclicDist u v < 2 ^ k)
  have hsub : Finset.univ.filter (fun c : Site N => (2 ^ k ∣ c.1.val ∧ 2 ^ k ∣ c.2.val) ∧
      ‖siteVec N c - siteVec N x‖ ≤ 2 ^ k) ⊆ U x.1 ×ˢ U x.2 := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hg := chordSq_ge_torusDist c x
    rw [← siteVec_dist_sq] at hg
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    have hr := pow_le_pow_left₀ (norm_nonneg _) hc.2 2
    have ht : (torusDist c x : ℝ) < 2 ^ k := by
      by_contra hcon
      push_neg at hcon
      have h1 := pow_le_pow_left₀ (by positivity) hcon 2
      have h2 : 16 / Real.pi ^ 2 * ((2 : ℝ) ^ k) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
        calc 16 / Real.pi ^ 2 * ((2 : ℝ) ^ k) ^ 2
            ≤ 16 / Real.pi ^ 2 * (torusDist c x : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ _ := hg.trans hr
      have h3 : 1 < 16 / Real.pi ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
      have h4 : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
      nlinarith
    have ht' : torusDist c x < 2 ^ k := by exact_mod_cast ht
    simp only [Finset.mem_product, U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hc.1.1, (le_max_left _ _).trans_lt ht'⟩, ⟨hc.1.2, (le_max_right _ _).trans_lt ht'⟩⟩
  calc _ ≤ (U x.1 ×ˢ U x.2).card := Finset.card_le_card hsub
    _ = (U x.1).card * (U x.2).card := Finset.card_product _ _
    _ ≤ 4 * 4 := Nat.mul_le_mul (slk_card_one k x.1) (slk_card_one k x.2)
    _ = 16 := rfl

end Cells

/-! ### The test of `C' = Y' + Y'B` against the strong links, fibrewise -/

section Algebra

open scoped Classical
open ComplexConjugate

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `2ab ≤ s a² + b²/s`. -/
private theorem slk_amgm (a b : ℝ) {s : ℝ} (hs : 0 < s) : 2 * (a * b) ≤ s * a ^ 2 + b ^ 2 / s := by
  have : s * a ^ 2 + b ^ 2 / s - 2 * (a * b) = (s * a - b) ^ 2 / s := by field_simp; ring
  nlinarith [div_nonneg (sq_nonneg (s * a - b)) hs.le]

private theorem slk_re_inner (x y : H) : (inner ℂ x y).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

private theorem slk_re_self (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `h_{ij} ≥ η > 0` gives `α_i, α_j > 0` and `η α_i α_j ≤ W_{ij}`. -/
private theorem slk_h_pos {S : Matrix ι ι ℂ} {η : ℝ} (hη : 0 < η) {i j : ι}
    (h : η ≤ wH (scatW S) i j) :
    0 < scatAlpha S i ∧ 0 < scatAlpha S j ∧ η * (scatAlpha S i * scatAlpha S j) ≤ scatW S i j := by
  have hq0 : 0 ≤ wQ (scatW S) i j := by
    unfold wQ wAlpha
    exact div_nonneg (slk_W_nonneg S i j) (mul_nonneg (slk_alpha_nonneg S i) (slk_alpha_nonneg S j))
  have hhq : wH (scatW S) i j ≤ wQ (scatW S) i j := by
    unfold wH
    exact div_le_self hq0 (by linarith)
  have hq : η ≤ wQ (scatW S) i j := h.trans hhq
  have hai := slk_alpha_nonneg S i
  have haj := slk_alpha_nonneg S j
  have hprod : 0 < scatAlpha S i * scatAlpha S j := by
    rcases (mul_nonneg hai haj).eq_or_lt with h0 | h0
    · exfalso
      have : wQ (scatW S) i j = 0 := by
        unfold wQ
        change scatW S i j / (scatAlpha S i * scatAlpha S j) = 0
        rw [← h0, div_zero]
      linarith
    · exact h0
  refine ⟨lt_of_le_of_ne hai fun h0 => by rw [← h0, zero_mul] at hprod; exact lt_irrefl _ hprod,
    lt_of_le_of_ne haj fun h0 => by rw [← h0, mul_zero] at hprod; exact lt_irrefl _ hprod, ?_⟩
  have : wQ (scatW S) i j = scatW S i j / (scatAlpha S i * scatAlpha S j) := rfl
  rw [this, le_div_iff₀ hprod] at hq
  exact hq

/-- The fibre bound (44.12) [eq:FS11]: with `ρ_i = Σ_{j used} P_{ij}`,
`ρ_i⁻¹ |Σ_j c_j U_{ij}|² ≤ η⁻¹ Σ_j |c_j|² (W_{ij}/α_j) |F_j − F_i|²` on links with `h_{ij} ≥ η`. -/
private theorem slk_fibre {S : Matrix ι ι ℂ} (F : ι → H) (used : ι → ι → Prop) (J : Finset ι)
    {η : ℝ}
    (hη : 0 < η) (hused : ∀ i j, used i j → i ≠ j ∧ η ≤ wH (scatW S) i j) (i : ι)
    (hρ : 0 < ∑ j ∈ J, if used i j then scatP S i j else 0) (c : ι → ℂ) :
    (∑ j ∈ J, if used i j then scatP S i j else 0)⁻¹ *
      ‖∑ j ∈ J, c j • (if used i j then S i j • (F j - F i) else 0)‖ ^ 2 ≤
    1 / η * ∑ j ∈ J, ‖c j‖ ^ 2 *
      (if used i j then scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2 else 0) := by
  set J' := J.filter (used i)
  have e1 : (∑ j ∈ J, if used i j then scatP S i j else 0) = ∑ j ∈ J', scatP S i j :=
    (Finset.sum_filter _ _).symm
  have e2 : ∑ j ∈ J, c j • (if used i j then S i j • (F j - F i) else 0) =
      ∑ j ∈ J', c j • S i j • (F j - F i) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have e3 : ∑ j ∈ J, ‖c j‖ ^ 2 *
      (if used i j then scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2 else 0) =
      ∑ j ∈ J', ‖c j‖ ^ 2 * (scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [e1, e2, e3]
  rw [e1] at hρ
  have hP : ∀ j ∈ J', 0 < scatP S i j := fun j hj => by
    have hu := (Finset.mem_filter.1 hj).2
    obtain ⟨hai, haj, hW⟩ := slk_h_pos hη (hused i j hu).2
    exact div_pos (lt_of_lt_of_le (by positivity) hW) hai
  set x : ι → ℝ := fun j => ‖c j‖ * ‖S i j‖ * ‖F j - F i‖ with hx
  have hnorm : ‖∑ j ∈ J', c j • S i j • (F j - F i)‖ ≤ ∑ j ∈ J', x j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, norm_smul, hx]
    ring_nf
    exact le_rfl
  have hsq : ‖∑ j ∈ J', c j • S i j • (F j - F i)‖ ^ 2 ≤ (∑ j ∈ J', x j) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs := Finset.sq_sum_div_le_sum_sq_div J' x hP
  have hterm : ∀ j ∈ J', x j ^ 2 / scatP S i j ≤
      1 / η * (‖c j‖ ^ 2 * (scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2)) := fun j hj => by
    have hu := (Finset.mem_filter.1 hj).2
    obtain ⟨hne, hh⟩ := hused i j hu
    obtain ⟨hai, haj, hW⟩ := slk_h_pos hη hh
    have hW0 : 0 < scatW S i j := lt_of_lt_of_le (by positivity) hW
    have hS2 : ‖S i j‖ ^ 2 = scatW S i j := slk_W_eq_sq S hne
    have e : x j ^ 2 / scatP S i j = ‖c j‖ ^ 2 * scatAlpha S i * ‖F j - F i‖ ^ 2 := by
      simp only [hx, scatP]
      rw [mul_pow, mul_pow, hS2]
      field_simp
    rw [e]
    have hα : scatAlpha S i ≤ 1 / η * (scatW S i j / scatAlpha S j) := by
      rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
      linarith
    calc ‖c j‖ ^ 2 * scatAlpha S i * ‖F j - F i‖ ^ 2
        ≤ ‖c j‖ ^ 2 * (1 / η * (scatW S i j / scatAlpha S j)) * ‖F j - F i‖ ^ 2 := by gcongr
      _ = _ := by ring
  calc (∑ j ∈ J', scatP S i j)⁻¹ * ‖∑ j ∈ J', c j • S i j • (F j - F i)‖ ^ 2
      ≤ (∑ j ∈ J', scatP S i j)⁻¹ * (∑ j ∈ J', x j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hρ.le)
    _ = (∑ j ∈ J', x j) ^ 2 / ∑ j ∈ J', scatP S i j := by ring
    _ ≤ ∑ j ∈ J', x j ^ 2 / scatP S i j := hcs
    _ ≤ ∑ j ∈ J', 1 / η * (‖c j‖ ^ 2 * (scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.mul_sum]

/-- The pointwise form of the test in §44.1.4 [step:FS4]: for `U = C'` on the kept links,
`Σ|U|² ≤ τ₁⁻¹ (𝒵-terms) + τ₂ ‖[√ρ]Y'_{I,𝒦}‖² + τ₂⁻¹ (weak links) + 2 Re⟨U, Y'_{I,𝒦ᶜ}B_{𝒦ᶜ,J}⟩`. -/
private theorem slk_point {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hT : Sᵀ = S) (F : ι → H)
    (used : ι → ι → Prop) (I J : Finset ι) (near : ι → Prop) {η η' τ₁ τ₂ : ℝ} (hη : 0 < η)
    (hη' : 0 < η') (hτ₁ : 0 < τ₁) (hτ₁' : τ₁ * (1 + 1 / η') ≤ η) (hτ₂ : 0 < τ₂)
    (hused : ∀ i j, used i j → i ∈ I ∧ j ∈ J ∧ i ≠ j ∧ η ≤ wH (scatW S) i j)
    (hρ : ∀ i ∈ I, 0 < ∑ j ∈ J, if used i j then scatP S i j else 0) :
    ∑ i ∈ I, ∑ j ∈ J, ‖if used i j then S i j • (F j - F i) else 0‖ ^ 2 ≤
      1 / τ₁ * (∑ i ∈ I, ∑ j ∈ J, (if used i j then wH (scatW S) i j * ‖testVar S F i j‖ ^ 2 +
          ∑ k, (if η' ≤ wH (scatW S) j k then scatAlpha S j * wH (scatW S) i j *
            wH (scatW S) j k * ‖testVar S F i k‖ ^ 2 else 0) else 0)) +
      τ₂ * (∑ i ∈ I, (∑ j ∈ J, if used i j then scatP S i j else 0) *
          (∑ k ∈ Finset.univ.filter near, ‖testVar S F i k‖ ^ 2)) +
      1 / τ₂ * (1 / η * ∑ k ∈ Finset.univ.filter near, ∑ j ∈ J,
          (if wH (scatW S) j k < η' then scatW S k j else 0) *
            ∑ i ∈ I, if used i j then scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2 else 0) +
      2 * (∑ i ∈ I, ∑ j ∈ J, inner ℂ (if used i j then S i j • (F j - F i) else 0)
          (∑ k ∈ Finset.univ.filter (fun k => ¬ near k), (S - 1) k j • testVar S F i k)).re := by
  set U : ι → ι → H := fun i j => if used i j then S i j • (F j - F i) else 0 with hU
  set Y : ι → ι → H := testVar S F with hY
  set h : ι → ι → ℝ := wH (scatW S) with hh
  set ρ : ι → ℝ := fun i => ∑ j ∈ J, if used i j then scatP S i j else 0 with hρdef
  set e : ι → ι → ι → ℝ := fun i j k => (inner ℂ (U i j) ((S - 1) k j • Y i k)).re with he
  have hW0 := slk_W_nonneg S
  -- step 1: `|U|² = Re⟨U, Y'⟩ + Σ_k Re⟨U, B_{kj} Y'_{ik}⟩`
  have h1 : ∀ i j, ‖U i j‖ ^ 2 = (inner ℂ (U i j) (Y i j)).re + ∑ k, e i j k := fun i j => by
    by_cases hu : used i j
    · have hc := testVar_comm hS F i j
      have hUe : U i j = S i j • (F j - F i) := by simp [hU, hu]
      have hUU : (inner ℂ (U i j) (U i j)).re =
          (inner ℂ (U i j) (Y i j + ∑ k, (S - 1) k j • Y i k)).re := by
        rw [hY, ← hc, ← hUe]
      rw [← slk_re_self, hUU, inner_add_right, inner_sum, Complex.add_re, Complex.re_sum]
    · have hUe : U i j = 0 := by simp [hU, hu]
      simp [he, hUe]
  -- step 2: split the `k`-sum
  have h2 : ∀ i j, ∑ k, e i j k = (∑ k ∈ Finset.univ.filter near,
      (if η' ≤ h j k then e i j k else 0)) + (∑ k ∈ Finset.univ.filter near,
      (if h j k < η' then e i j k else 0)) + ∑ k ∈ Finset.univ.filter (fun k => ¬ near k),
      e i j k := fun i j => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ near]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : η' ≤ h j k
    · simp [hk, not_lt.2 hk]
    · simp [hk, not_le.1 hk]
  -- step 3: direct and strong links
  set Zt : ι → ι → ℝ := fun i j => if used i j then h i j * ‖Y i j‖ ^ 2 +
      ∑ k, (if η' ≤ h j k then scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2 else 0) else 0
    with hZt
  have h3 : ∀ i j, (inner ℂ (U i j) (Y i j)).re + ∑ k ∈ Finset.univ.filter near,
      (if η' ≤ h j k then e i j k else 0) ≤ 1 / 2 * ‖U i j‖ ^ 2 + 1 / (2 * τ₁) * Zt i j :=
    fun i j => by
    by_cases hu : used i j
    · obtain ⟨-, -, -, hhη⟩ := hused i j hu
      obtain ⟨hai, haj, hWij⟩ := slk_h_pos hη hhη
      have hh0 : 0 < h i j := lt_of_lt_of_le hη hhη
      set u := ‖U i j‖ with hu'
      have hd : (inner ℂ (U i j) (Y i j)).re ≤
          τ₁ / (2 * η) * u ^ 2 + 1 / (2 * τ₁) * (h i j * ‖Y i j‖ ^ 2) := by
        have a1 := slk_re_inner (U i j) (Y i j)
        have a2 := slk_amgm u ‖Y i j‖ (div_pos hτ₁ hh0)
        have a3 : τ₁ / h i j * u ^ 2 ≤ τ₁ / η * u ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hτ₁.le hη hhη) (sq_nonneg _)
        have a4 : ‖Y i j‖ ^ 2 / (τ₁ / h i j) = 1 / τ₁ * (h i j * ‖Y i j‖ ^ 2) := by field_simp
        have a5 : τ₁ / (2 * η) * u ^ 2 = 1 / 2 * (τ₁ / η * u ^ 2) := by ring
        have a6 : 1 / (2 * τ₁) * (h i j * ‖Y i j‖ ^ 2) =
            1 / 2 * (1 / τ₁ * (h i j * ‖Y i j‖ ^ 2)) := by ring
        rw [a4] at a2
        linarith
      have hk : ∀ k, (if η' ≤ h j k then e i j k else 0) ≤
          (if η' ≤ h j k then τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 *
            (scatW S k j / h j k) else 0) +
          (if η' ≤ h j k then 1 / (2 * τ₁) * (scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2)
            else 0) := fun k => by
        by_cases hs : η' ≤ h j k
        · simp only [hs, ite_true]
          have hhk : 0 < h j k := lt_of_lt_of_le hη' hs
          have hc : 0 < scatAlpha S j * h i j * h j k := by positivity
          have a1 := slk_re_inner (U i j) ((S - 1) k j • Y i k)
          rw [norm_smul] at a1
          have a2 := slk_amgm (‖(S - 1) k j‖ * u) ‖Y i k‖ (div_pos hτ₁ hc)
          have hB : ‖(S - 1) k j‖ ^ 2 = scatW S k j := rfl
          have a4 : τ₁ / (scatAlpha S j * h i j * h j k) * (‖(S - 1) k j‖ * u) ^ 2 =
              2 * (τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 * (scatW S k j / h j k)) := by
            rw [mul_pow, hB]; field_simp
          have a5 : ‖Y i k‖ ^ 2 / (τ₁ / (scatAlpha S j * h i j * h j k)) =
              2 * (1 / (2 * τ₁) * (scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2)) := by
            field_simp
          simp only [he]
          nlinarith
        · simp [hs]
      have hsk : ∑ k, (if η' ≤ h j k then scatW S k j / h j k else 0) ≤ scatAlpha S j / η' := by
        calc ∑ k, (if η' ≤ h j k then scatW S k j / h j k else 0)
            ≤ ∑ k, scatW S j k / η' := Finset.sum_le_sum fun k _ => by
              split_ifs with hs
              · rw [slk_W_symm hT k j]
                exact div_le_div_of_nonneg_left (hW0 j k) hη' hs
              · exact div_nonneg (hW0 j k) hη'.le
          _ = scatAlpha S j / η' := by rw [← Finset.sum_div]; rfl
      have hstrong : ∑ k ∈ Finset.univ.filter near, (if η' ≤ h j k then e i j k else 0) ≤
          τ₁ / (2 * η * η') * u ^ 2 + 1 / (2 * τ₁) * ∑ k,
            (if η' ≤ h j k then scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2 else 0) := by
        have hnn : ∀ k, 0 ≤ (if η' ≤ h j k then τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 *
            (scatW S k j / h j k) else 0) +
            (if η' ≤ h j k then 1 / (2 * τ₁) * (scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2)
              else 0) := fun k => by
          split_ifs with hs
          · have hhk : 0 < h j k := lt_of_lt_of_le hη' hs
            exact add_nonneg (mul_nonneg (mul_nonneg (div_nonneg hτ₁.le
              (mul_nonneg two_pos.le (mul_nonneg haj.le hh0.le))) (sq_nonneg _))
              (div_nonneg (hW0 k j) hhk.le)) (mul_nonneg (div_nonneg one_pos.le
              (mul_nonneg two_pos.le hτ₁.le)) (mul_nonneg (mul_nonneg (mul_nonneg haj.le hh0.le)
              hhk.le) (sq_nonneg _)))
          · simp
        calc _ ≤ ∑ k ∈ Finset.univ.filter near, ((if η' ≤ h j k then
              τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 * (scatW S k j / h j k) else 0) +
              (if η' ≤ h j k then 1 / (2 * τ₁) * (scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2)
                else 0)) := Finset.sum_le_sum fun k _ => hk k
          _ ≤ ∑ k, ((if η' ≤ h j k then
              τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 * (scatW S k j / h j k) else 0) +
              (if η' ≤ h j k then 1 / (2 * τ₁) * (scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2)
                else 0)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hnn k
          _ = τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 *
                (∑ k, (if η' ≤ h j k then scatW S k j / h j k else 0)) +
              1 / (2 * τ₁) * ∑ k,
                (if η' ≤ h j k then scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2 else 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          _ ≤ τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 * (scatAlpha S j / η') +
              1 / (2 * τ₁) * ∑ k,
                (if η' ≤ h j k then scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2 else 0) := by
            gcongr
          _ ≤ _ := by
            have e1 : τ₁ / (2 * (scatAlpha S j * h i j)) * u ^ 2 * (scatAlpha S j / η') =
                τ₁ / (2 * h i j * η') * u ^ 2 := by field_simp
            rw [e1]
            gcongr
      have hZ : Zt i j = h i j * ‖Y i j‖ ^ 2 + ∑ k,
          (if η' ≤ h j k then scatAlpha S j * h i j * h j k * ‖Y i k‖ ^ 2 else 0) := by
        simp [hZt, hu]
      rw [hZ]
      have hcoef : τ₁ / (2 * η) * u ^ 2 + τ₁ / (2 * η * η') * u ^ 2 ≤ 1 / 2 * u ^ 2 := by
        have : τ₁ / (2 * η) + τ₁ / (2 * η * η') = τ₁ * (1 + 1 / η') / (2 * η) := by field_simp
        have h' : τ₁ * (1 + 1 / η') / (2 * η) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        nlinarith [sq_nonneg u]
      linarith
    · have hUe : U i j = 0 := by simp [hU, hu]
      simp [he, hUe, hZt, hu]
  set Kn := Finset.univ.filter near with hKn
  set Kf := Finset.univ.filter (fun k => ¬ near k) with hKf
  set b : ι → ι → ℝ := fun i j =>
    if used i j then scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2 else 0 with hb
  set a : ι → ι → ℝ := fun k j => if h j k < η' then scatW S k j else 0 with ha
  -- step 4: weak near links, by Cauchy–Schwarz against `ρ_i`
  have h4 : ∀ i ∈ I, 2 * ∑ j ∈ J, ∑ k ∈ Kn, (if h j k < η' then e i j k else 0) ≤
      τ₂ * (ρ i * ∑ k ∈ Kn, ‖Y i k‖ ^ 2) + 1 / τ₂ * (1 / η * ∑ k ∈ Kn, ∑ j ∈ J, a k j * b i j) := by
    intro i hi
    have hρi : 0 < ρ i := hρ i hi
    set J' := J.filter (used i) with hJ'
    set x : ι → ι → ℝ := fun k j => if h j k < η' then ‖(S - 1) k j‖ * ‖U i j‖ else 0 with hx
    have sa : ∑ j ∈ J, ∑ k ∈ Kn, (if h j k < η' then e i j k else 0) ≤
        ∑ k ∈ Kn, ‖Y i k‖ * ∑ j ∈ J', x k j := by
      have hJx : ∀ k, ∑ j ∈ J, x k j = ∑ j ∈ J', x k j := fun k => by
        rw [hJ', Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hu : used i j
        · simp [hu]
        · simp [hx, hU, hu]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← hJx, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hw : h j k < η'
      · simp only [hw, ite_true, hx, he]
        have := slk_re_inner (U i j) ((S - 1) k j • Y i k)
        rw [norm_smul] at this
        linarith
      · simp [hw, hx]
    have hP : ∀ j ∈ J', 0 < scatP S i j := fun j hj => by
      have hu := (Finset.mem_filter.1 hj).2
      obtain ⟨-, -, -, hhη⟩ := hused i j hu
      obtain ⟨hai, haj, hW⟩ := slk_h_pos hη hhη
      exact div_pos (lt_of_lt_of_le (by positivity) hW) hai
    have hρ' : ρ i = ∑ j ∈ J', scatP S i j := by rw [hJ', Finset.sum_filter]
    have sc : ∀ k, (∑ j ∈ J', x k j) ^ 2 / ρ i ≤ 1 / η * ∑ j ∈ J, a k j * b i j := fun k => by
      rw [hρ']
      refine (Finset.sq_sum_div_le_sum_sq_div J' (x k) hP).trans ?_
      have hJb : ∑ j ∈ J, a k j * b i j = ∑ j ∈ J', a k j *
          (scatW S i j / scatAlpha S j * ‖F j - F i‖ ^ 2) := by
        rw [hJ', Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hu : used i j <;> simp [hb, hu]
      rw [hJb, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hu := (Finset.mem_filter.1 hj).2
      obtain ⟨-, -, hne, hhη⟩ := hused i j hu
      obtain ⟨hai, haj, hW⟩ := slk_h_pos hη hhη
      have hW0' : 0 < scatW S i j := lt_of_lt_of_le (by positivity) hW
      by_cases hw : h j k < η'
      · have hUn : ‖U i j‖ ^ 2 = scatW S i j * ‖F j - F i‖ ^ 2 := by
          simp only [hU, hu, ite_true]
          rw [norm_smul, mul_pow, slk_W_eq_sq S hne]
        have hB : ‖(S - 1) k j‖ ^ 2 = scatW S k j := rfl
        have e1 : x k j ^ 2 / scatP S i j = scatW S k j * scatAlpha S i * ‖F j - F i‖ ^ 2 := by
          simp only [hx, hw, ite_true, scatP]
          rw [mul_pow, hB, hUn]
          field_simp
        rw [e1]
        simp only [ha, hw, ite_true]
        have hα : scatAlpha S i ≤ 1 / η * (scatW S i j / scatAlpha S j) := by
          rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
          linarith
        have hk0 := hW0 k j
        calc scatW S k j * scatAlpha S i * ‖F j - F i‖ ^ 2
            ≤ scatW S k j * (1 / η * (scatW S i j / scatAlpha S j)) * ‖F j - F i‖ ^ 2 := by gcongr
          _ = _ := by ring
      · simp [hx, ha, hw]
    calc 2 * ∑ j ∈ J, ∑ k ∈ Kn, (if h j k < η' then e i j k else 0)
        ≤ ∑ k ∈ Kn, 2 * (‖Y i k‖ * ∑ j ∈ J', x k j) := by rw [← Finset.mul_sum]; linarith
      _ ≤ ∑ k ∈ Kn, (τ₂ * ρ i * ‖Y i k‖ ^ 2 + (∑ j ∈ J', x k j) ^ 2 / (τ₂ * ρ i)) :=
          Finset.sum_le_sum fun k _ => slk_amgm _ _ (by positivity)
      _ ≤ ∑ k ∈ Kn, (τ₂ * ρ i * ‖Y i k‖ ^ 2 + 1 / τ₂ * (1 / η * ∑ j ∈ J, a k j * b i j)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := sc k
          have e2 : (∑ j ∈ J', x k j) ^ 2 / (τ₂ * ρ i) =
              1 / τ₂ * ((∑ j ∈ J', x k j) ^ 2 / ρ i) := by field_simp
          rw [e2]
          gcongr
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            mul_assoc]
  -- step 5: assemble
  have hpt : ∀ i j, ‖U i j‖ ^ 2 ≤ 1 / τ₁ * Zt i j +
      2 * (∑ k ∈ Kn, (if h j k < η' then e i j k else 0)) + 2 * ∑ k ∈ Kf, e i j k :=
      fun i j => by
    have a1 := h1 i j
    have a2 := h2 i j
    have a3 := h3 i j
    have e3 : 1 / (2 * τ₁) * Zt i j = 1 / 2 * (1 / τ₁ * Zt i j) := by ring
    linarith
  have hfar : ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ Kf, e i j k =
      (∑ i ∈ I, ∑ j ∈ J, inner ℂ (U i j) (∑ k ∈ Kf, (S - 1) k j • Y i k)).re := by
    simp only [he, inner_sum, Complex.re_sum]
  have hsum : ∑ i ∈ I, ∑ j ∈ J, ‖U i j‖ ^ 2 ≤ 1 / τ₁ * (∑ i ∈ I, ∑ j ∈ J, Zt i j) +
      (∑ i ∈ I, 2 * ∑ j ∈ J, ∑ k ∈ Kn, (if h j k < η' then e i j k else 0)) +
      2 * ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ Kf, e i j k := by
    calc _ ≤ ∑ i ∈ I, ∑ j ∈ J, (1 / τ₁ * Zt i j +
          2 * (∑ k ∈ Kn, (if h j k < η' then e i j k else 0)) + 2 * ∑ k ∈ Kf, e i j k) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hw : ∑ i ∈ I, 2 * ∑ j ∈ J, ∑ k ∈ Kn, (if h j k < η' then e i j k else 0) ≤
      τ₂ * (∑ i ∈ I, ρ i * ∑ k ∈ Kn, ‖Y i k‖ ^ 2) +
      1 / τ₂ * (1 / η * ∑ k ∈ Kn, ∑ j ∈ J, a k j * ∑ i ∈ I, b i j) := by
    refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm]
    congr 3
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hfar] at hsum
  refine hsum.trans ?_
  show _ ≤ 1 / τ₁ * (∑ i ∈ I, ∑ j ∈ J, Zt i j) + τ₂ * (∑ i ∈ I, ρ i * ∑ k ∈ Kn, ‖Y i k‖ ^ 2) +
      1 / τ₂ * (1 / η * ∑ k ∈ Kn, ∑ j ∈ J, a k j * ∑ i ∈ I, b i j) +
      2 * (∑ i ∈ I, ∑ j ∈ J, inner ℂ (U i j) (∑ k ∈ Kf, (S - 1) k j • Y i k)).re
  linarith [hw]

end Algebra

/-! ### The groups of strong links, (44.11) [eq:FS10] -/

section Groups

open scoped Classical

/-- The lowest scale exponent of the groups over a slab `v ≤ b₀ ≤ v + 1`. -/
def spatialLinks_k0 (v h : ℝ) : ℕ := ⌈v + 2 - 16 * h ^ 2⌉₊

/-- The number of scale exponents of the groups over a slab `v ≤ b₀ ≤ v + 1`. -/
def spatialLinks_nk (v h : ℝ) : ℕ := ⌊v + 16 * h ^ 2⌋₊ + 1 - spatialLinks_k0 v h

/-- The group indices: an exponent `k₀ + t` and a cell corner of side `2^{k₀+t}`. -/
abbrev spatialLinks_Idx (N : ℕ) [NeZero N] (v h : ℝ) : Type :=
  {u : Fin (spatialLinks_nk v h) × Site N // 2 ^ (spatialLinks_k0 v h + u.1.val) ∣ u.2.1.val ∧
    2 ^ (spatialLinks_k0 v h + u.1.val) ∣ u.2.2.val}

/-- The columns of the group with exponent `k` and corner `c`: the kept centres of row radius
`2^k` whose cell of side `2^k` has corner `c`. -/
def spatialLinks_col (Y : FSData) (a σ₀ A η C p δ K : ℝ) (k : ℕ) (c : Site Y.N) (q : Y.Ω × ℝ)
    (z : ℝ) (j : Site Y.N) : Prop :=
  spatialLinks_ret (Y.S q) Y.beta (Y.b₀ q.2 + z) a Y.h σ₀ A η C p δ K Y.D j ∧
    rowRadius (Y.S q) Y.beta (Y.b₀ q.2 + z) j = 2 ^ k ∧ spatialLinks_cc k j = c

/-- The row number `ρ_i = Σ_{j ∈ J} P_{ij}` over the kept links `(j, i)` of the group. -/
def spatialLinks_rho (Y : FSData) (a σ₀ A η C p δ K : ℝ) (k : ℕ) (c : Site Y.N) (q : Y.Ω × ℝ)
    (z : ℝ) (i : Site Y.N) : ℝ :=
  ∑ j, if spatialLinks_col Y a σ₀ A η C p δ K k c q z j ∧
    spatialLinks_rem (Y.S q) Y.beta (Y.b₀ q.2 + z) σ₀ A η C j i then scatP (Y.S q) i j else 0

/-- The group of index `u`: scale `2^{k₀+t}`, cell point the corner, columns as above, rows
the sites with `ρ_i > 0`, and empty portions `L₁, L₂`. -/
def spatialLinks_grp (Y : FSData) (v a σ₀ A η C p δ K : ℝ) (u : spatialLinks_Idx Y.N v Y.h)
    (q : Y.Ω × ℝ) (z : ℝ) : FSGroup Y.N where
  R := 2 ^ (spatialLinks_k0 v Y.h + u.val.1.val)
  o := u.val.2
  I := Finset.univ.filter fun i =>
    0 < spatialLinks_rho Y a σ₀ A η C p δ K (spatialLinks_k0 v Y.h + u.val.1.val) u.val.2 q z i
  J := Finset.univ.filter fun j =>
    spatialLinks_col Y a σ₀ A η C p δ K (spatialLinks_k0 v Y.h + u.val.1.val) u.val.2 q z j
  L₁ := ∅
  L₂ := ∅
  ρ := spatialLinks_rho Y a σ₀ A η C p δ K (spatialLinks_k0 v Y.h + u.val.1.val) u.val.2 q z

/-- The groups indexed by `Fin n`. -/
def spatialLinks_Γ (Y : FSData) (v a σ₀ A η C p δ K : ℝ) :
    Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h)) → Y.Ω × ℝ → ℝ → FSGroup Y.N :=
  fun t => spatialLinks_grp Y v a σ₀ A η C p δ K ((Fintype.equivFin _).symm t)

variable (Y : FSData) {v : ℝ} (a σ₀ A η C pr δ K : ℝ)

/-- A column determines its group. -/
private theorem slk_col_unique {u u' : spatialLinks_Idx Y.N v Y.h} {q : Y.Ω × ℝ} {z : ℝ}
    {j : Site Y.N}
    (h : spatialLinks_col Y a σ₀ A η C pr δ K (spatialLinks_k0 v Y.h + u.val.1.val) u.val.2 q z j)
    (h' : spatialLinks_col Y a σ₀ A η C pr δ K (spatialLinks_k0 v Y.h + u'.val.1.val) u'.val.2 q z
      j) :
    u = u' := by
  have hk : spatialLinks_k0 v Y.h + u.val.1.val = spatialLinks_k0 v Y.h + u'.val.1.val :=
    pow_right_injective₀ two_pos (by norm_num : (2 : ℝ) ≠ 1) (h.2.1.symm.trans h'.2.1)
  have ht : u.val.1 = u'.val.1 := Fin.ext (by omega)
  have hc : u.val.2 = u'.val.2 := by rw [← h.2.2, ← h'.2.2, hk]
  exact Subtype.ext (Prod.ext ht hc)

/-- `GroupHyp.scale` on a slab. -/
private theorem slk_g_scale (hv : ∀ s, v ≤ Y.b₀ s ∧ Y.b₀ s ≤ v + 1) (hv0 : 0 ≤ v) (hZ : Y.Z ≤ 1)
    (t p z) (hz : z ∈ Set.Icc 0 Y.Z) :
    (∃ k : ℕ, (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R = 2 ^ k) ∧
    |Real.logb 2 (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R - (Y.b₀ p.2 + z)| ≤
      16 * Y.h ^ 2 := by
  set u := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t
  set k := spatialLinks_k0 v Y.h + u.val.1.val with hk
  have hR : (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R = 2 ^ k := rfl
  refine ⟨⟨k, hR⟩, ?_⟩
  rw [hR, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hb := hv p.2
  have hh := sq_nonneg Y.h
  have h0 : v + 2 - 16 * Y.h ^ 2 ≤ (spatialLinks_k0 v Y.h : ℝ) := Nat.le_ceil _
  have hn := u.val.1.isLt
  have h1 : k ≤ ⌊v + 16 * Y.h ^ 2⌋₊ := by
    unfold spatialLinks_nk at hn
    omega
  have h2 : (k : ℝ) ≤ v + 16 * Y.h ^ 2 := (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
  have h3 : (spatialLinks_k0 v Y.h : ℝ) ≤ k := by rw [hk]; exact_mod_cast Nat.le_add_right _ _
  rw [abs_le]
  constructor <;> linarith [hz.1, hz.2]

/-- `GroupHyp.cols`. -/
private theorem slk_g_cols {Cg : ℝ} (hCg : 3 ≤ Cg) (t p z) (j : Site Y.N)
    (hj : j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J) :
    ‖siteVec Y.N j - siteVec Y.N (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).o‖ ≤
      Cg * (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R := by
  set u := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t
  have hj' := (Finset.mem_filter.1 hj).2
  have ho : (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).o =
      spatialLinks_cc (spatialLinks_k0 v Y.h + u.val.1.val) j := hj'.2.2.symm
  rw [ho]
  refine (slk_cc_dist _ j).trans ?_
  exact mul_le_mul_of_nonneg_right hCg (by positivity)

/-- `0 ≤ ρ_i ≤ 1`. -/
private theorem slk_rho_bd (k : ℕ) (c : Site Y.N) (q : Y.Ω × ℝ) (z : ℝ) (i : Site Y.N) :
    0 ≤ spatialLinks_rho Y a σ₀ A η C pr δ K k c q z i ∧
      spatialLinks_rho Y a σ₀ A η C pr δ K k c q z i ≤ 1 := by
  unfold spatialLinks_rho
  refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
  · split_ifs
    · exact slk_P_nonneg _ _ _
    · exact le_rfl
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (slk_sumP_le (Y.S q) i)
    split_ifs
    · exact le_rfl
    · exact slk_P_nonneg _ _ _

/-- `GroupHyp.rows`. -/
private theorem slk_g_rows (hβ : 0 < Y.beta) {Cg : ℝ} (hCA : A + 3 ≤ Cg) (hCC : C ≤ Cg) (t p z)
    (i : Site Y.N) (hi : i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).I) :
    0 < (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i ∧
    (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i ≤ 1 ∧
    ‖siteVec Y.N i - siteVec Y.N (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).o‖ ≤
      Cg * (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R ∧
    fsE (Y.S p) Y.beta (Y.b₀ p.2 + z) i ≤
      Cg * fsQ Y.beta (Y.b₀ p.2 + z) (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R := by
  set u := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t
  set k := spatialLinks_k0 v Y.h + u.val.1.val with hk
  have hpos : 0 < spatialLinks_rho Y a σ₀ A η C pr δ K k u.val.2 p z i := (Finset.mem_filter.1 hi).2
  refine ⟨hpos, (slk_rho_bd Y a σ₀ A η C pr δ K k u.val.2 p z i).2, ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hc : spatialLinks_col Y a σ₀ A η C pr δ K k u.val.2 p z j ∧
      spatialLinks_rem (Y.S p) Y.beta (Y.b₀ p.2 + z) σ₀ A η C j i := by
    by_contra hn
    exact hj (if_neg hn)
  obtain ⟨⟨-, hRj, hcc⟩, -, hle, -, hE⟩ := hc
  have hR : (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R = 2 ^ k := rfl
  have ho : (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).o = spatialLinks_cc k j := hcc.symm
  rw [hR, ho]
  rw [hRj] at hle hE
  refine ⟨?_, ?_⟩
  · calc ‖siteVec Y.N i - siteVec Y.N (spatialLinks_cc k j)‖
        ≤ ‖siteVec Y.N j - siteVec Y.N i‖ +
          ‖siteVec Y.N j - siteVec Y.N (spatialLinks_cc k j)‖ := by
          rw [norm_sub_rev (siteVec Y.N j)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A * 2 ^ k + 3 * 2 ^ k := add_le_add hle (slk_cc_dist k j)
      _ = (A + 3) * 2 ^ k := by ring
      _ ≤ Cg * 2 ^ k := mul_le_mul_of_nonneg_right hCA (by positivity)
  · exact hE.trans (mul_le_mul_of_nonneg_right hCC (slk_Q_pos hβ _ (by positivity)).le)

/-- `GroupHyp.col_overlap`. -/
private theorem slk_g_colov {Cg : ℝ} (hCg : 1 ≤ Cg) (p z) (j : Site Y.N) :
    ((Finset.univ.filter (fun t => j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J)).card : ℝ) ≤
      Cg := by
  refine le_trans ?_ hCg
  have : (Finset.univ.filter (fun t => j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J)).card
      ≤ 1 := by
    refine Finset.card_le_one.2 fun t ht t' ht' => ?_
    have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).2).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 ht').2).2
    exact (Fintype.equivFin _).symm.injective (slk_col_unique Y a σ₀ A η C pr δ K h1 h2)
  exact_mod_cast this

/-- `GroupHyp.row_overlap`. -/
private theorem slk_g_rowov {Cg : ℝ} (hCg : 1 ≤ Cg) (p z) (i : Site Y.N) :
    ∑ t ∈ Finset.univ.filter (fun t => i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).I),
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i ≤ Cg := by
  set e := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm
  set kk : Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h)) → ℕ :=
    fun t => spatialLinks_k0 v Y.h + (e t).val.1.val
  set g : Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h)) → Site Y.N → ℝ := fun t j =>
    if spatialLinks_col Y a σ₀ A η C pr δ K (kk t) (e t).val.2 p z j ∧
      spatialLinks_rem (Y.S p) Y.beta (Y.b₀ p.2 + z) σ₀ A η C j i then scatP (Y.S p) i j else 0
  have hg0 : ∀ t j, 0 ≤ g t j := fun t j => by
    simp only [g]; split_ifs
    · exact slk_P_nonneg _ _ _
    · exact le_rfl
  have hρ : ∀ t, (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i = ∑ j, g t j := fun t => rfl
  have hone : ∀ j, ∑ t, g t j ≤ scatP (Y.S p) i j := fun j => by
    by_cases hex : ∃ t, spatialLinks_col Y a σ₀ A η C pr δ K (kk t) (e t).val.2 p z j
    · obtain ⟨t₀, ht₀⟩ := hex
      rw [Finset.sum_eq_single t₀]
      · simp only [g]; split_ifs
        · exact le_rfl
        · exact slk_P_nonneg _ _ _
      · intro t _ hne
        simp only [g]
        rw [if_neg]
        rintro ⟨hc, -⟩
        exact hne (e.injective (slk_col_unique Y a σ₀ A η C pr δ K hc ht₀))
      · intro h; exact absurd (Finset.mem_univ _) h
    · push_neg at hex
      rw [Finset.sum_eq_zero fun t _ => by simp only [g]; rw [if_neg fun h => hex t h.1]]
      exact slk_P_nonneg _ _ _
  calc _ ≤ ∑ t, (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ =>
          (slk_rho_bd Y a σ₀ A η C pr δ K _ _ p z i).1
    _ = ∑ j, ∑ t, g t j := by simp only [hρ]; exact Finset.sum_comm
    _ ≤ ∑ j, scatP (Y.S p) i j := Finset.sum_le_sum fun j _ => hone j
    _ ≤ 1 := slk_sumP_le _ _
    _ ≤ Cg := hCg

/-- `GroupHyp.cells`. -/
private theorem slk_g_cells {Cg : ℝ} (hCg : 16 ≤ Cg) (p z) (R : ℝ) (x : Site Y.N) :
    ((Finset.univ.filter (fun t => (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R = R ∧
      ‖siteVec Y.N (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).o - siteVec Y.N x‖ ≤ R)).card : ℝ)
      ≤ Cg := by
  set e := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm
  set s := Finset.univ.filter (fun t => (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R = R ∧
      ‖siteVec Y.N (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).o - siteVec Y.N x‖ ≤ R)
  refine le_trans ?_ hCg
  rcases s.eq_empty_or_nonempty with hs | ⟨t₀, ht₀⟩
  · rw [hs]; norm_num
  have hR0 := (Finset.mem_filter.1 ht₀).2.1
  set k := spatialLinks_k0 v Y.h + (e t₀).val.1.val with hk
  have hsame : ∀ t ∈ s, spatialLinks_k0 v Y.h + (e t).val.1.val = k := fun t ht => by
    have h1 := (Finset.mem_filter.1 ht).2.1
    exact pow_right_injective₀ two_pos (by norm_num : (2 : ℝ) ≠ 1) (h1.trans hR0.symm)
  have hcard : s.card ≤ (Finset.univ.filter (fun c : Site Y.N => (2 ^ k ∣ c.1.val ∧
      2 ^ k ∣ c.2.val) ∧ ‖siteVec Y.N c - siteVec Y.N x‖ ≤ 2 ^ k)).card := by
    refine Finset.card_le_card_of_injOn (fun t => (e t).val.2) (fun t ht => ?_)
      (fun t ht t' ht' h => ?_)
    · have ht1 := Finset.mem_coe.1 ht
      have hd := (e t).property
      rw [hsame t ht1] at hd
      have h2 := (Finset.mem_filter.1 ht1).2
      have hRt : (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R = 2 ^ k := by
        rw [← hsame t ht1]; rfl
      rw [hRt] at h2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have h3 := h2.2
      rw [← h2.1] at h3
      exact ⟨hd, h3⟩
    · have h1 := hsame t (Finset.mem_coe.1 ht)
      have h2 := hsame t' (Finset.mem_coe.1 ht')
      have h12 : (e t).val.1 = (e t').val.1 := Fin.ext (by omega)
      exact e.injective (Subtype.ext (Prod.ext h12 h))
  have := slk_card_corner k x
  exact_mod_cast hcard.trans this

/-- `GroupHyp.meas_R`. -/
private theorem slk_g_measR (t) :
    Measurable fun w : (Y.Ω × ℝ) × ℝ => (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).R :=
  measurable_const

/-- `GroupHyp.meas_o`. -/
private theorem slk_g_measO (t) (k : Site Y.N) :
    MeasurableSet {w : (Y.Ω × ℝ) × ℝ | (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).o = k} :=
  MeasurableSet.const (((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.2 = k)

variable {Y} in
/-- The column sets are measurable. -/
private theorem slk_col_meas (hS : ∀ i k, Measurable fun q => Y.S q i k) (hb0 : Measurable Y.b₀)
    (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8) (k : ℕ) (c j : Site Y.N) :
    MeasurableSet {w : (Y.Ω × ℝ) × ℝ | spatialLinks_col Y a σ₀ A η C pr δ K k c w.1 w.2 j} := by
  have hS' : ∀ i k, Measurable fun w : (Y.Ω × ℝ) × ℝ => Y.S w.1 i k :=
    fun i k => (hS i k).comp measurable_fst
  have hb : Measurable fun w : (Y.Ω × ℝ) × ℝ => Y.b₀ w.1.2 + w.2 :=
    (hb0.comp (measurable_snd.comp measurable_fst)).add measurable_snd
  exact (slk_ret_meas hS' hb hβ hβ8 a Y.h σ₀ A η C pr δ K Y.D j).inter
    ((measurableSet_eq_fun (slk_R_meas hS' hb hβ hβ8 j) measurable_const).inter
      (MeasurableSet.const _))

variable {Y} in
/-- The row numbers are measurable. -/
private theorem slk_rho_meas (hS : ∀ i k, Measurable fun q => Y.S q i k) (hb0 : Measurable Y.b₀)
    (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8) (k : ℕ) (c i : Site Y.N) :
    Measurable fun w : (Y.Ω × ℝ) × ℝ => spatialLinks_rho Y a σ₀ A η C pr δ K k c w.1 w.2 i := by
  have hS' : ∀ i k, Measurable fun w : (Y.Ω × ℝ) × ℝ => Y.S w.1 i k :=
    fun i k => (hS i k).comp measurable_fst
  have hb : Measurable fun w : (Y.Ω × ℝ) × ℝ => Y.b₀ w.1.2 + w.2 :=
    (hb0.comp (measurable_snd.comp measurable_fst)).add measurable_snd
  unfold spatialLinks_rho
  exact Finset.measurable_sum _ fun j _ => Measurable.ite
    ((slk_col_meas a σ₀ A η C pr δ K hS hb0 hβ hβ8 k c j).inter
      (slk_rem_meas hS' hb hβ hβ8 σ₀ A η C j i)) (slk_P_meas hS' i j) measurable_const

variable {Y} in
/-- `GroupHyp.meas_ρ`. -/
private theorem slk_g_measρ (hS : ∀ i k, Measurable fun q => Y.S q i k) (hb0 : Measurable Y.b₀)
    (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8) (t) (i : Site Y.N) :
    Measurable fun w : (Y.Ω × ℝ) × ℝ => (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).ρ i :=
  slk_rho_meas a σ₀ A η C pr δ K hS hb0 hβ hβ8 _ _ i

variable {Y} in
/-- `GroupHyp.meas_sets`. -/
private theorem slk_g_measSets (hS : ∀ i k, Measurable fun q => Y.S q i k) (hb0 : Measurable Y.b₀)
    (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8) (t) (s : Finset (Site Y.N)) :
    MeasurableSet {w : (Y.Ω × ℝ) × ℝ | (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).I = s} ∧
    MeasurableSet {w : (Y.Ω × ℝ) × ℝ | (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).J = s} ∧
    MeasurableSet {w : (Y.Ω × ℝ) × ℝ | (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).L₁ = s} ∧
    MeasurableSet {w : (Y.Ω × ℝ) × ℝ |
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).L₂ = s} := by
  set u := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t
  set k := spatialLinks_k0 v Y.h + u.val.1.val
  refine ⟨?_, ?_, MeasurableSet.const ((∅ : Finset (Site Y.N)) = s),
    MeasurableSet.const ((∅ : Finset (Site Y.N)) = s)⟩
  · have e : {w : (Y.Ω × ℝ) × ℝ | (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).I = s} =
        ⋂ i, {w | 0 < spatialLinks_rho Y a σ₀ A η C pr δ K k u.val.2 w.1 w.2 i ↔ i ∈ s} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff]
      exact Iff.rfl.trans (by simp [spatialLinks_Γ, spatialLinks_grp, u, k])
    rw [e]
    refine MeasurableSet.iInter fun i => ?_
    have hm := slk_rho_meas a σ₀ A η C pr δ K hS hb0 hβ hβ8 k u.val.2 i
    by_cases hi : i ∈ s
    · simp only [hi, iff_true]
      exact measurableSet_lt measurable_const hm
    · simp only [hi, iff_false, not_lt]
      exact measurableSet_le hm measurable_const
  · have e : {w : (Y.Ω × ℝ) × ℝ | (spatialLinks_Γ Y v a σ₀ A η C pr δ K t w.1 w.2).J = s} =
        ⋂ j, {w | spatialLinks_col Y a σ₀ A η C pr δ K k u.val.2 w.1 w.2 j ↔ j ∈ s} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff]
      exact Iff.rfl.trans (by simp [spatialLinks_Γ, spatialLinks_grp, u, k])
    rw [e]
    refine MeasurableSet.iInter fun j => ?_
    have hm := slk_col_meas a σ₀ A η C pr δ K hS hb0 hβ hβ8 k u.val.2 j
    by_cases hj : j ∈ s
    · simp only [hj, iff_true]
      exact hm
    · simp only [hj, iff_false]
      exact hm.compl

/-- `h_{ij} = h_{ji}` for symmetric `S`. -/
private theorem slk_wH_symm {S : Matrix (Site Y.N) (Site Y.N) ℂ} (hT : Sᵀ = S) (i j : Site Y.N) :
    wH (scatW S) i j = wH (scatW S) j i := by
  unfold wH wQ
  rw [slk_W_symm hT i j, mul_comm (wAlpha (scatW S) i)]

/-- The kept links of a group meet the hypotheses of the pointwise split. -/
private theorem slk_g_used (hT : ∀ q, (Y.S q)ᵀ = Y.S q) (hσ : 0 < σ₀) (hη : 0 < η) (t p z)
    (i j : Site Y.N)
    (h : spatialLinks_col Y a σ₀ A η C pr δ K
      (spatialLinks_k0 v Y.h + ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.1.val)
      ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.2 p z j ∧
      spatialLinks_rem (Y.S p) Y.beta (Y.b₀ p.2 + z) σ₀ A η C j i) :
    i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).I ∧
      j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J ∧ i ≠ j ∧
      η ≤ wH (scatW (Y.S p)) i j := by
  obtain ⟨hc, hr⟩ := h
  have hwh : η ≤ wH (scatW (Y.S p)) i j := by rw [slk_wH_symm Y (hT p)]; exact hr.2.2.1
  refine ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, ?_, hwh⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨hai, haj, hW⟩ := slk_h_pos hη hwh
    have hP : 0 < scatP (Y.S p) i j := div_pos (lt_of_lt_of_le (by positivity) hW) hai
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j' => if spatialLinks_col Y a σ₀ A
      η C pr δ K _ _ p z j' ∧ spatialLinks_rem (Y.S p) Y.beta (Y.b₀ p.2 + z) σ₀ A η C j' i then
      scatP (Y.S p) i j' else 0) (fun j' _ => ?_) (Finset.mem_univ j))
    · simp only [hc, hr, and_self, ite_true]; exact hP
    · split_ifs
      · exact slk_P_nonneg _ _ _
      · exact le_rfl
  · rintro rfl
    have h1 := hr.1
    rw [hc.2.1, sub_self, norm_zero] at h1
    exact absurd h1 (not_le.2 (mul_pos hσ (pow_pos two_pos _)))

/-- The row number of a group is the kept probability over its columns. -/
private theorem slk_g_rho (t p z) (i : Site Y.N) :
    (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i =
      ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J, if spatialLinks_col Y a σ₀ A η C pr δ K
      (spatialLinks_k0 v Y.h + ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.1.val)
      ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.2 p z j ∧
      spatialLinks_rem (Y.S p) Y.beta (Y.b₀ p.2 + z) σ₀ A η C j i then scatP (Y.S p) i j
      else 0 := by
  change spatialLinks_rho _ _ _ _ _ _ _ _ _ _ _ _ _ i = ∑ j ∈ Finset.univ.filter _, _
  unfold spatialLinks_rho
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : spatialLinks_col Y a σ₀ A η C pr δ K
    (spatialLinks_k0 v Y.h + ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.1.val)
    ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.2 p z j
  · simp [h]
  · simp [h]

/-- `Σ_{i ∈ I} ρ_i α_i ≤ Σ_{j ∈ J} α_j`. -/
private theorem slk_g_rowmass (hT : ∀ q, (Y.S q)ᵀ = Y.S q) (t p z) :
    ∑ i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).I,
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i * scatAlpha (Y.S p) i ≤
    ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J, scatAlpha (Y.S p) j := by
  set S := Y.S p
  set J := (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J with hJ
  have hW0 := slk_W_nonneg S
  have h1 : ∀ i, (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i * scatAlpha S i ≤
      ∑ j ∈ J, scatW S i j := fun i => by
    rw [slk_g_rho, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · unfold scatP
      rcases (slk_alpha_nonneg S i).eq_or_lt with h0 | h0
      · rw [← h0, div_zero, zero_mul]; exact hW0 i j
      · rw [div_mul_cancel₀ _ h0.ne']
    · rw [zero_mul]; exact hW0 i j
  calc _ ≤ ∑ i, (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i * scatAlpha S i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          mul_nonneg (slk_rho_bd Y a σ₀ A η C pr δ K _ _ p z i).1 (slk_alpha_nonneg S i)
    _ ≤ ∑ i, ∑ j ∈ J, scatW S i j := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ j ∈ J, ∑ i, scatW S j i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => slk_W_symm (hT p) i j
    _ = _ := rfl

/-- `GroupHyp.aperture`: `Σ_{i ∈ I} ρ_i α_i ≤ Σ_{j ∈ J} α_j ≤ 𝒩_j(R; 6, δ) ≤ K D`, with
`δ ≤ δ₀(a)` of the broad rows. -/
private theorem slk_g_aperture (hT : ∀ q, (Y.S q)ᵀ = Y.S q) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (ha : 0 < a) (ha1 : a < 1)
    (hδ : δ ≤ ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 *
      (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)))
    (hD : 0 ≤ Y.D) {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hK : K ≤ Cg) (t p z) :
    ∑ i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).I,
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i * scatAlpha (Y.S p) i ≤ Cg * Y.D := by
  set u := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t
  set k := spatialLinks_k0 v Y.h + u.val.1.val with hk
  set S := Y.S p
  set b := Y.b₀ p.2 + z
  set J := (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J with hJ
  have hJm : ∀ j, j ∈ J ↔ spatialLinks_col Y a σ₀ A η C pr δ K k u.val.2 p z j := fun j => by
    simp [hJ, spatialLinks_Γ, spatialLinks_grp, u, k]
  have hW0 := slk_W_nonneg S
  have h2 := slk_g_rowmass Y a σ₀ A η C pr δ K hT t p z
  refine h2.trans ?_
  rcases J.eq_empty_or_nonempty with he | ⟨j, hj⟩
  · rw [← hJ, he, Finset.sum_empty]; exact mul_nonneg hCg0 hD
  obtain ⟨hret, hRj, hcj⟩ := (hJm j).1 hj
  have hsub : J ⊆ Finset.univ.filter (fun i => ‖siteVec Y.N i - siteVec Y.N j‖ ≤ 6 * 2 ^ k ∧
      δ ≤ rowQR (scatW S) (2 ^ k) i) := fun j' hj' => by
    obtain ⟨hret', hRj', hcj'⟩ := (hJm j').1 hj'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · calc ‖siteVec Y.N j' - siteVec Y.N j‖
          ≤ ‖siteVec Y.N j' - siteVec Y.N (spatialLinks_cc k j')‖ +
            ‖siteVec Y.N j - siteVec Y.N (spatialLinks_cc k j)‖ := by
            rw [hcj, hcj', norm_sub_rev (siteVec Y.N j)]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 3 * 2 ^ k + 3 * 2 ^ k := add_le_add (slk_cc_dist k j') (slk_cc_dist k j)
        _ = 6 * 2 ^ k := by ring
    · have hq := (broad_annulus S hβ hβ8 ha ha1 hret'.1.1).2
      rw [hRj'] at hq
      exact hδ.trans hq
  have hap := hret.2.2.1
  rw [hRj] at hap
  calc ∑ j' ∈ J, scatAlpha S j'
      ≤ localAp (scatW S) (2 ^ k) 6 δ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => slk_alpha_nonneg S i
    _ ≤ K * Y.D := hap
    _ ≤ Cg * Y.D := mul_le_mul_of_nonneg_right hK hD

/-- A nonnegative function of the columns summed over all groups is at most its total sum: each
column is in at most one group. -/
private theorem slk_g_sumJ (p z) (f : Site Y.N → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ t, ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J, f j ≤ ∑ j, f j := by
  set e := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm
  have hJ : ∀ t j, j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J ↔
      spatialLinks_col Y a σ₀ A η C pr δ K (spatialLinks_k0 v Y.h + (e t).val.1.val)
        (e t).val.2 p z j := fun t j => by
    simp [spatialLinks_Γ, spatialLinks_grp, e]
  calc ∑ t, ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J, f j
      = ∑ j, ∑ t, if j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J then f j else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ j, f j := Finset.sum_le_sum fun j _ => by
        by_cases hex : ∃ t, j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J
        · obtain ⟨t₀, ht₀⟩ := hex
          rw [Finset.sum_eq_single t₀, if_pos ht₀]
          · intro t _ hne
            rw [if_neg]
            intro ht
            exact hne (e.injective (slk_col_unique Y a σ₀ A η C pr δ K ((hJ t j).1 ht)
              ((hJ t₀ j).1 ht₀)))
          · intro h; exact absurd (Finset.mem_univ _) h
        · push_neg at hex
          rw [Finset.sum_eq_zero fun t _ => if_neg (hex t)]
          exact hf j

/-- `GroupHyp.mass`: `[Σ_t ψ(R) G_o R² Σ_{i ∈ I} ρ_i α_i] ≤ 256 [Σ_j G_j α_j E_j] = 256 𝓕`, by
`G_o ≤ 4⁴ G_j` for `r_{jo} ≤ 3R ≤ 3 R_m` and `Q(R_j) ≤ E_j`. -/
private theorem slk_g_mass (hA : Y.Admissible) (hZ0 : 0 ≤ Y.Z) (hm : (2 : ℝ) ^ Y.m ≤ Y.N)
    (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8) (hv0 : 0 ≤ v)
    (hkm : v + 16 * Y.h ^ 2 ≤ Y.m) {Cg : ℝ} (hCg : 256 ≤ Cg) :
    Y.brk (fun q z => ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z)
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R *
      Y.G q.2 (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).o *
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R ^ 2 *
        ∑ i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).I,
          (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).ρ i * scatAlpha (Y.S q.1) i) ≤
      Cg * Y.FF := by
  obtain ⟨C₀, L, -, -, hg⟩ := hA.density
  have hG : IsSpreadKernel Y.N 15 (2 ^ Y.m) Y.G := isSpreadKernel_gKer hm hg
  have hT := hA.symm
  set F : (Y.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z => ∑ i, Y.G q.2 i *
    (scatAlpha (Y.S q.1) i * fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) i) with hF
  rw [slk_FF_eq, ← slk_brk_smul]
  refine slk_brk_mono hA hZ0 (slk_good_smul Cg (slk_good_ff hA hG hβ.le)) fun q z _ => ?_
  set S := Y.S q.1
  set b := Y.b₀ q.1.2 + z
  have hG0 : ∀ i, 0 ≤ Y.G q.2 i := fun i => (slk_G_bound hg _ _ _).1
  have hterm : ∀ t, 0 ≤ fsPsi Y.beta b (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R *
      Y.G q.2 (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).o *
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R ^ 2 ∧
      fsPsi Y.beta b (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R *
      Y.G q.2 (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).o *
      (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R ^ 2 *
        ∑ i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).I,
          (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).ρ i * scatAlpha S i ≤
      ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).J,
        256 * (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) := fun t => by
    set u := (Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t
    set k := spatialLinks_k0 v Y.h + u.val.1.val with hk
    have hR : (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R = 2 ^ k := rfl
    have ho : (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).o = u.val.2 := rfl
    have hc0 : 0 ≤ fsPsi Y.beta b (2 ^ k) * Y.G q.2 u.val.2 * (2 ^ k) ^ 2 :=
      mul_nonneg (mul_nonneg (slk_psi_nonneg hβ.le _ _) (hG0 _)) (by positivity)
    rw [hR, ho]
    refine ⟨hc0, ?_⟩
    refine (mul_le_mul_of_nonneg_left (slk_g_rowmass Y a σ₀ A η C pr δ K hT t q.1 z) hc0).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : spatialLinks_col Y a σ₀ A η C pr δ K k u.val.2 q.1 z j := by
      simpa [spatialLinks_Γ, spatialLinks_grp, u, k] using hj
    obtain ⟨hret, hRj, hcj⟩ := hj'
    obtain ⟨-, hQE, -, -⟩ := rowRadius_spec S hβ hβ8 hret.1.1.1
    rw [hRj] at hQE
    have hkm' : k ≤ Y.m := by
      have hn := u.val.1.isLt
      have h1 : k ≤ ⌊v + 16 * Y.h ^ 2⌋₊ := by unfold spatialLinks_nk at hn; omega
      have h2 : (k : ℝ) ≤ Y.m := ((Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))).trans hkm
      exact_mod_cast h2
    have hpow : (2 : ℝ) ^ k ≤ 2 ^ Y.m := pow_le_pow_right₀ one_le_two hkm'
    have hdist : ‖siteVec Y.N u.val.2 - siteVec Y.N j‖ / 2 ^ Y.m ≤ 3 := by
      rw [div_le_iff₀ (by positivity), norm_sub_rev, ← hcj]
      exact (slk_cc_dist k j).trans (by linarith)
    have hhar : Y.G q.2 u.val.2 ≤ 256 * Y.G q.2 j := by
      have h := gKer_harnack (m := Y.m) hg q.2 u.val.2 j
      have h4 : (1 + ‖siteVec Y.N u.val.2 - siteVec Y.N j‖ / 2 ^ Y.m) ^ 4 ≤ 256 := by
        have h0 : 0 ≤ ‖siteVec Y.N u.val.2 - siteVec Y.N j‖ / 2 ^ Y.m := by positivity
        calc (1 + ‖siteVec Y.N u.val.2 - siteVec Y.N j‖ / 2 ^ Y.m) ^ 4 ≤ (1 + 3) ^ 4 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = 256 := by norm_num
      exact h.trans (mul_le_mul_of_nonneg_right h4 (hG0 j))
    have hQ : fsPsi Y.beta b (2 ^ k) * (2 ^ k) ^ 2 = fsQ Y.beta b (2 ^ k) := by unfold fsQ; ring
    have hα := slk_alpha_nonneg S j
    calc fsPsi Y.beta b (2 ^ k) * Y.G q.2 u.val.2 * (2 ^ k) ^ 2 * scatAlpha S j
        = fsQ Y.beta b (2 ^ k) * Y.G q.2 u.val.2 * scatAlpha S j := by rw [← hQ]; ring
      _ ≤ fsE S Y.beta b j * (256 * Y.G q.2 j) * scatAlpha S j :=
          mul_le_mul_of_nonneg_right (mul_le_mul hQE hhar (hG0 _) (slk_E_nonneg S hβ.le b j)) hα
      _ = 256 * (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) := by ring
  refine ⟨Finset.sum_nonneg fun t _ => mul_nonneg (hterm t).1 (Finset.sum_nonneg fun i _ =>
    mul_nonneg (slk_rho_bd Y a σ₀ A η C pr δ K _ _ q.1 z i).1 (slk_alpha_nonneg S i)), ?_⟩
  calc _ ≤ ∑ t, ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).J,
        256 * (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) :=
        Finset.sum_le_sum fun t _ => (hterm t).2
    _ ≤ ∑ j, 256 * (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) :=
        slk_g_sumJ Y a σ₀ A η C pr δ K q.1 z _ fun j => mul_nonneg (by norm_num)
          (mul_nonneg (hG0 j) (mul_nonneg (slk_alpha_nonneg S j) (slk_E_nonneg S hβ.le b j)))
    _ = 256 * F q z := by rw [hF, Finset.mul_sum]
    _ ≤ Cg * F q z := mul_le_mul_of_nonneg_right hCg (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hG0 j) (mul_nonneg (slk_alpha_nonneg S j) (slk_E_nonneg S hβ.le b j)))

/-- The groups of strong links on a slab `v ≤ b₀ ≤ v + 1` with offsets in `[0, Z]`, `Z ≤ 1`,
meet (44.11) [eq:FS10] (`GroupHyp`) for `C_g ≥ max(256, A + 3, C, K)`. -/
private theorem slk_groupHyp (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (hv : ∀ s, v ≤ Y.b₀ s ∧ Y.b₀ s ≤ v + 1) (hv0 : 0 ≤ v) (hZ0 : 0 ≤ Y.Z) (hZ : Y.Z ≤ 1)
    (hm : (2 : ℝ) ^ Y.m ≤ Y.N) (hkm : v + 16 * Y.h ^ 2 ≤ Y.m) (ha : 0 < a) (ha1 : a < 1)
    (hδ : δ ≤ ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 *
      (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)))
    (hD : 0 ≤ Y.D) {Cg : ℝ} (hC256 : 256 ≤ Cg) (hCA : A + 3 ≤ Cg) (hCC : C ≤ Cg) (hK : K ≤ Cg) :
    Y.GroupHyp Cg (spatialLinks_Γ Y v a σ₀ A η C pr δ K) where
  scale t p z hz := slk_g_scale Y a σ₀ A η C pr δ K hv hv0 hZ t p z hz
  rows t p z _ i hi := slk_g_rows Y a σ₀ A η C pr δ K hβ hCA hCC t p z i hi
  cols t p z _ j hj := slk_g_cols Y a σ₀ A η C pr δ K (by linarith) t p z j hj
  aperture t p z _ := slk_g_aperture Y a σ₀ A η C pr δ K hA.symm hβ hβ8 ha ha1 hδ hD
    (by linarith) hK t p z
  row_overlap p z _ i := slk_g_rowov Y a σ₀ A η C pr δ K (by linarith) p z i
  col_overlap p z _ j := slk_g_colov Y a σ₀ A η C pr δ K (by linarith) p z j
  cells p z _ R x := slk_g_cells Y a σ₀ A η C pr δ K (by linarith) p z R x
  meas_R t := slk_g_measR Y a σ₀ A η C pr δ K t
  meas_ρ t i := slk_g_measρ a σ₀ A η C pr δ K hA.meas hA.b₀_meas hβ hβ8 t i
  meas_o t k := slk_g_measO Y a σ₀ A η C pr δ K t k
  meas_sets t s := slk_g_measSets a σ₀ A η C pr δ K hA.meas hA.b₀_meas hβ hβ8 t s
  mass := slk_g_mass Y a σ₀ A η C pr δ K hA hZ0 hm hβ hβ8 hv0 hkm hC256

end Groups

/-! ### The tests `X'_{m,y}` of (42.13) [eq:SG5] -/

section Tests

variable {N : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

private theorem slk_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((slk_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- The parametric test `a ↦ ∫_x G_{n,y(a)}(x) F(a, x) dx` is measurable. -/
private theorem slk_tA_meas {α : Type*} [MeasurableSpace α] (hg : TorusDensity N C₀ L g) (n : ℕ)
    {y : α → ℝ × ℝ} (hy : Measurable y) {F : α → (ℝ × ℝ) → ℝ}
    (hF : Measurable fun v : α × (ℝ × ℝ) => F v.1 v.2) :
    Measurable fun a => ∫ x in torusBox N, gKer N n g (y a) x * F a x := by
  have hH : Measurable fun w : α × (ℝ × ℝ) => gKer N n g (y w.1) w.2 * F w.1 w.2 :=
    ((slk_G_meas hg n).comp ((hy.comp measurable_fst).prodMk measurable_snd)).mul hF
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

private theorem slk_test_cont (R : ℝ) (i : Site N) : Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := slk_chordVec_cont N
  have h2 : Continuous fun x => fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then 2 * (WithLp.ofLp (R⁻¹ • (siteVec N i - chordVec N x))) ⟨k, h⟩
      else 1 - ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2 := by
    refine continuous_pi fun k => ?_
    by_cases hk : (k : ℕ) < 4
    · simp only [hk, dite_true]
      fun_prop
    · simp only [hk, dite_false]
      fun_prop
  have h1 : Continuous fun x =>
      sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) :=
    continuous_const.div (by fun_prop) fun x => by positivity
  exact h1.smul ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp h2)

private theorem slk_cplx_cont (R : ℝ) (i : Site N) :
    Continuous fun x => fsCplx (sphereTest N R x) i := by
  unfold fsCplx
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
  exact Complex.continuous_ofReal.comp
    ((continuous_apply c).comp ((PiLp.continuous_ofLp 2 _).comp (slk_test_cont R i)))

private theorem slk_vecYsq_cont {X ι F : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Matrix ι ι ℂ) {f : X → ι → F}
    (hf : ∀ l, Continuous fun x => f x l) (i k : ι) :
    Continuous fun x => vecYsq S (f x) i k := by
  unfold vecYsq vecY
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

private theorem slk_vecYsq_nonneg {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Matrix ι ι ℂ) (f : ι → F) (i k : ι) :
    0 ≤ vecYsq S f i k := by
  unfold vecYsq
  positivity

private theorem slk_vecYsq_meas {α : Type*} [MeasurableSpace α] [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k) (R : ℝ)
    (i k : Site N) :
    Measurable fun v : α × (ℝ × ℝ) => vecYsq (S v.1) (sphereTest N R v.2) i k := by
  have h1 : ∀ l, Measurable fun v : α × (ℝ × ℝ) => sphereTest N R v.2 l := fun l =>
    (slk_test_cont R l).measurable.comp measurable_snd
  have h2 : ∀ a b, Measurable fun v : α × (ℝ × ℝ) => S v.1 a b := fun a b =>
    (hS a b).comp measurable_fst
  unfold vecYsq vecY
  fun_prop

variable [NeZero N]

private theorem slk_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  slk_int1 N ((slk_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => by rw [abs_of_nonneg (slk_G_bound hg n y x).1]; exact (slk_G_bound hg n y x).2) hu

private theorem slk_tA_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (hΦ : ∀ f, 0 ≤ Φ f) : 0 ≤ testAt N n g y Φ :=
  setIntegral_nonneg (slk_box_meas N) fun x _ => mul_nonneg (slk_G_bound hg n y x).1 (hΦ _)

private theorem slk_tA_const_mul (n : ℕ) (y : ℝ × ℝ) (c : ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) :
    testAt N n g y (fun f => c * Φ f) = c * testAt N n g y Φ := by
  unfold testAt
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem slk_tA_add (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => Φ f + Ψ f) = testAt N n g y Φ + testAt N n g y Ψ := by
  unfold testAt
  simp_rw [mul_add]
  exact integral_add (slk_G_int hg n y hΦ) (slk_G_int hg n y hΨ)

private theorem slk_tA_sum (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {α : Type*}
    (s : Finset α) (Φ : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hc : ∀ a ∈ s, Continuous fun x => Φ a (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => ∑ a ∈ s, Φ a f) = ∑ a ∈ s, testAt N n g y (Φ a) := by
  unfold testAt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun a ha => slk_G_int hg n y (hc a ha)

private theorem slk_tA_mono (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (h0 : ∀ f, 0 ≤ Φ f) (h : ∀ f, Φ f ≤ Ψ f)
    (hc : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  unfold testAt
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (slk_G_bound hg n y x).1 (h0 _)) (slk_G_int hg n y hc)
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (h _) (slk_G_bound hg n y x).1)

/-- Tests of a functional with values in `[-B, B]` on the sphere data lie in
`[-‖g‖_∞ |box| B, ‖g‖_∞ |box| B]`. -/
private theorem slk_tA_abs (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {B : ℝ}
    (hB : ∀ x, |Φ (sphereTest N (2 ^ n) x)| ≤ B) :
    |testAt N n g y Φ| ≤ C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by
  unfold testAt
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x in torusBox N, |gKer N n g y x * Φ (sphereTest N (2 ^ n) x)|
      ≤ ∫ x in torusBox N, C₀ / L ^ 2 * B := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
          (integrableOn_const (slk_box_fin N).ne) (ae_of_all _ fun x => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (slk_G_bound hg n y x).1]
        exact mul_le_mul (slk_G_bound hg n y x).2 (hB x) (abs_nonneg _)
          ((slk_G_bound hg n y x).1.trans (slk_G_bound hg n y x).2)
    _ = C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by rw [setIntegral_const, smul_eq_mul]; ring

end Tests

/-! ### The variation `𝒵` of (44.7) [eq:FS6] at a centre -/

section Variation

open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem slk_wH_bd (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ wH (scatW S) i k ∧ wH (scatW S) i k ≤ 1 := by
  have hq : 0 ≤ wQ (scatW S) i k := by
    unfold wQ wAlpha
    exact div_nonneg (slk_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
      slk_W_nonneg S i l) (Finset.sum_nonneg fun l _ => slk_W_nonneg S k l))
  unfold wH
  exact ⟨div_nonneg hq (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

private theorem slk_P_le_one (S : Matrix ι ι ℂ) (i k : ι) : scatP S i k ≤ 1 := by
  unfold scatP
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun l _ => slk_W_nonneg S i l)
    (Finset.mem_univ k)) (slk_alpha_nonneg S i)

private theorem slk_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ (Fintype.card ι : ℝ) * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => slk_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The part of `𝒵` charged to the centre `j`: `Σ_i h_{ij} |Y'_{ij}|² + Σ_{i,k} α_j h_{ij} h_{jk}
|Y'_{ik}|²`, the second and third terms of (44.7) [eq:FS6] at `j`. -/
def spatialLinks_zV (S : Matrix ι ι ℂ) (f : ι → F) (j : ι) : ℝ :=
  (∑ i, wH (scatW S) i j * vecYsq S f i j) +
    ∑ i, ∑ k, scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k * vecYsq S f i k

private theorem slk_zV_nonneg (S : Matrix ι ι ℂ) (f : ι → F) (j : ι) :
    0 ≤ spatialLinks_zV S f j := by
  unfold spatialLinks_zV
  refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (slk_wH_bd S i j).1
    (slk_vecYsq_nonneg S f i j)) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (slk_alpha_nonneg S j) (slk_wH_bd S i j).1)
    (slk_wH_bd S j k).1) (slk_vecYsq_nonneg S f i k)

/-- `Σ_j χ_j 𝒵_j ≤ 𝒵` for tags `0 ≤ χ ≤ 1`. -/
private theorem slk_zV_le (S : Matrix ι ι ℂ) (f : ι → F) {χ : ι → ℝ}
    (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) :
    ∑ j, χ j * spatialLinks_zV S f j ≤ fsVar S χ (vecYsq S f) := by
  have hY := slk_vecYsq_nonneg S f
  have h1 : 0 ≤ ∑ i, χ i * vecYsq S f i i / scatAlpha S i := Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (hχ i).1 (hY i i)) (slk_alpha_nonneg S i)
  have h2 : ∑ j, χ j * ∑ i, wH (scatW S) i j * vecYsq S f i j ≤
      ∑ i, ∑ j, max (χ i) (χ j) * wH (scatW S) i j * vecYsq S f i j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := mul_nonneg (slk_wH_bd S i j).1 (hY i j)
    calc χ j * (wH (scatW S) i j * vecYsq S f i j)
        ≤ max (χ i) (χ j) * (wH (scatW S) i j * vecYsq S f i j) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) this
      _ = _ := by ring
  have h3 : ∑ j, χ j * ∑ i, ∑ k, scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
      vecYsq S f i k = ∑ i, ∑ j, ∑ k, χ j * scatAlpha S j * wH (scatW S) i j *
        wH (scatW S) j k * vecYsq S f i k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  unfold spatialLinks_zV fsVar
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

/-- `𝒵 ≤ B` for unitary `S`, tags in `[0, 1]` and data of norm at most `c`. -/
private theorem slk_fsVar_bd {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {f : ι → F} {c : ℝ}
    (hf : ∀ l, ‖f l‖ ≤ c) {χ : ι → ℝ} (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) :
    0 ≤ fsVar S χ (vecYsq S f) ∧ fsVar S χ (vecYsq S f) ≤
      (1 + (Fintype.card ι : ℝ) ^ 2 + 4 * (Fintype.card ι : ℝ) ^ 4) *
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (4 * (2 * c) ^ 2))) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hY := slk_vecYsq_nonneg S f
  obtain ⟨hrow, hZ0, -, -⟩ := variations_le hS f
  have hd : ∀ i, rowEn (scatW S) f i ≤ n * (4 * (2 * c) ^ 2) := fun i => by
    have := slk_sum_bd (Finset.univ : Finset ι) (f := fun k => scatW S i k * ‖f i - f k‖ ^ 2)
      (M := 4 * (2 * c) ^ 2) (by positivity) fun k _ => slk_mul_bd ⟨slk_W_nonneg S i k,
        slk_W_le hS i k⟩ ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hf i, hf k])) 2⟩
    exact this.2
  set B0 := n * (n * (4 * (2 * c) ^ 2)) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  have hsd : ∑ i, rowEn (scatW S) f i ≤ B0 := by
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hd i
    rw [nsmul_eq_mul, Finset.card_univ] at this
    exact this
  have hYle : ∀ i k, vecYsq S f i k ≤ B0 := fun i k => by
    calc vecYsq S f i k ≤ ∑ k', vecYsq S f i k' :=
          Finset.single_le_sum (fun k' _ => hY i k') (Finset.mem_univ k)
      _ = rowEn (scatW S) f i := (hrow i).symm
      _ ≤ ∑ i', rowEn (scatW S) f i' := Finset.single_le_sum (f := fun i' => rowEn (scatW S) f i')
          (fun i' _ => Finset.sum_nonneg fun k _ => mul_nonneg (slk_W_nonneg S i' k)
            (sq_nonneg _)) (Finset.mem_univ i)
      _ ≤ B0 := hsd
  have hdiag : ∀ i, vecYsq S f i i = ‖vecD S f i‖ ^ 2 := fun i => by
    have h2 : (vecY S f i i).2 = 0 := Finset.sum_eq_zero fun l _ => by
      rw [Complex.mul_conj, Complex.ofReal_im, zero_smul]
    unfold vecYsq vecD
    rw [h2, norm_zero]
    ring
  have t1 : 0 ≤ ∑ i, χ i * vecYsq S f i i / scatAlpha S i ∧
      ∑ i, χ i * vecYsq S f i i / scatAlpha S i ≤ B0 := by
    refine ⟨Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hχ i).1 (hY i i))
      (slk_alpha_nonneg S i), le_trans ?_ (hZ0.trans hsd)⟩
    unfold varZ0
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hdiag]
    exact div_le_div_of_nonneg_right (by nlinarith [hχ i, hY i i]) (slk_alpha_nonneg S i)
  have t2 := slk_sum_bd (Finset.univ : Finset ι) (by positivity) fun i _ =>
    slk_sum_bd (Finset.univ : Finset ι) (M := B0) hB00 fun j _ =>
      (show 0 ≤ max (χ i) (χ j) * wH (scatW S) i j * vecYsq S f i j ∧
        max (χ i) (χ j) * wH (scatW S) i j * vecYsq S f i j ≤ B0 from by
      have := slk_mul_bd (slk_mul_bd ⟨le_max_of_le_left (hχ i).1, max_le (hχ i).2 (hχ j).2⟩
        (slk_wH_bd S i j)) ⟨hY i j, hYle i j⟩
      simpa using this)
  have t3 := slk_sum_bd (Finset.univ : Finset ι) (by positivity) fun i _ =>
    slk_sum_bd (Finset.univ : Finset ι) (by positivity) fun j _ =>
      slk_sum_bd (Finset.univ : Finset ι) (by positivity) fun k _ =>
        slk_mul_bd (slk_mul_bd (slk_mul_bd (slk_mul_bd (hχ j)
          ⟨slk_alpha_nonneg S j, slk_alpha_le hS j⟩) (slk_wH_bd S i j)) (slk_wH_bd S j k))
          ⟨hY i k, hYle i k⟩
  rw [← hn] at t2 t3
  unfold fsVar
  refine ⟨by linarith [t1.1, t2.1, t3.1], ?_⟩
  have e : (1 + n ^ 2 + 4 * n ^ 4) * B0 =
      B0 + n * (n * B0) + n * (n * (n * (1 * (n * 4) * 1 * 1 * B0))) := by ring
  rw [e]
  linarith [t1.2, t2.2, t3.2]

/-- `|Y'_{ik}|² ≤ |Λ| 4 (2c)²` for unitary `S` and data of norm at most `c`. -/
private theorem slk_vecYsq_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {f : ι → F} {c : ℝ}
    (hf : ∀ l, ‖f l‖ ≤ c) (i k : ι) :
    vecYsq S f i k ≤ (Fintype.card ι : ℝ) * (4 * (2 * c) ^ 2) := by
  obtain ⟨hrow, -, -, -⟩ := variations_le hS f
  have hd := slk_sum_bd (Finset.univ : Finset ι) (f := fun k => scatW S i k * ‖f i - f k‖ ^ 2)
    (M := 4 * (2 * c) ^ 2) (by positivity) fun k _ => slk_mul_bd ⟨slk_W_nonneg S i k,
      slk_W_le hS i k⟩ ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [hf i, hf k])) 2⟩
  calc vecYsq S f i k ≤ ∑ k', vecYsq S f i k' :=
        Finset.single_le_sum (fun k' _ => slk_vecYsq_nonneg S f i k') (Finset.mem_univ k)
    _ = rowEn (scatW S) f i := (hrow i).symm
    _ ≤ _ := hd.2

end Variation

section Charge

open scoped Classical

/-- `λ_R(w − i) ≤ (1 + r_{ik}/R)⁴ λ_R(w − k)` (§44.1.2 [step:FS2]). -/
private theorem slk_lam_harnack (N : ℕ) {R : ℝ} (hR : 0 < R) (w : ℝ × ℝ) (i k : Site N) :
    sphereLam N R w (siteEmb i) ≤
      (1 + ‖siteVec N i - siteVec N k‖ / R) ^ 4 * sphereLam N R w (siteEmb k) := by
  unfold sphereLam lamRaw
  have hab : ‖chordVec N w - siteVec N k‖ ≤
      ‖chordVec N w - siteVec N i‖ + ‖siteVec N i - siteVec N k‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  set a := ‖chordVec N w - siteVec N i‖
  set b := ‖chordVec N w - siteVec N k‖
  set D := ‖siteVec N i - siteVec N k‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hD : 0 ≤ D := norm_nonneg _
  have key : 4 / (R ^ 2 * (1 + a ^ 2 / R ^ 2) ^ 2) ≤
      (1 + D / R) ^ 4 * (4 / (R ^ 2 * (1 + b ^ 2 / R ^ 2) ^ 2)) := by
    have hs : a ^ 2 / R ^ 2 = (a / R) ^ 2 := by rw [div_pow]
    have ht : b ^ 2 / R ^ 2 = (b / R) ^ 2 := by rw [div_pow]
    rw [hs, ht]
    have hs0 : 0 ≤ a / R := div_nonneg ha hR.le
    have ht0 : 0 ≤ b / R := div_nonneg hb hR.le
    have hδ : 0 ≤ D / R := div_nonneg hD hR.le
    have hts : b / R ≤ a / R + D / R := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hab hR.le
    generalize a / R = s at hs0 hts
    generalize b / R = t at ht0 hts
    generalize D / R = δ at hδ hts
    have ht2 : t ^ 2 ≤ (s + δ) ^ 2 := pow_le_pow_left₀ ht0 hts 2
    have k1 : 1 + t ^ 2 ≤ (1 + δ) ^ 2 * (1 + s ^ 2) := by
      nlinarith [mul_nonneg hδ (sq_nonneg (s - 1)), mul_nonneg hδ (sq_nonneg s),
        mul_nonneg (sq_nonneg s) (sq_nonneg δ)]
    have k2 : (1 + t ^ 2) ^ 2 ≤ (1 + δ) ^ 4 * (1 + s ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) k1 2
      calc (1 + t ^ 2) ^ 2 ≤ ((1 + δ) ^ 2 * (1 + s ^ 2)) ^ 2 := this
        _ = (1 + δ) ^ 4 * (1 + s ^ 2) ^ 2 := by ring
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hR2 : 0 ≤ 4 * R ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left k2 hR2]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left key (sq_nonneg _)

variable {Y : FSData}

private theorem slk_chi_bd (p : Y.Ω × ℝ) (i : Site Y.N) : 0 ≤ Y.chi p i ∧ Y.chi p i ≤ 1 := by
  unfold FSData.chi
  split_ifs <;> norm_num

private theorem slk_chi_meas (hA : Y.Admissible) (i : Site Y.N) :
    Measurable fun p : Y.Ω × ℝ => Y.chi p i := by
  unfold FSData.chi
  have hd : Measurable fun p => rowEn (scatW (Y.S p)) (siteVec Y.N) i := by
    unfold rowEn
    exact Finset.measurable_sum _ fun k _ => (slk_W_meas hA.meas i k).mul_const _
  refine Measurable.ite (measurableSet_le ?_ (hd.div (slk_alpha_meas hA.meas i)))
    measurable_const measurable_const
  have hb := hA.b₀_meas
  fun_prop

/-- The integrand of `⟨𝒵⟩` is integrable and nonnegative. -/
private theorem slk_Zint (hA : Y.Admissible) :
    Integrable (fun q : (Y.Ω × ℝ) × (ℝ × ℝ) => testAt Y.N Y.m Y.g q.2
      (fun f => fsVar (Y.S q.1) (Y.chi q.1) (vecYsq (Y.S q.1) f)))
      (Y.κ.prod (volume.restrict (torusBox Y.N))) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox Y.N)) :=
    isFiniteMeasure_restrict.2 (slk_box_fin _).ne
  set c := |sphereC Y.N (2 ^ Y.m)|
  have hX : ∀ x l, ‖sphereTest Y.N (2 ^ Y.m) x l‖ ≤ c := fun x l => (sphere_norm_stereo _ _ _ _).le
  have hm : Measurable fun q : (Y.Ω × ℝ) × (ℝ × ℝ) => testAt Y.N Y.m Y.g q.2
      (fun f => fsVar (Y.S q.1) (Y.chi q.1) (vecYsq (Y.S q.1) f)) := by
    refine slk_tA_meas hg Y.m measurable_snd (F := fun q x =>
      fsVar (Y.S q.1) (Y.chi q.1) (vecYsq (Y.S q.1) (sphereTest Y.N (2 ^ Y.m) x))) ?_
    have hY : ∀ i k, Measurable fun v : ((Y.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        vecYsq (Y.S v.1.1) (sphereTest Y.N (2 ^ Y.m) v.2) i k := fun i k =>
      slk_vecYsq_meas (fun a b => (hA.meas a b).comp measurable_fst) _ i k
    have hχ : ∀ i, Measurable fun v : ((Y.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => Y.chi v.1.1 i :=
      fun i => (slk_chi_meas hA i).comp measurable_fst.fst
    have hα : ∀ i, Measurable fun v : ((Y.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        scatAlpha (Y.S v.1.1) i := fun i => (slk_alpha_meas hA.meas i).comp measurable_fst.fst
    have hw : ∀ i k, Measurable fun v : ((Y.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        wH (scatW (Y.S v.1.1)) i k := fun i k =>
      (slk_wH_meas' hA.meas i k).comp measurable_fst.fst
    unfold fsVar
    fun_prop
  set n : ℝ := (Fintype.card (Site Y.N) : ℝ)
  refine Integrable.of_bound hm.aestronglyMeasurable (C₀ / L₀ ^ 2 * (volume.real (torusBox Y.N) *
    ((1 + n ^ 2 + 4 * n ^ 4) * (n * (n * (4 * (2 * c) ^ 2)))))) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  exact slk_tA_abs hg _ _ fun x => by
    have h := slk_fsVar_bd (hA.unitary q.1) (hX x) (slk_chi_bd q.1)
    rw [abs_of_nonneg h.1]
    exact h.2

/-- The charge of the strong-link terms to the tagged centres, the integrand of (44.8)
[eq:FS7]: `Σ_j χ_j X'(𝒵_j) Σ_k P_{jk} ψ_z(r_{jk})`, with tags `χ`. -/
def spatialLinks_charge (Y : FSData) (χ : Y.Ω × ℝ → Site Y.N → ℝ)
    (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) : ℝ :=
  ∑ j, χ q.1 j * testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV (Y.S q.1) f j) *
    ∑ k, scatP (Y.S q.1) j k * fsPsi Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N j - siteVec Y.N k‖

private theorem slk_psi_cont (β c r : ℝ) : Continuous fun z => fsPsi β (c + z) r := by
  unfold fsPsi
  split_ifs
  · fun_prop
  · exact continuous_const

/-- The charge integrand is good, for measurable tags in `[0, 1]`. -/
private theorem slk_charge_good (hA : Y.Admissible) (hβ : 0 < Y.beta)
    {χ : Y.Ω × ℝ → Site Y.N → ℝ} (hχm : ∀ j, Measurable fun p => χ p j)
    (hχ : ∀ p j, 0 ≤ χ p j ∧ χ p j ≤ 1) :
    spatialProduct_good Y (spatialLinks_charge Y χ) ∧ ∀ q z, 0 ≤ spatialLinks_charge Y χ q z := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  set c := |sphereC Y.N (2 ^ Y.m)|
  have hX : ∀ x l, ‖sphereTest Y.N (2 ^ Y.m) x l‖ ≤ c := fun x l => (sphere_norm_stereo _ _ _ _).le
  set n : ℝ := (Fintype.card (Site Y.N) : ℝ)
  set BV := (1 + n ^ 2 + 4 * n ^ 4) * (n * (n * (4 * (2 * c) ^ 2)))
  set KT := C₀ / L₀ ^ 2 * (volume.real (torusBox Y.N) * BV)
  have hT : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) j, 0 ≤ testAt Y.N Y.m Y.g q.2
      (fun f => spatialLinks_zV (Y.S q.1) f j) ∧ testAt Y.N Y.m Y.g q.2
      (fun f => spatialLinks_zV (Y.S q.1) f j) ≤ KT := fun q j => by
    have h0 := slk_tA_nonneg hg Y.m q.2 fun f => slk_zV_nonneg (Y.S q.1) f j
    refine ⟨h0, le_trans (le_abs_self _) (slk_tA_abs hg _ _ fun x => ?_)⟩
    rw [abs_of_nonneg (slk_zV_nonneg _ _ _)]
    have h1 := slk_zV_le (Y.S q.1) (sphereTest Y.N (2 ^ Y.m) x) (χ := fun _ => 1)
      fun _ => ⟨zero_le_one, le_rfl⟩
    have h2 := slk_fsVar_bd (hA.unitary q.1) (hX x) (χ := fun _ => 1)
      fun _ => ⟨zero_le_one, le_rfl⟩
    have h3 : spatialLinks_zV (Y.S q.1) (sphereTest Y.N (2 ^ Y.m) x) j ≤
        ∑ j', 1 * spatialLinks_zV (Y.S q.1) (sphereTest Y.N (2 ^ Y.m) x) j' := by
      simp only [one_mul]
      exact Finset.single_le_sum (fun j' _ => slk_zV_nonneg _ _ j') (Finset.mem_univ j)
    linarith [h2.2]
  have hβ2 := slk_psi_le hβ.le
  have hpt : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ), 0 ≤ spatialLinks_charge Y χ q z ∧
      spatialLinks_charge Y χ q z ≤ (Fintype.card (Site Y.N) : ℝ) * (1 * KT *
        ((Fintype.card (Site Y.N) : ℝ) * (1 * (Y.beta / 2)))) := fun q z =>
    slk_sum_bd _ (by have := (hT q 0).1.trans (hT q 0).2; positivity) fun j _ =>
      slk_mul_bd (slk_mul_bd (hχ q.1 j) (hT q j)) (slk_sum_bd _ (by positivity) fun k _ =>
        slk_mul_bd ⟨slk_P_nonneg _ j k, slk_P_le_one _ j k⟩ ⟨slk_psi_nonneg hβ.le _ _, hβ2 _ _⟩)
  refine ⟨slk_good_of ?_ fun q z _ => hpt q z, fun q z => (hpt q z).1⟩
  have hTm : ∀ j, Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => testAt Y.N Y.m Y.g w.1.2
      (fun f => spatialLinks_zV (Y.S w.1.1) f j) := fun j => by
    refine slk_tA_meas hg Y.m measurable_fst.snd (F := fun w x =>
      spatialLinks_zV (Y.S w.1.1) (sphereTest Y.N (2 ^ Y.m) x) j) ?_
    have hY : ∀ i k, Measurable fun v : (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
        vecYsq (Y.S v.1.1.1) (sphereTest Y.N (2 ^ Y.m) v.2) i k := fun i k =>
      slk_vecYsq_meas (fun a b => (hA.meas a b).comp measurable_fst.fst) _ i k
    have hα : ∀ i, Measurable fun v : (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
        scatAlpha (Y.S v.1.1.1) i := fun i =>
      (slk_alpha_meas hA.meas i).comp measurable_fst.fst.fst
    have hw : ∀ i k, Measurable fun v : (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
        wH (scatW (Y.S v.1.1.1)) i k := fun i k =>
      (slk_wH_meas' hA.meas i k).comp measurable_fst.fst.fst
    unfold spatialLinks_zV
    fun_prop
  unfold spatialLinks_charge
  exact Finset.measurable_sum _ fun j _ => (((hχm j).comp measurable_fst.fst).mul (hTm j)).mul
    (Finset.measurable_sum _ fun k _ => ((slk_P_meas hA.meas j k).comp measurable_fst.fst).mul
      ((slk_psi_meas Y.beta).comp ((slk_b_meas hA).prodMk measurable_const)))

/-- (44.8) [eq:FS7] integrated: the bracket of the charge with the tags `χ` of §44.1.1 is at
most `⟨𝒵⟩`. -/
private theorem slk_charge_le (hA : Y.Admissible) (hZ : 0 ≤ Y.Z) (hβ : 0 < Y.beta) :
    Y.brk (spatialLinks_charge Y Y.chi) ≤ Y.Zavg := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have h0 := (slk_charge_good hA hβ (slk_chi_meas hA) slk_chi_bd).2
  unfold FSData.brk FSData.Zavg FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun q => intervalIntegral.integral_nonneg hZ
    fun z _ => h0 q z) (slk_Zint hA).integrableOn (ae_of_all _ fun q => ?_)
  dsimp only
  set T : Site Y.N → ℝ := fun j => Y.chi q.1 j * testAt Y.N Y.m Y.g q.2
    (fun f => spatialLinks_zV (Y.S q.1) f j) with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => mul_nonneg (slk_chi_bd q.1 j).1
    (slk_tA_nonneg hg _ _ fun f => slk_zV_nonneg _ f j)
  have hc1 : ∀ j k, Continuous fun z => scatP (Y.S q.1) j k *
      fsPsi Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N j - siteVec Y.N k‖ := fun j k =>
    continuous_const.mul (slk_psi_cont _ _ _)
  have hc2 : ∀ j, Continuous fun z => T j * ∑ k, scatP (Y.S q.1) j k *
      fsPsi Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N j - siteVec Y.N k‖ :=
    fun j => continuous_const.mul (continuous_finsetSum _ fun k _ => hc1 j k)
  have hcv : ∀ j, Continuous fun x => spatialLinks_zV (Y.S q.1) (sphereTest Y.N (2 ^ Y.m) x) j :=
    fun j => by
      have := fun i k => slk_vecYsq_cont (Y.S q.1) (fun l => slk_test_cont (N := Y.N) (2 ^ Y.m) l)
        i k
      unfold spatialLinks_zV
      fun_prop
  calc ∫ z in (0 : ℝ)..Y.Z, spatialLinks_charge Y Y.chi q z
      = ∑ j, T j * ∑ k, ∫ z in (0 : ℝ)..Y.Z, scatP (Y.S q.1) j k *
          fsPsi Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N j - siteVec Y.N k‖ := by
        unfold spatialLinks_charge
        rw [intervalIntegral.integral_finsetSum fun j _ => (hc2 j).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun k _ => (hc1 j k).intervalIntegrable _ _]
    _ ≤ ∑ j, T j * 1 := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hT0 j)
        calc ∑ k, ∫ z in (0 : ℝ)..Y.Z, scatP (Y.S q.1) j k *
              fsPsi Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N j - siteVec Y.N k‖
            ≤ ∑ k, scatP (Y.S q.1) j k * 1 := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [intervalIntegral.integral_const_mul]
              refine mul_le_mul_of_nonneg_left ?_ (slk_P_nonneg _ j k)
              rcases (norm_nonneg (siteVec Y.N j - siteVec Y.N k)).eq_or_lt with h0 | h0
              · rw [← h0]
                simp [fsPsi]
              · exact offset_integral hβ h0 hZ
          _ ≤ 1 := by simp only [mul_one]; exact slk_sumP_le _ j
    _ = testAt Y.N Y.m Y.g q.2 (fun f => ∑ j, Y.chi q.1 j * spatialLinks_zV (Y.S q.1) f j) := by
        rw [slk_tA_sum hg _ _ _ _ fun j _ => continuous_const.mul (hcv j)]
        exact Finset.sum_congr rfl fun j _ => by rw [slk_tA_const_mul, mul_one]
    _ ≤ _ := by
        refine slk_tA_mono hg _ _ (fun f => Finset.sum_nonneg fun j _ =>
          mul_nonneg (slk_chi_bd q.1 j).1 (slk_zV_nonneg _ f j))
          (fun f => slk_zV_le _ f (slk_chi_bd q.1)) ?_
        have := fun i k => slk_vecYsq_cont (Y.S q.1) (fun l => slk_test_cont (N := Y.N) (2 ^ Y.m) l)
          i k
        unfold fsVar
        fun_prop

end Charge

/-! ### The test of §44.1.4 [step:FS4] on real sphere data -/

section RealForm

open scoped Classical

variable {N : ℕ} [NeZero N]

private theorem slk_cplx_sub (f : Site N → EuclideanSpace ℝ (Fin 5)) (a b : Site N) :
    ‖fsCplx f a - fsCplx f b‖ ^ 2 = ‖f a - f b‖ ^ 2 := by
  simp only [fsCplx, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `W_{kj} W_{ij}/α_j = α_j P_{jk} P_{ji}` for symmetric `S`. -/
private theorem slk_WW {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) (i j k : Site N) :
    scatW S k j * (scatW S i j / scatAlpha S j) = scatAlpha S j * scatP S j k * scatP S j i := by
  rw [slk_W_symm hT k j, slk_W_symm hT i j, slk_W_eq S j k]
  unfold scatP
  ring

/-- The far functional of (44.13) [eq:FS12] for the links `used` of a group. -/
def spatialLinks_far (S : Matrix (Site N) (Site N) ℂ) (used : Site N → Site N → Prop)
    (I J K : Finset (Site N)) (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, (inner ℂ (if used i j then S i j • (fsCplx f j - fsCplx f i) else 0)
    (∑ k ∈ K, (S - 1) k j • testVar S (fsCplx f) i k)).re

/-- The pointwise test of §44.1.4 [step:FS4] with `U = C'` on the links `used`, in terms of
the real sphere data `f`: near rows by `ρ`, weak links by the coefficients `α_j P_{jk} P_{ji}`,
strong links by `𝒵_j`, and the far pairing. -/
private theorem slk_real {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hT : Sᵀ = S) (f : Site N → EuclideanSpace ℝ (Fin 5)) (used : Site N → Site N → Prop)
    (I J : Finset (Site N)) (near : Site N → Prop) {η η' τ₁ τ₂ : ℝ} (hη : 0 < η)
    (hη' : 0 < η') (hτ₁ : 0 < τ₁) (hτ₁' : τ₁ * (1 + 1 / η') ≤ η) (hτ₂ : 0 < τ₂)
    (hused : ∀ i j, used i j → i ∈ I ∧ j ∈ J ∧ i ≠ j ∧ η ≤ wH (scatW S) i j)
    (hρ : ∀ i ∈ I, 0 < ∑ j ∈ J, if used i j then scatP S i j else 0) :
    ∑ i ∈ I, ∑ j ∈ J, (if used i j then scatW S i j else 0) * ‖f j - f i‖ ^ 2 ≤
      1 / τ₁ * (∑ j ∈ J, spatialLinks_zV S f j) +
      τ₂ * (∑ i ∈ I, (∑ j ∈ J, if used i j then scatP S i j else 0) *
        ∑ k ∈ Finset.univ.filter near, vecYsq S f i k) +
      1 / τ₂ * (1 / η * ∑ j ∈ J, ∑ i, (∑ k, if used i j ∧ wH (scatW S) j k < η' then
        scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2) +
      2 * spatialLinks_far S used I J (Finset.univ.filter fun k => ¬ near k) f := by
  have hp := slk_point hS hT (fsCplx f) used I J near hη hη' hτ₁ hτ₁' hτ₂ hused hρ
  have hW0 := slk_W_nonneg S
  have hY := slk_vecYsq_nonneg S f
  have hwH := slk_wH_bd S
  have hYn : ∀ i k, ‖testVar S (fsCplx f) i k‖ ^ 2 = vecYsq S f i k := testVar_norm_sq S f
  -- the left side
  have hL : ∑ i ∈ I, ∑ j ∈ J, ‖if used i j then S i j • (fsCplx f j - fsCplx f i) else 0‖ ^ 2 =
      ∑ i ∈ I, ∑ j ∈ J, (if used i j then scatW S i j else 0) * ‖f j - f i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases hu : used i j
      · simp only [hu, ite_true]
        rw [norm_smul, mul_pow, slk_cplx_sub, slk_W_eq_sq S (hused i j hu).2.2.1]
      · simp [hu]
  -- the strong links
  have hZ : ∑ i ∈ I, ∑ j ∈ J, (if used i j then wH (scatW S) i j * ‖testVar S (fsCplx f) i j‖ ^ 2 +
      ∑ k, (if η' ≤ wH (scatW S) j k then scatAlpha S j * wH (scatW S) i j *
        wH (scatW S) j k * ‖testVar S (fsCplx f) i k‖ ^ 2 else 0) else 0) ≤
      ∑ j ∈ J, spatialLinks_zV S f j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hv : ∀ i, (if used i j then wH (scatW S) i j * ‖testVar S (fsCplx f) i j‖ ^ 2 +
        ∑ k, (if η' ≤ wH (scatW S) j k then scatAlpha S j * wH (scatW S) i j *
          wH (scatW S) j k * ‖testVar S (fsCplx f) i k‖ ^ 2 else 0) else 0) ≤
        wH (scatW S) i j * vecYsq S f i j + ∑ k, scatAlpha S j * wH (scatW S) i j *
          wH (scatW S) j k * vecYsq S f i k := fun i => by
      have hk : ∀ k, 0 ≤ scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k * vecYsq S f i k :=
        fun k => mul_nonneg (mul_nonneg (mul_nonneg (slk_alpha_nonneg S j) (hwH i j).1)
          (hwH j k).1) (hY i k)
      split_ifs
      · rw [hYn]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        split_ifs
        · rw [hYn]
        · exact hk k
      · exact add_nonneg (mul_nonneg (hwH i j).1 (hY i j)) (Finset.sum_nonneg fun k _ => hk k)
    calc _ ≤ ∑ i ∈ I, (wH (scatW S) i j * vecYsq S f i j + ∑ k, scatAlpha S j * wH (scatW S) i j *
          wH (scatW S) j k * vecYsq S f i k) := Finset.sum_le_sum fun i _ => hv i
      _ ≤ ∑ i, (wH (scatW S) i j * vecYsq S f i j + ∑ k, scatAlpha S j * wH (scatW S) i j *
          wH (scatW S) j k * vecYsq S f i k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            add_nonneg (mul_nonneg (hwH i j).1 (hY i j)) (Finset.sum_nonneg fun k _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (slk_alpha_nonneg S j) (hwH i j).1)
                (hwH j k).1) (hY i k))
      _ = spatialLinks_zV S f j := by rw [Finset.sum_add_distrib]; rfl
  -- the near rows
  have hN : ∑ i ∈ I, (∑ j ∈ J, if used i j then scatP S i j else 0) *
      (∑ k ∈ Finset.univ.filter near, ‖testVar S (fsCplx f) i k‖ ^ 2) =
      ∑ i ∈ I, (∑ j ∈ J, if used i j then scatP S i j else 0) *
        ∑ k ∈ Finset.univ.filter near, vecYsq S f i k := by simp only [hYn]
  -- the weak links
  have hV : ∑ k ∈ Finset.univ.filter near, ∑ j ∈ J,
      (if wH (scatW S) j k < η' then scatW S k j else 0) *
        ∑ i ∈ I, (if used i j then scatW S i j / scatAlpha S j * ‖fsCplx f j - fsCplx f i‖ ^ 2
          else 0) ≤
      ∑ j ∈ J, ∑ i, (∑ k, if used i j ∧ wH (scatW S) j k < η' then
        scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2 := by
    have hc : ∀ k j i, (if wH (scatW S) j k < η' then scatW S k j else 0) *
        (if used i j then scatW S i j / scatAlpha S j * ‖fsCplx f j - fsCplx f i‖ ^ 2 else 0) =
        (if used i j ∧ wH (scatW S) j k < η' then
          scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2 := fun k j i => by
      rw [slk_cplx_sub]
      by_cases h1 : used i j <;> by_cases h2 : wH (scatW S) j k < η' <;>
        simp only [h1, h2, and_self, and_true, and_false, true_and, false_and, ite_true,
          ite_false, zero_mul, mul_zero]
      rw [← slk_WW hT i j k]
      ring
    have hc0 : ∀ k j i, 0 ≤ (if used i j ∧ wH (scatW S) j k < η' then
        scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2 := fun k j i =>
      mul_nonneg (by split_ifs
                     · exact mul_nonneg (mul_nonneg (slk_alpha_nonneg S j) (slk_P_nonneg S j k))
                         (slk_P_nonneg S j i)
                     · exact le_rfl) (sq_nonneg _)
    calc _ = ∑ j ∈ J, ∑ k ∈ Finset.univ.filter near, ∑ i ∈ I,
          (if used i j ∧ wH (scatW S) j k < η' then
            scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => hc k j i
      _ ≤ ∑ j ∈ J, ∑ k, ∑ i, (if used i j ∧ wH (scatW S) j k < η' then
            scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ I) fun i _ _ => hc0 k j i).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            Finset.sum_nonneg fun i _ => hc0 k j i
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have hF : (∑ i ∈ I, ∑ j ∈ J, inner ℂ (if used i j then S i j • (fsCplx f j - fsCplx f i) else 0)
      (∑ k ∈ Finset.univ.filter (fun k => ¬ near k), (S - 1) k j • testVar S (fsCplx f) i k)).re =
      spatialLinks_far S used I J (Finset.univ.filter fun k => ¬ near k) f := by
    unfold spatialLinks_far
    simp only [Complex.re_sum]
  rw [hL, hN, hF] at hp
  have h1 : 0 ≤ 1 / τ₁ := by positivity
  have h2 : 0 ≤ 1 / τ₂ * (1 / η) := by positivity
  have e : 1 / τ₂ * (1 / η * ∑ j ∈ J, ∑ i, (∑ k, if used i j ∧ wH (scatW S) j k < η' then
      scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2) =
      1 / τ₂ * (1 / η) * ∑ j ∈ J, ∑ i, (∑ k, if used i j ∧ wH (scatW S) j k < η' then
      scatAlpha S j * scatP S j k * scatP S j i else 0) * ‖f j - f i‖ ^ 2 := by ring
  rw [e]
  have e2 : 1 / τ₂ * (1 / η * ∑ k ∈ Finset.univ.filter near, ∑ j ∈ J,
      (if wH (scatW S) j k < η' then scatW S k j else 0) *
        ∑ i ∈ I, (if used i j then scatW S i j / scatAlpha S j * ‖fsCplx f j - fsCplx f i‖ ^ 2
          else 0)) = 1 / τ₂ * (1 / η) * ∑ k ∈ Finset.univ.filter near, ∑ j ∈ J,
      (if wH (scatW S) j k < η' then scatW S k j else 0) *
        ∑ i ∈ I, (if used i j then scatW S i j / scatAlpha S j * ‖fsCplx f j - fsCplx f i‖ ^ 2
          else 0) := by ring
  rw [e2] at hp
  have := mul_le_mul_of_nonneg_left hZ h1
  have := mul_le_mul_of_nonneg_left hV h2
  linarith

private theorem slk_far_cont (S : Matrix (Site N) (Site N) ℂ) (used : Site N → Site N → Prop)
    (I J K : Finset (Site N)) (R : ℝ) :
    Continuous fun x => spatialLinks_far S used I J K (sphereTest N R x) := by
  have hc : ∀ l, Continuous fun x => fsCplx (sphereTest N R x) l := fun l => slk_cplx_cont R l
  unfold spatialLinks_far testVar
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine Complex.continuous_re.comp (Continuous.inner ?_ ?_)
  · by_cases hu : used i j
    · simp only [hu, ite_true]
      fun_prop
    · simp only [hu, ite_false]
      exact continuous_const
  · refine continuous_finsetSum _ fun k _ => ?_
    by_cases hik : i = k
    · simp only [hik, ite_true]
      fun_prop
    · simp only [hik, ite_false]
      fun_prop

variable {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

/-- The test `X'_{n,y}` of `slk_real`. -/
private theorem slk_grp_test (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hT : Sᵀ = S) (used : Site N → Site N → Prop)
    (I J : Finset (Site N)) (near : Site N → Prop) {η η' τ₁ τ₂ : ℝ} (hη : 0 < η)
    (hη' : 0 < η') (hτ₁ : 0 < τ₁) (hτ₁' : τ₁ * (1 + 1 / η') ≤ η) (hτ₂ : 0 < τ₂)
    (hused : ∀ i j, used i j → i ∈ I ∧ j ∈ J ∧ i ≠ j ∧ η ≤ wH (scatW S) i j)
    (hρ : ∀ i ∈ I, 0 < ∑ j ∈ J, if used i j then scatP S i j else 0) :
    ∑ i ∈ I, ∑ j ∈ J, (if used i j then scatW S i j else 0) *
        testAt N n g y (fun f => ‖f j - f i‖ ^ 2) ≤
      1 / τ₁ * (∑ j ∈ J, testAt N n g y (fun f => spatialLinks_zV S f j)) +
      τ₂ * (∑ i ∈ I, (∑ j ∈ J, if used i j then scatP S i j else 0) *
        ∑ k ∈ Finset.univ.filter near, testAt N n g y (fun f => vecYsq S f i k)) +
      1 / τ₂ * (1 / η * ∑ j ∈ J, ∑ i, (∑ k, if used i j ∧ wH (scatW S) j k < η' then
        scatAlpha S j * scatP S j k * scatP S j i else 0) *
          testAt N n g y (fun f => ‖f j - f i‖ ^ 2)) +
      2 * testAt N n g y (spatialLinks_far S used I J (Finset.univ.filter fun k => ¬ near k)) := by
  have hts : ∀ l, Continuous fun x => sphereTest N (2 ^ n) x l := fun l => slk_test_cont _ l
  have hD : ∀ a b, Continuous fun x => ‖sphereTest N (2 ^ n) x b - sphereTest N (2 ^ n) x a‖ ^ 2 :=
    fun a b => by fun_prop
  have hY2 : ∀ i k, Continuous fun x => vecYsq S (sphereTest N (2 ^ n) x) i k := fun i k =>
    slk_vecYsq_cont S hts i k
  have hzV : ∀ j, Continuous fun x => spatialLinks_zV S (sphereTest N (2 ^ n) x) j := fun j => by
    unfold spatialLinks_zV
    fun_prop
  have hFar := slk_far_cont S used I J (Finset.univ.filter fun k => ¬ near k) (N := N) (2 ^ n)
  have h0 : ∀ f : Site N → EuclideanSpace ℝ (Fin 5), 0 ≤ ∑ i ∈ I, ∑ j ∈ J,
      (if used i j then scatW S i j else 0) * ‖f j - f i‖ ^ 2 := fun f =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg
      (by split_ifs; exacts [slk_W_nonneg S i j, le_rfl]) (sq_nonneg _)
  have hm := slk_tA_mono hg n y h0 (fun f => slk_real hS hT f used I J near hη hη' hτ₁ hτ₁' hτ₂
    hused hρ) (by fun_prop)
  have e1 : ∀ (s : Finset (Site N)) (t : Site N → Finset (Site N)) (c : Site N → Site N → ℝ)
      (Φ : Site N → Site N → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ),
      (∀ a b, Continuous fun x => Φ a b (sphereTest N (2 ^ n) x)) →
      testAt N n g y (fun f => ∑ a ∈ s, ∑ b ∈ t a, c a b * Φ a b f) =
        ∑ a ∈ s, ∑ b ∈ t a, c a b * testAt N n g y (Φ a b) := fun s t c Φ hΦ => by
    rw [slk_tA_sum hg n y s _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (hΦ a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [slk_tA_sum hg n y _ _ fun b _ => continuous_const.mul (hΦ a b)]
    exact Finset.sum_congr rfl fun b _ => slk_tA_const_mul n y _ _
  rw [e1 I (fun _ => J) _ (fun i j f => ‖f j - f i‖ ^ 2) fun a b => hD a b] at hm
  refine hm.trans (le_of_eq ?_)
  have eN : testAt N n g y (fun f => ∑ i ∈ I, (∑ j ∈ J, if used i j then scatP S i j else 0) *
      ∑ k ∈ Finset.univ.filter near, vecYsq S f i k) =
      ∑ i ∈ I, (∑ j ∈ J, if used i j then scatP S i j else 0) *
        ∑ k ∈ Finset.univ.filter near, testAt N n g y (fun f => vecYsq S f i k) := by
    rw [slk_tA_sum hg n y _ _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun k _ =>
      hY2 i k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slk_tA_const_mul, slk_tA_sum hg n y _ _ fun k _ => hY2 i k]
  rw [slk_tA_add hg n y (by fun_prop) (by fun_prop), slk_tA_add hg n y (by fun_prop) (by fun_prop),
    slk_tA_add hg n y (by fun_prop) (by fun_prop), slk_tA_const_mul, slk_tA_const_mul,
    slk_tA_const_mul, slk_tA_const_mul, slk_tA_const_mul, eN,
    slk_tA_sum hg n y _ _ fun j _ => hzV j,
    e1 J (fun _ => Finset.univ) _ (fun j i f => ‖f j - f i‖ ^ 2) fun a b => hD b a]

end RealForm

/-! ### The groups at one point -/

section PerPoint

open scoped Classical

variable (Y : FSData) {v : ℝ} (a σ₀ A η C pr δ K : ℝ)

/-- A kept centre at `(p, z)` lies in a group: its row radius `2^k` has `k ∈ ℕ` in the range
of the slab. -/
private theorem slk_g_exists (hv : ∀ s, v ≤ Y.b₀ s ∧ Y.b₀ s ≤ v + 1) (hZ : Y.Z ≤ 1)
    (hh : 12 ≤ Y.h) (hwin : ∀ s z, 0 ≤ z → z ≤ Y.Z → Y.h ^ 3 ≤ Y.b₀ s + z)
    {p : Y.Ω × ℝ} {z : ℝ} (hz : z ∈ Set.Icc 0 Y.Z) {j : Site Y.N}
    (hj : spatialLinks_ret (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h σ₀ A η C pr δ K Y.D j) :
    ∃ t, j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J := by
  set b := Y.b₀ p.2 + z with hb
  set Kz : ℤ := sSup {k : ℤ | fsQ Y.beta b ((2 : ℝ) ^ k) ≤ fsE (Y.S p) Y.beta b j} with hKz
  have hR : rowRadius (Y.S p) Y.beta b j = (2 : ℝ) ^ Kz := rfl
  have hlog : Real.logb 2 (rowRadius (Y.S p) Y.beta b j) = Kz := by
    rw [hR, ← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num)]
  have hw := hj.2.1
  rw [hlog, abs_le] at hw
  have hb3 : Y.h ^ 3 ≤ b := hwin p.2 z hz.1 hz.2
  have hbv := hv p.2
  have hh2 : 2 ≤ 4 * Y.h ^ 2 := by nlinarith
  have hh3 : 12 * Y.h ^ 2 ≤ Y.h ^ 3 := by nlinarith
  have hK0 : 0 ≤ Kz := by
    have : (0 : ℝ) ≤ Kz := by linarith
    exact_mod_cast this
  set n := Kz.toNat with hn
  have hnK : ((n : ℤ) : ℝ) = (Kz : ℝ) := by rw [hn, Int.toNat_of_nonneg hK0]
  have hnK' : (n : ℝ) = (Kz : ℝ) := by rw [← hnK]; rfl
  have hk0 : spatialLinks_k0 v Y.h ≤ n := Nat.ceil_le.2 (by rw [hnK']; linarith [hz.1, hz.2])
  have hk1 : n ≤ ⌊v + 16 * Y.h ^ 2⌋₊ := Nat.le_floor (by rw [hnK']; linarith [hz.1, hz.2])
  have hlt : n - spatialLinks_k0 v Y.h < spatialLinks_nk v Y.h := by unfold spatialLinks_nk; omega
  have hadd : spatialLinks_k0 v Y.h + (n - spatialLinks_k0 v Y.h) = n := by omega
  have hcor : 2 ^ (spatialLinks_k0 v Y.h + (n - spatialLinks_k0 v Y.h)) ∣
      (spatialLinks_cc n j).1.val ∧ 2 ^ (spatialLinks_k0 v Y.h + (n - spatialLinks_k0 v Y.h)) ∣
      (spatialLinks_cc n j).2.val := by
    rw [hadd]; exact slk_cc_corner n j
  set u : spatialLinks_Idx Y.N v Y.h :=
    ⟨(⟨n - spatialLinks_k0 v Y.h, hlt⟩, spatialLinks_cc n j), hcor⟩ with hu
  refine ⟨Fintype.equivFin _ u, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  simp only [Equiv.symm_apply_apply, hu]
  refine ⟨hj, ?_, by rw [hadd]⟩
  rw [hadd, hR, ← zpow_natCast]
  congr 1
  exact (Int.toNat_of_nonneg hK0).symm

/-- `Σ_j 1_{ret} g_j ≤ Σ_t Σ_{j ∈ J_t} g_j` for `g ≥ 0`. -/
private theorem slk_g_cover (hv : ∀ s, v ≤ Y.b₀ s ∧ Y.b₀ s ≤ v + 1) (hZ : Y.Z ≤ 1)
    (hh : 12 ≤ Y.h) (hwin : ∀ s z, 0 ≤ z → z ≤ Y.Z → Y.h ^ 3 ≤ Y.b₀ s + z)
    {p : Y.Ω × ℝ} {z : ℝ} (hz : z ∈ Set.Icc 0 Y.Z) (gf : Site Y.N → ℝ) (hg : ∀ j, 0 ≤ gf j) :
    ∑ j, (if spatialLinks_ret (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h σ₀ A η C pr δ K Y.D j then
      gf j else 0) ≤ ∑ t, ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J, gf j := by
  calc _ ≤ ∑ j, ∑ t, if j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J then gf j else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hj
        · obtain ⟨t, ht⟩ := slk_g_exists Y a σ₀ A η C pr δ K hv hZ hh hwin hz hj
          refine le_trans (le_of_eq (if_pos ht).symm) (Finset.single_le_sum (f := fun t =>
            if j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J then gf j else 0)
            (fun t _ => ?_) (Finset.mem_univ t))
          split_ifs; exacts [hg j, le_rfl]
        · exact Finset.sum_nonneg fun t _ => by split_ifs; exacts [hg j, le_rfl]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The kept links `(j, i)` of the group `t`, with `j` a column. -/
def spatialLinks_used (t : Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h))) (p : Y.Ω × ℝ)
    (z : ℝ) (i j : Site Y.N) : Prop :=
  spatialLinks_col Y a σ₀ A η C pr δ K
    (spatialLinks_k0 v Y.h + ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.1.val)
    ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.2 p z j ∧
    spatialLinks_rem (Y.S p) Y.beta (Y.b₀ p.2 + z) σ₀ A η C j i

/-- The integrand of `ν` on the kept links (offset `b`). -/
def spatialLinks_mainI (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (b : ℝ) : ℝ :=
  ∑ j, ∑ i, if 0 < fsE (Y.S q.1) Y.beta b j ∧
      (spatialLinks_ret (Y.S q.1) Y.beta b a Y.h σ₀ A η C pr δ K Y.D j ∧
        spatialLinks_rem (Y.S q.1) Y.beta b σ₀ A η C j i) then
    Y.G q.2 j * fsQ Y.beta b (rowRadius (Y.S q.1) Y.beta b j) * scatW (Y.S q.1) j i else 0

/-- The near integrand of (44.13) [eq:FS12] for a family of groups. -/
def spatialLinks_nearI {n : ℕ} (Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N)
    (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) : ℝ :=
  ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R * ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i *
      ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖ ≤
        Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R),
        testAt Y.N Y.m Y.g q.2 (fun f => vecYsq (Y.S q.1) f i k)

/-- The test of §44.1.4 [step:FS4] on one group, with the left side bounded below by the
`ν`-integrand of its columns. -/
private theorem slk_qz_t (hA : Y.Admissible) (hm : (2 : ℝ) ^ Y.m ≤ Y.N) (hσ : 0 < σ₀)
    (hη : 0 < η) {η' τ₁ τ₂ : ℝ} (hη' : 0 < η') (hτ₁ : 0 < τ₁) (hτ₁' : τ₁ * (1 + 1 / η') ≤ η)
    (hτ₂ : 0 < τ₂) (hβ : 0 < Y.beta) (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ)
    (t : Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h)))
    (hRm : ∀ j, spatialLinks_ret (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h σ₀ A η C pr δ K Y.D j →
      A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ 2 ^ Y.m) :
    σ₀ ^ 2 / 4 * ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).J, ∑ i,
        (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧
          (spatialLinks_ret (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) a Y.h σ₀ A η C pr δ K Y.D j ∧
            spatialLinks_rem (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) σ₀ A η C j i) then
          Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z)
            (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) * scatW (Y.S q.1) j i else 0) ≤
      1 / τ₁ * (∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).J,
        fsPsi Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV (Y.S q.1) f j)) +
      τ₂ * (fsPsi Y.beta (Y.b₀ q.1.2 + z) (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R *
        ∑ i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).I,
          (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).ρ i *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec Y.N k -
            siteVec Y.N (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).o‖ ≤
              Y.Bp ^ (20 : ℝ) * (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R),
            testAt Y.N Y.m Y.g q.2 (fun f => vecYsq (Y.S q.1) f i k)) +
      1 / τ₂ * (1 / η * ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).J,
        fsPsi Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
          ∑ i, (∑ k, if spatialLinks_rem (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) σ₀ A η C j i ∧
            wH (scatW (Y.S q.1)) j k < η' then
              scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j k * scatP (Y.S q.1) j i else 0) *
            testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2)) +
      2 * (fsPsi Y.beta (Y.b₀ q.1.2 + z) (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R *
        |testAt Y.N Y.m Y.g q.2 (spatialLinks_far (Y.S q.1)
          (spatialLinks_used Y a σ₀ A η C pr δ K t q.1 z)
          (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).I
          (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).J
          (Finset.univ.filter fun k => Y.Bp ^ (20 : ℝ) *
            (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).R <
              ‖siteVec Y.N k -
                siteVec Y.N (spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z).o‖))|) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  set Γ := spatialLinks_Γ Y v a σ₀ A η C pr δ K t q.1 z with hΓ
  set S := Y.S q.1 with hSdef
  set b := Y.b₀ q.1.2 + z with hb
  set used := spatialLinks_used Y a σ₀ A η C pr δ K t q.1 z with hused_def
  set near : Site Y.N → Prop := fun k => ‖siteVec Y.N k - siteVec Y.N Γ.o‖ ≤
    Y.Bp ^ (20 : ℝ) * Γ.R with hnear
  set ψt := fsPsi Y.beta b Γ.R with hψt
  have hψ0 : 0 ≤ ψt := slk_psi_nonneg hβ.le _ _
  have hS := hA.unitary q.1
  have hT := hA.symm q.1
  have hW0 := slk_W_nonneg S
  have hJ : ∀ j ∈ Γ.J, spatialLinks_col Y a σ₀ A η C pr δ K
      (spatialLinks_k0 v Y.h + ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.1.val)
      ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.2 q.1 z j :=
    fun j hj => (Finset.mem_filter.1 hj).2
  have hRJ : ∀ j ∈ Γ.J, rowRadius S Y.beta b j = Γ.R := fun j hj => (hJ j hj).2.1
  have huse : ∀ j ∈ Γ.J, ∀ i, used i j ↔ spatialLinks_rem S Y.beta b σ₀ A η C j i :=
    fun j hj i => ⟨fun h => h.2, fun h => ⟨hJ j hj, h⟩⟩
  have hused : ∀ i j, used i j → i ∈ Γ.I ∧ j ∈ Γ.J ∧ i ≠ j ∧ η ≤ wH (scatW S) i j :=
    fun i j hu => slk_g_used Y a σ₀ A η C pr δ K hA.symm hσ hη t q.1 z i j hu
  have hρe : ∀ i, Γ.ρ i = ∑ j ∈ Γ.J, if used i j then scatP S i j else 0 := fun i => by
    rw [hΓ, slk_g_rho Y a σ₀ A η C pr δ K t q.1 z i]
    exact Finset.sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl
  have hρ : ∀ i ∈ Γ.I, 0 < ∑ j ∈ Γ.J, if used i j then scatP S i j else 0 := fun i hi => by
    have h1 : 0 < Γ.ρ i := (Finset.mem_filter.1 hi).2
    rwa [hρe i] at h1
  have H := slk_grp_test hg Y.m q.2 hS hT used Γ.I Γ.J near hη hη' hτ₁ hτ₁' hτ₂ hused hρ
  -- the left side
  have hL : σ₀ ^ 2 / 4 * ∑ j ∈ Γ.J, ∑ i,
      (if 0 < fsE S Y.beta b j ∧ (spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K Y.D j ∧
        spatialLinks_rem S Y.beta b σ₀ A η C j i) then
        Y.G q.2 j * fsQ Y.beta b (rowRadius S Y.beta b j) * scatW S j i else 0) ≤
      ψt * ∑ i ∈ Γ.I, ∑ j ∈ Γ.J, (if used i j then scatW S i j else 0) *
        testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) := by
    rw [Finset.sum_comm (s := Γ.I), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ i, σ₀ ^ 2 / 4 * (if 0 < fsE S Y.beta b j ∧
          (spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K Y.D j ∧
            spatialLinks_rem S Y.beta b σ₀ A η C j i) then
          Y.G q.2 j * fsQ Y.beta b (rowRadius S Y.beta b j) * scatW S j i else 0)
        = ∑ i ∈ Γ.I, σ₀ ^ 2 / 4 * (if 0 < fsE S Y.beta b j ∧
          (spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K Y.D j ∧
            spatialLinks_rem S Y.beta b σ₀ A η C j i) then
          Y.G q.2 j * fsQ Y.beta b (rowRadius S Y.beta b j) * scatW S j i else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          rw [if_neg, mul_zero]
          rintro ⟨-, -, hr⟩
          exact hi (hused i j ((huse j hj i).2 hr)).1
      _ ≤ ∑ i ∈ Γ.I, ψt * ((if used i j then scatW S i j else 0) *
          testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hc : 0 < fsE S Y.beta b j ∧
              (spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K Y.D j ∧
                spatialLinks_rem S Y.beta b σ₀ A η C j i)
          · obtain ⟨hE, hret, hr⟩ := hc
            rw [if_pos ⟨hE, hret, hr⟩, if_pos ((huse j hj i).2 hr)]
            have hR := hRJ j hj
            have hRp : 0 < Γ.R := pow_pos two_pos _
            obtain ⟨hd1, hd2, -, -⟩ := hr
            have hRm' := hRm j hret
            rw [hR] at hd1 hd2 hRm'
            have hG : 0 ≤ Y.G q.2 j := (slk_G_bound hg (Y.m + 1) q.2 (siteEmb j)).1
            have hc1 : ‖siteVec Y.N i - siteVec Y.N j‖ ^ 2 * Y.G q.2 j ≤
                (1 + ‖siteVec Y.N i - siteVec Y.N j‖ / 2 ^ Y.m) ^ 2 *
                  testAt Y.N Y.m Y.g q.2 (fun f => ‖f i - f j‖ ^ 2) :=
              (testAt_chord hg hm q.2 i j).1
            have hTe : testAt Y.N Y.m Y.g q.2 (fun f => ‖f i - f j‖ ^ 2) =
                testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) := by
              congr 1; funext f; rw [norm_sub_rev]
            rw [hTe, norm_sub_rev (siteVec Y.N i)] at hc1
            have h2m : (0 : ℝ) < 2 ^ Y.m := by positivity
            have hT0 : 0 ≤ testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) :=
              slk_tA_nonneg hg _ _ fun f => sq_nonneg _
            have hDm : ‖siteVec Y.N j - siteVec Y.N i‖ / 2 ^ Y.m ≤ 1 :=
              (div_le_one h2m).2 (hd2.trans hRm')
            have hD0 : 0 ≤ ‖siteVec Y.N j - siteVec Y.N i‖ / 2 ^ Y.m := by positivity
            have h4 : (1 + ‖siteVec Y.N j - siteVec Y.N i‖ / 2 ^ Y.m) ^ 2 ≤ 4 := by nlinarith
            have h4' := hc1.trans (mul_le_mul_of_nonneg_right h4 hT0)
            have hsq : (σ₀ * Γ.R) ^ 2 ≤ ‖siteVec Y.N j - siteVec Y.N i‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hd1 2
            have h5 : σ₀ ^ 2 / 4 * (Y.G q.2 j * Γ.R ^ 2) ≤
                testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) := by
              nlinarith [mul_le_mul_of_nonneg_right hsq hG]
            rw [show fsQ Y.beta b (rowRadius S Y.beta b j) = Γ.R ^ 2 * ψt by rw [hR]; rfl,
              slk_W_symm hT j i]
            calc σ₀ ^ 2 / 4 * (Y.G q.2 j * (Γ.R ^ 2 * ψt) * scatW S i j) =
                  ψt * scatW S i j * (σ₀ ^ 2 / 4 * (Y.G q.2 j * Γ.R ^ 2)) := by ring
              _ ≤ ψt * scatW S i j * testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left h5 (mul_nonneg hψ0 (hW0 i j))
              _ = _ := by ring
          · rw [if_neg hc, mul_zero]
            exact mul_nonneg hψ0 (mul_nonneg (by split_ifs; exacts [hW0 i j, le_rfl])
              (slk_tA_nonneg hg _ _ fun f => sq_nonneg _))
  have hψJ : ∀ j ∈ Γ.J, fsPsi Y.beta b (rowRadius S Y.beta b j) = ψt := fun j hj => by rw [hRJ j hj]
  have e1 : ψt * (1 / τ₁ * ∑ j ∈ Γ.J, testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j)) =
      1 / τ₁ * ∑ j ∈ Γ.J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
        testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) := by
    have hs : ∑ j ∈ Γ.J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
        testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) =
        ψt * ∑ j ∈ Γ.J, testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hψJ j hj]
    rw [hs]
    ring
  have e3 : ψt * (1 / τ₂ * (1 / η * ∑ j ∈ Γ.J, ∑ i, (∑ k, if used i j ∧
      wH (scatW S) j k < η' then scatAlpha S j * scatP S j k * scatP S j i else 0) *
        testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2))) =
      1 / τ₂ * (1 / η * ∑ j ∈ Γ.J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
        ∑ i, (∑ k, if spatialLinks_rem S Y.beta b σ₀ A η C j i ∧
          wH (scatW S) j k < η' then scatAlpha S j * scatP S j k * scatP S j i else 0) *
            testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2)) := by
    have hs : ∑ j ∈ Γ.J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
        ∑ i, (∑ k, if spatialLinks_rem S Y.beta b σ₀ A η C j i ∧
          wH (scatW S) j k < η' then scatAlpha S j * scatP S j k * scatP S j i else 0) *
            testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) =
        ψt * ∑ j ∈ Γ.J, ∑ i, (∑ k, if used i j ∧
          wH (scatW S) j k < η' then scatAlpha S j * scatP S j k * scatP S j i else 0) *
            testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hψJ j hj]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [huse j hj i]
    rw [hs]
    ring
  have hfar : ψt * (2 * testAt Y.N Y.m Y.g q.2 (spatialLinks_far S used Γ.I Γ.J
      (Finset.univ.filter fun k => ¬ near k))) ≤
      2 * (ψt * |testAt Y.N Y.m Y.g q.2 (spatialLinks_far S used Γ.I Γ.J
        (Finset.univ.filter fun k => ¬ near k))|) := by
    have := mul_le_mul_of_nonneg_left (le_abs_self (testAt Y.N Y.m Y.g q.2
      (spatialLinks_far S used Γ.I Γ.J (Finset.univ.filter fun k => ¬ near k)))) hψ0
    linarith
  have hnf : (Finset.univ.filter fun k => ¬ near k) = Finset.univ.filter fun k =>
      Y.Bp ^ (20 : ℝ) * Γ.R < ‖siteVec Y.N k - siteVec Y.N Γ.o‖ :=
    Finset.filter_congr fun k _ => not_le
  rw [hnf] at hfar
  refine hL.trans ((mul_le_mul_of_nonneg_left H hψ0).trans ?_)
  rw [mul_add, mul_add, mul_add, e1, e3]
  have e2 : ψt * (τ₂ * ∑ i ∈ Γ.I, (∑ j ∈ Γ.J, if used i j then scatP S i j else 0) *
      ∑ k ∈ Finset.univ.filter near, testAt Y.N Y.m Y.g q.2 (fun f => vecYsq S f i k)) =
      τ₂ * (ψt * ∑ i ∈ Γ.I, Γ.ρ i * ∑ k ∈ Finset.univ.filter near,
        testAt Y.N Y.m Y.g q.2 (fun f => vecYsq S f i k)) := by
    have hs : ∑ i ∈ Γ.I, (∑ j ∈ Γ.J, if used i j then scatP S i j else 0) *
        ∑ k ∈ Finset.univ.filter near, testAt Y.N Y.m Y.g q.2 (fun f => vecYsq S f i k) =
        ∑ i ∈ Γ.I, Γ.ρ i * ∑ k ∈ Finset.univ.filter near,
          testAt Y.N Y.m Y.g q.2 (fun f => vecYsq S f i k) :=
      Finset.sum_congr rfl fun i _ => by rw [hρe i]
    rw [hs]
    ring
  rw [e2]
  refine add_le_add (add_le_add (add_le_add le_rfl le_rfl) le_rfl) ?_
  exact (le_of_eq (by rw [hnf])).trans hfar

/-- The fibre bound of `product_estimate` for `U = C'` on the kept links of a group, (44.12)
[eq:FS11] with the sphere identities and the Harnack bound for `λ`. -/
private theorem slk_qz_fibre (hA : Y.Admissible) (hm : (2 : ℝ) ^ Y.m ≤ Y.N) (hσ : 0 < σ₀)
    (hη : 0 < η) (hA1 : 1 ≤ A) {Cg : ℝ} (hCg1 : 1 ≤ Cg) (hCg : 625 * A ^ 2 / η ≤ Cg)
    (p : Y.Ω × ℝ) (z : ℝ) (t : Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h)))
    (hRm : ∀ j, spatialLinks_ret (Y.S p) Y.beta (Y.b₀ p.2 + z) a Y.h σ₀ A η C pr δ K Y.D j →
      A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ 2 ^ Y.m)
    (x : ℝ × ℝ) (c : Site Y.N → ℂ) :
    ∑ i ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).I,
      ((spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).ρ i)⁻¹ *
      ‖∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J, c j •
        (if spatialLinks_used Y a σ₀ A η C pr δ K t p z i j then
          Y.S p i j • (fsCplx (sphereTest Y.N (2 ^ Y.m) x) j -
            fsCplx (sphereTest Y.N (2 ^ Y.m) x) i) else 0)‖ ^ 2 ≤
    Cg ^ 2 * (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).R ^ 2 *
      sphereLam Y.N (2 ^ Y.m) x (siteEmb (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).o) *
      ∑ j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J, ‖c j‖ ^ 2 := by
  obtain ⟨Cs, -, hid⟩ := sphere_identities
  set Γ := spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z with hΓ
  set S := Y.S p with hSdef
  set b := Y.b₀ p.2 + z with hb
  set used := spatialLinks_used Y a σ₀ A η C pr δ K t p z with hused_def
  set f := sphereTest Y.N (2 ^ Y.m) x with hf
  set lo := sphereLam Y.N (2 ^ Y.m) x (siteEmb Γ.o) with hlo
  have hT := hA.symm p
  have hW0 := slk_W_nonneg S
  have h2m : (0 : ℝ) < 2 ^ Y.m := by positivity
  have h1m : (1 : ℝ) ≤ 2 ^ Y.m := one_le_pow₀ (by norm_num)
  have hRp : 0 < Γ.R := pow_pos two_pos _
  have hlam0 : ∀ w, 0 ≤ sphereLam Y.N (2 ^ Y.m) x w := fun w => by
    unfold sphereLam lamRaw; positivity
  have hJ : ∀ j ∈ Γ.J, spatialLinks_col Y a σ₀ A η C pr δ K
      (spatialLinks_k0 v Y.h + ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.1.val)
      ((Fintype.equivFin (spatialLinks_Idx Y.N v Y.h)).symm t).val.2 p z j :=
    fun j hj => (Finset.mem_filter.1 hj).2
  have hRJ : ∀ j ∈ Γ.J, rowRadius S Y.beta b j = Γ.R := fun j hj => (hJ j hj).2.1
  have hρe : ∀ i, Γ.ρ i = ∑ j ∈ Γ.J, if used i j then scatP S i j else 0 := fun i => by
    rw [hΓ, slk_g_rho Y a σ₀ A η C pr δ K t p z i]
    exact Finset.sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl
  have hused : ∀ i j, used i j → i ≠ j ∧ η ≤ wH (scatW S) i j := fun i j hu =>
    (slk_g_used Y a σ₀ A η C pr δ K hA.symm hσ hη t p z i j hu).2.2
  -- one link
  have hlink : ∀ i, ∀ j ∈ Γ.J, (if used i j then scatW S i j / scatAlpha S j *
      ‖fsCplx f j - fsCplx f i‖ ^ 2 else 0) ≤ scatP S j i * (A ^ 2 * Γ.R ^ 2 * (625 * lo)) :=
    fun i j hj => by
    have hM0 : 0 ≤ A ^ 2 * Γ.R ^ 2 * (625 * lo) := by have := hlam0 (siteEmb Γ.o); positivity
    split_ifs with hu
    · have hr := hu.2
      have hret := (hJ j hj).1
      have hRm' := hRm j hret
      rw [hRJ j hj] at hRm'
      have hd : ‖siteVec Y.N j - siteVec Y.N i‖ ≤ A * Γ.R := by
        have := hr.2.1; rwa [hRJ j hj] at this
      have hjo : ‖siteVec Y.N j - siteVec Y.N Γ.o‖ ≤ 3 * Γ.R :=
        slk_g_cols Y a σ₀ A η C pr δ K le_rfl t p z j hj
      have hio : ‖siteVec Y.N i - siteVec Y.N Γ.o‖ ≤ 4 * 2 ^ Y.m := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub (siteVec Y.N i) (siteVec Y.N j)
          (siteVec Y.N Γ.o)
        rw [norm_sub_rev (siteVec Y.N i) (siteVec Y.N j)] at h1
        linarith [mul_le_mul_of_nonneg_right hA1 hRp.le]
      have hjo' : ‖siteVec Y.N j - siteVec Y.N Γ.o‖ ≤ 4 * 2 ^ Y.m := by
        linarith [mul_le_mul_of_nonneg_right hA1 hRp.le]
      have hlk : ∀ k, ‖siteVec Y.N k - siteVec Y.N Γ.o‖ ≤ 4 * 2 ^ Y.m →
          sphereLam Y.N (2 ^ Y.m) x (siteEmb k) ≤ 625 * lo := fun k hk => by
        refine (slk_lam_harnack Y.N h2m x k Γ.o).trans ?_
        have h4 : ‖siteVec Y.N k - siteVec Y.N Γ.o‖ / 2 ^ Y.m ≤ 4 :=
          (div_le_iff₀ h2m).2 (by linarith)
        have h0 : 0 ≤ ‖siteVec Y.N k - siteVec Y.N Γ.o‖ / 2 ^ Y.m := by positivity
        have h5 : (1 + ‖siteVec Y.N k - siteVec Y.N Γ.o‖ / 2 ^ Y.m) ^ 4 ≤ 625 := by
          have := pow_le_pow_left₀ (by linarith) (by linarith : 1 +
            ‖siteVec Y.N k - siteVec Y.N Γ.o‖ / 2 ^ Y.m ≤ 5) 4
          norm_num at this; linarith
        exact mul_le_mul_of_nonneg_right h5 (hlam0 _)
      have hsq : Real.sqrt (sphereLam Y.N (2 ^ Y.m) x (siteEmb j) *
          sphereLam Y.N (2 ^ Y.m) x (siteEmb i)) ≤ 625 * lo := by
        have hl0 : 0 ≤ 625 * lo := by have := hlam0 (siteEmb Γ.o); positivity
        rw [Real.sqrt_le_left hl0]
        have := mul_le_mul (hlk j hjo') (hlk i hio) (hlam0 _) hl0
        nlinarith
      rw [slk_cplx_sub, hf, (hid Y.N (2 ^ Y.m) h1m hm x j i).1]
      have hP : scatW S i j / scatAlpha S j = scatP S j i := by rw [slk_W_symm hT i j]; rfl
      rw [hP]
      have hd2 : ‖siteVec Y.N j - siteVec Y.N i‖ ^ 2 ≤ A ^ 2 * Γ.R ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hd 2
        rw [mul_pow] at this; exact this
      refine mul_le_mul_of_nonneg_left ?_ (slk_P_nonneg S j i)
      exact mul_le_mul hd2 hsq (Real.sqrt_nonneg _) (by positivity)
    · exact mul_nonneg (slk_P_nonneg S j i) hM0
  -- the sum over the rows
  set M := A ^ 2 * Γ.R ^ 2 * (625 * lo) with hM
  have hM0 : 0 ≤ M := by have := hlam0 (siteEmb Γ.o); positivity
  calc ∑ i ∈ Γ.I, (Γ.ρ i)⁻¹ * ‖∑ j ∈ Γ.J, c j •
        (if used i j then S i j • (fsCplx f j - fsCplx f i) else 0)‖ ^ 2
      ≤ ∑ i ∈ Γ.I, 1 / η * ∑ j ∈ Γ.J, ‖c j‖ ^ 2 * (scatP S j i * M) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hρ : 0 < ∑ j ∈ Γ.J, if used i j then scatP S i j else 0 := by
          rw [← hρe i]; exact (Finset.mem_filter.1 hi).2
        rw [hρe i]
        refine (slk_fibre (fsCplx f) used Γ.J hη hused i hρ c).trans ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hlink i j hj) (sq_nonneg _)
    _ = 1 / η * M * ∑ j ∈ Γ.J, ‖c j‖ ^ 2 * ∑ i ∈ Γ.I, scatP S j i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1 / η * M * ∑ j ∈ Γ.J, ‖c j‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
        refine mul_le_of_le_one_right (sq_nonneg _) ?_
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          slk_P_nonneg S j i).trans (slk_sumP_le S j)
    _ ≤ Cg ^ 2 * Γ.R ^ 2 * lo * ∑ j ∈ Γ.J, ‖c j‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _)
        have hlo := hlam0 (siteEmb Γ.o)
        have hC2 : 625 * A ^ 2 / η ≤ Cg ^ 2 := hCg.trans (by nlinarith)
        have e : 1 / η * M = 625 * A ^ 2 / η * (Γ.R ^ 2 * lo) := by rw [hM]; ring
        rw [e, show Cg ^ 2 * Γ.R ^ 2 * lo = Cg ^ 2 * (Γ.R ^ 2 * lo) by ring]
        exact mul_le_mul_of_nonneg_right hC2 (by positivity)

end PerPoint

/-! ### Brackets of the integrands -/

section Goodness

open scoped Classical

variable {Y : FSData}

private theorem slk_good_add {Φ Ψ : (Y.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good Y Φ)
    (h2 : spatialProduct_good Y Ψ) : spatialProduct_good Y (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem slk_brk_add (hA : Y.Admissible) (hZ : 0 ≤ Y.Z)
    {Φ Ψ : (Y.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good Y Φ)
    (h2 : spatialProduct_good Y Ψ) : Y.brk (fun q z => Φ q z + Ψ q z) = Y.brk Φ + Y.brk Ψ := by
  obtain ⟨i1, I1⟩ := slk_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := slk_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  rw [← mul_add, ← integral_add I1.integrableOn I2.integrableOn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_add (i1 q) (i2 q))

/-- Monotonicity of the bracket from a pointwise bound on the event. -/
private theorem slk_brk_mono_ev (hA : Y.Admissible) (hZ : 0 ≤ Y.Z)
    {Φ Ψ : (Y.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good Y Ψ)
    (h : ∀ q ∈ Y.ev, ∀ z ∈ Set.Icc 0 Y.Z, 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : Y.brk Φ ≤ Y.brk Ψ := by
  obtain ⟨hii, hHi⟩ := slk_good_int hA hZ hΨ
  unfold FSData.brk FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg ((ae_restrict_iff' hA.ev_meas).2 (ae_of_all _ fun q hq => ?_))
    hHi.integrableOn ((ae_restrict_iff' hA.ev_meas).2 (ae_of_all _ fun q hq => ?_))
  · exact intervalIntegral.integral_nonneg hZ fun z hz => (h q hq z hz).1
  · dsimp only
    rw [intervalIntegral.integral_of_le hZ, intervalIntegral.integral_of_le hZ]
    exact integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz =>
      (h q hq z (Set.Ioc_subset_Icc_self hz)).1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hZ).1 (hii q))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz =>
        (h q hq z (Set.Ioc_subset_Icc_self hz)).2)

/-- `E_j ≤ N² β/2`. -/
private theorem slk_E_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    (hβ : 0 ≤ β) (b : ℝ) (j : Site N) : fsE S β b j ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsE
  calc ∑ k, scatP S j k * fsQ β b ‖siteVec N j - siteVec N k‖
      ≤ ∑ k, scatP S j k * ((N : ℝ) ^ 2 * (β / 2)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (slk_Q_le hβ b j k)
          (slk_P_nonneg S j k)
    _ ≤ 1 * ((N : ℝ) ^ 2 * (β / 2)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (slk_sumP_le S j) (by positivity)
    _ = _ := one_mul _

/-- The integrand of `ν(sel)` is good and nonnegative for a measurable selection. -/
private theorem slk_nu_good (hA : Y.Admissible) (hβ : 0 < Y.beta) (hβ8 : Y.beta ≤ Real.log 2 / 8)
    (sel : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Prop)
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
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hS := slk_S_meas hA
  have hb := slk_b_meas hA
  have hGb := slk_G_bound hg (Y.m + 1)
  have hM0 : 0 ≤ C₀ / L₀ ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) * 4 := by
    have := (hGb 0 0).1.trans (hGb 0 0).2; positivity
  have hterm : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j i : Site Y.N),
      0 ≤ (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) ∧
      (if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
      Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
        scatW (Y.S q.1) j i else 0) ≤ C₀ / L₀ ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) * 4 :=
    fun q z j i => by
    split_ifs with h
    · have hQ := (rowRadius_spec (Y.S q.1) hβ hβ8 h.1).2.1
      exact slk_mul_bd (slk_mul_bd (hGb _ _) ⟨slk_Q_nonneg hβ.le _ _,
        hQ.trans (slk_E_le _ hβ.le _ j)⟩) ⟨slk_W_nonneg _ j i, slk_W_le (hA.unitary q.1) j i⟩
    · exact ⟨le_rfl, hM0⟩
  refine ⟨slk_good_of (M := Fintype.card (Site Y.N) * (Fintype.card (Site Y.N) *
    (C₀ / L₀ ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2)) * 4))) ?_ fun q z _ => slk_sum_bd _
      (by positivity) fun j _ => slk_sum_bd _ hM0 fun i _ => hterm q z j i,
    fun q z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hterm q z j i).1⟩
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ((measurableSet_lt measurable_const
    (slk_E_meas hS hb Y.beta j)).inter (hs j i)) ?_ measurable_const
  exact (((slk_G_meas hg (Y.m + 1)).comp (measurable_fst.snd.prodMk measurable_const)).mul
    ((slk_Q_meas Y.beta).comp (hb.prodMk (slk_R_meas hS hb hβ hβ8 j)))).mul (slk_W_meas hS j i)

/-- The integrand of (44.5) is good. -/
private theorem slk_crowd_good (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (a A δ Ka : ℝ) :
    spatialProduct_good Y (fun q z => fsCrowd (Y.S q.1) (Y.G q.2) Y.beta (Y.b₀ q.1.2 + z) Y.h a A
      δ Ka Y.D) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hS := slk_S_meas hA
  have hb := slk_b_meas hA
  have hGb := slk_G_bound hg (Y.m + 1)
  set M := C₀ / L₀ ^ 2 * (Fintype.card (Site Y.N) * (4 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2))))
  have hM0 : 0 ≤ M := by have := (hGb 0 0).1.trans (hGb 0 0).2; positivity
  refine slk_good_of (M := Fintype.card (Site Y.N) * M) ?_ fun q z _ => slk_sum_bd _ hM0
    fun j _ => ?_
  · unfold fsCrowd
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ((slk_win_meas hS hb hβ hβ8 a Y.h
      j).inter (measurableSet_lt measurable_const (slk_ap_meas hS (slk_R_meas hS hb hβ hβ8 j)
        A δ j))) ?_ measurable_const
    exact (((slk_G_meas hg (Y.m + 1)).comp (measurable_fst.snd.prodMk measurable_const)).mul
      (slk_alpha_meas hS j)).mul (slk_E_meas hS hb Y.beta j)
  · split_ifs
    · rw [mul_assoc]
      exact slk_mul_bd (hGb _ _) (slk_aE_bd (hA.unitary q.1) hβ.le _ j)
    · exact ⟨le_rfl, hM0⟩

/-- The selections of a family of groups are measurable: a function of the data of the group
`t` that is measurable for a fixed cell point and fixed index sets is measurable. -/
private theorem slk_fam_meas {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N} (hG : Y.GroupHyp Cg Γ) (t : Fin n)
    (H : ℝ → (Site Y.N → ℝ) → Site Y.N → Finset (Site Y.N) → Finset (Site Y.N) →
      ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (hH : ∀ o I J, Measurable fun v : (ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      H v.1.1 v.1.2 o I J v.2) :
    Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      H (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).ρ (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I
        (Γ t w.1.1 w.2).J w := by
  have hπ : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => (w.1.1, w.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hRρ : Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      ((Γ t w.1.1 w.2).R, (Γ t w.1.1 w.2).ρ) :=
    ((hG.meas_R t).comp hπ).prodMk (measurable_pi_iff.2 fun i => (hG.meas_ρ t i).comp hπ)
  set e : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ → Site Y.N × Finset (Site Y.N) × Finset (Site Y.N) :=
    fun w => ((Γ t w.1.1 w.2).o, (Γ t w.1.1 w.2).I, (Γ t w.1.1 w.2).J) with he
  have hset : ∀ a, MeasurableSet {w | e w = a} := by
    intro a
    have h1 : {w | e w = a} = (fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => (w.1.1, w.2)) ⁻¹'
        ({v | (Γ t v.1 v.2).o = a.1} ∩ {v | (Γ t v.1 v.2).I = a.2.1} ∩
          {v | (Γ t v.1 v.2).J = a.2.2}) := by
      ext w
      simp only [he, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Prod.ext_iff]
      tauto
    rw [h1]
    exact hπ (((hG.meas_o t a.1).inter (hG.meas_sets t a.2.1).1).inter (hG.meas_sets t a.2.2).2.1)
  have heq : (fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      H (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).ρ (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I
        (Γ t w.1.1 w.2).J w) = fun w => ∑ a : Site Y.N × Finset (Site Y.N) × Finset (Site Y.N),
      Set.indicator {w | e w = a}
        (fun w => H (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).ρ a.1 a.2.1 a.2.2 w) w := by
    funext w
    rw [Finset.sum_eq_single (e w)]
    · simp [Set.indicator, he]
    · intro a _ ha
      exact Set.indicator_of_notMem (fun h => ha (Set.mem_ofPred_eq ▸ h).symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.measurable_sum _ fun a _ =>
    ((hH a.1 a.2.1 a.2.2).comp (hRρ.prodMk measurable_id)).indicator (hset a)

/-- The near integrand of (44.13) [eq:FS12] is good. -/
private theorem slk_near_good (hA : Y.Admissible) (hβ : 0 ≤ Y.beta) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N} (hG : Y.GroupHyp Cg Γ) :
    spatialProduct_good Y (spatialLinks_nearI Y Γ) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  set c := |sphereC Y.N (2 ^ Y.m)|
  have hX : ∀ x l, ‖sphereTest Y.N (2 ^ Y.m) x l‖ ≤ c := fun x l => (sphere_norm_stereo _ _ _ _).le
  set nS := (Fintype.card (Site Y.N) : ℝ)
  set BT := C₀ / L₀ ^ 2 * (volume.real (torusBox Y.N) * (nS * (4 * (2 * c) ^ 2)))
  have hT : ∀ (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (i k : Site Y.N),
      0 ≤ testAt Y.N Y.m Y.g q.2 (fun f => vecYsq (Y.S q.1) f i k) ∧
      testAt Y.N Y.m Y.g q.2 (fun f => vecYsq (Y.S q.1) f i k) ≤ BT := fun q i k =>
    ⟨slk_tA_nonneg hg _ _ fun f => slk_vecYsq_nonneg _ f i k, (le_abs_self _).trans
      (slk_tA_abs hg _ _ fun x => by
        rw [abs_of_nonneg (slk_vecYsq_nonneg _ _ i k)]
        exact slk_vecYsq_le (hA.unitary q.1) (hX x) i k)⟩
  have hC : 0 ≤ C₀ / L₀ ^ 2 := (slk_G_bound hg 0 0 0).1.trans (slk_G_bound hg 0 0 0).2
  have hBT : 0 ≤ BT := mul_nonneg hC (mul_nonneg measureReal_nonneg (by positivity))
  refine slk_good_of (M := (Fintype.card (Fin n) : ℝ) * (Y.beta / 2 * (nS * (1 * (nS * BT)))))
    ?_ fun q z hz => slk_sum_bd _ (by positivity) fun t _ => slk_mul_bd
      ⟨slk_psi_nonneg hβ _ _, slk_psi_le hβ _ _⟩ (slk_sum_bd _ (by positivity) fun i hi =>
        slk_mul_bd ⟨(hG.rows t q.1 z hz i hi).1.le, (hG.rows t q.1 z hz i hi).2.1⟩
          (slk_sum_bd _ hBT fun k _ => hT q i k))
  refine Finset.measurable_sum _ fun t _ => slk_fam_meas hG t
    (fun R ρ o I _ w => fsPsi Y.beta (Y.b₀ w.1.1.2 + w.2) R * ∑ i ∈ I, ρ i *
      ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec Y.N k - siteVec Y.N o‖ ≤
        Y.Bp ^ (20 : ℝ) * R), testAt Y.N Y.m Y.g w.1.2 (fun f => vecYsq (Y.S w.1.1) f i k))
    fun o I J => ?_
  have hb : Measurable fun v : (ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      Y.b₀ v.2.1.1.2 + v.2.2 := (slk_b_meas hA).comp measurable_snd
  have hS' : ∀ i k, Measurable fun v : (ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      Y.S v.2.1.1 i k := fun i k => (hA.meas i k).comp measurable_snd.fst.fst
  have htA : ∀ i k, Measurable fun v : (ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      testAt Y.N Y.m Y.g v.2.1.2 (fun f => vecYsq (Y.S v.2.1.1) f i k) := fun i k =>
    slk_tA_meas hg Y.m measurable_snd.fst.snd
      (F := fun v x => vecYsq (Y.S v.2.1.1) (sphereTest Y.N (2 ^ Y.m) x) i k)
      (slk_vecYsq_meas hS' _ i k)
  simp only [Finset.sum_filter]
  exact ((slk_psi_meas Y.beta).comp (hb.prodMk measurable_fst.fst)).mul
    (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst.snd).mul
      (Finset.measurable_sum _ fun k _ => Measurable.ite (measurableSet_le measurable_const
        (measurable_const.mul measurable_fst.fst)) (htA i k) measurable_const))

/-- `|Re⟨U, Y'B⟩| ≤ C` for unitary `S` and data of norm at most `c`. -/
private theorem slk_far_bd {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (used : Site N → Site N → Prop) (I J K : Finset (Site N))
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) :
    |spatialLinks_far S used I J K f| ≤ (Fintype.card (Site N) : ℝ) *
      ((Fintype.card (Site N) : ℝ) * ((4 * (2 * c) ^ 2 + (Fintype.card (Site N) : ℝ) *
        ((Fintype.card (Site N) : ℝ) * (4 * ((Fintype.card (Site N) : ℝ) *
          (4 * (2 * c) ^ 2))))) / 2)) := by
  set n := (Fintype.card (Site N) : ℝ) with hn
  set Bu := 4 * (2 * c) ^ 2
  set Bv := n * (n * (4 * (n * (4 * (2 * c) ^ 2))))
  have hBu : 0 ≤ Bu := by positivity
  have hBv : 0 ≤ Bv := by positivity
  have hterm : ∀ i j, |(inner ℂ (if used i j then S i j • (fsCplx f j - fsCplx f i) else 0)
      (∑ k ∈ K, (S - 1) k j • testVar S (fsCplx f) i k)).re| ≤ (Bu + Bv) / 2 := fun i j => by
    set u : EuclideanSpace ℂ (Fin 5) := if used i j then S i j • (fsCplx f j - fsCplx f i) else 0
    set v := ∑ k ∈ K, (S - 1) k j • testVar S (fsCplx f) i k
    have hu : ‖u‖ ^ 2 ≤ Bu := by
      simp only [u]
      split_ifs
      · by_cases hij : i = j
        · subst hij; simp [hBu]
        · rw [norm_smul, mul_pow, slk_W_eq_sq S hij, slk_cplx_sub]
          exact mul_le_mul (slk_W_le hS i j) (pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hf i, hf j])) 2) (sq_nonneg _) (by norm_num)
      · simp [hBu]
    have hv : ‖v‖ ^ 2 ≤ Bv := by
      have h1 : ‖v‖ ≤ ∑ k ∈ K, ‖(S - 1) k j‖ * ‖testVar S (fsCplx f) i k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_smul _ _).le)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans (sq_sum_le_card_mul_sum_sq.trans ?_)
      have hK : (K.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_univ K
      have hsum : ∑ k ∈ K, (‖(S - 1) k j‖ * ‖testVar S (fsCplx f) i k‖) ^ 2 ≤
          n * (4 * (n * (4 * (2 * c) ^ 2))) := by
        calc ∑ k ∈ K, (‖(S - 1) k j‖ * ‖testVar S (fsCplx f) i k‖) ^ 2
            ≤ ∑ k ∈ K, 4 * (n * (4 * (2 * c) ^ 2)) := Finset.sum_le_sum fun k _ => by
              rw [mul_pow, testVar_norm_sq]
              exact mul_le_mul (slk_W_le hS k j) (slk_vecYsq_le hS hf i k)
                (slk_vecYsq_nonneg _ _ _ _) (by norm_num)
          _ ≤ ∑ k : Site N, 4 * (n * (4 * (2 * c) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by
                positivity
          _ = n * (4 * (n * (4 * (2 * c) ^ 2))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul hK hsum (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
    have h3 : |(inner ℂ u v).re| ≤ ‖u‖ * ‖v‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm u v)
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  unfold spatialLinks_far
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ I, |∑ j ∈ J, (inner ℂ (if used i j then S i j • (fsCplx f j - fsCplx f i) else 0)
        (∑ k ∈ K, (S - 1) k j • testVar S (fsCplx f) i k)).re|
      ≤ ∑ i ∈ I, ∑ j ∈ J, |(inner ℂ (if used i j then S i j • (fsCplx f j - fsCplx f i) else 0)
        (∑ k ∈ K, (S - 1) k j • testVar S (fsCplx f) i k)).re| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := (slk_sum_bd I (by positivity) fun i _ => slk_sum_bd J (by positivity) fun j _ =>
        ⟨abs_nonneg _, hterm i j⟩).2

/-- The test field `U = C'` of §44.1.4 [step:FS4] on the kept annular links `(j, i)`. -/
def spatialLinks_U (Y : FSData) (σ₀ A η C : ℝ) (p : Y.Ω × ℝ) (z : ℝ)
    (f : Site Y.N → EuclideanSpace ℝ (Fin 5)) (i j : Site Y.N) : EuclideanSpace ℂ (Fin 5) :=
  if spatialLinks_rem (Y.S p) Y.beta (Y.b₀ p.2 + z) σ₀ A η C j i then
    Y.S p i j • (fsCplx f j - fsCplx f i) else 0

/-- The far integrand of (44.13) [eq:FS12] for `U = C'` is good. -/
private theorem slk_far_good (hA : Y.Admissible) (hβ : 0 < Y.beta)
    (hβ8 : Y.beta ≤ Real.log 2 / 8) (σ₀ A η C : ℝ) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N} (hG : Y.GroupHyp Cg Γ) :
    spatialProduct_good Y (fun q z => ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
      |testAt Y.N Y.m Y.g q.2 (fun f => ∑ i ∈ (Γ t q.1 z).I, ∑ j ∈ (Γ t q.1 z).J,
        (inner ℂ (spatialLinks_U Y σ₀ A η C q.1 z f i j)
          (∑ k ∈ Finset.univ.filter (fun k => Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R <
            ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖),
            (Y.S q.1 - 1) k j • testVar (Y.S q.1) (fsCplx f) i k)).re)|) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  set c := |sphereC Y.N (2 ^ Y.m)|
  have hX : ∀ x l, ‖sphereTest Y.N (2 ^ Y.m) x l‖ ≤ c := fun x l => (sphere_norm_stereo _ _ _ _).le
  set nS := (Fintype.card (Site Y.N) : ℝ)
  set BT := C₀ / L₀ ^ 2 * (volume.real (torusBox Y.N) * (nS * (nS * ((4 * (2 * c) ^ 2 +
    nS * (nS * (4 * (nS * (4 * (2 * c) ^ 2))))) / 2))))
  have hC : 0 ≤ C₀ / L₀ ^ 2 := (slk_G_bound hg 0 0 0).1.trans (slk_G_bound hg 0 0 0).2
  have hBT : 0 ≤ BT := mul_nonneg hC (mul_nonneg measureReal_nonneg (by positivity))
  refine slk_good_of (M := (Fintype.card (Fin n) : ℝ) * (Y.beta / 2 * BT)) ?_
    fun q z hz => slk_sum_bd _ (by positivity) fun t _ => slk_mul_bd
      ⟨slk_psi_nonneg hβ.le _ _, slk_psi_le hβ.le _ _⟩ ⟨abs_nonneg _, slk_tA_abs hg _ _ fun x =>
        slk_far_bd (hA.unitary q.1) (fun i j => spatialLinks_rem (Y.S q.1) Y.beta
          (Y.b₀ q.1.2 + z) σ₀ A η C j i) _ _ _ (hX x)⟩
  refine Finset.measurable_sum _ fun t _ => slk_fam_meas hG t
    (fun R _ o I J w => fsPsi Y.beta (Y.b₀ w.1.1.2 + w.2) R *
      |testAt Y.N Y.m Y.g w.1.2 (fun f => ∑ i ∈ I, ∑ j ∈ J,
        (inner ℂ (spatialLinks_U Y σ₀ A η C w.1.1 w.2 f i j)
          (∑ k ∈ Finset.univ.filter (fun k => Y.Bp ^ (20 : ℝ) * R <
            ‖siteVec Y.N k - siteVec Y.N o‖),
            (Y.S w.1.1 - 1) k j • testVar (Y.S w.1.1) (fsCplx f) i k)).re)|) fun o I J => ?_
  have hb : Measurable fun v : (ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      Y.b₀ v.2.1.1.2 + v.2.2 := (slk_b_meas hA).comp measurable_snd
  have hS' : ∀ i k, Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
      (ℝ × ℝ) => Y.S u.1.2.1.1 i k := fun i k => (hA.meas i k).comp measurable_fst.snd.fst.fst
  have hb' : Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
      (ℝ × ℝ) => Y.b₀ u.1.2.1.1.2 + u.1.2.2 := hb.comp measurable_fst
  have hc : ∀ l, Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
      (ℝ × ℝ) => fsCplx (sphereTest Y.N (2 ^ Y.m) u.2) l := fun l =>
    (slk_cplx_cont _ l).measurable.comp measurable_snd
  have hF : Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
      (ℝ × ℝ) => ∑ i ∈ I, ∑ j ∈ J,
        (inner ℂ (spatialLinks_U Y σ₀ A η C u.1.2.1.1 u.1.2.2 (sphereTest Y.N (2 ^ Y.m) u.2) i j)
          (∑ k ∈ Finset.univ.filter (fun k => Y.Bp ^ (20 : ℝ) * u.1.1.1 <
            ‖siteVec Y.N k - siteVec Y.N o‖), (Y.S u.1.2.1.1 - 1) k j •
              testVar (Y.S u.1.2.1.1) (fsCplx (sphereTest Y.N (2 ^ Y.m) u.2)) i k)).re := by
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have hU : Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
        (ℝ × ℝ) => spatialLinks_U Y σ₀ A η C u.1.2.1.1 u.1.2.2
          (sphereTest Y.N (2 ^ Y.m) u.2) i j := by
      unfold spatialLinks_U
      exact Measurable.ite (slk_rem_meas hS' hb' hβ hβ8 σ₀ A η C j i)
        ((hS' i j).smul ((hc j).sub (hc i))) measurable_const
    have hkj : ∀ k, Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
        (ℝ × ℝ) => (Y.S u.1.2.1.1 - 1) k j := fun k => by
      simp only [Matrix.sub_apply]
      exact (hS' k j).sub measurable_const
    have hY : ∀ k, Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
        (ℝ × ℝ) => testVar (Y.S u.1.2.1.1) (fsCplx (sphereTest Y.N (2 ^ Y.m) u.2)) i k :=
      fun k => by
      unfold testVar
      refine (Finset.measurable_sum _ fun l _ => ((hS' i l).mul
        (Complex.continuous_conj.measurable.comp (hS' k l))).smul (hc l)).sub ?_
      split_ifs
      · exact hc i
      · exact measurable_const
    have hV : Measurable fun u : ((ℝ × (Site Y.N → ℝ)) × (((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ)) ×
        (ℝ × ℝ) => ∑ k ∈ Finset.univ.filter (fun k => Y.Bp ^ (20 : ℝ) * u.1.1.1 <
          ‖siteVec Y.N k - siteVec Y.N o‖), (Y.S u.1.2.1.1 - 1) k j •
            testVar (Y.S u.1.2.1.1) (fsCplx (sphereTest Y.N (2 ^ Y.m) u.2)) i k := by
      simp only [Finset.sum_filter]
      exact Finset.measurable_sum _ fun k _ => Measurable.ite (measurableSet_lt
        (measurable_const.mul measurable_fst.fst.fst) measurable_const) ((hkj k).smul (hY k))
        measurable_const
    exact Complex.measurable_re.comp (continuous_inner.measurable.comp (hU.prodMk hV))
  exact ((slk_psi_meas Y.beta).comp (hb.prodMk measurable_fst.fst)).mul
    (continuous_abs.measurable.comp (slk_tA_meas hg Y.m measurable_snd.fst.snd hF))

private theorem slk_wt_eq (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (i k : Site Y.N) :
    Y.wt q z i k = Y.G q.2 i * fsQ Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N i - siteVec Y.N k‖ := by
  unfold FSData.wt oneWeight profU fsQ fsPsi FSData.psi
  split_ifs <;> simp

/-- The loss integrand of (44.3) is good and nonnegative. -/
private theorem slk_loss_good (hA : Y.Admissible) (hβ : 0 ≤ Y.beta) :
    spatialProduct_good Y (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z)) ∧
      ∀ q z, 0 ≤ lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have he := hA.εf_pos
  have hS := slk_S_meas hA
  have hb := slk_b_meas hA
  have hC : 0 ≤ C₀ / L₀ ^ 2 := (slk_G_bound hg 0 0 0).1.trans (slk_G_bound hg 0 0 0).2
  set Bw := C₀ / L₀ ^ 2 * ((Y.N : ℝ) ^ 2 * (Y.beta / 2))
  set BL := (1 + Y.εf) / Y.εf
  have hBw : 0 ≤ Bw := by positivity
  have hBL : 0 ≤ BL := by positivity
  have hw : ∀ q z i k, 0 ≤ Y.wt q z i k ∧ Y.wt q z i k ≤ Bw := fun q z i k => by
    rw [slk_wt_eq]
    exact slk_mul_bd (slk_G_bound hg _ _ _) ⟨slk_Q_nonneg hβ _ _, slk_Q_le hβ _ _ _⟩
  have hcl : ∀ (S : Matrix (Site Y.N) (Site Y.N) ℂ) i k, Y.εf ≤ clipAmax Y.εf⁻¹ S i k ∧
      clipAmax Y.εf⁻¹ S i k ≤ 1 + Y.εf := fun S i k => by
    unfold clipAmax
    rw [inv_inv]
    exact ⟨le_max_right _ _, max_le ((slk_wH_bd S i k).2.trans (by linarith)) (by linarith)⟩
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
    have hs := slk_mul_bd (hw q z i k) x1
    have ht := slk_mul_bd (hw q z i j) x2
    exact slk_mul_bd (slk_mul_bd (slk_mul_bd ⟨slk_alpha_nonneg S j, slk_alpha_le (hA.unitary q.1) j⟩
      ⟨slk_P_nonneg S j i, slk_P_le_one S j i⟩) ⟨slk_P_nonneg S j k, slk_P_le_one S j k⟩)
      ⟨add_nonneg hs.1 ht.1, add_le_add hs.2 ht.2⟩
  refine ⟨slk_good_of (M := (Fintype.card (Site Y.N) : ℝ) * ((Fintype.card (Site Y.N) : ℝ) *
    ((Fintype.card (Site Y.N) : ℝ) * ((Fintype.card (Site Y.N) : ℝ) * 4 * 1 * 1 *
      (Bw * BL + Bw * BL))))) ?_ fun q z _ => slk_sum_bd _ (by positivity) fun j _ =>
      slk_sum_bd _ (by positivity) fun i _ => slk_sum_bd _ (by positivity) fun k _ =>
        hterm q z j i k, fun q z => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun k _ => (hterm q z j i k).1⟩
  have hc : ∀ i k, Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      clipAmax Y.εf⁻¹ (Y.S w.1.1) i k := fun i k => by
    unfold clipAmax; exact (slk_wH_meas' hS i k).max measurable_const
  have hwm : ∀ i k, Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Y.wt w.1 w.2 i k :=
    fun i k => by
    simp only [slk_wt_eq]
    exact ((slk_G_meas hg _).comp (measurable_fst.snd.prodMk measurable_const)).mul
      ((slk_Q_meas Y.beta).comp (hb.prodMk measurable_const))
  have hpl := Real.continuous_posLog.measurable
  show Measurable fun w : ((Y.Ω × ℝ) × (ℝ × ℝ)) × ℝ => lossPmax Y.εf⁻¹ (Y.S w.1.1) (Y.wt w.1 w.2)
  unfold lossPmax
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun k _ => ?_
  exact (((slk_alpha_meas hS j).mul (slk_P_meas hS j i)).mul (slk_P_meas hS j k)).mul
    (((hwm i k).mul (hpl.comp (((hc i j).min (hc j k)).div ((hc i k).add
      ((hc i j).mul (hc j k)))))).add ((hwm i j).mul (hpl.comp ((hc i j).div (hc j k)))))

/-- `ψ(R) ≤ 2ψ(r)` when `|log₂ r − log₂ R| ≤ Λ` and `βΛ ≤ log 2`. -/
private theorem slk_psi_ratio {β b R r Λ : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hr : 0 < r)
    (hrR : |Real.logb 2 r - Real.logb 2 R| ≤ Λ) (hΛ : β * Λ ≤ Real.log 2) :
    fsPsi β b R ≤ 2 * fsPsi β b r := by
  unfold fsPsi
  rw [if_pos hR, if_pos hr]
  have h1 : |Real.logb 2 r - b| ≤ |Real.logb 2 r - Real.logb 2 R| + |Real.logb 2 R - b| :=
    abs_sub_le _ _ _
  have h2 : Real.exp (-(β * |Real.logb 2 R - b|)) ≤ 2 * Real.exp (-(β * |Real.logb 2 r - b|)) := by
    have e : 2 * Real.exp (-(β * |Real.logb 2 r - b|)) =
        Real.exp (Real.log 2 + -(β * |Real.logb 2 r - b|)) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [e, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_le_mul_of_nonneg_left hrR hβ]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ β / 2)]

/-- The weak links of one centre in the test of §44.1.4 [step:FS4] are bounded by its part of
the loss (44.3): `h_{ij} ≥ η` against `max(h_{jk}, ε_f) < η'`. -/
private theorem slk_weak (hA : Y.Admissible) (hm : (2 : ℝ) ^ Y.m ≤ Y.N) (hβ : 0 < Y.beta)
    {σ₀ A η η' C : ℝ} (hσ : 0 < σ₀) (hη' : 0 < η') (hηη : η' < η) (hεη : Y.εf < η')
    (hΛ : Y.beta * (|Real.logb 2 A| + |Real.logb 2 σ₀|) ≤ Real.log 2)
    (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j : Site Y.N)
    (hR : A * rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ≤ 2 ^ Y.m) :
    fsPsi Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
      ∑ i, (∑ k, if spatialLinks_rem (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) σ₀ A η C j i ∧
        wH (scatW (Y.S q.1)) j k < η' then
          scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j k * scatP (Y.S q.1) j i else 0) *
        testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) ≤
    8 / Real.log (η / η') * ∑ i, ∑ k, scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i *
      scatP (Y.S q.1) j k * (Y.wt q z i k * Real.posLog (min (clipAmax Y.εf⁻¹ (Y.S q.1) i j)
        (clipAmax Y.εf⁻¹ (Y.S q.1) j k) / (clipAmax Y.εf⁻¹ (Y.S q.1) i k +
          clipAmax Y.εf⁻¹ (Y.S q.1) i j * clipAmax Y.εf⁻¹ (Y.S q.1) j k)) +
        Y.wt q z i j * Real.posLog (clipAmax Y.εf⁻¹ (Y.S q.1) i j /
          clipAmax Y.εf⁻¹ (Y.S q.1) j k)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have he := hA.εf_pos
  set S := Y.S q.1 with hSdef
  set b := Y.b₀ q.1.2 + z with hb
  set R := rowRadius S Y.beta b j with hRdef
  set Lg := Real.log (η / η') with hLg
  have hLg0 : 0 < Lg := Real.log_pos ((one_lt_div hη').2 hηη)
  have hRp : 0 < R := zpow_pos two_pos _
  have h2m : (0 : ℝ) < 2 ^ Y.m := by positivity
  have hcl : ∀ i k, 0 ≤ clipAmax Y.εf⁻¹ S i k := fun i k => by
    unfold clipAmax; rw [inv_inv]; exact le_max_of_le_right he.le
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hwn : ∀ a c, 0 ≤ Y.wt q z a c := fun a c => by
    rw [slk_wt_eq]; exact mul_nonneg (slk_G_bound hg _ _ _).1 (slk_Q_nonneg hβ.le _ _)
  have hP3 : 0 ≤ scatAlpha S j * scatP S j i * scatP S j k :=
    mul_nonneg (mul_nonneg (slk_alpha_nonneg S j) (slk_P_nonneg S j i)) (slk_P_nonneg S j k)
  have hR0 : 0 ≤ 8 / Lg * (scatAlpha S j * scatP S j i * scatP S j k *
      (Y.wt q z i k * Real.posLog (min (clipAmax Y.εf⁻¹ S i j) (clipAmax Y.εf⁻¹ S j k) /
        (clipAmax Y.εf⁻¹ S i k + clipAmax Y.εf⁻¹ S i j * clipAmax Y.εf⁻¹ S j k)) +
      Y.wt q z i j * Real.posLog (clipAmax Y.εf⁻¹ S i j / clipAmax Y.εf⁻¹ S j k))) :=
    mul_nonneg (by positivity) (mul_nonneg hP3 (add_nonneg (mul_nonneg (hwn i k)
      Real.posLog_nonneg) (mul_nonneg (hwn i j) Real.posLog_nonneg)))
  split_ifs with hc
  swap
  · simpa using hR0
  obtain ⟨⟨hd1, hd2, hηji, -⟩, hjk⟩ := hc
  set r := ‖siteVec Y.N j - siteVec Y.N i‖ with hr
  have hrp : 0 < r := lt_of_lt_of_le (mul_pos hσ hRp) hd1
  -- the test against `G_i`
  have hT : testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) ≤ 4 * r ^ 2 * Y.G q.2 i := by
    have h1 := (testAt_chord hg hm q.2 j i).2
    have hq : r / 2 ^ Y.m ≤ 1 := (div_le_one h2m).2 (hd2.trans hR)
    have hq0 : 0 ≤ r / 2 ^ Y.m := by positivity
    have hG := (slk_G_bound hg (Y.m + 1) q.2 (siteEmb i)).1
    refine h1.trans ?_
    have : (1 + r / 2 ^ Y.m) ^ 2 ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (sq_nonneg _)) hG
  -- `ψ(R) ≤ 2ψ(r)`
  have hψ : fsPsi Y.beta b R ≤ 2 * fsPsi Y.beta b r := by
    refine slk_psi_ratio hβ.le hRp hrp ?_ hΛ
    rw [← Real.logb_div hrp.ne' hRp.ne', abs_le]
    constructor
    · have := Real.logb_le_logb_of_le one_lt_two hσ ((le_div_iff₀ hRp).2 hd1)
      linarith [neg_abs_le (Real.logb 2 σ₀), abs_nonneg (Real.logb 2 A)]
    · have := Real.logb_le_logb_of_le one_lt_two (div_pos hrp hRp) ((div_le_iff₀ hRp).2 hd2)
      linarith [le_abs_self (Real.logb 2 A), abs_nonneg (Real.logb 2 σ₀)]
  -- the logarithm of the clipped ratio
  have hlog : Lg ≤ Real.posLog (clipAmax Y.εf⁻¹ S i j / clipAmax Y.εf⁻¹ S j k) := by
    have hij : η ≤ clipAmax Y.εf⁻¹ S i j := by
      unfold clipAmax
      rw [slk_wH_symm Y (hA.symm q.1)]
      exact le_max_of_le_left hηji
    have hjk' : clipAmax Y.εf⁻¹ S j k < η' := by unfold clipAmax; rw [inv_inv]; exact max_lt hjk hεη
    have hjk0 : 0 < clipAmax Y.εf⁻¹ S j k := by
      unfold clipAmax; rw [inv_inv]; exact lt_of_lt_of_le he (le_max_right _ _)
    have hratio : η / η' ≤ clipAmax Y.εf⁻¹ S i j / clipAmax Y.εf⁻¹ S j k :=
      div_le_div₀ (by linarith) hij hjk0 hjk'.le
    refine (Real.log_le_log (div_pos (by linarith) hη') hratio).trans ?_
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have hwij : Y.wt q z i j = Y.G q.2 i * (r ^ 2 * fsPsi Y.beta b r) := by
    rw [slk_wt_eq, norm_sub_rev]; rfl
  have hG := (slk_G_bound hg (Y.m + 1) q.2 (siteEmb i)).1
  have hψr := slk_psi_nonneg hβ.le b r
  have hpl := Real.posLog_nonneg (x := min (clipAmax Y.εf⁻¹ S i j) (clipAmax Y.εf⁻¹ S j k) /
        (clipAmax Y.εf⁻¹ S i k + clipAmax Y.εf⁻¹ S i j * clipAmax Y.εf⁻¹ S j k))
  have hmain : fsPsi Y.beta b R * testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) ≤
      8 * Y.wt q z i j := by
    rw [hwij]
    have hψR := slk_psi_nonneg hβ.le b R
    have hT0 : 0 ≤ testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) :=
      slk_tA_nonneg hg _ _ fun f => sq_nonneg _
    calc fsPsi Y.beta b R * testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2)
        ≤ (2 * fsPsi Y.beta b r) * (4 * r ^ 2 * Y.G q.2 i) := mul_le_mul hψ hT hT0 (by positivity)
      _ = 8 * (Y.G q.2 i * (r ^ 2 * fsPsi Y.beta b r)) := by ring
  have hw8 : 8 * Y.wt q z i j ≤ 8 / Lg * (Y.wt q z i j *
      Real.posLog (clipAmax Y.εf⁻¹ S i j / clipAmax Y.εf⁻¹ S j k)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLg0]
    nlinarith [mul_le_mul_of_nonneg_left hlog (hwn i j)]
  calc fsPsi Y.beta b R * ((scatAlpha S j * scatP S j k * scatP S j i) *
        testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2))
      = (scatAlpha S j * scatP S j i * scatP S j k) *
        (fsPsi Y.beta b R * testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2)) := by ring
    _ ≤ (scatAlpha S j * scatP S j i * scatP S j k) * (8 / Lg * (Y.wt q z i j *
        Real.posLog (clipAmax Y.εf⁻¹ S i j / clipAmax Y.εf⁻¹ S j k))) :=
        mul_le_mul_of_nonneg_left (hmain.trans hw8) hP3
    _ ≤ _ := by
        have := mul_nonneg (mul_nonneg hP3 (hwn i k)) hpl
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 / Lg) this]

private theorem slk_U_eq {v : ℝ} (a σ₀ A η C pr δ K : ℝ)
    (t : Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h))) (p : Y.Ω × ℝ) (z : ℝ)
    (f : Site Y.N → EuclideanSpace ℝ (Fin 5)) (i j : Site Y.N)
    (hj : j ∈ (spatialLinks_Γ Y v a σ₀ A η C pr δ K t p z).J) :
    spatialLinks_U Y σ₀ A η C p z f i j = if spatialLinks_used Y a σ₀ A η C pr δ K t p z i j then
        Y.S p i j • (fsCplx f j - fsCplx f i) else 0 := by
  have hc := (Finset.mem_filter.1 hj).2
  unfold spatialLinks_U spatialLinks_used
  simp only [hc, true_and]

/-- `A R_j ≤ 2^m` on the window `|log₂ R_j − b_z| ≤ 12h²`. -/
private theorem slk_Rm (hAmb : Y.Ambient) {A : ℝ} (hA1 : 1 ≤ A)
    (hAl : Real.logb 2 A + 12 * Y.h ^ 2 ≤ Y.h ^ 3) (p : Y.Ω × ℝ) (z : ℝ)
    (hz : z ∈ Set.Icc 0 Y.Z) (j : Site Y.N)
    (hj : |Real.logb 2 (rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j) - (Y.b₀ p.2 + z)| ≤
      12 * Y.h ^ 2) :
    A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ 2 ^ Y.m := by
  set R := rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j
  have hR : 0 < R := zpow_pos two_pos _
  have hw := (hAmb.window p.2 z hz.1 hz.2).2
  have h1 : Real.logb 2 A + Real.logb 2 R ≤ Y.m := by have := (abs_le.1 hj).2; linarith
  calc A * R = 2 ^ (Real.logb 2 A + Real.logb 2 R) := by
        rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by linarith),
          Real.rpow_logb two_pos (by norm_num) hR]
    _ ≤ 2 ^ (Y.m : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h1
    _ = 2 ^ Y.m := Real.rpow_natCast 2 Y.m

end Goodness

/-! ### One piece of a step -/

section OnePiece

open scoped Classical

/-- On one piece of a step, the kept links satisfy
`(σ₀²/4) 𝓕ν ≤ (2/(τ₁p)) ⟨charge⟩ + τ₂ C(𝓕 + 𝓑⁻⁵⁶) + (8/(τ₂η log(η/η'))) ⟨𝒫⟩
+ 2C𝓑⁻¹⁸`, the test of §44.1.4 [step:FS4] with (44.12) [eq:FS11], (44.13) [eq:FS12] and the
loss (44.3). -/
private theorem slk_piece {X : FSData} (hA : X.Admissible) (hAmb : X.Ambient) (a' c : ℕ)
    (hc : (c : ℝ) < X.Z) {a σ₀ A η C pr δ K η' τ₁ τ₂ Cg : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hσ : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (hA1 : 1 ≤ A) (hη' : 0 < η') (hηη : η' < η) (hτ₁ : 0 < τ₁)
    (hτ₁' : τ₁ * (1 + 1 / η') ≤ η) (hτ₂ : 0 < τ₂) (hp : 0 < pr)
    (hδ : δ ≤ ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 *
      (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)))
    (hC256 : 256 ≤ Cg) (hCA : A + 3 ≤ Cg) (hCC : C ≤ Cg) (hK : K ≤ Cg)
    (hCη : 625 * A ^ 2 / η ≤ Cg) (hCg : 0 < Cg)
    (hh0 : (product_estimate Cg hCg).choose_spec.choose ≤ X.h) (hh16 : 16 ≤ X.h)
    (hAl : Real.logb 2 A + 12 * X.h ^ 2 ≤ X.h ^ 3)
    (hAl' : Real.logb 2 A ≤ X.h * Real.log 2) (hσl : Real.logb 2 σ₀⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ pr * σ₀ ^ 2)
    (hΛ : X.beta * (|Real.logb 2 A| + |Real.logb 2 σ₀|) ≤ Real.log 2) (hεη : X.εf < η') :
    σ₀ ^ 2 / 4 * (spatialLinks_piece X a' c).brk (fun q z => spatialLinks_mainI X a σ₀ A η C pr
      δ K q ((spatialLinks_piece X a' c).b₀ q.1.2 + z)) ≤
    1 / τ₁ * (2 / pr) * (spatialLinks_piece X a' c).brk (spatialLinks_charge
      (spatialLinks_piece X a' c) X.chi) +
    τ₂ * ((product_estimate Cg hCg).choose *
      ((spatialLinks_piece X a' c).FF + X.Bp ^ (-(56 : ℝ)))) +
    1 / τ₂ * (1 / η * (8 / Real.log (η / η'))) * (spatialLinks_piece X a' c).brk (fun q z =>
      lossPmax X.εf⁻¹ (X.S q.1) ((spatialLinks_piece X a' c).wt q z)) +
    2 * ((product_estimate Cg hCg).choose * X.Bp ^ (-(18 : ℝ))) := by
  set Y := spatialLinks_piece X a' c with hY
  set Cp := (product_estimate Cg hCg).choose
  have hPE := (product_estimate Cg hCg).choose_spec.choose_spec.2
  have hAY : Y.Admissible := slk_pc_adm hA a' c
  have hAmbY : Y.Ambient := slk_pc_amb hAmb hc
  obtain ⟨v, hv⟩ := slk_pc_narrow hAmb a' c
  have hZ0 : 0 ≤ Y.Z := hAmbY.Z_pos.le
  have hZ1 : Y.Z ≤ 1 := min_le_left _ _
  have hη : 0 < η := hη'.trans hηη
  have hβ : 0 < Y.beta := by change 0 < 1 / X.h; positivity
  have hβ8 : Y.beta ≤ Real.log 2 / 8 := by
    change 1 / X.h ≤ _
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [Real.log_two_gt_d9]
  have hwin := hAmbY.window
  have hh3 : 16 * X.h ^ 2 ≤ X.h ^ 3 := by nlinarith
  have hv0 : 0 ≤ v := by
    have := (hv 0).2; have := (hwin 0 0 le_rfl hZ0).1
    change X.h ^ 3 ≤ _ at this; nlinarith
  have hkm : v + 16 * Y.h ^ 2 ≤ Y.m := by
    have := (hv 0).1; have := (hwin 0 0 le_rfl hZ0).2
    change _ ≤ (X.m : ℝ) - X.h ^ 3 at this; change v + 16 * X.h ^ 2 ≤ (X.m : ℝ); nlinarith
  have hG := slk_groupHyp Y a σ₀ A η C pr δ K hAY hβ hβ8 hv hv0 hZ0 hZ1 hAmbY.scale hkm ha ha1 hδ
    (zero_le_one.trans hAmb.D_ge) hC256 hCA hCC hK
  set Γ := spatialLinks_Γ Y v a σ₀ A η C pr δ K with hΓ
  have hRm : ∀ p z, z ∈ Set.Icc 0 Y.Z → ∀ j, spatialLinks_ret (Y.S p) Y.beta (Y.b₀ p.2 + z) a
      Y.h σ₀ A η C pr δ K Y.D j → A * rowRadius (Y.S p) Y.beta (Y.b₀ p.2 + z) j ≤ 2 ^ Y.m :=
    fun p z hz j hj => slk_Rm hAmbY hA1 hAl p z hz j hj.2.1
  obtain ⟨hnear, hfar⟩ := hPE Y hAY hAmbY hh0 _ Γ hG
  have hfar' := hfar (fun p z _ => spatialLinks_U Y σ₀ A η C p z) fun t p z hz x c' => by
    have e : ∀ i, ∑ j ∈ (Γ t p z).J, c' j • spatialLinks_U Y σ₀ A η C p z
        (sphereTest Y.N (2 ^ Y.m) x) i j = ∑ j ∈ (Γ t p z).J, c' j •
          (if spatialLinks_used Y a σ₀ A η C pr δ K t p z i j then
            Y.S p i j • (fsCplx (sphereTest Y.N (2 ^ Y.m) x) j -
              fsCplx (sphereTest Y.N (2 ^ Y.m) x) i) else 0) := fun i =>
      Finset.sum_congr rfl fun j hj => by rw [slk_U_eq a σ₀ A η C pr δ K t p z _ i j hj]
    simp only [e]
    exact slk_qz_fibre Y a σ₀ A η C pr δ K hAY hAmbY.scale hσ hη hA1
      (by linarith) hCη p z t (hRm p z hz) x c'
  obtain ⟨C₀, L₀, -, -, hg⟩ := hAY.density
  set Lg := Real.log (η / η') with hLg
  have hLg0 : 0 < Lg := Real.log_pos ((one_lt_div hη').2 hηη)
  set Ffr : (Y.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z => ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z)
    (Γ t q.1 z).R * |testAt Y.N Y.m Y.g q.2 (fun f => ∑ i ∈ (Γ t q.1 z).I,
      ∑ j ∈ (Γ t q.1 z).J, (inner ℂ (spatialLinks_U Y σ₀ A η C q.1 z f i j)
        (∑ k ∈ Finset.univ.filter (fun k => Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R <
          ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖),
          (Y.S q.1 - 1) k j • testVar (Y.S q.1) (fsCplx f) i k)).re)| with hFfr
  have hfar2 : Y.brk Ffr ≤ Cp * Y.Bp ^ (-(18 : ℝ)) := hfar'
  have g1 := slk_good_smul (1 / τ₁ * (2 / pr))
    (slk_charge_good hAY hβ (χ := X.chi) (slk_chi_meas hA) fun p j => slk_chi_bd (Y := X) p j).1
  have g2 := slk_good_smul τ₂ (slk_near_good hAY hβ.le hG)
  have g3 := slk_good_smul (1 / τ₂ * (1 / η * (8 / Lg))) (slk_loss_good hAY hβ.le).1
  have g4 : spatialProduct_good Y (fun q z => 2 * Ffr q z) :=
    slk_good_smul 2 (slk_far_good hAY hβ hβ8 σ₀ A η C hG)
  have hpt : ∀ q ∈ Y.ev, ∀ z ∈ Set.Icc 0 Y.Z,
      0 ≤ σ₀ ^ 2 / 4 * spatialLinks_mainI X a σ₀ A η C pr δ K q (Y.b₀ q.1.2 + z) ∧
      σ₀ ^ 2 / 4 * spatialLinks_mainI X a σ₀ A η C pr δ K q (Y.b₀ q.1.2 + z) ≤
        1 / τ₁ * (2 / pr) * spatialLinks_charge Y X.chi q z +
        τ₂ * spatialLinks_nearI Y Γ q z +
        1 / τ₂ * (1 / η * (8 / Lg)) * lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z) +
        2 * Ffr q z := fun q hq z hz => by
    have hbq : Y.b₀ q.1.2 = X.b₀ q.1.2 + c := slk_pc_b a' c q.1.2 hq.2
    set S := Y.S q.1 with hS
    set b := Y.b₀ q.1.2 + z with hb
    set gf : Site Y.N → ℝ := fun j => ∑ i, if 0 < fsE S Y.beta b j ∧
      (spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K Y.D j ∧
        spatialLinks_rem S Y.beta b σ₀ A η C j i) then
      Y.G q.2 j * fsQ Y.beta b (rowRadius S Y.beta b j) * scatW S j i else 0 with hgf
    have hgf0 : ∀ j, 0 ≤ gf j := fun j => Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (slk_G_bound hg _ _ _).1 (slk_Q_nonneg hβ.le _ _))
          (slk_W_nonneg _ _ _)
      · exact le_rfl
    have hmain : spatialLinks_mainI X a σ₀ A η C pr δ K q (Y.b₀ q.1.2 + z) = ∑ j, gf j := rfl
    have hgret : ∑ j, gf j = ∑ j, if spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K Y.D j
        then gf j else 0 := Finset.sum_congr rfl fun j _ => by
      split_ifs with h
      · rfl
      · exact Finset.sum_eq_zero fun i _ => if_neg fun hc => h hc.2.1
    have hcov := slk_g_cover Y a σ₀ A η C pr δ K hv hZ1 (by change 12 ≤ X.h; linarith)
      (fun s z h0 h1 => (hwin s z h0 h1).1) (p := q.1) hz gf hgf0
    rw [hmain]
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hgf0 j), ?_⟩
    have hT := fun t : Fin (Fintype.card (spatialLinks_Idx Y.N v Y.h)) => slk_qz_t Y a σ₀ A η C
      pr δ K (v := v) hAY hAmbY.scale hσ hη hη' hτ₁ hτ₁' hτ₂ hβ q z t (hRm q.1 z hz)
    -- the charge
    have hch : ∑ t, ∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
        testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) ≤
        2 / pr * spatialLinks_charge Y X.chi q z := by
      set fch : Site Y.N → ℝ := fun j => if spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K
        Y.D j then fsPsi Y.beta b (rowRadius S Y.beta b j) *
          testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) else 0
      have hT0 : ∀ j, 0 ≤ testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) := fun j =>
        slk_tA_nonneg hg _ _ fun f => slk_zV_nonneg _ f j
      have hf0 : ∀ j, 0 ≤ fch j := fun j => by
        simp only [fch]; split_ifs
        · exact mul_nonneg (slk_psi_nonneg hβ.le _ _) (hT0 j)
        · exact le_rfl
      have e : ∑ t, ∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
          testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) =
          ∑ t, ∑ j ∈ (Γ t q.1 z).J, fch j :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j hj =>
          (if_pos (Finset.mem_filter.1 hj).2.1).symm
      rw [e]
      refine (slk_g_sumJ Y a σ₀ A η C pr δ K q.1 z fch hf0).trans ?_
      unfold spatialLinks_charge
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [fch]
      split_ifs with hret
      · have hRpos : 0 < rowRadius S Y.beta b j := zpow_pos two_pos _
        have hw17 : |Real.logb 2 (rowRadius S Y.beta b j) - (X.b₀ q.1.2 + ((c : ℝ) + z))| ≤
            17 * X.h ^ 2 := by
          have h12 := hret.2.1
          rw [show X.b₀ q.1.2 + ((c : ℝ) + z) = b by rw [hb, hbq]; ring]
          change _ ≤ 12 * X.h ^ 2 at h12
          nlinarith [sq_nonneg X.h]
        have hmass : pr ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * rowRadius S Y.beta b j ≤
            ‖siteVec Y.N j - siteVec Y.N k‖ ∧ ‖siteVec Y.N j - siteVec Y.N k‖ ≤
              A * rowRadius S Y.beta b j), scatP S j k := by
          refine hret.2.2.2.trans ?_
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases h1 : spatialLinks_rem S Y.beta b σ₀ A η C j k
          · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1⟩]
          · rw [if_neg h1]
            split_ifs
            · exact slk_P_nonneg S j k
            · exact le_rfl
        obtain ⟨hχ, hψ⟩ := tagged_charge S (h := X.h) (b₀ := X.b₀ q.1.2) (z := (c : ℝ) + z)
          (by linarith) (add_nonneg (Nat.cast_nonneg c) hz.1) hp hσ hσ1 hA1 hRpos hAl' hσl hw17
          hpσ hmass
        rw [show X.b₀ q.1.2 + ((c : ℝ) + z) = b by rw [hb, hbq]; ring] at hψ
        change fsPsi Y.beta b _ ≤ 2 / pr * ∑ k, scatP S j k * fsPsi Y.beta b _ at hψ
        have hχ1 : X.chi q.1 j = 1 := if_pos hχ
        rw [hχ1, one_mul]
        calc fsPsi Y.beta b (rowRadius S Y.beta b j) *
              testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j)
            ≤ (2 / pr * ∑ k, scatP S j k * fsPsi Y.beta b ‖siteVec Y.N j - siteVec Y.N k‖) *
              testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j) :=
              mul_le_mul_of_nonneg_right hψ (hT0 j)
          _ = _ := by ring
      · refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (slk_chi_bd (Y := X) q.1 j).1
          (hT0 j))
          (Finset.sum_nonneg fun k _ => mul_nonneg (slk_P_nonneg S j k) (slk_psi_nonneg hβ.le _ _)))
    -- the weak links
    have hwk : ∑ t, (1 / η * ∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
        ∑ i, (∑ k, if spatialLinks_rem S Y.beta b σ₀ A η C j i ∧ wH (scatW S) j k < η' then
          scatAlpha S j * scatP S j k * scatP S j i else 0) *
            testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2)) ≤
        1 / η * (8 / Lg) * lossPmax Y.εf⁻¹ S (Y.wt q z) := by
      set fw : Site Y.N → ℝ := fun j => if spatialLinks_ret S Y.beta b a Y.h σ₀ A η C pr δ K
        Y.D j then fsPsi Y.beta b (rowRadius S Y.beta b j) *
          ∑ i, (∑ k, if spatialLinks_rem S Y.beta b σ₀ A η C j i ∧ wH (scatW S) j k < η' then
            scatAlpha S j * scatP S j k * scatP S j i else 0) *
              testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) else 0
      have hf0 : ∀ j, 0 ≤ fw j := fun j => by
        simp only [fw]; split_ifs
        · refine mul_nonneg (slk_psi_nonneg hβ.le _ _) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (Finset.sum_nonneg fun k _ => ?_) (slk_tA_nonneg hg _ _ fun f =>
              sq_nonneg _))
          split_ifs
          · exact mul_nonneg (mul_nonneg (slk_alpha_nonneg S j) (slk_P_nonneg S j k))
              (slk_P_nonneg S j i)
          · exact le_rfl
        · exact le_rfl
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : ∑ t, ∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
          ∑ i, (∑ k, if spatialLinks_rem S Y.beta b σ₀ A η C j i ∧ wH (scatW S) j k < η' then
            scatAlpha S j * scatP S j k * scatP S j i else 0) *
              testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2) =
          ∑ t, ∑ j ∈ (Γ t q.1 z).J, fw j :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j hj =>
          (if_pos (Finset.mem_filter.1 hj).2.1).symm
      rw [e]
      refine (slk_g_sumJ Y a σ₀ A η C pr δ K q.1 z fw hf0).trans ?_
      unfold lossPmax
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [fw]
      split_ifs with hret
      · exact slk_weak hAY hAmbY.scale hβ hσ hη' hηη hεη hΛ q z j (hRm q.1 z hz j hret)
      · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
          fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (slk_alpha_nonneg S j)
            (slk_P_nonneg S j i)) (slk_P_nonneg S j k)) (add_nonneg (mul_nonneg ?_
              Real.posLog_nonneg) (mul_nonneg ?_ Real.posLog_nonneg)))
        · rw [slk_wt_eq]; exact mul_nonneg (slk_G_bound hg _ _ _).1 (slk_Q_nonneg hβ.le _ _)
        · rw [slk_wt_eq]; exact mul_nonneg (slk_G_bound hg _ _ _).1 (slk_Q_nonneg hβ.le _ _)
    -- the far pairing
    have hfr : ∀ t, testAt Y.N Y.m Y.g q.2 (spatialLinks_far S
        (spatialLinks_used Y a σ₀ A η C pr δ K t q.1 z) (Γ t q.1 z).I (Γ t q.1 z).J
        (Finset.univ.filter fun k => Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R <
          ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖)) =
        testAt Y.N Y.m Y.g q.2 (fun f => ∑ i ∈ (Γ t q.1 z).I, ∑ j ∈ (Γ t q.1 z).J,
          (inner ℂ (spatialLinks_U Y σ₀ A η C q.1 z f i j)
            (∑ k ∈ Finset.univ.filter (fun k => Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R <
              ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖),
              (Y.S q.1 - 1) k j • testVar (Y.S q.1) (fsCplx f) i k)).re) := fun t => by
      congr 1
      funext f
      unfold spatialLinks_far
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
        rw [slk_U_eq a σ₀ A η C pr δ K t q.1 z f i j hj]
    calc σ₀ ^ 2 / 4 * ∑ j, gf j
        ≤ σ₀ ^ 2 / 4 * ∑ t, ∑ j ∈ (Γ t q.1 z).J, gf j := by
          rw [hgret]; exact mul_le_mul_of_nonneg_left hcov (by positivity)
      _ = ∑ t, σ₀ ^ 2 / 4 * ∑ j ∈ (Γ t q.1 z).J, gf j := Finset.mul_sum _ _ _
      _ ≤ ∑ t, (1 / τ₁ * (∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
            testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j)) +
          τ₂ * (fsPsi Y.beta b (Γ t q.1 z).R * ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i *
            ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖ ≤
              Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R),
              testAt Y.N Y.m Y.g q.2 (fun f => vecYsq S f i k)) +
          1 / τ₂ * (1 / η * ∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
            ∑ i, (∑ k, if spatialLinks_rem S Y.beta b σ₀ A η C j i ∧ wH (scatW S) j k < η' then
              scatAlpha S j * scatP S j k * scatP S j i else 0) *
                testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2)) +
          2 * (fsPsi Y.beta b (Γ t q.1 z).R *
            |testAt Y.N Y.m Y.g q.2 (spatialLinks_far S
              (spatialLinks_used Y a σ₀ A η C pr δ K t q.1 z) (Γ t q.1 z).I (Γ t q.1 z).J
              (Finset.univ.filter fun k => Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R <
                ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖))|)) :=
          Finset.sum_le_sum fun t _ => hT t
      _ = 1 / τ₁ * (∑ t, ∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
            testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV S f j)) +
          τ₂ * spatialLinks_nearI Y Γ q z +
          1 / τ₂ * (∑ t, (1 / η * ∑ j ∈ (Γ t q.1 z).J, fsPsi Y.beta b (rowRadius S Y.beta b j) *
            ∑ i, (∑ k, if spatialLinks_rem S Y.beta b σ₀ A η C j i ∧ wH (scatW S) j k < η' then
              scatAlpha S j * scatP S j k * scatP S j i else 0) *
                testAt Y.N Y.m Y.g q.2 (fun f => ‖f j - f i‖ ^ 2))) +
          2 * Ffr q z := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hfr]
          rfl
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left hch (by positivity : (0 : ℝ) ≤ 1 / τ₁)
          have h3 := mul_le_mul_of_nonneg_left hwk (by positivity : (0 : ℝ) ≤ 1 / τ₂)
          have e1 : 1 / τ₁ * (2 / pr * spatialLinks_charge Y X.chi q z) =
              1 / τ₁ * (2 / pr) * spatialLinks_charge Y X.chi q z := by ring
          have e3 : 1 / τ₂ * (1 / η * (8 / Lg) * lossPmax Y.εf⁻¹ S (Y.wt q z)) =
              1 / τ₂ * (1 / η * (8 / Lg)) * lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z) := by ring
          linarith
  have hgood := slk_good_add (slk_good_add (slk_good_add g1 g2) g3) g4
  calc σ₀ ^ 2 / 4 * Y.brk (fun q z => spatialLinks_mainI X a σ₀ A η C pr δ K q (Y.b₀ q.1.2 + z))
      = Y.brk (fun q z => σ₀ ^ 2 / 4 * spatialLinks_mainI X a σ₀ A η C pr δ K q
          (Y.b₀ q.1.2 + z)) := (slk_brk_smul _ _).symm
    _ ≤ Y.brk (fun q z => 1 / τ₁ * (2 / pr) * spatialLinks_charge Y X.chi q z +
          τ₂ * spatialLinks_nearI Y Γ q z +
          1 / τ₂ * (1 / η * (8 / Lg)) * lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z) + 2 * Ffr q z) :=
        slk_brk_mono_ev hAY hZ0 hgood hpt
    _ = 1 / τ₁ * (2 / pr) * Y.brk (spatialLinks_charge Y X.chi) + τ₂ * Y.brk
          (spatialLinks_nearI Y Γ) + 1 / τ₂ * (1 / η * (8 / Lg)) * Y.brk (fun q z =>
            lossPmax Y.εf⁻¹ (Y.S q.1) (Y.wt q z)) + 2 * Y.brk Ffr := by
        rw [slk_brk_add hAY hZ0 (slk_good_add (slk_good_add g1 g2) g3) g4,
          slk_brk_add hAY hZ0 (slk_good_add g1 g2) g3, slk_brk_add hAY hZ0 g1 g2,
          slk_brk_smul, slk_brk_smul, slk_brk_smul, slk_brk_smul]
    _ ≤ _ := by
        have h2 := mul_le_mul_of_nonneg_left hnear hτ₂.le
        have h4 := mul_le_mul_of_nonneg_left hfar2 (by norm_num : (0 : ℝ) ≤ 2)
        change τ₂ * Y.brk (spatialLinks_nearI Y Γ) ≤ τ₂ * (Cp * (Y.FF + X.Bp ^ (-(56 : ℝ))))
          at h2
        change 2 * Y.brk Ffr ≤ 2 * (Cp * X.Bp ^ (-(18 : ℝ))) at h4
        exact add_le_add (add_le_add (add_le_add le_rfl h2) le_rfl) h4

/-- The split of the links of (44.14) at one centre `j`: reverse rows (44.10), centres off the
window `12h²` (§44.1.2), crowded centres (44.5), thin centres, and the kept links. -/
private theorem slk_split {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (b h a σ₀ σ₁ A η C pr δ K D G : ℝ) (hG : 0 ≤ G)
    (hσ : σ₁ ≤ σ₀) (hp : 0 ≤ pr) (j : Site N) :
    ∑ i, (if 0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
      σ₀ * rowRadius S β b j ≤ ‖siteVec N j - siteVec N i‖ ∧
      ‖siteVec N j - siteVec N i‖ ≤ A * rowRadius S β b j ∧ η ≤ wH (scatW S) j i) then
        G * fsQ β b (rowRadius S β b j) * scatW S j i else 0) ≤
    (∑ i, (if 0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
      σ₁ * rowRadius S β b j ≤ ‖siteVec N j - siteVec N i‖ ∧
      ‖siteVec N j - siteVec N i‖ ≤ A * rowRadius S β b j ∧
      C * fsQ β b (rowRadius S β b j) < fsE S β b i) then
        G * fsQ β b (rowRadius S β b j) * scatW S j i else 0)) +
    (∑ i, (if 0 < fsE S β b j ∧ (IsBroad S β b a j ∧
      12 * h ^ 2 < |Real.logb 2 (rowRadius S β b j) - b|) then
        G * fsQ β b (rowRadius S β b j) * scatW S j i else 0)) +
    (if IsWindowRow S β b a h j ∧ K * D < localAp (scatW S) (rowRadius S β b j) 6 δ j then
      G * scatAlpha S j * fsE S β b j else 0) +
    pr * (G * (scatAlpha S j * fsE S β b j)) +
    ∑ i, (if 0 < fsE S β b j ∧ (spatialLinks_ret S β b a h σ₁ A η C pr δ K D j ∧
      spatialLinks_rem S β b σ₁ A η C j i) then
        G * fsQ β b (rowRadius S β b j) * scatW S j i else 0) := by
  set R := rowRadius S β b j
  have hw : ∀ i, 0 ≤ G * fsQ β b R * scatW S j i := fun i =>
    mul_nonneg (mul_nonneg hG (slk_Q_nonneg hβ.le _ _))
    (slk_W_nonneg S j i)
  have hαE := mul_nonneg (slk_alpha_nonneg S j) (slk_E_nonneg S hβ.le b j)
  have hs : ∀ (P : Site N → Prop) [DecidablePred P],
      0 ≤ ∑ i, (if P i then G * fsQ β b R * scatW S j i else 0) :=
    fun P _ => Finset.sum_nonneg fun i _ => by split_ifs; exacts [hw i, le_rfl]
  have hmono : ∀ (P Q : Site N → Prop) [DecidablePred P] [DecidablePred Q], (∀ i, P i → Q i) →
      ∑ i, (if P i then G * fsQ β b R * scatW S j i else 0) ≤
        ∑ i, (if Q i then G * fsQ β b R * scatW S j i else 0) := fun P Q _ _ h =>
    Finset.sum_le_sum fun i _ => by
      by_cases hp : P i
      · rw [if_pos hp, if_pos (h i hp)]
      · rw [if_neg hp]; split_ifs; exacts [hw i, le_rfl]
  have hsum : ∀ (P Q₁ Q₂ : Site N → Prop) [DecidablePred P] [DecidablePred Q₁]
      [DecidablePred Q₂], (∀ i, P i → Q₁ i ∨ Q₂ i) →
      ∑ i, (if P i then G * fsQ β b R * scatW S j i else 0) ≤
        (∑ i, (if Q₁ i then G * fsQ β b R * scatW S j i else 0)) +
        ∑ i, (if Q₂ i then G * fsQ β b R * scatW S j i else 0) := fun P Q₁ Q₂ _ _ _ hPQ => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hp : P i
    · rcases hPQ i hp with h | h
      · rw [if_pos hp, if_pos h]; split_ifs <;> linarith [hw i]
      · rw [if_pos hp, if_pos h]; split_ifs <;> linarith [hw i]
    · rw [if_neg hp]; split_ifs <;> linarith [hw i]
  have h3 : 0 ≤ (if IsWindowRow S β b a h j ∧ K * D < localAp (scatW S) R 6 δ j then
      G * scatAlpha S j * fsE S β b j else 0) := by
    split_ifs
    · rw [mul_assoc]; exact mul_nonneg hG hαE
    · exact le_rfl
  have h4 : 0 ≤ pr * (G * (scatAlpha S j * fsE S β b j)) := mul_nonneg hp (mul_nonneg hG hαE)
  have h1 := hs fun i => 0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
    σ₁ * R ≤ ‖siteVec N j - siteVec N i‖ ∧ ‖siteVec N j - siteVec N i‖ ≤ A * R ∧
    C * fsQ β b R < fsE S β b i)
  have h2 := hs fun i => 0 < fsE S β b j ∧ (IsBroad S β b a j ∧ 12 * h ^ 2 < |Real.logb 2 R - b|)
  have h5 := hs fun i => 0 < fsE S β b j ∧ (spatialLinks_ret S β b a h σ₁ A η C pr δ K D j ∧
    spatialLinks_rem S β b σ₁ A η C j i)
  have hσR : ∀ i, σ₀ * R ≤ ‖siteVec N j - siteVec N i‖ → σ₁ * R ≤ ‖siteVec N j - siteVec N i‖ :=
    fun i h => le_trans (mul_le_mul_of_nonneg_right hσ (zpow_pos two_pos _).le) h
  by_cases hEW : 0 < fsE S β b j ∧ IsWindowRow S β b a h j
  swap
  · have : ∑ i, (if 0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
        σ₀ * R ≤ ‖siteVec N j - siteVec N i‖ ∧ ‖siteVec N j - siteVec N i‖ ≤ A * R ∧
        η ≤ wH (scatW S) j i) then G * fsQ β b R * scatW S j i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg fun h => hEW ⟨h.1, h.2.1⟩
    rw [this]; linarith
  obtain ⟨hE, hW⟩ := hEW
  have hQE : fsQ β b R ≤ fsE S β b j := (rowRadius_spec S hβ hβ8 hE).2.1
  have hαw : ∀ (P : Site N → Prop) [DecidablePred P],
      ∑ i, (if P i then G * fsQ β b R * scatW S j i else 0) =
      G * fsQ β b R * scatAlpha S j * ∑ i, (if P i then scatP S j i else 0) := fun P _ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [slk_W_eq S j i]; ring
    · ring
  by_cases h12 : 12 * h ^ 2 < |Real.logb 2 R - b|
  · have := hmono (fun i => 0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
      σ₀ * R ≤ ‖siteVec N j - siteVec N i‖ ∧ ‖siteVec N j - siteVec N i‖ ≤ A * R ∧
      η ≤ wH (scatW S) j i)) (fun i => 0 < fsE S β b j ∧ (IsBroad S β b a j ∧
      12 * h ^ 2 < |Real.logb 2 R - b|)) fun i hi => ⟨hi.1, hW.1, h12⟩
    linarith
  by_cases hcr : K * D < localAp (scatW S) R 6 δ j
  · have e : (if IsWindowRow S β b a h j ∧ K * D < localAp (scatW S) R 6 δ j then
        G * scatAlpha S j * fsE S β b j else 0) = G * scatAlpha S j * fsE S β b j :=
      if_pos ⟨hW, hcr⟩
    have hP1 : ∑ i, (if True then scatP S j i else 0) ≤ 1 := by
      simp only [if_true]; exact slk_sumP_le S j
    have := hmono (fun i => 0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
      σ₀ * R ≤ ‖siteVec N j - siteVec N i‖ ∧ ‖siteVec N j - siteVec N i‖ ≤ A * R ∧
      η ≤ wH (scatW S) j i)) (fun _ => True) fun i _ => trivial
    rw [hαw (fun _ => True)] at this
    have hGQα := mul_nonneg (mul_nonneg hG (slk_Q_nonneg hβ.le b R)) (slk_alpha_nonneg S j)
    have : G * fsQ β b R * scatAlpha S j * ∑ i, (if True then scatP S j i else 0) ≤
        G * scatAlpha S j * fsE S β b j := by
      have := mul_le_mul_of_nonneg_left hP1 hGQα
      have := mul_le_mul_of_nonneg_left hQE (mul_nonneg hG (slk_alpha_nonneg S j))
      nlinarith
    linarith
  have hsel : ∀ i, (0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
      σ₀ * R ≤ ‖siteVec N j - siteVec N i‖ ∧ ‖siteVec N j - siteVec N i‖ ≤ A * R ∧
      η ≤ wH (scatW S) j i)) → (0 < fsE S β b j ∧ (IsWindowRow S β b a h j ∧
      σ₁ * R ≤ ‖siteVec N j - siteVec N i‖ ∧ ‖siteVec N j - siteVec N i‖ ≤ A * R ∧
      C * fsQ β b R < fsE S β b i)) ∨ spatialLinks_rem S β b σ₁ A η C j i := fun i hi => by
    by_cases hc : C * fsQ β b R < fsE S β b i
    · exact Or.inl ⟨hi.1, hW, hσR i hi.2.2.1, hi.2.2.2.1, hc⟩
    · exact Or.inr ⟨hσR i hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2, not_lt.1 hc⟩
  by_cases hth : pr ≤ ∑ i, if spatialLinks_rem S β b σ₁ A η C j i then scatP S j i else 0
  · have hret : spatialLinks_ret S β b a h σ₁ A η C pr δ K D j :=
      ⟨hW, abs_le.2 ⟨by linarith [abs_le.1 (not_lt.1 h12)], (abs_le.1 (not_lt.1 h12)).2⟩,
        not_lt.1 hcr, hth⟩
    have := hsum _ _ (fun i => 0 < fsE S β b j ∧ (spatialLinks_ret S β b a h σ₁ A η C pr δ K D j ∧
      spatialLinks_rem S β b σ₁ A η C j i)) fun i hi => (hsel i hi).imp id fun hr => ⟨hE, hret, hr⟩
    linarith
  · have := hsum _ _ _ fun i hi => hsel i hi
    rw [hαw (fun i => spatialLinks_rem S β b σ₁ A η C j i)] at this
    have hGQα := mul_nonneg (mul_nonneg hG (slk_Q_nonneg hβ.le b R)) (slk_alpha_nonneg S j)
    have := mul_le_mul_of_nonneg_left (not_le.1 hth).le hGQα
    have := mul_le_mul_of_nonneg_left hQE (mul_nonneg (mul_nonneg hG (slk_alpha_nonneg S j)) hp)
    nlinarith

end OnePiece

/-! ### One step -/

section Step

open scoped Classical

variable {X : FSData}

/-- The integrand of `ν` on the kept links is good. -/
private theorem slk_main_good (hA : X.Admissible) (hβ : 0 < X.beta)
    (hβ8 : X.beta ≤ Real.log 2 / 8) (a σ₁ A η C pr δ K : ℝ) : spatialProduct_good X (fun q z =>
      spatialLinks_mainI X a σ₁ A η C pr δ K q (X.b₀ q.1.2 + z)) := by
  have hS := slk_S_meas hA
  have hb := slk_b_meas hA
  unfold spatialLinks_mainI
  convert (slk_nu_good hA hβ hβ8 (fun p z j' i =>
    spatialLinks_ret (X.S p) X.beta (X.b₀ p.2 + z) a X.h σ₁ A η C pr δ K X.D j' ∧
    spatialLinks_rem (X.S p) X.beta (X.b₀ p.2 + z) σ₁ A η C j' i) fun j i =>
    (slk_ret_meas hS hb hβ hβ8 a X.h σ₁ A η C pr δ K X.D j).inter
      (slk_rem_meas hS hb hβ hβ8 σ₁ A η C j i)).1

/-- The split of the strong links of (44.14) at one step: reverse rows (44.10), centres off the
window `12h²` (§44.1.2), crowded centres (44.5), thin centres and the kept links. -/
private theorem slk_decomp (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 < X.beta)
    (hβ8 : X.beta ≤ Real.log 2 / 8) {a σ₀ σ₁ A η C pr δ K : ℝ} (hσ : σ₁ ≤ σ₀) (hp : 0 ≤ pr) :
    X.nu (fun p z j' i =>
      IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a X.h j' ∧
      σ₀ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ≤ ‖siteVec X.N j' - siteVec X.N i‖ ∧
      ‖siteVec X.N j' - siteVec X.N i‖ ≤ A * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ∧
      η ≤ wH (scatW (X.S p)) j' i) ≤
    X.nu (fun p z j' i =>
      IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a X.h j' ∧
      σ₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ≤ ‖siteVec X.N j' - siteVec X.N i‖ ∧
      ‖siteVec X.N j' - siteVec X.N i‖ ≤ A * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ∧
      C * fsQ X.beta (X.b₀ p.2 + z) (rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j') <
        fsE (X.S p) X.beta (X.b₀ p.2 + z) i) +
    X.nu (fun p z j' _ => IsBroad (X.S p) X.beta (X.b₀ p.2 + z) a j' ∧
      12 * X.h ^ 2 < |Real.logb 2 (rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j') - (X.b₀ p.2 + z)|) +
    X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a 6 δ K X.D) +
    pr * X.FF +
    X.brk (fun q z => spatialLinks_mainI X a σ₁ A η C pr δ K q (X.b₀ q.1.2 + z)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hZ0 := hAmb.Z_pos.le
  have hS := slk_S_meas hA
  have hb := slk_b_meas hA
  have hsm : ∀ {P : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ → Prop}, MeasurableSet {w | P w} →
      MeasurableSet {w | P w} := fun h => h
  have g1 := (slk_nu_good hA hβ hβ8 (fun p z j' i =>
      IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a X.h j' ∧
      σ₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ≤ ‖siteVec X.N j' - siteVec X.N i‖ ∧
      ‖siteVec X.N j' - siteVec X.N i‖ ≤ A * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ∧
      C * fsQ X.beta (X.b₀ p.2 + z) (rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j') <
        fsE (X.S p) X.beta (X.b₀ p.2 + z) i) fun j i => by
    have hR := slk_R_meas hS hb hβ hβ8 j
    have h0 : Measurable fun _ : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => ‖siteVec X.N j - siteVec X.N i‖ :=
      measurable_const
    exact (slk_win_meas hS hb hβ hβ8 a X.h j).inter
      ((measurableSet_le (measurable_const.mul hR) h0).inter ((measurableSet_le h0
        (measurable_const.mul hR)).inter (measurableSet_lt (measurable_const.mul
          ((slk_Q_meas X.beta).comp (hb.prodMk hR))) (slk_E_meas hS hb X.beta i))))).1
  have g2 := (slk_nu_good hA hβ hβ8 (fun p z j' _ => IsBroad (X.S p) X.beta (X.b₀ p.2 + z) a j' ∧
      12 * X.h ^ 2 < |Real.logb 2 (rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j') -
        (X.b₀ p.2 + z)|) fun j i => by
    have hR := slk_R_meas hS hb hβ hβ8 j
    have hE := slk_E_meas hS hb X.beta j
    exact ((measurableSet_lt measurable_const hE).inter (measurableSet_le
      (measurable_const.mul hE.sqrt) (slk_L_meas hS hb j))).inter (measurableSet_lt
        measurable_const (continuous_abs.measurable.comp ((slk_logb_meas hR).sub hb)))).1
  have g3 := slk_crowd_good hA hβ hβ8 a 6 δ K
  have g4 := slk_good_smul pr (slk_good_ff hA (isSpreadKernel_gKer hAmb.scale hg) hβ.le)
  have g5 := slk_main_good hA hβ hβ8 a σ₁ A η C pr δ K
  have hff : pr * X.FF = X.brk fun q z => pr * ∑ i, X.G q.2 i *
      (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i) := by
    rw [slk_FF_eq, slk_brk_smul]
  rw [hff]
  unfold FSData.nu
  rw [← slk_brk_add hA hZ0 g1 g2, ← slk_brk_add hA hZ0 (slk_good_add g1 g2) g3,
    ← slk_brk_add hA hZ0 (slk_good_add (slk_good_add g1 g2) g3) g4,
    ← slk_brk_add hA hZ0 (slk_good_add (slk_good_add (slk_good_add g1 g2) g3) g4) g5]
  refine slk_brk_mono_ev hA hZ0 (slk_good_add (slk_good_add (slk_good_add (slk_good_add g1 g2)
    g3) g4) g5) fun q _ z _ => ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · split_ifs
    · exact mul_nonneg (mul_nonneg (slk_G_bound hg _ _ _).1 (slk_Q_nonneg hβ.le _ _))
        (slk_W_nonneg _ _ _)
    · exact le_rfl
  · unfold fsCrowd spatialLinks_mainI
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => slk_split (X.S q.1) hβ hβ8
      (X.b₀ q.1.2 + z) X.h a σ₀ σ₁ A η C pr δ K X.D (X.G q.2 j) (slk_G_bound hg _ _ _).1 hσ hp j
    convert key

end Step

section Links

open scoped Classical

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

set_option maxHeartbeats 1000000 in
/-- (44.14): on a sequence with `D⟨𝒵⟩ = o(𝓕)`,
`ν{j ∈ 𝒥(a), σ₀R_j ≤ r_{ji} ≤ AR_j, h_{ji} ≥ η} = o(1)`. -/
theorem strong_links (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0))
    (a σ₀ A η : ℝ) (ha : 0 < a) (ha1 : a < 1) (hσ₀ : 0 < σ₀) (hA : 1 ≤ A) (hη : 0 < η) :
    Tendsto (fun j => (X j).nu (fun p z j' i =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N i‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N i‖ ≤
        A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      η ≤ wH (scatW ((X j).S p)) j' i) / (X j).FF) atTop (𝓝 0) := by
  have hσ₁ : 0 < min σ₀ 1 := lt_min hσ₀ one_pos
  have hA1 := hA
  obtain ⟨Kr, hKr, hrev⟩ := annulus_reverse hX a (min σ₀ 1) A ha ha1 hσ₁ hA
  set σ₁ := min σ₀ 1
  set cA := ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 * (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^
    (-(17 : ℝ) / 16)) with hcAd
  have hcA : 0 < cA := by rw [hcAd]; positivity
  have hFp : ∀ᶠ j in atTop, (X j).Ambient ∧ 0 < (X j).FF := by
    filter_upwards [hX.ambient, hX.mass] with j h1 h2
    exact ⟨h1, (Real.rpow_pos_of_pos (by linarith [h1.D_ge, h1.D_le]) _).trans_le h2.1⟩
  rw [tendsto_order]
  refine ⟨fun e he => ?_, fun ε hε => ?_⟩
  · filter_upwards [hFp] with j ⟨hAmb, hF⟩
    obtain ⟨C₀, L₀, -, -, hg⟩ := (hX.adm j).density
    refine he.trans_le (div_nonneg ?_ hF.le)
    unfold FSData.nu FSData.brk FSData.avg
    exact mul_nonneg (by positivity) (integral_nonneg fun q => intervalIntegral.integral_nonneg
      hAmb.Z_pos.le fun z _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (slk_G_bound hg _ _ _).1 (slk_Q_nonneg (div_nonneg
            zero_le_one (slk_h_nonneg hAmb)) _ _)) (slk_W_nonneg _ _ _)
        · exact le_rfl)
  set e := ε / 10 with hed
  have he : 0 < e := by positivity
  set C := Kr / e with hCd
  set K := Kap a 6 cA e
  set Cg := 256 + A + 3 + |C| + |K| + 625 * A ^ 2 / η with hCgd
  have hCη : 0 ≤ 625 * A ^ 2 / η := by positivity
  have hCg : 0 < Cg := by rw [hCgd]; linarith [abs_nonneg C, abs_nonneg K]
  set Cp := (product_estimate Cg hCg).choose
  have hCp : 0 < Cp := (product_estimate Cg hCg).choose_spec.choose_spec.1
  set h₀ := (product_estimate Cg hCg).choose_spec.choose
  set τ₂ := e * σ₁ ^ 2 / (4 * Cp) with hτ₂d
  have hτ₂ : 0 < τ₂ := by positivity
  set L := 32 * max CH 0 / (σ₁ ^ 2 * τ₂ * η * e) + 1 with hLd
  have hL1 : (L - 1) * (σ₁ ^ 2 * τ₂ * η * e) = 32 * max CH 0 := by
    rw [hLd, add_sub_cancel_right, div_mul_cancel₀ _ (by positivity)]
  have hL : 1 ≤ L := by rw [hLd]; linarith [(by positivity : 0 ≤ 32 * max CH 0 /
    (σ₁ ^ 2 * τ₂ * η * e))]
  set η' := η * Real.exp (-L) with hη'd
  have hη' : 0 < η' := by positivity
  have hηη : η' < η := mul_lt_of_lt_one_right hη (Real.exp_lt_one_iff.2 (by linarith))
  have hLg : Real.log (η / η') = L := by
    rw [hη'd, div_mul_cancel_left₀ hη.ne', Real.log_inv, Real.log_exp, neg_neg]
  set τ₁ := η * η' / (1 + η') with hτ₁d
  have hτ₁ : 0 < τ₁ := by positivity
  have hτ₁' : τ₁ * (1 + 1 / η') ≤ η := le_of_eq (by rw [hτ₁d]; field_simp; ring)
  set k1 := 4 / σ₁ ^ 2 * (1 / τ₁ * (2 / e)) with hk1d
  have hk1 : 0 < k1 := by positivity
  set H := |h₀| + 16 + 2 * (|Real.logb 2 A| + |Real.logb 2 σ₁⁻¹| + |Real.logb 2 σ₁|) +
    |Real.log (e * σ₁ ^ 2)| with hHd
  have hB : ∀ y : ℝ, 0 < y → ∀ c : ℝ, 0 < c → ∀ᶠ j in atTop, (X j).Bp ^ (-y) < c :=
    fun y hy c hc => ((tendsto_rpow_neg_atTop hy).comp hX.scale).eventually (gt_mem_nhds hc)
  filter_upwards [hFp, hX.mass, hX.loss, hX.crowd a 6 cA e ha ha1 (by norm_num) hcA he,
    hrev C (by positivity), (nu_window hX a ha ha1).eventually (gt_mem_nhds he),
    hZ.eventually (gt_mem_nhds (by positivity : 0 < e / k1)), hX.floor.eventually
    (gt_mem_nhds hη'), (Real.tendsto_log_atTop.comp hX.scale).eventually_ge_atTop H,
    hB 12 (by norm_num) (e * σ₁ ^ 2 / (32 * Cp)) (by positivity), hB 50 (by norm_num) (1 / 4)
    (by norm_num)] with j ⟨hAmb, hF⟩ hM hLo hCr hRv hW hZj hεf hHj hB12 hB50
  have hA := hX.adm j
  change H ≤ Real.log (X j).Bp at hHj
  generalize X j = Y at hA hAmb hF hM hLo hCr hRv hW hZj hεf hHj hB12 hB50 ⊢
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hZ0 := hAmb.Z_pos.le
  have hBp : 0 < Y.Bp := by linarith [hAmb.D_ge, hAmb.D_le]
  change H ≤ Y.h at hHj
  have hlA : |Real.logb 2 A| + |Real.logb 2 σ₁⁻¹| + |Real.logb 2 σ₁| ≤ Y.h / 2 := by
    linarith [abs_nonneg h₀, abs_nonneg (Real.log (e * σ₁ ^ 2))]
  have h16 : 16 ≤ Y.h := by
    linarith [abs_nonneg h₀, abs_nonneg (Real.logb 2 A), abs_nonneg (Real.logb 2 σ₁⁻¹),
      abs_nonneg (Real.logb 2 σ₁), abs_nonneg (Real.log (e * σ₁ ^ 2))]
  have hh0 : h₀ ≤ Y.h := by
    linarith [le_abs_self h₀, abs_nonneg (Real.logb 2 A), abs_nonneg (Real.logb 2 σ₁⁻¹),
      abs_nonneg (Real.logb 2 σ₁), abs_nonneg (Real.log (e * σ₁ ^ 2))]
  have hlA1 := le_abs_self (Real.logb 2 A)
  have hlA2 := le_abs_self (Real.logb 2 σ₁⁻¹)
  have hlA3 := abs_nonneg (Real.logb 2 A)
  have hlA4 := abs_nonneg (Real.logb 2 σ₁⁻¹)
  have hlA5 := abs_nonneg (Real.logb 2 σ₁)
  have hlA6 := abs_nonneg h₀
  have hlA7 := abs_nonneg (Real.log (e * σ₁ ^ 2))
  have hAl : Real.logb 2 A + 12 * Y.h ^ 2 ≤ Y.h ^ 3 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 12 + Real.logb 2 A ≤ Y.h) (sq_nonneg Y.h)
    nlinarith
  have hβ : 0 < Y.beta := by change 0 < 1 / Y.h; positivity
  have hl2 := Real.log_two_gt_d9
  have hhl := mul_le_mul_of_nonneg_left hl2.le (by linarith : 0 ≤ Y.h)
  have hβ8 : Y.beta ≤ Real.log 2 / 8 := by
    change 1 / Y.h ≤ _; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hAl' : Real.logb 2 A ≤ Y.h * Real.log 2 := by linarith
  have hσl : Real.logb 2 σ₁⁻¹ ≤ Y.h * Real.log 2 := by linarith
  have hC0 := abs_nonneg C
  have hK0 := abs_nonneg K
  have hdec := slk_decomp (X := Y) hA hAmb hβ hβ8 (σ₀ := σ₀) (σ₁ := σ₁) (a := a) (A := A) (η := η)
    (C := C) (δ := cA) (K := K) (min_le_left σ₀ 1) he.le
  -- the kept links, piece by piece
  have hw : ∀ (Z : FSData) q z, Z.wt q z = fun i k => Z.G q.2 i *
      fsQ Z.beta (Z.b₀ q.1.2 + z) ‖siteVec Z.N i - siteVec Z.N k‖ :=
    fun Z q z => funext fun i => funext fun k => slk_wt_eq q z i k
  have hch := (slk_charge_good hA hβ (χ := Y.chi) (slk_chi_meas hA) slk_chi_bd).1
  have hlo := (slk_loss_good hA hβ.le).1
  simp only [hw] at hlo hLo
  have hP : ((Y.m : ℝ) + 1) * ⌈Y.Z⌉₊ ≤ 4 * Y.Bp ^ 2 := by
    have hm : (Y.m : ℝ) * Real.log 2 ≤ Real.log Y.N := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hAmb.scale
    have h1 : (Y.m : ℝ) + 1 ≤ 2 * Y.Bp := by
      linarith [mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg (α := ℝ) Y.m), hAmb.logN]
    have h2 : (⌈Y.Z⌉₊ : ℝ) ≤ 2 * Y.Bp := by
      linarith [Nat.ceil_lt_add_one hZ0, hAmb.Z_le, hAmb.D_ge, hAmb.D_le]
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hmain : σ₁ ^ 2 / 4 * Y.brk (fun q z => spatialLinks_mainI Y a σ₁ A η C e cA K q
      (Y.b₀ q.1.2 + z)) ≤ 1 / τ₁ * (2 / e) * Y.brk (spatialLinks_charge Y Y.chi) +
      τ₂ * (Cp * Y.FF) + τ₂ * Cp * ((Y.m + 1) * ⌈Y.Z⌉₊ * Y.Bp ^ (-(56 : ℝ))) +
      1 / τ₂ * (1 / η * (8 / L)) * Y.brk (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) (fun i k =>
        Y.G q.2 i * fsQ Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N i - siteVec Y.N k‖)) +
      2 * Cp * ((Y.m + 1) * ⌈Y.Z⌉₊ * Y.Bp ^ (-(18 : ℝ))) := by
    rw [slk_pc_sum hA hAmb (fun q b => spatialLinks_mainI Y a σ₁ A η C e cA K q b)
      (slk_main_good hA hβ hβ8 a σ₁ A η C e cA K), Finset.mul_sum, ← hLg]
    refine (Finset.sum_le_sum fun a' _ => (Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum
      fun c hc => slk_piece hA hAmb a' c (Nat.lt_ceil.1 (Finset.mem_range.1 hc)) ha ha1 hσ₁
        (min_le_right _ _) hA1 hη' hηη hτ₁ hτ₁' hτ₂ he le_rfl (by linarith [hC0, hK0])
        (by linarith [hC0, hK0]) (by linarith [le_abs_self C, hK0])
        (by linarith [le_abs_self K, hC0]) (by linarith [hC0, hK0]) hCg hh0 h16 hAl
        hAl' hσl ?_ ?_ hεf)).trans (le_of_eq ?_)
    · rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (by positivity : 0 < e * σ₁ ^ 2)]
      have := neg_abs_le (Real.log (e * σ₁ ^ 2))
      have := abs_nonneg h₀
      exact Real.exp_le_exp.2 (by nlinarith)
    · change 1 / Y.h * _ ≤ _
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith), Real.logb_inv] at *
      rw [abs_neg] at hlA
      nlinarith
    · have hsC : ∑ a' ∈ Finset.range (Y.m + 1), ∑ c ∈ Finset.range ⌈Y.Z⌉₊,
          (spatialLinks_piece Y a' c).brk (spatialLinks_charge (spatialLinks_piece Y a' c) Y.chi) =
          Y.brk (spatialLinks_charge Y Y.chi) := (slk_pc_sum hA hAmb (fun q b => ∑ j, Y.chi q.1 j *
            testAt Y.N Y.m Y.g q.2 (fun f => spatialLinks_zV (Y.S q.1) f j) * ∑ k,
              scatP (Y.S q.1) j k * fsPsi Y.beta b ‖siteVec Y.N j - siteVec Y.N k‖) hch).symm
      have hsL : ∑ a' ∈ Finset.range (Y.m + 1), ∑ c ∈ Finset.range ⌈Y.Z⌉₊,
          (spatialLinks_piece Y a' c).brk (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) fun i k =>
            (spatialLinks_piece Y a' c).G q.2 i * fsQ (spatialLinks_piece Y a' c).beta
              ((spatialLinks_piece Y a' c).b₀ q.1.2 + z) ‖siteVec (spatialLinks_piece Y a' c).N i -
                siteVec (spatialLinks_piece Y a' c).N k‖) =
          Y.brk (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1) fun i k => Y.G q.2 i *
            fsQ Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N i - siteVec Y.N k‖) :=
        (slk_pc_sum hA hAmb (fun q b => lossPmax Y.εf⁻¹ (Y.S q.1) fun i k => Y.G q.2 i *
          fsQ Y.beta b ‖siteVec Y.N i - siteVec Y.N k‖) hlo).symm
      have hsF : ∑ a' ∈ Finset.range (Y.m + 1), ∑ c ∈ Finset.range ⌈Y.Z⌉₊,
          (spatialLinks_piece Y a' c).FF = Y.FF := by
        rw [slk_FF_eq (X := Y), slk_pc_sum hA hAmb (fun q b => ∑ i, Y.G q.2 i * (scatAlpha
          (Y.S q.1) i * fsE (Y.S q.1) Y.beta b i)) (slk_good_ff hA (isSpreadKernel_gKer
            hAmb.scale hg) hβ.le)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => slk_FF_eq
      simp only [hw, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      rw [hsC, hsF]
      erw [hsL]
      simp only [Cp]
      push_cast
      ring
  have hb4 := Real.rpow_nonneg hBp.le (-(4 : ℝ))
  have hq : ((Y.m : ℝ) + 1) * ⌈Y.Z⌉₊ * (Y.Bp ^ 2)⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact hP
  have hsp : ∀ y : ℝ, Y.Bp ^ (-(y + 6)) = (Y.Bp ^ 2)⁻¹ * (Y.Bp ^ (-(4 : ℝ)) * Y.Bp ^ (-y)) :=
      fun y => by
    rw [show -(y + 6) = -2 + (-4 + -y) by ring, Real.rpow_add hBp, Real.rpow_add hBp,
      Real.rpow_neg hBp.le, Real.rpow_two]
  have hE4 : 0 ≤ e * σ₁ ^ 2 / 4 := by positivity
  have hτC : τ₂ * Cp = e * σ₁ ^ 2 / 4 := by rw [hτ₂d]; field_simp
  have t3 : τ₂ * Cp * ((Y.m + 1) * ⌈Y.Z⌉₊ * Y.Bp ^ (-(56 : ℝ))) ≤ e * σ₁ ^ 2 / 4 * Y.FF := by
    rw [hτC, show (56 : ℝ) = 50 + 6 by norm_num, hsp]
    refine mul_le_mul_of_nonneg_left ?_ hE4
    calc _ = ((Y.m : ℝ) + 1) * ⌈Y.Z⌉₊ * (Y.Bp ^ 2)⁻¹ * (Y.Bp ^ (-(4 : ℝ)) *
          Y.Bp ^ (-(50 : ℝ))) := by ring
      _ ≤ 4 * (Y.Bp ^ (-(4 : ℝ)) * (1 / 4)) := mul_le_mul hq (mul_le_mul_of_nonneg_left
          hB50.le hb4) (mul_nonneg hb4 (Real.rpow_nonneg hBp.le _)) (by norm_num)
      _ ≤ _ := by linarith only [hM.1]
  have t5 : 2 * Cp * ((Y.m + 1) * ⌈Y.Z⌉₊ * Y.Bp ^ (-(18 : ℝ))) ≤ e * σ₁ ^ 2 / 4 * Y.FF := by
    rw [show (18 : ℝ) = 12 + 6 by norm_num, hsp]
    have := mul_le_mul hq (mul_le_mul_of_nonneg_left hB12.le hb4) (mul_nonneg hb4
      (Real.rpow_nonneg hBp.le _)) (by norm_num)
    have e5 : 2 * Cp * (4 * (Y.Bp ^ (-(4 : ℝ)) * (e * σ₁ ^ 2 / (32 * Cp)))) =
      e * σ₁ ^ 2 / 4 * Y.Bp ^ (-(4 : ℝ)) := by field_simp; ring
    calc _ = 2 * Cp * (((Y.m : ℝ) + 1) * ⌈Y.Z⌉₊ * (Y.Bp ^ 2)⁻¹ * (Y.Bp ^ (-(4 : ℝ)) *
          Y.Bp ^ (-(12 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := e5
      _ ≤ _ := mul_le_mul_of_nonneg_left hM.1 hE4
  have t1 : 1 / τ₁ * (2 / e) * Y.brk (spatialLinks_charge Y Y.chi) ≤ e * σ₁ ^ 2 / 4 * Y.FF := by
    rw [div_lt_iff₀ hF] at hZj
    have hZv : Y.Zavg ≤ e / k1 * Y.FF := by
      rcases le_total Y.Zavg 0 with h | h
      · exact h.trans (by positivity)
      · exact (le_mul_of_one_le_left h hAmb.D_ge).trans hZj.le
    calc _ ≤ 1 / τ₁ * (2 / e) * (e / k1 * Y.FF) := mul_le_mul_of_nonneg_left
          ((slk_charge_le hA hZ0 hβ).trans hZv) (by positivity)
      _ = _ := by rw [hk1d]; field_simp
  have t4 : 1 / τ₂ * (1 / η * (8 / L)) * Y.brk (fun q z => lossPmax Y.εf⁻¹ (Y.S q.1)
      (fun i k => Y.G q.2 i * fsQ Y.beta (Y.b₀ q.1.2 + z) ‖siteVec Y.N i - siteVec Y.N k‖)) ≤
      e * σ₁ ^ 2 / 4 * Y.FF := by
    have hk3 : 1 / τ₂ * (1 / η * (8 / L)) * max CH 0 ≤ e * σ₁ ^ 2 / 4 := by
      rw [show 1 / τ₂ * (1 / η * (8 / L)) * max CH 0 = 8 * max CH 0 / (τ₂ * η * L) by
        field_simp, div_le_iff₀ (by positivity)]
      linarith only [hL1, (by positivity : 0 < σ₁ ^ 2 * τ₂ * η * e)]
    calc _ ≤ 1 / τ₂ * (1 / η * (8 / L)) * (max CH 0 * Y.FF) := mul_le_mul_of_nonneg_left
          (hLo.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hF.le)) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk3 hF.le
  have hM5 : Y.brk (fun q z => spatialLinks_mainI Y a σ₁ A η C e cA K q (Y.b₀ q.1.2 + z)) ≤
      5 * e * Y.FF := by
    have t2 : τ₂ * (Cp * Y.FF) = e * σ₁ ^ 2 / 4 * Y.FF := by rw [← mul_assoc, hτC]
    exact le_of_mul_le_mul_left (by linarith only [hmain, t1, t2, t3, t4, t5])
      (by positivity : (0 : ℝ) < σ₁ ^ 2 / 4)
  rw [div_lt_iff₀ hF] at hW ⊢
  rw [show Kr / C = e by rw [hCd]; field_simp] at hRv
  have h10 : ε * Y.FF = 10 * (e * Y.FF) := by rw [hed]; ring
  linarith only [hdec, hRv, hW, hCr, hM5, h10, mul_pos he hF]

end Links

end Anderson2D.Variation
