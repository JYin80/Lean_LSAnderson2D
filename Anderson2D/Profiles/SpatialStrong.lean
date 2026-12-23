module

public import Anderson2D.Profiles.SpatialProduct
public import Anderson2D.Profiles.EntropyLink

/-!
# Strong links of the spatial lower bound, (44.10) and (44.14)

The measures `ν` and `μ` on rows and pairs, the hypotheses of (44.7) along a sequence of steps,
the mass and window of `ν`, the small centroid and the reverse annulus bound (44.10), and the
scarcity of strong links (44.14).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

namespace FSData

open scoped Classical

variable (X : FSData)

/-- `𝓕 ν(sel) = [Σ_{j,i} G_j Q(R_j) W_{ji} 1_sel]` over rows `E_j > 0` (§44.1.2);
a selection independent of `i` gives the central marginal `𝓕 ν₀`. -/
def nu (sel : X.Ω × ℝ → ℝ → Site X.N → Site X.N → Prop) : ℝ :=
  X.brk fun q z => ∑ j, ∑ i,
    if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
      X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
        scatW (X.S q.1) j i
    else 0

/-- `𝓕 μ(sel) = [Σ_{j,i,l} G_j Q(R_j) α_j P_{ji} P_{jl} 1_sel]` over rows `E_j > 0`
(§44.1.2). -/
def mu (sel : X.Ω × ℝ → ℝ → Site X.N → Site X.N → Site X.N → Prop) : ℝ :=
  X.brk fun q z => ∑ j, ∑ i, ∑ l,
    if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
      X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
        scatAlpha (X.S q.1) j * scatP (X.S q.1) j i * scatP (X.S q.1) j l
    else 0

end FSData

/-- The hypotheses of (44.7) along a sequence of steps: the structural assumptions,
`𝓑 → ∞`, `ε_f → 0`, and eventually the ambient bounds, (44.2) and (44.3);
(44.4) as a ratio tending to zero; (44.5) eventually at `K_ap(a, A, δ, ξ)`. -/
structure SpatialHyp (c₀ CH : ℝ) (Kap : ℝ → ℝ → ℝ → ℝ → ℝ) (X : ℕ → FSData) : Prop where
  /-- Structural assumptions at every step. -/
  adm : ∀ j, (X j).Admissible
  /-- `𝓑 → ∞`. -/
  scale : Tendsto (fun j => (X j).Bp) atTop atTop
  /-- `ε_f → 0`. -/
  floor : Tendsto (fun j => (X j).εf) atTop (𝓝 0)
  /-- The ambient bounds, eventually. -/
  ambient : ∀ᶠ j in atTop, (X j).Ambient
  /-- (44.2), eventually. -/
  mass : ∀ᶠ j in atTop, (X j).Bp ^ (-(4 : ℝ)) ≤ (X j).FF ∧
    c₀ * (X j).FF ≤ (X j).brk fun q z =>
      fsBroadMass ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) c₀
  /-- (44.3), eventually, with `a_{ij} = max(h_{ij}, ε_f)`. -/
  loss : ∀ᶠ j in atTop,
    (X j).brk (fun q z => lossPmax (X j).εf⁻¹ ((X j).S q.1) ((X j).wt q z)) ≤ CH * (X j).FF
  /-- (44.4). -/
  annulus : ∀ a σ₀ A Af : ℝ, 0 < a → a < 1 → 0 < σ₀ → 1 ≤ A → 0 < Af →
    Tendsto (fun j => (X j).brk (fun q z => fsAnnulus ((X j).S q.1) ((X j).G q.2) (X j).beta
      ((X j).b₀ q.1.2 + z) (X j).h a σ₀ A Af (X j).εf) / (X j).FF) atTop (𝓝 0)
  /-- (44.5). -/
  crowd : ∀ a A δ ξ : ℝ, 0 < a → a < 1 → 1 ≤ A → 0 < δ → 0 < ξ → ∀ᶠ j in atTop,
    (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z)
      (X j).h a A δ (Kap a A δ ξ) (X j).D) ≤ ξ * (X j).FF

/-! ### The bracket of §44.1.1 [step:FS1] -/

section Bracket

private theorem sst_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem sst_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem sst_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem sst_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (sst_box_sub N)) (sst_cpt N).measure_lt_top

private theorem sst_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

variable {X : FSData}

private theorem sst_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem sst_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) :
    spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

private theorem sst_good_of {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) {M : ℝ}
    (hb : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ M) : spatialProduct_good X Φ :=
  ⟨hm, M, fun q z hz => abs_le.2 ⟨by linarith [(hb q z hz).1, (hb q z hz).2], (hb q z hz).2⟩⟩

/-- Interval integrability in the offset and integrability of the offset integral. -/
private theorem sst_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧
      Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sst_box_fin _).ne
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
      sst_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

private theorem sst_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hii, hHi⟩ := sst_good_int hA hZ hΨ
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

private theorem sst_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) :
    X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := sst_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := sst_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_add (i1 _) (i2 _)]
  rw [integral_add I1.integrableOn I2.integrableOn, mul_add]

private theorem sst_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem sst_brk_nonneg (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z) : 0 ≤ X.brk Φ := by
  unfold FSData.brk FSData.avg
  refine mul_nonneg (by positivity) (integral_nonneg fun q => ?_)
  exact intervalIntegral.integral_nonneg hZ fun z hz => h q z hz

/-- Integration of the centre first: if `∫_y Φ ≤ E(s)` at every (sample, time) and offset in
`[0, Z]`, then the bracket of `Φ` is at most `V⁻¹ Z ∫ E dκ` (the event is dropped). -/
private theorem sst_brk_y (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΦ : spatialProduct_good X Φ)
    (h0 : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z) {E : X.Ω × ℝ → ℝ} (hE : Integrable E X.κ)
    (hy : ∀ p z, z ∈ Set.Icc 0 X.Z → ∫ y in torusBox X.N, Φ (p, y) z ≤ E p) :
    X.brk Φ ≤ ((X.N : ℝ) ^ 2)⁻¹ * (X.Z * ∫ p, E p ∂X.κ) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sst_box_fin _).ne
  have hIoc : volume (Set.Ioc (0 : ℝ) X.Z) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) X.Z)) :=
    isFiniteMeasure_restrict.2 hIoc.ne
  obtain ⟨-, hHi⟩ := sst_good_int hA hZ hΦ
  obtain ⟨hm, B, hB⟩ := hΦ
  set μ := X.κ.prod (volume.restrict (torusBox X.N)) with hμ
  set Φ' : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z => if z ∈ Set.Icc 0 X.Z then Φ q z else 0
    with hΦ'
  have hm' : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ' w.1 w.2 :=
    Measurable.ite (measurable_snd measurableSet_Icc) hm measurable_const
  have hB' : ∀ q z, |Φ' q z| ≤ max B 0 := fun q z => by
    simp only [hΦ']
    split_ifs with hz
    · exact (hB q z hz).trans (le_max_left _ _)
    · simp
  have h0' : ∀ q z, 0 ≤ Φ' q z := fun q z => by
    simp only [hΦ']
    split_ifs with hz
    · exact h0 q z hz
    · exact le_rfl
  have heq : ∀ q, ∫ z in (0 : ℝ)..X.Z, Φ q z = ∫ z in Set.Ioc 0 X.Z, Φ' q z := fun q => by
    rw [intervalIntegral.integral_of_le hZ]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    simp only [hΦ', Set.Ioc_subset_Icc_self hz, ite_true]
  have hHi' : Integrable (fun q => ∫ z in Set.Ioc 0 X.Z, Φ' q z) μ := by
    have := hHi
    simp_rw [heq] at this
    exact this
  have hF : Integrable (Function.uncurry fun q z => Φ' q z)
      (μ.prod (volume.restrict (Set.Ioc 0 X.Z))) :=
    Integrable.of_bound hm'.aestronglyMeasurable (max B 0)
      (ae_of_all _ fun w => (Real.norm_eq_abs _).le.trans (hB' w.1 w.2))
  have hq : ∀ z, Integrable (fun q => Φ' q z) μ := fun z =>
    Integrable.of_bound (hm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (max B 0) (ae_of_all _ fun q => (Real.norm_eq_abs _).le.trans (hB' q z))
  unfold FSData.brk FSData.avg
  simp_rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ q in X.ev, (∫ z in Set.Ioc 0 X.Z, Φ' q z) ∂μ
      ≤ ∫ q, (∫ z in Set.Ioc 0 X.Z, Φ' q z) ∂μ :=
        setIntegral_le_integral hHi' (ae_of_all _ fun q =>
          setIntegral_nonneg measurableSet_Ioc fun z _ => h0' q z)
    _ = ∫ z in Set.Ioc 0 X.Z, ∫ q, Φ' q z ∂μ := integral_integral_swap hF
    _ ≤ ∫ z in Set.Ioc 0 X.Z, ∫ p, E p ∂X.κ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun q => h0' q z)
          (integrable_const _) (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => ?_)
        have hz' := Set.Ioc_subset_Icc_self hz
        dsimp only
        rw [hμ, integral_prod _ (hq z)]
        refine integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg fun y => h0' _ z) hE
          (ae_of_all _ fun p => ?_)
        refine le_trans (le_of_eq ?_) (hy p z hz')
        refine setIntegral_congr_fun (sst_box_meas _) fun y _ => ?_
        simp only [hΦ', hz', ite_true]
    _ = X.Z * ∫ p, E p ∂X.κ := by
        rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hZ, smul_eq_mul]

end Bracket

/-! ### Matrix entries and the profile of (44.1) [eq:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem sst_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem sst_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem sst_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem sst_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => sst_W_nonneg S i k

private theorem sst_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (sst_W_nonneg S i k) (sst_alpha_nonneg S i)

private theorem sst_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

/-- `W_{ik} = α_i P_{ik}`. -/
private theorem sst_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sst_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

end Entries

section Profile

private theorem sst_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem sst_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem sst_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (sst_psi_nonneg hβ b r)

private theorem sst_Q_pos {β : ℝ} (hβ : 0 < β) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < fsQ β b r := by
  unfold fsQ fsPsi
  simp only [hr, ↓reduceIte]
  positivity

private theorem sst_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem sst_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (sst_psi_meas β)

private theorem sst_W_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem sst_alpha_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i : Site N) : Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => sst_W_meas hS i k

private theorem sst_P_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => scatP (S p) i k :=
  (sst_W_meas hS i k).div (sst_alpha_meas hS i)

private theorem sst_d_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (j : Site N) : Measurable fun p => rowEn (scatW (S p)) (siteVec N) j := by
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ => (sst_W_meas hS j k).mul_const _

private theorem sst_E_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {c : α → ℝ} (hc : Measurable c) (β : ℝ) (j : Site N) :
    Measurable fun p => fsE (S p) β (c p) j := by
  unfold fsE
  exact Finset.measurable_sum _ fun k _ => (sst_P_meas hS j k).mul
    ((sst_Q_meas β).comp (hc.prodMk measurable_const))

private theorem sst_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem sst_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

/-- `r_{ab} ≤ N`. -/
private theorem sst_r_le {N : ℕ} [NeZero N] (a b : Site N) :
    ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

/-- `α_i E_i = Σ_k W_{ik} Q(r_{ik})`. -/
private theorem sst_alphaE {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) :
    scatAlpha S i * fsE S β b i = ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖ := by
  unfold fsE
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [sst_W_eq S i k]; ring

private theorem sst_E_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (b : ℝ) (i : Site N) : 0 ≤ fsE S β b i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (sst_P_nonneg S i k) (sst_Q_nonneg hβ b _)

/-- `E_i > 0` forces `α_i > 0`. -/
private theorem sst_alpha_pos {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} {β b : ℝ} {i : Site N}
    (hE : 0 < fsE S β b i) : 0 < scatAlpha S i := by
  rcases (sst_alpha_nonneg S i).eq_or_lt with h | h
  · exfalso
    have : fsE S β b i = 0 := by
      unfold fsE scatP
      simp [← h]
    linarith
  · exact h

end Profile

/-! ### The row radius of §44.1.1 [step:FS1] -/

section Radius

open scoped Classical

private theorem sst_gamma {β : ℝ} (hβ8 : β ≤ Real.log 2 / 8) : 1 ≤ 2 - β / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]
    linarith
  linarith

/-- `Q(2^j) ≤ Q(2^k)` for `j ≤ k`. -/
private theorem sst_Q_mono {β b : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) {j k : ℤ}
    (hjk : j ≤ k) : fsQ β b ((2 : ℝ) ^ j) ≤ fsQ β b ((2 : ℝ) ^ k) := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have hv : (1 : ℝ) ≤ 2 ^ (k - j) := one_le_zpow₀ one_le_two (by omega)
  have h := (fsQ_ratio (b := b) hβ hr hv).1
  rw [← zpow_add₀ two_ne_zero, sub_add_cancel] at h
  have h1 : 1 ≤ ((2 : ℝ) ^ (k - j)) ^ (2 - β / Real.log 2) :=
    Real.one_le_rpow hv (by linarith [sst_gamma hβ8])
  nlinarith [sst_Q_nonneg hβ.le b ((2 : ℝ) ^ j)]

/-- The dyadic levels below `E > 0` form a nonempty set bounded above. -/
private theorem sst_set_facts {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) :
    ({k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E}).Nonempty ∧
      BddAbove {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := by
  have hQ1 : 0 < fsQ β b 1 := sst_Q_pos hβ b one_pos
  have hγ := sst_gamma hβ8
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
      le_trans (mul_le_mul_of_nonneg_right hvv (sst_Q_nonneg hβ.le _ _)) h
    rw [div_lt_iff₀ hE] at hn2
    nlinarith [sst_Q_nonneg hβ.le b ((2 : ℝ) ^ (-(n : ℤ)))]
  · simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    have h := (fsQ_ratio (b := b) hβ one_pos hv).1
    rw [mul_one] at h
    have h3 : fsQ β b ((2 : ℝ) ^ (n : ℤ)) ≤ fsQ β b ((2 : ℝ) ^ k) := sst_Q_mono hβ hβ8 hlt.le
    rw [zpow_natCast] at h3
    rw [div_lt_iff₀ hQ1] at hn1
    nlinarith [mul_le_mul_of_nonneg_right hvv hQ1.le]

/-- For `E > 0`, `sup{k : Q(2^k) ≤ E} = k` exactly when `Q(2^k) ≤ E < Q(2^{k+1})`. -/
private theorem sst_radius_char {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) (k : ℤ) :
    sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} = k ↔
      (fsQ β b ((2 : ℝ) ^ k) ≤ E ∧ E < fsQ β b ((2 : ℝ) ^ (k + 1))) := by
  obtain ⟨hne, hbdd⟩ := sst_set_facts (b := b) hβ hβ8 hE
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
    have := sst_Q_mono (b := b) hβ hβ8 hlt
    linarith

/-- `w ↦ Q(R)` on `{E > 0}` (and `0` elsewhere) is measurable when `E` and `b` are. -/
private theorem sst_QR_meas {α : Type*} [MeasurableSpace α] {β : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) {e c : α → ℝ} (he : Measurable e) (hc : Measurable c) :
    Measurable fun w => if 0 < e w then
      fsQ β (c w) ((2 : ℝ) ^ sSup {k : ℤ | fsQ β (c w) ((2 : ℝ) ^ k) ≤ e w}) else 0 := by
  set K : α → ℤ := fun w => if 0 < e w then sSup {k : ℤ | fsQ β (c w) ((2 : ℝ) ^ k) ≤ e w}
    else 0 with hK
  have hQk : ∀ k : ℤ, Measurable fun w => fsQ β (c w) ((2 : ℝ) ^ k) := fun k =>
    (sst_Q_meas β).comp (hc.prodMk measurable_const)
  have hKm : Measurable K := by
    refine measurable_to_countable' fun k => ?_
    have : K ⁻¹' {k} = ({w | 0 < e w} ∩ ({w | fsQ β (c w) ((2 : ℝ) ^ k) ≤ e w} ∩
        {w | e w < fsQ β (c w) ((2 : ℝ) ^ (k + 1))})) ∪ ({w | e w ≤ 0} ∩ {_w | (0 : ℤ) = k}) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hK, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      by_cases hw : 0 < e w
      · simp only [hw, ite_true, true_and]
        rw [sst_radius_char hβ hβ8 hw k]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h, -⟩)
          · exact h
          · linarith
      · simp only [hw, ite_false, false_and, false_or]
        constructor
        · intro h; exact ⟨not_lt.1 hw, h⟩
        · intro h; exact h.2
    rw [this]
    refine MeasurableSet.union ((measurableSet_lt measurable_const he).inter
      ((measurableSet_le (hQk k) he).inter (measurableSet_lt he (hQk (k + 1)))))
      ((measurableSet_le he measurable_const).inter ?_)
    by_cases h0 : (0 : ℤ) = k
    · simp [h0]
    · simp [h0]
  have heq : (fun w => if 0 < e w then
      fsQ β (c w) ((2 : ℝ) ^ sSup {k : ℤ | fsQ β (c w) ((2 : ℝ) ^ k) ≤ e w}) else 0) =
      fun w => if 0 < e w then fsQ β (c w) ((2 : ℝ) ^ (K w)) else 0 := by
    funext w
    by_cases hw : 0 < e w
    · simp [hK, hw]
    · simp [hw]
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_const he) ?_ measurable_const
  exact (sst_Q_meas β).comp (hc.prodMk ((measurable_of_countable
    (fun k : ℤ => (2 : ℝ) ^ k)).comp hKm))

end Radius

/-! ### One step: the integrands of `𝓕` and `ν` -/

section OneStep

open scoped Classical

variable {X : FSData}

private theorem sst_Bp_pos (hAmb : X.Ambient) : 0 < X.Bp := by
  linarith [hAmb.D_ge, hAmb.D_le]

private theorem sst_Bp_eq (hAmb : X.Ambient) : X.Bp = Real.exp X.h := by
  rw [FSData.h, Real.exp_log (sst_Bp_pos hAmb)]

private theorem sst_beta_pos (hh : 12 ≤ X.h) : 0 < X.beta := by
  unfold FSData.beta
  exact div_pos one_pos (by linarith)

private theorem sst_beta8 (hh : 12 ≤ X.h) : X.beta ≤ Real.log 2 / 8 := by
  unfold FSData.beta
  have := Real.log_two_gt_d9
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

private theorem sst_beta_h (hh : 12 ≤ X.h) : X.beta * X.h = 1 := by
  unfold FSData.beta
  field_simp

private theorem sst_spread (hA : X.Admissible) (hAmb : X.Ambient) :
    IsSpreadKernel X.N 15 (2 ^ X.m) X.G := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  exact isSpreadKernel_gKer hAmb.scale hg

/-- `Q(r) ≤ N² β/2` for `r ≤ N`. -/
private theorem sst_Q_le {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) {N : ℕ} [NeZero N] (i k : Site N) :
    fsQ β b ‖siteVec N i - siteVec N k‖ ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsQ
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (sst_r_le i k) 2) (sst_psi_le hβ _ _)
    (sst_psi_nonneg hβ _ _) (by positivity)

/-- `0 ≤ α_i E_i ≤ |Λ| 4 N² β/2`. -/
private theorem sst_aE_bd {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) (i : Site N) :
    0 ≤ scatAlpha S i * fsE S β b i ∧
      scatAlpha S i * fsE S β b i ≤ Fintype.card (Site N) * (4 * ((N : ℝ) ^ 2 * (β / 2))) := by
  rw [sst_alphaE]
  exact sst_sum_bd _ (by positivity) fun k _ => sst_mul_bd ⟨sst_W_nonneg S i k, sst_W_le hS i k⟩
    ⟨sst_Q_nonneg hβ _ _, sst_Q_le hβ b i k⟩

/-- The integrand of `𝓕`: `Σ_i G_i α_i E_i`. -/
private theorem sst_ff_form (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) :
    wEnergy (X.S q.1) (X.wt q z) = ∑ i, X.G q.2 i *
      (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i) := by
  have hp : ∀ b r, profU X.psi b r = fsQ X.beta b r := fun b r => by
    unfold profU fsQ fsPsi FSData.psi
    split_ifs <;> simp
  simp only [wEnergy, FSData.wt, oneWeight, hp, sst_alphaE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem sst_FF_eq : X.FF = X.brk fun q z => ∑ i, X.G q.2 i *
    (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i) := by
  unfold FSData.FF
  simp only [sst_ff_form]

/-- The measurability of the data of a step in (sample, time, centre, offset). -/
private theorem sst_S_meas (hA : X.Admissible) (i k : Site X.N) :
    Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 i k :=
  (hA.meas i k).comp measurable_fst.fst

private theorem sst_b_meas (hA : X.Admissible) :
    Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.b₀ w.1.1.2 + w.2 :=
  (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd

private theorem sst_good_ff (hA : X.Admissible) (hG : IsSpreadKernel X.N 15 (2 ^ X.m) X.G)
    (hβ : 0 ≤ X.beta) :
    spatialProduct_good X (fun q z => ∑ i, X.G q.2 i *
      (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i)) := by
  refine sst_good_of (M := Fintype.card (Site X.N) * (15 / ((2 : ℝ) ^ X.m) ^ 2 *
    (Fintype.card (Site X.N) * (4 * ((X.N : ℝ) ^ 2 * (X.beta / 2)))))) ?_ fun q z _ => ?_
  · refine Finset.measurable_sum _ fun i _ => ((hG.meas i).comp measurable_fst.snd).mul ?_
    exact ((sst_alpha_meas (sst_S_meas hA) i)).mul
      (sst_E_meas (sst_S_meas hA) (sst_b_meas hA) _ i)
  · exact sst_sum_bd _ (by positivity) fun i _ => sst_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩
      (sst_aE_bd (hA.unitary q.1) hβ _ i)

/-- `ν ≥ 0`. -/
private theorem sst_nu_nonneg (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 ≤ X.beta)
    (sel : X.Ω × ℝ → ℝ → Site X.N → Site X.N → Prop) : 0 ≤ X.nu sel := by
  unfold FSData.nu
  refine sst_brk_nonneg hAmb.Z_pos.le fun q z _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg ((sst_spread hA hAmb).nonneg _ _) (sst_Q_nonneg hβ _ _))
      (sst_W_nonneg _ _ _)
  · exact le_rfl

/-- The row sum of the `ν` integrand for a selection independent of `i`. -/
private theorem sst_row_sum (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j : Site X.N) (P : Prop) :
    (∑ i, if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ P then
      X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
        scatW (X.S q.1) j i else 0) =
    if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ P then
      X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
        scatAlpha (X.S q.1) j else 0 := by
  split_ifs
  · rw [← Finset.mul_sum]
    rfl
  · simp

/-- §44.1.2: on one step with `γ ≤ 1/8`, the mass of `ν` lies in `[𝓕/5, 𝓕]`. -/
private theorem sst_nu_mass_one (hA : X.Admissible) (hAmb : X.Ambient) (hh : 12 ≤ X.h) :
    X.FF / 5 ≤ X.nu (fun _ _ _ _ => True) ∧ X.nu (fun _ _ _ _ => True) ≤ X.FF := by
  have hβ := sst_beta_pos hh
  have hβ8 := sst_beta8 hh
  have hG := sst_spread hA hAmb
  have hZ := hAmb.Z_pos.le
  set ΦF : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z => ∑ i, X.G q.2 i *
    (scatAlpha (X.S q.1) i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i) with hΦF
  set qR : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → Site X.N → ℝ := fun q z j =>
    if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j then
      fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) else 0
    with hqR
  have hν : X.nu (fun _ _ _ _ => True) = X.brk fun q z => ∑ j, X.G q.2 j * qR q z j *
      scatAlpha (X.S q.1) j := by
    unfold FSData.nu
    congr 1
    funext q z
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sst_row_sum]
    simp only [hqR, and_true]
    split_ifs <;> ring
  have hpt : ∀ q z j, 0 ≤ X.G q.2 j * qR q z j * scatAlpha (X.S q.1) j ∧
      X.G q.2 j * qR q z j * scatAlpha (X.S q.1) j ≤ X.G q.2 j *
        (scatAlpha (X.S q.1) j * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) ∧
      X.G q.2 j * (scatAlpha (X.S q.1) j * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) / 5 ≤
        X.G q.2 j * qR q z j * scatAlpha (X.S q.1) j := by
    intro q z j
    have hG0 := hG.nonneg q.2 j
    have hα := sst_alpha_nonneg (X.S q.1) j
    simp only [hqR]
    split_ifs with hE
    · obtain ⟨-, h1, h2, -⟩ := rowRadius_spec (X.S q.1) hβ hβ8 hE
      have hQ0 := sst_Q_nonneg hβ.le (X.b₀ q.1.2 + z)
        (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j)
      refine ⟨by positivity, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hG0 hα)
        nlinarith
      · have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hG0 hα)
        nlinarith
    · have hE0 : fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j = 0 :=
        le_antisymm (not_lt.1 hE) (sst_E_nonneg _ hβ.le _ _)
      simp [hE0]
  have hgF := sst_good_ff hA hG hβ.le
  have hQRm : ∀ j, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => qR w.1 w.2 j := fun j =>
    sst_QR_meas hβ hβ8 (sst_E_meas (sst_S_meas hA) (sst_b_meas hA) _ j) (sst_b_meas hA)
  obtain ⟨-, MF, hMF⟩ := hgF
  have hgν : spatialProduct_good X fun q z => ∑ j, X.G q.2 j * qR q z j *
      scatAlpha (X.S q.1) j := by
    refine sst_good_of (M := MF) ?_ fun q z hz => ⟨Finset.sum_nonneg fun j _ => (hpt q z j).1,
      ?_⟩
    · exact Finset.measurable_sum _ fun j _ => (((hG.meas j).comp measurable_fst.snd).mul
        (hQRm j)).mul (sst_alpha_meas (sst_S_meas hA) j)
    · refine le_trans (Finset.sum_le_sum fun j _ => (hpt q z j).2.1) ?_
      exact (le_abs_self _).trans (hMF q z hz)
  have hgF' := sst_good_ff hA hG hβ.le
  refine ⟨?_, ?_⟩
  · rw [hν, sst_FF_eq, div_eq_mul_inv, mul_comm, ← sst_brk_smul]
    refine sst_brk_mono hA hZ hgν fun q z _ => ⟨?_, ?_⟩
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (hG.nonneg _ _)
        (sst_aE_bd (hA.unitary q.1) hβ.le _ i).1)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by linarith [(hpt q z j).2.2]
  · rw [hν, sst_FF_eq]
    exact sst_brk_mono hA hZ hgF' fun q z _ => ⟨Finset.sum_nonneg fun j _ => (hpt q z j).1,
      Finset.sum_le_sum fun j _ => (hpt q z j).2.1⟩

end OneStep

/-! ### The kernels of (42.1) [eq:Y1] and (42.13) [eq:SG5] and the test -/

section Kernel

/-- A bounded measurable function times a continuous one is integrable on the box. -/
private theorem sst_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (sst_intOn_bdd (sst_box_fin N) hψ hB) hu.continuousOn
    (sst_box_meas N) (sst_cpt N) (sst_box_sub N)

private theorem sst_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (torusBox N ×ˢ torusBox N)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF

private theorem sst_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
private theorem sst_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := sst_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem sst_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (sst_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem sst_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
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
  exact continuous_parametric_integral_of_continuous hf (sst_cpt N)

private theorem sst_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact sst_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine sst_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      sst_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem sst_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (sst_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem sst_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (sst_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

/-- `P_n` has mass one in its first variable. -/
private theorem sst_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [sst_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)]
    · simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact ih z
    · have hc : Continuous (Function.uncurry fun x y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
        (sst_lam_cont N hR).mul ((sst_kerP_cont1 N n z).comp continuous_snd)
      exact (hc.continuousOn.integrableOn_compact ((sst_cpt N).prod (sst_cpt N))).mono_set
        (Set.prod_mono (sst_box_sub N) (sst_box_sub N))

end Kernel

section GKer

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem sst_g_abs (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
private theorem sst_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((sst_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `0 ≤ G_{n,y}(x) ≤ ‖g‖_∞`. -/
private theorem sst_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (sst_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (sst_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((sst_kerP_cont1 N n x).continuousOn.integrableOn_compact (sst_cpt N)).mono_set
        (sst_box_sub N)
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (sst_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) (fun z => sst_g_abs hg _)
            (sst_kerP_cont1 N n x)) (Integrable.const_mul hPi _) (sst_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (sst_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, sst_kerP_left, mul_one]

private theorem sst_G_abs (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    |gKer N n g y x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (sst_G_bound hg n y x).1]; exact (sst_G_bound hg n y x).2

private theorem sst_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  sst_int1 N (ψ := fun x => gKer N n g y x)
    ((sst_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => sst_G_abs hg n y x) hu

/-- `|∫_x G_{n,y}(x) u(x) dx| ≤ ‖g‖_∞ ∫_x |u|` for continuous `u`, in the form
`∫_x G_{n,y}(x) u(x) dx ≤ ‖g‖_∞ ∫_x u` for `u ≥ 0`. -/
private theorem sst_G_le (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x) :
    ∫ x in torusBox N, gKer N n g y x * u x ≤ C₀ / L ^ 2 * ∫ x in torusBox N, u x := by
  rw [← integral_const_mul]
  have hui : IntegrableOn u (torusBox N) :=
    (hu.continuousOn.integrableOn_compact (sst_cpt N)).mono_set (sst_box_sub N)
  exact setIntegral_mono_on (sst_G_int hg n y hu) (hui.const_mul _) (sst_box_meas N)
    fun x _ => mul_le_mul_of_nonneg_right (sst_G_bound hg n y x).2 (hu0 x)

end GKer
private theorem sst_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := sst_chordVec_cont N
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

private theorem sst_vecYsq_cont {X ι F : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Matrix ι ι ℂ) {f : X → ι → F}
    (hf : ∀ l, Continuous fun x => f x l) (i k : ι) :
    Continuous fun x => vecYsq S (f x) i k := by
  unfold vecYsq vecY
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

section TestAt

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

private theorem sst_tA_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (hΦ : ∀ f, 0 ≤ Φ f) : 0 ≤ testAt N n g y Φ :=
  setIntegral_nonneg (sst_box_meas N) fun x _ => mul_nonneg (sst_G_bound hg n y x).1 (hΦ _)

private theorem sst_tA_const_mul (n : ℕ) (y : ℝ × ℝ) (c : ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) :
    testAt N n g y (fun f => c * Φ f) = c * testAt N n g y Φ := by
  unfold testAt
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem sst_tA_sum (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {α : Type*}
    (s : Finset α) (Φ : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hc : ∀ a ∈ s, Continuous fun x => Φ a (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => ∑ a ∈ s, Φ a f) = ∑ a ∈ s, testAt N n g y (Φ a) := by
  unfold testAt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun a ha => sst_G_int hg n y (hc a ha)

private theorem sst_tA_mono (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (h0 : ∀ f, 0 ≤ Φ f) (h : ∀ f, Φ f ≤ Ψ f)
    (hc : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  unfold testAt
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (sst_G_bound hg n y x).1 (h0 _)) (sst_G_int hg n y hc)
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (h _) (sst_G_bound hg n y x).1)

end TestAt


/-! ### The entries `Y_{ik}` of the test, §44.1.1 [step:FS1] -/

section Entries2

open ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal: `Σ_l S_il conj(S_kl) = δ_ik`. -/
private theorem sst_unitary_row_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    ∑ l, S i l * conj (S k l) = if i = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The columns of a unitary matrix are orthonormal: `Σ_k conj(S_kl) S_km = δ_lm`. -/
private theorem sst_unitary_col_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (l m : ι) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- For unitary `S`, `Y_ik = Σ_l S_il conj(S_kl) (X_l − X_i)`, in real and imaginary parts. -/
private theorem sst_vecY_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) (i k : ι) :
    vecY S X i k = (∑ l, (S i l * conj (S k l)).re • (X l - X i),
      ∑ l, (S i l * conj (S k l)).im • (X l - X i)) := by
  have h := sst_unitary_row_sum hS i k
  have hre : ∑ l, (S i l * conj (S k l)).re = if i = k then 1 else 0 := by
    rw [← Complex.re_sum, h]; split_ifs <;> simp
  have him : ∑ l, (S i l * conj (S k l)).im = 0 := by
    rw [← Complex.im_sum, h]; split_ifs <;> simp
  simp only [vecY, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hre, him, zero_smul,
    sub_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- The squared norm of a real combination as a double sum of inner products. -/
private theorem sst_norm_sum_smul_sq (a : ι → ℝ) (w : ι → F) :
    ‖∑ l, a l • w l‖ ^ 2 = ∑ l, ∑ m, a l * a m * inner ℝ (w l) (w m) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- `Σ_k Re(c_kl conj c_km) = |S_il|² δ_lm` for `c_kl = S_il conj(S_kl)` and unitary `S`. -/
private theorem sst_unitary_gram {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i l m : ι) :
    ∑ k, ((S i l * conj (S k l)).re * (S i m * conj (S k m)).re +
      (S i l * conj (S k l)).im * (S i m * conj (S k m)).im) =
      if l = m then ‖S i l‖ ^ 2 else 0 := by
  have hk : ∀ k, (S i l * conj (S k l)).re * (S i m * conj (S k m)).re +
      (S i l * conj (S k l)).im * (S i m * conj (S k m)).im =
      (S i l * conj (S i m) * (conj (S k l) * S k m)).re := by
    intro k
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Complex.re_sum, ← Finset.mul_sum,
    sst_unitary_col_sum hS]
  split_ifs with h
  · subst h
    rw [mul_one, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  · simp

/-- For unitary `S`, `Σ_k |Y_ik|² = Σ_l |S_il|² ‖X_l − X_i‖²`. -/
private theorem sst_sum_vecYsq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) (i : ι) :
    ∑ k, vecYsq S X i k = ∑ l, ‖S i l‖ ^ 2 * ‖X l - X i‖ ^ 2 := by
  simp only [vecYsq, sst_vecY_eq hS, sst_norm_sum_smul_sq, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  have hm : ∀ m, ∑ k, ((S i l * conj (S k l)).re * (S i m * conj (S k m)).re *
      inner ℝ (X l - X i) (X m - X i) + (S i l * conj (S k l)).im *
      (S i m * conj (S k m)).im * inner ℝ (X l - X i) (X m - X i)) =
      (if l = m then ‖S i l‖ ^ 2 else 0) * inner ℝ (X l - X i) (X m - X i) := by
    intro m
    rw [← sst_unitary_gram hS i l m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [hm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    real_inner_self_eq_norm_sq]

/-- `D_i = Σ_l W_il (X_l − X_i)` for unitary `S`. -/
private theorem sst_vecD_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) (i : ι) :
    vecD S X i = ∑ l, scatW S i l • (X l - X i) := by
  rw [vecD, sst_vecY_eq hS]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : i = l
  · subst h; simp
  · rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
    simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h]


/-- `Σ_l |S_{il}|² = 1` for unitary `S`. -/
private theorem sst_row_norm {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ l, ‖S i l‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

private theorem sst_vecYsq_nonneg (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) :
    0 ≤ vecYsq S X i k := by
  unfold vecYsq
  positivity

/-- `|Y_{ik}|² ≤ 4c²` for data of norm at most `c`. -/
private theorem sst_Y2_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {X : ι → F} {c : ℝ}
    (hX : ∀ l, ‖X l‖ ≤ c) (i k : ι) : vecYsq S X i k ≤ 4 * c ^ 2 := by
  have hd : ∀ l, ‖X l - X i‖ ^ 2 ≤ (2 * c) ^ 2 := fun l =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hX l, hX i])) 2
  calc vecYsq S X i k ≤ ∑ k', vecYsq S X i k' :=
        Finset.single_le_sum (fun k' _ => sst_vecYsq_nonneg S X i k') (Finset.mem_univ k)
    _ = ∑ l, ‖S i l‖ ^ 2 * ‖X l - X i‖ ^ 2 := sst_sum_vecYsq hS X i
    _ ≤ ∑ l, ‖S i l‖ ^ 2 * (2 * c) ^ 2 :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hd l) (sq_nonneg _)
    _ = 4 * c ^ 2 := by rw [← Finset.sum_mul, sst_row_norm hS]; ring

/-- `|D_i|² ≤ (2cα_i)²` for data of norm at most `c`. -/
private theorem sst_Y2_diag {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {X : ι → F} {c : ℝ}
    (hX : ∀ l, ‖X l‖ ≤ c) (i : ι) : vecYsq S X i i ≤ (2 * c * scatAlpha S i) ^ 2 := by
  have h2 : (vecY S X i i).2 = 0 := by
    rw [sst_vecY_eq hS]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_im, zero_smul]
  have h1 : (vecY S X i i).1 = vecD S X i := rfl
  have hD : ‖vecD S X i‖ ≤ 2 * c * scatAlpha S i := by
    rw [sst_vecD_eq hS]
    refine (norm_sum_le _ _).trans ?_
    unfold scatAlpha
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (sst_W_nonneg S i l)]
    have : ‖X l - X i‖ ≤ 2 * c := (norm_sub_le _ _).trans (by linarith [hX l, hX i])
    nlinarith [sst_W_nonneg S i l]
  unfold vecYsq
  rw [h2, h1, norm_zero]
  have := norm_nonneg (vecD S X i)
  nlinarith

end Entries2

/-! ### One step: the window, the energy bracket and the reverse annulus -/

section WindowStep

open scoped Classical

variable {X : FSData}

/-- An upper bound of `ν` by the bracket of a good integrand. -/
private theorem sst_nu_le (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 ≤ X.beta)
    (sel : X.Ω × ℝ → ℝ → Site X.N → Site X.N → Prop) {Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → (∑ j, ∑ i,
      if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ sel q.1 z j i then
        X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
          scatW (X.S q.1) j i
      else 0) ≤ Ψ q z) : X.nu sel ≤ X.brk Ψ := by
  unfold FSData.nu
  refine sst_brk_mono hA hAmb.Z_pos.le hΨ fun q z hz => ⟨Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => ?_, h q z hz⟩
  split_ifs
  · exact mul_nonneg (mul_nonneg ((sst_spread hA hAmb).nonneg _ _) (sst_Q_nonneg hβ _ _))
      (sst_W_nonneg _ _ _)
  · exact le_rfl

/-- The form of `sst_nu_le` for a selection independent of `i` (the central marginal). -/
private theorem sst_nu0_le (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 ≤ X.beta)
    (P : X.Ω × ℝ → ℝ → Site X.N → Prop) {Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → (∑ j,
      if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ P q.1 z j then
        X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
          scatAlpha (X.S q.1) j
      else 0) ≤ Ψ q z) : X.nu (fun p z j _ => P p z j) ≤ X.brk Ψ :=
  sst_nu_le hA hAmb hβ _ hΨ fun q z hz => by
    simp only [sst_row_sum]
    exact h q z hz

/-- `α_j R² q_j(R) ≤ d_j` for `R > 0`. -/
private theorem sst_qR_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {R : ℝ}
    (hR : 0 < R) (j : Site N) :
    scatAlpha S j * R ^ 2 * rowQR (scatW S) R j ≤ rowEn (scatW S) (siteVec N) j := by
  unfold rowQR rowEn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hP : wP (scatW S) j k = scatP S j k := rfl
  rw [hP, show scatAlpha S j * R ^ 2 * (scatP S j k *
      min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2)) =
    scatAlpha S j * scatP S j k * (min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2) * R ^ 2) by
      ring, ← sst_W_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sst_W_nonneg S j k)
  calc min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2) * R ^ 2
      ≤ ‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ‖siteVec N j - siteVec N k‖ ^ 2 := by field_simp

/-- `0 ≤ d_j ≤ |Λ| 4 N²`. -/
private theorem sst_d_bd {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (j : Site N) :
    0 ≤ rowEn (scatW S) (siteVec N) j ∧
      rowEn (scatW S) (siteVec N) j ≤ Fintype.card (Site N) * (4 * (N : ℝ) ^ 2) := by
  unfold rowEn
  refine sst_sum_bd _ (by positivity) fun k _ => sst_mul_bd ⟨sst_W_nonneg S j k, sst_W_le hS j k⟩
    ⟨sq_nonneg _, ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (sst_r_le j k) 2

/-- The energy integrand `Σ_j G_j d_j` is good and its bracket is at most `Z 𝓑`. -/
private theorem sst_energy (hA : X.Admissible) (hAmb : X.Ambient) :
    spatialProduct_good X (fun q _ => ∑ j, X.G q.2 j * rowEn (scatW (X.S q.1)) (siteVec X.N) j) ∧
      X.brk (fun q _ => ∑ j, X.G q.2 j * rowEn (scatW (X.S q.1)) (siteVec X.N) j) ≤
        X.Z * X.Bp := by
  have hG := sst_spread hA hAmb
  have hZ := hAmb.Z_pos.le
  have := hA.fin
  have hgood : spatialProduct_good X (fun q _ => ∑ j, X.G q.2 j *
      rowEn (scatW (X.S q.1)) (siteVec X.N) j) := by
    refine sst_good_of (M := Fintype.card (Site X.N) * (15 / ((2 : ℝ) ^ X.m) ^ 2 *
      (Fintype.card (Site X.N) * (4 * (X.N : ℝ) ^ 2)))) ?_ fun q z _ => ?_
    · exact Finset.measurable_sum _ fun j _ => ((hG.meas j).comp measurable_fst.snd).mul
        ((sst_d_meas hA.meas j).comp measurable_fst.fst)
    · exact sst_sum_bd _ (by positivity) fun j _ => sst_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩
        (sst_d_bd (hA.unitary q.1) j)
  refine ⟨hgood, ?_⟩
  have hE : Integrable (fun p => ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k) X.κ := by
    refine Integrable.of_bound (Finset.measurable_sum _ fun k _ =>
      sst_d_meas hA.meas k).aestronglyMeasurable (Fintype.card (Site X.N) *
        (Fintype.card (Site X.N) * (4 * (X.N : ℝ) ^ 2))) (ae_of_all _ fun p => ?_)
    have h := sst_sum_bd Finset.univ (by positivity) fun k _ => sst_d_bd (hA.unitary p) k
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hy : ∀ p z, z ∈ Set.Icc 0 X.Z → ∫ y in torusBox X.N, (fun q (_ : ℝ) => ∑ j, X.G q.2 j *
      rowEn (scatW (X.S q.1)) (siteVec X.N) j) (p, y) z ≤
      ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k := by
    intro p z _
    dsimp only
    have hi : ∀ j, IntegrableOn (fun y => X.G y j * rowEn (scatW (X.S p)) (siteVec X.N) j)
        (torusBox X.N) := fun j =>
      sst_intOn_bdd (sst_box_fin X.N) ((hG.meas j).mul_const _) fun y => by
        rw [abs_of_nonneg (mul_nonneg (hG.nonneg _ _) (sst_d_bd (hA.unitary p) j).1)]
        exact mul_le_mul_of_nonneg_right (hG.le _ _) (sst_d_bd (hA.unitary p) j).1
    rw [integral_finsetSum _ fun j _ => hi j]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [integral_mul_const, hG.mass, one_mul]
  refine (sst_brk_y hA hZ hgood (fun q z _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hG.nonneg _ _) (sst_d_bd (hA.unitary q.1) j).1) hE hy).trans ?_
  calc ((X.N : ℝ) ^ 2)⁻¹ * (X.Z * ∫ p, ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k ∂X.κ)
      = X.Z * (((X.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k ∂X.κ) := by
        ring
    _ ≤ X.Z * X.Bp := mul_le_mul_of_nonneg_left hAmb.energy hZ

/-- The constant `σ₀(a)² p(a)` of `broad_annulus`. -/
private theorem sst_cA_pos {a : ℝ} (ha : 0 < a) :
    0 < ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 * (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^
      (-(17 : ℝ) / 16)) := by
  positivity

/-- §44.1.2 on one step: the `ν₀`-mass of the `a`-broad centres outside the window `12h²` is
at most `β/(2σ₀²p) 𝓑⁻¹² Z 𝓑`. -/
private theorem sst_window_one (hA : X.Admissible) (hAmb : X.Ambient) (hh : 12 ≤ X.h)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    X.nu (fun p z j' _ => IsBroad (X.S p) X.beta (X.b₀ p.2 + z) a j' ∧
      12 * X.h ^ 2 < |Real.logb 2 (rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j') -
        (X.b₀ p.2 + z)|) ≤
      X.beta / 2 / (((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 * (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^
        (-(17 : ℝ) / 16))) * Real.exp (-(12 * X.h)) * (X.Z * X.Bp) := by
  have hβ := sst_beta_pos hh
  have hβ8 := sst_beta8 hh
  have hG := sst_spread hA hAmb
  set c := ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 * (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^
    (-(17 : ℝ) / 16)) with hc
  have hc0 : 0 < c := sst_cA_pos ha
  set K := X.beta / 2 / c * Real.exp (-(12 * X.h)) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨hgE, hbE⟩ := sst_energy hA hAmb
  have hgK := sst_good_smul K hgE
  refine (sst_nu0_le hA hAmb hβ.le _ hgK fun q z _ => ?_).trans ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hG0 := hG.nonneg q.2 j
    split_ifs with hcond
    · obtain ⟨hE, hbr, hwin⟩ := hcond
      have hR := (rowRadius_spec (X.S q.1) hβ hβ8 hE).1
      have hq : c ≤ _ := (broad_annulus (X.S q.1) hβ hβ8 ha ha1 hbr).2
      set R := rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j with hRdef
      have hqd := sst_qR_le (X.S q.1) hR j
      have hα := sst_alpha_nonneg (X.S q.1) j
      have hpsi : fsPsi X.beta (X.b₀ q.1.2 + z) R ≤ X.beta / 2 * Real.exp (-(12 * X.h)) := by
        unfold fsPsi
        simp only [hR, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : X.beta * (12 * X.h ^ 2) = 12 * X.h := by
          rw [show X.beta * (12 * X.h ^ 2) = 12 * X.h * (X.beta * X.h) by ring, sst_beta_h hh,
            mul_one]
        have h2 := mul_le_mul_of_nonneg_left hwin.le hβ.le
        linarith
      have hαR : scatAlpha (X.S q.1) j * R ^ 2 ≤ rowEn (scatW (X.S q.1)) (siteVec X.N) j / c := by
        rw [le_div_iff₀ hc0]
        have := mul_le_mul_of_nonneg_left hq (mul_nonneg hα (sq_nonneg R))
        linarith
      have hpsi0 := sst_psi_nonneg hβ.le (X.b₀ q.1.2 + z) R
      calc X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) R * scatAlpha (X.S q.1) j
          = X.G q.2 j * fsPsi X.beta (X.b₀ q.1.2 + z) R * (scatAlpha (X.S q.1) j * R ^ 2) := by
            unfold fsQ; ring
        _ ≤ X.G q.2 j * (X.beta / 2 * Real.exp (-(12 * X.h))) *
            (rowEn (scatW (X.S q.1)) (siteVec X.N) j / c) := by
            gcongr
        _ = K * (X.G q.2 j * rowEn (scatW (X.S q.1)) (siteVec X.N) j) := by
            rw [hK]; field_simp
    · exact mul_nonneg hK0 (mul_nonneg hG0 (sst_d_bd (hA.unitary q.1) j).1)
  · rw [sst_brk_smul]
    exact mul_le_mul_of_nonneg_left hbE hK0

/-- `R ≤ R_m e^{−h²/2}` for a dyadic radius in the window `16h²` (`h ≥ 17`). -/
private theorem sst_R_small (hAmb : X.Ambient) (hh : 17 ≤ X.h) {p : X.Ω × ℝ} {z : ℝ}
    (hz : z ∈ Set.Icc 0 X.Z) {R : ℝ} (hR : 0 < R)
    (hw : |Real.logb 2 R - (X.b₀ p.2 + z)| ≤ 16 * X.h ^ 2) :
    R ≤ 2 ^ X.m * Real.exp (-(X.h ^ 2 / 2)) := by
  obtain ⟨-, hw2⟩ := hAmb.window p.2 z hz.1 hz.2
  have hL : Real.logb 2 R ≤ X.m - X.h ^ 3 + 16 * X.h ^ 2 := by linarith [(abs_le.1 hw).2]
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have hlog : Real.log R = Real.logb 2 R * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hl2'.ne']
  have h2m : (2 : ℝ) ^ X.m = Real.exp (X.m * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h2m, ← Real.exp_add, ← Real.exp_log hR, Real.exp_le_exp, hlog]
  have h3 : X.h ^ 2 ≤ X.h ^ 3 - 16 * X.h ^ 2 := by nlinarith [sq_nonneg X.h]
  have h4 : X.h ^ 2 / 2 ≤ (X.h ^ 3 - 16 * X.h ^ 2) * Real.log 2 := by nlinarith [sq_nonneg X.h]
  nlinarith

/-- (44.10), second line, on one step: for `h ≥ 17` and `log A ≤ h`, the `ν`-mass of the
annular pairs with `E_i > C Q(R_j)` is at most `16 𝓕/C`. -/
private theorem sst_reverse_one (hA : X.Admissible) (hAmb : X.Ambient) (hh : 17 ≤ X.h)
    {a σ₀ A C : ℝ} (hAh : Real.log A ≤ X.h) (hA1 : 1 ≤ A) (hC : 0 < C) :
    X.nu (fun p z j' i =>
      IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a X.h j' ∧
      σ₀ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ≤ ‖siteVec X.N j' - siteVec X.N i‖ ∧
      ‖siteVec X.N j' - siteVec X.N i‖ ≤ A * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' ∧
      C * fsQ X.beta (X.b₀ p.2 + z) (rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j') <
        fsE (X.S p) X.beta (X.b₀ p.2 + z) i) ≤ 16 / C * X.FF := by
  have hh12 : 12 ≤ X.h := by linarith
  have hβ := sst_beta_pos hh12
  have hβ8 := sst_beta8 hh12
  have hG := sst_spread hA hAmb
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hgF := sst_good_smul (16 / C) (sst_good_ff hA hG hβ.le)
  rw [sst_FF_eq, ← sst_brk_smul]
  refine sst_nu_le hA hAmb hβ.le _ hgF fun q z hz => ?_
  have hsym := hA.symm q.1
  have hterm : ∀ j i, 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j →
      IsWindowRow (X.S q.1) X.beta (X.b₀ q.1.2 + z) a X.h j →
      ‖siteVec X.N j - siteVec X.N i‖ ≤ A * rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j →
      C * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) <
        fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i →
      X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
        scatW (X.S q.1) j i ≤
      16 / C * (X.G q.2 i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i * scatW (X.S q.1) j i) := by
    intro j i hE hwin hrA hCE
    have hGi := hG.nonneg q.2 i
    have hW := sst_W_nonneg (X.S q.1) j i
    obtain ⟨hR, -⟩ := rowRadius_spec (X.S q.1) hβ hβ8 hE
    set R := rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j
    have hRs := sst_R_small hAmb hh hz hR hwin.2
    have hAe : A * Real.exp (-(X.h ^ 2 / 2)) ≤ 1 := by
      have hA0 : 0 < A := by linarith
      rw [← Real.exp_log hA0, ← Real.exp_add, Real.exp_le_one_iff]
      nlinarith
    have hr2 : ‖siteVec X.N j - siteVec X.N i‖ / 2 ^ X.m ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc ‖siteVec X.N j - siteVec X.N i‖ ≤ A * R := hrA
        _ ≤ A * (2 ^ X.m * Real.exp (-(X.h ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hRs (by linarith)
        _ = 2 ^ X.m * (A * Real.exp (-(X.h ^ 2 / 2))) := by ring
        _ ≤ 2 ^ X.m * 1 := mul_le_mul_of_nonneg_left hAe (by positivity)
        _ = 2 ^ X.m := mul_one _
    have hH : X.G q.2 j ≤ 16 * X.G q.2 i := by
      have h := gKer_harnack (m := X.m) hg q.2 j i
      have h16 : (1 + ‖siteVec X.N j - siteVec X.N i‖ / 2 ^ X.m) ^ 4 ≤ 16 := by
        have h0 : 0 ≤ ‖siteVec X.N j - siteVec X.N i‖ / 2 ^ X.m := by positivity
        calc (1 + ‖siteVec X.N j - siteVec X.N i‖ / 2 ^ X.m) ^ 4 ≤ (1 + 1) ^ 4 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = 16 := by norm_num
      exact h.trans (mul_le_mul_of_nonneg_right h16 hGi)
    have hQ : fsQ X.beta (X.b₀ q.1.2 + z) R ≤ fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i / C := by
      rw [le_div_iff₀ hC]; linarith
    have hQ0 := sst_Q_nonneg hβ.le (X.b₀ q.1.2 + z) R
    calc X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) R * scatW (X.S q.1) j i
        ≤ (16 * X.G q.2 i) * (fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i / C) *
            scatW (X.S q.1) j i := by gcongr
      _ = 16 / C * (X.G q.2 i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i *
            scatW (X.S q.1) j i) := by ring
  calc (∑ j, ∑ i, _) ≤ ∑ j, ∑ i, 16 / C * (X.G q.2 i * fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i *
        scatW (X.S q.1) j i) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        split_ifs with hcond
        · exact hterm j i hcond.1 hcond.2.1 hcond.2.2.2.1 hcond.2.2.2.2
        · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hG.nonneg _ _)
            (sst_E_nonneg _ hβ.le _ _)) (sst_W_nonneg _ _ _))
    _ = 16 / C * ∑ i, X.G q.2 i * (scatAlpha (X.S q.1) i *
        fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) i) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold scatAlpha
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [sst_W_symm hsym j i]
        ring

end WindowStep

/-! ### One step: the centroid term of (44.10) [eq:FS9] -/

section CentroidStep

open scoped Classical

private theorem sst_vecYsq_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k) (R : ℝ)
    (i k : Site N) :
    Measurable fun v : α × (ℝ × ℝ) => vecYsq (S v.1) (sphereTest N R v.2) i k := by
  have h1 : ∀ l, Measurable fun v : α × (ℝ × ℝ) => sphereTest N R v.2 l := fun l =>
    (sst_test_cont N R l).measurable.comp measurable_snd
  have h2 : ∀ a b, Measurable fun v : α × (ℝ × ℝ) => S v.1 a b := fun a b =>
    (hS a b).comp measurable_fst
  unfold vecYsq vecY
  fun_prop

private theorem sst_tA_meas {α : Type*} [MeasurableSpace α] {N : ℕ} {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) {F : α → (ℝ × ℝ) → ℝ}
    (hF : Measurable fun v : α × (ℝ × ℝ) => F v.1 v.2) :
    Measurable fun v : α × (ℝ × ℝ) => ∫ x in torusBox N, gKer N n g v.2 x * F v.1 x := by
  have hH : Measurable fun w : (α × (ℝ × ℝ)) × (ℝ × ℝ) => gKer N n g w.1.2 w.2 * F w.1.1 w.2 :=
    ((sst_G_meas hg n).comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hF.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

section TestBound

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

/-- `X'_{m,y}`-tests of a bounded nonnegative function are at most `‖g‖_∞ |box| B`. -/
private theorem sst_tA_le (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {B : ℝ}
    (h0 : ∀ x, 0 ≤ Φ (sphereTest N (2 ^ n) x)) (hB : ∀ x, Φ (sphereTest N (2 ^ n) x) ≤ B) :
    testAt N n g y Φ ≤ C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  unfold testAt
  calc ∫ x in torusBox N, gKer N n g y x * Φ (sphereTest N (2 ^ n) x)
      ≤ ∫ x in torusBox N, gKer N n g y x * (fun _ => B) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sst_G_bound hg n y x).1 (h0 _))
          (sst_G_int hg n y continuous_const)
          (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (hB _) (sst_G_bound hg n y x).1)
    _ ≤ C₀ / L ^ 2 * ∫ x in torusBox N, (fun _ => B) x :=
        sst_G_le hg n y continuous_const fun _ => hB0
    _ = C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by
        rw [setIntegral_const, smul_eq_mul]

end TestBound

private theorem sst_psi_cont (β c r : ℝ) : Continuous fun z => fsPsi β (c + z) r := by
  unfold fsPsi
  split_ifs
  · fun_prop
  · exact continuous_const

private theorem sst_P_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (i k : ι) :
    scatP S i k ≤ 1 := by
  unfold scatP
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun l _ => sst_W_nonneg S i l)
    (Finset.mem_univ k)) (sst_alpha_nonneg S i)

private theorem sst_alpha_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : scatAlpha S i ≤ Fintype.card ι * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => sst_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

private theorem sst_wH_bd {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ wH (scatW S) i k ∧ wH (scatW S) i k ≤ 1 := by
  have hq : 0 ≤ wQ (scatW S) i k := by
    unfold wQ wAlpha
    exact div_nonneg (sst_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
      sst_W_nonneg S i l) (Finset.sum_nonneg fun l _ => sst_W_nonneg S k l))
  unfold wH
  exact ⟨div_nonneg hq (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

variable {X : FSData}

private theorem sst_chi_bd (p : X.Ω × ℝ) (i : Site X.N) : 0 ≤ X.chi p i ∧ X.chi p i ≤ 1 := by
  unfold FSData.chi
  split_ifs <;> norm_num

private theorem sst_chi_meas (hA : X.Admissible) (i : Site X.N) :
    Measurable fun p : X.Ω × ℝ => X.chi p i := by
  unfold FSData.chi
  refine Measurable.ite (measurableSet_le ?_ ((sst_d_meas hA.meas i).div
    (sst_alpha_meas hA.meas i))) measurable_const measurable_const
  have hb := hA.b₀_meas
  fun_prop

private theorem sst_wH_meas (hA : X.Admissible) (i k : Site X.N) :
    Measurable fun p : X.Ω × ℝ => wH (scatW (X.S p)) i k := by
  have hW : ∀ a b, Measurable fun p : X.Ω × ℝ => scatW (X.S p) a b := sst_W_meas hA.meas
  unfold wH wQ wAlpha
  fun_prop

/-- The integrand `X'_{m,y}`-test of `𝒵` is measurable, nonnegative and bounded. -/
private theorem sst_Zint (hA : X.Admissible) :
    Integrable (fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)))
      (X.κ.prod (volume.restrict (torusBox X.N))) ∧
    ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sst_box_fin _).ne
  set c := |sphereC X.N (2 ^ X.m)|
  set n := (Fintype.card (Site X.N) : ℝ) with hn'
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hX : ∀ x l, ‖sphereTest X.N (2 ^ X.m) x l‖ ≤ c := fun x l =>
    (sphere_norm_stereo _ _ _ _).le
  set BV := n * (4 * c ^ 2 * (n * 4)) + n * (n * (1 * 1 * (4 * c ^ 2))) +
    n * (n * (n * (1 * (n * 4) * 1 * 1 * (4 * c ^ 2)))) with hBV
  have hfs : ∀ (p : X.Ω × ℝ) (x : ℝ × ℝ),
      0 ≤ fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ∧
      fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ≤ BV := by
    intro p x
    have hS := hA.unitary p
    have hY := fun i k => sst_Y2_le hS (hX x) i k
    have hY0 := fun i k => sst_vecYsq_nonneg (X.S p) (sphereTest X.N (2 ^ X.m) x) i k
    have t1 := sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      (show 0 ≤ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ∧ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) from by
        have hχ := sst_chi_bd p i
        have hα := sst_alpha_nonneg (X.S p) i
        refine ⟨div_nonneg (mul_nonneg hχ.1 (hY0 i i)) hα, ?_⟩
        rcases hα.eq_or_lt with h | h
        · rw [← h, div_zero]; positivity
        · rw [div_le_iff₀ h]
          have hd := sst_Y2_diag hS (hX x) i
          have hαl := sst_alpha_le hS i
          have e : (2 * c * scatAlpha (X.S p) i) ^ 2 = 4 * c ^ 2 * scatAlpha (X.S p) i *
              scatAlpha (X.S p) i := by ring
          rw [e] at hd
          have h1 : X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i ≤
              vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i := by nlinarith [hY0 i i]
          have h2 : 4 * c ^ 2 * scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) :=
            mul_le_mul_of_nonneg_left hαl (by positivity)
          nlinarith)
    have t2 := sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        sst_mul_bd (sst_mul_bd ⟨le_max_of_le_left (sst_chi_bd p i).1,
          max_le (sst_chi_bd p i).2 (sst_chi_bd p j).2⟩ (sst_wH_bd (X.S p) i j))
          ⟨hY0 i j, hY i j⟩
    have t3 := sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun k _ =>
          sst_mul_bd (sst_mul_bd (sst_mul_bd (sst_mul_bd (sst_chi_bd p j)
            ⟨sst_alpha_nonneg (X.S p) j, sst_alpha_le hS j⟩) (sst_wH_bd (X.S p) i j))
            (sst_wH_bd (X.S p) j k)) ⟨hY0 i k, hY i k⟩
    rw [← hn'] at t1 t2 t3
    unfold fsVar
    exact ⟨by linarith [t1.1, t2.1, t3.1], by rw [hBV]; linarith [t1.2, t2.2, t3.2]⟩
  have hm : Measurable fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
    refine sst_tA_meas hg X.m (F := fun p x =>
      fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x))) ?_
    have hY : ∀ i k, Measurable fun v : (X.Ω × ℝ) × (ℝ × ℝ) =>
        vecYsq (X.S v.1) (sphereTest X.N (2 ^ X.m) v.2) i k := sst_vecYsq_meas hA.meas _
    have hχ : ∀ i, Measurable fun v : (X.Ω × ℝ) × (ℝ × ℝ) => X.chi v.1 i := fun i =>
      (sst_chi_meas hA i).comp measurable_fst
    have hα : ∀ i, Measurable fun v : (X.Ω × ℝ) × (ℝ × ℝ) => scatAlpha (X.S v.1) i := fun i =>
      (sst_alpha_meas hA.meas i).comp measurable_fst
    have hw : ∀ i k, Measurable fun v : (X.Ω × ℝ) × (ℝ × ℝ) => wH (scatW (X.S v.1)) i k :=
      fun i k => (sst_wH_meas hA i k).comp measurable_fst
    unfold fsVar
    fun_prop
  have h0 : ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := fun q =>
    setIntegral_nonneg (sst_box_meas _) fun x _ =>
      mul_nonneg (sst_G_bound hg _ _ _).1 (hfs q.1 x).1
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable
    (C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * BV)) (ae_of_all _ fun q => ?_), h0⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 q)]
  unfold testAt
  calc ∫ x in torusBox X.N, gKer X.N X.m X.g q.2 x *
        fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) (sphereTest X.N (2 ^ X.m) x))
      ≤ ∫ x in torusBox X.N, gKer X.N X.m X.g q.2 x * (fun _ => BV) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sst_G_bound hg _ _ x).1
          (hfs q.1 x).1) (sst_G_int hg _ _ continuous_const)
          (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (hfs q.1 x).2 (sst_G_bound hg _ _ x).1)
    _ ≤ C₀ / L₀ ^ 2 * ∫ x in torusBox X.N, (fun _ => BV) x :=
        sst_G_le hg _ _ continuous_const fun _ => (hfs q.1 0).1.trans (hfs q.1 0).2
    _ = C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * BV) := by
        rw [setIntegral_const, smul_eq_mul]

/-- `X'_{m,y}`-tests of the first term of `𝒵`: `Σ_j χ_j |D'_j|²/α_j ≤ 𝒵`. -/
private theorem sst_Z_first (hA : X.Admissible) (q : (X.Ω × ℝ) × (ℝ × ℝ)) :
    ∑ j, X.chi q.1 j * (testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f j j) /
      scatAlpha (X.S q.1) j) ≤
      testAt X.N X.m X.g q.2 (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hc : ∀ i k, Continuous fun x => vecYsq (X.S q.1) (sphereTest X.N (2 ^ X.m) x) i k :=
    fun i k => sst_vecYsq_cont (X.S q.1) (fun l => sst_test_cont X.N _ l) i k
  have hY0 := fun (f : Site X.N → EuclideanSpace ℝ (Fin 5)) i k =>
    sst_vecYsq_nonneg (X.S q.1) f i k
  have hsum : testAt X.N X.m X.g q.2 (fun f => ∑ j, X.chi q.1 j / scatAlpha (X.S q.1) j *
      vecYsq (X.S q.1) f j j) = ∑ j, X.chi q.1 j * (testAt X.N X.m X.g q.2
        (fun f => vecYsq (X.S q.1) f j j) / scatAlpha (X.S q.1) j) := by
    rw [sst_tA_sum hg _ _ _ (fun j f => X.chi q.1 j / scatAlpha (X.S q.1) j *
      vecYsq (X.S q.1) f j j) fun j _ => continuous_const.mul (hc j j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sst_tA_const_mul]
    ring
  rw [← hsum]
  refine sst_tA_mono hg _ _ (fun f => Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (sst_chi_bd q.1 j).1 (sst_alpha_nonneg _ j)) (hY0 f j j))
    (fun f => ?_) ?_
  · unfold fsVar
    have h2 : 0 ≤ ∑ i, ∑ j, max (X.chi q.1 i) (X.chi q.1 j) * wH (scatW (X.S q.1)) i j *
        vecYsq (X.S q.1) f i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (le_max_of_le_left (sst_chi_bd q.1 i).1)
        (sst_wH_bd (X.S q.1) i j).1) (hY0 f i j)
    have h3 : 0 ≤ ∑ i, ∑ j, ∑ k, X.chi q.1 j * scatAlpha (X.S q.1) j * wH (scatW (X.S q.1)) i j *
        wH (scatW (X.S q.1)) j k * vecYsq (X.S q.1) f i k :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sst_chi_bd q.1 j).1
          (sst_alpha_nonneg _ j)) (sst_wH_bd (X.S q.1) i j).1) (sst_wH_bd (X.S q.1) j k).1)
          (hY0 f i k)
    have h1 : ∑ j, X.chi q.1 j / scatAlpha (X.S q.1) j * vecYsq (X.S q.1) f j j =
        ∑ i, X.chi q.1 i * vecYsq (X.S q.1) f i i / scatAlpha (X.S q.1) i :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  · unfold fsVar
    have hc' := hc
    fun_prop

/-- The bracket of the charged centroid integrand is at most `⟨𝒵⟩`. -/
private theorem sst_brk_charge (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 < X.beta) :
    spatialProduct_good X (fun q z => ∑ j, X.chi q.1 j *
      (testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f j j) / scatAlpha (X.S q.1) j) *
        ∑ k, scatP (X.S q.1) j k * fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) ∧
    X.brk (fun q z => ∑ j, X.chi q.1 j *
      (testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f j j) / scatAlpha (X.S q.1) j) *
        ∑ k, scatP (X.S q.1) j k * fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) ≤
      X.Zavg := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hZ := hAmb.Z_pos.le
  set c := |sphereC X.N (2 ^ X.m)|
  have hc : 0 ≤ c := abs_nonneg _
  set n := (Fintype.card (Site X.N) : ℝ) with hn'
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set vr := volume.real (torusBox X.N)
  have hvr : 0 ≤ vr := measureReal_nonneg
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (sst_G_bound hg 0 0 0).1.trans (sst_G_bound hg 0 0 0).2
  set T : (X.Ω × ℝ) × (ℝ × ℝ) → Site X.N → ℝ := fun q j =>
    testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f j j) with hT
  have hX : ∀ x l, ‖sphereTest X.N (2 ^ X.m) x l‖ ≤ c := fun x l =>
    (sphere_norm_stereo _ _ _ _).le
  -- `0 ≤ T/α ≤ KT`
  set KT := C₀ / L₀ ^ 2 * (vr * (4 * c ^ 2)) * (n * 4) with hKT
  have hTa : ∀ q j, 0 ≤ T q j / scatAlpha (X.S q.1) j ∧ T q j / scatAlpha (X.S q.1) j ≤ KT := by
    intro q j
    have hS := hA.unitary q.1
    have hα := sst_alpha_nonneg (X.S q.1) j
    have hT0 : 0 ≤ T q j := sst_tA_nonneg hg _ _
      fun (f : Site X.N → EuclideanSpace ℝ (Fin 5)) => sst_vecYsq_nonneg _ f j j
    refine ⟨div_nonneg hT0 hα, ?_⟩
    rcases hα.eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · have hTle : T q j ≤ C₀ / L₀ ^ 2 * (vr * (2 * c * scatAlpha (X.S q.1) j) ^ 2) :=
        sst_tA_le hg _ _ (fun x => sst_vecYsq_nonneg _ _ j j)
          fun x => sst_Y2_diag hS (hX x) j
      rw [div_le_iff₀ h]
      have hαl := sst_alpha_le hS j
      rw [← hn'] at hαl
      calc T q j ≤ C₀ / L₀ ^ 2 * (vr * (2 * c * scatAlpha (X.S q.1) j) ^ 2) := hTle
        _ = C₀ / L₀ ^ 2 * (vr * (4 * c ^ 2)) * scatAlpha (X.S q.1) j *
            scatAlpha (X.S q.1) j := by ring
        _ ≤ C₀ / L₀ ^ 2 * (vr * (4 * c ^ 2)) * (n * 4) * scatAlpha (X.S q.1) j := by gcongr
  have hKT0 : 0 ≤ KT := mul_nonneg (mul_nonneg hGM (mul_nonneg hvr (by positivity)))
    (by positivity)
  have hβ2 := sst_psi_le hβ.le
  have hsumPψ : ∀ (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j : Site X.N), 0 ≤ ∑ k, scatP (X.S q.1) j k *
      fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ ∧
      ∑ k, scatP (X.S q.1) j k * fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ ≤
        n * (1 * (X.beta / 2)) := by
    intro q z j
    have := sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun k _ =>
      sst_mul_bd ⟨sst_P_nonneg (X.S q.1) j k, sst_P_le_one (X.S q.1) j k⟩
        ⟨sst_psi_nonneg hβ.le (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖, hβ2 _ _⟩
    rw [← hn'] at this
    exact this
  have hpt : ∀ (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ),
      0 ≤ ∑ j, X.chi q.1 j * (T q j / scatAlpha (X.S q.1) j) *
      ∑ k, scatP (X.S q.1) j k * fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ ∧
      ∑ j, X.chi q.1 j * (T q j / scatAlpha (X.S q.1) j) *
      ∑ k, scatP (X.S q.1) j k * fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ ≤
        n * (1 * KT * (n * (1 * (X.beta / 2)))) := by
    intro q z
    have := sst_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
      sst_mul_bd (sst_mul_bd (sst_chi_bd q.1 j) (hTa q j)) (hsumPψ q z j)
    rw [← hn'] at this
    exact this
  have hTm : ∀ j, Measurable fun v : (X.Ω × ℝ) × (ℝ × ℝ) => T v j := fun j =>
    sst_tA_meas hg X.m (F := fun p x => vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) j j)
      (sst_vecYsq_meas hA.meas _ j j)
  have hgood : spatialProduct_good X (fun q z => ∑ j, X.chi q.1 j * (T q j /
      scatAlpha (X.S q.1) j) * ∑ k, scatP (X.S q.1) j k *
        fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) := by
    refine sst_good_of ?_ fun q z _ => hpt q z
    have h1 : ∀ j, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.chi w.1.1 j := fun j =>
      (sst_chi_meas hA j).comp measurable_fst.fst
    have h2 : ∀ j, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => T w.1 j := fun j =>
      (hTm j).comp measurable_fst
    have h3 : ∀ j, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => scatAlpha (X.S w.1.1) j :=
      fun j => (sst_alpha_meas hA.meas j).comp measurable_fst.fst
    have h4 : ∀ j k, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => scatP (X.S w.1.1) j k :=
      fun j k => (sst_P_meas hA.meas j k).comp measurable_fst.fst
    have h5 : ∀ j k, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
        fsPsi X.beta (X.b₀ w.1.1.2 + w.2) ‖siteVec X.N j - siteVec X.N k‖ := fun j k =>
      (sst_psi_meas X.beta).comp ((sst_b_meas hA).prodMk measurable_const)
    exact Finset.measurable_sum _ fun j _ => ((h1 j).mul ((h2 j).div (h3 j))).mul
      (Finset.measurable_sum _ fun k _ => (h4 j k).mul (h5 j k))
  refine ⟨hgood, ?_⟩
  obtain ⟨hZi, -⟩ := sst_Zint hA
  unfold FSData.brk FSData.Zavg FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun q => intervalIntegral.integral_nonneg hZ
    fun z _ => (hpt q z).1) hZi.integrableOn (ae_of_all _ fun q => ?_)
  dsimp only
  refine le_trans ?_ (sst_Z_first hA q)
  have hc1 : ∀ j k, Continuous fun z => scatP (X.S q.1) j k *
      fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ := fun j k =>
    continuous_const.mul (sst_psi_cont _ _ _)
  have hc2 : ∀ j, Continuous fun z => X.chi q.1 j * (T q j / scatAlpha (X.S q.1) j) *
      ∑ k, scatP (X.S q.1) j k * fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ :=
    fun j => continuous_const.mul (continuous_finsetSum _ fun k _ => hc1 j k)
  rw [intervalIntegral.integral_finsetSum fun j _ => (hc2 j).intervalIntegrable _ _]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ => (hc1 j k).intervalIntegrable _ _]
  have hk : ∑ k, ∫ z in (0 : ℝ)..X.Z, scatP (X.S q.1) j k *
      fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ ≤ 1 := by
    calc ∑ k, ∫ z in (0 : ℝ)..X.Z, scatP (X.S q.1) j k *
          fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖
        ≤ ∑ k, scatP (X.S q.1) j k * 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [intervalIntegral.integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (sst_P_nonneg _ j k)
          rcases (norm_nonneg (siteVec X.N j - siteVec X.N k)).eq_or_lt with h0 | h0
          · rw [← h0]
            simp [fsPsi]
          · exact offset_integral hβ h0 hZ
      _ ≤ 1 := by
          simp only [mul_one]
          exact sst_sumP_le _ j
  have ha := mul_nonneg (sst_chi_bd q.1 j).1 (hTa q j).1
  calc X.chi q.1 j * (T q j / scatAlpha (X.S q.1) j) * ∑ k, ∫ z in (0 : ℝ)..X.Z,
        scatP (X.S q.1) j k * fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖
      ≤ X.chi q.1 j * (T q j / scatAlpha (X.S q.1) j) * 1 := mul_le_mul_of_nonneg_left hk ha
    _ = X.chi q.1 j * (T q j / scatAlpha (X.S q.1) j) := mul_one _

/-- (44.10), first line, on one step: with `p, σ₀, A` the constants of `broad_annulus` and
`C` the constant of (42.2), the `ν₀`-mass of the rows of `𝒥(a)` with
`|Σ_i P_{ji}(X_i − X_j)| > τR_j` is at most `(β/2)e^{−20h} Z𝓑 + 8/(pτ²) ⟨𝒵⟩` once `h` is
large. -/
private theorem sst_centroid_one (hA : X.Admissible) (hAmb : X.Ambient) (hh : 17 ≤ X.h)
    {a τ Ct : ℝ} (ha : 0 < a) (ha1 : a < 1) (hτ : 0 < τ) (hCt0 : 0 < Ct)
    (hdiag : ∀ (p : X.Ω × ℝ) (y : ℝ × ℝ) (j : Site X.N), scatAlpha (X.S p) j ^ 2 * X.G y j *
      max 0 (‖∑ i, scatP (X.S p) j i • (siteVec X.N i - siteVec X.N j)‖ -
        Ct * (rowEn (scatW (X.S p)) (siteVec X.N) j / scatAlpha (X.S p) j) / 2 ^ X.m) ^ 2 ≤
      testAt X.N X.m X.g y (fun f => vecYsq (X.S p) f j j))
    (hCt : Ct * Real.exp (20 * X.h) * Real.exp (-(X.h ^ 2 / 2)) ≤ τ / 2)
    (hAl : Real.logb 2 ((20 / a) ^ ((16 : ℝ) / 15)) ≤ X.h * Real.log 2)
    (hσl : Real.logb 2 ((a / 4) ^ ((16 : ℝ) / 15))⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) *
      ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2) :
    X.nu (fun p z j' _ => IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a X.h j' ∧
      τ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' <
        ‖∑ i, scatP (X.S p) j' i • (siteVec X.N i - siteVec X.N j')‖) ≤
      X.beta / 2 * Real.exp (-(20 * X.h)) * (X.Z * X.Bp) +
        8 / (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) * τ ^ 2) * X.Zavg := by
  have hh12 : 12 ≤ X.h := by linarith
  have hβ := sst_beta_pos hh12
  have hβ8 := sst_beta8 hh12
  have hG := sst_spread hA hAmb
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  set pp := a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) with hpp
  set σ := (a / 4) ^ ((16 : ℝ) / 15) with hσ
  set AA := (20 / a) ^ ((16 : ℝ) / 15) with hAA
  have hp0 : 0 < pp := by positivity
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
  have hA1 : 1 ≤ AA := Real.one_le_rpow (by rw [le_div_iff₀ ha]; linarith) (by norm_num)
  set K1 := X.beta / 2 * Real.exp (-(20 * X.h)) with hK1
  set K2 := 8 / (pp * τ ^ 2) with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  obtain ⟨hgE, hbE⟩ := sst_energy hA hAmb
  obtain ⟨hgC, hbC⟩ := sst_brk_charge hA hAmb hβ
  have hgΨ := sst_good_add (sst_good_smul K1 hgE) (sst_good_smul K2 hgC)
  have hbeta : X.beta = 1 / X.h := rfl
  refine (sst_nu0_le hA hAmb hβ.le (fun p z j' => IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a
    X.h j' ∧ τ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j' <
      ‖∑ i, scatP (X.S p) j' i • (siteVec X.N i - siteVec X.N j')‖) hgΨ fun q z hz => ?_).trans ?_
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    set T := testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f j j) with hT
    have hT0 : 0 ≤ T := sst_tA_nonneg hg _ _
      fun (f : Site X.N → EuclideanSpace ℝ (Fin 5)) => sst_vecYsq_nonneg _ f j j
    have hd0 := (sst_d_bd (hA.unitary q.1) j).1
    have hG0 := hG.nonneg q.2 j
    have hR1 : 0 ≤ K1 * (X.G q.2 j * rowEn (scatW (X.S q.1)) (siteVec X.N) j) :=
      mul_nonneg hK10 (mul_nonneg hG0 hd0)
    have hsum0 : 0 ≤ ∑ k, scatP (X.S q.1) j k *
        fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sst_P_nonneg _ j k) (sst_psi_nonneg hβ.le _ _)
    have hR2 : 0 ≤ K2 * (X.chi q.1 j * (T / scatAlpha (X.S q.1) j) * ∑ k, scatP (X.S q.1) j k *
        fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) :=
      mul_nonneg hK20 (mul_nonneg (mul_nonneg (sst_chi_bd q.1 j).1
        (div_nonneg hT0 (sst_alpha_nonneg _ j))) hsum0)
    split_ifs with hcond
    · obtain ⟨hE, ⟨hbr, hwin⟩, hc⟩ := hcond
      obtain ⟨hR, -⟩ := rowRadius_spec (X.S q.1) hβ hβ8 hE
      have hα := sst_alpha_pos hE
      set R := rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j with hRdef
      set d := rowEn (scatW (X.S q.1)) (siteVec X.N) j with hd
      set α := scatAlpha (X.S q.1) j with hαdef
      set ψR := fsPsi X.beta (X.b₀ q.1.2 + z) R with hψR
      have hψ0 : 0 ≤ ψR := sst_psi_nonneg hβ.le _ _
      have hQ : fsQ X.beta (X.b₀ q.1.2 + z) R = R ^ 2 * ψR := rfl
      rw [hQ]
      by_cases hcase : Real.exp (20 * X.h) * R ^ 2 ≤ d / α
      · have hαR : α * R ^ 2 ≤ d * Real.exp (-(20 * X.h)) := by
          have h1 : α * (Real.exp (20 * X.h) * R ^ 2) ≤ d := by
            have := mul_le_mul_of_nonneg_left hcase hα.le
            rwa [mul_div_cancel₀ _ hα.ne'] at this
          have h2 : Real.exp (20 * X.h) * Real.exp (-(20 * X.h)) = 1 := by
            rw [← Real.exp_add]; simp
          have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(20 * X.h))).le
          calc α * R ^ 2 = α * (Real.exp (20 * X.h) * R ^ 2) * Real.exp (-(20 * X.h)) := by
                rw [show α * (Real.exp (20 * X.h) * R ^ 2) * Real.exp (-(20 * X.h)) =
                  α * R ^ 2 * (Real.exp (20 * X.h) * Real.exp (-(20 * X.h))) by ring, h2,
                  mul_one]
            _ ≤ d * Real.exp (-(20 * X.h)) := h3
        refine le_add_of_le_of_nonneg ?_ hR2
        calc X.G q.2 j * (R ^ 2 * ψR) * α = X.G q.2 j * ψR * (α * R ^ 2) := by ring
          _ ≤ X.G q.2 j * (X.beta / 2) * (d * Real.exp (-(20 * X.h))) := by
              gcongr
              exact sst_psi_le hβ.le _ _
          _ = K1 * (X.G q.2 j * d) := by rw [hK1]; ring
      · push Not at hcase
        have hRs := sst_R_small hAmb hh hz hR hwin
        have hm0 : (0 : ℝ) < 2 ^ X.m := by positivity
        have he0 : 0 ≤ d / α := div_nonneg hd0 hα.le
        have hCe : Ct * (d / α) / 2 ^ X.m ≤ τ * R / 2 := by
          have h1 : R / 2 ^ X.m ≤ Real.exp (-(X.h ^ 2 / 2)) := by
            rw [div_le_iff₀ hm0]; linarith
          calc Ct * (d / α) / 2 ^ X.m ≤ Ct * (Real.exp (20 * X.h) * R ^ 2) / 2 ^ X.m := by
                gcongr
            _ = Ct * Real.exp (20 * X.h) * R * (R / 2 ^ X.m) := by ring
            _ ≤ Ct * Real.exp (20 * X.h) * R * Real.exp (-(X.h ^ 2 / 2)) := by gcongr
            _ = Ct * Real.exp (20 * X.h) * Real.exp (-(X.h ^ 2 / 2)) * R := by ring
            _ ≤ τ / 2 * R := by gcongr
            _ = τ * R / 2 := by ring
        have hmax : (τ * R / 2) ^ 2 ≤ max 0 (‖∑ i, scatP (X.S q.1) j i •
            (siteVec X.N i - siteVec X.N j)‖ - Ct * (d / α) / 2 ^ X.m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_of_le_right (by linarith)) 2
        have hdg := hdiag q.1 q.2 j
        have hkey : α * R ^ 2 * X.G q.2 j ≤ 4 / τ ^ 2 * (T / α) := by
          have h1 : α ^ 2 * X.G q.2 j * (τ * R / 2) ^ 2 ≤ T :=
            le_trans (mul_le_mul_of_nonneg_left hmax (by positivity)) hdg
          rw [show 4 / τ ^ 2 * (T / α) = T * 4 / (τ ^ 2 * α) by field_simp,
            le_div_iff₀ (by positivity)]
          calc α * R ^ 2 * X.G q.2 j * (τ ^ 2 * α) = 4 * (α ^ 2 * X.G q.2 j * (τ * R / 2) ^ 2) := by
                ring
            _ ≤ 4 * T := by linarith
            _ = T * 4 := by ring
        have hw17 : |Real.logb 2 R - (X.b₀ q.1.2 + z)| ≤ 17 * X.h ^ 2 :=
          hwin.trans (by linarith [sq_nonneg X.h])
        have hmass : pp ≤ ∑ k ∈ Finset.univ.filter (fun k => σ * R ≤
            ‖siteVec X.N j - siteVec X.N k‖ ∧ ‖siteVec X.N j - siteVec X.N k‖ ≤ AA * R),
            scatP (X.S q.1) j k := (broad_annulus (X.S q.1) hβ hβ8 ha ha1 hbr).1
        have hh0 : 0 < X.h := by linarith
        have htc := tagged_charge (X.S q.1) hh0 hz.1 hp0 hσ0 hσ1 hA1 hR hAl hσl hw17 hpσ hmass
        rw [← hbeta] at htc
        have hχ : X.chi q.1 j = 1 := by
          unfold FSData.chi
          simp only [htc.1, ite_true]
        refine le_add_of_nonneg_of_le hR1 ?_
        rw [hχ, one_mul]
        calc X.G q.2 j * (R ^ 2 * ψR) * α = ψR * (α * R ^ 2 * X.G q.2 j) := by ring
          _ ≤ ψR * (4 / τ ^ 2 * (T / α)) := mul_le_mul_of_nonneg_left hkey hψ0
          _ ≤ (2 / pp * ∑ k, scatP (X.S q.1) j k *
                fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) *
                (4 / τ ^ 2 * (T / α)) :=
              mul_le_mul_of_nonneg_right htc.2 (by positivity)
          _ = K2 * (T / α * ∑ k, scatP (X.S q.1) j k *
                fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) := by
              rw [hK2]; field_simp; ring
    · exact add_nonneg hR1 hR2
  · rw [sst_brk_add hA hAmb.Z_pos.le (sst_good_smul K1 hgE) (sst_good_smul K2 hgC),
      sst_brk_smul, sst_brk_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hbE hK10) (mul_le_mul_of_nonneg_left hbC hK20)

end CentroidStep

/-! ### Sequences of steps -/

section Seq

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

private theorem sst_h_tendsto (hX : SpatialHyp c₀ CH Kap X) :
    Tendsto (fun j => (X j).h) atTop atTop :=
  Real.tendsto_log_atTop.comp hX.scale

/-- Eventually the step is ambient, with `h ≥ H` and `𝓕 ≥ 𝓑⁻⁴`. -/
private theorem sst_ev (hX : SpatialHyp c₀ CH Kap X) (H : ℝ) :
    ∀ᶠ j in atTop, (X j).Ambient ∧ H ≤ (X j).h ∧ (X j).Bp ^ (-(4 : ℝ)) ≤ (X j).FF := by
  filter_upwards [hX.ambient, (sst_h_tendsto hX).eventually_ge_atTop H, hX.mass] with j h1 h2 h3
  exact ⟨h1, h2, h3.1⟩

/-- `𝓑⁻⁴ = e^{−4h}`. -/
private theorem sst_Bp4 {Y : FSData} (hAmb : Y.Ambient) :
    Y.Bp ^ (-(4 : ℝ)) = Real.exp (-(4 * Y.h)) := by
  rw [Real.rpow_def_of_pos (sst_Bp_pos hAmb), ← FSData.h]
  ring_nf

/-- A ratio squeezed by a sequence tending to zero. -/
private theorem sst_ratio {f F g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, 0 ≤ f j ∧ 0 < F j ∧ f j ≤ g j * F j) :
    Tendsto (fun j => f j / F j) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [h] with j hj
    exact div_nonneg hj.1 hj.2.1.le
  · filter_upwards [h] with j hj
    rw [div_le_iff₀ hj.2.1]
    exact hj.2.2

/-- `C e^{20h} e^{−h²/2} ≤ τ/2` for large `h`. -/
private theorem sst_ev_gauss {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∀ᶠ x : ℝ in atTop, C * Real.exp (20 * x) * Real.exp (-(x ^ 2 / 2)) ≤ τ / 2 := by
  filter_upwards [eventually_ge_atTop (max 42 (-Real.log (τ / (2 * C))))] with x hx
  have h42 : 42 ≤ x := (le_max_left _ _).trans hx
  have hl : -Real.log (τ / (2 * C)) ≤ x := (le_max_right _ _).trans hx
  have h1 : Real.exp (20 * x) * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-x) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have h2 : Real.exp (-x) ≤ τ / (2 * C) := by
    rw [← Real.exp_log (by positivity : 0 < τ / (2 * C)), Real.exp_le_exp]
    linarith
  calc C * Real.exp (20 * x) * Real.exp (-(x ^ 2 / 2))
      = C * (Real.exp (20 * x) * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ C * (τ / (2 * C)) := mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
    _ = τ / 2 := by field_simp

/-- `c ≤ x log 2` for large `x`. -/
private theorem sst_ev_lin (c : ℝ) : ∀ᶠ x : ℝ in atTop, c ≤ x * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop (c / Real.log 2)] with x hx
  rwa [div_le_iff₀ hl] at hx

/-- `2^{−46x²} ≤ c` for large `x`, when `c > 0`. -/
private theorem sst_ev_two {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ (-(46 * x ^ 2)) ≤ c := by
  filter_upwards [eventually_ge_atTop (max 1 (-Real.logb 2 c))] with x hx
  have h1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hl : -Real.logb 2 c ≤ x := (le_max_right _ _).trans hx
  calc (2 : ℝ) ^ (-(46 * x ^ 2)) ≤ (2 : ℝ) ^ Real.logb 2 c :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    _ = c := Real.rpow_logb two_pos (by norm_num) hc

end Seq

section Strong

open scoped Classical

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- §44.1.2: the mass of `ν` lies in `[𝓕/5, 𝓕]`, eventually. -/
theorem nu_mass (hX : SpatialHyp c₀ CH Kap X) :
    ∀ᶠ j in atTop, (X j).FF / 5 ≤ (X j).nu (fun _ _ _ _ => True) ∧
      (X j).nu (fun _ _ _ _ => True) ≤ (X j).FF := by
  filter_upwards [sst_ev hX 12] with j hj
  exact sst_nu_mass_one (hX.adm j) hj.1 hj.2.1

/-- §44.1.2: for fixed broadness, the centres outside `|log₂ R_j − b_z| ≤ 12h²`
have `ν₀`-mass `o(1)`. -/
theorem nu_window (hX : SpatialHyp c₀ CH Kap X) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun j => (X j).nu (fun p z j' _ => IsBroad ((X j).S p) (X j).beta ((X j).b₀ p.2 + z)
      a j' ∧ 12 * (X j).h ^ 2 < |Real.logb 2 (rowRadius ((X j).S p) (X j).beta
        ((X j).b₀ p.2 + z) j') - ((X j).b₀ p.2 + z)|) / (X j).FF) atTop (𝓝 0) := by
  set c := ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 * (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^
    (-(17 : ℝ) / 16)) with hc
  have hc0 : 0 < c := sst_cA_pos ha
  have hg : Tendsto (fun j => 1 / (2 * c) * Real.exp (-(X j).h)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (sst_h_tendsto hX)).const_mul
      (1 / (2 * c))
    simpa using this
  refine sst_ratio hg ?_
  filter_upwards [sst_ev hX 12] with j hj
  obtain ⟨hAmb, hh, hF⟩ := hj
  have hA := hX.adm j
  have hβ := sst_beta_pos hh
  rw [sst_Bp4 hAmb] at hF
  have hF0 : 0 < (X j).FF := lt_of_lt_of_le (Real.exp_pos _) hF
  refine ⟨sst_nu_nonneg hA hAmb hβ.le _, hF0, ?_⟩
  refine (sst_window_one hA hAmb hh ha ha1).trans ?_
  have hβ1 : (X j).beta ≤ 1 := by
    unfold FSData.beta
    rw [div_le_one (by linarith)]
    linarith
  have hZB : (X j).Z * (X j).Bp ≤ Real.exp (2 * (X j).h) := by
    rw [show 2 * (X j).h = (X j).h + (X j).h by ring, Real.exp_add, ← sst_Bp_eq hAmb]
    exact mul_le_mul_of_nonneg_right hAmb.Z_le (sst_Bp_pos hAmb).le
  have hZB0 : 0 ≤ (X j).Z * (X j).Bp := mul_nonneg hAmb.Z_pos.le (sst_Bp_pos hAmb).le
  have he : Real.exp (-(12 * (X j).h)) * Real.exp (2 * (X j).h) ≤
      Real.exp (-(X j).h) * Real.exp (-(4 * (X j).h)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  calc (X j).beta / 2 / c * Real.exp (-(12 * (X j).h)) * ((X j).Z * (X j).Bp)
      ≤ 1 / 2 / c * Real.exp (-(12 * (X j).h)) * Real.exp (2 * (X j).h) := by gcongr
    _ = 1 / (2 * c) * (Real.exp (-(12 * (X j).h)) * Real.exp (2 * (X j).h)) := by
        field_simp
    _ ≤ 1 / (2 * c) * (Real.exp (-(X j).h) * Real.exp (-(4 * (X j).h))) := by gcongr
    _ ≤ 1 / (2 * c) * (Real.exp (-(X j).h) * (X j).FF) := by gcongr
    _ = 1 / (2 * c) * Real.exp (-(X j).h) * (X j).FF := by ring

/-- (44.10), first line: on a sequence with `D⟨𝒵⟩ = o(𝓕)`,
`ν₀{j ∈ 𝒥(a), |Σ_i P_{ji}(X_i − X_j)| > τR_j} = o(1)`. -/
theorem centroid_small (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0))
    (a τ : ℝ) (ha : 0 < a) (ha1 : a < 1) (hτ : 0 < τ) :
    Tendsto (fun j => (X j).nu (fun p z j' _ =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      τ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' <
        ‖∑ i, scatP ((X j).S p) j' i • (siteVec (X j).N i - siteVec (X j).N j')‖) / (X j).FF)
      atTop (𝓝 0) := by
  obtain ⟨Ct, hCt0, hdl⟩ := testAt_diag_lower
  set pp := a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) with hpp
  set σ := (a / 4) ^ ((16 : ℝ) / 15) with hσ
  have hp0 : 0 < pp := by positivity
  have hσ0 : 0 < σ := by positivity
  set K2 := 8 / (pp * τ ^ 2) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hg : Tendsto (fun j => Real.exp (-(X j).h) + K2 * ((X j).D * (X j).Zavg / (X j).FF))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (sst_h_tendsto hX)
    have h2 := hZ.const_mul K2
    simpa using h1.add h2
  refine sst_ratio hg ?_
  have hht := sst_h_tendsto hX
  filter_upwards [sst_ev hX 17, hht.eventually (sst_ev_gauss hCt0 hτ),
    hht.eventually (sst_ev_lin (Real.logb 2 ((20 / a) ^ ((16 : ℝ) / 15)))),
    hht.eventually (sst_ev_lin (Real.logb 2 σ⁻¹)),
    hht.eventually (sst_ev_two (mul_pos hp0 (pow_pos hσ0 2)))] with j hj hCt hAl hσl hpσ
  obtain ⟨hAmb, hh, hF⟩ := hj
  have hA := hX.adm j
  have hh12 : 12 ≤ (X j).h := by linarith
  have hβ := sst_beta_pos hh12
  rw [sst_Bp4 hAmb] at hF
  have hF0 : 0 < (X j).FF := lt_of_lt_of_le (Real.exp_pos _) hF
  refine ⟨sst_nu_nonneg hA hAmb hβ.le _, hF0, ?_⟩
  obtain ⟨C₀, L₀, -, -, hgd⟩ := hA.density
  refine (sst_centroid_one hA hAmb hh ha ha1 hτ hCt0
    (fun p y i => hdl (X j).N (X j).m C₀ L₀ (X j).g hgd hAmb.scale ((X j).S p) (hA.unitary p) y i)
    hCt hAl hσl hpσ).trans ?_
  have hβ1 : (X j).beta ≤ 1 := by
    unfold FSData.beta
    rw [div_le_one (by linarith)]
    linarith
  have hZB : (X j).Z * (X j).Bp ≤ Real.exp (2 * (X j).h) := by
    rw [show 2 * (X j).h = (X j).h + (X j).h by ring, Real.exp_add, ← sst_Bp_eq hAmb]
    exact mul_le_mul_of_nonneg_right hAmb.Z_le (sst_Bp_pos hAmb).le
  have hZB0 : 0 ≤ (X j).Z * (X j).Bp := mul_nonneg hAmb.Z_pos.le (sst_Bp_pos hAmb).le
  have he : Real.exp (-(20 * (X j).h)) * Real.exp (2 * (X j).h) ≤
      Real.exp (-(X j).h) * Real.exp (-(4 * (X j).h)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have h1 : (X j).beta / 2 * Real.exp (-(20 * (X j).h)) * ((X j).Z * (X j).Bp) ≤
      Real.exp (-(X j).h) * (X j).FF := by
    calc (X j).beta / 2 * Real.exp (-(20 * (X j).h)) * ((X j).Z * (X j).Bp)
        ≤ 1 / 2 * Real.exp (-(20 * (X j).h)) * Real.exp (2 * (X j).h) := by gcongr
      _ ≤ 1 * (Real.exp (-(20 * (X j).h)) * Real.exp (2 * (X j).h)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 1 * (Real.exp (-(X j).h) * Real.exp (-(4 * (X j).h))) := by gcongr
      _ ≤ 1 * (Real.exp (-(X j).h) * (X j).FF) := by gcongr
      _ = Real.exp (-(X j).h) * (X j).FF := one_mul _
  have hZ0 : 0 ≤ (X j).Zavg := by
    unfold FSData.Zavg FSData.avg
    exact mul_nonneg (by positivity) (integral_nonneg fun q => (sst_Zint hA).2 q)
  have h2 : K2 * (X j).Zavg ≤ K2 * ((X j).D * (X j).Zavg) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hZ0 hAmb.D_ge) hK20
  calc (X j).beta / 2 * Real.exp (-(20 * (X j).h)) * ((X j).Z * (X j).Bp) + K2 * (X j).Zavg
      ≤ Real.exp (-(X j).h) * (X j).FF + K2 * ((X j).D * (X j).Zavg) := add_le_add h1 h2
    _ = (Real.exp (-(X j).h) + K2 * ((X j).D * (X j).Zavg / (X j).FF)) * (X j).FF := by
        field_simp

/-- (44.10), second line: `ν{j ∈ 𝒥(a), σ₀R_j ≤ r_{ji} ≤ AR_j, E_i > C Q(R_j)} ≤ K/C`,
eventually. -/
theorem annulus_reverse (hX : SpatialHyp c₀ CH Kap X) (a σ₀ A : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hσ₀ : 0 < σ₀) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : ℝ, 0 < C → ∀ᶠ j in atTop, (X j).nu (fun p z j' i =>
      IsWindowRow ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) a (X j).h j' ∧
      σ₀ * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ≤
        ‖siteVec (X j).N j' - siteVec (X j).N i‖ ∧
      ‖siteVec (X j).N j' - siteVec (X j).N i‖ ≤
        A * rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j' ∧
      C * fsQ (X j).beta ((X j).b₀ p.2 + z)
          (rowRadius ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) j') <
        fsE ((X j).S p) (X j).beta ((X j).b₀ p.2 + z) i) ≤ K / C * (X j).FF := by
  refine ⟨16, by norm_num, fun C hC => ?_⟩
  filter_upwards [sst_ev hX (max 17 (Real.log A))] with j hj
  exact sst_reverse_one (hX.adm j) hj.1 ((le_max_left _ _).trans hj.2.1)
    ((le_max_right _ _).trans hj.2.1) hA hC

end Strong

end Anderson2D.Variation
