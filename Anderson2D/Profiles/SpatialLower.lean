module

public import Anderson2D.Profiles.SpatialReject

/-!
# The spatial lower bound (44.7)

On every sequence with the spatial hypotheses, eventually a fixed share of `𝓕` is bounded by
`D⟨𝒵⟩`: the contradiction argument of Section 44.1.6 from the test after both rejections and the
bound of the retained terms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

open scoped Classical

/-! ### The kernel `G_{n,y}` of (42.13) [eq:SG5] on the continuous torus -/

section Kernel

private theorem slo_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem slo_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem slo_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem slo_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (slo_box_sub N)) (slo_cpt N).measure_lt_top

private theorem slo_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

private theorem slo_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (slo_intOn_bdd (slo_box_fin N) hψ hB) hu.continuousOn
    (slo_box_meas N) (slo_cpt N) (slo_box_sub N)

private theorem slo_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem slo_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := slo_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem slo_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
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
  exact continuous_parametric_integral_of_continuous hf (slo_cpt N)

private theorem slo_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact slo_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine slo_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 := by
      have := (slo_lam_cont N (s := 2 ^ (n + 1)) (by positivity)).comp
        (continuous_fst.fst.prodMk continuous_snd :
          Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.1.1, q.2))
      simpa only [Function.comp_def] using this
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have := ih.comp (continuous_snd.prodMk continuous_fst.snd :
        Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2))
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem slo_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (slo_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem slo_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (slo_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

private theorem slo_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hc : Continuous (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
      (slo_lam_cont N hR).mul ((slo_kerP_cont1 N n z).comp continuous_snd)
    have hi : IntegrableOn (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) (torusBox N ×ˢ torusBox N) :=
      (hc.continuousOn.integrableOn_compact ((slo_cpt N).prod (slo_cpt N))).mono_set
        (Set.prod_mono (slo_box_sub N) (slo_box_sub N))
    rw [integral_integral_swap (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hi)]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem slo_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((slo_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

private theorem slo_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (slo_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (slo_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((slo_kerP_cont1 N n x).continuousOn.integrableOn_compact (slo_cpt N)).mono_set
        (slo_box_sub N)
    have hgb : ∀ z, |g (y - z)| ≤ C₀ / L ^ 2 := fun z => by
      rw [abs_of_nonneg (hg.nonneg _)]; exact hg.le _
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (slo_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) hgb (slo_kerP_cont1 N n x))
            (Integrable.const_mul hPi _) (slo_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (slo_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, slo_kerP_left, mul_one]

private theorem slo_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  slo_int1 N (ψ := fun x => gKer N n g y x)
    ((slo_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => by rw [abs_of_nonneg (slo_G_bound hg n y x).1]; exact (slo_G_bound hg n y x).2) hu

end Kernel

/-! ### The test `X'_{m,y}` of (42.13) [eq:SG5] -/

section Test

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem slo_test_cont (R : ℝ) (i : Site N) : Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := slo_chordVec_cont N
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

omit [NeZero N] in
private theorem slo_cplx_cont (i : Site N) :
    Continuous fun f : Site N → EuclideanSpace ℝ (Fin 5) => fsCplx f i := by
  unfold fsCplx
  fun_prop

omit [NeZero N] in
private theorem slo_F_cont (R : ℝ) (i : Site N) :
    Continuous fun x => fsCplx (sphereTest N R x) i :=
  (slo_cplx_cont i).comp (continuous_pi fun l => slo_test_cont R l)

private theorem slo_testVar_cont {X : Type*} [TopologicalSpace X] (S : Matrix (Site N) (Site N) ℂ)
    {F : X → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Continuous fun x => F x l)
    (i k : Site N) : Continuous fun x => testVar S (F x) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

private theorem slo_testVar_meas {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ a b, Measurable fun p => S p a b)
    {F : α → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Measurable fun p => F p l)
    (i k : Site N) : Measurable fun p => testVar (S p) (F p) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

private theorem slo_tA_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (hΦ : ∀ f, 0 ≤ Φ f) : 0 ≤ testAt N n g y Φ :=
  setIntegral_nonneg (slo_box_meas N) fun x _ => mul_nonneg (slo_G_bound hg n y x).1 (hΦ _)

private theorem slo_tA_const_mul (n : ℕ) (y : ℝ × ℝ) (c : ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) :
    testAt N n g y (fun f => c * Φ f) = c * testAt N n g y Φ := by
  unfold testAt
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem slo_tA_sum (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {α : Type*}
    (s : Finset α) (Φ : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hc : ∀ a ∈ s, Continuous fun x => Φ a (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => ∑ a ∈ s, Φ a f) = ∑ a ∈ s, testAt N n g y (Φ a) := by
  unfold testAt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun a ha => slo_G_int hg n y (hc a ha)

private theorem slo_tA_add (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => Φ f + Ψ f) = testAt N n g y Φ + testAt N n g y Ψ := by
  unfold testAt
  simp_rw [mul_add]
  exact integral_add (slo_G_int hg n y hΦ) (slo_G_int hg n y hΨ)

/-- Monotonicity of the test, from the inequality on the sphere data of the centres. -/
private theorem slo_tA_mono (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x))
    (h : ∀ x, Φ (sphereTest N (2 ^ n) x) ≤ Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  unfold testAt
  exact integral_mono (slo_G_int hg n y hΦ) (slo_G_int hg n y hΨ)
    fun x => mul_le_mul_of_nonneg_left (h x) (slo_G_bound hg n y x).1

private theorem slo_tA_bd (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {B : ℝ}
    (hB : ∀ x, |Φ (sphereTest N (2 ^ n) x)| ≤ B) :
    |testAt N n g y Φ| ≤ C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGM : 0 ≤ C₀ / L ^ 2 := (slo_G_bound hg n y 0).1.trans (slo_G_bound hg n y 0).2
  unfold testAt
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C₀ / L ^ 2 * B) (slo_box_fin N)
    fun x _ => ?_).trans (le_of_eq (by ring))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (slo_G_bound hg n y x).1]
  exact mul_le_mul (slo_G_bound hg n y x).2 (hB x) (abs_nonneg _) hGM

private theorem slo_tA_meas (hg : TorusDensity N C₀ L g) (n : ℕ) {α : Type*}
    [MeasurableSpace α] {y : α → ℝ × ℝ} (hy : Measurable y)
    {F : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hF : Measurable fun v : α × (ℝ × ℝ) => F v.1 (sphereTest N (2 ^ n) v.2)) :
    Measurable fun a => testAt N n g (y a) (F a) := by
  have hH : Measurable fun w : α × (ℝ × ℝ) => gKer N n g (y w.1) w.2 *
      F w.1 (sphereTest N (2 ^ n) w.2) :=
    ((slo_G_meas hg n).comp ((hy.comp measurable_fst).prodMk measurable_snd)).mul hF
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

end Test

/-! ### Matrix entries, §44.1.1 [step:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem slo_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem slo_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem slo_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem slo_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => slo_W_nonneg S i k

private theorem slo_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ Fintype.card ι * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => slo_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

private theorem slo_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (fun l _ => slo_W_nonneg S i l) (Finset.mem_univ k)

private theorem slo_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (slo_W_nonneg S i k) (slo_alpha_nonneg S i)

private theorem slo_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

private theorem slo_P_le_one (S : Matrix ι ι ℂ) (i k : ι) : scatP S i k ≤ 1 :=
  div_le_one_of_le₀ (slo_W_le_alpha S i k) (slo_alpha_nonneg S i)

omit [Fintype ι] in
private theorem slo_S_sq (S : Matrix ι ι ℂ) {k l : ι} (h : k ≠ l) :
    ‖S k l‖ ^ 2 = scatW S k l := by
  rw [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]

private theorem slo_wQ_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k := by
  unfold wQ wAlpha
  exact div_nonneg (slo_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
    slo_W_nonneg S i l) (Finset.sum_nonneg fun l _ => slo_W_nonneg S k l))

private theorem slo_wH_bd (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ wH (scatW S) i k ∧ wH (scatW S) i k ≤ 1 := by
  have hq := slo_wQ_nonneg S i k
  unfold wH
  exact ⟨div_nonneg hq (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- Parseval for the rows of a unitary matrix: `Σ_i ‖Σ_j S_{ij} v_j‖² = Σ_j ‖v_j‖²`. -/
private theorem slo_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (v : ι → H) :
    ∑ i, ‖∑ j, S i j • v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have hu : ∀ j k, ∑ i, star (S i j) * S i k = if j = k then 1 else 0 := by
    intro j k
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) j) k
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  have hre : ∀ w : H, ‖w‖ ^ 2 = (inner ℂ w w).re := fun w => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  simp_rw [hre, ← Complex.re_sum]
  congr 1
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  have key : ∀ i j k, (starRingEnd ℂ) (S i j) * (S i k * inner ℂ (v j) (v k)) =
      (star (S i j) * S i k) * inner ℂ (v j) (v k) := by
    intro i j k
    rw [starRingEnd_apply, mul_assoc]
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hu, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Bessel for the rows `I` and columns `J` of a unitary matrix. -/
private theorem slo_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (I J : Finset ι)
    (a : ι → H) : ∑ i ∈ I, ‖∑ j ∈ J, S i j • a j‖ ^ 2 ≤ ∑ j ∈ J, ‖a j‖ ^ 2 := by
  set v : ι → H := fun j => if j ∈ J then a j else 0 with hv
  have e : ∀ i, ∑ j ∈ J, S i j • a j = ∑ j, S i j • v j := fun i => by
    simp only [hv, smul_ite, smul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ j, ‖v j‖ ^ 2 = ∑ j ∈ J, ‖a j‖ ^ 2 := by
    simp only [hv, apply_ite (fun w : H => ‖w‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [e]
  calc ∑ i ∈ I, ‖∑ j, S i j • v j‖ ^ 2 ≤ ∑ i, ‖∑ j, S i j • v j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => sq_nonneg _
    _ = ∑ j, ‖v j‖ ^ 2 := slo_parseval hS v
    _ = ∑ j ∈ J, ‖a j‖ ^ 2 := e2

/-- `Σ_{j ∈ J} ‖Σ_{k ∈ F} B_{kj} y_k‖² ≤ 4 Σ_{k ∈ F} ‖y_k‖²` for `B = S − 1`, `S` unitary and
symmetric. -/
private theorem slo_bessel_B {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hT : Sᵀ = S) (J F : Finset ι)
    (y : ι → H) : ∑ j ∈ J, ‖∑ k ∈ F, (S - 1) k j • y k‖ ^ 2 ≤ 4 * ∑ k ∈ F, ‖y k‖ ^ 2 := by
  have hsym : ∀ k j, S k j = S j k := fun k j => by
    have := congrFun (congrFun hT j) k
    simpa [Matrix.transpose_apply] using this
  have e : ∀ j, ∑ k ∈ F, (S - 1) k j • y k =
      (∑ k ∈ F, S j k • y k) - (if j ∈ F then y j else 0) := by
    intro j
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, hsym _ j]
    congr 1
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' F j]
  have h2 : ∀ a b : H, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hA := slo_bessel hS J F y
  have hB : ∑ j ∈ J, ‖(if j ∈ F then y j else 0 : H)‖ ^ 2 ≤ ∑ k ∈ F, ‖y k‖ ^ 2 := by
    calc ∑ j ∈ J, ‖(if j ∈ F then y j else 0 : H)‖ ^ 2
        ≤ ∑ j, ‖(if j ∈ F then y j else 0 : H)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ => sq_nonneg _
      _ = ∑ k ∈ F, ‖y k‖ ^ 2 := by
          simp only [apply_ite (fun w : H => ‖w‖ ^ 2), norm_zero, zero_pow two_ne_zero]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ j ∈ J, ‖∑ k ∈ F, (S - 1) k j • y k‖ ^ 2
      ≤ ∑ j ∈ J, (2 * ‖∑ k ∈ F, S j k • y k‖ ^ 2 +
          2 * ‖(if j ∈ F then y j else 0 : H)‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => by rw [e]; exact h2 _ _
    _ = 2 * (∑ j ∈ J, ‖∑ k ∈ F, S j k • y k‖ ^ 2) +
          2 * ∑ j ∈ J, ‖(if j ∈ F then y j else 0 : H)‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * ∑ k ∈ F, ‖y k‖ ^ 2 := by linarith

end Entries

/-! ### The entries `C'_{ij}` and the sphere data -/

section Com

variable {N : ℕ}

private theorem slo_cplx_norm (f : Site N → EuclideanSpace ℝ (Fin 5)) (a : Site N) :
    ‖fsCplx f a‖ = ‖f a‖ := by
  have h : ‖fsCplx f a‖ ^ 2 = ‖f a‖ ^ 2 := by
    simp only [fsCplx, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

end Com

/-! ### The bracket of (44.19) [eq:FS18] -/

section Bracket

variable {X : FSData}

private theorem slo_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧ Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (slo_box_fin _).ne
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
      slo_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

private theorem slo_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΦ : spatialProduct_good X Φ)
    (hΨ : spatialProduct_good X Ψ) (h : ∀ q z, z ∈ Set.Icc 0 X.Z → Φ q z ≤ Ψ q z) :
    X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hi1, hI1⟩ := slo_good_int hA hZ hΦ
  obtain ⟨hi2, hI2⟩ := slo_good_int hA hZ hΨ
  unfold FSData.brk FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono hI1.integrableOn hI2.integrableOn fun q => ?_
  exact intervalIntegral.integral_mono_on hZ (hi1 q) (hi2 q) fun z hz => h q z hz

private theorem slo_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := slo_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := slo_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  rw [← mul_add, ← integral_add I1.integrableOn I2.integrableOn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_add (i1 q) (i2 q))

private theorem slo_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem slo_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem slo_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) : spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

/-- Two integrands that agree on the offsets `[0, Z]` have the same bracket. -/
private theorem slo_brk_congr (hZ : 0 ≤ X.Z) {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → Φ q z = Ψ q z) : X.brk Φ = X.brk Ψ := by
  unfold FSData.brk FSData.avg
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_congr fun z hz => ?_)
  rw [Set.uIcc_of_le hZ] at hz
  exact h q z hz

private theorem slo_slice_meas (hA : X.Admissible) (a : ℤ) : MeasurableSet (X.sliceSet a) := by
  have hb : Measurable fun p : X.Ω × ℝ => X.b₀ p.2 := hA.b₀_meas.comp measurable_snd
  exact (measurableSet_le measurable_const hb).inter (measurableSet_lt hb measurable_const)

/-- Two integrands that agree on `σ_a` and on the offsets of the piece have the same bracket on
the piece. -/
private theorem slo_piece_congr (hA : X.Admissible) (a : ℤ) (c : ℕ)
    {Ψ₁ Ψ₂ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q, q.1 ∈ X.sliceSet a → ∀ z ∈ Set.uIcc 0 (min 1 (X.Z - c)), Ψ₁ q z = Ψ₂ q z) :
    (X.piece a c).brk Ψ₁ = (X.piece a c).brk Ψ₂ := by
  have := hA.fin
  have e : ∀ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ, (X.piece a c).brk Ψ =
      ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev ∩ (X.sliceSet a ×ˢ Set.univ),
        (∫ z in (0 : ℝ)..min 1 (X.Z - c), Ψ q z) ∂(X.κ.prod (volume.restrict (torusBox X.N))) :=
    fun Ψ => by
    change ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev, (∫ z in (0 : ℝ)..min 1 (X.Z - c), Ψ q z)
        ∂((X.κ.restrict (X.sliceSet a)).prod (volume.restrict (torusBox X.N))) = _
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hA.ev_meas]
  rw [e, e]
  congr 1
  refine setIntegral_congr_fun (hA.ev_meas.inter ((slo_slice_meas hA a).prod
    MeasurableSet.univ)) fun q hq => ?_
  exact intervalIntegral.integral_congr fun z hz => h q (Set.mem_prod.1 hq.2).1 z hz

end Bracket

/-! ### Bounds and measurability of the integrands -/

section Good

private theorem slo_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem slo_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem slo_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem slo_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem slo_abs_sum {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, |f a| ≤ M) : |∑ a ∈ s, f a| ≤ Fintype.card ι * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans (slo_sum_bd s hM fun a ha => ⟨abs_nonneg _, h a ha⟩).2

private theorem slo_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}
  {b : α → ℝ} {β : ℝ}

omit [NeZero N] in
private theorem slo_W_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem slo_alpha_meas (hS : ∀ i k, Measurable fun p => S p i k) (i : Site N) :
    Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => slo_W_meas hS i k

private theorem slo_P_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatP (S p) i k :=
  (slo_W_meas hS i k).div (slo_alpha_meas hS i)

private theorem slo_wQ_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wQ (scatW (S w)) i k := by
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := slo_W_meas hS
  unfold wQ wAlpha
  fun_prop

private theorem slo_wH_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wH (scatW (S w)) i k := by
  have := slo_wQ_meas hS i k
  unfold wH
  fun_prop

end Good

/-! ### Bounds on the sphere data and good integrands over the groups -/

section GoodGroups

variable {N : ℕ} [NeZero N]

private theorem slo_B_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i j : Site N) : ‖(S - 1) i j‖ ≤ 2 := by
  rw [Matrix.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖(1 : Matrix (Site N) (Site N) ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  linarith [entry_norm_bound_of_unitary hS i j]

/-- `‖C'_{ij}‖ ≤ 2c` for data of norm at most `c`. -/
private theorem slo_com_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i j : Site N) :
    ‖fsCom S f i j‖ ≤ 2 * c := by
  rw [fsCom, norm_smul]
  have h1 : ‖fsCplx f j - fsCplx f i‖ ≤ 2 * c := by
    refine (norm_sub_le _ _).trans ?_
    rw [slo_cplx_norm, slo_cplx_norm]
    linarith [hf i, hf j]
  calc ‖S i j‖ * ‖fsCplx f j - fsCplx f i‖ ≤ 1 * (2 * c) :=
        mul_le_mul (entry_norm_bound_of_unitary hS i j) h1 (norm_nonneg _) zero_le_one
    _ = 2 * c := one_mul _

/-- `‖Y'_{ik}‖ ≤ (n + 1)c` for data of norm at most `c`, `n` the number of sites. -/
private theorem slo_tv_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i k : Site N) :
    ‖testVar S (fsCplx f) i k‖ ≤ (Fintype.card (Site N) + 1) * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
  unfold testVar
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ l, (S i l * star (S k l)) • fsCplx f l‖ ≤ Fintype.card (Site N) * c := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => ‖(S i l * star (S k l)) • fsCplx f l‖) c fun l _ => by
        rw [norm_smul, norm_mul, norm_star, slo_cplx_norm]
        have h2 := mul_le_mul (entry_norm_bound_of_unitary hS i l)
          (entry_norm_bound_of_unitary hS k l) (norm_nonneg _) zero_le_one
        calc ‖S i l‖ * ‖S k l‖ * ‖f l‖ ≤ 1 * 1 * c :=
              mul_le_mul h2 (hf l) (norm_nonneg _) (by norm_num)
          _ = c := by ring
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  have h2 : ‖(if i = k then fsCplx f i else 0)‖ ≤ c := by
    split_ifs
    · rw [slo_cplx_norm]; exact hf i
    · rw [norm_zero]; exact hc
  linarith

/-- `|Re⟨C'_{ij}, B_{kj}Y'_{ik}⟩| ≤ 2c · 2(n + 1)c`. -/
private theorem slo_T_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i j k : Site N) :
    |(inner ℂ (fsCom S f i j) ((S - 1) k j • testVar S (fsCplx f) i k)).re| ≤
      2 * c * (2 * ((Fintype.card (Site N) + 1) * c)) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine mul_le_mul (slo_com_bd hS hf i j) ?_ (norm_nonneg _) (by positivity)
  rw [norm_smul]
  exact mul_le_mul (slo_B_le hS k j) (slo_tv_bd hS hf i k) (norm_nonneg _) (by norm_num)

omit [NeZero N] in
private theorem slo_sph_le (R : ℝ) (x : ℝ × ℝ) (l : Site N) :
    ‖sphereTest N R x l‖ ≤ |sphereC N R| :=
  (sphere_norm_stereo _ _ _ _).le

/-- `Σ_t Σ_{j ∈ A_t} w_{tj} d_j ≤ M Σ_j d_j` when `Σ_{t ∋ j} w_{tj} ≤ M` and `d ≥ 0`. -/
private theorem slo_swap_w {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Fin n → Finset ι) (w : Fin n → ι → ℝ) (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) {M : ℝ}
    (hM : ∀ j, ∑ t ∈ Finset.univ.filter (fun t => j ∈ A t), w t j ≤ M) :
    ∑ t, ∑ j ∈ A t, w t j * d j ≤ M * ∑ j, d j := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter (fun t => j ∈ A t))
    (fun t j => by simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hM j) (hd j)

variable {X : FSData} {C₀ L₀ : ℝ}

open scoped Classical in
/-- The selections of a family of groups are measurable: a function of the data of the group `t`
that is measurable for fixed cell point and index sets is measurable in (sample, time, centre,
offset). -/
private theorem slo_fam_meas {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) (t : Fin n)
    (H : ℝ → Site X.N → Finset (Site X.N) → Finset (Site X.N) → Finset (Site X.N) →
      Finset (Site X.N) → ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (hH : ∀ o I J L₁ L₂, Measurable fun v : ℝ × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      H v.1 o I J L₁ L₂ v.2) :
    Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      H (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I (Γ t w.1.1 w.2).J
        (Γ t w.1.1 w.2).L₁ (Γ t w.1.1 w.2).L₂ w := by
  have hπ : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => (w.1.1, w.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hR : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => (Γ t w.1.1 w.2).R :=
    (hG.meas_R t).comp hπ
  set e : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ → Site X.N × Finset (Site X.N) × Finset (Site X.N) ×
      Finset (Site X.N) × Finset (Site X.N) :=
    fun w => ((Γ t w.1.1 w.2).o, (Γ t w.1.1 w.2).I, (Γ t w.1.1 w.2).J, (Γ t w.1.1 w.2).L₁,
      (Γ t w.1.1 w.2).L₂) with he
  have hset : ∀ a, MeasurableSet {w | e w = a} := by
    intro a
    have h1 : {w | e w = a} = (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => (w.1.1, w.2)) ⁻¹'
        ({v | (Γ t v.1 v.2).o = a.1} ∩ {v | (Γ t v.1 v.2).I = a.2.1} ∩
          {v | (Γ t v.1 v.2).J = a.2.2.1} ∩ {v | (Γ t v.1 v.2).L₁ = a.2.2.2.1} ∩
          {v | (Γ t v.1 v.2).L₂ = a.2.2.2.2}) := by
      ext w
      simp only [he, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Prod.ext_iff]
      tauto
    rw [h1]
    exact hπ (((((hG.meas_o t a.1).inter (hG.meas_sets t a.2.1).1).inter
      (hG.meas_sets t a.2.2.1).2.1).inter (hG.meas_sets t a.2.2.2.1).2.2.1).inter
      (hG.meas_sets t a.2.2.2.2).2.2.2)
  have heq : (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      H (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I (Γ t w.1.1 w.2).J
        (Γ t w.1.1 w.2).L₁ (Γ t w.1.1 w.2).L₂ w) = fun w => ∑ a : Site X.N × Finset (Site X.N) ×
        Finset (Site X.N) × Finset (Site X.N) × Finset (Site X.N),
      Set.indicator {w | e w = a}
        (fun w => H (Γ t w.1.1 w.2).R a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 w) w := by
    funext w
    rw [Finset.sum_eq_single (e w)]
    · simp [Set.indicator, he]
    · intro a _ ha
      exact Set.indicator_of_notMem (fun h => ha (Set.mem_ofPred_eq ▸ h).symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.measurable_sum _ fun a _ =>
    ((hH a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).comp (hR.prodMk measurable_id)).indicator (hset a)



/-- A sum over the groups of `ψ(R) X'(F)`, with `F` a functional of the group, not depending on
the row numbers, that is measurable and bounded on the sphere data, is a good integrand. -/
private theorem slo_good_grp (hA : X.Admissible) (hβ : 0 ≤ X.beta)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ)
    (F : Matrix (Site X.N) (Site X.N) ℂ → FSGroup X.N → (Site X.N → EuclideanSpace ℝ (Fin 5)) →
      ℝ)
    (hρ : ∀ S (G : FSGroup X.N), F S G = F S (spatialReject_strip G.R G.o G.I G.J G.L₁ G.L₂))
    (hF : ∀ o I J L₁ L₂, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) =>
      F (X.S v.1.2) (spatialReject_strip v.1.1 o I J L₁ L₂) (sphereTest X.N (2 ^ X.m) v.2))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p G x, |F (X.S p) G (sphereTest X.N (2 ^ X.m) x)| ≤ B) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (F (X.S q.1) (Γ t q.1 z))) := by
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (slo_G_bound hg 0 0 0).1.trans (slo_G_bound hg 0 0 0).2
  refine ⟨?_, Fintype.card (Fin n) * (X.beta / 2 *
      (C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * B))), fun q z _ => ?_⟩
  · refine Finset.measurable_sum _ fun t _ => ?_
    have e : ∀ w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ, F (X.S w.1.1) (Γ t w.1.1 w.2) =
        F (X.S w.1.1) (spatialReject_strip (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I
          (Γ t w.1.1 w.2).J (Γ t w.1.1 w.2).L₁ (Γ t w.1.1 w.2).L₂) := fun w => hρ _ _
    simp only [e]
    refine slo_fam_meas hG t
      (fun R o I J L₁ L₂ w => fsPsi X.beta (X.b₀ w.1.1.2 + w.2) R *
        testAt X.N X.m X.g w.1.2 (F (X.S w.1.1) (spatialReject_strip R o I J L₁ L₂)))
            fun o I J L₁ L₂ => ?_
    have hpsi : Measurable fun v : ℝ × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
        fsPsi X.beta (X.b₀ v.2.1.1.2 + v.2.2) v.1 :=
      (slo_psi_meas _).comp (((hA.b₀_meas.comp measurable_snd.fst.fst.snd).add
        measurable_snd.snd).prodMk measurable_fst)
    refine hpsi.mul ?_
    refine slo_tA_meas hg X.m (α := ℝ × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ))
      (y := fun v => v.2.1.2) measurable_snd.fst.snd
      (F := fun v => F (X.S v.2.1.1) (spatialReject_strip v.1 o I J L₁ L₂)) ?_
    exact (hF o I J L₁ L₂).comp ((measurable_fst.fst.prodMk measurable_fst.snd.fst.fst).prodMk
      measurable_snd)
  · refine slo_abs_sum _ (by positivity) fun t _ => ?_
    rw [abs_mul, abs_of_nonneg (slo_psi_nonneg hβ _ _)]
    exact mul_le_mul (slo_psi_le hβ _ _) (slo_tA_bd hg X.m q.2 fun x => hB _ _ x)
      (abs_nonneg _) (by positivity)

end GoodGroups

/-! ### The parts, the local masses and the dyadic scales -/

section Decomp

variable {N : ℕ} [NeZero N]

private theorem slo_part_sum (Bp c₁ : ℝ) (G : FSGroup N) (g : Site N → ℝ) :
    ∑ b : Fin 2, ∑ k ∈ fsPart Bp c₁ G b, g k = ∑ k ∈ spatialReject_K Bp G, g k := by
  rw [Fin.sum_univ_two, ← Finset.sum_filter_add_sum_filter_not (spatialReject_K Bp G)
    (fun k => ∀ l ∈ G.L₁, c₁ * G.R / 3 ≤ ‖siteVec N k - siteVec N l‖)]
  unfold fsPart spatialReject_K
  congr 1

private theorem slo_pi_nonneg (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (b : Fin 2)
    (j l : Site N) : 0 ≤ scatP S j l / fsLmass S G b j :=
  div_nonneg (slo_P_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => slo_P_nonneg _ _ _)

private theorem slo_pi_le (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (b : Fin 2)
    (j l : Site N) {pr : ℝ} (hpr : 0 < pr) (hm : pr ≤ fsLmass S G b j) :
    scatP S j l / fsLmass S G b j ≤ scatP S j l / pr :=
  div_le_div_of_nonneg_left (slo_P_nonneg _ _ _) hpr hm

private theorem slo_amgm {a b ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    a * b ≤ θ / 2 * (a ^ 2 / ρ) + 1 / (2 * θ) * (ρ * b ^ 2) := by
  have h : θ / 2 * (a ^ 2 / ρ) + 1 / (2 * θ) * (ρ * b ^ 2) - a * b =
      (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by
    field_simp
    ring
  have : 0 ≤ (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by positivity
  linarith

end Decomp

section Dyadic

/-- `u ≤ v < 2u` for `v = 2^{⌈log₂ u⌉}` and `u > 0`. -/
private theorem slo_dyad {u : ℝ} (hu : 0 < u) : u ≤ fsDyad u ∧ fsDyad u < 2 * u := by
  unfold fsDyad
  rw [← Real.rpow_intCast]
  have h1 : u = (2 : ℝ) ^ Real.logb 2 u := (Real.rpow_logb two_pos (by norm_num) hu).symm
  constructor
  · conv_lhs => rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil _)
  · calc (2 : ℝ) ^ ((⌈Real.logb 2 u⌉ : ℤ) : ℝ) < (2 : ℝ) ^ (Real.logb 2 u + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.ceil_lt_add_one _)
      _ = 2 * u := by
          rw [Real.rpow_add two_pos, Real.rpow_one, ← h1]
          ring

/-- `Σ_{e ∈ E, 2^e ≤ x} 2^e ≤ 2x` for distinct integer exponents. -/
private theorem slo_dyad_sum (E : Finset ℤ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ e ∈ E.filter (fun e => (2 : ℝ) ^ e ≤ x), (2 : ℝ) ^ e ≤ 2 * x := by
  have key : ∀ s : Finset ℤ, ∀ x : ℝ, 0 ≤ x → (∀ e ∈ s, (2 : ℝ) ^ e ≤ x) →
      ∑ e ∈ s, (2 : ℝ) ^ e ≤ 2 * x := by
    intro s
    induction s using Finset.induction_on_max with
    | empty => intro x hx _; simp; linarith
    | insert a s hlt ih =>
      intro x hx hs
      have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
      rw [Finset.sum_insert ha]
      have h1 : ∑ e ∈ s, (2 : ℝ) ^ e ≤ 2 * (2 : ℝ) ^ (a - 1) :=
        ih _ (by positivity) fun e he => zpow_le_zpow_right₀ one_le_two (by have := hlt e he; omega)
      have h2 : 2 * (2 : ℝ) ^ (a - 1) = 2 ^ a := by
        rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
      have h3 := hs a (Finset.mem_insert_self a s)
      linarith
  exact key _ x hx fun e he => (Finset.mem_filter.1 he).2

end Dyadic

section VPart

variable {N : ℕ} [NeZero N]

/-- `P_{jl} = α_l u_{jl}` for `α_l ≠ 0`. -/
private theorem slo_P_eq (S : Matrix (Site N) (Site N) ℂ) {j l : Site N}
    (hl : scatAlpha S l ≠ 0) : scatP S j l = scatAlpha S l * wQ (scatW S) j l := by
  have hA : wAlpha (scatW S) = scatAlpha S := rfl
  unfold scatP wQ
  rw [hA]
  rcases eq_or_ne (scatAlpha S j) 0 with h | h
  · simp [h]
  · field_simp

/-- `u_{jl} > 0` forces `α_l > 0`. -/
private theorem slo_alpha_pos (S : Matrix (Site N) (Site N) ℂ) {j l : Site N}
    (hu : 0 < wQ (scatW S) j l) : 0 < scatAlpha S l := by
  rcases (slo_alpha_nonneg S l).eq_or_lt with h | h
  · have hA : wAlpha (scatW S) = scatAlpha S := rfl
    unfold wQ at hu
    rw [hA, ← h, mul_zero, div_zero] at hu
    exact absurd hu (lt_irrefl 0)
  · exact h

omit [NeZero N] in
private theorem slo_Lb_mem {G : FSGroup N} {b : Fin 2} {l : Site N} (hl : l ∈ fsLb G b) :
    l ∈ G.L₁ ∨ l ∈ G.L₂ := by
  fin_cases b
  · left; simpa [fsLb] using hl
  · right; simpa [fsLb] using hl

end VPart

/-! ### The charge of the `η`-part by `𝒵`, the third sum of (44.6) -/

section Charge

variable {X : FSData}

private theorem slo_chi_bd (p : X.Ω × ℝ) (i : Site X.N) : 0 ≤ X.chi p i ∧ X.chi p i ≤ 1 := by
  unfold FSData.chi
  split_ifs <;> norm_num

private theorem slo_chi_meas (hA : X.Admissible) (i : Site X.N) :
    Measurable fun p : X.Ω × ℝ => X.chi p i := by
  unfold FSData.chi
  have hd : Measurable fun p : X.Ω × ℝ => rowEn (scatW (X.S p)) (siteVec X.N) i := by
    unfold rowEn
    exact Finset.measurable_sum _ fun k _ => (slo_W_meas hA.meas i k).mul_const _
  refine Measurable.ite (measurableSet_le ?_ (hd.div (slo_alpha_meas hA.meas i)))
    measurable_const measurable_const
  have hb := hA.b₀_meas
  fun_prop

/-- `|D'_i| ≤ 2cα_i` for data of norm at most `c`. -/
private theorem slo_diag_bd {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ}
    (hf : ∀ l, ‖f l‖ ≤ c) (i : Site N) :
    ‖testVar S (fsCplx f) i i‖ ≤ 2 * c * scatAlpha S i := by
  have hrow : ∑ l, S i l * star (S i l) = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  have e : testVar S (fsCplx f) i i =
      ∑ l, (S i l * star (S i l)) • (fsCplx f l - fsCplx f i) := by
    simp only [testVar, ite_true, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hrow, one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  unfold scatAlpha
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases h : i = l
  · subst h
    simp only [sub_self, smul_zero, norm_zero]
    exact mul_nonneg (by linarith [(norm_nonneg _).trans (hf i)]) (slo_W_nonneg _ _ _)
  · rw [norm_smul, norm_mul, norm_star, ← sq, slo_S_sq S h]
    have : ‖fsCplx f l - fsCplx f i‖ ≤ 2 * c := (norm_sub_le _ _).trans
      (by rw [slo_cplx_norm, slo_cplx_norm]; linarith [hf l, hf i])
    nlinarith [slo_W_nonneg S i l]

/-- The integrand of `⟨𝒵⟩` is integrable and nonnegative. -/
private theorem slo_Zint (hA : X.Admissible) :
    Integrable (fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)))
      (X.κ.prod (volume.restrict (torusBox X.N))) ∧
    ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (slo_box_fin _).ne
  set c := |sphereC X.N (2 ^ X.m)|
  set n := (Fintype.card (Site X.N) : ℝ) with hn'
  have hX : ∀ x l, ‖sphereTest X.N (2 ^ X.m) x l‖ ≤ c := fun x l => slo_sph_le _ x l
  have hY2 : ∀ (p : X.Ω × ℝ) x i k, 0 ≤ vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i k ∧
      vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i k ≤ ((n + 1) * c) ^ 2 := by
    intro p x i k
    rw [← testVar_norm_sq]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (slo_tv_bd (hA.unitary p) (hX x) i k) 2⟩
  set BV := n * (4 * c ^ 2 * (n * 4)) + n * (n * (1 * 1 * ((n + 1) * c) ^ 2)) +
    n * (n * (n * (1 * (n * 4) * 1 * 1 * ((n + 1) * c) ^ 2))) with hBV
  have hfs : ∀ (p : X.Ω × ℝ) (x : ℝ × ℝ),
      0 ≤ fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ∧
      fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ≤ BV := by
    intro p x
    have hS := hA.unitary p
    have t1 := slo_sum_bd (Finset.univ : Finset (Site X.N)) (M := 4 * c ^ 2 * (n * 4))
      (by positivity) fun i _ =>
      (show 0 ≤ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ∧ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) from by
        have hχ := slo_chi_bd p i
        have hα := slo_alpha_nonneg (X.S p) i
        have hY0 := (hY2 p x i i).1
        refine ⟨div_nonneg (mul_nonneg hχ.1 hY0) hα, ?_⟩
        rcases hα.eq_or_lt with h | h
        · rw [← h, div_zero]; positivity
        · rw [div_le_iff₀ h]
          have hd : vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i ≤
              (2 * c * scatAlpha (X.S p) i) ^ 2 := by
            rw [← testVar_norm_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (slo_diag_bd hS (hX x) i) 2
          have hαl : scatAlpha (X.S p) i ≤ n * 4 := slo_alpha_le hS i
          have e : (2 * c * scatAlpha (X.S p) i) ^ 2 = 4 * c ^ 2 * scatAlpha (X.S p) i *
              scatAlpha (X.S p) i := by ring
          rw [e] at hd
          have h1 : X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i ≤
              vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i := by nlinarith
          have h2 : 4 * c ^ 2 * scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) :=
            mul_le_mul_of_nonneg_left hαl (by positivity)
          nlinarith)
    have t2 := slo_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      slo_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        slo_mul_bd (slo_mul_bd ⟨le_max_of_le_left (slo_chi_bd p i).1,
          max_le (slo_chi_bd p i).2 (slo_chi_bd p j).2⟩ (slo_wH_bd (X.S p) i j))
          (hY2 p x i j)
    have t3 := slo_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      slo_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        slo_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun k _ =>
          slo_mul_bd (slo_mul_bd (slo_mul_bd (slo_mul_bd (slo_chi_bd p j)
            ⟨slo_alpha_nonneg (X.S p) j, slo_alpha_le hS j⟩) (slo_wH_bd (X.S p) i j))
            (slo_wH_bd (X.S p) j k)) (hY2 p x i k)
    rw [← hn'] at t1 t2 t3
    unfold fsVar
    exact ⟨by linarith [t1.1, t2.1, t3.1], by rw [hBV]; linarith [t1.2, t2.2, t3.2]⟩
  have hm : Measurable fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
    refine slo_tA_meas hg X.m measurable_snd
      (F := fun q f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) ?_
    have hS : ∀ a b, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => X.S v.1.1 a b :=
      fun a b => (hA.meas a b).comp measurable_fst.fst
    have hF : ∀ l, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
      fun l => (slo_F_cont _ l).measurable.comp measurable_snd
    have hY := slo_testVar_meas hS hF
    have hχ : ∀ i, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => X.chi v.1.1 i :=
      fun i => (slo_chi_meas hA i).comp measurable_fst.fst
    have hα := slo_alpha_meas hS
    have hw := slo_wH_meas hS
    unfold fsVar
    simp_rw [← testVar_norm_sq]
    fun_prop
  have h0 : ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := fun q =>
    setIntegral_nonneg (slo_box_meas _) fun x _ =>
      mul_nonneg (slo_G_bound hg _ _ _).1 (hfs q.1 x).1
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable
    (C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * BV)) (ae_of_all _ fun q => ?_), h0⟩
  rw [Real.norm_eq_abs]
  exact slo_tA_bd hg X.m q.2 fun x => by
    rw [abs_of_nonneg (hfs q.1 x).1]; exact (hfs q.1 x).2


private theorem slo_T3_cont {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (j : Site N) : Continuous fun x => spatialReject_T3 S j (sphereTest N R x) := by
  have hY := slo_testVar_cont S (fun l => slo_F_cont (N := N) R l)
  unfold spatialReject_T3
  fun_prop

private theorem slo_T3_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (j : Site N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : 0 ≤ spatialReject_T3 S j f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg
    (slo_alpha_nonneg S j) (slo_wH_bd S i j).1) (slo_wH_bd S j k).1) (sq_nonneg _)

/-- The charge integrand is measurable, nonnegative and bounded. -/
private theorem slo_Phi_good (hA : X.Admissible) (hβ : 0 ≤ X.beta) :
    Measurable (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => spatialReject_Phi X w.1 w.2) ∧
      ∃ M, ∀ q z, 0 ≤ spatialReject_Phi X q z ∧ spatialReject_Phi X q z ≤ M := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  set c := |sphereC X.N (2 ^ X.m)|
  set n := (Fintype.card (Site X.N) : ℝ)
  set BT := C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) *
    (n * (n * (1 * (n * 4) * 1 * 1 * ((n + 1) * c) ^ 2))))
  have hT : ∀ y p j, 0 ≤ testAt X.N X.m X.g y (spatialReject_T3 (X.S p) j) ∧
      testAt X.N X.m X.g y (spatialReject_T3 (X.S p) j) ≤ BT := by
    intro y p j
    have hS := hA.unitary p
    refine ⟨slo_tA_nonneg hg _ _ (slo_T3_nonneg _ j), (le_abs_self _).trans
      (slo_tA_bd hg X.m y fun x => ?_)⟩
    have h := slo_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      slo_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun k _ =>
        slo_mul_bd (slo_mul_bd (slo_mul_bd ⟨slo_alpha_nonneg (X.S p) j, slo_alpha_le hS j⟩
          (slo_wH_bd (X.S p) i j)) (slo_wH_bd (X.S p) j k))
          (show 0 ≤ ‖testVar (X.S p) (fsCplx (sphereTest X.N (2 ^ X.m) x)) i k‖ ^ 2 ∧
            ‖testVar (X.S p) (fsCplx (sphereTest X.N (2 ^ X.m) x)) i k‖ ^ 2 ≤ ((n + 1) * c) ^ 2
            from ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
              (slo_tv_bd hS (fun l => slo_sph_le _ x l) i k) 2⟩)
    unfold spatialReject_T3
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_of_eq (by ring))
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (slo_G_bound hg 0 0 0).1.trans (slo_G_bound hg 0 0 0).2
  have hBT : 0 ≤ BT := by positivity
  refine ⟨?_, n * (1 * ((n * (1 * (X.beta / 2))) * BT)), fun q z => ?_⟩
  · have hS : ∀ a b, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 a b :=
      fun a b => (hA.meas a b).comp measurable_fst.fst
    have hχ : ∀ i, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.chi w.1.1 i :=
      fun i => (slo_chi_meas hA i).comp measurable_fst.fst
    have hP := slo_P_meas hS
    have hψ : ∀ r : ℝ, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
        fsPsi X.beta (X.b₀ w.1.1.2 + w.2) r := fun r =>
      (slo_psi_meas _).comp (((hA.b₀_meas.comp measurable_fst.fst.snd).add
        measurable_snd).prodMk measurable_const)
    have hTm : ∀ j, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => testAt X.N X.m X.g w.1.2
        (spatialReject_T3 (X.S w.1.1) j) := by
      intro j
      refine slo_tA_meas hg X.m measurable_fst.snd
          (F := fun w f => spatialReject_T3 (X.S w.1.1) j f) ?_
      have hS' : ∀ a b, Measurable fun v : (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
          X.S v.1.1.1 a b := fun a b => (hA.meas a b).comp measurable_fst.fst.fst
      have hF : ∀ l, Measurable fun v : (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
          fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
        fun l => (slo_F_cont _ l).measurable.comp measurable_snd
      have hY := slo_testVar_meas hS' hF
      have hw := slo_wH_meas hS'
      have hα := slo_alpha_meas hS'
      unfold spatialReject_T3
      fun_prop
    unfold spatialReject_Phi
    fun_prop
  · unfold spatialReject_Phi
    refine slo_sum_bd _ (by positivity) fun j _ => slo_mul_bd (slo_chi_bd q.1 j)
      (slo_mul_bd (slo_sum_bd _ (by positivity) fun k _ => slo_mul_bd
        ⟨slo_P_nonneg _ _ _, slo_P_le_one _ _ _⟩ ⟨slo_psi_nonneg hβ _ _, slo_psi_le hβ _ _⟩)
        (hT q.2 q.1 j))

private theorem slo_psi_cont (β c r : ℝ) : Continuous fun z => fsPsi β (c + z) r := by
  unfold fsPsi
  split_ifs
  · fun_prop
  · exact continuous_const

/-- `[Σ_j χ_j (Σ_k P_{jk} ψ(r_{jk})) X'(Σ_{i,k} α_j h_{ij} h_{jk}|Y'_{ik}|²)] ≤ ⟨𝒵⟩`, by the third
sum of (44.6) and (44.8) [eq:FS7]. -/
private theorem slo_Phi_Z (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 < X.beta) :
    X.brk (spatialReject_Phi X) ≤ X.Zavg := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hZ := hAmb.Z_pos.le
  obtain ⟨hZi, -⟩ := slo_Zint hA
  unfold FSData.brk FSData.avg FSData.Zavg FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpt : ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ ∫ z in (0 : ℝ)..X.Z, spatialReject_Phi X q z ∧
      ∫ z in (0 : ℝ)..X.Z, spatialReject_Phi X q z ≤ testAt X.N X.m X.g q.2
        (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
    intro q
    obtain ⟨-, M, hM⟩ := slo_Phi_good hA hβ.le
    refine ⟨intervalIntegral.integral_nonneg hZ fun z _ => (hM q z).1, ?_⟩
    set T : Site X.N → ℝ := fun j => testAt X.N X.m X.g q.2 (spatialReject_T3 (X.S q.1) j) with hTd
    have hT0 : ∀ j, 0 ≤ T j := fun j => slo_tA_nonneg hg _ _ (slo_T3_nonneg _ j)
    have e : ∀ z, spatialReject_Phi X q z = ∑ j, ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
        fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ := fun z => by
      unfold spatialReject_Phi
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hI : ∫ z in (0 : ℝ)..X.Z, spatialReject_Phi X q z = ∑ j, ∑ k,
        (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
          ∫ z in (0 : ℝ)..X.Z, fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ := by
      simp_rw [e]
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun j z => ∑ k,
          (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) fun j _ =>
        (continuous_finsetSum _ fun k _ => continuous_const.mul
          (slo_psi_cont _ _ _)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun k z =>
          (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) fun k _ =>
        (continuous_const.mul (slo_psi_cont _ _ _)).intervalIntegrable _ _]
      exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
    have hψ1 : ∀ r : ℝ, ∫ z in (0 : ℝ)..X.Z, fsPsi X.beta (X.b₀ q.1.2 + z) r ≤ 1 := by
      intro r
      rcases lt_or_ge 0 r with hr | hr
      · exact offset_integral hβ hr hZ
      · have : ∀ z, fsPsi X.beta (X.b₀ q.1.2 + z) r = 0 := fun z => by
          unfold fsPsi; rw [ite_eq_right_iff.2 fun h => absurd h (not_lt.2 hr)]
        simp [this]
    have hstep : ∫ z in (0 : ℝ)..X.Z, spatialReject_Phi X q z ≤ ∑ j, X.chi q.1 j * T j := by
      rw [hI]
      refine Finset.sum_le_sum fun j _ => ?_
      have hχT : 0 ≤ X.chi q.1 j * T j := mul_nonneg (slo_chi_bd q.1 j).1 (hT0 j)
      calc ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            ∫ z in (0 : ℝ)..X.Z, fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖
          ≤ ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hψ1 _)
              (mul_nonneg (mul_nonneg (slo_chi_bd q.1 j).1 (slo_P_nonneg _ _ _)) (hT0 j))
        _ = X.chi q.1 j * T j * ∑ k, scatP (X.S q.1) j k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ X.chi q.1 j * T j := by
            simpa using mul_le_mul_of_nonneg_left (slo_sumP_le _ _) hχT
    refine hstep.trans ?_
    have hc : ∀ j, Continuous fun x => X.chi q.1 j * spatialReject_T3 (X.S q.1) j
        (sphereTest X.N (2 ^ X.m) x) := fun j => continuous_const.mul (slo_T3_cont _ _ j)
    have hlin : ∑ j, X.chi q.1 j * T j = testAt X.N X.m X.g q.2
        (fun f => ∑ j, X.chi q.1 j * spatialReject_T3 (X.S q.1) j f) := by
      rw [slo_tA_sum hg _ _ _ (fun j f => X.chi q.1 j * spatialReject_T3 (X.S q.1) j f)
          fun j _ => hc j]
      exact Finset.sum_congr rfl fun j _ => (slo_tA_const_mul _ _ _ _).symm
    rw [hlin]
    refine slo_tA_mono hg _ _ (continuous_finsetSum _ fun j _ => hc j) ?_ fun f => ?_
    · have hY := slo_testVar_cont (X.S q.1) (fun l => slo_F_cont (N := X.N) (2 ^ X.m) l)
      have hcχ : Continuous fun x => fsVar (X.S q.1) (X.chi q.1)
          (fun i k => ‖testVar (X.S q.1) (fsCplx (sphereTest X.N (2 ^ X.m) x)) i k‖ ^ 2) := by
        unfold fsVar
        fun_prop
      refine hcχ.congr fun x => ?_
      congr 1
      funext i k
      exact testVar_norm_sq _ _ i k
    · set f := sphereTest X.N (2 ^ X.m) f
      have hY0 : ∀ i k, 0 ≤ vecYsq (X.S q.1) f i k := fun i k => by
        rw [← testVar_norm_sq]; exact sq_nonneg _
      unfold fsVar spatialReject_T3
      have h1 : 0 ≤ ∑ i, X.chi q.1 i * vecYsq (X.S q.1) f i i / scatAlpha (X.S q.1) i :=
        Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (slo_chi_bd q.1 i).1 (hY0 i i))
          (slo_alpha_nonneg _ _)
      have h2 : 0 ≤ ∑ i, ∑ j, max (X.chi q.1 i) (X.chi q.1 j) * wH (scatW (X.S q.1)) i j *
          vecYsq (X.S q.1) f i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg
          (le_max_of_le_left (slo_chi_bd q.1 i).1) (slo_wH_bd _ i j).1) (hY0 i j)
      have h3 : ∑ j, X.chi q.1 j * ∑ i, ∑ k, scatAlpha (X.S q.1) j * wH (scatW (X.S q.1)) i j *
          wH (scatW (X.S q.1)) j k * ‖testVar (X.S q.1) (fsCplx f) i k‖ ^ 2 =
          ∑ i, ∑ j, ∑ k, X.chi q.1 j * scatAlpha (X.S q.1) j * wH (scatW (X.S q.1)) i j *
            wH (scatW (X.S q.1)) j k * vecYsq (X.S q.1) f i k := by
        simp_rw [Finset.mul_sum, testVar_norm_sq]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      linarith
  exact integral_mono_of_nonneg (ae_of_all _ fun q => (hpt q).1) hZi.integrableOn
    (ae_of_all _ fun q => (hpt q).2)

end Charge

section PieceGroups

variable {X : FSData} {a c₁ pr c C₁ Cg K : ℝ}

/-- `β = 1/h ≤ log 2/8` for `h ≥ 12`. -/
private theorem slo_beta_le (hh : 12 ≤ X.h) : 0 < X.beta ∧ X.beta ≤ Real.log 2 / 8 := by
  have hl := Real.log_two_gt_d9
  unfold FSData.beta
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- The geometry of a group of §44.1.5 [step:FS5]: `R > 0` and `2R/c₁ ≤ R_m`. -/
private theorem slo_geom {Y : FSData} {n : ℕ} {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N}
    (hAmb : Y.Ambient) (hG : Y.GroupHyp Cg Γ) (hc₁ : 0 < c₁)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) (t : Fin n) (p : Y.Ω × ℝ) (z : ℝ)
    (hz : z ∈ Set.Icc 0 Y.Z) : 0 < (Γ t p z).R ∧ 2 * (Γ t p z).R / c₁ ≤ 2 ^ Y.m := by
  obtain ⟨⟨k, hk⟩, hl⟩ := hG.scale t p z hz
  have hR : 0 < (Γ t p z).R := by rw [hk]; positivity
  obtain ⟨-, hw2⟩ := hAmb.window p.2 z hz.1 hz.2
  refine ⟨hR, ?_⟩
  have hlog : Real.logb 2 (2 * (Γ t p z).R / c₁) ≤ Y.m := by
    rw [mul_div_right_comm, Real.logb_mul (by positivity) hR.ne']
    have := (abs_le.1 hl).2
    linarith
  calc 2 * (Γ t p z).R / c₁ = (2 : ℝ) ^ Real.logb 2 (2 * (Γ t p z).R / c₁) :=
        (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
    _ ≤ (2 : ℝ) ^ (Y.m : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
    _ = 2 ^ Y.m := Real.rpow_natCast 2 Y.m

end PieceGroups

/-! ### Good integrands of the tests over the groups -/

section GoodTests

private theorem slo_dyad_meas : Measurable fsDyad := by
  unfold fsDyad Real.logb
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp
    (Int.measurable_ceil.comp (Real.measurable_log.div_const _))

/-- A sum over a filter by a measurable predicate of measurable terms is measurable. -/
private theorem slo_meas_filter {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {p : α → ι → Prop} {_ : ∀ v, DecidablePred (p v)} {g : α → ι → ℝ}
    (hp : ∀ k, Measurable fun v => p v k) (hg : ∀ k, Measurable fun v => g v k) :
    Measurable fun v => ∑ k ∈ s.filter (p v), g v k := by
  simp_rw [Finset.sum_filter]
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_setOfPred.2 (hp k)) (hg k) measurable_const

/-- The same for three successive filters. -/
private theorem slo_meas_filter3 {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {p q r : α → ι → Prop} {_ : ∀ v, DecidablePred (p v)} {_ : ∀ v, DecidablePred (q v)}
    {_ : ∀ v, DecidablePred (r v)} {g : α → ι → ℝ} (hp : ∀ k, Measurable fun v => p v k)
    (hq : ∀ k, Measurable fun v => q v k) (hr : ∀ k, Measurable fun v => r v k)
    (hg : ∀ k, Measurable fun v => g v k) :
    Measurable fun v => ∑ k ∈ ((s.filter (p v)).filter (q v)).filter (r v), g v k := by
  simp_rw [Finset.filter_filter, Finset.sum_filter]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite
    (measurableSet_setOfPred.2 (((hp k).and (hq k)).and (hr k))) (hg k) measurable_const

@[fun_prop]
private theorem slo_mle {α : Type*} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun a => u a ≤ v a :=
  measurableSet_setOfPred.1 (measurableSet_le hu hv)

@[fun_prop]
private theorem slo_mlt {α : Type*} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun a => u a < v a :=
  measurableSet_setOfPred.1 (measurableSet_lt hu hv)

section Bounds

variable {N : ℕ} [NeZero N]

/-- `π_j(l) ≤ 1` on the portions. -/
private theorem slo_pi_le1 (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (b : Fin 2)
    {j l : Site N} (hl : l ∈ fsLb G b) (hu : 0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1) :
    scatP S j l / fsLmass S G b j ≤ 1 := by
  have h : scatP S j l ≤ fsLmass S G b j :=
    Finset.single_le_sum (f := fun l => scatP S j l) (fun _ _ => slo_P_nonneg _ _ _)
      (Finset.mem_filter.2 ⟨hl, hu⟩)
  rcases (slo_P_nonneg S j l).eq_or_lt with h0 | h0
  · rw [← h0, zero_div]; exact zero_le_one
  · exact (div_le_one (h0.trans_le h)).2 h


private theorem slo_ret_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ l, ‖f l‖ ≤ c)
    (Bp c₁ t₁ t₂ : ℝ) (G : FSGroup N) :
    |fsRet S Bp c₁ t₁ t₂ G f| ≤ Fintype.card (Fin 2) * (Fintype.card (Site N) *
      (Fintype.card (Site N) * (1 * (Fintype.card (Site N) * (Fintype.card (Site N) *
        (2 * c * (2 * ((Fintype.card (Site N) + 1) * c)))))))) := by
  unfold fsRet
  refine slo_abs_sum _ (by positivity) fun b _ => slo_abs_sum _ (by positivity) fun l hl =>
    slo_abs_sum _ (by positivity) fun j hj => ?_
  rw [abs_mul, abs_of_nonneg (slo_pi_nonneg _ _ _ _ _)]
  exact mul_le_mul (slo_pi_le1 _ _ _ hl (Finset.mem_filter.1 hj).2)
    (slo_abs_sum _ (by positivity) fun i _ => slo_abs_sum _ (by positivity) fun k _ =>
      slo_T_bd hS hf i j k) (abs_nonneg _) zero_le_one

private theorem slo_Yk_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (_hc : 0 ≤ c) (hf : ∀ l, ‖f l‖ ≤ c)
    (Bp : ℝ) (G : FSGroup N) :
    |spatialReject_Yk Bp S G f| ≤ Fintype.card (Site N) * (Fintype.card (Site N) *
      ((Fintype.card (Site N) + 1) * c) ^ 2) := by
  have h := slo_sum_bd G.I (by positivity) fun i _ => slo_sum_bd (spatialReject_K Bp G)
    (by positivity) fun k _ =>
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (slo_tv_bd hS hf i k) 2⟩
  unfold spatialReject_Yk
  rw [abs_of_nonneg h.1]
  exact h.2


end Bounds

variable {X : FSData}

/-- The entries of `B = S − 1`, of `C'`, of `Y'`, and `u`, `h`, `P` are measurable in
(scale, sample, time, centre). -/
private theorem slo_atoms (hA : X.Admissible) :
    (∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) => (X.S v.1.2 - 1) a b) ∧
    (∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) =>
      fsCom (X.S v.1.2) (sphereTest X.N (2 ^ X.m) v.2) a b) ∧
    (∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) =>
      testVar (X.S v.1.2) (fsCplx (sphereTest X.N (2 ^ X.m) v.2)) a b) ∧
    (∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) => wQ (scatW (X.S v.1.2)) a b) ∧
    (∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) => wH (scatW (X.S v.1.2)) a b) ∧
    (∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) => scatP (X.S v.1.2) a b) := by
  have hS : ∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) => X.S v.1.2 a b :=
    fun a b => (hA.meas a b).comp measurable_fst.snd
  have hF : ∀ l, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) =>
      fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
    fun l => (slo_F_cont _ l).measurable.comp measurable_snd
  refine ⟨fun a b => ?_, fun a b => ?_, slo_testVar_meas hS hF, slo_wQ_meas hS, slo_wH_meas hS,
    slo_P_meas hS⟩
  · simp only [Matrix.sub_apply]
    exact (hS a b).sub measurable_const
  · unfold fsCom
    fun_prop

variable {Cg : ℝ} {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}

private theorem slo_good_ret (hA : X.Admissible) (hβ : 0 ≤ X.beta) (hG : X.GroupHyp Cg Γ)
    (Bp c₁ t₁ t₂ : ℝ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => fsRet (X.S q.1) Bp c₁ t₁ t₂ (Γ t q.1 z) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hB, hU, hY, hwQ, hwH, hP⟩ := slo_atoms hA
  have hd := slo_dyad_meas
  have hc := abs_nonneg (sphereC X.N (2 ^ X.m))
  refine slo_good_grp hA hβ hg hG (fun S G f => fsRet S Bp c₁ t₁ t₂ G f) (fun S G => rfl)
    (fun o I J L₁ L₂ => ?_) (by positivity) fun p G x =>
      slo_ret_bd (hA.unitary p) hc (fun l => slo_sph_le _ x l) Bp c₁ t₁ t₂ G
  simp only [fsRet, fsPart, fsLmass, fsLb, spatialReject_strip]
  refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun l _ =>
    slo_meas_filter _ (fun j => by fun_prop) fun j => Measurable.mul ((hP _ _).div
      (slo_meas_filter _ (fun l' => by fun_prop) fun l' => hP _ _))
      (slo_meas_filter _ (fun i => by fun_prop) fun i => slo_meas_filter3 _ (fun k => by fun_prop)
        (fun k => by fun_prop) (fun k => by fun_prop) fun k => ?_)
  exact (Complex.continuous_re.comp continuous_inner).measurable.comp
    ((hU _ _).prodMk ((hB _ _).smul (hY _ _)))

private theorem slo_good_Yk (hA : X.Admissible) (hβ : 0 ≤ X.beta) (hG : X.GroupHyp Cg Γ)
    (Bp : ℝ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => spatialReject_Yk Bp (X.S q.1) (Γ t q.1 z) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨-, -, hY, -, -, -⟩ := slo_atoms hA
  have hc := abs_nonneg (sphereC X.N (2 ^ X.m))
  refine slo_good_grp hA hβ hg hG (fun S G f => spatialReject_Yk Bp S G f) (fun S G => rfl)
    (fun o I J L₁ L₂ => ?_) (by positivity) fun p G x =>
      slo_Yk_bd (hA.unitary p) hc (fun l => slo_sph_le _ x l) Bp G
  simp only [spatialReject_Yk, spatialReject_K, spatialReject_strip]
  exact Finset.measurable_sum _ fun i _ => slo_meas_filter _ (fun k => by fun_prop)
    fun k => (hY _ _).norm.pow_const 2

/-- A good integrand of `X`, shifted by `c`, is a good integrand of the piece `X[a, c]`. -/
private theorem slo_good_shift {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ)
    (a : ℤ) (c : ℕ) : spatialProduct_good (X.piece a c) (fun q z => Φ q (c + z)) := by
  obtain ⟨hm, M, hM⟩ := h
  refine ⟨hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)), M,
    fun q z hz => hM q _ ⟨add_nonneg (Nat.cast_nonneg c) hz.1, ?_⟩⟩
  have h2 : z ≤ min 1 (X.Z - c) := hz.2
  have := min_le_right 1 (X.Z - c)
  linarith

/-- Monotonicity of the bracket on a piece, from the inequality on the slice. -/
private theorem slo_piece_mono (hA : X.Admissible) (a : ℤ) (c : ℕ) (hZ : 0 ≤ (X.piece a c).Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΦ : spatialProduct_good (X.piece a c) Φ)
    (hΨ : spatialProduct_good (X.piece a c) Ψ)
    (h : ∀ q z, q.1 ∈ X.sliceSet a → z ∈ Set.Icc 0 (X.piece a c).Z → Φ q z ≤ Ψ q z) :
    (X.piece a c).brk Φ ≤ (X.piece a c).brk Ψ := by
  have hs : MeasurableSet {w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ | w.1.1 ∈ X.sliceSet a} :=
    (slo_slice_meas hA a).preimage measurable_fst.fst
  have hg : ∀ {Θ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}, spatialProduct_good (X.piece a c) Θ →
      spatialProduct_good (X.piece a c)
        (fun q z => if q.1 ∈ X.sliceSet a then Θ q z else 0) := by
    intro Θ hΘ
    obtain ⟨hm, M, hM⟩ := hΘ
    refine ⟨Measurable.ite hs hm measurable_const, M, fun q z hz => ?_⟩
    dsimp only
    split_ifs
    · exact hM q z hz
    · simpa using (abs_nonneg _).trans (hM q z hz)
  rw [slo_piece_congr hA a c (Ψ₁ := Φ)
      (Ψ₂ := fun q z => if q.1 ∈ X.sliceSet a then Φ q z else 0)
      fun q hq z _ => by simp only [hq, ite_true],
    slo_piece_congr hA a c (Ψ₁ := Ψ) (Ψ₂ := fun q z => if q.1 ∈ X.sliceSet a then Ψ q z else 0)
      fun q hq z _ => by simp only [hq, ite_true]]
  refine slo_brk_mono (FSData.piece_admissible hA a c) hZ (hg hΦ) (hg hΨ) fun q z hz => ?_
  split_ifs with hq
  · exact h q z hq hz
  · exact le_rfl

end GoodTests

section PieceTest

variable {X : FSData} {a c₁ pr c C₁ Cg K : ℝ}

/-- On a piece, `[Σ ψ(R) Σ_{i ∈ I, k ∈ 𝒦} |Y'_{ik}|²]` is the bracket of (44.13) [eq:FS12] with
`ρ = 1` on `I`. -/
private theorem slo_Yk_piece {Y : FSData} (hA : Y.Admissible) (hAmb : Y.Ambient) {n : ℕ}
    {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N} (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ)
    {Cpe : ℝ} (hPE : Y.brk (fun q z => ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec Y.N k - siteVec Y.N (Γ t q.1 z).o‖ ≤
            Y.Bp ^ (20 : ℝ) * (Γ t q.1 z).R),
            testAt Y.N Y.m Y.g q.2 (fun f => vecYsq (Y.S q.1) f i k)) ≤
        Cpe * (Y.FF + Y.Bp ^ (-(56 : ℝ)))) :
    Y.testBrk Γ (spatialReject_Yk Y.Bp) ≤ Cpe * (Y.FF + Y.Bp ^ (-(56 : ℝ))) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  refine le_of_eq_of_le ?_ hPE
  unfold FSData.testBrk
  refine slo_brk_congr hAmb.Z_pos.le fun q z hz => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  obtain ⟨-, hCt⟩ := hC q.1 z hz
  obtain ⟨hρ, -⟩ := hCt t
  have hc : ∀ i k, Continuous fun x =>
      ‖testVar (Y.S q.1) (fsCplx (sphereTest Y.N (2 ^ Y.m) x)) i k‖ ^ 2 := fun i k =>
    (slo_testVar_cont (Y.S q.1) (fun l => slo_F_cont (N := Y.N) (2 ^ Y.m) l) i k).norm.pow 2
  calc testAt Y.N Y.m Y.g q.2 (spatialReject_Yk Y.Bp (Y.S q.1) (Γ t q.1 z))
      = ∑ i ∈ (Γ t q.1 z).I, testAt Y.N Y.m Y.g q.2 (fun f =>
          ∑ k ∈ spatialReject_K Y.Bp (Γ t q.1 z), ‖testVar (Y.S q.1) (fsCplx f) i k‖ ^ 2) :=
        slo_tA_sum hg Y.m q.2 _ (fun i f => ∑ k ∈ spatialReject_K Y.Bp (Γ t q.1 z),
          ‖testVar (Y.S q.1) (fsCplx f) i k‖ ^ 2) fun i _ =>
            continuous_finsetSum _ fun k _ => hc i k
    _ = _ := Finset.sum_congr rfl fun i hi => by
        rw [hρ i hi, one_mul, slo_tA_sum hg Y.m q.2 _
          (fun k f => ‖testVar (Y.S q.1) (fsCplx f) i k‖ ^ 2) fun k _ => hc i k]
        simp only [testVar_norm_sq, spatialReject_K]

end PieceTest

/-! ### The optimization in `ε` and the small remainder -/

section Assembly

/-- `V ≤ εA + B/ε` for all `ε > 0` gives `V ≤ 2√(AB)`. -/
private theorem slo_sqrt {V A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → V ≤ ε * A + B / ε) : V ≤ 2 * Real.sqrt (A * B) := by
  by_contra hV
  push Not at hV
  have hs := Real.sqrt_nonneg (A * B)
  have hV0 : 0 < V := by linarith
  rcases hA.eq_or_lt with hA0 | hA0
  · have h1 := h ((B + 1) * 2 / V) (by positivity)
    rw [← hA0, mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h2 : B * V / ((B + 1) * 2) < V := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  rcases hB.eq_or_lt with hB0 | hB0
  · have h1 := h (V / (2 * A)) (by positivity)
    have h2 : V / (2 * A) * A = V / 2 := by field_simp
    rw [← hB0, zero_div, add_zero, h2] at h1
    linarith
  · have hsA := Real.sqrt_pos.2 hA0
    have hsB := Real.sqrt_pos.2 hB0
    have h1 := h (Real.sqrt B / Real.sqrt A) (div_pos hsB hsA)
    have eA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
    have eB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
    have e1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt A * Real.sqrt B := by
      calc Real.sqrt B / Real.sqrt A * A =
          Real.sqrt B / Real.sqrt A * (Real.sqrt A * Real.sqrt A) := by rw [eA]
        _ = Real.sqrt A * Real.sqrt B := by field_simp
    have e2 : B / (Real.sqrt B / Real.sqrt A) = Real.sqrt A * Real.sqrt B := by
      calc B / (Real.sqrt B / Real.sqrt A) =
          (Real.sqrt B * Real.sqrt B) / (Real.sqrt B / Real.sqrt A) := by rw [eB]
        _ = Real.sqrt A * Real.sqrt B := by field_simp
    rw [e1, e2] at h1
    rw [Real.sqrt_mul hA] at hV
    linarith

/-- `3𝓑² 𝓑⁻⁵⁶ ≤ 𝓑⁻⁴` for `𝓑 ≥ 3`. -/
private theorem slo_bp_small {x : ℝ} (hx : 3 ≤ x) :
    3 * x ^ 2 * x ^ (-(56 : ℝ)) ≤ x ^ (-(4 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have e56 : x ^ (-(56 : ℝ)) = (x ^ 56)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (56 : ℝ) = ((56 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h50 : x ≤ x ^ 50 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : 3 * x ^ 2 * x ^ 4 ≤ x ^ 56 := by
    calc 3 * x ^ 2 * x ^ 4 = 3 * x ^ 6 := by ring
      _ ≤ x ^ 50 * x ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 56 := by ring
  rw [e56, e4, show 3 * x ^ 2 * (x ^ 56)⁻¹ = 3 * x ^ 2 / x ^ 56 by ring,
    div_le_iff₀ (by positivity)]
  calc 3 * x ^ 2 = 3 * x ^ 2 * x ^ 4 / x ^ 4 := by field_simp
    _ ≤ x ^ 56 / x ^ 4 := div_le_div_of_nonneg_right key (by positivity)
    _ = (x ^ 4)⁻¹ * x ^ 56 := by ring

end Assembly

/-! ### The retained terms at one point -/

/-- The witness term `Σ_b Σ_{l ∈ L_b} Σ_{i,k} α_l h_{il} h_{lk} |Y'_{ik}|²` of the retained terms
of §44.1.6 [step:FS6], over the portions `L₁, L₂` of a group. -/
def spatialLower_Ch {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ b : Fin 2, ∑ l ∈ fsLb G b, spatialReject_T3 S l f

section RetPoint

variable {N : ℕ} [NeZero N]

/-- `h_{ik} = h_{ki}` for symmetric `S`. -/
private theorem slo_wH_symm {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) (i k : Site N) :
    wH (scatW S) i k = wH (scatW S) k i := by
  unfold wH wQ
  rw [slo_W_symm hT i k, mul_comm (wAlpha (scatW S) i)]

/-- `min(a, b) ≤ δ/2 + ab/(2δ)` for `a, b ≥ 0` and `δ > 0`. -/
private theorem slo_min_amgm {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    min a b ≤ δ / 2 + a * b / (2 * δ) := by
  set m := min a b with hm
  have hm0 : 0 ≤ m := le_min ha hb
  have hmm : m * m ≤ a * b := mul_le_mul (min_le_left a b) (min_le_right a b) hm0 ha
  have h1 : m * m / (2 * δ) ≤ a * b / (2 * δ) := div_le_div_of_nonneg_right hmm (by positivity)
  have h2 : m ≤ δ / 2 + m * m / (2 * δ) := by
    have e : δ / 2 + m * m / (2 * δ) - m = (δ - m) ^ 2 / (2 * δ) := by
      field_simp
      ring
    have : 0 ≤ (δ - m) ^ 2 / (2 * δ) := by positivity
    linarith
  linarith

/-- `Σ_{e ∈ E, t₁2^e ≤ x, t₂2^e ≤ y} 2^e ≤ 2 min(x, y)/min(t₁, t₂)` for distinct exponents. -/
private theorem slo_dyad_two (E : Finset ℤ) {t₁ t₂ x y : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ e ∈ E.filter (fun e => t₁ * (2 : ℝ) ^ e ≤ x ∧ t₂ * (2 : ℝ) ^ e ≤ y), (2 : ℝ) ^ e ≤
      2 * (min x y / min t₁ t₂) := by
  have htm : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => by positivity)
    (slo_dyad_sum E (div_nonneg (le_min hx hy) htm.le))
  intro e he
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  rw [le_div_iff₀ htm, mul_comm]
  have h2 : (0 : ℝ) ≤ 2 ^ e := by positivity
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left t₁ t₂) h2).trans he.2.1)
    ((mul_le_mul_of_nonneg_right (min_le_right t₁ t₂) h2).trans he.2.2)

/-- The rows of the retained terms of one portion `l` over the dyadic scales `v = 2^e`:
`Σ_e α_l v Σ_{i ∈ I, h_{il} ≥ t₁v} Σ_{k ∈ F, h_{kl} ≥ t₂v} Z_{ik}` is at most
`(2/min(t₁, t₂))((δ/2) α_l Σ_{I × F} Z + (1/(2δ)) Σ_{i,k} α_l h_{il} h_{lk} Z_{ik})`, by the dyadic
sum and `min(h_{il}, h_{lk}) ≤ δ/2 + h_{il} h_{lk}/(2δ)`. -/
private theorem slo_Ybl {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) (I F : Finset (Site N))
    (l : Site N) (E : Finset ℤ) {t₁ t₂ δ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hδ : 0 < δ)
    (Z : Site N → Site N → ℝ) (hZ : ∀ i k, 0 ≤ Z i k) :
    ∑ e ∈ E, scatAlpha S l * (2 : ℝ) ^ e *
      ∑ i ∈ I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l),
        ∑ k ∈ F.filter (fun k => t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l), Z i k ≤
      2 / min t₁ t₂ * (δ / 2 * scatAlpha S l * (∑ i ∈ I, ∑ k ∈ F, Z i k) +
        1 / (2 * δ) * ∑ i, ∑ k, scatAlpha S l * wH (scatW S) i l * wH (scatW S) l k * Z i k) := by
  have htm : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hα := slo_alpha_nonneg S l
  set p : ℤ → Site N → Site N → Prop := fun e i k =>
    t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l ∧ t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l with hp
  have e0 : ∀ e : ℤ, scatAlpha S l * (2 : ℝ) ^ e *
      ∑ i ∈ I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l),
        ∑ k ∈ F.filter (fun k => t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l), Z i k =
      ∑ i ∈ I, ∑ k ∈ F, if p e i k then Z i k * (scatAlpha S l * (2 : ℝ) ^ e) else 0 := by
    intro e
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l
    · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h2 : t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]; ring
      · rw [if_neg h2, if_neg fun h => h2 h.2]
    · rw [if_neg h1]
      exact (Finset.sum_eq_zero fun k _ => if_neg fun h => h1 h.1).symm
  have e1 : ∑ e ∈ E, scatAlpha S l * (2 : ℝ) ^ e *
      ∑ i ∈ I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l),
        ∑ k ∈ F.filter (fun k => t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l), Z i k =
      ∑ i ∈ I, ∑ k ∈ F, Z i k * (scatAlpha S l *
        ∑ e ∈ E.filter (fun e => p e i k), (2 : ℝ) ^ e) := by
    rw [Finset.sum_congr rfl fun e _ => e0 e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [e1]
  have hterm : ∀ i k, Z i k * (scatAlpha S l *
      ∑ e ∈ E.filter (fun e => p e i k), (2 : ℝ) ^ e) ≤
      2 / min t₁ t₂ * (δ / 2 * scatAlpha S l * Z i k + 1 / (2 * δ) *
        (scatAlpha S l * wH (scatW S) i l * wH (scatW S) l k * Z i k)) := by
    intro i k
    have hh1 := slo_wH_bd S i l
    have hh2 := slo_wH_bd S k l
    have hd := slo_dyad_two E ht₁ ht₂ hh1.1 hh2.1
    have hm := slo_min_amgm hh1.1 hh2.1 hδ
    rw [slo_wH_symm hT l k]
    have hαZ : 0 ≤ scatAlpha S l * Z i k := mul_nonneg hα (hZ i k)
    calc Z i k * (scatAlpha S l * ∑ e ∈ E.filter (fun e => p e i k), (2 : ℝ) ^ e)
        ≤ Z i k * (scatAlpha S l * (2 * (min (wH (scatW S) i l) (wH (scatW S) k l) /
            min t₁ t₂))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hα) (hZ i k)
      _ = 2 / min t₁ t₂ * (scatAlpha S l * Z i k) *
            min (wH (scatW S) i l) (wH (scatW S) k l) := by ring
      _ ≤ 2 / min t₁ t₂ * (scatAlpha S l * Z i k) *
            (δ / 2 + wH (scatW S) i l * wH (scatW S) k l / (2 * δ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have hW : ∀ i k, 0 ≤ scatAlpha S l * wH (scatW S) i l * wH (scatW S) l k * Z i k := fun i k =>
    mul_nonneg (mul_nonneg (mul_nonneg hα (slo_wH_bd S i l).1) (slo_wH_bd S l k).1) (hZ i k)
  have hsub : ∑ i ∈ I, ∑ k ∈ F, scatAlpha S l * wH (scatW S) i l * wH (scatW S) l k * Z i k ≤
      ∑ i, ∑ k, scatAlpha S l * wH (scatW S) i l * wH (scatW S) l k * Z i k :=
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      fun k _ _ => hW i k).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        fun i _ _ => Finset.sum_nonneg fun k _ => hW i k)
  calc ∑ i ∈ I, ∑ k ∈ F, Z i k * (scatAlpha S l *
        ∑ e ∈ E.filter (fun e => p e i k), (2 : ℝ) ^ e)
      ≤ ∑ i ∈ I, ∑ k ∈ F, 2 / min t₁ t₂ * (δ / 2 * scatAlpha S l * Z i k + 1 / (2 * δ) *
          (scatAlpha S l * wH (scatW S) i l * wH (scatW S) l k * Z i k)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k
    _ = 2 / min t₁ t₂ * (δ / 2 * scatAlpha S l * (∑ i ∈ I, ∑ k ∈ F, Z i k) + 1 / (2 * δ) *
          ∑ i ∈ I, ∑ k ∈ F, scatAlpha S l * wH (scatW S) i l * wH (scatW S) l k * Z i k) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by
        gcongr

/-- `Σ_{l ∈ s} c (d a_l T + e b_l) = c (d (Σ_{l ∈ s} a_l) T + e Σ_{l ∈ s} b_l)`. -/
private theorem slo_lin {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (c d e T : ℝ) :
    ∑ l ∈ s, c * (d * a l * T + e * b l) = c * (d * (∑ l ∈ s, a l) * T + e * ∑ l ∈ s, b l) := by
  have h1 : d * (∑ l ∈ s, a l) * T = ∑ l ∈ s, d * a l * T := by
    rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : e * ∑ l ∈ s, b l = ∑ l ∈ s, e * b l := Finset.mul_sum _ _ _
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]

/-- The retained terms of one portion `l` of the part `b`: by `‖B‖_op ≤ 2` on the subrectangles
`I_{lv} × J_{lv}` of the dyadic scales `v = 2^e` and the weight `α_l v`, at most
`(ε/2) Σ_{j ∈ J_l} (P_{jl}/p²) Σ_{i ∈ I} |U_{ij}|² +
(2/ε) Σ_e α_l 2^e Σ_{i ∈ I_{lv}, k ∈ F_{lv}} |Y'_{ik}|²`. -/
private theorem slo_ret_bl {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hT : Sᵀ = S) (Bp c₁ t₁ t₂ : ℝ) (G : FSGroup N) (b : Fin 2) (l : Site N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) {pr ε : ℝ} (hpr : 0 < pr) (hε : 0 < ε)
    (hmass : ∀ j ∈ G.J, pr ≤ fsLmass S G b j) :
    ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
            (fun k => t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          spatialReject_T S f i j k ≤
      ε / 2 * (∑ j ∈ spatialReject_JS S G l, scatP S j l / pr ^ 2 *
          ∑ i ∈ G.I, ‖fsCom S f i j‖ ^ 2) +
      2 / ε * ∑ e ∈ (spatialReject_JS S G l).image
          (fun j => ⌈Real.logb 2 (wQ (scatW S) j l)⌉),
        scatAlpha S l * (2 : ℝ) ^ e *
          ∑ i ∈ G.I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l),
            ∑ k ∈ (fsPart Bp c₁ G b).filter (fun k => t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l),
              ‖testVar S (fsCplx f) i k‖ ^ 2 := by
  set ex : Site N → ℤ := fun j => ⌈Real.logb 2 (wQ (scatW S) j l)⌉ with hex
  set E := (spatialReject_JS S G l).image ex with hE
  have hmaps : ∀ j ∈ spatialReject_JS S G l, ex j ∈ E := fun j hj => Finset.mem_image_of_mem ex hj
  set π : Site N → ℝ := fun j => scatP S j l / fsLmass S G b j with hπ
  have hd : ∀ j, fsDyad (wQ (scatW S) j l) = (2 : ℝ) ^ ex j := fun j => rfl
  set Ie : ℤ → Finset (Site N) := fun e =>
    G.I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l) with hIe
  set Ke : ℤ → Finset (Site N) := fun e =>
    (fsPart Bp c₁ G b).filter (fun k => t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l) with hKe
  set Je : ℤ → Finset (Site N) := fun e => (spatialReject_JS S G l).filter
      (fun j => ex j = e) with hJe
  set Q : Site N → ℝ := fun j => scatP S j l / pr ^ 2 * ∑ i ∈ G.I, ‖fsCom S f i j‖ ^ 2 with hQ
  set Yv : Site N → Site N → ℝ := fun i k => ‖testVar S (fsCplx f) i k‖ ^ 2 with hYv
  have hL : ∑ j ∈ spatialReject_JS S G l, π j *
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
            (fun k => t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          spatialReject_T S f i j k =
      ∑ e ∈ E, ∑ j ∈ Je e, π j * ∑ i ∈ Ie e, ∑ k ∈ Ke e, spatialReject_T S f i j k := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j hj => ?_
    have hje : ex j = e := (Finset.mem_filter.1 hj).2
    simp only [hd, hje, hIe, hKe]
  have hA : ∑ j ∈ spatialReject_JS S G l, Q j = ∑ e ∈ E, ∑ j ∈ Je e, Q j :=
    (Finset.sum_fiberwise_of_maps_to hmaps Q).symm
  have hper : ∀ e ∈ E, ∑ j ∈ Je e, π j * ∑ i ∈ Ie e, ∑ k ∈ Ke e, spatialReject_T S f i j k ≤
      ε / 2 * (∑ j ∈ Je e, Q j) + 2 / ε * (scatAlpha S l * (2 : ℝ) ^ e *
        ∑ i ∈ Ie e, ∑ k ∈ Ke e, Yv i k) := by
    intro e he
    obtain ⟨j₀, hj₀, -⟩ := Finset.mem_image.1 he
    have hαl : 0 < scatAlpha S l := slo_alpha_pos S (Finset.mem_filter.1 hj₀).2.1
    set w := scatAlpha S l * (2 : ℝ) ^ e with hw
    have hw0 : 0 < w := by positivity
    set y : Site N → Site N → EuclideanSpace ℂ (Fin 5) := fun i j =>
      ∑ k ∈ Ke e, (S - 1) k j • testVar S (fsCplx f) i k with hy
    have hsum : ∑ j ∈ Je e, π j * ∑ i ∈ Ie e, ∑ k ∈ Ke e, spatialReject_T S f i j k =
        ∑ i ∈ Ie e, ∑ j ∈ Je e, π j * (inner ℂ (fsCom S f i j) (y i j)).re := by
      simp only [hy, spatialReject_T, inner_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]
    have hπ0 : ∀ j, 0 ≤ π j := fun j => slo_pi_nonneg S G b j l
    have hterm : ∀ i j, π j * (inner ℂ (fsCom S f i j) (y i j)).re ≤
        ε / 2 * ((π j * ‖fsCom S f i j‖) ^ 2 / w) + 1 / (2 * ε) * (w * ‖y i j‖ ^ 2) := by
      intro i j
      calc π j * (inner ℂ (fsCom S f i j) (y i j)).re ≤ π j * ‖fsCom S f i j‖ * ‖y i j‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
              (norm_inner_le_norm _ _)) (hπ0 j)
        _ ≤ _ := slo_amgm hw0 hε
    have hπQ : ∀ j ∈ Je e, ∀ i, (π j * ‖fsCom S f i j‖) ^ 2 / w ≤
        scatP S j l / pr ^ 2 * ‖fsCom S f i j‖ ^ 2 := by
      intro j hj i
      have hjS := (Finset.mem_filter.1 hj).1
      have hjJ := (Finset.mem_filter.1 hjS).1
      have hu := (Finset.mem_filter.1 hjS).2
      have hje : ex j = e := (Finset.mem_filter.1 hj).2
      have hP0 := slo_P_nonneg S j l
      have hπP : π j ≤ scatP S j l / pr := slo_pi_le S G b j l hpr (hmass j hjJ)
      have hPw : scatP S j l ≤ w := by
        rw [slo_P_eq S hαl.ne', hw]
        refine mul_le_mul_of_nonneg_left ?_ hαl.le
        rw [← hje]
        exact (slo_dyad hu.1).1
      have hπ2 : π j ^ 2 / w ≤ scatP S j l / pr ^ 2 := by
        rw [div_le_div_iff₀ hw0 (by positivity)]
        have h1 : π j ^ 2 ≤ (scatP S j l / pr) ^ 2 := pow_le_pow_left₀ (hπ0 j) hπP 2
        have h2 : (scatP S j l / pr) ^ 2 * pr ^ 2 = scatP S j l * scatP S j l := by
          field_simp
        nlinarith [mul_le_mul_of_nonneg_left hPw hP0]
      calc (π j * ‖fsCom S f i j‖) ^ 2 / w = π j ^ 2 / w * ‖fsCom S f i j‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hπ2 (sq_nonneg _)
    have hsplit := Finset.sum_le_sum fun i (_ : i ∈ Ie e) =>
      Finset.sum_le_sum fun j (_ : j ∈ Je e) => hterm i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsplit
    have hU : ∑ i ∈ Ie e, ∑ j ∈ Je e, (π j * ‖fsCom S f i j‖) ^ 2 / w ≤ ∑ j ∈ Je e, Q j := by
      calc _ ≤ ∑ i ∈ Ie e, ∑ j ∈ Je e, scatP S j l / pr ^ 2 * ‖fsCom S f i j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hπQ j hj i
        _ ≤ ∑ i ∈ G.I, ∑ j ∈ Je e, scatP S j l / pr ^ 2 * ‖fsCom S f i j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
              Finset.sum_nonneg fun j _ =>
                mul_nonneg (div_nonneg (slo_P_nonneg _ _ _) (by positivity)) (sq_nonneg _)
        _ = ∑ j ∈ Je e, Q j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hY : ∑ i ∈ Ie e, ∑ j ∈ Je e, ‖y i j‖ ^ 2 ≤ 4 * ∑ i ∈ Ie e, ∑ k ∈ Ke e, Yv i k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        slo_bessel_B hS hT (Je e) (Ke e) (fun k => testVar S (fsCplx f) i k)
    have h1 := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ε / 2)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hw0.le)
      (by positivity : (0 : ℝ) ≤ 1 / (2 * ε))
    have e3 : 1 / (2 * ε) * (w * (4 * ∑ i ∈ Ie e, ∑ k ∈ Ke e, Yv i k)) =
        2 / ε * (w * ∑ i ∈ Ie e, ∑ k ∈ Ke e, Yv i k) := by
      field_simp
      ring
    linarith
  rw [hL, hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hper

/-- The retained terms of a group at one point, §44.1.6 [step:FS6]: with `m_j ≥ p` on `J` and
`Σ_{l ∈ L_b} α_l ≤ κ`, for all `ε, δ > 0`,
`retained ≤ (ε/p²) ‖U‖² + (2/(ε min(t₁, t₂)))(δκ Σ_{I × 𝒦} |Y'|²
+ (1/δ) Σ_{b, l ∈ L_b} α_l h h |Y'|²)`. -/
private theorem slo_ret_pt {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hT : Sᵀ = S) (Bp c₁ t₁ t₂ : ℝ) (G : FSGroup N) (f : Site N → EuclideanSpace ℝ (Fin 5))
    {pr ε δ κ : ℝ} (hpr : 0 < pr) (hε : 0 < ε) (hδ : 0 < δ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hmass : ∀ j ∈ G.J, ∀ b, pr ≤ fsLmass S G b j)
    (hκ : ∀ b, ∑ l ∈ fsLb G b, scatAlpha S l ≤ κ) :
    fsRet S Bp c₁ t₁ t₂ G f ≤ ε / pr ^ 2 * fsLineL S G f +
      2 / (ε * min t₁ t₂) * (δ * κ * spatialReject_Yk Bp S G f +
        1 / δ * spatialLower_Ch S G f) := by
  have htm : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  set Yv : Site N → Site N → ℝ := fun i k => ‖testVar S (fsCplx f) i k‖ ^ 2 with hYv
  have hYv0 : ∀ i k, 0 ≤ Yv i k := fun i k => sq_nonneg _
  have e0 : fsRet S Bp c₁ t₁ t₂ G f = ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l,
      scatP S j l / fsLmass S G b j *
        ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
          ∑ k ∈ (fsPart Bp c₁ G b).filter
              (fun k => t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
            spatialReject_T S f i j k := rfl
  rw [e0]
  refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ =>
    slo_ret_bl hS hT Bp c₁ t₁ t₂ G b l f hpr hε fun j hj => hmass j hj b).trans ?_
  have hsplit : ∀ u v : Fin 2 → Site N → ℝ, ∑ b, ∑ l ∈ fsLb G b, (ε / 2 * u b l + 2 / ε * v b l) =
      ε / 2 * (∑ b, ∑ l ∈ fsLb G b, u b l) + 2 / ε * ∑ b, ∑ l ∈ fsLb G b, v b l := by
    intro u v
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  refine le_of_eq_of_le (hsplit _ _) ?_
  -- the `U`-part
  have hU : ∑ b : Fin 2, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / pr ^ 2 *
      ∑ i ∈ G.I, ‖fsCom S f i j‖ ^ 2 ≤ 2 / pr ^ 2 * fsLineL S G f := by
    have hb : ∀ b : Fin 2, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / pr ^ 2 *
        ∑ i ∈ G.I, ‖fsCom S f i j‖ ^ 2 ≤ 1 / pr ^ 2 * fsLineL S G f := by
      intro b
      set X : Site N → ℝ := fun j => ∑ i ∈ G.I, ‖fsCom S f i j‖ ^ 2 with hX
      have hX0 : ∀ j, 0 ≤ X j := fun j => Finset.sum_nonneg fun i _ => sq_nonneg _
      calc _ ≤ ∑ l ∈ fsLb G b, ∑ j ∈ G.J, scatP S j l / pr ^ 2 * X j :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun j _ _ =>
                mul_nonneg (div_nonneg (slo_P_nonneg _ _ _) (by positivity)) (hX0 j)
        _ = ∑ j ∈ G.J, (∑ l ∈ fsLb G b, scatP S j l) / pr ^ 2 * X j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_div, Finset.sum_mul]
        _ ≤ ∑ j ∈ G.J, 1 / pr ^ 2 * X j := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right ?_ (by positivity)) (hX0 j)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => slo_P_nonneg _ _ _).trans (slo_sumP_le S j)
        _ = 1 / pr ^ 2 * fsLineL S G f := by
            rw [← Finset.mul_sum, fsLineL, Finset.sum_comm]
    calc _ ≤ ∑ b : Fin 2, 1 / pr ^ 2 * fsLineL S G f := Finset.sum_le_sum fun b _ => hb b
      _ = 2 / pr ^ 2 * fsLineL S G f := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the `Y'`-part
  have hY : ∑ b : Fin 2, ∑ l ∈ fsLb G b, ∑ e ∈ (spatialReject_JS S G l).image
        (fun j => ⌈Real.logb 2 (wQ (scatW S) j l)⌉), scatAlpha S l * (2 : ℝ) ^ e *
          ∑ i ∈ G.I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l),
            ∑ k ∈ (fsPart Bp c₁ G b).filter (fun k => t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l),
              Yv i k ≤
      2 / min t₁ t₂ * (δ / 2 * κ * spatialReject_Yk Bp S G f +
        1 / (2 * δ) * spatialLower_Ch S G f) := by
    have hbl : ∀ b, ∀ l ∈ fsLb G b, _ := fun b l _ => slo_Ybl hT G.I (fsPart Bp c₁ G b) l
      ((spatialReject_JS S G l).image (fun j => ⌈Real.logb 2 (wQ (scatW S) j l)⌉))
      ht₁ ht₂ hδ Yv hYv0
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l hl => hbl b l hl).trans ?_
    have hb : ∀ b : Fin 2, ∑ l ∈ fsLb G b, 2 / min t₁ t₂ * (δ / 2 * scatAlpha S l *
        (∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b, Yv i k) + 1 / (2 * δ) * spatialReject_T3 S l f) ≤
        2 / min t₁ t₂ * (δ / 2 * κ * (∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b, Yv i k) +
          1 / (2 * δ) * ∑ l ∈ fsLb G b, spatialReject_T3 S l f) := by
      intro b
      rw [slo_lin]
      have hs0 : 0 ≤ ∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b, Yv i k :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hYv0 _ _
      gcongr
      exact hκ b
    refine (Finset.sum_le_sum fun b _ => hb b).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 3
    rw [spatialReject_Yk, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => slo_part_sum Bp c₁ G _
  have h1 := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ε / 2)
  have h2 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ 2 / ε)
  have e1 : ε / 2 * (2 / pr ^ 2 * fsLineL S G f) = ε / pr ^ 2 * fsLineL S G f := by
    field_simp
  have e2 : 2 / ε * (2 / min t₁ t₂ * (δ / 2 * κ * spatialReject_Yk Bp S G f +
      1 / (2 * δ) * spatialLower_Ch S G f)) = 2 / (ε * min t₁ t₂) *
        (δ * κ * spatialReject_Yk Bp S G f + 1 / δ * spatialLower_Ch S G f) := by
    field_simp
  linarith

end RetPoint

/-! ### The witness charge and the retained terms on the pieces -/

/-- The witness annulus of §44.1.6 [step:FS6]: a row with `E_i ≤ C₁ Q(R)` and `q_i(R) ≥ c` has
probability at least a fixed `p` in `[σ₀R, A₀R]`, by the uniform rows and the annulus of a broad row
of §44.1.2. -/
private theorem slo_witness (C₁ c : ℝ) (hC₁ : 0 < C₁) (hc : 0 < c) :
    ∃ pw σ₀ A₀ : ℝ, 0 < pw ∧ 0 < σ₀ ∧ σ₀ ≤ 1 ∧ 1 ≤ A₀ ∧ ∀ (N : ℕ) [NeZero N]
      (S : Matrix (Site N) (Site N) ℂ) (β b R : ℝ) (i : Site N), 0 < β → β ≤ Real.log 2 / 8 →
      0 < R → fsE S β b i ≤ C₁ * fsQ β b R → c ≤ rowQR (scatW S) R i →
      pw ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
        ‖siteVec N i - siteVec N k‖ ≤ A₀ * R), scatP S i k := by
  obtain ⟨aw, Kw, ha, ha1, hK1, hu⟩ := unif_row C₁ c hC₁ hc
  have hK0 : 0 < Kw := by linarith
  set σw := (aw / 4) ^ ((16 : ℝ) / 15) with hσw
  set Aw := (20 / aw) ^ ((16 : ℝ) / 15) with hAw
  have hσw0 : 0 < σw := by positivity
  have hσw1 : σw ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
  have hAw1 : 1 ≤ Aw := Real.one_le_rpow (by rw [le_div_iff₀ ha]; linarith) (by norm_num)
  refine ⟨aw / 2 * Aw ^ (-(17 : ℝ) / 16), σw / Kw, Aw * Kw, by positivity, by positivity,
    (div_le_one hK0).2 (hσw1.trans hK1), one_le_mul_of_one_le_of_one_le hAw1 hK1, ?_⟩
  intro N _ S β b R i hβ hβ8 hR hE hq
  obtain ⟨hbr, hR1, hR2, -⟩ := hu N S β b R i hβ hβ8 hR hE hq
  have hm := (broad_annulus S hβ hβ8 ha ha1 hbr).1
  refine hm.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
    fun k _ _ => slo_P_nonneg S i k)
  rw [Finset.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_, ?_⟩
  · calc σw / Kw * R = σw * (R / Kw) := by ring
      _ ≤ σw * rowRadius S β b i := by
          refine mul_le_mul_of_nonneg_left ?_ hσw0.le
          rw [div_le_iff₀ hK0]
          linarith
      _ ≤ _ := hk.2.1
  · calc ‖siteVec N i - siteVec N k‖ ≤ Aw * rowRadius S β b i := hk.2.2
      _ ≤ Aw * (Kw * R) := mul_le_mul_of_nonneg_left hR2 (by linarith)
      _ = Aw * Kw * R := by ring

section PieceRet

variable {X : FSData} {a c₁ pr c C₁ Cg K : ℝ}

/-- The witness charge of the groups of a piece: `Σ_t ψ(R) X'(Σ_b Σ_{l ∈ L_b} Σ_{i,k}
α_l h_{il} h_{lk} |Y'_{ik}|²) ≤ 2C(2/p)` times the charge integrand at the shifted offset, by
(44.8) [eq:FS7] at the witness `l ∈ 𝒰(R)`. -/
private theorem slo_ch_grp (hA : X.Admissible) (hAmb : X.Ambient) {a' : ℤ} {c' : ℕ}
    (hYAmb : (X.piece a' c').Ambient) {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : (X.piece a' c').GroupHyp Cg Γ)
    (hC : (X.piece a' c').GroupClauses a c₁ pr c C₁ Cg K Γ) (hh12 : 12 ≤ X.h) (hc₁ : 0 < c₁)
    (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3) {pw σ₀ A₀ : ℝ} (hpw : 0 < pw)
    (hσ0 : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (hA1 : 1 ≤ A₀)
    (huni : ∀ (S : Matrix (Site X.N) (Site X.N) ℂ) (β b R : ℝ) (i : Site X.N), 0 < β →
      β ≤ Real.log 2 / 8 → 0 < R → fsE S β b i ≤ C₁ * fsQ β b R → c ≤ rowQR (scatW S) R i →
      pw ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec X.N i - siteVec X.N k‖ ∧
        ‖siteVec X.N i - siteVec X.N k‖ ≤ A₀ * R), scatP S i k)
    (hAl : Real.logb 2 A₀ ≤ X.h * Real.log 2) (hσl : Real.logb 2 σ₀⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ pw * σ₀ ^ 2)
    {q : (X.Ω × ℝ) × (ℝ × ℝ)} (hq : q.1 ∈ X.sliceSet a') {z : ℝ}
    (hz : z ∈ Set.Icc 0 (X.piece a' c').Z) :
    ∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (spatialLower_Ch (X.S q.1) (Γ t q.1 z)) ≤
      2 * Cg * (2 / pw) * spatialReject_Phi X q (c' + z) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, hβ8⟩ := slo_beta_le hh12
  have hh0 : 0 < X.h := by linarith
  have hb : (X.piece a' c').b₀ q.1.2 = X.b₀ q.1.2 + c' := FSData.piece_b₀_of_mem hAmb c' hq
  set T : Site X.N → ℝ := fun j => testAt X.N X.m X.g q.2 (spatialReject_T3 (X.S q.1) j) with hTd
  have hT0 : ∀ j, 0 ≤ T j := fun j => slo_tA_nonneg hg _ _ (slo_T3_nonneg _ j)
  set w : Site X.N → ℝ := fun j => X.chi q.1 j * ((∑ k, scatP (X.S q.1) j k *
    fsPsi X.beta (X.b₀ q.1.2 + (c' + z)) ‖siteVec X.N j - siteVec X.N k‖) * T j) with hwd
  have hw0 : ∀ j, 0 ≤ 2 / pw * w j := fun j => mul_nonneg (by positivity)
    (mul_nonneg (slo_chi_bd q.1 j).1 (mul_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg
      (slo_P_nonneg _ _ _) (slo_psi_nonneg hβ0.le _ _)) (hT0 j)))
  have hgrp : ∀ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z)
      (Γ t q.1 z).R * testAt X.N X.m X.g q.2 (spatialLower_Ch (X.S q.1) (Γ t q.1 z)) ≤
      ∑ b : Fin 2, ∑ l ∈ fsLb (Γ t q.1 z) b, 1 * (2 / pw * w l) := by
    intro t
    obtain ⟨hR, -⟩ := slo_geom hYAmb hG hc₁ hh t q.1 z hz
    obtain ⟨-, hCt⟩ := hC q.1 z hz
    obtain ⟨-, -, hUc, -⟩ := hCt t
    have h1 : testAt X.N X.m X.g q.2 (spatialLower_Ch (X.S q.1) (Γ t q.1 z)) =
        ∑ b : Fin 2, ∑ l ∈ fsLb (Γ t q.1 z) b, T l := by
      have hc := fun j => slo_T3_cont (X.S q.1) (2 ^ X.m) j
      unfold spatialLower_Ch
      rw [slo_tA_sum hg X.m q.2 _ (fun b f => ∑ l ∈ fsLb (Γ t q.1 z) b,
        spatialReject_T3 (X.S q.1) l f) fun b _ => continuous_finsetSum _ fun l _ => hc l]
      exact Finset.sum_congr rfl fun b _ => slo_tA_sum hg X.m q.2 _ _ fun l _ => hc l
    have h2 : ∀ b, ∀ l ∈ fsLb (Γ t q.1 z) b, fsPsi (X.piece a' c').beta
        ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * T l ≤ 1 * (2 / pw * w l) := by
      intro b l hl
      have hlU : l ∈ (Γ t q.1 z).I ∪ (Γ t q.1 z).L₁ ∪ (Γ t q.1 z).L₂ := by
        rcases slo_Lb_mem hl with h | h <;> simp [h]
      obtain ⟨-, hE, hqR⟩ := hUc l hlU
      have hwin : |Real.logb 2 (Γ t q.1 z).R - (X.b₀ q.1.2 + (c' + z))| ≤ 17 * X.h ^ 2 := by
        have := (hG.scale t q.1 z hz).2
        rw [hb, add_assoc] at this
        have : 0 ≤ X.h ^ 2 := sq_nonneg _
        change |_| ≤ 16 * X.h ^ 2 at *
        linarith
      have hmass := huni (X.S q.1) X.beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R l hβ0 hβ8
        hR hE hqR
      obtain ⟨hχ, hψ⟩ := tagged_charge (X.S q.1) (h := X.h) (b₀ := X.b₀ q.1.2)
        (z := c' + z) (p := pw) (σ₀ := σ₀) (A := A₀) (R := (Γ t q.1 z).R) (i := l)
        hh0 (by have := hz.1; positivity) hpw hσ0 hσ1 hA1 hR hAl hσl hwin hpσ hmass
      have hχ1 : X.chi q.1 l = 1 := by
        unfold FSData.chi
        simp only [hχ, ite_true]
      have hψ' : fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z)
          (Γ t q.1 z).R ≤ 2 / pw * ∑ k, scatP (X.S q.1) l k *
            fsPsi X.beta (X.b₀ q.1.2 + (c' + z)) ‖siteVec X.N l - siteVec X.N k‖ := by
        rw [hb, add_assoc]
        exact hψ
      calc fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * T l
          ≤ (2 / pw * ∑ k, scatP (X.S q.1) l k *
            fsPsi X.beta (X.b₀ q.1.2 + (c' + z)) ‖siteVec X.N l - siteVec X.N k‖) * T l :=
            mul_le_mul_of_nonneg_right hψ' (hT0 l)
        _ = 1 * (2 / pw * w l) := by rw [hwd]; simp only; rw [hχ1]; ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => h2 b l hl
  refine (Finset.sum_le_sum fun t _ => hgrp t).trans ?_
  rw [Finset.sum_comm]
  have hsw : ∀ b : Fin 2, ∑ t, ∑ l ∈ fsLb (Γ t q.1 z) b, 1 * (2 / pw * w l) ≤
      Cg * ∑ l, 2 / pw * w l := fun b =>
    slo_swap_w (fun t => fsLb (Γ t q.1 z) b) (fun _ _ => (1 : ℝ)) (fun l => 2 / pw * w l) hw0
      (M := Cg) fun l => by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        obtain ⟨hov, -⟩ := hC q.1 z hz
        refine le_trans ?_ (hov l)
        refine Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rcases slo_Lb_mem ht with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
        · exact Finset.mem_union_right _ h'
  refine (Finset.sum_le_sum fun b _ => hsw b).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  unfold spatialReject_Phi
  rw [hwd]
  push_cast
  ring

/-- `[Σ ψ(R) ‖U‖²]` is a good integrand. -/
private theorem slo_good_L {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hA : X.Admissible) (hβ : 0 ≤ X.beta) (hG : X.GroupHyp Cg Γ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => fsLineL (X.S q.1) (Γ t q.1 z) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨-, hU, -, -, -, -⟩ := slo_atoms hA
  have hc := abs_nonneg (sphereC X.N (2 ^ X.m))
  refine slo_good_grp hA hβ hg hG (fun S G f => fsLineL S G f) (fun S G => rfl)
    (fun o I J L₁ L₂ => ?_) (B := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
      (2 * |sphereC X.N (2 ^ X.m)|) ^ 2)) (by positivity) fun p G x => ?_
  · simp only [fsLineL, spatialReject_strip]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hU _ _).norm.pow_const 2
  · have h := slo_sum_bd G.I (by positivity) fun i _ => slo_sum_bd G.J (by positivity)
      fun j _ => (⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
        (slo_com_bd (hA.unitary p) (fun l => slo_sph_le _ x l) i j) 2⟩ :
          0 ≤ ‖fsCom (X.S p) (sphereTest X.N (2 ^ X.m) x) i j‖ ^ 2 ∧
          ‖fsCom (X.S p) (sphereTest X.N (2 ^ X.m) x) i j‖ ^ 2 ≤
            (2 * |sphereC X.N (2 ^ X.m)|) ^ 2)
    simp only [fsLineL]
    rw [abs_of_nonneg h.1]
    exact h.2

/-- The bracket of `Σ k_i Φ_i` for three good `Φ_i`. -/
private theorem slo_brk_lin3 {Y : FSData} (hA : Y.Admissible) (hZ : 0 ≤ Y.Z)
    {Φ₁ Φ₂ Φ₃ : (Y.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (g₁ : spatialProduct_good Y Φ₁)
    (g₂ : spatialProduct_good Y Φ₂) (g₃ : spatialProduct_good Y Φ₃) (k₁ k₂ k₃ : ℝ) :
    spatialProduct_good Y (fun q z => k₁ * Φ₁ q z + k₂ * Φ₂ q z + k₃ * Φ₃ q z) ∧
    Y.brk (fun q z => k₁ * Φ₁ q z + k₂ * Φ₂ q z + k₃ * Φ₃ q z) =
      k₁ * Y.brk Φ₁ + k₂ * Y.brk Φ₂ + k₃ * Y.brk Φ₃ := by
  have s₁ := slo_good_smul k₁ g₁
  have s₂ := slo_good_smul k₂ g₂
  have s₃ := slo_good_smul k₃ g₃
  have a₁ := slo_good_add s₁ s₂
  refine ⟨slo_good_add a₁ s₃, ?_⟩
  rw [slo_brk_add hA hZ a₁ s₃, slo_brk_add hA hZ s₁ s₂, slo_brk_smul, slo_brk_smul, slo_brk_smul]

/-- The retained terms on a piece `X[a', c']`, §44.1.6 [step:FS6]: for all `ε, δ > 0`,
`[Σ ψ(R) retained] ≤ (ε/p²)[Σ ψ(R)‖U‖²] + (2δK D/(ε min(t₁, t₂)))[Σ ψ(R) Σ_{I × 𝒦} |Y'|²]
+ (2/(εδ min(t₁, t₂))) 2C(2/p_w)` times the charge bracket at the shifted offset. -/
private theorem slo_piece (hA : X.Admissible) (hAmb : X.Ambient) {a' : ℤ} {c' : ℕ}
    (hac : (a', c') ∈ X.pieceIdx) {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hG : (X.piece a' c').GroupHyp Cg Γ) (hC : (X.piece a' c').GroupClauses a c₁ pr c C₁ Cg K Γ)
    (hh12 : 12 ≤ X.h) (hc₁ : 0 < c₁) (hpr : 0 < pr)
    (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3) {pw σ₀ A₀ : ℝ} (hpw : 0 < pw)
    (hσ0 : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (hA1 : 1 ≤ A₀)
    (huni : ∀ (S : Matrix (Site X.N) (Site X.N) ℂ) (β b R : ℝ) (i : Site X.N), 0 < β →
      β ≤ Real.log 2 / 8 → 0 < R → fsE S β b i ≤ C₁ * fsQ β b R → c ≤ rowQR (scatW S) R i →
      pw ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec X.N i - siteVec X.N k‖ ∧
        ‖siteVec X.N i - siteVec X.N k‖ ≤ A₀ * R), scatP S i k)
    (hAl : Real.logb 2 A₀ ≤ X.h * Real.log 2) (hσl : Real.logb 2 σ₀⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ pw * σ₀ ^ 2)
    {t₁ t₂ ε δ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε) (hδ : 0 < δ) :
    (X.piece a' c').testBrk Γ (fun S G f => fsRet S X.Bp c₁ t₁ t₂ G f) ≤
      ε / pr ^ 2 * (X.piece a' c').testBrk Γ fsLineL +
      2 / (ε * min t₁ t₂) * (δ * (K * X.D)) * (X.piece a' c').testBrk Γ (spatialReject_Yk X.Bp) +
      2 / (ε * min t₁ t₂) * (1 / δ) * (2 * Cg * (2 / pw)) *
        (X.piece a' c').brk (fun q z => spatialReject_Phi X q (c' + z)) := by
  have hYA := FSData.piece_admissible hA a' c'
  have hYAmb := FSData.piece_ambient hA hAmb hac
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, -⟩ := slo_beta_le hh12
  have hβY : 0 ≤ (X.piece a' c').beta := hβ0.le
  obtain ⟨hΦm, M, hM⟩ := slo_Phi_good hA hβ0.le
  have gP : spatialProduct_good (X.piece a' c') (fun q z => spatialReject_Phi X q (c' + z)) :=
    slo_good_shift ⟨hΦm, M, fun q z _ => by rw [abs_of_nonneg (hM q z).1]; exact (hM q z).2⟩ a' c'
  have htm : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hlin := slo_brk_lin3 hYA hYAmb.Z_pos.le (slo_good_L hYA hβY hG)
    (slo_good_Yk hYA hβY hG X.Bp) gP (ε / pr ^ 2) (2 / (ε * min t₁ t₂) * (δ * (K * X.D)))
    (2 / (ε * min t₁ t₂) * (1 / δ) * (2 * Cg * (2 / pw)))
  refine le_trans (slo_piece_mono hA a' c' hYAmb.Z_pos.le
    (slo_good_ret hYA hβY hG X.Bp c₁ t₁ t₂) hlin.1 fun q z hq hz => ?_) (le_of_eq hlin.2)
  have hpt : ∀ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsRet (X.S q.1) X.Bp c₁ t₁ t₂ (Γ t q.1 z)) ≤
      ε / pr ^ 2 * (fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsLineL (X.S q.1) (Γ t q.1 z))) +
      2 / (ε * min t₁ t₂) * (δ * (K * X.D)) * (fsPsi (X.piece a' c').beta
        ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
          testAt X.N X.m X.g q.2 (spatialReject_Yk X.Bp (X.S q.1) (Γ t q.1 z))) +
      2 / (ε * min t₁ t₂) * (1 / δ) * (fsPsi (X.piece a' c').beta
        ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
          testAt X.N X.m X.g q.2 (spatialLower_Ch (X.S q.1) (Γ t q.1 z))) := by
    intro t
    obtain ⟨-, hCt⟩ := hC q.1 z hz
    obtain ⟨-, hJ, -, -, -, -, -, hKD⟩ := hCt t
    have hmass : ∀ j ∈ (Γ t q.1 z).J, ∀ b, pr ≤ fsLmass (X.S q.1) (Γ t q.1 z) b j := by
      intro j hj b
      obtain ⟨-, -, -, h1, h2⟩ := hJ j hj
      fin_cases b
      · exact h1
      · exact h2
    have hκ : ∀ b, ∑ l ∈ fsLb (Γ t q.1 z) b, scatAlpha (X.S q.1) l ≤ K * X.D := by
      intro b
      have hI0 : 0 ≤ ∑ i ∈ (Γ t q.1 z).I, scatAlpha (X.S q.1) i :=
        Finset.sum_nonneg fun i _ => slo_alpha_nonneg _ _
      have hsub : ∑ l ∈ fsLb (Γ t q.1 z) b, scatAlpha (X.S q.1) l ≤
          ∑ l ∈ (Γ t q.1 z).L₁ ∪ (Γ t q.1 z).L₂, scatAlpha (X.S q.1) l :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl => by rcases slo_Lb_mem hl with h | h <;> simp [h])
          fun l _ _ => slo_alpha_nonneg _ _
      have hKD' : (∑ i ∈ (Γ t q.1 z).I, scatAlpha (X.S q.1) i) +
          ∑ l ∈ (Γ t q.1 z).L₁ ∪ (Γ t q.1 z).L₂, scatAlpha (X.S q.1) l ≤ K * X.D := hKD
      linarith
    have hF := fun i => slo_F_cont (N := X.N) (2 ^ X.m) i
    have hY := slo_testVar_cont (X.S q.1) hF
    have cR : Continuous fun x => fsRet (X.S q.1) X.Bp c₁ t₁ t₂ (Γ t q.1 z)
        (sphereTest X.N (2 ^ X.m) x) := by
      unfold fsRet fsCom; fun_prop
    have cL : Continuous fun x => fsLineL (X.S q.1) (Γ t q.1 z) (sphereTest X.N (2 ^ X.m) x) := by
      unfold fsLineL fsCom; fun_prop
    have cY : Continuous fun x => spatialReject_Yk X.Bp (X.S q.1) (Γ t q.1 z)
        (sphereTest X.N (2 ^ X.m) x) := by
      unfold spatialReject_Yk; fun_prop
    have cC : Continuous fun x => spatialLower_Ch (X.S q.1) (Γ t q.1 z)
        (sphereTest X.N (2 ^ X.m) x) := by
      unfold spatialLower_Ch spatialReject_T3; fun_prop
    have hmono := slo_tA_mono hg X.m q.2 cR (Ψ := fun f => ε / pr ^ 2 *
        fsLineL (X.S q.1) (Γ t q.1 z) f + 2 / (ε * min t₁ t₂) *
          (δ * (K * X.D) * spatialReject_Yk X.Bp (X.S q.1) (Γ t q.1 z) f +
            1 / δ * spatialLower_Ch (X.S q.1) (Γ t q.1 z) f)) (by fun_prop) fun x =>
      slo_ret_pt (hA.unitary q.1) (hA.symm q.1) X.Bp c₁ t₁ t₂ (Γ t q.1 z) _ hpr hε hδ ht₁ ht₂
        hmass hκ
    rw [slo_tA_add hg X.m q.2 (by fun_prop) (by fun_prop), slo_tA_const_mul, slo_tA_const_mul,
      slo_tA_add hg X.m q.2 (by fun_prop) (by fun_prop), slo_tA_const_mul,
      slo_tA_const_mul] at hmono
    have hψ := slo_psi_nonneg hβ0.le ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R
    calc _ ≤ fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * _ :=
          mul_le_mul_of_nonneg_left hmono hψ
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hCh := slo_ch_grp hA hAmb hYAmb hG hC hh12 hc₁ hh hpw hσ0 hσ1 hA1 huni hAl hσl hpσ hq hz
  have m3 := mul_le_mul_of_nonneg_left hCh
    (by positivity : (0 : ℝ) ≤ 2 / (ε * min t₁ t₂) * (1 / δ))
  have key : ∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsRet (X.S q.1) X.Bp c₁ t₁ t₂ (Γ t q.1 z)) ≤
      ε / pr ^ 2 * (∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z)
        (Γ t q.1 z).R * testAt X.N X.m X.g q.2 (fsLineL (X.S q.1) (Γ t q.1 z))) +
      2 / (ε * min t₁ t₂) * (δ * (K * X.D)) * (∑ t, fsPsi (X.piece a' c').beta
        ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
          testAt X.N X.m X.g q.2 (spatialReject_Yk X.Bp (X.S q.1) (Γ t q.1 z))) +
      2 / (ε * min t₁ t₂) * (1 / δ) * (2 * Cg * (2 / pw)) * spatialReject_Phi X q (c' + z) := by
    have e : 2 / (ε * min t₁ t₂) * (1 / δ) * (2 * Cg * (2 / pw) * spatialReject_Phi X q (c' + z)) =
        2 / (ε * min t₁ t₂) * (1 / δ) * (2 * Cg * (2 / pw)) * spatialReject_Phi X q (c' + z) := by
      ring
    linarith
  exact key

/-- The retained terms summed over the pieces, §44.1.6 [step:FS6]: for all `ε, δ > 0`,
`Σ_{(a,c)} [Σ ψ(R) retained] ≤ (ε/p²) Σ [Σ ψ(R)‖U‖²] + (2δK D/(ε min(t₁, t₂))) Σ [Σ ψ(R)
Σ_{I × 𝒦} |Y'|²] + (2/(εδ min(t₁, t₂))) 2C(2/p_w) ⟨𝒵⟩`, by (44.8) [eq:FS7]. -/
private theorem slo_ret_sum (hA : X.Admissible) (hAmb : X.Ambient) {n : ℤ × ℕ → ℕ}
    {Γ : (ac : ℤ × ℕ) → Fin (n ac) → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hGC : ∀ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).GroupHyp Cg (Γ ac) ∧
      (X.piece ac.1 ac.2).GroupClauses a c₁ pr c C₁ Cg K (Γ ac))
    (hCg : 0 < Cg) (hh12 : 12 ≤ X.h) (hc₁ : 0 < c₁) (hpr : 0 < pr)
    (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3) {pw σ₀ A₀ : ℝ} (hpw : 0 < pw)
    (hσ0 : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (hA1 : 1 ≤ A₀)
    (huni : ∀ (S : Matrix (Site X.N) (Site X.N) ℂ) (β b R : ℝ) (i : Site X.N), 0 < β →
      β ≤ Real.log 2 / 8 → 0 < R → fsE S β b i ≤ C₁ * fsQ β b R → c ≤ rowQR (scatW S) R i →
      pw ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec X.N i - siteVec X.N k‖ ∧
        ‖siteVec X.N i - siteVec X.N k‖ ≤ A₀ * R), scatP S i k)
    (hAl : Real.logb 2 A₀ ≤ X.h * Real.log 2) (hσl : Real.logb 2 σ₀⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ pw * σ₀ ^ 2)
    {t₁ t₂ ε δ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε) (hδ : 0 < δ) :
    ∑ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).testBrk (Γ ac)
        (fun S G f => fsRet S X.Bp c₁ t₁ t₂ G f) ≤
      ε / pr ^ 2 * (∑ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).testBrk (Γ ac) fsLineL) +
      2 / (ε * min t₁ t₂) * (δ * (K * X.D)) *
        (∑ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).testBrk (Γ ac) (spatialReject_Yk X.Bp)) +
      2 / (ε * min t₁ t₂) * (1 / δ) * (2 * Cg * (2 / pw)) * X.Zavg := by
  obtain ⟨hβ0, -⟩ := slo_beta_le hh12
  obtain ⟨hΦm, M, hM⟩ := slo_Phi_good hA hβ0.le
  have gP : spatialProduct_good X (spatialReject_Phi X) :=
    ⟨hΦm, M, fun q z _ => by rw [abs_of_nonneg (hM q z).1]; exact (hM q z).2⟩
  have hPZ := slo_Phi_Z hA hAmb hβ0
  have htm : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hsum := Finset.sum_le_sum fun ac (hac : ac ∈ X.pieceIdx) =>
    slo_piece hA hAmb hac (hGC ac hac).1 (hGC ac hac).2 hh12 hc₁ hpr hh hpw hσ0 hσ1 hA1 huni
      hAl hσl hpσ ht₁ ht₂ hε hδ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← FSData.brk_pieces hA hAmb _ gP] at hsum
  have m := mul_le_mul_of_nonneg_left hPZ
    (by positivity : (0 : ℝ) ≤ 2 / (ε * min t₁ t₂) * (1 / δ) * (2 * Cg * (2 / pw)))
  linarith

end PieceRet

/-- `⟨𝒵⟩ ≥ 0`. -/
private theorem slo_Zavg_nonneg {X : FSData} (hA : X.Admissible) : 0 ≤ X.Zavg := by
  unfold FSData.Zavg FSData.avg
  exact mul_nonneg (by positivity) (integral_nonneg fun q => (slo_Zint hA).2 q)

/-! ### The spatial lower bound -/

/-- (44.7) [eq:FS6] in sequence form. -/
theorem spatial_lower (c₀ CH : ℝ) (hc₀ : 0 < c₀) (hCH : 0 < CH)
    (Kap : ℝ → ℝ → ℝ → ℝ → ℝ) (X : ℕ → FSData) (hX : SpatialHyp c₀ CH Kap X) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * (X j).FF ≤ (X j).D * (X j).Zavg := by
  by_contra hcon
  push Not at hcon
  have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop,
      (X k).D * (X k).Zavg < 1 / ((n : ℝ) + 1) * (X k).FF := fun n =>
    hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_forall_of_frequently hfreq
  set Y : ℕ → FSData := fun n => X (φ n) with hYdef
  have hφt := hφ.tendsto_atTop
  have hY : SpatialHyp c₀ CH Kap Y :=
    { adm := fun n => hX.adm (φ n)
      scale := hX.scale.comp hφt
      floor := hX.floor.comp hφt
      ambient := hφt.eventually hX.ambient
      mass := hφt.eventually hX.mass
      loss := hφt.eventually hX.loss
      annulus := fun a σ₀ A Af ha ha1 hσ hA hAf =>
        (hX.annulus a σ₀ A Af ha ha1 hσ hA hAf).comp hφt
      crowd := fun a A δ ξ ha ha1 hA hδ hξ => hφt.eventually (hX.crowd a A δ ξ ha ha1 hA hδ hξ) }
  have hFpos : ∀ᶠ n in atTop, 0 < (Y n).FF := by
    filter_upwards [hY.mass, hY.scale.eventually (eventually_gt_atTop 0)] with n hm hB
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hB _) hm.1
  have hr : Tendsto (fun n => (Y n).D * (Y n).Zavg / (Y n).FF) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · filter_upwards [hFpos, hY.ambient] with n hF hA
      exact div_nonneg (mul_nonneg (by linarith [hA.D_ge]) (slo_Zavg_nonneg (hY.adm n))) hF.le
    · filter_upwards [hFpos] with n hF
      rw [div_le_iff₀ hF]
      exact (hP n).le
  obtain ⟨a, A, δ, ξ, c₁, pr, c, C₁, Cg, cm, C₁₈, Cd, t₁, t₂, ha, ha1, -, -, -, hc₁, -, hpr, hc,
    hC₁, hCg, hcm, hC₁₈, hCd, ht₁, ht₂, hK, hev⟩ := spatial_test hc₀ hY hr
  obtain ⟨Cpe, h₀, hCpe, hPE⟩ := product_estimate Cg hCg
  obtain ⟨pw, σ₀, A₀, hpw, hσ0, hσ1, hA1, hw⟩ := slo_witness C₁ c hC₁ hc
  generalize hKd : Kap a A δ ξ = K at hK hev
  set c₂ := pr * c₁ ^ 2 * cm / 4 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set ε := c₂ * pr ^ 2 / (8 * C₁₈) with hεd
  have hε : 0 < ε := by positivity
  set tm := min t₁ t₂ with htmd
  have htm : 0 < tm := lt_min ht₁ ht₂
  set Γc := (2 / (ε * tm)) ^ 2 * (2 * Cpe) * (2 * Cg * (2 / pw)) with hΓc
  have hΓc0 : 0 ≤ Γc := by positivity
  set r : ℕ → ℝ := fun n => (Y n).D * (Y n).Zavg / (Y n).FF with hrdef
  have hlim : Tendsto (fun n => Cd * Real.sqrt ((1 + K) * r n) +
      2 * Real.sqrt (Γc * K * r n)) atTop (𝓝 0) := by
    have h1 := ((hr.const_mul (1 + K)).sqrt.const_mul Cd).add
      ((hr.const_mul (Γc * K)).sqrt.const_mul 2)
    simpa using h1
  have hc₂h : (0 : ℝ) < c₂ / 4 := by positivity
  have hsmall : ∀ᶠ n in atTop, Cd * Real.sqrt ((1 + K) * r n) +
      2 * Real.sqrt (Γc * K * r n) < c₂ / 4 :=
    hlim.eventually (gt_mem_nhds hc₂h)
  set L₁ := Real.logb 2 (2 / c₁)
  set LA := Real.logb 2 A₀
  set Lσ := Real.logb 2 σ₀⁻¹
  set Lp := Real.logb 2 (pw * σ₀ ^ 2)
  set H := max h₀ (17 + 2 * |L₁| + 2 * |LA| + 2 * |Lσ| + |Lp|) with hHd
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hev, hY.ambient, hY.mass, hFpos, hsmall,
      (Real.tendsto_log_atTop.comp hY.scale).eventually_ge_atTop H,
      hY.scale.eventually_ge_atTop 3] with n hn hAmb hmass hF hs hh hB3
    obtain ⟨nn, Γ, hGC, hL, hmain⟩ := hn
    have hA := hY.adm n
    have hhX : H ≤ (Y n).h := hh
    have hh₀ : h₀ ≤ (Y n).h := (le_max_left _ _).trans hhX
    have hhb : 17 + 2 * |L₁| + 2 * |LA| + 2 * |Lσ| + |Lp| ≤ (Y n).h :=
      (le_max_right _ _).trans hhX
    have hL₁ := le_abs_self L₁
    have hLA := le_abs_self LA
    have hLσ := le_abs_self Lσ
    have hLp := neg_abs_le Lp
    have hL₁0 := abs_nonneg L₁
    have hLA0 := abs_nonneg LA
    have hLσ0 := abs_nonneg Lσ
    have hLp0 := abs_nonneg Lp
    have h12 : 12 ≤ (Y n).h := by linarith
    have h17 : 17 ≤ (Y n).h := by linarith
    have h0 : 0 ≤ (Y n).h := by linarith
    have hsq : (Y n).h ≤ (Y n).h ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_right h0 (by linarith)
    have h3 : L₁ + 16 * (Y n).h ^ 2 ≤ (Y n).h ^ 3 := by
      have := mul_le_mul_of_nonneg_right h17 (sq_nonneg (Y n).h)
      rw [show (Y n).h ^ 3 = (Y n).h * (Y n).h ^ 2 by ring]
      linarith
    have hl2 := Real.log_two_gt_d9
    have hlh : 0.6931471803 * (Y n).h ≤ (Y n).h * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hl2.le h0
      linarith
    have hAl : LA ≤ (Y n).h * Real.log 2 := by linarith
    have hσl : Lσ ≤ (Y n).h * Real.log 2 := by linarith
    have hpσ : (2 : ℝ) ^ (-(46 * (Y n).h ^ 2)) ≤ pw * σ₀ ^ 2 := by
      have hexp : -(46 * (Y n).h ^ 2) ≤ Lp := by linarith
      calc (2 : ℝ) ^ (-(46 * (Y n).h ^ 2)) ≤ (2 : ℝ) ^ Lp :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = pw * σ₀ ^ 2 := Real.rpow_logb two_pos (by norm_num) (by positivity)
    have hZn : 0 ≤ (Y n).Zavg := slo_Zavg_nonneg hA
    have hD : 1 ≤ (Y n).D := hAmb.D_ge
    have hFFs := FSData.FF_pieces hA hAmb
    -- `Σ|Y'_{I,𝒦}|²` on the pieces, (44.13) [eq:FS12]
    have hYk : ∑ ac ∈ (Y n).pieceIdx, ((Y n).piece ac.1 ac.2).testBrk (Γ ac)
        (spatialReject_Yk (Y n).Bp) ≤ 2 * Cpe * (Y n).FF := by
      have h1 : ∀ ac ∈ (Y n).pieceIdx, ((Y n).piece ac.1 ac.2).testBrk (Γ ac)
          (spatialReject_Yk (Y n).Bp) ≤
            Cpe * (((Y n).piece ac.1 ac.2).FF + (Y n).Bp ^ (-(56 : ℝ))) := fun ac hac =>
        slo_Yk_piece (FSData.piece_admissible hA ac.1 ac.2) (FSData.piece_ambient hA hAmb hac)
          (hGC ac hac).2 ((hPE _ (FSData.piece_admissible hA ac.1 ac.2)
            (FSData.piece_ambient hA hAmb hac) hh₀ (nn ac) (Γ ac) (hGC ac hac).1).1)
      refine (Finset.sum_le_sum h1).trans ?_
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      rw [← hFFs]
      have hcard := FSData.pieceIdx_card hAmb
      have hsm := slo_bp_small hB3
      have h56 : 0 ≤ Cpe * (Y n).Bp ^ (-(56 : ℝ)) :=
        mul_nonneg hCpe.le (Real.rpow_nonneg (by linarith) _)
      have e1 := mul_le_mul_of_nonneg_right hcard h56
      have e2 := mul_le_mul_of_nonneg_left hsm hCpe.le
      have e3 := mul_le_mul_of_nonneg_left hmass.1 hCpe.le
      linarith
    -- the retained terms, for every `δ' > 0`
    set Aa := 2 / (ε * tm) * (K * (Y n).D) * (2 * Cpe * (Y n).FF) with hAad
    set Bb := 2 / (ε * tm) * (2 * Cg * (2 / pw)) * (Y n).Zavg with hBbd
    have hAa : 0 ≤ Aa := by
      have : 0 ≤ K * (Y n).D := mul_nonneg hK (by linarith)
      have := hF.le
      positivity
    have hBb : 0 ≤ Bb := by positivity
    have hδ' : ∀ δ' : ℝ, 0 < δ' → (∑ ac ∈ (Y n).pieceIdx, ((Y n).piece ac.1 ac.2).testBrk (Γ ac)
        (fun S G f => fsRet S (Y n).Bp c₁ t₁ t₂ G f)) - c₂ / 8 * (Y n).FF ≤
          δ' * Aa + Bb / δ' := by
      intro δ' hδ'
      have hs := slo_ret_sum hA hAmb hGC hCg h12 hc₁ hpr h3 hpw hσ0 hσ1 hA1
        (fun S β b R i => hw (Y n).N S β b R i) hAl hσl hpσ ht₁ ht₂ hε hδ'
      have m1 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ ε / pr ^ 2)
      have hKD : 0 ≤ K * (Y n).D := mul_nonneg hK (by linarith)
      have m2 := mul_le_mul_of_nonneg_left hYk
        (by positivity : (0 : ℝ) ≤ 2 / (ε * tm) * (δ' * (K * (Y n).D)))
      have e1 : ε / pr ^ 2 * (C₁₈ * (Y n).FF) = c₂ / 8 * (Y n).FF := by
        rw [hεd]
        field_simp
      have e2 : 2 / (ε * tm) * (δ' * (K * (Y n).D)) * (2 * Cpe * (Y n).FF) = δ' * Aa := by
        rw [hAad]; ring
      have e3 : 2 / (ε * tm) * (1 / δ') * (2 * Cg * (2 / pw)) * (Y n).Zavg = Bb / δ' := by
        rw [hBbd]; ring
      rw [e1] at m1
      rw [e2] at m2
      rw [← htmd, e3] at hs
      linarith
    have hfin := slo_sqrt hAa hBb hδ'
    have hrn : r n * (Y n).FF = (Y n).D * (Y n).Zavg := by
      simp only [hrdef]; field_simp
    have hr0 : 0 ≤ r n := div_nonneg (mul_nonneg (by linarith) hZn) hF.le
    have hsqF : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x * (Y n).FF ^ 2) = Real.sqrt x * (Y n).FF :=
      fun x _ => by rw [Real.sqrt_mul' x (sq_nonneg _), Real.sqrt_sq hF.le]
    have eAB : Real.sqrt (Aa * Bb) = Real.sqrt (Γc * K * r n) * (Y n).FF := by
      have h1 : Aa * Bb = (Γc * K * r n) * (Y n).FF ^ 2 := by
        have : (Γc * K * r n) * (Y n).FF ^ 2 = Γc * K * (r n * (Y n).FF) * (Y n).FF := by ring
        rw [this, hrn, hAad, hBbd, hΓc]
        ring
      rw [h1, hsqF _ (mul_nonneg (mul_nonneg hΓc0 hK) hr0)]
    have e1 : Real.sqrt ((1 + K * (Y n).D) * (Y n).FF * (Y n).Zavg) ≤
        Real.sqrt ((1 + K) * r n) * (Y n).FF := by
      have hx : 0 ≤ (1 + K) * r n := mul_nonneg (by linarith) hr0
      rw [← hsqF _ hx]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (1 + K * (Y n).D) * (Y n).Zavg ≤ (1 + K) * ((Y n).D * (Y n).Zavg) := by
        have hZD : (Y n).Zavg ≤ (Y n).D * (Y n).Zavg := le_mul_of_one_le_left hZn hD
        calc (1 + K * (Y n).D) * (Y n).Zavg = (Y n).Zavg + K * ((Y n).D * (Y n).Zavg) := by
              ring
          _ ≤ (Y n).D * (Y n).Zavg + K * ((Y n).D * (Y n).Zavg) := by linarith
          _ = (1 + K) * ((Y n).D * (Y n).Zavg) := by ring
      calc (1 + K * (Y n).D) * (Y n).FF * (Y n).Zavg =
            (Y n).FF * ((1 + K * (Y n).D) * (Y n).Zavg) := by ring
        _ ≤ (Y n).FF * ((1 + K) * ((Y n).D * (Y n).Zavg)) :=
            mul_le_mul_of_nonneg_left h1 hF.le
        _ = (1 + K) * (r n * (Y n).FF) * (Y n).FF := by rw [hrn]; ring
        _ = (1 + K) * r n * (Y n).FF ^ 2 := by ring
    have h5 : pr * c₁ ^ 2 * cm / 8 = c₂ / 2 := by rw [hc₂]; ring
    rw [h5] at hmain
    rw [eAB] at hfin
    have h3' := mul_le_mul_of_nonneg_left e1 hCd.le
    have h6 := mul_lt_mul_of_pos_right hs hF
    have h7 : (Cd * Real.sqrt ((1 + K) * r n) + 2 * Real.sqrt (Γc * K * r n)) * (Y n).FF =
        Cd * (Real.sqrt ((1 + K) * r n) * (Y n).FF) +
          2 * (Real.sqrt (Γc * K * r n) * (Y n).FF) := by ring
    rw [h7] at h6
    have h8 : 0 < c₂ * (Y n).FF := mul_pos hc₂0 hF
    linarith
  exact hfalse.exists.elim fun _ h => h

end Anderson2D.Variation
