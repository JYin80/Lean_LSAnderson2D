module

public import Anderson2D.Profiles.SpatialLines

/-!
# The decomposition of the test and both rejections, Section 44.1.6

The dyadic scale of a coupling, the portions and the parts of a group, the local masses and the
retained terms, and the test after the rejection of the direct and remote terms and of the
non-retained terms: a fixed share of `𝓕` against the retained sum and an error `o(𝓕)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

open scoped Classical

/-- The dyadic `v = 2^{⌈log₂ u⌉}`, so that `v/2 < u ≤ v` for `u > 0` (§44.1.6 [step:FS6]). -/
def fsDyad (u : ℝ) : ℝ := (2 : ℝ) ^ ⌈Real.logb 2 u⌉

/-- The portion `L_b` of a group: `L₁` for `b = 0`, `L₂` for `b = 1`. -/
def fsLb {N : ℕ} (G : FSGroup N) (b : Fin 2) : Finset (Site N) :=
  if b = 0 then G.L₁ else G.L₂

/-- The parts `F₁ = {k ∈ 𝒦 : r_{kl} ≥ c₁R/3 for l ∈ L₁}` and `F₂ = 𝒦 ∖ F₁` of §44.1.6
[step:FS6], `𝒦 = {k : r_{ko} ≤ 𝓑²⁰R}`. -/
def fsPart {N : ℕ} [NeZero N] (Bp c₁ : ℝ) (G : FSGroup N) (b : Fin 2) : Finset (Site N) :=
  (Finset.univ.filter (fun k => ‖siteVec N k - siteVec N G.o‖ ≤ Bp ^ (20 : ℝ) * G.R)).filter
    (fun k => (∀ l ∈ G.L₁, c₁ * G.R / 3 ≤ ‖siteVec N k - siteVec N l‖) ↔ b = 0)

/-- `m_j = Σ_{l ∈ L_b, 0 < u_{jl} ≤ 1} P_{jl}` of §44.1.6 [step:FS6]. -/
def fsLmass {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (b : Fin 2)
    (j : Site N) : ℝ :=
  ∑ l ∈ (fsLb G b).filter (fun l => 0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1), scatP S j l

/-- The retained terms of §44.1.6 [step:FS6]: summed over the parts `b`, `l ∈ L_b`
and the dyadic `v` of `u_{jl}` (`j ∈ J_{lv}`), the products `π_j(l) Re⟨U_{ij}, Y'_{ik}B_{kj}⟩`
over `i ∈ I_{lv}` (`h_{il} ≥ t₁v`) and `k ∈ F_{lv}` (`h_{kl} ≥ t₂v`). -/
def fsRet {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (Bp c₁ t₁ t₂ : ℝ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ b : Fin 2, ∑ l ∈ fsLb G b,
    ∑ j ∈ G.J.filter (fun j => 0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1),
      scatP S j l / fsLmass S G b j *
        ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
          ∑ k ∈ (fsPart Bp c₁ G b).filter
              (fun k => t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
            (inner ℂ (fsCom S f i j) ((S - 1) k j • testVar S (fsCplx f) i k)).re

/-! ### The kernel `G_{n,y}` of (42.13) [eq:SG5] on the continuous torus -/

section Kernel

private theorem sre_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem sre_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem sre_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem sre_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (sre_box_sub N)) (sre_cpt N).measure_lt_top

private theorem sre_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

private theorem sre_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (sre_intOn_bdd (sre_box_fin N) hψ hB) hu.continuousOn
    (sre_box_meas N) (sre_cpt N) (sre_box_sub N)

private theorem sre_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem sre_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := sre_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem sre_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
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
  exact continuous_parametric_integral_of_continuous hf (sre_cpt N)

private theorem sre_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact sre_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine sre_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 := by
      have := (sre_lam_cont N (s := 2 ^ (n + 1)) (by positivity)).comp
        (continuous_fst.fst.prodMk continuous_snd :
          Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.1.1, q.2))
      simpa only [Function.comp_def] using this
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have := ih.comp (continuous_snd.prodMk continuous_fst.snd :
        Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2))
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem sre_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (sre_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem sre_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (sre_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

private theorem sre_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hc : Continuous (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
      (sre_lam_cont N hR).mul ((sre_kerP_cont1 N n z).comp continuous_snd)
    have hi : IntegrableOn (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) (torusBox N ×ˢ torusBox N) :=
      (hc.continuousOn.integrableOn_compact ((sre_cpt N).prod (sre_cpt N))).mono_set
        (Set.prod_mono (sre_box_sub N) (sre_box_sub N))
    rw [integral_integral_swap (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hi)]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem sre_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((sre_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

private theorem sre_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (sre_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (sre_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((sre_kerP_cont1 N n x).continuousOn.integrableOn_compact (sre_cpt N)).mono_set
        (sre_box_sub N)
    have hgb : ∀ z, |g (y - z)| ≤ C₀ / L ^ 2 := fun z => by
      rw [abs_of_nonneg (hg.nonneg _)]; exact hg.le _
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (sre_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) hgb (sre_kerP_cont1 N n x))
            (Integrable.const_mul hPi _) (sre_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (sre_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, sre_kerP_left, mul_one]

private theorem sre_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  sre_int1 N (ψ := fun x => gKer N n g y x)
    ((sre_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => by rw [abs_of_nonneg (sre_G_bound hg n y x).1]; exact (sre_G_bound hg n y x).2) hu

end Kernel

/-! ### The test `X'_{m,y}` of (42.13) [eq:SG5] -/

section Test

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem sre_test_cont (R : ℝ) (i : Site N) : Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := sre_chordVec_cont N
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
private theorem sre_cplx_cont (i : Site N) :
    Continuous fun f : Site N → EuclideanSpace ℝ (Fin 5) => fsCplx f i := by
  unfold fsCplx
  fun_prop

omit [NeZero N] in
private theorem sre_F_cont (R : ℝ) (i : Site N) :
    Continuous fun x => fsCplx (sphereTest N R x) i :=
  (sre_cplx_cont i).comp (continuous_pi fun l => sre_test_cont R l)

private theorem sre_testVar_cont {X : Type*} [TopologicalSpace X] (S : Matrix (Site N) (Site N) ℂ)
    {F : X → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Continuous fun x => F x l)
    (i k : Site N) : Continuous fun x => testVar S (F x) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

private theorem sre_testVar_meas {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ a b, Measurable fun p => S p a b)
    {F : α → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Measurable fun p => F p l)
    (i k : Site N) : Measurable fun p => testVar (S p) (F p) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

private theorem sre_tA_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (hΦ : ∀ f, 0 ≤ Φ f) : 0 ≤ testAt N n g y Φ :=
  setIntegral_nonneg (sre_box_meas N) fun x _ => mul_nonneg (sre_G_bound hg n y x).1 (hΦ _)

private theorem sre_tA_const_mul (n : ℕ) (y : ℝ × ℝ) (c : ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) :
    testAt N n g y (fun f => c * Φ f) = c * testAt N n g y Φ := by
  unfold testAt
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem sre_tA_sum (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {α : Type*}
    (s : Finset α) (Φ : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hc : ∀ a ∈ s, Continuous fun x => Φ a (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => ∑ a ∈ s, Φ a f) = ∑ a ∈ s, testAt N n g y (Φ a) := by
  unfold testAt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun a ha => sre_G_int hg n y (hc a ha)

private theorem sre_tA_add (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => Φ f + Ψ f) = testAt N n g y Φ + testAt N n g y Ψ := by
  unfold testAt
  simp_rw [mul_add]
  exact integral_add (sre_G_int hg n y hΦ) (sre_G_int hg n y hΨ)

/-- Monotonicity of the test, from the inequality on the sphere data of the centres. -/
private theorem sre_tA_mono (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x))
    (h : ∀ x, Φ (sphereTest N (2 ^ n) x) ≤ Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  unfold testAt
  exact integral_mono (sre_G_int hg n y hΦ) (sre_G_int hg n y hΨ)
    fun x => mul_le_mul_of_nonneg_left (h x) (sre_G_bound hg n y x).1

private theorem sre_tA_bd (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {B : ℝ}
    (hB : ∀ x, |Φ (sphereTest N (2 ^ n) x)| ≤ B) :
    |testAt N n g y Φ| ≤ C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGM : 0 ≤ C₀ / L ^ 2 := (sre_G_bound hg n y 0).1.trans (sre_G_bound hg n y 0).2
  unfold testAt
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C₀ / L ^ 2 * B) (sre_box_fin N)
    fun x _ => ?_).trans (le_of_eq (by ring))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sre_G_bound hg n y x).1]
  exact mul_le_mul (sre_G_bound hg n y x).2 (hB x) (abs_nonneg _) hGM

private theorem sre_tA_meas (hg : TorusDensity N C₀ L g) (n : ℕ) {α : Type*}
    [MeasurableSpace α] {y : α → ℝ × ℝ} (hy : Measurable y)
    {F : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hF : Measurable fun v : α × (ℝ × ℝ) => F v.1 (sphereTest N (2 ^ n) v.2)) :
    Measurable fun a => testAt N n g (y a) (F a) := by
  have hH : Measurable fun w : α × (ℝ × ℝ) => gKer N n g (y w.1) w.2 *
      F w.1 (sphereTest N (2 ^ n) w.2) :=
    ((sre_G_meas hg n).comp ((hy.comp measurable_fst).prodMk measurable_snd)).mul hF
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

end Test

/-! ### Matrix entries, §44.1.1 [step:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem sre_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem sre_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem sre_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem sre_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => sre_W_nonneg S i k

private theorem sre_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ Fintype.card ι * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => sre_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

private theorem sre_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (fun l _ => sre_W_nonneg S i l) (Finset.mem_univ k)

private theorem sre_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (sre_W_nonneg S i k) (sre_alpha_nonneg S i)

private theorem sre_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

private theorem sre_P_le_one (S : Matrix ι ι ℂ) (i k : ι) : scatP S i k ≤ 1 :=
  div_le_one_of_le₀ (sre_W_le_alpha S i k) (sre_alpha_nonneg S i)

/-- `W_{ik} = α_i P_{ik}`. -/
private theorem sre_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sre_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

omit [Fintype ι] in
private theorem sre_S_sq (S : Matrix ι ι ℂ) {k l : ι} (h : k ≠ l) :
    ‖S k l‖ ^ 2 = scatW S k l := by
  rw [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]

private theorem sre_wQ_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k := by
  unfold wQ wAlpha
  exact div_nonneg (sre_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
    sre_W_nonneg S i l) (Finset.sum_nonneg fun l _ => sre_W_nonneg S k l))

private theorem sre_wH_bd (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ wH (scatW S) i k ∧ wH (scatW S) i k ≤ 1 := by
  have hq := sre_wQ_nonneg S i k
  unfold wH
  exact ⟨div_nonneg hq (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- `W_{ij}/h_{ij} ≤ W_{ij} + α_iα_j`. -/
private theorem sre_W_div_h (S : Matrix ι ι ℂ) (i j : ι) :
    scatW S i j / wH (scatW S) i j ≤ scatW S i j + scatAlpha S i * scatAlpha S j := by
  have hW := sre_W_nonneg S i j
  have hai := sre_alpha_nonneg S i
  have haj := sre_alpha_nonneg S j
  have hA : wAlpha (scatW S) = scatAlpha S := rfl
  rcases (mul_nonneg hai haj).eq_or_lt with h0 | h0
  · have hh : wH (scatW S) i j = 0 := by
      unfold wH wQ
      rw [hA, ← h0, div_zero, zero_div]
    rw [hh, div_zero]
    positivity
  rcases hW.eq_or_lt with hW0 | hW0
  · rw [← hW0, zero_div]
    positivity
  have hu : wQ (scatW S) i j = scatW S i j / (scatAlpha S i * scatAlpha S j) := by
    unfold wQ; rw [hA]
  have hai0 : scatAlpha S i ≠ 0 := fun h => by rw [h, zero_mul] at h0; exact lt_irrefl _ h0
  have haj0 : scatAlpha S j ≠ 0 := fun h => by rw [h, mul_zero] at h0; exact lt_irrefl _ h0
  have e : scatW S i j / wH (scatW S) i j = scatW S i j + scatAlpha S i * scatAlpha S j := by
    unfold wH
    rw [hu]
    field_simp
    ring
  exact le_of_eq e

/-- For symmetric `S`, `h_{ij} = 0` forces `S_{ij} = 0` off the diagonal. -/
private theorem sre_S_zero {S : Matrix ι ι ℂ} (hT : Sᵀ = S) {i j : ι} (hij : i ≠ j)
    (hh : wH (scatW S) i j = 0) : S i j = 0 := by
  have h2 : ‖S i j‖ ^ 2 = 0 := by
    rw [sre_S_sq S hij]
    have hA : wAlpha (scatW S) = scatAlpha S := rfl
    have hq0 := sre_wQ_nonneg S i j
    have hq : wQ (scatW S) i j = 0 := by
      unfold wH at hh
      rcases (div_eq_zero_iff.1 hh) with h | h
      · exact h
      · linarith
    unfold wQ at hq
    rw [hA] at hq
    rcases div_eq_zero_iff.1 hq with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact le_antisymm (h' ▸ sre_W_le_alpha S i j) (sre_W_nonneg S i j)
      · rw [sre_W_symm hT]
        exact le_antisymm (h' ▸ sre_W_le_alpha S j i) (sre_W_nonneg S j i)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- Parseval for the rows of a unitary matrix: `Σ_i ‖Σ_j S_{ij} v_j‖² = Σ_j ‖v_j‖²`. -/
private theorem sre_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
private theorem sre_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    _ = ∑ j, ‖v j‖ ^ 2 := sre_parseval hS v
    _ = ∑ j ∈ J, ‖a j‖ ^ 2 := e2

/-- `Σ_{j ∈ J} ‖Σ_{k ∈ F} B_{kj} y_k‖² ≤ 4 Σ_{k ∈ F} ‖y_k‖²` for `B = S − 1`, `S` unitary and
symmetric. -/
private theorem sre_bessel_B {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
  have hA := sre_bessel hS J F y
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

private theorem sre_cplx_sub (f : Site N → EuclideanSpace ℝ (Fin 5)) (a b : Site N) :
    ‖fsCplx f a - fsCplx f b‖ ^ 2 = ‖f a - f b‖ ^ 2 := by
  simp only [fsCplx, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem sre_cplx_norm (f : Site N → EuclideanSpace ℝ (Fin 5)) (a : Site N) :
    ‖fsCplx f a‖ = ‖f a‖ := by
  have h : ‖fsCplx f a‖ ^ 2 = ‖f a‖ ^ 2 := by
    simp only [fsCplx, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `|C'_{ij}|² = |S_{ij}|² ‖f_i − f_j‖²`. -/
private theorem sre_com_sq (S : Matrix (Site N) (Site N) ℂ)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) (i j : Site N) :
    ‖fsCom S f i j‖ ^ 2 = ‖S i j‖ ^ 2 * ‖f i - f j‖ ^ 2 := by
  rw [fsCom, norm_smul, mul_pow, sre_cplx_sub, norm_sub_rev]

end Com

/-! ### The bracket of (44.19) [eq:FS18] -/

section Bracket

variable {X : FSData}

private theorem sre_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧ Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sre_box_fin _).ne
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
      sre_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

private theorem sre_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΦ : spatialProduct_good X Φ)
    (hΨ : spatialProduct_good X Ψ) (h : ∀ q z, z ∈ Set.Icc 0 X.Z → Φ q z ≤ Ψ q z) :
    X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hi1, hI1⟩ := sre_good_int hA hZ hΦ
  obtain ⟨hi2, hI2⟩ := sre_good_int hA hZ hΨ
  unfold FSData.brk FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono hI1.integrableOn hI2.integrableOn fun q => ?_
  exact intervalIntegral.integral_mono_on hZ (hi1 q) (hi2 q) fun z hz => h q z hz

private theorem sre_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := sre_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := sre_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  rw [← mul_add, ← integral_add I1.integrableOn I2.integrableOn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_add (i1 q) (i2 q))

private theorem sre_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem sre_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem sre_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) : spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

private theorem sre_brk_nonneg (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z) : 0 ≤ X.brk Φ := by
  unfold FSData.brk FSData.avg
  refine mul_nonneg (by positivity) (integral_nonneg fun q => ?_)
  exact intervalIntegral.integral_nonneg hZ fun z hz => h q z hz

/-- Two integrands that agree on the offsets `[0, Z]` have the same bracket. -/
private theorem sre_brk_congr (hZ : 0 ≤ X.Z) {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → Φ q z = Ψ q z) : X.brk Φ = X.brk Ψ := by
  unfold FSData.brk FSData.avg
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_congr fun z hz => ?_)
  rw [Set.uIcc_of_le hZ] at hz
  exact h q z hz

private theorem sre_slice_meas (hA : X.Admissible) (a : ℤ) : MeasurableSet (X.sliceSet a) := by
  have hb : Measurable fun p : X.Ω × ℝ => X.b₀ p.2 := hA.b₀_meas.comp measurable_snd
  exact (measurableSet_le measurable_const hb).inter (measurableSet_lt hb measurable_const)

/-- Two integrands that agree on `σ_a` and on the offsets of the piece have the same bracket on
the piece. -/
private theorem sre_piece_congr (hA : X.Admissible) (a : ℤ) (c : ℕ)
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
  refine setIntegral_congr_fun (hA.ev_meas.inter ((sre_slice_meas hA a).prod
    MeasurableSet.univ)) fun q hq => ?_
  exact intervalIntegral.integral_congr fun z hz => h q (Set.mem_prod.1 hq.2).1 z hz

end Bracket

/-! ### Bounds and measurability of the integrands -/

section Good

private theorem sre_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem sre_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem sre_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (sre_psi_nonneg hβ b r)

private theorem sre_Q_pos {β : ℝ} (hβ : 0 < β) (b : ℝ) {r : ℝ} (hr : 0 < r) : 0 < fsQ β b r := by
  unfold fsQ fsPsi
  simp only [hr, ↓reduceIte]
  positivity

private theorem sre_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem sre_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (sre_psi_meas β)

private theorem sre_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem sre_abs_sum {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, |f a| ≤ M) : |∑ a ∈ s, f a| ≤ Fintype.card ι * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sre_sum_bd s hM fun a ha => ⟨abs_nonneg _, h a ha⟩).2

private theorem sre_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}
  {b : α → ℝ} {β : ℝ}

omit [NeZero N] in
private theorem sre_W_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem sre_alpha_meas (hS : ∀ i k, Measurable fun p => S p i k) (i : Site N) :
    Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => sre_W_meas hS i k

private theorem sre_P_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatP (S p) i k :=
  (sre_W_meas hS i k).div (sre_alpha_meas hS i)

private theorem sre_wQ_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wQ (scatW (S w)) i k := by
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := sre_W_meas hS
  unfold wQ wAlpha
  fun_prop

private theorem sre_wH_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wH (scatW (S w)) i k := by
  have := sre_wQ_meas hS i k
  unfold wH
  fun_prop

private theorem sre_E_meas (hS : ∀ i k, Measurable fun p => S p i k) (hb : Measurable b)
    (β : ℝ) (j : Site N) : Measurable fun p => fsE (S p) β (b p) j := by
  unfold fsE
  exact Finset.measurable_sum _ fun k _ => (sre_P_meas hS j k).mul
    ((sre_Q_meas β).comp (hb.prodMk measurable_const))

private theorem sre_L_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (j : Site N) : Measurable fun w => fsL (S w) β (b w) j := by
  unfold fsL
  exact Finset.measurable_sum _ fun k _ => (sre_P_meas hS j k).mul
    (((sre_Q_meas β).comp (hb.prodMk measurable_const)).sqrt)

private theorem sre_gamma {β : ℝ} (hβ8 : β ≤ Real.log 2 / 8) : 1 ≤ 2 - β / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]
    linarith
  linarith

omit [NeZero N] in
private theorem sre_Q_mono {β b : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) {j k : ℤ}
    (hjk : j ≤ k) : fsQ β b ((2 : ℝ) ^ j) ≤ fsQ β b ((2 : ℝ) ^ k) := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have hv : (1 : ℝ) ≤ 2 ^ (k - j) := one_le_zpow₀ one_le_two (by omega)
  have h := (fsQ_ratio (b := b) hβ hr hv).1
  rw [← zpow_add₀ two_ne_zero, sub_add_cancel] at h
  have h1 : 1 ≤ ((2 : ℝ) ^ (k - j)) ^ (2 - β / Real.log 2) :=
    Real.one_le_rpow hv (by linarith [sre_gamma hβ8])
  nlinarith [sre_Q_nonneg hβ.le b ((2 : ℝ) ^ j)]

omit [NeZero N] in
private theorem sre_set_facts {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) :
    ({k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E}).Nonempty ∧
      BddAbove {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} := by
  have hQ1 : 0 < fsQ β b 1 := sre_Q_pos hβ b one_pos
  have hγ := sre_gamma hβ8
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
      le_trans (mul_le_mul_of_nonneg_right hvv (sre_Q_nonneg hβ.le _ _)) h
    rw [div_lt_iff₀ hE] at hn2
    nlinarith [sre_Q_nonneg hβ.le b ((2 : ℝ) ^ (-(n : ℤ)))]
  · simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    have h := (fsQ_ratio (b := b) hβ one_pos hv).1
    rw [mul_one] at h
    have h3 : fsQ β b ((2 : ℝ) ^ (n : ℤ)) ≤ fsQ β b ((2 : ℝ) ^ k) := sre_Q_mono hβ hβ8 hlt.le
    rw [zpow_natCast] at h3
    rw [div_lt_iff₀ hQ1] at hn1
    nlinarith [mul_le_mul_of_nonneg_right hvv hQ1.le]

omit [NeZero N] in
private theorem sre_radius_char {β b E : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hE : 0 < E) (k : ℤ) :
    sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ E} = k ↔
      (fsQ β b ((2 : ℝ) ^ k) ≤ E ∧ E < fsQ β b ((2 : ℝ) ^ (k + 1))) := by
  obtain ⟨hne, hbdd⟩ := sre_set_facts (b := b) hβ hβ8 hE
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
    have := sre_Q_mono (b := b) hβ hβ8 hlt
    linarith

/-- The row radius is measurable. -/
private theorem sre_R_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (j : Site N) :
    Measurable fun w => rowRadius (S w) β (b w) j := by
  set e : α → ℝ := fun w => fsE (S w) β (b w) j with he
  have hem : Measurable e := sre_E_meas hS hb β j
  set K : α → ℤ := fun w => sSup {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} with hK
  have hQk : ∀ k : ℤ, Measurable fun w => fsQ β (b w) ((2 : ℝ) ^ k) := fun k =>
    (sre_Q_meas β).comp (hb.prodMk measurable_const)
  have hKm : Measurable K := by
    refine measurable_to_countable' fun k => ?_
    have : K ⁻¹' {k} = ({w | 0 < e w} ∩ ({w | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} ∩
        {w | e w < fsQ β (b w) ((2 : ℝ) ^ (k + 1))})) ∪ ({w | e w ≤ 0} ∩ {_w | (0 : ℤ) = k}) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hK, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      by_cases hw : 0 < e w
      · simp only [hw, true_and, not_le.2 hw, false_and, or_false]
        exact sre_radius_char hβ hβ8 hw k
      · have hemp : {k : ℤ | fsQ β (b w) ((2 : ℝ) ^ k) ≤ e w} = ∅ := by
          ext k'
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (not_lt.1 hw) (sre_Q_pos hβ _ (by positivity))
        simp only [hw, false_and, not_lt.1 hw, true_and, false_or, hemp, Int.csSup_empty]
    rw [this]
    refine MeasurableSet.union ((measurableSet_lt measurable_const hem).inter
      ((measurableSet_le (hQk k) hem).inter (measurableSet_lt hem (hQk (k + 1)))))
      ((measurableSet_le hem measurable_const).inter ?_)
    by_cases h0 : (0 : ℤ) = k
    · simp [h0]
    · simp [h0]
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp hKm

private theorem sre_win_meas (hS : ∀ i k, Measurable fun w => S w i k) (hb : Measurable b)
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (a h : ℝ) (j : Site N) :
    MeasurableSet {w | IsWindowRow (S w) β (b w) a h j} := by
  have hE := sre_E_meas hS hb β j
  have hR := sre_R_meas hS hb hβ hβ8 j
  have h1 : Measurable fun w => a * Real.sqrt (fsE (S w) β (b w) j) := measurable_const.mul hE.sqrt
  have h2 : Measurable fun w => |Real.logb 2 (rowRadius (S w) β (b w) j) - b w| := by
    unfold Real.logb
    fun_prop
  exact ((measurableSet_lt measurable_const hE).inter (measurableSet_le h1
    (sre_L_meas hS hb j))).inter (measurableSet_le h2 measurable_const)

end Good

/-! ### Bounds on the sphere data and good integrands over the groups -/

section GoodGroups

variable {N : ℕ} [NeZero N]

private theorem sre_r_le (a b : Site N) : ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

private theorem sre_E_le (S : Matrix (Site N) (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ)
    (j : Site N) : fsE S β b j ≤ (N : ℝ) ^ 2 * (β / 2) := by
  unfold fsE
  calc ∑ k, scatP S j k * fsQ β b ‖siteVec N j - siteVec N k‖
      ≤ ∑ k, scatP S j k * ((N : ℝ) ^ 2 * (β / 2)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (sre_r_le j k) 2) (sre_psi_le hβ _ _)
          (sre_psi_nonneg hβ _ _) (by positivity)) (sre_P_nonneg S j k)
    _ ≤ 1 * ((N : ℝ) ^ 2 * (β / 2)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sre_sumP_le S j) (by positivity)
    _ = _ := one_mul _

private theorem sre_B_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i j : Site N) : ‖(S - 1) i j‖ ≤ 2 := by
  rw [Matrix.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖(1 : Matrix (Site N) (Site N) ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  linarith [entry_norm_bound_of_unitary hS i j]

/-- `‖C'_{ij}‖ ≤ 2c` for data of norm at most `c`. -/
private theorem sre_com_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i j : Site N) :
    ‖fsCom S f i j‖ ≤ 2 * c := by
  rw [fsCom, norm_smul]
  have h1 : ‖fsCplx f j - fsCplx f i‖ ≤ 2 * c := by
    refine (norm_sub_le _ _).trans ?_
    rw [sre_cplx_norm, sre_cplx_norm]
    linarith [hf i, hf j]
  calc ‖S i j‖ * ‖fsCplx f j - fsCplx f i‖ ≤ 1 * (2 * c) :=
        mul_le_mul (entry_norm_bound_of_unitary hS i j) h1 (norm_nonneg _) zero_le_one
    _ = 2 * c := one_mul _

/-- `‖Y'_{ik}‖ ≤ (n + 1)c` for data of norm at most `c`, `n` the number of sites. -/
private theorem sre_tv_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i k : Site N) :
    ‖testVar S (fsCplx f) i k‖ ≤ (Fintype.card (Site N) + 1) * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
  unfold testVar
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ l, (S i l * star (S k l)) • fsCplx f l‖ ≤ Fintype.card (Site N) * c := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => ‖(S i l * star (S k l)) • fsCplx f l‖) c fun l _ => by
        rw [norm_smul, norm_mul, norm_star, sre_cplx_norm]
        have h2 := mul_le_mul (entry_norm_bound_of_unitary hS i l)
          (entry_norm_bound_of_unitary hS k l) (norm_nonneg _) zero_le_one
        calc ‖S i l‖ * ‖S k l‖ * ‖f l‖ ≤ 1 * 1 * c :=
              mul_le_mul h2 (hf l) (norm_nonneg _) (by norm_num)
          _ = c := by ring
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  have h2 : ‖(if i = k then fsCplx f i else 0)‖ ≤ c := by
    split_ifs
    · rw [sre_cplx_norm]; exact hf i
    · rw [norm_zero]; exact hc
  linarith

/-- `|Re⟨C'_{ij}, B_{kj}Y'_{ik}⟩| ≤ 2c · 2(n + 1)c`. -/
private theorem sre_T_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i j k : Site N) :
    |(inner ℂ (fsCom S f i j) ((S - 1) k j • testVar S (fsCplx f) i k)).re| ≤
      2 * c * (2 * ((Fintype.card (Site N) + 1) * c)) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine mul_le_mul (sre_com_bd hS hf i j) ?_ (norm_nonneg _) (by positivity)
  rw [norm_smul]
  exact mul_le_mul (sre_B_le hS k j) (sre_tv_bd hS hf i k) (norm_nonneg _) (by norm_num)

omit [NeZero N] in
private theorem sre_sph_le (R : ℝ) (x : ℝ × ℝ) (l : Site N) :
    ‖sphereTest N R x l‖ ≤ |sphereC N R| :=
  (sphere_norm_stereo _ _ _ _).le

/-- `Σ_t Σ_{j ∈ A_t} w_{tj} d_j ≤ M Σ_j d_j` when `Σ_{t ∋ j} w_{tj} ≤ M` and `d ≥ 0`. -/
private theorem sre_swap_w {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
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
private theorem sre_fam_meas {Cg : ℝ} {n : ℕ}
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

/-- The group with the scale, the cell point and the four index sets of `G`, and `ρ = 1`. -/
def spatialReject_strip {N : ℕ} (R : ℝ) (o : Site N) (I J L₁ L₂ : Finset (Site N)) : FSGroup N :=
  ⟨R, o, I, J, L₁, L₂, fun _ => 1⟩

/-- A sum over the groups of `ψ(R) X'(F)`, with `F` a functional of the group, not depending on
the row numbers, that is measurable and bounded on the sphere data, is a good integrand. -/
private theorem sre_good_grp (hA : X.Admissible) (hβ : 0 ≤ X.beta)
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
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (sre_G_bound hg 0 0 0).1.trans (sre_G_bound hg 0 0 0).2
  refine ⟨?_, Fintype.card (Fin n) * (X.beta / 2 *
      (C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * B))), fun q z _ => ?_⟩
  · refine Finset.measurable_sum _ fun t _ => ?_
    have e : ∀ w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ, F (X.S w.1.1) (Γ t w.1.1 w.2) =
        F (X.S w.1.1) (spatialReject_strip (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I
          (Γ t w.1.1 w.2).J (Γ t w.1.1 w.2).L₁ (Γ t w.1.1 w.2).L₂) := fun w => hρ _ _
    simp only [e]
    refine sre_fam_meas hG t
      (fun R o I J L₁ L₂ w => fsPsi X.beta (X.b₀ w.1.1.2 + w.2) R *
        testAt X.N X.m X.g w.1.2 (F (X.S w.1.1) (spatialReject_strip R o I J L₁ L₂)))
            fun o I J L₁ L₂ => ?_
    have hpsi : Measurable fun v : ℝ × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
        fsPsi X.beta (X.b₀ v.2.1.1.2 + v.2.2) v.1 :=
      (sre_psi_meas _).comp (((hA.b₀_meas.comp measurable_snd.fst.fst.snd).add
        measurable_snd.snd).prodMk measurable_fst)
    refine hpsi.mul ?_
    refine sre_tA_meas hg X.m (α := ℝ × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ))
      (y := fun v => v.2.1.2) measurable_snd.fst.snd
      (F := fun v => F (X.S v.2.1.1) (spatialReject_strip v.1 o I J L₁ L₂)) ?_
    exact (hF o I J L₁ L₂).comp ((measurable_fst.fst.prodMk measurable_fst.snd.fst.fst).prodMk
      measurable_snd)
  · refine sre_abs_sum _ (by positivity) fun t _ => ?_
    rw [abs_mul, abs_of_nonneg (sre_psi_nonneg hβ _ _)]
    exact mul_le_mul (sre_psi_le hβ _ _) (sre_tA_bd hg X.m q.2 fun x => hB _ _ x)
      (abs_nonneg _) (by positivity)

private theorem sre_profU (X : FSData) (b r : ℝ) : profU X.psi b r = fsQ X.beta b r := by
  unfold profU fsQ fsPsi FSData.psi
  split_ifs <;> simp

private theorem sre_FF_nonneg (hA : X.Admissible) (hZ : 0 ≤ X.Z) (hβ : 0 ≤ X.beta) :
    0 ≤ X.FF := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  refine sre_brk_nonneg hZ fun q z _ => ?_
  simp only [wEnergy, FSData.wt, oneWeight, sre_profU, FSData.G]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg
    (sre_W_nonneg _ i k) (mul_nonneg (sre_G_bound hg _ _ _).1 (sre_Q_nonneg hβ _ _))

open scoped Classical in
/-- The integrand of `μ(sel)` of §44.1.2. -/
def spatialReject_muI (Y : FSData) (sel : Y.Ω × ℝ → ℝ → Site Y.N → Site Y.N → Site Y.N → Prop)
    (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) : ℝ :=
  ∑ j, ∑ i, ∑ l, if 0 < fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
    Y.G q.2 j * fsQ Y.beta (Y.b₀ q.1.2 + z) (rowRadius (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) *
      scatAlpha (Y.S q.1) j * scatP (Y.S q.1) j i * scatP (Y.S q.1) j l
  else 0

/-- The integrand of `μ(sel)` is good and nonnegative for a measurable selection. -/
private theorem sre_mu_good (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 < X.beta)
    (hβ8 : X.beta ≤ Real.log 2 / 8)
    (sel : X.Ω × ℝ → ℝ → Site X.N → Site X.N → Site X.N → Prop)
    (hs : ∀ j i l, MeasurableSet {w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ | sel w.1.1 w.2 j i l}) :
    spatialProduct_good X (spatialReject_muI X sel) ∧ ∀ q z, 0 ≤ spatialReject_muI X sel q z := by
  have hS : ∀ i k, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 i k :=
    fun i k => (hA.meas i k).comp measurable_fst.fst
  have hb : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.b₀ w.1.1.2 + w.2 :=
    (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hG := isSpreadKernel_gKer hAmb.scale hg
  set M := 15 / ((2 : ℝ) ^ X.m) ^ 2 * ((X.N : ℝ) ^ 2 * (X.beta / 2)) *
    ((Fintype.card (Site X.N) : ℝ) * 4) * 1 * 1
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) (j i l : Site X.N),
      0 ≤ (if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
        X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
          scatAlpha (X.S q.1) j * scatP (X.S q.1) j i * scatP (X.S q.1) j l else 0) ∧
      (if 0 < fsE (X.S q.1) X.beta (X.b₀ q.1.2 + z) j ∧ sel q.1 z j i l then
        X.G q.2 j * fsQ X.beta (X.b₀ q.1.2 + z) (rowRadius (X.S q.1) X.beta (X.b₀ q.1.2 + z) j) *
          scatAlpha (X.S q.1) j * scatP (X.S q.1) j i * scatP (X.S q.1) j l else 0) ≤ M :=
      fun q z j i l => by
    split_ifs with h
    · have hQ := (rowRadius_spec (X.S q.1) hβ hβ8 h.1).2.1
      exact sre_mul_bd (sre_mul_bd (sre_mul_bd (sre_mul_bd ⟨hG.nonneg _ _, hG.le _ _⟩
        ⟨sre_Q_nonneg hβ.le _ _, hQ.trans (sre_E_le _ hβ.le _ j)⟩)
        ⟨sre_alpha_nonneg _ j, sre_alpha_le (hA.unitary q.1) j⟩)
        ⟨sre_P_nonneg _ j i, sre_P_le_one _ j i⟩) ⟨sre_P_nonneg _ j l, sre_P_le_one _ j l⟩
    · exact ⟨le_rfl, hM0⟩
  have hbd : ∀ q z, 0 ≤ spatialReject_muI X sel q z ∧
      spatialReject_muI X sel q z ≤ Fintype.card (Site X.N) *
      (Fintype.card (Site X.N) * (Fintype.card (Site X.N) * M)) := fun q z =>
    sre_sum_bd _ (by positivity) fun j _ => sre_sum_bd _ (by positivity) fun i _ =>
      sre_sum_bd _ hM0 fun l _ => hterm q z j i l
  refine ⟨⟨?_, _, fun q z _ => abs_le.2 ⟨by linarith [(hbd q z).1, (hbd q z).2], (hbd q z).2⟩⟩,
    fun q z => (hbd q z).1⟩
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.ite ((measurableSet_lt measurable_const
    (sre_E_meas hS hb X.beta j)).inter (hs j i l)) ?_ measurable_const
  exact (((((hG.meas j).comp measurable_fst.snd).mul
    ((sre_Q_meas X.beta).comp (hb.prodMk (sre_R_meas hS hb hβ hβ8 j)))).mul
    (sre_alpha_meas hS j)).mul (sre_P_meas hS j i)).mul (sre_P_meas hS j l)

end GoodGroups

/-! ### The decomposition of the test over the parts and the portions, §44.1.6 [step:FS6] -/

section Decomp

variable {N : ℕ} [NeZero N]

/-- `𝒦 = {k : r_{ko} ≤ 𝓑²⁰R}` of (44.13) [eq:FS12]. -/
def spatialReject_K (Bp : ℝ) (G : FSGroup N) : Finset (Site N) :=
  Finset.univ.filter (fun k => ‖siteVec N k - siteVec N G.o‖ ≤ Bp ^ (20 : ℝ) * G.R)

/-- The columns `j ∈ J` with `0 < u_{jl} ≤ 1`. -/
def spatialReject_JS (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (l : Site N) :
    Finset (Site N) :=
  G.J.filter (fun j => 0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1)

/-- `Re⟨C'_{ij}, B_{kj} Y'_{ik}⟩`. -/
def spatialReject_T (S : Matrix (Site N) (Site N) ℂ) (f : Site N → EuclideanSpace ℝ (Fin 5))
    (i j k : Site N) : ℝ :=
  (inner ℂ (fsCom S f i j) ((S - 1) k j • testVar S (fsCplx f) i k)).re

/-- `Σ_{i ∈ I, k ∈ 𝒦} |Y'_{ik}|²`. -/
def spatialReject_Yk (Bp : ℝ) (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ G.I, ∑ k ∈ spatialReject_K Bp G, ‖testVar S (fsCplx f) i k‖ ^ 2

/-- The direct test of the first rejection: `Σ_b Σ_{l ∈ L_b} Σ_{j ∈ J_l} P_{jl}
Σ_{i ∈ I, h_{il} < t₁v} |S_{ij}|² ‖f_i − f_j‖²`. -/
def spatialReject_A1 (S : Matrix (Site N) (Site N) ℂ) (t₁ : ℝ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ b : Fin 2, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l,
    ∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
      (scatP S j l * ‖S i j‖ ^ 2) * ‖f i - f j‖ ^ 2

private theorem sre_part_sum (Bp c₁ : ℝ) (G : FSGroup N) (g : Site N → ℝ) :
    ∑ b : Fin 2, ∑ k ∈ fsPart Bp c₁ G b, g k = ∑ k ∈ spatialReject_K Bp G, g k := by
  rw [Fin.sum_univ_two, ← Finset.sum_filter_add_sum_filter_not (spatialReject_K Bp G)
    (fun k => ∀ l ∈ G.L₁, c₁ * G.R / 3 ≤ ‖siteVec N k - siteVec N l‖)]
  unfold fsPart spatialReject_K
  congr 1

private theorem sre_pi_nonneg (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (b : Fin 2)
    (j l : Site N) : 0 ≤ scatP S j l / fsLmass S G b j :=
  div_nonneg (sre_P_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => sre_P_nonneg _ _ _)

private theorem sre_pi_le (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (b : Fin 2)
    (j l : Site N) {pr : ℝ} (hpr : 0 < pr) (hm : pr ≤ fsLmass S G b j) :
    scatP S j l / fsLmass S G b j ≤ scatP S j l / pr :=
  div_le_div_of_nonneg_left (sre_P_nonneg _ _ _) hpr hm

/-- `Σ_b Σ_{l ∈ L_b} Σ_{j ∈ J_l} π_j(l) Y_{blj} ≤ Σ_b Σ_{j ∈ J} X_{bj}` for `Y ≤ X`, since
`Σ_l π_j(l) = 1` when `m_j ≥ p > 0`. -/
private theorem sre_pi_sum (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) {pr : ℝ}
    (hpr : 0 < pr) (hm : ∀ j ∈ G.J, ∀ b, pr ≤ fsLmass S G b j)
    (Y : Fin 2 → Site N → Site N → ℝ) (X : Fin 2 → Site N → ℝ)
    (hY : ∀ b, ∀ l ∈ fsLb G b, ∀ j ∈ spatialReject_JS S G l, Y b l j ≤ X b j) :
    ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j * Y b l j ≤
      ∑ b, ∑ j ∈ G.J, X b j := by
  refine Finset.sum_le_sum fun b _ => ?_
  calc _ ≤ ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j * X b j :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hY b l hl j hj) (sre_pi_nonneg _ _ _ _ _)
    _ = ∑ j ∈ G.J, ∑ l ∈ (fsLb G b).filter (fun l => 0 < wQ (scatW S) j l ∧
          wQ (scatW S) j l ≤ 1), scatP S j l / fsLmass S G b j * X b j :=
        Finset.sum_comm' fun l j => by simp only [spatialReject_JS, Finset.mem_filter]; tauto
    _ = ∑ j ∈ G.J, X b j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        change fsLmass S G b j / fsLmass S G b j * X b j = X b j
        rw [div_self (hpr.trans_le (hm j hj b)).ne', one_mul]

private theorem sre_split3 {ι : Type*} (I F : Finset ι) (p q : ι → Prop) [DecidablePred p]
    [DecidablePred q] (T : ι → ι → ℝ) :
    ∑ i ∈ I, ∑ k ∈ F, T i k = (∑ i ∈ I.filter p, ∑ k ∈ F.filter q, T i k) +
      ((∑ i ∈ I.filter (fun i => ¬ p i), ∑ k ∈ F, T i k) +
        ∑ i ∈ I.filter p, ∑ k ∈ F.filter (fun k => ¬ q k), T i k) := by
  rw [← Finset.sum_filter_add_sum_filter_not I p]
  have e : ∀ i, ∑ k ∈ F, T i k =
      (∑ k ∈ F.filter q, T i k) + ∑ k ∈ F.filter (fun k => ¬ q k), T i k :=
    fun i => (Finset.sum_filter_add_sum_filter_not F q _).symm
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]
  ring

/-- The decomposition of the near part over the parts `F_b`, the portions `L_b` and the local
masses: `near = retained + Σ π_j(l) (rejected terms)`. -/
private theorem sre_decomp (S : Matrix (Site N) (Site N) ℂ) (Bp c₁ t₁ t₂ : ℝ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) (hm : ∀ j ∈ G.J, ∀ b, fsLmass S G b j ≠ 0) :
    fsNear S Bp G f = fsRet S Bp c₁ t₁ t₂ G f + ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l,
      scatP S j l / fsLmass S G b j *
        ((∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
          ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k) +
        ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
          ∑ k ∈ (fsPart Bp c₁ G b).filter
            (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l)
                , spatialReject_T S f i j k) := by
  have e1 : fsNear S Bp G f = ∑ b : Fin 2, ∑ j ∈ G.J, ∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b,
      spatialReject_T S f i j k := by
    have e0 : fsNear S Bp G f = ∑ i ∈ G.I, ∑ j ∈ G.J, ∑ b : Fin 2, ∑ k ∈ fsPart Bp c₁ G b,
        spatialReject_T S f i j k := by
      unfold fsNear
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sre_part_sum]
      simp only [spatialReject_K, spatialReject_T, inner_sum, Complex.re_sum]
    rw [e0, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  have e2 : ∀ b : Fin 2, ∑ j ∈ G.J, ∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k =
      ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
        ∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k := by
    intro b
    rw [Finset.sum_comm' (s := fsLb G b) (t' := G.J) (s' := fun j => (fsLb G b).filter (fun l =>
      0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1)) fun l j => by
        simp only [spatialReject_JS, Finset.mem_filter]; tauto]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    change _ = fsLmass S G b j / fsLmass S G b j * _
    rw [div_self (hm j hj b), one_mul]
  rw [e1, Finset.sum_congr rfl fun b _ => e2 b]
  unfold fsRet spatialReject_JS
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, sre_split3 G.I (fsPart Bp c₁ G b)
    (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l)
    (fun k => t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l)]
  rfl

private theorem sre_amgm {a b ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    a * b ≤ θ / 2 * (a ^ 2 / ρ) + 1 / (2 * θ) * (ρ * b ^ 2) := by
  have h : θ / 2 * (a ^ 2 / ρ) + 1 / (2 * θ) * (ρ * b ^ 2) - a * b =
      (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by
    field_simp
    ring
  have : 0 ≤ (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by positivity
  linarith

/-- The first rejection: the rows `i` with `h_{il} < t₁v` contribute at most
`(ε/(2p)) A₁ + (2/ε) Σ_{i ∈ I, k ∈ 𝒦} |Y'_{ik}|²`. -/
private theorem sre_R1 {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hT : Sᵀ = S) (Bp c₁ t₁ : ℝ) (G : FSGroup N) (f : Site N → EuclideanSpace ℝ (Fin 5))
    {pr ε : ℝ} (hpr : 0 < pr) (hε : 0 < ε) (hm : ∀ j ∈ G.J, ∀ b, pr ≤ fsLmass S G b j) :
    ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
      ∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k ≤
      ε / (2 * pr) * spatialReject_A1 S t₁ G f + 2 / ε * spatialReject_Yk Bp S G f := by
  set V : Fin 2 → Site N → Site N → EuclideanSpace ℂ (Fin 5) := fun b i j =>
    ∑ k ∈ fsPart Bp c₁ G b, (S - 1) k j • testVar S (fsCplx f) i k with hV
  have hterm : ∀ b, ∀ l ∈ fsLb G b, ∀ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
      ∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k ≤
      ε / (2 * pr) * (∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤
        wH (scatW S) i l), (scatP S j l * ‖S i j‖ ^ 2) * ‖f i - f j‖ ^ 2) +
      scatP S j l / fsLmass S G b j * (1 / (2 * ε) * ∑ i ∈ G.I, ‖V b i j‖ ^ 2) := by
    intro b l _ j hj
    have hjJ := (Finset.mem_filter.1 hj).1
    have hπ0 := sre_pi_nonneg S G b j l
    have hπ := sre_pi_le S G b j l hpr (hm j hjJ b)
    set A := G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l)
    have h1 : ∀ i, ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k ≤
        ε / 2 * ‖fsCom S f i j‖ ^ 2 + 1 / (2 * ε) * ‖V b i j‖ ^ 2 := by
      intro i
      have e : ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k =
          (inner ℂ (fsCom S f i j) (V b i j)).re := by
        simp only [hV, spatialReject_T, inner_sum, Complex.re_sum]
      rw [e]
      refine (re_inner_le_norm (𝕜 := ℂ) (fsCom S f i j) (V b i j)).trans ?_
      have := sre_amgm (a := ‖fsCom S f i j‖) (b := ‖V b i j‖) one_pos hε
      simpa using this
    have h2 : ∑ i ∈ A, ‖V b i j‖ ^ 2 ≤ ∑ i ∈ G.I, ‖V b i j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h3 : scatP S j l / fsLmass S G b j * (ε / 2 * ∑ i ∈ A, ‖fsCom S f i j‖ ^ 2) ≤
        ε / (2 * pr) * ∑ i ∈ A, (scatP S j l * ‖S i j‖ ^ 2) * ‖f i - f j‖ ^ 2 := by
      have e : ∑ i ∈ A, (scatP S j l * ‖S i j‖ ^ 2) * ‖f i - f j‖ ^ 2 =
          scatP S j l * ∑ i ∈ A, ‖fsCom S f i j‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [sre_com_sq]; ring
      rw [e]
      have h0 : 0 ≤ ∑ i ∈ A, ‖fsCom S f i j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right hπ (mul_nonneg (by positivity : 0 ≤ ε / 2) h0)
      calc _ ≤ scatP S j l / pr * (ε / 2 * ∑ i ∈ A, ‖fsCom S f i j‖ ^ 2) := this
        _ = _ := by field_simp
    calc scatP S j l / fsLmass S G b j * ∑ i ∈ A, ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k
        ≤ scatP S j l / fsLmass S G b j * (ε / 2 * (∑ i ∈ A, ‖fsCom S f i j‖ ^ 2) +
            1 / (2 * ε) * ∑ i ∈ A, ‖V b i j‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hπ0
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => h1 i
      _ ≤ _ := by
          rw [mul_add]
          refine add_le_add h3 (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (by positivity)) hπ0)
  calc _ ≤ ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l,
        (ε / (2 * pr) * (∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤
          wH (scatW S) i l), (scatP S j l * ‖S i j‖ ^ 2) * ‖f i - f j‖ ^ 2) +
        scatP S j l / fsLmass S G b j * (1 / (2 * ε) * ∑ i ∈ G.I, ‖V b i j‖ ^ 2)) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun j hj =>
          hterm b l hl j hj
    _ = ε / (2 * pr) * spatialReject_A1 S t₁ G f +
        ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l,
        scatP S j l / fsLmass S G b j * (1 / (2 * ε) * ∑ i ∈ G.I, ‖V b i j‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, spatialReject_A1, Finset.mul_sum]
    _ ≤ ε / (2 * pr) * spatialReject_A1 S t₁ G f + ∑ b, ∑ j ∈ G.J,
        1 / (2 * ε) * ∑ i ∈ G.I, ‖V b i j‖ ^ 2 :=
        add_le_add le_rfl (sre_pi_sum S G hpr hm _ _ fun _ _ _ _ _ => le_rfl)
    _ ≤ ε / (2 * pr) * spatialReject_A1 S t₁ G f + 2 / ε * spatialReject_Yk Bp S G f := by
        refine add_le_add le_rfl ?_
        have hb : ∀ b : Fin 2, ∑ j ∈ G.J, ∑ i ∈ G.I, ‖V b i j‖ ^ 2 ≤
            4 * ∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b, ‖testVar S (fsCplx f) i k‖ ^ 2 := by
          intro b
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => sre_bessel_B hS hT G.J _ _
        calc ∑ b, ∑ j ∈ G.J, 1 / (2 * ε) * ∑ i ∈ G.I, ‖V b i j‖ ^ 2
            = 1 / (2 * ε) * ∑ b, ∑ j ∈ G.J, ∑ i ∈ G.I, ‖V b i j‖ ^ 2 := by
              simp only [Finset.mul_sum]
          _ ≤ 1 / (2 * ε) * ∑ b : Fin 2, 4 * ∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b,
              ‖testVar S (fsCplx f) i k‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hb b) (by positivity)
          _ = 2 / ε * spatialReject_Yk Bp S G f := by
              rw [← Finset.mul_sum, Finset.sum_comm, spatialReject_Yk]
              rw [Finset.sum_congr rfl fun i _ => sre_part_sum Bp c₁ G
                (fun k => ‖testVar S (fsCplx f) i k‖ ^ 2)]
              field_simp
              ring

end Decomp

/-! ### The second rejection: the terms `h_{jk} > η` and the `V`-part -/

section Second

variable {N : ℕ} [NeZero N]

/-- `Σ_{i ∈ I, j ∈ J, k} α_j h_{ij} h_{jk} |Y'_{ik}|²`, the third term of (44.6) on a
group. -/
def spatialReject_Ch (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ G.I, ∑ j ∈ G.J, ∑ k, scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
    ‖testVar S (fsCplx f) i k‖ ^ 2

/-- `a c y ≤ (ε/2)(a²/h₁)(P/h₂) + (1/(2ε)) α h₁ h₂ y²` for `c² = αP`, `h₂ > 0` and `a = 0`
when `h₁ = 0`. -/
private theorem sre_eta_ab {a c y α P h₁ h₂ ε : ℝ} (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hy : 0 ≤ y)
    (hα : 0 ≤ α) (hP : 0 ≤ P) (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂) (hε : 0 < ε) (hc : c ^ 2 = α * P)
    (h0 : h₁ = 0 → a = 0) :
    a * c * y ≤ ε / 2 * (a ^ 2 / h₁ * (P / h₂)) + 1 / (2 * ε) * (α * h₁ * h₂ * y ^ 2) := by
  rcases hh₁.eq_or_lt with h | h
  · rw [h0 h.symm]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero, zero_add]
    positivity
  set X := a ^ 2 / h₁ * (P / h₂)
  set Y := α * h₁ * h₂ * y ^ 2
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hXY : X * Y = (a * c * y) ^ 2 := by
    rw [mul_pow, mul_pow, hc]
    simp only [X, Y]
    field_simp
  have hR : 0 ≤ ε / 2 * X + 1 / (2 * ε) * Y := by positivity
  have hsq : (a * c * y) ^ 2 ≤ (ε / 2 * X + 1 / (2 * ε) * Y) ^ 2 := by
    rw [← hXY]
    have e : (ε / 2 * X + 1 / (2 * ε) * Y) ^ 2 - X * Y = (ε / 2 * X - 1 / (2 * ε) * Y) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (ε / 2 * X - 1 / (2 * ε) * Y)]
  exact (pow_le_pow_iff_left₀ (by positivity) hR two_ne_zero).1 hsq

/-- The terms `h_{jk} > η` of the second rejection: at most
`(ε/η) Σ|U|²/h + (1/ε) Σ α h h |Y'|²`. -/
private theorem sre_Reta {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) (Bp c₁ t₁ t₂ : ℝ)
    (G : FSGroup N) (f : Site N → EuclideanSpace ℝ (Fin 5)) {pr ε η : ℝ} (hpr : 0 < pr)
    (hε : 0 < ε) (hη : 0 < η) (hm : ∀ j ∈ G.J, ∀ b, pr ≤ fsLmass S G b j)
    (hIJ : ∀ i ∈ G.I, ∀ j ∈ G.J, i ≠ j) :
    ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then 0 else spatialReject_T S f i j k) ≤
      ε / η * fsLineU S G f + 1 / ε * spatialReject_Ch S G f := by
  set X : Site N → ℝ := fun j => ∑ i ∈ G.I, (ε / 2 * (‖fsCom S f i j‖ ^ 2 /
    wH (scatW S) i j) * (1 / η) + 1 / (2 * ε) * ∑ k, scatAlpha S j * wH (scatW S) i j *
      wH (scatW S) j k * ‖testVar S (fsCplx f) i k‖ ^ 2) with hX
  have hpt : ∀ j ∈ G.J, ∀ i ∈ G.I, ∀ k,
      (if wH (scatW S) j k ≤ η then 0 else spatialReject_T S f i j k) ≤
      if wH (scatW S) j k ≤ η then 0 else ε / 2 * (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j *
        (scatP S j k / wH (scatW S) j k)) + 1 / (2 * ε) * (scatAlpha S j * wH (scatW S) i j *
          wH (scatW S) j k * ‖testVar S (fsCplx f) i k‖ ^ 2) := by
    intro j hj i hi k
    split_ifs with h
    · exact le_rfl
    · push Not at h
      have hB : ‖(S - 1) k j‖ ^ 2 = scatAlpha S j * scatP S j k := by
        rw [← sre_W_eq, sre_W_symm hT]; rfl
      refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
      rw [norm_smul, ← mul_assoc]
      refine sre_eta_ab (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (sre_alpha_nonneg _ _)
        (sre_P_nonneg _ _ _) (sre_wH_bd S i j).1 (hη.trans h) hε hB fun h0 => ?_
      have h2 : ‖fsCom S f i j‖ ^ 2 = 0 := by
        rw [sre_com_sq, sre_S_zero hT (hIJ i hi j hj) h0]
        simp
      exact (pow_eq_zero_iff two_ne_zero).1 h2
  have hY : ∀ b, ∀ l ∈ fsLb G b, ∀ j ∈ spatialReject_JS S G l,
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then 0 else spatialReject_T S f i j k) ≤ X j := by
    intro b l _ j hj
    have hjJ := (Finset.mem_filter.1 hj).1
    have hterm : ∀ i ∈ G.I, 0 ≤ ε / 2 * (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) * (1 / η) +
        1 / (2 * ε) * ∑ k, scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
          ‖testVar S (fsCplx f) i k‖ ^ 2 := fun i _ => by
      have h1 := (sre_wH_bd S i j).1
      have h2 : 0 ≤ ∑ k, scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
          ‖testVar S (fsCplx f) i k‖ ^ 2 := Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (sre_alpha_nonneg S j) h1) (sre_wH_bd S j k).1)
          (sq_nonneg _)
      have h3 : 0 ≤ ‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j := div_nonneg (sq_nonneg _) h1
      positivity
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l) G.I) fun i hi _ => hterm i hi)
    refine Finset.sum_le_sum fun i hi => ?_
    have hiI := (Finset.mem_filter.1 hi).1
    have hu := (sre_wH_bd S i j).1
    calc _ ≤ ∑ k, (if wH (scatW S) j k ≤ η then 0 else ε / 2 * (‖fsCom S f i j‖ ^ 2 /
          wH (scatW S) i j * (scatP S j k / wH (scatW S) j k)) + 1 / (2 * ε) *
            (scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
              ‖testVar S (fsCplx f) i k‖ ^ 2)) := by
          refine (Finset.sum_le_sum fun k _ => hpt j hjJ i hiI k).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_)
          split_ifs with h
          · exact le_rfl
          · push Not at h
            have := (sre_wH_bd S j k).1; have := sre_alpha_nonneg S j
            have := sre_P_nonneg S j k
            positivity
      _ ≤ ∑ k, (ε / 2 * (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) *
            (if wH (scatW S) j k ≤ η then 0 else scatP S j k / η) + 1 / (2 * ε) *
              (scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
                ‖testVar S (fsCplx f) i k‖ ^ 2)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hA : 0 ≤ ε / 2 * (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) :=
            mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hu)
          have hc : 0 ≤ 1 / (2 * ε) * (scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
              ‖testVar S (fsCplx f) i k‖ ^ 2) := by
            have := (sre_wH_bd S j k).1; have := sre_alpha_nonneg S j; positivity
          split_ifs with h
          · simp only [mul_zero, zero_add]; exact hc
          · push Not at h
            have hd : scatP S j k / wH (scatW S) j k ≤ scatP S j k / η :=
              div_le_div_of_nonneg_left (sre_P_nonneg _ _ _) hη h.le
            nlinarith [mul_le_mul_of_nonneg_left hd hA]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ ε / 2 *
            (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) from mul_nonneg (by positivity)
              (div_nonneg (sq_nonneg _) hu))) le_rfl
          calc ∑ k, (if wH (scatW S) j k ≤ η then 0 else scatP S j k / η)
              ≤ ∑ k, scatP S j k / η := Finset.sum_le_sum fun k _ => by
                split_ifs
                · exact div_nonneg (sre_P_nonneg _ _ _) hη.le
                · exact le_rfl
            _ = (∑ k, scatP S j k) / η := (Finset.sum_div _ _ _).symm
            _ ≤ 1 / η := div_le_div_of_nonneg_right (sre_sumP_le S j) hη.le
  refine (sre_pi_sum S G hpr hm _ (fun _ j => X j) hY).trans (le_of_eq ?_)
  have e : ∑ j ∈ G.J, X j = ε / (2 * η) * fsLineU S G f + 1 / (2 * ε) * spatialReject_Ch S G f := by
    simp only [hX, fsLineU, spatialReject_Ch]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [Fin.sum_univ_two, e]
  field_simp
  ring

end Second

/-! ### The dyadic scales and the fibre weight -/

section Dyadic

/-- `u ≤ v < 2u` for `v = 2^{⌈log₂ u⌉}` and `u > 0`. -/
private theorem sre_dyad {u : ℝ} (hu : 0 < u) : u ≤ fsDyad u ∧ fsDyad u < 2 * u := by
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
private theorem sre_dyad_sum (E : Finset ℤ) {x : ℝ} (hx : 0 ≤ x) :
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

private theorem sre_ratio {R a b D : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hab : b ≤ a + D) :
    4 / (R ^ 2 * (1 + a ^ 2 / R ^ 2) ^ 2) ≤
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
  have key : 1 + t ^ 2 ≤ (1 + δ) ^ 2 * (1 + s ^ 2) := by
    nlinarith [mul_nonneg hδ (sq_nonneg (s - 1)), mul_nonneg hδ (sq_nonneg s),
      mul_nonneg (sq_nonneg s) (sq_nonneg δ)]
  have key2 : (1 + t ^ 2) ^ 2 ≤ (1 + δ) ^ 4 * (1 + s ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) key 2
    calc (1 + t ^ 2) ^ 2 ≤ ((1 + δ) ^ 2 * (1 + s ^ 2)) ^ 2 := this
      _ = (1 + δ) ^ 4 * (1 + s ^ 2) ^ 2 := by ring
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hR2 : 0 ≤ 4 * R ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key2 hR2]

/-- `λ_R(w − i) ≤ (1 + r_{ik}/R)⁴ λ_R(w − k)`. -/
private theorem sre_lam_harnack (N : ℕ) {R : ℝ} (hR : 0 < R) (w : ℝ × ℝ) (i k : Site N) :
    sphereLam N R w (siteEmb i) ≤
      (1 + ‖siteVec N i - siteVec N k‖ / R) ^ 4 * sphereLam N R w (siteEmb k) := by
  unfold sphereLam lamRaw
  have hab : ‖chordVec N w - siteVec N k‖ ≤
      ‖chordVec N w - siteVec N i‖ + ‖siteVec N i - siteVec N k‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h := sre_ratio hR (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hab
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The fibre weight at the cell point against a separated pair: `λ(x, o) ≤ 16‖f_j − f_l‖²/(c₁R)²`
for `r_{jl} ≥ c₁R` and `r_{jo}, r_{lo} ≤ R/c₁ ≤ R_m`, from (42.2). -/
private theorem sre_lam_le {N : ℕ} [NeZero N] {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (x : ℝ × ℝ)
    {j l o : Site N} {c₁ R : ℝ} (hc₁ : 0 < c₁) (hR : 0 < R) (hRm : R / c₁ ≤ 2 ^ m)
    (hjo : ‖siteVec N j - siteVec N o‖ ≤ R / c₁) (hlo : ‖siteVec N l - siteVec N o‖ ≤ R / c₁)
    (hjl : c₁ * R ≤ ‖siteVec N j - siteVec N l‖) :
    sphereLam N (2 ^ m) x (siteEmb o) ≤
      16 / (c₁ * R) ^ 2 * ‖sphereTest N (2 ^ m) x j - sphereTest N (2 ^ m) x l‖ ^ 2 := by
  obtain ⟨Cs, -, hid⟩ := sphere_identities
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hRm0 : (0 : ℝ) < 2 ^ m := by positivity
  rw [(hid N (2 ^ m) hR1 hm x j l).1]
  have h16 : ∀ u : Site N, ‖siteVec N u - siteVec N o‖ ≤ R / c₁ →
      sphereLam N (2 ^ m) x (siteEmb o) ≤ 16 * sphereLam N (2 ^ m) x (siteEmb u) := by
    intro u hu
    have h := sre_lam_harnack N hRm0 x o u
    have hq0 : 0 ≤ ‖siteVec N o - siteVec N u‖ / 2 ^ m := by positivity
    have hq : ‖siteVec N o - siteVec N u‖ / 2 ^ m ≤ 1 :=
      (div_le_one hRm0).2 ((norm_sub_rev _ _).trans_le (hu.trans hRm))
    have h4 : (1 + ‖siteVec N o - siteVec N u‖ / 2 ^ m) ^ 4 ≤ 16 := by
      have : (1 + ‖siteVec N o - siteVec N u‖ / 2 ^ m) ≤ 2 := by linarith
      calc _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 := by norm_num
    exact h.trans (mul_le_mul_of_nonneg_right h4 (sphereLam_pos N hRm0 x _).le)
  have hj := h16 j hjo
  have hl := h16 l hlo
  have hlo' := (sphereLam_pos N hRm0 x (siteEmb o)).le
  have hlj' := (sphereLam_pos N hRm0 x (siteEmb j)).le
  have hll' := (sphereLam_pos N hRm0 x (siteEmb l)).le
  have hsq : sphereLam N (2 ^ m) x (siteEmb o) ≤ 16 * Real.sqrt (sphereLam N (2 ^ m) x (siteEmb j) *
      sphereLam N (2 ^ m) x (siteEmb l)) := by
    rw [← Real.sqrt_sq hlo', show (16 : ℝ) = Real.sqrt (16 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul hj hl hlo' (by positivity)])
  have hcR : 0 < c₁ * R := mul_pos hc₁ hR
  have hjl2 : (c₁ * R) ^ 2 ≤ ‖siteVec N j - siteVec N l‖ ^ 2 := pow_le_pow_left₀ hcR.le hjl 2
  have hs0 := Real.sqrt_nonneg (sphereLam N (2 ^ m) x (siteEmb j) *
    sphereLam N (2 ^ m) x (siteEmb l))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hjl2 hs0]

end Dyadic

/-! ### The `V`-part of the second rejection on the subrectangles -/

section VPart

variable {N : ℕ} [NeZero N]

/-- `P_{jl} = α_l u_{jl}` for `α_l ≠ 0`. -/
private theorem sre_P_eq (S : Matrix (Site N) (Site N) ℂ) {j l : Site N}
    (hl : scatAlpha S l ≠ 0) : scatP S j l = scatAlpha S l * wQ (scatW S) j l := by
  have hA : wAlpha (scatW S) = scatAlpha S := rfl
  unfold scatP wQ
  rw [hA]
  rcases eq_or_ne (scatAlpha S j) 0 with h | h
  · simp [h]
  · field_simp

/-- `u_{jl} > 0` forces `α_l > 0`. -/
private theorem sre_alpha_pos (S : Matrix (Site N) (Site N) ℂ) {j l : Site N}
    (hu : 0 < wQ (scatW S) j l) : 0 < scatAlpha S l := by
  rcases (sre_alpha_nonneg S l).eq_or_lt with h | h
  · have hA : wAlpha (scatW S) = scatAlpha S := rfl
    unfold wQ at hu
    rw [hA, ← h, mul_zero, div_zero] at hu
    exact absurd hu (lt_irrefl 0)
  · exact h

/-- The `V`-part of the second rejection for one portion `l`, by the fibre bound (44.12)
[eq:FS11] on the subrectangles `I_{lv} × J_{lv}` of the dyadic scales `v = 2^e` of `u_{jl}`. -/
private theorem sre_Vbl {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (x : ℝ × ℝ) (Bp c₁ t₁ t₂ η : ℝ)
    (G : FSGroup N) (b : Fin 2) (l : Site N) {pr ε : ℝ} (hpr : 0 < pr) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (hR : 0 < G.R) (hRm : G.R / c₁ ≤ 2 ^ m)
    (hdo : ∀ u ∈ G.I ∪ G.J, ‖siteVec N u - siteVec N G.o‖ ≤ G.R / c₁)
    (hlo : ‖siteVec N l - siteVec N G.o‖ ≤ G.R / c₁)
    (hsep : ∀ j ∈ G.J, c₁ * G.R ≤ ‖siteVec N j - siteVec N l‖)
    (hmass : ∀ j ∈ G.J, pr ≤ fsLmass S G b j) :
    ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then spatialReject_T S (sphereTest N (2 ^ m) x) i j k else 0) ≤
      ε / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * (∑ j ∈ spatialReject_JS S G l,
          ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then scatP S j l * scatW S k j else 0) *
            ‖sphereTest N (2 ^ m) x j - sphereTest N (2 ^ m) x l‖ ^ 2) +
      1 / (2 * ε) * ∑ e ∈ (spatialReject_JS S G l).image
          (fun j => ⌈Real.logb 2 (wQ (scatW S) j l)⌉),
        scatAlpha S l * (2 : ℝ) ^ e *
          ∑ i ∈ G.I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l),
            ∑ k ∈ fsPart Bp c₁ G b, ‖testVar S (fsCplx (sphereTest N (2 ^ m) x)) i k‖ ^ 2 := by
  set f := sphereTest N (2 ^ m) x with hf
  set ex : Site N → ℤ := fun j => ⌈Real.logb 2 (wQ (scatW S) j l)⌉ with hex
  set E := (spatialReject_JS S G l).image ex with hE
  have hmaps : ∀ j ∈ spatialReject_JS S G l, ex j ∈ E := fun j hj => Finset.mem_image_of_mem ex hj
  set π : Site N → ℝ := fun j => scatP S j l / fsLmass S G b j with hπ
  have hd : ∀ j, fsDyad (wQ (scatW S) j l) = (2 : ℝ) ^ ex j := fun j => rfl
  set Ie : ℤ → Finset (Site N) := fun e =>
    G.I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l) with hIe
  set Ke : ℤ → Finset (Site N) := fun e =>
    (fsPart Bp c₁ G b).filter (fun k => ¬ t₂ * (2 : ℝ) ^ e ≤ wH (scatW S) k l) with hKe
  set Je : ℤ → Finset (Site N) := fun e => (spatialReject_JS S G l).filter
      (fun j => ex j = e) with hJe
  set Q : Site N → Site N → ℝ := fun j k =>
    (if wH (scatW S) j k ≤ η then scatP S j l * scatW S k j else 0) * ‖f j - f l‖ ^ 2 with hQ
  have hL : ∑ j ∈ spatialReject_JS S G l, π j *
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0) =
      ∑ e ∈ E, ∑ j ∈ Je e, π j * ∑ i ∈ Ie e, ∑ k ∈ Ke e,
        (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j hj => ?_
    have hje : ex j = e := (Finset.mem_filter.1 hj).2
    simp only [hd, hje, hIe, hKe]
  have hA2 : ∑ j ∈ spatialReject_JS S G l, ∑ k ∈ (fsPart Bp c₁ G b).filter
      (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l), Q j k =
      ∑ e ∈ E, ∑ j ∈ Je e, ∑ k ∈ Ke e, Q j k := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j hj => ?_
    have hje : ex j = e := (Finset.mem_filter.1 hj).2
    simp only [hd, hje, hKe]
  have hper : ∀ e ∈ E, ∑ j ∈ Je e, π j * ∑ i ∈ Ie e, ∑ k ∈ Ke e,
      (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0) ≤
      ε / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * (∑ j ∈ Je e, ∑ k ∈ Ke e, Q j k) +
      1 / (2 * ε) * (scatAlpha S l * (2 : ℝ) ^ e * ∑ i ∈ Ie e, ∑ k ∈ fsPart Bp c₁ G b,
        ‖testVar S (fsCplx f) i k‖ ^ 2) := by
    intro e he
    obtain ⟨j₀, hj₀, hj₀e⟩ := Finset.mem_image.1 he
    have hαl : 0 < scatAlpha S l := sre_alpha_pos S (Finset.mem_filter.1 hj₀).2.1
    set w := scatAlpha S l * (2 : ℝ) ^ e with hw
    have hw0 : 0 < w := by positivity
    -- the coefficients of the subrectangle
    set c : Site N → Site N → ℂ := fun k j =>
      ((if wH (scatW S) j k ≤ η then π j else 0 : ℝ) : ℂ) * star ((S - 1) k j) with hc
    have hcT : ∀ i j k, π j * (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0) =
        (inner ℂ (c k j • fsCom S f i j) (testVar S (fsCplx f) i k)).re := by
      intro i j k
      simp only [hc, spatialReject_T, inner_smul_left, inner_smul_right]
      split_ifs
      · simp only [map_mul, starRingEnd_apply, star_star]
        simp [Complex.mul_re]
        ring
      · simp
    have hsum : ∑ j ∈ Je e, π j * ∑ i ∈ Ie e, ∑ k ∈ Ke e,
        (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0) =
        ∑ i ∈ Ie e, ∑ k ∈ Ke e, (inner ℂ (∑ j ∈ Je e, c k j • fsCom S f i j)
          (testVar S (fsCplx f) i k)).re := by
      simp only [Finset.mul_sum, hcT, sum_inner, Complex.re_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hsum]
    -- the fibre bound on the subrectangle
    have hsub : ∀ u ∈ Ie e ∪ Je e, ‖siteVec N u - siteVec N G.o‖ ≤ G.R / c₁ := by
      intro u hu
      rcases Finset.mem_union.1 hu with h | h
      · exact hdo u (Finset.mem_union_left _ (Finset.mem_filter.1 h).1)
      · exact hdo u (Finset.mem_union_right _ (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1)
    have hfib : ∀ k, ∑ i ∈ Ie e, ‖∑ j ∈ Je e, c k j • fsCom S f i j‖ ^ 2 ≤
        16 * (G.R / c₁) ^ 2 * sphereLam N (2 ^ m) x (siteEmb G.o) * ∑ j ∈ Je e, ‖c k j‖ ^ 2 :=
      fun k => spatialLines_fibre hS hm x hsub hRm (c k)
    have hcj : ∀ k, ∀ j ∈ Je e, 16 * (G.R / c₁) ^ 2 * sphereLam N (2 ^ m) x (siteEmb G.o) *
        ‖c k j‖ ^ 2 / w ≤ 256 / (c₁ ^ 4 * pr ^ 2) * Q j k := by
      intro k j hj
      have hjS := (Finset.mem_filter.1 hj).1
      have hjJ := (Finset.mem_filter.1 hjS).1
      have hu := (Finset.mem_filter.1 hjS).2
      have hje : ex j = e := (Finset.mem_filter.1 hj).2
      have hlam := sre_lam_le hm x hc₁ hR hRm (hdo j (Finset.mem_union_right _ hjJ)) hlo
        (hsep j hjJ)
      have hm0 := hpr.trans_le (hmass j hjJ)
      have hP0 := sre_P_nonneg S j l
      have hπ0 : 0 ≤ π j := div_nonneg hP0 hm0.le
      have hπP : π j ≤ scatP S j l / pr := div_le_div_of_nonneg_left hP0 hpr (hmass j hjJ)
      have hPw : scatP S j l ≤ w := by
        rw [sre_P_eq S hαl.ne', hw]
        refine mul_le_mul_of_nonneg_left ?_ hαl.le
        rw [← hje]
        exact (sre_dyad hu.1).1
      have hcn : ‖c k j‖ ^ 2 = (if wH (scatW S) j k ≤ η then π j ^ 2 * scatW S k j else 0) := by
        simp only [hc]
        split_ifs
        · rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hπ0,
            mul_pow]
          rfl
        · simp
      have hlam0 := (sphereLam_pos N (by positivity : (0 : ℝ) < 2 ^ m) x (siteEmb G.o)).le
      have hW0 := sre_W_nonneg S k j
      simp only [hcn, hQ]
      split_ifs with hk
      · have hπ2 : π j ^ 2 / w ≤ scatP S j l / pr ^ 2 := by
          rw [div_le_div_iff₀ hw0 (by positivity)]
          have h1 : π j ^ 2 ≤ (scatP S j l / pr) ^ 2 := pow_le_pow_left₀ hπ0 hπP 2
          have h2 : (scatP S j l / pr) ^ 2 * pr ^ 2 = scatP S j l * scatP S j l := by
            field_simp
          nlinarith [mul_le_mul_of_nonneg_left hPw hP0]
        have hcR : (0 : ℝ) < c₁ * G.R := mul_pos hc₁ hR
        have e1 : 16 * (G.R / c₁) ^ 2 * (16 / (c₁ * G.R) ^ 2) = 256 / c₁ ^ 4 := by
          field_simp
          ring
        calc 16 * (G.R / c₁) ^ 2 * sphereLam N (2 ^ m) x (siteEmb G.o) *
              (π j ^ 2 * scatW S k j) / w
            = 16 * (G.R / c₁) ^ 2 * sphereLam N (2 ^ m) x (siteEmb G.o) *
              (π j ^ 2 / w) * scatW S k j := by ring
          _ ≤ 16 * (G.R / c₁) ^ 2 * (16 / (c₁ * G.R) ^ 2 * ‖f j - f l‖ ^ 2) *
              (scatP S j l / pr ^ 2) * scatW S k j := by
            gcongr
          _ = 256 / (c₁ ^ 4 * pr ^ 2) * (scatP S j l * scatW S k j * ‖f j - f l‖ ^ 2) := by
            rw [show 16 * (G.R / c₁) ^ 2 * (16 / (c₁ * G.R) ^ 2 * ‖f j - f l‖ ^ 2) *
              (scatP S j l / pr ^ 2) * scatW S k j = (16 * (G.R / c₁) ^ 2 *
                (16 / (c₁ * G.R) ^ 2)) * ‖f j - f l‖ ^ 2 * (scatP S j l / pr ^ 2) *
                  scatW S k j by ring, e1]
            field_simp
      · simp
    -- the AM-GM bound with the weight `w = α_l 2^e`
    calc ∑ i ∈ Ie e, ∑ k ∈ Ke e, (inner ℂ (∑ j ∈ Je e, c k j • fsCom S f i j)
          (testVar S (fsCplx f) i k)).re
        ≤ ∑ i ∈ Ie e, ∑ k ∈ Ke e, (ε / 2 * (‖∑ j ∈ Je e, c k j • fsCom S f i j‖ ^ 2 / w) +
          1 / (2 * ε) * (w * ‖testVar S (fsCplx f) i k‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (sre_amgm hw0 hε)
      _ = ε / 2 * (∑ k ∈ Ke e, (∑ i ∈ Ie e, ‖∑ j ∈ Je e, c k j • fsCom S f i j‖ ^ 2) / w) +
          1 / (2 * ε) * (w * ∑ i ∈ Ie e, ∑ k ∈ Ke e, ‖testVar S (fsCplx f) i k‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
          congr 1
          exact Finset.sum_comm
      _ ≤ ε / 2 * (∑ k ∈ Ke e, ∑ j ∈ Je e, 256 / (c₁ ^ 4 * pr ^ 2) * Q j k) +
          1 / (2 * ε) * (w * ∑ i ∈ Ie e, ∑ k ∈ fsPart Bp c₁ G b,
            ‖testVar S (fsCplx f) i k‖ ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
            (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) hw0.le) (by positivity))
          calc (∑ i ∈ Ie e, ‖∑ j ∈ Je e, c k j • fsCom S f i j‖ ^ 2) / w
              ≤ 16 * (G.R / c₁) ^ 2 * sphereLam N (2 ^ m) x (siteEmb G.o) *
                  (∑ j ∈ Je e, ‖c k j‖ ^ 2) / w := div_le_div_of_nonneg_right (hfib k) hw0.le
            _ = ∑ j ∈ Je e, 16 * (G.R / c₁) ^ 2 * sphereLam N (2 ^ m) x (siteEmb G.o) *
                  ‖c k j‖ ^ 2 / w := by rw [Finset.mul_sum, Finset.sum_div]
            _ ≤ _ := Finset.sum_le_sum fun j hj => hcj k j hj
      _ = _ := by
          rw [Finset.sum_comm (s := Ke e) (t := Je e)]
          simp only [← Finset.mul_sum]
          ring
  rw [hL, hA2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hper

end VPart

/-! ### The test after both rejections at one point -/

section Point

variable {N : ℕ} [NeZero N]

/-- The direct test of the `V`-part: `Σ_b Σ_{l ∈ L_b} Σ_{j ∈ J_l} Σ_{k ∈ F_b, h_{kl} < t₂v,
h_{jk} ≤ η} P_{jl} W_{kj} ‖f_j − f_l‖²`. -/
def spatialReject_A2 (S : Matrix (Site N) (Site N) ℂ) (Bp c₁ t₂ η : ℝ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ b : Fin 2, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, ∑ k ∈ (fsPart Bp c₁ G b).filter
    (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
    (if wH (scatW S) j k ≤ η then scatP S j l * scatW S k j else 0) * ‖f l - f j‖ ^ 2

/-- `α_l h_{il} ≤ P_{il}`. -/
private theorem sre_alpha_h (S : Matrix (Site N) (Site N) ℂ) (i l : Site N) :
    scatAlpha S l * wH (scatW S) i l ≤ scatP S i l := by
  have hq := sre_wQ_nonneg S i l
  have hh : wH (scatW S) i l ≤ wQ (scatW S) i l := by
    unfold wH
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rcases (sre_alpha_nonneg S l).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact sre_P_nonneg _ _ _
  · rw [sre_P_eq S h.ne']
    exact mul_le_mul_of_nonneg_left hh h.le

/-- The rows of the `V`-part over the dyadic scales: `Σ_e α_l 2^e Σ_{i ∈ I, h_{il} ≥ t₁2^e} Z_i ≤
(2/t₁) Σ_{i ∈ I} P_{il} Z_i`. -/
private theorem sre_Ypart (S : Matrix (Site N) (Site N) ℂ) (I : Finset (Site N)) (l : Site N)
    (E : Finset ℤ) {t₁ : ℝ} (ht₁ : 0 < t₁) (Z : Site N → ℝ) (hZ : ∀ i, 0 ≤ Z i) :
    ∑ e ∈ E, scatAlpha S l * (2 : ℝ) ^ e *
      ∑ i ∈ I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l), Z i ≤
      2 / t₁ * ∑ i ∈ I, scatP S i l * Z i := by
  have e1 : ∑ e ∈ E, scatAlpha S l * (2 : ℝ) ^ e *
      ∑ i ∈ I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l), Z i =
      ∑ i ∈ I, Z i * (scatAlpha S l * ∑ e ∈ E.filter
        (fun e => (2 : ℝ) ^ e ≤ wH (scatW S) i l / t₁), (2 : ℝ) ^ e) := by
    simp only [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    have : (2 : ℝ) ^ e ≤ wH (scatW S) i l / t₁ ↔ t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l := by
      rw [le_div_iff₀ ht₁, mul_comm]
    simp only [this]
    split_ifs <;> ring
  rw [e1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := (sre_wH_bd S i l).1
  have h1 := sre_dyad_sum E (div_nonneg hh ht₁.le) (x := wH (scatW S) i l / t₁)
  have h2 := sre_alpha_h S i l
  have hα := sre_alpha_nonneg S l
  have e2 : 2 / t₁ * (scatP S i l * Z i) = Z i * (2 / t₁ * scatP S i l) := by ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (hZ i)
  calc scatAlpha S l * ∑ e ∈ E.filter (fun e => (2 : ℝ) ^ e ≤ wH (scatW S) i l / t₁),
        (2 : ℝ) ^ e ≤ scatAlpha S l * (2 * (wH (scatW S) i l / t₁)) :=
        mul_le_mul_of_nonneg_left h1 hα
    _ = 2 / t₁ * (scatAlpha S l * wH (scatW S) i l) := by ring
    _ ≤ 2 / t₁ * scatP S i l := mul_le_mul_of_nonneg_left h2 (by positivity)

omit [NeZero N] in
private theorem sre_Lb_mem {G : FSGroup N} {b : Fin 2} {l : Site N} (hl : l ∈ fsLb G b) :
    l ∈ G.L₁ ∨ l ∈ G.L₂ := by
  fin_cases b
  · left; simpa [fsLb] using hl
  · right; simpa [fsLb] using hl

/-- The test after both rejections at one point, §44.1.6 [step:FS6]: the near part is at most
the retained terms plus `(ε₁/(2p)) A₁ + (2/ε₁ + 1/(ε₂t₁)) Σ|Y'_{I,𝒦}|² + (ε₃/η) Σ|U|²/h +
(1/ε₃) Σ α h h |Y'|² + (ε₂/2)(256/(c₁⁴p²)) A₂`. -/
private theorem sre_pt {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hT : Sᵀ = S) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (x : ℝ × ℝ) (Bp c₁ t₁ t₂ η : ℝ)
    (G : FSGroup N) {pr ε₁ ε₂ ε₃ : ℝ} (hpr : 0 < pr) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hε₃ : 0 < ε₃) (hη : 0 < η) (ht₁ : 0 < t₁) (hc₁ : 0 < c₁) (hR : 0 < G.R)
    (hRm : G.R / c₁ ≤ 2 ^ m)
    (hdo : ∀ u ∈ G.I ∪ G.L₁ ∪ G.L₂ ∪ G.J, ‖siteVec N u - siteVec N G.o‖ ≤ G.R / c₁)
    (hIJ : ∀ i ∈ G.I, ∀ j ∈ G.J, i ≠ j)
    (hsep : ∀ b, ∀ l ∈ fsLb G b, ∀ j ∈ G.J, c₁ * G.R ≤ ‖siteVec N j - siteVec N l‖)
    (hmass : ∀ j ∈ G.J, ∀ b, pr ≤ fsLmass S G b j) :
    fsNear S Bp G (sphereTest N (2 ^ m) x) ≤ fsRet S Bp c₁ t₁ t₂ G (sphereTest N (2 ^ m) x) +
      ε₁ / (2 * pr) * spatialReject_A1 S t₁ G (sphereTest N (2 ^ m) x) +
      (2 / ε₁ + 1 / (ε₂ * t₁)) * spatialReject_Yk Bp S G (sphereTest N (2 ^ m) x) +
      ε₃ / η * fsLineU S G (sphereTest N (2 ^ m) x) +
      1 / ε₃ * spatialReject_Ch S G (sphereTest N (2 ^ m) x) +
      ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) *
          spatialReject_A2 S Bp c₁ t₂ η G (sphereTest N (2 ^ m) x) := by
  set f := sphereTest N (2 ^ m) x with hf
  rw [sre_decomp S Bp c₁ t₁ t₂ G f fun j hj b => (hpr.trans_le (hmass j hj b)).ne']
  have hsplit : ∀ b, ∀ l ∈ fsLb G b, ∀ j ∈ spatialReject_JS S G l,
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
              spatialReject_T S f i j k =
      (∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then 0 else spatialReject_T S f i j k)) +
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0) := by
    intro b l _ j _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hrest : ∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
      ((∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k) +
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
              spatialReject_T S f i j k) =
      (∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
        ∑ i ∈ G.I.filter (fun i => ¬ t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
          ∑ k ∈ fsPart Bp c₁ G b, spatialReject_T S f i j k) +
      (∑ b, ∑ l ∈ fsLb G b, ∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
        ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
          ∑ k ∈ (fsPart Bp c₁ G b).filter
            (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
            (if wH (scatW S) j k ≤ η then 0 else spatialReject_T S f i j k)) +
      ∑ b, ∑ l ∈ fsLb G b, (∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
        ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
          ∑ k ∈ (fsPart Bp c₁ G b).filter
            (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
            (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hsplit b l hl j hj]
    ring
  rw [hrest]
  have h1 := sre_R1 hS hT Bp c₁ t₁ G f hpr hε₁ hmass
  have h2 := sre_Reta hT Bp c₁ t₁ t₂ G f hpr hε₃ hη hmass hIJ (η := η)
  have hdo' : ∀ u ∈ G.I ∪ G.J, ‖siteVec N u - siteVec N G.o‖ ≤ G.R / c₁ := fun u hu =>
    hdo u (by
      rcases Finset.mem_union.1 hu with h | h
      · simp [h]
      · simp [h])
  have hV : ∀ b, ∀ l ∈ fsLb G b, _ := fun b l hl =>
    sre_Vbl hS hm x Bp c₁ t₁ t₂ η G b l hpr hε₂ hc₁ hR hRm hdo'
      (hdo l (by rcases sre_Lb_mem hl with h | h <;> simp [h])) (fun j hj => hsep b l hl j hj)
      fun j hj => hmass j hj b
  have h3 : ∑ b, ∑ l ∈ fsLb G b, (∑ j ∈ spatialReject_JS S G l, scatP S j l / fsLmass S G b j *
      ∑ i ∈ G.I.filter (fun i => t₁ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l),
        ∑ k ∈ (fsPart Bp c₁ G b).filter
          (fun k => ¬ t₂ * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) k l),
          (if wH (scatW S) j k ≤ η then spatialReject_T S f i j k else 0)) ≤
      ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * spatialReject_A2 S Bp c₁ t₂ η G f +
        1 / (ε₂ * t₁) * spatialReject_Yk Bp S G f := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l hl => hV b l hl).trans ?_
    simp only [Finset.sum_add_distrib]
    refine add_le_add (le_of_eq ?_) ?_
    · simp only [spatialReject_A2, Finset.mul_sum, hf]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [norm_sub_rev]
    · have hY : ∀ b : Fin 2, ∑ l ∈ fsLb G b, 1 / (2 * ε₂) * ∑ e ∈ (spatialReject_JS S G l).image
          (fun j => ⌈Real.logb 2 (wQ (scatW S) j l)⌉), scatAlpha S l * (2 : ℝ) ^ e *
            ∑ i ∈ G.I.filter (fun i => t₁ * (2 : ℝ) ^ e ≤ wH (scatW S) i l),
              ∑ k ∈ fsPart Bp c₁ G b, ‖testVar S (fsCplx f) i k‖ ^ 2 ≤
          1 / (ε₂ * t₁) * ∑ i ∈ G.I, ∑ k ∈ fsPart Bp c₁ G b, ‖testVar S (fsCplx f) i k‖ ^ 2 := by
        intro b
        set Z : Site N → ℝ := fun i => ∑ k ∈ fsPart Bp c₁ G b, ‖testVar S (fsCplx f) i k‖ ^ 2
          with hZd
        have hZ : ∀ i, 0 ≤ Z i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc _ ≤ ∑ l ∈ fsLb G b, 1 / (2 * ε₂) * (2 / t₁ * ∑ i ∈ G.I, scatP S i l * Z i) :=
              Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
                (sre_Ypart S G.I l _ ht₁ _ hZ) (by positivity)
          _ = ∑ l ∈ fsLb G b, 1 / (ε₂ * t₁) * ∑ i ∈ G.I, scatP S i l * Z i :=
              Finset.sum_congr rfl fun l _ => by field_simp
          _ = 1 / (ε₂ * t₁) * ∑ i ∈ G.I, (∑ l ∈ fsLb G b, scatP S i l) * Z i := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
              have hP : ∑ l ∈ fsLb G b, scatP S i l ≤ 1 :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ => sre_P_nonneg _ _ _).trans (sre_sumP_le S i)
              nlinarith [hZ i]
      refine (Finset.sum_le_sum fun b _ => hY b).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_comm, spatialReject_Yk]
      congr 1
      exact Finset.sum_congr rfl fun i _ => sre_part_sum Bp c₁ G _
  linarith

end Point

/-! ### The charge of the `η`-part by `𝒵`, the third sum of (44.6) -/

section Charge

variable {X : FSData}

private theorem sre_chi_bd (p : X.Ω × ℝ) (i : Site X.N) : 0 ≤ X.chi p i ∧ X.chi p i ≤ 1 := by
  unfold FSData.chi
  split_ifs <;> norm_num

private theorem sre_chi_meas (hA : X.Admissible) (i : Site X.N) :
    Measurable fun p : X.Ω × ℝ => X.chi p i := by
  unfold FSData.chi
  have hd : Measurable fun p : X.Ω × ℝ => rowEn (scatW (X.S p)) (siteVec X.N) i := by
    unfold rowEn
    exact Finset.measurable_sum _ fun k _ => (sre_W_meas hA.meas i k).mul_const _
  refine Measurable.ite (measurableSet_le ?_ (hd.div (sre_alpha_meas hA.meas i)))
    measurable_const measurable_const
  have hb := hA.b₀_meas
  fun_prop

/-- `|D'_i| ≤ 2cα_i` for data of norm at most `c`. -/
private theorem sre_diag_bd {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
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
    exact mul_nonneg (by linarith [(norm_nonneg _).trans (hf i)]) (sre_W_nonneg _ _ _)
  · rw [norm_smul, norm_mul, norm_star, ← sq, sre_S_sq S h]
    have : ‖fsCplx f l - fsCplx f i‖ ≤ 2 * c := (norm_sub_le _ _).trans
      (by rw [sre_cplx_norm, sre_cplx_norm]; linarith [hf l, hf i])
    nlinarith [sre_W_nonneg S i l]

/-- The integrand of `⟨𝒵⟩` is integrable and nonnegative. -/
private theorem sre_Zint (hA : X.Admissible) :
    Integrable (fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)))
      (X.κ.prod (volume.restrict (torusBox X.N))) ∧
    ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sre_box_fin _).ne
  set c := |sphereC X.N (2 ^ X.m)|
  set n := (Fintype.card (Site X.N) : ℝ) with hn'
  have hX : ∀ x l, ‖sphereTest X.N (2 ^ X.m) x l‖ ≤ c := fun x l => sre_sph_le _ x l
  have hY2 : ∀ (p : X.Ω × ℝ) x i k, 0 ≤ vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i k ∧
      vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i k ≤ ((n + 1) * c) ^ 2 := by
    intro p x i k
    rw [← testVar_norm_sq]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (sre_tv_bd (hA.unitary p) (hX x) i k) 2⟩
  set BV := n * (4 * c ^ 2 * (n * 4)) + n * (n * (1 * 1 * ((n + 1) * c) ^ 2)) +
    n * (n * (n * (1 * (n * 4) * 1 * 1 * ((n + 1) * c) ^ 2))) with hBV
  have hfs : ∀ (p : X.Ω × ℝ) (x : ℝ × ℝ),
      0 ≤ fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ∧
      fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ≤ BV := by
    intro p x
    have hS := hA.unitary p
    have t1 := sre_sum_bd (Finset.univ : Finset (Site X.N)) (M := 4 * c ^ 2 * (n * 4))
      (by positivity) fun i _ =>
      (show 0 ≤ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ∧ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) from by
        have hχ := sre_chi_bd p i
        have hα := sre_alpha_nonneg (X.S p) i
        have hY0 := (hY2 p x i i).1
        refine ⟨div_nonneg (mul_nonneg hχ.1 hY0) hα, ?_⟩
        rcases hα.eq_or_lt with h | h
        · rw [← h, div_zero]; positivity
        · rw [div_le_iff₀ h]
          have hd : vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i ≤
              (2 * c * scatAlpha (X.S p) i) ^ 2 := by
            rw [← testVar_norm_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (sre_diag_bd hS (hX x) i) 2
          have hαl : scatAlpha (X.S p) i ≤ n * 4 := sre_alpha_le hS i
          have e : (2 * c * scatAlpha (X.S p) i) ^ 2 = 4 * c ^ 2 * scatAlpha (X.S p) i *
              scatAlpha (X.S p) i := by ring
          rw [e] at hd
          have h1 : X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i ≤
              vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i := by nlinarith
          have h2 : 4 * c ^ 2 * scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) :=
            mul_le_mul_of_nonneg_left hαl (by positivity)
          nlinarith)
    have t2 := sre_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sre_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        sre_mul_bd (sre_mul_bd ⟨le_max_of_le_left (sre_chi_bd p i).1,
          max_le (sre_chi_bd p i).2 (sre_chi_bd p j).2⟩ (sre_wH_bd (X.S p) i j))
          (hY2 p x i j)
    have t3 := sre_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sre_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        sre_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun k _ =>
          sre_mul_bd (sre_mul_bd (sre_mul_bd (sre_mul_bd (sre_chi_bd p j)
            ⟨sre_alpha_nonneg (X.S p) j, sre_alpha_le hS j⟩) (sre_wH_bd (X.S p) i j))
            (sre_wH_bd (X.S p) j k)) (hY2 p x i k)
    rw [← hn'] at t1 t2 t3
    unfold fsVar
    exact ⟨by linarith [t1.1, t2.1, t3.1], by rw [hBV]; linarith [t1.2, t2.2, t3.2]⟩
  have hm : Measurable fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
    refine sre_tA_meas hg X.m measurable_snd
      (F := fun q f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) ?_
    have hS : ∀ a b, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => X.S v.1.1 a b :=
      fun a b => (hA.meas a b).comp measurable_fst.fst
    have hF : ∀ l, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
      fun l => (sre_F_cont _ l).measurable.comp measurable_snd
    have hY := sre_testVar_meas hS hF
    have hχ : ∀ i, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => X.chi v.1.1 i :=
      fun i => (sre_chi_meas hA i).comp measurable_fst.fst
    have hα := sre_alpha_meas hS
    have hw := sre_wH_meas hS
    unfold fsVar
    simp_rw [← testVar_norm_sq]
    fun_prop
  have h0 : ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := fun q =>
    setIntegral_nonneg (sre_box_meas _) fun x _ =>
      mul_nonneg (sre_G_bound hg _ _ _).1 (hfs q.1 x).1
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable
    (C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * BV)) (ae_of_all _ fun q => ?_), h0⟩
  rw [Real.norm_eq_abs]
  exact sre_tA_bd hg X.m q.2 fun x => by
    rw [abs_of_nonneg (hfs q.1 x).1]; exact (hfs q.1 x).2

/-- The row term `Σ_{i,k} α_j h_{ij} h_{jk} |Y'_{ik}|²` of the third sum of (44.6). -/
def spatialReject_T3 {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (j : Site N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i, ∑ k, scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k * ‖testVar S (fsCplx f) i k‖ ^ 2

/-- The charge integrand
`Σ_j χ_j (Σ_k P_{jk} ψ(r_{jk})) X'(Σ_{i,k} α_j h_{ij} h_{jk}|Y'_{ik}|²)`. -/
def spatialReject_Phi (X : FSData) (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) : ℝ :=
  ∑ j, X.chi q.1 j * ((∑ k, scatP (X.S q.1) j k *
    fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) *
    testAt X.N X.m X.g q.2 (spatialReject_T3 (X.S q.1) j))

private theorem sre_T3_cont {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (j : Site N) : Continuous fun x => spatialReject_T3 S j (sphereTest N R x) := by
  have hY := sre_testVar_cont S (fun l => sre_F_cont (N := N) R l)
  unfold spatialReject_T3
  fun_prop

private theorem sre_T3_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (j : Site N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : 0 ≤ spatialReject_T3 S j f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg
    (sre_alpha_nonneg S j) (sre_wH_bd S i j).1) (sre_wH_bd S j k).1) (sq_nonneg _)

/-- The charge integrand is measurable, nonnegative and bounded. -/
private theorem sre_Phi_good (hA : X.Admissible) (hβ : 0 ≤ X.beta) :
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
    refine ⟨sre_tA_nonneg hg _ _ (sre_T3_nonneg _ j), (le_abs_self _).trans
      (sre_tA_bd hg X.m y fun x => ?_)⟩
    have h := sre_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sre_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun k _ =>
        sre_mul_bd (sre_mul_bd (sre_mul_bd ⟨sre_alpha_nonneg (X.S p) j, sre_alpha_le hS j⟩
          (sre_wH_bd (X.S p) i j)) (sre_wH_bd (X.S p) j k))
          (show 0 ≤ ‖testVar (X.S p) (fsCplx (sphereTest X.N (2 ^ X.m) x)) i k‖ ^ 2 ∧
            ‖testVar (X.S p) (fsCplx (sphereTest X.N (2 ^ X.m) x)) i k‖ ^ 2 ≤ ((n + 1) * c) ^ 2
            from ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
              (sre_tv_bd hS (fun l => sre_sph_le _ x l) i k) 2⟩)
    unfold spatialReject_T3
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_of_eq (by ring))
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (sre_G_bound hg 0 0 0).1.trans (sre_G_bound hg 0 0 0).2
  have hBT : 0 ≤ BT := by positivity
  refine ⟨?_, n * (1 * ((n * (1 * (X.beta / 2))) * BT)), fun q z => ?_⟩
  · have hS : ∀ a b, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 a b :=
      fun a b => (hA.meas a b).comp measurable_fst.fst
    have hχ : ∀ i, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.chi w.1.1 i :=
      fun i => (sre_chi_meas hA i).comp measurable_fst.fst
    have hP := sre_P_meas hS
    have hψ : ∀ r : ℝ, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
        fsPsi X.beta (X.b₀ w.1.1.2 + w.2) r := fun r =>
      (sre_psi_meas _).comp (((hA.b₀_meas.comp measurable_fst.fst.snd).add
        measurable_snd).prodMk measurable_const)
    have hTm : ∀ j, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => testAt X.N X.m X.g w.1.2
        (spatialReject_T3 (X.S w.1.1) j) := by
      intro j
      refine sre_tA_meas hg X.m measurable_fst.snd
          (F := fun w f => spatialReject_T3 (X.S w.1.1) j f) ?_
      have hS' : ∀ a b, Measurable fun v : (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
          X.S v.1.1.1 a b := fun a b => (hA.meas a b).comp measurable_fst.fst.fst
      have hF : ∀ l, Measurable fun v : (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
          fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
        fun l => (sre_F_cont _ l).measurable.comp measurable_snd
      have hY := sre_testVar_meas hS' hF
      have hw := sre_wH_meas hS'
      have hα := sre_alpha_meas hS'
      unfold spatialReject_T3
      fun_prop
    unfold spatialReject_Phi
    fun_prop
  · unfold spatialReject_Phi
    refine sre_sum_bd _ (by positivity) fun j _ => sre_mul_bd (sre_chi_bd q.1 j)
      (sre_mul_bd (sre_sum_bd _ (by positivity) fun k _ => sre_mul_bd
        ⟨sre_P_nonneg _ _ _, sre_P_le_one _ _ _⟩ ⟨sre_psi_nonneg hβ _ _, sre_psi_le hβ _ _⟩)
        (hT q.2 q.1 j))

private theorem sre_psi_cont (β c r : ℝ) : Continuous fun z => fsPsi β (c + z) r := by
  unfold fsPsi
  split_ifs
  · fun_prop
  · exact continuous_const

/-- `[Σ_j χ_j (Σ_k P_{jk} ψ(r_{jk})) X'(Σ_{i,k} α_j h_{ij} h_{jk}|Y'_{ik}|²)] ≤ ⟨𝒵⟩`, by the third
sum of (44.6) and (44.8) [eq:FS7]. -/
private theorem sre_Phi_Z (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 < X.beta) :
    X.brk (spatialReject_Phi X) ≤ X.Zavg := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hZ := hAmb.Z_pos.le
  obtain ⟨hZi, -⟩ := sre_Zint hA
  unfold FSData.brk FSData.avg FSData.Zavg FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpt : ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ ∫ z in (0 : ℝ)..X.Z, spatialReject_Phi X q z ∧
      ∫ z in (0 : ℝ)..X.Z, spatialReject_Phi X q z ≤ testAt X.N X.m X.g q.2
        (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
    intro q
    obtain ⟨-, M, hM⟩ := sre_Phi_good hA hβ.le
    refine ⟨intervalIntegral.integral_nonneg hZ fun z _ => (hM q z).1, ?_⟩
    set T : Site X.N → ℝ := fun j => testAt X.N X.m X.g q.2 (spatialReject_T3 (X.S q.1) j) with hTd
    have hT0 : ∀ j, 0 ≤ T j := fun j => sre_tA_nonneg hg _ _ (sre_T3_nonneg _ j)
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
          (sre_psi_cont _ _ _)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun k z =>
          (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) fun k _ =>
        (continuous_const.mul (sre_psi_cont _ _ _)).intervalIntegrable _ _]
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
      have hχT : 0 ≤ X.chi q.1 j * T j := mul_nonneg (sre_chi_bd q.1 j).1 (hT0 j)
      calc ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            ∫ z in (0 : ℝ)..X.Z, fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖
          ≤ ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hψ1 _)
              (mul_nonneg (mul_nonneg (sre_chi_bd q.1 j).1 (sre_P_nonneg _ _ _)) (hT0 j))
        _ = X.chi q.1 j * T j * ∑ k, scatP (X.S q.1) j k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ X.chi q.1 j * T j := by
            simpa using mul_le_mul_of_nonneg_left (sre_sumP_le _ _) hχT
    refine hstep.trans ?_
    have hc : ∀ j, Continuous fun x => X.chi q.1 j * spatialReject_T3 (X.S q.1) j
        (sphereTest X.N (2 ^ X.m) x) := fun j => continuous_const.mul (sre_T3_cont _ _ j)
    have hlin : ∑ j, X.chi q.1 j * T j = testAt X.N X.m X.g q.2
        (fun f => ∑ j, X.chi q.1 j * spatialReject_T3 (X.S q.1) j f) := by
      rw [sre_tA_sum hg _ _ _ (fun j f => X.chi q.1 j * spatialReject_T3 (X.S q.1) j f)
          fun j _ => hc j]
      exact Finset.sum_congr rfl fun j _ => (sre_tA_const_mul _ _ _ _).symm
    rw [hlin]
    refine sre_tA_mono hg _ _ (continuous_finsetSum _ fun j _ => hc j) ?_ fun f => ?_
    · have hY := sre_testVar_cont (X.S q.1) (fun l => sre_F_cont (N := X.N) (2 ^ X.m) l)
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
        Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (sre_chi_bd q.1 i).1 (hY0 i i))
          (sre_alpha_nonneg _ _)
      have h2 : 0 ≤ ∑ i, ∑ j, max (X.chi q.1 i) (X.chi q.1 j) * wH (scatW (X.S q.1)) i j *
          vecYsq (X.S q.1) f i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg
          (le_max_of_le_left (sre_chi_bd q.1 i).1) (sre_wH_bd _ i j).1) (hY0 i j)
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

/-! ### The direct tests of the rejected terms against the portion measures -/

section DirectTests

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

/-- `X'(‖f_u − f_v‖²) ≤ 4ρ² G_v` for `r_{uv} ≤ ρ ≤ R_m`, by (42.13) [eq:SG5]. -/
private theorem sre_chord (hg : TorusDensity N C₀ L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (y : ℝ × ℝ) {u v : Site N} {ρ : ℝ} (hρ : ‖siteVec N u - siteVec N v‖ ≤ ρ)
    (hρm : ρ ≤ 2 ^ m) :
    testAt N m g y (fun f => ‖f u - f v‖ ^ 2) ≤ 4 * ρ ^ 2 * gKer N (m + 1) g y (siteEmb v) := by
  have h := (testAt_chord hg hm y u v).2
  have hG := (sre_G_bound hg (m + 1) y (siteEmb v)).1
  have hr0 := norm_nonneg (siteVec N u - siteVec N v)
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (1 + ‖siteVec N u - siteVec N v‖ / 2 ^ m) ^ 2 ≤ 4 := by
    have : ‖siteVec N u - siteVec N v‖ / 2 ^ m ≤ 1 := (div_le_one hm0).2 (hρ.trans hρm)
    nlinarith [div_nonneg hr0 hm0.le]
  have h2 : ‖siteVec N u - siteVec N v‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0 hρ 2
  refine h.trans ?_
  have := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
  exact mul_le_mul_of_nonneg_right this hG

/-- The direct test of a sum over the portions `b`, `l ∈ L_b`, `j ∈ J'_l ⊆ J` and indices `x` of
`w ‖f_{e(l,x)} − f_j‖²` with `0 ≤ w ≤ M(j, x, l)` and `r ≤ ρ ≤ R_m`:
at most `8ρ² Σ_{j ∈ J} Σ_{x, l} M(j, x, l) G_j`. -/
private theorem sre_quad_tA (hg : TorusDensity N C₀ L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (y : ℝ × ℝ) {ρ : ℝ} (hρm : ρ ≤ 2 ^ m) (Lb : Fin 2 → Finset (Site N)) (J : Finset (Site N))
    (J' : Site N → Finset (Site N)) (hJ : ∀ l, J' l ⊆ J)
    (Xs : Fin 2 → Site N → Site N → Finset (Site N)) (w : Fin 2 → Site N → Site N → Site N → ℝ)
    (e : Site N → Site N → Site N) (M : Site N → Site N → Site N → ℝ)
    (hM : ∀ j x l, 0 ≤ M j x l)
    (hw : ∀ b, ∀ l ∈ Lb b, ∀ j ∈ J' l, ∀ x ∈ Xs b l j, 0 ≤ w b l j x ∧ w b l j x ≤ M j x l ∧
      ‖siteVec N (e l x) - siteVec N j‖ ≤ ρ) :
    testAt N m g y (fun f => ∑ b, ∑ l ∈ Lb b, ∑ j ∈ J' l, ∑ x ∈ Xs b l j,
      w b l j x * ‖f (e l x) - f j‖ ^ 2) ≤
      2 * (4 * ρ ^ 2) * ∑ j ∈ J, ∑ x, ∑ l, M j x l * gKer N (m + 1) g y (siteEmb j) := by
  have hc := fun i => sre_test_cont (N := N) (2 ^ m) i
  have hG : ∀ j : Site N, 0 ≤ gKer N (m + 1) g y (siteEmb j) := fun j =>
    (sre_G_bound hg (m + 1) y (siteEmb j)).1
  have hlin : testAt N m g y (fun f => ∑ b, ∑ l ∈ Lb b, ∑ j ∈ J' l, ∑ x ∈ Xs b l j,
      w b l j x * ‖f (e l x) - f j‖ ^ 2) = ∑ b, ∑ l ∈ Lb b, ∑ j ∈ J' l, ∑ x ∈ Xs b l j,
      w b l j x * testAt N m g y (fun f => ‖f (e l x) - f j‖ ^ 2) := by
    rw [sre_tA_sum hg m y _ _ fun b _ => by fun_prop]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sre_tA_sum hg m y _ _ fun l _ => by fun_prop]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sre_tA_sum hg m y _ _ fun j _ => by fun_prop]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sre_tA_sum hg m y _ _ fun x _ => by fun_prop]
    exact Finset.sum_congr rfl fun x _ => sre_tA_const_mul _ _ _ _
  rw [hlin]
  set K := 4 * ρ ^ 2
  have hK : 0 ≤ K := by positivity
  calc ∑ b, ∑ l ∈ Lb b, ∑ j ∈ J' l, ∑ x ∈ Xs b l j,
        w b l j x * testAt N m g y (fun f => ‖f (e l x) - f j‖ ^ 2)
      ≤ ∑ b, ∑ l ∈ Lb b, ∑ j ∈ J' l, ∑ x ∈ Xs b l j,
          K * (M j x l * gKer N (m + 1) g y (siteEmb j)) := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l hl =>
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun x hx => ?_
        obtain ⟨h0, h1, h2⟩ := hw b l hl j hj x hx
        have hch := sre_chord hg hm y h2 hρm
        calc w b l j x * testAt N m g y (fun f => ‖f (e l x) - f j‖ ^ 2)
            ≤ M j x l * (K * gKer N (m + 1) g y (siteEmb j)) :=
              mul_le_mul h1 hch (sre_tA_nonneg hg _ _ fun f => sq_nonneg _) (hM j x l)
          _ = _ := by ring
    _ ≤ ∑ b : Fin 2, ∑ l, ∑ j ∈ J, ∑ x, K * (M j x l * gKer N (m + 1) g y (siteEmb j)) := by
        have hn : ∀ j x l, 0 ≤ K * (M j x l * gKer N (m + 1) g y (siteEmb j)) :=
          fun j x l => mul_nonneg hK (mul_nonneg (hM j x l) (hG j))
        refine Finset.sum_le_sum fun b _ => (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun l _ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg
            fun x _ => hn j x l).trans' (Finset.sum_le_sum fun l _ =>
          (Finset.sum_le_sum_of_subset_of_nonneg (hJ l) fun j _ _ => Finset.sum_nonneg
            fun x _ => hn j x l).trans' (Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ => hn j x l))
    _ = 2 * K * ∑ j ∈ J, ∑ x, ∑ l, M j x l * gKer N (m + 1) g y (siteEmb j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring

end DirectTests

/-! ### The test after both rejections, tested by `X'_{m,y}` -/

section TestPoint

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

/-- The bound of the test after both rejections, tested by `X'_{m,y}` (§44.1.6 [step:FS6]). -/
private theorem sre_pt_tA (hg : TorusDensity N C₀ L g) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (hT : Sᵀ = S) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (y : ℝ × ℝ) (Bp c₁ t₁ t₂ η : ℝ) (G : FSGroup N) {pr ε₁ ε₂ ε₃ : ℝ} (hpr : 0 < pr)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hη : 0 < η) (ht₁ : 0 < t₁) (hc₁ : 0 < c₁)
    (hR : 0 < G.R) (hRm : G.R / c₁ ≤ 2 ^ m)
    (hdo : ∀ u ∈ G.I ∪ G.L₁ ∪ G.L₂ ∪ G.J, ‖siteVec N u - siteVec N G.o‖ ≤ G.R / c₁)
    (hIJ : ∀ i ∈ G.I, ∀ j ∈ G.J, i ≠ j)
    (hsep : ∀ b, ∀ l ∈ fsLb G b, ∀ j ∈ G.J, c₁ * G.R ≤ ‖siteVec N j - siteVec N l‖)
    (hmass : ∀ j ∈ G.J, ∀ b, pr ≤ fsLmass S G b j) :
    testAt N m g y (fsNear S Bp G) ≤ testAt N m g y (fsRet S Bp c₁ t₁ t₂ G) +
      ε₁ / (2 * pr) * testAt N m g y (spatialReject_A1 S t₁ G) +
      (2 / ε₁ + 1 / (ε₂ * t₁)) * testAt N m g y (spatialReject_Yk Bp S G) +
      ε₃ / η * testAt N m g y (fsLineU S G) + 1 / ε₃ * testAt N m g y (spatialReject_Ch S G) +
      ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * testAt N m g y (spatialReject_A2 S Bp c₁ t₂ η G) := by
  have hc := fun i => sre_test_cont (N := N) (2 ^ m) i
  have hF := fun i => sre_F_cont (N := N) (2 ^ m) i
  have hY := sre_testVar_cont S hF
  have cN : Continuous fun x => fsNear S Bp G (sphereTest N (2 ^ m) x) := by
    unfold fsNear fsCom; fun_prop
  have cR : Continuous fun x => fsRet S Bp c₁ t₁ t₂ G (sphereTest N (2 ^ m) x) := by
    unfold fsRet fsCom; fun_prop
  have c1 : Continuous fun x => spatialReject_A1 S t₁ G (sphereTest N (2 ^ m) x) := by
    unfold spatialReject_A1; fun_prop
  have cY : Continuous fun x => spatialReject_Yk Bp S G (sphereTest N (2 ^ m) x) := by
    unfold spatialReject_Yk; fun_prop
  have cU : Continuous fun x => fsLineU S G (sphereTest N (2 ^ m) x) := by
    unfold fsLineU fsCom; fun_prop
  have cC : Continuous fun x => spatialReject_Ch S G (sphereTest N (2 ^ m) x) := by
    unfold spatialReject_Ch; fun_prop
  have c2 : Continuous fun x => spatialReject_A2 S Bp c₁ t₂ η G (sphereTest N (2 ^ m) x) := by
    unfold spatialReject_A2; fun_prop
  have hmono := sre_tA_mono hg m y cN (Ψ := fun f => fsRet S Bp c₁ t₁ t₂ G f +
      ε₁ / (2 * pr) * spatialReject_A1 S t₁ G f +
          (2 / ε₁ + 1 / (ε₂ * t₁)) * spatialReject_Yk Bp S G f +
      ε₃ / η * fsLineU S G f + 1 / ε₃ * spatialReject_Ch S G f +
      ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * spatialReject_A2 S Bp c₁ t₂ η G f) (by fun_prop) fun x =>
    sre_pt hS hT hm x Bp c₁ t₁ t₂ η G hpr hε₁ hε₂ hε₃ hη ht₁ hc₁ hR hRm hdo hIJ hsep hmass
  refine hmono.trans (le_of_eq ?_)
  rw [sre_tA_add hg m y (by fun_prop) (by fun_prop), sre_tA_add hg m y (by fun_prop) (by fun_prop),
    sre_tA_add hg m y (by fun_prop) (by fun_prop), sre_tA_add hg m y (by fun_prop) (by fun_prop),
    sre_tA_add hg m y (by fun_prop) (by fun_prop), sre_tA_const_mul, sre_tA_const_mul,
    sre_tA_const_mul, sre_tA_const_mul, sre_tA_const_mul]

end TestPoint

/-! ### The groups on the pieces: the rejected terms by the portion measures and by `𝒵` -/

section PieceGroups

variable {X : FSData} {a c₁ pr c C₁ Cg K : ℝ}

/-- `β = 1/h ≤ log 2/8` for `h ≥ 12`. -/
private theorem sre_beta_le (hh : 12 ≤ X.h) : 0 < X.beta ∧ X.beta ≤ Real.log 2 / 8 := by
  have hl := Real.log_two_gt_d9
  unfold FSData.beta
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- The geometry of a group of §44.1.5 [step:FS5]: `R > 0` and `2R/c₁ ≤ R_m`. -/
private theorem sre_geom {Y : FSData} {n : ℕ} {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N}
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

private theorem sre_tri {N : ℕ} {u v o : Site N} {r : ℝ} (hu : ‖siteVec N u - siteVec N o‖ ≤ r)
    (hv : ‖siteVec N v - siteVec N o‖ ≤ r) : ‖siteVec N u - siteVec N v‖ ≤ 2 * r := by
  calc ‖siteVec N u - siteVec N v‖ ≤ ‖siteVec N u - siteVec N o‖ + ‖siteVec N o - siteVec N v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r + r := add_le_add hu (by rw [norm_sub_rev]; exact hv)
    _ = 2 * r := by ring

/-- A sum over the groups of a piece whose direct tests are bounded by `32R²/c₁²` times the
portion sums `Σ_{j ∈ J} Σ_{x,l} 1_{sel} α_j P_{jx} P_{jl} G_j` is at most `32C/c₁²` times the
integrand of `μ(sel)` of §44.1.6 [step:FS6] at the shifted offset. -/
private theorem sre_mu_grp (hA : X.Admissible) (hAmb : X.Ambient) {a' : ℤ} {c' : ℕ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : (X.piece a' c').GroupHyp Cg Γ)
    (hC : (X.piece a' c').GroupClauses a c₁ pr c C₁ Cg K Γ) (hβ : 0 ≤ X.beta)
    {q : (X.Ω × ℝ) × (ℝ × ℝ)} (hq : q.1 ∈ X.sliceSet a') {z : ℝ}
    (hz : z ∈ Set.Icc 0 (X.piece a' c').Z)
    (sel : X.Ω × ℝ → ℝ → Site X.N → Site X.N → Site X.N → Prop) (F : Fin n → ℝ)
    (hF : ∀ t, F t ≤ 32 * (Γ t q.1 z).R ^ 2 / c₁ ^ 2 * ∑ j ∈ (Γ t q.1 z).J, ∑ x, ∑ l,
      (if sel q.1 (c' + z) j x l then scatAlpha (X.S q.1) j * scatP (X.S q.1) j x *
        scatP (X.S q.1) j l else 0) * X.G q.2 j) :
    ∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * F t ≤
      32 * Cg / c₁ ^ 2 * spatialReject_muI X sel q (c' + z) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hb : (X.piece a' c').b₀ q.1.2 + z = X.b₀ q.1.2 + (c' + z) := by
    rw [FSData.piece_b₀_of_mem hAmb c' hq, add_assoc]
  have hβY : (X.piece a' c').beta = X.beta := rfl
  set B := X.b₀ q.1.2 + (c' + z) with hB
  set d : Site X.N → ℝ := fun j => ∑ i, ∑ l,
    if 0 < fsE (X.S q.1) X.beta B j ∧ sel q.1 (c' + z) j i l then
      X.G q.2 j * fsQ X.beta B (rowRadius (X.S q.1) X.beta B j) *
        scatAlpha (X.S q.1) j * scatP (X.S q.1) j i * scatP (X.S q.1) j l else 0 with hd
  have hG0 : ∀ j, 0 ≤ X.G q.2 j := fun j => (sre_G_bound hg _ _ _).1
  have hd0 : ∀ j, 0 ≤ 32 / c₁ ^ 2 * d j := fun j => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hG0 j) (sre_Q_nonneg hβ _ _))
          (sre_alpha_nonneg _ _)) (sre_P_nonneg _ _ _)) (sre_P_nonneg _ _ _)
      · exact le_rfl)
  have ht : ∀ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * F t ≤
      ∑ j ∈ (Γ t q.1 z).J, 1 * (32 / c₁ ^ 2 * d j) := by
    intro t
    obtain ⟨-, hCt⟩ := hC q.1 z hz
    obtain ⟨-, hJ, -⟩ := hCt t
    rw [hb, hβY]
    have hψ := sre_psi_nonneg hβ B (Γ t q.1 z).R
    refine (mul_le_mul_of_nonneg_left (hF t) hψ).trans (le_of_eq ?_)
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hwin, hRj, -⟩ := hJ j hj
    change IsWindowRow (X.S q.1) X.beta ((X.piece a' c').b₀ q.1.2 + z) a X.h j at hwin
    change rowRadius (X.S q.1) X.beta ((X.piece a' c').b₀ q.1.2 + z) j = _ at hRj
    rw [hb] at hwin hRj
    have hE : 0 < fsE (X.S q.1) X.beta B j := hwin.1.1
    simp only [hd, hE, true_and, hRj, Finset.mul_sum, one_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
    unfold fsQ
    split_ifs <;> ring
  refine (Finset.sum_le_sum fun t _ => ht t).trans ?_
  have hsw := sre_swap_w (fun t => (Γ t q.1 z).J) (fun _ _ => (1 : ℝ)) (fun j => 32 / c₁ ^ 2 * d j)
    hd0 (M := Cg) fun j => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hG.col_overlap q.1 z hz j
  refine hsw.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  unfold spatialReject_muI
  ring

/-- The `η`-charge of the groups of a piece: `Σ_t ψ(R) X'(Σ_{i ∈ I, j ∈ J, k} α_j h_{ij} h_{jk}
|Y'_{ik}|²) ≤ (2C/p)` times the charge integrand at the shifted offset, by (44.8) [eq:FS7]. -/
private theorem sre_ch_grp (hA : X.Admissible) (hAmb : X.Ambient) {a' : ℤ} {c' : ℕ}
    (hYAmb : (X.piece a' c').Ambient) {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : (X.piece a' c').GroupHyp Cg Γ)
    (hC : (X.piece a' c').GroupClauses a c₁ pr c C₁ Cg K Γ) (hh12 : 12 ≤ X.h) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ ≤ 1) (hpr : 0 < pr) (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3)
    (hAl : Real.logb 2 (2 / c₁) ≤ X.h * Real.log 2) (hσl : Real.logb 2 c₁⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ pr * c₁ ^ 2)
    {q : (X.Ω × ℝ) × (ℝ × ℝ)} (hq : q.1 ∈ X.sliceSet a') {z : ℝ}
    (hz : z ∈ Set.Icc 0 (X.piece a' c').Z) :
    ∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (spatialReject_Ch (X.S q.1) (Γ t q.1 z)) ≤
      2 * Cg / pr * spatialReject_Phi X q (c' + z) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, -⟩ := sre_beta_le hh12
  have hh0 : 0 < X.h := by linarith
  have hA1 : 1 ≤ 2 / c₁ := by rw [le_div_iff₀ hc₁]; linarith
  have hb : (X.piece a' c').b₀ q.1.2 = X.b₀ q.1.2 + c' := FSData.piece_b₀_of_mem hAmb c' hq
  set T : Site X.N → ℝ := fun j => testAt X.N X.m X.g q.2 (spatialReject_T3 (X.S q.1) j) with hTd
  have hT0 : ∀ j, 0 ≤ T j := fun j => sre_tA_nonneg hg _ _ (sre_T3_nonneg _ j)
  set w : Site X.N → ℝ := fun j => X.chi q.1 j * ((∑ k, scatP (X.S q.1) j k *
    fsPsi X.beta (X.b₀ q.1.2 + (c' + z)) ‖siteVec X.N j - siteVec X.N k‖) * T j) with hwd
  have hw0 : ∀ j, 0 ≤ 2 / pr * w j := fun j => mul_nonneg (by positivity)
    (mul_nonneg (sre_chi_bd q.1 j).1 (mul_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg
      (sre_P_nonneg _ _ _) (sre_psi_nonneg hβ0.le _ _)) (hT0 j)))
  have hgrp : ∀ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z)
      (Γ t q.1 z).R * testAt X.N X.m X.g q.2 (spatialReject_Ch (X.S q.1) (Γ t q.1 z)) ≤
      ∑ j ∈ (Γ t q.1 z).J, 1 * (2 / pr * w j) := by
    intro t
    obtain ⟨hR, -⟩ := sre_geom hYAmb hG hc₁ hh t q.1 z hz
    obtain ⟨-, hCt⟩ := hC q.1 z hz
    obtain ⟨-, hJ, -, hdist, hsep', -, -, -⟩ := hCt t
    have hψ0 := sre_psi_nonneg hβ0.le ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R
    have h1 : testAt X.N X.m X.g q.2 (spatialReject_Ch (X.S q.1) (Γ t q.1 z)) ≤
        ∑ j ∈ (Γ t q.1 z).J, T j := by
      have hc := fun j => sre_T3_cont (X.S q.1) (2 ^ X.m) j
      rw [← sre_tA_sum hg X.m q.2 _ (fun j f => spatialReject_T3 (X.S q.1) j f) fun j _ => hc j]
      have hY := sre_testVar_cont (X.S q.1) fun l => sre_F_cont (N := X.N) (2 ^ X.m) l
      refine sre_tA_mono hg X.m q.2 (by unfold spatialReject_Ch; fun_prop)
        (continuous_finsetSum _ fun j _ => hc j) fun x => ?_
      unfold spatialReject_Ch spatialReject_T3
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun i _ _ => Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (sre_alpha_nonneg _ _) (sre_wH_bd _ i j).1)
        (sre_wH_bd _ j k).1) (sq_nonneg _)
    have h2 : ∀ j ∈ (Γ t q.1 z).J, fsPsi (X.piece a' c').beta
        ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * T j ≤ 1 * (2 / pr * w j) := by
      intro j hj
      have hwin : |Real.logb 2 (Γ t q.1 z).R - (X.b₀ q.1.2 + (c' + z))| ≤ 17 * X.h ^ 2 := by
        have := (hG.scale t q.1 z hz).2
        rw [hb, add_assoc] at this
        have : 0 ≤ X.h ^ 2 := sq_nonneg _
        change |_| ≤ 16 * X.h ^ 2 at *
        linarith
      have hmass : pr ≤ ∑ k ∈ Finset.univ.filter (fun k => c₁ * (Γ t q.1 z).R ≤
          ‖siteVec X.N j - siteVec X.N k‖ ∧
          ‖siteVec X.N j - siteVec X.N k‖ ≤ 2 / c₁ * (Γ t q.1 z).R),
          scatP (X.S q.1) j k := by
        refine (hJ j hj).2.2.1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun k _ _ => sre_P_nonneg _ _ _)
        intro i hi
        have hiI := (Finset.mem_filter.1 hi).1
        have e : 2 * ((Γ t q.1 z).R / c₁) = 2 / c₁ * (Γ t q.1 z).R := by ring
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hsep' i hiI j (Finset.mem_union_right _ hj)).trans_eq (norm_sub_rev _ _),
          (sre_tri (hdist j (Finset.mem_union_right _ hj)) (hdist i (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hiI))))).trans_eq e⟩
      obtain ⟨hχ, hψ⟩ := tagged_charge (X.S q.1) (h := X.h) (b₀ := X.b₀ q.1.2)
        (z := c' + z) (p := pr) (σ₀ := c₁) (A := 2 / c₁) (R := (Γ t q.1 z).R) (i := j)
        hh0 (by have := hz.1; positivity) hpr hc₁ hc₁1 hA1 hR hAl hσl hwin hpσ hmass
      have hχ1 : X.chi q.1 j = 1 := by
        unfold FSData.chi
        simp only [hχ, ite_true]
      have hψ' : fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z)
          (Γ t q.1 z).R ≤ 2 / pr * ∑ k, scatP (X.S q.1) j k *
            fsPsi X.beta (X.b₀ q.1.2 + (c' + z)) ‖siteVec X.N j - siteVec X.N k‖ := by
        rw [hb, add_assoc]
        exact hψ
      calc fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * T j
          ≤ (2 / pr * ∑ k, scatP (X.S q.1) j k *
            fsPsi X.beta (X.b₀ q.1.2 + (c' + z)) ‖siteVec X.N j - siteVec X.N k‖) * T j :=
            mul_le_mul_of_nonneg_right hψ' (hT0 j)
        _ = 1 * (2 / pr * w j) := by rw [hwd]; simp only; rw [hχ1]; ring
    calc _ ≤ fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
          ∑ j ∈ (Γ t q.1 z).J, T j := mul_le_mul_of_nonneg_left h1 hψ0
      _ = _ := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum h2
  refine (Finset.sum_le_sum fun t _ => hgrp t).trans ?_
  have hsw := sre_swap_w (fun t => (Γ t q.1 z).J) (fun _ _ => (1 : ℝ)) (fun j => 2 / pr * w j)
    hw0 (M := Cg) fun j => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hG.col_overlap q.1 z hz j
  refine hsw.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  unfold spatialReject_Phi
  rw [hwd]
  ring

/-- The selection of the first rejection (§44.1.6 [step:FS6]): `j ∈ 𝒥(a)`,
`c₁R_j ≤ r_{jl}, r_{ji} ≤ 2R_j/c₁`, `c₁R_j ≤ r_{il}` and `h_{il} < θ h_{jl}`. -/
def spatialReject_sel1 (X : FSData) (a c₁ θ : ℝ) (p : X.Ω × ℝ) (z : ℝ) (j i l : Site X.N) : Prop :=
  IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a X.h j ∧
  c₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ≤ ‖siteVec X.N j - siteVec X.N l‖ ∧
  ‖siteVec X.N j - siteVec X.N l‖ ≤ 2 / c₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ∧
  c₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ≤ ‖siteVec X.N j - siteVec X.N i‖ ∧
  ‖siteVec X.N j - siteVec X.N i‖ ≤ 2 / c₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ∧
  c₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ≤ ‖siteVec X.N i - siteVec X.N l‖ ∧
  wH (scatW (X.S p)) i l < θ * wH (scatW (X.S p)) j l

/-- `h_{il} < t v` with `v` the dyadic scale of `0 < u_{jl} ≤ 1` gives `h_{il} < 4t h_{jl}`. -/
private theorem sre_h_dyad {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {i j l : Site N}
    {t : ℝ} (ht : 0 < t) (hu : 0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1)
    (h : ¬ t * fsDyad (wQ (scatW S) j l) ≤ wH (scatW S) i l) :
    wH (scatW S) i l < 4 * t * wH (scatW S) j l := by
  have hv := (sre_dyad hu.1).2
  have hh : wQ (scatW S) j l ≤ 2 * wH (scatW S) j l := by
    unfold wH
    rw [mul_div_assoc', le_div_iff₀ (by linarith [hu.1])]
    nlinarith [hu.1, hu.2]
  push Not at h
  nlinarith

/-- The direct test of the first rejection on a group of a piece: at most `32R²/c₁²` times the
portion sum of the selection of the first rejection with `θ = 4t₁`. -/
private theorem sre_A1_grp (hA : X.Admissible) (hAmb : X.Ambient) {a' : ℤ} {c' : ℕ}
    (hYAmb : (X.piece a' c').Ambient) {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hG : (X.piece a' c').GroupHyp Cg Γ) (hC : (X.piece a' c').GroupClauses a c₁ pr c C₁ Cg K Γ)
    (hc₁ : 0 < c₁) (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3) {t₁ : ℝ} (ht₁ : 0 < t₁)
    {q : (X.Ω × ℝ) × (ℝ × ℝ)} (hq : q.1 ∈ X.sliceSet a') {z : ℝ}
    (hz : z ∈ Set.Icc 0 (X.piece a' c').Z) (t : Fin n) :
    testAt X.N X.m X.g q.2 (spatialReject_A1 (X.S q.1) t₁ (Γ t q.1 z)) ≤
      32 * (Γ t q.1 z).R ^ 2 / c₁ ^ 2 * ∑ j ∈ (Γ t q.1 z).J, ∑ x, ∑ l,
        (if spatialReject_sel1 X a c₁ (4 * t₁) q.1 (c' + z) j x l then scatAlpha (X.S q.1) j *
          scatP (X.S q.1) j x * scatP (X.S q.1) j l else 0) * X.G q.2 j := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hb : (X.piece a' c').b₀ q.1.2 + z = X.b₀ q.1.2 + (c' + z) := by
    rw [FSData.piece_b₀_of_mem hAmb c' hq, add_assoc]
  obtain ⟨hR, hRm⟩ := sre_geom hYAmb hG hc₁ hh t q.1 z hz
  obtain ⟨-, hCt⟩ := hC q.1 z hz
  obtain ⟨-, hJ, -, hdist, hsepI, hsep1, hsep2, -⟩ := hCt t
  set G := Γ t q.1 z
  have hρ : 2 * G.R / c₁ = 2 * (G.R / c₁) := by ring
  have e32 : 2 * (4 * (2 * G.R / c₁) ^ 2) = 32 * G.R ^ 2 / c₁ ^ 2 := by field_simp; ring
  rw [← e32]
  have hM : ∀ j x l, 0 ≤ (if spatialReject_sel1 X a c₁ (4 * t₁) q.1 (c' + z) j x l then
      scatAlpha (X.S q.1) j * scatP (X.S q.1) j x * scatP (X.S q.1) j l else 0) := fun j x l => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (sre_alpha_nonneg _ _) (sre_P_nonneg _ _ _))
        (sre_P_nonneg _ _ _)
    · exact le_rfl
  refine sre_quad_tA hg (hAmb.scale) q.2 hRm (fsLb G) G.J (spatialReject_JS (X.S q.1) G)
    (fun l => Finset.filter_subset _ _) _ (fun b l j i => scatP (X.S q.1) j l * ‖X.S q.1 i j‖ ^ 2)
    (fun _ i => i) _ hM fun b l hl j hj i hi => ?_
  have hjJ := (Finset.mem_filter.1 hj).1
  have hu := (Finset.mem_filter.1 hj).2
  have hiI := (Finset.mem_filter.1 hi).1
  have hdi := hdist i (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hiI)))
  have hdj := hdist j (Finset.mem_union_right _ hjJ)
  have hlL : l ∈ G.L₁ ∨ l ∈ G.L₂ := sre_Lb_mem hl
  have hdl := hdist l (by
    rcases hlL with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hij : i ≠ j := fun h => by
    have := hsepI i hiI j (Finset.mem_union_right _ hjJ); rw [h, sub_self, norm_zero] at this
    linarith [mul_pos hc₁ hR]
  obtain ⟨hwin, hRj, -⟩ := hJ j hjJ
  change IsWindowRow (X.S q.1) X.beta ((X.piece a' c').b₀ q.1.2 + z) a X.h j at hwin
  change rowRadius (X.S q.1) X.beta ((X.piece a' c').b₀ q.1.2 + z) j = _ at hRj
  rw [hb] at hwin hRj
  have hsel : spatialReject_sel1 X a c₁ (4 * t₁) q.1 (c' + z) j i l := by
    refine ⟨hwin, ?_, ?_, ?_, ?_, ?_, sre_h_dyad _ ht₁ hu (Finset.mem_filter.1 hi).2⟩ <;>
      rw [hRj]
    · rcases hlL with h | h
      · rw [norm_sub_rev]; exact hsep1 l h j (Finset.mem_union_right _ hjJ)
      · rw [norm_sub_rev]; exact hsep2 l h j hjJ
    · rw [← mul_div_right_comm, mul_div_assoc]; exact sre_tri hdj hdl
    · rw [norm_sub_rev]; exact hsepI i hiI j (Finset.mem_union_right _ hjJ)
    · rw [← mul_div_right_comm, mul_div_assoc]; exact sre_tri hdj hdi
    · exact hsepI i hiI l (by
        rcases hlL with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
  refine ⟨mul_nonneg (sre_P_nonneg _ _ _) (sq_nonneg _), ?_, (sre_tri hdi hdj).trans_eq hρ.symm⟩
  rw [ite_eq_left hsel, sre_S_sq _ hij, sre_W_symm (hA.symm q.1), sre_W_eq]
  exact le_of_eq (by ring)

/-- The selection of the second rejection (§44.1.6 [step:FS6]): `j ∈ 𝒥(a)`,
`σR_j ≤ r_{jl} ≤ 2R_j/c₁`, `σR_j ≤ r_{kl}`, `h_{jk} ≤ η` and `h_{kl} < θ h_{jl}`. -/
def spatialReject_sel2 (X : FSData) (a c₁ σ θ η : ℝ) (p : X.Ω × ℝ) (z : ℝ) (j k l : Site X.N) :
    Prop :=
  IsWindowRow (X.S p) X.beta (X.b₀ p.2 + z) a X.h j ∧
  σ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ≤ ‖siteVec X.N j - siteVec X.N l‖ ∧
  ‖siteVec X.N j - siteVec X.N l‖ ≤ 2 / c₁ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ∧
  σ * rowRadius (X.S p) X.beta (X.b₀ p.2 + z) j ≤ ‖siteVec X.N k - siteVec X.N l‖ ∧
  wH (scatW (X.S p)) j k ≤ η ∧ wH (scatW (X.S p)) k l < θ * wH (scatW (X.S p)) j l

/-- The direct test of the `V`-part on a group of a piece: at most `32R²/c₁²` times the portion
sum of the selection of the second rejection with `σ = c₁/3` and `θ = 4t₂`. -/
private theorem sre_A2_grp (hA : X.Admissible) (hAmb : X.Ambient) {a' : ℤ} {c' : ℕ}
    (hYAmb : (X.piece a' c').Ambient) {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hG : (X.piece a' c').GroupHyp Cg Γ) (hC : (X.piece a' c').GroupClauses a c₁ pr c C₁ Cg K Γ)
    (hc₁ : 0 < c₁) (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3) {t₂ η : ℝ}
    (ht₂ : 0 < t₂) {q : (X.Ω × ℝ) × (ℝ × ℝ)} (hq : q.1 ∈ X.sliceSet a') {z : ℝ}
    (hz : z ∈ Set.Icc 0 (X.piece a' c').Z) (t : Fin n) :
    testAt X.N X.m X.g q.2 (spatialReject_A2 (X.S q.1) X.Bp c₁ t₂ η (Γ t q.1 z)) ≤
      32 * (Γ t q.1 z).R ^ 2 / c₁ ^ 2 * ∑ j ∈ (Γ t q.1 z).J, ∑ x, ∑ l,
        (if spatialReject_sel2 X a c₁ (c₁ / 3) (4 * t₂) η q.1 (c' + z) j x l
            then scatAlpha (X.S q.1) j *
          scatP (X.S q.1) j x * scatP (X.S q.1) j l else 0) * X.G q.2 j := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hb : (X.piece a' c').b₀ q.1.2 + z = X.b₀ q.1.2 + (c' + z) := by
    rw [FSData.piece_b₀_of_mem hAmb c' hq, add_assoc]
  obtain ⟨hR, hRm⟩ := sre_geom hYAmb hG hc₁ hh t q.1 z hz
  obtain ⟨-, hCt⟩ := hC q.1 z hz
  obtain ⟨-, hJ, -, hdist, -, hsep1, hsep2, -⟩ := hCt t
  set G := Γ t q.1 z
  have e32 : 2 * (4 * (2 * G.R / c₁) ^ 2) = 32 * G.R ^ 2 / c₁ ^ 2 := by field_simp; ring
  rw [← e32]
  have hM : ∀ j x l, 0 ≤ (if spatialReject_sel2 X a c₁ (c₁ / 3) (4 * t₂) η q.1 (c' + z) j x l then
      scatAlpha (X.S q.1) j * scatP (X.S q.1) j x * scatP (X.S q.1) j l else 0) := fun j x l => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (sre_alpha_nonneg _ _) (sre_P_nonneg _ _ _))
        (sre_P_nonneg _ _ _)
    · exact le_rfl
  refine sre_quad_tA hg (hAmb.scale) q.2 hRm (fsLb G) G.J (spatialReject_JS (X.S q.1) G)
    (fun l => Finset.filter_subset _ _) _ (fun b l j k => if wH (scatW (X.S q.1)) j k ≤ η then
      scatP (X.S q.1) j l * scatW (X.S q.1) k j else 0) (fun l _ => l) _ hM
    fun b l hl j hj k hk => ?_
  have hjJ := (Finset.mem_filter.1 hj).1
  have hu := (Finset.mem_filter.1 hj).2
  have hkF := (Finset.mem_filter.1 hk).1
  have hdj := hdist j (Finset.mem_union_right _ hjJ)
  have hlL : l ∈ G.L₁ ∨ l ∈ G.L₂ := sre_Lb_mem hl
  have hdl := hdist l (by
    rcases hlL with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hjl : c₁ * G.R ≤ ‖siteVec X.N j - siteVec X.N l‖ := by
    rcases hlL with h | h
    · rw [norm_sub_rev]; exact hsep1 l h j (Finset.mem_union_right _ hjJ)
    · rw [norm_sub_rev]; exact hsep2 l h j hjJ
  have hkl : c₁ / 3 * G.R ≤ ‖siteVec X.N k - siteVec X.N l‖ := by
    have hpart := (Finset.mem_filter.1 hkF).2
    fin_cases b
    · have hl1 : l ∈ G.L₁ := by simpa [fsLb] using hl
      have := hpart.2 rfl l hl1
      have e : c₁ / 3 * G.R = c₁ * G.R / 3 := by ring
      rw [e]; exact this
    · have hl2 : l ∈ G.L₂ := by simpa [fsLb] using hl
      have hn : ¬ ∀ l' ∈ G.L₁, c₁ * G.R / 3 ≤ ‖siteVec X.N k - siteVec X.N l'‖ :=
        fun h => absurd (hpart.1 h) (by decide)
      push Not at hn
      obtain ⟨l', hl', hlt⟩ := hn
      have h1 : c₁ * G.R ≤ ‖siteVec X.N l' - siteVec X.N l‖ :=
        hsep1 l' hl' l (Finset.mem_union_left _ hl2)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (siteVec X.N l') (siteVec X.N k)
        (siteVec X.N l)
      rw [norm_sub_rev (siteVec X.N l') (siteVec X.N k)] at h2
      have e : c₁ / 3 * G.R = c₁ * G.R / 3 := by ring
      rw [e]; linarith [mul_pos hc₁ hR]
  obtain ⟨hwin, hRj, -⟩ := hJ j hjJ
  change IsWindowRow (X.S q.1) X.beta ((X.piece a' c').b₀ q.1.2 + z) a X.h j at hwin
  change rowRadius (X.S q.1) X.beta ((X.piece a' c').b₀ q.1.2 + z) j = _ at hRj
  rw [hb] at hwin hRj
  have hw0 : 0 ≤ (if wH (scatW (X.S q.1)) j k ≤ η then
      scatP (X.S q.1) j l * scatW (X.S q.1) k j else 0) := by
    split_ifs
    · exact mul_nonneg (sre_P_nonneg _ _ _) (sre_W_nonneg _ _ _)
    · exact le_rfl
  refine ⟨hw0, ?_, (sre_tri hdl hdj).trans_eq (by ring)⟩
  by_cases hη : wH (scatW (X.S q.1)) j k ≤ η
  · have hsel : spatialReject_sel2 X a c₁ (c₁ / 3) (4 * t₂) η q.1 (c' + z) j k l := by
      refine ⟨hwin, ?_, ?_, ?_, hη, sre_h_dyad _ ht₂ hu (Finset.mem_filter.1 hk).2⟩ <;>
        rw [hRj]
      · nlinarith [mul_pos hc₁ hR]
      · rw [← mul_div_right_comm, mul_div_assoc]; exact sre_tri hdj hdl
      · exact hkl
    simp only [hη, hsel, ↓reduceIte]
    rw [sre_W_symm (hA.symm q.1), sre_W_eq]
    exact le_of_eq (by ring)
  · simp only [hη, ↓reduceIte]
    exact hM j k l

end PieceGroups

/-! ### Good integrands of the tests over the groups -/

section GoodTests

private theorem sre_dyad_meas : Measurable fsDyad := by
  unfold fsDyad Real.logb
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp
    (Int.measurable_ceil.comp (Real.measurable_log.div_const _))

/-- A sum over a filter by a measurable predicate of measurable terms is measurable. -/
private theorem sre_meas_filter {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {p : α → ι → Prop} {_ : ∀ v, DecidablePred (p v)} {g : α → ι → ℝ}
    (hp : ∀ k, Measurable fun v => p v k) (hg : ∀ k, Measurable fun v => g v k) :
    Measurable fun v => ∑ k ∈ s.filter (p v), g v k := by
  simp_rw [Finset.sum_filter]
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_setOfPred.2 (hp k)) (hg k) measurable_const

/-- The same for three successive filters. -/
private theorem sre_meas_filter3 {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {p q r : α → ι → Prop} {_ : ∀ v, DecidablePred (p v)} {_ : ∀ v, DecidablePred (q v)}
    {_ : ∀ v, DecidablePred (r v)} {g : α → ι → ℝ} (hp : ∀ k, Measurable fun v => p v k)
    (hq : ∀ k, Measurable fun v => q v k) (hr : ∀ k, Measurable fun v => r v k)
    (hg : ∀ k, Measurable fun v => g v k) :
    Measurable fun v => ∑ k ∈ ((s.filter (p v)).filter (q v)).filter (r v), g v k := by
  simp_rw [Finset.filter_filter, Finset.sum_filter]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite
    (measurableSet_setOfPred.2 (((hp k).and (hq k)).and (hr k))) (hg k) measurable_const

@[fun_prop]
private theorem sre_mle {α : Type*} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun a => u a ≤ v a :=
  measurableSet_setOfPred.1 (measurableSet_le hu hv)

@[fun_prop]
private theorem sre_mlt {α : Type*} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun a => u a < v a :=
  measurableSet_setOfPred.1 (measurableSet_lt hu hv)

section Bounds

variable {N : ℕ} [NeZero N]

/-- `π_j(l) ≤ 1` on the portions. -/
private theorem sre_pi_le1 (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N) (b : Fin 2)
    {j l : Site N} (hl : l ∈ fsLb G b) (hu : 0 < wQ (scatW S) j l ∧ wQ (scatW S) j l ≤ 1) :
    scatP S j l / fsLmass S G b j ≤ 1 := by
  have h : scatP S j l ≤ fsLmass S G b j :=
    Finset.single_le_sum (f := fun l => scatP S j l) (fun _ _ => sre_P_nonneg _ _ _)
      (Finset.mem_filter.2 ⟨hl, hu⟩)
  rcases (sre_P_nonneg S j l).eq_or_lt with h0 | h0
  · rw [← h0, zero_div]; exact zero_le_one
  · exact (div_le_one (h0.trans_le h)).2 h

private theorem sre_near_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ l, ‖f l‖ ≤ c)
    (Bp : ℝ) (G : FSGroup N) :
    |fsNear S Bp G f| ≤ Fintype.card (Site N) * (Fintype.card (Site N) *
      (Fintype.card (Site N) * (2 * c * (2 * ((Fintype.card (Site N) + 1) * c))))) := by
  unfold fsNear
  simp only [inner_sum, Complex.re_sum]
  exact sre_abs_sum _ (by positivity) fun i _ => sre_abs_sum _ (by positivity) fun j _ =>
    sre_abs_sum _ (by positivity) fun k _ => sre_T_bd hS hf i j k

private theorem sre_ret_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ l, ‖f l‖ ≤ c)
    (Bp c₁ t₁ t₂ : ℝ) (G : FSGroup N) :
    |fsRet S Bp c₁ t₁ t₂ G f| ≤ Fintype.card (Fin 2) * (Fintype.card (Site N) *
      (Fintype.card (Site N) * (1 * (Fintype.card (Site N) * (Fintype.card (Site N) *
        (2 * c * (2 * ((Fintype.card (Site N) + 1) * c)))))))) := by
  unfold fsRet
  refine sre_abs_sum _ (by positivity) fun b _ => sre_abs_sum _ (by positivity) fun l hl =>
    sre_abs_sum _ (by positivity) fun j hj => ?_
  rw [abs_mul, abs_of_nonneg (sre_pi_nonneg _ _ _ _ _)]
  exact mul_le_mul (sre_pi_le1 _ _ _ hl (Finset.mem_filter.1 hj).2)
    (sre_abs_sum _ (by positivity) fun i _ => sre_abs_sum _ (by positivity) fun k _ =>
      sre_T_bd hS hf i j k) (abs_nonneg _) zero_le_one

private theorem sre_Yk_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (_hc : 0 ≤ c) (hf : ∀ l, ‖f l‖ ≤ c)
    (Bp : ℝ) (G : FSGroup N) :
    |spatialReject_Yk Bp S G f| ≤ Fintype.card (Site N) * (Fintype.card (Site N) *
      ((Fintype.card (Site N) + 1) * c) ^ 2) := by
  have h := sre_sum_bd G.I (by positivity) fun i _ => sre_sum_bd (spatialReject_K Bp G)
    (by positivity) fun k _ =>
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (sre_tv_bd hS hf i k) 2⟩
  unfold spatialReject_Yk
  rw [abs_of_nonneg h.1]
  exact h.2

/-- `|C'_{ij}|²/h_{ij}` is bounded on the sphere data. -/
private theorem sre_U_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (_hc : 0 ≤ c) (hf : ∀ l, ‖f l‖ ≤ c)
    (i j : Site N) :
    0 ≤ ‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j ∧ ‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j ≤
      (4 + Fintype.card (Site N) * 4 * (Fintype.card (Site N) * 4)) * (2 * c) ^ 2 := by
  refine ⟨div_nonneg (sq_nonneg _) (sre_wH_bd S i j).1, ?_⟩
  rw [sre_com_sq]
  by_cases hij : i = j
  · subst hij
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div]
    positivity
  rw [sre_S_sq S hij, mul_div_right_comm]
  have h1 := sre_W_div_h S i j
  have h2 : ‖f i - f j‖ ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (by linarith [hf i, hf j])) 2
  have h3 : scatW S i j + scatAlpha S i * scatAlpha S j ≤
      4 + Fintype.card (Site N) * 4 * (Fintype.card (Site N) * 4) :=
    add_le_add (sre_W_le hS i j) (mul_le_mul (sre_alpha_le hS i) (sre_alpha_le hS j)
      (sre_alpha_nonneg _ _) (by positivity))
  exact mul_le_mul (h1.trans h3) h2 (sq_nonneg _) (by positivity)

end Bounds

variable {X : FSData}

/-- The entries of `B = S − 1`, of `C'`, of `Y'`, and `u`, `h`, `P` are measurable in
(scale, sample, time, centre). -/
private theorem sre_atoms (hA : X.Admissible) :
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
    fun l => (sre_F_cont _ l).measurable.comp measurable_snd
  refine ⟨fun a b => ?_, fun a b => ?_, sre_testVar_meas hS hF, sre_wQ_meas hS, sre_wH_meas hS,
    sre_P_meas hS⟩
  · simp only [Matrix.sub_apply]
    exact (hS a b).sub measurable_const
  · unfold fsCom
    fun_prop

variable {Cg : ℝ} {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}

private theorem sre_good_near (hA : X.Admissible) (hβ : 0 ≤ X.beta) (hG : X.GroupHyp Cg Γ)
    (Bp : ℝ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => fsNear (X.S q.1) Bp (Γ t q.1 z) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hB, hU, hY, -, -, -⟩ := sre_atoms hA
  have hc := abs_nonneg (sphereC X.N (2 ^ X.m))
  refine sre_good_grp hA hβ hg hG (fun S G f => fsNear S Bp G f) (fun S G => rfl)
    (fun o I J L₁ L₂ => ?_) (by positivity) fun p G x =>
      sre_near_bd (hA.unitary p) hc (fun l => sre_sph_le _ x l) Bp G
  simp only [fsNear, spatialReject_strip, inner_sum, Complex.re_sum]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    sre_meas_filter _ (fun k => by fun_prop) fun k => ?_
  exact (Complex.continuous_re.comp continuous_inner).measurable.comp
    ((hU _ _).prodMk ((hB _ _).smul (hY _ _)))

private theorem sre_good_ret (hA : X.Admissible) (hβ : 0 ≤ X.beta) (hG : X.GroupHyp Cg Γ)
    (Bp c₁ t₁ t₂ : ℝ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => fsRet (X.S q.1) Bp c₁ t₁ t₂ (Γ t q.1 z) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hB, hU, hY, hwQ, hwH, hP⟩ := sre_atoms hA
  have hd := sre_dyad_meas
  have hc := abs_nonneg (sphereC X.N (2 ^ X.m))
  refine sre_good_grp hA hβ hg hG (fun S G f => fsRet S Bp c₁ t₁ t₂ G f) (fun S G => rfl)
    (fun o I J L₁ L₂ => ?_) (by positivity) fun p G x =>
      sre_ret_bd (hA.unitary p) hc (fun l => sre_sph_le _ x l) Bp c₁ t₁ t₂ G
  simp only [fsRet, fsPart, fsLmass, fsLb, spatialReject_strip]
  refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun l _ =>
    sre_meas_filter _ (fun j => by fun_prop) fun j => Measurable.mul ((hP _ _).div
      (sre_meas_filter _ (fun l' => by fun_prop) fun l' => hP _ _))
      (sre_meas_filter _ (fun i => by fun_prop) fun i => sre_meas_filter3 _ (fun k => by fun_prop)
        (fun k => by fun_prop) (fun k => by fun_prop) fun k => ?_)
  exact (Complex.continuous_re.comp continuous_inner).measurable.comp
    ((hU _ _).prodMk ((hB _ _).smul (hY _ _)))

private theorem sre_good_Yk (hA : X.Admissible) (hβ : 0 ≤ X.beta) (hG : X.GroupHyp Cg Γ)
    (Bp : ℝ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => spatialReject_Yk Bp (X.S q.1) (Γ t q.1 z) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨-, -, hY, -, -, -⟩ := sre_atoms hA
  have hc := abs_nonneg (sphereC X.N (2 ^ X.m))
  refine sre_good_grp hA hβ hg hG (fun S G f => spatialReject_Yk Bp S G f) (fun S G => rfl)
    (fun o I J L₁ L₂ => ?_) (by positivity) fun p G x =>
      sre_Yk_bd (hA.unitary p) hc (fun l => sre_sph_le _ x l) Bp G
  simp only [spatialReject_Yk, spatialReject_K, spatialReject_strip]
  exact Finset.measurable_sum _ fun i _ => sre_meas_filter _ (fun k => by fun_prop)
    fun k => (hY _ _).norm.pow_const 2

private theorem sre_good_U (hA : X.Admissible) (hβ : 0 ≤ X.beta) (hG : X.GroupHyp Cg Γ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => fsLineU (X.S q.1) (Γ t q.1 z) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨-, hU, -, -, hwH, -⟩ := sre_atoms hA
  have hc := abs_nonneg (sphereC X.N (2 ^ X.m))
  refine sre_good_grp hA hβ hg hG (fun S G f => fsLineU S G f) (fun S G => rfl)
    (fun o I J L₁ L₂ => ?_) (B := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
      ((4 + Fintype.card (Site X.N) * 4 * (Fintype.card (Site X.N) * 4)) *
        (2 * |sphereC X.N (2 ^ X.m)|) ^ 2))) (by positivity) fun p G x => ?_
  · simp only [fsLineU, spatialReject_strip]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hU _ _).norm.pow_const 2).div (hwH _ _)
  · have h := sre_sum_bd G.I (by positivity) fun i _ => sre_sum_bd G.J (by positivity)
      fun j _ => sre_U_bd (hA.unitary p) hc (fun l => sre_sph_le _ x l) i j
    simp only [fsLineU]
    rw [abs_of_nonneg h.1]
    exact h.2

/-- A good integrand of `X`, shifted by `c`, is a good integrand of the piece `X[a, c]`. -/
private theorem sre_good_shift {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ)
    (a : ℤ) (c : ℕ) : spatialProduct_good (X.piece a c) (fun q z => Φ q (c + z)) := by
  obtain ⟨hm, M, hM⟩ := h
  refine ⟨hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)), M,
    fun q z hz => hM q _ ⟨add_nonneg (Nat.cast_nonneg c) hz.1, ?_⟩⟩
  have h2 : z ≤ min 1 (X.Z - c) := hz.2
  have := min_le_right 1 (X.Z - c)
  linarith

/-- Monotonicity of the bracket on a piece, from the inequality on the slice. -/
private theorem sre_piece_mono (hA : X.Admissible) (a : ℤ) (c : ℕ) (hZ : 0 ≤ (X.piece a c).Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΦ : spatialProduct_good (X.piece a c) Φ)
    (hΨ : spatialProduct_good (X.piece a c) Ψ)
    (h : ∀ q z, q.1 ∈ X.sliceSet a → z ∈ Set.Icc 0 (X.piece a c).Z → Φ q z ≤ Ψ q z) :
    (X.piece a c).brk Φ ≤ (X.piece a c).brk Ψ := by
  have hs : MeasurableSet {w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ | w.1.1 ∈ X.sliceSet a} :=
    (sre_slice_meas hA a).preimage measurable_fst.fst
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
  rw [sre_piece_congr hA a c (Ψ₁ := Φ)
      (Ψ₂ := fun q z => if q.1 ∈ X.sliceSet a then Φ q z else 0)
      fun q hq z _ => by simp only [hq, ite_true],
    sre_piece_congr hA a c (Ψ₁ := Ψ) (Ψ₂ := fun q z => if q.1 ∈ X.sliceSet a then Ψ q z else 0)
      fun q hq z _ => by simp only [hq, ite_true]]
  refine sre_brk_mono (FSData.piece_admissible hA a c) hZ (hg hΦ) (hg hΨ) fun q z hz => ?_
  split_ifs with hq
  · exact h q z hq hz
  · exact le_rfl

/-- The bracket of `Φ₀ + Σ k_i Φ_i` for good `Φ_i`. -/
private theorem sre_brk_lin6 {Y : FSData} (hA : Y.Admissible) (hZ : 0 ≤ Y.Z)
    {Φ₀ Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ : (Y.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (g₀ : spatialProduct_good Y Φ₀)
    (g₁ : spatialProduct_good Y Φ₁) (g₂ : spatialProduct_good Y Φ₂)
    (g₃ : spatialProduct_good Y Φ₃) (g₄ : spatialProduct_good Y Φ₄)
    (g₅ : spatialProduct_good Y Φ₅) (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    spatialProduct_good Y (fun q z => Φ₀ q z + k₁ * Φ₁ q z + k₂ * Φ₂ q z + k₃ * Φ₃ q z +
      k₄ * Φ₄ q z + k₅ * Φ₅ q z) ∧
    Y.brk (fun q z => Φ₀ q z + k₁ * Φ₁ q z + k₂ * Φ₂ q z + k₃ * Φ₃ q z + k₄ * Φ₄ q z +
      k₅ * Φ₅ q z) = Y.brk Φ₀ + k₁ * Y.brk Φ₁ + k₂ * Y.brk Φ₂ + k₃ * Y.brk Φ₃ +
      k₄ * Y.brk Φ₄ + k₅ * Y.brk Φ₅ := by
  have s₁ := sre_good_smul k₁ g₁
  have s₂ := sre_good_smul k₂ g₂
  have s₃ := sre_good_smul k₃ g₃
  have s₄ := sre_good_smul k₄ g₄
  have s₅ := sre_good_smul k₅ g₅
  have a₁ := sre_good_add g₀ s₁
  have a₂ := sre_good_add a₁ s₂
  have a₃ := sre_good_add a₂ s₃
  have a₄ := sre_good_add a₃ s₄
  refine ⟨sre_good_add a₄ s₅, ?_⟩
  rw [sre_brk_add hA hZ a₄ s₅, sre_brk_add hA hZ a₃ s₄, sre_brk_add hA hZ a₂ s₃,
    sre_brk_add hA hZ a₁ s₂, sre_brk_add hA hZ g₀ s₁, sre_brk_smul, sre_brk_smul, sre_brk_smul,
    sre_brk_smul, sre_brk_smul]

variable (X) in
/-- The selection of the first rejection is measurable. -/
private theorem sre_sel1_meas (hA : X.Admissible) (hβ : 0 < X.beta)
    (hβ8 : X.beta ≤ Real.log 2 / 8) (a c₁ θ : ℝ) (j i l : Site X.N) :
    MeasurableSet {w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialReject_sel1 X a c₁ θ w.1.1 w.2 j i l} := by
  have hS : ∀ i k, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 i k :=
    fun i k => (hA.meas i k).comp measurable_fst.fst
  have hb : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.b₀ w.1.1.2 + w.2 :=
    (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd
  have hwin := measurableSet_setOfPred.1 (sre_win_meas hS hb hβ hβ8 a X.h j)
  have hR := sre_R_meas hS hb hβ hβ8 j
  have hw := sre_wH_meas hS
  unfold spatialReject_sel1
  exact measurableSet_setOfPred.2 (by fun_prop)

variable (X) in
/-- The selection of the second rejection is measurable. -/
private theorem sre_sel2_meas (hA : X.Admissible) (hβ : 0 < X.beta)
    (hβ8 : X.beta ≤ Real.log 2 / 8) (a c₁ σ θ η : ℝ) (j k l : Site X.N) :
    MeasurableSet {w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ |
      spatialReject_sel2 X a c₁ σ θ η w.1.1 w.2 j k l} := by
  have hS : ∀ i k, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 i k :=
    fun i k => (hA.meas i k).comp measurable_fst.fst
  have hb : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.b₀ w.1.1.2 + w.2 :=
    (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd
  have hwin := measurableSet_setOfPred.1 (sre_win_meas hS hb hβ hβ8 a X.h j)
  have hR := sre_R_meas hS hb hβ hβ8 j
  have hw := sre_wH_meas hS
  unfold spatialReject_sel2
  exact measurableSet_setOfPred.2 (by fun_prop)

end GoodTests

/-! ### The test after both rejections on the pieces -/

section PieceTest

variable {X : FSData} {a c₁ pr c C₁ Cg K : ℝ}

/-- On a piece, `[Σ ψ(R) Σ_{i ∈ I, k ∈ 𝒦} |Y'_{ik}|²]` is the bracket of (44.13) [eq:FS12] with
`ρ = 1` on `I`. -/
private theorem sre_Yk_piece {Y : FSData} (hA : Y.Admissible) (hAmb : Y.Ambient) {n : ℕ}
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
  refine sre_brk_congr hAmb.Z_pos.le fun q z hz => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  obtain ⟨-, hCt⟩ := hC q.1 z hz
  obtain ⟨hρ, -⟩ := hCt t
  have hc : ∀ i k, Continuous fun x =>
      ‖testVar (Y.S q.1) (fsCplx (sphereTest Y.N (2 ^ Y.m) x)) i k‖ ^ 2 := fun i k =>
    (sre_testVar_cont (Y.S q.1) (fun l => sre_F_cont (N := Y.N) (2 ^ Y.m) l) i k).norm.pow 2
  calc testAt Y.N Y.m Y.g q.2 (spatialReject_Yk Y.Bp (Y.S q.1) (Γ t q.1 z))
      = ∑ i ∈ (Γ t q.1 z).I, testAt Y.N Y.m Y.g q.2 (fun f =>
          ∑ k ∈ spatialReject_K Y.Bp (Γ t q.1 z), ‖testVar (Y.S q.1) (fsCplx f) i k‖ ^ 2) :=
        sre_tA_sum hg Y.m q.2 _ (fun i f => ∑ k ∈ spatialReject_K Y.Bp (Γ t q.1 z),
          ‖testVar (Y.S q.1) (fsCplx f) i k‖ ^ 2) fun i _ =>
            continuous_finsetSum _ fun k _ => hc i k
    _ = _ := Finset.sum_congr rfl fun i hi => by
        rw [hρ i hi, one_mul, sre_tA_sum hg Y.m q.2 _
          (fun k f => ‖testVar (Y.S q.1) (fsCplx f) i k‖ ^ 2) fun k _ => hc i k]
        simp only [testVar_norm_sq, spatialReject_K]

/-- The test after both rejections on a piece `X[a', c']`, §44.1.6 [step:FS6]: the near part is at
most the retained terms, the portion measures of both rejections, `Σ|Y'_{I,𝒦}|²`, the upper line
and the charge of the `η`-part. -/
private theorem sre_piece_test (hA : X.Admissible) (hAmb : X.Ambient) {a' : ℤ} {c' : ℕ}
    (hac : (a', c') ∈ X.pieceIdx) {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hG : (X.piece a' c').GroupHyp Cg Γ) (hC : (X.piece a' c').GroupClauses a c₁ pr c C₁ Cg K Γ)
    (hh12 : 12 ≤ X.h) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hpr : 0 < pr)
    (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3)
    (hAl : Real.logb 2 (2 / c₁) ≤ X.h * Real.log 2) (hσl : Real.logb 2 c₁⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ pr * c₁ ^ 2) {t₁ t₂ η ε₁ ε₂ ε₃ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) (hη : 0 < η) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) :
    (X.piece a' c').testBrk Γ (fun S G f => fsNear S X.Bp G f) ≤
      (X.piece a' c').testBrk Γ (fun S G f => fsRet S X.Bp c₁ t₁ t₂ G f) +
      ε₁ / (2 * pr) * (32 * Cg / c₁ ^ 2) * (X.piece a' c').brk (fun q z =>
        spatialReject_muI X (spatialReject_sel1 X a c₁ (4 * t₁)) q (c' + z)) +
      (2 / ε₁ + 1 / (ε₂ * t₁)) * (X.piece a' c').testBrk Γ (spatialReject_Yk X.Bp) +
      ε₃ / η * (X.piece a' c').testBrk Γ fsLineU +
      1 / ε₃ * (2 * Cg / pr) * (X.piece a' c').brk (fun q z => spatialReject_Phi X q (c' + z)) +
      ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * (32 * Cg / c₁ ^ 2) * (X.piece a' c').brk (fun q z =>
        spatialReject_muI X (spatialReject_sel2 X a c₁ (c₁ / 3) (4 * t₂) η) q (c' + z)) := by
  have hYA := FSData.piece_admissible hA a' c'
  have hYAmb := FSData.piece_ambient hA hAmb hac
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, hβ8⟩ := sre_beta_le hh12
  have hβY : 0 ≤ (X.piece a' c').beta := hβ0.le
  have hgM : ∀ sel : X.Ω × ℝ → ℝ → Site X.N → Site X.N → Site X.N → Prop,
      (∀ j i l, MeasurableSet {w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ | sel w.1.1 w.2 j i l}) →
      spatialProduct_good (X.piece a' c') (fun q z => spatialReject_muI X sel q (c' + z)) :=
    fun sel hs => sre_good_shift (sre_mu_good hA hAmb hβ0 hβ8 sel hs).1 a' c'
  obtain ⟨hΦm, M, hM⟩ := sre_Phi_good hA hβ0.le
  have gP : spatialProduct_good (X.piece a' c') (fun q z => spatialReject_Phi X q (c' + z)) :=
    sre_good_shift ⟨hΦm, M, fun q z _ => by rw [abs_of_nonneg (hM q z).1]; exact (hM q z).2⟩ a' c'
  have hlin := sre_brk_lin6 hYA hYAmb.Z_pos.le (sre_good_ret hYA hβY hG X.Bp c₁ t₁ t₂)
    (hgM _ (sre_sel1_meas X hA hβ0 hβ8 a c₁ (4 * t₁))) (sre_good_Yk hYA hβY hG X.Bp)
    (sre_good_U hYA hβY hG) gP (hgM _ (sre_sel2_meas X hA hβ0 hβ8 a c₁ (c₁ / 3) (4 * t₂) η))
    (ε₁ / (2 * pr) * (32 * Cg / c₁ ^ 2)) (2 / ε₁ + 1 / (ε₂ * t₁)) (ε₃ / η)
    (1 / ε₃ * (2 * Cg / pr)) (ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * (32 * Cg / c₁ ^ 2))
  refine le_trans (sre_piece_mono hA a' c' hYAmb.Z_pos.le (sre_good_near hYA hβY hG X.Bp)
    hlin.1 fun q z hq hz => ?_) (le_of_eq hlin.2)
  have hpt : ∀ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsNear (X.S q.1) X.Bp (Γ t q.1 z)) ≤
      fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsRet (X.S q.1) X.Bp c₁ t₁ t₂ (Γ t q.1 z)) +
      ε₁ / (2 * pr) * (fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (spatialReject_A1 (X.S q.1) t₁ (Γ t q.1 z))) +
      (2 / ε₁ + 1 / (ε₂ * t₁)) * (fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z)
        (Γ t q.1 z).R * testAt X.N X.m X.g q.2 (spatialReject_Yk X.Bp (X.S q.1) (Γ t q.1 z))) +
      ε₃ / η * (fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsLineU (X.S q.1) (Γ t q.1 z))) +
      1 / ε₃ * (fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (spatialReject_Ch (X.S q.1) (Γ t q.1 z))) +
      ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * (fsPsi (X.piece a' c').beta
        ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
          testAt X.N X.m X.g q.2 (spatialReject_A2 (X.S q.1) X.Bp c₁ t₂ η (Γ t q.1 z))) := by
    intro t
    obtain ⟨hR, hRm⟩ := sre_geom hYAmb hG hc₁ hh t q.1 z hz
    obtain ⟨-, hCt⟩ := hC q.1 z hz
    obtain ⟨-, hJ, -, hdist, hsepI, hsep1, hsep2, -⟩ := hCt t
    have hRm' : (Γ t q.1 z).R / c₁ ≤ 2 ^ X.m := by
      have : 0 ≤ (Γ t q.1 z).R / c₁ := by positivity
      calc (Γ t q.1 z).R / c₁ ≤ 2 * (Γ t q.1 z).R / c₁ := by rw [mul_div_assoc]; linarith
        _ ≤ _ := hRm
    have hIJ : ∀ i ∈ (Γ t q.1 z).I, ∀ j ∈ (Γ t q.1 z).J, i ≠ j := by
      intro i hi j hj hij
      subst hij
      have := hsepI i hi i (Finset.mem_union_right _ hj)
      rw [sub_self, norm_zero] at this
      linarith [mul_pos hc₁ hR]
    have hsep : ∀ b, ∀ l ∈ fsLb (Γ t q.1 z) b, ∀ j ∈ (Γ t q.1 z).J,
        c₁ * (Γ t q.1 z).R ≤ ‖siteVec X.N j - siteVec X.N l‖ := by
      intro b l hl j hj
      rcases sre_Lb_mem hl with h | h
      · rw [norm_sub_rev]; exact hsep1 l h j (Finset.mem_union_right _ hj)
      · rw [norm_sub_rev]; exact hsep2 l h j hj
    have hmass : ∀ j ∈ (Γ t q.1 z).J, ∀ b, pr ≤ fsLmass (X.S q.1) (Γ t q.1 z) b j := by
      intro j hj b
      obtain ⟨-, -, -, h1, h2⟩ := hJ j hj
      fin_cases b
      · exact h1
      · exact h2
    have h := sre_pt_tA hg (hA.unitary q.1) (hA.symm q.1) hAmb.scale q.2 X.Bp c₁ t₁ t₂ η
      (Γ t q.1 z) hpr hε₁ hε₂ hε₃ hη ht₁ hc₁ hR hRm' hdist hIJ hsep hmass
    have hψ := sre_psi_nonneg hβ0.le ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R
    calc _ ≤ fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R * _ :=
          mul_le_mul_of_nonneg_left h hψ
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hA1 := sre_mu_grp hA hAmb hG hC hβ0.le hq hz (spatialReject_sel1 X a c₁ (4 * t₁))
    (fun t => testAt X.N X.m X.g q.2 (spatialReject_A1 (X.S q.1) t₁ (Γ t q.1 z)))
    fun t => sre_A1_grp hA hAmb hYAmb hG hC hc₁ hh ht₁ hq hz t
  have hA2 := sre_mu_grp hA hAmb hG hC hβ0.le hq hz
    (spatialReject_sel2 X a c₁ (c₁ / 3) (4 * t₂) η)
    (fun t => testAt X.N X.m X.g q.2 (spatialReject_A2 (X.S q.1) X.Bp c₁ t₂ η (Γ t q.1 z)))
    fun t => sre_A2_grp hA hAmb hYAmb hG hC hc₁ hh ht₂ hq hz t
  have hCh := sre_ch_grp hA hAmb hYAmb hG hC hh12 hc₁ hc₁1 hpr hh hAl hσl hpσ hq hz
  have m1 := mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ ε₁ / (2 * pr))
  have m2 := mul_le_mul_of_nonneg_left hA2
    (by positivity : (0 : ℝ) ≤ ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)))
  have m3 := mul_le_mul_of_nonneg_left hCh (by positivity : (0 : ℝ) ≤ 1 / ε₃)
  have key : ∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsNear (X.S q.1) X.Bp (Γ t q.1 z)) ≤
      (∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsRet (X.S q.1) X.Bp c₁ t₁ t₂ (Γ t q.1 z))) +
      ε₁ / (2 * pr) * (32 * Cg / c₁ ^ 2) *
        spatialReject_muI X (spatialReject_sel1 X a c₁ (4 * t₁)) q (c' + z) +
      (2 / ε₁ + 1 / (ε₂ * t₁)) * (∑ t, fsPsi (X.piece a' c').beta
        ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
          testAt X.N X.m X.g q.2 (spatialReject_Yk X.Bp (X.S q.1) (Γ t q.1 z))) +
      ε₃ / η * (∑ t, fsPsi (X.piece a' c').beta ((X.piece a' c').b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt X.N X.m X.g q.2 (fsLineU (X.S q.1) (Γ t q.1 z))) +
      1 / ε₃ * (2 * Cg / pr) * spatialReject_Phi X q (c' + z) +
      ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * (32 * Cg / c₁ ^ 2) *
        spatialReject_muI X (spatialReject_sel2 X a c₁ (c₁ / 3) (4 * t₂) η) q (c' + z) := by
    linarith
  exact key

end PieceTest

/-! ### The optimization in `ε` and the small remainder -/

section Assembly

/-- `V ≤ εA + B/ε` for all `ε > 0` gives `V ≤ 2√(AB)`. -/
private theorem sre_sqrt {V A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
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
private theorem sre_bp_small {x : ℝ} (hx : 3 ≤ x) :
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

section FS7a2

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- The test of §44.1.6 [step:FS6] after both rejections: with fixed `t₁, t₂ > 0`,
eventually `c₂𝓕 ≤ (c₂/2)𝓕 + C√((1 + K_ap D)𝓕⟨𝒵⟩) + [Σ ψ(R) retained]`, `c₂ = p c₁² c_m/4`,
on the families of `spatial_lines`, which keep `[Σ ψ(R)‖U‖²] ≤ C𝓕`. -/
theorem spatial_test (hc₀ : 0 < c₀) (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0)) :
    ∃ a A δ ξ c₁ pr c C₁ Cg cm C₁₈ Cd t₁ t₂ : ℝ, 0 < a ∧ a < 1 ∧ 1 ≤ A ∧ 0 < δ ∧ 0 < ξ ∧
      0 < c₁ ∧ c₁ < 1 ∧ 0 < pr ∧ 0 < c ∧ 0 < C₁ ∧ 0 < Cg ∧ 0 < cm ∧ 0 < C₁₈ ∧ 0 < Cd ∧
      0 < t₁ ∧ 0 < t₂ ∧ 0 ≤ Kap a A δ ξ ∧
      ∀ᶠ j in atTop, ∃ (n : ℤ × ℕ → ℕ)
        (Γ : (ac : ℤ × ℕ) → Fin (n ac) → (X j).Ω × ℝ → ℝ → FSGroup (X j).N),
        (∀ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).GroupHyp Cg (Γ ac) ∧
          ((X j).piece ac.1 ac.2).GroupClauses a c₁ pr c C₁ Cg (Kap a A δ ξ) (Γ ac)) ∧
        ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac) fsLineL ≤
          C₁₈ * (X j).FF ∧
        pr * c₁ ^ 2 * cm / 4 * (X j).FF ≤ pr * c₁ ^ 2 * cm / 8 * (X j).FF +
          Cd * Real.sqrt ((1 + Kap a A δ ξ * (X j).D) * (X j).FF * (X j).Zavg) +
          ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac)
            (fun S G f => fsRet S (X j).Bp c₁ t₁ t₂ G f) := by
  obtain ⟨a, A, δ, ξ, c₁, pr, c, C₁, Cg, cm, C₁₈, Cd₀, ha, ha1, hA1, hδ, hξ, hc₁, hc₁1, hpr, hc,
    hC₁, hCg, hcm, hC₁₈, hCd₀, hK, hev⟩ := spatial_lines hc₀ hX hZ
  obtain ⟨Cpe, h₀, hCpe, hPE⟩ := product_estimate Cg hCg
  obtain ⟨c₂, hc₂d⟩ : ∃ c₂ : ℝ, c₂ = pr * c₁ ^ 2 * cm / 4 := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by rw [hc₂d]; positivity
  have hA2 : 1 ≤ 2 / c₁ := by rw [le_div_iff₀ hc₁]; linarith
  -- the constants of the first rejection
  obtain ⟨ε₁, hε₁d⟩ : ∃ ε₁ : ℝ, ε₁ = 64 * Cpe / c₂ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁d]; positivity
  obtain ⟨k₁, hk₁d⟩ : ∃ k₁ : ℝ, k₁ = ε₁ / (2 * pr) * (32 * Cg / c₁ ^ 2) := ⟨_, rfl⟩
  have hk₁ : 0 < k₁ := by rw [hk₁d]; positivity
  obtain ⟨θ₁, hθ₁, hev₁⟩ := reverse_portion_near hX hZ a c₁ (2 / c₁) c₁ (2 / c₁) (c₂ / 16 / k₁)
    ha ha1 hc₁ hA2 hc₁ hA2 (by positivity)
  obtain ⟨t₁, ht₁d⟩ : ∃ t₁ : ℝ, t₁ = θ₁ / 4 := ⟨_, rfl⟩
  have ht₁ : 0 < t₁ := by rw [ht₁d]; positivity
  -- the constants of the second rejection, after `t₁`
  obtain ⟨ε₂, hε₂d⟩ : ∃ ε₂ : ℝ, ε₂ = 32 * Cpe / (t₁ * c₂) := ⟨_, rfl⟩
  have hε₂ : 0 < ε₂ := by rw [hε₂d]; positivity
  obtain ⟨k₅, hk₅d⟩ : ∃ k₅ : ℝ, k₅ = ε₂ / 2 * (256 / (c₁ ^ 4 * pr ^ 2)) * (32 * Cg / c₁ ^ 2) :=
    ⟨_, rfl⟩
  have hk₅ : 0 < k₅ := by rw [hk₅d]; positivity
  obtain ⟨θ₂, η, hθ₂, hη, hev₂⟩ := reverse_portion hX hZ a (c₁ / 3) (2 / c₁) (c₂ / 16 / k₅) ha ha1
    (by positivity) hA2 (by positivity)
  obtain ⟨t₂, ht₂d⟩ : ∃ t₂ : ℝ, t₂ = θ₂ / 4 := ⟨_, rfl⟩
  have ht₂ : 0 < t₂ := by rw [ht₂d]; positivity
  have hk₂ : (2 / ε₁ + 1 / (ε₂ * t₁)) * (2 * Cpe) = c₂ / 8 := by
    have h1 := hCpe.ne'
    have h2 := hc₂.ne'
    have h3 := ht₁.ne'
    rw [hε₁d, hε₂d]
    field_simp
    ring
  refine ⟨a, A, δ, ξ, c₁, pr, c, C₁, Cg, cm, C₁₈, Cd₀ + 2 * Real.sqrt (C₁₈ * (2 * Cg / pr) / η),
    t₁, t₂, ha, ha1, hA1, hδ, hξ, hc₁, hc₁1, hpr, hc, hC₁, hCg, hcm, hC₁₈, by positivity, ht₁, ht₂,
    hK, ?_⟩
  generalize hKd : Kap a A δ ξ = K at hK hev ⊢
  set L₁ := Real.logb 2 (2 / c₁)
  set L₂ := Real.logb 2 c₁⁻¹
  set L₃ := Real.logb 2 (pr * c₁ ^ 2)
  set H := max h₀ (17 + 2 * |L₁| + 2 * |L₂| + |L₃|) with hHd
  filter_upwards [hev, hev₁, hev₂, hX.ambient, hX.mass,
    (Real.tendsto_log_atTop.comp hX.scale).eventually_ge_atTop H,
    hX.scale.eventually_ge_atTop 3] with j hspa hmu₁ hmu₂ hAmb hmass hh hB3
  obtain ⟨n, Γ, hGC, hL, hU, hU', hN⟩ := hspa
  refine ⟨n, Γ, hGC, hU', ?_⟩
  have hA := hX.adm j
  have hhX : H ≤ (X j).h := hh
  have hh₀ : h₀ ≤ (X j).h := (le_max_left _ _).trans hhX
  have hhb : 17 + 2 * |L₁| + 2 * |L₂| + |L₃| ≤ (X j).h := (le_max_right _ _).trans hhX
  have hL₁ := le_abs_self L₁
  have hL₂ := le_abs_self L₂
  have hL₃ := neg_abs_le L₃
  have hL₁0 := abs_nonneg L₁
  have hL₂0 := abs_nonneg L₂
  have hL₃0 := abs_nonneg L₃
  have h12 : 12 ≤ (X j).h := by linarith
  have h17 : 17 ≤ (X j).h := by linarith
  have h0 : 0 ≤ (X j).h := by linarith
  have hsq : (X j).h ≤ (X j).h ^ 2 := by
    rw [pow_two]; exact le_mul_of_one_le_right h0 (by linarith)
  have h3 : L₁ + 16 * (X j).h ^ 2 ≤ (X j).h ^ 3 := by
    have := mul_le_mul_of_nonneg_right h17 (sq_nonneg (X j).h)
    rw [show (X j).h ^ 3 = (X j).h * (X j).h ^ 2 by ring]
    linarith
  have hl2 := Real.log_two_gt_d9
  have hlh : 0.6931471803 * (X j).h ≤ (X j).h * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hl2.le h0
    linarith
  have hAl : L₁ ≤ (X j).h * Real.log 2 := by linarith
  have hσl : L₂ ≤ (X j).h * Real.log 2 := by linarith
  have hpσ : (2 : ℝ) ^ (-(46 * (X j).h ^ 2)) ≤ pr * c₁ ^ 2 := by
    have hexp : -(46 * (X j).h ^ 2) ≤ L₃ := by linarith
    calc (2 : ℝ) ^ (-(46 * (X j).h ^ 2)) ≤ (2 : ℝ) ^ L₃ :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ = pr * c₁ ^ 2 := Real.rpow_logb two_pos (by norm_num) (by positivity)
  obtain ⟨hβ0, hβ8⟩ := sre_beta_le h12
  have hZ0 := hAmb.Z_pos.le
  have hFF0 : 0 ≤ (X j).FF := sre_FF_nonneg hA hZ0 hβ0.le
  have hD : 1 ≤ (X j).D := hAmb.D_ge
  have hKD : 0 ≤ 1 + K * (X j).D := by nlinarith
  have hFFs := FSData.FF_pieces hA hAmb
  -- the portion measures of both rejections, (44.15) [eq:FS14]
  have hM1 : (X j).brk (spatialReject_muI (X j) (spatialReject_sel1 (X j) a c₁ (4 * t₁))) ≤
      c₂ / 16 / k₁ * (X j).FF := by
    rw [show 4 * t₁ = θ₁ by rw [ht₁d]; ring]
    exact hmu₁
  have hM2 : (X j).brk (spatialReject_muI (X j)
      (spatialReject_sel2 (X j) a c₁ (c₁ / 3) (4 * t₂) η)) ≤ c₂ / 16 / k₅ * (X j).FF := by
    rw [show 4 * t₂ = θ₂ by rw [ht₂d]; ring]
    exact hmu₂
  -- the charge of the `η`-part, (44.8) [eq:FS7]
  obtain ⟨hΦm, M, hM⟩ := sre_Phi_good hA hβ0.le
  have gP : spatialProduct_good (X j) (spatialReject_Phi (X j)) :=
    ⟨hΦm, M, fun q z _ => by rw [abs_of_nonneg (hM q z).1]; exact (hM q z).2⟩
  have hPZ := sre_Phi_Z hA hAmb hβ0
  have hZav : 0 ≤ (X j).Zavg := (sre_brk_nonneg hZ0 fun q z _ => (hM q z).1).trans hPZ
  have gM1 := (sre_mu_good hA hAmb hβ0 hβ8 _ (sre_sel1_meas (X j) hA hβ0 hβ8 a c₁ (4 * t₁))).1
  have gM2 := (sre_mu_good hA hAmb hβ0 hβ8 _
    (sre_sel2_meas (X j) hA hβ0 hβ8 a c₁ (c₁ / 3) (4 * t₂) η)).1
  -- `Σ|Y'_{I,𝒦}|²` on the pieces, (44.13) [eq:FS12]
  have hYk : ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac)
      (spatialReject_Yk (X j).Bp) ≤ 2 * Cpe * (X j).FF := by
    have h1 : ∀ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac)
        (spatialReject_Yk (X j).Bp) ≤
          Cpe * (((X j).piece ac.1 ac.2).FF + (X j).Bp ^ (-(56 : ℝ))) := fun ac hac =>
      sre_Yk_piece (FSData.piece_admissible hA ac.1 ac.2) (FSData.piece_ambient hA hAmb hac)
        (hGC ac hac).2 ((hPE _ (FSData.piece_admissible hA ac.1 ac.2)
          (FSData.piece_ambient hA hAmb hac) hh₀ (n ac) (Γ ac) (hGC ac hac).1).1)
    refine (Finset.sum_le_sum h1).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [← hFFs]
    have hcard := FSData.pieceIdx_card hAmb
    have hsmall := sre_bp_small hB3
    have h56 : 0 ≤ Cpe * (X j).Bp ^ (-(56 : ℝ)) :=
      mul_nonneg hCpe.le (Real.rpow_nonneg (by linarith) _)
    have e1 := mul_le_mul_of_nonneg_right hcard h56
    have e2 := mul_le_mul_of_nonneg_left hsmall hCpe.le
    have e3 := mul_le_mul_of_nonneg_left hmass.1 hCpe.le
    linarith
  -- the near part after both rejections, for every `ε₃ > 0`
  have hε : ∀ ε₃ : ℝ, 0 < ε₃ →
      (∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac)
          (fun S G f => fsNear S (X j).Bp G f)) -
        (∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac)
          (fun S G f => fsRet S (X j).Bp c₁ t₁ t₂ G f)) - c₂ / 4 * (X j).FF ≤
        ε₃ * (C₁₈ * (1 + K * (X j).D) * (X j).FF / η) + 2 * Cg / pr * (X j).Zavg / ε₃ := by
    intro ε₃ hε₃
    have hsum := Finset.sum_le_sum fun ac (hac : ac ∈ (X j).pieceIdx) =>
      sre_piece_test hA hAmb hac (hGC ac hac).1 (hGC ac hac).2 h12 hc₁ hc₁1.le hpr h3 hAl hσl hpσ
        ht₁ ht₂ hη hε₁ hε₂ hε₃
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [← FSData.brk_pieces hA hAmb _ gM1, ← FSData.brk_pieces hA hAmb _ gP,
      ← FSData.brk_pieces hA hAmb _ gM2, ← hk₁d, ← hk₅d] at hsum
    have m1 := mul_le_mul_of_nonneg_left hM1 hk₁.le
    have m2 := mul_le_mul_of_nonneg_left hM2 hk₅.le
    have m3 := mul_le_mul_of_nonneg_left hYk
      (by positivity : (0 : ℝ) ≤ 2 / ε₁ + 1 / (ε₂ * t₁))
    have m4 := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ε₃ / η)
    have m5 := mul_le_mul_of_nonneg_left hPZ
      (by positivity : (0 : ℝ) ≤ 1 / ε₃ * (2 * Cg / pr))
    have e1 : k₁ * (c₂ / 16 / k₁ * (X j).FF) = c₂ / 16 * (X j).FF := by
      field_simp
    have e2 : k₅ * (c₂ / 16 / k₅ * (X j).FF) = c₂ / 16 * (X j).FF := by
      field_simp
    have e3 : (2 / ε₁ + 1 / (ε₂ * t₁)) * (2 * Cpe * (X j).FF) = c₂ / 8 * (X j).FF := by
      rw [← hk₂]; ring
    have e4 : ε₃ / η * (C₁₈ * (1 + K * (X j).D) * (X j).FF) =
        ε₃ * (C₁₈ * (1 + K * (X j).D) * (X j).FF / η) := by ring
    have e5 : 1 / ε₃ * (2 * Cg / pr) * (X j).Zavg = 2 * Cg / pr * (X j).Zavg / ε₃ := by ring
    rw [e1] at m1
    rw [e2] at m2
    rw [e3] at m3
    rw [e4] at m4
    rw [e5] at m5
    linarith
  have hfin := sre_sqrt (div_nonneg (mul_nonneg (mul_nonneg hC₁₈.le hKD) hFF0) hη.le)
    (mul_nonneg (by positivity) hZav) hε
  have e : 2 * Real.sqrt (C₁₈ * (1 + K * (X j).D) * (X j).FF / η *
      (2 * Cg / pr * (X j).Zavg)) = 2 * Real.sqrt (C₁₈ * (2 * Cg / pr) / η) *
        Real.sqrt ((1 + K * (X j).D) * (X j).FF * (X j).Zavg) := by
    rw [mul_assoc 2, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ C₁₈ * (2 * Cg / pr) / η)]
    congr 2
    ring
  rw [e] at hfin
  subst hc₂d
  have hM0 : 0 ≤ pr * c₁ ^ 2 * cm * (X j).FF := by positivity
  linarith

end FS7a2

end Anderson2D.Variation
