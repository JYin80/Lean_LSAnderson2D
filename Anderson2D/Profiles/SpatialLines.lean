module

public import Anderson2D.Profiles.SpatialGroups

/-!
# The lower and upper lines of (44.19) on the pieces

The commutator entries on a group, the test bracket of (44.19), the lower and upper sums and the
near sum, and on the pieces of the groups of Section 44.1.5 the lower line, the upper line in the
form `C(1 + K D)𝓕`, and the bound of the lower sum by the direct, remote and near terms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

open scoped Classical

/-- The entry `C'_{ij} = S_{ij}(X'_j − X'_i)` of the commutator `C' = [S, X']` of §44.1.6
[step:FS6] for the sphere data `f`; on a group, `U = C'_{I,J}`. -/
def fsCom {N : ℕ} (S : Matrix (Site N) (Site N) ℂ) (f : Site N → EuclideanSpace ℝ (Fin 5))
    (i j : Site N) : EuclideanSpace ℂ (Fin 5) :=
  S i j • (fsCplx f j - fsCplx f i)

/-- The bracket `[Σ_groups ψ(R) Φ]` of (44.19) [eq:FS18], with `Φ` a functional of the group
and of the sphere data, tested by `X'_{m,y}`. -/
def FSData.testBrk (Y : FSData) {n : ℕ} (Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N)
    (Φ : Matrix (Site Y.N) (Site Y.N) ℂ → FSGroup Y.N → (Site Y.N → EuclideanSpace ℝ (Fin 5)) →
      ℝ) : ℝ :=
  Y.brk fun q z => ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
    testAt Y.N Y.m Y.g q.2 (fun f => Φ (Y.S q.1) (Γ t q.1 z) f)

/-- `‖U‖²_HS = Σ_{i ∈ I, j ∈ J} |C'_{ij}|²`, the first line of (44.19) [eq:FS18]. -/
def fsLineL {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ G.I, ∑ j ∈ G.J, ‖fsCom S f i j‖ ^ 2

/-- `Σ_{i ∈ I, j ∈ J} |U_{ij}|²/h_{ij}`, the second line of (44.19) [eq:FS18]. -/
def fsLineU {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ G.I, ∑ j ∈ G.J, ‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j

/-- The near part `Σ_{i ∈ I, j ∈ J} Re⟨U_{ij}, Σ_{k ∈ 𝒦} B_{kj} Y'_{ik}⟩` of the test of
`C' = Y' + Y'B` against `U` (§44.1.6 [step:FS6]), `B = S − 1`,
`𝒦 = {k : r_{ko} ≤ 𝓑²⁰R}` as in (44.13) [eq:FS12]. -/
def fsNear {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (Bp : ℝ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ G.I, ∑ j ∈ G.J, (inner ℂ (fsCom S f i j)
    (∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N G.o‖ ≤ Bp ^ (20 : ℝ) * G.R),
      (S - 1) k j • testVar S (fsCplx f) i k)).re

/-! ### The kernel `G_{n,y}` of (42.13) [eq:SG5] on the continuous torus -/

section Kernel

private theorem sln_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem sln_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem sln_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem sln_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (sln_box_sub N)) (sln_cpt N).measure_lt_top

private theorem sln_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

private theorem sln_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (sln_intOn_bdd (sln_box_fin N) hψ hB) hu.continuousOn
    (sln_box_meas N) (sln_cpt N) (sln_box_sub N)

private theorem sln_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem sln_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := sln_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem sln_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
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
  exact continuous_parametric_integral_of_continuous hf (sln_cpt N)

private theorem sln_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact sln_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine sln_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 := by
      have := (sln_lam_cont N (s := 2 ^ (n + 1)) (by positivity)).comp
        (continuous_fst.fst.prodMk continuous_snd :
          Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.1.1, q.2))
      simpa only [Function.comp_def] using this
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have := ih.comp (continuous_snd.prodMk continuous_fst.snd :
        Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2))
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem sln_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (sln_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem sln_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (sln_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

/-- `P_n` has mass one in its first variable. -/
private theorem sln_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hc : Continuous (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
      (sln_lam_cont N hR).mul ((sln_kerP_cont1 N n z).comp continuous_snd)
    have hi : IntegrableOn (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) (torusBox N ×ˢ torusBox N) :=
      (hc.continuousOn.integrableOn_compact ((sln_cpt N).prod (sln_cpt N))).mono_set
        (Set.prod_mono (sln_box_sub N) (sln_box_sub N))
    rw [integral_integral_swap (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hi)]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem sln_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((sln_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `0 ≤ G_{n,y}(x) ≤ ‖g‖_∞`. -/
private theorem sln_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (sln_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (sln_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((sln_kerP_cont1 N n x).continuousOn.integrableOn_compact (sln_cpt N)).mono_set
        (sln_box_sub N)
    have hgb : ∀ z, |g (y - z)| ≤ C₀ / L ^ 2 := fun z => by
      rw [abs_of_nonneg (hg.nonneg _)]; exact hg.le _
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (sln_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) hgb (sln_kerP_cont1 N n x))
            (Integrable.const_mul hPi _) (sln_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (sln_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, sln_kerP_left, mul_one]

private theorem sln_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  sln_int1 N (ψ := fun x => gKer N n g y x)
    ((sln_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => by rw [abs_of_nonneg (sln_G_bound hg n y x).1]; exact (sln_G_bound hg n y x).2) hu

end Kernel

/-! ### The test `X'_{m,y}` of (42.13) [eq:SG5] -/

section Test

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem sln_test_cont (R : ℝ) (i : Site N) : Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := sln_chordVec_cont N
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
private theorem sln_cplx_cont (i : Site N) :
    Continuous fun f : Site N → EuclideanSpace ℝ (Fin 5) => fsCplx f i := by
  unfold fsCplx
  fun_prop

omit [NeZero N] in
/-- The complexified sphere data are continuous in the centre. -/
private theorem sln_F_cont (R : ℝ) (i : Site N) :
    Continuous fun x => fsCplx (sphereTest N R x) i :=
  (sln_cplx_cont i).comp (continuous_pi fun l => sln_test_cont R l)

private theorem sln_testVar_cont {X : Type*} [TopologicalSpace X] (S : Matrix (Site N) (Site N) ℂ)
    {F : X → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Continuous fun x => F x l)
    (i k : Site N) : Continuous fun x => testVar S (F x) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

private theorem sln_testVar_meas {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ a b, Measurable fun p => S p a b)
    {F : α → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Measurable fun p => F p l)
    (i k : Site N) : Measurable fun p => testVar (S p) (F p) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

private theorem sln_tA_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (hΦ : ∀ f, 0 ≤ Φ f) : 0 ≤ testAt N n g y Φ :=
  setIntegral_nonneg (sln_box_meas N) fun x _ => mul_nonneg (sln_G_bound hg n y x).1 (hΦ _)

private theorem sln_tA_const_mul (n : ℕ) (y : ℝ × ℝ) (c : ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) :
    testAt N n g y (fun f => c * Φ f) = c * testAt N n g y Φ := by
  unfold testAt
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem sln_tA_sum (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {α : Type*}
    (s : Finset α) (Φ : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hc : ∀ a ∈ s, Continuous fun x => Φ a (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => ∑ a ∈ s, Φ a f) = ∑ a ∈ s, testAt N n g y (Φ a) := by
  unfold testAt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun a ha => sln_G_int hg n y (hc a ha)

private theorem sln_tA_add (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => Φ f + Ψ f) = testAt N n g y Φ + testAt N n g y Ψ := by
  unfold testAt
  simp_rw [mul_add]
  exact integral_add (sln_G_int hg n y hΦ) (sln_G_int hg n y hΨ)

private theorem sln_tA_mono (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) (h : ∀ f, Φ f ≤ Ψ f) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  unfold testAt
  exact integral_mono (sln_G_int hg n y hΦ) (sln_G_int hg n y hΨ)
    fun x => mul_le_mul_of_nonneg_left (h _) (sln_G_bound hg n y x).1

/-- `|X'(Φ)| ≤ ‖g‖_∞ |box| B` for `|Φ| ≤ B` on the sphere data. -/
private theorem sln_tA_bd (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {B : ℝ}
    (hB : ∀ x, |Φ (sphereTest N (2 ^ n) x)| ≤ B) :
    |testAt N n g y Φ| ≤ C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGM : 0 ≤ C₀ / L ^ 2 := (sln_G_bound hg n y 0).1.trans (sln_G_bound hg n y 0).2
  unfold testAt
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C₀ / L ^ 2 * B) (sln_box_fin N)
    fun x _ => ?_).trans (le_of_eq (by ring))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sln_G_bound hg n y x).1]
  exact mul_le_mul (sln_G_bound hg n y x).2 (hB x) (abs_nonneg _) hGM

/-- The test of a functional measurable in the parameter and the sphere data is measurable. -/
private theorem sln_tA_meas (hg : TorusDensity N C₀ L g) (n : ℕ) {α : Type*}
    [MeasurableSpace α] {y : α → ℝ × ℝ} (hy : Measurable y)
    {F : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hF : Measurable fun v : α × (ℝ × ℝ) => F v.1 (sphereTest N (2 ^ n) v.2)) :
    Measurable fun a => testAt N n g (y a) (F a) := by
  have hH : Measurable fun w : α × (ℝ × ℝ) => gKer N n g (y w.1) w.2 *
      F w.1 (sphereTest N (2 ^ n) w.2) :=
    ((sln_G_meas hg n).comp ((hy.comp measurable_fst).prodMk measurable_snd)).mul hF
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

end Test

/-! ### Matrix entries, §44.1.1 [step:FS1] -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem sln_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem sln_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem sln_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem sln_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => sln_W_nonneg S i k

private theorem sln_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ Fintype.card ι * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => sln_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

private theorem sln_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (fun l _ => sln_W_nonneg S i l) (Finset.mem_univ k)

private theorem sln_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (sln_W_nonneg S i k) (sln_alpha_nonneg S i)

private theorem sln_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

private theorem sln_P_le_one (S : Matrix ι ι ℂ) (i k : ι) : scatP S i k ≤ 1 :=
  div_le_one_of_le₀ (sln_W_le_alpha S i k) (sln_alpha_nonneg S i)

/-- `W_{ik} = α_i P_{ik}`. -/
private theorem sln_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sln_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

omit [Fintype ι] in
private theorem sln_S_sq (S : Matrix ι ι ℂ) {k l : ι} (h : k ≠ l) : ‖S k l‖ ^ 2 = scatW S k l := by
  rw [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]

private theorem sln_wQ_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k := by
  unfold wQ wAlpha
  exact div_nonneg (sln_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
    sln_W_nonneg S i l) (Finset.sum_nonneg fun l _ => sln_W_nonneg S k l))

private theorem sln_wH_bd (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ wH (scatW S) i k ∧ wH (scatW S) i k ≤ 1 := by
  have hq := sln_wQ_nonneg S i k
  unfold wH
  exact ⟨div_nonneg hq (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- `W_{ij}/h_{ij} ≤ W_{ij} + α_iα_j` (equality when `W_{ij} > 0`). -/
private theorem sln_W_div_h (S : Matrix ι ι ℂ) (i j : ι) :
    scatW S i j / wH (scatW S) i j ≤ scatW S i j + scatAlpha S i * scatAlpha S j := by
  have hW := sln_W_nonneg S i j
  have hai := sln_alpha_nonneg S i
  have haj := sln_alpha_nonneg S j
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
private theorem sln_S_zero {S : Matrix ι ι ℂ} (hT : Sᵀ = S) {i j : ι} (hij : i ≠ j)
    (hh : wH (scatW S) i j = 0) : ‖S i j‖ ^ 2 = 0 := by
  rw [sln_S_sq S hij]
  have hA : wAlpha (scatW S) = scatAlpha S := rfl
  have hq0 := sln_wQ_nonneg S i j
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
    · exact le_antisymm (h' ▸ sln_W_le_alpha S i j) (sln_W_nonneg S i j)
    · rw [sln_W_symm hT]
      exact le_antisymm (h' ▸ sln_W_le_alpha S j i) (sln_W_nonneg S j i)

/-- Parseval for the rows of a unitary matrix: `Σ_i ‖Σ_j S_{ij} v_j‖² = Σ_j ‖v_j‖²`. -/
private theorem sln_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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

end Entries

/-! ### The entries `C'_{ij}` and the sphere data -/

section Com

variable {N : ℕ}

private theorem sln_cplx_sub (f : Site N → EuclideanSpace ℝ (Fin 5)) (a b : Site N) :
    ‖fsCplx f a - fsCplx f b‖ ^ 2 = ‖f a - f b‖ ^ 2 := by
  simp only [fsCplx, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem sln_cplx_norm (f : Site N → EuclideanSpace ℝ (Fin 5)) (a : Site N) :
    ‖fsCplx f a‖ = ‖f a‖ := by
  have h : ‖fsCplx f a‖ ^ 2 = ‖f a‖ ^ 2 := by
    simp only [fsCplx, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `|C'_{ij}|² = |S_{ij}|² ‖f_i − f_j‖²`. -/
private theorem sln_com_sq (S : Matrix (Site N) (Site N) ℂ) (f : Site N → EuclideanSpace ℝ (Fin 5))
    (i j : Site N) : ‖fsCom S f i j‖ ^ 2 = ‖S i j‖ ^ 2 * ‖f i - f j‖ ^ 2 := by
  rw [fsCom, norm_smul, mul_pow, sln_cplx_sub, norm_sub_rev]

end Com

/-! ### The bracket of §44.1.1 [step:FS1] -/

section Bracket

variable {X : FSData}

/-- Interval integrability in the offset and integrability of the offset integral. -/
private theorem sln_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧ Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sln_box_fin _).ne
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
      sln_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

/-- Monotonicity of the bracket against a good integrand, from below by `0`. -/
private theorem sln_brk_mono0 (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hii, hHi⟩ := sln_good_int hA hZ hΨ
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

private theorem sln_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := sln_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := sln_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  rw [← mul_add, ← integral_add I1.integrableOn I2.integrableOn]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => intervalIntegral.integral_add (i1 q) (i2 q))

private theorem sln_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem sln_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  exact ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem sln_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) : spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

private theorem sln_brk_nonneg (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z) : 0 ≤ X.brk Φ := by
  unfold FSData.brk FSData.avg
  refine mul_nonneg (by positivity) (integral_nonneg fun q => ?_)
  exact intervalIntegral.integral_nonneg hZ fun z hz => h q z hz

private theorem sln_brk_zero (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → Φ q z = 0) : X.brk Φ = 0 := by
  unfold FSData.brk FSData.avg
  have : ∀ q, ∫ z in (0 : ℝ)..X.Z, Φ q z = 0 := fun q => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun z hz => h q z
      (by rwa [Set.uIcc_of_le hZ] at hz)]
    simp
  simp [this]

/-- The slices are measurable. -/
private theorem sln_slice_meas (hA : X.Admissible) (a : ℤ) : MeasurableSet (X.sliceSet a) := by
  have hb : Measurable fun p : X.Ω × ℝ => X.b₀ p.2 := hA.b₀_meas.comp measurable_snd
  exact (measurableSet_le measurable_const hb).inter (measurableSet_lt hb measurable_const)

/-- Two integrands that agree on `σ_a` and on the offsets of the piece have the same bracket on
the piece. -/
private theorem sln_piece_congr (hA : X.Admissible) (a : ℤ) (c : ℕ)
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
  refine setIntegral_congr_fun (hA.ev_meas.inter ((sln_slice_meas hA a).prod
    MeasurableSet.univ)) fun q hq => ?_
  exact intervalIntegral.integral_congr fun z hz => h q (Set.mem_prod.1 hq.2).1 z hz

end Bracket

/-! ### The two lines of (44.19) [eq:FS18] on one group -/

section Lines

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

/-- The test of `Σ_{i ∈ I, j ∈ J} c_{ij} ‖f_i − f_j‖²`. -/
private theorem sln_tA_pairs (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    (I J : Finset (Site N)) (c : Site N → Site N → ℝ) :
    testAt N n g y (fun f => ∑ i ∈ I, ∑ j ∈ J, c i j * ‖f i - f j‖ ^ 2) =
      ∑ i ∈ I, ∑ j ∈ J, c i j * testAt N n g y (fun f => ‖f i - f j‖ ^ 2) := by
  have hc : ∀ i j : Site N, Continuous fun x =>
      ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x j‖ ^ 2 := fun i j =>
    ((sln_test_cont _ i).sub (sln_test_cont _ j)).norm.pow 2
  rw [sln_tA_sum hg n y I _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (hc i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sln_tA_sum hg n y J _ fun j _ => continuous_const.mul (hc i j)]
  exact Finset.sum_congr rfl fun j _ => sln_tA_const_mul n y _ _

/-- The chord comparison for `r_{ij} ≤ R_m`: `r²G_j/4 ≤ X'(‖f_i − f_j‖²) ≤ 4r²G_j`. -/
private theorem sln_tau_bd {m : ℕ} (hg : TorusDensity N C₀ L g) (hm : (2 : ℝ) ^ m ≤ N)
    (y : ℝ × ℝ) {i j : Site N} (hr : ‖siteVec N i - siteVec N j‖ ≤ 2 ^ m) :
    ‖siteVec N i - siteVec N j‖ ^ 2 * gKer N (m + 1) g y (siteEmb j) / 4 ≤
        testAt N m g y (fun f => ‖f i - f j‖ ^ 2) ∧
      testAt N m g y (fun f => ‖f i - f j‖ ^ 2) ≤
        4 * (‖siteVec N i - siteVec N j‖ ^ 2 * gKer N (m + 1) g y (siteEmb j)) := by
  obtain ⟨h1, h2⟩ := testAt_chord hg hm y i j
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  have hq : ‖siteVec N i - siteVec N j‖ / 2 ^ m ≤ 1 := (div_le_one hR).2 hr
  have hq0 : 0 ≤ ‖siteVec N i - siteVec N j‖ / 2 ^ m := by positivity
  have h4 : (1 + ‖siteVec N i - siteVec N j‖ / 2 ^ m) ^ 2 ≤ 4 := by nlinarith
  have hG := (sln_G_bound hg (m + 1) y (siteEmb j)).1
  have hτ : 0 ≤ testAt N m g y (fun f => ‖f i - f j‖ ^ 2) :=
    sln_tA_nonneg hg m y fun _ => sq_nonneg _
  have hP : 0 ≤ ‖siteVec N i - siteVec N j‖ ^ 2 * gKer N (m + 1) g y (siteEmb j) := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h4 hτ]
  · nlinarith [mul_le_mul_of_nonneg_right h4 hP]

/-- The lower line on one group: `(p c₁²/4) Σ_{j ∈ J} G_j R² α_j ≤ X'(‖U‖²_HS)`. -/
private theorem sln_grp_low {m : ℕ} (hg : TorusDensity N C₀ L g) (hm : (2 : ℝ) ^ m ≤ N)
    (y : ℝ × ℝ) {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) {I J : Finset (Site N)}
    {R c₁ pr : ℝ} (hR : 0 ≤ R) (hc₁ : 0 < c₁)
    (hr : ∀ i ∈ I, ∀ j ∈ J, i ≠ j ∧ c₁ * R ≤ ‖siteVec N i - siteVec N j‖ ∧
      ‖siteVec N i - siteVec N j‖ ≤ 2 ^ m)
    (hp : ∀ j ∈ J, pr ≤ ∑ i ∈ I.filter (fun i => wH (scatW S) j i ≤ 1 / 2), scatP S j i) :
    pr * c₁ ^ 2 / 4 * ∑ j ∈ J, gKer N (m + 1) g y (siteEmb j) * R ^ 2 * scatAlpha S j ≤
      testAt N m g y (fun f => ∑ i ∈ I, ∑ j ∈ J, ‖fsCom S f i j‖ ^ 2) := by
  have e : (fun f : Site N → EuclideanSpace ℝ (Fin 5) => ∑ i ∈ I, ∑ j ∈ J, ‖fsCom S f i j‖ ^ 2) =
      fun f => ∑ i ∈ I, ∑ j ∈ J, ‖S i j‖ ^ 2 * ‖f i - f j‖ ^ 2 := by
    funext f; simp only [sln_com_sq]
  rw [e, sln_tA_pairs hg m y I J, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hG := (sln_G_bound hg (m + 1) y (siteEmb j)).1
  have hterm : ∀ i ∈ I, scatW S j i * (c₁ ^ 2 * R ^ 2 * gKer N (m + 1) g y (siteEmb j) / 4) ≤
      ‖S i j‖ ^ 2 * testAt N m g y (fun f => ‖f i - f j‖ ^ 2) := by
    intro i hi
    obtain ⟨hij, hlo, hup⟩ := hr i hi j hj
    rw [sln_S_sq S hij, sln_W_symm hT]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (sln_tau_bd hg hm y hup).1) (sln_W_nonneg _ _ _)
    have h0 : 0 ≤ c₁ * R := mul_nonneg hc₁.le hR
    have := pow_le_pow_left₀ h0 hlo 2
    have h1 : c₁ ^ 2 * R ^ 2 = (c₁ * R) ^ 2 := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hG) (by norm_num)
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [← Finset.sum_mul]
  have hsum : pr * scatAlpha S j ≤ ∑ i ∈ I, scatW S j i := by
    calc pr * scatAlpha S j ≤ (∑ i ∈ I.filter (fun i => wH (scatW S) j i ≤ 1 / 2), scatP S j i) *
          scatAlpha S j := mul_le_mul_of_nonneg_right (hp j hj) (sln_alpha_nonneg _ _)
      _ = ∑ i ∈ I.filter (fun i => wH (scatW S) j i ≤ 1 / 2), scatW S j i := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [sln_W_eq S j i]; ring
      _ ≤ ∑ i ∈ I, scatW S j i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => sln_W_nonneg _ _ _
  have hX : 0 ≤ c₁ ^ 2 * R ^ 2 * gKer N (m + 1) g y (siteEmb j) / 4 :=
    div_nonneg (mul_nonneg (by positivity) hG) (by norm_num)
  calc pr * c₁ ^ 2 / 4 * (gKer N (m + 1) g y (siteEmb j) * R ^ 2 * scatAlpha S j)
      = pr * scatAlpha S j * (c₁ ^ 2 * R ^ 2 * gKer N (m + 1) g y (siteEmb j) / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hX

/-- The upper lines on one group: `X'(Σ|U_{ij}|²/h_{ij}) ≤ (16R²/c₁²) Σ_j G_j(α_j + α_jΣ_Iα_i)` and
`X'(‖U‖²_HS) ≤ (16R²/c₁²) Σ_j G_j α_j`. -/
private theorem sln_grp_up {m : ℕ} (hg : TorusDensity N C₀ L g) (hm : (2 : ℝ) ^ m ≤ N)
    (y : ℝ × ℝ) {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) {I J : Finset (Site N)}
    {R c₁ : ℝ} (hc₁ : 0 < c₁)
    (hr : ∀ i ∈ I, ∀ j ∈ J, i ≠ j ∧ ‖siteVec N i - siteVec N j‖ ≤ 2 * R / c₁)
    (hRm : 2 * R / c₁ ≤ 2 ^ m) :
    testAt N m g y (fun f => ∑ i ∈ I, ∑ j ∈ J, ‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) ≤
        16 * R ^ 2 / c₁ ^ 2 * ∑ j ∈ J, gKer N (m + 1) g y (siteEmb j) *
          (scatAlpha S j + scatAlpha S j * ∑ i ∈ I, scatAlpha S i) ∧
      testAt N m g y (fun f => ∑ i ∈ I, ∑ j ∈ J, ‖fsCom S f i j‖ ^ 2) ≤
        16 * R ^ 2 / c₁ ^ 2 * ∑ j ∈ J, gKer N (m + 1) g y (siteEmb j) * scatAlpha S j := by
  have e1 : (fun f : Site N → EuclideanSpace ℝ (Fin 5) =>
      ∑ i ∈ I, ∑ j ∈ J, ‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) =
      fun f => ∑ i ∈ I, ∑ j ∈ J, ‖S i j‖ ^ 2 / wH (scatW S) i j * ‖f i - f j‖ ^ 2 := by
    funext f
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sln_com_sq]
    ring
  have e2 : (fun f : Site N → EuclideanSpace ℝ (Fin 5) => ∑ i ∈ I, ∑ j ∈ J, ‖fsCom S f i j‖ ^ 2) =
      fun f => ∑ i ∈ I, ∑ j ∈ J, ‖S i j‖ ^ 2 * ‖f i - f j‖ ^ 2 := by
    funext f; simp only [sln_com_sq]
  have hτ : ∀ i ∈ I, ∀ j ∈ J, testAt N m g y (fun f => ‖f i - f j‖ ^ 2) ≤
      16 * R ^ 2 / c₁ ^ 2 * gKer N (m + 1) g y (siteEmb j) := by
    intro i hi j hj
    obtain ⟨-, hup⟩ := hr i hi j hj
    have h0 : 0 ≤ ‖siteVec N i - siteVec N j‖ := norm_nonneg _
    have hG := (sln_G_bound hg (m + 1) y (siteEmb j)).1
    refine (sln_tau_bd hg hm y (hup.trans hRm)).2.trans ?_
    have h2 := pow_le_pow_left₀ h0 hup 2
    have e : 16 * R ^ 2 / c₁ ^ 2 = 4 * (2 * R / c₁) ^ 2 := by field_simp; ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hG) (by norm_num)
  have hτ0 : ∀ i j, 0 ≤ testAt N m g y (fun f => ‖f i - f j‖ ^ 2) := fun i j =>
    sln_tA_nonneg hg m y fun _ => sq_nonneg _
  have hK : 0 ≤ 16 * R ^ 2 / c₁ ^ 2 := by positivity
  have hWI : ∀ j, ∑ i ∈ I, scatW S i j ≤ scatAlpha S j := fun j => by
    simp_rw [sln_W_symm hT _ j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => sln_W_nonneg _ _ _
  constructor
  · rw [e1, sln_tA_pairs hg m y I J, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hG := (sln_G_bound hg (m + 1) y (siteEmb j)).1
    calc ∑ i ∈ I, ‖S i j‖ ^ 2 / wH (scatW S) i j * testAt N m g y (fun f => ‖f i - f j‖ ^ 2)
        ≤ ∑ i ∈ I, (scatW S i j + scatAlpha S i * scatAlpha S j) *
            (16 * R ^ 2 / c₁ ^ 2 * gKer N (m + 1) g y (siteEmb j)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [sln_S_sq S (hr i hi j hj).1]
          exact mul_le_mul (sln_W_div_h S i j) (hτ i hi j hj) (hτ0 i j)
            (add_nonneg (sln_W_nonneg _ _ _) (mul_nonneg (sln_alpha_nonneg _ _)
              (sln_alpha_nonneg _ _)))
      _ = 16 * R ^ 2 / c₁ ^ 2 * (gKer N (m + 1) g y (siteEmb j) *
            ((∑ i ∈ I, scatW S i j) + scatAlpha S j * ∑ i ∈ I, scatAlpha S i)) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum (s := I)]
          simp_rw [mul_comm (scatAlpha S j)]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hG) hK
          linarith [hWI j]
  · rw [e2, sln_tA_pairs hg m y I J, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hG := (sln_G_bound hg (m + 1) y (siteEmb j)).1
    calc ∑ i ∈ I, ‖S i j‖ ^ 2 * testAt N m g y (fun f => ‖f i - f j‖ ^ 2)
        ≤ ∑ i ∈ I, scatW S i j * (16 * R ^ 2 / c₁ ^ 2 * gKer N (m + 1) g y (siteEmb j)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [sln_S_sq S (hr i hi j hj).1]
          exact mul_le_mul_of_nonneg_left (hτ i hi j hj) (sln_W_nonneg _ _ _)
      _ = 16 * R ^ 2 / c₁ ^ 2 * (gKer N (m + 1) g y (siteEmb j) * ∑ i ∈ I, scatW S i j) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWI j) hG) hK

end Lines

/-! ### The fibre bound (44.12) [eq:FS11] -/

section Fibre

/-- `1 + b²/R² ≤ (1 + D/R)² (1 + a²/R²)` for `b ≤ a + D`, squared and inverted. -/
private theorem sln_ratio {R a b D : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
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
private theorem sln_lam_harnack (N : ℕ) {R : ℝ} (hR : 0 < R) (w : ℝ × ℝ) (i k : Site N) :
    sphereLam N R w (siteEmb i) ≤
      (1 + ‖siteVec N i - siteVec N k‖ / R) ^ 4 * sphereLam N R w (siteEmb k) := by
  unfold sphereLam lamRaw
  have hab : ‖chordVec N w - siteVec N k‖ ≤
      ‖chordVec N w - siteVec N i‖ + ‖siteVec N i - siteVec N k‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h := sln_ratio hR (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hab
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

variable {N : ℕ} [NeZero N]

/-- `‖f_u − f_o‖² ≤ 4r²λ(x, o)` for `r_{uo} ≤ r ≤ R_m`, from (42.2). -/
private theorem sln_sph_sq {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (x : ℝ × ℝ) {u o : Site N} {r : ℝ}
    (hr : ‖siteVec N u - siteVec N o‖ ≤ r) (hrm : r ≤ 2 ^ m) :
    ‖sphereTest N (2 ^ m) x u - sphereTest N (2 ^ m) x o‖ ^ 2 ≤
      4 * r ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) := by
  obtain ⟨Cs, -, hid⟩ := sphere_identities
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  rw [(hid N (2 ^ m) hR1 hm x u o).1]
  set D := ‖siteVec N u - siteVec N o‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hlu := sln_lam_harnack N hR x u o
  rw [← hD] at hlu
  have hlo := (sphereLam_pos N hR x (siteEmb o)).le
  have hq0 : 0 ≤ D / 2 ^ m := div_nonneg hD0 hR.le
  have hq : D / 2 ^ m ≤ 1 := (div_le_one hR).2 (hr.trans hrm)
  have hT : (1 + D / 2 ^ m) ^ 2 ≤ 4 := by nlinarith
  have hs : Real.sqrt (sphereLam N (2 ^ m) x (siteEmb u) * sphereLam N (2 ^ m) x (siteEmb o)) ≤
      (1 + D / 2 ^ m) ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + D / 2 ^ m) ^ 2 *
      sphereLam N (2 ^ m) x (siteEmb o))]
    refine Real.sqrt_le_sqrt ?_
    calc sphereLam N (2 ^ m) x (siteEmb u) * sphereLam N (2 ^ m) x (siteEmb o)
        ≤ (1 + D / 2 ^ m) ^ 4 * sphereLam N (2 ^ m) x (siteEmb o) *
            sphereLam N (2 ^ m) x (siteEmb o) := mul_le_mul_of_nonneg_right hlu hlo
      _ = ((1 + D / 2 ^ m) ^ 2 * sphereLam N (2 ^ m) x (siteEmb o)) ^ 2 := by ring
  have hD2 : D ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hD0 hr 2
  calc D ^ 2 * Real.sqrt (sphereLam N (2 ^ m) x (siteEmb u) *
        sphereLam N (2 ^ m) x (siteEmb o))
      ≤ r ^ 2 * ((1 + D / 2 ^ m) ^ 2 * sphereLam N (2 ^ m) x (siteEmb o)) :=
        mul_le_mul hD2 hs (Real.sqrt_nonneg _) (sq_nonneg r)
    _ ≤ r ^ 2 * (4 * sphereLam N (2 ^ m) x (siteEmb o)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hlo) (sq_nonneg r)
    _ = 4 * r ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) := by ring

/-- Bessel for the rows `I` and columns `J` of a unitary matrix. -/
private theorem sln_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (I J : Finset (Site N))
    (a : Site N → H) : ∑ i ∈ I, ‖∑ j ∈ J, S i j • a j‖ ^ 2 ≤ ∑ j ∈ J, ‖a j‖ ^ 2 := by
  set v : Site N → H := fun j => if j ∈ J then a j else 0 with hv
  have e : ∀ i, ∑ j ∈ J, S i j • a j = ∑ j, S i j • v j := fun i => by
    simp only [hv, smul_ite, smul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ j, ‖v j‖ ^ 2 = ∑ j ∈ J, ‖a j‖ ^ 2 := by
    simp only [hv, apply_ite (fun w : H => ‖w‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [e]
  calc ∑ i ∈ I, ‖∑ j, S i j • v j‖ ^ 2 ≤ ∑ i, ‖∑ j, S i j • v j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => sq_nonneg _
    _ = ∑ j, ‖v j‖ ^ 2 := sln_parseval hS v
    _ = ∑ j ∈ J, ‖a j‖ ^ 2 := e2

/-- (44.12) [eq:FS11] for the entries `U = C'_{I,J}` of a group whose rows and columns lie within
`r ≤ R_m` of the cell point `o`: `Σ_{i ∈ I} |Σ_{j ∈ J} c_j U_{ij}|² ≤ 16 r² λ(x, o) Σ_j |c_j|²`. -/
theorem spatialLines_fibre {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (x : ℝ × ℝ) {I J : Finset (Site N)} {o : Site N} {r : ℝ}
    (hd : ∀ u ∈ I ∪ J, ‖siteVec N u - siteVec N o‖ ≤ r) (hrm : r ≤ 2 ^ m) (c : Site N → ℂ) :
    ∑ i ∈ I, ‖∑ j ∈ J, c j • fsCom S (sphereTest N (2 ^ m) x) i j‖ ^ 2 ≤
      16 * r ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) * ∑ j ∈ J, ‖c j‖ ^ 2 := by
  set F := fsCplx (sphereTest N (2 ^ m) x) with hF
  set d : Site N → EuclideanSpace ℂ (Fin 5) := fun u => F u - F o with hdd
  set M := 4 * r ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) with hM
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  have hM0 : 0 ≤ M := by
    have := (sphereLam_pos N hR x (siteEmb o)).le
    positivity
  have hd2 : ∀ u ∈ I ∪ J, ‖d u‖ ^ 2 ≤ M := fun u hu => by
    simp only [hdd, hF]
    rw [sln_cplx_sub]
    exact sln_sph_sq hm x (hd u hu) hrm
  have hsplit : ∀ i, ∑ j ∈ J, c j • fsCom S (sphereTest N (2 ^ m) x) i j =
      (∑ j ∈ J, S i j • (c j • d j)) - (∑ j ∈ J, S i j • c j) • d i := by
    intro i
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [fsCom, hdd, hF, smul_eq_mul]
    module
  have hA : ∑ i ∈ I, ‖∑ j ∈ J, S i j • (c j • d j)‖ ^ 2 ≤ M * ∑ j ∈ J, ‖c j‖ ^ 2 := by
    refine (sln_bessel hS I J _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_smul, mul_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hd2 j (Finset.mem_union_right _ hj)) (sq_nonneg _)
  have hB : ∑ i ∈ I, ‖(∑ j ∈ J, S i j • c j) • d i‖ ^ 2 ≤ M * ∑ j ∈ J, ‖c j‖ ^ 2 := by
    calc ∑ i ∈ I, ‖(∑ j ∈ J, S i j • c j) • d i‖ ^ 2
        ≤ ∑ i ∈ I, M * ‖∑ j ∈ J, S i j • c j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_smul, mul_pow, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hd2 i (Finset.mem_union_left _ hi)) (sq_nonneg _)
      _ = M * ∑ i ∈ I, ‖∑ j ∈ J, S i j • c j‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ M * ∑ j ∈ J, ‖c j‖ ^ 2 := mul_le_mul_of_nonneg_left (sln_bessel hS I J c) hM0
  have h2 : ∀ a b : EuclideanSpace ℂ (Fin 5), ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
    fun a b => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  calc ∑ i ∈ I, ‖∑ j ∈ J, c j • fsCom S (sphereTest N (2 ^ m) x) i j‖ ^ 2
      ≤ ∑ i ∈ I, (2 * ‖∑ j ∈ J, S i j • (c j • d j)‖ ^ 2 +
          2 * ‖(∑ j ∈ J, S i j • c j) • d i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => by rw [hsplit]; exact h2 _ _
    _ = 2 * (∑ i ∈ I, ‖∑ j ∈ J, S i j • (c j • d j)‖ ^ 2) +
          2 * ∑ i ∈ I, ‖(∑ j ∈ J, S i j • c j) • d i‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (M * ∑ j ∈ J, ‖c j‖ ^ 2) + 2 * (M * ∑ j ∈ J, ‖c j‖ ^ 2) := by linarith
    _ = 16 * r ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) * ∑ j ∈ J, ‖c j‖ ^ 2 := by
        rw [hM]; ring

end Fibre

/-! ### The test of `C' = Y' + Y'B` against `U`, §44.1.6 [step:FS6] -/

section Split

variable {N : ℕ} [NeZero N]

/-- The remote part `Σ_{i ∈ I, j ∈ J} Re⟨U_{ij}, Σ_{k ∉ 𝒦} B_{kj} Y'_{ik}⟩`, `B = S − 1`,
`𝒦 = {k : r_{ko} ≤ 𝓑²⁰R}` as in (44.13) [eq:FS12]. -/
def spatialLines_rem (S : Matrix (Site N) (Site N) ℂ) (Bp : ℝ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ G.I, ∑ j ∈ G.J, (inner ℂ (fsCom S f i j)
    (∑ k ∈ Finset.univ.filter (fun k => Bp ^ (20 : ℝ) * G.R < ‖siteVec N k - siteVec N G.o‖),
      (S - 1) k j • testVar S (fsCplx f) i k)).re

/-- The charge sum `Σ_{i ∈ I, j ∈ J} h_{ij} |Y'_{ij}|²` of the direct term. -/
def spatialLines_chY (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i ∈ G.I, ∑ j ∈ G.J, wH (scatW S) i j * vecYsq S f i j

private theorem sln_amgm {a b ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    a * b ≤ θ / 2 * (a ^ 2 / ρ) + 1 / (2 * θ) * (ρ * b ^ 2) := by
  have h : θ / 2 * (a ^ 2 / ρ) + 1 / (2 * θ) * (ρ * b ^ 2) - a * b =
      (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by
    field_simp
    ring
  have : 0 ≤ (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by positivity
  linarith

/-- For separated `I, J`: `‖U‖²_HS ≤ (ε/2) Σ|U_{ij}|²/h_{ij} + (1/(2ε)) Σ h_{ij}|Y'_{ij}|²` plus
the near and remote parts, from `C' = Y' + Y'B`. -/
private theorem sln_split_pt {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hT : Sᵀ = S) (Bp : ℝ) (G : FSGroup N) (hIJ : ∀ i ∈ G.I, ∀ j ∈ G.J, i ≠ j)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) {ε : ℝ} (hε : 0 < ε) :
    fsLineL S G f ≤ ε / 2 * fsLineU S G f + 1 / (2 * ε) * spatialLines_chY S G f + fsNear S Bp G f +
      spatialLines_rem S Bp G f := by
  have hfil : Finset.univ.filter (fun k => ¬ (‖siteVec N k - siteVec N G.o‖ ≤
      Bp ^ (20 : ℝ) * G.R)) = Finset.univ.filter (fun k => Bp ^ (20 : ℝ) * G.R <
      ‖siteVec N k - siteVec N G.o‖) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hpt : ∀ i ∈ G.I, ∀ j ∈ G.J, ‖fsCom S f i j‖ ^ 2 ≤
      ε / 2 * (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) +
        1 / (2 * ε) * (wH (scatW S) i j * vecYsq S f i j) +
      (inner ℂ (fsCom S f i j)
        (∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N G.o‖ ≤
          Bp ^ (20 : ℝ) * G.R), (S - 1) k j • testVar S (fsCplx f) i k)).re +
      (inner ℂ (fsCom S f i j)
        (∑ k ∈ Finset.univ.filter (fun k => Bp ^ (20 : ℝ) * G.R <
          ‖siteVec N k - siteVec N G.o‖), (S - 1) k j • testVar S (fsCplx f) i k)).re := by
    intro i hi j hj
    have hU : fsCom S f i j = testVar S (fsCplx f) i j +
        ((∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N G.o‖ ≤
          Bp ^ (20 : ℝ) * G.R), (S - 1) k j • testVar S (fsCplx f) i k) +
        ∑ k ∈ Finset.univ.filter (fun k => Bp ^ (20 : ℝ) * G.R <
          ‖siteVec N k - siteVec N G.o‖), (S - 1) k j • testVar S (fsCplx f) i k) := by
      rw [← hfil, Finset.sum_filter_add_sum_filter_not]
      exact testVar_comm hS (fsCplx f) i j
    have hn : ‖fsCom S f i j‖ ^ 2 = (inner ℂ (fsCom S f i j) (testVar S (fsCplx f) i j)).re +
        ((inner ℂ (fsCom S f i j)
        (∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N G.o‖ ≤
          Bp ^ (20 : ℝ) * G.R), (S - 1) k j • testVar S (fsCplx f) i k)).re +
      (inner ℂ (fsCom S f i j)
        (∑ k ∈ Finset.univ.filter (fun k => Bp ^ (20 : ℝ) * G.R <
          ‖siteVec N k - siteVec N G.o‖), (S - 1) k j • testVar S (fsCplx f) i k)).re) := by
      rw [← Complex.add_re, ← Complex.add_re, ← inner_add_right, ← inner_add_right, ← hU]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (fsCom S f i j)).symm
    have hdir : (inner ℂ (fsCom S f i j) (testVar S (fsCplx f) i j)).re ≤
        ε / 2 * (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) +
          1 / (2 * ε) * (wH (scatW S) i j * vecYsq S f i j) := by
      rcases (sln_wH_bd S i j).1.eq_or_lt with h0 | h0
      · have hU0 : ‖fsCom S f i j‖ ^ 2 = 0 := by
          rw [sln_com_sq, sln_S_zero hT (hIJ i hi j hj) h0.symm, zero_mul]
        have hU0' : fsCom S f i j = 0 := by
          rwa [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hU0
        rw [hU0', inner_zero_left, Complex.zero_re, ← h0]
        simp
      · rw [← testVar_norm_sq]
        exact (re_inner_le_norm (𝕜 := ℂ) (fsCom S f i j) (testVar S (fsCplx f) i j)).trans
          (sln_amgm h0 hε)
    linarith
  unfold fsLineL fsLineU spatialLines_chY fsNear spatialLines_rem
  calc ∑ i ∈ G.I, ∑ j ∈ G.J, ‖fsCom S f i j‖ ^ 2
      ≤ ∑ i ∈ G.I, ∑ j ∈ G.J, (ε / 2 * (‖fsCom S f i j‖ ^ 2 / wH (scatW S) i j) +
        1 / (2 * ε) * (wH (scatW S) i j * vecYsq S f i j) +
      (inner ℂ (fsCom S f i j)
        (∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N G.o‖ ≤
          Bp ^ (20 : ℝ) * G.R), (S - 1) k j • testVar S (fsCplx f) i k)).re +
      (inner ℂ (fsCom S f i j)
        (∑ k ∈ Finset.univ.filter (fun k => Bp ^ (20 : ℝ) * G.R <
          ‖siteVec N k - siteVec N G.o‖), (S - 1) k j • testVar S (fsCplx f) i k)).re) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

variable {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem sln_F_all (R : ℝ) :
    ∀ l : Site N, Continuous fun x => fsCplx (sphereTest N R x) l := fun l => sln_F_cont R l

private theorem sln_cL (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (G : FSGroup N) :
    Continuous fun x => fsLineL S G (sphereTest N R x) := by
  have hF := sln_F_all (N := N) R
  unfold fsLineL fsCom
  fun_prop

private theorem sln_cU (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (G : FSGroup N) :
    Continuous fun x => fsLineU S G (sphereTest N R x) := by
  have hF := sln_F_all (N := N) R
  unfold fsLineU fsCom
  fun_prop

private theorem sln_cY (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (G : FSGroup N) :
    Continuous fun x => spatialLines_chY S G (sphereTest N R x) := by
  have hY := sln_testVar_cont S (sln_F_all (N := N) R)
  unfold spatialLines_chY
  simp_rw [← testVar_norm_sq]
  fun_prop

private theorem sln_cN (S : Matrix (Site N) (Site N) ℂ) (Bp R : ℝ) (G : FSGroup N) :
    Continuous fun x => fsNear S Bp G (sphereTest N R x) := by
  have hF := sln_F_all (N := N) R
  have hY := sln_testVar_cont S hF
  unfold fsNear fsCom
  fun_prop

private theorem sln_cR (S : Matrix (Site N) (Site N) ℂ) (Bp R : ℝ) (G : FSGroup N) :
    Continuous fun x => spatialLines_rem S Bp G (sphereTest N R x) := by
  have hF := sln_F_all (N := N) R
  have hY := sln_testVar_cont S hF
  unfold spatialLines_rem fsCom
  fun_prop

/-- The test of the decomposition: `X'(‖U‖²_HS) ≤ (ε/2) X'(Σ|U|²/h) + (1/(2ε)) X'(Σ h|Y'|²) +
X'(near) + |X'(remote)|`. -/
private theorem sln_split_tA (hg : TorusDensity N C₀ L g) (m : ℕ) (y : ℝ × ℝ)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hT : Sᵀ = S) (Bp : ℝ)
    (G : FSGroup N) (hIJ : ∀ i ∈ G.I, ∀ j ∈ G.J, i ≠ j) {ε : ℝ} (hε : 0 < ε) :
    testAt N m g y (fsLineL S G) ≤ ε / 2 * testAt N m g y (fsLineU S G) +
      1 / (2 * ε) * testAt N m g y (spatialLines_chY S G) + testAt N m g y (fsNear S Bp G) +
        |testAt N m g y (spatialLines_rem S Bp G)| := by
  set R : ℝ := 2 ^ m
  have h1 := sln_tA_mono hg m y (Φ := fsLineL S G) (Ψ := fun f => ε / 2 * fsLineU S G f +
      1 / (2 * ε) * spatialLines_chY S G f + fsNear S Bp G f + spatialLines_rem S Bp G f)
    (sln_cL S R G)
    ((((continuous_const.mul (sln_cU S R G)).add (continuous_const.mul (sln_cY S R G))).add
      (sln_cN S Bp R G)).add (sln_cR S Bp R G))
    fun f => sln_split_pt hS hT Bp G hIJ f hε
  rw [sln_tA_add hg m y (((continuous_const.mul (sln_cU S R G)).add
      (continuous_const.mul (sln_cY S R G))).add (sln_cN S Bp R G)) (sln_cR S Bp R G),
    sln_tA_add hg m y ((continuous_const.mul (sln_cU S R G)).add
      (continuous_const.mul (sln_cY S R G))) (sln_cN S Bp R G),
    sln_tA_add hg m y (continuous_const.mul (sln_cU S R G))
      (continuous_const.mul (sln_cY S R G)),
    sln_tA_const_mul, sln_tA_const_mul] at h1
  linarith [le_abs_self (testAt N m g y (spatialLines_rem S Bp G))]

end Split

/-! ### Measurability and bounds of the integrands -/

section Good

private theorem sln_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem sln_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem sln_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (sln_psi_nonneg hβ b r)

private theorem sln_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem sln_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (sln_psi_meas β)

private theorem sln_W_meas {α : Type*} [MeasurableSpace α] {N : ℕ}
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

private theorem sln_alpha_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i : Site N) : Measurable fun p => scatAlpha (S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => sln_W_meas hS i k

private theorem sln_P_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => scatP (S p) i k :=
  (sln_W_meas hS i k).div (sln_alpha_meas hS i)

private theorem sln_wH_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => wH (scatW (S p)) i k := by
  have hW : ∀ a b, Measurable fun p => scatW (S p) a b := sln_W_meas hS
  unfold wH wQ wAlpha
  fun_prop

open scoped Classical in
/-- The selections of a family of groups are measurable (the last four fields of
`GroupHyp`): a function of the data of the group `t` that is measurable for fixed cell point
and index sets is measurable in (sample, time, centre, offset). -/
private theorem sln_fam_meas {X : FSData} {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) (t : Fin n)
    (H : ℝ → (Site X.N → ℝ) → Site X.N → Finset (Site X.N) → Finset (Site X.N) →
      ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (hH : ∀ o I J, Measurable fun v : (ℝ × (Site X.N → ℝ)) × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      H v.1.1 v.1.2 o I J v.2) :
    Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      H (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).ρ (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I
        (Γ t w.1.1 w.2).J w := by
  have hπ : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => (w.1.1, w.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hRρ : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      ((Γ t w.1.1 w.2).R, (Γ t w.1.1 w.2).ρ) :=
    ((hG.meas_R t).comp hπ).prodMk (measurable_pi_iff.2 fun i => (hG.meas_ρ t i).comp hπ)
  set e : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ → Site X.N × Finset (Site X.N) × Finset (Site X.N) :=
    fun w => ((Γ t w.1.1 w.2).o, (Γ t w.1.1 w.2).I, (Γ t w.1.1 w.2).J) with he
  have hset : ∀ a, MeasurableSet {w | e w = a} := by
    intro a
    have h1 : {w | e w = a} = (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => (w.1.1, w.2)) ⁻¹'
        ({v | (Γ t v.1 v.2).o = a.1} ∩ {v | (Γ t v.1 v.2).I = a.2.1} ∩
          {v | (Γ t v.1 v.2).J = a.2.2}) := by
      ext w
      simp only [he, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Prod.ext_iff]
      tauto
    rw [h1]
    exact hπ (((hG.meas_o t a.1).inter (hG.meas_sets t a.2.1).1).inter
      (hG.meas_sets t a.2.2).2.1)
  have heq : (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
      H (Γ t w.1.1 w.2).R (Γ t w.1.1 w.2).ρ (Γ t w.1.1 w.2).o (Γ t w.1.1 w.2).I
        (Γ t w.1.1 w.2).J w) = fun w => ∑ a : Site X.N × Finset (Site X.N) × Finset (Site X.N),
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

private theorem sln_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem sln_abs_sum {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, |f a| ≤ M) : |∑ a ∈ s, f a| ≤ Fintype.card ι * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sln_sum_bd s hM fun a ha => ⟨abs_nonneg _, h a ha⟩).2

private theorem sln_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

variable {N : ℕ} [NeZero N]

/-- `r_{ab} ≤ N`. -/
private theorem sln_r_le (a b : Site N) : ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

private theorem sln_S_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i j : Site N) : ‖S i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary hS i j

private theorem sln_B_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i j : Site N) : ‖(S - 1) i j‖ ≤ 2 := by
  rw [Matrix.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖(1 : Matrix (Site N) (Site N) ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  linarith [sln_S_le hS i j]

/-- `‖C'_{ij}‖ ≤ 2c` for data of norm at most `c`. -/
private theorem sln_com_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i j : Site N) :
    ‖fsCom S f i j‖ ≤ 2 * c := by
  rw [fsCom, norm_smul]
  have h1 : ‖fsCplx f j - fsCplx f i‖ ≤ 2 * c := by
    refine (norm_sub_le _ _).trans ?_
    rw [sln_cplx_norm, sln_cplx_norm]
    linarith [hf i, hf j]
  have hc : 0 ≤ 2 * c := (norm_nonneg _).trans h1
  calc ‖S i j‖ * ‖fsCplx f j - fsCplx f i‖ ≤ 1 * (2 * c) :=
        mul_le_mul (sln_S_le hS i j) h1 (norm_nonneg _) zero_le_one
    _ = 2 * c := one_mul _

/-- `‖Y'_{ik}‖ ≤ (n + 1)c` for data of norm at most `c`, `n` the number of sites. -/
private theorem sln_tv_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i k : Site N) :
    ‖testVar S (fsCplx f) i k‖ ≤ (Fintype.card (Site N) + 1) * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
  unfold testVar
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ l, (S i l * star (S k l)) • fsCplx f l‖ ≤ Fintype.card (Site N) * c := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => ‖(S i l * star (S k l)) • fsCplx f l‖) c fun l _ => by
        rw [norm_smul, norm_mul, norm_star, sln_cplx_norm]
        have h2 := mul_le_mul (sln_S_le hS i l) (sln_S_le hS k l) (norm_nonneg _) zero_le_one
        calc ‖S i l‖ * ‖S k l‖ * ‖f l‖ ≤ 1 * 1 * c :=
              mul_le_mul h2 (hf l) (norm_nonneg _) (by norm_num)
          _ = c := by ring
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  have h2 : ‖(if i = k then fsCplx f i else 0)‖ ≤ c := by
    split_ifs
    · rw [sln_cplx_norm]; exact hf i
    · rw [norm_zero]; exact hc
  linarith

/-- `|Re⟨C'_{ij}, Σ_{k ∈ K} B_{kj} Y'_{ik}⟩| ≤ 2c · n · 2(n + 1)c`. -/
private theorem sln_pair_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (K : Finset (Site N))
    (i j : Site N) :
    |(inner ℂ (fsCom S f i j) (∑ k ∈ K, (S - 1) k j • testVar S (fsCplx f) i k)).re| ≤
      2 * c * (Fintype.card (Site N) * (2 * ((Fintype.card (Site N) + 1) * c))) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine mul_le_mul (sln_com_bd hS hf i j) ?_ (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  refine (sln_sum_bd K (by positivity) fun k _ => ⟨norm_nonneg _, ?_⟩).2
  rw [norm_smul]
  exact mul_le_mul (sln_B_le hS k j) (sln_tv_bd hS hf i k) (norm_nonneg _) (by norm_num)

omit [NeZero N] in
private theorem sln_sph_le (R : ℝ) (x : ℝ × ℝ) (l : Site N) :
    ‖sphereTest N R x l‖ ≤ |sphereC N R| :=
  (sphere_norm_stereo _ _ _ _).le

variable {X : FSData} {C₀ L₀ : ℝ}

private theorem sln_good_of {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) {M : ℝ}
    (hb : ∀ q z, z ∈ Set.Icc 0 X.Z → |Φ q z| ≤ M) : spatialProduct_good X Φ :=
  ⟨hm, M, hb⟩

/-- A sum over the groups of `ψ(R) Ψ(X'(F))`, with `F` a functional of the scale, the cell
point, the rows and the columns that is measurable and bounded on the sphere data, is a good
integrand. -/
private theorem sln_good_grp (hA : X.Admissible) (hβ : 0 ≤ X.beta)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ)
    (F : Matrix (Site X.N) (Site X.N) ℂ → ℝ → Site X.N → Finset (Site X.N) →
      Finset (Site X.N) → (Site X.N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hF : ∀ o I J, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) =>
      F (X.S v.1.2) v.1.1 o I J (sphereTest X.N (2 ^ X.m) v.2))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p R o I J x, |F (X.S p) R o I J (sphereTest X.N (2 ^ X.m) x)| ≤ B)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hΨb : ∀ u, |Ψ u| ≤ |u|) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      Ψ (testAt X.N X.m X.g q.2 (F (X.S q.1) (Γ t q.1 z).R (Γ t q.1 z).o (Γ t q.1 z).I
        (Γ t q.1 z).J))) := by
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (sln_G_bound hg 0 0 0).1.trans (sln_G_bound hg 0 0 0).2
  refine sln_good_of (M := Fintype.card (Fin n) * (X.beta / 2 *
      (C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * B)))) ?_ fun q z _ => ?_
  · refine Finset.measurable_sum _ fun t _ => sln_fam_meas hG t
      (fun R _ o I J w => fsPsi X.beta (X.b₀ w.1.1.2 + w.2) R *
        Ψ (testAt X.N X.m X.g w.1.2 (F (X.S w.1.1) R o I J))) fun o I J => ?_
    have hpsi : Measurable fun v : (ℝ × (Site X.N → ℝ)) × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
        fsPsi X.beta (X.b₀ v.2.1.1.2 + v.2.2) v.1.1 :=
      (sln_psi_meas _).comp (((hA.b₀_meas.comp measurable_snd.fst.fst.snd).add
        measurable_snd.snd).prodMk measurable_fst.fst)
    refine hpsi.mul (hΨ.comp ?_)
    refine sln_tA_meas hg X.m (α := (ℝ × (Site X.N → ℝ)) × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ))
      (y := fun v => v.2.1.2) measurable_snd.fst.snd
      (F := fun v => F (X.S v.2.1.1) v.1.1 o I J) ?_
    exact (hF o I J).comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd.fst.fst).prodMk
      measurable_snd)
  · refine sln_abs_sum _ (by positivity) fun t _ => ?_
    rw [abs_mul, abs_of_nonneg (sln_psi_nonneg hβ _ _)]
    exact mul_le_mul (sln_psi_le hβ _ _) ((hΨb _).trans (sln_tA_bd hg X.m q.2 fun x => hB _ _ _ _ _
      x)) (abs_nonneg _) (by positivity)

private theorem sln_profU (X : FSData) (b r : ℝ) : profU X.psi b r = fsQ X.beta b r := by
  unfold profU fsQ fsPsi FSData.psi
  split_ifs <;> simp

/-- The integrand of `𝓕` of (44.1) is good. -/
private theorem sln_good_FF (hA : X.Admissible) (hβ : 0 ≤ X.beta)
    (hg : TorusDensity X.N C₀ L₀ X.g) :
    spatialProduct_good X (fun q z => wEnergy (X.S q.1) (X.wt q z)) := by
  have hform : ∀ q z, wEnergy (X.S q.1) (X.wt q z) = ∑ i, ∑ k, scatW (X.S q.1) i k *
      (gKer X.N (X.m + 1) X.g q.2 (siteEmb i) *
        fsQ X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N i - siteVec X.N k‖) := fun q z => by
    simp only [wEnergy, FSData.wt, oneWeight, sln_profU, FSData.G]
  simp_rw [hform]
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (sln_G_bound hg 0 0 0).1.trans (sln_G_bound hg 0 0 0).2
  refine sln_good_of ?_ (M := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
    (4 * (C₀ / L₀ ^ 2 * ((X.N : ℝ) ^ 2 * (X.beta / 2)))))) fun q z _ => ?_
  · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
    refine ((sln_W_meas hA.meas i k).comp measurable_fst.fst).mul
      (((sln_G_meas hg (X.m + 1)).comp (measurable_fst.snd.prodMk measurable_const)).mul ?_)
    exact (sln_Q_meas _).comp (((hA.b₀_meas.comp measurable_fst.fst.snd).add
      measurable_snd).prodMk measurable_const)
  · refine sln_abs_sum _ (by positivity) fun i _ => sln_abs_sum _ (by positivity) fun k _ => ?_
    have h := sln_mul_bd ⟨sln_W_nonneg _ i k, sln_W_le (hA.unitary q.1) i k⟩
      (sln_mul_bd (sln_G_bound hg (X.m + 1) q.2 (siteEmb i)) (sln_mul_bd
        ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (sln_r_le i k) 2⟩
        ⟨sln_psi_nonneg hβ (X.b₀ q.1.2 + z) ‖siteVec X.N i - siteVec X.N k‖,
          sln_psi_le hβ (X.b₀ q.1.2 + z) ‖siteVec X.N i - siteVec X.N k‖⟩))
    unfold fsQ
    rw [abs_of_nonneg h.1]
    exact h.2

/-- `𝓕 ≥ 0`. -/
private theorem sln_FF_nonneg (hA : X.Admissible) (hZ : 0 ≤ X.Z) (hβ : 0 ≤ X.beta) :
    0 ≤ X.FF := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  refine sln_brk_nonneg hZ fun q z _ => ?_
  simp only [wEnergy, FSData.wt, oneWeight, sln_profU, FSData.G]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg
    (sln_W_nonneg _ i k) (mul_nonneg (sln_G_bound hg _ _ _).1 (sln_Q_nonneg hβ _ _))

end Good

/-! ### The integrands of the lines -/

section GoodLines

variable {X : FSData} {C₀ L₀ : ℝ}

private theorem sln_Sv (hA : X.Admissible) :
    ∀ a b : Site X.N, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) => X.S v.1.2 a b :=
  fun a b => (hA.meas a b).comp measurable_fst.snd

private theorem sln_Fv (X : FSData) :
    ∀ l : Site X.N, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) =>
      fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
  fun l => (sln_F_cont _ l).measurable.comp measurable_snd

/-- The pairings with a filter depending measurably on the scale are measurable. -/
private theorem sln_pair_meas (hA : X.Admissible) (P : ℝ → Site X.N → Prop)
    [∀ R, DecidablePred (P R)] (hP : ∀ k, MeasurableSet {R | P R k}) (I J : Finset (Site X.N)) :
    Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) => ∑ i ∈ I, ∑ j ∈ J,
      (inner ℂ (fsCom (X.S v.1.2) (sphereTest X.N (2 ^ X.m) v.2) i j)
        (∑ k ∈ Finset.univ.filter (P v.1.1), (X.S v.1.2 - 1) k j •
          testVar (X.S v.1.2) (fsCplx (sphereTest X.N (2 ^ X.m) v.2)) i k)).re := by
  have hS := sln_Sv hA
  have hF := sln_Fv X
  have hY := sln_testVar_meas hS hF
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  simp_rw [inner_sum, Complex.re_sum, Finset.sum_filter]
  refine Finset.measurable_sum _ fun k _ => Measurable.ite (measurable_fst.fst (hP k)) ?_
    measurable_const
  unfold fsCom
  simp only [Matrix.sub_apply]
  fun_prop

private theorem sln_c_nonneg (X : FSData) : 0 ≤ |sphereC X.N (2 ^ X.m)| := abs_nonneg _

/-- The integrand of the lower line is good. -/
private theorem sln_good_L (hA : X.Admissible) (hβ : 0 ≤ X.beta)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => fsLineL (X.S q.1) (Γ t q.1 z) f)) := by
  have hc := sln_c_nonneg X
  refine sln_good_grp hA hβ hg hG (fun S _ _ I J f => ∑ i ∈ I, ∑ j ∈ J, ‖fsCom S f i j‖ ^ 2)
    (fun o I J => ?_) (B := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
      (2 * |sphereC X.N (2 ^ X.m)|) ^ 2)) (by positivity) (fun p R o I J x => ?_)
    id measurable_id fun u => le_rfl
  · have hS := sln_Sv hA
    have hF := sln_Fv X
    unfold fsCom
    fun_prop
  · refine sln_abs_sum _ (by positivity) fun i _ => sln_abs_sum _ (by positivity) fun j _ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (sln_com_bd (hA.unitary p)
      (fun l => sln_sph_le _ x l) i j) 2

/-- The integrand of the near part is good. -/
private theorem sln_good_N (hA : X.Admissible) (hβ : 0 ≤ X.beta)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => fsNear (X.S q.1) X.Bp (Γ t q.1 z) f)) := by
  have hc := sln_c_nonneg X
  refine sln_good_grp hA hβ hg hG (fun S R o I J f => ∑ i ∈ I, ∑ j ∈ J, (inner ℂ (fsCom S f i j)
      (∑ k ∈ Finset.univ.filter (fun k => ‖siteVec X.N k - siteVec X.N o‖ ≤ X.Bp ^ (20 : ℝ) * R),
        (S - 1) k j • testVar S (fsCplx f) i k)).re)
    (fun o I J => ?_) (B := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
      (2 * |sphereC X.N (2 ^ X.m)| * (Fintype.card (Site X.N) *
        (2 * ((Fintype.card (Site X.N) + 1) * |sphereC X.N (2 ^ X.m)|))))))
    (by positivity) (fun p R o I J x => ?_) id measurable_id fun u => le_rfl
  · exact sln_pair_meas hA (fun R k => ‖siteVec X.N k - siteVec X.N o‖ ≤ X.Bp ^ (20 : ℝ) * R)
      (fun k => measurableSet_le measurable_const (measurable_const.mul measurable_id)) I J
  · exact sln_abs_sum _ (by positivity) fun i _ => sln_abs_sum _ (by positivity) fun j _ =>
      sln_pair_bd (hA.unitary p) (fun l => sln_sph_le _ x l) _ i j

/-- The integrand of the remote part, with absolute values, is good. -/
private theorem sln_good_R (hA : X.Admissible) (hβ : 0 ≤ X.beta)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      |testAt X.N X.m X.g q.2 (fun f => spatialLines_rem (X.S q.1) X.Bp (Γ t q.1 z) f)|) := by
  have hc := sln_c_nonneg X
  refine sln_good_grp hA hβ hg hG (fun S R o I J f => ∑ i ∈ I, ∑ j ∈ J, (inner ℂ (fsCom S f i j)
      (∑ k ∈ Finset.univ.filter (fun k => X.Bp ^ (20 : ℝ) * R < ‖siteVec X.N k - siteVec X.N o‖),
        (S - 1) k j • testVar S (fsCplx f) i k)).re)
    (fun o I J => ?_) (B := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
      (2 * |sphereC X.N (2 ^ X.m)| * (Fintype.card (Site X.N) *
        (2 * ((Fintype.card (Site X.N) + 1) * |sphereC X.N (2 ^ X.m)|))))))
    (by positivity) (fun p R o I J x => ?_) (fun u => |u|) measurable_id.norm
    fun u => (abs_abs u).le
  · exact sln_pair_meas hA (fun R k => X.Bp ^ (20 : ℝ) * R < ‖siteVec X.N k - siteVec X.N o‖)
      (fun k => measurableSet_lt (measurable_const.mul measurable_id) measurable_const) I J
  · exact sln_abs_sum _ (by positivity) fun i _ => sln_abs_sum _ (by positivity) fun j _ =>
      sln_pair_bd (hA.unitary p) (fun l => sln_sph_le _ x l) _ i j

/-- The integrand of the charge sum is good. -/
private theorem sln_good_Y (hA : X.Admissible) (hβ : 0 ≤ X.beta)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt X.N X.m X.g q.2 (fun f => spatialLines_chY (X.S q.1) (Γ t q.1 z) f)) := by
  have hc := sln_c_nonneg X
  refine sln_good_grp hA hβ hg hG (fun S _ _ I J f => ∑ i ∈ I, ∑ j ∈ J,
      wH (scatW S) i j * vecYsq S f i j)
    (fun o I J => ?_) (B := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
      ((Fintype.card (Site X.N) + 1) * |sphereC X.N (2 ^ X.m)|) ^ 2))
    (by positivity) (fun p R o I J x => ?_) id measurable_id fun u => le_rfl
  · have hS := sln_Sv hA
    have hY := sln_testVar_meas hS (sln_Fv X)
    have hw : ∀ a b, Measurable fun v : (ℝ × (X.Ω × ℝ)) × (ℝ × ℝ) =>
        wH (scatW (X.S v.1.2)) a b := sln_wH_meas hS
    simp_rw [← testVar_norm_sq]
    fun_prop
  · refine sln_abs_sum _ (by positivity) fun i _ => sln_abs_sum _ (by positivity) fun j _ => ?_
    rw [← testVar_norm_sq]
    have h := sln_mul_bd (sln_wH_bd (X.S p) i j) ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
      (sln_tv_bd (hA.unitary p) (fun l => sln_sph_le (2 ^ X.m) x l) i j) 2⟩
    rw [abs_of_nonneg h.1]
    linarith [h.2]

end GoodLines

/-! ### The lower and upper lines of (44.19) [eq:FS18] at one point -/

section PointLines

/-- `Σ_t Σ_{j ∈ A_t} w_{tj} d_j ≤ M Σ_j d_j` when `Σ_{t ∋ j} w_{tj} ≤ M` and `d ≥ 0`. -/
private theorem sln_swap_w {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Fin n → Finset ι) (w : Fin n → ι → ℝ) (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) {M : ℝ}
    (hM : ∀ j, ∑ t ∈ Finset.univ.filter (fun t => j ∈ A t), w t j ≤ M) :
    ∑ t, ∑ j ∈ A t, w t j * d j ≤ M * ∑ j, d j := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter (fun t => j ∈ A t))
    (fun t j => by simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hM j) (hd j)

variable {Y : FSData} {a c₁ pr c C₁ Cg K : ℝ} {n : ℕ} {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N}

/-- The geometry of a group of §44.1.5 [step:FS5]: `R > 0`, `2R/c₁ ≤ R_m`, and for `i ∈ I`,
`j ∈ J`: `i ≠ j`, `c₁R ≤ r_{ij} ≤ 2R/c₁`. -/
private theorem sln_geom (hAmb : Y.Ambient) (hG : Y.GroupHyp Cg Γ)
    (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ) (hc₁ : 0 < c₁)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) (t : Fin n) (p : Y.Ω × ℝ) (z : ℝ)
    (hz : z ∈ Set.Icc 0 Y.Z) :
    0 < (Γ t p z).R ∧ 2 * (Γ t p z).R / c₁ ≤ 2 ^ Y.m ∧
      ∀ i ∈ (Γ t p z).I, ∀ j ∈ (Γ t p z).J, i ≠ j ∧
        c₁ * (Γ t p z).R ≤ ‖siteVec Y.N i - siteVec Y.N j‖ ∧
        ‖siteVec Y.N i - siteVec Y.N j‖ ≤ 2 * (Γ t p z).R / c₁ := by
  obtain ⟨⟨k, hk⟩, hl⟩ := hG.scale t p z hz
  have hR : 0 < (Γ t p z).R := by rw [hk]; positivity
  obtain ⟨-, hw2⟩ := hAmb.window p.2 z hz.1 hz.2
  refine ⟨hR, ?_, ?_⟩
  · have hlog : Real.logb 2 (2 * (Γ t p z).R / c₁) ≤ Y.m := by
      rw [mul_div_right_comm, Real.logb_mul (by positivity) hR.ne']
      have := (abs_le.1 hl).2
      linarith
    calc 2 * (Γ t p z).R / c₁ = (2 : ℝ) ^ Real.logb 2 (2 * (Γ t p z).R / c₁) :=
          (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (Y.m : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
      _ = 2 ^ Y.m := Real.rpow_natCast 2 Y.m
  · intro i hi j hj
    obtain ⟨-, hCt⟩ := hC p z hz
    obtain ⟨-, -, -, hdist, hsep, -, -, -⟩ := hCt t
    have hs := hsep i hi j (Finset.mem_union_right _ hj)
    have hdi := hdist i (by simp [hi])
    have hdj := hdist j (by simp [hj])
    have hcR : 0 < c₁ * (Γ t p z).R := mul_pos hc₁ hR
    refine ⟨fun h => ?_, hs, ?_⟩
    · subst h
      simp only [sub_self, norm_zero] at hs
      linarith
    · calc ‖siteVec Y.N i - siteVec Y.N j‖
          ≤ ‖siteVec Y.N i - siteVec Y.N (Γ t p z).o‖ +
              ‖siteVec Y.N (Γ t p z).o - siteVec Y.N j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (Γ t p z).R / c₁ + (Γ t p z).R / c₁ := by
            rw [norm_sub_rev (siteVec Y.N (Γ t p z).o)]
            exact add_le_add hdi hdj
        _ = 2 * (Γ t p z).R / c₁ := by ring

/-- `β = 1/h ≤ log 2/8` for `h ≥ 12`. -/
private theorem sln_beta_le (hh : 12 ≤ Y.h) : 0 < Y.beta ∧ Y.beta ≤ Real.log 2 / 8 := by
  have hl := Real.log_two_gt_d9
  unfold FSData.beta
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- `Σ_j G_j α_j E_j = Σ_{ik} W_{ik} w_{ik}`, the integrand of `𝓕` of (44.1). -/
private theorem sln_energy (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) :
    wEnergy (Y.S q.1) (Y.wt q z) = ∑ j, Y.G q.2 j * (scatAlpha (Y.S q.1) j *
      fsE (Y.S q.1) Y.beta (Y.b₀ q.1.2 + z) j) := by
  simp only [wEnergy, FSData.wt, oneWeight, sln_profU, fsE]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sln_W_eq]
  ring

/-- The upper line at one point: `Σ_t ψ(R) X'(Σ|U|²/h) ≤ (16 C/c₁²)(1 + K D) Σ_{ik} W w`, and
`Σ_t ψ(R) X'(‖U‖²_HS) ≤ (16 C/c₁²) Σ_{ik} W w`. -/
private theorem sln_pt_up (hA : Y.Admissible) (hAmb : Y.Ambient) (hG : Y.GroupHyp Cg Γ)
    (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ) (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hh12 : 12 ≤ Y.h)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ)
    (hz : z ∈ Set.Icc 0 Y.Z) :
    ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => fsLineU (Y.S q.1) (Γ t q.1 z) f) ≤
      16 * Cg / c₁ ^ 2 * (1 + K * Y.D) * wEnergy (Y.S q.1) (Y.wt q z) ∧
    ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => fsLineL (Y.S q.1) (Γ t q.1 z) f) ≤
      16 * Cg / c₁ ^ 2 * wEnergy (Y.S q.1) (Y.wt q z) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, hβ8⟩ := sln_beta_le hh12
  have hT := hA.symm q.1
  set b := Y.b₀ q.1.2 + z with hb
  set S := Y.S q.1 with hS
  have hD := hAmb.D_ge
  have hKD : 0 ≤ K * Y.D := mul_nonneg hK (by linarith)
  have hd0 : ∀ j, 0 ≤ Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j) := fun j =>
    mul_nonneg (sln_G_bound hg _ _ _).1 (mul_nonneg (sln_alpha_nonneg _ _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (sln_P_nonneg _ _ _) (sln_Q_nonneg hβ0.le _ _)))
  -- per group: both lines are at most `(16/c₁²) Σ_{j ∈ J} G_j α_j E_j` times `1 + K D` or `1`
  have hgrp : ∀ t, fsPsi Y.beta b (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => fsLineU S (Γ t q.1 z) f) ≤
        ∑ j ∈ (Γ t q.1 z).J, 16 / c₁ ^ 2 * (1 + K * Y.D) *
          (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) ∧
      fsPsi Y.beta b (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => fsLineL S (Γ t q.1 z) f) ≤
        ∑ j ∈ (Γ t q.1 z).J, 16 / c₁ ^ 2 *
          (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) := by
    intro t
    obtain ⟨hR, hRm, hsep⟩ := sln_geom hAmb hG hC hc₁ hh t q.1 z hz
    obtain ⟨-, hCt⟩ := hC q.1 z hz
    obtain ⟨-, hJ, -, -, -, -, -, hKs⟩ := hCt t
    have hIa : ∑ i ∈ (Γ t q.1 z).I, scatAlpha S i ≤ K * Y.D := by
      have : 0 ≤ ∑ l ∈ (Γ t q.1 z).L₁ ∪ (Γ t q.1 z).L₂, scatAlpha S l :=
        Finset.sum_nonneg fun l _ => sln_alpha_nonneg _ _
      linarith
    obtain ⟨hU, hL⟩ := sln_grp_up hg hAmb.scale q.2 hT (R := (Γ t q.1 z).R) hc₁
      (fun i hi j hj => ⟨(hsep i hi j hj).1, (hsep i hi j hj).2.2⟩) hRm
    have hψ := sln_psi_nonneg hβ0.le b (Γ t q.1 z).R
    have hQE : ∀ j ∈ (Γ t q.1 z).J, fsQ Y.beta b (Γ t q.1 z).R ≤ fsE S Y.beta b j := by
      intro j hj
      obtain ⟨⟨⟨hE, -⟩, -⟩, hRj, -⟩ := hJ j hj
      have := (rowRadius_spec S hβ0 hβ8 hE).2.1
      rwa [hRj] at this
    have hQ : fsPsi Y.beta b (Γ t q.1 z).R * (Γ t q.1 z).R ^ 2 =
        fsQ Y.beta b (Γ t q.1 z).R := by unfold fsQ; ring
    have hc2 : 0 ≤ 16 / c₁ ^ 2 := by positivity
    constructor
    · refine (mul_le_mul_of_nonneg_left hU hψ).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hG0 := (sln_G_bound hg (Y.m + 1) q.2 (siteEmb j)).1
      have ha := sln_alpha_nonneg S j
      have e : fsPsi Y.beta b (Γ t q.1 z).R * (16 * (Γ t q.1 z).R ^ 2 / c₁ ^ 2 *
          (gKer Y.N (Y.m + 1) Y.g q.2 (siteEmb j) * (scatAlpha S j + scatAlpha S j *
            ∑ i ∈ (Γ t q.1 z).I, scatAlpha S i))) = 16 / c₁ ^ 2 * (Y.G q.2 j * (scatAlpha S j *
              (fsQ Y.beta b (Γ t q.1 z).R * (1 + ∑ i ∈ (Γ t q.1 z).I, scatAlpha S i)))) := by
        rw [← hQ]; unfold FSData.G; ring
      have hs0 : 0 ≤ ∑ i ∈ (Γ t q.1 z).I, scatAlpha S i :=
        Finset.sum_nonneg fun i _ => sln_alpha_nonneg S i
      have key : fsQ Y.beta b (Γ t q.1 z).R * (1 + ∑ i ∈ (Γ t q.1 z).I, scatAlpha S i) ≤
          fsE S Y.beta b j * (1 + K * Y.D) :=
        mul_le_mul (hQE j hj) (by linarith) (by linarith)
          ((sln_Q_nonneg hβ0.le _ _).trans (hQE j hj))
      have hG1 : 0 ≤ Y.G q.2 j := hG0
      rw [e]
      calc 16 / c₁ ^ 2 * (Y.G q.2 j * (scatAlpha S j *
            (fsQ Y.beta b (Γ t q.1 z).R * (1 + ∑ i ∈ (Γ t q.1 z).I, scatAlpha S i))))
          ≤ 16 / c₁ ^ 2 * (Y.G q.2 j * (scatAlpha S j * (fsE S Y.beta b j * (1 + K * Y.D)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left key ha) hG1) hc2
        _ = _ := by ring
    · refine (mul_le_mul_of_nonneg_left hL hψ).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hG0 := (sln_G_bound hg (Y.m + 1) q.2 (siteEmb j)).1
      have ha := sln_alpha_nonneg S j
      have e : fsPsi Y.beta b (Γ t q.1 z).R * (16 * (Γ t q.1 z).R ^ 2 / c₁ ^ 2 *
          (gKer Y.N (Y.m + 1) Y.g q.2 (siteEmb j) * scatAlpha S j)) =
            16 / c₁ ^ 2 * (Y.G q.2 j * (scatAlpha S j * fsQ Y.beta b (Γ t q.1 z).R)) := by
        rw [← hQ]; unfold FSData.G; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hQE j hj) ha) hG0) hc2
  have hcol : ∀ j, ∑ t ∈ Finset.univ.filter (fun t => j ∈ (Γ t q.1 z).J), (1 : ℝ) ≤ Cg := by
    intro j
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hG.col_overlap q.1 z hz j
  have hsw := sln_swap_w (fun t => (Γ t q.1 z).J) (fun _ _ => (1 : ℝ)) _ hd0 hcol
  simp only [one_mul] at hsw
  rw [sln_energy]
  constructor
  · calc ∑ t, fsPsi Y.beta b (Γ t q.1 z).R *
          testAt Y.N Y.m Y.g q.2 (fun f => fsLineU S (Γ t q.1 z) f)
        ≤ ∑ t, ∑ j ∈ (Γ t q.1 z).J, 16 / c₁ ^ 2 * (1 + K * Y.D) *
            (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) :=
          Finset.sum_le_sum fun t _ => (hgrp t).1
      _ = 16 / c₁ ^ 2 * (1 + K * Y.D) * ∑ t, ∑ j ∈ (Γ t q.1 z).J,
            Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j) := by
          simp only [Finset.mul_sum]
      _ ≤ 16 / c₁ ^ 2 * (1 + K * Y.D) * (Cg * ∑ j,
            Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) :=
          mul_le_mul_of_nonneg_left hsw (by positivity)
      _ = _ := by ring
  · calc ∑ t, fsPsi Y.beta b (Γ t q.1 z).R *
          testAt Y.N Y.m Y.g q.2 (fun f => fsLineL S (Γ t q.1 z) f)
        ≤ ∑ t, ∑ j ∈ (Γ t q.1 z).J, 16 / c₁ ^ 2 *
            (Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) :=
          Finset.sum_le_sum fun t _ => (hgrp t).2
      _ = 16 / c₁ ^ 2 * ∑ t, ∑ j ∈ (Γ t q.1 z).J,
            Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j) := by
          simp only [Finset.mul_sum]
      _ ≤ 16 / c₁ ^ 2 * (Cg * ∑ j, Y.G q.2 j * (scatAlpha S j * fsE S Y.beta b j)) :=
          mul_le_mul_of_nonneg_left hsw (by positivity)
      _ = _ := by ring

/-- The lower line at one point: `(p c₁²/4) Σ_t Σ_{j ∈ J} G_j Q(R) α_j ≤ Σ_t ψ(R) X'(‖U‖²_HS)`. -/
private theorem sln_pt_low (hA : Y.Admissible) (hAmb : Y.Ambient) (hG : Y.GroupHyp Cg Γ)
    (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ) (hc₁ : 0 < c₁) (hh12 : 12 ≤ Y.h)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) (q : (Y.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ)
    (hz : z ∈ Set.Icc 0 Y.Z) :
    pr * c₁ ^ 2 / 4 * ∑ t, ∑ j' ∈ (Γ t q.1 z).J, Y.G q.2 j' *
        fsQ Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R * scatAlpha (Y.S q.1) j' ≤
      ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => fsLineL (Y.S q.1) (Γ t q.1 z) f) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, -⟩ := sln_beta_le hh12
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  obtain ⟨hR, hRm, hsep⟩ := sln_geom hAmb hG hC hc₁ hh t q.1 z hz
  obtain ⟨-, hCt⟩ := hC q.1 z hz
  obtain ⟨-, hJ, -, -, -, -, -, -⟩ := hCt t
  have hlow := sln_grp_low hg hAmb.scale q.2 (hA.symm q.1) hR.le hc₁
    (fun i hi j hj => ⟨(hsep i hi j hj).1, (hsep i hi j hj).2.1,
      (hsep i hi j hj).2.2.trans hRm⟩) (fun j hj => (hJ j hj).2.2.1)
  have hψ := sln_psi_nonneg hβ0.le (Y.b₀ q.1.2 + z) (Γ t q.1 z).R
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow hψ)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold fsQ FSData.G
  ring

end PointLines

/-! ### The lines of (44.19) [eq:FS18] on one piece -/

section PieceLines

variable {Y : FSData} {a c₁ pr c C₁ Cg K : ℝ} {n : ℕ} {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N}

private theorem sln_LU_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : 0 ≤ fsLineU S G f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (sln_wH_bd S i j).1

private theorem sln_LL_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (G : FSGroup N)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) : 0 ≤ fsLineL S G f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The lower line on a piece: `(p c₁²/4) [Σ_t Σ_{j ∈ J} G_j Q(R) α_j] ≤ [Σ ψ(R)‖U‖²_HS]`. -/
private theorem sln_piece_low (hA : Y.Admissible) (hAmb : Y.Ambient) (hG : Y.GroupHyp Cg Γ)
    (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ) (hc₁ : 0 < c₁) (hpr : 0 < pr) (hh12 : 12 ≤ Y.h)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) :
    pr * c₁ ^ 2 / 4 * Y.brk (fun q z => ∑ t, ∑ j' ∈ (Γ t q.1 z).J, Y.G q.2 j' *
        fsQ Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R * scatAlpha (Y.S q.1) j') ≤
      Y.testBrk Γ fsLineL := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, -⟩ := sln_beta_le hh12
  rw [← sln_brk_smul]
  refine sln_brk_mono0 hA hAmb.Z_pos.le (sln_good_L hA hβ0.le hg hG) fun q z hz => ⟨?_, ?_⟩
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => Finset.sum_nonneg
      fun j _ => mul_nonneg (mul_nonneg (sln_G_bound hg _ _ _).1 (sln_Q_nonneg hβ0.le _ _))
        (sln_alpha_nonneg _ _))
  · exact sln_pt_low hA hAmb hG hC hc₁ hh12 hh q z hz

/-- The upper lines on a piece: `[Σ ψ(R) Σ|U|²/h] ≤ (16C/c₁²)(1 + K D)𝓕` and
`[Σ ψ(R)‖U‖²_HS] ≤ (16C/c₁²)𝓕`. -/
private theorem sln_piece_up (hA : Y.Admissible) (hAmb : Y.Ambient) (hG : Y.GroupHyp Cg Γ)
    (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ) (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hh12 : 12 ≤ Y.h)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) :
    Y.testBrk Γ fsLineU ≤ 16 * Cg / c₁ ^ 2 * (1 + K * Y.D) * Y.FF ∧
      Y.testBrk Γ fsLineL ≤ 16 * Cg / c₁ ^ 2 * Y.FF := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, -⟩ := sln_beta_le hh12
  have hFF := sln_good_FF hA hβ0.le hg
  constructor
  · unfold FSData.FF
    rw [← sln_brk_smul]
    refine sln_brk_mono0 hA hAmb.Z_pos.le (sln_good_smul _ hFF) fun q z hz => ⟨?_, ?_⟩
    · exact Finset.sum_nonneg fun t _ => mul_nonneg (sln_psi_nonneg hβ0.le _ _)
        (sln_tA_nonneg hg _ _ fun f => sln_LU_nonneg _ _ f)
    · exact (sln_pt_up hA hAmb hG hC hc₁ hK hh12 hh q z hz).1
  · unfold FSData.FF
    rw [← sln_brk_smul]
    refine sln_brk_mono0 hA hAmb.Z_pos.le (sln_good_smul _ hFF) fun q z hz => ⟨?_, ?_⟩
    · exact Finset.sum_nonneg fun t _ => mul_nonneg (sln_psi_nonneg hβ0.le _ _)
        (sln_tA_nonneg hg _ _ fun f => sln_LL_nonneg _ _ f)
    · exact (sln_pt_up hA hAmb hG hC hc₁ hK hh12 hh q z hz).2

/-- The test of `C'` against `U` on a piece, §44.1.6 [step:FS6]:
`[Σ ψ(R)‖U‖²_HS] ≤ [Σ ψ(R) near] + (ε/2)(16C/c₁²)(1 + K D)𝓕 + (1/(2ε))[Σ ψ(R) Σ h|Y'|²] +
[Σ ψ(R)|remote|]`. -/
private theorem sln_piece_split (hA : Y.Admissible) (hAmb : Y.Ambient) (hG : Y.GroupHyp Cg Γ)
    (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ) (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hh12 : 12 ≤ Y.h)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) {ε : ℝ} (hε : 0 < ε) :
    Y.testBrk Γ fsLineL ≤ Y.testBrk Γ (fun S G f => fsNear S Y.Bp G f) +
      ε / 2 * (16 * Cg / c₁ ^ 2 * (1 + K * Y.D)) * Y.FF +
      1 / (2 * ε) * Y.testBrk Γ spatialLines_chY +
      Y.brk (fun q z => ∑ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        |testAt Y.N Y.m Y.g q.2 (fun f => spatialLines_rem (Y.S q.1) Y.Bp (Γ t q.1 z) f)|) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, -⟩ := sln_beta_le hh12
  have hZ := hAmb.Z_pos.le
  have gN := sln_good_N hA hβ0.le hg hG
  have gF := sln_good_smul (ε / 2 * (16 * Cg / c₁ ^ 2 * (1 + K * Y.D)))
    (sln_good_FF hA hβ0.le hg)
  have gY := sln_good_smul (1 / (2 * ε)) (sln_good_Y hA hβ0.le hg hG)
  have gR := sln_good_R hA hβ0.le hg hG
  unfold FSData.testBrk FSData.FF
  rw [← sln_brk_smul, ← sln_brk_smul, ← sln_brk_add hA hZ gN gF,
    ← sln_brk_add hA hZ (sln_good_add gN gF) gY,
    ← sln_brk_add hA hZ (sln_good_add (sln_good_add gN gF) gY) gR]
  refine sln_brk_mono0 hA hZ (sln_good_add (sln_good_add (sln_good_add gN gF) gY) gR)
    fun q z hz => ⟨Finset.sum_nonneg fun t _ => mul_nonneg (sln_psi_nonneg hβ0.le _ _)
      (sln_tA_nonneg hg _ _ fun f => sln_LL_nonneg _ _ f), ?_⟩
  have hU := (sln_pt_up hA hAmb hG hC hc₁ hK hh12 hh q z hz).1
  have hpt : ∀ t, fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
      testAt Y.N Y.m Y.g q.2 (fun f => fsLineL (Y.S q.1) (Γ t q.1 z) f) ≤
      fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => fsNear (Y.S q.1) Y.Bp (Γ t q.1 z) f) +
      ε / 2 * (fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => fsLineU (Y.S q.1) (Γ t q.1 z) f)) +
      1 / (2 * ε) * (fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        testAt Y.N Y.m Y.g q.2 (fun f => spatialLines_chY (Y.S q.1) (Γ t q.1 z) f)) +
      fsPsi Y.beta (Y.b₀ q.1.2 + z) (Γ t q.1 z).R *
        |testAt Y.N Y.m Y.g q.2 (fun f => spatialLines_rem (Y.S q.1) Y.Bp (Γ t q.1 z) f)| := by
    intro t
    obtain ⟨-, -, hsep⟩ := sln_geom hAmb hG hC hc₁ hh t q.1 z hz
    have h := sln_split_tA hg Y.m q.2 (hA.unitary q.1) (hA.symm q.1) Y.Bp (Γ t q.1 z)
      (fun i hi j hj => (hsep i hi j hj).1) hε
    have hψ := sln_psi_nonneg hβ0.le (Y.b₀ q.1.2 + z) (Γ t q.1 z).R
    have := mul_le_mul_of_nonneg_left h hψ
    refine this.trans (le_of_eq ?_)
    ring
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hε2 : 0 ≤ ε / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hU hε2
  refine hsum.trans ?_
  linarith

end PieceLines

/-! ### The charge of the direct term by `𝒵`, (44.8) [eq:FS7] and (44.6) -/

section Charge

variable {X : FSData}

private theorem sln_chi_bd (p : X.Ω × ℝ) (i : Site X.N) : 0 ≤ X.chi p i ∧ X.chi p i ≤ 1 := by
  unfold FSData.chi
  split_ifs <;> norm_num

private theorem sln_chi_meas (hA : X.Admissible) (i : Site X.N) :
    Measurable fun p : X.Ω × ℝ => X.chi p i := by
  unfold FSData.chi
  have hd : Measurable fun p : X.Ω × ℝ => rowEn (scatW (X.S p)) (siteVec X.N) i := by
    unfold rowEn
    exact Finset.measurable_sum _ fun k _ => (sln_W_meas hA.meas i k).mul_const _
  refine Measurable.ite (measurableSet_le ?_ (hd.div (sln_alpha_meas hA.meas i)))
    measurable_const measurable_const
  have hb := hA.b₀_meas
  fun_prop

/-- `|D'_i| ≤ 2cα_i` for data of norm at most `c`. -/
private theorem sln_diag_bd {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ}
    (hf : ∀ l, ‖f l‖ ≤ c) (i : Site N) :
    ‖testVar S (fsCplx f) i i‖ ≤ 2 * c * scatAlpha S i := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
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
    exact mul_nonneg (by positivity) (sln_W_nonneg _ _ _)
  · rw [norm_smul, norm_mul, norm_star, ← sq, sln_S_sq S h]
    have : ‖fsCplx f l - fsCplx f i‖ ≤ 2 * c := (norm_sub_le _ _).trans
      (by rw [sln_cplx_norm, sln_cplx_norm]; linarith [hf l, hf i])
    nlinarith [sln_W_nonneg S i l]

/-- The integrand `X'_{m,y}`-test of `𝒵` is integrable and nonnegative. -/
private theorem sln_Zint (hA : X.Admissible) :
    Integrable (fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)))
      (X.κ.prod (volume.restrict (torusBox X.N))) ∧
    ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (sln_box_fin _).ne
  set c := |sphereC X.N (2 ^ X.m)|
  set n := (Fintype.card (Site X.N) : ℝ) with hn'
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hX : ∀ x l, ‖sphereTest X.N (2 ^ X.m) x l‖ ≤ c := fun x l => sln_sph_le _ x l
  have hY2 : ∀ (p : X.Ω × ℝ) x i k, 0 ≤ vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i k ∧
      vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i k ≤ ((n + 1) * c) ^ 2 := by
    intro p x i k
    rw [← testVar_norm_sq]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (sln_tv_bd (hA.unitary p) (hX x) i k) 2⟩
  set BV := n * (4 * c ^ 2 * (n * 4)) + n * (n * (1 * 1 * ((n + 1) * c) ^ 2)) +
    n * (n * (n * (1 * (n * 4) * 1 * 1 * ((n + 1) * c) ^ 2))) with hBV
  have hfs : ∀ (p : X.Ω × ℝ) (x : ℝ × ℝ),
      0 ≤ fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ∧
      fsVar (X.S p) (X.chi p) (vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x)) ≤ BV := by
    intro p x
    have hS := hA.unitary p
    have t1 := sln_sum_bd (Finset.univ : Finset (Site X.N)) (M := 4 * c ^ 2 * (n * 4))
      (by positivity) fun i _ =>
      (show 0 ≤ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ∧ X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i /
          scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) from by
        have hχ := sln_chi_bd p i
        have hα := sln_alpha_nonneg (X.S p) i
        have hY0 := (hY2 p x i i).1
        refine ⟨div_nonneg (mul_nonneg hχ.1 hY0) hα, ?_⟩
        rcases hα.eq_or_lt with h | h
        · rw [← h, div_zero]; positivity
        · rw [div_le_iff₀ h]
          have hd : vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i ≤
              (2 * c * scatAlpha (X.S p) i) ^ 2 := by
            rw [← testVar_norm_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (sln_diag_bd hS (hX x) i) 2
          have hαl : scatAlpha (X.S p) i ≤ n * 4 := sln_alpha_le hS i
          have e : (2 * c * scatAlpha (X.S p) i) ^ 2 = 4 * c ^ 2 * scatAlpha (X.S p) i *
              scatAlpha (X.S p) i := by ring
          rw [e] at hd
          have h1 : X.chi p i * vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i ≤
              vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i i := by nlinarith
          have h2 : 4 * c ^ 2 * scatAlpha (X.S p) i ≤ 4 * c ^ 2 * (n * 4) :=
            mul_le_mul_of_nonneg_left hαl (by positivity)
          nlinarith)
    have t2 := sln_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sln_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        sln_mul_bd (sln_mul_bd ⟨le_max_of_le_left (sln_chi_bd p i).1,
          max_le (sln_chi_bd p i).2 (sln_chi_bd p j).2⟩ (sln_wH_bd (X.S p) i j))
          (hY2 p x i j)
    have t3 := sln_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sln_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun j _ =>
        sln_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun k _ =>
          sln_mul_bd (sln_mul_bd (sln_mul_bd (sln_mul_bd (sln_chi_bd p j)
            ⟨sln_alpha_nonneg (X.S p) j, sln_alpha_le hS j⟩) (sln_wH_bd (X.S p) i j))
            (sln_wH_bd (X.S p) j k)) (hY2 p x i k)
    rw [← hn'] at t1 t2 t3
    unfold fsVar
    exact ⟨by linarith [t1.1, t2.1, t3.1], by rw [hBV]; linarith [t1.2, t2.2, t3.2]⟩
  have hm : Measurable fun q : (X.Ω × ℝ) × (ℝ × ℝ) => testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
    refine sln_tA_meas hg X.m measurable_snd
      (F := fun q f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) ?_
    have hS : ∀ a b, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => X.S v.1.1 a b :=
      fun a b => (hA.meas a b).comp measurable_fst.fst
    have hF : ∀ l, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
      fun l => (sln_F_cont _ l).measurable.comp measurable_snd
    have hY := sln_testVar_meas hS hF
    have hχ : ∀ i, Measurable fun v : ((X.Ω × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => X.chi v.1.1 i :=
      fun i => (sln_chi_meas hA i).comp measurable_fst.fst
    have hα := sln_alpha_meas hS
    have hw := sln_wH_meas hS
    unfold fsVar
    simp_rw [← testVar_norm_sq]
    fun_prop
  have h0 : ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ testAt X.N X.m X.g q.2
      (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := fun q =>
    setIntegral_nonneg (sln_box_meas _) fun x _ =>
      mul_nonneg (sln_G_bound hg _ _ _).1 (hfs q.1 x).1
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable
    (C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * BV)) (ae_of_all _ fun q => ?_), h0⟩
  rw [Real.norm_eq_abs]
  exact sln_tA_bd hg X.m q.2 fun x => by
    rw [abs_of_nonneg (hfs q.1 x).1]; exact (hfs q.1 x).2

private theorem sln_Zavg_nonneg (hA : X.Admissible) : 0 ≤ X.Zavg := by
  unfold FSData.Zavg FSData.avg
  exact mul_nonneg (by positivity) (setIntegral_nonneg hA.ev_meas fun q _ => (sln_Zint hA).2 q)

/-- The charge integrand `Σ_j χ_j (Σ_k P_{jk} ψ(r_{jk})) X'(Σ_i h_{ij}|Y'_{ij}|²)`. -/
def spatialLines_Phi (X : FSData) (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) : ℝ :=
  ∑ j, X.chi q.1 j * ((∑ k, scatP (X.S q.1) j k *
    fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) *
    testAt X.N X.m X.g q.2 (fun f => ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j))

private theorem sln_T_cont {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (A : Finset (Site N)) (j : Site N) :
    Continuous fun x => ∑ i ∈ A, wH (scatW S) i j * vecYsq S (sphereTest N R x) i j := by
  have hY := sln_testVar_cont S (sln_F_all (N := N) R)
  simp_rw [← testVar_norm_sq]
  fun_prop

private theorem sln_T_nonneg (hA : X.Admissible) (y : ℝ × ℝ) (p : X.Ω × ℝ) (j : Site X.N) :
    0 ≤ testAt X.N X.m X.g y (fun f => ∑ i, wH (scatW (X.S p)) i j * vecYsq (X.S p) f i j) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  refine sln_tA_nonneg hg _ _ fun f => Finset.sum_nonneg fun i _ => mul_nonneg
    (sln_wH_bd _ i j).1 ?_
  rw [← testVar_norm_sq]
  exact sq_nonneg _

/-- The charge integrand is measurable, nonnegative and bounded. -/
private theorem sln_Phi_good (hA : X.Admissible) (hβ : 0 ≤ X.beta) :
    Measurable (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => spatialLines_Phi X w.1 w.2) ∧
      ∃ M, ∀ q z, 0 ≤ spatialLines_Phi X q z ∧ spatialLines_Phi X q z ≤ M := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  set c := |sphereC X.N (2 ^ X.m)|
  have hc : 0 ≤ c := abs_nonneg _
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (sln_G_bound hg 0 0 0).1.trans (sln_G_bound hg 0 0 0).2
  set BT := C₀ / L₀ ^ 2 * (volume.real (torusBox X.N) * (Fintype.card (Site X.N) *
    (1 * ((Fintype.card (Site X.N) + 1) * c) ^ 2)))
  have hBT : 0 ≤ BT := by positivity
  have hT : ∀ y p j, 0 ≤ testAt X.N X.m X.g y
      (fun f => ∑ i, wH (scatW (X.S p)) i j * vecYsq (X.S p) f i j) ∧
      testAt X.N X.m X.g y (fun f => ∑ i, wH (scatW (X.S p)) i j * vecYsq (X.S p) f i j) ≤
        BT := by
    intro y p j
    refine ⟨sln_T_nonneg hA y p j, (le_abs_self _).trans (sln_tA_bd hg X.m y fun x => ?_)⟩
    have h := sln_sum_bd (Finset.univ : Finset (Site X.N)) (by positivity) fun i _ =>
      sln_mul_bd (sln_wH_bd (X.S p) i j) (show 0 ≤ vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i j
        ∧ vecYsq (X.S p) (sphereTest X.N (2 ^ X.m) x) i j ≤ ((Fintype.card (Site X.N) + 1) * c) ^ 2
        from by
          rw [← testVar_norm_sq]
          exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
            (sln_tv_bd (hA.unitary p) (fun l => sln_sph_le _ x l) i j) 2⟩)
    rw [abs_of_nonneg h.1]
    exact h.2
  refine ⟨?_, Fintype.card (Site X.N) * (1 * ((Fintype.card (Site X.N) * (1 * (X.beta / 2))) *
    BT)), fun q z => ?_⟩
  · have hS : ∀ a b, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 a b :=
      fun a b => (hA.meas a b).comp measurable_fst.fst
    have hχ : ∀ i, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.chi w.1.1 i :=
      fun i => (sln_chi_meas hA i).comp measurable_fst.fst
    have hP := sln_P_meas hS
    have hψ : ∀ r : ℝ, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ =>
        fsPsi X.beta (X.b₀ w.1.1.2 + w.2) r := fun r =>
      (sln_psi_meas _).comp (((hA.b₀_meas.comp measurable_fst.fst.snd).add
        measurable_snd).prodMk measurable_const)
    have hTm : ∀ j, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => testAt X.N X.m X.g w.1.2
        (fun f => ∑ i, wH (scatW (X.S w.1.1)) i j * vecYsq (X.S w.1.1) f i j) := by
      intro j
      refine sln_tA_meas hg X.m measurable_fst.snd
        (F := fun w f => ∑ i, wH (scatW (X.S w.1.1)) i j * vecYsq (X.S w.1.1) f i j) ?_
      have hS' : ∀ a b, Measurable fun v : (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
          X.S v.1.1.1 a b := fun a b => (hA.meas a b).comp measurable_fst.fst.fst
      have hF : ∀ l, Measurable fun v : (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) =>
          fsCplx (sphereTest X.N (2 ^ X.m) v.2) l :=
        fun l => (sln_F_cont _ l).measurable.comp measurable_snd
      have hY := sln_testVar_meas hS' hF
      have hw := sln_wH_meas hS'
      simp_rw [← testVar_norm_sq]
      fun_prop
    unfold spatialLines_Phi
    fun_prop
  · unfold spatialLines_Phi
    refine sln_sum_bd _ (by positivity) fun j _ => sln_mul_bd (sln_chi_bd q.1 j)
      (sln_mul_bd (sln_sum_bd _ (by positivity) fun k _ => sln_mul_bd
        ⟨sln_P_nonneg _ _ _, sln_P_le_one _ _ _⟩ ⟨sln_psi_nonneg hβ _ _, sln_psi_le hβ _ _⟩)
        (hT q.2 q.1 j))

private theorem sln_psi_cont (β c r : ℝ) : Continuous fun z => fsPsi β (c + z) r := by
  unfold fsPsi
  split_ifs
  · fun_prop
  · exact continuous_const

/-- `[Σ_j χ_j (Σ_k P_{jk} ψ(r_{jk})) X'(Σ_i h_{ij}|Y'_{ij}|²)] ≤ ⟨𝒵⟩`, by (44.8) [eq:FS7]. -/
private theorem sln_Phi_Z (hA : X.Admissible) (hAmb : X.Ambient) (hβ : 0 < X.beta) :
    X.brk (spatialLines_Phi X) ≤ X.Zavg := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hZ := hAmb.Z_pos.le
  obtain ⟨hZi, hZ0⟩ := sln_Zint hA
  unfold FSData.brk FSData.avg FSData.Zavg FSData.avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpt : ∀ q : (X.Ω × ℝ) × (ℝ × ℝ), 0 ≤ ∫ z in (0 : ℝ)..X.Z, spatialLines_Phi X q z ∧
      ∫ z in (0 : ℝ)..X.Z, spatialLines_Phi X q z ≤ testAt X.N X.m X.g q.2
        (fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)) := by
    intro q
    obtain ⟨-, M, hM⟩ := sln_Phi_good hA hβ.le
    refine ⟨intervalIntegral.integral_nonneg hZ fun z _ => (hM q z).1, ?_⟩
    set T : Site X.N → ℝ := fun j => testAt X.N X.m X.g q.2
      (fun f => ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j) with hTd
    have hT0 : ∀ j, 0 ≤ T j := fun j => sln_T_nonneg hA q.2 q.1 j
    have e : ∀ z, spatialLines_Phi X q z = ∑ j, ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
        fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ := fun z => by
      unfold spatialLines_Phi
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hint : ∀ j k, IntervalIntegrable (fun z => (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
        fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) volume 0 X.Z :=
      fun j k => (continuous_const.mul (sln_psi_cont _ _ _)).intervalIntegrable _ _
    have hI : ∫ z in (0 : ℝ)..X.Z, spatialLines_Phi X q z = ∑ j, ∑ k,
        (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
          ∫ z in (0 : ℝ)..X.Z, fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖ := by
      simp_rw [e]
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun j z => ∑ k,
          (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) fun j _ =>
        (continuous_finsetSum _ fun k _ => continuous_const.mul
          (sln_psi_cont _ _ _)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun k z =>
          (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖) fun k _ => hint j k]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    have hψ1 : ∀ r : ℝ, ∫ z in (0 : ℝ)..X.Z, fsPsi X.beta (X.b₀ q.1.2 + z) r ≤ 1 := by
      intro r
      rcases lt_or_ge 0 r with hr | hr
      · exact offset_integral hβ hr hZ
      · have : ∀ z, fsPsi X.beta (X.b₀ q.1.2 + z) r = 0 := fun z => by
          unfold fsPsi; rw [ite_eq_right_iff.2 fun h => absurd h (not_lt.2 hr)]
        simp [this]
    have hstep : ∫ z in (0 : ℝ)..X.Z, spatialLines_Phi X q z ≤ ∑ j, X.chi q.1 j * T j := by
      rw [hI]
      refine Finset.sum_le_sum fun j _ => ?_
      have hχT : 0 ≤ X.chi q.1 j * T j := mul_nonneg (sln_chi_bd q.1 j).1 (hT0 j)
      calc ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) *
            ∫ z in (0 : ℝ)..X.Z, fsPsi X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N j - siteVec X.N k‖
          ≤ ∑ k, (X.chi q.1 j * scatP (X.S q.1) j k * T j) * 1 := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hψ1 _) ?_
            exact mul_nonneg (mul_nonneg (sln_chi_bd q.1 j).1 (sln_P_nonneg _ _ _)) (hT0 j)
        _ = X.chi q.1 j * T j * ∑ k, scatP (X.S q.1) j k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ X.chi q.1 j * T j * 1 :=
            mul_le_mul_of_nonneg_left (sln_sumP_le _ _) hχT
        _ = X.chi q.1 j * T j := mul_one _
    refine hstep.trans ?_
    have hc : ∀ j, Continuous fun x => X.chi q.1 j *
        ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) (sphereTest X.N (2 ^ X.m) x) i j :=
      fun j => continuous_const.mul (sln_T_cont _ _ _ j)
    have hlin : ∑ j, X.chi q.1 j * T j = testAt X.N X.m X.g q.2 (fun f => ∑ j, X.chi q.1 j *
        ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j) := by
      rw [sln_tA_sum hg _ _ _ (fun j f => X.chi q.1 j *
        ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j) fun j _ => hc j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sln_tA_const_mul]
    rw [hlin]
    refine sln_tA_mono hg _ _ (continuous_finsetSum _ fun j _ => hc j) ?_ fun f => ?_
    · have hY := sln_testVar_cont (X.S q.1) (sln_F_all (N := X.N) (2 ^ X.m))
      have hcχ : Continuous fun x => fsVar (X.S q.1) (X.chi q.1)
          (fun i k => ‖testVar (X.S q.1) (fsCplx (sphereTest X.N (2 ^ X.m) x)) i k‖ ^ 2) := by
        unfold fsVar
        fun_prop
      refine hcχ.congr fun x => ?_
      congr 1
      funext i k
      exact testVar_norm_sq _ _ i k
    · have hY0 : ∀ i k, 0 ≤ vecYsq (X.S q.1) f i k := fun i k => by
        rw [← testVar_norm_sq]; exact sq_nonneg _
      unfold fsVar
      have h1 : 0 ≤ ∑ i, X.chi q.1 i * vecYsq (X.S q.1) f i i / scatAlpha (X.S q.1) i :=
        Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (sln_chi_bd q.1 i).1 (hY0 i i))
          (sln_alpha_nonneg _ _)
      have h3 : 0 ≤ ∑ i, ∑ j, ∑ k, X.chi q.1 j * scatAlpha (X.S q.1) j *
          wH (scatW (X.S q.1)) i j * wH (scatW (X.S q.1)) j k * vecYsq (X.S q.1) f i k :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sln_chi_bd q.1 j).1
            (sln_alpha_nonneg _ j)) (sln_wH_bd _ i j).1) (sln_wH_bd _ j k).1) (hY0 i k)
      have h2 : ∑ j, X.chi q.1 j * ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j ≤
          ∑ i, ∑ j, max (X.chi q.1 i) (X.chi q.1 j) * wH (scatW (X.S q.1)) i j *
            vecYsq (X.S q.1) f i j := by
        calc ∑ j, X.chi q.1 j * ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j
            = ∑ j, ∑ i, X.chi q.1 j * (wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j) := by
              simp_rw [Finset.mul_sum]
          _ = ∑ i, ∑ j, X.chi q.1 j * (wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j) :=
              Finset.sum_comm
          _ ≤ _ := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (sln_wH_bd _ i j).1) (hY0 i j)
      linarith
  refine integral_mono_of_nonneg (ae_of_all _ fun q => (hpt q).1) hZi.integrableOn
    (ae_of_all _ fun q => (hpt q).2)

end Charge

/-! ### The charge on the pieces -/

section ChargePieces

variable {X : FSData}

/-- Monotonicity of the bracket on a piece, from the inequality on the slice. -/
private theorem sln_piece_mono (hA : X.Admissible) (a : ℤ) (c : ℕ) (hZ : 0 ≤ (X.piece a c).Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good (X.piece a c) Ψ)
    (hΨ0 : ∀ q z, z ∈ Set.Icc 0 (X.piece a c).Z → 0 ≤ Ψ q z)
    (h : ∀ q z, q.1 ∈ X.sliceSet a → z ∈ Set.Icc 0 (X.piece a c).Z →
      0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) :
    (X.piece a c).brk Φ ≤ (X.piece a c).brk Ψ := by
  rw [sln_piece_congr hA a c (Ψ₂ := fun q z => if q.1 ∈ X.sliceSet a then Φ q z else 0)
    fun q hq z _ => by simp only [hq, ite_true]]
  refine sln_brk_mono0 (FSData.piece_admissible hA a c) hZ hΨ
    fun (q : (X.Ω × ℝ) × (ℝ × ℝ)) z hz => ?_
  by_cases hq : q.1 ∈ X.sliceSet a
  · simp only [hq, ite_true]; exact h q z hq hz
  · simp only [hq, ite_false]; exact ⟨le_rfl, hΨ0 q z hz⟩

private theorem sln_chY_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    (G : FSGroup N) (f : Site N → EuclideanSpace ℝ (Fin 5)) : 0 ≤ spatialLines_chY S G f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sln_wH_bd S i j).1 (by rw [← testVar_norm_sq]; exact sq_nonneg _)

/-- `X'(Σ_{i ∈ I, j ∈ J} h_{ij}|Y'_{ij}|²) ≤ Σ_{j ∈ J} X'(Σ_i h_{ij}|Y'_{ij}|²)`. -/
private theorem sln_chY_le {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) (m : ℕ) (y : ℝ × ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (G : FSGroup N) :
    testAt N m g y (spatialLines_chY S G) ≤
      ∑ j ∈ G.J, testAt N m g y (fun f => ∑ i, wH (scatW S) i j * vecYsq S f i j) := by
  rw [← sln_tA_sum hg m y G.J (fun j f => ∑ i, wH (scatW S) i j * vecYsq S f i j)
    fun j _ => sln_T_cont S _ _ j]
  refine sln_tA_mono hg m y (sln_cY S _ G) (continuous_finsetSum _ fun j _ =>
    sln_T_cont S _ _ j) fun f => ?_
  have hY0 : ∀ i k, 0 ≤ wH (scatW S) i k * vecYsq S f i k := fun i k => by
    rw [← testVar_norm_sq]; exact mul_nonneg (sln_wH_bd S i k).1 (sq_nonneg _)
  unfold spatialLines_chY
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun i _ _ => hY0 i j

/-- The charge of the direct term on the pieces, (44.8) [eq:FS7]:
`Σ_pieces [Σ ψ(R) Σ_{i ∈ I, j ∈ J} h_{ij}|Y'_{ij}|²] ≤ (2C/p)⟨𝒵⟩`. -/
theorem spatialLines_charge (hA : X.Admissible) (hAmb : X.Ambient) (hh12 : 12 ≤ X.h)
    {a c₁ pr c C₁ Cg K : ℝ} (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hpr : 0 < pr) (hCg : 0 < Cg)
    (hh : Real.logb 2 (2 / c₁) + 16 * X.h ^ 2 ≤ X.h ^ 3)
    (hAl : Real.logb 2 (2 / c₁) ≤ X.h * Real.log 2) (hσl : Real.logb 2 c₁⁻¹ ≤ X.h * Real.log 2)
    (hpσ : (2 : ℝ) ^ (-(46 * X.h ^ 2)) ≤ pr * c₁ ^ 2)
    {n : ℤ × ℕ → ℕ} {Γ : (ac : ℤ × ℕ) → Fin (n ac) → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hG : ∀ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).GroupHyp Cg (Γ ac) ∧
      (X.piece ac.1 ac.2).GroupClauses a c₁ pr c C₁ Cg K (Γ ac)) :
    ∑ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).testBrk (Γ ac) spatialLines_chY ≤
      2 * Cg / pr * X.Zavg := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨hβ0, -⟩ := sln_beta_le hh12
  have hh0 : 0 < X.h := by linarith
  obtain ⟨hΦm, M, hM⟩ := sln_Phi_good hA hβ0.le
  have hΦg : spatialProduct_good X (spatialLines_Phi X) :=
    ⟨hΦm, M, fun q z _ => by rw [abs_of_nonneg (hM q z).1]; exact (hM q z).2⟩
  have hk : 0 ≤ 2 * Cg / pr := by positivity
  have hA1 : 1 ≤ 2 / c₁ := by rw [le_div_iff₀ hc₁]; linarith
  have hpiece : ∀ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).testBrk (Γ ac) spatialLines_chY ≤
      2 * Cg / pr * (X.piece ac.1 ac.2).brk (fun q z => spatialLines_Phi X q (ac.2 + z)) := by
    intro ac hac
    obtain ⟨hGa, hCa⟩ := hG ac hac
    have hYAmb := FSData.piece_ambient hA hAmb hac
    rw [← sln_brk_smul]
    unfold FSData.testBrk
    refine sln_piece_mono hA ac.1 ac.2 hYAmb.Z_pos.le
      ⟨measurable_const.mul (hΦm.comp (measurable_fst.prodMk (measurable_const.add
        measurable_snd))), 2 * Cg / pr * M, fun (q : (X.Ω × ℝ) × (ℝ × ℝ)) z _ =>
          (abs_of_nonneg (mul_nonneg hk (hM q _).1)).le.trans
            (mul_le_mul_of_nonneg_left (hM q _).2 hk)⟩
      (fun (q : (X.Ω × ℝ) × (ℝ × ℝ)) z _ => mul_nonneg hk (hM q _).1)
      fun (q : (X.Ω × ℝ) × (ℝ × ℝ)) z hq hz => ⟨?_, ?_⟩
    · exact Finset.sum_nonneg fun t _ => mul_nonneg (sln_psi_nonneg hβ0.le _ _)
        (sln_tA_nonneg hg _ _ fun f => sln_chY_nonneg _ _ f)
    have hb : (X.piece ac.1 ac.2).b₀ q.1.2 = X.b₀ q.1.2 + ac.2 :=
      FSData.piece_b₀_of_mem hAmb ac.2 hq
    obtain ⟨-, hCt⟩ := hCa q.1 z hz
    set T : Site X.N → ℝ := fun j => testAt X.N X.m X.g q.2
      (fun f => ∑ i, wH (scatW (X.S q.1)) i j * vecYsq (X.S q.1) f i j) with hTd
    have hT0 : ∀ j, 0 ≤ T j := fun j => sln_T_nonneg hA q.2 q.1 j
    set w : Site X.N → ℝ := fun j => X.chi q.1 j * ((∑ k, scatP (X.S q.1) j k *
      fsPsi X.beta (X.b₀ q.1.2 + (ac.2 + z)) ‖siteVec X.N j - siteVec X.N k‖) * T j) with hwd
    have hw0 : ∀ j, 0 ≤ w j := fun j => mul_nonneg (sln_chi_bd q.1 j).1
      (mul_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (sln_P_nonneg _ _ _)
        (sln_psi_nonneg hβ0.le _ _)) (hT0 j))
    have hgrp : ∀ t, fsPsi (X.piece ac.1 ac.2).beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z)
        (Γ ac t q.1 z).R * testAt X.N X.m X.g q.2
          (fun f => spatialLines_chY (X.S q.1) (Γ ac t q.1 z) f) ≤
        ∑ j ∈ (Γ ac t q.1 z).J, 2 / pr * w j := by
      intro t
      obtain ⟨hR, -, hsep⟩ := sln_geom hYAmb hGa hCa hc₁ hh t q.1 z hz
      obtain ⟨-, hJ, -, -, hsep', -, -, -⟩ := hCt t
      have hψ0 := sln_psi_nonneg hβ0.le ((X.piece ac.1 ac.2).b₀ q.1.2 + z) (Γ ac t q.1 z).R
      have h1 := sln_chY_le hg X.m q.2 (X.S q.1) (Γ ac t q.1 z)
      have h2 : ∀ j ∈ (Γ ac t q.1 z).J, fsPsi (X.piece ac.1 ac.2).beta
          ((X.piece ac.1 ac.2).b₀ q.1.2 + z) (Γ ac t q.1 z).R * T j ≤ 2 / pr * w j := by
        intro j hj
        have hwin : |Real.logb 2 (Γ ac t q.1 z).R - (X.b₀ q.1.2 + (ac.2 + z))| ≤
            17 * X.h ^ 2 := by
          have := (hGa.scale t q.1 z hz).2
          rw [hb, add_assoc] at this
          have : 0 ≤ X.h ^ 2 := sq_nonneg _
          change |_| ≤ 16 * X.h ^ 2 at *
          linarith
        have hmass : pr ≤ ∑ k ∈ Finset.univ.filter (fun k => c₁ * (Γ ac t q.1 z).R ≤
            ‖siteVec X.N j - siteVec X.N k‖ ∧
            ‖siteVec X.N j - siteVec X.N k‖ ≤ 2 / c₁ * (Γ ac t q.1 z).R),
            scatP (X.S q.1) j k := by
          refine (hJ j hj).2.2.1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun k _ _ => sln_P_nonneg _ _ _)
          intro i hi
          have hiI := (Finset.mem_filter.1 hi).1
          have e : 2 * (Γ ac t q.1 z).R / c₁ = 2 / c₁ * (Γ ac t q.1 z).R := by ring
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (hsep' i hiI j (Finset.mem_union_right _ hj)).trans_eq (norm_sub_rev _ _),
            ((norm_sub_rev _ _).trans_le (hsep i hiI j hj).2.2).trans_eq e⟩
        obtain ⟨hχ, hψ⟩ := tagged_charge (X.S q.1) (h := X.h) (b₀ := X.b₀ q.1.2)
          (z := ac.2 + z) (p := pr) (σ₀ := c₁) (A := 2 / c₁) (R := (Γ ac t q.1 z).R) (i := j)
          hh0 (by have := hz.1; positivity) hpr hc₁ hc₁1 hA1 hR hAl hσl hwin hpσ hmass
        have hχ1 : X.chi q.1 j = 1 := by
          unfold FSData.chi
          simp only [hχ, ite_true]
        have hψ' : fsPsi (X.piece ac.1 ac.2).beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z)
            (Γ ac t q.1 z).R ≤ 2 / pr * ∑ k, scatP (X.S q.1) j k *
              fsPsi X.beta (X.b₀ q.1.2 + (ac.2 + z)) ‖siteVec X.N j - siteVec X.N k‖ := by
          rw [hb, add_assoc]
          exact hψ
        calc fsPsi (X.piece ac.1 ac.2).beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z)
              (Γ ac t q.1 z).R * T j
            ≤ (2 / pr * ∑ k, scatP (X.S q.1) j k *
              fsPsi X.beta (X.b₀ q.1.2 + (ac.2 + z)) ‖siteVec X.N j - siteVec X.N k‖) * T j :=
              mul_le_mul_of_nonneg_right hψ' (hT0 j)
          _ = 2 / pr * w j := by rw [hwd]; simp only; rw [hχ1]; ring
      calc fsPsi (X.piece ac.1 ac.2).beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z)
            (Γ ac t q.1 z).R * testAt X.N X.m X.g q.2
              (fun f => spatialLines_chY (X.S q.1) (Γ ac t q.1 z) f)
          ≤ fsPsi (X.piece ac.1 ac.2).beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z)
            (Γ ac t q.1 z).R * ∑ j ∈ (Γ ac t q.1 z).J, T j :=
            mul_le_mul_of_nonneg_left h1 hψ0
        _ = ∑ j ∈ (Γ ac t q.1 z).J, fsPsi (X.piece ac.1 ac.2).beta
            ((X.piece ac.1 ac.2).b₀ q.1.2 + z) (Γ ac t q.1 z).R * T j := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum h2
    have hcol : ∀ j, ∑ t ∈ Finset.univ.filter (fun t => j ∈ (Γ ac t q.1 z).J), (1 : ℝ) ≤ Cg := by
      intro j
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hGa.col_overlap q.1 z hz j
    have hsw := sln_swap_w (fun t => (Γ ac t q.1 z).J) (fun _ _ => (1 : ℝ))
      (fun j => 2 / pr * w j) (fun j => mul_nonneg (by positivity) (hw0 j)) hcol
    simp only [one_mul] at hsw
    calc ∑ t, fsPsi (X.piece ac.1 ac.2).beta ((X.piece ac.1 ac.2).b₀ q.1.2 + z)
          (Γ ac t q.1 z).R * testAt X.N X.m X.g q.2
            (fun f => spatialLines_chY (X.S q.1) (Γ ac t q.1 z) f)
        ≤ ∑ t, ∑ j ∈ (Γ ac t q.1 z).J, 2 / pr * w j := Finset.sum_le_sum fun t _ => hgrp t
      _ ≤ Cg * ∑ j, 2 / pr * w j := hsw
      _ = 2 * Cg / pr * spatialLines_Phi X q (ac.2 + z) := by
          rw [← Finset.mul_sum]
          unfold spatialLines_Phi
          rw [hwd]
          ring
  calc ∑ ac ∈ X.pieceIdx, (X.piece ac.1 ac.2).testBrk (Γ ac) spatialLines_chY
      ≤ ∑ ac ∈ X.pieceIdx, 2 * Cg / pr *
          (X.piece ac.1 ac.2).brk (fun q z => spatialLines_Phi X q (ac.2 + z)) :=
        Finset.sum_le_sum hpiece
    _ = 2 * Cg / pr * X.brk (spatialLines_Phi X) := by
        rw [FSData.brk_pieces hA hAmb _ hΦg, Finset.mul_sum]
    _ ≤ 2 * Cg / pr * X.Zavg :=
        mul_le_mul_of_nonneg_left (sln_Phi_Z hA hAmb hβ0) hk

end ChargePieces

/-! ### The remote term and the optimization in `ε` -/

section Assembly

/-- `V ≤ εA + B/ε` for all `ε > 0` gives `V ≤ 2√(AB)`. -/
private theorem sln_sqrt {V A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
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

/-- The remote term is a small multiple of `𝓑⁻⁴`: `3𝓑² C 𝓑⁻¹⁸ ≤ (c₂/16) 𝓑⁻⁴` for
`𝓑 ≥ max(1, 48C/c₂)`. -/
private theorem spatialLines_remote_small {x Cpe c₂ : ℝ} (hx : 1 ≤ x) (hc₂ : 0 < c₂) (hC : 0 < Cpe)
    (hxB : 48 * Cpe / c₂ ≤ x) :
    3 * x ^ 2 * (Cpe * x ^ (-(18 : ℝ))) ≤ c₂ / 16 * x ^ (-(4 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have e18 : x ^ (-(18 : ℝ)) = (x ^ 18)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e18, e4]
  have h48 : 48 * Cpe ≤ c₂ * x := by rw [div_le_iff₀ hc₂] at hxB; linarith
  have hx12 : x ≤ x ^ 12 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 12 := pow_le_pow_right₀ hx (by norm_num)
  have key : 48 * Cpe ≤ c₂ * x ^ 12 := h48.trans (mul_le_mul_of_nonneg_left hx12 hc₂.le)
  rw [show 3 * x ^ 2 * (Cpe * (x ^ 18)⁻¹) = 3 * Cpe / x ^ 16 by field_simp,
    show c₂ / 16 * (x ^ 4)⁻¹ = c₂ / (16 * x ^ 4) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < x ^ 4 := by positivity
  calc 3 * Cpe * (16 * x ^ 4) = 48 * Cpe * x ^ 4 := by ring
    _ ≤ c₂ * x ^ 12 * x ^ 4 := mul_le_mul_of_nonneg_right key this.le
    _ = c₂ * x ^ 16 := by ring

variable {Y : FSData} {a c₁ pr c C₁ Cg K : ℝ} {n : ℕ} {Γ : Fin n → Y.Ω × ℝ → ℝ → FSGroup Y.N}

/-- (44.11) [eq:FS10] is monotone in the constant. -/
private theorem sln_GH_mono (hAmb : Y.Ambient) (hFF : 0 ≤ Y.FF) (hβ : 0 ≤ Y.beta) {C' : ℝ}
    (hCC : Cg ≤ C') (hG : Y.GroupHyp Cg Γ) : Y.GroupHyp C' Γ := by
  have hD : 0 ≤ Y.D := by linarith [hAmb.D_ge]
  have hR : ∀ t p z, z ∈ Set.Icc 0 Y.Z → 0 ≤ (Γ t p z).R := fun t p z hz => by
    obtain ⟨⟨k, hk⟩, -⟩ := hG.scale t p z hz
    rw [hk]; positivity
  refine ⟨hG.scale, fun t p z hz i hi => ?_, fun t p z hz j hj => ?_,
    fun t p z hz => (hG.aperture t p z hz).trans (mul_le_mul_of_nonneg_right hCC hD),
    fun p z hz i => (hG.row_overlap p z hz i).trans hCC,
    fun p z hz j => (hG.col_overlap p z hz j).trans hCC,
    fun p z hz R x => (hG.cells p z hz R x).trans hCC, hG.meas_R, hG.meas_ρ, hG.meas_o,
    hG.meas_sets, hG.mass.trans (mul_le_mul_of_nonneg_right hCC hFF)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hG.rows t p z hz i hi
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hCC (hR t p z hz)),
      h4.trans (mul_le_mul_of_nonneg_right hCC (sln_Q_nonneg hβ _ _))⟩
  · exact (hG.cols t p z hz j hj).trans (mul_le_mul_of_nonneg_right hCC (hR t p z hz))

/-- The fibre bound (44.12) [eq:FS11] for the entries `U = C'_{I,J}` of the groups, with
constant `C' ≥ 4/c₁`. -/
private theorem sln_fibre_grp (hAmb : Y.Ambient) (hA : Y.Admissible) (hG : Y.GroupHyp Cg Γ)
    (hC : Y.GroupClauses a c₁ pr c C₁ Cg K Γ) (hc₁ : 0 < c₁)
    (hh : Real.logb 2 (2 / c₁) + 16 * Y.h ^ 2 ≤ Y.h ^ 3) {C' : ℝ} (h4 : 4 / c₁ ≤ C') :
    ∀ t p z, z ∈ Set.Icc 0 Y.Z → ∀ (x : ℝ × ℝ) (cc : Site Y.N → ℂ),
      ∑ i ∈ (Γ t p z).I, ((Γ t p z).ρ i)⁻¹ *
          ‖∑ j ∈ (Γ t p z).J, cc j • fsCom (Y.S p) (sphereTest Y.N (2 ^ Y.m) x) i j‖ ^ 2 ≤
        C' ^ 2 * (Γ t p z).R ^ 2 * sphereLam Y.N (2 ^ Y.m) x (siteEmb (Γ t p z).o) *
          ∑ j ∈ (Γ t p z).J, ‖cc j‖ ^ 2 := by
  intro t p z hz x cc
  obtain ⟨hR, hRm, -⟩ := sln_geom hAmb hG hC hc₁ hh t p z hz
  obtain ⟨-, hCt⟩ := hC p z hz
  obtain ⟨hρ, -, -, hdist, -, -, -, -⟩ := hCt t
  have e : ∑ i ∈ (Γ t p z).I, ((Γ t p z).ρ i)⁻¹ *
      ‖∑ j ∈ (Γ t p z).J, cc j • fsCom (Y.S p) (sphereTest Y.N (2 ^ Y.m) x) i j‖ ^ 2 =
      ∑ i ∈ (Γ t p z).I,
        ‖∑ j ∈ (Γ t p z).J, cc j • fsCom (Y.S p) (sphereTest Y.N (2 ^ Y.m) x) i j‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [hρ i hi, inv_one, one_mul]
  rw [e]
  have hd : ∀ u ∈ (Γ t p z).I ∪ (Γ t p z).J,
      ‖siteVec Y.N u - siteVec Y.N (Γ t p z).o‖ ≤ (Γ t p z).R / c₁ := by
    intro u hu
    refine hdist u ?_
    rcases Finset.mem_union.1 hu with h | h
    · simp [h]
    · simp [h]
  have hrm : (Γ t p z).R / c₁ ≤ 2 ^ Y.m := by
    refine le_trans ?_ hRm
    rw [mul_div_assoc]
    have : 0 ≤ (Γ t p z).R / c₁ := by positivity
    linarith
  refine (spatialLines_fibre (hA.unitary p) hAmb.scale x hd hrm cc).trans ?_
  have hlam := (sphereLam_pos Y.N (by positivity : (0 : ℝ) < 2 ^ Y.m) x
    (siteEmb (Γ t p z).o)).le
  have hs : 0 ≤ ∑ j ∈ (Γ t p z).J, ‖cc j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h16 : 16 / c₁ ^ 2 ≤ C' ^ 2 := by
    have h0 : 0 ≤ 4 / c₁ := by positivity
    calc 16 / c₁ ^ 2 = (4 / c₁) ^ 2 := by ring
      _ ≤ C' ^ 2 := pow_le_pow_left₀ h0 h4 2
  have e2 : 16 * ((Γ t p z).R / c₁) ^ 2 = 16 / c₁ ^ 2 * (Γ t p z).R ^ 2 := by ring
  rw [e2]
  have hR2 : 0 ≤ (Γ t p z).R ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h16 hR2) hlam) hs

end Assembly

section FS7a1

variable {c₀ CH : ℝ} {Kap : ℝ → ℝ → ℝ → ℝ → ℝ} {X : ℕ → FSData}

/-- (44.19) [eq:FS18] on the pieces `X[a, c]` of `spatial_groups`: the lower line with
`c₂ = p c₁² c_m/4`, the upper line `≤ C(1 + K_ap D)𝓕`, the bound `[Σ ψ(R)‖U‖²] ≤ C𝓕`, and the
direct and remote terms of the test of §44.1.6 [step:FS6], with `K_ap = Kap a A δ ξ` the value
of (44.18) [eq:FS17] in `GroupClauses`. -/
theorem spatial_lines (hc₀ : 0 < c₀) (hX : SpatialHyp c₀ CH Kap X)
    (hZ : Tendsto (fun j => (X j).D * (X j).Zavg / (X j).FF) atTop (𝓝 0)) :
    ∃ a A δ ξ c₁ pr c C₁ Cg cm C₁₈ Cd : ℝ, 0 < a ∧ a < 1 ∧ 1 ≤ A ∧ 0 < δ ∧ 0 < ξ ∧ 0 < c₁ ∧
      c₁ < 1 ∧ 0 < pr ∧ 0 < c ∧ 0 < C₁ ∧ 0 < Cg ∧ 0 < cm ∧ 0 < C₁₈ ∧ 0 < Cd ∧
      0 ≤ Kap a A δ ξ ∧
      ∀ᶠ j in atTop, ∃ (n : ℤ × ℕ → ℕ)
        (Γ : (ac : ℤ × ℕ) → Fin (n ac) → (X j).Ω × ℝ → ℝ → FSGroup (X j).N),
        (∀ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).GroupHyp Cg (Γ ac) ∧
          ((X j).piece ac.1 ac.2).GroupClauses a c₁ pr c C₁ Cg (Kap a A δ ξ) (Γ ac)) ∧
        pr * c₁ ^ 2 * cm / 4 * (X j).FF ≤
          ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac) fsLineL ∧
        ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac) fsLineU ≤
          C₁₈ * (1 + Kap a A δ ξ * (X j).D) * (X j).FF ∧
        ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac) fsLineL ≤
          C₁₈ * (X j).FF ∧
        ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac) fsLineL ≤
          pr * c₁ ^ 2 * cm / 64 * (X j).FF +
            Cd * Real.sqrt ((1 + Kap a A δ ξ * (X j).D) * (X j).FF * (X j).Zavg) +
          ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac)
            (fun S G f => fsNear S (X j).Bp G f) := by
  obtain ⟨a, A, δ, ξ, c₁, pr, c, C₁, Cg, cm, ha, ha1, hA1, hδ, hξ, hc₁, hc₁1, hpr, hc, hC₁,
    hCg, hcm, hev⟩ := spatial_groups hc₀ hX hZ
  set K := Kap a A δ ξ with hKd
  set Cg' := max Cg (4 / c₁) with hCg'd
  have hCg' : 0 < Cg' := lt_of_lt_of_le hCg (le_max_left _ _)
  obtain ⟨Cpe, h₀, hCpe, hPE⟩ := product_estimate Cg' hCg'
  set C₁₈ := 16 * Cg / c₁ ^ 2 with hC₁₈d
  set Cχ := 2 * Cg / pr with hCχd
  set c₂ := pr * c₁ ^ 2 * cm / 4 with hc₂d
  have hC₁₈ : 0 < C₁₈ := by positivity
  have hCχ : 0 < Cχ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  -- `K ≥ 0`: otherwise (44.18) [eq:FS17] leaves no groups and the central mass vanishes
  have hK : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    obtain ⟨j, ⟨n, Γ, hGC, hcen⟩, hmass, hAmb⟩ := (hev.and (hX.mass.and hX.ambient)).exists
    have hzero : ∀ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).brk (fun q z =>
        ∑ t, ∑ j' ∈ (Γ ac t q.1 z).J, ((X j).piece ac.1 ac.2).G q.2 j' *
          fsQ (X j).beta (((X j).piece ac.1 ac.2).b₀ q.1.2 + z) (Γ ac t q.1 z).R *
            scatAlpha ((X j).S q.1) j') = 0 := by
      intro ac hac
      have hYAmb := FSData.piece_ambient (hX.adm j) hAmb hac
      refine sln_brk_zero hYAmb.Z_pos.le fun q z hz => Finset.sum_eq_zero fun t _ => ?_
      exfalso
      obtain ⟨-, hCt⟩ := (hGC ac hac).2 q.1 z hz
      obtain ⟨-, -, -, -, -, -, -, hKs⟩ := hCt t
      have h1 := le_trans (add_nonneg (Finset.sum_nonneg fun i _ => sln_alpha_nonneg _ _)
          (Finset.sum_nonneg fun i _ => sln_alpha_nonneg _ _)) hKs
      have h2 : K * (X j).D < 0 := mul_neg_of_neg_of_pos hneg (by linarith [hAmb.D_ge])
      exact absurd h1 (not_le.2 h2)
    rw [Finset.sum_eq_zero hzero] at hcen
    have hBp : 0 < (X j).Bp := by linarith [hAmb.D_ge, hAmb.D_le]
    have hFF : 0 < (X j).FF := lt_of_lt_of_le (Real.rpow_pos_of_pos hBp _) hmass.1
    nlinarith [mul_pos hcm hFF]
  refine ⟨a, A, δ, ξ, c₁, pr, c, C₁, Cg, cm, C₁₈, Real.sqrt (C₁₈ * Cχ), ha, ha1, hA1, hδ, hξ,
    hc₁, hc₁1, hpr, hc, hC₁, hCg, hcm, hC₁₈, Real.sqrt_pos.2 (mul_pos hC₁₈ hCχ), hK, ?_⟩
  set L₁ := Real.logb 2 (2 / c₁)
  set L₂ := Real.logb 2 c₁⁻¹
  set L₃ := Real.logb 2 (pr * c₁ ^ 2)
  set H := max h₀ (17 + 2 * |L₁| + 2 * |L₂| + |L₃|) with hHd
  filter_upwards [hev, hX.ambient, hX.mass,
    (Real.tendsto_log_atTop.comp hX.scale).eventually_ge_atTop H,
    hX.scale.eventually_ge_atTop (max 1 (48 * Cpe / c₂))] with j hspa hAmb hmass hh hB
  obtain ⟨n, Γ, hGC, hcen⟩ := hspa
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
  have h3 : L₁ + 16 * (X j).h ^ 2 ≤ (X j).h ^ 3 := by
    have h17 : 17 ≤ (X j).h := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h17 (sq_nonneg (X j).h)]
  have hl2 := Real.log_two_gt_d9
  have hAl : L₁ ≤ (X j).h * Real.log 2 := by nlinarith
  have hσl : L₂ ≤ (X j).h * Real.log 2 := by nlinarith
  have hpσ : (2 : ℝ) ^ (-(46 * (X j).h ^ 2)) ≤ pr * c₁ ^ 2 := by
    have hexp : -(46 * (X j).h ^ 2) ≤ L₃ := by nlinarith
    calc (2 : ℝ) ^ (-(46 * (X j).h ^ 2)) ≤ (2 : ℝ) ^ L₃ :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ = pr * c₁ ^ 2 := Real.rpow_logb two_pos (by norm_num) (by positivity)
  obtain ⟨hβ0, -⟩ := sln_beta_le h12
  have hZ0 := hAmb.Z_pos.le
  have hFF0 : 0 ≤ (X j).FF := sln_FF_nonneg hA hZ0 hβ0.le
  have hD : 1 ≤ (X j).D := hAmb.D_ge
  have hKD : 0 ≤ 1 + K * (X j).D := by nlinarith
  have hZav : 0 ≤ (X j).Zavg := sln_Zavg_nonneg hA
  have hpc : ∀ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).Admissible ∧
      ((X j).piece ac.1 ac.2).Ambient := fun ac hac =>
    ⟨FSData.piece_admissible hA ac.1 ac.2, FSData.piece_ambient hA hAmb hac⟩
  have hFFs := FSData.FF_pieces hA hAmb
  refine ⟨n, Γ, hGC, ?_, ?_, ?_, ?_⟩
  · -- the lower line
    calc pr * c₁ ^ 2 * cm / 4 * (X j).FF = pr * c₁ ^ 2 / 4 * (cm * (X j).FF) := by ring
      _ ≤ pr * c₁ ^ 2 / 4 * ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).brk (fun q z =>
          ∑ t, ∑ j' ∈ (Γ ac t q.1 z).J, ((X j).piece ac.1 ac.2).G q.2 j' *
            fsQ (X j).beta (((X j).piece ac.1 ac.2).b₀ q.1.2 + z) (Γ ac t q.1 z).R *
              scatAlpha ((X j).S q.1) j') := mul_le_mul_of_nonneg_left hcen (by positivity)
      _ = ∑ ac ∈ (X j).pieceIdx, pr * c₁ ^ 2 / 4 * ((X j).piece ac.1 ac.2).brk (fun q z =>
          ∑ t, ∑ j' ∈ (Γ ac t q.1 z).J, ((X j).piece ac.1 ac.2).G q.2 j' *
            fsQ (X j).beta (((X j).piece ac.1 ac.2).b₀ q.1.2 + z) (Γ ac t q.1 z).R *
              scatAlpha ((X j).S q.1) j') := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun ac hac => sln_piece_low (hpc ac hac).1 (hpc ac hac).2
          (hGC ac hac).1 (hGC ac hac).2 hc₁ hpr h12 h3
  · -- the upper line
    rw [hFFs, Finset.mul_sum]
    exact Finset.sum_le_sum fun ac hac => (sln_piece_up (hpc ac hac).1 (hpc ac hac).2
      (hGC ac hac).1 (hGC ac hac).2 hc₁ hK h12 h3).1
  · rw [hFFs, Finset.mul_sum]
    exact Finset.sum_le_sum fun ac hac => (sln_piece_up (hpc ac hac).1 (hpc ac hac).2
      (hGC ac hac).1 (hGC ac hac).2 hc₁ hK h12 h3).2
  · -- the direct, remote and near terms
    have hrem : ∀ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).brk (fun q z => ∑ t,
        fsPsi ((X j).piece ac.1 ac.2).beta (((X j).piece ac.1 ac.2).b₀ q.1.2 + z)
          (Γ ac t q.1 z).R * |testAt ((X j).piece ac.1 ac.2).N ((X j).piece ac.1 ac.2).m
            ((X j).piece ac.1 ac.2).g q.2 (fun f => spatialLines_rem (((X j).piece ac.1 ac.2).S q.1)
              ((X j).piece ac.1 ac.2).Bp (Γ ac t q.1 z) f)|) ≤ Cpe * (X j).Bp ^ (-(18 : ℝ)) := by
      intro ac hac
      obtain ⟨hYA, hYAmb⟩ := hpc ac hac
      have hYFF := sln_FF_nonneg hYA hYAmb.Z_pos.le hβ0.le
      have hGH := sln_GH_mono hYAmb hYFF hβ0.le (le_max_left Cg (4 / c₁)) (hGC ac hac).1
      exact (hPE _ hYA hYAmb hh₀ (n ac) (Γ ac) hGH).2
        (fun p _ _ f i₁ i₂ => fsCom (((X j).piece ac.1 ac.2).S p) f i₁ i₂)
        (sln_fibre_grp hYAmb hYA (hGC ac hac).1 (hGC ac hac).2 hc₁ h3 (le_max_right _ _))
    have hremsum : ∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).brk (fun q z => ∑ t,
        fsPsi ((X j).piece ac.1 ac.2).beta (((X j).piece ac.1 ac.2).b₀ q.1.2 + z)
          (Γ ac t q.1 z).R * |testAt ((X j).piece ac.1 ac.2).N ((X j).piece ac.1 ac.2).m
            ((X j).piece ac.1 ac.2).g q.2 (fun f => spatialLines_rem (((X j).piece ac.1 ac.2).S q.1)
              ((X j).piece ac.1 ac.2).Bp (Γ ac t q.1 z) f)|) ≤ c₂ / 16 * (X j).FF := by
      have hBp1 : 1 ≤ (X j).Bp := (le_max_left _ _).trans hB
      refine (Finset.sum_le_sum hrem).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard := FSData.pieceIdx_card hAmb
      have h18 : 0 ≤ Cpe * (X j).Bp ^ (-(18 : ℝ)) :=
        mul_nonneg hCpe.le (Real.rpow_nonneg (by linarith) _)
      calc ((X j).pieceIdx.card : ℝ) * (Cpe * (X j).Bp ^ (-(18 : ℝ)))
          ≤ 3 * (X j).Bp ^ 2 * (Cpe * (X j).Bp ^ (-(18 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard h18
        _ ≤ c₂ / 16 * (X j).Bp ^ (-(4 : ℝ)) :=
            spatialLines_remote_small hBp1 hc₂ hCpe ((le_max_right _ _).trans hB)
        _ ≤ c₂ / 16 * (X j).FF := mul_le_mul_of_nonneg_left hmass.1 (by positivity)
    have hchi := spatialLines_charge hA hAmb h12 hc₁ hc₁1.le hpr hCg h3 hAl hσl hpσ (K := K) hGC
    have hε : ∀ ε : ℝ, 0 < ε →
        (∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac) fsLineL) -
          (∑ ac ∈ (X j).pieceIdx, ((X j).piece ac.1 ac.2).testBrk (Γ ac)
            (fun S G f => fsNear S (X j).Bp G f)) - c₂ / 16 * (X j).FF ≤
          ε * (C₁₈ * (1 + K * (X j).D) * (X j).FF / 2) + Cχ * (X j).Zavg / 2 / ε := by
      intro ε hε
      have hsplit : ∀ ac ∈ (X j).pieceIdx,
          ((X j).piece ac.1 ac.2).testBrk (Γ ac) fsLineL ≤
            ((X j).piece ac.1 ac.2).testBrk (Γ ac) (fun S G f => fsNear S (X j).Bp G f) +
            ε / 2 * (C₁₈ * (1 + K * (X j).D)) * ((X j).piece ac.1 ac.2).FF +
            1 / (2 * ε) * ((X j).piece ac.1 ac.2).testBrk (Γ ac) spatialLines_chY +
            ((X j).piece ac.1 ac.2).brk (fun q z => ∑ t,
              fsPsi ((X j).piece ac.1 ac.2).beta (((X j).piece ac.1 ac.2).b₀ q.1.2 + z)
              (Γ ac t q.1 z).R * |testAt ((X j).piece ac.1 ac.2).N ((X j).piece ac.1 ac.2).m
                ((X j).piece ac.1 ac.2).g q.2
                (fun f => spatialLines_rem (((X j).piece ac.1 ac.2).S q.1)
                  ((X j).piece ac.1 ac.2).Bp (Γ ac t q.1 z) f)|) := fun ac hac =>
        sln_piece_split (hpc ac hac).1 (hpc ac hac).2 (hGC ac hac).1 (hGC ac hac).2 hc₁ hK h12
          h3 hε
      have hsum := Finset.sum_le_sum hsplit
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      rw [← hFFs] at hsum
      have hc1 : 0 ≤ 1 / (2 * ε) := by positivity
      have hY := mul_le_mul_of_nonneg_left hchi hc1
      have e1 : 1 / (2 * ε) * (2 * Cg / pr * (X j).Zavg) = Cχ * (X j).Zavg / 2 / ε := by
        rw [hCχd]; field_simp
      have e2 : ε / 2 * (C₁₈ * (1 + K * (X j).D)) * (X j).FF =
          ε * (C₁₈ * (1 + K * (X j).D) * (X j).FF / 2) := by ring
      linarith
    have hfin := sln_sqrt (by positivity) (by positivity) hε
    have e : 2 * Real.sqrt (C₁₈ * (1 + K * (X j).D) * (X j).FF / 2 * (Cχ * (X j).Zavg / 2)) =
        Real.sqrt (C₁₈ * Cχ) * Real.sqrt ((1 + K * (X j).D) * (X j).FF * (X j).Zavg) := by
      have h0 : 0 ≤ (1 + K * (X j).D) * (X j).FF * (X j).Zavg := by positivity
      have h1 : 0 ≤ C₁₈ * Cχ := by positivity
      have e' : C₁₈ * (1 + K * (X j).D) * (X j).FF / 2 * (Cχ * (X j).Zavg / 2) =
          (Real.sqrt (C₁₈ * Cχ) * Real.sqrt ((1 + K * (X j).D) * (X j).FF * (X j).Zavg) / 2) ^ 2
          := by
        rw [div_pow, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1]
        ring
      rw [e', Real.sqrt_sq (by positivity)]
      ring
    rw [e] at hfin
    have e3 : pr * c₁ ^ 2 * cm / 64 = c₂ / 16 := by rw [hc₂d]; ring
    rw [e3]
    linarith

end FS7a1

end Anderson2D.Variation
