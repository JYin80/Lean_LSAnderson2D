module

public import Anderson2D.Profiles.SpatialRows
public import Anderson2D.Profiles.SpatialTest

/-!
# The product estimate of the spatial lower bound, (44.11)–(44.13)

Groups of rows and columns with the data (44.11), and the product estimate (44.13): the near
part of the test on the rows of the groups is bounded by the spatial variation, and the remote
pairing with `B = S - 1` is small.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- One group of §44.1.3: the dyadic scale `R`, the cell point `o`, the rows `I`, the
columns `J`, the portions `L₁, L₂` of §44.1.5 (empty in §44.1.4) and the
row numbers `ρ`. -/
structure FSGroup (N : ℕ) where
  /-- The common dyadic row radius. -/
  R : ℝ
  /-- The cell point. -/
  o : Site N
  /-- The rows. -/
  I : Finset (Site N)
  /-- The columns. -/
  J : Finset (Site N)
  /-- The first portion. -/
  L₁ : Finset (Site N)
  /-- The second portion. -/
  L₂ : Finset (Site N)
  /-- The row numbers. -/
  ρ : Site N → ℝ

namespace FSData

open scoped Classical

variable (X : FSData)

/-- The data (44.11) of a family of groups `Γ t p z` (`t < n`), selected at each
(sample, time) and offset, independently of the centre, with measurable selections. -/
structure GroupHyp (Cg : ℝ) {n : ℕ} (Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N) : Prop where
  /-- Dyadic scales in the window `16h²`. -/
  scale : ∀ t p z, z ∈ Set.Icc 0 X.Z → (∃ k : ℕ, (Γ t p z).R = 2 ^ k) ∧
    |Real.logb 2 (Γ t p z).R - (X.b₀ p.2 + z)| ≤ 16 * X.h ^ 2
  /-- Rows: `0 < ρ_i ≤ 1`, `r_{io} ≤ C R`, `E_i ≤ C Q(R)`. -/
  rows : ∀ t p z, z ∈ Set.Icc 0 X.Z → ∀ i ∈ (Γ t p z).I,
    0 < (Γ t p z).ρ i ∧ (Γ t p z).ρ i ≤ 1 ∧
    ‖siteVec X.N i - siteVec X.N (Γ t p z).o‖ ≤ Cg * (Γ t p z).R ∧
    fsE (X.S p) X.beta (X.b₀ p.2 + z) i ≤ Cg * fsQ X.beta (X.b₀ p.2 + z) (Γ t p z).R
  /-- Columns: `r_{jo} ≤ C R`. -/
  cols : ∀ t p z, z ∈ Set.Icc 0 X.Z → ∀ j ∈ (Γ t p z).J,
    ‖siteVec X.N j - siteVec X.N (Γ t p z).o‖ ≤ Cg * (Γ t p z).R
  /-- `Σ_{i ∈ I} ρ_i α_i ≤ C D`. -/
  aperture : ∀ t p z, z ∈ Set.Icc 0 X.Z →
    ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i * scatAlpha (X.S p) i ≤ Cg * X.D
  /-- `Σ_{groups ∋ i} ρ_i ≤ C`. -/
  row_overlap : ∀ p z, z ∈ Set.Icc 0 X.Z → ∀ i,
    ∑ t ∈ Finset.univ.filter (fun t => i ∈ (Γ t p z).I), (Γ t p z).ρ i ≤ Cg
  /-- Each column is in at most `C` groups. -/
  col_overlap : ∀ p z, z ∈ Set.Icc 0 X.Z → ∀ j,
    ((Finset.univ.filter (fun t => j ∈ (Γ t p z).J)).card : ℝ) ≤ Cg
  /-- At most `C` groups at each cell and scale. -/
  cells : ∀ p z, z ∈ Set.Icc 0 X.Z → ∀ (R : ℝ) (x : Site X.N),
    ((Finset.univ.filter (fun t => (Γ t p z).R = R ∧
      ‖siteVec X.N (Γ t p z).o - siteVec X.N x‖ ≤ R)).card : ℝ) ≤ Cg
  /-- Measurable scales. -/
  meas_R : ∀ t, Measurable fun w : (X.Ω × ℝ) × ℝ => (Γ t w.1 w.2).R
  /-- Measurable row numbers. -/
  meas_ρ : ∀ t i, Measurable fun w : (X.Ω × ℝ) × ℝ => (Γ t w.1 w.2).ρ i
  /-- Measurable cell points. -/
  meas_o : ∀ t k, MeasurableSet {w : (X.Ω × ℝ) × ℝ | (Γ t w.1 w.2).o = k}
  /-- Measurable index sets. -/
  meas_sets : ∀ t (s : Finset (Site X.N)),
    MeasurableSet {w : (X.Ω × ℝ) × ℝ | (Γ t w.1 w.2).I = s} ∧
    MeasurableSet {w : (X.Ω × ℝ) × ℝ | (Γ t w.1 w.2).J = s} ∧
    MeasurableSet {w : (X.Ω × ℝ) × ℝ | (Γ t w.1 w.2).L₁ = s} ∧
    MeasurableSet {w : (X.Ω × ℝ) × ℝ | (Γ t w.1 w.2).L₂ = s}
  /-- The last line of (44.11): `[Σ ψ(R) G_o R² Σ_{i ∈ I} ρ_i α_i] ≤ C 𝓕`. -/
  mass : X.brk (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
    X.G q.2 (Γ t q.1 z).o * (Γ t q.1 z).R ^ 2 *
      ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i * scatAlpha (X.S q.1) i) ≤ Cg * X.FF

end FSData

/-! ### Kernel facts on the continuous torus, (42.1) [eq:Y1] and (42.13) [eq:SG5] -/

section Kernel

private theorem spp_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem spp_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem spp_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem spp_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (spp_box_sub N)) (spp_cpt N).measure_lt_top

private theorem spp_box2_fin (N : ℕ) : volume (torusBox N ×ˢ torusBox N) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (spp_box_fin N) (spp_box_fin N)

private theorem spp_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

/-- A bounded measurable function times a continuous one is integrable on the box. -/
private theorem spp_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (spp_intOn_bdd (spp_box_fin N) hψ hB) hu.continuousOn
    (spp_box_meas N) (spp_cpt N) (spp_box_sub N)

/-- A bounded measurable function times a continuous one is integrable on the square of the
box. -/
private theorem spp_int2 (N : ℕ) {ψ u : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N ×ˢ torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (spp_intOn_bdd (spp_box2_fin N) hψ hB) hu.continuousOn
    ((spp_box_meas N).prod (spp_box_meas N)) ((spp_cpt N).prod (spp_cpt N))
    (Set.prod_mono (spp_box_sub N) (spp_box_sub N))

private theorem spp_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (torusBox N ×ˢ torusBox N)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF

private theorem spp_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem spp_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (t - c) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hf.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

/-- The mass of a torus density at a shifted argument: `∫_y g(y − x) dy = 1`. -/
private theorem spp_dens_shift {N : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB : ∀ x, |g x| ≤ C₀ / L ^ 2 := fun x => by
    rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x
  have i1 : IntegrableOn (fun x => g (x - y)) (torusBox N) :=
    spp_intOn_bdd (spp_box_fin N) (hg.meas.comp (measurable_id.sub measurable_const))
      (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := spp_intOn_bdd (spp_box_fin N) hg.meas hB
  rw [← hg.mass]
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  have p1 : ∀ a b, g (a + N, b) = g (a, b) := fun a b => by
    simpa using (hg.periodic (a, b)).1
  have p2 : ∀ a b, g (a, b + N) = g (a, b) := fun a b => by
    simpa using (hg.periodic (a, b)).2
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a - y.1, b) := by
        congr 1
        funext a
        exact spp_ico_shift hN (fun b => g (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        spp_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

private theorem spp_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := spp_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem spp_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (spp_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem spp_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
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
  exact continuous_parametric_integral_of_continuous hf (spp_cpt N)

private theorem spp_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact spp_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine spp_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      spp_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem spp_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (spp_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem spp_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (spp_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

/-- `P_n` has mass one in its first variable. -/
private theorem spp_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [spp_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)]
    · simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact ih z
    · have hc : Continuous (Function.uncurry fun x y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
        (spp_lam_cont N hR).mul ((spp_kerP_cont1 N n z).comp continuous_snd)
      exact (hc.continuousOn.integrableOn_compact ((spp_cpt N).prod (spp_cpt N))).mono_set
        (Set.prod_mono (spp_box_sub N) (spp_box_sub N))

end Kernel

/-! ### The kernel `G_{n,y}` of (42.13) [eq:SG5] -/

section GKer

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem spp_g_abs (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
private theorem spp_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((spp_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `0 ≤ G_{n,y}(x) ≤ ‖g‖_∞`. -/
private theorem spp_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (spp_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (spp_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((spp_kerP_cont1 N n x).continuousOn.integrableOn_compact (spp_cpt N)).mono_set
        (spp_box_sub N)
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (spp_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) (fun z => spp_g_abs hg _)
            (spp_kerP_cont1 N n x)) (Integrable.const_mul hPi _) (spp_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (spp_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, spp_kerP_left, mul_one]

private theorem spp_G_abs (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    |gKer N n g y x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (spp_G_bound hg n y x).1]; exact (spp_G_bound hg n y x).2

private theorem spp_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  spp_int1 N (ψ := fun x => gKer N n g y x)
    ((spp_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => spp_G_abs hg n y x) hu

private theorem spp_G_int2 (hg : TorusDensity N C₀ L g) (n : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 * u p.2)
      (torusBox N ×ˢ torusBox N) :=
  spp_int2 N (ψ := fun p => gKer N n g p.1 p.2) (u := fun p => u p.2) (spp_G_meas hg n)
    (fun p => spp_G_abs hg n p.1 p.2) (hu.comp continuous_snd)

/-- `∫_y G_{n,y}(x) dy = 1`. -/
private theorem spp_G_mass (hg : TorusDensity N C₀ L g) (n : ℕ) (x : ℝ × ℝ) :
    ∫ y in torusBox N, gKer N n g y x = 1 := by
  cases n with
  | zero => exact spp_dens_shift hg x
  | succ n =>
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    rw [spp_swap N (F := fun y z => g (y - z) * kerP N n z x)]
    · simp only [integral_mul_const, spp_dens_shift hg, one_mul]
      exact spp_kerP_left N n x
    · exact spp_int2 N (ψ := fun p => g (p.1 - p.2)) (u := fun p => kerP N n p.2 x)
        (hg.meas.comp (measurable_fst.sub measurable_snd)) (fun p => spp_g_abs hg _)
        ((spp_kerP_cont1 N n x).comp continuous_snd)

/-- `∫_y ∫_x G_{n,y}(x) u(x) dx dy = ∫_x u(x) dx`. -/
private theorem spp_G_swap (hg : TorusDensity N C₀ L g) (n : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) :
    ∫ y in torusBox N, ∫ x in torusBox N, gKer N n g y x * u x = ∫ x in torusBox N, u x := by
  rw [spp_swap N (F := fun y x => gKer N n g y x * u x) (spp_G_int2 hg n hu)]
  simp only [integral_mul_const, spp_G_mass hg n, one_mul]

omit [NeZero N] in
/-- The parametric integral `y ↦ ∫_x G_{n,y}(x) u(x) dx` is measurable. -/
private theorem spp_G_measY (hg : TorusDensity N C₀ L g) (n : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) :
    Measurable fun y => ∫ x in torusBox N, gKer N n g y x * u x := by
  have hF : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 * u p.2 :=
    (spp_G_meas hg n).mul (hu.measurable.comp measurable_snd)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

/-- `|∫_x G_{n,y}(x) u(x) dx| ≤ ‖g‖_∞ ∫_x |u|` for continuous `u`, in the form
`∫_x G_{n,y}(x) u(x) dx ≤ ‖g‖_∞ ∫_x u` for `u ≥ 0`. -/
private theorem spp_G_le (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x) :
    ∫ x in torusBox N, gKer N n g y x * u x ≤ C₀ / L ^ 2 * ∫ x in torusBox N, u x := by
  rw [← integral_const_mul]
  have hui : IntegrableOn u (torusBox N) :=
    (hu.continuousOn.integrableOn_compact (spp_cpt N)).mono_set (spp_box_sub N)
  exact setIntegral_mono_on (spp_G_int hg n y hu) (hui.const_mul _) (spp_box_meas N)
    fun x _ => mul_le_mul_of_nonneg_right (spp_G_bound hg n y x).2 (hu0 x)

end GKer

/-! ### Continuity of the sphere data in the centre -/

private theorem spp_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := spp_chordVec_cont N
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

private theorem spp_vecYsq_cont {X ι F : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Matrix ι ι ℂ) {f : X → ι → F}
    (hf : ∀ l, Continuous fun x => f x l) (i k : ι) :
    Continuous fun x => vecYsq S (f x) i k := by
  unfold vecYsq vecY
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

/-! ### The profile `ψ` of (44.1) [eq:FS1] -/

section Profile

private theorem spp_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

private theorem spp_psi_le {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : fsPsi β b r ≤ β / 2 := by
  unfold fsPsi
  split_ifs
  · have : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    nlinarith
  · positivity

private theorem spp_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (spp_psi_nonneg hβ b r)

/-- `ψ(R) ≤ e^{β|log₂ r − log₂ R|} ψ(r)`. -/
private theorem spp_psi_ratio {β b R r : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hr : 0 < r) :
    fsPsi β b R ≤ Real.exp (β * |Real.logb 2 r - Real.logb 2 R|) * fsPsi β b r := by
  unfold fsPsi
  simp only [hR, hr, ite_true]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 := abs_sub_le (Real.logb 2 r) (Real.logb 2 R) b
  have h2 : |Real.logb 2 r - Real.logb 2 R| = |Real.logb 2 R - Real.logb 2 r| := abs_sub_comm _ _
  nlinarith

/-- For `R ≤ r` and `β ≤ log 2`: `ψ(R) ≤ (r/R) ψ(r)`. -/
private theorem spp_psi_lin {β b R r : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ Real.log 2) (hR : 0 < R)
    (hRr : R ≤ r) : fsPsi β b R ≤ r / R * fsPsi β b r := by
  have hr : 0 < r := hR.trans_le hRr
  refine (spp_psi_ratio (b := b) hβ hR hr).trans
    (mul_le_mul_of_nonneg_right ?_ (spp_psi_nonneg hβ b r))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hv : 1 ≤ r / R := (one_le_div hR).2 hRr
  have hlv : 0 ≤ Real.log (r / R) := Real.log_nonneg hv
  have hd : Real.logb 2 r - Real.logb 2 R = Real.log (r / R) / Real.log 2 := by
    rw [Real.log_div hr.ne' hR.ne', Real.logb, Real.logb, sub_div]
  rw [hd, abs_of_nonneg (div_nonneg hlv hl2.le)]
  calc Real.exp (β * (Real.log (r / R) / Real.log 2)) ≤ Real.exp (Real.log (r / R)) := by
        refine Real.exp_le_exp.2 ?_
        rw [mul_div_assoc']
        rw [div_le_iff₀ hl2]
        nlinarith
    _ = r / R := Real.exp_log (by positivity)

/-- For `0 ≤ r ≤ K R`, `K ≥ 1`: `ψ(R) r² ≤ R² ψ(R) + e^{β log₂ K} Q(r)`. -/
private theorem spp_psi_sq {β b R r K : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hr : 0 ≤ r) (_hK : 1 ≤ K)
    (hrK : r ≤ K * R) :
    fsPsi β b R * r ^ 2 ≤ R ^ 2 * fsPsi β b R + Real.exp (β * Real.logb 2 K) * fsQ β b r := by
  have hψ := spp_psi_nonneg hβ b R
  have hQ := spp_Q_nonneg hβ b r
  rcases le_or_gt r R with h | h
  · have : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr h 2
    nlinarith [Real.exp_pos (β * Real.logb 2 K)]
  · have hr0 : 0 < r := hR.trans h
    have h1 := spp_psi_ratio (b := b) hβ hR hr0
    have hl : |Real.logb 2 r - Real.logb 2 R| ≤ Real.logb 2 K := by
      have hd : Real.logb 2 r - Real.logb 2 R = Real.logb 2 (r / R) := by
        rw [Real.logb_div hr0.ne' hR.ne']
      rw [hd, abs_of_nonneg (Real.logb_nonneg one_lt_two ((one_le_div hR).2 h.le))]
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      rw [div_le_iff₀ hR]
      exact hrK
    have h2 : Real.exp (β * |Real.logb 2 r - Real.logb 2 R|) ≤ Real.exp (β * Real.logb 2 K) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hl hβ)
    have h3 : fsPsi β b R ≤ Real.exp (β * Real.logb 2 K) * fsPsi β b r :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (spp_psi_nonneg hβ b r))
    have h4 : fsPsi β b R * r ^ 2 ≤ Real.exp (β * Real.logb 2 K) * fsQ β b r := by
      unfold fsQ
      nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg R]

end Profile

/-! ### The scattering matrix and the test entries, §44.1.1 [step:FS1] -/

section MatrixFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem spp_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

private theorem spp_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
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
private theorem spp_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

private theorem spp_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => spp_W_nonneg S i k

omit [Fintype ι] in
private theorem spp_S_sq (S : Matrix ι ι ℂ) {k l : ι} (h : k ≠ l) : ‖S k l‖ ^ 2 = scatW S k l := by
  rw [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]

/-- `Y_{ik} = Σ_l S̄_{kl} S_{il} (X_l − X_i)` for unitary `S`. -/
private theorem spp_testVar_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → H) (i k : ι) :
    testVar S X i k = ∑ l, star (S k l) • (S i l • (X l - X i)) := by
  have hu : ∑ l, S i l * star (S k l) = if i = k then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hd : (if i = k then X i else 0) = (∑ l, S i l * star (S k l)) • X i := by
    rw [hu]
    split_ifs <;> simp
  rw [testVar, hd, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, ← smul_sub, mul_comm]

/-- Parseval for the columns of a unitary matrix: `Σ_k |Σ_l S̄_{kl} c_l|² = Σ_l |c_l|²`. -/
private theorem spp_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (c : ι → H) :
    ∑ k, ‖∑ l, star (S k l) • c l‖ ^ 2 = ∑ l, ‖c l‖ ^ 2 := by
  have hu : ∀ l m, ∑ k, S k l * star (S k m) = if l = m then 1 else 0 := by
    intro l m
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
    have h2 : ∑ k, S k l * star (S k m) = star (∑ k, star (S k l) * S k m) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [h2, h]
    split_ifs <;> simp
  have hre : ∀ v : H, ‖v‖ ^ 2 = (inner ℂ v v).re := fun v => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  simp_rw [hre, ← Complex.re_sum]
  congr 1
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  have key : ∀ k l m, (starRingEnd ℂ) (star (S k l)) * (star (S k m) * inner ℂ (c l) (c m)) =
      (S k l * star (S k m)) * inner ℂ (c l) (c m) := by
    intro k l m
    rw [starRingEnd_apply, star_star, mul_assoc]
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hu, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Weighted Cauchy–Schwarz: `(Σ a_l b_l)² ≤ (Σ a_l²/w_l)(Σ w_l b_l²)` for `w > 0`. -/
private theorem spp_wcs (s : Finset ι) (a b w : ι → ℝ) (hw : ∀ l ∈ s, 0 < w l) :
    (∑ l ∈ s, a l * b l) ^ 2 ≤ (∑ l ∈ s, a l ^ 2 / w l) * ∑ l ∈ s, w l * b l ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun l => a l / Real.sqrt (w l))
    (fun l => Real.sqrt (w l) * b l)
  have e1 : ∑ l ∈ s, a l / Real.sqrt (w l) * (Real.sqrt (w l) * b l) = ∑ l ∈ s, a l * b l :=
    Finset.sum_congr rfl fun l hl => by
      have := Real.sqrt_pos.2 (hw l hl)
      field_simp
  have e2 : ∑ l ∈ s, (a l / Real.sqrt (w l)) ^ 2 = ∑ l ∈ s, a l ^ 2 / w l :=
    Finset.sum_congr rfl fun l hl => by
      rw [div_pow, Real.sq_sqrt (hw l hl).le]
  have e3 : ∑ l ∈ s, (Real.sqrt (w l) * b l) ^ 2 = ∑ l ∈ s, w l * b l ^ 2 :=
    Finset.sum_congr rfl fun l hl => by
      rw [mul_pow, Real.sq_sqrt (hw l hl).le]
  rw [e1, e2, e3] at h
  exact h

end MatrixFacts

/-! ### Fibre inequalities for the test entries, §44.1.3 [step:FS3] -/

section Fibre

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem spp_cplx_sub (f : Site N → EuclideanSpace ℝ (Fin 5)) (a b : Site N) :
    ‖fsCplx f a - fsCplx f b‖ ^ 2 = ‖f a - f b‖ ^ 2 := by
  simp only [fsCplx, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [NeZero N] in
private theorem spp_c_sq (S : Matrix (Site N) (Site N) ℂ) (f : Site N → EuclideanSpace ℝ (Fin 5))
    (i l : Site N) :
    ‖S i l • (fsCplx f l - fsCplx f i)‖ ^ 2 = scatW S i l * ‖f l - f i‖ ^ 2 := by
  rw [norm_smul, mul_pow, spp_cplx_sub]
  by_cases h : i = l
  · subst h
    simp
  · rw [spp_S_sq S h]

/-- The near/far split of `Σ_{k ∈ K} |Y_{ik}|²` (§44.1.3): Parseval on the labels
outside `P`, weighted Cauchy–Schwarz on the labels in `P`. -/
private theorem spp_fibre1 {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) (i : Site N) (K : Finset (Site N))
    (P : Site N → Prop) [DecidablePred P] (w : Site N → ℝ) (hw : ∀ l, P l → 0 < w l)
    (hKP : ∀ k ∈ K, ∀ l, P l → k ≠ l) :
    ∑ k ∈ K, vecYsq S f i k ≤
      2 * (∑ l ∈ Finset.univ.filter (fun l => ¬ P l), scatW S i l * ‖f l - f i‖ ^ 2) +
        2 * ((∑ k ∈ K, ∑ l ∈ Finset.univ.filter P, scatW S k l / w l) *
          ∑ l ∈ Finset.univ.filter P, w l * (scatW S i l * ‖f l - f i‖ ^ 2)) := by
  set c : Site N → EuclideanSpace ℂ (Fin 5) := fun l => S i l • (fsCplx f l - fsCplx f i)
    with hc
  set u : Site N → EuclideanSpace ℂ (Fin 5) :=
    fun k => ∑ l, star (S k l) • (if P l then 0 else c l) with hu
  set v : Site N → EuclideanSpace ℂ (Fin 5) :=
    fun k => ∑ l ∈ Finset.univ.filter P, star (S k l) • c l with hv
  have hY : ∀ k, vecYsq S f i k = ‖u k + v k‖ ^ 2 := fun k => by
    rw [← testVar_norm_sq, spp_testVar_eq hS]
    congr 2
    simp only [hu, hv]
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [hc]
  have h2 : ∀ k, vecYsq S f i k ≤ 2 * ‖u k‖ ^ 2 + 2 * ‖v k‖ ^ 2 := fun k => by
    rw [hY]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u k) (v k)) 2
    nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]
  have hcsq : ∀ l, ‖c l‖ ^ 2 = scatW S i l * ‖f l - f i‖ ^ 2 := fun l => spp_c_sq S f i l
  -- the near part by Parseval
  have hU : ∑ k ∈ K, ‖u k‖ ^ 2 ≤
      ∑ l ∈ Finset.univ.filter (fun l => ¬ P l), scatW S i l * ‖f l - f i‖ ^ 2 := by
    calc ∑ k ∈ K, ‖u k‖ ^ 2 ≤ ∑ k, ‖u k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun _ _ _ => sq_nonneg _
      _ = ∑ l, ‖(if P l then 0 else c l)‖ ^ 2 := spp_parseval hS _
      _ = _ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> simp [hcsq]
  -- the far part by weighted Cauchy–Schwarz
  have hV : ∀ k ∈ K, ‖v k‖ ^ 2 ≤ (∑ l ∈ Finset.univ.filter P, scatW S k l / w l) *
      ∑ l ∈ Finset.univ.filter P, w l * (scatW S i l * ‖f l - f i‖ ^ 2) := by
    intro k hk
    have h1 : ‖v k‖ ≤ ∑ l ∈ Finset.univ.filter P, ‖S k l‖ * ‖c l‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_smul, norm_star]
    have h3 := spp_wcs (Finset.univ.filter P) (fun l => ‖S k l‖) (fun l => ‖c l‖) w
      (fun l hl => hw l (Finset.mem_filter.1 hl).2)
    have e1 : ∑ l ∈ Finset.univ.filter P, ‖S k l‖ ^ 2 / w l =
        ∑ l ∈ Finset.univ.filter P, scatW S k l / w l :=
      Finset.sum_congr rfl fun l hl => by
        rw [spp_S_sq S (hKP k hk l (Finset.mem_filter.1 hl).2)]
    have e2 : ∑ l ∈ Finset.univ.filter P, w l * ‖c l‖ ^ 2 =
        ∑ l ∈ Finset.univ.filter P, w l * (scatW S i l * ‖f l - f i‖ ^ 2) :=
      Finset.sum_congr rfl fun l _ => by rw [hcsq]
    rw [e1, e2] at h3
    have h0 : 0 ≤ ∑ l ∈ Finset.univ.filter P, ‖S k l‖ * ‖c l‖ :=
      Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖v k‖ ^ 2 ≤ (∑ l ∈ Finset.univ.filter P, ‖S k l‖ * ‖c l‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h3
  calc ∑ k ∈ K, vecYsq S f i k ≤ ∑ k ∈ K, (2 * ‖u k‖ ^ 2 + 2 * ‖v k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => h2 k
    _ = 2 * (∑ k ∈ K, ‖u k‖ ^ 2) + 2 * ∑ k ∈ K, ‖v k‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have h4 : ∑ k ∈ K, ‖v k‖ ^ 2 ≤ (∑ k ∈ K, ∑ l ∈ Finset.univ.filter P, scatW S k l / w l) *
            ∑ l ∈ Finset.univ.filter P, w l * (scatW S i l * ‖f l - f i‖ ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum hV
        linarith

/-- `ab ≤ (θ/2) ρ⁻¹ a² + (1/(2θ)) ρ b²` for `ρ, θ > 0`. -/
private theorem spp_amgm {a b ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    a * b ≤ θ / 2 * (ρ⁻¹ * a ^ 2) + 1 / (2 * θ) * (ρ * b ^ 2) := by
  have h : θ / 2 * (ρ⁻¹ * a ^ 2) + 1 / (2 * θ) * (ρ * b ^ 2) - a * b =
      (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by
    field_simp
    ring
  have : 0 ≤ (θ * a - ρ * b) ^ 2 / (2 * θ * ρ) := by positivity
  linarith

/-- The remote pairing in one fibre (§44.1.3): with (44.12) in the form `hU`,
`|Σ Re⟨U_{ij}, Σ_{k ∈ K} B_{kj} Y_{ik}⟩| ≤ (θ/2) A Σ_{k ∈ K, j ∈ J} W_{kj} +
(1/(2θ)) Σ_{i ∈ I} ρ_i Σ_k |Y_{ik}|²`. -/
private theorem spp_fibre2 (S : Matrix (Site N) (Site N) ℂ)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) (I J K : Finset (Site N)) (ρ : Site N → ℝ)
    (hρ : ∀ i ∈ I, 0 < ρ i) (U : Site N → Site N → EuclideanSpace ℂ (Fin 5)) (A : ℝ)
    (hU : ∀ c : Site N → ℂ,
      ∑ i ∈ I, (ρ i)⁻¹ * ‖∑ j ∈ J, c j • U i j‖ ^ 2 ≤ A * ∑ j ∈ J, ‖c j‖ ^ 2)
    {θ : ℝ} (hθ : 0 < θ) :
    |∑ i ∈ I, ∑ j ∈ J, (inner ℂ (U i j) (∑ k ∈ K, (S - 1) k j • testVar S (fsCplx f) i k)).re| ≤
      θ / 2 * (A * ∑ k ∈ K, ∑ j ∈ J, scatW S k j) +
        1 / (2 * θ) * ∑ i ∈ I, ρ i * ∑ k, vecYsq S f i k := by
  set Y := fun i k => testVar S (fsCplx f) i k with hYd
  set V : Site N → Site N → EuclideanSpace ℂ (Fin 5) :=
    fun i k => ∑ j ∈ J, (starRingEnd ℂ) ((S - 1) k j) • U i j with hVd
  have hswap : ∑ i ∈ I, ∑ j ∈ J, inner ℂ (U i j) (∑ k ∈ K, (S - 1) k j • Y i k) =
      ∑ k ∈ K, ∑ i ∈ I, inner ℂ (V i k) (Y i k) := by
    simp_rw [hVd, inner_sum, sum_inner, inner_smul_right, inner_smul_left, Complex.conj_conj]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  have hre : ∑ i ∈ I, ∑ j ∈ J, (inner ℂ (U i j) (∑ k ∈ K, (S - 1) k j • Y i k)).re =
      (∑ k ∈ K, ∑ i ∈ I, inner ℂ (V i k) (Y i k)).re := by
    rw [← hswap, Complex.re_sum]
    simp_rw [Complex.re_sum]
  change |∑ i ∈ I, ∑ j ∈ J, (inner ℂ (U i j) (∑ k ∈ K, (S - 1) k j • Y i k)).re| ≤ _
  rw [hre]
  have hpt : ∀ k ∈ K, ∀ i ∈ I, ‖inner ℂ (V i k) (Y i k)‖ ≤
      θ / 2 * ((ρ i)⁻¹ * ‖V i k‖ ^ 2) + 1 / (2 * θ) * (ρ i * ‖Y i k‖ ^ 2) := fun k _ i hi =>
    (norm_inner_le_norm _ _).trans (spp_amgm (hρ i hi) hθ)
  have h1 : |(∑ k ∈ K, ∑ i ∈ I, inner ℂ (V i k) (Y i k)).re| ≤
      ∑ k ∈ K, ∑ i ∈ I, (θ / 2 * ((ρ i)⁻¹ * ‖V i k‖ ^ 2) + 1 / (2 * θ) * (ρ i * ‖Y i k‖ ^ 2)) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i hi => hpt k hk i hi
  have h2 : ∀ k, ∑ i ∈ I, (ρ i)⁻¹ * ‖V i k‖ ^ 2 ≤ A * ∑ j ∈ J, scatW S k j := fun k => by
    have := hU (fun j => (starRingEnd ℂ) ((S - 1) k j))
    simp only [Complex.norm_conj] at this
    exact this
  have h3 : ∑ k ∈ K, ∑ i ∈ I, ρ i * ‖Y i k‖ ^ 2 ≤ ∑ i ∈ I, ρ i * ∑ k, vecYsq S f i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hρ i hi).le
    simp_rw [hYd, testVar_norm_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun k _ _ => by
      unfold vecYsq; positivity
  have h4 : ∑ k ∈ K, ∑ i ∈ I, (θ / 2 * ((ρ i)⁻¹ * ‖V i k‖ ^ 2) +
      1 / (2 * θ) * (ρ i * ‖Y i k‖ ^ 2)) =
      θ / 2 * (∑ k ∈ K, ∑ i ∈ I, (ρ i)⁻¹ * ‖V i k‖ ^ 2) +
        1 / (2 * θ) * ∑ k ∈ K, ∑ i ∈ I, ρ i * ‖Y i k‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [h4] at h1
  have h5 : ∑ k ∈ K, ∑ i ∈ I, (ρ i)⁻¹ * ‖V i k‖ ^ 2 ≤ A * ∑ k ∈ K, ∑ j ∈ J, scatW S k j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => h2 k
  have hθ1 : 0 ≤ θ / 2 := by positivity
  have hθ2 : 0 ≤ 1 / (2 * θ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 hθ1, mul_le_mul_of_nonneg_left h3 hθ2]

end Fibre

/-! ### The test `X'_{m,y}` of (42.13) [eq:SG5] -/

section Test

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

private theorem spp_tA_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (hΦ : ∀ f, 0 ≤ Φ f) : 0 ≤ testAt N n g y Φ :=
  setIntegral_nonneg (spp_box_meas N) fun x _ => mul_nonneg (spp_G_bound hg n y x).1 (hΦ _)

private theorem spp_tA_const_mul (n : ℕ) (y : ℝ × ℝ) (c : ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) :
    testAt N n g y (fun f => c * Φ f) = c * testAt N n g y Φ := by
  unfold testAt
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem spp_tA_sum (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {α : Type*}
    (s : Finset α) (Φ : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hc : ∀ a ∈ s, Continuous fun x => Φ a (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => ∑ a ∈ s, Φ a f) = ∑ a ∈ s, testAt N n g y (Φ a) := by
  unfold testAt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun a ha => spp_G_int hg n y (hc a ha)

private theorem spp_tA_mono (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (h0 : ∀ f, 0 ≤ Φ f) (h : ∀ f, Φ f ≤ Ψ f)
    (hc : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  unfold testAt
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (spp_G_bound hg n y x).1 (h0 _)) (spp_G_int hg n y hc)
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (h _) (spp_G_bound hg n y x).1)

private theorem spp_tA_abs (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {u : ℝ × ℝ → ℝ} (hu : Continuous u)
    (h : ∀ x, |Φ (sphereTest N (2 ^ n) x)| ≤ u x) :
    |testAt N n g y Φ| ≤ ∫ x in torusBox N, gKer N n g y x * u x := by
  unfold testAt
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (spp_G_int hg n y hu)
    (ae_of_all _ fun x => ?_)
  dsimp only
  rw [abs_mul, abs_of_nonneg (spp_G_bound hg n y x).1]
  exact mul_le_mul_of_nonneg_left (h x) (spp_G_bound hg n y x).1

omit [NeZero N] in
private theorem spp_tau_cont (n : ℕ) (a b : Site N) :
    Continuous fun x => ‖sphereTest N (2 ^ n) x a - sphereTest N (2 ^ n) x b‖ ^ 2 :=
  ((spp_test_cont N _ a).sub (spp_test_cont N _ b)).norm.pow 2

private theorem spp_tau_meas (hg : TorusDensity N C₀ L g) (n : ℕ) (a b : Site N) :
    Measurable fun y => testAt N n g y (fun f => ‖f a - f b‖ ^ 2) :=
  spp_G_measY hg n (spp_tau_cont n a b)

private theorem spp_tau_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) (a b : Site N) :
    0 ≤ testAt N n g y (fun f => ‖f a - f b‖ ^ 2) :=
  spp_tA_nonneg hg n y fun _ => sq_nonneg _

/-- `r_{ab} ≤ N`. -/
private theorem spp_r_le (a b : Site N) : ‖siteVec N a - siteVec N b‖ ≤ N := by
  have h1 := chordSq_le_diam a b
  rw [← siteVec_dist_sq] at h1
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : ‖siteVec N a - siteVec N b‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

/-- `τ_{ab}(y) = (r'_{ab})² ≤ (1 + N)² N² ‖g‖_∞`. -/
private theorem spp_tau_le {m : ℕ} (hg : TorusDensity N C₀ L g) (hm : (2 : ℝ) ^ m ≤ N)
    (y : ℝ × ℝ) (a b : Site N) :
    testAt N m g y (fun f => ‖f a - f b‖ ^ 2) ≤ (1 + N) ^ 2 * (N : ℝ) ^ 2 * (C₀ / L ^ 2) := by
  have h := (testAt_chord hg hm y a b).2
  have hr := spp_r_le a b
  have hr0 := norm_nonneg (siteVec N a - siteVec N b)
  have hR : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hG := spp_G_bound hg (m + 1) y (siteEmb b)
  have h1 : 1 + ‖siteVec N a - siteVec N b‖ / 2 ^ m ≤ 1 + N := by
    have : ‖siteVec N a - siteVec N b‖ / 2 ^ m ≤ ‖siteVec N a - siteVec N b‖ :=
      div_le_self hr0 hR
    linarith
  refine h.trans ?_
  have hG1 := hG.1
  have hG2 := hG.2
  have h4 : 0 ≤ 1 + ‖siteVec N a - siteVec N b‖ / 2 ^ m := by positivity
  gcongr

omit [NeZero N] in
/-- `Λ_o(y) = ∫_x G_{m,y}(x) λ_{R_m}(x − o) dx`: measurable in the centre. -/
private theorem spp_lam_meas (hg : TorusDensity N C₀ L g) (n : ℕ) (p : ℝ × ℝ) :
    Measurable fun y => ∫ x in torusBox N, gKer N n g y x * sphereLam N (2 ^ n) x p :=
  spp_G_measY hg n (u := fun x => sphereLam N (2 ^ n) x p)
    (spp_lam_cont' N (by positivity) continuous_id continuous_const)

private theorem spp_lam_bd (hg : TorusDensity N C₀ L g) (n : ℕ) (y p : ℝ × ℝ) :
    0 ≤ ∫ x in torusBox N, gKer N n g y x * sphereLam N (2 ^ n) x p ∧
      ∫ x in torusBox N, gKer N n g y x * sphereLam N (2 ^ n) x p ≤ C₀ / L ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨setIntegral_nonneg (spp_box_meas N) fun x _ =>
    mul_nonneg (spp_G_bound hg n y x).1 (sphereLam_pos N hR x p).le, ?_⟩
  refine (spp_G_le hg n y (u := fun x => sphereLam N (2 ^ n) x p)
    (spp_lam_cont' N hR continuous_id continuous_const)
    fun x => (sphereLam_pos N hR x p).le).trans (le_of_eq ?_)
  rw [sphereLam_integral N hR, mul_one]

/-- `∫_y Λ_o(y) dy = ∫_x λ_{R_m}(x − o) dx = 1`. -/
private theorem spp_lam_int (hg : TorusDensity N C₀ L g) (n : ℕ) (p : ℝ × ℝ) :
    ∫ y in torusBox N, ∫ x in torusBox N, gKer N n g y x * sphereLam N (2 ^ n) x p = 1 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  rw [spp_G_swap hg n (u := fun x => sphereLam N (2 ^ n) x p)
    (spp_lam_cont' N hR continuous_id continuous_const)]
  exact sphereLam_integral N hR p

end Test

/-! ### The bracket of §44.1.1 [step:FS1] -/

section Bracket

variable (X : FSData)

/-- The integrands of `brk` that are jointly measurable and bounded on offsets in `[0, Z]`. -/
def spatialProduct_good (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  Measurable (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) ∧
    ∃ B : ℝ, ∀ q z, z ∈ Set.Icc 0 X.Z → |Φ q z| ≤ B

variable {X}

private theorem spp_good_add {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) : spatialProduct_good X (fun q z => Φ q z + Ψ q z) := by
  obtain ⟨m1, B1, b1⟩ := h1
  obtain ⟨m2, B2, b2⟩ := h2
  refine ⟨m1.add m2, B1 + B2, fun q z hz => (abs_add_le _ _).trans (add_le_add (b1 q z hz)
    (b2 q z hz))⟩

private theorem spp_good_smul (c : ℝ) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : spatialProduct_good X Φ) :
    spatialProduct_good X (fun q z => c * Φ q z) := by
  obtain ⟨m1, B1, b1⟩ := h
  refine ⟨measurable_const.mul m1, |c| * B1, fun q z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b1 q z hz) (abs_nonneg c)

/-- Interval integrability in the offset and integrability of the offset integral. -/
private theorem spp_good_int (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h : spatialProduct_good X Φ) :
    (∀ q, IntervalIntegrable (Φ q) volume 0 X.Z) ∧
      Integrable (fun q => ∫ z in (0 : ℝ)..X.Z, Φ q z)
        (X.κ.prod (volume.restrict (torusBox X.N))) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (spp_box_fin _).ne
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
      spp_intOn_bdd hIoc (hm'.comp (measurable_const.prodMk measurable_id)) (hB' q)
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

private theorem spp_brk_mono (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΨ : spatialProduct_good X Ψ)
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) : X.brk Φ ≤ X.brk Ψ := by
  obtain ⟨hii, hHi⟩ := spp_good_int hA hZ hΨ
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

private theorem spp_brk_add (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (h1 : spatialProduct_good X Φ)
    (h2 : spatialProduct_good X Ψ) :
    X.brk (fun q z => Φ q z + Ψ q z) = X.brk Φ + X.brk Ψ := by
  obtain ⟨i1, I1⟩ := spp_good_int hA hZ h1
  obtain ⟨i2, I2⟩ := spp_good_int hA hZ h2
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_add (i1 _) (i2 _)]
  rw [integral_add I1.integrableOn I2.integrableOn, mul_add]

private theorem spp_brk_smul (c : ℝ) (Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) :
    X.brk (fun q z => c * Φ q z) = c * X.brk Φ := by
  unfold FSData.brk FSData.avg
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_const_mul]
  ring

private theorem spp_brk_nonneg (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z) : 0 ≤ X.brk Φ := by
  unfold FSData.brk FSData.avg
  refine mul_nonneg (by positivity) (integral_nonneg fun q => ?_)
  exact intervalIntegral.integral_nonneg hZ fun z hz => h q z hz

/-- Integration of the centre first: if `∫_y Φ ≤ E(s)` at every (sample, time) and offset in
`[0, Z]`, then the bracket of `Φ` is at most `V⁻¹ Z ∫ E dκ` (the event is dropped). -/
private theorem spp_brk_y (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ} (hΦ : spatialProduct_good X Φ)
    (h0 : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z) {E : X.Ω × ℝ → ℝ} (hE : Integrable E X.κ)
    (hy : ∀ p z, z ∈ Set.Icc 0 X.Z → ∫ y in torusBox X.N, Φ (p, y) z ≤ E p) :
    X.brk Φ ≤ ((X.N : ℝ) ^ 2)⁻¹ * (X.Z * ∫ p, E p ∂X.κ) := by
  have := hA.fin
  have : IsFiniteMeasure (volume.restrict (torusBox X.N)) :=
    isFiniteMeasure_restrict.2 (spp_box_fin _).ne
  have hIoc : volume (Set.Ioc (0 : ℝ) X.Z) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) X.Z)) :=
    isFiniteMeasure_restrict.2 hIoc.ne
  obtain ⟨-, hHi⟩ := spp_good_int hA hZ hΦ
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
        refine setIntegral_congr_fun (spp_box_meas _) fun y _ => ?_
        simp only [hΦ', hz', ite_true]
    _ = X.Z * ∫ p, E p ∂X.κ := by
        rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hZ, smul_eq_mul]

end Bracket

/-! ### Counting groups by cells, the data `cells` of (44.11) -/

section Geometry

variable {N : ℕ} [NeZero N]

private theorem spp_cyc (x y : ZMod N) : cyclicDist x y = (ZMod.valMinAbs (x - y)).natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem spp_cyc_le (x y : ZMod N) (W : ℤ) (hW : (W : ZMod N) = x - y) :
    (cyclicDist x y : ℝ) ≤ |(W : ℝ)| := by
  rw [spp_cyc]
  have h := ZMod.natAbs_min_of_le_div_two N (ZMod.valMinAbs (x - y)) W
    (by rw [ZMod.coe_valMinAbs, hW]) (ZMod.natAbs_valMinAbs_le _)
  have h2 : ((ZMod.valMinAbs (x - y)).natAbs : ℝ) ≤ (W.natAbs : ℝ) := by exact_mod_cast h
  rw [Nat.cast_natAbs, Nat.cast_natAbs] at h2
  simpa [Int.cast_abs] using h2

/-- A ball of chord radius `L R` is covered by at most `121 L²` balls of radius `R`. -/
private theorem spp_cover {R L : ℝ} (hR : 4 ≤ R) (hL : 1 ≤ L) (k : Site N) :
    ∃ 𝒮 : Finset (Site N), (𝒮.card : ℝ) ≤ 121 * L ^ 2 ∧
      ∀ o : Site N, ‖siteVec N k - siteVec N o‖ ≤ L * R →
        ∃ x ∈ 𝒮, ‖siteVec N o - siteVec N x‖ ≤ R := by
  set s : ℕ := ⌊R / 2⌋₊ with hsd
  set A : ℕ := ⌈4 * L⌉₊ with hAd
  have hs1 : R / 4 ≤ (s : ℝ) := by
    have := Nat.lt_floor_add_one (R / 2)
    linarith
  have hs2 : (s : ℝ) ≤ R / 2 := Nat.floor_le (by linarith)
  have hs0 : (0 : ℝ) < s := by linarith
  have hA1 : (A : ℝ) < 4 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hA2 : 4 * L ≤ (A : ℝ) := Nat.le_ceil _
  refine ⟨((Finset.Icc (-(A : ℤ)) A) ×ˢ (Finset.Icc (-(A : ℤ)) A)).image
    (fun ab : ℤ × ℤ => k + (((ab.1 * s : ℤ) : ZMod N), ((ab.2 * s : ℤ) : ZMod N))), ?_, ?_⟩
  · have hc := Finset.card_image_le (s := (Finset.Icc (-(A : ℤ)) A) ×ˢ (Finset.Icc (-(A : ℤ)) A))
      (f := fun ab : ℤ × ℤ => k + (((ab.1 * s : ℤ) : ZMod N), ((ab.2 * s : ℤ) : ZMod N)))
    rw [Finset.card_product, Int.card_Icc] at hc
    have e : ((A : ℤ) + 1 - -(A : ℤ)).toNat = 2 * A + 1 := by omega
    rw [e] at hc
    have hc' : (((Finset.Icc (-(A : ℤ)) A) ×ˢ (Finset.Icc (-(A : ℤ)) A)).image
        (fun ab : ℤ × ℤ => k + (((ab.1 * s : ℤ) : ZMod N), ((ab.2 * s : ℤ) : ZMod N)))).card ≤
        ((2 * A + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    refine hc'.trans ?_
    push_cast
    nlinarith
  · intro o ho
    -- the torus distance from `k` is at most `L R`
    have ht : (torusDist o k : ℝ) ≤ L * R := by
      have h1 := Anderson2D.Transmission.chordSq_ge_torusDist o k
      rw [← siteVec_dist_sq, norm_sub_rev] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) ho 2
      have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
      have h3 : (torusDist o k : ℝ) ^ 2 ≤ (L * R) ^ 2 := by
        have h4 : 16 / Real.pi ^ 2 * (torusDist o k : ℝ) ^ 2 ≤ (L * R) ^ 2 := h1.trans h2
        have h5 : 1 ≤ 16 / Real.pi ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith [sq_nonneg (torusDist o k : ℝ)]
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 h3
    have hcoord : ∀ u v : ZMod N, (cyclicDist u v : ℝ) ≤ L * R →
        ∃ a : ℤ, -(A : ℤ) ≤ a ∧ a ≤ A ∧
          (cyclicDist u (v + ((a * s : ℤ) : ZMod N)) : ℝ) ≤ s / 2 := by
      intro u v huv
      set U := ZMod.valMinAbs (u - v) with hU
      have hUabs : |(U : ℝ)| ≤ L * R := by
        rw [spp_cyc] at huv
        have : ((U.natAbs : ℕ) : ℝ) = |(U : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← this]
        exact huv
      set a := round ((U : ℝ) / s) with ha
      have hr := abs_sub_round ((U : ℝ) / s)
      have hr2 : |(U : ℝ) - a * s| ≤ s / 2 := by
        have : (U : ℝ) - a * s = s * ((U : ℝ) / s - a) := by field_simp
        rw [this, abs_mul, abs_of_pos hs0]
        calc (s : ℝ) * |(U : ℝ) / s - a| ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left hr hs0.le
          _ = s / 2 := by ring
      have hab : |(a : ℝ)| ≤ 4 * L + 1 / 2 := by
        have h1 : |(U : ℝ) / s| ≤ 4 * L := by
          rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
          nlinarith
        have h2 : |(a : ℝ)| ≤ |(U : ℝ) / s| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub ((a : ℝ)) ((U : ℝ) / s)
          rw [abs_sub_comm] at this
          linarith
        linarith
      have haA : |a| ≤ (A : ℤ) := by
        have : ((|a| : ℤ) : ℝ) < (A : ℝ) + 1 := by
          rw [Int.cast_abs]
          linarith
        have : |a| < (A : ℤ) + 1 := by exact_mod_cast this
        omega
      refine ⟨a, by rw [abs_le] at haA; exact haA.1, by rw [abs_le] at haA; exact haA.2, ?_⟩
      have hW : ((U - a * s : ℤ) : ZMod N) = u - (v + ((a * s : ℤ) : ZMod N)) := by
        rw [Int.cast_sub, hU, ZMod.coe_valMinAbs]
        ring
      refine (spp_cyc_le _ _ _ hW).trans ?_
      push_cast
      exact hr2
    obtain ⟨a, ha1, ha2, ha⟩ := hcoord o.1 k.1
      (le_trans (by exact_mod_cast le_max_left _ _) ht)
    obtain ⟨b, hb1, hb2, hb⟩ := hcoord o.2 k.2
      (le_trans (by exact_mod_cast le_max_right _ _) ht)
    refine ⟨k + (((a * s : ℤ) : ZMod N), ((b * s : ℤ) : ZMod N)), Finset.mem_image.2
      ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨ha1, ha2⟩, Finset.mem_Icc.2 ⟨hb1, hb2⟩⟩,
        rfl⟩, ?_⟩
    have htd : (torusDist o (k + (((a * s : ℤ) : ZMod N), ((b * s : ℤ) : ZMod N))) : ℝ) ≤
        s / 2 := by
      rw [torusDist, Nat.cast_max]
      exact max_le ha hb
    have h1 := Anderson2D.Transmission.chordSq_le_torusDist o
      (k + (((a * s : ℤ) : ZMod N), ((b * s : ℤ) : ZMod N)))
    rw [← siteVec_dist_sq] at h1
    have h2 : ‖siteVec N o - siteVec N (k + (((a * s : ℤ) : ZMod N), ((b * s : ℤ) : ZMod N)))‖ ^ 2
        ≤ R ^ 2 := by
      refine h1.trans ?_
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) htd 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h2

/-- At one scale `R₀`, the groups whose cell point is within `L R₀` of `k` number at most
`121 L² C`. -/
private theorem spp_count_scale {n : ℕ} (o : Fin n → Site N) (R : Fin n → ℝ) {R₀ L Cg : ℝ}
    (hR : 4 ≤ R₀) (hL : 1 ≤ L) (hCg : 0 ≤ Cg)
    (hcell : ∀ x : Site N, ((Finset.univ.filter (fun t => R t = R₀ ∧
      ‖siteVec N (o t) - siteVec N x‖ ≤ R₀)).card : ℝ) ≤ Cg) (k : Site N) :
    ((Finset.univ.filter (fun t => R t = R₀ ∧ ‖siteVec N k - siteVec N (o t)‖ ≤ L * R₀)).card : ℝ)
      ≤ 121 * L ^ 2 * Cg := by
  obtain ⟨𝒮, hc, hS⟩ := spp_cover (N := N) hR hL k
  have hsub : Finset.univ.filter (fun t => R t = R₀ ∧ ‖siteVec N k - siteVec N (o t)‖ ≤ L * R₀) ⊆
      𝒮.biUnion (fun x => Finset.univ.filter (fun t => R t = R₀ ∧
        ‖siteVec N (o t) - siteVec N x‖ ≤ R₀)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨x, hx, hox⟩ := hS (o t) ht.2.2
    exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.2.1, hox⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((Finset.univ.filter (fun t => R t = R₀ ∧
      ‖siteVec N k - siteVec N (o t)‖ ≤ L * R₀)).card : ℝ) ≤
      ∑ x ∈ 𝒮, ((Finset.univ.filter (fun t => R t = R₀ ∧
        ‖siteVec N (o t) - siteVec N x‖ ≤ R₀)).card : ℝ) := by exact_mod_cast h1
  refine h2.trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => hcell x).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hCg

/-- The dyadic exponents in the window `|k − b| ≤ w` number at most `2w + 1`. -/
private theorem spp_Js_card {b w : ℝ} (hw : 0 ≤ w) (hb : w ≤ b) :
    ((Finset.Icc ⌈b - w⌉₊ ⌊b + w⌋₊).card : ℝ) ≤ 2 * w + 1 := by
  rw [Nat.card_Icc]
  have h1 : (⌈b - w⌉₊ : ℝ) < b - w + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : (⌊b + w⌋₊ : ℝ) ≤ b + w := Nat.floor_le (by linarith)
  have h3 : b - w ≤ (⌈b - w⌉₊ : ℝ) := Nat.le_ceil _
  by_cases h : ⌈b - w⌉₊ ≤ ⌊b + w⌋₊ + 1
  · rw [Nat.cast_sub h]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    push_cast
    linarith

private theorem spp_Js_mem {b w : ℝ} {k : ℕ} (h : |Real.logb 2 ((2 : ℝ) ^ k) - b| ≤ w) :
    k ∈ Finset.Icc ⌈b - w⌉₊ ⌊b + w⌋₊ := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, abs_le] at h
  exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩

/-- Over all dyadic scales of the window, the groups with `r_{k o} ≤ L R` number at most
`(2w + 1) 121 L² C`. -/
private theorem spp_count {n : ℕ} (o : Fin n → Site N) (R : Fin n → ℝ) {b w L Cg : ℝ}
    (hw : 0 ≤ w) (hb : w ≤ b) (hL : 1 ≤ L) (hCg : 0 ≤ Cg)
    (hsc : ∀ t, (∃ k : ℕ, R t = 2 ^ k) ∧ |Real.logb 2 (R t) - b| ≤ w)
    (h4 : ∀ t, 4 ≤ R t)
    (hcell : ∀ (R₀ : ℝ) (x : Site N), ((Finset.univ.filter (fun t => R t = R₀ ∧
      ‖siteVec N (o t) - siteVec N x‖ ≤ R₀)).card : ℝ) ≤ Cg) (k : Site N) :
    ((Finset.univ.filter (fun t => ‖siteVec N k - siteVec N (o t)‖ ≤ L * R t)).card : ℝ)
      ≤ (2 * w + 1) * (121 * L ^ 2 * Cg) := by
  set Js := Finset.Icc ⌈b - w⌉₊ ⌊b + w⌋₊ with hJs
  have hsub : Finset.univ.filter (fun t => ‖siteVec N k - siteVec N (o t)‖ ≤ L * R t) ⊆
      Js.biUnion (fun j => Finset.univ.filter (fun t => R t = 2 ^ j ∧
        ‖siteVec N k - siteVec N (o t)‖ ≤ L * 2 ^ j)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨⟨j, hj⟩, hl⟩ := hsc t
    rw [hj] at hl
    refine Finset.mem_biUnion.2 ⟨j, spp_Js_mem hl, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, ?_⟩⟩
    rw [← hj]
    exact ht.2
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((Finset.univ.filter (fun t => ‖siteVec N k - siteVec N (o t)‖ ≤ L * R t)).card : ℝ) ≤
      ∑ j ∈ Js, ((Finset.univ.filter (fun t => R t = 2 ^ j ∧
        ‖siteVec N k - siteVec N (o t)‖ ≤ L * 2 ^ j)).card : ℝ) := by exact_mod_cast h1
  have h3 : ∀ j ∈ Js, ((Finset.univ.filter (fun t => R t = 2 ^ j ∧
      ‖siteVec N k - siteVec N (o t)‖ ≤ L * 2 ^ j)).card : ℝ) ≤ 121 * L ^ 2 * Cg := by
    intro j _
    by_cases hj : ∃ t, R t = 2 ^ j
    · obtain ⟨t, ht⟩ := hj
      exact spp_count_scale o R (ht ▸ h4 t) hL hCg (fun x => hcell _ x) k
    · push Not at hj
      have : Finset.univ.filter (fun t => R t = 2 ^ j ∧
          ‖siteVec N k - siteVec N (o t)‖ ≤ L * 2 ^ j) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun t _ h => hj t h.1
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
  refine h2.trans ((Finset.sum_le_card_nsmul _ _ _ h3).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (spp_Js_card hw hb) (by positivity)

end Geometry

/-! ### The near part of the test on the rows of one group, §44.1.3 [step:FS3] -/

section Pointwise

variable {N : ℕ} [NeZero N] {C₀ L₀ : ℝ} {g : ℝ × ℝ → ℝ}

private theorem spp_vecYsq_nonneg (S : Matrix (Site N) (Site N) ℂ)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) (i k : Site N) : 0 ≤ vecYsq S f i k := by
  rw [← testVar_norm_sq]
  positivity

private theorem spp_tA_add (hg : TorusDensity N C₀ L₀ g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => Φ f + Ψ f) = testAt N n g y Φ + testAt N n g y Ψ := by
  unfold testAt
  simp_rw [mul_add]
  exact integral_add (spp_G_int hg n y hΦ) (spp_G_int hg n y hΨ)

private theorem spp_tA_lin (hg : TorusDensity N C₀ L₀ g) (n : ℕ) (y : ℝ × ℝ) (i : Site N)
    (s : Finset (Site N)) (c : Site N → ℝ) :
    testAt N n g y (fun f => ∑ l ∈ s, c l * ‖f l - f i‖ ^ 2) =
      ∑ l ∈ s, c l * testAt N n g y (fun f => ‖f l - f i‖ ^ 2) := by
  rw [spp_tA_sum hg n y s (fun l f => c l * ‖f l - f i‖ ^ 2)
    (fun l _ => continuous_const.mul (spp_tau_cont n l i))]
  exact Finset.sum_congr rfl fun l _ => spp_tA_const_mul n y (c l) _

omit [NeZero N] in
private theorem spp_lin_cont (n : ℕ) (i : Site N) (s : Finset (Site N)) (c : Site N → ℝ) :
    Continuous fun x => ∑ l ∈ s, c l *
      ‖sphereTest N (2 ^ n) x l - sphereTest N (2 ^ n) x i‖ ^ 2 :=
  continuous_finsetSum _ fun l _ => continuous_const.mul (spp_tau_cont n l i)

/-- The far weight `B = Σ_{k ∈ 𝒦} Σ_{l far} W_{kl} r_{lo}/R` of the fibre bound. -/
def spatialProduct_Bw (S : Matrix (Site N) (Site N) ℂ) (Lc T R : ℝ) (o : Site N) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R),
    ∑ l ∈ Finset.univ.filter (fun l => T * R < ‖siteVec N l - siteVec N o‖),
      scatW S k l / (R / ‖siteVec N l - siteVec N o‖)

/-- The far part of one group at the centre `y`. -/
def spatialProduct_far (m : ℕ) (g : ℝ × ℝ → ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (β b Lc T R : ℝ) (o : Site N) (I : Finset (Site N)) (ρ : Site N → ℝ) (y : ℝ × ℝ) : ℝ :=
  fsPsi β b R * ∑ i ∈ I, ρ i * (2 * (spatialProduct_Bw S Lc T R o *
    ∑ l ∈ Finset.univ.filter (fun l => T * R < ‖siteVec N l - siteVec N o‖),
      R / ‖siteVec N l - siteVec N o‖ *
        (scatW S i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2))))

/-- One near pair: `ψ(R) τ_{li}(y) ≤ 4 G_i (R² ψ(R) + e^{β log₂ 2T} Q(r_{il}))`. -/
private theorem spp_near_pair (hg : TorusDensity N C₀ L₀ g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    {β b T Cg R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hT : 1 ≤ T) (hCT : Cg ≤ T)
    (hTm : 2 * T * R ≤ 2 ^ m) {o i l : Site N} (hio : ‖siteVec N i - siteVec N o‖ ≤ Cg * R)
    (hlo : ‖siteVec N l - siteVec N o‖ ≤ T * R) (y : ℝ × ℝ) :
    fsPsi β b R * testAt N m g y (fun f => ‖f l - f i‖ ^ 2) ≤
      4 * gKer N (m + 1) g y (siteEmb i) * (R ^ 2 * fsPsi β b R +
        Real.exp (β * Real.logb 2 (2 * T)) * fsQ β b ‖siteVec N i - siteVec N l‖) := by
  have hτ := (testAt_chord hg hm y l i).2
  have hr : ‖siteVec N l - siteVec N i‖ ≤ 2 * T * R := by
    have := norm_sub_le_norm_sub_add_norm_sub (siteVec N l) (siteVec N o) (siteVec N i)
    rw [norm_sub_rev (siteVec N o)] at this
    nlinarith
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have hf : (1 + ‖siteVec N l - siteVec N i‖ / 2 ^ m) ^ 2 ≤ 4 := by
    have : ‖siteVec N l - siteVec N i‖ / 2 ^ m ≤ 1 := by
      rw [div_le_one hpow]; linarith
    have h0 : 0 ≤ ‖siteVec N l - siteVec N i‖ / 2 ^ m := by positivity
    nlinarith
  have hψ := spp_psi_nonneg hβ b R
  have hG := (spp_G_bound hg (m + 1) y (siteEmb i)).1
  have hsq := spp_psi_sq (b := b) hβ hR (norm_nonneg (siteVec N l - siteVec N i))
    (by linarith : (1 : ℝ) ≤ 2 * T) (by linarith : ‖siteVec N l - siteVec N i‖ ≤ 2 * T * R)
  rw [norm_sub_rev (siteVec N l)] at hsq hτ hf
  calc fsPsi β b R * testAt N m g y (fun f => ‖f l - f i‖ ^ 2)
      ≤ fsPsi β b R * ((1 + ‖siteVec N i - siteVec N l‖ / 2 ^ m) ^ 2 *
          ‖siteVec N i - siteVec N l‖ ^ 2 * gKer N (m + 1) g y (siteEmb i)) :=
        mul_le_mul_of_nonneg_left hτ hψ
    _ ≤ fsPsi β b R * (4 * ‖siteVec N i - siteVec N l‖ ^ 2 * gKer N (m + 1) g y (siteEmb i)) := by
        refine mul_le_mul_of_nonneg_left ?_ hψ
        have := sq_nonneg ‖siteVec N i - siteVec N l‖
        have := mul_le_mul_of_nonneg_right hf this
        nlinarith
    _ = 4 * gKer N (m + 1) g y (siteEmb i) * (fsPsi β b R * ‖siteVec N i - siteVec N l‖ ^ 2) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The test on the rows of one group (§44.1.3): the near part is bounded by the mass and
energy integrands, plus the far part. -/
private theorem spp_group_pt (hg : TorusDensity N C₀ L₀ g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {β b Lc T Cg R : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (hLT : Lc < T) (hT : 1 ≤ T) (hCT : Cg ≤ T)
    (hTm : 2 * T * R ≤ 2 ^ m) (o : Site N) (I : Finset (Site N)) (ρ : Site N → ℝ)
    (hrow : ∀ i ∈ I, 0 ≤ ρ i ∧ ‖siteVec N i - siteVec N o‖ ≤ Cg * R) (y : ℝ × ℝ) :
    fsPsi β b R * ∑ i ∈ I, ρ i *
        ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R),
          testAt N m g y (fun f => vecYsq S f i k) ≤
      128 * (fsPsi β b R * gKer N (m + 1) g y (siteEmb o) * R ^ 2 *
          ∑ i ∈ I, ρ i * scatAlpha S i) +
        8 * Real.exp (β * Real.logb 2 (2 * T)) * (∑ i ∈ I, ρ i *
          (gKer N (m + 1) g y (siteEmb i) *
            ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖)) +
        spatialProduct_far m g S β b Lc T R o I ρ y := by
  set K' := Real.exp (β * Real.logb 2 (2 * T)) with hK'
  set ψR := fsPsi β b R with hψR
  set Go := gKer N (m + 1) g y (siteEmb o) with hGo
  set B := spatialProduct_Bw S Lc T R o with hB
  set 𝒦 := Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R) with h𝒦
  set P : Site N → Prop := fun l => T * R < ‖siteVec N l - siteVec N o‖ with hP
  have hψ : 0 ≤ ψR := spp_psi_nonneg hβ b R
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have hKP : ∀ k ∈ 𝒦, ∀ l, P l → k ≠ l := by
    intro k hk l hl hkl
    subst hkl
    rw [h𝒦, Finset.mem_filter] at hk
    have : Lc * R < T * R := mul_lt_mul_of_pos_right hLT hR
    simp only [hP] at hl
    linarith [hk.2]
  have hw : ∀ l, P l → 0 < R / ‖siteVec N l - siteVec N o‖ := by
    intro l hl
    simp only [hP] at hl
    have : 0 < T * R := by positivity
    exact div_pos hR (by linarith)
  -- the per-row bound
  have hi : ∀ i ∈ I, ψR * ∑ k ∈ 𝒦, testAt N m g y (fun f => vecYsq S f i k) ≤
      128 * (ψR * Go * R ^ 2 * scatAlpha S i) +
        8 * K' * (gKer N (m + 1) g y (siteEmb i) *
          ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖) +
        ψR * (2 * (B * ∑ l ∈ Finset.univ.filter P, R / ‖siteVec N l - siteVec N o‖ *
          (scatW S i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2)))) := by
    intro i hiI
    obtain ⟨-, hio⟩ := hrow i hiI
    have h1 : ∑ k ∈ 𝒦, testAt N m g y (fun f => vecYsq S f i k) =
        testAt N m g y (fun f => ∑ k ∈ 𝒦, vecYsq S f i k) :=
      (spp_tA_sum hg m y 𝒦 (fun k f => vecYsq S f i k)
        (fun k _ => spp_vecYsq_cont S (fun l => spp_test_cont N _ l) i k)).symm
    have hfib := fun f => spp_fibre1 hS f i 𝒦 P (fun l => R / ‖siteVec N l - siteVec N o‖) hw hKP
    have h2 : testAt N m g y (fun f => ∑ k ∈ 𝒦, vecYsq S f i k) ≤
        testAt N m g y (fun f =>
          2 * (∑ l ∈ Finset.univ.filter (fun l => ¬ P l), scatW S i l * ‖f l - f i‖ ^ 2) +
          2 * (B * ∑ l ∈ Finset.univ.filter P, R / ‖siteVec N l - siteVec N o‖ *
            (scatW S i l * ‖f l - f i‖ ^ 2))) := by
      refine spp_tA_mono hg m y (fun f => Finset.sum_nonneg fun k _ => spp_vecYsq_nonneg S f i k)
        hfib ?_
      refine (continuous_const.mul (spp_lin_cont m i _ _)).add
        (continuous_const.mul (continuous_const.mul ?_))
      exact continuous_finsetSum _ fun l _ => continuous_const.mul
        (continuous_const.mul (spp_tau_cont m l i))
    have h3 : testAt N m g y (fun f =>
          2 * (∑ l ∈ Finset.univ.filter (fun l => ¬ P l), scatW S i l * ‖f l - f i‖ ^ 2) +
          2 * (B * ∑ l ∈ Finset.univ.filter P, R / ‖siteVec N l - siteVec N o‖ *
            (scatW S i l * ‖f l - f i‖ ^ 2))) =
        2 * (∑ l ∈ Finset.univ.filter (fun l => ¬ P l), scatW S i l *
            testAt N m g y (fun f => ‖f l - f i‖ ^ 2)) +
          2 * (B * ∑ l ∈ Finset.univ.filter P, R / ‖siteVec N l - siteVec N o‖ *
            (scatW S i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2))) := by
      have e2 : ∀ f : Site N → EuclideanSpace ℝ (Fin 5),
          ∑ l ∈ Finset.univ.filter P, R / ‖siteVec N l - siteVec N o‖ *
            (scatW S i l * ‖f l - f i‖ ^ 2) =
          ∑ l ∈ Finset.univ.filter P, (R / ‖siteVec N l - siteVec N o‖ * scatW S i l) *
            ‖f l - f i‖ ^ 2 := fun f => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [e2]
      rw [spp_tA_add hg m y (continuous_const.mul (spp_lin_cont m i _ _))
        (continuous_const.mul (continuous_const.mul (spp_lin_cont m i _ _))),
        spp_tA_const_mul, spp_tA_const_mul, spp_tA_const_mul, spp_tA_lin hg m y i,
        spp_tA_lin hg m y i]
      congr 3
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (h2.trans (le_of_eq h3)) hψ).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    -- the near pairs
    have hGi := gKer_harnack (m := m) hg y i o
    have hfac : (1 + ‖siteVec N i - siteVec N o‖ / 2 ^ m) ^ 4 ≤ 16 := by
      have : ‖siteVec N i - siteVec N o‖ / 2 ^ m ≤ 1 := by
        rw [div_le_one hpow]
        nlinarith
      have h0 : 0 ≤ ‖siteVec N i - siteVec N o‖ / 2 ^ m := by positivity
      have h5 : 1 + ‖siteVec N i - siteVec N o‖ / 2 ^ m ≤ 2 := by linarith
      calc (1 + ‖siteVec N i - siteVec N o‖ / 2 ^ m) ^ 4 ≤ 2 ^ 4 :=
            pow_le_pow_left₀ (by positivity) h5 4
        _ = 16 := by norm_num
    have hG0 := (spp_G_bound hg (m + 1) y (siteEmb o)).1
    have hGi0 := (spp_G_bound hg (m + 1) y (siteEmb i)).1
    have hGio : gKer N (m + 1) g y (siteEmb i) ≤ 16 * Go := hGi.trans
      (mul_le_mul_of_nonneg_right hfac hG0)
    have hpair : ∀ l ∈ Finset.univ.filter (fun l => ¬ P l),
        ψR * (scatW S i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2)) ≤
          scatW S i l * (4 * gKer N (m + 1) g y (siteEmb i) * (R ^ 2 * ψR +
            K' * fsQ β b ‖siteVec N i - siteVec N l‖)) := by
      intro l hl
      have hl' : ‖siteVec N l - siteVec N o‖ ≤ T * R := by
        simp only [hP, Finset.mem_filter, not_lt] at hl
        exact hl.2
      have := spp_near_pair (b := b) hg hm hβ hR hT hCT hTm hio hl' y
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left this (spp_W_nonneg S i l)
    have hW := fun l => spp_W_nonneg S i l
    have hQ := fun l => spp_Q_nonneg hβ b ‖siteVec N i - siteVec N l‖
    calc ψR * (2 * ∑ l ∈ Finset.univ.filter (fun l => ¬ P l), scatW S i l *
            testAt N m g y (fun f => ‖f l - f i‖ ^ 2))
        = 2 * ∑ l ∈ Finset.univ.filter (fun l => ¬ P l),
            ψR * (scatW S i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 2 * ∑ l ∈ Finset.univ.filter (fun l => ¬ P l), scatW S i l *
            (4 * gKer N (m + 1) g y (siteEmb i) * (R ^ 2 * ψR +
              K' * fsQ β b ‖siteVec N i - siteVec N l‖)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) (by norm_num)
      _ ≤ 2 * ∑ l, scatW S i l * (4 * gKer N (m + 1) g y (siteEmb i) * (R ^ 2 * ψR +
              K' * fsQ β b ‖siteVec N i - siteVec N l‖)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun l _ _ => ?_) (by norm_num)
          have := hQ l
          have := hW l
          have : 0 ≤ K' := Real.exp_nonneg _
          positivity
      _ = 8 * gKer N (m + 1) g y (siteEmb i) * (R ^ 2 * ψR) * scatAlpha S i +
          8 * K' * (gKer N (m + 1) g y (siteEmb i) *
            ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖) := by
          unfold scatAlpha
          simp only [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 128 * (ψR * Go * R ^ 2 * scatAlpha S i) +
          8 * K' * (gKer N (m + 1) g y (siteEmb i) *
            ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖) := by
          refine add_le_add ?_ le_rfl
          have hα := spp_alpha_nonneg S i
          have : 0 ≤ R ^ 2 * ψR * scatAlpha S i := by positivity
          nlinarith
  -- sum over the rows
  have hsum : ψR * ∑ i ∈ I, ρ i * ∑ k ∈ 𝒦, testAt N m g y (fun f => vecYsq S f i k) ≤
      ∑ i ∈ I, ρ i * (128 * (ψR * Go * R ^ 2 * scatAlpha S i) +
        8 * K' * (gKer N (m + 1) g y (siteEmb i) *
          ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖) +
        ψR * (2 * (B * ∑ l ∈ Finset.univ.filter P, R / ‖siteVec N l - siteVec N o‖ *
          (scatW S i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hiI => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hi i hiI) (hrow i hiI).1
  refine hsum.trans (le_of_eq ?_)
  unfold spatialProduct_far
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun l _ => by ring

end Pointwise

/-! ### The far part after integration in the centre, §44.1.3 [step:FS3] -/

section FarPart

variable {N : ℕ} [NeZero N] {C₀ L₀ : ℝ} {g : ℝ × ℝ → ℝ}

private theorem spp_tau_intOn (hg : TorusDensity N C₀ L₀ g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (a b : Site N) :
    IntegrableOn (fun y => testAt N m g y (fun f => ‖f a - f b‖ ^ 2)) (torusBox N) :=
  spp_intOn_bdd (spp_box_fin N) (spp_tau_meas hg m a b) fun y => by
    rw [abs_of_nonneg (spp_tau_nonneg hg m y a b)]
    exact spp_tau_le hg hm y a b

/-- `∫_y Σ_{i ∈ I} Σ_{l ∈ F} c_{il} τ_{li}(y) dy ≤ Σ c_{il} r_{li}²` for `c ≥ 0`. -/
private theorem spp_int_tau2 (hg : TorusDensity N C₀ L₀ g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (I F : Finset (Site N)) (c : Site N → Site N → ℝ) (hc : ∀ i ∈ I, ∀ l ∈ F, 0 ≤ c i l) :
    ∫ y in torusBox N, ∑ i ∈ I, ∑ l ∈ F, c i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2) ≤
      ∑ i ∈ I, ∑ l ∈ F, c i l * ‖siteVec N l - siteVec N i‖ ^ 2 := by
  have hint : ∀ i l, IntegrableOn (fun y => c i l * testAt N m g y (fun f => ‖f l - f i‖ ^ 2))
      (torusBox N) := fun i l => (spp_tau_intOn hg hm l i).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hint i l]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_finsetSum _ fun l _ => hint i l]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (testAt_pair hg hm l i) (hc i hi l hl)

private theorem spp_alphaE (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) :
    scatAlpha S i * fsE S β b i = ∑ k, scatW S i k * fsQ β b ‖siteVec N i - siteVec N k‖ := by
  unfold fsE scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    have h0 : ∀ k, scatW S i k = 0 := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => spp_W_nonneg S i k).1 h k
        (Finset.mem_univ _)
      exact this
    simp [h0]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp

/-- `B ≤ 4 (T R²)⁻¹ Σ_{k ∈ 𝒦} d_k` for `2 L ≤ T`. -/
private theorem spatialProduct_Bw_le (S : Matrix (Site N) (Site N) ℂ) {Lc T R : ℝ} (hR : 0 < R)
    (hLT : 2 * Lc ≤ T) (hT : 0 < T) (o : Site N) :
    spatialProduct_Bw S Lc T R o ≤ 4 / (T * R ^ 2) *
      ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R),
        rowEn (scatW S) (siteVec N) k := by
  unfold spatialProduct_Bw rowEn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_filter] at hk
  rw [Finset.mul_sum]
  have hTR : 0 < T * R ^ 2 := by positivity
  calc ∑ l ∈ Finset.univ.filter (fun l => T * R < ‖siteVec N l - siteVec N o‖),
        scatW S k l / (R / ‖siteVec N l - siteVec N o‖)
      ≤ ∑ l ∈ Finset.univ.filter (fun l => T * R < ‖siteVec N l - siteVec N o‖),
        4 / (T * R ^ 2) * (scatW S k l * ‖siteVec N k - siteVec N l‖ ^ 2) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.mem_filter] at hl
        set a := ‖siteVec N l - siteVec N o‖ with ha
        set c := ‖siteVec N k - siteVec N l‖ with hc
        have hW := spp_W_nonneg S k l
        have htri : a ≤ c + Lc * R := by
          have := norm_sub_le_norm_sub_add_norm_sub (siteVec N l) (siteVec N k) (siteVec N o)
          rw [norm_sub_rev (siteVec N l) (siteVec N k)] at this
          linarith [hk.2]
        have hTRp : 0 < T * R := by positivity
        have hac : a ≤ 2 * c := by nlinarith [hl.2]
        have ha0 : 0 < a := hTRp.trans hl.2
        have hc0 : 0 ≤ c := norm_nonneg _
        rw [div_div_eq_mul_div]
        have h1 : a / R ≤ 4 * c ^ 2 / (T * R ^ 2) := by
          rw [div_le_div_iff₀ hR hTR]
          have h3 : a * (T * R) ≤ a * a := mul_le_mul_of_nonneg_left hl.2.le ha0.le
          have h4 : a * a ≤ 4 * c ^ 2 := by nlinarith
          calc a * (T * R ^ 2) = R * (a * (T * R)) := by ring
            _ ≤ R * (4 * c ^ 2) := mul_le_mul_of_nonneg_left (h3.trans h4) hR.le
            _ = 4 * c ^ 2 * R := by ring
        calc scatW S k l * a / R = scatW S k l * (a / R) := by ring
          _ ≤ scatW S k l * (4 * c ^ 2 / (T * R ^ 2)) := mul_le_mul_of_nonneg_left h1 hW
          _ = 4 / (T * R ^ 2) * (scatW S k l * c ^ 2) := by ring
    _ ≤ ∑ l, 4 / (T * R ^ 2) * (scatW S k l * ‖siteVec N k - siteVec N l‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (spp_W_nonneg S k l) (sq_nonneg _))

/-- The far part of one group, integrated in the centre:
`∫ far ≤ 16 C² D ψ(R) T⁻¹ Σ_{k ∈ 𝒦} d_k`. -/
private theorem spp_far_int (hg : TorusDensity N C₀ L₀ g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (S : Matrix (Site N) (Site N) ℂ) {β b Lc T Cg D R : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ Real.log 2) (hR : 0 < R) (hLT : 2 * Lc ≤ T) (hCg : 0 ≤ Cg)
    (hCT : Cg + 1 ≤ T) (o : Site N) (I : Finset (Site N)) (ρ : Site N → ℝ)
    (hrow : ∀ i ∈ I, 0 ≤ ρ i ∧ ‖siteVec N i - siteVec N o‖ ≤ Cg * R ∧
      fsE S β b i ≤ Cg * fsQ β b R)
    (hap : ∑ i ∈ I, ρ i * scatAlpha S i ≤ Cg * D) :
    ∫ y in torusBox N, spatialProduct_far m g S β b Lc T R o I ρ y ≤
      16 * Cg ^ 2 * D * fsPsi β b R / T *
        ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R),
          rowEn (scatW S) (siteVec N) k := by
  have hT : 0 < T := by linarith
  set F := Finset.univ.filter (fun l => T * R < ‖siteVec N l - siteVec N o‖) with hF
  set B := spatialProduct_Bw S Lc T R o with hB
  set ψR := fsPsi β b R with hψR
  have hψ : 0 ≤ ψR := spp_psi_nonneg hβ b R
  have hB0 : 0 ≤ B := by
    rw [hB]
    unfold spatialProduct_Bw
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l hl => ?_
    rw [Finset.mem_filter] at hl
    have : 0 < ‖siteVec N l - siteVec N o‖ := (by positivity : (0 : ℝ) < T * R).trans hl.2
    exact div_nonneg (spp_W_nonneg S k l) (by positivity)
  have hform : ∀ y, spatialProduct_far m g S β b Lc T R o I ρ y = ∑ i ∈ I, ∑ l ∈ F,
      (ψR * ρ i * 2 * B * (R / ‖siteVec N l - siteVec N o‖) * scatW S i l) *
        testAt N m g y (fun f => ‖f l - f i‖ ^ 2) := fun y => by
    unfold spatialProduct_far
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hform]
  have hcoef : ∀ i ∈ I, ∀ l ∈ F,
      0 ≤ ψR * ρ i * 2 * B * (R / ‖siteVec N l - siteVec N o‖) * scatW S i l := by
    intro i hi l hl
    have := (hrow i hi).1
    have := spp_W_nonneg S i l
    have : 0 ≤ ‖siteVec N l - siteVec N o‖ := norm_nonneg _
    positivity
  refine (spp_int_tau2 hg hm I F _ hcoef).trans ?_
  -- the pointwise bound `ψ(R) (R / r_{lo}) r_{il}² ≤ 2 Q(r_{il})`
  have hpt : ∀ i ∈ I, ∀ l ∈ F, ψR * (R / ‖siteVec N l - siteVec N o‖) *
      ‖siteVec N l - siteVec N i‖ ^ 2 ≤ 2 * fsQ β b ‖siteVec N i - siteVec N l‖ := by
    intro i hi l hl
    rw [hF, Finset.mem_filter] at hl
    have hio := (hrow i hi).2.1
    set a := ‖siteVec N l - siteVec N o‖ with ha
    rw [norm_sub_rev (siteVec N l) (siteVec N i)]
    set r := ‖siteVec N i - siteVec N l‖ with hr
    have h1 : a ≤ r + Cg * R := by
      have := norm_sub_le_norm_sub_add_norm_sub (siteVec N l) (siteVec N i) (siteVec N o)
      rw [norm_sub_rev (siteVec N l) (siteVec N i)] at this
      linarith
    have h2 : r ≤ a + Cg * R := by
      have := norm_sub_le_norm_sub_add_norm_sub (siteVec N i) (siteVec N o) (siteVec N l)
      rw [norm_sub_rev (siteVec N o) (siteVec N l)] at this
      linarith
    have hTR : T * R < a := hl.2
    have hRr : R ≤ r := by nlinarith
    have hr2 : r ≤ 2 * a := by nlinarith
    have ha0 : 0 < a := by nlinarith
    have hpsi := spp_psi_lin (b := b) hβ hβ2 hR hRr
    have hψr := spp_psi_nonneg hβ b r
    unfold fsQ
    calc ψR * (R / a) * r ^ 2 ≤ (r / R * fsPsi β b r) * (R / a) * r ^ 2 := by
          gcongr
      _ = r / a * (r ^ 2 * fsPsi β b r) := by field_simp
      _ ≤ 2 * (r ^ 2 * fsPsi β b r) := by
          gcongr
          rw [div_le_iff₀ ha0]
          linarith
  have hQR : ∀ i ∈ I, ∑ l ∈ F, scatW S i l * fsQ β b ‖siteVec N i - siteVec N l‖ ≤
      scatAlpha S i * (Cg * fsQ β b R) := by
    intro i hi
    calc ∑ l ∈ F, scatW S i l * fsQ β b ‖siteVec N i - siteVec N l‖
        ≤ ∑ l, scatW S i l * fsQ β b ‖siteVec N i - siteVec N l‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ =>
            mul_nonneg (spp_W_nonneg S i l) (spp_Q_nonneg hβ b _)
      _ = scatAlpha S i * fsE S β b i := (spp_alphaE S β b i).symm
      _ ≤ scatAlpha S i * (Cg * fsQ β b R) :=
          mul_le_mul_of_nonneg_left (hrow i hi).2.2 (spp_alpha_nonneg S i)
  have hBle := spatialProduct_Bw_le S hR hLT hT o
  calc ∑ i ∈ I, ∑ l ∈ F, ψR * ρ i * 2 * B * (R / ‖siteVec N l - siteVec N o‖) * scatW S i l *
        ‖siteVec N l - siteVec N i‖ ^ 2
      ≤ ∑ i ∈ I, ∑ l ∈ F, ρ i * 2 * B * scatW S i l *
          (2 * fsQ β b ‖siteVec N i - siteVec N l‖) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => ?_
        have h := hpt i hi l hl
        have h0 : 0 ≤ ρ i * 2 * B * scatW S i l := by
          have := (hrow i hi).1
          have := spp_W_nonneg S i l
          positivity
        calc ψR * ρ i * 2 * B * (R / ‖siteVec N l - siteVec N o‖) * scatW S i l *
              ‖siteVec N l - siteVec N i‖ ^ 2 = ρ i * 2 * B * scatW S i l *
              (ψR * (R / ‖siteVec N l - siteVec N o‖) * ‖siteVec N l - siteVec N i‖ ^ 2) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h h0
    _ = 4 * B * ∑ i ∈ I, ρ i * ∑ l ∈ F, scatW S i l * fsQ β b ‖siteVec N i - siteVec N l‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ 4 * B * ∑ i ∈ I, ρ i * (scatAlpha S i * (Cg * fsQ β b R)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hQR i hi) (hrow i hi).1
    _ = 4 * B * (Cg * fsQ β b R) * ∑ i ∈ I, ρ i * scatAlpha S i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 4 * B * (Cg * fsQ β b R) * (Cg * D) := by
        refine mul_le_mul_of_nonneg_left hap ?_
        have := spp_Q_nonneg hβ b R
        positivity
    _ ≤ 4 * (4 / (T * R ^ 2) *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R),
            rowEn (scatW S) (siteVec N) k) * (Cg * fsQ β b R) * (Cg * D) := by
        have := spp_Q_nonneg hβ b R
        have hD : 0 ≤ Cg * D := by
          by_contra hneg
          push Not at hneg
          have : 0 ≤ ∑ i ∈ I, ρ i * scatAlpha S i :=
            Finset.sum_nonneg fun i hi => mul_nonneg (hrow i hi).1 (spp_alpha_nonneg S i)
          linarith
        gcongr
    _ = 16 * Cg ^ 2 * D * ψR / T *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R),
            rowEn (scatW S) (siteVec N) k := by
        rw [hψR]
        unfold fsQ
        field_simp
        ring

end FarPart

/-! ### The remote pairing in one group, (44.12)–(44.13) [eq:FS12] -/

section Remote

variable {N : ℕ} [NeZero N] {C₀ L₀ : ℝ} {g : ℝ × ℝ → ℝ}

/-- `Σ_{k : r_{ko} > L R} Σ_{j ∈ J} W_{kj} ≤ 4 (L R)⁻² Σ_{j ∈ J} d_j` for `r_{jo} ≤ L R/2`. -/
private theorem spp_tail_le {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) {Lc R : ℝ}
    (hLR : 0 < Lc * R) (o : Site N) (J : Finset (Site N))
    (hJ : ∀ j ∈ J, 2 * ‖siteVec N j - siteVec N o‖ ≤ Lc * R) :
    ∑ k ∈ Finset.univ.filter (fun k => Lc * R < ‖siteVec N k - siteVec N o‖),
      ∑ j ∈ J, scatW S k j ≤ 4 / (Lc * R) ^ 2 * ∑ j ∈ J, rowEn (scatW S) (siteVec N) j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  unfold rowEn
  rw [Finset.mul_sum]
  have hpos : 0 < (Lc * R) ^ 2 := by positivity
  calc ∑ k ∈ Finset.univ.filter (fun k => Lc * R < ‖siteVec N k - siteVec N o‖), scatW S k j
      ≤ ∑ k ∈ Finset.univ.filter (fun k => Lc * R < ‖siteVec N k - siteVec N o‖),
          4 / (Lc * R) ^ 2 * (scatW S j k * ‖siteVec N j - siteVec N k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_filter] at hk
        rw [spp_W_symm hT k j]
        have htri := norm_sub_le_norm_sub_add_norm_sub (siteVec N k) (siteVec N j) (siteVec N o)
        rw [norm_sub_rev (siteVec N k) (siteVec N j)] at htri
        have h1 : Lc * R ≤ 2 * ‖siteVec N j - siteVec N k‖ := by linarith [hJ j hj, hk.2]
        have h2 : (Lc * R) ^ 2 ≤ 4 * ‖siteVec N j - siteVec N k‖ ^ 2 := by nlinarith
        have hW := spp_W_nonneg S j k
        rw [← mul_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
        nlinarith
    _ ≤ ∑ k, 4 / (Lc * R) ^ 2 * (scatW S j k * ‖siteVec N j - siteVec N k‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (spp_W_nonneg S j k) (sq_nonneg _))

/-- The remote pairing of one group at the centre `y` (§44.1.3, with (44.12)):
`|X'_{m,y}(Σ Re⟨U, Σ_{k remote} B_{kj} Y_{ik}⟩)| ≤ 2 C² L⁻¹ Λ_o(y) Σ_J d_j +
(2L)⁻¹ Σ_{i ∈ I} ρ_i Σ_k W_{ik} τ_{ki}(y)`. -/
private theorem spp_remote_pt (hg : TorusDensity N C₀ L₀ g) (m : ℕ)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hT : Sᵀ = S)
    {Lc Cg R : ℝ} (hLc : 0 < Lc) (hR : 0 < R) (hCL : 2 * Cg ≤ Lc) (o : Site N)
    (I J : Finset (Site N)) (ρ : Site N → ℝ) (hρ : ∀ i ∈ I, 0 < ρ i)
    (hJ : ∀ j ∈ J, ‖siteVec N j - siteVec N o‖ ≤ Cg * R)
    (U : (Site N → EuclideanSpace ℝ (Fin 5)) → Site N → Site N → EuclideanSpace ℂ (Fin 5))
    (hU : ∀ (x : ℝ × ℝ) (c : Site N → ℂ),
      ∑ i ∈ I, (ρ i)⁻¹ * ‖∑ j ∈ J, c j • U (sphereTest N (2 ^ m) x) i j‖ ^ 2 ≤
        Cg ^ 2 * R ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) * ∑ j ∈ J, ‖c j‖ ^ 2)
    (y : ℝ × ℝ) :
    |testAt N m g y (fun f => ∑ i ∈ I, ∑ j ∈ J, (inner ℂ (U f i j)
        (∑ k ∈ Finset.univ.filter (fun k => Lc * R < ‖siteVec N k - siteVec N o‖),
          (S - 1) k j • testVar S (fsCplx f) i k)).re)| ≤
      2 * Cg ^ 2 / Lc * (∑ j ∈ J, rowEn (scatW S) (siteVec N) j) *
          (∫ x in torusBox N, gKer N m g y x * sphereLam N (2 ^ m) x (siteEmb o)) +
        1 / (2 * Lc) * ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) *
          testAt N m g y (fun f => ‖f k - f i‖ ^ 2) := by
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  set dJ := ∑ j ∈ J, rowEn (scatW S) (siteVec N) j with hdJ
  have hdJ0 : 0 ≤ dJ := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (spp_W_nonneg S j k) (sq_nonneg _)
  have hlamc : Continuous fun x => sphereLam N (2 ^ m) x (siteEmb o) :=
    spp_lam_cont' N hpow continuous_id continuous_const
  have hvc : Continuous fun x => ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) *
      ‖sphereTest N (2 ^ m) x k - sphereTest N (2 ^ m) x i‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      continuous_const.mul (spp_tau_cont m k i)
  have hJ2 : ∀ j ∈ J, 2 * ‖siteVec N j - siteVec N o‖ ≤ Lc * R := fun j hj => by
    have := hJ j hj
    nlinarith
  have hLR : 0 < Lc * R := by positivity
  have htail := spp_tail_le (N := N) hT hLR o J hJ2
  refine (spp_tA_abs hg m y (u := fun x => 2 * Cg ^ 2 / Lc * dJ *
      sphereLam N (2 ^ m) x (siteEmb o) + 1 / (2 * Lc) * ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) *
        ‖sphereTest N (2 ^ m) x k - sphereTest N (2 ^ m) x i‖ ^ 2)
      ((continuous_const.mul hlamc).add (continuous_const.mul hvc)) fun x => ?_).trans
    (le_of_eq ?_)
  · -- the fibre bound at `x`
    set f := sphereTest N (2 ^ m) x with hf
    have hlam := (sphereLam_pos N hpow x (siteEmb o)).le
    have h := spp_fibre2 S f I J
      (Finset.univ.filter (fun k => Lc * R < ‖siteVec N k - siteVec N o‖)) ρ hρ (U f) _ (hU x) hLc
    refine h.trans (add_le_add ?_ (le_of_eq ?_))
    · calc Lc / 2 * (Cg ^ 2 * R ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) *
            ∑ k ∈ Finset.univ.filter (fun k => Lc * R < ‖siteVec N k - siteVec N o‖),
              ∑ j ∈ J, scatW S k j)
          ≤ Lc / 2 * (Cg ^ 2 * R ^ 2 * sphereLam N (2 ^ m) x (siteEmb o) *
            (4 / (Lc * R) ^ 2 * dJ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail ?_) (by positivity)
            positivity
        _ = 2 * Cg ^ 2 / Lc * dJ * sphereLam N (2 ^ m) x (siteEmb o) := by
            field_simp
            ring
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (variations_le hS f).1 i, rowEn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_sub_rev (f i) (f k)]
      ring
  · -- the integral of the bound
    rw [integral_congr_ae (g := fun x => (2 * Cg ^ 2 / Lc * dJ) * (gKer N m g y x *
        sphereLam N (2 ^ m) x (siteEmb o)) + 1 / (2 * Lc) * (gKer N m g y x *
          ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) *
            ‖sphereTest N (2 ^ m) x k - sphereTest N (2 ^ m) x i‖ ^ 2))
      (ae_of_all _ fun x => by ring)]
    rw [integral_add ((spp_G_int hg m y hlamc).const_mul _) ((spp_G_int hg m y hvc).const_mul _),
      integral_const_mul, integral_const_mul]
    have e : ∫ x in torusBox N, gKer N m g y x * ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) *
        ‖sphereTest N (2 ^ m) x k - sphereTest N (2 ^ m) x i‖ ^ 2 =
        testAt N m g y (fun f => ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) * ‖f k - f i‖ ^ 2) := rfl
    have e2 : testAt N m g y (fun f => ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) * ‖f k - f i‖ ^ 2) =
        ∑ i ∈ I, ∑ k, (ρ i * scatW S i k) * testAt N m g y (fun f => ‖f k - f i‖ ^ 2) := by
      rw [spp_tA_sum hg m y I _ (fun i _ => spp_lin_cont m i _ _)]
      exact Finset.sum_congr rfl fun i _ => spp_tA_lin hg m y i _ _
    rw [e, e2]

end Remote

/-! ### Measurability of the integrands in (sample, time, centre, offset) -/

section Measur

private theorem spp_psi_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsPsi β v.1 v.2 := by
  unfold fsPsi Real.logb
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private theorem spp_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ
  exact (measurable_snd.pow_const 2).mul (spp_psi_meas β)

private theorem spp_W_meas {α : Type*} [MeasurableSpace α] {N : ℕ}
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i k : Site N) : Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

/-- A sum over a filter whose predicate depends measurably on the point. -/
private theorem spp_filter_meas {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : α → ι → Prop}
    [∀ a, DecidablePred (P a)] (hP : ∀ k, MeasurableSet {a | P a k}) {F : α → ι → ℝ}
    (hF : ∀ k, Measurable fun a => F a k) :
    Measurable fun a => ∑ k ∈ Finset.univ.filter (P a), F a k := by
  simp_rw [Finset.sum_filter]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite (hP k) (hF k) measurable_const

open scoped Classical in
/-- The selections of a family of groups are measurable (the last four fields of
`GroupHyp`): a function of the data of the group `t` that is measurable for fixed cell point
and index sets is measurable in (sample, time, centre, offset). -/
private theorem spp_fam_meas {X : FSData} {Cg : ℝ} {n : ℕ}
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

end Measur

/-! ### The integrands of the proof of (44.13) and their brackets -/

section Integrands

private theorem spp_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

private theorem spp_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

/-- `Σ_t Σ_{j ∈ A_t} w_{tj} d_j ≤ M Σ_j d_j` when `Σ_{t ∋ j} w_{tj} ≤ M` and `d ≥ 0`. -/
private theorem spp_swap_w {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Fin n → Finset ι) (w : Fin n → ι → ℝ) (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) {M : ℝ}
    (hM : ∀ j, ∑ t ∈ Finset.univ.filter (fun t => j ∈ A t), w t j ≤ M) :
    ∑ t, ∑ j ∈ A t, w t j * d j ≤ M * ∑ j, d j := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter (fun t => j ∈ A t))
    (fun t j => by simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hM j) (hd j)

private theorem spp_profU (X : FSData) (b r : ℝ) : profU X.psi b r = fsQ X.beta b r := by
  unfold profU fsQ fsPsi FSData.psi
  split_ifs <;> simp

variable {X : FSData}

/-- The scales of the groups: `4 ≤ R` and `2 𝓑^{100} R ≤ R_m`. -/
private theorem spp_gfacts (hAmb : X.Ambient) (hh : 25 ≤ X.h) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) (t : Fin n)
    (p : X.Ω × ℝ) (z : ℝ) (hz : z ∈ Set.Icc 0 X.Z) :
    4 ≤ (Γ t p z).R ∧ 2 * X.Bp ^ (100 : ℝ) * (Γ t p z).R ≤ 2 ^ X.m := by
  obtain ⟨⟨k, hk⟩, hl⟩ := hG.scale t p z hz
  obtain ⟨hw1, hw2⟩ := hAmb.window p.2 z hz.1 hz.2
  rw [hk, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, abs_le] at hl
  have hBp : 0 < X.Bp := by linarith [hAmb.D_ge, hAmb.D_le]
  have hk2 : (2 : ℝ) ≤ k := by nlinarith
  rw [hk]
  refine ⟨?_, ?_⟩
  · have : 2 ≤ k := by exact_mod_cast hk2
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) this
  · have e1 : X.Bp ^ (100 : ℝ) = Real.exp (100 * X.h) := by
      rw [Real.rpow_def_of_pos hBp, FSData.h, mul_comm]
    have e2 : ∀ j : ℕ, (2 : ℝ) ^ j = Real.exp (Real.log 2 * j) := fun j => by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    rw [e1, e2, e2, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    have hl2 := Real.log_two_gt_d9
    have hl3 := Real.log_two_lt_d9
    have h1 : X.h ^ 3 - 16 * X.h ^ 2 ≥ 225 * X.h := by nlinarith
    have h2 : (X.m : ℝ) - k ≥ X.h ^ 3 - 16 * X.h ^ 2 := by linarith
    have h3 : Real.log 2 * ((X.m : ℝ) - k) ≥ 0.69 * (X.h ^ 3 - 16 * X.h ^ 2) := by
      have : 0 ≤ X.h ^ 3 - 16 * X.h ^ 2 := by linarith
      nlinarith
    nlinarith

end Integrands

/-! ### Measurability and bounds of the integrands -/

section GoodIntegrands

variable {X : FSData} {C₀ L₀ : ℝ}

private theorem spp_good_of {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Φ w.1 w.2) {M : ℝ}
    (hb : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ Φ q z ∧ Φ q z ≤ M) : spatialProduct_good X Φ :=
  ⟨hm, M, fun q z hz => abs_le.2 ⟨by linarith [(hb q z hz).1, (hb q z hz).2], (hb q z hz).2⟩⟩

private theorem spp_alpha_meas (hA : X.Admissible) (i : Site X.N) :
    Measurable fun p => scatAlpha (X.S p) i := by
  unfold scatAlpha
  exact Finset.measurable_sum _ fun k _ => spp_W_meas hA.meas i k

private theorem spp_d_meas (hA : X.Admissible) (j : Site X.N) :
    Measurable fun p => rowEn (scatW (X.S p)) (siteVec X.N) j := by
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ => (spp_W_meas hA.meas j k).mul_const _

private theorem spp_beta_nonneg (hh : 25 ≤ X.h) : 0 ≤ X.beta := by
  unfold FSData.beta
  exact div_nonneg zero_le_one (by linarith)

private theorem spp_Bp_ge (hAmb : X.Ambient) : 1 ≤ X.Bp := hAmb.D_ge.trans hAmb.D_le

private theorem spp_psi_meas' (hA : X.Admissible) :
    Measurable fun v : (ℝ × (Site X.N → ℝ)) × (((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ) =>
      fsPsi X.beta (X.b₀ v.2.1.1.2 + v.2.2) v.1.1 :=
  (spp_psi_meas _).comp (((hA.b₀_meas.comp measurable_snd.fst.fst.snd).add
    measurable_snd.snd).prodMk measurable_fst.fst)

private theorem spp_W_bd (hA : X.Admissible) (p : X.Ω × ℝ) (i k : Site X.N) :
    0 ≤ scatW (X.S p) i k ∧ scatW (X.S p) i k ≤ 4 :=
  ⟨spp_W_nonneg _ i k, spp_W_le (hA.unitary p) i k⟩

private theorem spp_d_bd (hA : X.Admissible) (p : X.Ω × ℝ) (j : Site X.N) :
    0 ≤ rowEn (scatW (X.S p)) (siteVec X.N) j ∧
      rowEn (scatW (X.S p)) (siteVec X.N) j ≤
        Fintype.card (Site X.N) * (4 * (X.N : ℝ) ^ 2) := by
  unfold rowEn
  refine spp_sum_bd _ (by positivity) fun k _ => spp_mul_bd (spp_W_bd hA p j k) ⟨sq_nonneg _, ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (spp_r_le j k) 2

/-- The mass integrand, the last line of (44.11). -/
private theorem spp_good_mass (hA : X.Admissible) (hAmb : X.Ambient) (hh : 25 ≤ X.h)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      X.G q.2 (Γ t q.1 z).o * (Γ t q.1 z).R ^ 2 *
        ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i * scatAlpha (X.S q.1) i) := by
  have hβ := spp_beta_nonneg hh
  have hT1 : 1 ≤ X.Bp ^ (100 : ℝ) := Real.one_le_rpow (spp_Bp_ge hAmb) (by norm_num)
  refine spp_good_of (Finset.measurable_sum _ fun t _ => spp_fam_meas hG t
    (fun R ρ o I _ w => fsPsi X.beta (X.b₀ w.1.1.2 + w.2) R * X.G w.1.2 o * R ^ 2 *
      ∑ i ∈ I, ρ i * scatAlpha (X.S w.1.1) i) fun o I J => ?_)
    (M := Fintype.card (Fin n) * (X.beta / 2 * (C₀ / L₀ ^ 2) * ((2 : ℝ) ^ X.m) ^ 2 * (Cg * X.D)))
    fun q z hz => ?_
  · refine (((spp_psi_meas' hA).mul ((spp_G_meas hg (X.m + 1)).comp
      (measurable_snd.fst.snd.prodMk measurable_const))).mul
      (measurable_fst.fst.pow_const 2)).mul ?_
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst.snd).mul
      ((spp_alpha_meas hA i).comp measurable_snd.fst.fst)
  · have hap0 : ∀ t, 0 ≤ ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i * scatAlpha (X.S q.1) i :=
      fun t => Finset.sum_nonneg fun i hi =>
        mul_nonneg (hG.rows t q.1 z hz i hi).1.le (spp_alpha_nonneg _ i)
    have hCD : 0 ≤ Cg * X.D := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        -- no groups: the bound is `0`
        have := hG.cells q.1 z hz 0 (0 : Site X.N)
        simp at this
        exact mul_nonneg this (by linarith [hAmb.D_ge])
      · exact (hap0 ⟨0, hn⟩).trans (hG.aperture ⟨0, hn⟩ q.1 z hz)
    have hGM : 0 ≤ C₀ / L₀ ^ 2 := (spp_G_bound hg 0 0 0).1.trans (spp_G_bound hg 0 0 0).2
    refine spp_sum_bd _ (by positivity) fun t _ => ?_
    obtain ⟨h4, hTm⟩ := spp_gfacts hAmb hh hG t q.1 z hz
    have hR : (Γ t q.1 z).R ≤ 2 ^ X.m := by nlinarith
    refine spp_mul_bd (spp_mul_bd (spp_mul_bd ⟨spp_psi_nonneg hβ _ _, spp_psi_le hβ _ _⟩
      (spp_G_bound hg _ _ _)) ⟨sq_nonneg _, pow_le_pow_left₀ (by linarith) hR 2⟩)
      ⟨hap0 t, hG.aperture t q.1 z hz⟩

/-- The energy integrand `Σ_i G_i α_i E_i` of `𝓕`. -/
private theorem spp_good_ffi (hA : X.Admissible) (hh : 25 ≤ X.h)
    (hg : TorusDensity X.N C₀ L₀ X.g) :
    spatialProduct_good X (fun q z => wEnergy (X.S q.1) (X.wt q z)) := by
  have hβ := spp_beta_nonneg hh
  have hform : ∀ q z, wEnergy (X.S q.1) (X.wt q z) = ∑ i, ∑ k, scatW (X.S q.1) i k *
      (gKer X.N (X.m + 1) X.g q.2 (siteEmb i) *
        fsQ X.beta (X.b₀ q.1.2 + z) ‖siteVec X.N i - siteVec X.N k‖) := fun q z => by
    simp only [wEnergy, FSData.wt, oneWeight, spp_profU, FSData.G]
  simp_rw [hform]
  refine spp_good_of ?_ (M := Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
    (4 * (C₀ / L₀ ^ 2 * ((X.N : ℝ) ^ 2 * (X.beta / 2)))))) fun q z hz => ?_
  · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
    refine ((spp_W_meas hA.meas i k).comp measurable_fst.fst).mul
      (((spp_G_meas hg (X.m + 1)).comp (measurable_fst.snd.prodMk measurable_const)).mul ?_)
    exact (spp_Q_meas _).comp (((hA.b₀_meas.comp measurable_fst.fst.snd).add
      measurable_snd).prodMk measurable_const)
  · have hGM : 0 ≤ C₀ / L₀ ^ 2 := (spp_G_bound hg 0 0 0).1.trans (spp_G_bound hg 0 0 0).2
    refine spp_sum_bd _ (by positivity) fun i _ => spp_sum_bd _ (by positivity) fun k _ => ?_
    refine spp_mul_bd (spp_W_bd hA q.1 i k) (spp_mul_bd (spp_G_bound hg _ _ _) ?_)
    unfold fsQ
    exact spp_mul_bd ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (spp_r_le i k) 2⟩
      ⟨spp_psi_nonneg hβ _ _, spp_psi_le hβ _ _⟩

private theorem spp_far_bd {N : ℕ} [NeZero N] {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L₀ g)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {β b Lc T R : ℝ} (hβ : 0 ≤ β) (hR : 4 ≤ R) (hT : 1 ≤ T)
    (o : Site N) (I : Finset (Site N)) (ρ : Site N → ℝ) (hρ : ∀ i ∈ I, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (y : ℝ × ℝ) :
    0 ≤ spatialProduct_far m g S β b Lc T R o I ρ y ∧ spatialProduct_far m g S β b Lc T R o I ρ y ≤
      β / 2 * (Fintype.card (Site N) * (1 * (2 * ((Fintype.card (Site N) *
        (Fintype.card (Site N) * (N : ℝ))) * (Fintype.card (Site N) *
          (1 * (4 * ((1 + N) ^ 2 * (N : ℝ) ^ 2 * (C₀ / L₀ ^ 2))))))))) := by
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (spp_G_bound hg 0 0 0).1.trans (spp_G_bound hg 0 0 0).2
  have hW : ∀ i k, 0 ≤ scatW S i k ∧ scatW S i k ≤ 4 := fun i k =>
    ⟨spp_W_nonneg S i k, spp_W_le hS i k⟩
  have hB : 0 ≤ spatialProduct_Bw S Lc T R o ∧ spatialProduct_Bw S Lc T R o ≤
      Fintype.card (Site N) * (Fintype.card (Site N) * (N : ℝ)) := by
    unfold spatialProduct_Bw
    refine spp_sum_bd _ (by positivity) fun k _ => spp_sum_bd _ (by positivity) fun l _ => ?_
    have hr := spp_r_le l o
    have hr0 := norm_nonneg (siteVec N l - siteVec N o)
    rw [div_div_eq_mul_div]
    refine ⟨div_nonneg (mul_nonneg (hW k l).1 hr0) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul (hW k l).2 hr hr0 (by norm_num)
    nlinarith
  unfold spatialProduct_far
  refine spp_mul_bd ⟨spp_psi_nonneg hβ _ _, spp_psi_le hβ _ _⟩
    (spp_sum_bd _ (by positivity) fun i hi => spp_mul_bd (hρ i hi)
      (spp_mul_bd ⟨by norm_num, le_rfl⟩ (spp_mul_bd hB
        (spp_sum_bd _ (by positivity) fun l hl => ?_))))
  rw [Finset.mem_filter] at hl
  have hr0 : 0 < ‖siteVec N l - siteVec N o‖ := by nlinarith [hl.2]
  refine spp_mul_bd ⟨by positivity, ?_⟩ (spp_mul_bd (hW i l)
    ⟨spp_tau_nonneg hg m y l i, spp_tau_le hg hm y l i⟩)
  rw [div_le_one hr0]
  nlinarith [hl.2]

private theorem spp_far_meas {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L₀ g) (m : ℕ) {S : α → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) {β Lc T : ℝ} {b R : α → ℝ} (hb : Measurable b)
    (hR : Measurable R) {ρ : α → Site N → ℝ} (hρ : ∀ i, Measurable fun a => ρ a i)
    {y : α → ℝ × ℝ} (hy : Measurable y) (o : Site N) (I : Finset (Site N)) :
    Measurable fun a => spatialProduct_far m g (S a) β (b a) Lc T (R a) o I (ρ a) (y a) := by
  unfold spatialProduct_far spatialProduct_Bw
  have hW : ∀ i k, Measurable fun a => scatW (S a) i k := fun i k => spp_W_meas hS i k
  have hF : ∀ k, MeasurableSet {a | T * R a < ‖siteVec N k - siteVec N o‖} := fun k =>
    measurableSet_lt (measurable_const.mul hR) measurable_const
  have hK : ∀ k, MeasurableSet {a | ‖siteVec N k - siteVec N o‖ ≤ Lc * R a} := fun k =>
    measurableSet_le measurable_const (measurable_const.mul hR)
  have hB : Measurable fun a =>
      ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R a),
        ∑ l ∈ Finset.univ.filter (fun l => T * R a < ‖siteVec N l - siteVec N o‖),
          scatW (S a) k l / (R a / ‖siteVec N l - siteVec N o‖) :=
    spp_filter_meas (P := fun a k => ‖siteVec N k - siteVec N o‖ ≤ Lc * R a) hK
      fun k => spp_filter_meas (P := fun a l => T * R a < ‖siteVec N l - siteVec N o‖) hF
        fun l => (hW k l).div (hR.div_const _)
  have hψ : Measurable fun a => fsPsi β (b a) (R a) := (spp_psi_meas β).comp (hb.prodMk hR)
  refine hψ.mul (Finset.measurable_sum _ fun i _ =>
    (hρ i).mul (measurable_const.mul (hB.mul ?_)))
  exact spp_filter_meas (P := fun a l => T * R a < ‖siteVec N l - siteVec N o‖) hF
    fun l => (hR.div_const _).mul ((hW i l).mul ((spp_tau_meas hg m l i).comp hy))

private theorem spp_good_far (hA : X.Admissible) (hAmb : X.Ambient) (hh : 25 ≤ X.h)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) (Lc : ℝ) :
    spatialProduct_good X (fun q z => ∑ t, spatialProduct_far X.m X.g (X.S q.1) X.beta
      (X.b₀ q.1.2 + z) Lc
      (X.Bp ^ (100 : ℝ)) (Γ t q.1 z).R (Γ t q.1 z).o (Γ t q.1 z).I (Γ t q.1 z).ρ q.2) := by
  have hβ := spp_beta_nonneg hh
  have hT1 : 1 ≤ X.Bp ^ (100 : ℝ) := Real.one_le_rpow (spp_Bp_ge hAmb) (by norm_num)
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (spp_G_bound hg 0 0 0).1.trans (spp_G_bound hg 0 0 0).2
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, Mf = X.beta / 2 * (Fintype.card (Site X.N) *
    (1 * (2 * ((Fintype.card (Site X.N) *
    (Fintype.card (Site X.N) * (X.N : ℝ))) * (Fintype.card (Site X.N) *
      (1 * (4 * ((1 + X.N) ^ 2 * (X.N : ℝ) ^ 2 * (C₀ / L₀ ^ 2))))))))) := ⟨_, rfl⟩
  have hMf0 : 0 ≤ Mf := by rw [hMf]; positivity
  have hb : ∀ (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ), z ∈ Set.Icc 0 X.Z →
      0 ≤ ∑ t, spatialProduct_far X.m X.g (X.S q.1) X.beta
      (X.b₀ q.1.2 + z) Lc (X.Bp ^ (100 : ℝ)) (Γ t q.1 z).R (Γ t q.1 z).o (Γ t q.1 z).I
        (Γ t q.1 z).ρ q.2 ∧ ∑ t, spatialProduct_far X.m X.g (X.S q.1) X.beta (X.b₀ q.1.2 + z) Lc
      (X.Bp ^ (100 : ℝ)) (Γ t q.1 z).R (Γ t q.1 z).o (Γ t q.1 z).I (Γ t q.1 z).ρ q.2 ≤
        Fintype.card (Fin n) * Mf := fun q z hz =>
    spp_sum_bd _ hMf0 fun t _ => hMf ▸ spp_far_bd hg hAmb.scale (hA.unitary q.1) hβ
      (spp_gfacts hAmb hh hG t q.1 z hz).1 hT1 _ _ _
      (fun i hi => ⟨(hG.rows t q.1 z hz i hi).1.le, (hG.rows t q.1 z hz i hi).2.1⟩) _
  refine spp_good_of ?_ hb
  refine Finset.measurable_sum _ fun t _ => spp_fam_meas hG t
    (fun R ρ o I _ w => spatialProduct_far X.m X.g (X.S w.1.1) X.beta (X.b₀ w.1.1.2 + w.2) Lc
      (X.Bp ^ (100 : ℝ)) R o I ρ w.1.2) fun o I J => ?_
  exact spp_far_meas hg X.m (fun i k => (hA.meas i k).comp measurable_snd.fst.fst)
    ((hA.b₀_meas.comp measurable_snd.fst.fst.snd).add measurable_snd.snd) measurable_fst.fst
    (fun i => (measurable_pi_apply i).comp measurable_fst.snd) measurable_snd.fst.snd o I

/-- The bound of the remote pairing of the groups, (44.13). -/
private theorem spp_good_rem (hA : X.Admissible) (hAmb : X.Ambient) (hh : 25 ≤ X.h)
    (hg : TorusDensity X.N C₀ L₀ X.g) {Cg : ℝ} {n : ℕ}
    {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N} (hG : X.GroupHyp Cg Γ) {Lc : ℝ} (hLc : 0 < Lc) :
    spatialProduct_good X (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      (2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t q.1 z).J, rowEn (scatW (X.S q.1)) (siteVec X.N) j) *
          (∫ x in torusBox X.N, gKer X.N X.m X.g q.2 x *
            sphereLam X.N (2 ^ X.m) x (siteEmb (Γ t q.1 z).o)) +
        1 / (2 * Lc) * ∑ i ∈ (Γ t q.1 z).I, ∑ k, ((Γ t q.1 z).ρ i * scatW (X.S q.1) i k) *
          testAt X.N X.m X.g q.2 (fun f => ‖f k - f i‖ ^ 2))) := by
  have hβ := spp_beta_nonneg hh
  have hGM : 0 ≤ C₀ / L₀ ^ 2 := (spp_G_bound hg 0 0 0).1.trans (spp_G_bound hg 0 0 0).2
  have hc1 : 0 ≤ 2 * Cg ^ 2 / Lc := by positivity
  have hc2 : 0 ≤ 1 / (2 * Lc) := by positivity
  set Mr : ℝ := X.beta / 2 * (2 * Cg ^ 2 / Lc * (Fintype.card (Site X.N) *
      (Fintype.card (Site X.N) * (4 * (X.N : ℝ) ^ 2))) * (C₀ / L₀ ^ 2) +
    1 / (2 * Lc) * (Fintype.card (Site X.N) * (Fintype.card (Site X.N) *
      (1 * 4 * ((1 + X.N) ^ 2 * (X.N : ℝ) ^ 2 * (C₀ / L₀ ^ 2)))))) with hMr
  have hMr0 : 0 ≤ Mr := by positivity
  refine spp_good_of (M := Fintype.card (Fin n) * Mr)
    (Finset.measurable_sum _ fun t _ => spp_fam_meas hG t
    (fun R ρ o I J w => fsPsi X.beta (X.b₀ w.1.1.2 + w.2) R *
      (2 * Cg ^ 2 / Lc * (∑ j ∈ J, rowEn (scatW (X.S w.1.1)) (siteVec X.N) j) *
          (∫ x in torusBox X.N, gKer X.N X.m X.g w.1.2 x *
            sphereLam X.N (2 ^ X.m) x (siteEmb o)) +
        1 / (2 * Lc) * ∑ i ∈ I, ∑ k, (ρ i * scatW (X.S w.1.1) i k) *
          testAt X.N X.m X.g w.1.2 (fun f => ‖f k - f i‖ ^ 2))) fun o I J => ?_)
    fun q z hz => spp_sum_bd _ hMr0 fun t _ => ?_
  · refine (spp_psi_meas' hA).mul (((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (spp_d_meas hA j).comp measurable_snd.fst.fst)).mul
        ((spp_lam_meas hg X.m _).comp measurable_snd.fst.snd)).add
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
        fun k _ => (((measurable_pi_apply i).comp measurable_fst.snd).mul
          ((spp_W_meas hA.meas i k).comp measurable_snd.fst.fst)).mul
          ((spp_tau_meas hg X.m k i).comp measurable_snd.fst.snd))))
  · refine spp_mul_bd ⟨spp_psi_nonneg hβ _ _, spp_psi_le hβ _ _⟩ ?_
    have h1 := spp_mul_bd (spp_mul_bd ⟨hc1, le_rfl⟩ (spp_sum_bd (Γ t q.1 z).J (by positivity)
      fun j _ => spp_d_bd hA q.1 j)) (spp_lam_bd hg X.m q.2 (siteEmb (Γ t q.1 z).o))
    have h2 := spp_mul_bd ⟨hc2, le_rfl⟩ (spp_sum_bd (Γ t q.1 z).I (by positivity) fun i hi =>
      spp_sum_bd Finset.univ (by positivity) fun k _ => spp_mul_bd (spp_mul_bd
        ⟨(hG.rows t q.1 z hz i hi).1.le, (hG.rows t q.1 z hz i hi).2.1⟩ (spp_W_bd hA q.1 i k))
        ⟨spp_tau_nonneg hg X.m q.2 k i, spp_tau_le hg hAmb.scale q.2 k i⟩)
    exact ⟨add_nonneg h1.1 h2.1, add_le_add h1.2 h2.2⟩

end GoodIntegrands

/-! ### Constants of the proof of (44.13) -/

section Consts

variable {X : FSData}

/-- The parameters for `h ≥ 25 + |log 2C|`: `𝓑 = e^h ≥ 2C`, `𝓑 ≥ 26`, `h ≤ 𝓑`. -/
private theorem spp_consts (hAmb : X.Ambient) {Cg : ℝ} (hCg : 0 < Cg)
    (hh : 25 + |Real.log (2 * Cg)| ≤ X.h) :
    25 ≤ X.h ∧ X.Bp = Real.exp X.h ∧ 2 * Cg ≤ X.Bp ∧ 26 ≤ X.Bp ∧ X.h ≤ X.Bp := by
  have hBp : 0 < X.Bp := by linarith [hAmb.D_ge, hAmb.D_le]
  have h25 : 25 ≤ X.h := by linarith [abs_nonneg (Real.log (2 * Cg))]
  have he : X.Bp = Real.exp X.h := by rw [FSData.h, Real.exp_log hBp]
  refine ⟨h25, he, ?_, ?_, ?_⟩
  · rw [he, ← Real.exp_log (by positivity : 0 < 2 * Cg), Real.exp_le_exp]
    linarith [le_abs_self (Real.log (2 * Cg))]
  · rw [he]
    linarith [Real.add_one_le_exp 25, Real.exp_le_exp.2 h25]
  · rw [FSData.h]
    exact Real.log_le_self hBp.le

private theorem spp_rpow_nat {x : ℝ} (n : ℕ) : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n

/-- `β log₂(2 𝓑^{100}) ≤ 146`. -/
private theorem spp_K_le (hAmb : X.Ambient) (h25 : 25 ≤ X.h) :
    X.beta * Real.logb 2 (2 * X.Bp ^ (100 : ℝ)) ≤ 146 := by
  have hBp : 0 < X.Bp := by linarith [hAmb.D_ge, hAmb.D_le]
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  rw [Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hBp, FSData.beta]
  rw [← FSData.h]
  rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
  have : 100 * X.h ≤ 145 * Real.log 2 * X.h := by nlinarith
  nlinarith

end Consts

/-! ### The near part of (44.13) -/

section First

variable {X : FSData}

private theorem spp_far_intOn {N : ℕ} [NeZero N] {C₀ L₀ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L₀ g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (S : Matrix (Site N) (Site N) ℂ) (β b Lc T R : ℝ) (o : Site N) (I : Finset (Site N))
    (ρ : Site N → ℝ) :
    IntegrableOn (fun y => spatialProduct_far m g S β b Lc T R o I ρ y) (torusBox N) := by
  unfold spatialProduct_far
  exact Integrable.const_mul (integrable_finsetSum _ fun i _ => Integrable.const_mul
    (Integrable.const_mul (Integrable.const_mul (integrable_finsetSum _ fun l _ =>
      Integrable.const_mul (Integrable.const_mul (spp_tau_intOn hg hm l i) _) _) _) _) _) _

private theorem spp_dsum_int (hA : X.Admissible) :
    Integrable (fun p => ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k) X.κ := by
  have := hA.fin
  refine Integrable.of_bound (Finset.measurable_sum _ fun k _ =>
    spp_d_meas hA k).aestronglyMeasurable (Fintype.card (Site X.N) *
      (Fintype.card (Site X.N) * (4 * (X.N : ℝ) ^ 2))) (ae_of_all _ fun p => ?_)
  have h := spp_sum_bd Finset.univ (by positivity) fun k _ => spp_d_bd hA p k
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- The energy bound used with `spp_brk_y`: `V⁻¹ Z ∫ c Σ_k d_k ≤ Z c 𝓑`. -/
private theorem spp_energy_le (hAmb : X.Ambient) {c : ℝ} (hc : 0 ≤ c) :
    ((X.N : ℝ) ^ 2)⁻¹ * (X.Z * ∫ p, c * ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k ∂X.κ) ≤
      X.Z * c * X.Bp := by
  rw [integral_const_mul]
  have h := hAmb.energy
  have hZ := hAmb.Z_pos.le
  calc ((X.N : ℝ) ^ 2)⁻¹ * (X.Z * (c * ∫ p, ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k ∂X.κ))
      = X.Z * c * (((X.N : ℝ) ^ 2)⁻¹ *
          ∫ p, ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k ∂X.κ) := by ring
    _ ≤ X.Z * c * X.Bp := mul_le_mul_of_nonneg_left h (by positivity)

open scoped Classical in
/-- The first estimate of (44.13): the near part of the test on the rows of the groups. -/
private theorem spp_first (hA : X.Admissible) (hAmb : X.Ambient) {Cg : ℝ} (hCg : 0 < Cg)
    (hh : 25 + |Real.log (2 * Cg)| ≤ X.h) {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hG : X.GroupHyp Cg Γ) :
    X.brk (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
        ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖ ≤
            X.Bp ^ (20 : ℝ) * (Γ t q.1 z).R),
            testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f i k)) ≤
      (128 * Cg + 8 * Real.exp 146 * Cg) * X.FF + 31944 * Cg ^ 3 * X.Bp ^ (-(56 : ℝ)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨h25, -, h2C, hB26, hhB⟩ := spp_consts hAmb hCg hh
  have hBp : 0 < X.Bp := by linarith
  have hB1 : 1 ≤ X.Bp := by linarith
  have hLc' : X.Bp ^ (20 : ℝ) = X.Bp ^ 20 := by rw [← spp_rpow_nat]; norm_num
  have hT' : X.Bp ^ (100 : ℝ) = X.Bp ^ 100 := by rw [← spp_rpow_nat]; norm_num
  have hBLc : X.Bp ≤ X.Bp ^ (20 : ℝ) := by rw [hLc']; exact le_self_pow₀ hB1 (by norm_num)
  have h2LT : 2 * X.Bp ^ (20 : ℝ) ≤ X.Bp ^ (100 : ℝ) := by
    rw [hLc', hT']
    have e : X.Bp ^ 100 = X.Bp ^ 20 * X.Bp ^ 80 := by rw [← pow_add]
    rw [e]
    have : 2 ≤ X.Bp ^ 80 := le_trans (by linarith : (2 : ℝ) ≤ X.Bp) (le_self_pow₀ hB1 (by norm_num))
    have := mul_le_mul_of_nonneg_left this (pow_pos hBp 20).le
    linarith
  set Lc := X.Bp ^ (20 : ℝ) with hLc
  set T := X.Bp ^ (100 : ℝ) with hT
  have hLc1 : 1 ≤ Lc := by linarith
  have hLT : Lc < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hCT : Cg ≤ T := by linarith
  have hCT1 : Cg + 1 ≤ T := by linarith
  have hβ := spp_beta_nonneg h25
  have hβ2 : X.beta ≤ Real.log 2 := by
    unfold FSData.beta
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hZ : 0 ≤ X.Z := hAmb.Z_pos.le
  have hD1 : 1 ≤ X.D := hAmb.D_ge
  set K' := Real.exp (X.beta * Real.logb 2 (2 * T)) with hK'
  have hK146 : K' ≤ Real.exp 146 := Real.exp_le_exp.2 (spp_K_le hAmb h25)
  have hK0 : 0 ≤ K' := Real.exp_nonneg _
  -- the three integrands
  obtain ⟨massI, hmI⟩ : ∃ f : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ, f = fun q z =>
      ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R * X.G q.2 (Γ t q.1 z).o *
        (Γ t q.1 z).R ^ 2 * ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i * scatAlpha (X.S q.1) i :=
    ⟨_, rfl⟩
  obtain ⟨ffI, hfI⟩ : ∃ f : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ,
      f = fun q z => wEnergy (X.S q.1) (X.wt q z) := ⟨_, rfl⟩
  obtain ⟨farI, hfarI⟩ : ∃ f : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ, f = fun q z =>
      ∑ t, spatialProduct_far X.m X.g (X.S q.1) X.beta (X.b₀ q.1.2 + z) Lc T (Γ t q.1 z).R
        (Γ t q.1 z).o (Γ t q.1 z).I (Γ t q.1 z).ρ q.2 := ⟨_, rfl⟩
  have gm : spatialProduct_good X massI := hmI ▸ spp_good_mass hA hAmb h25 hg hG
  have gf : spatialProduct_good X ffI := hfI ▸ spp_good_ffi hA h25 hg
  have gfar : spatialProduct_good X farI := hfarI ▸ spp_good_far hA hAmb h25 hg hG Lc
  have g1 := spp_good_add (spp_good_smul 128 gm) (spp_good_smul (8 * K' * Cg) gf)
  have gΨ := spp_good_add g1 gfar
  -- the pointwise bound
  have hpt : ∀ q z, z ∈ Set.Icc 0 X.Z →
      0 ≤ ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
        ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖ ≤
            Lc * (Γ t q.1 z).R),
            testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f i k) ∧
      ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
        ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖ ≤
            Lc * (Γ t q.1 z).R),
            testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f i k) ≤
        (128 * massI q z + 8 * K' * Cg * ffI q z) + farI q z := by
    intro q z hz
    have hrow : ∀ t, ∀ i ∈ (Γ t q.1 z).I, 0 ≤ (Γ t q.1 z).ρ i ∧
        ‖siteVec X.N i - siteVec X.N (Γ t q.1 z).o‖ ≤ Cg * (Γ t q.1 z).R := fun t i hi =>
      ⟨(hG.rows t q.1 z hz i hi).1.le, (hG.rows t q.1 z hz i hi).2.2.1⟩
    refine ⟨Finset.sum_nonneg fun t _ => mul_nonneg (spp_psi_nonneg hβ _ _)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hrow t i hi).1 (Finset.sum_nonneg fun k _ =>
        spp_tA_nonneg hg _ _ fun f => spp_vecYsq_nonneg _ f i k)), ?_⟩
    have hgp := fun t => spp_group_pt (b := X.b₀ q.1.2 + z) (Lc := Lc) hg hAmb.scale
      (hA.unitary q.1) hβ (by linarith [(spp_gfacts hAmb h25 hG t q.1 z hz).1]) hLT hT1 hCT
      (spp_gfacts hAmb h25 hG t q.1 z hz).2 (Γ t q.1 z).o (Γ t q.1 z).I (Γ t q.1 z).ρ
      (hrow t) q.2
    refine (Finset.sum_le_sum fun t _ => hgp t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmI, hfI, hfarI]
    simp only
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    rw [mul_assoc (8 * K')]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hX0 : ∀ i, 0 ≤ gKer X.N (X.m + 1) X.g q.2 (siteEmb i) *
        ∑ k, scatW (X.S q.1) i k * fsQ X.beta (X.b₀ q.1.2 + z)
          ‖siteVec X.N i - siteVec X.N k‖ := fun i =>
      mul_nonneg (spp_G_bound hg _ _ _).1 (Finset.sum_nonneg fun k _ =>
        mul_nonneg (spp_W_nonneg _ i k) (spp_Q_nonneg hβ _ _))
    refine (spp_swap_w (fun t => (Γ t q.1 z).I) (fun t i => (Γ t q.1 z).ρ i) _ hX0
      (hG.row_overlap q.1 z hz)).trans (le_of_eq ?_)
    congr 1
    simp only [wEnergy, FSData.wt, oneWeight, spp_profU, FSData.G, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hFF0 : 0 ≤ X.FF := by
    refine spp_brk_nonneg hZ fun q z _ => ?_
    simp only [wEnergy, FSData.wt, oneWeight, spp_profU, FSData.G]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg
      (spp_W_nonneg _ i k) (mul_nonneg (spp_G_bound hg _ _ _).1 (spp_Q_nonneg hβ _ _))
  have hmass : X.brk massI ≤ Cg * X.FF := hmI ▸ hG.mass
  have hff : X.brk ffI = X.FF := by rw [hfI]; rfl
  -- the far part
  set c : ℝ := 8 * X.beta * Cg ^ 2 * X.D / T * ((2 * (16 * X.h ^ 2) + 1) * (121 * Lc ^ 2 * Cg))
    with hc
  have hc0 : 0 ≤ c := by positivity
  have hfar0 : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ farI q z := fun q z hz => by
    rw [hfarI]
    exact Finset.sum_nonneg fun t _ => (spp_far_bd hg hAmb.scale (hA.unitary q.1) hβ
      (spp_gfacts hAmb h25 hG t q.1 z hz).1 hT1 _ _ _ (fun i hi =>
        ⟨(hG.rows t q.1 z hz i hi).1.le, (hG.rows t q.1 z hz i hi).2.1⟩) _).1
  have hy : ∀ p z, z ∈ Set.Icc 0 X.Z → ∫ y in torusBox X.N, farI (p, y) z ≤
      c * ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k := by
    intro p z hz
    have hd : ∀ k, 0 ≤ rowEn (scatW (X.S p)) (siteVec X.N) k := fun k => (spp_d_bd hA p k).1
    rw [hfarI]
    simp only
    rw [integral_finsetSum _ fun t _ => spp_far_intOn hg hAmb.scale _ _ _ _ _ _ _ _ _]
    have hc1 : 0 ≤ 8 * X.beta * Cg ^ 2 * X.D / T := by positivity
    calc ∑ t, ∫ y in torusBox X.N, spatialProduct_far X.m X.g (X.S p) X.beta (X.b₀ p.2 + z) Lc T
          (Γ t p z).R (Γ t p z).o (Γ t p z).I (Γ t p z).ρ y
        ≤ ∑ t, 8 * X.beta * Cg ^ 2 * X.D / T *
            ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec X.N k - siteVec X.N (Γ t p z).o‖ ≤
              Lc * (Γ t p z).R), rowEn (scatW (X.S p)) (siteVec X.N) k := by
          refine Finset.sum_le_sum fun t _ => ?_
          obtain ⟨h4, -⟩ := spp_gfacts hAmb h25 hG t p z hz
          refine (spp_far_int hg hAmb.scale (X.S p) hβ hβ2 (by linarith) h2LT
            hCg.le hCT1 (Γ t p z).o (Γ t p z).I (Γ t p z).ρ (fun i hi =>
              ⟨(hG.rows t p z hz i hi).1.le, (hG.rows t p z hz i hi).2.2.1,
                (hG.rows t p z hz i hi).2.2.2⟩) (hG.aperture t p z hz)).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => hd k)
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          have := spp_psi_le hβ (X.b₀ p.2 + z) (Γ t p z).R
          have : 0 ≤ Cg ^ 2 * X.D := by positivity
          nlinarith
      _ = 8 * X.beta * Cg ^ 2 * X.D / T * ∑ t, ∑ k ∈ Finset.univ.filter
            (fun k => ‖siteVec X.N k - siteVec X.N (Γ t p z).o‖ ≤ Lc * (Γ t p z).R),
              (fun _ _ => (1 : ℝ)) t k * rowEn (scatW (X.S p)) (siteVec X.N) k := by
          rw [Finset.mul_sum]
          simp only [one_mul]
      _ ≤ 8 * X.beta * Cg ^ 2 * X.D / T * (((2 * (16 * X.h ^ 2) + 1) * (121 * Lc ^ 2 * Cg)) *
            ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k) := by
          refine mul_le_mul_of_nonneg_left (spp_swap_w _ _ _ hd fun k => ?_) hc1
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          obtain ⟨hw1, -⟩ := hAmb.window p.2 z hz.1 hz.2
          have hcount := spp_count (fun t => (Γ t p z).o) (fun t => (Γ t p z).R)
            (b := X.b₀ p.2 + z) (w := 16 * X.h ^ 2) (L := Lc) (by positivity) (by nlinarith)
            hLc1 hCg.le (fun t => hG.scale t p z hz)
            (fun t => (spp_gfacts hAmb h25 hG t p z hz).1) (hG.cells p z hz) k
          refine le_trans (le_of_eq ?_) hcount
          congr 2
          ext t
          simp [Finset.mem_filter]
      _ = c * ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k := by rw [hc]; ring
  have hfar := (spp_brk_y hA hZ gfar hfar0 ((spp_dsum_int hA).const_mul c) hy).trans
    (spp_energy_le hAmb hc0)
  -- the arithmetic `Z c 𝓑 ≤ 31944 C³ 𝓑^{-56}`
  have hBh : X.beta * (2 * (16 * X.h ^ 2) + 1) ≤ 33 * X.Bp := by
    unfold FSData.beta
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  have hQ : X.Z * X.D * X.Bp * Lc ^ 2 / T ≤ 1 / X.Bp ^ 57 := by
    rw [hLc', hT', div_le_div_iff₀ (by positivity) (by positivity)]
    have hZB := hAmb.Z_le
    have hDB := hAmb.D_le
    calc X.Z * X.D * X.Bp * (X.Bp ^ 20) ^ 2 * X.Bp ^ 57
        ≤ X.Bp * X.Bp * X.Bp * (X.Bp ^ 20) ^ 2 * X.Bp ^ 57 := by gcongr
      _ = 1 * X.Bp ^ 100 := by ring
  have harith : X.Z * c * X.Bp ≤ 31944 * Cg ^ 3 * X.Bp ^ (-(56 : ℝ)) := by
    have h56 : X.Bp ^ (56 : ℝ) = X.Bp ^ 56 := by rw [← spp_rpow_nat]; norm_num
    rw [Real.rpow_neg hBp.le, h56]
    calc X.Z * c * X.Bp = 968 * Cg ^ 3 * (X.beta * (2 * (16 * X.h ^ 2) + 1)) *
          (X.Z * X.D * X.Bp * Lc ^ 2 / T) := by rw [hc]; ring
      _ ≤ 968 * Cg ^ 3 * (33 * X.Bp) * (1 / X.Bp ^ 57) := by
          have : 0 ≤ X.Z * X.D * X.Bp * Lc ^ 2 / T := by positivity
          gcongr
      _ = 31944 * Cg ^ 3 * (X.Bp ^ 56)⁻¹ := by field_simp; ring
  -- assembly
  refine (spp_brk_mono hA hZ gΨ hpt).trans ?_
  rw [spp_brk_add hA hZ g1 gfar, spp_brk_add hA hZ (spp_good_smul 128 gm)
    (spp_good_smul _ gf), spp_brk_smul, spp_brk_smul, hff]
  have h1 : 8 * K' * Cg * X.FF ≤ 8 * Real.exp 146 * Cg * X.FF := by gcongr
  nlinarith

end First

/-! ### The remote pairing of (44.13) -/

section Second

variable {X : FSData}

private theorem spp_lam_intOn {N : ℕ} [NeZero N] {C₀ L₀ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L₀ g) (n : ℕ) (p : ℝ × ℝ) :
    IntegrableOn (fun y => ∫ x in torusBox N, gKer N n g y x * sphereLam N (2 ^ n) x p)
      (torusBox N) :=
  spp_intOn_bdd (spp_box_fin N) (spp_lam_meas hg n p) fun y => by
    rw [abs_of_nonneg (spp_lam_bd hg n y p).1]
    exact (spp_lam_bd hg n y p).2

open scoped Classical in
/-- The second estimate of (44.13): the remote pairing with `B = S − 1` is small. -/
private theorem spp_second (hA : X.Admissible) (hAmb : X.Ambient) {Cg : ℝ} (hCg : 0 < Cg)
    (hh : 25 + |Real.log (2 * Cg)| ≤ X.h) {n : ℕ} {Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N}
    (hG : X.GroupHyp Cg Γ)
    (U : X.Ω × ℝ → ℝ → Fin n → (Site X.N → EuclideanSpace ℝ (Fin 5)) → Site X.N →
      Site X.N → EuclideanSpace ℂ (Fin 5))
    (hU : ∀ t p z, z ∈ Set.Icc 0 X.Z → ∀ (x : ℝ × ℝ) (c : Site X.N → ℂ),
      ∑ i ∈ (Γ t p z).I, ((Γ t p z).ρ i)⁻¹ *
          ‖∑ j ∈ (Γ t p z).J, c j • U p z t (sphereTest X.N (2 ^ X.m) x) i j‖ ^ 2 ≤
        Cg ^ 2 * (Γ t p z).R ^ 2 * sphereLam X.N (2 ^ X.m) x (siteEmb (Γ t p z).o) *
          ∑ j ∈ (Γ t p z).J, ‖c j‖ ^ 2) :
    X.brk (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
      |testAt X.N X.m X.g q.2 (fun f => ∑ i ∈ (Γ t q.1 z).I, ∑ j ∈ (Γ t q.1 z).J,
        (inner ℂ (U q.1 z t f i j)
          (∑ k ∈ Finset.univ.filter (fun k => X.Bp ^ (20 : ℝ) * (Γ t q.1 z).R <
            ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖),
            (X.S q.1 - 1) k j • testVar (X.S q.1) (fsCplx f) i k)).re)|) ≤
      (Cg ^ 3 + Cg) * X.Bp ^ (-(18 : ℝ)) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  obtain ⟨h25, -, h2C, hB26, -⟩ := spp_consts hAmb hCg hh
  have hBp : 0 < X.Bp := by linarith
  have hB1 : 1 ≤ X.Bp := by linarith
  have hLc' : X.Bp ^ (20 : ℝ) = X.Bp ^ 20 := by rw [← spp_rpow_nat]; norm_num
  have hBLc : X.Bp ≤ X.Bp ^ (20 : ℝ) := by rw [hLc']; exact le_self_pow₀ hB1 (by norm_num)
  set Lc := X.Bp ^ (20 : ℝ) with hLc
  have hLc0 : 0 < Lc := by linarith
  have hCL : 2 * Cg ≤ Lc := by linarith
  have hβ := spp_beta_nonneg h25
  have hβ1 : X.beta ≤ 1 := by
    unfold FSData.beta
    rw [div_le_one (by linarith)]
    linarith
  have hZ : 0 ≤ X.Z := hAmb.Z_pos.le
  obtain ⟨remI, hrI⟩ : ∃ f : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ, f = fun q z =>
      ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
        (2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t q.1 z).J, rowEn (scatW (X.S q.1)) (siteVec X.N) j) *
            (∫ x in torusBox X.N, gKer X.N X.m X.g q.2 x *
              sphereLam X.N (2 ^ X.m) x (siteEmb (Γ t q.1 z).o)) +
          1 / (2 * Lc) * ∑ i ∈ (Γ t q.1 z).I, ∑ k, ((Γ t q.1 z).ρ i * scatW (X.S q.1) i k) *
            testAt X.N X.m X.g q.2 (fun f => ‖f k - f i‖ ^ 2)) := ⟨_, rfl⟩
  have grem : spatialProduct_good X remI := hrI ▸ spp_good_rem hA hAmb h25 hg hG hLc0
  have hpt : ∀ q z, z ∈ Set.Icc 0 X.Z →
      0 ≤ ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
        |testAt X.N X.m X.g q.2 (fun f => ∑ i ∈ (Γ t q.1 z).I, ∑ j ∈ (Γ t q.1 z).J,
          (inner ℂ (U q.1 z t f i j)
            (∑ k ∈ Finset.univ.filter (fun k => Lc * (Γ t q.1 z).R <
              ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖),
              (X.S q.1 - 1) k j • testVar (X.S q.1) (fsCplx f) i k)).re)| ∧
      ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
        |testAt X.N X.m X.g q.2 (fun f => ∑ i ∈ (Γ t q.1 z).I, ∑ j ∈ (Γ t q.1 z).J,
          (inner ℂ (U q.1 z t f i j)
            (∑ k ∈ Finset.univ.filter (fun k => Lc * (Γ t q.1 z).R <
              ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖),
              (X.S q.1 - 1) k j • testVar (X.S q.1) (fsCplx f) i k)).re)| ≤ remI q z := by
    intro q z hz
    refine ⟨Finset.sum_nonneg fun t _ => mul_nonneg (spp_psi_nonneg hβ _ _) (abs_nonneg _), ?_⟩
    rw [hrI]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (spp_psi_nonneg hβ _ _)
    exact spp_remote_pt hg X.m (hA.unitary q.1) (hA.symm q.1) hLc0
      (by linarith [(spp_gfacts hAmb h25 hG t q.1 z hz).1]) hCL (Γ t q.1 z).o (Γ t q.1 z).I
      (Γ t q.1 z).J (Γ t q.1 z).ρ (fun i hi => (hG.rows t q.1 z hz i hi).1)
      (hG.cols t q.1 z hz) (U q.1 z t) (hU t q.1 z hz) q.2
  set c : ℝ := X.beta / 2 * (2 * Cg ^ 2 / Lc * Cg + 1 / (2 * Lc) * Cg) with hc
  have hc0 : 0 ≤ c := by positivity
  have hrem0 : ∀ q z, z ∈ Set.Icc 0 X.Z → 0 ≤ remI q z := fun q z hz =>
    (hpt q z hz).1.trans (hpt q z hz).2
  have hy : ∀ p z, z ∈ Set.Icc 0 X.Z → ∫ y in torusBox X.N, remI (p, y) z ≤
      c * ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k := by
    intro p z hz
    have hd : ∀ k, 0 ≤ rowEn (scatW (X.S p)) (siteVec X.N) k := fun k => (spp_d_bd hA p k).1
    have hτi : ∀ (I : Finset (Site X.N)) (ρ : Site X.N → ℝ), IntegrableOn (fun y =>
        ∑ i ∈ I, ∑ k, (ρ i * scatW (X.S p) i k) *
          testAt X.N X.m X.g y (fun f => ‖f k - f i‖ ^ 2)) (torusBox X.N) := fun I ρ =>
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (spp_tau_intOn hg hAmb.scale k i).const_mul _
    rw [hrI]
    simp only
    refine le_trans (le_of_eq (integral_finsetSum _ ?_)) ?_
    · intro t _
      exact (((spp_lam_intOn hg X.m _).const_mul _).add ((hτi _ _).const_mul _)).const_mul _
    have hterm : ∀ t, ∫ y in torusBox X.N, fsPsi X.beta (X.b₀ p.2 + z) (Γ t p z).R *
        (2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t p z).J, rowEn (scatW (X.S p)) (siteVec X.N) j) *
            (∫ x in torusBox X.N, gKer X.N X.m X.g y x *
              sphereLam X.N (2 ^ X.m) x (siteEmb (Γ t p z).o)) +
          1 / (2 * Lc) * ∑ i ∈ (Γ t p z).I, ∑ k, ((Γ t p z).ρ i * scatW (X.S p) i k) *
            testAt X.N X.m X.g y (fun f => ‖f k - f i‖ ^ 2)) ≤
        X.beta / 2 * (2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t p z).J, 1 *
            rowEn (scatW (X.S p)) (siteVec X.N) j) +
          1 / (2 * Lc) * ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i *
            rowEn (scatW (X.S p)) (siteVec X.N) i) := by
      intro t
      rw [integral_const_mul, integral_add ((spp_lam_intOn hg X.m _).const_mul _)
        ((hτi _ _).const_mul _), integral_const_mul, integral_const_mul, spp_lam_int hg X.m]
      have hρ0 : ∀ i ∈ (Γ t p z).I, 0 ≤ (Γ t p z).ρ i := fun i hi =>
        (hG.rows t p z hz i hi).1.le
      have h2 := spp_int_tau2 hg hAmb.scale (Γ t p z).I Finset.univ
        (fun i k => (Γ t p z).ρ i * scatW (X.S p) i k)
        (fun i hi k _ => mul_nonneg (hρ0 i hi) (spp_W_nonneg _ i k))
      have h3 : ∑ i ∈ (Γ t p z).I, ∑ k, (Γ t p z).ρ i * scatW (X.S p) i k *
          ‖siteVec X.N k - siteVec X.N i‖ ^ 2 = ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i *
            rowEn (scatW (X.S p)) (siteVec X.N) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rowEn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_sub_rev]
        ring
      rw [h3] at h2
      have hJ0 : 0 ≤ ∑ j ∈ (Γ t p z).J, rowEn (scatW (X.S p)) (siteVec X.N) j :=
        Finset.sum_nonneg fun j _ => hd j
      have hI0 : 0 ≤ ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i * rowEn (scatW (X.S p)) (siteVec X.N) i :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hρ0 i hi) (hd i)
      simp only [one_mul]
      have hψ := spp_psi_le hβ (X.b₀ p.2 + z) (Γ t p z).R
      have hψ0 := spp_psi_nonneg hβ (X.b₀ p.2 + z) (Γ t p z).R
      have hinner : 2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t p z).J, rowEn (scatW (X.S p)) (siteVec X.N) j) *
            1 + 1 / (2 * Lc) * ∫ y in torusBox X.N, ∑ i ∈ (Γ t p z).I, ∑ k,
              (Γ t p z).ρ i * scatW (X.S p) i k * testAt X.N X.m X.g y (fun f => ‖f k - f i‖ ^ 2)
          ≤ 2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t p z).J, rowEn (scatW (X.S p)) (siteVec X.N) j) +
            1 / (2 * Lc) * ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i *
              rowEn (scatW (X.S p)) (siteVec X.N) i := by
        rw [mul_one]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hin0 : 0 ≤ 2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t p z).J, rowEn (scatW (X.S p)) (siteVec X.N) j) +
          1 / (2 * Lc) * ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i *
            rowEn (scatW (X.S p)) (siteVec X.N) i := by positivity
      calc _ ≤ fsPsi X.beta (X.b₀ p.2 + z) (Γ t p z).R *
            (2 * Cg ^ 2 / Lc * (∑ j ∈ (Γ t p z).J, rowEn (scatW (X.S p)) (siteVec X.N) j) +
              1 / (2 * Lc) * ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i *
                rowEn (scatW (X.S p)) (siteVec X.N) i) :=
            mul_le_mul_of_nonneg_left hinner hψ0
        _ ≤ _ := mul_le_mul_of_nonneg_right hψ hin0
    refine (Finset.sum_le_sum fun t _ => hterm t).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hJs := spp_swap_w (fun t => (Γ t p z).J) (fun _ _ => (1 : ℝ)) _ hd fun j => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hG.col_overlap p z hz j
    have hIs := spp_swap_w (fun t => (Γ t p z).I) (fun t i => (Γ t p z).ρ i) _ hd
      (hG.row_overlap p z hz)
    have hS0 : 0 ≤ ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k := Finset.sum_nonneg fun k _ => hd k
    calc X.beta / 2 * (2 * Cg ^ 2 / Lc * (∑ t, ∑ j ∈ (Γ t p z).J, 1 *
            rowEn (scatW (X.S p)) (siteVec X.N) j) +
          1 / (2 * Lc) * ∑ t, ∑ i ∈ (Γ t p z).I, (Γ t p z).ρ i *
            rowEn (scatW (X.S p)) (siteVec X.N) i)
        ≤ X.beta / 2 * (2 * Cg ^ 2 / Lc * (Cg * ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k) +
          1 / (2 * Lc) * (Cg * ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k)) := by
          gcongr
      _ = c * ∑ k, rowEn (scatW (X.S p)) (siteVec X.N) k := by rw [hc]; ring
  have hrem := (spp_brk_y hA hZ grem hrem0 ((spp_dsum_int hA).const_mul c) hy).trans
    (spp_energy_le hAmb hc0)
  have harith : X.Z * c * X.Bp ≤ (Cg ^ 3 + Cg) * X.Bp ^ (-(18 : ℝ)) := by
    have h18 : X.Bp ^ (18 : ℝ) = X.Bp ^ 18 := by rw [← spp_rpow_nat]; norm_num
    rw [Real.rpow_neg hBp.le, h18, hc, hLc']
    have hZB := hAmb.Z_le
    have e : X.Z * (X.beta / 2 * (2 * Cg ^ 2 / X.Bp ^ 20 * Cg + 1 / (2 * X.Bp ^ 20) * Cg)) *
        X.Bp = (X.beta * (Cg ^ 3 + Cg / 4)) * (X.Z * X.Bp / X.Bp ^ 20) := by
      field_simp
      ring
    rw [e]
    have h1 : X.Z * X.Bp / X.Bp ^ 20 ≤ (X.Bp ^ 18)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc X.Z * X.Bp ≤ X.Bp * X.Bp := by gcongr
        _ = (X.Bp ^ 18)⁻¹ * X.Bp ^ 20 := by field_simp
    have h2 : X.beta * (Cg ^ 3 + Cg / 4) ≤ Cg ^ 3 + Cg := by
      have : 0 ≤ Cg ^ 3 + Cg / 4 := by positivity
      nlinarith
    have h3 : 0 ≤ X.Z * X.Bp / X.Bp ^ 20 := by positivity
    calc X.beta * (Cg ^ 3 + Cg / 4) * (X.Z * X.Bp / X.Bp ^ 20)
        ≤ (Cg ^ 3 + Cg) * (X.Z * X.Bp / X.Bp ^ 20) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ (Cg ^ 3 + Cg) * (X.Bp ^ 18)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact ((spp_brk_mono hA hZ grem hpt).trans hrem).trans harith

end Second

/-- `𝓕 ≥ 0`. -/
private theorem spp_FF_nonneg {X : FSData} (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    (hβ : 0 ≤ X.beta) : 0 ≤ X.FF := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  refine spp_brk_nonneg hZ fun q z _ => ?_
  simp only [wEnergy, FSData.wt, oneWeight, spp_profU, FSData.G]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg
    (spp_W_nonneg _ i k) (mul_nonneg (spp_G_bound hg _ _ _).1 (spp_Q_nonneg hβ _ _))


open scoped Classical in
/-- (44.13) with `L = 𝓑²⁰`, `𝒦 = {k : r_{ko} ≤ LR}`: for groups with (44.11)
, `[Σ ψ(R)‖[√ρ]Y'_{I,𝒦}‖²] ≤ C(𝓕 + 𝓑⁻⁵⁶)`; and for every `U` with (44.12)
in the fibres (weight `λ_{R_m}(x − o)`, whose `G_{m,y}`-integral is `G_o`), the remote pairing
`[Σ ψ(R)|⟨U, Y'_{I,𝒦ᶜ} B_{𝒦ᶜ,J}⟩|] ≤ C 𝓑⁻¹⁸`. -/
theorem product_estimate (Cg : ℝ) (hCg : 0 < Cg) :
    ∃ C h₀ : ℝ, 0 < C ∧ ∀ X : FSData, X.Admissible → X.Ambient → h₀ ≤ X.h →
    ∀ (n : ℕ) (Γ : Fin n → X.Ω × ℝ → ℝ → FSGroup X.N), X.GroupHyp Cg Γ →
      X.brk (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
        ∑ i ∈ (Γ t q.1 z).I, (Γ t q.1 z).ρ i *
          ∑ k ∈ Finset.univ.filter (fun k => ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖ ≤
            X.Bp ^ (20 : ℝ) * (Γ t q.1 z).R),
            testAt X.N X.m X.g q.2 (fun f => vecYsq (X.S q.1) f i k)) ≤
        C * (X.FF + X.Bp ^ (-(56 : ℝ))) ∧
      ∀ U : X.Ω × ℝ → ℝ → Fin n → (Site X.N → EuclideanSpace ℝ (Fin 5)) → Site X.N →
          Site X.N → EuclideanSpace ℂ (Fin 5),
        (∀ t p z, z ∈ Set.Icc 0 X.Z → ∀ (x : ℝ × ℝ) (c : Site X.N → ℂ),
          ∑ i ∈ (Γ t p z).I, ((Γ t p z).ρ i)⁻¹ *
              ‖∑ j ∈ (Γ t p z).J, c j • U p z t (sphereTest X.N (2 ^ X.m) x) i j‖ ^ 2 ≤
            Cg ^ 2 * (Γ t p z).R ^ 2 * sphereLam X.N (2 ^ X.m) x (siteEmb (Γ t p z).o) *
              ∑ j ∈ (Γ t p z).J, ‖c j‖ ^ 2) →
        X.brk (fun q z => ∑ t, fsPsi X.beta (X.b₀ q.1.2 + z) (Γ t q.1 z).R *
          |testAt X.N X.m X.g q.2 (fun f => ∑ i ∈ (Γ t q.1 z).I, ∑ j ∈ (Γ t q.1 z).J,
            (inner ℂ (U q.1 z t f i j)
              (∑ k ∈ Finset.univ.filter (fun k => X.Bp ^ (20 : ℝ) * (Γ t q.1 z).R <
                ‖siteVec X.N k - siteVec X.N (Γ t q.1 z).o‖),
                (X.S q.1 - 1) k j • testVar (X.S q.1) (fsCplx f) i k)).re)|) ≤
          C * X.Bp ^ (-(18 : ℝ)) := by
  refine ⟨128 * Cg + 8 * Real.exp 146 * Cg + 31944 * Cg ^ 3 + (Cg ^ 3 + Cg),
    25 + |Real.log (2 * Cg)|, by positivity, ?_⟩
  intro X hA hAmb hh n Γ hG
  obtain ⟨h25, -, -, hB26, -⟩ := spp_consts hAmb hCg hh
  have hBp : 0 < X.Bp := by linarith
  have hFF0 : 0 ≤ X.FF := spp_FF_nonneg hA hAmb.Z_pos.le (spp_beta_nonneg h25)
  have hC3 := pow_pos hCg 3
  have he := Real.exp_pos 146
  refine ⟨(spp_first hA hAmb hCg hh hG).trans ?_,
    fun U hU => (spp_second hA hAmb hCg hh hG U hU).trans ?_⟩
  · have h56 : 0 ≤ X.Bp ^ (-(56 : ℝ)) := Real.rpow_nonneg hBp.le _
    have ha : (128 * Cg + 8 * Real.exp 146 * Cg) * X.FF ≤
        (128 * Cg + 8 * Real.exp 146 * Cg + 31944 * Cg ^ 3 + (Cg ^ 3 + Cg)) * X.FF :=
      mul_le_mul_of_nonneg_right (by linarith) hFF0
    have hb : 31944 * Cg ^ 3 * X.Bp ^ (-(56 : ℝ)) ≤
        (128 * Cg + 8 * Real.exp 146 * Cg + 31944 * Cg ^ 3 + (Cg ^ 3 + Cg)) *
          X.Bp ^ (-(56 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h56
    linarith
  · have h18 : 0 ≤ X.Bp ^ (-(18 : ℝ)) := Real.rpow_nonneg hBp.le _
    exact mul_le_mul_of_nonneg_right (by nlinarith) h18

end Anderson2D.Variation
