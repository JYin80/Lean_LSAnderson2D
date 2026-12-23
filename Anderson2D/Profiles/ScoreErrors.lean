module

public import Anderson2D.Variation.Transfer
public import Anderson2D.Profiles.Scores
public import Anderson2D.Profiles.JumpVariance

/-!
# The errors of the frozen-score generator at the Hilbert test, (42.17)

On the experiment run on a clock grid, under the incident power estimate at accuracy `ε`, the
error terms `𝓗 + 𝓡` and `L_*` of (41.25) at the Hilbert test `X′_{n,y}`, with the physical
scores, integrated against events, are bounded by `Cε(1 + T)𝔣` and `CT𝔣 sup (r'/r)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Clock Anderson2D.Grid

section SceKer

private theorem sce_chord_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

private theorem sce_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem sce_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem sce_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

private theorem sce_box_finite (N : ℕ) : volume (torusBox N) ≠ ⊤ := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hc.measure_lt_top.trans_le' (measure_mono
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))).ne

private theorem sce_fin_box (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (sce_box_finite N)⟩

private theorem sce_integrableOn_bdd (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := sce_fin_box N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

private theorem sce_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (sce_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

private theorem sce_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

private theorem sce_swap_meas (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ w ∈ torusBox N, ∀ y ∈ torusBox N, |F w y| ≤ B) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  have := sce_fin_box N
  refine integral_integral_swap ?_
  refine Integrable.of_bound hF.aestronglyMeasurable B ?_
  rw [Measure.prod_restrict, ae_restrict_iff'
    ((sce_measurableSet_box N).prod (sce_measurableSet_box N))]
  exact ae_of_all _ fun p hp => by rw [Real.norm_eq_abs]; exact hb p.1 hp.1 p.2 hp.2

private theorem sce_lamRaw_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => lamRaw N s p.1 p.2 := by
  unfold lamRaw
  have hc := sce_chord_cont N
  refine continuous_const.div ?_ fun p => ?_
  · fun_prop
  · have : 0 < 1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2 := by positivity
    positivity

private theorem sce_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 :=
  continuous_const.mul (sce_lamRaw_cont N hs)

private theorem sce_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (sce_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem sce_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact sce_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine sce_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      sce_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem sce_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) : 0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (sce_measurableSet_box N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

private theorem sce_kerP_mass (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hs : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [sce_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
      ((sce_lam_cont N hs).mul ((sce_kerP_cont N n).comp (continuous_snd.prodMk continuous_const)))]
    have : ∀ y, ∫ x in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z =
        kerP N n y z := by
      intro y
      rw [integral_mul_const, sphereLam_integral N hs y, one_mul]
    simp_rw [this]
    exact ih

private theorem sce_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := sce_chord_cont N
  refine Continuous.smul (M := ℝ) (X := EuclideanSpace ℝ (Fin 5)) ?_ ?_
  · exact continuous_const.div (by fun_prop) (fun x => by positivity)
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    by_cases h : (k : ℕ) < 4
    · simp only [h, ↓reduceDIte]
      have : Continuous fun x : ℝ × ℝ => WithLp.ofLp (R⁻¹ • (siteVec N i - chordVec N x)) :=
        (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
      exact continuous_const.mul ((continuous_apply _).comp this)
    · simp only [h, ↓reduceDIte]
      fun_prop

private theorem sce_kerP_bdd (N : ℕ) (n : ℕ) :
    ∃ B : ℝ, ∀ x ∈ torusBox N, ∀ z ∈ torusBox N, |kerP N n x z| ≤ B := by
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (sce_kerP_cont N n).continuousOn
  refine ⟨B, fun x hx z hz => ?_⟩
  have := hB (x, z) ⟨⟨Set.Ico_subset_Icc_self hx.1, Set.Ico_subset_Icc_self hx.2⟩,
    ⟨Set.Ico_subset_Icc_self hz.1, Set.Ico_subset_Icc_self hz.2⟩⟩
  simpa using this

private theorem sce_ico_shift {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (t - c) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hg.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

private theorem sce_box_shift (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    sce_integrableOn_bdd N (hf.comp (measurable_id.sub_const y)) fun x => hb _
  have i2 := sce_integrableOn_bdd N hf hb
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        exact sce_ico_shift hN (fun b => f (a - y.1, b)) (fun b => h2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        sce_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) y.1

section Dens

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

private theorem sce_g_abs (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

private theorem sce_g_shift (hg : TorusDensity N C₀ L g) (y : ℝ × ℝ) :
    ∫ x in torusBox N, g (x - y) = 1 := by
  rw [sce_box_shift N hg.meas (sce_g_abs hg)
    (fun a b => by simpa using (hg.periodic (a, b)).1)
    (fun a b => by simpa using (hg.periodic (a, b)).2) y]
  exact hg.mass

private theorem sce_gKer_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    change Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ z in torusBox N, g (p.1 - z) * kerP N n z p.2
    have hf : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 := by
      refine (hg.meas.comp (measurable_fst.comp measurable_fst |>.sub measurable_snd)).mul ?_
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      exact ((sce_kerP_cont N n).comp hq).measurable
    exact (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

private theorem sce_gKer_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x := by
  cases n with
  | zero => exact hg.nonneg _
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x
    exact setIntegral_nonneg (sce_measurableSet_box N) fun z _ =>
      mul_nonneg (hg.nonneg _) (sce_kerP_nonneg N n z x)

private theorem sce_gKer_le (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact hg.le _
  | succ n =>
    change ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ _
    have hk : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      sce_integrableOn N ((sce_kerP_cont N n).comp (continuous_id.prodMk continuous_const))
    have hi : IntegrableOn (fun z => g (y - z) * kerP N n z x) (torusBox N) := by
      refine Integrable.mono' (hk.const_mul (C₀ / L ^ 2)) ?_ (ae_of_all _ fun z => ?_)
      · exact ((hg.meas.comp (measurable_const.sub measurable_id)).mul
          ((sce_kerP_cont N n).comp (continuous_id.prodMk continuous_const)).measurable
          ).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sce_kerP_nonneg N n z x)]
        exact mul_le_mul_of_nonneg_right (sce_g_abs hg _) (sce_kerP_nonneg N n z x)
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x :=
          setIntegral_mono hi (hk.const_mul _) fun z =>
            mul_le_mul_of_nonneg_right (hg.le _) (sce_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, sce_kerP_mass, mul_one]

private theorem sce_gKer_mass (hg : TorusDensity N C₀ L g) (n : ℕ) {x : ℝ × ℝ} (hx : x ∈ torusBox N) :
    ∫ y in torusBox N, gKer N n g y x = 1 := by
  cases n with
  | zero => exact sce_g_shift hg x
  | succ n =>
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    obtain ⟨B, hB⟩ := sce_kerP_bdd N n
    have hm : Measurable (Function.uncurry fun y z : ℝ × ℝ => g (y - z) * kerP N n z x) := by
      refine (hg.meas.comp (measurable_fst.sub measurable_snd)).mul ?_
      exact ((sce_kerP_cont N n).comp (continuous_snd.prodMk continuous_const)).measurable
    rw [sce_swap_meas N (F := fun y z => g (y - z) * kerP N n z x) hm
      (B := C₀ / L ^ 2 * B) (fun y _ z hz => by
        rw [abs_mul]
        exact mul_le_mul (sce_g_abs hg _) (hB z hz x hx) (abs_nonneg _)
          ((abs_nonneg _).trans (sce_g_abs hg 0)))]
    have : ∀ z, ∫ y in torusBox N, g (y - z) * kerP N n z x = kerP N n z x := by
      intro z; rw [integral_mul_const, sce_g_shift hg, one_mul]
    simp_rw [this]
    exact sce_kerP_mass N n x

end Dens

section Avg

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

/-- The squared pair difference `|f_{R,x}(j) − f_{R,x}(l)|²` of the sphere test. -/
def scoreErrors_pair (N : ℕ) (R : ℝ) (j l : Site N) (x : ℝ × ℝ) : ℝ :=
  ‖sphereTest N R x j - sphereTest N R x l‖ ^ 2

private theorem sce_pair_nonneg (R : ℝ) (j l : Site N) (x : ℝ × ℝ) : 0 ≤ scoreErrors_pair N R j l x :=
  sq_nonneg _

private theorem sce_pair_meas (R : ℝ) (j l : Site N) : Measurable (scoreErrors_pair N R j l) :=
  (((sce_sphereTest_cont N R j).sub (sce_sphereTest_cont N R l)).norm.pow 2).measurable

private theorem sce_pair_le {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (j l : Site N) (x : ℝ × ℝ) :
    scoreErrors_pair N R j l x ≤ 64 := by
  have hc := sphere_c_sq_le N hR hRN
  have h1 : ∀ i, ‖sphereTest N R x i‖ = |sphereC N R| := fun i => sphere_norm_stereo _ _ _ _
  have h2 : ‖sphereTest N R x j - sphereTest N R x l‖ ≤ 2 * |sphereC N R| := by
    calc _ ≤ ‖sphereTest N R x j‖ + ‖sphereTest N R x l‖ := norm_sub_le _ _
      _ = 2 * |sphereC N R| := by rw [h1, h1]; ring
  have h3 : (2 * |sphereC N R|) ^ 2 ≤ 64 := by
    have : |sphereC N R| ^ 2 = sphereC N R ^ 2 := sq_abs _
    nlinarith
  unfold scoreErrors_pair
  calc _ ≤ (2 * |sphereC N R|) ^ 2 := by gcongr
    _ ≤ 64 := h3

private theorem sce_pair_int {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N) (j l : Site N) :
    ∫ x in torusBox N, scoreErrors_pair N R j l x ≤ ‖siteVec N j - siteVec N l‖ ^ 2 := by
  obtain ⟨Cp, -, hCp⟩ := sphere_pair
  exact (hCp N R hR1 hRN j l).1.trans (min_le_left _ _)

/-- `B_{jl}(y) = ∫ G_{n,y}(x) |f_x(j) − f_x(l)|² dx`. -/
def scoreErrors_B (N : ℕ) (n : ℕ) (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) (j l : Site N) : ℝ :=
  ∫ x in torusBox N, gKer N n g y x * scoreErrors_pair N (2 ^ n) j l x

private theorem sce_B_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) (j l : Site N) :
    0 ≤ scoreErrors_B N n g y j l :=
  setIntegral_nonneg (sce_measurableSet_box N) fun x _ =>
    mul_nonneg (sce_gKer_nonneg hg n y x) (sce_pair_nonneg _ _ _ _)

private theorem sce_B_meas (hg : TorusDensity N C₀ L g) (n : ℕ) (j l : Site N) :
    Measurable fun y => scoreErrors_B N n g y j l := by
  have hf : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      gKer N n g q.1 q.2 * scoreErrors_pair N (2 ^ n) j l q.2 :=
    (sce_gKer_meas hg n).mul ((sce_pair_meas _ j l).comp measurable_snd)
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox N))).measurable

private theorem sce_B_le (hg : TorusDensity N C₀ L g) {n : ℕ} (hR : (0 : ℝ) < 2 ^ n) (hRN : (2 : ℝ) ^ n ≤ N)
    (y : ℝ × ℝ) (j l : Site N) :
    |scoreErrors_B N n g y j l| ≤ C₀ / L ^ 2 * 64 * (volume (torusBox N)).toReal := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := torusBox N)
    (f := fun x => gKer N n g y x * scoreErrors_pair N (2 ^ n) j l x) (C := C₀ / L ^ 2 * 64)
    (lt_top_iff_ne_top.2 (sce_box_finite N)) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sce_gKer_nonneg hg n y x)
        (sce_pair_nonneg _ _ _ _))]
      exact mul_le_mul (sce_gKer_le hg n y x) (sce_pair_le hR hRN j l x)
        (sce_pair_nonneg _ _ _ _) ((sce_gKer_nonneg hg n y x).trans (sce_gKer_le hg n y x))
  rw [Real.norm_eq_abs] at h
  simpa [scoreErrors_B, Measure.real] using h

private theorem sce_B_int (hg : TorusDensity N C₀ L g) {n : ℕ} (hR1 : (1 : ℝ) ≤ 2 ^ n)
    (hRN : (2 : ℝ) ^ n ≤ N) (j l : Site N) :
    ∫ y in torusBox N, scoreErrors_B N n g y j l ≤ ‖siteVec N j - siteVec N l‖ ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by linarith
  have hm : Measurable (Function.uncurry fun y x : ℝ × ℝ =>
      gKer N n g y x * scoreErrors_pair N (2 ^ n) j l x) :=
    (sce_gKer_meas hg n).mul ((sce_pair_meas _ j l).comp measurable_snd)
  unfold scoreErrors_B
  rw [sce_swap_meas N (F := fun y x => gKer N n g y x * scoreErrors_pair N (2 ^ n) j l x) hm
    (B := C₀ / L ^ 2 * 64) (fun y _ x _ => by
      rw [abs_of_nonneg (mul_nonneg (sce_gKer_nonneg hg n y x) (sce_pair_nonneg _ _ _ _))]
      exact mul_le_mul (sce_gKer_le hg n y x) (sce_pair_le hR hRN j l x)
        (sce_pair_nonneg _ _ _ _) ((sce_gKer_nonneg hg n y x).trans (sce_gKer_le hg n y x)))]
  have : ∀ x ∈ torusBox N, ∫ y in torusBox N, gKer N n g y x * scoreErrors_pair N (2 ^ n) j l x =
      scoreErrors_pair N (2 ^ n) j l x := fun x hx => by
    rw [integral_mul_const, sce_gKer_mass hg n hx, one_mul]
  rw [setIntegral_congr_fun (sce_measurableSet_box N) this]
  exact sce_pair_int hR1 hRN j l

end Avg

section Avg2

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

private theorem sce_testAt_expand (hg : TorusDensity N C₀ L g) {n : ℕ} (hR : (0 : ℝ) < 2 ^ n)
    (hRN : (2 : ℝ) ^ n ≤ N) (κ : Site N → Site N → ℝ) (y : ℝ × ℝ) :
    testAt N n g y (fun X => ∑ j, ∑ l, κ j l * ‖X j - X l‖ ^ 2) =
      ∑ j, ∑ l, κ j l * scoreErrors_B N n g y j l := by
  have hint : ∀ j l, IntegrableOn (fun x => gKer N n g y x * scoreErrors_pair N (2 ^ n) j l x)
      (torusBox N) := fun j l =>
    sce_integrableOn_bdd N ((sce_gKer_meas hg n).comp (measurable_const.prodMk measurable_id)
      |>.mul (sce_pair_meas _ j l)) (B := C₀ / L ^ 2 * 64) fun x => by
      rw [abs_of_nonneg (mul_nonneg (sce_gKer_nonneg hg n y x) (sce_pair_nonneg _ _ _ _))]
      exact mul_le_mul (sce_gKer_le hg n y x) (sce_pair_le hR hRN j l x)
        (sce_pair_nonneg _ _ _ _) ((sce_gKer_nonneg hg n y x).trans (sce_gKer_le hg n y x))
  unfold testAt scoreErrors_B
  have h1 : ∀ x, gKer N n g y x * (∑ j, ∑ l, κ j l * ‖sphereTest N (2 ^ n) x j -
      sphereTest N (2 ^ n) x l‖ ^ 2) =
      ∑ j, ∑ l, κ j l * (gKer N n g y x * scoreErrors_pair N (2 ^ n) j l x) := fun x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold scoreErrors_pair; ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hint j l).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint j l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]

/-- The `y`-average of the Hilbert test of a sum `Σ κ_{jl} |X_j − X_l|²` with nonnegative
integrable weights is bounded by the weights at the chord data. -/
private theorem sce_avg_bound (hg : TorusDensity N C₀ L g) {n : ℕ} (hR1 : (1 : ℝ) ≤ 2 ^ n)
    (hRN : (2 : ℝ) ^ n ≤ N) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (κ : Site N → Site N → Ω → ℝ) (h0 : ∀ j l ω, 0 ≤ κ j l ω)
    (hi : ∀ j l, Integrable (κ j l) μ) (𝒜 : ℝ × ℝ → Set Ω) :
    ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (fun ω => testAt N n g y
        (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2)) ω ∂μ ≤
      ∫ ω, ∑ j, ∑ l, κ j l ω * ‖siteVec N j - siteVec N l‖ ^ 2 ∂μ := by
  have hR : (0 : ℝ) < 2 ^ n := by linarith
  set K : Site N → Site N → ℝ := fun j l => ∫ ω, κ j l ω ∂μ with hK
  have hK0 : ∀ j l, 0 ≤ K j l := fun j l => integral_nonneg fun ω => h0 j l ω
  -- the integrand as a sum
  have hH : ∀ y ω, testAt N n g y (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2) =
      ∑ j, ∑ l, κ j l ω * scoreErrors_B N n g y j l := fun y ω => sce_testAt_expand hg hR hRN _ y
  have hH0 : ∀ y ω, 0 ≤ ∑ j, ∑ l, κ j l ω * scoreErrors_B N n g y j l := fun y ω =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (h0 j l ω) (sce_B_nonneg hg n y j l)
  have hHi : ∀ y, Integrable (fun ω => ∑ j, ∑ l, κ j l ω * scoreErrors_B N n g y j l) μ := fun y =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (hi j l).mul_const _
  have hHint : ∀ y, ∫ ω, ∑ j, ∑ l, κ j l ω * scoreErrors_B N n g y j l ∂μ =
      ∑ j, ∑ l, K j l * scoreErrors_B N n g y j l := fun y => by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi j l).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => (hi j l).mul_const _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_mul_const]
  -- step 1: drop the event
  have step1 : ∀ y, ∫ ω, (𝒜 y).indicator (fun ω => testAt N n g y
      (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2)) ω ∂μ ≤
      ∑ j, ∑ l, K j l * scoreErrors_B N n g y j l := fun y => by
    rw [← hHint y]
    simp_rw [hH y]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (hHi y) (ae_of_all _ fun ω => ?_)
    · exact Set.indicator_nonneg (fun ω _ => hH0 y ω) ω
    · exact Set.indicator_le_self' (fun ω _ => hH0 y ω) ω
  -- step 2: integrate in `y`
  have hHnn : ∀ y ω, 0 ≤ testAt N n g y (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2) :=
    fun y ω => by rw [hH]; exact hH0 y ω
  have hBi : ∀ j l, IntegrableOn (fun y => K j l * scoreErrors_B N n g y j l) (torusBox N) :=
    fun j l => (sce_integrableOn_bdd N (sce_B_meas hg n j l)
      (B := C₀ / L ^ 2 * 64 * (volume (torusBox N)).toReal)
      fun y => sce_B_le hg hR hRN y j l).const_mul _
  have step2 : ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (fun ω => testAt N n g y
      (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2)) ω ∂μ ≤
      ∫ y in torusBox N, ∑ j, ∑ l, K j l * scoreErrors_B N n g y j l := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun ω =>
      Set.indicator_nonneg (fun ω _ => hHnn y ω) ω)
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hBi j l)
      (ae_of_all _ step1)
  refine step2.trans ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hBi j l]
  have hr : ∫ ω, ∑ j, ∑ l, κ j l ω * ‖siteVec N j - siteVec N l‖ ^ 2 ∂μ =
      ∑ j, ∑ l, K j l * ‖siteVec N j - siteVec N l‖ ^ 2 := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi j l).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => (hi j l).mul_const _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_mul_const]
  rw [hr]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hBi j l]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (sce_B_int hg hR1 hRN j l) (hK0 j l)

end Avg2

end SceKer

section SceMain

open Complex Anderson2D.Boundary Anderson2D.Transmission.Resonant

section SceRes

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The conjugate transpose of the argument adds `2i diag a`. -/
private lemma sce_t_star_arg {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E : ℝ) : star (scatArg H a E 0) =
      scatArg H a E 0 + (2 * Complex.I) • Matrix.diagonal fun x => ((a x : ℝ) : ℂ) := by
  ext x y
  simp only [scatArg, Matrix.star_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hxy : H y x = H x y := by rw [← Matrix.transpose_apply H x y, hH]
  by_cases h : x = y
  · subst h
    simp only [ite_true, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, map_one,
      Complex.conj_I]
    push_cast; ring
  · have h' : y ≠ x := fun e => h e.symm
    simp [h, h', hxy]

/-- The imaginary-part identity: `Im G_ii = Σ_k a_k |G_ik|²`. -/
private lemma sce_t_res_im {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ) (E : ℝ)
    (hK : IsUnit (scatArg H a E 0).det) (i : Site N) :
    (scatResolvent H a E 0 i i).im = ∑ k, a k * ‖scatResolvent H a E 0 i k‖ ^ 2 := by
  set M := scatArg H a E 0 with hM; set G := scatResolvent H a E 0 with hG
  have hGM : G = M⁻¹ := rfl
  have hstarU : IsUnit (star M).det := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]; exact hK.star
  have hstarG : star G = (star M)⁻¹ := by
    rw [hGM, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_nonsing_inv]
  have h1 : G * star M * star G = G := by
    rw [hstarG, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hstarU, Matrix.mul_one]
  have h2 : G * M * star G = star G := by
    rw [hGM, Matrix.nonsing_inv_mul _ hK, Matrix.one_mul]
  have h3 : G - star G =
      G * ((2 * Complex.I) • Matrix.diagonal fun x => ((a x : ℝ) : ℂ)) * star G := by
    calc G - star G = G * star M * star G - G * M * star G := by rw [h1, h2]
      _ = G * (star M - M) * star G := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by rw [hM, sce_t_star_arg hH a E, add_sub_cancel_left]
  have h4 := congrFun (congrFun h3 i) i
  simp only [Matrix.sub_apply, Matrix.star_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h4
  have h5 : ∑ k, G i k * (2 * Complex.I * ((a k : ℝ) : ℂ)) * star (G i k) =
      2 * Complex.I * ((∑ k, a k * ‖G i k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, mul_comm (G i k), mul_assoc, Complex.mul_conj']; ring
  rw [h5, Complex.star_def, Complex.sub_conj] at h4
  generalize (∑ k, a k * ‖G i k‖ ^ 2 : ℝ) = T at h4 ⊢
  have h6 := congrArg Complex.im h4; simp at h6; linarith

/-- `Im G_ii ≥ 0` for nonnegative strengths. -/
private lemma sce_t_res_im_nonneg {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (hK : IsUnit (scatArg H a E 0).det) (i : Site N) :
    0 ≤ (scatResolvent H a E 0 i i).im := by
  rw [sce_t_res_im hH a E hK]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (sq_nonneg _)

/-- The entries of `S − 1 = 2i √a G √a`. -/
private lemma sce_t_S_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (k l : Site N) :
    (scatMatrix H a E 0 - 1) k l = 2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) *
      scatResolvent H a E 0 k l * ((Real.sqrt (a l) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- `G_jj = B_jj/(2i a_j)` for `a_j > 0`. -/
private lemma sce_t_markG (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ} (E : ℝ) {j : Site N}
    (haj : 0 < a j) : markG (scatMatrix H a E 0) a j = scatResolvent H a E 0 j j := by
  rw [markG, sce_t_S_sub_one]
  have hs : ((Real.sqrt (a j) : ℝ) : ℂ) * ((Real.sqrt (a j) : ℝ) : ℂ) = (a j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt haj.le]
  have ha0 : (a j : ℂ) ≠ 0 := by exact_mod_cast haj.ne'
  rw [div_eq_iff (by simp [ha0, Complex.I_ne_zero])]
  linear_combination (2 * Complex.I * scatResolvent H a E 0 j j) * hs

end SceRes

/-- `|F_j| ≤ 1` when `Im G_jj ≥ 0` and `ℓ ≥ 0`. -/
private lemma sce_t_F_le {g : ℂ} {ℓ : ℝ} (hg : 0 ≤ g.im) (hℓ : 0 ≤ ℓ) :
    ‖(Complex.I + (ℓ : ℂ) * g)⁻¹‖ ≤ 1 ∧ (1 + ℓ * g.im ≤ ‖Complex.I + (ℓ : ℂ) * g‖ ∧
      Complex.I + (ℓ : ℂ) * g ≠ 0) := by
  have h1 : 1 + ℓ * g.im ≤ ‖Complex.I + (ℓ : ℂ) * g‖ := by
    have := Complex.abs_im_le_norm (Complex.I + (ℓ : ℂ) * g); simp at this
    have h0 : 0 ≤ ℓ * g.im := mul_nonneg hℓ hg
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  refine ⟨?_, h1, fun h => ?_⟩
  · rw [norm_inv]
    have h0 : 0 ≤ ℓ * g.im := mul_nonneg hℓ hg
    exact inv_le_one_of_one_le₀ (by linarith)
  · rw [h, norm_zero] at h1
    nlinarith [mul_nonneg hℓ hg]

section ExpScat

variable {N : ℕ} [NeZero N]

/-- The entries of `S − 1 = 2i √a G √a`. -/
private theorem sce_x_scat_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) :
    (scatMatrix H a E 0 - 1) x y = 2 * Complex.I * ((Real.sqrt (a x) : ℝ) : ℂ) *
      scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem sce_x_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]; exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- The chord distances are nonnegative. -/
private theorem sce_x_chordSq_nonneg (x y : Site N) : 0 ≤ chordSq N x y :=
  le_trans (by positivity) (chordSq_ge_torusDist x y)

/-- The site energies are nonnegative. -/
private theorem sce_x_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sce_x_chordSq_nonneg i j)

/-- The site energy as a sum over the row. -/
private theorem sce_x_site_eq (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    siteEnergy S i = ∑ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j := rfl

/-- The site energies of the identity vanish. -/
private theorem sce_x_site_one (i : Site N) : siteEnergy (1 : Matrix (Site N) (Site N) ℂ) i = 0 := by
  rw [sce_x_site_eq]; simp

/-- Each row of a unitary matrix has unit norm. -/
private theorem sce_x_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h; exact_mod_cast h
/-- `d_i ≤ (16N²/π²)(1 − Re S_ii)` for unitary `S`. -/
private theorem sce_x_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hrow := sce_x_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j; rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  have hsum : ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
    ring
  have hdiam : ∀ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤
      ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) := by
        rw [sce_x_site_eq]; exact Finset.sum_le_sum fun j _ => hdiam j
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring
/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem sce_x_diag_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) : ‖S i i‖ ≤ 1 := by
  have hrow := sce_x_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

/-- `|μ| ≤ 1/(1 − |b|)` for a probability law of the shift and `|b| < 1`. -/
private theorem sce_x_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
    (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
  have hb' : ¬ ‖b‖ = 1 := hb.ne; simp only [closeMean, hb', ↓reduceIte]
  have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
    intro y; have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this; linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    rw [closeGamma, norm_div, hz]; exact one_div_le_one_div_of_le hpos hden
  have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
  rwa [probReal_univ, mul_one] at this
/-- `|μ_i| d_i ≤ 16N²/(π² p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary
`S`, `0 < p < 1`. -/
private theorem sce_x_mean_site_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * siteEnergy S i ≤
      16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
  have hd := sce_x_site_le hS i; have hd0 := sce_x_site_nonneg S i; have hs := sce_x_diag_le hS i
  set s := S i i with hsdef
  have hK : 0 < 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hR : 0 < 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs; rcases eq_or_lt_of_le hre with heq | hlt
  · have : siteEnergy S i = 0 := le_antisymm (by rw [heq, sub_self, mul_zero] at hd; exact hd) hd0
    rw [this, mul_zero]; exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by
    have : 0 < 1 - s.re := by linarith
    positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b; nlinarith
  have hμ := sce_x_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by
      have : 0 < 1 - s.re := by linarith
      positivity) hbsq
  calc ‖closeMean ν β b‖ * siteEnergy S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) *
          (16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - s.re)) :=
        mul_le_mul (hμ.trans (h2.trans h3)) hd hd0 (by
          have : 0 < 1 - s.re := by linarith
          positivity)
    _ = 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
        have : 1 - s.re ≠ 0 := by linarith
        field_simp

end ExpScat

section ExpFrac

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem sce_x_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem sce_x_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (sce_x_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- At most `n_cp` copies are open. -/
private theorem sce_x_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)
/-- With an open copy, `0 < p < 1` and `p(1 − p) ≥ βτ`. -/
private theorem sce_x_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 ∧
      copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast sce_x_openCount_le A i
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have ht1 : copyT τ A i ≤ 1 := by
    unfold copyT; nlinarith
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT; nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  have hp : copyP τ A i = copyBeta τ ncp / copyT τ A i := rfl
  have h1p : 1 - copyP τ A i = (copyT τ A i - copyBeta τ ncp) / copyT τ A i := by
    rw [hp]; field_simp
  refine ⟨div_pos hβ ht0, ?_, ?_⟩
  · rw [hp, div_lt_one ht0]; linarith
  · have h1 : copyBeta τ ncp ≤ copyP τ A i := by
      rw [hp, le_div_iff₀ ht0]; nlinarith
    have h2 : τ ≤ 1 - copyP τ A i := by
      rw [h1p, le_div_iff₀ ht0]; nlinarith
    exact mul_le_mul h1 h2 hτ0.le (div_pos hβ ht0).le

end ExpFrac

section ExpLaw


/-- The law `ν_b` of (37.3) [ph:shift] has finite total mass for every cutoff. -/
private theorem sce_x_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw; simp only
  set μ := (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

/-- The bump law has finite mass for every width. -/
private theorem sce_x_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec; rcases lt_or_ge 0 w with hw | hw
  · have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
    have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
    refine ⟨?_⟩; rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi'.2.lt_top.trans_le' (lintegral_mono fun y => by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  · have h0 : (fun y => ENNReal.ofReal (bumpF (y / w) / w)) = 0 := by
      funext y
      simp only [Pi.zero_apply]
      exact ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (h2 _) hw)
    rw [bumpLaw, h0, withDensity_zero]
    infer_instance

/-- The product law of the marked variables has finite mass. -/
private theorem sce_x_markedPrior_finite (L : ℕ) (D₁ D₂ Db ε : ℝ) :
    IsFiniteMeasure (markedPrior L D₁ D₂ Db ε) := by
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := sce_x_bumpLaw_finite
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  unfold markedPrior boundaryLaw
  infer_instance

/-- The marked law in cell coordinates has finite mass. -/
private theorem sce_x_cellMarked_finite (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) :
    IsFiniteMeasure (cellMarked L D₁ D₂ Db cc) := by
  have := sce_x_markedPrior_finite L D₁ D₂ Db (shellResp L cc.v₀ cc.E); unfold cellMarked markedLaw
  infer_instance

/-- The cell law of Lemma 24 has finite mass. -/
private theorem sce_x_stdCell_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have := sce_x_cellMarked_finite (cellSide M) D₁ D₂ Db cc
  have hgi : Integrable (gaussDens (ι := CellSlot (cellSide M)) M) :=
    show Integrable _ (volume : Measure (CellSlot (cellSide M) → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hg : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hle : volume.withDensity (fun y : CellCoord (cellSide M) => ENNReal.ofReal
      (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
        mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ENNReal.ofReal (markProb M) *
      cellMarked (cellSide M) D₁ D₂ Db cc Set.univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_)
    calc ∫⁻ y, ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)
        ≤ ∫⁻ y, ENNReal.ofReal (markProb M) *
            (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y := by
          refine lintegral_mono fun y => ?_
          rw [ENNReal.ofReal_mul (show 0 ≤ markProb M from (Real.exp_pos _).le)]; gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal (markProb M) *
            ∫⁻ y, (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
      _ ≤ _ := by gcongr; exact Measure.lintegral_rnDeriv_le
  unfold stdCellLaw cellLaw
  infer_instance

/-- The exposed law of the experiment has finite mass. -/
private theorem sce_x_law_finite (e : Experiment) : IsFiniteMeasure e.law := by
  have := sce_x_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  unfold Experiment.law stdExposed exposedLaw cellStateLaw
  infer_instance


/-- The shift law of an experiment has finite total mass. -/
private theorem sce_x_shift_finite (e : Experiment) : IsFiniteMeasure e.shift :=
  sce_x_shiftLaw_finite _ _ _


/-- Under the status law `δ_{(1,0)}` the relative strengths are nonnegative almost surely. -/
private theorem sce_x_cellState_ae {L : ℕ} (μ : Measure (Bool × CellCoord L)) :
    ∀ᵐ t ∂cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))), 0 ≤ t.2.1 := by
  rw [ae_iff]
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 < 0} := measurableSet_lt measurable_fst measurable_const
  have hset : {t : (Bool × CellCoord L) × (ℝ × ℝ) | ¬ 0 ≤ t.2.1} =
      Set.univ ×ˢ {q : ℝ × ℝ | q.1 < 0} := by
    ext t; simp
  rw [hset, cellStateLaw, FunLike.coe_add, Pi.add_apply, Measure.prod_prod, Measure.prod_prod,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

/-- The strengths of the experiment are nonnegative almost surely. -/
private theorem sce_x_law_good (e : Experiment) : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
  have := sce_x_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  have hmeas : MeasurableSet {w : e.Sample | ∀ x, 0 ≤ w.2 x} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hmeas]
  have hpi : ∀ᵐ f ∂(Measure.pi fun c : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, 0 ≤ (f c).2.1 := by
    have : IsFiniteMeasure (cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
        (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by unfold cellStateLaw; infer_instance
    refine ae_all_iff.2 fun c => ?_
    have h := sce_x_cellState_ae (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (i := c)).eventually h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpi] with q hq x
  have hσ : 0 ≤ markProb e.M := (Real.exp_pos _).le; simp only [exposedMap]
  split_ifs <;> first | exact le_rfl | exact mul_nonneg hσ (hq _)


/-! ### The experiment at a sample: unitarity, boundedness, measurability -/

end ExpLaw

section ExpState

variable (e : Experiment)

/-- The state is the scattering matrix of the Hamiltonian after the closures. -/
private theorem sce_x_state_eq (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y = scatMatrix (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0 := rfl

/-- The current inverse is the resolvent of the state. -/
private theorem sce_x_resolvent_eq (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.resolvent w A y = scatResolvent (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0 := rfl

/-- The remaining strengths are nonnegative for nonnegative sample strengths. -/
private theorem sce_x_absorb_nonneg (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (x : Site e.N) : 0 ≤ e.absorb w A x :=
  mul_nonneg (hw x) (sce_x_copyT_nonneg hτ0 hτ1 _ x)

/-- The state is unitary when its argument is invertible. -/
private theorem sce_x_state_unitary (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (h : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det) : e.state w A y ∈ unitaryGroup (Site e.N) ℂ :=
  scatMatrix_mem_unitaryGroup (physHam_symm _ _ _ _)
    (sce_x_absorb_nonneg e hτ0 hτ1 hw A) _ h

/-- The transmission energy of a state is bounded. -/
private theorem sce_x_trans_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  refine ⟨Finset.sum_nonneg fun i _ => sce_x_site_nonneg _ i, ?_⟩
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det
  · exact transEnergy_le (sce_x_state_unitary e hτ0 hτ1 hw A y hinv)
  · have h1 : e.state w A y = 1 := by
      rw [sce_x_state_eq]; exact sce_x_scat_singular _ _ _ hinv
    rw [h1, transEnergy_eq_sum_siteEnergy]; simp only [sce_x_site_one, Finset.sum_const_zero]
    positivity

/-- The integrand of (41.9) as a state function. -/
private theorem sce_x_F_le (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [IsProbabilityMeasure e.shift] {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (κc q : ℝ) :
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hB1 : 0 ≤ 16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    have := mul_pos hβ hτ0; positivity
  have hB2 : 0 ≤ (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det
  swap
  · have h1 : e.state w A y = 1 := by
      rw [sce_x_state_eq]; exact sce_x_scat_singular _ _ _ hinv
    simp only [h1, sce_x_site_one, mul_zero, Finset.sum_const_zero]; positivity
  have hS := sce_x_state_unitary e hτ0.le hτ1.le hw A y hinv
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i; unfold Experiment.copyMean; split_ifs with hn
    · obtain ⟨hp0, hp1, hpp⟩ := sce_x_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      refine (sce_x_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_; have := mul_pos hβ hτ0; gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := sce_x_site_nonneg (e.state w A y) i
    have h1 : (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) *
        siteEnergy (e.state w A y) i ≤ siteEnergy (e.state w A y) i := by
      split_ifs <;> simp [h0]
    rw [add_mul]; exact add_le_add (hmu i) h1
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, ← transEnergy_eq_sum_siteEnergy, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast; have := transEnergy_le hS
  nlinarith

end ExpState

section ExpMeasGen

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix family with measurable entries is measurable. -/
private theorem sce_x_meas_det {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) : Measurable fun x => (M x).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a matrix family with measurable entries are measurable. -/
private theorem sce_x_meas_inv {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) : Measurable fun x => (M x)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (sce_x_meas_det hM).inv.mul (sce_x_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

end ExpMeasGen

section ExpMeas

variable (e : Experiment)

/-- The entries of the argument are measurable in the sample and the shifts. -/
private theorem sce_x_arg_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      scatArg (physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab))
        (e.absorb p.1 A) e.cc.E 0 x x' := by
  simp only [scatArg, physHam, torusHam, Experiment.absorb, physAbsorb, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxx : x = x'
  · subst hxx
    simp only [ite_true]
    have hs : Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
        ∑ k, if (x, k) ∈ e.closed A then p.1.2 x * (p.2 ∘ e.lab) (x, k) else 0 :=
      Finset.measurable_sum _ fun k _ => by
        by_cases h : (x, k) ∈ e.closed A
        · simp only [h, ite_true, Function.comp_apply]; fun_prop
        · simp only [h, ite_false]; exact measurable_const
    refine Measurable.sub (Measurable.sub (Measurable.sub ?_ measurable_const) ?_)
      measurable_const
    · exact Complex.measurable_ofReal.comp ((measurable_const.add
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst))).add hs)
    · exact measurable_const.mul (Complex.measurable_ofReal.comp
        (((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul
          measurable_const))
  · simp only [hxx, ite_false]
    fun_prop

/-- The entries of the current inverse are measurable. -/
private theorem sce_x_resolvent_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 x x' :=
  sce_x_meas_inv (fun i j => sce_x_arg_meas e A i j) x x'

/-- The entries of the state are measurable. -/
private theorem sce_x_state_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 x x' := by
  have h : ∀ p : e.Sample × (Fin e.m → ℝ), e.state p.1 A p.2 x x' =
      (1 : Matrix (Site e.N) (Site e.N) ℂ) x x' + 2 * Complex.I *
        ((Real.sqrt (e.absorb p.1 A x) : ℝ) : ℂ) * e.resolvent p.1 A p.2 x x' *
          ((Real.sqrt (e.absorb p.1 A x') : ℝ) : ℂ) := fun p => by
    rw [sce_x_resolvent_eq, sce_x_state_eq, ← sce_x_scat_sub_one, Matrix.sub_apply]; ring
  simp only [h]
  have ha : ∀ z, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ((Real.sqrt (e.absorb p.1 A z) : ℝ) : ℂ) := fun z => by
    simp only [Experiment.absorb, physAbsorb]
    exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (((measurable_pi_apply z).comp (measurable_snd.comp measurable_fst)).mul measurable_const))
  exact measurable_const.add (((measurable_const.mul (ha x)).mul
    (sce_x_resolvent_meas e A x x')).mul (ha x'))

/-- The site energies of the state are measurable. -/
private theorem sce_x_site_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  simp only [sce_x_site_eq, Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((sce_x_state_meas e A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The transmission energy of the state is measurable. -/
private theorem sce_x_trans_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp only [transEnergy_eq_sum_siteEnergy]
  exact Finset.measurable_sum _ fun i _ => sce_x_site_meas e A i

/-- The mean update coefficients are measurable. -/
private theorem sce_x_copyMean_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
  have := sce_x_shift_finite e; unfold Experiment.copyMean; split_ifs
  · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
    exact measurable_const.add (measurable_const.mul
      ((sce_x_state_meas e A i i).sub measurable_const))
  · exact measurable_const

/-- The integrand of (41.9) is measurable. -/
private theorem sce_x_F_meas (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (sce_x_site_meas e A i)
  refine (sce_x_copyMean_meas e A i).norm.add (Measurable.ite ?_ measurable_const
    measurable_const)
  exact measurableSet_le (measurable_const.mul (sce_x_resolvent_meas e A i i).norm)
    measurable_const

end ExpMeas

section ExpFubini

variable (e : Experiment)

/-- A bounded state function is integrable in the sample. -/
private theorem sce_x_int_w {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B) (y : Fin e.m → ℝ) :
    Integrable (fun w => G w y) e.law := by
  have := sce_x_law_finite e
  refine Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    B ?_
  filter_upwards [sce_x_law_good e] with w hw; rw [Real.norm_eq_abs]; exact hb w hw y

/-- A bounded state function is integrable on the product with a finite law of the shifts. -/
private theorem sce_x_int_prod {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B)
    (μ : Measure (Fin e.m → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) (e.law.prod μ) := by
  have := sce_x_law_finite e; refine Integrable.of_bound hm.aestronglyMeasurable B ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (sce_x_law_good e)] with p hp
  rw [Real.norm_eq_abs]; exact hb p.1 hp p.2

/-- The sample average of a bounded state function is measurable in the shifts. -/
private theorem sce_x_meas_y {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) :
    Measurable fun y => ∫ w, G w y ∂e.law := by
  have := sce_x_law_finite e
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := e.law)).measurable

/-- The sample average of a bounded state function is bounded. -/
private theorem sce_x_abs_int {G : e.Sample → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B) (y : Fin e.m → ℝ) :
    |∫ w, G w y ∂e.law| ≤ B * e.law.real Set.univ := by
  have := sce_x_law_finite e
  have h := norm_integral_le_of_norm_le_const (μ := e.law) (C := B) (f := fun w => G w y)
    (by filter_upwards [sce_x_law_good e] with w hw; rw [Real.norm_eq_abs]; exact hb w hw y)
  rwa [Real.norm_eq_abs] at h

/-- The real-time mean of a bounded state function is the mixture of its sample average. -/
private theorem sce_x_mean_eq [IsProbabilityMeasure e.shift]
    (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ)
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G w A y| ≤ B) (s : ℝ) :
    e.mean G s = clockMix (fun _ => e.shift) (fun A y => ∫ w, G w A y ∂e.law) s := by
  have := sce_x_law_finite e
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold Experiment.mean clockMix; rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_const_mul]; congr 1
    exact integral_integral_swap (f := fun w y => G w A y)
      (sce_x_int_prod e (hm A) (fun w hw y => hb w hw A y) _)
  · intro A _
    refine Integrable.const_mul ?_ _
    exact (sce_x_int_prod e (hm A) (fun w hw y => hb w hw A y)
      (stateLaw (fun _ => e.shift) A)).integral_prod_left

/-- The mixture is monotone in bounded measurable state functions at times `s ≥ 0`. -/
private theorem sce_x_clockMix_mono [IsProbabilityMeasure e.shift]
    {D R : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hDm : ∀ A, Measurable (D A))
    (hRm : ∀ A, Measurable (R A)) {B : ℝ} (hDb : ∀ A y, |D A y| ≤ B)
    (hRb : ∀ A y, |R A y| ≤ B) (hle : ∀ A y, R A y ≤ D A y) {s : ℝ} (hs : 0 ≤ s) :
    clockMix (fun _ => e.shift) R s ≤ clockMix (fun _ => e.shift) D s := by
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold clockMix
  refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ ?_
  · refine integral_mono ?_ ?_ (hle A)
    · exact Integrable.of_bound (hRm A).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hRb A y)
    · exact Integrable.of_bound (hDm A).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hDb A y)
  · unfold clockWeight
    have : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
    positivity

end ExpFubini

section ExpBounds

variable {N : ℕ} [NeZero N]

/-- `|X_i − X_k|² = r_ik²` for the physical chord data. -/
private lemma sce_t_siteVec_sq (i k : Site N) : ‖siteVec N i - siteVec N k‖ ^ 2 = chordSq N i k := by
  simp only [siteVec, siteEmb, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  unfold chordSq; simp only [Real.norm_eq_abs, sq_abs]; ring

/-- `d_j = Σ_k W_jk |X_j − X_k|²` with the physical chord data is the site energy. -/
private lemma sce_t_rowEn_site (S : Matrix (Site N) (Site N) ℂ) (j : Site N) :
    rowEn (scatW S) (siteVec N) j = siteEnergy S j := by
  unfold rowEn siteEnergy; simp only [sce_t_siteVec_sq]

/-- `Im markG ≥ 0` for a symmetric `H` and strengths `a ≥ 0`. -/
private lemma sce_t_markG_im {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (j : Site N) : 0 ≤ (markG (scatMatrix H a E 0) a j).im := by
  rcases (ha j).eq_or_lt with haj | haj
  · rw [markG, ← haj]; simp
  · rw [sce_t_markG H E haj]
    by_cases hK : IsUnit (scatArg H a E 0).det
    · exact sce_t_res_im_nonneg hH ha E hK j
    · have hG : scatResolvent H a E 0 = 0 := by
        rw [scatResolvent_eq]; exact Matrix.nonsing_inv_apply_not_isUnit _ hK
      rw [hG]; simp

/-- `m_j ≤ 1` for `ℓ ≥ 0`. -/
private lemma sce_t_markM_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j : Site N) :
    markM (scatMatrix H a E 0) a ℓ j ≤ 1 := by
  unfold markM markF; have h := (sce_t_F_le (sce_t_markG_im hH ha E j) hℓ).1
  have := norm_nonneg (Complex.I + (ℓ : ℂ) * markG (scatMatrix H a E 0) a j)⁻¹; nlinarith

/-- `0 ≤ 𝓗 ≤ d` for the physical chord data. -/
private lemma sce_t_HH_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    0 ≤ markHH (scatMatrix H a E 0) a ℓ (siteVec N) ∧
      markHH (scatMatrix H a E 0) a ℓ (siteVec N) ≤ transEnergy (scatMatrix H a E 0) := by
  unfold markHH; simp only [sce_t_rowEn_site]; rw [transEnergy_eq_sum_siteEnergy]; constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sce_x_site_nonneg _ j)
  · refine Finset.sum_le_sum fun j _ => ?_
    have := sce_t_markM_le hH ha E hℓ j; have := sce_x_site_nonneg (scatMatrix H a E 0) j; nlinarith

/-- `0 ≤ 𝓡 ≤ d` for the physical chord data and weights `0 ≤ ω ≤ 1`. -/
private lemma sce_t_RR_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {ω : Site N → ℝ} (hω0 : ∀ i, 0 ≤ ω i)
    (hω1 : ∀ i, ω i ≤ 1) :
    0 ≤ markRR (scatMatrix H a E 0) a ℓ ω (siteVec N) ∧
      markRR (scatMatrix H a E 0) a ℓ ω (siteVec N) ≤ transEnergy (scatMatrix H a E 0) := by
  set S := scatMatrix H a E 0
  have hW : ∀ i j, 0 ≤ scatW S i j := fun i j => sq_nonneg _
  have hα : ∀ i, 0 ≤ scatAlpha S i := fun i => Finset.sum_nonneg fun j _ => hW i j
  have hr : ∀ i, 0 ≤ rowEn (scatW S) (siteVec N) i := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)
  have hM : ∀ j, 0 ≤ markM S a ℓ j := fun j => sq_nonneg _
  have hterm : ∀ i j, 0 ≤ (if markV S i j * markPhi S a ℓ j ≤ 1 / 8 then
      ω i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i)
      else 0) := by
    intro i j; split_ifs
    · have := hω0 i; have := hM j; have := hW i j; have := hr i; have := hα i
      positivity
    · exact le_rfl
  unfold markRR; constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  rw [transEnergy_eq_sum_siteEnergy]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sce_t_rowEn_site]
  calc ∑ j, (if markV S i j * markPhi S a ℓ j ≤ 1 / 8 then
        ω i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i)
        else 0)
      ≤ ∑ j, scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hq : 0 ≤ rowEn (scatW S) (siteVec N) i / scatAlpha S i := div_nonneg (hr i) (hα i)
        split_ifs
        · have h1 := hω1 i; have h2 := sce_t_markM_le hH ha E hℓ j
          have h3 : ω i * markM S a ℓ j ≤ 1 := by
            nlinarith [hω0 i, hM j]
          have := mul_nonneg (hW i j) hq
          calc ω i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) (siteVec N) i /
                scatAlpha S i) = (ω i * markM S a ℓ j) * (scatW S i j *
                (rowEn (scatW S) (siteVec N) i / scatAlpha S i)) := by ring
            _ ≤ 1 * (scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i)) :=
                mul_le_mul_of_nonneg_right h3 this
            _ = _ := one_mul _
        · exact mul_nonneg (hW i j) hq
    _ = scatAlpha S i * (rowEn (scatW S) (siteVec N) i / scatAlpha S i) := by
        rw [← Finset.sum_mul]; rfl
    _ ≤ rowEn (scatW S) (siteVec N) i := by
        rcases (hα i).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]; exact hr i
        · rw [mul_div_cancel₀ _ h0.ne']

end ExpBounds

section ExpHR

variable (e : Experiment)



private lemma sce_t_absorb_meas (A : Finset (Fin e.m)) (x : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.absorb p.1 A x := by
  simp only [Experiment.absorb, physAbsorb]
  exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul measurable_const

private lemma sce_t_W_meas (A : Finset (Fin e.m)) (i k : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => scatW (e.state p.1 A p.2) i k := by
  unfold scatW; simp only [Matrix.sub_apply]
  exact ((sce_x_state_meas e A i k).sub measurable_const).norm.pow_const 2

private lemma sce_t_markG_meas (A : Finset (Fin e.m)) (j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      markG (e.state p.1 A p.2) (e.absorb p.1 A) j := by
  unfold markG; simp only [Matrix.sub_apply]
  exact ((sce_x_state_meas e A j j).sub measurable_const).div
    (measurable_const.mul (Complex.measurable_ofReal.comp (sce_t_absorb_meas e A j)))

private lemma sce_t_markF_meas (A : Finset (Fin e.m)) (ℓ : ℝ) (j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      markF (e.state p.1 A p.2) (e.absorb p.1 A) ℓ j := by
  unfold markF; exact (measurable_const.add (measurable_const.mul (sce_t_markG_meas e A j))).inv

private lemma sce_t_rowEn_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      rowEn (scatW (e.state p.1 A p.2)) (siteVec e.N) i := by
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ => (sce_t_W_meas e A i k).mul measurable_const

private lemma sce_t_HH_meas (ℓ : ℝ) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transfer_HH e ℓ p.1 A p.2 := by
  unfold transfer_HH markHH markM
  exact Finset.measurable_sum _ fun j _ =>
    ((sce_t_markF_meas e A ℓ j).norm.pow_const 2).mul (sce_t_rowEn_meas e A j)

private lemma sce_t_alpha_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => scatAlpha (e.state p.1 A p.2) i :=
  Finset.measurable_sum _ fun k _ => sce_t_W_meas e A i k

private lemma sce_t_RR_meas (ℓ : ℝ) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transfer_RR e ℓ p.1 A p.2 := by
  unfold transfer_RR markRR
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have hV : Measurable fun p : e.Sample × (Fin e.m → ℝ) => markV (e.state p.1 A p.2) i j := by
    unfold markV wQ wAlpha; exact measurable_const.mul ((sce_t_W_meas e A i j).div
      ((sce_t_alpha_meas e A i).mul (sce_t_alpha_meas e A j)))
  have hPhi : Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      markPhi (e.state p.1 A p.2) (e.absorb p.1 A) ℓ j := by
    unfold markPhi
    exact (measurable_const.mul (Complex.measurable_im.comp (sce_t_markG_meas e A j))).mul
      (sce_t_markF_meas e A ℓ j).norm
  refine Measurable.ite (measurableSet_le (hV.mul hPhi) measurable_const) ?_ measurable_const
  unfold markM; exact ((measurable_const.mul ((sce_t_markF_meas e A ℓ j).norm.pow_const 2)).mul
    (sce_t_W_meas e A i j)).mul ((sce_t_rowEn_meas e A i).div (sce_t_alpha_meas e A i))

end ExpHR

section Time

variable {m : ℕ}

/-- The mixture is continuous in time. -/
private lemma sce_t_clockMix_cont (ν : Fin m → Measure ℝ) (G : Finset (Fin m) → (Fin m → ℝ) → ℝ) :
    Continuous (clockMix ν G) := by
  unfold clockMix clockWeight
  fun_prop

/-- The weights are nonnegative at times `s ≥ 0`. -/
private lemma sce_t_weight_nonneg {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
  positivity

end Time

section ExpInt

variable (e : Experiment)

/-- `0 ≤ ω_i ≤ 1` for `0 < τ < 1`. -/
private lemma sce_t_omega_bounds {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := sce_x_beta_nonneg hτ1.le
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn; unfold copyT; linarith
  unfold copyOmega copyP; refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  rw [mul_div_assoc', div_le_one ht]; unfold copyT; linarith

/-- `|𝓗| ≤ B` at a sample with nonnegative strengths. -/
private lemma sce_t_HH_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (w : e.Sample)
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |transfer_HH e ℓ w A y| ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  obtain ⟨h0, h1⟩ := sce_t_HH_le (physHam_symm w.1 w.2 (e.closed A) (y ∘ e.lab))
    (sce_x_absorb_nonneg e hτ0.le hτ1.le hw A) e.cc.E hℓ
  have h2 := (sce_x_trans_le e hτ0.le hτ1.le hw A y).2; have h0' : 0 ≤ transfer_HH e ℓ w A y := h0
  have h1' : transfer_HH e ℓ w A y ≤ transEnergy (e.state w A y) := h1
  have hB : 0 ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  exact abs_le.2 ⟨by linarith, h1'.trans h2⟩

/-- `|𝓡| ≤ B` at a sample with nonnegative strengths. -/
private lemma sce_t_RR_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (w : e.Sample)
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |transfer_RR e ℓ w A y| ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  obtain ⟨h0, h1⟩ := sce_t_RR_le (physHam_symm w.1 w.2 (e.closed A) (y ∘ e.lab))
    (sce_x_absorb_nonneg e hτ0.le hτ1.le hw A) e.cc.E hℓ
    (fun i => (sce_t_omega_bounds hτ0 hτ1 (e.closed A) i).1)
    (fun i => (sce_t_omega_bounds hτ0 hτ1 (e.closed A) i).2)
  have h2 := (sce_x_trans_le e hτ0.le hτ1.le hw A y).2; have h0' : 0 ≤ transfer_RR e ℓ w A y := h0
  have h1' : transfer_RR e ℓ w A y ≤ transEnergy (e.state w A y) := h1
  have hB : 0 ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  exact abs_le.2 ⟨by linarith, h1'.trans h2⟩

/-- `|i + ℓg| ≥ ℓ|g|` for `Im g ≥ 0`, `ℓ ≥ 0`. -/
private lemma sce_t_den_ge {g : ℂ} {ℓ : ℝ} (hg : 0 ≤ g.im) (hℓ : 0 ≤ ℓ) :
    ℓ * ‖g‖ ≤ ‖Complex.I + (ℓ : ℂ) * g‖ := by
  have h1 : (ℓ * ‖g‖) ^ 2 ≤ ‖Complex.I + (ℓ : ℂ) * g‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
    have := mul_nonneg hℓ hg; nlinarith
  have := norm_nonneg (Complex.I + (ℓ : ℂ) * g); nlinarith [mul_nonneg hℓ (norm_nonneg g)]

/-- Off the indicator of (41.9), `m_j ≤ ε/ξ`: `κ_c|G_jj| > q > 0` and `κ_c/(qA_*) ≤ ε` give
`ℓ|G_jj| > ξ/ε` with `ℓ = ξA_*`. -/
private lemma sce_t_m_off {g : ℂ} (hg : 0 ≤ g.im) {ξ Astar κc q ε : ℝ} (hξ : 0 < ξ)
    (hA : 0 < Astar) (hq : 0 < q) (hκ : κc / (q * Astar) ≤ ε) (hoff : q < κc * ‖g‖) :
    ‖(Complex.I + ((ξ * Astar : ℝ) : ℂ) * g)⁻¹‖ ^ 2 ≤ max ε 0 / ξ := by
  have hℓ : 0 ≤ ξ * Astar := (mul_pos hξ hA).le; have hg0 : 0 ≤ ‖g‖ := norm_nonneg g
  have hκ0 : 0 < κc := by
    by_contra h; push Not at h; have := mul_nonpos_of_nonpos_of_nonneg h hg0; linarith
  have hqA : 0 < q * Astar := mul_pos hq hA; have hε : 0 < ε := lt_of_lt_of_le (div_pos hκ0 hqA) hκ
  rw [max_eq_left hε.le]; have hF1 := (sce_t_F_le hg hℓ).1; have hden := sce_t_den_ge hg hℓ
  -- `ℓ|g| ε > ξ`
  have hκε : κc ≤ ε * (q * Astar) := by rwa [div_le_iff₀ hqA] at hκ
  have hkey : ξ < ξ * Astar * ‖g‖ * ε := by
    have : q * (ξ * Astar * ε) < κc * ‖g‖ * (ξ * Astar * ε) :=
      mul_lt_mul_of_pos_right hoff (by positivity)
    have h2 : κc * ‖g‖ * (ξ * Astar * ε) ≤ ε * (q * Astar) * ‖g‖ * (ξ * Astar * ε) := by
      have := mul_nonneg (mul_nonneg hg0 (mul_nonneg hℓ hε.le)) le_rfl
      nlinarith [mul_le_mul_of_nonneg_right hκε (mul_nonneg hg0 (mul_nonneg hℓ hε.le))]
    have h3 : 0 < q * Astar * ε := by positivity
    nlinarith
  set x := ε / ξ with hx; have hx0 : 0 < x := div_pos hε hξ
  have hlx : 1 < ξ * Astar * ‖g‖ * x := by
    rw [hx, mul_div_assoc', lt_div_iff₀ hξ]; linarith
  have hlg : 0 < ξ * Astar * ‖g‖ := by
    by_contra h; push Not at h; nlinarith
  have hpos : 0 < ‖Complex.I + ((ξ * Astar : ℝ) : ℂ) * g‖ := by linarith
  set n := ‖(Complex.I + ((ξ * Astar : ℝ) : ℂ) * g)⁻¹‖ with hn; have hn0 : 0 ≤ n := norm_nonneg _
  have hnx : n < x := by
    rw [hn, norm_inv]; rw [inv_lt_comm₀ hpos hx0]
    calc x⁻¹ < ξ * Astar * ‖g‖ := by
          rw [inv_lt_comm₀ hx0 hlg, inv_eq_one_div, div_lt_iff₀ hlg]; linarith
      _ ≤ _ := hden
  by_cases hx1 : 1 ≤ x
  · nlinarith
  · push Not at hx1
    nlinarith

/-- Under (41.9) at a sample with nonnegative strengths:
`𝓗 ≤ Σ_i (|μ_i| + 1{κ_c|G_ii| ≤ q}) d_i + (max(ε, 0)/ξ) d`. -/
private lemma sce_t_HH_le_F (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {ξ κc q ε : ℝ} (hξ : 0 < ξ)
    (hA : 0 < shiftCut e.M) (hq : 0 < q) (hκ : κc / (q * shiftCut e.M) ≤ ε) (w : e.Sample)
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    transfer_HH e (ξ * shiftCut e.M) w A y ≤
      (∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i) + max ε 0 / ξ * transEnergy (e.state w A y) := by
  have hH := physHam_symm w.1 w.2 (e.closed A) (y ∘ e.lab)
  have ha := sce_x_absorb_nonneg e hτ0.le hτ1.le hw A
  have hℓ : 0 ≤ ξ * shiftCut e.M := (mul_pos hξ hA).le
  have hk : 0 ≤ max ε 0 / ξ := div_nonneg (le_max_right _ _) hξ.le; unfold transfer_HH markHH
  simp only [sce_t_rowEn_site]
  rw [transEnergy_eq_sum_siteEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd := sce_x_site_nonneg (e.state w A y) j; have hμ := norm_nonneg (e.copyMean w A y j)
  rcases (ha j).eq_or_lt with haj | haj
  · have h0 : siteEnergy (e.state w A y) j = 0 := by
      unfold siteEnergy scatW
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [sce_x_state_eq, sce_t_S_sub_one, ← haj, Real.sqrt_zero]; simp
    rw [h0]; simp
  · have hG : markG (e.state w A y) (e.absorb w A) j = e.resolvent w A y j j :=
      sce_t_markG _ e.cc.E haj
    have hm : markM (e.state w A y) (e.absorb w A) (ξ * shiftCut e.M) j ≤
        (if κc * ‖e.resolvent w A y j j‖ ≤ q then 1 else 0) + max ε 0 / ξ := by
      split_ifs with hind
      · have := sce_t_markM_le hH ha e.cc.E hℓ j
        change markM (e.state w A y) (e.absorb w A) (ξ * shiftCut e.M) j ≤ 1 at this; linarith
      · push Not at hind
        have him := sce_t_markG_im hH ha e.cc.E j
        change 0 ≤ (markG (e.state w A y) (e.absorb w A) j).im at him; rw [hG] at him
        unfold markM markF; rw [hG, zero_add]; exact sce_t_m_off him hξ hA hq hκ hind
    calc markM (e.state w A y) (e.absorb w A) (ξ * shiftCut e.M) j * siteEnergy (e.state w A y) j
        ≤ ((if κc * ‖e.resolvent w A y j j‖ ≤ q then 1 else 0) + max ε 0 / ξ) *
            siteEnergy (e.state w A y) j := mul_le_mul_of_nonneg_right hm hd
      _ ≤ _ := by nlinarith

/-- The real-time mean of a state function that is nonnegative everywhere is nonnegative. -/
private lemma sce_t_mean_nonneg {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ w A y, 0 ≤ G w A y) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.mean G s := by
  unfold Experiment.mean clockMix
  exact integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
    mul_nonneg (sce_t_weight_nonneg hs A) (integral_nonneg fun y => hG w A y)

/-- Monotonicity and linearity of the real-time mean for bounded measurable state functions. -/
private lemma sce_t_mean_le [IsProbabilityMeasure e.shift]
    {G₁ G₂ G₃ : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm₁ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₁ p.1 A p.2)
    (hm₂ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₂ p.1 A p.2)
    (hm₃ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₃ p.1 A p.2) {B k : ℝ}
    (hb₁ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G₁ w A y| ≤ B)
    (hb₂ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G₂ w A y| ≤ B)
    (hb₃ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G₃ w A y| ≤ B)
    (hle : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, G₁ w A y ≤ G₂ w A y + k * G₃ w A y)
    {s : ℝ} (hs : 0 ≤ s) : e.mean G₁ s ≤ e.mean G₂ s + k * e.mean G₃ s := by
  have := sce_x_law_finite e
  rw [sce_x_mean_eq e G₁ hm₁ hb₁, sce_x_mean_eq e G₂ hm₂ hb₂, sce_x_mean_eq e G₃ hm₃ hb₃]
  set L := e.law.real Set.univ
  set D₁ := fun A y => ∫ w, G₁ w A y ∂e.law
  set D₂ := fun A y => ∫ w, G₂ w A y ∂e.law
  set D₃ := fun A y => ∫ w, G₃ w A y ∂e.law
  have hD₁m : ∀ A, Measurable (D₁ A) := fun A => sce_x_meas_y e (hm₁ A)
  have hD₂m : ∀ A, Measurable (D₂ A) := fun A => sce_x_meas_y e (hm₂ A)
  have hD₃m : ∀ A, Measurable (D₃ A) := fun A => sce_x_meas_y e (hm₃ A)
  have hD₁b : ∀ A y, |D₁ A y| ≤ B * L := fun A y => sce_x_abs_int e (fun w hw y => hb₁ w hw A y) y
  have hD₂b : ∀ A y, |D₂ A y| ≤ B * L := fun A y => sce_x_abs_int e (fun w hw y => hb₂ w hw A y) y
  have hD₃b : ∀ A y, |D₃ A y| ≤ B * L := fun A y => sce_x_abs_int e (fun w hw y => hb₃ w hw A y) y
  have hBL : 0 ≤ B * L := le_trans (abs_nonneg _) (hD₁b ∅ 0)
  have hle' : ∀ A y, D₁ A y ≤ D₂ A y + k * D₃ A y := by
    intro A y
    have i₂ := sce_x_int_w e (hm₂ A) (fun w hw y => hb₂ w hw A y) y
    have i₃ := sce_x_int_w e (hm₃ A) (fun w hw y => hb₃ w hw A y) y
    have i₁ := sce_x_int_w e (hm₁ A) (fun w hw y => hb₁ w hw A y) y
    simp only [D₁, D₂, D₃]; rw [← integral_const_mul, ← integral_add i₂ (i₃.const_mul k)]
    refine integral_mono_ae i₁ (i₂.add (i₃.const_mul k)) ?_
    filter_upwards [sce_x_law_good e] with w hw; exact hle w hw A y
  have hsum_m : ∀ A, Measurable fun y => D₂ A y + k * D₃ A y := fun A =>
    (hD₂m A).add (measurable_const.mul (hD₃m A))
  have hsum_b : ∀ A y, |D₂ A y + k * D₃ A y| ≤ B * L + |k| * (B * L) := by
    intro A y
    calc |D₂ A y + k * D₃ A y| ≤ |D₂ A y| + |k * D₃ A y| := abs_add_le _ _
      _ = |D₂ A y| + |k| * |D₃ A y| := by rw [abs_mul]
      _ ≤ B * L + |k| * (B * L) := by
          gcongr
          · exact hD₂b A y
          · exact hD₃b A y
  have hD₁b' : ∀ A y, |D₁ A y| ≤ B * L + |k| * (B * L) := fun A y =>
    (hD₁b A y).trans (by have := mul_nonneg (abs_nonneg k) hBL; linarith)
  have hmono := sce_x_clockMix_mono e hsum_m hD₁m hsum_b hD₁b' hle' hs
  refine hmono.trans (le_of_eq ?_)
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold clockMix; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have j₂ : Integrable (D₂ A) (stateLaw (fun _ => e.shift) A) :=
    Integrable.of_bound (hD₂m A).aestronglyMeasurable (B * L) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hD₂b A y)
  have j₃ : Integrable (D₃ A) (stateLaw (fun _ => e.shift) A) :=
    Integrable.of_bound (hD₃m A).aestronglyMeasurable (B * L) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hD₃b A y)
  rw [integral_add j₂ (j₃.const_mul k), integral_const_mul]; ring

end ExpInt

section SceClock

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem sce_g_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem sce_g_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (sce_g_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem sce_g_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    sce_g_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem sce_g_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ Finset.range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung ω j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY
      rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY ω j a = 0 := ite_eq_right h
      rw [hzero, zero_add]
      unfold clockY
      by_cases hc : clockCoin ω j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

/-- The shifts `y_j` are measurable with respect to the past of node `j`. -/
private theorem sce_g_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => sce_g_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (sce_g_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (sce_g_coin_meas hij a (measurableSet_singleton true)).inter
    (sce_g_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing. -/
private theorem sce_g_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps are nonnegative. -/
private theorem sce_g_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (sce_g_time_mono g (Nat.le_succ k))

/-- The node times are nonnegative. -/
private theorem sce_g_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact g.time_zero
  rw [← h0]; exact sce_g_time_mono g (Nat.zero_le k)

/-- The steps telescope: `Σ_{k ∈ [a, b)} h_k = s_b − s_a`. -/
private theorem sce_g_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, clockStep g k = clockTime g b - clockTime g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, clockStep]; ring

variable (g : GridNodes n) (ν : Measure ℝ) [IsProbabilityMeasure ν]

end SceClock

/-- A function of the sample and the state at node `k` is measurable on the grid space. -/
private theorem sce_g_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
    [MeasurableSpace β] [MeasurableAdd₂ β]
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have hsum : (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k)) =
      fun ω => ∑ A : Finset (Fin e.m),
        if clockRung ω.2 k = A then G ω.1 A (clockY ω.2 k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω.2 k) fun A => G ω.1 A (clockY ω.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (sce_g_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (sce_g_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

section SceNode

variable (e : Experiment)

private theorem sce_gridLaw_finite (hν : IsProbabilityMeasure e.shift) {n : ℕ} (gr : GridNodes n) :
    IsFiniteMeasure (e.gridLaw hν gr) := by
  have := sce_x_law_finite e
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  unfold Experiment.gridLaw
  infer_instance

/-- A bounded state function at node `k` is integrable on the grid space, and its integral is
the real-time mean at the node time. -/
private theorem sce_node_integral (hν : IsProbabilityMeasure e.shift) {n : ℕ} (gr : GridNodes n) (k : ℕ)
    (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ)
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G w A y| ≤ B) :
    Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.gridLaw hν gr) ∧
    ∫ ω, G ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂(e.gridLaw hν gr) =
      e.mean G (clockTime gr k) := by
  have := sce_x_law_finite e
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have := sce_gridLaw_finite e hν gr
  have hmeas : Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) :=
    sce_g_grid_meas e hm k
  have h1 : ∀ᵐ w ∂e.law, ∀ ω' : ClockSpace (Fin 1) n e.m,
      ‖G w (clockRung ω' k) (clockY ω' k)‖ ≤ B := by
    filter_upwards [sce_x_law_good e] with w hw ω'
    rw [Real.norm_eq_abs]; exact hb w hw _ _
  have hae : ∀ᵐ ω ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)),
      ‖G ω.1 (clockRung ω.2 k) (clockY ω.2 k)‖ ≤ B := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae h1] with ω hω
    exact hω ω.2
  have hint : Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.gridLaw hν gr) :=
    Integrable.of_bound hmeas.aestronglyMeasurable B hae
  refine ⟨hint, ?_⟩
  unfold Experiment.gridLaw at hint ⊢
  rw [integral_prod _ hint]
  have hw : ∀ᵐ w ∂e.law, ∫ ω, G w (clockRung ω k) (clockY ω k)
      ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) =
      clockMix (fun _ => e.shift) (G w) (clockTime gr k) := by
    filter_upwards [sce_x_law_good e] with w hw
    exact clockMix_node (ι := Fin 1) gr (fun _ => e.shift) (G := G w) (Gb := B)
      (fun A => (hm A).comp (measurable_const.prodMk measurable_id)) (fun A y => hb w hw A y) k
  rw [integral_congr_ae hw]
  rfl

end SceNode

section SceDom

variable {N : ℕ} [NeZero N]

private theorem sce_torusDist_pos {j l : Site N} (h : j ≠ l) : 0 < torusDist j l := by
  by_contra h0
  have h0' : torusDist j l = 0 := Nat.eq_zero_of_not_pos h0
  unfold torusDist at h0'
  have h1 : cyclicDist j.1 l.1 = 0 := Nat.eq_zero_of_le_zero (h0' ▸ le_max_left _ _)
  have h2 : cyclicDist j.2 l.2 = 0 := Nat.eq_zero_of_le_zero (h0' ▸ le_max_right _ _)
  have key : ∀ a b : ZMod N, cyclicDist a b = 0 → a = b := by
    intro a b hab
    unfold cyclicDist at hab
    rcases Nat.min_eq_zero_iff.1 hab with h | h
    · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
    · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
  exact h (Prod.ext (key _ _ h1) (key _ _ h2))

private theorem sce_dist_pos {j l : Site N} (h : j ≠ l) : 0 < ‖siteVec N j - siteVec N l‖ ^ 2 := by
  rw [sce_t_siteVec_sq]
  have h1 := chordSq_ge_torusDist (N := N) j l
  have h2 : (0 : ℝ) < torusDist j l := by exact_mod_cast sce_torusDist_pos h
  have : 0 < 16 / Real.pi ^ 2 * (torusDist j l : ℝ) ^ 2 := by positivity
  linarith

/-- The `y`-average bound for nonnegative weights whose chord-data sum is bounded. -/
private theorem sce_avg_dom {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) {n : ℕ}
    (hR1 : (1 : ℝ) ≤ 2 ^ n) (hRN : (2 : ℝ) ^ n ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (κ : Site N → Site N → Ω → ℝ)
    (h0 : ∀ j l ω, 0 ≤ κ j l ω) (hm : ∀ j l, AEStronglyMeasurable (κ j l) μ) {B : ℝ}
    (hB : ∀ᵐ ω ∂μ, ∑ j, ∑ l, κ j l ω * ‖siteVec N j - siteVec N l‖ ^ 2 ≤ B)
    (𝒜 : ℝ × ℝ → Set Ω) :
    ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (fun ω => testAt N n g y
        (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2)) ω ∂μ ≤
      ∫ ω, ∑ j, ∑ l, κ j l ω * ‖siteVec N j - siteVec N l‖ ^ 2 ∂μ := by
  set κ' : Site N → Site N → Ω → ℝ := fun j l ω => if j = l then 0 else κ j l ω with hκ'
  have hsum : ∀ (X : Site N → EuclideanSpace ℝ (Fin 5)) ω,
      ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2 = ∑ j, ∑ l, κ' j l ω * ‖X j - X l‖ ^ 2 := by
    intro X ω
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : j = l
    · subst h; simp [hκ']
    · simp [hκ', h]
  have hsum' : ∀ ω, ∑ j, ∑ l, κ j l ω * ‖siteVec N j - siteVec N l‖ ^ 2 =
      ∑ j, ∑ l, κ' j l ω * ‖siteVec N j - siteVec N l‖ ^ 2 := fun ω => by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : j = l
    · subst h; simp [hκ']
    · simp [hκ', h]
  have hi : ∀ j l, Integrable (κ' j l) μ := by
    intro j l
    by_cases h : j = l
    · simp only [hκ', h, ite_true]; exact integrable_zero _ _ _
    · simp only [hκ', h, ite_false]
      have hr := sce_dist_pos h
      refine Integrable.of_bound (hm j l) (B / ‖siteVec N j - siteVec N l‖ ^ 2) ?_
      filter_upwards [hB] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 j l ω), le_div_iff₀ hr]
      refine le_trans ?_ hω
      have hnn : ∀ a b, 0 ≤ κ a b ω * ‖siteVec N a - siteVec N b‖ ^ 2 := fun a b =>
        mul_nonneg (h0 a b ω) (sq_nonneg _)
      calc κ j l ω * ‖siteVec N j - siteVec N l‖ ^ 2
          ≤ ∑ b, κ j b ω * ‖siteVec N j - siteVec N b‖ ^ 2 :=
            Finset.single_le_sum (f := fun b => κ j b ω * ‖siteVec N j - siteVec N b‖ ^ 2)
              (fun b _ => hnn j b) (Finset.mem_univ l)
        _ ≤ ∑ a, ∑ b, κ a b ω * ‖siteVec N a - siteVec N b‖ ^ 2 :=
            Finset.single_le_sum (f := fun a => ∑ b, κ a b ω * ‖siteVec N a - siteVec N b‖ ^ 2)
              (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ j)
  have h0' : ∀ j l ω, 0 ≤ κ' j l ω := fun j l ω => by
    simp only [hκ']; split_ifs
    · exact le_rfl
    · exact h0 j l ω
  have := sce_avg_bound hg hR1 hRN μ κ' h0' hi 𝒜
  simp_rw [hsum] at *
  simpa only [hsum'] using this

end SceDom

section SceCoef

variable {N : ℕ} [NeZero N]

/-- The coefficient of the row energy `d_j` in `𝓗 + 𝓡`. -/
def scoreErrors_cf (S : Matrix (Site N) (Site N) ℂ) (a : Site N → ℝ) (ℓ : ℝ) (ω : Site N → ℝ)
    (j : Site N) : ℝ :=
  markM S a ℓ j + ∑ i, if markV S j i * markPhi S a ℓ i ≤ 1 / 8 then
    ω j * markM S a ℓ i * scatW S j i / scatAlpha S j else 0

private theorem sce_HHRR_eq (S : Matrix (Site N) (Site N) ℂ) (a : Site N → ℝ) (ℓ : ℝ) (ω : Site N → ℝ)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (X : Site N → F) :
    markHH S a ℓ X + markRR S a ℓ ω X = ∑ j, scoreErrors_cf S a ℓ ω j * rowEn (scatW S) X j := by
  unfold markHH markRR scoreErrors_cf
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · simp

private theorem sce_cf_nonneg (S : Matrix (Site N) (Site N) ℂ) (a : Site N → ℝ) (ℓ : ℝ)
    {ω : Site N → ℝ} (hω : ∀ j, 0 ≤ ω j) (j : Site N) : 0 ≤ scoreErrors_cf S a ℓ ω j := by
  unfold scoreErrors_cf
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg (hω j) (sq_nonneg _)) (sq_nonneg _))
      (Finset.sum_nonneg fun k _ => sq_nonneg _)
  · exact le_rfl

private theorem sce_HHRR_coef (S : Matrix (Site N) (Site N) ℂ) (a : Site N → ℝ) (ℓ : ℝ)
    (ω : Site N → ℝ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Site N → F) :
    markHH S a ℓ X + markRR S a ℓ ω X =
      ∑ j, ∑ l, scoreErrors_cf S a ℓ ω j * scatW S j l * ‖X j - X l‖ ^ 2 := by
  rw [sce_HHRR_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rowEn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end SceCoef

section SceCoefMeas

variable (e : Experiment)

private theorem sce_cf_meas (ℓ : ℝ) (A : Finset (Fin e.m)) (j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      scoreErrors_cf (e.state p.1 A p.2) (e.absorb p.1 A) ℓ (copyOmega e.τ (e.closed A)) j := by
  unfold scoreErrors_cf
  refine (((sce_t_markF_meas e A ℓ j).norm.pow_const 2)).add ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  have hV : Measurable fun p : e.Sample × (Fin e.m → ℝ) => markV (e.state p.1 A p.2) j i := by
    unfold markV wQ wAlpha; exact measurable_const.mul ((sce_t_W_meas e A j i).div
      ((sce_t_alpha_meas e A j).mul (sce_t_alpha_meas e A i)))
  have hPhi : Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      markPhi (e.state p.1 A p.2) (e.absorb p.1 A) ℓ i := by
    unfold markPhi
    exact (measurable_const.mul (Complex.measurable_im.comp (sce_t_markG_meas e A i))).mul
      (sce_t_markF_meas e A ℓ i).norm
  refine Measurable.ite (measurableSet_le (hV.mul hPhi) measurable_const) ?_ measurable_const
  unfold markM
  exact ((measurable_const.mul ((sce_t_markF_meas e A ℓ i).norm.pow_const 2)).mul
    (sce_t_W_meas e A j i)).div (sce_t_alpha_meas e A j)

private theorem sce_kappa_meas (ℓ : ℝ) (A : Finset (Fin e.m)) (j l : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      scoreErrors_cf (e.state p.1 A p.2) (e.absorb p.1 A) ℓ (copyOmega e.τ (e.closed A)) j *
        scatW (e.state p.1 A p.2) j l :=
  (sce_cf_meas e ℓ A j).mul (sce_t_W_meas e A j l)

end SceCoefMeas

section SceNodeHR

variable (e : Experiment)

private theorem sce_good_ae (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ ω.1.2 x := by
  have := sce_x_law_finite e
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  unfold Experiment.gridLaw
  exact (Measure.quasiMeasurePreserving_fst (μ := e.law)
    (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae (sce_x_law_good e)

/-- The centre average of `𝓗 + 𝓡` at the Hilbert test is bounded by the sample means. -/
private theorem sce_node_HHRR (hν : IsProbabilityMeasure e.shift) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) {n : ℕ}
    (hR1 : (1 : ℝ) ≤ 2 ^ n) (hRN : (2 : ℝ) ^ n ≤ e.N) {ng : ℕ} (gr : GridNodes ng)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (k : ℕ) :
    e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y fun X =>
        markHH (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ X +
        markRR (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e.τ (e.nodeA ω k)) X) ≤
      ((e.N : ℝ) ^ 2)⁻¹ * (e.mean (transfer_HH e ℓ) (clockTime gr k) +
        e.mean (transfer_RR e ℓ) (clockTime gr k)) := by
  have := sce_x_law_finite e
  have := sce_gridLaw_finite e hν gr
  set μ := e.gridLaw hν gr with hμ
  set κ : Site e.N → Site e.N → e.GridΩ ng → ℝ := fun j l ω =>
    scoreErrors_cf (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ (copyOmega e.τ (e.nodeA ω k)) j *
      scatW (e.nodeS ω k) j l with hκ
  have hH : ∀ y (ω : e.GridΩ ng), testAt e.N n g y (fun X =>
        markHH (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ X +
        markRR (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e.τ (e.nodeA ω k)) X) =
      testAt e.N n g y (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2) := by
    intro y ω
    unfold testAt
    simp_rw [sce_HHRR_coef]
    rfl
  have hF : ∀ ω : e.GridΩ ng, ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 =
      transfer_HH e ℓ ω.1 (clockRung ω.2 k) (clockY ω.2 k) +
      transfer_RR e ℓ ω.1 (clockRung ω.2 k) (clockY ω.2 k) := fun ω =>
    (sce_HHRR_coef _ _ ℓ _ (siteVec e.N)).symm
  have h0 : ∀ j l ω, 0 ≤ κ j l ω := fun j l ω =>
    mul_nonneg (sce_cf_nonneg _ _ ℓ (fun i => (sce_t_omega_bounds hτ0 hτ1 _ i).1) j)
      (sq_nonneg _)
  have hm : ∀ j l, AEStronglyMeasurable (κ j l) μ := fun j l =>
    (sce_g_grid_meas e (G := fun w A y => scoreErrors_cf (e.state w A y) (e.absorb w A) ℓ
      (copyOmega e.τ (e.closed A)) j * scatW (e.state w A y) j l)
      (fun A => sce_kappa_meas e ℓ A j l) k).aestronglyMeasurable
  set B₁ := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) with hB₁
  have hHb := sce_t_HH_bd e hτ0 hτ1 hℓ
  have hRb := sce_t_RR_bd e hτ0 hτ1 hℓ
  have hB : ∀ᵐ ω ∂μ, ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 ≤ B₁ + B₁ := by
    filter_upwards [sce_good_ae e hν gr] with ω hω
    rw [hF]
    exact add_le_add (le_of_abs_le (hHb ω.1 hω _ _)) (le_of_abs_le (hRb ω.1 hω _ _))
  unfold Experiment.cAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hind : ∀ y, (fun ω => (𝒜 y).indicator (fun ω => testAt e.N n g y (fun X =>
        markHH (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ X +
        markRR (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e.τ (e.nodeA ω k)) X)) ω) =
      fun ω => (𝒜 y).indicator (fun ω => testAt e.N n g y
        (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2)) ω := fun y => by
    funext ω; simp only [hH]
  simp_rw [hind]
  refine (sce_avg_dom hg hR1 hRN μ κ h0 hm hB 𝒜).trans (le_of_eq ?_)
  simp_rw [hF]
  have hI1 := sce_node_integral e hν gr k (transfer_HH e ℓ) (sce_t_HH_meas e ℓ) hHb
  have hI2 := sce_node_integral e hν gr k (transfer_RR e ℓ) (sce_t_RR_meas e ℓ) hRb
  rw [integral_add hI1.1 hI2.1, hI1.2, hI2.2]

end SceNodeHR

section SceHstep

variable (e : Experiment)

/-- Under (41.9) at accuracy `ε`: `𝖤𝓗(s) ≤ (1 + 1/ξ) ε 𝖤d(s)` and `ε 𝖤d(s) ≥ 0` on `[0, T]`. -/
private theorem sce_hstep [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hA : 0 < shiftCut e.M) {ξ κc q ε T : ℝ} (hξ0 : 0 < ξ) (hq : 0 < q)
    (hinc : IncidentHyp e κc q ε T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    e.mean (transfer_HH e (ξ * shiftCut e.M)) s ≤
      (1 + 1 / ξ) * (ε * e.mean (fun w A y => transEnergy (e.state w A y)) s) ∧
    0 ≤ ε * e.mean (fun w A y => transEnergy (e.state w A y)) s := by
  have hlaw := sce_x_law_finite e
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  set ℓ := ξ * shiftCut e.M with hℓdef
  have hℓ : 0 ≤ ℓ := (mul_pos hξ0 hA).le
  set Dw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    transEnergy (e.state w A y) with hDw
  set Fw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
      siteEnergy (e.state w A y) i with hFw
  set B₁ := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
  set B₂ := (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
    (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by have := mul_pos hβ hτ0; positivity
  have hHm := fun A => sce_t_HH_meas e ℓ A
  have hDm := fun A => sce_x_trans_meas e A
  have hFm := fun A => sce_x_F_meas e A κc q
  have hHb := sce_t_HH_bd e hτ0 hτ1 hℓ
  have hDb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Dw w A y| ≤ B₁ := by
    intro w hw A y; obtain ⟨k0, k1⟩ := sce_x_trans_le e hτ0.le hτ1.le hw A y
    exact abs_le.2 ⟨by linarith, k1⟩
  have hF0 : ∀ w A y, 0 ≤ Fw w A y := fun w A y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num)) (sce_x_site_nonneg _ i)
  have hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Fw w A y| ≤ B₂ := by
    intro w hw A y; rw [abs_of_nonneg (hF0 w A y)]; exact sce_x_F_le e hncp hτ0 hτ1 hw A y κc q
  have hF := hinc.2 s hs
  have hFn : 0 ≤ e.mean Fw s := sce_t_mean_nonneg e hF0 hs.1
  have hfn : 0 ≤ e.mean Dw s := sce_t_mean_nonneg e (fun w A y =>
    Finset.sum_nonneg fun i _ => sce_x_site_nonneg _ i) hs.1
  have hle := sce_t_mean_le e (G₁ := transfer_HH e ℓ) (G₂ := Fw) (G₃ := Dw) hHm hFm hDm
    (B := B₁ + B₂) (k := max ε 0 / ξ)
    (fun w hw A y => (hHb w hw A y).trans (by linarith))
    (fun w hw A y => (hFb w hw A y).trans (by linarith))
    (fun w hw A y => (hDb w hw A y).trans (by linarith))
    (fun w hw A y => sce_t_HH_le_F e hτ0 hτ1 hξ0 hA hq hinc.1 w hw A y) hs.1
  have hεf : 0 ≤ ε * e.mean Dw s := hFn.trans hF
  refine ⟨?_, hεf⟩
  rcases le_or_gt 0 ε with hε | hε
  · rw [max_eq_left hε] at hle
    calc e.mean (transfer_HH e ℓ) s ≤ ε * e.mean Dw s + ε / ξ * e.mean Dw s := by linarith
      _ = (1 + 1 / ξ) * (ε * e.mean Dw s) := by field_simp
  · rw [max_eq_right hε.le, zero_div, zero_mul, add_zero] at hle
    have h0 : ε * e.mean Dw s = 0 :=
      le_antisymm (by nlinarith) hεf
    rw [h0, mul_zero]; linarith

end SceHstep

section SceRiemann

/-- A left Riemann sum of a continuous function on a fine grid exceeds the integral by at most
`η t_j`. -/
private theorem sce_riemann {f : ℝ → ℝ} (hf : Continuous f) {T η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → ∀ j ≤ ng,
      ∑ k ∈ Finset.range j, clockStep gr k * f (clockTime gr k) ≤
        (∫ s in (0 : ℝ)..clockTime gr j, f s) + η * clockTime gr j := by
  have hK : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc η hη
  refine ⟨δ / 2, half_pos hδ, fun ng gr hfit j hj => ?_⟩
  have hT : clockTime gr ng = T := hfit.2
  have hmono := sce_g_time_mono gr
  have ht0 := sce_g_time_nonneg gr
  have hcl : ∀ k, k ≤ ng → clockTime gr k ∈ Set.Icc (0 : ℝ) T := fun k hk =>
    ⟨ht0 k, hT ▸ hmono hk⟩
  have hII : ∀ a b : ℕ, IntervalIntegrable f volume (clockTime gr a) (clockTime gr b) :=
    fun a b => hf.intervalIntegrable _ _
  have hstep : ∀ k < j, clockStep gr k * f (clockTime gr k) ≤
      (∫ s in clockTime gr k..clockTime gr (k + 1), f s) + η * clockStep gr k := by
    intro k hk
    have hkn : k < ng := lt_of_lt_of_le hk hj
    have hh : clockStep gr k ≤ δ / 2 := hfit.1 k hkn
    have hle : clockTime gr k ≤ clockTime gr (k + 1) := hmono (Nat.le_succ k)
    have hint : ∫ s in clockTime gr k..clockTime gr (k + 1), f (clockTime gr k) =
        clockStep gr k * f (clockTime gr k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; rfl
    rw [← hint]
    have hint2 : ∫ s in clockTime gr k..clockTime gr (k + 1), (f s + η) =
        (∫ s in clockTime gr k..clockTime gr (k + 1), f s) + η * clockStep gr k := by
      rw [intervalIntegral.integral_add (hII k (k + 1)) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold clockStep; ring
    rw [← hint2]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      ((hII k (k + 1)).add intervalIntegrable_const) fun s hs => ?_
    have h1 := hcl k hkn.le
    have h2 := hcl (k + 1) hkn
    have hs' : s ∈ Set.Icc (0 : ℝ) T := ⟨(ht0 k).trans hs.1, hs.2.trans h2.2⟩
    have hd : dist (clockTime gr k) s < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
      have : s - clockTime gr k ≤ clockStep gr k := by
        have := hs.2; unfold clockStep; linarith
      linarith
    have := hδf _ h1 _ hs' hd
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    linarith
  calc ∑ k ∈ Finset.range j, clockStep gr k * f (clockTime gr k)
      ≤ ∑ k ∈ Finset.range j, ((∫ s in clockTime gr k..clockTime gr (k + 1), f s) +
          η * clockStep gr k) := Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.1 hk)
    _ = (∫ s in clockTime gr 0..clockTime gr j, f s) + η * clockTime gr j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hII k (k + 1))]
        have h0 : clockTime gr 0 = 0 := by
          simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
        have := sce_g_sum_step gr (Nat.zero_le j)
        rw [← Finset.range_eq_Ico, h0, sub_zero] at this
        rw [this]
    _ = _ := by
        have h0 : clockTime gr 0 = 0 := by
          simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
        rw [h0]

end SceRiemann

section SceFirst

variable (e : Experiment)

private theorem sce_mean_cont [IsProbabilityMeasure e.shift]
    (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ)
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G w A y| ≤ B) : Continuous (e.mean G) := by
  have : e.mean G = clockMix (fun _ => e.shift) (fun A y => ∫ w, G w A y ∂e.law) :=
    funext (sce_x_mean_eq e G hm hb)
  rw [this]
  exact sce_t_clockMix_cont _ _

private theorem sce_trans_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (w : e.Sample) (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |transEnergy (e.state w A y)| ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  obtain ⟨k0, k1⟩ := sce_x_trans_le e hτ0.le hτ1.le hw A y
  exact abs_le.2 ⟨by linarith, k1⟩

private theorem sce_mean_d_cont [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) :
    Continuous (e.mean fun w A y => transEnergy (e.state w A y)) :=
  sce_mean_cont e _ (sce_x_trans_meas e) (sce_trans_bd e hτ0 hτ1)

private theorem sce_energy_nonneg [IsProbabilityMeasure e.shift] {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ e.energy s :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sce_t_mean_nonneg e (fun w A y =>
    Finset.sum_nonneg fun i _ => sce_x_site_nonneg _ i) hs)

/-- `ε 𝔣 ≥ 0` and `ε f̄(s) ≤ ε 𝔣` on `[0, T]` under (41.9). -/
private theorem sce_eps_fsup [IsProbabilityMeasure e.shift] (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hA : 0 < shiftCut e.M) {ξ κc q ε T : ℝ} (hξ : 0 < ξ)
    (hq : 0 < q) (hinc : IncidentHyp e κc q ε T) (hT : 0 ≤ T) :
    0 ≤ ε * e.fsup T ∧ ∀ s ∈ Set.Icc 0 T, ε * e.energy s ≤ ε * e.fsup T := by
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  by_cases hε : 0 ≤ ε
  · have hg := energy_growth e he hncp hτ0 hτ1 hε hinc
    have hbdd : BddAbove (e.energy '' Set.Icc 0 T) := by
      refine ⟨Real.exp (4 * ε * T) * e.energy 0, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      refine (hg s hs).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
        (sce_energy_nonneg e le_rfl))
      have := hs.2
      nlinarith
    have hle : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := fun s hs =>
      le_csSup hbdd (Set.mem_image_of_mem _ hs)
    exact ⟨mul_nonneg hε ((sce_energy_nonneg e le_rfl).trans (hle 0 h0T)),
      fun s hs => mul_le_mul_of_nonneg_left (hle s hs) hε⟩
  · push Not at hε
    have hz : ∀ s ∈ Set.Icc (0 : ℝ) T, e.energy s = 0 := by
      intro s hs
      have h1 := (sce_hstep e hncp hτ0 hτ1 hA hξ hq hinc hs).2
      have h2 : 0 ≤ e.mean (fun w A y => transEnergy (e.state w A y)) s :=
        sce_t_mean_nonneg e (fun w A y => Finset.sum_nonneg fun i _ => sce_x_site_nonneg _ i)
          hs.1
      have h3 : e.mean (fun w A y => transEnergy (e.state w A y)) s = 0 := by
        nlinarith
      unfold Experiment.energy; rw [h3, mul_zero]
    have himg : e.energy '' Set.Icc 0 T = {0} := by
      ext x
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact hz s hs
      · rintro rfl; exact ⟨0, h0T, hz 0 h0T⟩
    have hf : e.fsup T = 0 := by
      unfold Experiment.fsup; rw [himg, csSup_singleton]
    refine ⟨by rw [hf, mul_zero], fun s hs => ?_⟩
    rw [hz s hs, hf]

end SceFirst

section SceFirstMain

/-- The first bound of (42.17): `𝓗 + 𝓡` at the Hilbert test integrated over the grid. -/
private theorem sce_first_bound (e : Experiment) (hν : IsProbabilityMeasure e.shift)
    (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hA : 0 < shiftCut e.M) {ξ : ℝ} (hξ : 0 < ξ) {κc q ε T : ℝ} (hT : 0 < T) (hq : 0 < q)
    (hinc : IncidentHyp e κc q ε T) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hRR : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫ s in (0 : ℝ)..t, e.mean (transfer_RR e (ξ * shiftCut e.M)) s ≤
        Cw * ε * (e.mean (fun w A y => transEnergy (e.state w A y)) t +
          ∫ s in (0 : ℝ)..t, e.mean (fun w A y => transEnergy (e.state w A y)) s))
    {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T →
      ∀ (C₀ L : ℝ) (g : ℝ × ℝ → ℝ), TorusDensity e.N C₀ L g → ∀ n : ℕ, (2 : ℝ) ^ n ≤ e.N →
      ∀ 𝒜 : ℝ × ℝ → Set (e.GridΩ ng), ∀ j ≤ ng,
      e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y fun X =>
          markHH (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) (ξ * shiftCut e.M) X +
          markRR (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) (ξ * shiftCut e.M)
            (copyOmega e.τ (e.nodeA ω k)) X) j ≤
        ((1 + 1 / ξ) + Cw) * ε * (1 + T) * e.fsup T + η := by
  set ℓ := ξ * shiftCut e.M with hℓdef
  have hℓ : 0 ≤ ℓ := (mul_pos hξ hA).le
  set V : ℝ := (e.N : ℝ) ^ 2 with hVdef
  have hV : 0 < V := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  set fR := e.mean (transfer_RR e ℓ) with hfR
  set fD := e.mean (fun w A y => transEnergy (e.state w A y)) with hfD
  have hfRc : Continuous fR :=
    sce_mean_cont e _ (sce_t_RR_meas e ℓ) (sce_t_RR_bd e hτ0 hτ1 hℓ)
  have hfDc : Continuous fD := sce_mean_d_cont e hτ0 hτ1
  obtain ⟨h₀, hh₀, hRie⟩ := sce_riemann hfRc (T := T) (η := V * η / T) (by positivity)
  refine ⟨h₀, hh₀, fun ng gr hfit C₀ L g hg n hRN 𝒜 j hj => ?_⟩
  have hT' : clockTime gr ng = T := hfit.2
  have hmono := sce_g_time_mono gr
  have ht0 := sce_g_time_nonneg gr
  have hcl : ∀ k, k ≤ ng → clockTime gr k ∈ Set.Icc (0 : ℝ) T := fun k hk =>
    ⟨ht0 k, hT' ▸ hmono hk⟩
  have htj : clockTime gr j ≤ T := (hcl j hj).2
  obtain ⟨hεf0, hεf⟩ := sce_eps_fsup e he hncp hτ0 hτ1 hA hξ hq hinc hT.le
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  -- step 1: the node bound
  have hnode : ∀ k ∈ Finset.range j, clockStep gr k * e.cAvg hν gr 𝒜 (fun y ω =>
        testAt e.N n g y fun X =>
          markHH (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ X +
          markRR (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ
            (copyOmega e.τ (e.nodeA ω k)) X) ≤
      clockStep gr k * (V⁻¹ * (e.mean (transfer_HH e ℓ) (clockTime gr k) + fR (clockTime gr k))) :=
    fun k _ => mul_le_mul_of_nonneg_left
      (sce_node_HHRR e hν hτ0 hτ1 hℓ hg hR1 hRN gr 𝒜 k) (sce_g_step_nonneg gr k)
  unfold Experiment.cInt
  refine (Finset.sum_le_sum hnode).trans ?_
  -- the energy bound at the nodes
  have hDe : ∀ s, fD s = V * e.energy s := fun s => by
    unfold Experiment.energy; rw [← hfD, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  set K : ℝ := V * (ε * e.fsup T) with hK
  have hεD : ∀ s ∈ Set.Icc (0 : ℝ) T, ε * fD s ≤ K := fun s hs => by
    rw [hDe]
    calc ε * (V * e.energy s) = V * (ε * e.energy s) := by ring
      _ ≤ K := mul_le_mul_of_nonneg_left (hεf s hs) hV.le
  have hK0 : 0 ≤ K := mul_nonneg hV.le hεf0
  -- the `𝓗` part
  have hH : ∀ k ∈ Finset.range j, clockStep gr k * e.mean (transfer_HH e ℓ) (clockTime gr k) ≤
      clockStep gr k * ((1 + 1 / ξ) * K) := by
    intro k hk
    have hkn : k ≤ ng := (Finset.mem_range.1 hk).le.trans hj
    refine mul_le_mul_of_nonneg_left ?_ (sce_g_step_nonneg gr k)
    have := (sce_hstep e hncp hτ0 hτ1 hA hξ hq hinc (hcl k hkn)).1
    refine this.trans (mul_le_mul_of_nonneg_left (hεD _ (hcl k hkn)) (by positivity))
  have hsteps : ∑ k ∈ Finset.range j, clockStep gr k = clockTime gr j := by
    have := sce_g_sum_step gr (Nat.zero_le j)
    have h0 : clockTime gr 0 = 0 := by
      simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
    rw [← Finset.range_eq_Ico, h0, sub_zero] at this
    exact this
  have hHsum : ∑ k ∈ Finset.range j, clockStep gr k * e.mean (transfer_HH e ℓ) (clockTime gr k) ≤
      clockTime gr j * ((1 + 1 / ξ) * K) := by
    refine (Finset.sum_le_sum hH).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, hsteps]
  -- the `𝓡` part
  have hRsum := hRie ng gr hfit j hj
  have hRint := hRR (clockTime gr j) (hcl j hj)
  have hDint : ∫ s in (0 : ℝ)..clockTime gr j, ε * fD s ≤ clockTime gr j * K := by
    have h := intervalIntegral.integral_mono_on (ht0 j) ((hfDc.const_mul ε).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := (volume : Measure ℝ)) (c := K)) (fun s hs => hεD s ⟨hs.1, hs.2.trans htj⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h
  have hRint' : ∫ s in (0 : ℝ)..clockTime gr j, fR s ≤ Cw * (K + clockTime gr j * K) := by
    refine hRint.trans ?_
    have h1 : Cw * ε * (fD (clockTime gr j) + ∫ s in (0 : ℝ)..clockTime gr j, fD s) =
        Cw * (ε * fD (clockTime gr j) + ∫ s in (0 : ℝ)..clockTime gr j, ε * fD s) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (add_le_add (hεD _ (hcl j hj)) hDint) hCw
  -- combine
  have hηt : V * η / T * clockTime gr j ≤ V * η := by
    have : clockTime gr j / T ≤ 1 := (div_le_one hT).2 htj
    calc V * η / T * clockTime gr j = V * η * (clockTime gr j / T) := by ring
      _ ≤ V * η * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = V * η := mul_one _
  have hsplit : ∑ k ∈ Finset.range j, clockStep gr k *
        (V⁻¹ * (e.mean (transfer_HH e ℓ) (clockTime gr k) + fR (clockTime gr k))) =
      V⁻¹ * ((∑ k ∈ Finset.range j, clockStep gr k * e.mean (transfer_HH e ℓ) (clockTime gr k)) +
        ∑ k ∈ Finset.range j, clockStep gr k * fR (clockTime gr k)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit]
  have hVK : V⁻¹ * K = ε * e.fsup T := by
    rw [hK, inv_mul_cancel_left₀ hV.ne']
  have hεf' : 0 ≤ ε * e.fsup T := hεf0
  have hbound : V⁻¹ * (clockTime gr j * ((1 + 1 / ξ) * K) +
      ((Cw * (K + clockTime gr j * K)) + V * η / T * clockTime gr j)) ≤
      ((1 + 1 / ξ) + Cw) * ε * (1 + T) * e.fsup T + η := by
    have e1 : V⁻¹ * (clockTime gr j * ((1 + 1 / ξ) * K) +
        ((Cw * (K + clockTime gr j * K)) + V * η / T * clockTime gr j)) =
        clockTime gr j * ((1 + 1 / ξ) * (ε * e.fsup T)) +
          Cw * (ε * e.fsup T) * (1 + clockTime gr j) + V⁻¹ * (V * η / T * clockTime gr j) := by
      rw [hK]; field_simp; ring
    rw [e1]
    have e2 : V⁻¹ * (V * η / T * clockTime gr j) ≤ η := by
      have : V⁻¹ * (V * η / T * clockTime gr j) ≤ V⁻¹ * (V * η) :=
        mul_le_mul_of_nonneg_left hηt (inv_nonneg.2 hV.le)
      rwa [inv_mul_cancel_left₀ hV.ne'] at this
    have hξ' : 0 ≤ 1 + 1 / ξ := by positivity
    have e3 : clockTime gr j * ((1 + 1 / ξ) * (ε * e.fsup T)) ≤
        (1 + T) * ((1 + 1 / ξ) * (ε * e.fsup T)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hξ' hεf')
    have e4 : Cw * (ε * e.fsup T) * (1 + clockTime gr j) ≤ Cw * (ε * e.fsup T) * (1 + T) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCw hεf')
    nlinarith
  refine le_trans ?_ hbound
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV.le)
  linarith

end SceFirstMain

section SceLs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem sce_sum_swap {κ : Type*} [DecidableEq κ] (𝒜 : Finset κ) (P : κ → Prop)
    [DecidablePred P] (f : κ → κ → ℝ) :
    ∑ a ∈ 𝒜, ∑ b ∈ (𝒜.erase a).filter P, f a b =
      ∑ b ∈ 𝒜.filter P, ∑ a ∈ 𝒜.erase b, f a b := by
  refine Finset.sum_comm' fun a b => ?_
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

private theorem sce_sum_open (τ : ℝ) (A : Finset (ι × Fin ncp)) (g : ι → ℝ) :
    ∑ c ∈ activeCopies Finset.univ A, copyP τ A c.1 * g c.1 = ∑ i, copyOmega τ A i * g i := by
  rw [activeCopies, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  simp only [Finset.mem_univ, true_and, reduceCtorEq, false_and, exists_false, ite_false,
    zero_add, Option.some.injEq, exists_eq_left']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold copyOmega openCount
  ring

private theorem sce_active_mem {Mk : Finset ι} {A : Finset (ι × Fin ncp)} {u : CopyIdx ι ncp}
    (hu : u ∈ activeCopies Mk A) : ∃ i k, u = (i, some k) ∧ (i, k) ∉ A := by
  simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨-, k, hk, hA⟩ := hu
  exact ⟨u.1, k, Prod.ext rfl hk, hA⟩

private theorem sce_active_sub (Mk : Finset ι) (A : Finset (ι × Fin ncp)) :
    activeCopies Mk A ⊆ activeCopies Finset.univ A := by
  intro u hu
  simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.2

/-- The copy identities for two distinct active copies. -/
private theorem sce_pair_ids {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) (X : ι → F) {a b : CopyIdx ι ncp}
    (ha : a ∈ activeCopies Mk A) (hb : b ∈ activeCopies Mk A) (hab : a ≠ b) :
    cRowE (copyMatrix τ A S) (fun c => X c.1) b = copyP τ A b.1 * rowEn (scatW S) X b.1 ∧
    cAp (copyMatrix τ A S) b = copyP τ A b.1 * scatAlpha S b.1 * copyRho τ A S b.1 ∧
    ‖copyMatrix τ A S b a‖ ^ 2 = copyP τ A b.1 * copyP τ A a.1 * scatW S b.1 a.1 ∧
    7 / 8 ≤ copyRho τ A S b.1 ∧ copyRho τ A S b.1 ≤ 1 := by
  obtain ⟨j, k₂, rfl, h₂⟩ := sce_active_mem hb
  obtain ⟨i, k₁, rfl, h₁⟩ := sce_active_mem ha
  have h := copy_identities hS hsym hτ0 hτ1 hncp A X h₂ h₁ (Ne.symm hab) (hp j)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

end SceLs

section SceLs2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The weight of the copy `b` in `𝓛_*`: its partners `a` weighted by `θ_a P̂_ba`, for the
copies whose lower score is below one. -/
def scoreErrors_gam (𝒜 : Finset (CopyIdx ι ncp)) (Sh : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ)
    (θ θp : CopyIdx ι ncp → ℝ) (b : CopyIdx ι ncp) : ℝ :=
  if θp b < 1 then ∑ a ∈ 𝒜.erase b, θ a * cP Sh b a else 0

/-- The coefficient of the row energy `d_j` in `𝓛_*`. -/
def scoreErrors_cL (τ : ℝ) (A : Finset (ι × Fin ncp)) (𝒜 : Finset (CopyIdx ι ncp))
    (Sh : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) (θ θp : CopyIdx ι ncp → ℝ) (j : ι) : ℝ :=
  copyP τ A j * ∑ b ∈ 𝒜.filter (fun b => b.1 = j), scoreErrors_gam 𝒜 Sh θ θp b

/-- `𝓛_*` at the copy matrix of a unitary symmetric matrix is a sum of row energies of the
site matrix with nonnegative coefficients. -/
private theorem sce_Lstar_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) (θ θp : CopyIdx ι ncp → ℝ) (X : ι → F) :
    scoreLstar (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1) θ θp =
      ∑ j, scoreErrors_cL τ A (activeCopies Mk A) (copyMatrix τ A S) θ θp j *
        rowEn (scatW S) X j := by
  set 𝒜 := activeCopies Mk A with h𝒜
  have step1 : scoreLstar 𝒜 (copyMatrix τ A S) (fun c => X c.1) θ θp =
      ∑ a ∈ 𝒜, ∑ b ∈ (𝒜.erase a).filter (fun b => θp b < 1),
        θ a * cP (copyMatrix τ A S) b a * (copyP τ A b.1 * rowEn (scatW S) X b.1) := by
    unfold scoreLstar
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    obtain ⟨hba, hb𝒜⟩ := Finset.mem_erase.1 hb1
    rw [(sce_pair_ids hS hsym hτ0 hτ1 hncp A hp Mk X ha hb𝒜 (Ne.symm hba)).1]
  rw [step1, sce_sum_swap 𝒜 (fun b => θp b < 1)
    (fun a b => θ a * cP (copyMatrix τ A S) b a * (copyP τ A b.1 * rowEn (scatW S) X b.1))]
  have step2 : ∀ b ∈ 𝒜.filter (fun b => θp b < 1),
      ∑ a ∈ 𝒜.erase b, θ a * cP (copyMatrix τ A S) b a * (copyP τ A b.1 * rowEn (scatW S) X b.1) =
      scoreErrors_gam 𝒜 (copyMatrix τ A S) θ θp b * (copyP τ A b.1 * rowEn (scatW S) X b.1) := by
    intro b hb
    rw [scoreErrors_gam, if_pos (Finset.mem_filter.1 hb).2, Finset.sum_mul]
  rw [Finset.sum_congr rfl step2]
  have step3 : ∑ b ∈ 𝒜.filter (fun b => θp b < 1),
      scoreErrors_gam 𝒜 (copyMatrix τ A S) θ θp b * (copyP τ A b.1 * rowEn (scatW S) X b.1) =
      ∑ b ∈ 𝒜, scoreErrors_gam 𝒜 (copyMatrix τ A S) θ θp b *
        (copyP τ A b.1 * rowEn (scatW S) X b.1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rfl
    · rw [scoreErrors_gam, if_neg h, zero_mul]
  rw [step3, ← Finset.sum_fiberwise 𝒜 (fun b => b.1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold scoreErrors_cL
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbj : b.1 = j := (Finset.mem_filter.1 hb).2
  rw [hbj]
  ring

end SceLs2

section SceLs3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype ι] in
private theorem sce_copyP_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 < copyP τ A i := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn
  unfold copyP
  refine div_pos hβ ?_
  unfold copyT
  have := mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) (openCount A i))
  linarith

private theorem sce_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sce_cP_nonneg {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) (X : ι → F) {a b : CopyIdx ι ncp}
    (ha : a ∈ activeCopies Mk A) (hb : b ∈ activeCopies Mk A) (hab : a ≠ b) :
    0 ≤ cP (copyMatrix τ A S) b a := by
  obtain ⟨-, h2, -, h4, -⟩ := sce_pair_ids hS hsym hτ0 hτ1 hncp A hp Mk X ha hb hab
  unfold cP
  rw [h2]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sce_copyP_pos hτ0 hτ1 hncp A _).le
    (sce_alpha_nonneg S _)) (by linarith))

private theorem sce_cL_nonneg {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) (X : ι → F) {θ θp : CopyIdx ι ncp → ℝ}
    (hθ : ∀ c, 0 ≤ θ c) (j : ι) :
    0 ≤ scoreErrors_cL τ A (activeCopies Mk A) (copyMatrix τ A S) θ θp j := by
  unfold scoreErrors_cL
  refine mul_nonneg (sce_copyP_pos hτ0 hτ1 hncp A j).le (Finset.sum_nonneg fun b hb => ?_)
  unfold scoreErrors_gam
  split_ifs
  · exact Finset.sum_nonneg fun a ha => mul_nonneg (hθ a)
      (sce_cP_nonneg hS hsym hτ0 hτ1 hncp A hp Mk X (Finset.mem_erase.1 ha).2
        (Finset.mem_filter.1 hb).1 (Finset.mem_erase.1 ha).1)
  · exact le_rfl

/-- `𝓛_*` is at most `(8/7) ρ' Σ_i θ_i α_i` when every row with lower score below one has
`d_j ≤ ρ' α_j`. -/
private theorem sce_Lstar_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) (θ θp : ι → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (X : ι → F) {ρ' : ℝ} (hρ' : 0 ≤ ρ')
    (hrow : ∀ j, θp j < 1 → rowEn (scatW S) X j ≤ ρ' * scatAlpha S j) :
    scoreLstar (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1) (fun c => θ c.1)
        (fun c => θp c.1) ≤ 8 / 7 * ρ' * ∑ i, θ i * scatAlpha S i := by
  set 𝒜 := activeCopies Mk A with h𝒜
  have hp0 : ∀ i, 0 ≤ copyP τ A i := fun i => (sce_copyP_pos hτ0 hτ1 hncp A i).le
  have hW0 : ∀ i j, 0 ≤ scatW S i j := fun _ _ => sq_nonneg _
  set Q : CopyIdx ι ncp → CopyIdx ι ncp → ℝ := fun a b =>
    θ a.1 * (copyP τ A a.1 * (copyP τ A b.1 * scatW S b.1 a.1)) with hQ
  have hQ0 : ∀ a b, 0 ≤ Q a b := fun a b =>
    mul_nonneg (hθ _) (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) (hW0 _ _)))
  have hterm : ∀ a ∈ 𝒜, ∀ b ∈ (𝒜.erase a).filter (fun b => θp b.1 < 1),
      θ a.1 * cP (copyMatrix τ A S) b a * cRowE (copyMatrix τ A S) (fun c => X c.1) b ≤
        8 / 7 * ρ' * Q a b := by
    intro a ha b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    obtain ⟨hba, hb𝒜⟩ := Finset.mem_erase.1 hb1
    obtain ⟨h1, h2, h3, h4, h5⟩ := sce_pair_ids hS hsym hτ0 hτ1 hncp A hp Mk X ha hb𝒜
      (Ne.symm hba)
    have hrow' := hrow b.1 hb2
    have hpj := sce_copyP_pos hτ0 hτ1 hncp A b.1
    have hpi := hp0 a.1
    have hα := sce_alpha_nonneg S b.1
    unfold cP
    rw [h1, h2, h3]
    have hZ : 0 ≤ θ a.1 * copyP τ A a.1 * scatW S b.1 a.1 * copyP τ A b.1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (hθ _) hpi) (hW0 _ _)) hpj.le
    by_cases hα0 : scatAlpha S b.1 = 0
    · rw [hα0]
      simp only [mul_zero, zero_mul, div_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hρ') (hQ0 a b)
    · have hαp : 0 < scatAlpha S b.1 := lt_of_le_of_ne hα (Ne.symm hα0)
      have hρ0 : 0 < copyRho τ A S b.1 := by linarith
      have e1 : θ a.1 * (copyP τ A b.1 * copyP τ A a.1 * scatW S b.1 a.1 /
          (copyP τ A b.1 * scatAlpha S b.1 * copyRho τ A S b.1)) *
          (copyP τ A b.1 * rowEn (scatW S) X b.1) =
          (θ a.1 * copyP τ A a.1 * scatW S b.1 a.1 * copyP τ A b.1) *
            rowEn (scatW S) X b.1 / (scatAlpha S b.1 * copyRho τ A S b.1) := by
        field_simp
      rw [e1, div_le_iff₀ (mul_pos hαp hρ0)]
      have e2 : Q a b = θ a.1 * copyP τ A a.1 * scatW S b.1 a.1 * copyP τ A b.1 := by
        simp only [hQ]; ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left hrow' hZ
      nlinarith [mul_nonneg hZ hρ', mul_nonneg (mul_nonneg hZ hρ') hα,
        mul_nonneg (mul_nonneg (mul_nonneg hZ hρ') hα) (sub_nonneg.2 h4)]
  have hsub : ∀ a, (𝒜.erase a).filter (fun b => θp b.1 < 1) ⊆ activeCopies Finset.univ A :=
    fun a => (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans
      (sce_active_sub Mk A))
  have hω := sce_t_omega_bounds hτ0 hτ1 A
  calc scoreLstar 𝒜 (copyMatrix τ A S) (fun c => X c.1) (fun c => θ c.1) (fun c => θp c.1)
      ≤ ∑ a ∈ 𝒜, ∑ b ∈ (𝒜.erase a).filter (fun b => θp b.1 < 1), 8 / 7 * ρ' * Q a b :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
    _ ≤ ∑ a ∈ 𝒜, ∑ b ∈ activeCopies Finset.univ A, 8 / 7 * ρ' * Q a b :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg (hsub a)
          fun b _ _ => mul_nonneg (mul_nonneg (by norm_num) hρ') (hQ0 a b)
    _ = 8 / 7 * ρ' * ∑ a ∈ 𝒜, θ a.1 * copyP τ A a.1 *
          ∑ b ∈ activeCopies Finset.univ A, copyP τ A b.1 * scatW S b.1 a.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hQ]; ring
    _ ≤ 8 / 7 * ρ' * ∑ a ∈ 𝒜, θ a.1 * copyP τ A a.1 * scatAlpha S a.1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_)
          (mul_nonneg (by norm_num) hρ')
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hθ _) (hp0 _))
        rw [sce_sum_open τ A (fun j => scatW S j a.1)]
        have hsymW : ∀ j, scatW S j a.1 = scatW S a.1 j := fun j => by
          unfold scatW
          have := congrFun (congrFun hsym j) a.1
          rw [Matrix.transpose_apply] at this
          have h2 : (S - 1) j a.1 = (S - 1) a.1 j := by
            simp only [Matrix.sub_apply, Matrix.one_apply]
            rw [this]
            by_cases h : j = a.1
            · subst h; rfl
            · simp [h, Ne.symm h]
          rw [h2]
        simp only [hsymW]
        unfold scatAlpha
        exact Finset.sum_le_sum fun j _ => by
          have := (hω j).1; have := (hω j).2; have := hW0 a.1 j
          nlinarith
    _ ≤ 8 / 7 * ρ' * ∑ a ∈ activeCopies Finset.univ A,
          copyP τ A a.1 * (θ a.1 * scatAlpha S a.1) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hρ')
        refine (Finset.sum_le_sum_of_subset_of_nonneg (sce_active_sub Mk A) ?_).trans' ?_
        · intro a _ _
          exact mul_nonneg (hp0 _) (mul_nonneg (hθ _) (sce_alpha_nonneg S _))
        · refine le_of_eq (Finset.sum_congr rfl fun a _ => by ring)
    _ = 8 / 7 * ρ' * ∑ i, copyOmega τ A i * (θ i * scatAlpha S i) := by
        rw [sce_sum_open τ A (fun i => θ i * scatAlpha S i)]
    _ ≤ 8 / 7 * ρ' * ∑ i, θ i * scatAlpha S i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
          (mul_nonneg (by norm_num) hρ')
        have := mul_nonneg (hθ i) (sce_alpha_nonneg S i)
        have := (hω i).1; have := (hω i).2
        nlinarith

end SceLs3

section SceMeas

/-- A function of the set of marked sites, measurable for every value of the set, is
measurable. -/
private theorem sce_meas_mk {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (f : Finset ι → Ω → ℝ) (hf : ∀ Mk, Measurable (f Mk)) (m : Ω → ι → ℝ)
    (hm : ∀ x, Measurable fun ω => m ω x) :
    Measurable fun ω => f (Finset.univ.filter fun x => m ω x ≠ 0) ω := by
  classical
  have h : (fun ω => f (Finset.univ.filter fun x => m ω x ≠ 0) ω) = fun ω =>
      ∑ Mk : Finset ι, if (Finset.univ.filter fun x => m ω x ≠ 0) = Mk then f Mk ω else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (Finset.univ.filter fun x => m ω x ≠ 0) (fun Mk => f Mk ω)]
    simp
  rw [h]
  refine Finset.measurable_sum _ fun Mk _ => Measurable.ite ?_ (hf Mk) measurable_const
  have hs : {ω | (Finset.univ.filter fun x => m ω x ≠ 0) = Mk} =
      ⋂ x, {ω | m ω x ≠ 0 ↔ x ∈ Mk} := by
    ext ω; simp [Finset.ext_iff]
  rw [hs]
  refine MeasurableSet.iInter fun x => ?_
  have h0 : MeasurableSet {ω | m ω x = 0} := (hm x) (measurableSet_singleton 0)
  by_cases hx : x ∈ Mk
  · have e : {ω | m ω x ≠ 0 ↔ x ∈ Mk} = {ω | m ω x = 0}ᶜ := by ext ω; simp [hx]
    rw [e]; exact h0.compl
  · have e : {ω | m ω x ≠ 0 ↔ x ∈ Mk} = {ω | m ω x = 0} := by ext ω; simp [hx]
    rw [e]; exact h0

/-- Entries of the copy matrix of a measurable family of matrices are measurable. -/
private theorem sce_copy_meas {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ncp : ℕ} (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Ω → Matrix ι ι ℂ)
    (hS : ∀ x x', Measurable fun ω => S ω x x') (b a : CopyIdx ι ncp) :
    Measurable fun ω => copyMatrix τ A (S ω) b a := by
  simp only [copyMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.transpose_apply, Matrix.sub_apply]
  exact measurable_const.add (Finset.measurable_sum _ fun x _ =>
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((hS i x).sub measurable_const)).mul measurable_const)

/-- A function of the sample, the state at node `k` and an extra measurable parameter is
measurable on the grid space. -/
private theorem sce_g_grid_meas_z (e : Experiment) {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {G : Z → e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ A, Measurable fun p : Z × e.Sample × (Fin e.m → ℝ) => G p.1 p.2.1 A p.2.2) (k : ℕ)
    {z : e.GridΩ n → Z} (hz : Measurable z) :
    Measurable fun ω : e.GridΩ n => G (z ω) ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have hsum : (fun ω : e.GridΩ n => G (z ω) ω.1 (clockRung ω.2 k) (clockY ω.2 k)) =
      fun ω => ∑ A : Finset (Fin e.m),
        if clockRung ω.2 k = A then G (z ω) ω.1 A (clockY ω.2 k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω.2 k) fun A => G (z ω) ω.1 A (clockY ω.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (sce_g_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (hz.prodMk (measurable_fst.prodMk
    (hY.comp measurable_snd)))) measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (sce_g_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The last index `≤ k` satisfying a measurable family of predicates is measurable. -/
private theorem sce_meas_findGreatest {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → Prop}
    [∀ ω, DecidablePred fun k => P k ω] (hP : ∀ k, MeasurableSet {ω | P k ω}) (k : ℕ) :
    Measurable fun ω => Nat.findGreatest (fun k' => P k' ω) k := by
  induction k with
  | zero => simpa only [Nat.findGreatest_zero] using measurable_const
  | succ k ih =>
    simp only [Nat.findGreatest_succ]
    exact Measurable.ite (hP (k + 1)) measurable_const ih

end SceMeas

section SceScore

variable (e : Experiment)

private theorem sce_physE_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.physE (e.state p.1 A p.2) i := by
  unfold Experiment.physE
  exact (sce_t_rowEn_meas e A i).div (sce_t_alpha_meas e A i)

/-- The score at a node is measurable on the grid space. -/
private theorem sce_score_meas {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ) (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.gridScore gr C₅ r ω k i := by
  have hphys : ∀ k', Measurable fun ω : e.GridΩ ng => e.physE (e.nodeS ω k') i := fun k' =>
    sce_g_grid_meas e (G := fun w A y => e.physE (e.state w A y) i)
      (fun A => sce_physE_meas e A i) k'
  have hP : ∀ k', MeasurableSet
      {ω : e.GridΩ ng | r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} := fun k' =>
    measurableSet_le measurable_const (hphys k')
  unfold Experiment.gridScore
  refine Measurable.ite ?_ ?_ measurable_const
  · have h : {ω : e.GridΩ ng | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} =
        ⋃ k', ⋃ (_ : k' ≤ k),
          {ω : e.GridΩ ng | r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} := by
      ext ω; simp
    rw [h]
    exact MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun _ => hP k'
  · have hfg := sce_meas_findGreatest
      (P := fun k' ω => r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i) hP k
    exact (measurable_from_top
      (f := fun m : ℕ => Real.exp (-(C₅ * (clockTime gr k - clockTime gr m))))).comp hfg

end SceScore

section SceKap

variable (e : Experiment)

/-- The weights `κ_jl` at node `k` such that `𝓛_*(X) = Σ_jl κ_jl |X_j − X_l|²`. -/
def scoreErrors_kap {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r r' : ℝ → ℝ) (k : ℕ) (ω : e.GridΩ ng)
    (j l : Site e.N) : ℝ :=
  max 0 (scoreErrors_cL e.τ (e.nodeA ω k)
      (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
      (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
      (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1) j) *
    scatW (e.nodeS ω k) j l

/-- For a fixed set of marks, the weight is a measurable function of the scores and the
state. -/
private theorem sce_kap_key (A : Finset (Fin e.m)) (j l : Site e.N) (Mk : Finset (Site e.N)) :
    Measurable fun p : ((Site e.N → ℝ) × (Site e.N → ℝ)) × e.Sample × (Fin e.m → ℝ) =>
      max 0 (scoreErrors_cL e.τ (e.closed A) (activeCopies Mk (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2)) (fun c => p.1.1 c.1)
        (fun c => p.1.2 c.1) j) * scatW (e.state p.2.1 A p.2.2) j l := by
  have hS : ∀ x x', Measurable fun p : ((Site e.N → ℝ) × (Site e.N → ℝ)) × e.Sample ×
      (Fin e.m → ℝ) => e.state p.2.1 A p.2.2 x x' := fun x x' =>
    (sce_x_state_meas e A x x').comp measurable_snd
  have hcopy := fun b a => sce_copy_meas e.τ (e.closed A) (fun p : ((Site e.N → ℝ) ×
    (Site e.N → ℝ)) × e.Sample × (Fin e.m → ℝ) => e.state p.2.1 A p.2.2) hS b a
  have hcP : ∀ b a, Measurable fun p : ((Site e.N → ℝ) × (Site e.N → ℝ)) × e.Sample ×
      (Fin e.m → ℝ) => cP (copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2)) b a := by
    intro b a
    unfold cP cAp
    exact ((hcopy b a).norm.pow_const 2).div
      (measurable_const.sub ((hcopy b b).norm.pow_const 2))
  refine (Measurable.max measurable_const ?_).mul ((sce_t_W_meas e A j l).comp measurable_snd)
  unfold scoreErrors_cL
  refine measurable_const.mul (Finset.measurable_sum _ fun b _ => ?_)
  unfold scoreErrors_gam
  refine Measurable.ite (measurableSet_lt ((measurable_pi_apply b.1).comp
    (measurable_snd.comp measurable_fst)) measurable_const) ?_ measurable_const
  exact Finset.measurable_sum _ fun a _ =>
    ((measurable_pi_apply a.1).comp (measurable_fst.comp measurable_fst)).mul (hcP b a)

/-- The weight is measurable in the scores, the sample and the state, for every set of
closed copies. -/
private theorem sce_kap_state (A : Finset (Fin e.m)) (j l : Site e.N) :
    Measurable fun p : ((Site e.N → ℝ) × (Site e.N → ℝ)) × e.Sample × (Fin e.m → ℝ) =>
      max 0 (scoreErrors_cL e.τ (e.closed A)
        (activeCopies (Finset.univ.filter fun x => p.2.1.2 x ≠ 0) (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2)) (fun c => p.1.1 c.1)
        (fun c => p.1.2 c.1) j) * scatW (e.state p.2.1 A p.2.2) j l := by
  have hm : ∀ x, Measurable fun p : ((Site e.N → ℝ) × (Site e.N → ℝ)) × e.Sample ×
      (Fin e.m → ℝ) => p.2.1.2 x := fun x => (measurable_pi_apply x).comp
    (measurable_snd.comp (measurable_fst.comp measurable_snd))
  exact sce_meas_mk (fun Mk (p : ((Site e.N → ℝ) × (Site e.N → ℝ)) × e.Sample ×
      (Fin e.m → ℝ)) => max 0 (scoreErrors_cL e.τ (e.closed A) (activeCopies Mk (e.closed A))
    (copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2)) (fun c => p.1.1 c.1)
    (fun c => p.1.2 c.1) j) * scatW (e.state p.2.1 A p.2.2) j l)
    (sce_kap_key e A j l) (fun p => p.2.1.2) hm

private theorem sce_kap_meas {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r r' : ℝ → ℝ) (k : ℕ)
    (j l : Site e.N) : Measurable fun ω : e.GridΩ ng => scoreErrors_kap e gr C₅ r r' k ω j l := by
  have hz : Measurable fun ω : e.GridΩ ng =>
      (((fun i => e.gridScore gr C₅ r ω k i), (fun i => e.gridScore gr C₅ r' ω k i)) :
        (Site e.N → ℝ) × (Site e.N → ℝ)) :=
    (measurable_pi_iff.2 fun i => sce_score_meas e gr C₅ r k i).prodMk
      (measurable_pi_iff.2 fun i => sce_score_meas e gr C₅ r' k i)
  have h := sce_g_grid_meas_z e (G := fun z w A y => max 0 (scoreErrors_cL e.τ (e.closed A)
    (activeCopies (Finset.univ.filter fun x => w.2 x ≠ 0) (e.closed A))
    (copyMatrix e.τ (e.closed A) (e.state w A y)) (fun c => z.1 c.1) (fun c => z.2 c.1) j) *
      scatW (e.state w A y) j l) (fun A => sce_kap_state e A j l) k hz
  exact h

end SceKap

section SceNodeBasic

variable (e : Experiment)

/-- The state of a sample with nonnegative strengths is unitary and symmetric. -/
private theorem sce_state_good (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y ∈ unitaryGroup (Site e.N) ℂ ∧ (e.state w A y)ᵀ = e.state w A y := by
  refine ⟨?_, ?_⟩
  · by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
        (e.absorb w A) e.cc.E 0).det
    · exact sce_x_state_unitary e hτ0 hτ1 hw A y hinv
    · rw [sce_x_state_eq, sce_x_scat_singular _ _ _ hinv]; exact one_mem _
  · rw [sce_x_state_eq]; exact scatMatrix_transpose (physHam_symm _ _ _ _) _ _ _

/-- `α_i ≤ 4` for a unitary matrix. -/
private theorem sce_alpha_le {S : Matrix (Site e.N) (Site e.N) ℂ} (hS : S ∈ unitaryGroup (Site e.N) ℂ)
    (i : Site e.N) : scatAlpha S i ≤ 4 := by
  rw [scatAlpha_eq hS]
  have h1 := sce_x_diag_le hS i
  have h2 : ‖(S - 1) i i‖ ≤ 2 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h3 := abs_re_le_norm ((S - 1) i i)
  have h4 := neg_abs_le (((S - 1) i i).re)
  linarith

/-- `d_i = e_i α_i`. -/
private theorem sce_rowEn_eq (S : Matrix (Site e.N) (Site e.N) ℂ) (i : Site e.N) :
    rowEn (scatW S) (siteVec e.N) i = e.physE S i * scatAlpha S i := by
  unfold Experiment.physE
  by_cases h : scatAlpha S i = 0
  · have hz : ∀ l, scatW S i l = 0 := fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h l (Finset.mem_univ _)
    simp [rowEn, hz, h]
  · field_simp

/-- `e_i ≤ 8N²/π²`. -/
private theorem sce_physE_le (S : Matrix (Site e.N) (Site e.N) ℂ) (i : Site e.N) :
    e.physE S i ≤ 8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 := by
  unfold Experiment.physE
  by_cases h : scatAlpha S i = 0
  · rw [h, div_zero]; positivity
  · have hα : 0 < scatAlpha S i := lt_of_le_of_ne (sce_alpha_nonneg S i) (Ne.symm h)
    rw [div_le_iff₀ hα]
    unfold rowEn scatAlpha
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [sce_t_siteVec_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (chordSq_le_diam i l) (sq_nonneg _)

variable {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ)

private theorem sce_score_nonneg (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N) :
    0 ≤ e.gridScore gr C₅ r ω k i := by
  unfold Experiment.gridScore
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem sce_score_le_one (hC₅ : 0 ≤ C₅) (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N) :
    e.gridScore gr C₅ r ω k i ≤ 1 := by
  unfold Experiment.gridScore
  split_ifs
  · rw [Real.exp_le_one_iff, neg_nonpos]
    refine mul_nonneg hC₅ (sub_nonneg.2 (sce_g_time_mono gr ?_))
    exact Nat.findGreatest_le k
  · exact zero_le_one

private theorem sce_score_eq_zero (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N)
    (h : ¬∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i) :
    e.gridScore gr C₅ r ω k i = 0 := by
  unfold Experiment.gridScore
  rw [ite_eq_right h]

private theorem sce_score_lt_one (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N)
    (h : e.gridScore gr C₅ r ω k i < 1) :
    e.physE (e.nodeS ω k) i < r (clockTime gr k) ^ 2 := by
  by_contra hk
  rw [not_lt] at hk
  have h1 : e.gridScore gr C₅ r ω k i = 1 := by
    unfold Experiment.gridScore
    rw [ite_eq_left ⟨k, le_rfl, hk⟩, Nat.findGreatest_eq hk]
    simp
  linarith

end SceNodeBasic

section SceNodeL

variable (e : Experiment)

/-- `𝓛_*` at a good sample is the weighted chord sum with the weights `κ`. -/
private theorem sce_Lstar_kap (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32) {ng : ℕ}
    (gr : GridNodes ng) (C₅ : ℝ) (r r' : ℝ → ℝ) (k : ℕ) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Site e.N → F) :
    scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
        (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun c => X c.1)
        (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1) =
      ∑ j, ∑ l, scoreErrors_kap e gr C₅ r r' k ω j l * ‖X j - X l‖ ^ 2 := by
  obtain ⟨hS, hsym⟩ : e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ ∧
      (e.nodeS ω k)ᵀ = e.nodeS ω k :=
    sce_state_good e hτ0.le hτ1.le hω (clockRung ω.2 k) (clockY ω.2 k)
  refine (sce_Lstar_eq hS hsym hτ0 hτ1 hncp (e.nodeA ω k) (hp _) _ _ _ X).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rowEn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold scoreErrors_kap
  rw [max_eq_right (sce_cL_nonneg hS hsym hτ0 hτ1 hncp (e.nodeA ω k) (hp _) _ X
    (fun c => sce_score_nonneg e gr C₅ r ω k c.1) j)]
  ring

/-- The weighted chord sum `Σ_jl κ_jl |X_j − X_l|²` at the physical chord data is at most
`(8/7) r'(s_k)² Σ_i θ_i α_i`: at a site with lower score below one the row energy is at most
`r'(s_k)² α_j`. -/
private theorem sce_kap_siteVec (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32) {ng : ℕ}
    (gr : GridNodes ng) (C₅ : ℝ) (r r' : ℝ → ℝ) (k : ℕ) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) :
    ∑ j, ∑ l, scoreErrors_kap e gr C₅ r r' k ω j l * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 ≤
      8 / 7 * r' (clockTime gr k) ^ 2 *
        ∑ i, e.gridScore gr C₅ r ω k i * scatAlpha (e.nodeS ω k) i := by
  obtain ⟨hS, hsym⟩ : e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ ∧
      (e.nodeS ω k)ᵀ = e.nodeS ω k :=
    sce_state_good e hτ0.le hτ1.le hω (clockRung ω.2 k) (clockY ω.2 k)
  rw [← sce_Lstar_kap e hτ0 hτ1 hncp hp gr C₅ r r' k ω hω (siteVec e.N)]
  refine sce_Lstar_le hS hsym hτ0 hτ1 hncp (e.nodeA ω k) (hp _) _
    (fun i => e.gridScore gr C₅ r ω k i) (fun i => e.gridScore gr C₅ r' ω k i)
    (fun i => sce_score_nonneg e gr C₅ r ω k i) _ (sq_nonneg _) ?_
  intro j hj
  have h1 := sce_score_lt_one e gr C₅ r' ω k j hj
  rw [sce_rowEn_eq]
  exact mul_le_mul_of_nonneg_right h1.le (sce_alpha_nonneg _ _)


private theorem sce_alpha_node_meas {ng : ℕ} (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => scatAlpha (e.nodeS ω k) i :=
  sce_g_grid_meas e (G := fun w A y => scatAlpha (e.state w A y) i)
    (fun A => sce_t_alpha_meas e A i) k

/-- The centre average of `𝓛_*` at the Hilbert test at node `k` is at most
`(8/7)(C_a 𝔣 (r'(s_k)/r(s_k))² + B η₁)`, given the aperture bound
`V⁻¹ E Σ_i θ_i α_i ≤ C_a 𝔣/r(s_k)² + η₁` and the cutoff `r(s_k)² ≤ B` whenever a score is
nonzero. -/
private theorem sce_node_L (hν : IsProbabilityMeasure e.shift) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32)
    {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) {n : ℕ}
    (hR1 : (1 : ℝ) ≤ 2 ^ n) (hRN : (2 : ℝ) ^ n ≤ e.N) {ng : ℕ} (gr : GridNodes ng)
    {C₅ : ℝ} (hC₅ : 0 ≤ C₅) {r r' : ℝ → ℝ} (hr' : ∀ s, 0 < r' s ∧ r' s ≤ r s)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (k : ℕ) {B Ca fs η₁ : ℝ} (hB : 0 ≤ B) (hCa : 0 ≤ Ca)
    (hfs : 0 ≤ fs) (hη₁ : 0 ≤ η₁)
    (hvis : ∀ (ω : e.GridΩ ng) (i : Site e.N),
      (∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i) →
        r (clockTime gr k) ^ 2 ≤ B)
    (hap : ((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, ∑ i, e.gridScore gr C₅ r ω k i *
        scatAlpha (e.nodeS ω k) i ∂e.gridLaw hν gr ≤
      Ca * fs / r (clockTime gr k) ^ 2 + η₁) :
    e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
          (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun c => X c.1)
          (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1)) ≤
      8 / 7 * (Ca * fs * (r' (clockTime gr k) / r (clockTime gr k)) ^ 2 + B * η₁) := by
  have := sce_x_law_finite e
  have := sce_gridLaw_finite e hν gr
  set μ := e.gridLaw hν gr with hμ
  have hgood := sce_good_ae e hν gr
  set κ : Site e.N → Site e.N → e.GridΩ ng → ℝ := fun j l ω => scoreErrors_kap e gr C₅ r r' k ω j l
    with hκ
  have h0 : ∀ j l ω, 0 ≤ κ j l ω := fun j l ω => mul_nonneg (le_max_left _ _) (sq_nonneg _)
  have hm : ∀ j l, AEStronglyMeasurable (κ j l) μ := fun j l =>
    (sce_kap_meas e gr C₅ r r' k j l).aestronglyMeasurable
  set Gk : e.GridΩ ng → ℝ := fun ω => ∑ i, e.gridScore gr C₅ r ω k i *
    scatAlpha (e.nodeS ω k) i with hGk
  have hGk_meas : Measurable Gk := Finset.measurable_sum _ fun i _ =>
    (sce_score_meas e gr C₅ r k i).mul (sce_alpha_node_meas e k i)
  set c : ℝ := 8 / 7 * r' (clockTime gr k) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set M : ℝ := (Fintype.card (Site e.N) : ℝ) * 4 with hM
  have hGk_bd : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ Gk ω ∧ Gk ω ≤ M := by
    intro ω hω
    obtain ⟨hS, -⟩ : e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ ∧
        (e.nodeS ω k)ᵀ = e.nodeS ω k :=
      sce_state_good e hτ0.le hτ1.le hω (clockRung ω.2 k) (clockY ω.2 k)
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (sce_score_nonneg e gr C₅ r ω k i)
      (sce_alpha_nonneg _ _), ?_⟩
    calc Gk ω ≤ ∑ _i : Site e.N, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h1 := sce_score_le_one e gr C₅ r hC₅ ω k i
          have h2 := sce_alpha_le e hS i
          have h3 := sce_score_nonneg e gr C₅ r ω k i
          have h4 := sce_alpha_nonneg (e.nodeS ω k) i
          nlinarith
      _ = M := by simp [hM]
  have hF_le : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) →
      ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 ≤ c * Gk ω := fun ω hω =>
    sce_kap_siteVec e hτ0 hτ1 hncp hp gr C₅ r r' k ω hω
  have hF_nn : ∀ ω : e.GridΩ ng, 0 ≤ ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 :=
    fun ω => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (h0 j l ω) (sq_nonneg _)
  have hB₂ : ∀ᵐ ω ∂μ, ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 ≤ c * M := by
    filter_upwards [hgood] with ω hω
    exact (hF_le ω hω).trans (mul_le_mul_of_nonneg_left (hGk_bd ω hω).2 hc0)
  -- the weights reproduce `𝓛_*` almost surely
  have hind : ∀ y, (fun ω => (𝒜 y).indicator (fun ω => testAt e.N n g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
          (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun c => X c.1)
          (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1)) ω) =ᵐ[μ]
      fun ω => (𝒜 y).indicator (fun ω => testAt e.N n g y
        (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2)) ω := fun y => by
    filter_upwards [hgood] with ω hω
    by_cases h : ω ∈ 𝒜 y
    · simp only [Set.indicator_of_mem h]
      congr 1
      funext X
      exact sce_Lstar_kap e hτ0 hτ1 hncp hp gr C₅ r r' k ω hω X
    · simp only [Set.indicator_of_notMem h]
  have hswap : ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (fun ω => testAt e.N n g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
          (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun c => X c.1)
          (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1)) ω ∂μ ≤
      ∫ ω, ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 ∂μ := by
    calc _ = ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (fun ω => testAt e.N n g y
          (fun X => ∑ j, ∑ l, κ j l ω * ‖X j - X l‖ ^ 2)) ω ∂μ := by
          congr 1; funext y; exact integral_congr_ae (hind y)
      _ ≤ _ := sce_avg_dom hg hR1 hRN μ κ h0 hm hB₂ 𝒜
  -- compare with the mean of `Σ θ α`
  have hFmeas : Measurable fun ω : e.GridΩ ng =>
      ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 :=
    Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun l _ =>
      (sce_kap_meas e gr C₅ r r' k j l).mul measurable_const
  have hFint : Integrable (fun ω : e.GridΩ ng =>
      ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2) μ :=
    Integrable.of_bound hFmeas.aestronglyMeasurable (c * M) (by
      filter_upwards [hB₂] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn ω)]; exact hω)
  have hGint : Integrable (fun ω => c * Gk ω) μ :=
    Integrable.of_bound (hGk_meas.const_mul c).aestronglyMeasurable (c * M) (by
      filter_upwards [hgood] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 (hGk_bd ω hω).1)]
      exact mul_le_mul_of_nonneg_left (hGk_bd ω hω).2 hc0)
  have hmono : ∫ ω, ∑ j, ∑ l, κ j l ω * ‖siteVec e.N j - siteVec e.N l‖ ^ 2 ∂μ ≤
      c * ∫ ω, Gk ω ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hFint hGint ?_
    filter_upwards [hgood] with ω hω
    exact hF_le ω hω
  have hV : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    positivity
  have hV' : (0 : ℝ) ≤ ((e.N : ℝ) ^ 2)⁻¹ := inv_nonneg.2 hV.le
  unfold Experiment.cAvg
  have key : ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator
      (fun ω => testAt e.N n g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
          (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun c => X c.1)
          (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1)) ω ∂μ ≤
      c * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, Gk ω ∂μ) := by
    calc _ ≤ ((e.N : ℝ) ^ 2)⁻¹ * (c * ∫ ω, Gk ω ∂μ) :=
          mul_le_mul_of_nonneg_left (hswap.trans hmono) hV'
      _ = _ := by ring
  refine key.trans ?_
  have hrk : 0 < r (clockTime gr k) := (hr' _).1.trans_le (hr' _).2
  by_cases hrB : r (clockTime gr k) ^ 2 ≤ B
  · have hap' : ((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, Gk ω ∂μ ≤ Ca * fs / r (clockTime gr k) ^ 2 + η₁ := hap
    have hr2 : r' (clockTime gr k) ^ 2 ≤ B :=
      (pow_le_pow_left₀ (hr' _).1.le (hr' _).2 2).trans hrB
    calc c * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, Gk ω ∂μ) ≤ c * (Ca * fs / r (clockTime gr k) ^ 2 + η₁) :=
          mul_le_mul_of_nonneg_left hap' hc0
      _ = 8 / 7 * (Ca * fs * (r' (clockTime gr k) / r (clockTime gr k)) ^ 2 +
            r' (clockTime gr k) ^ 2 * η₁) := by
          rw [hc, div_pow]; field_simp
      _ ≤ _ := by
          gcongr
  · have hz : ∀ ω : e.GridΩ ng, Gk ω = 0 := by
      intro ω
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [sce_score_eq_zero e gr C₅ r ω k i (fun hex => hrB (hvis ω i hex)), zero_mul]
    have hGz : ∫ ω, Gk ω ∂μ = 0 := by
      simp only [hz, integral_zero]
    rw [hGz, mul_zero, mul_zero]
    positivity

end SceNodeL

section SceSecondBound

/-- The second bound of (42.17): `𝓛_*` at the Hilbert test integrated over the grid. -/
private theorem sce_second_bound (e : Experiment) (hν : IsProbabilityMeasure e.shift) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32) {C₁ : ℝ} (hC₁ : 0 < C₁) {T : ℝ}
    {Ca η₁ : ℝ} (hCa : 0 ≤ Ca) (hfs : 0 ≤ e.fsup T) (hη₁ : 0 ≤ η₁) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) {n : ℕ} (hR1 : (1 : ℝ) ≤ 2 ^ n) (hRN : (2 : ℝ) ^ n ≤ e.N)
    {ng : ℕ} (gr : GridNodes ng) (hfit : clockTime gr ng = T) {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
    {r r' : ℝ → ℝ} (hr' : ∀ s, 0 < r' s ∧ r' s ≤ r s)
    (hgrow : ∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v)))
    (hap : ∀ k ≤ ng, ((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, ∑ i, e.gridScore gr C₅ r ω k i *
        scatAlpha (e.nodeS ω k) i ∂e.gridLaw hν gr ≤
      Ca * e.fsup T / r (clockTime gr k) ^ 2 + η₁)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {j : ℕ} (hj : j ≤ ng) :
    e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
          (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun c => X c.1)
          (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1)) j ≤
      8 / 7 * T * (Ca * e.fsup T * sSup ((fun s => (r' s / r s) ^ 2) ''
          Set.Icc 0 (clockTime gr j)) +
        8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * ((2 : ℝ) ^ (C₁ * (1 + T))) ^ 2 * η₁) := by
  set D : ℝ := 8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 with hD
  set B : ℝ := D * ((2 : ℝ) ^ (C₁ * (1 + T))) ^ 2 with hB
  have hD0 : 0 ≤ D := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hmono := sce_g_time_mono gr
  have ht0 := sce_g_time_nonneg gr
  have htk : ∀ k, k ≤ ng → clockTime gr k ≤ T := fun k hk => hfit ▸ hmono hk
  have hrpos : ∀ s, 0 < r s := fun s => (hr' s).1.trans_le (hr' s).2
  have hvis : ∀ k, k ≤ ng → ∀ (ω : e.GridΩ ng) (i : Site e.N),
      (∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i) →
        r (clockTime gr k) ^ 2 ≤ B := by
    rintro k hk ω i ⟨k', hk', hP⟩
    have h1 := hgrow (clockTime gr k') (clockTime gr k) (ht0 k') (hmono hk')
    rw [div_le_iff₀ (hrpos _)] at h1
    have hx : C₁ * (1 + clockTime gr k - clockTime gr k') ≤ C₁ * (1 + T) := by
      have := htk k hk; have := ht0 k'
      exact mul_le_mul_of_nonneg_left (by linarith) hC₁.le
    have h2 : (2 : ℝ) ^ (C₁ * (1 + clockTime gr k - clockTime gr k')) ≤
        (2 : ℝ) ^ (C₁ * (1 + T)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    have h3 : r (clockTime gr k) ≤ (2 : ℝ) ^ (C₁ * (1 + T)) * r (clockTime gr k') :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (hrpos _).le)
    calc r (clockTime gr k) ^ 2 ≤ ((2 : ℝ) ^ (C₁ * (1 + T)) * r (clockTime gr k')) ^ 2 :=
          pow_le_pow_left₀ (hrpos _).le h3 2
      _ = ((2 : ℝ) ^ (C₁ * (1 + T))) ^ 2 * r (clockTime gr k') ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ (C₁ * (1 + T))) ^ 2 * D := by
          gcongr; exact hP.trans (sce_physE_le e _ _)
      _ = B := by rw [hB]; ring
  have hnode : ∀ k < j, e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e.nodeA ω k))
          (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun c => X c.1)
          (fun c => e.gridScore gr C₅ r ω k c.1) (fun c => e.gridScore gr C₅ r' ω k c.1)) ≤
      8 / 7 * (Ca * e.fsup T * (r' (clockTime gr k) / r (clockTime gr k)) ^ 2 + B * η₁) :=
    fun k hk => sce_node_L e hν hτ0 hτ1 hncp hp hg hR1 hRN gr hC₅ hr' 𝒜 k hB0 hCa hfs hη₁
      (hvis k (hk.le.trans hj)) (hap k (hk.le.trans hj))
  have hbdd : BddAbove ((fun s => (r' s / r s) ^ 2) '' Set.Icc 0 (clockTime gr j)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, -, rfl⟩
    have h1 : r' s / r s ≤ 1 := (div_le_one (hrpos s)).2 (hr' s).2
    have h2 : 0 ≤ r' s / r s := div_nonneg (hr' s).1.le (hrpos s).le
    simpa using pow_le_pow_left₀ h2 h1 2
  set Q := sSup ((fun s => (r' s / r s) ^ 2) '' Set.Icc 0 (clockTime gr j)) with hQ
  have hQ0 : 0 ≤ Q := Real.sSup_nonneg (by rintro _ ⟨s, -, rfl⟩; positivity)
  have hqk : ∀ k < j, (r' (clockTime gr k) / r (clockTime gr k)) ^ 2 ≤ Q := fun k hk =>
    le_csSup hbdd ⟨clockTime gr k, ⟨ht0 k, hmono hk.le⟩, rfl⟩
  unfold Experiment.cInt
  have hX : 0 ≤ 8 / 7 * (Ca * e.fsup T * Q + B * η₁) := by positivity
  calc _ ≤ ∑ k ∈ Finset.range j, clockStep gr k * (8 / 7 * (Ca * e.fsup T * Q + B * η₁)) :=
        Finset.sum_le_sum fun k hk => by
          have hk' := Finset.mem_range.1 hk
          refine mul_le_mul_of_nonneg_left ((hnode k hk').trans ?_) (sce_g_step_nonneg gr k)
          have := mul_le_mul_of_nonneg_left (hqk k hk') (mul_nonneg hCa hfs)
          linarith
    _ = clockTime gr j * (8 / 7 * (Ca * e.fsup T * Q + B * η₁)) := by
        rw [← Finset.sum_mul]
        have := sce_g_sum_step gr (Nat.zero_le j)
        rw [Finset.range_eq_Ico, this]
        have h0 : clockTime gr 0 = 0 := by
          simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
        rw [h0, sub_zero]
    _ ≤ T * (8 / 7 * (Ca * e.fsup T * Q + B * η₁)) :=
        mul_le_mul_of_nonneg_right (htk j hj) hX
    _ = _ := by rw [hB, hD]; ring

end SceSecondBound

end SceMain

/-- (42.17): for every `ξ ≤ ξ₀`, the two errors of (41.25) at the test `X'_{n,y}` for
the physical scores `θ = θ(r)`, `θ⁺ = θ(r')`, `r' ≤ r`, under (41.9) at accuracy `ε` with
threshold `q > 0`, for `M > 0`. -/
theorem score_errors {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ C₀ : ℝ) (hC₁ : 0 < C₁)
    (hC₀ : 0 < C₀) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ →
    ∀ (e : Experiment), e.χ = χ →
    0 < e.M → ∀ T κc q ε : ℝ, 2 < T → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
    (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T) →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N C₀ L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r r' : ℝ → ℝ, (∀ s, 0 < r' s ∧ r' s ≤ r s) → Monotone r →
      Monotone r' → (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v)) ∧
        r' s / r' v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)) (j : ℕ), j ≤ ng →
      let ℓ := ξ * shiftCut e'.M
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
          markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
            (copyOmega e'.τ (e'.nodeA ω k)) X) j ≤
        C * ε * (1 + T) * e'.fsup T + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e'.nodeA ω k))
            (copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)) (fun c => X c.1)
            (fun c => e'.gridScore gr C₅ r ω k c.1) (fun c => e'.gridScore gr C₅ r' ω k c.1)) j ≤
        C * T * e'.fsup T * sSup ((fun s => (r' s / r s) ^ 2) '' Set.Icc 0 (clockTime gr j)) +
          η := by
  obtain ⟨c₀, ξ₀, hc₀, hξ₀, hwt⟩ := weighted_transfer (F := ℝ) hχ
  refine ⟨ξ₀, hξ₀, fun ξ hξ hξξ => ?_⟩
  obtain ⟨c, Cw, hc, hCw, -, hRRall⟩ := hwt ξ hξ hξξ
  obtain ⟨C₅₀, Ca, hCa, hap⟩ := score_aperture hχ C₁ hC₁
  refine ⟨max C₅₀ 1, max (1 + 1 / ξ + Cw) (8 / 7 * Ca),
    lt_max_of_lt_left (by positivity), ?_⟩
  intro C₅ hC₅ e hχe hM T κc q ε hT hq hτ0 hτe hinc n L hnL hLN g hg η hη
  have hTpos : 0 < T := by linarith
  have hτ1 : e.τ < 1 := lt_of_le_of_lt hτe (Real.exp_lt_one_iff.2 (by linarith))
  have hC₅0 : 0 ≤ C₅ := le_trans (by norm_num) (le_trans (le_max_right _ _) hC₅)
  have hA : 0 < shiftCut e.M := Real.rpow_pos_of_pos hM _
  have hΛ : 0 < shiftCut e.M / markProb e.M := div_pos hA (Real.exp_pos _)
  set Bq : ℝ := 8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * ((2 : ℝ) ^ (C₁ * (1 + T))) ^ 2 with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  set η₁ : ℝ := η / (8 / 7 * T * Bq + 1) with hη₁
  have hη₁0 : 0 < η₁ := div_pos hη (by positivity)
  obtain ⟨n₀a, hsa⟩ := hap C₅ (le_trans (le_max_left _ _) hC₅) e hχe T hTpos hτ0 hτ1 η₁ hη₁0
  refine ⟨max n₀a (max (⌈32 / e.τ⌉₊ + 1) (⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1)),
    fun ncp hn => ?_⟩
  intro e'
  have hn1 : n₀a ≤ ncp := le_trans (le_max_left _ _) hn
  have hn2 : ⌈32 / e.τ⌉₊ + 1 ≤ ncp :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1 ≤ ncp :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hncp : 0 < ncp := by omega
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp
  obtain ⟨hν, h₀a, hh₀a, hsa'⟩ := hsa ncp hn1
  have hp : ∀ (A : Finset (Site e.N × Fin ncp)) i, copyP e.τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le hτ0 hτ1.le hncp A i).trans ?_
    have h1 : 32 / e.τ ≤ ncp := by
      have := Nat.le_ceil (32 / e.τ)
      have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ ncp := by exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    rw [div_le_iff₀ hτ0] at h1
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hratio : copyBeta e.τ ncp / (shiftCut e.M / markProb e.M) ≤ c₀ := by
    rw [div_le_iff₀ hΛ]
    have h1 : 1 / (c₀ * (shiftCut e.M / markProb e.M)) ≤ ncp := by
      have := Nat.le_ceil (1 / (c₀ * (shiftCut e.M / markProb e.M)))
      have h2 : (⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ : ℝ) ≤ ncp := by
        exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    have hcΛ : 0 < c₀ * (shiftCut e.M / markProb e.M) := mul_pos hc₀ hΛ
    rw [div_le_iff₀ hcΛ] at h1
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    nlinarith
  have hinc' : IncidentHyp e' κc q ε T := hinc ncp hncp
  have hRR : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫ s in (0 : ℝ)..t, e'.mean (transfer_RR e' (ξ * shiftCut e.M)) s ≤
        Cw * ε * (e'.mean (fun w A y => transEnergy (e'.state w A y)) t +
          ∫ s in (0 : ℝ)..t, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) :=
    fun t ht => hRRall e' hχe hncp hτ0 hτ1 hA hratio (fun i A => hp (e'.closed A) i) κc q ε T
      hq hinc' 0 t le_rfl ht.1 ht.2
  have hχ' : IsShiftCutoff e'.χ := by
    change IsShiftCutoff e.χ
    rw [hχe]; exact hχ
  obtain ⟨h₀b, hh₀b, hfirst⟩ := sce_first_bound e' hν hχ' hncp hτ0 hτ1 hA hξ hTpos hq hinc'
    hCw.le hRR hη
  have := hν
  have hfs : 0 ≤ e'.fsup T :=
    Real.sSup_nonneg (by rintro _ ⟨s, hs, rfl⟩; exact sce_energy_nonneg e' hs.1)
  obtain ⟨hεf, -⟩ := sce_eps_fsup e' hχ' hncp hτ0 hτ1 hA hξ hq hinc' hTpos.le
  refine ⟨hν, min h₀a h₀b, lt_min hh₀a hh₀b, ?_⟩
  intro ng gr hfit r r' hr' hrm hr'm hgrow 𝒜 j hj ℓ
  have hfitA : GridFits gr h₀a T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_left _ _), hfit.2⟩
  have hfitB : GridFits gr h₀b T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_right _ _), hfit.2⟩
  have hRN : (2 : ℝ) ^ n ≤ e.N := hnL.trans hLN
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨?_, ?_⟩
  · have h1 := hfirst ng gr hfitB C₀ L g hg n hRN 𝒜 j hj
    refine h1.trans ?_
    have hK : 1 + 1 / ξ + Cw ≤ max (1 + 1 / ξ + Cw) (8 / 7 * Ca) := le_max_left _ _
    have h3 : (1 + 1 / ξ + Cw) * (ε * e'.fsup T) * (1 + T) ≤
        max (1 + 1 / ξ + Cw) (8 / 7 * Ca) * (ε * e'.fsup T) * (1 + T) := by
      gcongr
    nlinarith [h3]
  · have h2 := sce_second_bound e' hν hτ0 hτ1 hncp hp hC₁ hCa.le hfs hη₁0.le hg hR1 hRN gr
      hfit.2 hC₅0 hr' (fun v s hv hvs => (hgrow v s hv hvs).1)
      (fun k hk => hsa' ng gr hfitA r (fun s => (hr' s).1.trans_le (hr' s).2) hrm
        (fun v s hv hvs => (hgrow v s hv hvs).1) k hk) 𝒜 hj
    refine h2.trans ?_
    set Q := sSup ((fun s => (r' s / r s) ^ 2) '' Set.Icc 0 (clockTime gr j)) with hQ
    have hQ0 : 0 ≤ Q := Real.sSup_nonneg (by
      rintro _ ⟨s, -, rfl⟩
      exact sq_nonneg _)
    have hCmax : 8 / 7 * Ca ≤ max (1 + 1 / ξ + Cw) (8 / 7 * Ca) := le_max_right _ _
    have hbq : 8 / 7 * T * Bq * η₁ ≤ η := by
      rw [hη₁, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hη]
    have hTfQ : 0 ≤ T * e'.fsup T * Q := mul_nonneg (mul_nonneg hTpos.le hfs) hQ0
    calc 8 / 7 * T * (Ca * e'.fsup T * Q + Bq * η₁)
        = (8 / 7 * Ca) * (T * e'.fsup T * Q) + 8 / 7 * T * Bq * η₁ := by ring
      _ ≤ max (1 + 1 / ξ + Cw) (8 / 7 * Ca) * (T * e'.fsup T * Q) + η :=
          add_le_add (mul_le_mul_of_nonneg_right hCmax hTfQ) hbq
      _ = _ := by ring

/-! ### The threshold before the cell choice -/

section Threshold

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `score_errors` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem score_errors' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ C₀ : ℝ) (hC₁ : 0 < C₁)
    (hC₀ : 0 < C₀) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ →
    ∀ (e : Experiment), e.χ = χ →
    0 < e.M → ∀ T κc q ε : ℝ, 2 < T → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N C₀ L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T) →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r r' : ℝ → ℝ, (∀ s, 0 < r' s ∧ r' s ≤ r s) → Monotone r →
      Monotone r' → (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v)) ∧
        r' s / r' v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)) (j : ℕ), j ≤ ng →
      let ℓ := ξ * shiftCut e'.M
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
          markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
            (copyOmega e'.τ (e'.nodeA ω k)) X) j ≤
        C * ε * (1 + T) * e'.fsup T + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreLstar (activeCopies (Finset.univ.filter fun x => ω.1.2 x ≠ 0) (e'.nodeA ω k))
            (copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)) (fun c => X c.1)
            (fun c => e'.gridScore gr C₅ r ω k c.1) (fun c => e'.gridScore gr C₅ r' ω k c.1)) j ≤
        C * T * e'.fsup T * sSup ((fun s => (r' s / r s) ^ 2) '' Set.Icc 0 (clockTime gr j)) +
          η := by
  obtain ⟨c₀, ξ₀, hc₀, hξ₀, hwt⟩ := weighted_transfer (F := ℝ) hχ
  refine ⟨ξ₀, hξ₀, fun ξ hξ hξξ => ?_⟩
  obtain ⟨c, Cw, hc, hCw, -, hRRall⟩ := hwt ξ hξ hξξ
  obtain ⟨C₅₀, Ca, hCa, hap⟩ := score_aperture' hχ C₁ hC₁
  refine ⟨max C₅₀ 1, max (1 + 1 / ξ + Cw) (8 / 7 * Ca),
    lt_max_of_lt_left (by positivity), ?_⟩
  intro C₅ hC₅ e hχe hM T κc q ε hT hq hτ0 hτe n L hnL hLN g hg η hη
  have hTpos : 0 < T := by linarith
  have hτ1 : e.τ < 1 := lt_of_le_of_lt hτe (Real.exp_lt_one_iff.2 (by linarith))
  have hC₅0 : 0 ≤ C₅ := le_trans (by norm_num) (le_trans (le_max_right _ _) hC₅)
  have hA : 0 < shiftCut e.M := Real.rpow_pos_of_pos hM _
  have hΛ : 0 < shiftCut e.M / markProb e.M := div_pos hA (Real.exp_pos _)
  set Bq : ℝ := 8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * ((2 : ℝ) ^ (C₁ * (1 + T))) ^ 2 with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  set η₁ : ℝ := η / (8 / 7 * T * Bq + 1) with hη₁
  have hη₁0 : 0 < η₁ := div_pos hη (by positivity)
  obtain ⟨n₀a, hsa⟩ := hap C₅ (le_trans (le_max_left _ _) hC₅) e hχe T hTpos hτ0 hτ1 η₁ hη₁0
  refine ⟨max n₀a (max (⌈32 / e.τ⌉₊ + 1) (⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1)),
    fun cc' hinc ncp hn => ?_⟩
  intro e'
  have hn1 : n₀a ≤ ncp := le_trans (le_max_left _ _) hn
  have hn2 : ⌈32 / e.τ⌉₊ + 1 ≤ ncp :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1 ≤ ncp :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hncp : 0 < ncp := by omega
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp
  obtain ⟨hν, h₀a, hh₀a, hsa'⟩ := hsa cc' ncp hn1
  have hp : ∀ (A : Finset (Site e.N × Fin ncp)) i, copyP e.τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le hτ0 hτ1.le hncp A i).trans ?_
    have h1 : 32 / e.τ ≤ ncp := by
      have := Nat.le_ceil (32 / e.τ)
      have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ ncp := by exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    rw [div_le_iff₀ hτ0] at h1
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hratio : copyBeta e.τ ncp / (shiftCut e.M / markProb e.M) ≤ c₀ := by
    rw [div_le_iff₀ hΛ]
    have h1 : 1 / (c₀ * (shiftCut e.M / markProb e.M)) ≤ ncp := by
      have := Nat.le_ceil (1 / (c₀ * (shiftCut e.M / markProb e.M)))
      have h2 : (⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ : ℝ) ≤ ncp := by
        exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    have hcΛ : 0 < c₀ * (shiftCut e.M / markProb e.M) := mul_pos hc₀ hΛ
    rw [div_le_iff₀ hcΛ] at h1
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    nlinarith
  have hinc' : IncidentHyp e' κc q ε T := hinc ncp hncp
  have hRR : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫ s in (0 : ℝ)..t, e'.mean (transfer_RR e' (ξ * shiftCut e.M)) s ≤
        Cw * ε * (e'.mean (fun w A y => transEnergy (e'.state w A y)) t +
          ∫ s in (0 : ℝ)..t, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) :=
    fun t ht => hRRall e' hχe hncp hτ0 hτ1 hA hratio (fun i A => hp (e'.closed A) i) κc q ε T
      hq hinc' 0 t le_rfl ht.1 ht.2
  have hχ' : IsShiftCutoff e'.χ := by
    change IsShiftCutoff e.χ
    rw [hχe]; exact hχ
  obtain ⟨h₀b, hh₀b, hfirst⟩ := sce_first_bound e' hν hχ' hncp hτ0 hτ1 hA hξ hTpos hq hinc'
    hCw.le hRR hη
  have := hν
  have hfs : 0 ≤ e'.fsup T :=
    Real.sSup_nonneg (by rintro _ ⟨s, hs, rfl⟩; exact sce_energy_nonneg e' hs.1)
  obtain ⟨hεf, -⟩ := sce_eps_fsup e' hχ' hncp hτ0 hτ1 hA hξ hq hinc' hTpos.le
  refine ⟨hν, min h₀a h₀b, lt_min hh₀a hh₀b, ?_⟩
  intro ng gr hfit r r' hr' hrm hr'm hgrow 𝒜 j hj ℓ
  have hfitA : GridFits gr h₀a T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_left _ _), hfit.2⟩
  have hfitB : GridFits gr h₀b T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_right _ _), hfit.2⟩
  have hRN : (2 : ℝ) ^ n ≤ e.N := hnL.trans hLN
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨?_, ?_⟩
  · have h1 := hfirst ng gr hfitB C₀ L g hg n hRN 𝒜 j hj
    refine h1.trans ?_
    have hK : 1 + 1 / ξ + Cw ≤ max (1 + 1 / ξ + Cw) (8 / 7 * Ca) := le_max_left _ _
    have h3 : (1 + 1 / ξ + Cw) * (ε * e'.fsup T) * (1 + T) ≤
        max (1 + 1 / ξ + Cw) (8 / 7 * Ca) * (ε * e'.fsup T) * (1 + T) := by
      gcongr
    nlinarith [h3]
  · have h2 := sce_second_bound e' hν hτ0 hτ1 hncp hp hC₁ hCa.le hfs hη₁0.le hg hR1 hRN gr
      hfit.2 hC₅0 hr' (fun v s hv hvs => (hgrow v s hv hvs).1)
      (fun k hk => hsa' ng gr hfitA r (fun s => (hr' s).1.trans_le (hr' s).2) hrm
        (fun v s hv hvs => (hgrow v s hv hvs).1) k hk) 𝒜 hj
    refine h2.trans ?_
    set Q := sSup ((fun s => (r' s / r s) ^ 2) '' Set.Icc 0 (clockTime gr j)) with hQ
    have hQ0 : 0 ≤ Q := Real.sSup_nonneg (by
      rintro _ ⟨s, -, rfl⟩
      exact sq_nonneg _)
    have hCmax : 8 / 7 * Ca ≤ max (1 + 1 / ξ + Cw) (8 / 7 * Ca) := le_max_right _ _
    have hbq : 8 / 7 * T * Bq * η₁ ≤ η := by
      rw [hη₁, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hη]
    have hTfQ : 0 ≤ T * e'.fsup T * Q := mul_nonneg (mul_nonneg hTpos.le hfs) hQ0
    calc 8 / 7 * T * (Ca * e'.fsup T * Q + Bq * η₁)
        = (8 / 7 * Ca) * (T * e'.fsup T * Q) + 8 / 7 * T * Bq * η₁ := by ring
      _ ≤ max (1 + 1 / ξ + Cw) (8 / 7 * Ca) * (T * e'.fsup T * Q) + η :=
          add_le_add (mul_le_mul_of_nonneg_right hCmax hTfQ) hbq
      _ = _ := by ring

end Threshold

end Anderson2D.Variation
